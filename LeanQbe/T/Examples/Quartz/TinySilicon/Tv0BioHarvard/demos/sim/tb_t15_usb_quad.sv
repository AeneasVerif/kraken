`timescale 1ns/1ps
// =============================================================================
// Track 15 Deliverable 1 TB: Zero-Jumper Stock-TT-PMOD Quad-XIP (0xEB)
// Low-Speed USB 1.1 HID Boot Mouse Device on uio[7:6] (Pass-5D B + D1!)
//   - Clock:    48.000 MHz -> EXACT 32.00 cycles / 1.5 Mbps USB bit (666.67 ns)
//   - bootPort: 2'b00 (Stock TT QSPI Flash PMOD on uio[5:0], Quad 0xEB XIP!)
//   - ui_in:    8'h00 strictly (bootPort=2'b00 static, ZERO ui_in jumpers!)
//   - uio[6]:   USB D+, uio[7]: USB D- (1.5 kOhm LS pull-up on D- -> Idle J)
//   - uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0x55 ready, 0xAA PASS)
//   - Strictly 8-port blackbox tt_um_tv0bio_harvard (ZERO internal peeks!)
// =============================================================================
module tb_t15_usb_quad;
  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;

  // 48.000 MHz -> half-period = 10.416667 ns -> EXACT 32.00 cyc / 1.5 Mbps USB bit!
  always #10.416667 clk = ~clk;

  // USB 1.1 PIDs
  localparam [7:0] PID_OUT   = 8'hE1;
  localparam [7:0] PID_IN    = 8'h69;
  localparam [7:0] PID_SETUP = 8'h2D;
  localparam [7:0] PID_DATA0 = 8'hC3;
  localparam [7:0] PID_DATA1 = 8'h4B;
  localparam [7:0] PID_ACK   = 8'hD2;
  localparam [7:0] PID_NAK   = 8'h5A;

  localparam integer BIT_CYC   = 32;
  localparam integer INTER_TXN = 12000; // ~250 us between txns (4x faster Quad 0xEB XIP!)
  localparam integer INTER_PKT = 96;    // 3.0 bit times between Host Token EOP J and DATA

  // DUT ports
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // Stock TT QSPI Flash PMOD on uio[5:0] (bootPort = 2'b00!)
  wire       fl_cs_n     = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       fl_sck      = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Host bidirectional USB driver ({D-, D+}: 2'b10=J, 2'b01=K, 2'b00=SE0)
  reg        host_oe  = 1'b0;
  reg  [1:0] host_drv = 2'b10;

  // Differential USB bus on uio[7:6] with LS 1.5 kOhm pull-up on D- (Idle J = 2'b10)
  wire [1:0] usb_bus = host_oe ? host_drv :
                       (uio_oe[6] | uio_oe[7]) ? {uio_oe[7] ? uio_out[7] : 1'b1,
                                                  uio_oe[6] ? uio_out[6] : 1'b0} :
                       2'b10;

  // Strictly tie ui_in[7:6] = 2'b00 (bootPort=00) AND ui_in[5:0] = 6'b000000 (ZERO jumpers!)
  wire [7:0] ui_in  = 8'h00;
  wire [7:0] uio_in = {
    usb_bus[1],
    usb_bus[0],
    fl_sd_oe ? fl_sd_out[3] : (uio_oe[5] ? uio_out[5] : 1'b1),
    fl_sd_oe ? fl_sd_out[2] : (uio_oe[4] ? uio_out[4] : 1'b1),
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : (uio_oe[2] ? uio_out[2] : 1'b0),
    fl_sd_oe ? fl_sd_out[0] : (uio_oe[1] ? uio_out[1] : 1'b0),
    1'b1
  };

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

  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // Global cycle counter & bus contention / UART / Hot-ROI monitors
  integer   cyc = 0;
  reg       got_ready_55 = 1'b0;
  reg       got_pass_aa  = 1'b0;
  reg       got_fail     = 1'b0;
  reg [7:0] fail_code    = 8'h00;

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
  integer fl_before      = 0;
  integer fl_delta       = 0;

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
      if (got_ready_55 && host_oe && (uio_oe[7:6] != 2'b00)) begin
        err_contention <= err_contention + 1;
        $display("[ERR CONTENTION cyc=%0d] host_oe=1 while dev uio_oe[7:6]=%b!", cyc, uio_oe[7:6]);
      end
      if (rx_v) begin
        $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
        if (rx_b == 8'h55) got_ready_55 <= 1'b1;
        else if (rx_b == 8'hAA) got_pass_aa <= 1'b1;
        else if ((rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= rx_b;
        end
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

  // ===========================================================================
  // Host Wire-Level USB 1.1 Low-Speed Transmitter (Exact 32 cyc/bit, NRZI + Stuff)
  // ===========================================================================
  task usb_host_bus_reset;
    input integer se0_cycles;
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
      $display("[HOST cyc=%0d] BUS RESET complete (SE0=%0d cyc = %.2f us)",
               cyc, se0_cycles, se0_cycles * 20.833333 / 1000.0);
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

      // 1. Wait for Device SYNC start (J -> K) within max turnaround (320 cyc)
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
        // USB 1.1 §7.1.18.1 Low-Speed turnaround: 2.0 .. 7.5 bit times (64 .. 240 cyc)
        if (last_turn_cyc < 64 || last_turn_cyc > 240) begin
          $display("[ERR TURNAROUND cyc=%0d] turnaround=%0d cyc (%.2f bits) outside [2.0..7.5]!",
                   cyc, last_turn_cyc, last_turn_cyc / 32.0);
          err_turnaround = err_turnaround + 1;
        end

        // 2. Verify exact 8-bit SYNC (K J K J K J K K) at 32-cycle spacing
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

        // 3. Receive PID + Payload + CRC-16 with DPLL, NRZI, bit-unstuffing & EOP check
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
              $display("[ERR NRZI SE1 cyc=%0d] Illegal SE1 state on bus!", cyc);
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

        // 4. Verify EOP: SE0 (~64 cyc) + J (~32 cyc) + clean uio_oe[7:6] release!
        if (t_se0_s == 0) t_se0_s = cyc;
        while (usb_bus === 2'b00 && (cyc - t_se0_s) < 200) @(posedge clk);
        se0_dur = cyc - t_se0_s;
        if (se0_dur < 56 || se0_dur > 72 || usb_bus !== 2'b10) begin
          $display("[ERR EOP cyc=%0d] SE0 dur=%0d cyc (expected ~64), post-SE0=%b", cyc, se0_dur, usb_bus);
          err_eop = err_eop + 1;
        end
        j_dur = 0;
        while (uio_oe[7:6] != 2'b00 && j_dur < 64) begin
          if (usb_bus !== 2'b10) err_eop = err_eop + 1;
          @(posedge clk);
          j_dur = j_dur + 1;
        end
        if (j_dur < 24 || j_dur > 40 || uio_oe[7:6] != 2'b00) begin
          $display("[ERR EOP J-REL cyc=%0d] J drive dur=%0d cyc (expected ~32), uio_oe[7:6]=%b",
                   cyc, j_dur, uio_oe[7:6]);
          err_eop = err_eop + 1;
        end

        // 5. Verify byte alignment, PID check nibble, and CRC-16 on DATA0/DATA1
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
  // Main USB 1.1 Enumeration + HID Boot Mouse Test Sequence
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  reg [7:0] dev_desc_rx [0:17];
  reg [7:0] cfg_desc_rx [0:33];
  reg       pkt_ok;
  reg       got_rpt1    = 1'b0;
  reg       got_rpt2    = 1'b0;
  reg       got_nak     = 1'b0;
  reg       setup_ok    = 1'b0;
  reg       status_ok   = 1'b0;
  integer   i, off, chunk, exp_pid, total_errs;

  task do_setup_txn;
    input  [6:0] addr;
    input  [7:0] b0, b1, b2, b3, b4, b5, b6, b7;
    output       ok;
    begin
      ok        = 1'b0;
      fl_before = u_flash.txns_eb + u_flash.txns_03;
      in_hot_roi = 1'b1;
      usb_host_send_token(PID_SETUP, addr, 4'd0);
      repeat (INTER_PKT) @(posedge clk);
      tx_buf[1]=b0; tx_buf[2]=b1; tx_buf[3]=b2; tx_buf[4]=b3;
      tx_buf[5]=b4; tx_buf[6]=b5; tx_buf[7]=b6; tx_buf[8]=b7;
      usb_host_send_data(PID_DATA0, 8);
      usb_host_recv_pkt(pkt_ok);
      in_hot_roi = 1'b0;
      fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
      if (fl_delta != 0) begin
        $display("[ERR HOT-FLASH-DELTA] SETUP flash_delta=%0d != 0!", fl_delta);
        err_proto = err_proto + 1;
      end
      if (!pkt_ok || rx_len != 1 || rx_buf[0] != PID_ACK) begin
        $display("[ERR SETUP] Expected ACK, got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
        err_proto = err_proto + 1;
      end else begin
        ok = (fl_delta == 0);
        $display("[USB TXN] SETUP(addr=%0d) [%02h %02h %02h %02h %02h %02h %02h %02h] -> ACK (turn=%.2fb, flash_delta=%0d)",
                 addr, b0, b1, b2, b3, b4, b5, b6, b7, last_turn_cyc / 32.0, fl_delta);
      end
      repeat (INTER_TXN) @(posedge clk);
    end
  endtask

  task do_out_zlp_status;
    input  [6:0] addr;
    output       ok;
    begin
      ok        = 1'b0;
      fl_before = u_flash.txns_eb + u_flash.txns_03;
      in_hot_roi = 1'b1;
      usb_host_send_token(PID_OUT, addr, 4'd0);
      repeat (INTER_PKT) @(posedge clk);
      usb_host_send_data(PID_DATA1, 0);
      usb_host_recv_pkt(pkt_ok);
      in_hot_roi = 1'b0;
      fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
      if (fl_delta != 0) begin
        $display("[ERR HOT-FLASH-DELTA] OUT ZLP flash_delta=%0d != 0!", fl_delta);
        err_proto = err_proto + 1;
      end
      if (!pkt_ok || rx_len != 1 || rx_buf[0] != PID_ACK) begin
        $display("[ERR STATUS OUT] Expected ACK, got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
        err_proto = err_proto + 1;
      end else begin
        ok = (fl_delta == 0);
        $display("[USB TXN] OUT(addr=%0d,ep=0) DATA1 ZLP -> ACK (turn=%.2fb, flash_delta=%0d)",
                 addr, last_turn_cyc / 32.0, fl_delta);
      end
      repeat (INTER_TXN) @(posedge clk);
    end
  endtask

  task do_in_zlp_status;
    input  [6:0] addr;
    output       ok;
    begin
      ok        = 1'b0;
      fl_before = u_flash.txns_eb + u_flash.txns_03;
      in_hot_roi = 1'b1;
      usb_host_send_token(PID_IN, addr, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_len != 3 || rx_buf[0] != PID_DATA1) begin
        in_hot_roi = 1'b0;
        fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
        if (fl_delta != 0) err_proto = err_proto + 1;
        $display("[ERR STATUS IN] Expected DATA1 ZLP, got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
        err_proto = err_proto + 1;
      end else begin
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
        if (fl_delta != 0) begin
          $display("[ERR HOT-FLASH-DELTA] IN ZLP flash_delta=%0d != 0!", fl_delta);
          err_proto = err_proto + 1;
        end else begin
          ok = 1'b1;
        end
        $display("[USB TXN] IN(addr=%0d,ep=0) -> DATA1 ZLP (CRC16=0x%02h%02h) -> ACK (turn=%.2fb, flash_delta=%0d)",
                 addr, rx_buf[2], rx_buf[1], last_turn_cyc / 32.0, fl_delta);
      end
      repeat (INTER_TXN) @(posedge clk);
    end
  endtask

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: Pass +HEX_FILE=<path>");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory clean gated-FF reset pulse with ui_in[7:6] = 2'b00 static!
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // Wait for firmware ready byte 0x55 on HW UART TX
    while (!got_ready_55 && !got_fail && cyc < 100000) @(posedge clk);
    if (!got_ready_55) begin
      $display("RESULT T15_USB_QUAD_STOCK FAIL reason=no_ready_55 cyc=%0d fail=0x%02h", cyc, fail_code);
      $finish;
    end
    // Wait for hot PHY cache warm-up (~250 us attach debounce)
    repeat (12000) @(posedge clk);

    // -------------------------------------------------------------------------
    // STEP 1: USB Bus Reset (SE0 = 160 cyc = 3.33 us > 2.5 us t_DRST)
    // -------------------------------------------------------------------------
    usb_host_bus_reset(160);
    repeat (INTER_TXN) @(posedge clk);

    // -------------------------------------------------------------------------
    // STEP 2: GET_DESCRIPTOR (Device Descriptor, 18 bytes, addr=0, ep=0)
    // -------------------------------------------------------------------------
    do_setup_txn(7'd0, 8'h80, 8'h06, 8'h00, 8'h01, 8'h00, 8'h00, 8'h12, 8'h00, setup_ok);
    off     = 0;
    exp_pid = PID_DATA1;
    for (chunk = 0; chunk < 3; chunk = chunk + 1) begin
      fl_before  = u_flash.txns_eb + u_flash.txns_03;
      in_hot_roi = 1'b1;
      usb_host_send_token(PID_IN, 7'd0, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_buf[0] != exp_pid || rx_len != ((chunk < 2) ? 11 : 5)) begin
        in_hot_roi = 1'b0;
        $display("[ERR DEV DESC chunk=%0d] ok=%b pid=0x%02h exp=0x%02h len=%0d",
                 chunk, pkt_ok, rx_buf[0], exp_pid, rx_len);
        err_proto = err_proto + 1;
      end else begin
        for (i = 0; i < rx_len - 3; i = i + 1) dev_desc_rx[off + i] = rx_buf[1 + i];
        off = off + (rx_len - 3);
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
        if (fl_delta != 0) begin
          $display("[ERR HOT-FLASH-DELTA] DEV DESC chunk=%0d flash_delta=%0d != 0!", chunk, fl_delta);
          err_proto = err_proto + 1;
        end
        $display("[USB TXN] IN(addr=0,ep=0) -> DATA%0d (%0dB, CRC16=0x%02h%02h) -> ACK (turn=%.2fb, flash_delta=%0d)",
                 (rx_buf[0] == PID_DATA1) ? 1 : 0, rx_len - 3, rx_buf[rx_len-1], rx_buf[rx_len-2],
                 last_turn_cyc / 32.0, fl_delta);
      end
      exp_pid = (exp_pid == PID_DATA1) ? PID_DATA0 : PID_DATA1;
      repeat (INTER_TXN) @(posedge clk);
    end
    do_out_zlp_status(7'd0, status_ok);

    if (dev_desc_rx[0] != 8'd18 || dev_desc_rx[1] != 8'h01 ||
        {dev_desc_rx[3], dev_desc_rx[2]} != 16'h0110 || dev_desc_rx[7] != 8'd8 ||
        {dev_desc_rx[9], dev_desc_rx[8]} != 16'h1209 || {dev_desc_rx[11], dev_desc_rx[10]} != 16'h15FF) begin
      $display("[ERR DEV DESC] Mismatch! bLen=%0d type=%0d bcdUSB=0x%02h%02h maxPkt=%0d vid=0x%02h%02h pid=0x%02h%02h",
               dev_desc_rx[0], dev_desc_rx[1], dev_desc_rx[3], dev_desc_rx[2], dev_desc_rx[7],
               dev_desc_rx[9], dev_desc_rx[8], dev_desc_rx[11], dev_desc_rx[10]);
      err_proto = err_proto + 1;
    end else begin
      $display("[CHECK OK] Device Descriptor verified: 18B USB 1.10, MaxPkt0=8, VID=0x1209 PID=0x15FF");
    end

    // -------------------------------------------------------------------------
    // STEP 3: SET_ADDRESS (addr = 3, issued at addr = 0)
    // -------------------------------------------------------------------------
    do_setup_txn(7'd0, 8'h00, 8'h05, 8'h03, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, setup_ok);
    do_in_zlp_status(7'd0, status_ok);
    if (setup_ok && status_ok) begin
      $display("[CHECK OK] SET_ADDRESS(3) Status ACK complete -> switching host to addr=3");
    end else begin
      $display("[ERR SET_ADDRESS] SET_ADDRESS(3) failed (setup_ok=%b status_ok=%b)!", setup_ok, status_ok);
      err_proto = err_proto + 1;
      $display("RESULT T15_USB_QUAD_STOCK FAIL reason=set_address_failed cyc=%0d errs=%0d", cyc, err_proto);
      $finish;
    end

    // -------------------------------------------------------------------------
    // STEP 4: GET_DESCRIPTOR (Config + IF + HID + EP1 Boot Mouse, 34B at addr=3!)
    //   Request wLength=0x00FF -> exercises Host TX bit-stuffing & Device RX unstuff!
    // -------------------------------------------------------------------------
    do_setup_txn(7'd3, 8'h80, 8'h06, 8'h00, 8'h02, 8'h00, 8'h00, 8'hFF, 8'h00, setup_ok);
    off     = 0;
    exp_pid = PID_DATA1;
    for (chunk = 0; chunk < 5; chunk = chunk + 1) begin
      fl_before  = u_flash.txns_eb + u_flash.txns_03;
      in_hot_roi = 1'b1;
      usb_host_send_token(PID_IN, 7'd3, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_buf[0] != exp_pid || rx_len != ((chunk < 4) ? 11 : 5)) begin
        in_hot_roi = 1'b0;
        $display("[ERR CFG DESC chunk=%0d] ok=%b pid=0x%02h exp=0x%02h len=%0d",
                 chunk, pkt_ok, rx_buf[0], exp_pid, rx_len);
        err_proto = err_proto + 1;
      end else begin
        for (i = 0; i < rx_len - 3; i = i + 1) cfg_desc_rx[off + i] = rx_buf[1 + i];
        off = off + (rx_len - 3);
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
        if (fl_delta != 0) begin
          $display("[ERR HOT-FLASH-DELTA] CFG DESC chunk=%0d flash_delta=%0d != 0!", chunk, fl_delta);
          err_proto = err_proto + 1;
        end
        $display("[USB TXN] IN(addr=3,ep=0) -> DATA%0d (%0dB, CRC16=0x%02h%02h) -> ACK (turn=%.2fb, flash_delta=%0d)",
                 (rx_buf[0] == PID_DATA1) ? 1 : 0, rx_len - 3, rx_buf[rx_len-1], rx_buf[rx_len-2],
                 last_turn_cyc / 32.0, fl_delta);
      end
      exp_pid = (exp_pid == PID_DATA1) ? PID_DATA0 : PID_DATA1;
      repeat (INTER_TXN) @(posedge clk);
    end
    do_out_zlp_status(7'd3, status_ok);

    // Verify full 34B HID Boot Mouse Config/Interface/HID/EP1 Descriptor tree
    if (cfg_desc_rx[0] != 8'd9 || cfg_desc_rx[1] != 8'h02 || {cfg_desc_rx[3], cfg_desc_rx[2]} != 16'd34 ||
        cfg_desc_rx[8] != 8'h32 || cfg_desc_rx[14] != 8'h03 || cfg_desc_rx[15] != 8'h01 ||
        cfg_desc_rx[16] != 8'h02 || cfg_desc_rx[19] != 8'h21 || cfg_desc_rx[25] != 8'h34 ||
        cfg_desc_rx[29] != 8'h81 || cfg_desc_rx[30] != 8'h03 || cfg_desc_rx[31] != 8'h03 ||
        cfg_desc_rx[33] != 8'h0A) begin
      $display("[ERR CFG DESC] HID Boot Mouse descriptor mismatch!");
      err_proto = err_proto + 1;
    end else begin
      $display("[CHECK OK] Config/Interface/HID/EP1 Descriptors verified: 34B HID Boot Mouse, EP1 IN 3B @ 10ms");
    end

    // -------------------------------------------------------------------------
    // STEP 5: SET_CONFIGURATION (cfg = 1 at addr = 3)
    // -------------------------------------------------------------------------
    do_setup_txn(7'd3, 8'h00, 8'h09, 8'h01, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, setup_ok);
    do_in_zlp_status(7'd3, status_ok);
    if (setup_ok && status_ok) begin
      $display("[CHECK OK] SET_CONFIGURATION(1) complete -> HID Boot Mouse CONFIGURED!");
    end

    // -------------------------------------------------------------------------
    // STEP 6: EP1 IN Interrupt Transfers (3-Byte HID Mouse Reports at addr=3, ep=1)
    // -------------------------------------------------------------------------
    // Poll #1: [0x01, 0x10, 0xF0] (Left click, dx=+16, dy=-16) (DATA0)
    fl_before  = u_flash.txns_eb + u_flash.txns_03;
    in_hot_roi = 1'b1;
    usb_host_send_token(PID_IN, 7'd3, 4'd1);
    usb_host_recv_pkt(pkt_ok);
    if (!pkt_ok || rx_buf[0] != PID_DATA0 || rx_len != 6 ||
        rx_buf[1] != 8'h01 || rx_buf[2] != 8'h10 || rx_buf[3] != 8'hF0) begin
      in_hot_roi = 1'b0;
      $display("[ERR EP1 #1] ok=%b pid=0x%02h len=%0d rpt=[%02h %02h %02h]",
               pkt_ok, rx_buf[0], rx_len, rx_buf[1], rx_buf[2], rx_buf[3]);
      err_proto = err_proto + 1;
    end else begin
      got_rpt1 = 1'b1;
      repeat (48) @(posedge clk);
      usb_host_send_ack();
      in_hot_roi = 1'b0;
      fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
      if (fl_delta != 0) err_proto = err_proto + 1;
      $display("[USB TXN] IN(addr=3,ep=1) #1 -> DATA0 Mouse [%02h %02h %02h] (LClick dx=+16 dy=-16) -> ACK (turn=%.2fb, flash_delta=%0d)",
               rx_buf[1], rx_buf[2], rx_buf[3], last_turn_cyc / 32.0, fl_delta);
    end
    repeat (INTER_TXN) @(posedge clk);

    // Poll #2: [0x00, 0x08, 0x04] (Release, dx=+8, dy=+4) (DATA1)
    fl_before  = u_flash.txns_eb + u_flash.txns_03;
    in_hot_roi = 1'b1;
    usb_host_send_token(PID_IN, 7'd3, 4'd1);
    usb_host_recv_pkt(pkt_ok);
    if (!pkt_ok || rx_buf[0] != PID_DATA1 || rx_len != 6 ||
        rx_buf[1] != 8'h00 || rx_buf[2] != 8'h08 || rx_buf[3] != 8'h04) begin
      in_hot_roi = 1'b0;
      $display("[ERR EP1 #2] ok=%b pid=0x%02h len=%0d rpt=[%02h %02h %02h]",
               pkt_ok, rx_buf[0], rx_len, rx_buf[1], rx_buf[2], rx_buf[3]);
      err_proto = err_proto + 1;
    end else begin
      got_rpt2 = 1'b1;
      repeat (48) @(posedge clk);
      usb_host_send_ack();
      in_hot_roi = 1'b0;
      fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
      if (fl_delta != 0) err_proto = err_proto + 1;
      $display("[USB TXN] IN(addr=3,ep=1) #2 -> DATA1 Mouse [%02h %02h %02h] (Release dx=+8 dy=+4) -> ACK (turn=%.2fb, flash_delta=%0d)",
               rx_buf[1], rx_buf[2], rx_buf[3], last_turn_cyc / 32.0, fl_delta);
    end
    repeat (INTER_TXN) @(posedge clk);

    // Poll #3: Queue empty -> Device MUST respond with NAK (0x5A)!
    fl_before  = u_flash.txns_eb + u_flash.txns_03;
    in_hot_roi = 1'b1;
    usb_host_send_token(PID_IN, 7'd3, 4'd1);
    usb_host_recv_pkt(pkt_ok);
    in_hot_roi = 1'b0;
    fl_delta = (u_flash.txns_eb + u_flash.txns_03) - fl_before;
    if (fl_delta != 0) err_proto = err_proto + 1;
    if (!pkt_ok || rx_buf[0] != PID_NAK || rx_len != 1) begin
      $display("[ERR EP1 #3] Expected NAK(0x5A), got ok=%b pid=0x%02h len=%0d", pkt_ok, rx_buf[0], rx_len);
      err_proto = err_proto + 1;
    end else begin
      got_nak = 1'b1;
      $display("[USB TXN] IN(addr=3,ep=1) #3 -> NAK (0x5A) (turn=%.2fb, flash_delta=%0d)",
               last_turn_cyc / 32.0, fl_delta);
    end

    // Wait for firmware clean exit UART 0xAA from crt0.S
    begin : wait_aa
      integer w;
      w = 0;
      while (!got_pass_aa && !got_fail && w < 30000) begin
        @(posedge clk);
        w = w + 1;
      end
    end
    repeat (16) @(posedge clk);

    total_errs = err_contention + err_bitstuff + err_nrzi + err_eop +
                 err_crc16 + err_proto + err_turnaround +
                 u_flash.err_illegal_cmd + u_flash.err_r1_mode;

    if (got_ready_55 && got_pass_aa && !got_fail &&
        hot_flash_txns == 0 && total_errs == 0 &&
        u_flash.txns_eb > 0 && ui_in === 8'h00 &&
        dev_tx_stuffs >= 1 && host_tx_stuffs >= 1 &&
        got_rpt1 && got_rpt2 && got_nak) begin
      $display("=========================================================================");
      $display("RESULT T15_USB_QUAD_STOCK PASS clk_mhz=48.0 boot_port=00 qspi_eb=%0d jumpers=0 pkts=%0d mouse_rpts=2+NAK hot_flash_txns=%0d turn_bits=[%.2f..%.2f] errs=0 cyc=%0d",
               u_flash.txns_eb, dev_pkts_rx, hot_flash_txns, min_turn_cyc / 32.0, max_turn_cyc / 32.0, cyc);
      $display("=========================================================================");
    end else begin
      $display("=========================================================================");
      $display("RESULT T15_USB_QUAD_STOCK FAIL rdy55=%b aa=%b fail=%b(0x%02h) qspi_eb=%0d hot_fl=%0d errs=%0d(cont=%0d bs=%0d nrzi=%0d eop=%0d crc16=%0d proto=%0d turn=%0d) stuffs=%0d/%0d rpts=%b%b%b cyc=%0d",
               got_ready_55, got_pass_aa, got_fail, fail_code, u_flash.txns_eb, hot_flash_txns,
               total_errs, err_contention, err_bitstuff, err_nrzi, err_eop, err_crc16, err_proto,
               err_turnaround, dev_tx_stuffs, host_tx_stuffs, got_rpt1, got_rpt2, got_nak, cyc);
      $display("=========================================================================");
    end
    $finish;
  end
endmodule
