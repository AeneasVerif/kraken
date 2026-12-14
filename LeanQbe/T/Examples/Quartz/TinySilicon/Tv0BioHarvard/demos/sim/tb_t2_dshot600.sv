`timescale 1ns/1ps
// =============================================================================
// Track 2 Demo 3 Testbench: Wire-Level DShot600 (600 kbps) ESC Receiver
// External Tiny Tapeout pins ONLY (RTL & Post-GRT SDF GLS compatible!).
//   bootPort = 2'b00 (Quad QSPI Flash), 48.0 MHz off-notch clock (20.833 ns/cyc)
//   uo_out[0] = DShot600 input (EXACT 80 cyc/bit = 1666.7 ns, T0H=30, T1H=60!)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> expects 0xAA on PASS)
// =============================================================================
module tb_t2_dshot600;
  localparam real CLK_HALF_NS = 10.416667; // 48.0 MHz (off 50 MHz LC PDN notch!)
  localparam real CLK_PER_NS  = 20.833333; // 20.8333 ns/cyc -> 80 cyc = 1666.7 ns exact!
  localparam integer MAX_CYC  = 120000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort=00 Stock QSPI Flash pin wiring
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 4'b0000};
  wire [7:0] uio_in = {
    2'b11,
    fl_sd_oe ? fl_sd_out[3] : uio_out[5],
    fl_sd_oe ? fl_sd_out[2] : uio_out[4],
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : uio_out[2],
    fl_sd_oe ? fl_sd_out[0] : uio_out[1],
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
  initial begin
  `ifdef SDF_FILE
    $sdf_annotate(`SDF_FILE, u_dut);
  `endif
  end
`endif

  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // Expected 4 DShot600 frames
  reg [10:0] exp_thr [0:3];
  reg        exp_tel [0:3];
  reg [15:0] got_frm [0:3];

  wire dshot_in = (uo_out[0] === 1'b1);
  reg  prev_in  = 1'b0;
  reg  in_frame = 1'b0;
  integer rise_cyc = 0;
  integer fall_cyc = 0;
  integer cur_th   = 0;
  integer bit_in_frame = 0;
  reg [15:0] shift_frm = 16'h0;
  integer frame_cnt = 0;

  integer min_t0h = 999999, max_t0h = 0;
  integer min_t1h = 999999, max_t1h = 0;
  integer min_per = 999999, max_per = 0;
  integer min_gap = 999999, max_gap = 0;
  integer timing_errs = 0;
  integer crc_errs    = 0;
  integer frame_errs  = 0;

  reg got_aa = 1'b0, got_fail = 1'b0;
  reg [7:0] fail_b = 8'h00;
  integer cyc = 0;

  task check_frame(input integer fidx, input [15:0] frm);
    reg [11:0] val;
    reg [3:0]  rx_crc, calc_crc;
    reg [10:0] rx_thr;
    reg        rx_tel;
    begin
      val      = frm[15:4];
      rx_crc   = frm[3:0];
      calc_crc = (val ^ (val >> 4) ^ (val >> 8)) & 4'hF;
      rx_thr   = frm[15:5];
      rx_tel   = frm[4];
      if (fidx < 4) got_frm[fidx] = frm;
      if (rx_crc !== calc_crc) begin
        $display("[DSHOT CRC ERR] frame=%0d raw=0x%04h rx_crc=0x%h calc_crc=0x%h",
                 fidx, frm, rx_crc, calc_crc);
        crc_errs = crc_errs + 1;
      end
      if (fidx < 4) begin
        if (rx_thr !== exp_thr[fidx] || rx_tel !== exp_tel[fidx]) begin
          $display("[DSHOT DATA ERR] frame=%0d got=(thr=%0d,tel=%0d) exp=(thr=%0d,tel=%0d) raw=0x%04h",
                   fidx, rx_thr, rx_tel, exp_thr[fidx], exp_tel[fidx], frm);
          frame_errs = frame_errs + 1;
        end else begin
          $display("[DSHOT FRAME %0d OK] raw=0x%04h thr=%4d tel=%0d crc=0x%h",
                   fidx, frm, rx_thr, rx_tel, rx_crc);
        end
      end else begin
        frame_errs = frame_errs + 1;
      end
    end
  endtask

  // DShot600 Spec @ 48.0 MHz (20.833 ns/cyc):
  //   T0H: 625.0 ns -> EXACT 30 cyc (allow 26..34 cyc = 542..708 ns)
  //   T1H: 1250.0 ns -> EXACT 60 cyc (allow 56..64 cyc = 1167..1333 ns)
  //   Tbit: 1666.7 ns -> EXACT 80 cyc (allow 76..84 cyc = 1583..1750 ns)
  always @(posedge clk) begin : dshot_rx
    integer th, tl, per, bv;
    cyc <= cyc + 1;

    if (rx_v) begin
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin got_fail <= 1'b1; fail_b <= rx_b; end
    end

    if (!rst_n) begin
      prev_in <= 1'b0;
      in_frame <= 1'b0;
    end else begin
      if (!prev_in && dshot_in) begin
        if (in_frame && bit_in_frame > 0) begin
          tl  = cyc - fall_cyc;
          per = cur_th + tl;
          if (per < min_per) min_per = per;
          if (per > max_per) max_per = per;
          if (per < 76 || per > 84) begin
            $display("[DSHOT PER ERR] frame=%0d bit=%0d per=%0d cyc (%.1f ns)",
                     frame_cnt, bit_in_frame - 1, per, per * CLK_PER_NS);
            timing_errs = timing_errs + 1;
          end
        end else if (!in_frame && frame_cnt > 0) begin
          tl = cyc - fall_cyc;
          if (tl < min_gap) min_gap = tl;
          if (tl > max_gap) max_gap = tl;
        end
        in_frame <= 1'b1;
        rise_cyc <= cyc;
      end else if (prev_in && !dshot_in) begin
        th = cyc - rise_cyc;
        cur_th <= th;
        fall_cyc <= cyc;
        if (th >= 26 && th <= 34) begin
          bv = 0;
          if (th < min_t0h) min_t0h = th;
          if (th > max_t0h) max_t0h = th;
        end else if (th >= 56 && th <= 64) begin
          bv = 1;
          if (th < min_t1h) min_t1h = th;
          if (th > max_t1h) max_t1h = th;
        end else begin
          bv = (th >= 45) ? 1 : 0;
          $display("[DSHOT TH ERR] frame=%0d bit=%0d TH=%0d cyc (%.1f ns)",
                   frame_cnt, bit_in_frame, th, th * CLK_PER_NS);
          timing_errs = timing_errs + 1;
        end
        shift_frm = {shift_frm[14:0], bv[0]};
        bit_in_frame = bit_in_frame + 1;
      end else if (in_frame && !dshot_in && (cyc - fall_cyc) >= 150) begin
        if (bit_in_frame != 16) begin
          $display("[DSHOT LEN ERR] frame=%0d bits=%0d (exp 16)", frame_cnt, bit_in_frame);
          frame_errs = frame_errs + 1;
        end else begin
          check_frame(frame_cnt, shift_frm);
        end
        frame_cnt = frame_cnt + 1;
        bit_in_frame = 0;
        shift_frm = 16'h0;
        in_frame <= 1'b0;
      end
      prev_in <= dshot_in;
    end
  end

  reg [8*512-1:0] hex_path;

  initial begin
    exp_thr[0] = 11'd0;    exp_tel[0] = 1'b0;
    exp_thr[1] = 11'd48;   exp_tel[1] = 1'b1;
    exp_thr[2] = 11'd1024; exp_tel[2] = 1'b0;
    exp_thr[3] = 11'd2047; exp_tel[3] = 1'b1;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (10) @(posedge clk);

    $display("DSHOT600_STATS fclk=48MHz frames=%0d T0H=%0d..%0dcyc(%.1f..%.1fns) T1H=%0d..%0dcyc(%.1f..%.1fns) Tbit=%0d..%0dcyc(%.1f..%.1fns) gap=%0d..%0dcyc",
             frame_cnt,
             min_t0h, max_t0h, min_t0h*CLK_PER_NS, max_t0h*CLK_PER_NS,
             min_t1h, max_t1h, min_t1h*CLK_PER_NS, max_t1h*CLK_PER_NS,
             min_per, max_per, min_per*CLK_PER_NS, max_per*CLK_PER_NS,
             min_gap, max_gap);

    if (got_aa && !got_fail && frame_cnt == 4 && timing_errs == 0 && crc_errs == 0 &&
        frame_errs == 0 && u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT T2_DSHOT600 PASS fclk=48MHz frames=4/4 T0H=%.1f..%.1fns T1H=%.1f..%.1fns Tbit=%.1f..%.1fns crc=4/4 cyc=%0d",
               min_t0h*CLK_PER_NS, max_t0h*CLK_PER_NS, min_t1h*CLK_PER_NS, max_t1h*CLK_PER_NS,
               min_per*CLK_PER_NS, max_per*CLK_PER_NS, cyc);
    end else begin
      $display("RESULT T2_DSHOT600 FAIL got_aa=%b got_fail=%b(0x%02h) frames=%0d timing_errs=%0d crc_errs=%0d frame_errs=%0d cyc=%0d",
               got_aa, got_fail, fail_b, frame_cnt, timing_errs, crc_errs, frame_errs, cyc);
    end
    $finish;
  end
endmodule
