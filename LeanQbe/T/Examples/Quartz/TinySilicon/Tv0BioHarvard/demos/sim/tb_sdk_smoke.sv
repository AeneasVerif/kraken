`timescale 1ns/1ps
module tb_sdk_smoke;
  reg clk = 1'b0, rst_n = 1'b1, ena = 1'b1;
  always #10.0 clk = ~clk;

  integer boot_port = 0;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  wire fl_cs_n = (boot_port == 0) ? uio_out[0] : uo_out[0];
  wire fl_sck  = (boot_port == 0) ? uio_out[3] : uo_out[1];
  wire [3:0] fl_sd_in = (boot_port == 0) ? {uio_out[5], uio_out[4], uio_out[2], uio_out[1]}
                                         : {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = (boot_port == 0) ? {uio_oe[5], uio_oe[4], uio_oe[2], uio_oe[1]}
                                            : 4'b0001;

  wire [7:0] ui_in  = {boot_port[1:0], 1'b0, 1'b1, 3'b000, (boot_port == 2) ? fl_sd_out[1] : 1'b0};
  wire [7:0] uio_in = (boot_port == 0)
    ? {2'b11, fl_sd_oe ? fl_sd_out[3] : uio_out[5], fl_sd_oe ? fl_sd_out[2] : uio_out[4],
       1'b0, fl_sd_oe ? fl_sd_out[1] : uio_out[2], fl_sd_oe ? fl_sd_out[0] : uio_out[1], 1'b1}
    : 8'hFF;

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

  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (.clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]), .rx_valid(rx_v), .rx_byte(rx_b));

  reg [8*512-1:0] hex_path;
  reg got_tag = 0, got_aa = 0, got_fail = 0;
  reg [7:0] tag_b = 0;
  integer cyc = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (rx_v) begin
      $display("[SMOKE bp=%0d cyc=%0d] UART=0x%02h", boot_port, cyc, rx_b);
      if ((rx_b & 8'hFC) == 8'hB0) begin got_tag <= 1'b1; tag_b <= rx_b; end
      else if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) got_fail <= 1'b1;
    end
  end

  initial begin
    if (!$value$plusargs("BOOT_PORT=%d", boot_port)) boot_port = 0;
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin $display("NO HEX"); $finish; end
    $readmemh(hex_path, u_flash.mem);
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    while (!got_aa && !got_fail && cyc < 50000) @(posedge clk);
    repeat (10) @(posedge clk);
    if (got_aa && got_tag && tag_b == (8'hB0 | boot_port[1:0]) && !got_fail &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0)
      $display("SDK_SMOKE_PASS boot_port=%0d cyc=%0d txns03=%0d txnsEB=%0d", boot_port, cyc, u_flash.txns_03, u_flash.txns_eb);
    else
      $display("SDK_SMOKE_FAIL boot_port=%0d cyc=%0d got_aa=%b got_tag=%b tag=0x%02h fail=%b", boot_port, cyc, got_aa, got_tag, tag_b, got_fail);
    $finish;
  end
endmodule
