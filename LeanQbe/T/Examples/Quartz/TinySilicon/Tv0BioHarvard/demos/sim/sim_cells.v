`timescale 1ns/1ps
// Clean behavioral cell models matching sg13g2_stdcell.v / sg13cmos5l_stdcell.v
// and RM_IHPSG13_1P_256x32_c2_bm_bist for fast RTL verification.

module sg13g2_lgcp_1 (
  output wire GCLK,
  input  wire GATE,
  input  wire CLK
);
  reg lat;
  initial lat = 1'b0;
  always @(*) begin
    if (!CLK) lat = GATE;
  end
  assign GCLK = CLK & lat;
endmodule

module sg13cmos5l_lgcp_1 (
  output wire GCLK,
  input  wire GATE,
  input  wire CLK
);
  reg lat;
  initial lat = 1'b0;
  always @(*) begin
    if (!CLK) lat = GATE;
  end
  assign GCLK = CLK & lat;
endmodule

module RM_IHPSG13_1P_256x32_c2_bm_bist (
  input  wire        A_CLK,
  input  wire        A_MEN,
  input  wire        A_WEN,
  input  wire        A_REN,
  input  wire [7:0]  A_ADDR,
  input  wire [31:0] A_DIN,
  input  wire [31:0] A_BM,
  input  wire        A_DLY,
  output wire [31:0] A_DOUT,
  input  wire        A_BIST_CLK,
  input  wire        A_BIST_EN,
  input  wire        A_BIST_MEN,
  input  wire        A_BIST_WEN,
  input  wire        A_BIST_REN,
  input  wire [7:0]  A_BIST_ADDR,
  input  wire [31:0] A_BIST_DIN,
  input  wire [31:0] A_BIST_BM
);
  reg [31:0] mem [0:255];
  reg [31:0] dout_q;
  integer i;
  initial begin
    for (i = 0; i < 256; i = i + 1) mem[i] = 32'h0;
    dout_q = 32'h0;
  end

  wire        clk_m  = A_BIST_EN ? A_BIST_CLK  : A_CLK;
  wire        men_m  = A_BIST_EN ? A_BIST_MEN  : A_MEN;
  wire        wen_m  = A_BIST_EN ? A_BIST_WEN  : A_WEN;
  wire        ren_m  = A_BIST_EN ? A_BIST_REN  : A_REN;
  wire [7:0]  addr_m = A_BIST_EN ? A_BIST_ADDR : A_ADDR;
  wire [31:0] din_m  = A_BIST_EN ? A_BIST_DIN  : A_DIN;
  wire [31:0] bm_m   = A_BIST_EN ? A_BIST_BM   : A_BM;

  always @(posedge clk_m) begin
    if (men_m) begin
      if (wen_m) begin
        mem[addr_m] <= (mem[addr_m] & ~bm_m) | (din_m & bm_m);
        if (ren_m) dout_q <= (mem[addr_m] & ~bm_m) | (din_m & bm_m);
      end else if (ren_m) begin
        dout_q <= mem[addr_m];
      end
    end
  end

  assign A_DOUT = dout_q;
endmodule
