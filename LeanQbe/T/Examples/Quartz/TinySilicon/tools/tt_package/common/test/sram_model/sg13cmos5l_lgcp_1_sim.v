`default_nettype none
`timescale 1ns / 1ps

// Behavioral ICG stub for standalone RTL simulation only (NOT compiled under GATES=yes,
// where the pinned IHP PDK sg13cmos5l_stdcell.v cell definition is used).
`ifdef SIM
`ifndef GL_TEST
module sg13cmos5l_lgcp_1 (
    output wire GCLK,
    input  wire GATE,
    input  wire CLK
);
  reg en_lat;
  always @* begin
    if (!CLK) en_lat = GATE;
  end
  assign GCLK = CLK & en_lat;
endmodule
`endif
`endif
