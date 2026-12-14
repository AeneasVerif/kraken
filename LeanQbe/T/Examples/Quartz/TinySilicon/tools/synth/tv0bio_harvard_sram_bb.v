// Blackbox Verilog headers for IHP SG13G2 / SG13CMOS5L Single-Port Hard SRAM Macros
// Used for Yosys/LibreLane synthesis; for Icarus/Verilator sim, link official PDK Verilog models.
/* verilator lint_off UNUSEDSIGNAL */
/* verilator lint_off UNDRIVEN */
/* verilator lint_off DECLFILENAME */

(* blackbox *)
module RM_IHPSG13_1P_256x32_c2_bm_bist (
`ifndef VERILATOR
`ifdef USE_POWER_PINS
    inout  wire VDD,
    inout  wire VDDARRAY,
    inout  wire VSS,
`endif
`endif
    input  wire        A_CLK,
    input  wire        A_MEN,
    input  wire        A_WEN,
    input  wire        A_REN,
    input  wire [7:0]  A_ADDR,
    input  wire [31:0] A_DIN,
    input  wire        A_DLY,
    output wire [31:0] A_DOUT,
    input  wire [31:0] A_BM,
    input  wire        A_BIST_CLK,
    input  wire        A_BIST_EN,
    input  wire        A_BIST_MEN,
    input  wire        A_BIST_WEN,
    input  wire        A_BIST_REN,
    input  wire [7:0]  A_BIST_ADDR,
    input  wire [31:0] A_BIST_DIN,
    input  wire [31:0] A_BIST_BM
);
endmodule

(* blackbox *)
module RM_IHPSG13_1P_256x48_c2_bm_bist (
`ifndef VERILATOR
`ifdef USE_POWER_PINS
    inout  wire VDD,
    inout  wire VDDARRAY,
    inout  wire VSS,
`endif
`endif
    input  wire        A_CLK,
    input  wire        A_MEN,
    input  wire        A_WEN,
    input  wire        A_REN,
    input  wire [7:0]  A_ADDR,
    input  wire [47:0] A_DIN,
    input  wire        A_DLY,
    output wire [47:0] A_DOUT,
    input  wire [47:0] A_BM,
    input  wire        A_BIST_CLK,
    input  wire        A_BIST_EN,
    input  wire        A_BIST_MEN,
    input  wire        A_BIST_WEN,
    input  wire        A_BIST_REN,
    input  wire [7:0]  A_BIST_ADDR,
    input  wire [47:0] A_BIST_DIN,
    input  wire [47:0] A_BIST_BM
);
endmodule

(* blackbox *)
module RM_IHPSG13_1P_256x16_c2_bm_bist (
`ifndef VERILATOR
`ifdef USE_POWER_PINS
    inout  wire VDD,
    inout  wire VDDARRAY,
    inout  wire VSS,
`endif
`endif
    input  wire        A_CLK,
    input  wire        A_MEN,
    input  wire        A_WEN,
    input  wire        A_REN,
    input  wire [7:0]  A_ADDR,
    input  wire [15:0] A_DIN,
    input  wire        A_DLY,
    output wire [15:0] A_DOUT,
    input  wire [15:0] A_BM,
    input  wire        A_BIST_CLK,
    input  wire        A_BIST_EN,
    input  wire        A_BIST_MEN,
    input  wire        A_BIST_WEN,
    input  wire        A_BIST_REN,
    input  wire [7:0]  A_BIST_ADDR,
    input  wire [15:0] A_BIST_DIN,
    input  wire [15:0] A_BIST_BM
);
endmodule

(* blackbox *)
module RM_IHPSG13_1P_512x16_c2_bm_bist (
`ifndef VERILATOR
`ifdef USE_POWER_PINS
    inout  wire VDD,
    inout  wire VDDARRAY,
    inout  wire VSS,
`endif
`endif
    input  wire        A_CLK,
    input  wire        A_MEN,
    input  wire        A_WEN,
    input  wire        A_REN,
    input  wire [8:0]  A_ADDR,
    input  wire [15:0] A_DIN,
    input  wire        A_DLY,
    output wire [15:0] A_DOUT,
    input  wire [15:0] A_BM,
    input  wire        A_BIST_CLK,
    input  wire        A_BIST_EN,
    input  wire        A_BIST_MEN,
    input  wire        A_BIST_WEN,
    input  wire        A_BIST_REN,
    input  wire [8:0]  A_BIST_ADDR,
    input  wire [15:0] A_BIST_DIN,
    input  wire [15:0] A_BIST_BM
);
endmodule

(* blackbox *)
module RM_IHPSG13_1P_512x32_c2_bm_bist (
`ifndef VERILATOR
`ifdef USE_POWER_PINS
    inout  wire VDD,
    inout  wire VDDARRAY,
    inout  wire VSS,
`endif
`endif
    input  wire        A_CLK,
    input  wire        A_MEN,
    input  wire        A_WEN,
    input  wire        A_REN,
    input  wire [8:0]  A_ADDR,
    input  wire [31:0] A_DIN,
    input  wire        A_DLY,
    output wire [31:0] A_DOUT,
    input  wire [31:0] A_BM,
    input  wire        A_BIST_CLK,
    input  wire        A_BIST_EN,
    input  wire        A_BIST_MEN,
    input  wire        A_BIST_WEN,
    input  wire        A_BIST_REN,
    input  wire [8:0]  A_BIST_ADDR,
    input  wire [31:0] A_BIST_DIN,
    input  wire [31:0] A_BIST_BM
);
endmodule

/* verilator lint_on DECLFILENAME */
/* verilator lint_on UNDRIVEN */
/* verilator lint_on UNUSEDSIGNAL */
