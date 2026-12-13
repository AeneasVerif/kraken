// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Mixed-Signal Digital Control & 1b Sigma-Delta Modulator DUT (`xspice_mixed_dut.v`)
// Exercised by `test_xspice_rollback.c` and live `ngspice-47` XSPICE `d_cosim`.

`default_nettype none

module xspice_mixed_dut (
    input  wire        clk,
    input  wire        samp_clk_n,
    input  wire        rst_n,
    input  wire        comp_thresh,
    input  wire [3:0]  trim,
    output wire        dac_1b_out,
    output wire [7:0]  crossing_cnt,
    output wire [7:0]  neg_sample_mon
);
    reg        dac_reg;
    reg [7:0]  cnt_reg;
    reg [7:0]  lfsr_mix;
    reg [7:0]  neg_samp_reg;

    // Posedge `clk` domain: 1-bit Sigma-Delta DAC latch + threshold accumulator
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            dac_reg  <= 1'b0;
            cnt_reg  <= 8'h00;
            lfsr_mix <= 8'hA5; // Non-zero async reset preset
        end else begin
            // Drive DAC low when V_cap >= V_th (`comp_thresh == 1`), high when < V_th
            dac_reg  <= ~comp_thresh;
            cnt_reg  <= cnt_reg + {4'd0, trim} + {7'd0, comp_thresh};
            lfsr_mix <= {lfsr_mix[6:0], lfsr_mix[7] ^ lfsr_mix[5] ^ comp_thresh};
        end
    end

    // Negedge `samp_clk_n` domain: falling-edge phase/state sampler
    always @(negedge samp_clk_n or negedge rst_n) begin
        if (!rst_n) begin
            neg_samp_reg <= 8'h3C;
        end else begin
            neg_samp_reg <= lfsr_mix ^ cnt_reg;
        end
    end

    assign dac_1b_out     = dac_reg;
    assign crossing_cnt   = cnt_reg;
    assign neg_sample_mon = neg_samp_reg;
endmodule
