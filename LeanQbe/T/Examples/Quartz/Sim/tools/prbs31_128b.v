// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// `128b` Parallel ITU-T O.150 PRBS-31 (`x^31 + x^28 + 1`) Streamer & Checker
// (`prbs31_128b.v`)
//
// Generates and verifies 128 bits per clock cycle using the exact 6-chunk
// word-level GF(2) recurrence (`unsigned _BitInt(128)` friendly — zero serial
// bit-blasted loops!).

`default_nettype none

module prbs31_128b (
    input  wire         clk,
    input  wire         rst_n,
    input  wire         enable,
    input  wire [127:0] err_inject_mask,
    output wire [127:0] tx_word_out,
    output wire [30:0]  tx_state_out,
    output wire [63:0]  total_bits_out,
    output wire [63:0]  error_words_out,
    output wire         locked_out
);
    // -------------------------------------------------------------------------
    // 1. 128-Bit Parallel PRBS-31 TX Generator (`G(x) = x^31 + x^28 + 1`)
    //    State `tx_st[30:0]` holds `b[-31 .. -1]` (`tx_st[0] = b[-31]`).
    // -------------------------------------------------------------------------
    reg [30:0] tx_st;

    wire [27:0] w_27_0    = tx_st[27:0]  ^ tx_st[30:3];
    wire [2:0]  w_30_28   = tx_st[30:28] ^ w_27_0[2:0];
    wire [30:0] w_30_0    = {w_30_28, w_27_0};
    wire [27:0] w_58_31   = w_30_0[27:0] ^ w_30_0[30:3];
    wire [58:0] w_58_0    = {w_58_31, w_30_0};
    wire [27:0] w_86_59   = w_58_0[55:28] ^ w_58_0[58:31];
    wire [86:0] w_86_0    = {w_86_59, w_58_0};
    wire [27:0] w_114_87  = w_86_0[83:56]  ^ w_86_0[86:59];
    wire [114:0] w_114_0  = {w_114_87, w_86_0};
    wire [12:0] w_127_115 = w_114_0[96:84] ^ w_114_0[99:87];

    wire [127:0] tx_prbs_word = {w_127_115, w_114_0};
    wire [30:0]  tx_st_next   = tx_prbs_word[127:97];

    reg [127:0] ch_word_reg;
    reg         ch_valid_reg;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            tx_st        <= 31'h7FF_FFFF; // Non-zero all-ones ITU-T O.150 seed
            ch_word_reg  <= 128'd0;
            ch_valid_reg <= 1'b0;
        end else if (enable) begin
            tx_st        <= tx_st_next;
            ch_word_reg  <= tx_prbs_word ^ err_inject_mask;
            ch_valid_reg <= 1'b1;
        end
    end

    // -------------------------------------------------------------------------
    // 2. 128-Bit Self-Synchronizing PRBS-31 RX Predictor & Error Checker
    // -------------------------------------------------------------------------
    reg [30:0] rx_st;
    reg        rx_locked;
    reg [63:0] total_bits;
    reg [63:0] error_words;

    wire [27:0] rw_27_0    = rx_st[27:0]  ^ rx_st[30:3];
    wire [2:0]  rw_30_28   = rx_st[30:28] ^ rw_27_0[2:0];
    wire [30:0] rw_30_0    = {rw_30_28, rw_27_0};
    wire [27:0] rw_58_31   = rw_30_0[27:0] ^ rw_30_0[30:3];
    wire [58:0] rw_58_0    = {rw_58_31, rw_30_0};
    wire [27:0] rw_86_59   = rw_58_0[55:28] ^ rw_58_0[58:31];
    wire [86:0] rw_86_0    = {rw_86_59, rw_58_0};
    wire [27:0] rw_114_87  = rw_86_0[83:56]  ^ rw_86_0[86:59];
    wire [114:0] rw_114_0  = {rw_114_87, rw_86_0};
    wire [12:0] rw_127_115 = rw_114_0[96:84] ^ rw_114_0[99:87];

    wire [127:0] rx_expect_word = {rw_127_115, rw_114_0};
    wire [127:0] err_diff       = ch_word_reg ^ rx_expect_word;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            rx_st       <= 31'd0;
            rx_locked   <= 1'b0;
            total_bits  <= 64'd0;
            error_words <= 64'd0;
        end else if (enable && ch_valid_reg) begin
            rx_st <= ch_word_reg[127:97];
            if (!rx_locked) begin
                rx_locked <= 1'b1;
            end else begin
                total_bits <= total_bits + 64'd128;
                if (err_diff != 128'd0) begin
                    error_words <= error_words + 64'd1;
                end
            end
        end
    end

    assign tx_word_out     = ch_word_reg;
    assign tx_state_out    = tx_st;
    assign total_bits_out  = total_bits;
    assign error_words_out = error_words;
    assign locked_out      = rx_locked;
endmodule
