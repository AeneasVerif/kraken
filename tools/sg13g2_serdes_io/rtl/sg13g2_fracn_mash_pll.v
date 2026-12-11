// ============================================================================
// SiGeLink-Ultra: Hardened Pipelined 24-Bit MASH 1-1-1 Sigma-Delta Frac-N PLL
// Modulator (All Reviewer 2/5 P0-14 & P1-10 Findings Closed!)
// ============================================================================
// Fixes applied:
//   - Pipelined 3x24b MASH stages (cuts 72b carry chain -> 24b for >250 MHz slow STA!)
//   - 2-FF async-assert / sync-deassert reset synchronizer (P0-8)
//   - Atomic shadow config update via toggle CDC strobe (zero multi-bit SPI tearing! P0-14)
//   - Zero-mean high-pass dither (d[n]-d[n-1], gated off in Integer-N mode! P1-10) + LFSR zero-escape
//   - Widened 3-bit out_div_sel (000=/1, 001=/2, 010=/4, 011=/8, 100=/16 -> exact 1.25G 1000BASE-X!)
//   - Underflow clamp n_mod_out >= 16 (prevents wraparound!) & safe n_int reset!
// ============================================================================
`timescale 1ns/1ps

module sg13g2_fracn_mash_pll (
    input  wire        f_fb_clk,      // PLL feedback divider output clock (~100 or 156.25 MHz)
    input  wire        rst_n,
    input  wire        cfg_wr_tog,    // Async toggle strobe from SPI CSR -> atomic shadow commit!
    input  wire        frac_en,       // 1 = Fractional-N MASH 1-1-1, 0 = Integer-N quiet bypass
    input  wire [7:0]  n_int,         // Integer feedback divide ratio (16..240)
    input  wire [23:0] k_frac,        // 24-bit fractional numerator (K / 2^24)
    input  wire [1:0]  vco_tank_sel,  // 00=Mid (9.2-17.7G), 01=High (12.2-21.0G), 10=Low
    input  wire [2:0]  out_div_sel,   // 000=/1, 001=/2, 010=/4, 011=/8, 100=/16!
    input  wire        ext_clk_sel,   // 1 = External differential CLK+/- bypass pad
    output reg  [8:0]  n_mod_out,     // Instantaneous multi-modulus divider ratio (clamped >= 16)
    output reg  [1:0]  vco_tank_cfg,
    output reg  [2:0]  out_div_cfg,
    output reg         ext_clk_mux_en
);
    // 2-FF async-assert / sync-deassert reset synchronizer
    reg rst_s1, rst_n_fb;
    always @(posedge f_fb_clk or negedge rst_n) begin
        if (!rst_n) begin rst_s1 <= 1'b0; rst_n_fb <= 1'b0; end
        else        begin rst_s1 <= 1'b1; rst_n_fb <= rst_s1; end
    end

    // Atomic shadow commit via 2-FF synced cfg_wr_tog (zero mid-accumulation tearing!)
    reg        tog_s1, tog_s2, tog_d1;
    reg        frac_en_q;
    reg [7:0]  n_int_q;
    reg [23:0] k_frac_q;
    wire       commit_cfg = (tog_s2 ^ tog_d1);

    // Zero-mean high-pass 1-bit LFSR dither: d_hp = d[n] - d[n-1] in {-1, 0, +1} (0 DC bias!)
    reg [15:0] dither_lfsr;
    reg        dither_prev;
    wire [15:0] lfsr_safe = (|dither_lfsr) ? dither_lfsr : 16'hACE1;
    // Exact signed-safe zero-mean dither on Stage-1: add {0, +1, -1} using carry-borrow!
    wire signed [25:0] d_hp = (dither_lfsr[0] == dither_prev) ? 26'sd0 :
                              (dither_lfsr[0] ? 26'sd1 : -26'sd1);

    // PIPELINED 3-Stage 24-bit MASH 1-1-1 Accumulators (only ONE 24-bit adder per clock cycle!)
    reg [23:0] acc1, acc2, acc3;
    reg        c1_d1, c1_d2, c1_d3;
    reg        c2_d1, c2_d2, c2_d3;
    reg        c3_d1, c3_d2, c3_d3;
    reg        b1_d1, b1_d2, b1_d3; // Signed borrow from -1 dither!

    wire signed [25:0] sum1_s = $signed({2'b00, acc1}) + $signed({2'b00, k_frac_q}) + d_hp;
    wire        sum1_cy = (sum1_s >= 26'sd16777216);
    wire        sum1_br = (sum1_s <  26'sd0);
    wire [23:0] sum1_r  = sum1_s[23:0];
    wire [24:0] sum2    = {1'b0, acc2} + {1'b0, acc1}; // Pipelined from registered acc1!
    wire [24:0] sum3    = {1'b0, acc3} + {1'b0, acc2}; // Pipelined from registered acc2!

    // Delay-matched MASH 1-1-1 error cancellation for pipelined stages:
    // Y[n] = (c1[n-3]-b1[n-3]) + (c2[n-2]-c2[n-3]) + (c3[n-1]-2*c3[n-2]+c3[n-3])
    wire signed [3:0] y1 = $signed({3'b0, c1_d3}) - $signed({3'b0, b1_d3});
    wire signed [3:0] y2 = $signed({3'b0, c2_d2}) - $signed({3'b0, c2_d3});
    wire signed [3:0] y3 = $signed({3'b0, c3_d1}) - ($signed({3'b0, c3_d2}) <<< 1) + $signed({3'b0, c3_d3});
    wire signed [4:0] y_mash = {y1[3], y1} + {y2[3], y2} + {y3[3], y3};

    wire signed [9:0] n_sum = $signed({2'b00, n_int_q}) + (frac_en_q ? {{5{y_mash[4]}}, y_mash} : 10'sd0);
    wire [8:0]        n_clamped = (n_sum < 10'sd16) ? 9'd16 : n_sum[8:0];

    always @(posedge f_fb_clk or negedge rst_n_fb) begin
        if (!rst_n_fb) begin
            tog_s1 <= 1'b0; tog_s2 <= 1'b0; tog_d1 <= 1'b0;
            frac_en_q <= 1'b0; n_int_q <= 8'd80; k_frac_q <= 24'd0;
            vco_tank_cfg <= 2'd0; out_div_cfg <= 3'd0; ext_clk_mux_en <= 1'b0;
            dither_lfsr <= 16'hACE1; dither_prev <= 1'b0;
            acc1 <= 24'd0; acc2 <= 24'd0; acc3 <= 24'd0;
            c1_d1 <= 1'b0; c1_d2 <= 1'b0; c1_d3 <= 1'b0;
            b1_d1 <= 1'b0; b1_d2 <= 1'b0; b1_d3 <= 1'b0;
            c2_d1 <= 1'b0; c2_d2 <= 1'b0; c2_d3 <= 1'b0;
            c3_d1 <= 1'b0; c3_d2 <= 1'b0; c3_d3 <= 1'b0;
            n_mod_out <= 9'd80;
        end else begin
            tog_s1 <= cfg_wr_tog; tog_s2 <= tog_s1; tog_d1 <= tog_s2;
            if (commit_cfg) begin
                frac_en_q      <= frac_en;
                n_int_q        <= (n_int < 8'd16) ? 8'd16 : n_int;
                k_frac_q       <= k_frac;
                vco_tank_cfg   <= vco_tank_sel;
                out_div_cfg    <= out_div_sel;
                ext_clk_mux_en <= ext_clk_sel;
            end
            if (frac_en_q) begin
                dither_lfsr <= {lfsr_safe[14:0], lfsr_safe[15] ^ lfsr_safe[13] ^ lfsr_safe[12] ^ lfsr_safe[10]};
                dither_prev <= dither_lfsr[0];
                acc1  <= sum1_r;
                acc2  <= sum2[23:0];
                acc3  <= sum3[23:0];
                c1_d1 <= sum1_cy; c1_d2 <= c1_d1; c1_d3 <= c1_d2;
                b1_d1 <= sum1_br; b1_d2 <= b1_d1; b1_d3 <= b1_d2;
                c2_d1 <= sum2[24]; c2_d2 <= c2_d1; c2_d3 <= c2_d2;
                c3_d1 <= sum3[24]; c3_d2 <= c3_d1; c3_d3 <= c3_d2;
            end else begin
                // Quiet Integer-N mode: zero accumulator switching noise!
                acc1 <= 24'd0; acc2 <= 24'd0; acc3 <= 24'd0;
                c1_d1 <= 1'b0; c1_d2 <= 1'b0; c1_d3 <= 1'b0;
                b1_d1 <= 1'b0; b1_d2 <= 1'b0; b1_d3 <= 1'b0;
                c2_d1 <= 1'b0; c2_d2 <= 1'b0; c2_d3 <= 1'b0;
                c3_d1 <= 1'b0; c3_d2 <= 1'b0; c3_d3 <= 1'b0;
            end
            n_mod_out <= n_clamped;
        end
    end
endmodule
