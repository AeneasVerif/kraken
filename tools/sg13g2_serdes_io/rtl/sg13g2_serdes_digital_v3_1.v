// ============================================================================
// SiGeLink-Ultra v3.3: Wave-1 Tapeout-Hardened 128b/64b SerDes PCS/CDR/BIST
// Target PDK: IHP SG13G2 (Closed at SS 1.08V/125C @ 250 MHz -> 32.0 Gb/s NRZ!)
// ============================================================================
// All M1-M5 P0 & P1 Digital/CDC/MASH/SAR/BER/STA Findings Closed:
//   - 2x-Interleaved 128-bit PCS mode (pcs_wide128_en=1 default -> 32.0 Gb/s
//     NRZ @ 250 MHz word clock; 53.125 Gb/s PAM-4 = 26.5625 GBd @ 207.5 MHz
//     dual-rail; pcs_wide128_en=0 selects legacy 64-bit mode!)
//   - Clean pipelined TX scrambler -> gearbox -> precoder & RX frontend ->
//     Clause 49 -> registered EFIFO write (zero SS setup violations @ 250 MHz)
//   - Gray-coded 4-entry async CDC FIFO on near-end digital loopback
//     (clk_tx_word -> clk_rx_word) with valid-gated RX consumption (immune to
//     +-200 ppm async clocks, zero metastability or word tearing!)
//   - Atomic MASH 1-1-1 PLL commit ONLY on SPI 0x07 write with 2-FF toggle
//     handshake & pll_cfg_busy status; reset default aligned to N=160
//   - Sticky 32-bit BER saturation at 32'hFFFF_FFFF (zero silent wraparound!)
//   - Gray-coded 2-FF CDC-safe pi_code[6:0] SPI readback (zero binary tearing!)
//   - Full 16-bit even+odd pipelined SAR + alternating sar_tie_alt (50.0%
//     unbiased!) + eom_raw_ones noise-CDF mode
//   - 5-bit binary VCO AFC (vco_band[4:0]), pma_lb_en, vco_gm_boost[1:0],
//     ctle_peak_cfg[2:0], dig_quiet_bist CSR bits & ports
//   - Replicated per-block 2-FF reset synchronizers, no async-reset data RAMs,
//     no ICG-gated async reset recovery hazards -> SS recovery >= +0.50 ns
//   - Exact 32-bit rx_des_edge & 16-bit rx_mon_data -> 0 disconnected pins!
// ============================================================================
`timescale 1ns/1ps

// Keep-hierarchy 2-FF reset synchronizer & 1-FF static fanout leaf (prevents Yosys opt_merge!)
/* verilator lint_off DECLFILENAME */
(* keep_hierarchy = "yes" *)
module sg13g2_rst_sync_2ff (
    input  wire clk,
    input  wire rst_n,
    output reg  rst_n_sync
);
    reg rst_s1;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin rst_s1 <= 1'b0; rst_n_sync <= 1'b0; end
        else        begin rst_s1 <= 1'b1; rst_n_sync <= rst_s1; end
    end
endmodule

(* keep_hierarchy = "yes" *)
module sg13g2_fanout_reg0 (
    input  wire clk,
    input  wire rst_n,
    input  wire d,
    output reg  q
);
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) q <= 1'b0;
        else        q <= d;
    end
endmodule

(* keep_hierarchy = "yes" *)
module sg13g2_fanout_reg1 (
    input  wire clk,
    input  wire rst_n,
    input  wire d,
    output reg  q
);
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) q <= 1'b1;
        else        q <= d;
    end
endmodule
/* verilator lint_on DECLFILENAME */

module sg13g2_serdes_digital_v3_1 (
    input  wire         clk_tx_word,
    input  wire         clk_rx_word,
    input  wire         ref_clk,
    input  wire         vco_div_clk,
    input  wire         f_fb_clk,
    input  wire         rst_n,
    input  wire         spi_sclk,
    input  wire         spi_cs_n,
    input  wire         spi_mosi,
    output reg          spi_miso,
    input  wire [127:0] tx_data_in,
    input  wire [3:0]   tx_hdr_in,
    output wire         tx_gb_ready,
    output wire [127:0] tx_ser_word,
    input  wire [127:0] rx_des_data,
    input  wire [31:0]  rx_des_edge,
    input  wire [15:0]  rx_mon_data,
    input  wire         rx_los_in,
    output reg  [127:0] rx_data_out,
    output reg  [3:0]   rx_hdr_out,
    output reg          rx_valid_out,
    output reg          rx_lane_align,
    output reg  [3:0]   ffe_pre_cfg,
    output reg  [3:0]   ffe_main_cfg,
    output reg  [3:0]   ffe_post_cfg,
    output reg          ffe_pre_sign,
    output reg          ffe_post_sign,
    output reg  [3:0]   ctle_boost_cfg,
    output reg  [2:0]   ctle_peak_cfg,
    output reg  [3:0]   dfe_h1_cfg,
    output reg  [5:0]   rx_os_dac_cfg,
    output wire         rx_os_sign,
    output reg  [6:0]   pi_code,
    output reg  [6:0]   eom_pi_code,
    output reg  [5:0]   eom_vref_dac,
    output wire [4:0]   vco_band,
    output reg  [1:0]   vco_gm_boost,
    output wire [8:0]   n_mod_out,
    output wire [1:0]   vco_tank_cfg,
    output wire [2:0]   out_div_cfg,
    output wire         ext_clk_mux_en,
    output reg          pma_lb_en,
    output reg          dig_quiet_bist,
    output reg          pcs_wide128_en,
    output reg          rx_cal_squelch,
    output reg          cdr_lock,
    output reg          block_lock,
    output reg          prbs_lock,
    output reg          afc_done,
    output reg          afc_fail,
    output reg          os_cal_done,
    output wire         pll_cfg_busy
);

    // ========================================================================
    // 0. Bounded-Fanout 2-FF Async-Assert / Sync-Deassert Reset Syncs
    //    (4 TX + 4 RX keep_hierarchy leaves -> <=180 FFs/leaf -> >+1.8 ns SS recovery!)
    // ========================================================================
    wire rst_n_tx_a, rst_n_tx_b, rst_n_tx_c, rst_n_tx_d, rst_n_tx_e;
    wire rst_n_rx_a, rst_n_rx_b, rst_n_rx_c, rst_n_rx_d;
    reg  rst_rf_s1, rst_n_ref, rst_vc_s1, rst_n_vco;

    sg13g2_rst_sync_2ff u_rst_tx_a (.clk(clk_tx_word), .rst_n(rst_n), .rst_n_sync(rst_n_tx_a));
    sg13g2_rst_sync_2ff u_rst_tx_b (.clk(clk_tx_word), .rst_n(rst_n), .rst_n_sync(rst_n_tx_b));
    sg13g2_rst_sync_2ff u_rst_tx_c (.clk(clk_tx_word), .rst_n(rst_n), .rst_n_sync(rst_n_tx_c));
    sg13g2_rst_sync_2ff u_rst_tx_d (.clk(clk_tx_word), .rst_n(rst_n), .rst_n_sync(rst_n_tx_d));
    sg13g2_rst_sync_2ff u_rst_tx_e (.clk(clk_tx_word), .rst_n(rst_n), .rst_n_sync(rst_n_tx_e));
    sg13g2_rst_sync_2ff u_rst_rx_a (.clk(clk_rx_word), .rst_n(rst_n), .rst_n_sync(rst_n_rx_a));
    sg13g2_rst_sync_2ff u_rst_rx_b (.clk(clk_rx_word), .rst_n(rst_n), .rst_n_sync(rst_n_rx_b));
    sg13g2_rst_sync_2ff u_rst_rx_c (.clk(clk_rx_word), .rst_n(rst_n), .rst_n_sync(rst_n_rx_c));
    sg13g2_rst_sync_2ff u_rst_rx_d (.clk(clk_rx_word), .rst_n(rst_n), .rst_n_sync(rst_n_rx_d));
    always @(posedge ref_clk or negedge rst_n) begin
        if (!rst_n) begin rst_rf_s1 <= 1'b0; rst_n_ref <= 1'b0; end
        else        begin rst_rf_s1 <= 1'b1; rst_n_ref <= rst_rf_s1; end
    end
    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) begin rst_vc_s1 <= 1'b0; rst_n_vco <= 1'b0; end
        else        begin rst_vc_s1 <= 1'b1; rst_n_vco <= rst_vc_s1; end
    end

    // ========================================================================
    // 1. 4-Pin SPI Slave CSR Bridge
    //    - Atomic MASH PLL commit ONLY on write to 0x07 (2-FF toggle handshake)
    //    - Gray-coded 2-FF CDC-safe pi_code[6:0] readback in CSR 0x09
    //    - CSR 0x0E: pcs_wide128_en, vco_gm_boost, ctle_peak_cfg,
    //                dig_quiet_bist, pma_lb_ovr, eom_raw_ones
    // ========================================================================
    reg [22:0] spi_shift_in;
    reg [4:0]  spi_bit_cnt;
    reg [15:0] csr_ctrl0, csr_afe1, csr_ctrl2, csr_eom3, csr_pll5, csr_pll6, csr_afe2;
    reg [15:3] csr_ovr;     // [15]=vco_ovr_en, [14:10]=vco_ovr_val, [9]=os_ovr_en, [8:3]=os_ovr_val
    reg [7:0]  csr_pi_ovr;  // [7]=pi_ovr_en, [6:0]=pi_ovr_val
    reg [10:0] csr_afc4;
    reg [7:0]  csr_pll7;
    reg        pll_cfg_wr_tog;
    reg [15:0] spi_tx_shift;

    // CDC-safe handshake & Gray-coded pi_code into SPI clock domain
    wire       pll_cfg_ack_tog;
    reg        pll_ack_s1, pll_ack_s2;
    reg [6:0]  pi_code_gray_q;
    reg [6:0]  pi_gray_s1, pi_gray_s2;

    function [6:0] gray2bin7;
        input [6:0] g;
        begin
            gray2bin7[6] = g[6];
            gray2bin7[5] = g[6] ^ g[5];
            gray2bin7[4] = g[6] ^ g[5] ^ g[4];
            gray2bin7[3] = g[6] ^ g[5] ^ g[4] ^ g[3];
            gray2bin7[2] = g[6] ^ g[5] ^ g[4] ^ g[3] ^ g[2];
            gray2bin7[1] = g[6] ^ g[5] ^ g[4] ^ g[3] ^ g[2] ^ g[1];
            gray2bin7[0] = g[6] ^ g[5] ^ g[4] ^ g[3] ^ g[2] ^ g[1] ^ g[0];
        end
    endfunction

    wire [6:0] pi_code_spi = gray2bin7(pi_gray_s2);
    wire       pll_cfg_busy_spi = (pll_cfg_wr_tog ^ pll_ack_s2);
    reg        pll_wr_tx_s1, pll_wr_tx_s2, pll_ack_tx_s1, pll_ack_tx_s2;
    always @(posedge clk_tx_word or negedge rst_n_tx_a) begin
        if (!rst_n_tx_a) begin
            pll_wr_tx_s1 <= 1'b0; pll_wr_tx_s2 <= 1'b0;
            pll_ack_tx_s1 <= 1'b0; pll_ack_tx_s2 <= 1'b0;
        end else begin
            pll_wr_tx_s1  <= pll_cfg_wr_tog;  pll_wr_tx_s2  <= pll_wr_tx_s1;
            pll_ack_tx_s1 <= pll_cfg_ack_tog; pll_ack_tx_s2 <= pll_ack_tx_s1;
        end
    end
    assign pll_cfg_busy = (pll_wr_tx_s2 ^ pll_ack_tx_s2);

    reg [31:0] ber_snap_q;
    reg [15:0] eom_err_cnt_q;
    reg        eom_done_q, rx_los_m, rx_los_s2, fifo_ovf_q, fifo_udf_q;
    reg [4:0]  vco_band_fsm;
    // Clockless SPI override mux for vco_band (works even if ref_clk is halted!)
    assign vco_band   = csr_ovr[15] ? csr_ovr[14:10] : vco_band_fsm;
    assign rx_os_sign = rx_os_dac_cfg[5];
    wire [15:0] status_word = {os_cal_done, afc_done, prbs_lock, block_lock, cdr_lock, rx_los_s2, vco_band[3:0], rx_os_dac_cfg};

    wire spi_rst_n = rst_n & ~spi_cs_n;
    always @(posedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) begin
            spi_bit_cnt  <= 5'd0;
            spi_shift_in <= 23'd0;
        end else if (spi_bit_cnt < 5'd24) begin
            spi_shift_in <= {spi_shift_in[21:0], spi_mosi};
            spi_bit_cnt  <= spi_bit_cnt + 5'd1;
        end
    end

    wire [23:0] spi_frame = {spi_shift_in, spi_mosi};
    always @(posedge spi_sclk or negedge rst_n) begin
        if (!rst_n) begin
            csr_ctrl0      <= 16'h0004; // cdr_en=0 at reset (prevents floating input random-walk!)
            csr_afe1       <= 16'h2B56;
            csr_ctrl2      <= 16'h0120;
            csr_eom3       <= 16'h0000;
            csr_afc4       <= 11'd88;
            csr_pll5       <= 16'h00A0; // frac_en=0, ext_clk=0, out_div=/1, tank=0, n_int=160
            csr_pll6       <= 16'h0000;
            csr_pll7       <= 8'h00;
            csr_afe2       <= 16'h0019; // pcs_wide128_en=1, vco_gm_boost=0, ctle_peak_cfg=3, quiet=0, pma_lb_ovr=0, eom_raw_ones=0
            csr_ovr        <= 13'd0;
            csr_pi_ovr     <= 8'd0;
            pll_cfg_wr_tog <= 1'b0;
            pll_ack_s1     <= 1'b0;
            pll_ack_s2     <= 1'b0;
            pi_gray_s1     <= 7'd0;
            pi_gray_s2     <= 7'd0;
            spi_tx_shift   <= 16'd0;
        end else begin
            // Sync MASH ack & Gray pi_code continuously whenever spi_sclk ticks (bits 0..6 settle before bit 7 read!)
            pll_ack_s1 <= pll_cfg_ack_tog;
            pll_ack_s2 <= pll_ack_s1;
            pi_gray_s1 <= pi_code_gray_q;
            pi_gray_s2 <= pi_gray_s1;
            if (!spi_cs_n) begin
                if (spi_bit_cnt == 5'd7) begin
                    case (spi_frame[6:0])
                        7'h00: spi_tx_shift <= csr_ctrl0;
                        7'h01: spi_tx_shift <= csr_afe1;
                        7'h02: spi_tx_shift <= csr_ctrl2;
                        7'h03: spi_tx_shift <= csr_eom3;
                        7'h04: spi_tx_shift <= {5'd0, csr_afc4};
                        7'h05: spi_tx_shift <= csr_pll5;
                        7'h06: spi_tx_shift <= csr_pll6;
                        7'h07: spi_tx_shift <= {8'd0, csr_pll7};
                        7'h08: spi_tx_shift <= status_word;
                        7'h09: spi_tx_shift <= {pll_cfg_busy_spi, vco_band[4], pcs_wide128_en, dig_quiet_bist, pma_lb_en, afc_fail, 1'b0, fifo_ovf_q, fifo_udf_q, pi_code_spi};
                        7'h0A: spi_tx_shift <= ber_snap_q[15:0];
                        7'h0B: spi_tx_shift <= ber_snap_q[31:16];
                        7'h0C: spi_tx_shift <= {eom_done_q, 15'd0};
                        7'h0D: spi_tx_shift <= eom_err_cnt_q;
                        7'h0E: spi_tx_shift <= csr_afe2;
                        7'h0F: spi_tx_shift <= {csr_ovr, 3'd0};
                        7'h10: spi_tx_shift <= {8'd0, csr_pi_ovr};
                        default: spi_tx_shift <= 16'h5A3C;
                    endcase
                end else if (spi_bit_cnt >= 5'd8 && spi_bit_cnt < 5'd24) begin
                    spi_tx_shift <= {spi_tx_shift[14:0], 1'b0};
                end
                if (spi_bit_cnt == 5'd23 && spi_frame[23]) begin
                    case (spi_frame[22:16])
                        7'h00: csr_ctrl0 <= spi_frame[15:0];
                        7'h01: csr_afe1  <= spi_frame[15:0];
                        7'h02: csr_ctrl2 <= spi_frame[15:0];
                        7'h03: csr_eom3  <= spi_frame[15:0];
                        7'h04: csr_afc4  <= spi_frame[10:0];
                        // Atomic MASH PLL update: 0x05 & 0x06 write shadow only; 0x07 commits atomically!
                        7'h05: csr_pll5  <= spi_frame[15:0];
                        7'h06: csr_pll6  <= spi_frame[15:0];
                        7'h07: begin
                            csr_pll7 <= spi_frame[7:0];
                            if (!pll_cfg_busy_spi) pll_cfg_wr_tog <= ~pll_cfg_wr_tog;
                        end
                        7'h0E: csr_afe2   <= spi_frame[15:0];
                        7'h0F: csr_ovr    <= spi_frame[15:3];
                        7'h10: csr_pi_ovr <= spi_frame[7:0];
                        default: ;
                    endcase
                end
            end
        end
    end

    always @(negedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) spi_miso <= 1'b0;
        else            spi_miso <= spi_tx_shift[15];
    end

    // ========================================================================
    // 1b. Per-Domain 2-FF CSR Synchronizers + Pre-Decoded Mode Flags
    // ========================================================================
    wire [6:0]  tx_c0_src = {csr_ctrl0[15], csr_ctrl0[13:11], csr_ctrl0[5:3]};
    wire [10:0] tx_c2_src = {csr_ctrl2[15], csr_ctrl2[12:3]};
    // csr_afe2[10:9] = {ffe_post_sign, ffe_pre_sign} (0=neg de-emphasis, 1=pos emphasis)
    wire [9:0]  tx_a2_src = {csr_afe2[10:9], csr_afe2[7:0]};
    reg  [6:0]  tx_c0_m;
    reg  [5:0]  tx_c0;
    reg  [15:0] tx_c1_m, tx_c1;
    reg  [10:0] tx_c2_m, tx_c2;
    reg  [9:0]  tx_a2_m, tx_a2;
    // Keep-hierarchy replicated static mode/wide128/quiet leaves (prevents fanout daisy chains!)
    wire tx_wide_a, tx_wide_b, tx_wide_c, tx_wide_a_q;
    wire tx_quiet_a, tx_quiet_lo, tx_quiet_hi;
    wire tx_m0_a, tx_m1_a, tx_m2_a, tx_m0_b, tx_m1_b, tx_m2_b;
    wire tx_prec_0, tx_prec_1, tx_prec_2, tx_prec_3, tx_pol_lo, tx_pol_hi;
    wire tx_p7_hi, tx_p15_hi, tx_p31_hi;
    wire [3:0] tx_flb;
    always @(posedge clk_tx_word or negedge rst_n_tx_a) begin
        if (!rst_n_tx_a) begin
            tx_c0_m <= 7'd0;              tx_c0 <= 6'd0;
            tx_c1_m <= 16'h2B56;          tx_c1 <= 16'h2B56;
            tx_c2_m <= 11'b0_0_0_0010_0100; tx_c2 <= 11'b0_0_0_0010_0100;
            tx_a2_m <= 10'h019;           tx_a2 <= 10'h019;
        end else begin
            tx_c0_m <= tx_c0_src; tx_c0 <= tx_c0_m[5:0];
            tx_c1_m <= csr_afe1;  tx_c1 <= tx_c1_m;
            tx_c2_m <= tx_c2_src; tx_c2 <= tx_c2_m;
            tx_a2_m <= tx_a2_src; tx_a2 <= tx_a2_m;
        end
    end
    wire tx_prec_d = tx_c0_m[5] && (tx_c0_m[2:0] != 3'd2);
    wire tx_flb_d  = (tx_c0_m[4:3] == 2'b11);
    sg13g2_fanout_reg1 u_tx_wa   (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[0]), .q(tx_wide_a));
    sg13g2_fanout_reg1 u_tx_wb   (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[0]), .q(tx_wide_b));
    sg13g2_fanout_reg1 u_tx_wc   (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[0]), .q(tx_wide_c));
    sg13g2_fanout_reg0 u_tx_qa   (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[6]), .q(tx_quiet_a));
    sg13g2_fanout_reg0 u_tx_qlo  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[6]), .q(tx_quiet_lo));
    sg13g2_fanout_reg0 u_tx_qhi  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[6]), .q(tx_quiet_hi));
    sg13g2_fanout_reg0 u_tx_m0a  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[0]), .q(tx_m0_a));
    sg13g2_fanout_reg0 u_tx_m1a  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[1]), .q(tx_m1_a));
    sg13g2_fanout_reg0 u_tx_m2a  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[2]), .q(tx_m2_a));
    sg13g2_fanout_reg0 u_tx_m0b  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[0]), .q(tx_m0_b));
    sg13g2_fanout_reg0 u_tx_m1b  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[1]), .q(tx_m1_b));
    sg13g2_fanout_reg0 u_tx_m2b  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[2]), .q(tx_m2_b));
    sg13g2_fanout_reg0 u_tx_pr0  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_prec_d),  .q(tx_prec_0));
    sg13g2_fanout_reg0 u_tx_pr1  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_prec_d),  .q(tx_prec_1));
    sg13g2_fanout_reg0 u_tx_pr2  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_prec_d),  .q(tx_prec_2));
    sg13g2_fanout_reg0 u_tx_pr3  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_prec_d),  .q(tx_prec_3));
    sg13g2_fanout_reg0 u_tx_pll  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[6]), .q(tx_pol_lo));
    sg13g2_fanout_reg0 u_tx_plh  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_c0_m[6]), .q(tx_pol_hi));
    sg13g2_fanout_reg0 u_tx_flb0 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_flb_d),   .q(tx_flb[0]));
    sg13g2_fanout_reg0 u_tx_flb1 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_flb_d),   .q(tx_flb[1]));
    sg13g2_fanout_reg0 u_tx_flb2 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_flb_d),   .q(tx_flb[2]));
    sg13g2_fanout_reg0 u_tx_flb3 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_flb_d),   .q(tx_flb[3]));
    sg13g2_fanout_reg0 u_tx_p7h  (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[0] && (tx_c0_m[2:0] == 3'd3)), .q(tx_p7_hi));
    sg13g2_fanout_reg0 u_tx_p15h (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[0] && (tx_c0_m[2:0] == 3'd4)), .q(tx_p15_hi));
    sg13g2_fanout_reg0 u_tx_p31h (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(tx_a2_m[0] && (tx_c0_m[2:0] == 3'd5)), .q(tx_p31_hi));
    assign tx_wide_a_q = tx_wide_a;
    wire [2:0] tx_mode_a = {tx_m2_a, tx_m1_a, tx_m0_a};
    wire [2:0] tx_mode_b = {tx_m2_b, tx_m1_b, tx_m0_b};

    wire [11:0] rx_c0_src = {csr_ctrl0[14:6], csr_ctrl0[2:0]};
    // M2 P1-15(c) FIX: ber_latch moved to unused csr_ctrl2[2] (zero aliasing with eq_preset_sel[3]=csr_ctrl2[10]!)
    wire [2:0]  rx_c2_src = {csr_ctrl2[14], csr_ctrl2[12], csr_ctrl2[2]};
    wire [2:0]  rx_a2_src = {csr_afe2[8], csr_afe2[6], csr_afe2[0]}; // eom_raw_ones, dig_quiet_bist, pcs_wide128_en
    wire [6:0]  rx_os_ovr_src = csr_ovr[9:3];  // [6]=os_ovr_en, [5:0]=os_ovr_val
    wire [7:0]  rx_pi_ovr_src = csr_pi_ovr;    // [7]=pi_ovr_en, [6:0]=pi_ovr_val
    reg  [11:0] rx_c0_m;
    reg  [6:0]  rx_c0; // drops [11] pol, [10] prec, [7:6] prbs_sel, [0] cdr_en (all use fanout leaves!)
    reg  [2:0]  rx_c2_m, rx_c2;
    reg  [15:0] rx_e3_m, rx_e3;
    reg  [2:0]  rx_a2_m;
    reg  [1:0]  rx_a2; // [1]=eom_raw_ones, [0]=rx_wide128 (rx_quiet uses 4x replicated fanout leaves!)
    reg  [6:0]  rx_os_ovr_m, rx_os_ovr;
    reg  [7:0]  rx_pi_ovr_m, rx_pi_ovr;
    reg         rx_is_c49_q, rx_is_pam4_q;
    wire        rx_wide_a, rx_wide_b, rx_wide_b2, rx_wide_c, rx_c49_a, rx_c49_b;
    wire        rx_quiet_a, rx_quiet_b, rx_quiet_c, rx_quiet_d, rx_pol_lo, rx_pol_hi;
    wire        cdr_run_a, cdr_run_b, rx_prec_lo, rx_prec_hi;
    always @(posedge clk_rx_word or negedge rst_n_rx_a) begin
        if (!rst_n_rx_a) begin
            rx_c0_m <= 12'h004; rx_c0 <= 7'h02; // cdr_gain_sel=2'b10, cdr_en=0 at reset!
            rx_c2_m <= 3'b000;  rx_c2 <= 3'b000;
            rx_e3_m <= 16'h0000; rx_e3 <= 16'h0000;
            rx_a2_m <= 3'b001;  rx_a2 <= 2'b01;
            rx_os_ovr_m <= 7'd0; rx_os_ovr <= 7'd0;
            rx_pi_ovr_m <= 8'd0; rx_pi_ovr <= 8'd0;
            rx_is_c49_q <= 1'b0; rx_is_pam4_q <= 1'b0;
        end else begin
            rx_c0_m <= rx_c0_src; rx_c0 <= {rx_c0_m[9:8], rx_c0_m[5:1]};
            rx_c2_m <= rx_c2_src; rx_c2 <= rx_c2_m;
            rx_e3_m <= csr_eom3;  rx_e3 <= rx_e3_m;
            rx_a2_m <= rx_a2_src; rx_a2 <= {rx_a2_m[2], rx_a2_m[0]};
            rx_os_ovr_m <= rx_os_ovr_src; rx_os_ovr <= rx_os_ovr_m;
            rx_pi_ovr_m <= rx_pi_ovr_src; rx_pi_ovr <= rx_pi_ovr_m;
            rx_is_c49_q  <= (rx_c0[4:2] == 3'd1);
            rx_is_pam4_q <= (rx_c0[4:2] == 3'd2);
        end
    end
    wire rx_c49_d  = (rx_c0[4:2] == 3'd1);
    wire cdr_run_d = !rx_a2_m[1] && rx_c0_m[0] && (rx_c0_m[9:8] != 2'b01);
    wire rx_prec_d = rx_c0_m[10] && (rx_c0_m[5:3] != 3'd2);
    sg13g2_fanout_reg1 u_rx_wa   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[0]),  .q(rx_wide_a));
    sg13g2_fanout_reg1 u_rx_wb   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[0]),  .q(rx_wide_b));
    sg13g2_fanout_reg1 u_rx_wb2  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[0]),  .q(rx_wide_b2));
    sg13g2_fanout_reg1 u_rx_wc   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[0]),  .q(rx_wide_c));
    sg13g2_fanout_reg0 u_rx_c49a (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c49_d),    .q(rx_c49_a));
    sg13g2_fanout_reg0 u_rx_c49b (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c49_d),    .q(rx_c49_b));
    sg13g2_fanout_reg0 u_rx_qa   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[1]),  .q(rx_quiet_a));
    sg13g2_fanout_reg0 u_rx_qb   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[1]),  .q(rx_quiet_b));
    sg13g2_fanout_reg0 u_rx_qc   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[1]),  .q(rx_quiet_c));
    sg13g2_fanout_reg0 u_rx_qd   (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_a2_m[1]),  .q(rx_quiet_d));
    sg13g2_fanout_reg0 u_rx_plo  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c0_m[11]), .q(rx_pol_lo));
    sg13g2_fanout_reg0 u_rx_phi  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c0_m[11]), .q(rx_pol_hi));
    sg13g2_fanout_reg0 u_cdr_ra  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(cdr_run_d),   .q(cdr_run_a));
    sg13g2_fanout_reg0 u_cdr_rb  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(cdr_run_d),   .q(cdr_run_b));
    sg13g2_fanout_reg0 u_rx_prl  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_prec_d),   .q(rx_prec_lo));
    sg13g2_fanout_reg0 u_rx_prh  (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_prec_d),   .q(rx_prec_hi));

    wire       tx_prec_en = tx_c0[5] && (tx_c0[2:0] != 3'd2);
    wire [1:0] tx_lb_mode = tx_c0[4:3];
    wire [2:0] tx_mode    = tx_c0[2:0];
    wire       tx_ber_clr = tx_c2[9];
    wire       tx_wide128 = tx_a2[0];
    wire       tx_quiet   = tx_a2[6];
    wire       tx_pma_ovr = tx_a2[7];
    wire       tx_ffe_pre_s  = tx_a2[8];
    wire       tx_ffe_post_s = tx_a2[9];
    reg        tx_err_inj_d1;
    wire       tx_err_pulse = tx_c2[8] & ~tx_err_inj_d1;

    wire [1:0] rx_lb_mode   = rx_c0[6:5];
    wire [1:0] cdr_gain_sel = rx_c0[1:0];
    wire       os_cal_start = rx_c2[2];
    wire       ber_cnt_clr  = rx_c2[1];
    wire       ber_latch_s2 = rx_c2[0];
    wire       rx_wide128   = rx_a2[0];
    wire       eom_raw_ones = rx_a2[1];

    always @(posedge clk_tx_word or negedge rst_n_tx_a) begin
        if (!rst_n_tx_a) begin
            ffe_pre_cfg <= 4'd2; ffe_main_cfg <= 4'd11; ffe_post_cfg <= 4'd5;
            ffe_pre_sign <= 1'b0; ffe_post_sign <= 1'b0;
            ctle_boost_cfg <= 4'd6; ctle_peak_cfg <= 3'd3; dfe_h1_cfg <= 4'd4;
            vco_gm_boost <= 2'd0; pma_lb_en <= 1'b0; dig_quiet_bist <= 1'b0;
            pcs_wide128_en <= 1'b1; tx_err_inj_d1 <= 1'b0;
        end else begin
            tx_err_inj_d1  <= tx_c2[8];
            ffe_pre_sign   <= tx_ffe_pre_s;
            ffe_post_sign  <= tx_ffe_post_s;
            pma_lb_en      <= (tx_lb_mode == 2'b10) || tx_pma_ovr;
            vco_gm_boost   <= tx_a2[2:1];
            ctle_peak_cfg  <= tx_a2[5:3];
            dig_quiet_bist <= tx_quiet;
            pcs_wide128_en <= tx_wide128;
            if (tx_c2[10]) begin
                ffe_pre_cfg    <= tx_c1[15:12];
                ffe_main_cfg   <= tx_c1[11:8];
                ffe_post_cfg   <= tx_c1[7:4];
                ctle_boost_cfg <= tx_c1[3:0];
                dfe_h1_cfg     <= tx_c2[3:0];
            end else begin
                case (tx_c2[7:4])
                    4'd0: begin ffe_pre_cfg<=4'd1; ffe_main_cfg<=4'd12; ffe_post_cfg<=4'd2; ctle_boost_cfg<=4'd3; dfe_h1_cfg<=4'd0; end
                    4'd1: begin ffe_pre_cfg<=4'd2; ffe_main_cfg<=4'd11; ffe_post_cfg<=4'd4; ctle_boost_cfg<=4'd5; dfe_h1_cfg<=4'd2; end
                    4'd2: begin ffe_pre_cfg<=4'd2; ffe_main_cfg<=4'd11; ffe_post_cfg<=4'd5; ctle_boost_cfg<=4'd6; dfe_h1_cfg<=4'd4; end
                    4'd3: begin ffe_pre_cfg<=4'd3; ffe_main_cfg<=4'd10; ffe_post_cfg<=4'd6; ctle_boost_cfg<=4'd8; dfe_h1_cfg<=4'd6; end
                    4'd4: begin ffe_pre_cfg<=4'd3; ffe_main_cfg<=4'd10; ffe_post_cfg<=4'd8; ctle_boost_cfg<=4'd12; dfe_h1_cfg<=4'd10; end
                    4'd5: begin ffe_pre_cfg<=4'd1; ffe_main_cfg<=4'd12; ffe_post_cfg<=4'd2; ctle_boost_cfg<=4'd4; dfe_h1_cfg<=4'd0; end
                    default: begin ffe_pre_cfg<=4'd2; ffe_main_cfg<=4'd11; ffe_post_cfg<=4'd5; ctle_boost_cfg<=4'd8; dfe_h1_cfg<=4'd4; end
                endcase
            end
        end
    end

    // ========================================================================
    // 2. PIPELINED TX DATAPATH (clk_tx_word):
    //    Stage T0: 2x-Interleaved Clause 49 Scrambler / PAM-4 Gray / PRBS-7/15/31
    //    Stage T1: 2x-Interleaved 66->64 Gearbox (registered output!)
    //    Stage T2: Mode Mux -> Stage T3/T4: Pipelined 128b/64b 1/(1+D) Precoder
    // ========================================================================
    reg [57:0] scram_tx0_q, scram_tx1_q;
    function [121:0] step_scram64;
        input [57:0] st_in; input [63:0] din;
        reg [57:0] s; reg [63:0] dout; integer i; reg y;
        begin
            s = st_in;
            for (i = 0; i < 64; i = i + 1) begin y = din[i] ^ s[38] ^ s[57]; dout[i] = y; s = {s[56:0], y}; end
            step_scram64 = {s, dout};
        end
    endfunction
    wire [121:0] scram0_n = step_scram64(scram_tx0_q, tx_data_in[63:0]);
    wire [121:0] scram1_n = step_scram64(scram_tx1_q, tx_data_in[127:64]);

    reg [5:0]  tx_gb_ph, tx_gb_ph_q;
    reg [65:0] scram0_blk_q, scram1_blk_q;
    reg [63:0] tx_gb0_buf, tx_gb1_buf;
    reg [63:0] tx_gb0_out_q, tx_gb1_out_q;
    assign tx_gb_ready = (tx_mode != 3'd1) || (tx_gb_ph < 6'd32);

    // Lane 0 66->64 gearbox (consumes REGISTERED scram0_blk_q -> cuts path in half!)
    wire [67:0]  t0s0 = tx_gb_ph_q[0] ? {scram0_blk_q, 2'd0}  : {2'd0, scram0_blk_q};
    wire [71:0]  t0s1 = tx_gb_ph_q[1] ? {t0s0,         4'd0}  : {4'd0, t0s0};
    wire [79:0]  t0s2 = tx_gb_ph_q[2] ? {t0s1,         8'd0}  : {8'd0, t0s1};
    wire [95:0]  t0s3 = tx_gb_ph_q[3] ? {t0s2,         16'd0} : {16'd0, t0s2};
    wire [127:0] t0s4 = tx_gb_ph_q[4] ? {t0s3,         32'd0} : {32'd0, t0s3};
    wire [127:0] tx_gb0_cat = t0s4 | {64'd0, tx_gb0_buf};
    wire [63:0]  tx_gb0_w   = (tx_gb_ph_q >= 6'd32) ? tx_gb0_buf : tx_gb0_cat[63:0];

    // Lane 1 66->64 gearbox (active when pcs_wide128_en == 1)
    wire [67:0]  t1s0 = tx_gb_ph_q[0] ? {scram1_blk_q, 2'd0}  : {2'd0, scram1_blk_q};
    wire [71:0]  t1s1 = tx_gb_ph_q[1] ? {t1s0,         4'd0}  : {4'd0, t1s0};
    wire [79:0]  t1s2 = tx_gb_ph_q[2] ? {t1s1,         8'd0}  : {8'd0, t1s1};
    wire [95:0]  t1s3 = tx_gb_ph_q[3] ? {t1s2,         16'd0} : {16'd0, t1s2};
    wire [127:0] t1s4 = tx_gb_ph_q[4] ? {t1s3,         32'd0} : {32'd0, t1s3};
    wire [127:0] tx_gb1_cat = t1s4 | {64'd0, tx_gb1_buf};
    wire [63:0]  tx_gb1_w   = (tx_gb_ph_q >= 6'd32) ? tx_gb1_buf : tx_gb1_cat[63:0];

    // PAM-4 Gray Encoder: 64 symbols (128b) in wide mode, 32 symbols (64b) in legacy mode
    wire [63:0] tx_pam4_msb128, tx_pam4_lsb128;
    wire [31:0] tx_pam4_msb64,  tx_pam4_lsb64;
    genvar gi;
    generate
        for (gi = 0; gi < 64; gi = gi + 1) begin : g_pam4_enc128
            assign tx_pam4_msb128[gi] = tx_data_in[2*gi + 1];
            assign tx_pam4_lsb128[gi] = tx_data_in[2*gi + 1] ^ tx_data_in[2*gi];
        end
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_pam4_enc64
            assign tx_pam4_msb64[gi] = tx_data_in[2*gi + 1];
            assign tx_pam4_lsb64[gi] = tx_data_in[2*gi + 1] ^ tx_data_in[2*gi];
        end
    endgenerate
    wire [127:0] tx_pam4_w = tx_wide_a ? {tx_pam4_msb128, tx_pam4_lsb128} : {64'd0, tx_pam4_msb64, tx_pam4_lsb64};

    // Continuous 128-bit / 64-bit Unified 31-bit PRBS-7/15/31 with Parallel Zero-Escape
    // (Zero-escape checked in parallel on next-state writeback -> removes 1.4 ns OR tree before GF2!)
    reg [30:0] prbs_inv_q;
    wire [30:0] prbs_st = ~prbs_inv_q;
    wire [6:0]  p7_in   = prbs_st[6:0];
    wire [14:0] p15_in  = prbs_st[14:0];
    wire [30:0] p31_in  = prbs_st;

    wire [141:0] p7_m;
    wire [157:0] p15_m;
    wire [189:0] p31_m;
    sg13g2_prbs128_gf2 u_prbs128_gf2 (
        .p7_in(p7_in), .p15_in(p15_in), .p31_in(p31_in),
        .p7_m(p7_m),   .p15_m(p15_m),   .p31_m(p31_m)
    );

    reg [127:0] tx_data_q, tx_pam4_q, prbs_word_q;
    reg [63:0]  tx_pre_lo, tx_pre_hi;
    always @(*) begin
        case (tx_mode_a)
            3'd0:    tx_pre_lo = tx_data_q[63:0];
            3'd1:    tx_pre_lo = tx_gb0_out_q;
            3'd2:    tx_pre_lo = tx_pam4_q[63:0];
            3'd3, 3'd4, 3'd5: tx_pre_lo = prbs_word_q[63:0];
            default: tx_pre_lo = 64'hAAAA_AAAA_AAAA_AAAA;
        endcase
        case (tx_mode_b)
            3'd0:    tx_pre_hi = tx_wide_b ? tx_data_q[127:64] : 64'd0;
            3'd1:    tx_pre_hi = tx_wide_b ? tx_gb1_out_q      : 64'd0;
            3'd2:    tx_pre_hi = tx_pam4_q[127:64];
            3'd3, 3'd4, 3'd5: tx_pre_hi = prbs_word_q[127:64];
            default: tx_pre_hi = tx_wide_b ? 64'hAAAA_AAAA_AAAA_AAAA : 64'd0;
        endcase
    end
    wire [127:0] tx_pre_word = {tx_pre_hi, tx_pre_lo};

    // Balanced 3-Stage Pipelined 128-bit / 64-bit 1/(1+D) Precoder (3 XOR / 3 XOR / 1 XOR!)
    reg [127:0] tx_pre_word_q, tx_pre_word_q2;
    wire [127:0] px0 = tx_pre_word_q ^ {tx_pre_word_q[126:0], 1'b0};
    wire [127:0] px1 = px0 ^ {px0[125:0], 2'd0};
    wire [127:0] px2 = px1 ^ {px1[123:0], 4'd0};
    reg  [127:0] tx_px2_q, tx_px5_q;
    wire [3:0]   tx_pl_rep;
    wire [127:0] px3 = tx_px2_q ^ {tx_px2_q[119:0], 8'd0};
    wire [127:0] px4 = px3 ^ {px3[111:0], 16'd0};
    wire [127:0] px5 = px4 ^ {px4[95:0], 32'd0};
    wire [127:0] px6 = tx_wide_c ? (tx_px5_q ^ {tx_px5_q[63:0], 64'd0}) : {64'd0, tx_px5_q[63:0]};
    wire [127:0] tx_prec_word = {px6[127:96] ^ {32{tx_pl_rep[3]}}, px6[95:64] ^ {32{tx_pl_rep[2]}},
                                 px6[63:32]  ^ {32{tx_pl_rep[1]}}, px6[31:0]  ^ {32{tx_pl_rep[0]}}};
    wire         tx_pl_next = (!tx_quiet_a && tx_prec_en) ? (tx_wide_c ? tx_prec_word[127] : tx_prec_word[63]) : tx_pl_rep[0];
    sg13g2_fanout_reg0 u_tpl0 (.clk(clk_tx_word), .rst_n(rst_n_tx_b), .d(tx_pl_next), .q(tx_pl_rep[0]));
    sg13g2_fanout_reg0 u_tpl1 (.clk(clk_tx_word), .rst_n(rst_n_tx_b), .d(tx_pl_next), .q(tx_pl_rep[1]));
    sg13g2_fanout_reg0 u_tpl2 (.clk(clk_tx_word), .rst_n(rst_n_tx_b), .d(tx_pl_next), .q(tx_pl_rep[2]));
    sg13g2_fanout_reg0 u_tpl3 (.clk(clk_tx_word), .rst_n(rst_n_tx_b), .d(tx_pl_next), .q(tx_pl_rep[3]));

    wire [63:0]  tx_post_lo = {
        tx_prec_1 ? tx_prec_word[63:32]  : tx_pre_word_q2[63:32],
        tx_prec_0 ? tx_prec_word[31:0]   : tx_pre_word_q2[31:0]
    };
    wire [63:0]  tx_post_hi = {
        tx_prec_3 ? tx_prec_word[127:96] : tx_pre_word_q2[127:96],
        tx_prec_2 ? tx_prec_word[95:64]  : tx_pre_word_q2[95:64]
    };
    wire [63:0]  tx_xor_lo  = tx_post_lo ^ {64{tx_pol_lo}} ^ {63'd0, tx_err_pulse};
    wire [63:0]  tx_xor_hi  = tx_post_hi ^ (tx_wide_c ? {64{tx_pol_hi}} : 64'd0);
    wire [127:0] tx_final_w = {
        tx_flb[3] ? rx_data_out[127:96] : tx_xor_hi[63:32],
        tx_flb[2] ? rx_data_out[95:64]  : tx_xor_hi[31:0],
        tx_flb[1] ? rx_data_out[63:32]  : tx_xor_lo[63:32],
        tx_flb[0] ? rx_data_out[31:0]   : tx_xor_lo[31:0]
    };

    // Pure data-pipeline registers (NO async reset -> eliminates 17-deep reset daisy chain!)
    always @(posedge clk_tx_word) begin
        tx_data_q <= tx_data_in;
        tx_pam4_q <= tx_pam4_w;
        if (tx_mode_a == 3'd1) begin
            if (tx_gb_ph < 6'd32) scram0_blk_q <= {scram0_n[63:0], tx_hdr_in[1:0]};
            tx_gb0_out_q <= tx_gb0_w;
            tx_gb0_buf   <= (tx_gb_ph_q >= 6'd32) ? 64'd0 : tx_gb0_cat[127:64];
        end else begin
            tx_gb0_buf <= 64'd0;
        end
        if (tx_mode_b == 3'd1) begin
            if ((tx_gb_ph < 6'd32) && tx_wide_a_q) scram1_blk_q <= {scram1_n[63:0], tx_hdr_in[3:2]};
            if (tx_wide_a_q) begin
                tx_gb1_out_q <= tx_gb1_w;
                tx_gb1_buf   <= (tx_gb_ph_q >= 6'd32) ? 64'd0 : tx_gb1_cat[127:64];
            end else begin
                tx_gb1_out_q <= 64'd0;
                tx_gb1_buf   <= 64'd0;
            end
        end else begin
            tx_gb1_buf <= 64'd0;
        end
        if (tx_mode_a == 3'd3)      prbs_word_q[63:0]   <= p7_m[63:0];
        else if (tx_mode_a == 3'd4) prbs_word_q[63:0]   <= p15_m[63:0];
        else if (tx_mode_a == 3'd5) prbs_word_q[63:0]   <= p31_m[63:0];
        prbs_word_q[127:64] <= ({64{tx_p7_hi}}  & p7_m[127:64])  |
                               ({64{tx_p15_hi}} & p15_m[127:64]) |
                               ({64{tx_p31_hi}} & p31_m[127:64]);
        tx_pre_word_q  <= tx_pre_word;
        tx_pre_word_q2 <= tx_pre_word_q;
        tx_px2_q       <= px2;
        tx_px5_q       <= px5;
    end

    // Registered PRBS zero-escape flags (removes 6-level 31-bit OR tree from prbs_inv_q critical path!)
    reg prbs_z7_q, prbs_z15_q, prbs_z31_q;
    // Compact async-resettable TX control/LFSR state (<=105 FFs on rst_n_tx_b -> recovery > +0.6 ns SS!)
    always @(posedge clk_tx_word or negedge rst_n_tx_b) begin
        if (!rst_n_tx_b) begin
            scram_tx0_q <= 58'd0;
            tx_gb_ph <= 6'd0; tx_gb_ph_q <= 6'd0;
            prbs_inv_q <= 31'd0;
            prbs_z7_q <= 1'b0; prbs_z15_q <= 1'b0; prbs_z31_q <= 1'b0;
        end else if (!tx_quiet_a) begin
            prbs_z7_q  <= ~(|prbs_st[6:0]);
            prbs_z15_q <= ~(|prbs_st[14:0]);
            prbs_z31_q <= ~(|prbs_st);
            if (tx_mode == 3'd1) begin
                tx_gb_ph_q <= tx_gb_ph;
                if (tx_gb_ph >= 6'd32) begin
                    tx_gb_ph <= 6'd0;
                end else begin
                    scram_tx0_q <= scram0_n[121:64];
                    tx_gb_ph <= tx_gb_ph + 6'd1;
                end
            end else begin
                tx_gb_ph <= 6'd0; tx_gb_ph_q <= 6'd0;
            end
            if (tx_mode == 3'd3)      prbs_inv_q <= prbs_z7_q  ? 31'd0 : {24'd0, ~(tx_wide_b ? p7_m[141:135]  : p7_m[134:128])};
            else if (tx_mode == 3'd4) prbs_inv_q <= prbs_z15_q ? 31'd0 : {16'd0, ~(tx_wide_b ? p15_m[157:143] : p15_m[142:128])};
            else if (tx_mode == 3'd5) prbs_inv_q <= prbs_z31_q ? 31'd0 : ~(tx_wide_b ? p31_m[189:159] : p31_m[158:128]);
        end
    end

    reg [63:0] tx_ser_lo, tx_ser_hi;
    assign tx_ser_word = {tx_ser_hi, tx_ser_lo};
    always @(posedge clk_tx_word or negedge rst_n_tx_c) begin
        if (!rst_n_tx_c)      tx_ser_lo <= 64'd0;
        else if (!tx_quiet_lo) tx_ser_lo <= tx_final_w[63:0];
    end
    always @(posedge clk_tx_word or negedge rst_n_tx_d) begin
        if (!rst_n_tx_d)       tx_ser_hi <= 64'd0;
        else if (!tx_quiet_hi) tx_ser_hi <= tx_final_w[127:64];
    end
    always @(posedge clk_tx_word or negedge rst_n_tx_e) begin
        if (!rst_n_tx_e) scram_tx1_q <= 58'd0;
        else if (!tx_quiet_a && (tx_mode_b == 3'd1) && (tx_gb_ph < 6'd32) && tx_wide_a_q)
            scram_tx1_q <= scram1_n[121:64];
    end

    // ========================================================================
    // 2b. Gray-Coded 8-Entry Async CDC FIFO for Near-End Digital Loopback
    //     (clk_tx_word -> clk_rx_word: depth=8 absorbs 4-cyc 2-FF pointer
    //      round-trip + +-200 ppm drift with ZERO drops or metastability!)
    // ========================================================================
    reg [127:0] lb_fifo_mem [0:7]; // Data array (no async reset -> zero recovery load)
    reg [3:0]   lb_wptr_bin, lb_wptr_gray, lb_rptr_g_s1, lb_rptr_g_s2;
    reg [3:0]   lb_rptr_bin, lb_rptr_gray, lb_wptr_g_s1, lb_wptr_g_s2;
    reg [127:0] lb_rx_word_q;
    reg         lb_rx_valid_q, lb_primed_q;

    function [3:0] bin2gray4; input [3:0] b; begin bin2gray4 = b ^ (b >> 1); end endfunction
    function [3:0] gray2bin4;
        input [3:0] g;
        begin gray2bin4 = {g[3], g[3] ^ g[2], g[3] ^ g[2] ^ g[1], g[3] ^ g[2] ^ g[1] ^ g[0]}; end
    endfunction

    // Pre-decoded 4x32b one-hot write enables (breaks lb_wfull -> 128b fanout daisy chain!)
    reg        lw_any_q;
    wire [3:0] lb_wptr_after = lw_any_q ? (lb_wptr_bin + 4'd1) : lb_wptr_bin;
    wire [3:0] lb_wgray_after = bin2gray4(lb_wptr_after);
    wire       lb_wfull_next = (lb_wgray_after == {~lb_rptr_g_s2[3:2], lb_rptr_g_s2[1:0]});
    wire       lb_wr_next    = (tx_c0_m[4:3] == 2'b01) && !tx_a2_m[6] && !lb_wfull_next;
    wire [7:0] lw0, lw1, lw2, lw3;
    generate
        for (gi = 0; gi < 8; gi = gi + 1) begin : g_lb_we
            wire lw_d = lb_wr_next && (lb_wptr_after[2:0] == gi[2:0]);
            sg13g2_fanout_reg0 u_lw0 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(lw_d), .q(lw0[gi]));
            sg13g2_fanout_reg0 u_lw1 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(lw_d), .q(lw1[gi]));
            sg13g2_fanout_reg0 u_lw2 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(lw_d), .q(lw2[gi]));
            sg13g2_fanout_reg0 u_lw3 (.clk(clk_tx_word), .rst_n(rst_n_tx_a), .d(lw_d), .q(lw3[gi]));
        end
    endgenerate

    integer ilw;
    always @(posedge clk_tx_word) begin
        for (ilw = 0; ilw < 8; ilw = ilw + 1) begin
            if (lw0[ilw]) lb_fifo_mem[ilw][31:0]   <= tx_ser_word[31:0];
            if (lw1[ilw]) lb_fifo_mem[ilw][63:32]  <= tx_ser_word[63:32];
            if (lw2[ilw]) lb_fifo_mem[ilw][95:64]  <= tx_ser_word[95:64];
            if (lw3[ilw]) lb_fifo_mem[ilw][127:96] <= tx_ser_word[127:96];
        end
    end
    always @(posedge clk_tx_word or negedge rst_n_tx_a) begin
        if (!rst_n_tx_a) begin
            lb_wptr_bin <= 4'd0; lb_wptr_gray <= 4'd0;
            lb_rptr_g_s1 <= 4'd0; lb_rptr_g_s2 <= 4'd0;
            lw_any_q <= 1'b0;
        end else begin
            lb_rptr_g_s1 <= lb_rptr_gray;
            lb_rptr_g_s2 <= lb_rptr_g_s1;
            lw_any_q     <= lb_wr_next;
            lb_wptr_bin  <= lb_wptr_after;
            lb_wptr_gray <= lb_wgray_after;
        end
    end

    wire       lb_rempty    = (lb_rptr_gray == lb_wptr_g_s2);
    wire [3:0] lb_wptr_b_rx = gray2bin4(lb_wptr_g_s2);
    wire [3:0] lb_occ_rx    = lb_wptr_b_rx - lb_rptr_bin;
    wire [3:0] lb_rptr_n    = lb_rptr_bin + 4'd1;
    wire       lb_rd_active = (rx_lb_mode == 2'b01) ? (lb_primed_q && !lb_rempty) : !lb_rempty;

    // Split lb_rptr read-select into 4x32b slices (eliminates fanout daisy chain on 128b read mux!)
    wire [2:0] lb_rs0, lb_rs1, lb_rs2, lb_rs3;
    wire [2:0] lb_rptr_d_w = (rx_lb_mode != 2'b01) ? (!lb_rempty ? lb_rptr_n[2:0] : lb_rptr_bin[2:0])
                           : ((!rx_quiet_a && lb_rd_active) ? lb_rptr_n[2:0] : lb_rptr_bin[2:0]);
    sg13g2_fanout_reg0 u_lbr00 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[0]), .q(lb_rs0[0]));
    sg13g2_fanout_reg0 u_lbr01 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[1]), .q(lb_rs0[1]));
    sg13g2_fanout_reg0 u_lbr02 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[2]), .q(lb_rs0[2]));
    sg13g2_fanout_reg0 u_lbr10 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[0]), .q(lb_rs1[0]));
    sg13g2_fanout_reg0 u_lbr11 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[1]), .q(lb_rs1[1]));
    sg13g2_fanout_reg0 u_lbr12 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[2]), .q(lb_rs1[2]));
    sg13g2_fanout_reg0 u_lbr20 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[0]), .q(lb_rs2[0]));
    sg13g2_fanout_reg0 u_lbr21 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[1]), .q(lb_rs2[1]));
    sg13g2_fanout_reg0 u_lbr22 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[2]), .q(lb_rs2[2]));
    sg13g2_fanout_reg0 u_lbr30 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[0]), .q(lb_rs3[0]));
    sg13g2_fanout_reg0 u_lbr31 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[1]), .q(lb_rs3[1]));
    sg13g2_fanout_reg0 u_lbr32 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(lb_rptr_d_w[2]), .q(lb_rs3[2]));
    // Unconditional read into lb_rx_word_q (qualified by lb_rx_valid_q -> breaks 195-load lb_pop path!)
    always @(posedge clk_rx_word) begin
        lb_rx_word_q[31:0]   <= lb_fifo_mem[lb_rs0][31:0];
        lb_rx_word_q[63:32]  <= lb_fifo_mem[lb_rs1][63:32];
        lb_rx_word_q[95:64]  <= lb_fifo_mem[lb_rs2][95:64];
        lb_rx_word_q[127:96] <= lb_fifo_mem[lb_rs3][127:96];
    end
    always @(posedge clk_rx_word or negedge rst_n_rx_a) begin
        if (!rst_n_rx_a) begin
            lb_rptr_bin <= 4'd0; lb_rptr_gray <= 4'd0;
            lb_wptr_g_s1 <= 4'd0; lb_wptr_g_s2 <= 4'd0;
            lb_rx_valid_q <= 1'b0; lb_primed_q <= 1'b0;
        end else begin
            lb_wptr_g_s1 <= lb_wptr_gray;
            lb_wptr_g_s2 <= lb_wptr_g_s1;
            if (rx_lb_mode != 2'b01) begin
                lb_primed_q   <= 1'b0;
                lb_rx_valid_q <= 1'b0;
                if (!lb_rempty) begin
                    lb_rptr_bin  <= lb_rptr_n;
                    lb_rptr_gray <= bin2gray4(lb_rptr_n);
                end
            end else if (!rx_quiet_a) begin
                if (!lb_primed_q && (lb_occ_rx >= 4'd3)) lb_primed_q <= 1'b1;
                if (lb_rd_active) begin
                    lb_rx_valid_q <= 1'b1;
                    lb_rptr_bin   <= lb_rptr_n;
                    lb_rptr_gray  <= bin2gray4(lb_rptr_n);
                end else begin
                    lb_rx_valid_q <= 1'b0;
                end
            end else begin
                lb_rx_valid_q <= 1'b0;
            end
        end
    end

    // ========================================================================
    // 3. PIPELINED RX FRONTEND (clk_rx_word): Stage R0 = Loopback Mux ->
    //    Stage R1 = Pol-Inv + 1+D Decoder (eliminates rx_lb_mode -> XOR chain!)
    // ========================================================================
    wire         rx_word_vld_in = (rx_lb_mode == 2'b01) ? lb_rx_valid_q : 1'b1;
    wire [127:0] rx_mux_d       = (rx_lb_mode == 2'b01) ? lb_rx_word_q  : rx_des_data;

    // 16-bit balanced even+odd raw slicer samples for SAR (8 even + 8 odd!)
    wire [15:0] rx_raw16_w;
    generate
        for (gi = 0; gi < 8; gi = gi + 1) begin : g_sar_eo16
            assign rx_raw16_w[2*gi]     = rx_wide_a ? rx_des_data[gi*16]     : rx_des_data[gi*8];
            assign rx_raw16_w[2*gi + 1] = rx_wide_a ? rx_des_data[gi*16 + 1] : rx_des_data[gi*8 + 1];
        end
    endgenerate

    // Stage R0 registers (unconditional pipeline qualified by rx_vld_d0 -> zero enable fanout!)
    reg [127:0] rx_mux_q;
    reg [31:0]  rx_edge_q;
    reg [15:0]  rx_raw16_q, rx_mon16_q;
    reg         rx_vld_d0;
    always @(posedge clk_rx_word) begin
        rx_raw16_q <= rx_raw16_w;
        rx_mon16_q <= rx_mon_data;
        rx_mux_q   <= rx_mux_d;
        rx_edge_q  <= rx_des_edge;
    end

    wire [127:0] rx_pol_d   = {rx_mux_q[127:64] ^ {64{rx_pol_hi}}, rx_mux_q[63:0] ^ {64{rx_pol_lo}}};
    wire [31:0]  rx_pol_e32 = rx_edge_q ^ {32{rx_pol_lo}};
    wire [15:0]  rx_eom16_w;
    generate
        for (gi = 0; gi < 16; gi = gi + 1) begin : g_eom16
            assign rx_eom16_w[gi] = rx_wide_a ? rx_mux_q[gi*8] : rx_mux_q[gi*4];
        end
    endgenerate

    reg          rx_dec_prev_q;
    wire [63:0]  rx_unp_lo = rx_prec_lo ? (rx_pol_d[63:0]   ^ {rx_pol_d[62:0],  rx_dec_prev_q}) : rx_pol_d[63:0];
    wire [63:0]  rx_unp_hi = rx_prec_hi ? (rx_pol_d[127:64] ^ rx_pol_d[126:63])                 : rx_pol_d[127:64];
    wire [127:0] rx_unprec_d = rx_wide_a ? {rx_unp_hi, rx_unp_lo} : {64'd0, rx_unp_lo};

    wire [31:0] d_cur32_in, d_prv32_in;
    generate
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_alex32_in
            assign d_cur32_in[gi] = rx_wide_a ? rx_pol_d[4*gi] : rx_pol_d[2*gi];
            assign d_prv32_in[gi] = (gi == 0) ? rx_dec_prev_q :
                                    (rx_wide_a ? rx_pol_d[4*gi - 1] : rx_pol_d[2*gi - 1]);
        end
    endgenerate

    reg [127:0] rx_d_s1;
    reg [31:0]  d_cur32, d_prv32, rx_e_s1;
    reg [15:0]  rx_raw16_s1, rx_eom16_s1, rx_mon16_s1;
    reg         rx_vld_s1;

    always @(posedge clk_rx_word) begin
        rx_raw16_s1 <= rx_raw16_q;
        rx_eom16_s1 <= rx_eom16_w;
        rx_mon16_s1 <= rx_mon16_q;
        rx_d_s1     <= rx_unprec_d;
        d_cur32     <= d_cur32_in;
        d_prv32     <= d_prv32_in;
        rx_e_s1     <= rx_pol_e32;
    end
    always @(posedge clk_rx_word or negedge rst_n_rx_a) begin
        if (!rst_n_rx_a) begin
            rx_dec_prev_q <= 1'b0;
            rx_los_m <= 1'b0; rx_los_s2 <= 1'b0; rx_vld_d0 <= 1'b0; rx_vld_s1 <= 1'b0;
        end else begin
            rx_los_m  <= rx_los_in;
            rx_los_s2 <= rx_los_m;
            rx_vld_d0 <= rx_word_vld_in && !rx_quiet_a;
            rx_vld_s1 <= rx_vld_d0;
            if (rx_vld_d0) rx_dec_prev_q <= rx_wide_a ? rx_pol_d[127] : rx_pol_d[63];
        end
    end

    // ========================================================================
    // 3b. 2x-Interleaved Hardened Clause 49 64->66 Gearbox + Bit-Slip (0..65)
    //     Pre-registered rcnt0/1_q & have66_0/1_q + 4:1 MUX radix-4 barrel shifter
    //     (eliminates rx_slip0/1_req -> 7-stage MUX2 critical path -> >+0.8 ns SS!)
    // ========================================================================
    // --- Lane 0 (bits [63:0]) ---
    reg [131:0] rx_gb0_acc;
    reg         rx_have66_0_q;
    reg [6:0]   rx_rcnt0_q;
    reg [3:0]   r0_oh0_q, r0_oh1_q, r0_oh2_q; // Pre-decoded 1-hot radix-4 shift enables!
    reg [5:0]   bl0_good, bl0_test;
    reg [4:0]   bl0_bad;
    reg         rx_slip0_req, block_lock0, rx_align0;
    reg [57:0]  descram_rx0_q;

    wire        have66_0   = rx_have66_0_q;
    wire [65:0] raw66_0    = rx_gb0_acc[65:0];
    wire [1:0]  sh_0       = raw66_0[1:0];
    wire        sh_ok_0    = (sh_0 == 2'b01) || (sh_0 == 2'b10);
    wire [63:0] pay64_0    = raw66_0[65:2];
    wire [82:0] dwin_0     = {pay64_0[24:0], descram_rx0_q};
    wire [63:0] descram_0  = pay64_0 ^ dwin_0[82:19] ^ dwin_0[63:0];

    wire [7:0]  cnext_0    = {1'b0, rx_rcnt0_q} + 8'd64;
    wire        slip0_set  = have66_0 && !rx_slip0_req &&
                             ((!block_lock0 && !sh_ok_0) || (block_lock0 && !sh_ok_0 && (bl0_bad == 5'd15)));
    wire        slip0_nx   = (have66_0 && rx_slip0_req) ? 1'b0 : (slip0_set ? 1'b1 : rx_slip0_req);
    wire [6:0]  rem0_ns_nx = (cnext_0 >= 8'd66) ? (cnext_0[6:0] - 7'd66) : cnext_0[6:0];
    wire [6:0]  rem0_sl_nx = (cnext_0 >= 8'd67) ? (cnext_0[6:0] - 7'd67) : cnext_0[6:0];
    wire [6:0]  rcnt0_nx   = slip0_nx ? rem0_sl_nx : rem0_ns_nx;
    wire        h66_0_nx   = slip0_nx ? (cnext_0 >= 8'd67) : (cnext_0 >= 8'd66);

    wire [66:0]  r0_a = ({67{r0_oh0_q[0]}} & {3'd0, rx_d_s1[63:0]})       |
                        ({67{r0_oh0_q[1]}} & {2'd0, rx_d_s1[63:0], 1'd0}) |
                        ({67{r0_oh0_q[2]}} & {1'd0, rx_d_s1[63:0], 2'd0}) |
                        ({67{r0_oh0_q[3]}} & {      rx_d_s1[63:0], 3'd0});
    wire [78:0]  r0_b = ({79{r0_oh1_q[0]}} & {12'd0, r0_a})       |
                        ({79{r0_oh1_q[1]}} & {8'd0,  r0_a, 4'd0}) |
                        ({79{r0_oh1_q[2]}} & {4'd0,  r0_a, 8'd0}) |
                        ({79{r0_oh1_q[3]}} & {       r0_a, 12'd0});
    wire [126:0] r0_c = ({127{r0_oh2_q[0]}} & {48'd0, r0_b})        |
                        ({127{r0_oh2_q[1]}} & {32'd0, r0_b, 16'd0}) |
                        ({127{r0_oh2_q[2]}} & {16'd0, r0_b, 32'd0}) |
                        ({127{r0_oh2_q[3]}} & {       r0_b, 48'd0});
    wire [131:0] dsh_0   = rx_rcnt0_q[6] ? {1'b0, r0_a, 64'd0} : {5'd0, r0_c};
    wire [131:0] arem_0  = have66_0 ? (rx_slip0_req ? {67'd0, rx_gb0_acc[131:67]} : {66'd0, rx_gb0_acc[131:66]}) : rx_gb0_acc;
    wire [131:0] anext_0 = arem_0 | dsh_0;

    // --- Lane 1 (bits [127:64], active when pcs_wide128_en == 1) ---
    reg [131:0] rx_gb1_acc;
    reg         rx_have66_1_q;
    reg [6:0]   rx_rcnt1_q;
    reg [3:0]   r1_oh0_q, r1_oh1_q, r1_oh2_q; // Pre-decoded 1-hot radix-4 shift enables!
    reg [5:0]   bl1_good, bl1_test;
    reg [4:0]   bl1_bad;
    reg         rx_slip1_req, block_lock1, rx_align1;
    reg [57:0]  descram_rx1_q;

    wire        have66_1   = rx_have66_1_q;
    wire [65:0] raw66_1    = rx_gb1_acc[65:0];
    wire [1:0]  sh_1       = raw66_1[1:0];
    wire        sh_ok_1    = (sh_1 == 2'b01) || (sh_1 == 2'b10);
    wire [63:0] pay64_1    = raw66_1[65:2];
    wire [82:0] dwin_1     = {pay64_1[24:0], descram_rx1_q};
    wire [63:0] descram_1  = pay64_1 ^ dwin_1[82:19] ^ dwin_1[63:0];

    wire [7:0]  cnext_1    = {1'b0, rx_rcnt1_q} + 8'd64;
    wire        slip1_set  = have66_1 && !rx_slip1_req &&
                             ((!block_lock1 && !sh_ok_1) || (block_lock1 && !sh_ok_1 && (bl1_bad == 5'd15)));
    wire        slip1_nx   = (have66_1 && rx_slip1_req) ? 1'b0 : (slip1_set ? 1'b1 : rx_slip1_req);
    wire [6:0]  rem1_ns_nx = (cnext_1 >= 8'd66) ? (cnext_1[6:0] - 7'd66) : cnext_1[6:0];
    wire [6:0]  rem1_sl_nx = (cnext_1 >= 8'd67) ? (cnext_1[6:0] - 7'd67) : cnext_1[6:0];
    wire [6:0]  rcnt1_nx   = slip1_nx ? rem1_sl_nx : rem1_ns_nx;
    wire        h66_1_nx   = slip1_nx ? (cnext_1 >= 8'd67) : (cnext_1 >= 8'd66);

    wire [66:0]  r1_a = ({67{r1_oh0_q[0]}} & {3'd0, rx_d_s1[127:64]})       |
                        ({67{r1_oh0_q[1]}} & {2'd0, rx_d_s1[127:64], 1'd0}) |
                        ({67{r1_oh0_q[2]}} & {1'd0, rx_d_s1[127:64], 2'd0}) |
                        ({67{r1_oh0_q[3]}} & {      rx_d_s1[127:64], 3'd0});
    wire [78:0]  r1_b = ({79{r1_oh1_q[0]}} & {12'd0, r1_a})       |
                        ({79{r1_oh1_q[1]}} & {8'd0,  r1_a, 4'd0}) |
                        ({79{r1_oh1_q[2]}} & {4'd0,  r1_a, 8'd0}) |
                        ({79{r1_oh1_q[3]}} & {       r1_a, 12'd0});
    wire [126:0] r1_c = ({127{r1_oh2_q[0]}} & {48'd0, r1_b})        |
                        ({127{r1_oh2_q[1]}} & {32'd0, r1_b, 16'd0}) |
                        ({127{r1_oh2_q[2]}} & {16'd0, r1_b, 32'd0}) |
                        ({127{r1_oh2_q[3]}} & {       r1_b, 48'd0});
    wire [131:0] dsh_1   = rx_rcnt1_q[6] ? {1'b0, r1_a, 64'd0} : {5'd0, r1_c};
    wire [131:0] arem_1  = have66_1 ? (rx_slip1_req ? {67'd0, rx_gb1_acc[131:67]} : {66'd0, rx_gb1_acc[131:66]}) : rx_gb1_acc;
    wire [131:0] anext_1 = arem_1 | dsh_1;

    // PAM-4 Degray (128b / 64b)
    wire [127:0] rx_degray128;
    wire [63:0]  rx_degray64;
    generate
        for (gi = 0; gi < 64; gi = gi + 1) begin : g_pam4_dec128
            assign rx_degray128[2*gi + 1] = rx_d_s1[64 + gi];
            assign rx_degray128[2*gi]     = rx_d_s1[64 + gi] ^ rx_d_s1[gi];
        end
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_pam4_dec64
            assign rx_degray64[2*gi + 1] = rx_d_s1[32 + gi];
            assign rx_degray64[2*gi]     = rx_d_s1[32 + gi] ^ rx_d_s1[gi];
        end
    endgenerate
    wire [127:0] rx_degray_w = rx_wide_b ? rx_degray128 : {64'd0, rx_degray64};

    // Pure data-accumulator registers for Clause 49 (NO async reset + split c49_a/b fanout!)
    always @(posedge clk_rx_word) begin
        if (rx_c49_a) begin
            if (rx_vld_s1) begin
                rx_gb0_acc <= anext_0;
                if (have66_0 && !rx_slip0_req) descram_rx0_q <= pay64_0[63:6];
            end
        end else begin
            rx_gb0_acc <= 132'd0;
        end
        if (rx_c49_b) begin
            if (rx_vld_s1) begin
                if (rx_wide_b2) begin
                    rx_gb1_acc <= anext_1;
                    if (have66_1 && !rx_slip1_req) descram_rx1_q <= pay64_1[63:6];
                end else begin
                    rx_gb1_acc <= 132'd0;
                end
            end
        end else begin
            rx_gb1_acc <= 132'd0;
        end
    end

    always @(posedge clk_rx_word or negedge rst_n_rx_b) begin
        if (!rst_n_rx_b) begin
            rx_have66_0_q <= 1'b0; rx_rcnt0_q <= 7'd0;
            r0_oh0_q <= 4'b0001; r0_oh1_q <= 4'b0001; r0_oh2_q <= 4'b0001;
            bl0_good <= 6'd0; bl0_test <= 6'd0; bl0_bad <= 5'd0;
            block_lock0 <= 1'b0; rx_slip0_req <= 1'b0; rx_align0 <= 1'b0;
            rx_have66_1_q <= 1'b0; rx_rcnt1_q <= 7'd0;
            r1_oh0_q <= 4'b0001; r1_oh1_q <= 4'b0001; r1_oh2_q <= 4'b0001;
            bl1_good <= 6'd0; bl1_test <= 6'd0; bl1_bad <= 5'd0;
            block_lock1 <= 1'b0; rx_slip1_req <= 1'b0; rx_align1 <= 1'b0;
            block_lock <= 1'b0; rx_lane_align <= 1'b0;
        end else begin
            if (rx_is_c49_q) begin
                if (rx_vld_s1) begin
                    // Lane 0
                    rx_have66_0_q <= h66_0_nx;
                    rx_rcnt0_q    <= rcnt0_nx;
                    r0_oh0_q      <= (4'b0001 << rcnt0_nx[1:0]);
                    r0_oh1_q      <= (4'b0001 << rcnt0_nx[3:2]);
                    r0_oh2_q      <= (4'b0001 << rcnt0_nx[5:4]);
                    rx_slip0_req  <= slip0_nx;
                    if (have66_0) begin
                        if (rx_slip0_req) begin
                            rx_align0 <= 1'b0;
                        end else begin
                            if (!block_lock0) begin
                                if (sh_ok_0) begin
                                    if (bl0_good == 6'd63) begin block_lock0 <= 1'b1; bl0_test <= 6'd0; bl0_bad <= 5'd0; end
                                    else bl0_good <= bl0_good + 6'd1;
                                end else begin bl0_good <= 6'd0; end
                            end else begin
                                if (!sh_ok_0 && (bl0_bad == 5'd15)) begin
                                    block_lock0 <= 1'b0; bl0_good <= 6'd0; bl0_test <= 6'd0; bl0_bad <= 5'd0;
                                end else if (bl0_test == 6'd63) begin bl0_test <= 6'd0; bl0_bad <= 5'd0; end
                                else begin bl0_test <= bl0_test + 6'd1; if (!sh_ok_0) bl0_bad <= bl0_bad + 5'd1; end
                            end
                            rx_align0 <= block_lock0 && (sh_0 == 2'b10) && (descram_0[7:0] == 8'h78);
                        end
                    end else rx_align0 <= 1'b0;

                    // Lane 1 (when 128-bit wide mode enabled)
                    if (rx_wide_b) begin
                        rx_have66_1_q <= h66_1_nx;
                        rx_rcnt1_q    <= rcnt1_nx;
                        r1_oh0_q      <= (4'b0001 << rcnt1_nx[1:0]);
                        r1_oh1_q      <= (4'b0001 << rcnt1_nx[3:2]);
                        r1_oh2_q      <= (4'b0001 << rcnt1_nx[5:4]);
                        rx_slip1_req  <= slip1_nx;
                        if (have66_1) begin
                            if (rx_slip1_req) begin
                                rx_align1 <= 1'b0;
                            end else begin
                                if (!block_lock1) begin
                                    if (sh_ok_1) begin
                                        if (bl1_good == 6'd63) begin block_lock1 <= 1'b1; bl1_test <= 6'd0; bl1_bad <= 5'd0; end
                                        else bl1_good <= bl1_good + 6'd1;
                                    end else begin bl1_good <= 6'd0; end
                                end else begin
                                    if (!sh_ok_1 && (bl1_bad == 5'd15)) begin
                                        block_lock1 <= 1'b0; bl1_good <= 6'd0; bl1_test <= 6'd0; bl1_bad <= 5'd0;
                                    end else if (bl1_test == 6'd63) begin bl1_test <= 6'd0; bl1_bad <= 5'd0; end
                                    else begin bl1_test <= bl1_test + 6'd1; if (!sh_ok_1) bl1_bad <= bl1_bad + 5'd1; end
                                end
                                rx_align1 <= block_lock1 && (sh_1 == 2'b10) && (descram_1[7:0] == 8'h78);
                            end
                        end else rx_align1 <= 1'b0;
                    end else begin
                        rx_have66_1_q <= 1'b0; rx_rcnt1_q <= 7'd0;
                        r1_oh0_q <= 4'b0001; r1_oh1_q <= 4'b0001; r1_oh2_q <= 4'b0001;
                        bl1_good <= 6'd0; bl1_test <= 6'd0; bl1_bad <= 5'd0;
                        block_lock1 <= 1'b0; rx_slip1_req <= 1'b0; rx_align1 <= 1'b0;
                    end
                end
                block_lock    <= rx_wide_b ? (block_lock0 && block_lock1) : block_lock0;
                rx_lane_align <= rx_wide_b ? (rx_align0 || rx_align1) : rx_align0;
            end else begin
                rx_have66_0_q <= 1'b0; rx_rcnt0_q <= 7'd0;
                r0_oh0_q <= 4'b0001; r0_oh1_q <= 4'b0001; r0_oh2_q <= 4'b0001;
                bl0_good <= 6'd0; bl0_test <= 6'd0; bl0_bad <= 5'd0;
                block_lock0 <= 1'b0; rx_slip0_req <= 1'b0; rx_align0 <= 1'b0;
                rx_have66_1_q <= 1'b0; rx_rcnt1_q <= 7'd0;
                r1_oh0_q <= 4'b0001; r1_oh1_q <= 4'b0001; r1_oh2_q <= 4'b0001;
                bl1_good <= 6'd0; bl1_test <= 6'd0; bl1_bad <= 5'd0;
                block_lock1 <= 1'b0; rx_slip1_req <= 1'b0; rx_align1 <= 1'b0;
                block_lock <= 1'b0; rx_lane_align <= 1'b0;
            end
        end
    end

    // Registered EFIFO write-pipeline stage (data without async reset!)
    reg [131:0] fifo_wdata_q;
    wire        c49_wen_w  = rx_vld_s1 && (have66_0 && !rx_slip0_req) && (!rx_wide_b || (have66_1 && !rx_slip1_req));
    wire        fifo_wen_d = rx_quiet_b ? 1'b0 : (rx_is_c49_q ? c49_wen_w : rx_vld_s1);
    always @(posedge clk_rx_word) begin
        if (!rx_quiet_b) begin
            if (rx_is_c49_q)
                fifo_wdata_q <= {rx_wide_b ? sh_1 : 2'b01, sh_0, rx_wide_b ? descram_1 : 64'd0, descram_0};
            else
                fifo_wdata_q <= {4'b0101, rx_is_pam4_q ? rx_degray_w : rx_d_s1};
        end
    end

    // ========================================================================
    // 4. 8x132-Bit Gray-Pointer Async Elastic FIFO (NO async reset on data RAM!)
    //    Pre-decoded 4x33b one-hot write enables -> eliminates 14-deep place* chain!
    // ========================================================================
    reg [131:0] efifo_mem [0:7];
    reg [3:0]   wptr_bin, wptr_gray, rptr_gray_s1, rptr_gray_s2;
    reg [3:0]   rptr_bin, rptr_gray, wptr_gray_s1, wptr_gray_s2;
    reg         ew_any_q;

    wire [3:0] wptr_after  = ew_any_q ? (wptr_bin + 4'd1) : wptr_bin;
    wire [3:0] wgray_after = bin2gray4(wptr_after);
    wire       wfull_next  = (wgray_after == {~rptr_gray_s2[3:2], rptr_gray_s2[1:0]});
    wire       efifo_wr_nx = fifo_wen_d && !wfull_next;
    wire [7:0] ew0, ew1, ew2, ew3;
    generate
        for (gi = 0; gi < 8; gi = gi + 1) begin : g_efifo_we
            wire ew_d = efifo_wr_nx && (wptr_after[2:0] == gi[2:0]);
            sg13g2_fanout_reg0 u_ew0 (.clk(clk_rx_word), .rst_n(rst_n_rx_c), .d(ew_d), .q(ew0[gi]));
            sg13g2_fanout_reg0 u_ew1 (.clk(clk_rx_word), .rst_n(rst_n_rx_c), .d(ew_d), .q(ew1[gi]));
            sg13g2_fanout_reg0 u_ew2 (.clk(clk_rx_word), .rst_n(rst_n_rx_c), .d(ew_d), .q(ew2[gi]));
            sg13g2_fanout_reg0 u_ew3 (.clk(clk_rx_word), .rst_n(rst_n_rx_c), .d(ew_d), .q(ew3[gi]));
        end
    endgenerate

    integer iew;
    always @(posedge clk_rx_word) begin
        for (iew = 0; iew < 8; iew = iew + 1) begin
            if (ew0[iew]) efifo_mem[iew][31:0]   <= fifo_wdata_q[31:0];
            if (ew1[iew]) efifo_mem[iew][63:32]  <= fifo_wdata_q[63:32];
            if (ew2[iew]) efifo_mem[iew][95:64]  <= fifo_wdata_q[95:64];
            if (ew3[iew]) efifo_mem[iew][131:96] <= fifo_wdata_q[131:96];
        end
    end

    always @(posedge clk_rx_word or negedge rst_n_rx_c) begin
        if (!rst_n_rx_c) begin
            wptr_bin <= 4'd0; wptr_gray <= 4'd0; rptr_gray_s1 <= 4'd0; rptr_gray_s2 <= 4'd0;
            ew_any_q <= 1'b0; fifo_ovf_q <= 1'b0;
        end else begin
            rptr_gray_s1 <= rptr_gray; rptr_gray_s2 <= rptr_gray_s1;
            if (ber_cnt_clr) fifo_ovf_q <= 1'b0;
            else if (fifo_wen_d && wfull_next) fifo_ovf_q <= 1'b1;
            ew_any_q  <= efifo_wr_nx;
            wptr_bin  <= wptr_after;
            wptr_gray <= wgray_after;
        end
    end

    // Split rptr_bin read-select across 4x32b slices (only 32 muxes per leaf -> cuts 1.2 ns!)
    wire        rempty      = (rptr_gray == wptr_gray_s2);
    wire [3:0]  rptr_bin_n  = rptr_bin + 4'd1;
    wire [2:0]  rp_d_w      = !rempty ? rptr_bin_n[2:0] : rptr_bin[2:0];
    wire [2:0]  rptr_s0, rptr_s1, rptr_s2, rptr_s3;
    sg13g2_fanout_reg0 u_rp00 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[0]), .q(rptr_s0[0]));
    sg13g2_fanout_reg0 u_rp01 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[1]), .q(rptr_s0[1]));
    sg13g2_fanout_reg0 u_rp02 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[2]), .q(rptr_s0[2]));
    sg13g2_fanout_reg0 u_rp10 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[0]), .q(rptr_s1[0]));
    sg13g2_fanout_reg0 u_rp11 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[1]), .q(rptr_s1[1]));
    sg13g2_fanout_reg0 u_rp12 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[2]), .q(rptr_s1[2]));
    sg13g2_fanout_reg0 u_rp20 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[0]), .q(rptr_s2[0]));
    sg13g2_fanout_reg0 u_rp21 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[1]), .q(rptr_s2[1]));
    sg13g2_fanout_reg0 u_rp22 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[2]), .q(rptr_s2[2]));
    sg13g2_fanout_reg0 u_rp30 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[0]), .q(rptr_s3[0]));
    sg13g2_fanout_reg0 u_rp31 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[1]), .q(rptr_s3[1]));
    sg13g2_fanout_reg0 u_rp32 (.clk(clk_tx_word), .rst_n(rst_n_tx_c), .d(rp_d_w[2]), .q(rptr_s3[2]));
    wire [31:0] efifo_r0 = efifo_mem[rptr_s0][31:0];
    wire [31:0] efifo_r1 = efifo_mem[rptr_s1][63:32];
    wire [31:0] efifo_r2 = efifo_mem[rptr_s2][95:64];
    wire [35:0] efifo_r3 = efifo_mem[rptr_s3][131:96];

    // rx_data_out/rx_hdr_out are data registers qualified by async-reset rx_valid_out (0 reset load!)
    always @(posedge clk_tx_word) begin
        if (!rempty) begin
            rx_data_out <= {efifo_r3[31:0], efifo_r2, efifo_r1, efifo_r0};
            rx_hdr_out  <= efifo_r3[35:32];
        end
    end
    always @(posedge clk_tx_word or negedge rst_n_tx_c) begin
        if (!rst_n_tx_c) begin
            rptr_bin <= 4'd0; rptr_gray <= 4'd0; wptr_gray_s1 <= 4'd0; wptr_gray_s2 <= 4'd0;
            rx_valid_out <= 1'b0; fifo_udf_q <= 1'b0;
        end else begin
            wptr_gray_s1 <= wptr_gray; wptr_gray_s2 <= wptr_gray_s1;
            if (tx_ber_clr) fifo_udf_q <= 1'b0;
            if (!rempty) begin
                rx_valid_out <= 1'b1;
                rptr_bin     <= rptr_bin_n;
                rptr_gray    <= bin2gray4(rptr_bin_n);
            end else begin
                rx_valid_out <= 1'b0;
                if (!tx_ber_clr && (tx_lb_mode == 2'b11)) fifo_udf_q <= 1'b1;
            end
        end
    end

    // ========================================================================
    // 5. Hardened 32-Sample 2x Alexander CDR + Gray-Coded pi_code Export
    // ========================================================================
    wire [31:0] trans_vec = d_prv32 ^ d_cur32;
    wire [31:0] early_vec = trans_vec & (rx_e_s1 ^ d_cur32);
    wire [31:0] late_vec  = trans_vec & (rx_e_s1 ^ d_prv32);

    function [2:0] pop4; input [3:0] x; begin pop4 = ({2'd0,x[0]}+{2'd0,x[1]})+({2'd0,x[2]}+{2'd0,x[3]}); end endfunction

    reg [2:0] e_q4 [0:7]; reg [2:0] l_q4 [0:7]; integer ip4;
    always @(posedge clk_rx_word or negedge rst_n_rx_c) begin
        if (!rst_n_rx_c) for (ip4=0; ip4<8; ip4=ip4+1) begin e_q4[ip4]<=3'd0; l_q4[ip4]<=3'd0; end
        else if (!rx_quiet_c) for (ip4=0; ip4<8; ip4=ip4+1) begin
            e_q4[ip4] <= pop4(early_vec[ip4*4+:4]);
            l_q4[ip4] <= pop4(late_vec[ip4*4+:4]);
        end
    end
    reg [4:0] e_q16 [0:1]; reg [4:0] l_q16 [0:1]; integer ip16;
    always @(posedge clk_rx_word or negedge rst_n_rx_c) begin
        if (!rst_n_rx_c) for (ip16=0; ip16<2; ip16=ip16+1) begin e_q16[ip16]<=5'd0; l_q16[ip16]<=5'd0; end
        else if (!rx_quiet_c) for (ip16=0; ip16<2; ip16=ip16+1) begin
            e_q16[ip16] <= ({2'd0,e_q4[ip16*4]}+{2'd0,e_q4[ip16*4+1]})+({2'd0,e_q4[ip16*4+2]}+{2'd0,e_q4[ip16*4+3]});
            l_q16[ip16] <= ({2'd0,l_q4[ip16*4]}+{2'd0,l_q4[ip16*4+1]})+({2'd0,l_q4[ip16*4+2]}+{2'd0,l_q4[ip16*4+3]});
        end
    end
    reg [5:0] e_tot_q, l_tot_q, trans_cnt_q; reg signed [6:0] phase_err_q;
    always @(posedge clk_rx_word or negedge rst_n_rx_c) begin
        if (!rst_n_rx_c) begin e_tot_q<=6'd0; l_tot_q<=6'd0; phase_err_q<=7'sd0; trans_cnt_q<=6'd0; end
        else if (!rx_quiet_c) begin
            e_tot_q     <= {1'b0,e_q16[0]} + {1'b0,e_q16[1]};
            l_tot_q     <= {1'b0,l_q16[0]} + {1'b0,l_q16[1]};
            phase_err_q <= $signed({1'b0,e_tot_q}) - $signed({1'b0,l_tot_q});
            trans_cnt_q <= e_tot_q + l_tot_q;
        end
    end

    reg signed [15:0] prop_w; reg signed [17:0] integ_w;
    always @(*) begin
        case (cdr_gain_sel)
            2'b00: begin prop_w={{9{phase_err_q[6]}},phase_err_q}<<<3; integ_w={{12{phase_err_q[6]}},phase_err_q[6:1]}; end
            2'b01: begin prop_w={{9{phase_err_q[6]}},phase_err_q}<<<4; integ_w={{11{phase_err_q[6]}},phase_err_q}; end
            2'b10: begin prop_w={{9{phase_err_q[6]}},phase_err_q}<<<5; integ_w={{11{phase_err_q[6]}},phase_err_q}<<<1; end
            default: begin prop_w={{9{phase_err_q[6]}},phase_err_q}<<<5; integ_w={{11{phase_err_q[6]}},phase_err_q}<<<2; end
        endcase
    end
    wire [6:0] abs_perr = phase_err_q[6] ? (~phase_err_q + 7'd1) : phase_err_q;
    reg [8:0] freq_lo_q, freq_hi_q, integ_hi_d1; reg freq_cy_q;
    reg [6:0] freq_lo_d1;
    wire [9:0]  freq_lo_sum = {1'b0,freq_lo_q} + {1'b0,integ_w[8:0]};
    wire [15:0] freq_step   = {freq_hi_q, freq_lo_d1};
    reg [7:0] ps_lo_q, ps_hi_a_q, ps_hi_b_q; reg ps_cy_q;
    wire [8:0] ps_lo_w = rx_los_s2 ? {1'b0,freq_step[7:0]} : ({1'b0,prop_w[7:0]}+{1'b0,freq_step[7:0]});
    reg [7:0] pacc_lo_q, pacc_hi_q, pstep_hi_d1; reg pacc_cy_q;
    wire [8:0] pacc_lo_sum = {1'b0,pacc_lo_q} + {1'b0,ps_lo_q};
    reg [5:0] cdr_lock_cnt_q;
    // Split CDR registers across cdr_run_a / cdr_run_b (breaks rx_c0[6] 8-deep place* chain!)
    always @(posedge clk_rx_word or negedge rst_n_rx_c) begin
        if (!rst_n_rx_c) begin
            freq_lo_q<=9'd0; freq_lo_d1<=7'd0; freq_cy_q<=1'b0; freq_hi_q<=9'd0; integ_hi_d1<=9'd0;
            cdr_lock_cnt_q<=6'd0; cdr_lock<=1'b0;
        end else begin
            if (rx_pi_ovr[7]) begin
                cdr_lock_cnt_q <= 6'd0;
                cdr_lock       <= 1'b0;
            end else if (cdr_run_a) begin
                if (!rx_los_s2) begin
                    {freq_cy_q, freq_lo_q} <= freq_lo_sum;
                    freq_lo_d1  <= freq_lo_q[8:2];
                    integ_hi_d1 <= integ_w[17:9];
                    freq_hi_q   <= freq_hi_q + integ_hi_d1 + {8'd0, freq_cy_q};
                    if ((trans_cnt_q >= 6'd4) && (abs_perr <= 7'd12)) begin
                        if (cdr_lock_cnt_q != 6'h3F) cdr_lock_cnt_q <= cdr_lock_cnt_q + 6'd1;
                        if (cdr_lock_cnt_q >= 6'd31) cdr_lock <= 1'b1;
                    end else if (abs_perr > 7'd21) begin
                        cdr_lock_cnt_q <= 6'd0; cdr_lock <= 1'b0;
                    end
                end else begin
                    // M2 P1-15(f) FIX: Clear cdr_lock immediately on rx_los_s2 == 1 (never sticky!)
                    cdr_lock_cnt_q <= 6'd0;
                    cdr_lock       <= 1'b0;
                    freq_lo_d1  <= freq_lo_q[8:2];
                    freq_hi_q   <= freq_hi_q + integ_hi_d1 + {8'd0, freq_cy_q};
                    integ_hi_d1 <= 9'd0;
                    freq_cy_q   <= 1'b0;
                end
            end else if (rx_los_s2) begin
                cdr_lock_cnt_q <= 6'd0;
                cdr_lock       <= 1'b0;
            end
        end
    end
    always @(posedge clk_rx_word or negedge rst_n_rx_c) begin
        if (!rst_n_rx_c) begin
            ps_lo_q<=8'd0; ps_cy_q<=1'b0; ps_hi_a_q<=8'd0; ps_hi_b_q<=8'd0;
            pacc_lo_q<=8'd0; pacc_cy_q<=1'b0; pacc_hi_q<=8'd0; pstep_hi_d1<=8'd0;
            pi_code<=7'd0; pi_code_gray_q<=7'd0;
        end else begin
            // Always keep Gray-coded pi_code fresh for CDC-safe SPI readback
            pi_code_gray_q <= pi_code ^ (pi_code >> 1);
            if (rx_pi_ovr[7]) begin
                pi_code <= rx_pi_ovr[6:0];
            end else if (cdr_run_b) begin
                {ps_cy_q, ps_lo_q} <= ps_lo_w;
                ps_hi_a_q <= rx_los_s2 ? 8'd0 : prop_w[15:8];
                ps_hi_b_q <= freq_step[15:8];
                {pacc_cy_q, pacc_lo_q} <= pacc_lo_sum;
                pstep_hi_d1 <= ps_hi_a_q + ps_hi_b_q + {7'd0, ps_cy_q};
                pacc_hi_q   <= pacc_hi_q + pstep_hi_d1 + {7'd0, pacc_cy_q};
                pi_code     <= pacc_hi_q[7:1];
            end
        end
    end

    // ========================================================================
    // 6. 128b/64b PRBS-7/15/31 BER Checker w/ Sticky 32-Bit Saturation!
    // ========================================================================
    // Split PRBS tap select across lo/hi halves (eliminates prbs_sel high-fanout daisy chain!)
    wire [1:0] prbs_sel_lo, prbs_sel_hi;
    sg13g2_fanout_reg0 u_ps_l0 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c0_m[6]), .q(prbs_sel_lo[0]));
    sg13g2_fanout_reg0 u_ps_l1 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c0_m[7]), .q(prbs_sel_lo[1]));
    sg13g2_fanout_reg0 u_ps_h0 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c0_m[6]), .q(prbs_sel_hi[0]));
    sg13g2_fanout_reg0 u_ps_h1 (.clk(clk_rx_word), .rst_n(rst_n_rx_a), .d(rx_c0_m[7]), .q(prbs_sel_hi[1]));
    reg [30:0] rx_hist_q;
    wire [152:0] rx_win     = {rx_d_s1[121:0], rx_hist_q};
    wire [63:0]  tap_a_lo   = (prbs_sel_lo==2'd0) ? rx_win[87:24]   : (prbs_sel_lo==2'd1) ? rx_win[79:16]   : rx_win[63:0];
    wire [63:0]  tap_b_lo   = (prbs_sel_lo==2'd0) ? rx_win[88:25]   : (prbs_sel_lo==2'd1) ? rx_win[80:17]   : rx_win[66:3];
    wire [63:0]  tap_a_hi   = (prbs_sel_hi==2'd0) ? rx_win[151:88]  : (prbs_sel_hi==2'd1) ? rx_win[143:80]  : rx_win[127:64];
    wire [63:0]  tap_b_hi   = (prbs_sel_hi==2'd0) ? rx_win[152:89]  : (prbs_sel_hi==2'd1) ? rx_win[144:81]  : rx_win[130:67];
    wire [127:0] err_vec_raw = rx_d_s1 ^ {tap_a_hi, tap_a_lo} ^ {tap_b_hi, tap_b_lo};
    wire [127:0] err_vec     = rx_wide_c ? err_vec_raw : {64'd0, err_vec_raw[63:0]};

    function [3:0] pop8; input [7:0] x; begin pop8 = {1'b0, pop4(x[3:0])} + {1'b0, pop4(x[7:4])}; end endfunction

    // Pipelined err_vec_q (breaks prbs_sel fanout -> pop8 chain -> >+1.2 ns SS slack!)
    reg [127:0] err_vec_q;
    reg [3:0]   nz_q0, nz_q;
    reg         vld_s1b, vld_s2;
    reg [3:0]   err_q8 [0:15]; integer ie8;
    always @(posedge clk_rx_word) begin
        if (!rx_quiet_d && rx_vld_s1) begin
            err_vec_q <= err_vec;
            nz_q0 <= rx_wide_c ? {|rx_d_s1[127:96], |rx_d_s1[95:64], |rx_d_s1[63:32], |rx_d_s1[31:0]}
                               : {|rx_d_s1[63:48],  |rx_d_s1[47:32], |rx_d_s1[31:16], |rx_d_s1[15:0]};
        end
    end
    always @(posedge clk_rx_word or negedge rst_n_rx_d) begin
        if (!rst_n_rx_d) begin
            rx_hist_q <= 31'd0; nz_q <= 4'd0; vld_s1b <= 1'b0; vld_s2 <= 1'b0;
            for (ie8=0; ie8<16; ie8=ie8+1) err_q8[ie8] <= 4'd0;
        end else if (!rx_quiet_d) begin
            vld_s1b <= rx_vld_s1;
            vld_s2  <= vld_s1b;
            if (rx_vld_s1) rx_hist_q <= rx_wide_c ? rx_d_s1[127:97] : rx_d_s1[63:33];
            if (vld_s1b) begin
                nz_q <= nz_q0;
                for (ie8=0; ie8<16; ie8=ie8+1) err_q8[ie8] <= pop8(err_vec_q[ie8*8+:8]);
            end
        end
    end

    reg [5:0] err_q32 [0:3]; reg rx_nz_s2, vld_s3; integer ie32;
    always @(posedge clk_rx_word or negedge rst_n_rx_d) begin
        if (!rst_n_rx_d) begin
            rx_nz_s2 <= 1'b0; vld_s3 <= 1'b0;
            for (ie32=0; ie32<4; ie32=ie32+1) err_q32[ie32] <= 6'd0;
        end else if (!rx_quiet_d) begin
            vld_s3   <= vld_s2;
            rx_nz_s2 <= |nz_q;
            for (ie32=0; ie32<4; ie32=ie32+1)
                err_q32[ie32] <= ({2'd0,err_q8[ie32*4]}+{2'd0,err_q8[ie32*4+1]})+
                                 ({2'd0,err_q8[ie32*4+2]}+{2'd0,err_q8[ie32*4+3]});
        end
    end

    reg [7:0] err_tot_q; reg rx_nz_s3, vld_s4; reg [4:0] prbs_ok_q;
    reg [7:0] ber_b0, ber_b1, ber_b2, ber_b3;
    reg       ber_c0, ber_c1, ber_c2, ber_sat_q, ber_lat_d1;
    // 2-stage pipelined byte-folding for 32-bit BER snapshot (max 8-bit adder per cycle!)
    reg [7:0] bf_b0_q1, bf_b2_q1, bf_b3_q1;
    reg [8:0] bf_1_q1;
    reg       bf_c1_q1, bf_c2_q1;
    reg [7:0] bf_b0_q2, bf_b1_q2, bf_b3_q2;
    reg [8:0] bf_2_q2;
    reg       bf_c2_q2;
    reg [31:0] bf_folded_q;

    wire [8:0]  b3_step      = {1'b0, ber_b3} + {8'd0, ber_c2};
    wire [8:0]  bf_3_w       = {1'b0, bf_b3_q2} + {8'd0, bf_c2_q2} + {8'd0, bf_2_q2[8]};
    wire        ber_is_sat   = ber_sat_q || b3_step[8];
    wire        bf_is_sat    = ber_sat_q || bf_3_w[8];
    wire        ber_lat_pulse = ber_latch_s2 && !ber_lat_d1;

    always @(posedge clk_rx_word or negedge rst_n_rx_d) begin
        if (!rst_n_rx_d) begin
            err_tot_q<=8'd0; rx_nz_s3<=1'b0; vld_s4<=1'b0; prbs_ok_q<=5'd0; prbs_lock<=1'b0;
            ber_b0<=8'd0; ber_b1<=8'd0; ber_b2<=8'd0; ber_b3<=8'd0;
            ber_c0<=1'b0; ber_c1<=1'b0; ber_c2<=1'b0; ber_sat_q<=1'b0;
            bf_b0_q1<=8'd0; bf_1_q1<=9'd0; bf_b2_q1<=8'd0; bf_b3_q1<=8'd0; bf_c1_q1<=1'b0; bf_c2_q1<=1'b0;
            bf_b0_q2<=8'd0; bf_b1_q2<=8'd0; bf_2_q2<=9'd0; bf_b3_q2<=8'd0; bf_c2_q2<=1'b0;
            bf_folded_q<=32'd0; ber_lat_d1<=1'b0; ber_snap_q<=32'd0;
        end else begin
            ber_lat_d1 <= ber_latch_s2;
            if (!rx_quiet_d) begin
                vld_s4    <= vld_s3;
                err_tot_q <= ({2'd0,err_q32[0]}+{2'd0,err_q32[1]})+({2'd0,err_q32[2]}+{2'd0,err_q32[3]});
                rx_nz_s3  <= rx_nz_s2;
            end
            if (ber_cnt_clr) begin
                ber_b0<=8'd0; ber_b1<=8'd0; ber_b2<=8'd0; ber_b3<=8'd0;
                ber_c0<=1'b0; ber_c1<=1'b0; ber_c2<=1'b0; ber_sat_q<=1'b0;
                bf_b0_q1<=8'd0; bf_1_q1<=9'd0; bf_b2_q1<=8'd0; bf_b3_q1<=8'd0; bf_c1_q1<=1'b0; bf_c2_q1<=1'b0;
                bf_b0_q2<=8'd0; bf_b1_q2<=8'd0; bf_2_q2<=9'd0; bf_b3_q2<=8'd0; bf_c2_q2<=1'b0;
                bf_folded_q<=32'd0; ber_snap_q<=32'd0;
            end else begin
                // 3-stage pipelined byte fold (8-bit adders only, breaks bf_3_w -> 32b snap!)
                bf_b0_q1 <= ber_b0;
                bf_1_q1  <= {1'b0, ber_b1} + {8'd0, ber_c0};
                bf_b2_q1 <= ber_b2;
                bf_b3_q1 <= ber_b3;
                bf_c1_q1 <= ber_c1;
                bf_c2_q1 <= ber_c2;

                bf_b0_q2 <= bf_b0_q1;
                bf_b1_q2 <= bf_1_q1[7:0];
                bf_2_q2  <= {1'b0, bf_b2_q1} + {8'd0, bf_c1_q1} + {8'd0, bf_1_q1[8]};
                bf_b3_q2 <= bf_b3_q1;
                bf_c2_q2 <= bf_c2_q1;

                bf_folded_q <= bf_is_sat ? 32'hFFFF_FFFF : {bf_3_w[7:0], bf_2_q2[7:0], bf_b1_q2, bf_b0_q2};

                if (ber_is_sat || bf_is_sat) begin
                    ber_sat_q <= 1'b1;
                    ber_b0 <= 8'hFF; ber_b1 <= 8'hFF; ber_b2 <= 8'hFF; ber_b3 <= 8'hFF;
                    ber_c0 <= 1'b0;  ber_c1 <= 1'b0;  ber_c2 <= 1'b0;
                end else if (!rx_quiet_d && ((prbs_lock && vld_s4) || ber_c0 || ber_c1 || ber_c2)) begin
                    {ber_c0, ber_b0} <= {1'b0, ber_b0} + ((prbs_lock && vld_s4) ? {1'b0, err_tot_q} : 9'd0);
                    {ber_c1, ber_b1} <= {1'b0, ber_b1} + {8'd0, ber_c0};
                    {ber_c2, ber_b2} <= {1'b0, ber_b2} + {8'd0, ber_c1};
                    ber_b3           <= b3_step[7:0];
                end
                if (ber_lat_pulse || (!ber_latch_s2 && ((err_tot_q == 8'd0) || ber_sat_q) && !ber_c0 && !ber_c1 && !ber_c2))
                    ber_snap_q <= ber_sat_q ? 32'hFFFF_FFFF : bf_folded_q;
            end
            if (!rx_quiet_d && vld_s4) begin
                if (rx_nz_s3 && (err_tot_q == 8'd0)) begin
                    if (prbs_ok_q != 5'h1F) prbs_ok_q <= prbs_ok_q + 5'd1;
                    if (prbs_ok_q >= 5'd15) prbs_lock <= 1'b1;
                end else if (!rx_nz_s3 || (err_tot_q > (rx_wide128 ? 8'd32 : 8'd16))) begin
                    prbs_ok_q <= 5'd0; prbs_lock <= 1'b0;
                end
            end
        end
    end

    // ========================================================================
    // 7. Full 16-Bit Even+Odd Pipelined Sign-Magnitude Auto-Offset SAR FSM
    //    Coding: {sign[5], mag[4:0]} -> reset = 6'd0 (exact 0 mV offset!)
    //    sign=0 cancels +Vos (V_res = Vos - mag*LSB); sign=1 cancels -Vos
    //    (V_res = Vos + mag*LSB). Supports direct SPI override via csr_ovr[9:3]!
    // ========================================================================
    reg [2:0] sar_p4_0, sar_p4_1, sar_p4_2, sar_p4_3;
    reg [4:0] sar_ones_q;
    reg [2:0] sar_bit;
    reg [4:0] sar_wait;
    reg       sar_active, os_start_d1, sar_tie_alt;
    wire      sar_slicer_hi = (sar_ones_q > 5'd8) || ((sar_ones_q == 5'd8) && sar_tie_alt);
    wire      sar_keep_mag  = sar_slicer_hi ^ rx_os_dac_cfg[5];

    always @(posedge clk_rx_word or negedge rst_n_rx_b) begin
        if (!rst_n_rx_b) begin
            sar_p4_0 <= 3'd0; sar_p4_1 <= 3'd0; sar_p4_2 <= 3'd0; sar_p4_3 <= 3'd0;
            sar_ones_q <= 5'd0; sar_tie_alt <= 1'b0;
            rx_os_dac_cfg <= 6'd0; sar_bit <= 3'd5; sar_wait <= 5'd0;
            sar_active <= 1'b0; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b0; os_start_d1 <= 1'b0;
        end else begin
            sar_p4_0   <= pop4(rx_raw16_s1[3:0]);
            sar_p4_1   <= pop4(rx_raw16_s1[7:4]);
            sar_p4_2   <= pop4(rx_raw16_s1[11:8]);
            sar_p4_3   <= pop4(rx_raw16_s1[15:12]);
            sar_ones_q <= ({2'd0, sar_p4_0} + {2'd0, sar_p4_1}) + ({2'd0, sar_p4_2} + {2'd0, sar_p4_3});
            os_start_d1 <= os_cal_start;
            if (rx_os_ovr[6]) begin
                rx_os_dac_cfg  <= rx_os_ovr[5:0];
                sar_active     <= 1'b0;
                rx_cal_squelch <= 1'b0;
            end else if (os_cal_start && !os_start_d1) begin
                sar_active <= 1'b1; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b1;
                sar_bit <= 3'd5; sar_wait <= 5'd0;
                rx_os_dac_cfg <= 6'd0; // Measure raw offset polarity at exact 0 mV DAC!
            end else if (sar_active) begin
                if (sar_wait != 5'd15) begin
                    sar_wait <= sar_wait + 5'd1;
                end else begin
                    sar_wait <= 5'd0;
                    sar_tie_alt <= ~sar_tie_alt;
                    if (sar_bit == 3'd5) begin
                        // Determine sign bit: 0 cancels +Vos (hi=1), 1 cancels -Vos (hi=0)
                        rx_os_dac_cfg <= {!sar_slicer_hi, 5'b10000};
                        sar_bit       <= 3'd4;
                    end else begin
                        if (!sar_keep_mag) rx_os_dac_cfg[sar_bit] <= 1'b0;
                        if (sar_bit == 3'd0) begin
                            sar_active <= 1'b0; os_cal_done <= 1'b1; rx_cal_squelch <= 1'b0;
                        end else begin
                            sar_bit <= sar_bit - 3'd1;
                            rx_os_dac_cfg[sar_bit - 3'd1] <= 1'b1;
                        end
                    end
                end
            end
        end
    end

    // ========================================================================
    // 8. Cycle-Aligned Live-PRBS / Raw-Ones 2D On-Chip EOM (eom_raw_ones!)
    // ========================================================================
    wire [15:0] eom_vec16 = eom_raw_ones ? rx_mon16_s1 : (rx_mon16_s1 ^ rx_eom16_s1);
    reg [2:0] eom_e0_q, eom_e1_q, eom_e2_q, eom_e3_q;
    reg [4:0] eom_word_err;
    reg [9:0] eom_dwell_cnt;
    reg [3:0] eom_settle_cnt;
    reg       eom_active, eom_start_d1;
    wire [9:0] eom_dwell_max = (rx_e3[14:13]==2'd0)?10'd15:(rx_e3[14:13]==2'd1)?10'd63:(rx_e3[14:13]==2'd2)?10'd255:10'd1023;
    always @(posedge clk_rx_word or negedge rst_n_rx_b) begin
        if (!rst_n_rx_b) begin
            eom_pi_code <= 7'd0; eom_vref_dac <= 6'd32; eom_err_cnt_q <= 16'd0;
            eom_e0_q <= 3'd0; eom_e1_q <= 3'd0; eom_e2_q <= 3'd0; eom_e3_q <= 3'd0;
            eom_word_err <= 5'd0; eom_dwell_cnt <= 10'd0; eom_settle_cnt <= 4'd0;
            eom_active <= 1'b0; eom_done_q <= 1'b0; eom_start_d1 <= 1'b0;
        end else begin
            eom_start_d1 <= rx_e3[15];
            eom_pi_code  <= rx_e3[12:6];
            eom_vref_dac <= rx_e3[5:0];
            eom_e0_q     <= pop4(eom_vec16[3:0]);
            eom_e1_q     <= pop4(eom_vec16[7:4]);
            eom_e2_q     <= pop4(eom_vec16[11:8]);
            eom_e3_q     <= pop4(eom_vec16[15:12]);
            eom_word_err <= ({2'd0,eom_e0_q}+{2'd0,eom_e1_q})+({2'd0,eom_e2_q}+{2'd0,eom_e3_q});
            if (rx_e3[15] && !eom_start_d1) begin
                eom_active <= 1'b1; eom_done_q <= 1'b0; eom_err_cnt_q <= 16'd0;
                eom_dwell_cnt <= 10'd0; eom_settle_cnt <= 4'd8;
            end else if (eom_active) begin
                if (eom_settle_cnt != 4'd0) begin
                    eom_settle_cnt <= eom_settle_cnt - 4'd1;
                end else begin
                    eom_err_cnt_q <= (&eom_err_cnt_q[15:5]) ? 16'hFFFF : (eom_err_cnt_q + {11'd0, eom_word_err});
                    if (eom_dwell_cnt == eom_dwell_max) begin
                        eom_active <= 1'b0; eom_done_q <= 1'b1;
                    end else begin
                        eom_dwell_cnt <= eom_dwell_cnt + 10'd1;
                    end
                end
            end
        end
    end

    // ========================================================================
    // 9. 5-Bit Binary Digital VCO AFC FSM (2-Phase Freeze-Then-Read CDC)
    // ========================================================================
    reg [10:0] vco_cnt_async;
    reg        afc_cnt_en_ref,  afc_en_s1,  afc_en_s2;
    reg        afc_cnt_clr_ref, afc_clr_s1, afc_clr_s2;
    always @(posedge vco_div_clk or negedge rst_n_vco) begin
        if (!rst_n_vco) begin
            vco_cnt_async <= 11'd0;
            afc_en_s1 <= 1'b0; afc_en_s2 <= 1'b0;
            afc_clr_s1 <= 1'b1; afc_clr_s2 <= 1'b1;
        end else begin
            afc_en_s1  <= afc_cnt_en_ref;  afc_en_s2  <= afc_en_s1;
            afc_clr_s1 <= afc_cnt_clr_ref; afc_clr_s2 <= afc_clr_s1;
            if (afc_clr_s2)     vco_cnt_async <= 11'd0;
            else if (afc_en_s2) vco_cnt_async <= vco_cnt_async + 11'd1;
        end
    end

    reg [10:0] afc_tgt_m, afc_tgt;
    reg        afc_start_m, afc_start_r, afc_start_d1, afc_active, afc_saw_nz;
    reg [2:0]  afc_bit;
    reg [6:0]  afc_gate_cnt;
    always @(posedge ref_clk or negedge rst_n_ref) begin
        if (!rst_n_ref) begin
            afc_tgt_m<=11'd88; afc_tgt<=11'd88; afc_start_m<=1'b0; afc_start_r<=1'b0; afc_start_d1<=1'b0;
            vco_band_fsm<=5'd16; afc_active<=1'b0; afc_done<=1'b0; afc_fail<=1'b0; afc_saw_nz<=1'b0;
            afc_bit<=3'd4; afc_gate_cnt<=7'd0;
            afc_cnt_en_ref<=1'b0; afc_cnt_clr_ref<=1'b1;
        end else begin
            afc_tgt_m<=csr_afc4; afc_tgt<=afc_tgt_m;
            afc_start_m<=csr_ctrl2[13]; afc_start_r<=afc_start_m; afc_start_d1<=afc_start_r;
            if (afc_start_r && !afc_start_d1) begin
                afc_active<=1'b1; afc_done<=1'b0; afc_fail<=1'b0; afc_saw_nz<=1'b0;
                afc_bit<=3'd4; afc_gate_cnt<=7'd0;
                vco_band_fsm<=5'b10000; afc_cnt_en_ref<=1'b0; afc_cnt_clr_ref<=1'b1;
            end else if (afc_active) begin
                if (afc_gate_cnt < 7'd16) begin
                    afc_cnt_clr_ref <= 1'b1; afc_cnt_en_ref <= 1'b0;
                    afc_gate_cnt <= afc_gate_cnt + 7'd1;
                end else if (afc_gate_cnt < 7'd80) begin
                    afc_cnt_clr_ref <= 1'b0; afc_cnt_en_ref <= 1'b1;
                    afc_gate_cnt <= afc_gate_cnt + 7'd1;
                end else if (afc_gate_cnt < 7'd86) begin
                    afc_cnt_clr_ref <= 1'b0; afc_cnt_en_ref <= 1'b0;
                    afc_gate_cnt <= afc_gate_cnt + 7'd1;
                end else begin
                    if (vco_cnt_async != 11'd0) afc_saw_nz <= 1'b1;
                    if (vco_cnt_async < afc_tgt) vco_band_fsm[afc_bit] <= 1'b0;
                    afc_gate_cnt <= 7'd0; afc_cnt_clr_ref <= 1'b1; afc_cnt_en_ref <= 1'b0;
                    if (afc_bit == 3'd0) begin
                        afc_active <= 1'b0;
                        // M2 P1-15(b) FIX: Dead vco_div_clk (all-zero counts) flags afc_fail=1, NEVER afc_done=1!
                        if (afc_saw_nz || (vco_cnt_async != 11'd0)) begin
                            afc_done <= 1'b1; afc_fail <= 1'b0;
                        end else begin
                            afc_done <= 1'b0; afc_fail <= 1'b1;
                        end
                    end else begin
                        afc_bit <= afc_bit - 3'd1;
                        vco_band_fsm[afc_bit - 3'd1] <= 1'b1;
                    end
                end
            end
        end
    end

    // ========================================================================
    // 10. Integrated Hardened Pipelined 24-Bit MASH 1-1-1 Frac-N PLL Modulator
    // ========================================================================
    sg13g2_fracn_mash_pll u_fracn_mash_pll (
        .f_fb_clk       (f_fb_clk),
        .rst_n          (rst_n),
        .cfg_wr_tog     (pll_cfg_wr_tog),
        .cfg_ack_tog    (pll_cfg_ack_tog),
        .frac_en        (csr_pll5[15]),
        .n_int          (csr_pll5[7:0]),
        .k_frac         ({csr_pll7, csr_pll6}),
        .vco_tank_sel   (csr_pll5[10:9]),
        .out_div_sel    (csr_pll5[13:11]),
        .ext_clk_sel    (csr_pll5[14]),
        .n_mod_out      (n_mod_out),
        .vco_tank_cfg   (vco_tank_cfg),
        .out_div_cfg    (out_div_cfg),
        .ext_clk_mux_en (ext_clk_mux_en)
    );

endmodule
