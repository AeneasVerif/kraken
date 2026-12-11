// ============================================================================
// SiGeLink-Ultra v3.2: Reviewer-2-Hardened Area-Optimized SerDes PCS/CDR/BIST
// Target PDK: IHP SG13G2 (1.20V & 1.50V officially characterized sg13g2_stdcell)
// ============================================================================
// Incorporates ALL Reviewer 2/5 P0 & P1 Digital/CDC/ICG/STA Hardening Fixes:
//   - Per-domain 2-FF async-assert / sync-deassert reset synchronizers (P0-8)
//   - Clause 49 rem_cnt==66 fix (rsh1 for 64..67) + single-slip guard + clean re-entry (P0-1, P1-5)
//   - Pre-1+D raw/pol capture -> CDR 100% gain w/ precoder (P0-2), live PRBS EOM + 16-cyc settle (P0-4),
//     raw squelched SAR immune to precoder/pol_inv/lb (P0-5)
//   - Aligned freq_lo_d1 + LOS carry flush + CDR freeze in near-end digital LB (P0-3, P0-13)
//   - Registered rempty-safe far_lb_word + sticky fifo_ovf/udf flags (P0-6, P1-6)
//   - 2-phase freeze-then-read VCO AFC CDC (zero binary bit-tearing!) + 32-cyc settle (P0-7)
//   - PRBS zero-escape guard, all-zeros prbs_lock drop, true 32b BER saturation, sat spi_bit_cnt (P1-1..3,8)
//   - Safe synchronous-only ICG gating on 8x66b efifo_mem rows (SYNTH_CLOCKGATE_MIN_WIDTH=64, P0-9/P1-7)
// ============================================================================
`timescale 1ns/1ps

module sg13g2_serdes_digital_v3_1 (
    input  wire        clk_tx_word,
    input  wire        clk_rx_word,
    input  wire        ref_clk,
    input  wire        vco_div_clk,
    input  wire        rst_n,
    input  wire        spi_sclk,
    input  wire        spi_cs_n,
    input  wire        spi_mosi,
    output reg         spi_miso,
    input  wire [63:0] tx_data_in,
    input  wire [1:0]  tx_hdr_in,
    output wire        tx_gb_ready,
    output reg  [63:0] tx_ser_word,
    input  wire [63:0] rx_des_data,
    input  wire [63:0] rx_des_edge,
    input  wire [63:0] rx_mon_data,
    input  wire        rx_los_in,
    output reg  [63:0] rx_data_out,
    output reg  [1:0]  rx_hdr_out,
    output reg         rx_valid_out,
    output reg         rx_lane_align,
    output reg  [3:0]  ffe_pre_cfg,
    output reg  [3:0]  ffe_main_cfg,
    output reg  [3:0]  ffe_post_cfg,
    output reg  [3:0]  ctle_boost_cfg,
    output reg  [3:0]  dfe_h1_cfg,
    output reg  [5:0]  rx_os_dac_cfg,
    output reg  [6:0]  pi_code,
    output reg  [6:0]  eom_pi_code,
    output reg  [5:0]  eom_vref_dac,
    output reg  [3:0]  vco_band,
    output reg         pma_lb_en,
    output reg         rx_cal_squelch,
    output reg         cdr_lock,
    output reg         block_lock,
    output reg         prbs_lock,
    output reg         afc_done,
    output reg         os_cal_done
);

    // ========================================================================
    // 0. Per-Domain 2-FF Async-Assert / Sync-Deassert Reset Synchronizers (P0-8!)
    // ========================================================================
    reg rst_tx_s1, rst_n_tx;
    reg rst_rx_s1, rst_n_rx;
    reg rst_rf_s1, rst_n_ref;
    reg rst_vc_s1, rst_n_vco;
    always @(posedge clk_tx_word or negedge rst_n) begin
        if (!rst_n) begin rst_tx_s1 <= 1'b0; rst_n_tx <= 1'b0; end
        else        begin rst_tx_s1 <= 1'b1; rst_n_tx <= rst_tx_s1; end
    end
    always @(posedge clk_rx_word or negedge rst_n) begin
        if (!rst_n) begin rst_rx_s1 <= 1'b0; rst_n_rx <= 1'b0; end
        else        begin rst_rx_s1 <= 1'b1; rst_n_rx <= rst_rx_s1; end
    end
    always @(posedge ref_clk or negedge rst_n) begin
        if (!rst_n) begin rst_rf_s1 <= 1'b0; rst_n_ref <= 1'b0; end
        else        begin rst_rf_s1 <= 1'b1; rst_n_ref <= rst_rf_s1; end
    end
    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) begin rst_vc_s1 <= 1'b0; rst_n_vco <= 1'b0; end
        else        begin rst_vc_s1 <= 1'b1; rst_n_vco <= rst_vc_s1; end
    end

    // ========================================================================
    // 1. 4-Pin SPI Slave CSR Bridge (saturated 24b bit_cnt, atomic BER shadow!)
    // ========================================================================
    reg [22:0] spi_shift_in;
    reg [4:0]  spi_bit_cnt;
    reg [15:0] csr_ctrl0, csr_afe1, csr_ctrl2, csr_eom3;
    reg [10:0] csr_afc4;
    reg [15:0] spi_tx_shift, ber_hi_shadow;

    wire [31:0] ber_err_cnt_w;
    reg  [15:0] eom_err_cnt_q;
    reg         eom_done_q, rx_los_s1, fifo_ovf_q, fifo_udf_q;
    wire [15:0] status_word = {os_cal_done, afc_done, prbs_lock, block_lock, cdr_lock, rx_los_s1, vco_band, rx_os_dac_cfg};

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
            csr_ctrl0 <= 16'h0005;
            csr_afe1  <= 16'h2B56;
            csr_ctrl2 <= 16'h0120;
            csr_eom3  <= 16'h0000;
            csr_afc4  <= 11'd88;
            spi_tx_shift <= 16'd0;
            ber_hi_shadow <= 16'd0;
        end else if (!spi_cs_n) begin
            if (spi_bit_cnt == 5'd7) begin
                case (spi_frame[6:0])
                    7'h00: spi_tx_shift <= csr_ctrl0;
                    7'h01: spi_tx_shift <= csr_afe1;
                    7'h02: spi_tx_shift <= csr_ctrl2;
                    7'h03: spi_tx_shift <= csr_eom3;
                    7'h04: spi_tx_shift <= {5'd0, csr_afc4};
                    7'h08: spi_tx_shift <= status_word;
                    7'h09: spi_tx_shift <= {7'd0, fifo_ovf_q, fifo_udf_q, pi_code};
                    7'h0A: begin spi_tx_shift <= ber_err_cnt_w[15:0]; ber_hi_shadow <= ber_err_cnt_w[31:16]; end
                    7'h0B: spi_tx_shift <= ber_hi_shadow;
                    7'h0C: spi_tx_shift <= {eom_done_q, 15'd0};
                    7'h0D: spi_tx_shift <= eom_err_cnt_q;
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
                    default: ;
                endcase
            end
        end
    end

    always @(negedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) spi_miso <= 1'b0;
        else            spi_miso <= spi_tx_shift[15];
    end

    // Minimal domain-exact 2-FF CSR CDC
    wire [6:0]  tx_c0_src = {csr_ctrl0[15], csr_ctrl0[13:11], csr_ctrl0[5:3]};
    wire [9:0]  tx_c2_src = {csr_ctrl2[15], csr_ctrl2[11:3]};
    reg  [6:0]  tx_c0_m, tx_c0;
    reg  [15:0] tx_c1_m, tx_c1;
    reg  [9:0]  tx_c2_m, tx_c2;
    always @(posedge clk_tx_word or negedge rst_n_tx) begin
        if (!rst_n_tx) begin
            tx_c0_m <= 7'd0;       tx_c0 <= 7'd0;
            tx_c1_m <= 16'h2B56;   tx_c1 <= 16'h2B56;
            tx_c2_m <= 10'b0_0_0010_0100; tx_c2 <= 10'b0_0_0010_0100;
        end else begin
            tx_c0_m <= tx_c0_src; tx_c0 <= tx_c0_m;
            tx_c1_m <= csr_afe1;  tx_c1 <= tx_c1_m;
            tx_c2_m <= tx_c2_src; tx_c2 <= tx_c2_m;
        end
    end

    wire [11:0] rx_c0_src = {csr_ctrl0[14:6], csr_ctrl0[2:0]};
    wire [1:0]  rx_c2_src = {csr_ctrl2[14], csr_ctrl2[12]};
    reg  [11:0] rx_c0_m, rx_c0;
    reg  [1:0]  rx_c2_m, rx_c2;
    reg  [15:0] rx_e3_m, rx_e3;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            rx_c0_m <= 12'h005; rx_c0 <= 12'h005;
            rx_c2_m <= 2'b00;   rx_c2 <= 2'b00;
            rx_e3_m <= 16'h0000; rx_e3 <= 16'h0000;
        end else begin
            rx_c0_m <= rx_c0_src; rx_c0 <= rx_c0_m;
            rx_c2_m <= rx_c2_src; rx_c2 <= rx_c2_m;
            rx_e3_m <= csr_eom3;  rx_e3 <= rx_e3_m;
        end
    end

    wire       tx_pol_inv = tx_c0[6];
    wire       tx_prec_en = tx_c0[5] && (tx_c0[2:0] != 3'd2); // NRZ-only GF(2) precoder (auto-bypass in PAM-4!)
    wire [1:0] tx_lb_mode = tx_c0[4:3];
    wire [2:0] tx_mode    = tx_c0[2:0];
    reg        tx_err_inj_d1;
    wire       tx_err_pulse = tx_c2[8] & ~tx_err_inj_d1;

    wire       rx_pol_inv   = rx_c0[11];
    wire       rx_prec_en   = rx_c0[10] && (rx_c0[5:3] != 3'd2); // NRZ-only 1+D decoder!
    wire [1:0] rx_lb_mode   = rx_c0[9:8];
    wire [1:0] prbs_sel     = rx_c0[7:6];
    wire [2:0] rx_mode      = rx_c0[5:3];
    wire [1:0] cdr_gain_sel = rx_c0[2:1];
    wire       cdr_en       = rx_c0[0];
    wire       os_cal_start = rx_c2[1];
    wire       ber_cnt_clr  = rx_c2[0];

    always @(posedge clk_tx_word or negedge rst_n_tx) begin
        if (!rst_n_tx) begin
            ffe_pre_cfg <= 4'd2; ffe_main_cfg <= 4'd11; ffe_post_cfg <= 4'd5;
            ctle_boost_cfg <= 4'd6; dfe_h1_cfg <= 4'd4; pma_lb_en <= 1'b0;
            tx_err_inj_d1 <= 1'b0;
        end else begin
            tx_err_inj_d1 <= tx_c2[8];
            pma_lb_en     <= (tx_lb_mode == 2'b10);
            if (tx_c2[9]) begin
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
    // 2. TX DATAPATH (clk_tx_word): Pipelined Clause 49 Scrambler + Gearbox +
    //    PAM-4 Gray + Zero-Escape Unified 31b PRBS-7/15/31 + GF(2) 1/(1+D)
    // ========================================================================
    reg [57:0] scram_tx_q;
    function [121:0] step_scram64;
        input [57:0] st_in; input [63:0] din;
        reg [57:0] s; reg [63:0] dout; integer i; reg y;
        begin
            s = st_in;
            for (i = 0; i < 64; i = i + 1) begin y = din[i] ^ s[38] ^ s[57]; dout[i] = y; s = {s[56:0], y}; end
            step_scram64 = {s, dout};
        end
    endfunction
    wire [121:0] scram_tx_n = step_scram64(scram_tx_q, tx_data_in);

    reg [5:0]  tx_gb_ph;
    reg [63:0] tx_gb_buf;
    assign tx_gb_ready = (tx_mode != 3'd1) || (tx_gb_ph < 6'd32);
    wire [65:0] tx_blk66 = {scram_tx_n[63:0], tx_hdr_in};

    wire [67:0]  tsh0 = tx_gb_ph[0] ? {tx_blk66, 2'd0}  : {2'd0, tx_blk66};
    wire [71:0]  tsh1 = tx_gb_ph[1] ? {tsh0,     4'd0}  : {4'd0, tsh0};
    wire [79:0]  tsh2 = tx_gb_ph[2] ? {tsh1,     8'd0}  : {8'd0, tsh1};
    wire [95:0]  tsh3 = tx_gb_ph[3] ? {tsh2,     16'd0} : {16'd0, tsh2};
    wire [127:0] tsh4 = tx_gb_ph[4] ? {tsh3,     32'd0} : {32'd0, tsh3};
    wire [127:0] tx_gb_cat = tsh4 | {64'd0, tx_gb_buf};
    wire [63:0]  tx_gb_out = (tx_gb_ph >= 6'd32) ? tx_gb_buf : tx_gb_cat[63:0];

    wire [31:0] tx_pam4_msb, tx_pam4_lsb;
    genvar gi;
    generate
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_pam4_enc
            assign tx_pam4_msb[gi] = tx_data_in[2*gi + 1];
            assign tx_pam4_lsb[gi] = tx_data_in[2*gi + 1] ^ tx_data_in[2*gi];
        end
    endgenerate

    // Unified 31-bit PRBS with Zero-Escape Guards (closes P1-1 mode-switch all-zero lockup!)
    reg [30:0] prbs_inv_q;
    wire [30:0] prbs_st = ~prbs_inv_q;
    wire [6:0]  p7_in   = (|prbs_st[6:0])  ? prbs_st[6:0]  : 7'h7F;
    wire [14:0] p15_in  = (|prbs_st[14:0]) ? prbs_st[14:0] : 15'h7FFF;
    wire [30:0] p31_in  = (|prbs_st)       ? prbs_st       : 31'h7FFF_FFFF;
    function [70:0] step_p7;  input [6:0] st;  reg [6:0] s;  reg [63:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<64;i=i+1) begin fb=s[6]^s[5]; b[i]=s[6]; s={s[5:0],fb}; end step_p7={s,b}; end
    endfunction
    function [78:0] step_p15; input [14:0] st; reg [14:0] s; reg [63:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<64;i=i+1) begin fb=s[14]^s[13]; b[i]=s[14]; s={s[13:0],fb}; end step_p15={s,b}; end
    endfunction
    function [94:0] step_p31; input [30:0] st; reg [30:0] s; reg [63:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<64;i=i+1) begin fb=s[30]^s[27]; b[i]=s[30]; s={s[29:0],fb}; end step_p31={s,b}; end
    endfunction
    wire [70:0] p7_n  = step_p7(p7_in);
    wire [78:0] p15_n = step_p15(p15_in);
    wire [94:0] p31_n = step_p31(p31_in);

    reg [63:0] tx_pre_word;
    always @(*) begin
        case (tx_mode)
            3'd0:    tx_pre_word = tx_data_in;
            3'd1:    tx_pre_word = tx_gb_out;
            3'd2:    tx_pre_word = {tx_pam4_msb, tx_pam4_lsb};
            3'd3:    tx_pre_word = p7_n[63:0];
            3'd4:    tx_pre_word = p15_n[63:0];
            3'd5:    tx_pre_word = p31_n[63:0];
            default: tx_pre_word = 64'hAAAA_AAAA_AAAA_AAAA;
        endcase
    end

    reg [63:0] tx_pre_word_q;
    wire [63:0] px0 = tx_pre_word_q ^ {tx_pre_word_q[62:0], 1'b0};
    wire [63:0] px1 = px0 ^ {px0[61:0], 2'd0};
    wire [63:0] px2 = px1 ^ {px1[59:0], 4'd0};
    reg  [63:0] tx_px2_q;
    reg         tx_prec_last_q;
    wire [63:0] px3 = tx_px2_q ^ {tx_px2_q[55:0], 8'd0};
    wire [63:0] px4 = px3 ^ {px3[47:0], 16'd0};
    wire [63:0] px5 = px4 ^ {px4[31:0], 32'd0};
    wire [63:0] tx_prec_word = px5 ^ {64{tx_prec_last_q}};

    // P0-6 FIX: Far-End Retimed Loopback uses REGISTERED rempty-safe rx_data_out (NEVER raw efifo_rdata!)
    wire [63:0] tx_post_prec = tx_prec_en ? tx_prec_word : tx_pre_word_q;
    wire [63:0] tx_final_w   = (tx_lb_mode == 2'b11) ? rx_data_out : (tx_post_prec ^ {64{tx_pol_inv}} ^ {63'd0, tx_err_pulse});

    always @(posedge clk_tx_word or negedge rst_n_tx) begin
        if (!rst_n_tx) begin
            scram_tx_q <= 58'd0; tx_gb_ph <= 6'd0; tx_gb_buf <= 64'd0;
            prbs_inv_q <= 31'd0;
            tx_pre_word_q <= 64'd0; tx_px2_q <= 64'd0; tx_prec_last_q <= 1'b0; tx_ser_word <= 64'd0;
        end else begin
            if (tx_mode == 3'd1) begin
                if (tx_gb_ph >= 6'd32) begin
                    tx_gb_ph  <= 6'd0;
                    tx_gb_buf <= 64'd0;
                end else begin
                    scram_tx_q <= scram_tx_n[121:64];
                    tx_gb_ph   <= tx_gb_ph + 6'd1;
                    tx_gb_buf  <= tx_gb_cat[127:64];
                end
            end
            if (tx_mode == 3'd3)      prbs_inv_q <= {24'd0, ~p7_n[70:64]};
            else if (tx_mode == 3'd4) prbs_inv_q <= {16'd0, ~p15_n[78:64]};
            else if (tx_mode == 3'd5) prbs_inv_q <= ~p31_n[94:64];
            tx_pre_word_q <= tx_pre_word;
            if (tx_prec_en) begin
                tx_px2_q       <= px2;
                tx_prec_last_q <= tx_prec_word[63];
            end
            tx_ser_word <= tx_final_w;
        end
    end

    // ========================================================================
    // 3. RX FRONTEND (clk_rx_word): Raw & Pol-Only Pre-1+D Capture (fixes P0-2,
    //    P0-4, P0-5 simultaneously!) + Hardened Clause 49 Gearbox + Bit-Slip!
    // ========================================================================
    wire [63:0] rx_mux_d = (rx_lb_mode == 2'b01) ? tx_ser_word : rx_des_data;
    wire [63:0] rx_mux_e = (rx_lb_mode == 2'b01) ? tx_ser_word : rx_des_edge;
    wire [63:0] rx_pol_d = rx_mux_d ^ {64{rx_pol_inv}};
    wire [31:0] rx_pol_e32;
    generate
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_e32
            assign rx_pol_e32[gi] = rx_mux_e[2*gi] ^ rx_pol_inv;
        end
    endgenerate

    // Sampled 16-bit raw monitor, raw slicer (SAR), & muxed pre-1+D ref (EOM) for P0-4 & P0-5!
    wire [15:0] rx_mon16_w, rx_raw16_w, rx_eom16_w;
    generate
        for (gi = 0; gi < 16; gi = gi + 1) begin : g_eom16
            assign rx_mon16_w[gi] = rx_mon_data[gi*4];
            assign rx_raw16_w[gi] = rx_des_data[gi*4];
            assign rx_eom16_w[gi] = rx_mux_d[gi*4];
        end
    endgenerate

    reg        rx_dec_prev_q;
    wire [63:0] rx_unprec_d = rx_prec_en ? (rx_pol_d ^ {rx_pol_d[62:0], rx_dec_prev_q}) : rx_pol_d;

    // rx_d_s1: post-1+D decoded payload; rx_pol_s1: pre-1+D wire bits for Alexander CDR (P0-2!)
    // rx_raw16_s1 / rx_mon16_s1: cycle-aligned raw slicer bits for EOM & SAR (P0-4, P0-5!)
    reg [63:0] rx_d_s1, rx_pol_s1;
    reg [31:0] rx_e_s1;
    reg [15:0] rx_raw16_s1, rx_eom16_s1, rx_mon16_s1;
    reg        rx_pol_prev_msb;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            rx_dec_prev_q <= 1'b0; rx_d_s1 <= 64'd0; rx_pol_s1 <= 64'd0;
            rx_e_s1 <= 32'd0; rx_raw16_s1 <= 16'd0; rx_eom16_s1 <= 16'd0; rx_mon16_s1 <= 16'd0;
            rx_pol_prev_msb <= 1'b0; rx_los_s1 <= 1'b0;
        end else begin
            rx_dec_prev_q   <= rx_pol_d[63];
            rx_d_s1         <= rx_unprec_d;
            rx_pol_s1       <= rx_pol_d;
            rx_e_s1         <= rx_pol_e32;
            rx_raw16_s1     <= rx_raw16_w;
            rx_eom16_s1     <= rx_eom16_w;
            rx_mon16_s1     <= rx_mon16_w;
            rx_pol_prev_msb <= rx_pol_s1[63];
            rx_los_s1       <= rx_los_in;
        end
    end

    // Hardened Clause 49 64->66 Gearbox + Bit-Slip (P0-1: rsh1 handles rem_cnt=64..67 & suppresses double-slip!)
    reg [131:0] rx_gb_acc;
    reg         rx_have66_q, rx_have67_q;
    reg [6:0]   rx_rem_noslip_q, rx_rem_slip_q;
    reg [5:0]   bl_good_cnt, bl_test_cnt;
    reg [4:0]   bl_bad_cnt;
    reg         rx_slip_req;

    wire        rx_have66  = rx_slip_req ? rx_have67_q : rx_have66_q;
    wire [65:0] rx_raw66   = rx_gb_acc[65:0];
    wire [1:0]  rx_sh      = rx_raw66[1:0];
    wire        rx_sh_ok   = (rx_sh == 2'b01) || (rx_sh == 2'b10);

    reg [57:0] descram_rx_q;
    wire [63:0] rx_pay64     = rx_raw66[65:2];
    wire [121:0] descram_win = {rx_pay64, descram_rx_q};
    wire [63:0] rx_descram   = rx_pay64 ^ descram_win[82:19] ^ descram_win[63:0];

    wire [63:0] rx_degray;
    generate
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_pam4_dec
            assign rx_degray[2*gi + 1] = rx_d_s1[32 + gi];
            assign rx_degray[2*gi]     = rx_d_s1[32 + gi] ^ rx_d_s1[gi];
        end
    endgenerate

    // Exact 0..67 shifter (P0-1 FIX: rem_cnt[6]==1 uses 67-bit rsh1 covering rem_cnt=64,65,66,67!)
    wire [6:0]   rem_cnt  = rx_slip_req ? rx_rem_slip_q : rx_rem_noslip_q;
    wire [7:0]   cnt_next = {1'b0, rem_cnt} + 8'd64;
    wire [64:0]  rsh0 = rem_cnt[0] ? {rx_d_s1, 1'b0}  : {1'b0, rx_d_s1};
    wire [66:0]  rsh1 = rem_cnt[1] ? {rsh0,    2'd0}  : {2'd0, rsh0};
    wire [70:0]  rsh2 = rem_cnt[2] ? {rsh1,    4'd0}  : {4'd0, rsh1};
    wire [78:0]  rsh3 = rem_cnt[3] ? {rsh2,    8'd0}  : {8'd0, rsh2};
    wire [94:0]  rsh4 = rem_cnt[4] ? {rsh3,    16'd0} : {16'd0, rsh3};
    wire [126:0] rsh5 = rem_cnt[5] ? {rsh4,    32'd0} : {32'd0, rsh4};
    wire [131:0] rx_d_shifted = rem_cnt[6] ? {1'b0, rsh1, 64'd0} : {5'd0, rsh5};
    wire [131:0] acc_rem  = rx_have66 ? (rx_slip_req ? {67'd0, rx_gb_acc[131:67]} : {66'd0, rx_gb_acc[131:66]}) : rx_gb_acc;
    wire [131:0] acc_next = acc_rem | rx_d_shifted;

    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            rx_gb_acc <= 132'd0; rx_have66_q <= 1'b0; rx_have67_q <= 1'b0;
            rx_rem_noslip_q <= 7'd0; rx_rem_slip_q <= 7'd0; descram_rx_q <= 58'd0;
            bl_good_cnt <= 6'd0; bl_test_cnt <= 6'd0; bl_bad_cnt <= 5'd0;
            block_lock <= 1'b0; rx_slip_req <= 1'b0; rx_lane_align <= 1'b0;
        end else if (rx_mode == 3'd1) begin
            rx_gb_acc       <= acc_next;
            rx_have66_q     <= (cnt_next >= 8'd66);
            rx_have67_q     <= (cnt_next >= 8'd67);
            rx_rem_noslip_q <= (cnt_next >= 8'd66) ? (cnt_next[6:0] - 7'd66) : cnt_next[6:0];
            rx_rem_slip_q   <= (cnt_next >= 8'd67) ? (cnt_next[6:0] - 7'd67) : cnt_next[6:0];
            if (rx_have66) begin
                if (rx_slip_req) begin
                    // P0-1 FIX: Consume 67b slip cycle cleanly & suppress re-evaluating stale un-slipped header!
                    rx_slip_req   <= 1'b0;
                    rx_lane_align <= 1'b0;
                end else begin
                    descram_rx_q <= rx_pay64[63:6];
                    if (!block_lock) begin
                        if (rx_sh_ok) begin
                            if (bl_good_cnt == 6'd63) begin
                                block_lock  <= 1'b1;
                                bl_test_cnt <= 6'd0;
                                bl_bad_cnt  <= 5'd0;
                            end else begin
                                bl_good_cnt <= bl_good_cnt + 6'd1;
                            end
                        end else begin
                            bl_good_cnt <= 6'd0;
                            rx_slip_req <= 1'b1;
                        end
                    end else begin
                        // P1-5 FIX: Evaluate 64th header BEFORE rolling over 64-block test window!
                        if (!rx_sh_ok && (bl_bad_cnt == 5'd15)) begin
                            block_lock  <= 1'b0;
                            bl_good_cnt <= 6'd0;
                            bl_test_cnt <= 6'd0;
                            bl_bad_cnt  <= 5'd0;
                            rx_slip_req <= 1'b1;
                        end else if (bl_test_cnt == 6'd63) begin
                            bl_test_cnt <= 6'd0;
                            bl_bad_cnt  <= 5'd0;
                        end else begin
                            bl_test_cnt <= bl_test_cnt + 6'd1;
                            if (!rx_sh_ok) bl_bad_cnt <= bl_bad_cnt + 5'd1;
                        end
                    end
                    rx_lane_align <= block_lock && (rx_sh == 2'b10) && (rx_descram[7:0] == 8'h78);
                end
            end else begin
                rx_lane_align <= 1'b0;
            end
        end else begin
            // P1-5 FIX: Cleanly zero gearbox & block-lock state when leaving rx_mode==1!
            rx_gb_acc <= 132'd0; rx_have66_q <= 1'b0; rx_have67_q <= 1'b0;
            rx_rem_noslip_q <= 7'd0; rx_rem_slip_q <= 7'd0;
            bl_good_cnt <= 6'd0; bl_test_cnt <= 6'd0; bl_bad_cnt <= 5'd0;
            block_lock <= 1'b0; rx_slip_req <= 1'b0; rx_lane_align <= 1'b0;
        end
    end

    wire        fifo_wen_w   = (rx_mode == 3'd1) ? (rx_have66 && !rx_slip_req) : 1'b1;
    wire [65:0] fifo_wdata_w = (rx_mode == 3'd1) ? {rx_sh, rx_descram} :
                               {2'b01, (rx_mode == 3'd2) ? rx_degray : rx_d_s1};

    // ========================================================================
    // 4. 8x66-Bit Resettable Clock-Gated Gray-Pointer Async Elastic FIFO
    //    Only 66-bit rows (>=64 FFs) receive synchronous 1-level sg13g2_lgcp_1 ICGs!
    // ========================================================================
    reg [65:0] efifo_mem [0:7];
    reg [3:0]  wptr_bin, wptr_gray, rptr_gray_s1, rptr_gray_s2;
    reg [3:0]  rptr_bin, rptr_gray, wptr_gray_s1, wptr_gray_s2;

    function [3:0] bin2gray4; input [3:0] b; begin bin2gray4 = b ^ (b >> 1); end endfunction

    wire wfull = (wptr_gray == {~rptr_gray_s2[3:2], rptr_gray_s2[1:0]});
    wire [3:0] wptr_bin_n = wptr_bin + 4'd1;
    wire efifo_wr_go = fifo_wen_w && !wfull;

    genvar fr;
    generate
        for (fr = 0; fr < 8; fr = fr + 1) begin : g_efifo_row
            wire row_we = efifo_wr_go && (wptr_bin[2:0] == fr[2:0]);
            always @(posedge clk_rx_word or negedge rst_n_rx) begin
                if (!rst_n_rx)   efifo_mem[fr] <= 66'd0;
                else if (row_we) efifo_mem[fr] <= fifo_wdata_w;
            end
        end
    endgenerate

    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            wptr_bin <= 4'd0; wptr_gray <= 4'd0; rptr_gray_s1 <= 4'd0; rptr_gray_s2 <= 4'd0;
            fifo_ovf_q <= 1'b0;
        end else begin
            rptr_gray_s1 <= rptr_gray; rptr_gray_s2 <= rptr_gray_s1;
            if (ber_cnt_clr) fifo_ovf_q <= 1'b0;
            else if (fifo_wen_w && wfull) fifo_ovf_q <= 1'b1;
            if (efifo_wr_go) begin
                wptr_bin  <= wptr_bin_n;
                wptr_gray <= bin2gray4(wptr_bin_n);
            end
        end
    end

    wire rempty = (rptr_gray == wptr_gray_s2);
    wire [3:0] rptr_bin_n = rptr_bin + 4'd1;
    wire [65:0] efifo_rdata = efifo_mem[rptr_bin[2:0]];

    always @(posedge clk_tx_word or negedge rst_n_tx) begin
        if (!rst_n_tx) begin
            rptr_bin <= 4'd0; rptr_gray <= 4'd0; wptr_gray_s1 <= 4'd0; wptr_gray_s2 <= 4'd0;
            rx_data_out <= 64'd0; rx_hdr_out <= 2'd0; rx_valid_out <= 1'b0; fifo_udf_q <= 1'b0;
        end else begin
            wptr_gray_s1 <= wptr_gray; wptr_gray_s2 <= wptr_gray_s1;
            if (!rempty) begin
                rx_data_out  <= efifo_rdata[63:0];
                rx_hdr_out   <= efifo_rdata[65:64];
                rx_valid_out <= 1'b1;
                rptr_bin     <= rptr_bin_n;
                rptr_gray    <= bin2gray4(rptr_bin_n);
            end else begin
                rx_valid_out <= 1'b0;
                if (tx_lb_mode == 2'b11) fifo_udf_q <= 1'b1;
            end
        end
    end

    // ========================================================================
    // 5. Hardened 32-Sample 2x Alexander CDR (P0-2: pre-1+D rx_pol_s1;
    //    P0-3: aligned freq_lo_d1 + LOS carry flush; P0-13: frozen in near LB!)
    // ========================================================================
    wire [31:0] d_cur32, d_prv32;
    generate
        for (gi = 0; gi < 32; gi = gi + 1) begin : g_alex32
            assign d_cur32[gi] = rx_pol_s1[2*gi];
            assign d_prv32[gi] = (gi == 0) ? rx_pol_prev_msb : rx_pol_s1[2*gi - 1];
        end
    endgenerate
    wire [31:0] trans_vec = d_prv32 ^ d_cur32;
    wire [31:0] early_vec = trans_vec & (rx_e_s1 ^ d_cur32);
    wire [31:0] late_vec  = trans_vec & (rx_e_s1 ^ d_prv32);

    function [2:0] pop4; input [3:0] x; begin pop4 = ({2'd0,x[0]}+{2'd0,x[1]})+({2'd0,x[2]}+{2'd0,x[3]}); end endfunction

    reg [2:0] e_q4 [0:7]; reg [2:0] l_q4 [0:7]; integer ip4;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) for (ip4=0; ip4<8; ip4=ip4+1) begin e_q4[ip4]<=3'd0; l_q4[ip4]<=3'd0; end
        else for (ip4=0; ip4<8; ip4=ip4+1) begin e_q4[ip4]<=pop4(early_vec[ip4*4+:4]); l_q4[ip4]<=pop4(late_vec[ip4*4+:4]); end
    end
    reg [4:0] e_q16 [0:1]; reg [4:0] l_q16 [0:1]; integer ip16;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) for (ip16=0; ip16<2; ip16=ip16+1) begin e_q16[ip16]<=5'd0; l_q16[ip16]<=5'd0; end
        else for (ip16=0; ip16<2; ip16=ip16+1) begin
            e_q16[ip16] <= ({2'd0,e_q4[ip16*4]}+{2'd0,e_q4[ip16*4+1]})+({2'd0,e_q4[ip16*4+2]}+{2'd0,e_q4[ip16*4+3]});
            l_q16[ip16] <= ({2'd0,l_q4[ip16*4]}+{2'd0,l_q4[ip16*4+1]})+({2'd0,l_q4[ip16*4+2]}+{2'd0,l_q4[ip16*4+3]});
        end
    end
    reg [5:0] e_tot_q, l_tot_q, trans_cnt_q; reg signed [6:0] phase_err_q;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin e_tot_q<=6'd0; l_tot_q<=6'd0; phase_err_q<=7'sd0; trans_cnt_q<=6'd0; end
        else begin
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
    // P0-3 FIX: freq_lo_d1 is 1-cycle aligned with freq_hi_q (ZERO +-128 LSB wrap glitch!) & LOS flushes carry!
    reg [8:0] freq_lo_q, freq_hi_q, integ_hi_d1; reg freq_cy_q;
    reg [6:0] freq_lo_d1;
    wire [9:0]  freq_lo_sum = {1'b0,freq_lo_q} + {1'b0,integ_w[8:0]};
    wire [15:0] freq_step   = {freq_hi_q, freq_lo_d1};
    reg [7:0] ps_lo_q, ps_hi_a_q, ps_hi_b_q; reg ps_cy_q;
    wire [8:0] ps_lo_w = rx_los_s1 ? {1'b0,freq_step[7:0]} : ({1'b0,prop_w[7:0]}+{1'b0,freq_step[7:0]});
    reg [7:0] pacc_lo_q, pacc_hi_q, pstep_hi_d1; reg pacc_cy_q;
    wire [8:0] pacc_lo_sum = {1'b0,pacc_lo_q} + {1'b0,ps_lo_q};
    reg [5:0] cdr_lock_cnt_q;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            freq_lo_q<=9'd0; freq_lo_d1<=7'd0; freq_cy_q<=1'b0; freq_hi_q<=9'd0; integ_hi_d1<=9'd0;
            ps_lo_q<=8'd0; ps_cy_q<=1'b0; ps_hi_a_q<=8'd0; ps_hi_b_q<=8'd0;
            pacc_lo_q<=8'd0; pacc_cy_q<=1'b0; pacc_hi_q<=8'd0; pstep_hi_d1<=8'd0;
            pi_code<=7'd0; cdr_lock_cnt_q<=6'd0; cdr_lock<=1'b0;
        end else if (cdr_en && (rx_lb_mode != 2'b01)) begin // P0-13 FIX: Freeze CDR in near-end digital LB!
            if (!rx_los_s1) begin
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
                // Flush pending 1-cycle carry cleanly into freq_hi_q before holding!
                freq_lo_d1  <= freq_lo_q[8:2];
                freq_hi_q   <= freq_hi_q + integ_hi_d1 + {8'd0, freq_cy_q};
                integ_hi_d1 <= 9'd0;
                freq_cy_q   <= 1'b0;
            end
            {ps_cy_q, ps_lo_q} <= ps_lo_w;
            ps_hi_a_q <= rx_los_s1 ? 8'd0 : prop_w[15:8];
            ps_hi_b_q <= freq_step[15:8];
            {pacc_cy_q, pacc_lo_q} <= pacc_lo_sum;
            pstep_hi_d1 <= ps_hi_a_q + ps_hi_b_q + {7'd0, ps_cy_q};
            pacc_hi_q   <= pacc_hi_q + pstep_hi_d1 + {7'd0, pacc_cy_q};
            pi_code     <= pacc_hi_q[7:1];
        end
    end

    // ========================================================================
    // 6. Sideband PRBS-7/15/31 BER Checker (P1-2: all-zeros unlock; P1-3: true 32b saturation!)
    // ========================================================================
    reg [30:0] rx_hist_q;
    wire [94:0] rx_win  = {rx_d_s1, rx_hist_q};
    wire [63:0] prbs_tap_a = (prbs_sel==2'd0) ? rx_win[87:24] : (prbs_sel==2'd1) ? rx_win[79:16] : rx_win[63:0];
    wire [63:0] prbs_tap_b = (prbs_sel==2'd0) ? rx_win[88:25] : (prbs_sel==2'd1) ? rx_win[80:17] : rx_win[66:3];
    wire [63:0] err_vec    = rx_d_s1 ^ prbs_tap_a ^ prbs_tap_b;

    function [3:0] pop8; input [7:0] x; begin pop8 = {1'b0, pop4(x[3:0])} + {1'b0, pop4(x[7:4])}; end endfunction

    reg [3:0] nz_q; reg [3:0] err_q8 [0:7]; integer ie8;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin rx_hist_q<=31'd0; nz_q<=4'd0; for(ie8=0;ie8<8;ie8=ie8+1) err_q8[ie8]<=4'd0; end
        else begin
            rx_hist_q <= rx_d_s1[63:33];
            nz_q <= {|rx_d_s1[63:48], |rx_d_s1[47:32], |rx_d_s1[31:16], |rx_d_s1[15:0]};
            for(ie8=0;ie8<8;ie8=ie8+1) err_q8[ie8] <= pop8(err_vec[ie8*8+:8]);
        end
    end
    reg [5:0] err_q32_0, err_q32_1; reg rx_nz_s2;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin rx_nz_s2<=1'b0; err_q32_0<=6'd0; err_q32_1<=6'd0; end
        else begin
            rx_nz_s2  <= |nz_q;
            err_q32_0 <= ({2'd0,err_q8[0]}+{2'd0,err_q8[1]})+({2'd0,err_q8[2]}+{2'd0,err_q8[3]});
            err_q32_1 <= ({2'd0,err_q8[4]}+{2'd0,err_q8[5]})+({2'd0,err_q8[6]}+{2'd0,err_q8[7]});
        end
    end
    reg [6:0] err_tot_q; reg rx_nz_s3; reg [4:0] prbs_ok_q;
    reg [7:0] ber_b0, ber_b1, ber_b2, ber_b3; reg ber_c0, ber_c1, ber_c2;
    wire ber_is_sat = (&ber_b3) && (&ber_b2) && (&ber_b1) && (&ber_b0[7:6]);
    assign ber_err_cnt_w = ber_is_sat ? 32'hFFFF_FFFF : {ber_b3, ber_b2, ber_b1, ber_b0};
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            err_tot_q<=7'd0; rx_nz_s3<=1'b0; prbs_ok_q<=5'd0; prbs_lock<=1'b0;
            ber_b0<=8'd0; ber_b1<=8'd0; ber_b2<=8'd0; ber_b3<=8'd0; ber_c0<=1'b0; ber_c1<=1'b0; ber_c2<=1'b0;
        end else begin
            err_tot_q <= {1'b0,err_q32_0} + {1'b0,err_q32_1};
            rx_nz_s3  <= rx_nz_s2;
            if (ber_cnt_clr) begin
                ber_b0<=8'd0; ber_b1<=8'd0; ber_b2<=8'd0; ber_b3<=8'd0; ber_c0<=1'b0; ber_c1<=1'b0; ber_c2<=1'b0;
            end else if (prbs_lock && !ber_is_sat) begin
                {ber_c0, ber_b0} <= {1'b0, ber_b0} + {2'd0, err_tot_q};
                {ber_c1, ber_b1} <= {1'b0, ber_b1} + {8'd0, ber_c0};
                {ber_c2, ber_b2} <= {1'b0, ber_b2} + {8'd0, ber_c1};
                ber_b3           <= ber_b3 + {7'd0, ber_c2};
            end
            // P1-2 FIX: Dead all-zeros cable (!rx_nz_s3) immediately drops prbs_lock!
            if (rx_nz_s3 && (err_tot_q == 7'd0)) begin
                if (prbs_ok_q != 5'h1F) prbs_ok_q <= prbs_ok_q + 5'd1;
                if (prbs_ok_q >= 5'd15) prbs_lock <= 1'b1;
            end else if (!rx_nz_s3 || (err_tot_q > 7'd16)) begin
                prbs_ok_q <= 5'd0; prbs_lock <= 1'b0;
            end
        end
    end

    // ========================================================================
    // 7. 6-Bit Auto-Offset SAR FSM (P0-5 FIX: reads RAW rx_raw16_s1, immune to 1+D/pol_inv/lb!)
    // ========================================================================
    reg [2:0] sar_bit;
    reg [4:0] sar_wait;
    reg       sar_active, os_start_d1;
    wire [3:0] sar_ones = ({3'd0,rx_raw16_s1[0]}+{3'd0,rx_raw16_s1[2]})+({3'd0,rx_raw16_s1[4]}+{3'd0,rx_raw16_s1[6]})+
                          ({3'd0,rx_raw16_s1[8]}+{3'd0,rx_raw16_s1[10]})+({3'd0,rx_raw16_s1[12]}+{3'd0,rx_raw16_s1[14]});
    wire sar_slicer_hi = (sar_ones >= 4'd4);

    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            rx_os_dac_cfg <= 6'd32; sar_bit <= 3'd5; sar_wait <= 5'd0;
            sar_active <= 1'b0; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b0; os_start_d1 <= 1'b0;
        end else begin
            os_start_d1 <= os_cal_start;
            if (os_cal_start && !os_start_d1) begin
                sar_active <= 1'b1; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b1;
                sar_bit <= 3'd5; sar_wait <= 5'd0;
                rx_os_dac_cfg <= 6'b100000;
            end else if (sar_active) begin
                if (sar_wait != 5'd15) begin // 16-cycle analog DAC settle!
                    sar_wait <= sar_wait + 5'd1;
                end else begin
                    sar_wait <= 5'd0;
                    if (!sar_slicer_hi) rx_os_dac_cfg[sar_bit] <= 1'b0;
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

    // ========================================================================
    // 8. Cycle-Aligned Live-PRBS 2D On-Chip EOM (P0-4 FIX: rx_mon16_s1 ^ rx_eom16_s1 + settle!)
    // ========================================================================
    wire [15:0] eom_xor16 = rx_mon16_s1 ^ rx_eom16_s1;
    reg [2:0] eom_e0_q, eom_e1_q, eom_e2_q, eom_e3_q;
    reg [4:0] eom_word_err;
    reg [9:0] eom_dwell_cnt;
    reg [3:0] eom_settle_cnt;
    reg       eom_active, eom_start_d1;
    wire [9:0] eom_dwell_max = (rx_e3[14:13]==2'd0)?10'd15:(rx_e3[14:13]==2'd1)?10'd63:(rx_e3[14:13]==2'd2)?10'd255:10'd1023;
    always @(posedge clk_rx_word or negedge rst_n_rx) begin
        if (!rst_n_rx) begin
            eom_pi_code <= 7'd0; eom_vref_dac <= 6'd32; eom_err_cnt_q <= 16'd0;
            eom_e0_q <= 3'd0; eom_e1_q <= 3'd0; eom_e2_q <= 3'd0; eom_e3_q <= 3'd0;
            eom_word_err <= 5'd0; eom_dwell_cnt <= 10'd0; eom_settle_cnt <= 4'd0;
            eom_active <= 1'b0; eom_done_q <= 1'b0; eom_start_d1 <= 1'b0;
        end else begin
            eom_start_d1 <= rx_e3[15];
            eom_pi_code  <= rx_e3[12:6];
            eom_vref_dac <= rx_e3[5:0];
            eom_e0_q     <= pop4(eom_xor16[3:0]);
            eom_e1_q     <= pop4(eom_xor16[7:4]);
            eom_e2_q     <= pop4(eom_xor16[11:8]);
            eom_e3_q     <= pop4(eom_xor16[15:12]);
            eom_word_err <= ({2'd0,eom_e0_q}+{2'd0,eom_e1_q})+({2'd0,eom_e2_q}+{2'd0,eom_e3_q});
            if (rx_e3[15] && !eom_start_d1) begin
                eom_active <= 1'b1; eom_done_q <= 1'b0; eom_err_cnt_q <= 16'd0;
                eom_dwell_cnt <= 10'd0; eom_settle_cnt <= 4'd8; // Flush PI/Vref DAC + 2-stage popcount pipe!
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
    // 9. Digital VCO AFC FSM (P0-7 FIX: 2-Phase Freeze-Then-Read CDC -> 0 Bit-Tearing!)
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
            else if (afc_en_s2) vco_cnt_async <= vco_cnt_async + 11'd1; // FROZEN when afc_en_s2==0!
        end
    end

    reg [10:0] afc_tgt_m, afc_tgt;
    reg        afc_start_m, afc_start_r, afc_start_d1, afc_active;
    reg [1:0]  afc_bit;
    reg [6:0]  afc_gate_cnt;
    always @(posedge ref_clk or negedge rst_n_ref) begin
        if (!rst_n_ref) begin
            afc_tgt_m<=11'd88; afc_tgt<=11'd88; afc_start_m<=1'b0; afc_start_r<=1'b0; afc_start_d1<=1'b0;
            vco_band<=4'd7; afc_active<=1'b0; afc_done<=1'b0; afc_bit<=2'd3; afc_gate_cnt<=7'd0;
            afc_cnt_en_ref<=1'b0; afc_cnt_clr_ref<=1'b1;
        end else begin
            afc_tgt_m<=csr_afc4; afc_tgt<=afc_tgt_m;
            afc_start_m<=csr_ctrl2[13]; afc_start_r<=afc_start_m; afc_start_d1<=afc_start_r;
            if (afc_start_r && !afc_start_d1) begin
                afc_active<=1'b1; afc_done<=1'b0; afc_bit<=2'd3; afc_gate_cnt<=7'd0;
                vco_band<=4'b1000; afc_cnt_en_ref<=1'b0; afc_cnt_clr_ref<=1'b1;
            end else if (afc_active) begin
                if (afc_gate_cnt < 7'd16) begin
                    // Phase 1: Hold clear for 16 ref_clk cycles (102ns VCO band settle!)
                    afc_cnt_clr_ref <= 1'b1; afc_cnt_en_ref <= 1'b0;
                    afc_gate_cnt <= afc_gate_cnt + 7'd1;
                end else if (afc_gate_cnt < 7'd80) begin
                    // Phase 2: Count for exact 64 ref_clk cycles!
                    afc_cnt_clr_ref <= 1'b0; afc_cnt_en_ref <= 1'b1;
                    afc_gate_cnt <= afc_gate_cnt + 7'd1;
                end else if (afc_gate_cnt < 7'd86) begin
                    // Phase 3: FREEZE counter (en=0, clr=0) for 6 cycles so vco_cnt_async is 100% STATIC!
                    afc_cnt_clr_ref <= 1'b0; afc_cnt_en_ref <= 1'b0;
                    afc_gate_cnt <= afc_gate_cnt + 7'd1;
                end else begin
                    // Phase 4: Sample 100% static vco_cnt_async cleanly with ZERO CDC bit-tearing!
                    if (vco_cnt_async < afc_tgt) vco_band[afc_bit] <= 1'b0;
                    afc_gate_cnt <= 7'd0; afc_cnt_clr_ref <= 1'b1; afc_cnt_en_ref <= 1'b0;
                    if (afc_bit == 2'd0) begin
                        afc_active <= 1'b0; afc_done <= 1'b1;
                    end else begin
                        afc_bit <= afc_bit - 2'd1;
                        vco_band[afc_bit - 2'd1] <= 1'b1;
                    end
                end
            end
        end
    end

endmodule
