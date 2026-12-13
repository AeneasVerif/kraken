// ============================================================================
// SiGeLink-Ultra Site 3 ("Unchained Performance", ID = 16'h22C8) Digital Core
// Target PDK: IHP SG13G2 (2.0 x 2.0 mm IHP OpenMPW 4-Site Combo Die)
// Strict 250 ps clock uncertainty + +-5% OCV timing closure across SS/TT/FF
// ============================================================================
// Derivative of hardened Option B canary digital core (tt_um_sigelink_2x2_canary):
//   - Chip ID = 16'h22C8 (0x0F / default readback), Alive = 16'hA55A (0x7F)
//   - Preserves exact 4-pin glitch-free SPI CSR bridge, atomic ber_latch
//     (0x09[4]), 32-bit saturating rx_bit_cnt (0x18/0x19) & ber_err_cnt
//     (0x0A/0x0B), 512-cycle vco_fcnt (0x0D), 6-bit sign-mag rx_os_dac_cfg
//     (reset 0), eom_pi_code, blk_en_mask[6:0], 2-cycle-aligned error snapshot
//   - Three new alias-free static CSR output ports on CSR 0x02[15:12] (reset 0):
//       * tx_slew_cfg[1:0] = CSR 0x02[13:12] (reset 2'b00 = fastest edge)
//       * dcc_en           = CSR 0x02[14]    (reset 1'b0; 1 = half-rate DCC ON)
//       * rf_ext_en        = CSR 0x02[15]    (reset 1'b0; 1 = external GSSG RF ON)
//   - Zero Verilator -Wall lint warnings!
// ============================================================================
`timescale 1ns/1ps

module tt_um_sigelink_unchained_dig (
    input  wire [7:0]  ui_in,
    output wire [7:0]  uo_out,
    input  wire [7:0]  uio_in,
    output wire [7:0]  uio_out,
    output wire [7:0]  uio_oe,
    input  wire        ena,
    input  wire        clk,
    input  wire        rst_n,
    input  wire        vco_div_clk,    // f_VCO / 128 from analog HBT/CML divider (<=145 MHz)
    output reg  [15:0] tx_ser_word,
    input  wire [15:0] rx_des_data,
    input  wire [15:0] rx_mon_data,
    input  wire        rx_los_in,
    output wire [1:0]  ch_sel,
    output wire [2:0]  atest_sel,
    output wire [3:0]  ffe_pre_cfg,
    output wire [3:0]  ffe_main_cfg,
    output wire [3:0]  ffe_post_cfg,
    output wire [3:0]  ctle_boost_cfg,
    output wire [1:0]  tx_slew_cfg,    // CSR 0x02[13:12], reset 2'b00 = fastest edge
    output wire        dcc_en,         // CSR 0x02[14], reset 1'b0 -> 1 enables dcc_hr_v5
    output wire        rf_ext_en,      // CSR 0x02[15], reset 1'b0 = internal LB, 1 = ext GSSG RF
    output wire [3:0]  vco_band,
    output wire [1:0]  vco_gm_boost,
    output reg  [5:0]  rx_os_dac_cfg,
    output wire        rx_os_sign,
    output wire [5:0]  eom_pi_code,
    output wire [5:0]  eom_vref_dac,
    output reg  [3:0]  pdn_agg_drv,
    output reg         rx_cal_squelch,
    output wire        pam4_mode_en,
    output wire [6:0]  blk_en_mask,
    output wire [1:0]  clk_src_sel,
    output wire [2:0]  ldo_trim_cfg,
    output wire        eom_tap_sel,
    output wire        vref_ext_sel,
    output wire        temp_10x_sel,
    output wire        rx_ext_en,
    output wire        div128_sel,
    output wire [1:0]  pat_mode,
    output wire        pat_lone1_en,
    output wire        pat_cid72_en,
    output wire        can_ro_en,
    output wire        dig_quiet_bist
);
    // Glitch-free SPI clock & control mapping (NEVER gate spi_sclk with ena!)
    wire spi_sclk  = ui_in[0];
    wire spi_cs_n  = ui_in[1];
    wire spi_mosi  = ui_in[2];
    wire ext_trig  = ui_in[3];
    wire agg_ext   = ui_in[4];
    wire safe_kill = ui_in[7];
    reg  spi_miso;

    // 0. Per-Domain 2-FF Async-Assert / Sync-Deassert Reset Synchronizers
    reg rst_c_s1, rst_n_clk;
    reg rst_v_s1, rst_n_vco;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin rst_c_s1 <= 1'b0; rst_n_clk <= 1'b0; end
        else        begin rst_c_s1 <= 1'b1; rst_n_clk <= rst_c_s1; end
    end
    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) begin rst_v_s1 <= 1'b0; rst_n_vco <= 1'b0; end
        else        begin rst_v_s1 <= 1'b1; rst_n_vco <= rst_v_s1; end
    end

    // 1. Glitch-Free 4-Pin SPI CSR Bridge (0x00..0x09 RW + RO telemetry + 0x0E GPIO RB)
    reg [22:0] spi_shift_in;
    reg [4:0]  spi_bit_cnt;
    reg [15:0] csr0, csr1, csr2, csr3, csr_pat_lo, csr_pat_hi, csr6, csr7;
    reg [15:3] csr9;
    reg [15:0] spi_tx_shift;

    reg        prbs_lock, os_cal_done, eom_done, fcnt_done, rx_los_s1;
    reg [31:0] ber_snap_q;
    // Pipelined 28-bit word counter (14b lo + cy + 14b hi -> 32-bit rx_bit_cnt = word_cnt*16)
    reg [13:0] rx_wc_lo, rx_wc_hi;
    reg        rx_wc_cy, rx_bit_sat_q;
    reg [27:0] rx_word_snap_q;
    reg        rx_bit_sat_snap_q;
    wire [31:0] rx_bit_snap_w = rx_bit_sat_snap_q ? 32'hFFFF_FFFF : {rx_word_snap_q, 4'b0000};
    reg [9:0]  eom_lo_q;
    reg [8:0]  eom_hi_q;
    reg        eom_cy_q;
    wire [18:0] eom_err_cnt = {eom_hi_q + {8'd0, eom_cy_q}, eom_lo_q};
    reg [15:0] vco_fcnt_val;
    reg [15:0] snap_main [0:1];
    reg [15:0] snap_mon  [0:1];
    reg        snap_idx, snap_arm_d1, snap_done, snap_armed_err;

    wire [15:0] status_w   = {os_cal_done, fcnt_done, eom_done, prbs_lock, rx_los_s1, snap_done, 4'd0, rx_os_dac_cfg};
    wire [15:0] gpio_in_rb = {ui_in[6:5], 6'd0, uio_in};
    wire        spi_rst_n  = rst_n & ~spi_cs_n;

    always @(posedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) begin
            spi_bit_cnt  <= 5'd0;
            spi_shift_in <= 23'd0;
        end else if (ena && (spi_bit_cnt < 5'd24)) begin
            spi_shift_in <= {spi_shift_in[21:0], spi_mosi};
            spi_bit_cnt  <= spi_bit_cnt + 5'd1;
        end
    end

    wire [23:0] spi_frame = {spi_shift_in, spi_mosi};
    always @(posedge spi_sclk or negedge rst_n) begin
        if (!rst_n) begin
            // csr2 resets to 16'h0700: vco_band=7, tx_slew_cfg=2'b00, dcc_en=1'b0, rf_ext_en=1'b0!
            csr0 <= 16'h0100; csr1 <= 16'h2B56; csr2 <= 16'h0700; csr3 <= 16'h0020;
            csr_pat_lo <= 16'h0001; csr_pat_hi <= 16'h0000; csr6 <= 16'h0000; csr7 <= 16'h0000;
            csr9 <= 13'd0;
            spi_tx_shift <= 16'd0;
        end else if (ena && !spi_cs_n) begin
            if (spi_bit_cnt == 5'd7) begin
                case (spi_frame[6:0])
                    7'h00: spi_tx_shift <= csr0;
                    7'h01: spi_tx_shift <= csr1;
                    7'h02: spi_tx_shift <= csr2;
                    7'h03: spi_tx_shift <= csr3;
                    7'h04: spi_tx_shift <= csr_pat_lo;
                    7'h05: spi_tx_shift <= csr_pat_hi;
                    7'h06: spi_tx_shift <= csr6;
                    7'h07: spi_tx_shift <= csr7;
                    7'h08: spi_tx_shift <= status_w;
                    7'h09: spi_tx_shift <= {csr9[15:3], eom_err_cnt[18:16]};
                    7'h0A: spi_tx_shift <= ber_snap_q[15:0];
                    7'h0B: spi_tx_shift <= ber_snap_q[31:16];
                    7'h0C: spi_tx_shift <= eom_err_cnt[15:0];
                    7'h0D: spi_tx_shift <= vco_fcnt_val;
                    7'h0E: spi_tx_shift <= gpio_in_rb;
                    7'h10, 7'h12: spi_tx_shift <= snap_main[0];
                    7'h11, 7'h13: spi_tx_shift <= snap_main[1];
                    7'h14, 7'h16: spi_tx_shift <= snap_mon[0];
                    7'h15, 7'h17: spi_tx_shift <= snap_mon[1];
                    7'h18: spi_tx_shift <= rx_bit_snap_w[15:0];
                    7'h19: spi_tx_shift <= rx_bit_snap_w[31:16];
                    7'h7F: spi_tx_shift <= 16'hA55A;
                    default: spi_tx_shift <= 16'h22C8; // Site 3 "Unchained Performance" Chip ID!
                endcase
            end else if (spi_bit_cnt >= 5'd8 && spi_bit_cnt < 5'd24) begin
                spi_tx_shift <= {spi_tx_shift[14:0], 1'b0};
            end
            if (spi_bit_cnt == 5'd23 && spi_frame[23]) begin
                case (spi_frame[22:16])
                    7'h00: csr0       <= spi_frame[15:0];
                    7'h01: csr1       <= spi_frame[15:0];
                    7'h02: csr2       <= spi_frame[15:0];
                    7'h03: csr3       <= spi_frame[15:0];
                    7'h04: csr_pat_lo <= spi_frame[15:0];
                    7'h05: csr_pat_hi <= spi_frame[15:0];
                    7'h06: csr6       <= spi_frame[15:0];
                    7'h07: csr7       <= spi_frame[15:0];
                    7'h09: csr9       <= spi_frame[15:3];
                    default: ;
                endcase
            end
        end
    end
    always @(negedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) spi_miso <= 1'b0;
        else if (ena)   spi_miso <= spi_tx_shift[15];
        else            spi_miso <= 1'b0;
    end

    // Dedicated static CSR analog control outputs (zero aliasing!)
    wire safe_on = rst_n && ena && !safe_kill;
    assign pam4_mode_en   = csr0[15];
    assign pat_mode       = csr0[11:10];
    assign pat_lone1_en   = (csr0[12:10] == 3'd3);
    assign pat_cid72_en   = (csr0[12:10] == 3'd4);
    assign ch_sel         = csr0[9:8];
    assign atest_sel      = csr0[7:5];
    assign ffe_pre_cfg    = csr1[15:12];
    assign ffe_main_cfg   = csr1[11:8];
    assign ffe_post_cfg   = csr1[7:4];
    assign ctle_boost_cfg = csr1[3:0];
    assign rf_ext_en      = safe_on ? csr2[15] : 1'b0;
    assign dcc_en         = safe_on ? csr2[14] : 1'b0;
    assign tx_slew_cfg    = csr2[13:12];
    assign vco_band       = csr2[11:8];
    assign dig_quiet_bist = csr3[12];
    assign eom_pi_code    = csr3[11:6];
    assign eom_vref_dac   = csr3[5:0];
    assign can_ro_en      = safe_on ? csr6[2] : 1'b0;
    assign vco_gm_boost   = csr6[4:3];
    assign div128_sel     = csr6[5];
    assign clk_src_sel    = csr7[8:7];
    assign ldo_trim_cfg   = csr7[11:9];
    assign eom_tap_sel    = csr7[12];
    assign vref_ext_sel   = csr7[13];
    assign temp_10x_sel   = csr7[14];
    assign rx_ext_en      = csr7[15];
    assign blk_en_mask    = safe_on ? csr7[6:0] : 7'd0;
    assign rx_os_sign     = rx_os_dac_cfg[5];

    // 2-FF synchronize active control strobes into clk domain (11 bits)
    wire [10:0] ctrl_src = {csr3[12], ena, agg_ext, ext_trig, csr0[0], csr2[0], csr3[15], csr6[15], csr6[13], csr6[6], csr9[4]};
    reg  [10:0] ctrl_s1, ctrl_s2;
    reg         los_s0, ext_t_d1;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            ctrl_s1 <= 11'd0; ctrl_s2 <= 11'd0;
            los_s0 <= 1'b0; rx_los_s1 <= 1'b0; ext_t_d1 <= 1'b0;
        end else begin
            ctrl_s1    <= ctrl_src; ctrl_s2 <= ctrl_s1;
            los_s0     <= rx_los_in; rx_los_s1 <= los_s0;
            ext_t_d1   <= ctrl_s2[7];
        end
    end
    wire quiet_s2      = ctrl_s2[10];
    wire ena_s2        = ctrl_s2[9];
    wire agg_s2        = ctrl_s2[8];
    wire ext_t_s2      = ctrl_s2[7];
    wire err_inj_s2    = ctrl_s2[6];
    wire ber_clr_s2    = ctrl_s2[5];
    wire eom_st_s2     = ctrl_s2[4];
    wire os_st_s2      = ctrl_s2[3];
    wire os_ovr_s2     = ctrl_s2[2];
    wire snap_arm_s2   = ctrl_s2[1];

    wire       prec_en       = csr0[14] && !csr0[15];
    wire       lb_dig        = csr0[13];
    wire [2:0] pat_mode_i    = csr0[12:10];
    wire [3:0] err_burst     = csr0[4:1];
    wire       eom_raw_ones  = csr9[15];
    wire       eom_gate_en   = csr9[14];
    wire [3:0] eom_word_sel  = csr9[13:10];
    wire [3:0] eom_bit_sel   = csr9[9:6];
    wire       err_trig_snap = csr9[5];
    reg        err_inj_d1;
    wire       err_pulse     = (err_inj_s2 && !err_inj_d1) || (ext_t_s2 && !ext_t_d1);

    // 2. Versatile 16-Bit Pattern Generator + Zero-Escape PRBS + Exact Gray PAM-4 Ramp + 1/(1+D)
    reg [30:0] prbs_inv_q;
    wire [30:0] ps     = ~prbs_inv_q;
    wire [6:0]  p7_in  = (|ps[6:0])  ? ps[6:0]  : 7'h7F;
    wire [14:0] p15_in = (|ps[14:0]) ? ps[14:0] : 15'h7FFF;
    wire [30:0] p31_in = (|ps)       ? ps       : 31'h7FFF_FFFF;
    function [22:0] step_p7_16;  input [6:0] st;  reg [6:0] s;  reg [15:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<16;i=i+1) begin fb=s[6]^s[5]; b[i]=s[6]; s={s[5:0],fb}; end step_p7_16={s,b}; end
    endfunction
    function [30:0] step_p15_16; input [14:0] st; reg [14:0] s; reg [15:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<16;i=i+1) begin fb=s[14]^s[13]; b[i]=s[14]; s={s[13:0],fb}; end step_p15_16={s,b}; end
    endfunction
    function [46:0] step_p31_16; input [30:0] st; reg [30:0] s; reg [15:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<16;i=i+1) begin fb=s[30]^s[27]; b[i]=s[30]; s={s[29:0],fb}; end step_p31_16={s,b}; end
    endfunction
    wire [22:0] p7_n  = step_p7_16(p7_in);
    wire [30:0] p15_n = step_p15_16(p15_in);
    wire [46:0] p31_n = step_p31_16(p31_in);

    reg [3:0]  pat_seq_cnt;
    reg        pat_sync_trig;
    reg [15:0] cid_word;
    always @(*) begin
        if (pat_seq_cnt <= 4'd3)      cid_word = 16'hFFFF;
        else if (pat_seq_cnt == 4'd4) cid_word = 16'h00FF;
        else if (pat_seq_cnt <= 4'd8) cid_word = 16'h0000;
        else                          cid_word = p7_n[15:0];
    end
    wire [15:0] pam4_ramp = 16'b00_01_10_11_11_10_01_00;

    reg [15:0] tx_raw_w;
    always @(*) begin
        case (pat_mode_i)
            3'd0:    tx_raw_w = p7_n[15:0];
            3'd1:    tx_raw_w = p15_n[15:0];
            3'd2:    tx_raw_w = p31_n[15:0];
            3'd3:    tx_raw_w = pat_seq_cnt[0] ? csr_pat_hi : csr_pat_lo;
            3'd4:    tx_raw_w = cid_word;
            3'd5:    tx_raw_w = pam4_ramp;
            default: tx_raw_w = 16'hAAAA;
        endcase
    end

    reg [15:0] tx_raw_q;
    reg        tx_prec_last_q;
    wire [15:0] px0 = tx_raw_q ^ {tx_raw_q[14:0], 1'b0};
    wire [15:0] px1 = px0 ^ {px0[13:0], 2'd0};
    wire [15:0] px2 = px1 ^ {px1[11:0], 4'd0};
    wire [15:0] px3 = px2 ^ {px2[7:0],  8'd0};
    wire [15:0] tx_prec_w = px3 ^ {16{tx_prec_last_q}};
    wire [4:0]  err_sh_amt = {1'b0, err_burst} + 5'd1;
    wire [16:0] err_sub    = (17'h00001 << err_sh_amt) - 17'h00001;
    wire [15:0] err_mask   = err_pulse ? err_sub[15:0] : 16'h0000;
    wire [15:0] tx_out_n   = (prec_en ? tx_prec_w : tx_raw_q) ^ err_mask;

    wire [15:0] rx_in_w = lb_dig ? tx_ser_word : rx_des_data;

    // 3. RX Capture + 2-Cycle-Delayed rx_d_s2/rx_mon_s2 + Livelock-Free Mode-3 + Sticky 32b BER
    reg         rx_dec_prev_q;
    wire [15:0] rx_unprec_w = prec_en ? (rx_in_w ^ {rx_in_w[14:0], rx_dec_prev_q}) : rx_in_w;

    reg [15:0] rx_d_s1, rx_d_s2, rx_d_s3, rx_d_s4, rx_d_prev, rx_aligned_q, rx_raw_s1, rx_eom_ref_s1, rx_mon_s1, rx_mon_s2, rx_mon_s3, rx_mon_s4;
    reg [30:0] rx_hist_q;
    reg [3:0]  rx_bit_align;
    reg        rx_pat_ph;
    wire [31:0] rx_cat32    = {rx_d_s1, rx_d_prev};
    wire [15:0] rx_aligned  = rx_cat32[{1'b0, rx_bit_align} +: 16];
    wire [40:0] rx_win      = {rx_d_s1[9:0], rx_hist_q};
    wire [15:0] tap_a = (pat_mode_i==3'd0) ? rx_win[39:24] : (pat_mode_i==3'd1) ? rx_win[31:16] : rx_win[15:0];
    wire [15:0] tap_b = (pat_mode_i==3'd0) ? rx_win[40:25] : (pat_mode_i==3'd1) ? rx_win[32:17] : rx_win[18:3];
    wire [15:0] exp_w = (pat_mode_i == 3'd3) ? (rx_pat_ph ? csr_pat_hi : csr_pat_lo) : (tap_a ^ tap_b);
    wire [15:0] err_v = (pat_mode_i == 3'd3) ? (rx_aligned_q ^ exp_w) : (rx_d_s1 ^ exp_w);

    // Balanced parallel pop4 (2-stage pipelined pop16 -> strong SS setup margin @ 250 MHz!)
    function [2:0] pop4;
        input [3:0] x;
        begin pop4 = ({2'd0, x[0]} + {2'd0, x[1]}) + ({2'd0, x[2]} + {2'd0, x[3]}); end
    endfunction

    reg [2:0]  err_p4_0, err_p4_1, err_p4_2, err_p4_3;
    reg [3:0]  err_p8_0, err_p8_1;
    reg        rx_nz_s1, rx_nz_s2, rx_nz_s3;
    reg [4:0]  err_w_q, prbs_ok_q;
    reg [3:0]  ber_str_cnt;
    // Pipelined 8b + 8b + 16b BER counter
    reg [7:0]  ber_b0, ber_b1;
    reg [15:0] ber_hi_q;
    reg        ber_c0, ber_c1, ber_sat_q;

    wire [16:0] ber_hi_plus_cy = {1'b0, ber_hi_q} + {16'd0, ber_c1};
    wire [31:0] ber_live_w     = ber_sat_q ? 32'hFFFF_FFFF : {ber_hi_q, ber_b1, ber_b0};
    wire [14:0] wc_lo_next     = {1'b0, rx_wc_lo} + 15'd1;
    wire [14:0] wc_hi_plus     = {1'b0, rx_wc_hi} + {14'd0, rx_wc_cy};
    wire        ber_err_hit    = prbs_lock && (err_w_q != 5'd0);

    reg [3:0] agg_cnt;
    wire agg_tog = (csr2[6:5]==2'd0) ? agg_cnt[0] : (csr2[6:5]==2'd1) ? agg_cnt[1] :
                   (csr2[6:5]==2'd2) ? agg_cnt[2] : agg_cnt[3];

    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            prbs_inv_q <= 31'd0; pat_seq_cnt <= 4'd0; pat_sync_trig <= 1'b0;
            tx_raw_q <= 16'd0; tx_prec_last_q <= 1'b0; err_inj_d1 <= 1'b0; tx_ser_word <= 16'd0;
            agg_cnt <= 4'd0; pdn_agg_drv <= 4'd0;
            snap_idx <= 1'b0; snap_arm_d1 <= 1'b0; snap_done <= 1'b0; snap_armed_err <= 1'b0;
            snap_main[0]<=16'd0; snap_main[1]<=16'd0; snap_mon[0]<=16'd0; snap_mon[1]<=16'd0;
        end else if (!quiet_s2) begin
            err_inj_d1    <= err_inj_s2;
            agg_cnt       <= agg_cnt + 4'd1;
            pdn_agg_drv   <= (ena_s2 && (csr2[7] || agg_s2) && agg_tog) ? csr2[4:1] : 4'd0;
            pat_seq_cnt   <= pat_seq_cnt + 4'd1;
            pat_sync_trig <= (pat_seq_cnt < 4'd8);
            if (pat_mode_i == 3'd0 || pat_mode_i == 3'd4) prbs_inv_q <= {24'd0, ~p7_n[22:16]};
            else if (pat_mode_i == 3'd1)                  prbs_inv_q <= {16'd0, ~p15_n[30:16]};
            else if (pat_mode_i == 3'd2)                  prbs_inv_q <= ~p31_n[46:16];
            tx_raw_q <= tx_raw_w;
            if (prec_en) tx_prec_last_q <= tx_prec_w[15];
            tx_ser_word <= tx_out_n;

            // Cycle-aligned rx_d_s4/rx_mon_s4 snapshot (exact failing word T & T+1 with 3-stage pop16!)
            snap_arm_d1 <= snap_arm_s2;
            if (snap_arm_s2 && !snap_arm_d1) begin
                snap_idx <= 1'b0; snap_done <= 1'b0; snap_armed_err <= err_trig_snap;
            end else if (!snap_done && snap_arm_s2) begin
                if (!snap_armed_err || ber_err_hit || (snap_idx == 1'b1)) begin
                    snap_main[snap_idx] <= rx_d_s4;
                    snap_mon[snap_idx]  <= rx_mon_s4;
                    if (snap_idx == 1'b1) snap_done <= 1'b1;
                    else snap_idx <= 1'b1;
                end
            end
        end else begin
            pdn_agg_drv <= 4'd0;
        end
    end

    reg [3:0] m3_try_cnt;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            rx_dec_prev_q <= 1'b0; rx_d_s1 <= 16'd0; rx_d_s2 <= 16'd0; rx_d_s3 <= 16'd0; rx_d_s4 <= 16'd0; rx_d_prev <= 16'd0; rx_aligned_q <= 16'd0;
            rx_raw_s1 <= 16'd0; rx_eom_ref_s1 <= 16'd0; rx_mon_s1 <= 16'd0; rx_mon_s2 <= 16'd0; rx_mon_s3 <= 16'd0; rx_mon_s4 <= 16'd0;
            rx_hist_q <= 31'd0; rx_pat_ph <= 1'b0; rx_bit_align <= 4'd0; m3_try_cnt <= 4'd0;
            err_p4_0 <= 3'd0; err_p4_1 <= 3'd0; err_p4_2 <= 3'd0; err_p4_3 <= 3'd0;
            err_p8_0 <= 4'd0; err_p8_1 <= 4'd0;
            rx_nz_s1 <= 1'b0; rx_nz_s2 <= 1'b0; rx_nz_s3 <= 1'b0; err_w_q <= 5'd0; prbs_ok_q <= 5'd0; prbs_lock <= 1'b0;
            ber_b0 <= 8'd0; ber_b1 <= 8'd0; ber_hi_q <= 16'd0; ber_c0 <= 1'b0; ber_c1 <= 1'b0; ber_sat_q <= 1'b0;
            ber_snap_q <= 32'd0; rx_wc_lo <= 14'd0; rx_wc_hi <= 14'd0; rx_wc_cy <= 1'b0;
            rx_bit_sat_q <= 1'b0; rx_word_snap_q <= 28'd0; rx_bit_sat_snap_q <= 1'b0; ber_str_cnt <= 4'd0;
        end else begin
            rx_dec_prev_q <= rx_in_w[15];
            rx_d_prev     <= rx_d_s1;
            rx_d_s1       <= rx_unprec_w;
            rx_aligned_q  <= rx_aligned;
            rx_d_s2       <= rx_eom_ref_s1;
            rx_d_s3       <= rx_d_s2;
            rx_d_s4       <= rx_d_s3;
            rx_raw_s1     <= rx_des_data;
            rx_eom_ref_s1 <= rx_in_w;
            rx_mon_s1     <= rx_mon_data;
            rx_mon_s2     <= rx_mon_s1;
            rx_mon_s3     <= rx_mon_s2;
            rx_mon_s4     <= rx_mon_s3;
            rx_hist_q     <= {rx_d_s1, rx_hist_q[30:16]};
            rx_nz_s1      <= (|rx_d_s1) || (pat_mode_i == 3'd3);
            rx_nz_s2      <= rx_nz_s1;
            rx_nz_s3      <= rx_nz_s2;

            err_p4_0 <= pop4(err_v[3:0]);
            err_p4_1 <= pop4(err_v[7:4]);
            err_p4_2 <= pop4(err_v[11:8]);
            err_p4_3 <= pop4(err_v[15:12]);
            err_p8_0 <= {1'b0, err_p4_0} + {1'b0, err_p4_1};
            err_p8_1 <= {1'b0, err_p4_2} + {1'b0, err_p4_3};
            err_w_q  <= {1'b0, err_p8_0} + {1'b0, err_p8_1};

            // Livelock-free Mode-3 auto-align across ALL 16 bit-phase shifts
            if (pat_mode_i == 3'd3) begin
                if (!prbs_lock) begin
                    if (rx_aligned_q == csr_pat_lo) rx_pat_ph <= 1'b1;
                    else                            rx_pat_ph <= ~rx_pat_ph;
                    if (err_w_q != 5'd0) begin
                        if (m3_try_cnt == 4'd7) begin
                            m3_try_cnt   <= 4'd0;
                            rx_bit_align <= rx_bit_align + 4'd1;
                        end else begin
                            m3_try_cnt <= m3_try_cnt + 4'd1;
                        end
                    end
                end else begin
                    rx_pat_ph  <= ~rx_pat_ph;
                    m3_try_cnt <= 4'd0;
                end
            end else begin
                rx_pat_ph <= 1'b0; rx_bit_align <= 4'd0; m3_try_cnt <= 4'd0;
            end

            if (ber_err_hit) ber_str_cnt <= 4'hF;
            else if (ber_str_cnt != 4'd0) ber_str_cnt <= ber_str_cnt - 4'd1;

            if (ber_clr_s2) begin
                ber_b0 <= 8'd0; ber_b1 <= 8'd0; ber_hi_q <= 16'd0; ber_c0 <= 1'b0; ber_c1 <= 1'b0; ber_sat_q <= 1'b0;
                ber_snap_q <= 32'd0; rx_wc_lo <= 14'd0; rx_wc_hi <= 14'd0; rx_wc_cy <= 1'b0;
                rx_bit_sat_q <= 1'b0; rx_word_snap_q <= 28'd0; rx_bit_sat_snap_q <= 1'b0;
            end else begin
                if (rx_bit_sat_q) begin
                    rx_wc_lo <= 14'h3FFF; rx_wc_hi <= 14'h3FFF; rx_wc_cy <= 1'b0;
                end else if (!ctrl_s2[0] && prbs_lock) begin
                    {rx_wc_cy, rx_wc_lo} <= wc_lo_next;
                    if (wc_hi_plus[14]) begin rx_bit_sat_q <= 1'b1; rx_wc_hi <= 14'h3FFF; end
                    else rx_wc_hi <= wc_hi_plus[13:0];
                end else if (rx_wc_cy) begin
                    if (wc_hi_plus[14]) begin rx_bit_sat_q <= 1'b1; rx_wc_hi <= 14'h3FFF; end
                    else rx_wc_hi <= wc_hi_plus[13:0];
                    rx_wc_cy <= 1'b0;
                end
                if (ber_sat_q) begin
                    ber_hi_q <= 16'hFFFF; ber_b1 <= 8'hFF; ber_b0 <= 8'hFF; ber_c0 <= 1'b0; ber_c1 <= 1'b0;
                end else if ((!ctrl_s2[0] && prbs_lock) || ber_c0 || ber_c1) begin
                    {ber_c0, ber_b0} <= {1'b0, ber_b0} + ((!ctrl_s2[0] && prbs_lock) ? {4'd0, err_w_q} : 9'd0);
                    {ber_c1, ber_b1} <= {1'b0, ber_b1} + {8'd0, ber_c0};
                    if (ber_hi_plus_cy[16]) begin ber_sat_q <= 1'b1; ber_hi_q <= 16'hFFFF; end
                    else ber_hi_q <= ber_hi_plus_cy[15:0];
                end
                if (!ber_c0 && !ber_c1 && !rx_wc_cy && (ctrl_s2[0] || (err_w_q == 5'd0) || ber_sat_q)) begin
                    ber_snap_q        <= ber_live_w;
                    rx_word_snap_q    <= {rx_wc_hi, rx_wc_lo};
                    rx_bit_sat_snap_q <= rx_bit_sat_q;
                end
            end

            if (rx_nz_s3 && (err_w_q == 5'd0) && (pat_mode_i <= 3'd3)) begin
                if (prbs_ok_q != 5'h1F) prbs_ok_q <= prbs_ok_q + 5'd1;
                if (prbs_ok_q >= 5'd12) prbs_lock <= 1'b1;
            end else if (!rx_nz_s3 || (err_w_q > 5'd4) || (pat_mode_i > 3'd3)) begin
                prbs_ok_q <= 5'd0; prbs_lock <= 1'b0;
            end
        end
    end

    // 4. Hardened 19-Bit Raw/XOR & Bit/Word-Gated 2D EOM (vec -> pop2 -> pop4 -> pop8 -> sum!)
    wire [15:0] eom_vec_w   = eom_raw_ones ? rx_mon_s1 : (rx_mon_s1 ^ rx_eom_ref_s1);
    reg  [15:0] eom_vec_q;
    wire        eom_bit_val = eom_vec_q[eom_bit_sel];
    wire        eom_word_ok = (!eom_gate_en) || (pat_seq_cnt == eom_word_sel);
    reg         eom_w_ok_d0, eom_gate_d0, eom_bit_d0;
    reg  [1:0]  eom_p2_0, eom_p2_1, eom_p2_2, eom_p2_3, eom_p2_4, eom_p2_5, eom_p2_6, eom_p2_7;
    reg  [2:0]  eom_p4_0, eom_p4_1, eom_p4_2, eom_p4_3;
    reg  [3:0]  eom_p8_0, eom_p8_1;
    reg         eom_gate_d1, eom_bit_d1, eom_w_ok_d1, eom_gate_d2, eom_bit_d2, eom_w_ok_d2, eom_w_ok_q;
    reg  [4:0]  eom_w_err;
    reg  [13:0] eom_dwell_cnt;
    reg  [3:0]  eom_settle_cnt;
    reg         eom_active, eom_start_d1;
    wire [13:0] eom_dwell_max = (csr3[14:13]==2'd0) ? 14'd15 : (csr3[14:13]==2'd1) ? 14'd255 :
                                (csr3[14:13]==2'd2) ? 14'd2047 : 14'd16383;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            eom_vec_q <= 16'd0; eom_w_ok_d0 <= 1'b0; eom_gate_d0 <= 1'b0; eom_bit_d0 <= 1'b0;
            eom_p2_0 <= 2'd0; eom_p2_1 <= 2'd0; eom_p2_2 <= 2'd0; eom_p2_3 <= 2'd0;
            eom_p2_4 <= 2'd0; eom_p2_5 <= 2'd0; eom_p2_6 <= 2'd0; eom_p2_7 <= 2'd0;
            eom_p4_0 <= 3'd0; eom_p4_1 <= 3'd0; eom_p4_2 <= 3'd0; eom_p4_3 <= 3'd0;
            eom_p8_0 <= 4'd0; eom_p8_1 <= 4'd0;
            eom_gate_d1 <= 1'b0; eom_bit_d1 <= 1'b0; eom_w_ok_d1 <= 1'b0;
            eom_gate_d2 <= 1'b0; eom_bit_d2 <= 1'b0; eom_w_ok_d2 <= 1'b0; eom_w_ok_q <= 1'b0;
            eom_lo_q <= 10'd0; eom_hi_q <= 9'd0; eom_cy_q <= 1'b0; eom_w_err <= 5'd0;
            eom_dwell_cnt <= 14'd0; eom_settle_cnt <= 4'd0;
            eom_active <= 1'b0; eom_done <= 1'b0; eom_start_d1 <= 1'b0;
        end else begin
            eom_start_d1 <= eom_st_s2;
            eom_vec_q    <= eom_vec_w;
            eom_w_ok_d0  <= eom_word_ok;
            eom_gate_d0  <= eom_gate_en;
            eom_bit_d0   <= eom_bit_val;
            eom_p2_0     <= {1'b0, eom_vec_q[0]}  + {1'b0, eom_vec_q[1]};
            eom_p2_1     <= {1'b0, eom_vec_q[2]}  + {1'b0, eom_vec_q[3]};
            eom_p2_2     <= {1'b0, eom_vec_q[4]}  + {1'b0, eom_vec_q[5]};
            eom_p2_3     <= {1'b0, eom_vec_q[6]}  + {1'b0, eom_vec_q[7]};
            eom_p2_4     <= {1'b0, eom_vec_q[8]}  + {1'b0, eom_vec_q[9]};
            eom_p2_5     <= {1'b0, eom_vec_q[10]} + {1'b0, eom_vec_q[11]};
            eom_p2_6     <= {1'b0, eom_vec_q[12]} + {1'b0, eom_vec_q[13]};
            eom_p2_7     <= {1'b0, eom_vec_q[14]} + {1'b0, eom_vec_q[15]};
            eom_p4_0     <= {1'b0, eom_p2_0} + {1'b0, eom_p2_1};
            eom_p4_1     <= {1'b0, eom_p2_2} + {1'b0, eom_p2_3};
            eom_p4_2     <= {1'b0, eom_p2_4} + {1'b0, eom_p2_5};
            eom_p4_3     <= {1'b0, eom_p2_6} + {1'b0, eom_p2_7};
            eom_p8_0     <= {1'b0, eom_p4_0} + {1'b0, eom_p4_1};
            eom_p8_1     <= {1'b0, eom_p4_2} + {1'b0, eom_p4_3};
            eom_gate_d1  <= eom_gate_d0;
            eom_bit_d1   <= eom_bit_d0;
            eom_w_ok_d1  <= eom_w_ok_d0;
            eom_gate_d2  <= eom_gate_d1;
            eom_bit_d2   <= eom_bit_d1;
            eom_w_ok_d2  <= eom_w_ok_d1;
            eom_w_err    <= eom_gate_d2 ? {4'd0, eom_bit_d2} : ({1'b0, eom_p8_0} + {1'b0, eom_p8_1});
            eom_w_ok_q   <= eom_w_ok_d2;
            if (eom_st_s2 && !eom_start_d1) begin
                eom_active <= 1'b1; eom_done <= 1'b0;
                eom_lo_q <= 10'd0; eom_hi_q <= 9'd0; eom_cy_q <= 1'b0;
                eom_dwell_cnt <= 14'd0; eom_settle_cnt <= 4'd10;
            end else if (eom_active) begin
                if (eom_settle_cnt != 4'd0) eom_settle_cnt <= eom_settle_cnt - 4'd1;
                else if (eom_w_ok_q) begin
                    {eom_cy_q, eom_lo_q} <= {1'b0, eom_lo_q} + {6'd0, eom_w_err};
                    eom_hi_q             <= eom_hi_q + {8'd0, eom_cy_q};
                    if (eom_dwell_cnt == eom_dwell_max) begin eom_active <= 1'b0; eom_done <= 1'b1; end
                    else eom_dwell_cnt <= eom_dwell_cnt + 14'd1;
                end else if (eom_cy_q) begin
                    eom_hi_q <= eom_hi_q + 9'd1;
                    eom_cy_q <= 1'b0;
                end
            end else if (eom_cy_q) begin
                eom_hi_q <= eom_hi_q + 9'd1;
                eom_cy_q <= 1'b0;
            end
        end
    end

    // 5. Pipelined Full 16-Bit Even+Odd Sign-Magnitude Auto-Offset SAR FSM (3-stage pop4 -> pop8 -> sum!)
    reg [2:0] sar_p4_0, sar_p4_1, sar_p4_2, sar_p4_3;
    reg [3:0] sar_p8_0, sar_p8_1;
    reg [4:0] sar_ones_q;
    reg [2:0] sar_bit;
    reg [3:0] sar_wait;
    reg       sar_active, os_start_d1, sar_tie_alt;
    wire      sar_hi       = (sar_ones_q > 5'd8) || ((sar_ones_q == 5'd8) && sar_tie_alt);
    wire      sar_keep_mag = sar_hi ^ rx_os_dac_cfg[5];
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            sar_p4_0 <= 3'd0; sar_p4_1 <= 3'd0; sar_p4_2 <= 3'd0; sar_p4_3 <= 3'd0;
            sar_p8_0 <= 4'd0; sar_p8_1 <= 4'd0;
            sar_ones_q <= 5'd0;
            rx_os_dac_cfg <= 6'd0; sar_bit <= 3'd5; sar_wait <= 4'd0;
            sar_active <= 1'b0; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b0; os_start_d1 <= 1'b0; sar_tie_alt <= 1'b0;
        end else begin
            sar_p4_0    <= pop4(rx_raw_s1[3:0]);
            sar_p4_1    <= pop4(rx_raw_s1[7:4]);
            sar_p4_2    <= pop4(rx_raw_s1[11:8]);
            sar_p4_3    <= pop4(rx_raw_s1[15:12]);
            sar_p8_0    <= {1'b0, sar_p4_0} + {1'b0, sar_p4_1};
            sar_p8_1    <= {1'b0, sar_p4_2} + {1'b0, sar_p4_3};
            sar_ones_q  <= {1'b0, sar_p8_0} + {1'b0, sar_p8_1};
            os_start_d1 <= os_st_s2;
            if (os_ovr_s2) begin
                rx_os_dac_cfg <= csr6[12:7]; sar_active <= 1'b0; rx_cal_squelch <= 1'b0;
            end else if (os_st_s2 && !os_start_d1) begin
                sar_active <= 1'b1; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b1;
                sar_bit <= 3'd5; sar_wait <= 4'd0; rx_os_dac_cfg <= 6'd0;
            end else if (sar_active) begin
                if (sar_wait != 4'd15) sar_wait <= sar_wait + 4'd1;
                else begin
                    sar_wait <= 4'd0;
                    sar_tie_alt <= ~sar_tie_alt;
                    if (sar_bit == 3'd5) begin
                        rx_os_dac_cfg <= {!sar_hi, 5'b10000};
                        sar_bit       <= 3'd4;
                    end else begin
                        if (!sar_keep_mag) rx_os_dac_cfg[sar_bit] <= 1'b0;
                        if (sar_bit == 3'd0) begin sar_active <= 1'b0; os_cal_done <= 1'b1; rx_cal_squelch <= 1'b0; end
                        else begin sar_bit <= sar_bit - 3'd1; rx_os_dac_cfg[sar_bit - 3'd1] <= 1'b1; end
                    end
                end
            end
        end
    end

    // 6. On-Chip 16-Bit VCO Frequency Counter + /4 -> uo_out[3] = f_VCO/512!
    reg [1:0]  vco_pre4;
    reg [15:0] vco_cnt_q;
    reg        fc_en_ref,  fc_en_s1,  fc_en_s2;
    reg        fc_clr_ref, fc_clr_s1, fc_clr_s2;
    always @(posedge vco_div_clk or negedge rst_n_vco) begin
        if (!rst_n_vco) begin
            vco_pre4 <= 2'd0; vco_cnt_q <= 16'd0;
            fc_en_s1 <= 1'b0; fc_en_s2 <= 1'b0; fc_clr_s1 <= 1'b1; fc_clr_s2 <= 1'b1;
        end else begin
            vco_pre4  <= vco_pre4 + 2'd1;
            fc_en_s1  <= fc_en_ref;  fc_en_s2  <= fc_en_s1;
            fc_clr_s1 <= fc_clr_ref; fc_clr_s2 <= fc_clr_s1;
            if (fc_clr_s2) vco_cnt_q <= 16'd0;
            else if (fc_en_s2 && (vco_cnt_q != 16'hFFFF)) vco_cnt_q <= vco_cnt_q + 16'd1;
        end
    end
    reg       fc_st_m, fc_st, fc_st_d1, fc_act;
    reg [9:0] fc_gate;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            fc_st_m<=1'b0; fc_st<=1'b0; fc_st_d1<=1'b0; fc_act<=1'b0; fc_gate<=10'd0;
            fc_en_ref<=1'b0; fc_clr_ref<=1'b1; vco_fcnt_val<=16'd0; fcnt_done<=1'b0;
        end else begin
            fc_st_m <= csr6[14]; fc_st <= fc_st_m; fc_st_d1 <= fc_st;
            if (fc_st && !fc_st_d1) begin
                fc_act <= 1'b1; fcnt_done <= 1'b0; fc_gate <= 10'd0; fc_en_ref <= 1'b0; fc_clr_ref <= 1'b1;
            end else if (fc_act) begin
                if (fc_gate < 10'd8)        begin fc_clr_ref <= 1'b1; fc_en_ref <= 1'b0; fc_gate <= fc_gate + 10'd1; end
                else if (fc_gate < 10'd520) begin fc_clr_ref <= 1'b0; fc_en_ref <= 1'b1; fc_gate <= fc_gate + 10'd1; end
                else if (fc_gate < 10'd526) begin fc_clr_ref <= 1'b0; fc_en_ref <= 1'b0; fc_gate <= fc_gate + 10'd1; end
                else begin
                    vco_fcnt_val <= vco_cnt_q; fcnt_done <= 1'b1; fc_act <= 1'b0; fc_clr_ref <= 1'b1; fc_en_ref <= 1'b0;
                end
            end
        end
    end

    // Explicit sink for unused upper bits of csr6/csr9/err_sub so Verilator -Wall has 0 warnings
    wire _unused_ok = &{1'b0, csr6[1:0], csr9[3], err_sub[16], 1'b0};

    assign uo_out  = {rx_los_s1, eom_done, os_cal_done, prbs_lock, vco_pre4[1], pat_sync_trig, (ber_str_cnt != 4'd0), (ena ? spi_miso : 1'b0)};
    assign uio_oe  = (rst_n && ena) ? 8'hFF : 8'h00;
    assign uio_out = {ch_sel, rx_os_dac_cfg};
endmodule
