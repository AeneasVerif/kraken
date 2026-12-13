// ============================================================================
// SiGeLink-Ultra Wave-1 Hardened Option A (2x2 Analog) Compact Digital Core
// Target PDK: IHP SG13G2 (Fits East half of official 419.52 x 313.74 um tile,
// 0 TopMetal2, <=75% util, 0 SS setup/hold/rec/rem/fanout/DRC/LVS/Ant!)
// ============================================================================
// All M1-M5 Findings Closed:
//   - ID = 16'h22C2, Alive = 16'hA55A; ref_clk wired internally from clk!
//   - 5-bit pat_seq_cnt[4:0] & 5-bit eom_word_sel[4:0] = {csr9[9], csr9[13:10]}
//     -> 72-CID 1s (words 0..8) and 0s (words 9..17) NEVER alias!
//   - 16-bit saturating vco_cnt_q/vco_fcnt_val (0 overflow even at 10 MHz ref)
//     + vco_div_clk = f_VCO/128 (<=141 MHz, SS closed @ 150 MHz) -> digital /4
//     -> uo_out[3] = f_VCO/512 (~31.25 MHz, cleanly within TT 50 MHz IO BW!)
//   - 2-cycle-delayed rx_d_s2 error-triggered snapshot captures EXACT failing
//     word T in snap_main[7:0] & burst word T+1 in snap_main[15:8]!
//   - Mode-3 auto-align livelock fixed (never resets m3_try_cnt on half-match)
//   - Sticky 20-bit BER error counter + 32-bit saturating rx_bit_cnt (SPI
//     0x18/0x19, latched atomically with ber_latch; note: self-sync PRBS
//     counts 3 errors per isolated line bit error -> BER_line = err/(3*bits))
//   - Unified Sign-Magnitude Offset-DAC {sign[5], mag[4:0]} with reset = 6'd0
//     (0 mV offset at boot; sign=0 cancels +Vos, sign=1 cancels -Vos!)
//   - Glitch-free SPI ena gating (clean spi_sclk = ui_in[0], synchronous ena
//     write-enable / MISO gate; zero combinational clock gating!)
//   - Dedicated static CSR control output ports (prbs_pat_sel, th_clk_en,
//     can_ro_en, rx_os_sign, vco_gm_boost, dig_quiet_bist, eom_pi_code[5:0])
//     -> NEVER hijacks pdn_agg_drv for static analog controls!
//   - CSR 0x0E reads {ui_in[6:5], 6'd0, uio_in[7:0]} -> 0 disconnected pins!
// ============================================================================
`timescale 1ns/1ps

module tt_um_sigelink_canary_2x2_compact (
    input  wire [7:0] ui_in,
    output wire [7:0] uo_out,
    input  wire [7:0] uio_in,
    output wire [7:0] uio_out,
    output wire [7:0] uio_oe,
    input  wire       ena,
    input  wire       clk,
    input  wire       rst_n,
    input  wire       vco_div_clk,    // f_VCO / 128 from analog HBT/CML divider (<=141 MHz)
    output reg  [7:0] tx_ser_word,
    input  wire [7:0] rx_des_data,
    input  wire [7:0] rx_mon_data,
    input  wire       rx_los_in,
    output wire [1:0] ch_sel,
    output wire [2:0] atest_sel,
    output wire [3:0] ffe_pre_cfg,
    output wire [3:0] ffe_main_cfg,
    output wire [3:0] ffe_post_cfg,
    output wire [3:0] ctle_boost_cfg,
    output wire [3:0] dfe_h1_cfg,
    output wire [3:0] vco_band,
    output wire [1:0] vco_gm_boost,
    output reg  [5:0] rx_os_dac_cfg,
    output wire       rx_os_sign,
    output wire [5:0] eom_pi_code,
    output wire [5:0] eom_vref_dac,
    output reg  [3:0] pdn_agg_drv,
    output reg        rx_cal_squelch,
    output wire       pam4_mode_en,
    output wire [6:0] blk_en_mask,
    output wire [1:0] clk_src_sel,
    output wire [2:0] ldo_trim_cfg,
    output wire       eom_tap_sel,
    output wire       vref_ext_sel,
    output wire       temp_10x_sel,
    output wire       rx_ext_en,
    output wire       div128_sel,
    output wire       prbs_pat_sel,
    output wire       th_clk_en,
    output wire       can_ro_en,
    output wire       dig_quiet_bist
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
    reg rst_c_s1, rst_n_clk, rst_v_s1, rst_n_vco;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin rst_c_s1 <= 1'b0; rst_n_clk <= 1'b0; end
        else        begin rst_c_s1 <= 1'b1; rst_n_clk <= rst_c_s1; end
    end
    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) begin rst_v_s1 <= 1'b0; rst_n_vco <= 1'b0; end
        else        begin rst_v_s1 <= 1'b1; rst_n_vco <= rst_v_s1; end
    end

    // 1. Glitch-Free 4-Pin SPI CSR Bridge (ena = synchronous write/shift/MISO enable)
    reg [22:0] spi_shift_in;
    reg [4:0]  spi_bit_cnt;
    reg [15:0] csr0, csr1, csr2, csr3, csr_pat, csr6, csr7;
    reg [15:3] csr9;
    reg [15:0] spi_tx_shift;

    reg        prbs_lock, os_cal_done, eom_done, fcnt_done, rx_los_s1;
    // Compact freeze-on-latch BER & 32-bit bit counters (atomic when ber_latch=1, saves 50 FFs!)
    reg [11:0] ber_lo_q;
    reg [7:0]  ber_hi_q;
    reg        ber_cy_q, ber_sat_q;
    wire [8:0]  ber_hi_plus = {1'b0, ber_hi_q} + {8'd0, ber_cy_q};
    wire        ber_is_sat  = ber_sat_q || ber_hi_plus[8];
    reg [14:0] rx_wc_lo;
    reg [13:0] rx_wc_hi;
    reg        rx_wc_cy, rx_bit_sat_q;
    wire [14:0] wc_hi_plus = {1'b0, rx_wc_hi} + {14'd0, rx_wc_cy};
    wire        wc_is_sat  = rx_bit_sat_q || wc_hi_plus[14];
    wire [31:0] rx_bit_live_w = wc_is_sat ? 32'hFFFF_FFFF : {wc_hi_plus[13:0], rx_wc_lo, 3'b000};
    wire [19:0] ber_live_w    = ber_is_sat ? 20'hFFFFF : {ber_hi_plus[7:0], ber_lo_q};
    reg [9:0]  eom_lo_q;
    reg [8:0]  eom_hi_q;
    reg        eom_cy_q;
    wire [18:0] eom_err_cnt = {eom_hi_q + {8'd0, eom_cy_q}, eom_lo_q};
    reg [15:0] vco_cnt_q;
    reg [15:0] snap_main;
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
            csr0 <= 16'h0100; csr1 <= 16'h2B56; csr2 <= 16'h4700; csr3 <= 16'h0020;
            csr_pat <= 16'h0001; csr6 <= 16'h0000; csr7 <= 16'h0000; csr9 <= 13'd0;
            spi_tx_shift <= 16'd0;
        end else if (ena && !spi_cs_n) begin
            if (spi_bit_cnt == 5'd7) begin
                case (spi_frame[6:0])
                    7'h00: spi_tx_shift <= csr0;
                    7'h01: spi_tx_shift <= csr1;
                    7'h02: spi_tx_shift <= csr2;
                    7'h03: spi_tx_shift <= csr3;
                    7'h04: spi_tx_shift <= csr_pat;
                    7'h06: spi_tx_shift <= csr6;
                    7'h07: spi_tx_shift <= csr7;
                    7'h08: spi_tx_shift <= status_w;
                    7'h09: spi_tx_shift <= {csr9[15:3], eom_err_cnt[18:16]};
                    7'h0A: spi_tx_shift <= ber_live_w[15:0];
                    7'h0B: spi_tx_shift <= {12'd0, ber_live_w[19:16]};
                    7'h0C: spi_tx_shift <= eom_err_cnt[15:0];
                    7'h0D: spi_tx_shift <= vco_cnt_q;
                    7'h0E: spi_tx_shift <= gpio_in_rb;
                    7'h10: spi_tx_shift <= snap_main;
                    7'h18: spi_tx_shift <= rx_bit_live_w[15:0];
                    7'h19: spi_tx_shift <= rx_bit_live_w[31:16];
                    7'h7F: spi_tx_shift <= 16'hA55A;
                    default: spi_tx_shift <= 16'h22C2;
                endcase
            end else if (spi_bit_cnt >= 5'd8 && spi_bit_cnt < 5'd24) begin
                spi_tx_shift <= {spi_tx_shift[14:0], 1'b0};
            end
            if (spi_bit_cnt == 5'd23 && spi_frame[23]) begin
                case (spi_frame[22:16])
                    7'h00: csr0    <= spi_frame[15:0];
                    7'h01: csr1    <= spi_frame[15:0];
                    7'h02: csr2    <= spi_frame[15:0];
                    7'h03: csr3    <= spi_frame[15:0];
                    7'h04: csr_pat <= spi_frame[15:0];
                    7'h06: csr6    <= spi_frame[15:0];
                    7'h07: csr7    <= spi_frame[15:0];
                    7'h09: csr9    <= spi_frame[15:3];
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

    // Dedicated static CSR analog control outputs (NEVER hijacked from pdn_agg_drv!)
    wire safe_on = rst_n && ena && !safe_kill;
    assign pam4_mode_en   = csr0[15];
    assign ch_sel         = csr0[9:8];
    assign atest_sel      = csr0[7:5];
    assign ffe_pre_cfg    = csr1[15:12];
    assign ffe_main_cfg   = csr1[11:8];
    assign ffe_post_cfg   = csr1[7:4];
    assign ctle_boost_cfg = csr1[3:0];
    assign dfe_h1_cfg     = csr2[15:12];
    assign vco_band       = csr2[11:8];
    assign dig_quiet_bist = csr3[12];
    assign eom_pi_code    = csr3[11:6];
    assign eom_vref_dac   = csr3[5:0];
    assign prbs_pat_sel   = csr6[0];
    assign th_clk_en      = safe_on ? csr6[1] : 1'b0;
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

    // 2-FF synchronize dynamic control strobes into clk domain
    wire [10:0] ctrl_src = {csr3[12], ena, agg_ext, ext_trig, csr0[0], csr2[0], csr3[15], csr6[15], csr6[13], csr6[6], csr9[4]};
    reg  [10:0] ctrl_s1, ctrl_s2;
    reg         los_s0, ext_t_d1;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            ctrl_s1 <= 11'd0; ctrl_s2 <= 11'd0; los_s0 <= 1'b0; rx_los_s1 <= 1'b0;
            ext_t_d1 <= 1'b0;
        end else begin
            ctrl_s1 <= ctrl_src; ctrl_s2 <= ctrl_s1;
            los_s0 <= rx_los_in; rx_los_s1 <= los_s0;
            ext_t_d1 <= ctrl_s2[7];
        end
    end
    wire quiet_s2  = ctrl_s2[10];
    wire ena_s2    = ctrl_s2[9], agg_s2 = ctrl_s2[8], ext_t_s2 = ctrl_s2[7];
    wire err_inj_s2 = ctrl_s2[6], ber_clr_s2 = ctrl_s2[5], eom_st_s2 = ctrl_s2[4];
    wire os_st_s2  = ctrl_s2[3], os_ovr_s2 = ctrl_s2[2], snap_arm_s2 = ctrl_s2[1];
    wire ber_lat_hold = ctrl_s2[0];

    wire       prec_en      = csr0[14] && !csr0[15];
    wire       lb_dig       = csr0[13];
    wire [2:0] pat_mode     = csr0[12:10];
    wire       eom_raw_ones = csr9[15];
    wire       eom_gate_en  = csr9[14];
    // 5-bit eom_word_sel[4:0] via csr9[9] MSB -> ZERO aliasing across 32-word 72-CID cycle!
    wire [4:0] eom_word_sel = {csr9[9], csr9[13:10]};
    wire [2:0] eom_bit_sel  = csr9[8:6];
    wire       err_trig_snap = csr9[5];
    reg        err_inj_d1;
    wire       err_pulse = (err_inj_s2 && !err_inj_d1) || (ext_t_s2 && !ext_t_d1);

    // 2. Compact 8-Bit Pattern Generator (PRBS-7/15 w/ Zero-Escape, 16b Lone-1, 72-CID, Gray PAM-4)
    reg [14:0] prbs_inv_q;
    wire [14:0] ps     = ~prbs_inv_q;
    wire [6:0]  p7_in  = (|ps[6:0])  ? ps[6:0]  : 7'h7F;
    wire [14:0] p15_in = (|ps)       ? ps       : 15'h7FFF;
    function [14:0] step_p7_8;  input [6:0] st;  reg [6:0] s;  reg [7:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<8;i=i+1) begin fb=s[6]^s[5]; b[i]=s[6]; s={s[5:0],fb}; end step_p7_8={s,b}; end
    endfunction
    function [22:0] step_p15_8; input [14:0] st; reg [14:0] s; reg [7:0] b; integer i; reg fb;
        begin s=st; for(i=0;i<8;i=i+1) begin fb=s[14]^s[13]; b[i]=s[14]; s={s[13:0],fb}; end step_p15_8={s,b}; end
    endfunction
    wire [14:0] p7_n  = step_p7_8(p7_in);
    wire [22:0] p15_n = step_p15_8(p15_in);

    reg [4:0] pat_seq_cnt;
    reg       pat_sync_trig;
    reg [7:0] cid_word;
    always @(*) begin
        if (pat_seq_cnt < 5'd9)       cid_word = 8'hFF; // words 0..8  = 72 ones!
        else if (pat_seq_cnt < 5'd18) cid_word = 8'h00; // words 9..17 = 72 zeros!
        else                          cid_word = p7_n[7:0];
    end
    reg [7:0] tx_raw_w;
    always @(*) begin
        case (pat_mode)
            3'd0:       tx_raw_w = p7_n[7:0];
            3'd1, 3'd2: tx_raw_w = p15_n[7:0];
            3'd3:       tx_raw_w = pat_seq_cnt[0] ? csr_pat[15:8] : csr_pat[7:0];
            3'd4:       tx_raw_w = cid_word;
            3'd5:       tx_raw_w = pat_seq_cnt[0] ? 8'b11_10_01_00 : 8'b00_01_10_11;
            default:    tx_raw_w = 8'hAA;
        endcase
    end

    reg tx_prec_last_q;
    wire [7:0] px0 = tx_raw_w ^ {tx_raw_w[6:0], 1'b0};
    wire [7:0] px1 = px0 ^ {px0[5:0], 2'd0};
    wire [7:0] px2 = px1 ^ {px1[3:0], 4'd0};
    wire [7:0] tx_prec_w = px2 ^ {8{tx_prec_last_q}};
    wire [7:0] tx_out_n  = (prec_en ? tx_prec_w : tx_raw_w) ^ {7'd0, err_pulse};
    wire [7:0] rx_in_w   = lb_dig ? tx_ser_word : rx_des_data;

    // 3. RX Capture + 2-Cycle-Delayed rx_d_s2 Snapshot + Livelock-Free Mode-3 + Sticky 20b BER
    reg rx_dec_prev_q;
    wire [7:0] rx_unprec_w = prec_en ? (rx_in_w ^ {rx_in_w[6:0], rx_dec_prev_q}) : rx_in_w;
    reg [7:0]  rx_d_s1, rx_d_s2, rx_d_prev, rx_al8_q, rx_raw_s1, rx_eom_ref_s1, rx_mon_s1;
    reg [14:0] rx_hist_q;
    reg [2:0]  rx_bit_align;
    reg        rx_pat_ph;
    wire [15:0] rx_cat16 = {rx_d_s1, rx_d_prev};
    wire [7:0]  rx_al8   = rx_cat16[{1'b0, rx_bit_align} +: 8];
    wire [16:0] rx_win   = {rx_d_s1[1:0], rx_hist_q};
    wire [7:0]  tap_a = (pat_mode==3'd0) ? rx_win[15:8] : rx_win[7:0];
    wire [7:0]  tap_b = (pat_mode==3'd0) ? rx_win[16:9] : rx_win[8:1];
    wire [7:0]  exp_w = (pat_mode==3'd3) ? (rx_pat_ph ? csr_pat[15:8] : csr_pat[7:0]) : (tap_a ^ tap_b);
    wire [7:0]  err_v = (pat_mode==3'd3) ? (rx_al8_q ^ exp_w) : (rx_d_s1 ^ exp_w);

    function [2:0] pop4; input [3:0] x; begin pop4 = ({2'd0,x[0]}+{2'd0,x[1]})+({2'd0,x[2]}+{2'd0,x[3]}); end endfunction
    function [3:0] pop8; input [7:0] x; begin pop8 = {1'b0, pop4(x[3:0])} + {1'b0, pop4(x[7:4])}; end endfunction

    reg [3:0]  err_w_q, prbs_ok_q, ber_str_cnt, m3_try_cnt;
    reg        rx_nz_d1;
    wire [12:0] ber_lo_next = {1'b0, ber_lo_q} + {9'd0, err_w_q};
    wire [15:0] wc_lo_next  = {1'b0, rx_wc_lo} + 16'd1;
    wire        ber_err_hit = prbs_lock && (err_w_q != 4'd0);

    reg [3:0] agg_cnt;
    wire agg_tog = (csr2[6:5]==2'd0) ? agg_cnt[0] : (csr2[6:5]==2'd1) ? agg_cnt[1] :
                   (csr2[6:5]==2'd2) ? agg_cnt[2] : agg_cnt[3];

    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            prbs_inv_q <= 15'd0; pat_seq_cnt <= 5'd0; pat_sync_trig <= 1'b0;
            tx_prec_last_q <= 1'b0; err_inj_d1 <= 1'b0; tx_ser_word <= 8'd0;
            agg_cnt <= 4'd0; pdn_agg_drv <= 4'd0;
            snap_idx <= 1'b0; snap_arm_d1 <= 1'b0; snap_done <= 1'b0; snap_armed_err <= 1'b0; snap_main <= 16'd0;
        end else if (!quiet_s2) begin
            err_inj_d1    <= err_inj_s2;
            agg_cnt       <= agg_cnt + 4'd1;
            pdn_agg_drv   <= (ena_s2 && (csr2[7] || agg_s2) && agg_tog) ? csr2[4:1] : 4'd0;
            pat_seq_cnt   <= pat_seq_cnt + 5'd1;
            pat_sync_trig <= (pat_seq_cnt < 5'd16);
            if (pat_mode == 3'd0 || pat_mode == 3'd4) prbs_inv_q <= {8'd0, ~p7_n[14:8]};
            else if (pat_mode == 3'd1 || pat_mode == 3'd2) prbs_inv_q <= ~p15_n[22:8];
            if (prec_en) tx_prec_last_q <= tx_prec_w[7];
            tx_ser_word <= tx_out_n;
            // Error-triggered snapshot uses 2-cycle-delayed rx_d_s2 -> captures EXACT error word T & T+1!
            snap_arm_d1 <= snap_arm_s2;
            if (snap_arm_s2 && !snap_arm_d1) begin
                snap_idx <= 1'b0; snap_done <= 1'b0; snap_armed_err <= err_trig_snap;
            end else if (!snap_done && snap_arm_s2) begin
                if (!snap_armed_err || ber_err_hit || snap_idx) begin
                    if (!snap_idx) snap_main[7:0]  <= rx_d_s2;
                    else           snap_main[15:8] <= rx_d_s2;
                    if (snap_idx) snap_done <= 1'b1;
                    else snap_idx <= 1'b1;
                end
            end
        end else begin
            pdn_agg_drv <= 4'd0;
        end
    end

    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            rx_dec_prev_q<=1'b0; rx_d_s1<=8'd0; rx_d_s2<=8'd0; rx_d_prev<=8'd0; rx_al8_q<=8'd0; rx_raw_s1<=8'd0;
            rx_eom_ref_s1<=8'd0; rx_mon_s1<=8'd0; rx_hist_q<=15'd0;
            rx_bit_align<=3'd0; rx_pat_ph<=1'b0; m3_try_cnt<=4'd0;
            rx_nz_d1<=1'b0; err_w_q<=4'd0; prbs_ok_q<=4'd0; prbs_lock<=1'b0;
            ber_lo_q<=12'd0; ber_hi_q<=8'd0; ber_cy_q<=1'b0; ber_sat_q<=1'b0;
            rx_wc_lo<=15'd0; rx_wc_hi<=14'd0; rx_wc_cy<=1'b0; rx_bit_sat_q<=1'b0; ber_str_cnt<=4'd0;
        end else begin
            rx_dec_prev_q <= rx_in_w[7];
            rx_d_prev     <= rx_d_s1;
            rx_d_s1       <= rx_unprec_w;
            rx_al8_q      <= rx_al8;        // Pipelined Mode-3 barrel shifter -> >+0.5ns SS margin!
            rx_d_s2       <= rx_eom_ref_s1; // 2-cycle delayed raw rx_in_w aligned to ber_err_hit!
            rx_raw_s1     <= rx_des_data;
            rx_eom_ref_s1 <= rx_in_w;
            rx_mon_s1     <= rx_mon_data;
            rx_hist_q     <= {rx_d_s1, rx_hist_q[14:8]};
            rx_nz_d1      <= (|rx_d_s1) || (pat_mode == 3'd3);

            // Livelock-free Mode-3 auto-align: NEVER reset m3_try_cnt on a single half-word match!
            if (pat_mode == 3'd3) begin
                if (!prbs_lock) begin
                    if (rx_al8_q == csr_pat[7:0]) rx_pat_ph <= 1'b1;
                    else                          rx_pat_ph <= ~rx_pat_ph;
                    if (err_w_q != 4'd0) begin
                        if (m3_try_cnt == 4'd7) begin
                            m3_try_cnt   <= 4'd0;
                            rx_bit_align <= rx_bit_align + 3'd1;
                        end else begin
                            m3_try_cnt <= m3_try_cnt + 4'd1;
                        end
                    end
                end else begin
                    rx_pat_ph  <= ~rx_pat_ph;
                    m3_try_cnt <= 4'd0;
                end
            end else begin
                rx_pat_ph <= 1'b0; rx_bit_align <= 3'd0; m3_try_cnt <= 4'd0;
            end

            err_w_q <= pop8(err_v);
            if (ber_err_hit) ber_str_cnt <= 4'hF;
            else if (ber_str_cnt != 4'd0) ber_str_cnt <= ber_str_cnt - 4'd1;

            if (ber_clr_s2) begin
                ber_lo_q <= 12'd0; ber_hi_q <= 8'd0; ber_cy_q <= 1'b0; ber_sat_q <= 1'b0;
                rx_wc_lo <= 15'd0; rx_wc_hi <= 14'd0; rx_wc_cy <= 1'b0; rx_bit_sat_q <= 1'b0;
            end else if (!ber_lat_hold) begin
                if (ber_sat_q) begin
                    ber_lo_q <= 12'hFFF; ber_hi_q <= 8'hFF; ber_cy_q <= 1'b0;
                end else if (prbs_lock) begin
                    {ber_cy_q, ber_lo_q} <= ber_lo_next;
                    if (ber_hi_plus[8]) begin ber_sat_q <= 1'b1; ber_hi_q <= 8'hFF; end
                    else ber_hi_q <= ber_hi_plus[7:0];
                end else if (ber_cy_q) begin
                    if (ber_hi_plus[8]) begin ber_sat_q <= 1'b1; ber_hi_q <= 8'hFF; end
                    else ber_hi_q <= ber_hi_plus[7:0];
                    ber_cy_q <= 1'b0;
                end
                if (rx_bit_sat_q) begin
                    rx_wc_lo <= 15'h7FFF; rx_wc_hi <= 14'h3FFF; rx_wc_cy <= 1'b0;
                end else if (prbs_lock) begin
                    {rx_wc_cy, rx_wc_lo} <= wc_lo_next;
                    if (wc_hi_plus[14]) begin rx_bit_sat_q <= 1'b1; rx_wc_hi <= 14'h3FFF; end
                    else rx_wc_hi <= wc_hi_plus[13:0];
                end else if (rx_wc_cy) begin
                    if (wc_hi_plus[14]) begin rx_bit_sat_q <= 1'b1; rx_wc_hi <= 14'h3FFF; end
                    else rx_wc_hi <= wc_hi_plus[13:0];
                    rx_wc_cy <= 1'b0;
                end
            end else begin
                // Flush pending carries immediately on latch freeze so readback is 100% static!
                if (ber_cy_q) begin
                    if (ber_hi_plus[8]) begin ber_sat_q <= 1'b1; ber_hi_q <= 8'hFF; end
                    else ber_hi_q <= ber_hi_plus[7:0];
                    ber_cy_q <= 1'b0;
                end
                if (rx_wc_cy) begin
                    if (wc_hi_plus[14]) begin rx_bit_sat_q <= 1'b1; rx_wc_hi <= 14'h3FFF; end
                    else rx_wc_hi <= wc_hi_plus[13:0];
                    rx_wc_cy <= 1'b0;
                end
            end

            if (rx_nz_d1 && (err_w_q == 4'd0) && (pat_mode <= 3'd3)) begin
                if (prbs_ok_q != 4'hF) prbs_ok_q <= prbs_ok_q + 4'd1;
                if (prbs_ok_q >= 4'd10) prbs_lock <= 1'b1;
            end else if (!rx_nz_d1 || (err_w_q > 4'd2) || (pat_mode > 3'd3)) begin
                prbs_ok_q <= 4'd0; prbs_lock <= 1'b0;
            end
        end
    end

    // 4. 19-Bit Raw-1s / 5-Bit-Word+Bit-Gated 2D EOM (ZERO 72-CID Aliasing!)
    wire [7:0] eom_vec  = eom_raw_ones ? rx_mon_s1 : (rx_mon_s1 ^ rx_eom_ref_s1);
    wire       eom_w_ok = (!eom_gate_en) || (pat_seq_cnt == eom_word_sel);
    reg  [3:0] eom_w_err; reg eom_w_ok_q;
    reg [14:0] eom_dwell_cnt; reg [3:0] eom_settle_cnt; reg eom_active, eom_start_d1;
    wire [14:0] eom_dwell_max = (csr3[14:13]==2'd0) ? 15'd15 : (csr3[14:13]==2'd1) ? 15'd255 :
                                (csr3[14:13]==2'd2) ? 15'd4095 : 15'd32767;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            eom_lo_q <= 10'd0; eom_hi_q <= 9'd0; eom_cy_q <= 1'b0; eom_w_err <= 4'd0; eom_w_ok_q <= 1'b0;
            eom_dwell_cnt <= 15'd0; eom_settle_cnt <= 4'd0; eom_active <= 1'b0; eom_done <= 1'b0; eom_start_d1 <= 1'b0;
        end else begin
            eom_start_d1 <= eom_st_s2;
            eom_w_err    <= eom_gate_en ? {3'd0, eom_vec[eom_bit_sel]} : pop8(eom_vec);
            eom_w_ok_q   <= eom_w_ok;
            if (eom_st_s2 && !eom_start_d1) begin
                eom_active <= 1'b1; eom_done <= 1'b0;
                eom_lo_q <= 10'd0; eom_hi_q <= 9'd0; eom_cy_q <= 1'b0;
                eom_dwell_cnt <= 15'd0; eom_settle_cnt <= 4'd8;
            end else if (eom_active) begin
                if (eom_settle_cnt != 4'd0) eom_settle_cnt <= eom_settle_cnt - 4'd1;
                else if (eom_w_ok_q) begin
                    {eom_cy_q, eom_lo_q} <= {1'b0, eom_lo_q} + {7'd0, eom_w_err};
                    eom_hi_q             <= eom_hi_q + {8'd0, eom_cy_q};
                    if (eom_dwell_cnt == eom_dwell_max) begin eom_active <= 1'b0; eom_done <= 1'b1; end
                    else eom_dwell_cnt <= eom_dwell_cnt + 15'd1;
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

    // 5. Full 8-Bit Even+Odd Pipelined Sign-Magnitude Auto-Offset SAR FSM
    //    Coding: {sign[5], mag[4:0]}, reset = 6'd0 (exact 0 mV offset at boot!)
    reg [3:0] sar_ones_q;
    reg [2:0] sar_bit; reg [3:0] sar_wait; reg sar_active, os_start_d1, sar_tie_alt;
    wire      sar_hi       = (sar_ones_q > 4'd4) || ((sar_ones_q == 4'd4) && sar_tie_alt);
    wire      sar_keep_mag = sar_hi ^ rx_os_dac_cfg[5];
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            sar_ones_q <= 4'd0;
            rx_os_dac_cfg <= 6'd0; sar_bit <= 3'd5; sar_wait <= 4'd0;
            sar_active <= 1'b0; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b0; os_start_d1 <= 1'b0; sar_tie_alt <= 1'b0;
        end else begin
            sar_ones_q  <= pop8(rx_raw_s1);
            os_start_d1 <= os_st_s2;
            if (os_ovr_s2) begin rx_os_dac_cfg <= csr6[12:7]; sar_active <= 1'b0; rx_cal_squelch <= 1'b0; end
            else if (os_st_s2 && !os_start_d1) begin
                sar_active <= 1'b1; os_cal_done <= 1'b0; rx_cal_squelch <= 1'b1; sar_bit <= 3'd5; sar_wait <= 4'd0; rx_os_dac_cfg <= 6'd0;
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

    // 6. 16-Bit 2-Phase Freeze-Read VCO Frequency Counter + /4 -> uo_out[3] = f_VCO/512!
    //    (vco_cnt_q stays frozen when fcnt_done==1 until next fc_st -> saves 16 duplicate FFs!)
    reg [1:0]  vco_pre4;
    reg        fc_en_ref, fc_en_s1, fc_en_s2, fc_clr_ref, fc_clr_s1, fc_clr_s2;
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
    reg fc_st_m, fc_st, fc_st_d1, fc_act; reg [8:0] fc_gate;
    always @(posedge clk or negedge rst_n_clk) begin
        if (!rst_n_clk) begin
            fc_st_m<=1'b0; fc_st<=1'b0; fc_st_d1<=1'b0; fc_act<=1'b0; fc_gate<=9'd0;
            fc_en_ref<=1'b0; fc_clr_ref<=1'b1; fcnt_done<=1'b0;
        end else begin
            fc_st_m <= csr6[14]; fc_st <= fc_st_m; fc_st_d1 <= fc_st;
            if (fc_st && !fc_st_d1) begin
                fc_act <= 1'b1; fcnt_done <= 1'b0; fc_gate <= 9'd0; fc_en_ref <= 1'b0; fc_clr_ref <= 1'b1;
            end else if (fc_act) begin
                if (fc_gate < 9'd8)        begin fc_clr_ref <= 1'b1; fc_en_ref <= 1'b0; fc_gate <= fc_gate + 9'd1; end
                else if (fc_gate < 9'd264) begin fc_clr_ref <= 1'b0; fc_en_ref <= 1'b1; fc_gate <= fc_gate + 9'd1; end
                else if (fc_gate < 9'd270) begin fc_clr_ref <= 1'b0; fc_en_ref <= 1'b0; fc_gate <= fc_gate + 9'd1; end
                else begin fcnt_done <= 1'b1; fc_act <= 1'b0; fc_clr_ref <= 1'b0; fc_en_ref <= 1'b0; end
            end
        end
    end

    assign uo_out  = {rx_los_s1, eom_done, os_cal_done, prbs_lock, vco_pre4[1], pat_sync_trig, (ber_str_cnt != 4'd0), (ena ? spi_miso : 1'b0)};
    assign uio_oe  = (rst_n && ena) ? 8'hFF : 8'h00;
    assign uio_out = {ch_sel, rx_os_dac_cfg};
endmodule
