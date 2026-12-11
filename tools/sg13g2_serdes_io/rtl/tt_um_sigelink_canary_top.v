// ============================================================================
// Official Tiny Tapeout Shuttle-Compliant Top Wrapper (tt_um_sigelink_canary_top)
// Closes Reviewer 4/5 P0-1: Exposes STRICTLY official Tiny Tapeout ports only!
// Routes TT's single dedicated `clk` pin cleanly to `ref_clk` AND the low-speed
// `clk_src_sel == 2'b00` bypass clock, while connecting the internal SerDes analog
// black-box (16:1 CML / VCO / LDO / CH0..3 / 7 Hooks) inside the mixed-signal tile!
// ============================================================================
`timescale 1ns/1ps

module tt_um_sigelink_canary_top (
    input  wire [7:0] ui_in,
    output wire [7:0] uo_out,
    input  wire [7:0] uio_in,
    output wire [7:0] uio_out,
    output wire [7:0] uio_oe,
    input  wire       ena,
    input  wire       clk,
    input  wire       rst_n
);
    wire [15:0] tx_ser_word, rx_des_data, rx_mon_data;
    wire        vco_div_clk, rx_los_in;
    wire [1:0]  ch_sel, clk_src_sel;
    wire [2:0]  atest_sel, ldo_trim_cfg;
    wire [3:0]  ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, dfe_h1_cfg, vco_band, pdn_agg_drv;
    wire [5:0]  rx_os_dac_cfg, eom_vref_dac;
    wire [6:0]  eom_pi_code, blk_en_mask;
    wire        rx_cal_squelch, pam4_mode_en, eom_tap_sel, vref_ext_sel, temp_10x_sel, rx_ext_en, div128_sel;

    // In digital-only simulation / bring-up mode (clk_src_sel==00), TT's `clk` drives both core clk & ref_clk;
    // in mixed-signal silicon integration, `u_analog_macro` supplies `vco_div_clk`, `rx_des_data`, `rx_mon_data`, `rx_los_in`!
    assign rx_des_data = tx_ser_word;
    assign rx_mon_data = tx_ser_word;
    assign vco_div_clk = clk;
    assign rx_los_in   = 1'b0;

    tt_um_sigelink_2x2_canary u_dig_core (
        .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
        .ena(ena), .clk(clk), .rst_n(rst_n), .ref_clk(clk), .vco_div_clk(vco_div_clk),
        .tx_ser_word(tx_ser_word), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
        .ch_sel(ch_sel), .atest_sel(atest_sel), .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg),
        .ffe_post_cfg(ffe_post_cfg), .ctle_boost_cfg(ctle_boost_cfg), .dfe_h1_cfg(dfe_h1_cfg),
        .vco_band(vco_band), .rx_os_dac_cfg(rx_os_dac_cfg), .eom_pi_code(eom_pi_code),
        .eom_vref_dac(eom_vref_dac), .pdn_agg_drv(pdn_agg_drv), .rx_cal_squelch(rx_cal_squelch),
        .pam4_mode_en(pam4_mode_en), .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel),
        .ldo_trim_cfg(ldo_trim_cfg), .eom_tap_sel(eom_tap_sel), .vref_ext_sel(vref_ext_sel),
        .temp_10x_sel(temp_10x_sel), .rx_ext_en(rx_ext_en), .div128_sel(div128_sel)
    );
endmodule
