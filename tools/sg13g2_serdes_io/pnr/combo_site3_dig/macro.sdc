create_clock -name clk         -period 4.00 [get_ports clk]
create_clock -name vco_div_clk -period 6.67 [get_ports vco_div_clk]
create_clock -name spi_sclk    -period 40.0 [get_ports {ui_in[0]}]
set_clock_groups -asynchronous -group {clk} -group {vco_div_clk} -group {spi_sclk}
set_clock_uncertainty 0.25 [all_clocks]
set_clock_transition 0.08 [all_clocks]
set_timing_derate -early 0.95
set_timing_derate -late 1.05
set_max_fanout 8 [current_design]

set_input_delay  -clock clk      -max 0.30 [get_ports {rx_des_data* rx_mon_data* rx_los_in}]
set_input_delay  -clock clk      -min 0.15 [get_ports {rx_des_data* rx_mon_data* rx_los_in}]
set_input_delay  -clock spi_sclk -max 3.00 [get_ports {ui_in[1] ui_in[2]}]
set_input_delay  -clock spi_sclk -min 0.50 [get_ports {ui_in[1] ui_in[2]}]

set_output_delay -clock clk      -max 0.30 [get_ports {tx_ser_word*}]
set_output_delay -clock clk      -min 0.05 [get_ports {tx_ser_word*}]
set_output_delay -clock spi_sclk -clock_fall -max 3.00 [get_ports {uo_out[0]}]
set_output_delay -clock spi_sclk -clock_fall -min 0.50 [get_ports {uo_out[0]}]

set_false_path -from [get_ports {rst_n ena ui_in[3] ui_in[4] ui_in[5] ui_in[6] ui_in[7] uio_in*}]
set_false_path -to   [get_ports {uo_out[1] uo_out[2] uo_out[3] uo_out[4] uo_out[5] uo_out[6] uo_out[7] uio_out* uio_oe* ch_sel* atest_sel* ffe_* ctle_* tx_slew_cfg* dcc_en rf_ext_en vco_band* vco_gm_boost* rx_os_dac_cfg* rx_os_sign eom_* pdn_agg_drv* rx_cal_squelch pam4_mode_en blk_en_mask* clk_src_sel* ldo_trim_cfg* eom_tap_sel vref_ext_sel temp_10x_sel rx_ext_en div128_sel pat_mode* pat_lone1_en pat_cid72_en can_ro_en dig_quiet_bist}]
set_load 0.008 [all_outputs]
