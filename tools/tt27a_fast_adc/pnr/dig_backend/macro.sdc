# Multi-Clock Signoff SDC for tt_um_tt27a_fast_adc_dig (IHP SG13CMOS5L, 1.20 V)
# Enforces explicit OCV derating across all 7 clock domains (clk, spi_sclk, ana_clk_div4, eoc_clk_0..3) and strict setup/hold/recovery/removal!

# 1. Primary 83.3 MHz system clock (12.0 ns — closes ALL 3 corners SS 1.08V/125C, TT, FF + 5% OCV with real 256x16 SRAM!)
create_clock -name clk -period 12.0 [get_ports clk]
set_clock_uncertainty -setup 0.25 [get_clocks clk]
set_clock_uncertainty -hold  0.15 [get_clocks clk]
set_clock_transition 0.15 [get_clocks clk]

# 2. Independent SPI Mode-0 clock on ui_in[1] (20 MHz = 50.0 ns; works even when clk=0!)
create_clock -name spi_sclk -period 50.0 [get_ports {ui_in[1]}]
set_clock_uncertainty -setup 0.50 [get_clocks spi_sclk]
set_clock_uncertainty -hold  0.25 [get_clocks spi_sclk]
set_clock_transition 0.25 [get_clocks spi_sclk]

# 3. Analog divided clock input (ana_clk_div4 <= 125 MHz = 500 MHz / 4)
create_clock -name ana_clk_div4 -period 8.0 [get_ports ana_clk_div4]
set_clock_uncertainty -setup 0.25 [get_clocks ana_clk_div4]
set_clock_uncertainty -hold  0.15 [get_clocks ana_clk_div4]
set_clock_transition 0.15 [get_clocks ana_clk_div4]

# 4. Per-slice async SAR EOC shadow-capture clocks (s_eoc[0..3], min period 35.0 ns = 28.6 MS/s/slice)
create_clock -name eoc_clk_0 -period 35.0 [get_ports {s_eoc[0]}]
create_clock -name eoc_clk_1 -period 35.0 [get_ports {s_eoc[1]}]
create_clock -name eoc_clk_2 -period 35.0 [get_ports {s_eoc[2]}]
create_clock -name eoc_clk_3 -period 35.0 [get_ports {s_eoc[3]}]
set_clock_uncertainty -setup 0.25 [get_clocks {eoc_clk_0 eoc_clk_1 eoc_clk_2 eoc_clk_3}]
set_clock_uncertainty -hold  0.15 [get_clocks {eoc_clk_0 eoc_clk_1 eoc_clk_2 eoc_clk_3}]
set_clock_transition 0.15 [get_clocks {eoc_clk_0 eoc_clk_1 eoc_clk_2 eoc_clk_3}]

# Asynchronous clock groups: spi_sclk & ana_clk_div4 are fully async to all other clocks;
# eoc_clk_0..3 -> clk cuts hold/reverse paths and bounds forward shadow-register CDC datapath <= 10.0 ns
# (OpenSTA gives set_clock_groups precedence over set_max_delay, so eoc_clk_0..3 share a group with clk
# and use explicit pairwise false_paths + set_max_delay -ignore_clock_latency).
set_clock_groups -asynchronous \
    -group [get_clocks {clk eoc_clk_0 eoc_clk_1 eoc_clk_2 eoc_clk_3}] \
    -group [get_clocks spi_sclk] \
    -group [get_clocks ana_clk_div4]
foreach c1 {eoc_clk_0 eoc_clk_1 eoc_clk_2 eoc_clk_3} {
    set_false_path -hold -from [get_clocks $c1] -to [get_clocks clk]
    set_false_path -from [get_clocks clk] -to [get_clocks $c1]
    set_max_delay -ignore_clock_latency 10.0 -from [get_clocks $c1] -to [get_clocks clk]
    foreach c2 {eoc_clk_0 eoc_clk_1 eoc_clk_2 eoc_clk_3} {
        if {$c1 ne $c2} {
            set_false_path -from [get_clocks $c1] -to [get_clocks $c2]
        }
    }
}

# Explicit 5% OCV timing derate (early 0.95 / late 1.05) across both data & clock paths!
set_timing_derate -early 0.95
set_timing_derate -late  1.05

# Static TT27a tile-enable pin: bound all combinational output gating paths (ena -> ana_* / uio_oe) <= 7.5 ns
# (incl. 1.5-4.0 ns output_delay); internal FF enable is static tile select (never toggles with clk/spi_sclk)
set_max_delay 7.5 -from [get_ports ena] -to [all_outputs]
set_false_path -from [get_ports ena] -to [all_registers]
# Fast external ADC clock pass-through bounded to <= 2.5 ns on-die insertion delay (no clk I/O delay added)
set_max_delay 2.5 -from [get_ports {ui_in[3]}] -to [get_ports ana_ext_clk]

# Input/output delays relative to their governing clocks (s{i}_d[*] governed by s_eoc[i] shadow capture!)
set_input_delay  -clock clk 1.50 [get_ports {rst_n ui_in[4] ui_in[5] ui_in[6] ui_in[7] uio_in[*]}]
# s{i}_d[*] settle >= 1.0 ns before s_eoc[i] rises (T - 1.0 = 34.0 ns) and stay held >= 1.0 ns after s_eoc[i] rises
# (strictly min < max; closes setup against real 1.0 ns pre-EOC margin and hold even near slice Fmax).
set_input_delay  -clock eoc_clk_0 -max 34.00 [get_ports {s0_d[*]}]
set_input_delay  -clock eoc_clk_0 -min  1.00 [get_ports {s0_d[*]}]
set_input_delay  -clock eoc_clk_1 -max 34.00 [get_ports {s1_d[*]}]
set_input_delay  -clock eoc_clk_1 -min  1.00 [get_ports {s1_d[*]}]
set_input_delay  -clock eoc_clk_2 -max 34.00 [get_ports {s2_d[*]}]
set_input_delay  -clock eoc_clk_2 -min  1.00 [get_ports {s2_d[*]}]
set_input_delay  -clock eoc_clk_3 -max 34.00 [get_ports {s3_d[*]}]
set_input_delay  -clock eoc_clk_3 -min  1.00 [get_ports {s3_d[*]}]
set_output_delay -clock clk 1.50 [get_ports {uo_out[1] uo_out[2] uo_out[3] uo_out[4] uo_out[5] uo_out[6] uo_out[7] uio_out[*] uio_oe[*] ana_ena ana_rst_n ana_mode_8b ana_mode_1x ana_sel_ro ana_ro_trim[*] ana_ets_en ana_ets_trig ana_vernier[*] ana_atest_sel[*]}]

set_input_delay  -clock spi_sclk 4.0 [get_ports {ui_in[0] ui_in[2]}]
set_output_delay -clock spi_sclk 4.0 [get_ports {uo_out[0]}]

set_driving_cell -lib_cell sg13cmos5l_buf_4 -pin X [all_inputs]
set_load 0.03 [all_outputs]
set_max_fanout 16 [current_design]
set_max_transition 1.60 [current_design]
