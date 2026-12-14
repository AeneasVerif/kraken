# Signoff SDC for analog_support_dig (IHP SG13CMOS5L, 1.20 V)
# Times the 500 MHz ring-oscillator divider (ro_fast -> ro_d2 /2 -> ro_clk /4) and 125 MHz 4-phase Johnson counter.

create_clock -name ro_fast -period 2.0 [get_ports ro_fast]
create_clock -name ext_clk -period 8.0 [get_ports ext_clk]

# Generated ripple divider clocks (ro_d2 = ro_fast/2 = 250 MHz, ro_clk = ro_d2/2 = 125 MHz)
# OpenSTA pin direction attribute is "output" (not "out"); fail loudly if divider pins are missing.
set ro_d2_pin  [get_pins -of_objects [get_nets ro_d2]  -filter "direction == output"]
set ro_clk_pin [get_pins -of_objects [get_nets ro_clk] -filter "direction == output"]
if {[llength $ro_d2_pin] == 0} {
    error "macro.sdc: ro_d2 driver pin not found (direction == output)"
}
if {[llength $ro_clk_pin] == 0} {
    error "macro.sdc: ro_clk driver pin not found (direction == output)"
}
create_generated_clock -name ro_d2  -source [get_ports ro_fast] -divide_by 2 $ro_d2_pin
create_generated_clock -name ro_clk -source $ro_d2_pin -divide_by 2 $ro_clk_pin

set_clock_uncertainty -setup 0.15 [all_clocks]
set_clock_uncertainty -hold  0.10 [all_clocks]
set_clock_transition 0.10 [all_clocks]
set_clock_groups -asynchronous -group [get_clocks -quiet {ro_fast ro_d2 ro_clk}] -group [get_clocks ext_clk]

set_timing_derate -early 0.95
set_timing_derate -late  1.05

# Static config/enable inputs (never toggle synchronously with ext_clk/ro_fast)
set_false_path -from [get_ports {ena sel_ro mode_1x}]
set_input_delay  -clock ext_clk -max 0.8 [get_ports rst_n]
set_input_delay  -clock ext_clk -min 0.5 [get_ports rst_n]
# Bound combinational launch delay of analog sampling phase clocks ph0..3 <= 2.5 ns
set_max_delay 2.5 -from [get_ports ext_clk] -to [get_ports {ph0 ph1 ph2 ph3}]
set_output_delay -clock ext_clk -max 0.8 [get_ports clk_div4]
set_output_delay -clock ext_clk -min -0.2 [get_ports clk_div4]
set_driving_cell -lib_cell sg13cmos5l_buf_4 -pin X [all_inputs]
set_load 0.03 [all_outputs]
