# Official Tiny Tapeout 4x2 ihp-sg13g2 Signoff Split-OCV SDC (20.0 ns = 50 MHz)
create_clock [get_ports clk] -name clk -period 20.0
set_max_fanout 8 [current_design]
set_max_transition 0.75 [current_design]

# Split Clock/Data OCV: full +/-10% clock, -10% early data, +5% late data
set_timing_derate -early 0.90 -clock
set_timing_derate -late  1.10 -clock
set_timing_derate -early 0.90 -data
set_timing_derate -late  1.05 -data

# Asymmetric uncertainty: 0.35 ns hold (overridable via --hold-uncert), 0.25 ns setup
set_clock_uncertainty -hold  0.35 [get_clocks clk]
set_clock_uncertainty -setup 0.25 [get_clocks clk]
set_clock_transition 0.15 [get_clocks clk]

# Realistic Tiny Tapeout 2.0 pF mux load
set_load 2.0 [get_ports {uo_out[*] uio_out[*] uio_oe[*]}]

# Explicit -max AND -min 0.0 input delays (closes -min hold blind spot on ALL 16 I/O pins)
set_input_delay -max 2.0 -clock [get_clocks clk] [get_ports {ena ui_in[0] ui_in[1] ui_in[2] ui_in[3] ui_in[4] ui_in[6] ui_in[7] uio_in[*]}]
set_input_delay -min 0.0 -clock [get_clocks clk] [get_ports {ui_in[0] ui_in[1] ui_in[2] ui_in[3] ui_in[4] ui_in[6] ui_in[7] uio_in[*]}]
set_input_delay -max 3.2 -clock [get_clocks clk] [get_ports {rst_n ui_in[5]}]
set_input_delay -min 0.0 -clock [get_clocks clk] [get_ports {ui_in[5]}]

# Async rst_n release is synchronized on-chip by 3-FF AON rstSync[2:0] (gating clkEn=0 for 3 cycles).
# ena is Tiny Tapeout's static mux-select pin (constant HIGH while project is selected).
set_false_path -hold -from [get_ports {rst_n ena}]
set_max_delay 5.0 -from [get_ports rst_n] -to [get_pins -filter {name == RESET_B}]

set_output_delay -max 3.2 -clock [get_clocks clk] [get_ports {uo_out[*] uio_out[*] uio_oe[*]}]
set_output_delay -min 0.0 -clock [get_clocks clk] [get_ports {uo_out[*] uio_out[*] uio_oe[*]}]

set_driving_cell -lib_cell sg13g2_buf_2 -pin X [all_inputs]
set_driving_cell -lib_cell sg13g2_buf_4 -pin X [get_ports clk]
