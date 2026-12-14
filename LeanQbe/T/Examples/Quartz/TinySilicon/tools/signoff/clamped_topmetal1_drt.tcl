# Strictly Clamped TopMetal1 Detailed Routing + Clamped Antenna Repair (ZERO TopMetal2 / TopVia2)
# Explicit -inst_pattern {^u_sram$} + unconditional post-loop global_connect.
source $::env(SCRIPTS_DIR)/openroad/common/io.tcl

read_current_odb

proc do_w5_global_connect {} {
  add_global_connection -net VPWR -pin_pattern {^VDD$} -power
  add_global_connection -net VGND -pin_pattern {^VSS$} -ground
  add_global_connection -net VPWR -inst_pattern {^u_sram$} -pin_pattern {^VDD!$} -power
  add_global_connection -net VPWR -inst_pattern {^u_sram$} -pin_pattern {^VDDARRAY!$} -power
  add_global_connection -net VGND -inst_pattern {^u_sram$} -pin_pattern {^VSS!$} -ground
  global_connect
}

# Re-assert Metal2-TopMetal1 clamp right before detailed_route.
set_routing_layers -signal Metal2-TopMetal1 -clock Metal4-TopMetal1
set_thread_count $::env(DRT_THREADS)
set drc_out "$::env(STEP_DIR)/$::env(DESIGN_NAME).drc"
detailed_route -output_drc $drc_out -droute_end_iter $::env(DRT_OPT_ITERS) -or_seed 42 -verbose 1

# Post-DRT clamped antenna repair (strictly Metal2-TopMetal1).
set ant_i 1
while {$ant_i <= 3 && [check_antennas]} {
  puts "\[CLAMPED-DRT\] Post-DRT antenna repair iter $ant_i..."
  set_routing_layers -signal Metal2-TopMetal1 -clock Metal4-TopMetal1
  set inserted [repair_antennas sg13g2_antennanp -ratio_margin 20]
  if {$inserted} {
    do_w5_global_connect
    set_routing_layers -signal Metal2-TopMetal1 -clock Metal4-TopMetal1
    detailed_route -output_drc $drc_out -droute_end_iter $::env(DRT_OPT_ITERS) -or_seed 42 -verbose 1
  } else {
    break
  }
  incr ant_i
}
# Unconditional post-loop global_connect.
do_w5_global_connect
puts "\[CLAMPED-DRT\] Final DRT DRVs = [drt::detailed_route_num_drvs]"
check_antennas
write_views
