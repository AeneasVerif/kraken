# Strictly Clamped 4-Metal (Metal1/Metal2-Metal4) Detailed Routing for TTIHP27a (ihp-sg13cmos5l)
# Review #88 [R88-C1] Part A: Pre-DRT FIRM Decap Reservation + Pass-2 DPL-0036 catch fallback!
# ZERO TopMetal1 signal/clock routing!
source $::env(SCRIPTS_DIR)/openroad/common/io.tcl
read_current_odb

# Reviewer #21/#25 CRITICAL-02: Destroy ALL stale EXCLUSIVE TritonPart groups & regions so antenna diodes place legally!
set _blk [ord::get_db_block]
foreach _g [$_blk getGroups] {
    set _gn [$_g getName]
    puts "\[CLAMPED-M4-DRT\] Removing stale group $_gn before DRT/antenna repair."
    catch { odb::dbGroup_destroy $_g }
}
foreach _r [$_blk getRegions] {
    set _rn [$_r getName]
    puts "\[CLAMPED-M4-DRT\] Removing stale region $_rn before DRT/antenna repair."
    catch { odb::dbRegion_destroy $_r }
}

# Review #32 Section 2.2: Clip user Metal4 ROUTING_OBSTRUCTIONS out of VPWR/VGND stripe X intervals
# so check_power_grid sees ZERO obstruction shorts while keeping signal Metal4 100% blocked over u_sram!
set _dbu [$_blk getDbUnitsPerMicron]
set _m4 [[ord::get_db_tech] findLayer "Metal4"]
set _pad [expr {int(round(0.30 * $_dbu))}]
set _sivs {}
foreach _nn {VPWR VGND} {
    set _net [$_blk findNet $_nn]
    if {$_net == "NULL"} continue
    foreach _sw [$_net getSWires] {
        foreach _b [$_sw getWires] {
            set _l [$_b getTechLayer]
            if {$_l != "NULL" && [$_l getName] == "Metal4" && ([$_b yMax] - [$_b yMin]) > ([$_b xMax] - [$_b xMin])} {
                lappend _sivs [list [expr {[$_b xMin] - $_pad}] [expr {[$_b xMax] + $_pad}]]
            }
        }
    }
}
set _sivs [lsort -integer -index 0 $_sivs]
set _merged {}
foreach _iv $_sivs {
    lassign $_iv _a _b
    if {[llength $_merged] > 0 && $_a <= [lindex [lindex $_merged end] 1]} {
        set _prev [lindex $_merged end]
        set _merged [lreplace $_merged end end [list [lindex $_prev 0] [expr {max([lindex $_prev 1], $_b)}]]]
    } else {
        lappend _merged [list $_a $_b]
    }
}
set _n_orig 0; set _n_new 0
foreach _obs [$_blk getObstructions] {
    set _bb [$_obs getBBox]
    set _l [$_bb getTechLayer]
    if {$_l == "NULL" || [$_l getName] != "Metal4"} continue
    set _ox0 [$_bb xMin]; set _oy0 [$_bb yMin]; set _ox1 [$_bb xMax]; set _oy1 [$_bb yMax]
    set _hit 0
    foreach _iv $_merged {
        lassign $_iv _sa _sb
        if {$_ox1 > $_sa && $_ox0 < $_sb} { set _hit 1; break }
    }
    if {!$_hit} continue
    incr _n_orig
    odb::dbObstruction_destroy $_obs
    set _cur $_ox0
    foreach _iv $_merged {
        lassign $_iv _sa _sb
        if {$_sb <= $_cur} continue
        if {$_sa >= $_ox1} break
        if {$_sa > $_cur + int(0.10 * $_dbu)} {
            odb::dbObstruction_create $_blk $_m4 $_cur $_oy0 [expr {min($_sa, $_ox1)}] $_oy1
            incr _n_new
        }
        set _cur [expr {max($_cur, $_sb)}]
    }
    if {$_cur + int(0.10 * $_dbu) < $_ox1} {
        odb::dbObstruction_create $_blk $_m4 $_cur $_oy0 $_ox1 $_oy1
        incr _n_new
    }
}
puts "\[CLAMPED-M4-DRT\] Clipped $_n_orig user Metal4 obs around [llength $_merged] PG stripes -> $_n_new non-overlapping obs (0 PG obs shorts!)."

proc connect_pg_diodes {} {
    add_global_connection -net VPWR -pin_pattern {^VDD$} -power
    add_global_connection -net VGND -pin_pattern {^VSS$} -ground
    add_global_connection -net VPWR -inst_pattern {^u_sram$} -pin_pattern {^VDD!$} -power
    add_global_connection -net VPWR -inst_pattern {^u_sram$} -pin_pattern {^VDDARRAY!$} -power
    add_global_connection -net VGND -inst_pattern {^u_sram$} -pin_pattern {^VSS!$} -ground
    global_connect
}

# ==============================================================================
# Review #88 [R88-C1] Part A: Pre-DRT FIRM Decap Reservation (4-Metal M1-Safe!)
#   1. Clear any stale fillers first (prevents Trap 3 CORE SPACER overlaps).
#   2. Run filler_placement with {decap_8 decap_4 fill_2 fill_1} (avoids Trap 1 DPL-0002!).
#   3. Destroy ONLY fill_1/fill_2 (keeps 1..3-site gaps free for antenna diodes).
#   4. Mark all kept decap_8/decap_4 instances FIRM (avoids Trap 2 repair_antennas motion!).
#   5. Run global_connect IMMEDIATELY before detailed_route so DRT treats every decap
#      Metal1 VDD/VSS comb as a real PG obstacle!
# ==============================================================================
set _stale_f 0
foreach _inst [$_blk getInsts] {
    set _mn [[$_inst getMaster] getName]
    if {$_mn in {sg13cmos5l_decap_8 sg13cmos5l_decap_4 sg13cmos5l_fill_2 sg13cmos5l_fill_1}} {
        odb::dbInst_destroy $_inst
        incr _stale_f
    }
}
if {$_stale_f > 0} {
    puts "\[CLAMPED-M4-DRT\] Cleared $_stale_f pre-existing filler/decap instances before Part-A reservation."
}

filler_placement {sg13cmos5l_decap_8 sg13cmos5l_decap_4 sg13cmos5l_fill_2 sg13cmos5l_fill_1}

set _n_d8 0; set _n_d4 0; set _n_f_rm 0
foreach _inst [$_blk getInsts] {
    set _mn [[$_inst getMaster] getName]
    if {$_mn in {sg13cmos5l_fill_1 sg13cmos5l_fill_2}} {
        odb::dbInst_destroy $_inst
        incr _n_f_rm
    } elseif {$_mn == "sg13cmos5l_decap_8"} {
        $_inst setPlacementStatus FIRM
        incr _n_d8
    } elseif {$_mn == "sg13cmos5l_decap_4"} {
        $_inst setPlacementStatus FIRM
        incr _n_d4
    }
}
set _est_nom_pf [format %.2f [expr {($_n_d8 * 38.5 + $_n_d4 * 19.2) / 1000.0}]]
set _est_slow_pf [format %.2f [expr {($_n_d8 * 33.88 + $_n_d4 * 16.90) / 1000.0}]]
puts "\[CLAMPED-M4-DRT\] PRE_DRT_FIRM_DECAP: decap_8=$_n_d8 decap_4=$_n_d4 fill_stripped=$_n_f_rm est_nom_pf=$_est_nom_pf est_psp103_slow_pf=$_est_slow_pf"
connect_pg_diodes
flush stdout

if { [info exists ::env(DRT_THREADS)] } {
    set_thread_count $::env(DRT_THREADS)
} else {
    set_thread_count 4
}
set rt_min [expr {[info exists ::env(RT_MIN_LAYER)] ? $::env(RT_MIN_LAYER) : "Metal1"}]
set clk_min [expr {[info exists ::env(RT_CLOCK_MIN_LAYER)] ? $::env(RT_CLOCK_MIN_LAYER) : "Metal2"}]
set_routing_layers -signal "${rt_min}-Metal4" -clock "${clk_min}-Metal4"

set arg_list [list]
lappend arg_list -output_drc $::env(STEP_DIR)/$::env(DESIGN_NAME).drc
lappend arg_list -output_maze $::env(STEP_DIR)/$::env(DESIGN_NAME)_maze.log
lappend arg_list -droute_end_iter $::env(DRT_OPT_ITERS)
lappend arg_list -verbose 1

detailed_route {*}$arg_list

# Review #57 [R57-C2]: Always checkpoint Pass-1 DRT on disk before antenna repair!
write_db "$::env(STEP_DIR)/pass1_drt0_ckpt.odb"
puts "\[CLAMPED-M4-DRT\] Checkpointed Pass-1 DRT to $::env(STEP_DIR)/pass1_drt0_ckpt.odb"
flush stdout

# Review #88 [R88-C1] Part A Pass-2 guard:
# Keep decap_8/decap_4 FIRM across repair_antennas (moved_decap=0).
# If repair_antennas hits DPL-0036 near a saturated bank, strip decaps ONCE,
# retry repair_antennas, finish Pass-2 detailed_route, and let Part B
# (M1SafeFillInsertion) re-place ONLY M1-wire-free decap_8/decap_4!
set _decap_stripped 0
set ant_iter 1
while {$ant_iter <= 4} {
    set _ant_rc [catch { repair_antennas sg13cmos5l_antennanp -ratio_margin 20 -allow_congestion } _ant_res]
    if {$_ant_rc != 0} {
        puts "\[CLAMPED-M4-DRT\] WARNING: repair_antennas pass $ant_iter threw error: $_ant_res"
        if {!$_decap_stripped} {
            set _rm_d 0
            foreach _inst [$_blk getInsts] {
                set _mn [[$_inst getMaster] getName]
                if {$_mn in {sg13cmos5l_decap_8 sg13cmos5l_decap_4}} {
                    odb::dbInst_destroy $_inst
                    incr _rm_d
                }
            }
            set _decap_stripped 1
            puts "\[CLAMPED-M4-DRT\] PRE_DRT_DECAP_STRIPPED_ON_DPL0036: removed=$_rm_d decaps; retrying repair_antennas (Part B M1SafeFillInsertion will re-place M1-safe decaps)."
            flush stdout
            set diodes_ins [repair_antennas sg13cmos5l_antennanp -ratio_margin 20 -allow_congestion]
        } else {
            error "repair_antennas failed even after stripping decaps: $_ant_res"
        }
    } else {
        set diodes_ins $_ant_res
    }
    puts "\[CLAMPED-M4-DRT\] Antenna repair pass $ant_iter (-ratio_margin 20, decap_stripped=$_decap_stripped): inserted=$diodes_ins"
    if {$diodes_ins > 0} {
        connect_pg_diodes
        detailed_route {*}$arg_list
        write_db "$::env(STEP_DIR)/post_ant${ant_iter}_ckpt.odb"
        puts "\[CLAMPED-M4-DRT\] Checkpointed Post-Antenna pass $ant_iter DRT to $::env(STEP_DIR)/post_ant${ant_iter}_ckpt.odb"
        flush stdout
    } else {
        break
    }
    incr ant_iter
}
connect_pg_diodes
check_antennas -report_file $::env(STEP_DIR)/antenna_post.rpt

write_views
