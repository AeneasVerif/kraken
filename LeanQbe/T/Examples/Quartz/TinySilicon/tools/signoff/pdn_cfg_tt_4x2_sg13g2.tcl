# Official Tiny Tapeout IHP SG13G2 4x2 PDN Config (ZERO TopMetal2, Boundary-Extended TopMetal1,
# 6x Metal5 macro stripes @ 18.9 um pitch over u_sram -> >=36 TopVia1 arrays/rail, ZERO long cantilevers)

source $::env(SCRIPTS_DIR)/openroad/common/io.tcl
source $::env(SCRIPTS_DIR)/openroad/common/set_global_connections.tcl
set_global_connections

set secondary []
foreach vdd $::env(VDD_NETS) gnd $::env(GND_NETS) {
    if { $vdd != $::env(VDD_NET)} {
        lappend secondary $vdd
        set db_net [[ord::get_db_block] findNet $vdd]
        if {$db_net == "NULL"} {
            set net [odb::dbNet_create [ord::get_db_block] $vdd]
            $net setSpecial
            $net setSigType "POWER"
        }
    }
    if { $gnd != $::env(GND_NET)} {
        lappend secondary $gnd
        set db_net [[ord::get_db_block] findNet $gnd]
        if {$db_net == "NULL"} {
            set net [odb::dbNet_create [ord::get_db_block] $gnd]
            $net setSpecial
            $net setSigType "GROUND"
        }
    }
}

set_voltage_domain -name CORE -power $::env(VDD_NET) -ground $::env(GND_NET) \
    -secondary_power $secondary

set arg_list [list]
if { $::env(PDN_ENABLE_PINS) } {
    lappend arg_list -pins "$::env(PDN_VERTICAL_LAYER)"
}

define_pdn_grid \
    -name stdcell_grid \
    -starts_with POWER \
    -voltage_domain CORE \
    {*}$arg_list

# Vertical TopMetal1 stripes extended all the way to die boundary (y = 0 .. 313.74 um)
add_pdn_stripe \
    -grid stdcell_grid \
    -layer $::env(PDN_VERTICAL_LAYER) \
    -width $::env(PDN_VWIDTH) \
    -pitch $::env(PDN_VPITCH) \
    -offset $::env(PDN_VOFFSET) \
    -spacing $::env(PDN_VSPACING) \
    -starts_with POWER \
    -extend_to_boundary

if { $::env(PDN_ENABLE_RAILS) == 1 } {
    add_pdn_stripe \
        -grid stdcell_grid \
        -layer $::env(PDN_RAIL_LAYER) \
        -width $::env(PDN_RAIL_WIDTH) \
        -followpins

    add_pdn_connect \
        -grid stdcell_grid \
        -layers "$::env(PDN_RAIL_LAYER) $::env(PDN_VERTICAL_LAYER)"
}

# Macro grid: 6 pairs of Metal5 straps over u_sram (pitch 18.9 um, width 2.0 um, spacing 4.0 um)
if { [info exists ::env(PDN_MACRO_HALO_4EDGE)] && [string length $::env(PDN_MACRO_HALO_4EDGE)] > 0 } {
    set macro_halo $::env(PDN_MACRO_HALO_4EDGE)
} else {
    set macro_halo "$::env(PDN_HORIZONTAL_HALO) $::env(PDN_VERTICAL_HALO)"
}

define_pdn_grid \
    -macro \
    -default \
    -name macro \
    -starts_with POWER \
    -halo $macro_halo

add_pdn_stripe \
    -grid macro \
    -layer Metal5 \
    -width 2.0 \
    -pitch 18.9 \
    -offset 10.0 \
    -spacing 4.0 \
    -starts_with POWER

add_pdn_connect \
    -grid macro \
    -layers "Metal4 Metal5"

add_pdn_connect \
    -grid macro \
    -layers "Metal5 $::env(PDN_VERTICAL_LAYER)"
