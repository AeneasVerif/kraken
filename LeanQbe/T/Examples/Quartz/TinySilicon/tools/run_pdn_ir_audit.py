#!/usr/bin/env python3
"""
Realistic Tiny Tapeout 4x2 PDN Geometry, Decap Inventory, & Boundary-Fed IR/EM Audit.
Closes Review #3b P0-4:
  1. Verifies exact TopMetal1 stripe geometry (width, y-span 0..313.74 um) and Metal5 SRAM stripes.
  2. Computes exact worst-case Metal1 standard-cell rail cantilever distance (um) to nearest
     VPWR / VGND TopMetal1 via stack across every CoreSite row.
  3. Builds realistic boundary-only `-vsrc` files (sources ONLY at y=0 and y=313.74 TopMetal1
     stripe endpoints where Tiny Tapeout's TopMetal2 bus feeds our tile!).
  4. Runs OpenROAD `analyze_power_grid -vsrc ... -enable_em` at:
     - Nominal Typ (1.20V, 25C) with realistic switching + active SRAM (`A_MEN` activity 1.0)
     - Peak Stress Slow (1.08V, 125C) with 50% global activity + 100% SRAM activity + EM check
  5. Extracts exact Decap (`sg13g2_decap_8`, `sg13g2_decap_4`) and Fill inventory from final PNL
     and estimates worst-case 20 mA / 1 ns SRAM precharge transient droop (`dV = I*dt / C_decap`).
"""
import json, os, re, subprocess, sys
from pathlib import Path

APP = os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage")
PDK_ROOT = os.path.expanduser("~/.local/eda/pdks/ihp-sg13g2/libs.ref")


def parse_def_pdn(def_path: Path):
    txt = def_path.read_text()
    m_unit = re.search(r"UNITS DISTANCE MICRONS (\d+)", txt)
    dbu = int(m_unit.group(1)) if m_unit else 1000
    m_sn = re.search(r"SPECIALNETS \d+ ;(.*?)END SPECIALNETS", txt, re.S)
    if not m_sn:
        raise RuntimeError("No SPECIALNETS in DEF")
    sn_txt = m_sn.group(1)

    stripes = {"VPWR": {"TopMetal1": [], "Metal5": [], "Metal1": []},
               "VGND": {"TopMetal1": [], "Metal5": [], "Metal1": []}}
    cur_net = None
    cur_layer = None
    for line in sn_txt.splitlines():
        s = line.strip()
        if s.startswith("- VPWR"):
            cur_net = "VPWR"
        elif s.startswith("- VGND"):
            cur_net = "VGND"
        elif s.startswith("- "):
            cur_net = None
        if cur_net is None:
            continue
        m_seg = re.search(
            r"(?:ROUTED|NEW)\s+(TopMetal1|Metal5|Metal1)\s+(\d+).*?\(\s*([-\d]+)\s+([-\d]+)\s*\)\s*\(\s*([-\d*]+)\s+([-\d*]+)\s*\)",
            s,
        )
        if m_seg:
            layer, w, x0, y0, x1, y1 = m_seg.groups()
            x0f = int(x0) / dbu
            y0f = int(y0) / dbu
            x1f = x0f if x1 == "*" else int(x1) / dbu
            y1f = y0f if y1 == "*" else int(y1) / dbu
            wf = int(w) / dbu
            stripes[cur_net][layer].append({
                "x0": min(x0f, x1f), "x1": max(x0f, x1f),
                "y0": min(y0f, y1f), "y1": max(y0f, y1f),
                "w": wf,
            })

    # Compute exact Metal1 rail max cantilever (distance from any x in core to nearest TM1 stripe)
    cantilevers = {}
    for net in ("VPWR", "VGND"):
        tm1_xs = sorted({round((seg["x0"] + seg["x1"]) / 2.0, 3)
                         for seg in stripes[net]["TopMetal1"] if abs(seg["x0"] - seg["x1"]) < 0.1})
        # Check every 0.48 um CoreSite column across full width [2.88, 851.52]
        # and left-of-SRAM [2.88, 432.48]
        max_full = 0.0
        for i in range(int((851.52 - 2.88) / 0.48) + 1):
            x = 2.88 + i * 0.48
            d = min(abs(x - sx) for sx in tm1_xs) if tm1_xs else 999.0
            if d > max_full:
                max_full = d
        # Also edge overhang (leftmost stripe - 2.88, 851.52 - rightmost stripe) and half-max-gap
        gaps = [tm1_xs[i + 1] - tm1_xs[i] for i in range(len(tm1_xs) - 1)]
        cantilevers[net] = {
            "tm1_stripe_count": len(tm1_xs),
            "tm1_xs": tm1_xs,
            "tm1_min_width_um": min((s["w"] for s in stripes[net]["TopMetal1"]), default=0.0),
            "tm1_all_full_height": all(s["y0"] <= 0.1 and s["y1"] >= 313.6 for s in stripes[net]["TopMetal1"]),
            "m5_macro_stripes": len([s for s in stripes[net]["Metal5"] if (s["x1"] - s["x0"]) > 50.0]),
            "left_edge_cantilever_um": round(tm1_xs[0] - 2.88, 3) if tm1_xs else None,
            "right_edge_cantilever_um": round(851.52 - tm1_xs[-1], 3) if tm1_xs else None,
            "max_half_pitch_um": round(max(gaps) / 2.0, 3) if gaps else None,
            "worst_rail_distance_um": round(max_full, 3),
        }
    return stripes, cantilevers


def parse_decap_inventory(pnl_path: Path):
    txt = pnl_path.read_text()
    counts = {}
    for cell in ("sg13g2_decap_8", "sg13g2_decap_4", "sg13g2_fill_2", "sg13g2_fill_1",
                 "sg13g2_lgcp_1", "sg13g2_dfrbpq_1", "sg13g2_antennanp"):
        counts[cell] = len(re.findall(rf"\b{cell}\b\s+\S+\s*\(", txt))
    # Area from LEF: decap_8 = 3.36*3.78 = 12.7008 um2, decap_4 = 1.92*3.78 = 7.2576 um2
    decap_area = round(counts["sg13g2_decap_8"] * 12.7008 + counts["sg13g2_decap_4"] * 7.2576, 2)
    # Conservative SG13G2 MOSCAP gate-oxide capacitance (~50 fF for decap_8, ~25 fF for decap_4)
    est_decap_pf = round((counts["sg13g2_decap_8"] * 50.0 + counts["sg13g2_decap_4"] * 25.0) / 1000.0, 2)
    # Worst-case 20 mA SRAM sense-amp spike over 1.0 ns (0.020 A * 1e-9 s = 20 pC)
    # Note: local PDN resistance supplies most DC charge; even with 100% charge from on-die decap:
    # dV = Q / C_decap
    droop_mv_iso = round(20.0 / est_decap_pf * 1000.0, 1) if est_decap_pf > 0 else None
    return {
        "counts": counts,
        "decap_area_um2": decap_area,
        "est_on_die_decap_pf": est_decap_pf,
        "isolated_20mA_1ns_droop_mv_upper_bound": droop_mv_iso,
    }


def write_boundary_vsrc(path: Path, xs, voltage: float):
    """Write OpenROAD PDNSim -vsrc CSV with sources ONLY on TopMetal1 boundary endpoints (y=0, y=313.74)."""
    lines = []
    for x in xs:
        lines.append(f"{x:.3f},0.500,2.200,{voltage:.3f}")
        lines.append(f"{x:.3f},313.240,2.200,{voltage:.3f}")
    path.write_text("\n".join(lines) + "\n")


def run_openroad_ir(run_dir: Path, sdc_path: Path, cantilevers: dict, out_dir: Path):
    out_dir.mkdir(parents=True, exist_ok=True)
    # Prefer the post-fill odb (step 44/45 or final)
    odb_cands = sorted(run_dir.glob("*-odb-cellfrequencytables/tt_um_tv0bio_harvard.odb"))
    if not odb_cands:
        odb_cands = sorted(run_dir.glob("*-openroad-fillinsertion/tt_um_tv0bio_harvard.odb"))
    if not odb_cands:
        raise RuntimeError(f"No post-fill ODB found in {run_dir}")
    odb = odb_cands[-1]
    spef = run_dir / "final/spef/nom/tt_um_tv0bio_harvard.nom.spef"

    vsrc_vgnd = out_dir / "vsrc_vgnd_boundary.csv"
    write_boundary_vsrc(vsrc_vgnd, cantilevers["VGND"]["tm1_xs"], 0.0)

    regimes = [
        ("typ_boundary_active", 1.20,
         f"{PDK_ROOT}/sg13g2_stdcell/lib/sg13g2_stdcell_typ_1p20V_25C.lib",
         f"{PDK_ROOT}/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib",
         0.25, 1.0),
        ("slow_1p08V_peak_burst_em", 1.08,
         f"{PDK_ROOT}/sg13g2_stdcell/lib/sg13g2_stdcell_slow_1p08V_125C.lib",
         f"{PDK_ROOT}/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib",
         0.50, 1.0),
    ]
    results = {}
    for tag, vdd, sc_lib, sram_lib, glob_act, sram_act in regimes:
        vsrc_vpwr = out_dir / f"vsrc_vpwr_{tag}.csv"
        write_boundary_vsrc(vsrc_vpwr, cantilevers["VPWR"]["tm1_xs"], vdd)
        tcl = out_dir / f"ir_{tag}.tcl"
        tcl.write_text(f"""read_liberty {sc_lib}
read_liberty {sram_lib}
read_db {odb}
read_spef {spef}
read_sdc {sdc_path}
set_propagated_clock [all_clocks]
set_power_activity -global -activity {glob_act} -duty 0.5
set_power_activity -input -activity {glob_act} -duty 0.5
set_power_activity -pins [get_pins {{u_sram/A_MEN u_sram/A_REN u_sram/A_WEN}}] -activity {sram_act} -duty 0.5
report_power
report_power -instances [get_cells u_sram]
set_pdnsim_net_voltage -net VPWR -voltage {vdd}
set_pdnsim_net_voltage -net VGND -voltage 0.0
check_power_grid -net VPWR
check_power_grid -net VGND
puts "=== ANALYZE VPWR ({tag}) ==="
analyze_power_grid -net VPWR -vsrc {vsrc_vpwr} -enable_em -voltage_file {out_dir}/v_{tag}_vpwr.csv -em_outfile {out_dir}/em_{tag}_vpwr.csv
puts "=== ANALYZE VGND ({tag}) ==="
analyze_power_grid -net VGND -vsrc {vsrc_vgnd} -enable_em -voltage_file {out_dir}/v_{tag}_vgnd.csv -em_outfile {out_dir}/em_{tag}_vgnd.csv
exit
""")
        cmd = [
            "systemd-run", "--user", "--scope", "--quiet",
            "-p", "MemoryMax=12G", "-p", "MemorySwapMax=0", "-p", "CPUQuota=800%",
            APP, "--", "openroad", "-exit", "-no_splash", str(tcl),
        ]
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
        (out_dir / f"ir_{tag}.log").write_text(p.stdout)
        # Parse VPWR / VGND IR reports
        parsed = {"rc": p.returncode}
        for net in ("VPWR", "VGND"):
            m = re.search(
                rf"Net\s*:\s*{net}.*?Total power\s*:\s*([-\d.eE+]+)\s*W.*?Supply voltage\s*:\s*([-\d.eE+]+)\s*V.*?Worstcase voltage:\s*([-\d.eE+]+)\s*V.*?Average IR drop\s*:\s*([-\d.eE+]+)\s*V.*?Worstcase IR drop:\s*([-\d.eE+]+)\s*V.*?Percentage drop\s*:\s*([-\d.eE+]+)\s*%",
                p.stdout, re.S,
            )
            m_em = re.search(rf"ANALYZE {net}.*?Maximum current\s*:\s*([-\d.eE+]+)\s*A.*?Average current\s*:\s*([-\d.eE+]+)\s*A", p.stdout, re.S)
            if m:
                parsed[net] = {
                    "total_power_mW": round(float(m.group(1)) * 1e3, 3),
                    "supply_V": float(m.group(2)),
                    "worst_V": float(m.group(3)),
                    "avg_ir_mV": round(float(m.group(4)) * 1e3, 3),
                    "worst_ir_mV": round(float(m.group(5)) * 1e3, 3),
                    "pct_drop": float(m.group(6)),
                }
                if m_em:
                    parsed[net]["max_em_current_mA"] = round(float(m_em.group(1)) * 1e3, 4)
                    parsed[net]["avg_em_current_mA"] = round(float(m_em.group(2)) * 1e3, 4)
        results[tag] = parsed
    return results


def main():
    if len(sys.argv) < 3:
        print("Usage: run_pdn_ir_audit.py <run_dir> <sdc_path> [out_dir]", file=sys.stderr)
        sys.exit(2)
    run_dir = Path(sys.argv[1])
    sdc_path = Path(sys.argv[2])
    out_dir = Path(sys.argv[3]) if len(sys.argv) > 3 else (run_dir / "pdn_ir_audit")

    def_path = run_dir / "final/def/tt_um_tv0bio_harvard.def"
    pnl_path = run_dir / "final/pnl/tt_um_tv0bio_harvard.pnl.v"
    _, cantilevers = parse_def_pdn(def_path)
    decap = parse_decap_inventory(pnl_path)
    ir_res = run_openroad_ir(run_dir, sdc_path, cantilevers, out_dir)
    report = {
        "run_dir": str(run_dir),
        "pdn_geometry": cantilevers,
        "decap_inventory": decap,
        "boundary_fed_ir_em": ir_res,
    }
    (out_dir / "pdn_ir_audit.json").write_text(json.dumps(report, indent=2))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
