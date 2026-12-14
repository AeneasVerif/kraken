#!/usr/bin/env python3
"""
Wave-5 Tiny Tapeout 4x2 `ihp-sg13g2` PDN Geometry, Real Decap Inventory, & 4-Regime
Boundary-Fed IR/EM Audit (`run_pdn_ir_audit_w5.py`):
  1. Verifies exact TopMetal1 stripe geometry (width, y-span 0..313.74 um) and Metal5 SRAM stripes.
  2. Computes exact worst-case Metal1 standard-cell rail cantilever distance (um) to nearest
     VPWR/VGND TopMetal1 via stack.
  3. Runs OpenROAD `analyze_power_grid -vsrc ... -enable_em` across ALL 4 voltage regimes (8 checks):
     - typ_1p20V_active         (1.20V, Typ 25C,  global_act=0.25, sram_act=1.0)
     - slow_1p08V_peak_burst_em (1.08V, Slow 125C, global_act=0.50, sram_act=1.0)
     - brownout_1p02V_slow      (1.02V, Slow 125C, global_act=0.50, sram_act=1.0)
     - deep_droop_1p00V_slow    (1.00V, Slow 125C, global_act=0.50, sram_act=1.0)
  4. Extracts exact Decap/Fill/FF/ICG/Diode inventory using real SG13G2 MOSCAP capacitances
     (38.5 / 19.2 fF Nom; 33.77 / 17.07 fF PSP103 Slow; 35.48 / 17.92 fF PSP103 Typ).
"""
import argparse
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

DEFAULT_EDA_SHELL = os.environ.get(
    "LIBRELANE_APPIMAGE",
    os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"),
)
DEFAULT_PDK_ROOT = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))


def has_systemd_scope() -> bool:
    if not shutil.which("systemd-run"):
        return False
    p = subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "true"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    return p.returncode == 0


USE_SYSTEMD = has_systemd_scope()


def parse_def_pdn(def_path: Path):
    txt = def_path.read_text()
    m_unit = re.search(r"UNITS DISTANCE MICRONS (\d+)", txt)
    dbu = int(m_unit.group(1)) if m_unit else 1000
    m_sn = re.search(r"SPECIALNETS \d+ ;(.*?)END SPECIALNETS", txt, re.S)
    if not m_sn:
        raise RuntimeError("No SPECIALNETS in DEF")
    sn_txt = m_sn.group(1)

    stripes = {
        "VPWR": {"TopMetal1": [], "Metal5": [], "Metal1": []},
        "VGND": {"TopMetal1": [], "Metal5": [], "Metal1": []},
    }
    cur_net = None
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

    cantilevers = {}
    for net in ("VPWR", "VGND"):
        tm1_xs = sorted({
            round((seg["x0"] + seg["x1"]) / 2.0, 3)
            for seg in stripes[net]["TopMetal1"] if abs(seg["x0"] - seg["x1"]) < 0.1
        })
        max_full = 0.0
        for i in range(int((851.52 - 2.88) / 0.48) + 1):
            x = 2.88 + i * 0.48
            d = min(abs(x - sx) for sx in tm1_xs) if tm1_xs else 999.0
            if d > max_full:
                max_full = d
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
    for cell in (
        "sg13g2_decap_8", "sg13g2_decap_4", "sg13g2_fill_2", "sg13g2_fill_1",
        "sg13g2_lgcp_1", "sg13g2_dfrbpq_1", "sg13g2_dfrbpq_2", "sg13g2_dfrbp_1", "sg13g2_dfrbp_2",
        "sg13g2_buf_16", "sg13g2_antennanp",
    ):
        counts[cell] = len(re.findall(rf"\b{cell}\b\s+\S+\s*\(", txt))
    counts["total_ffs"] = (
        counts["sg13g2_dfrbpq_1"] + counts["sg13g2_dfrbpq_2"]
        + counts["sg13g2_dfrbp_1"] + counts["sg13g2_dfrbp_2"]
    )
    d8, d4 = counts["sg13g2_decap_8"], counts["sg13g2_decap_4"]
    decap_area = round(d8 * 12.7008 + d4 * 7.2576, 2)
    nom_decap_pf = round((d8 * 38.5 + d4 * 19.2) / 1000.0, 2)
    psp_slow_pf = round((d8 * 33.77 + d4 * 17.07) / 1000.0, 2)
    psp_typ_pf = round((d8 * 35.48 + d4 * 17.92) / 1000.0, 2)
    droop_mv_iso = round(20.0 / psp_slow_pf * 1000.0, 1) if psp_slow_pf > 0 else None
    return {
        "counts": counts,
        "decap_area_um2": decap_area,
        "est_on_die_decap_pf": nom_decap_pf,
        "real_sg13g2_decap_pf_38p5_19p2": nom_decap_pf,
        "psp103_slow_decap_pf_33p77_17p07": psp_slow_pf,
        "psp103_typ_decap_pf_35p48_17p92": psp_typ_pf,
        "isolated_20mA_1ns_droop_mv_upper_bound": droop_mv_iso,
    }


def write_boundary_vsrc(path: Path, xs, voltage: float):
    lines = []
    for x in xs:
        lines.append(f"{x:.3f},0.500,2.200,{voltage:.3f}")
        lines.append(f"{x:.3f},313.240,2.200,{voltage:.3f}")
    path.write_text("\n".join(lines) + "\n")


def run_openroad_ir(
    run_dir: Path,
    sdc_path: Path,
    cantilevers: dict,
    out_dir: Path,
    pdk_libs_ref: Path,
    eda_shell: str,
    top_module: str = "tt_um_tv0bio_harvard",
):
    out_dir.mkdir(parents=True, exist_ok=True)
    odb_cands = sorted(run_dir.glob(f"*-odb-cellfrequencytables/{top_module}.odb"))
    if not odb_cands:
        odb_cands = sorted(run_dir.glob(f"*-openroad-*fillinsertion/{top_module}.odb"))
    if not odb_cands:
        odb_cands = sorted(run_dir.glob(f"final/odb/{top_module}.odb"))
    if not odb_cands:
        raise RuntimeError(f"No post-fill ODB found in {run_dir}")
    odb = odb_cands[-1]
    spef = run_dir / f"final/spef/nom/{top_module}.nom.spef"
    if not spef.exists():
        spef_cands = sorted(run_dir.glob("final/spef/**/*.spef"))
        if not spef_cands:
            raise RuntimeError(f"No SPEF found under {run_dir / 'final/spef'}")
        spef = spef_cands[0]

    vsrc_vgnd = out_dir / "vsrc_vgnd_boundary.csv"
    write_boundary_vsrc(vsrc_vgnd, cantilevers["VGND"]["tm1_xs"], 0.0)

    regimes = [
        ("typ_1p20V_active", 1.20,
         str(pdk_libs_ref / "sg13g2_stdcell/lib/sg13g2_stdcell_typ_1p20V_25C.lib"),
         str(pdk_libs_ref / "sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib"),
         0.25, 1.0),
        ("slow_1p08V_peak_burst_em", 1.08,
         str(pdk_libs_ref / "sg13g2_stdcell/lib/sg13g2_stdcell_slow_1p08V_125C.lib"),
         str(pdk_libs_ref / "sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib"),
         0.50, 1.0),
        ("brownout_1p02V_slow", 1.02,
         str(pdk_libs_ref / "sg13g2_stdcell/lib/sg13g2_stdcell_slow_1p08V_125C.lib"),
         str(pdk_libs_ref / "sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib"),
         0.50, 1.0),
        ("deep_droop_1p00V_slow", 1.00,
         str(pdk_libs_ref / "sg13g2_stdcell/lib/sg13g2_stdcell_slow_1p08V_125C.lib"),
         str(pdk_libs_ref / "sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib"),
         0.50, 1.0),
    ]
    results = {}
    eda_prefix = [eda_shell, "--"] if eda_shell else []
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
        base_cmd = [*eda_prefix, "openroad", "-exit", "-no_splash", str(tcl)]
        cmd = (
            ["systemd-run", "--user", "--scope", "--quiet",
             "-p", "MemoryMax=12G", "-p", "MemorySwapMax=0", "-p", "CPUQuota=800%", "--", *base_cmd]
            if USE_SYSTEMD else base_cmd
        )
        p = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
        (out_dir / f"ir_{tag}.log").write_text(p.stdout)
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
    ap = argparse.ArgumentParser(description="4-regime boundary-fed PDN IR/EM and decap audit for ihp-sg13g2.")
    ap.add_argument("run_dir", help="LibreLane run directory containing final/{def,pnl,spef}")
    ap.add_argument("sdc_path", help="Signoff SDC path")
    ap.add_argument("out_dir", nargs="?", default=None, help="Optional output directory (default: <run_dir>/pdn_ir_audit)")
    ap.add_argument("--pdk-root", default=DEFAULT_PDK_ROOT, help="PDK root containing ihp-sg13g2")
    ap.add_argument("--eda-shell", default=DEFAULT_EDA_SHELL, help="LibreLane devshell AppImage or wrapper (empty = PATH)")
    ap.add_argument("--top", default="tt_um_tv0bio_harvard", help="Top module name")
    args = ap.parse_args()

    run_dir = Path(args.run_dir).resolve()
    sdc_path = Path(args.sdc_path).resolve()
    out_dir = Path(args.out_dir).resolve() if args.out_dir else (run_dir / "pdn_ir_audit")
    pdk_libs_ref = Path(args.pdk_root).expanduser().resolve() / "ihp-sg13g2/libs.ref"

    def_path = run_dir / f"final/def/{args.top}.def"
    pnl_path = run_dir / f"final/pnl/{args.top}.pnl.v"
    _, cantilevers = parse_def_pdn(def_path)
    decap = parse_decap_inventory(pnl_path)
    ir_res = run_openroad_ir(run_dir, sdc_path, cantilevers, out_dir, pdk_libs_ref, args.eda_shell, top_module=args.top)
    report = {
        "run_dir": str(run_dir),
        "pdn_geometry": cantilevers,
        "decap_inventory": decap,
        "boundary_fed_ir_em": ir_res,
    }
    (out_dir / "pdn_ir_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
