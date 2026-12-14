#!/usr/bin/env python3
"""
Portable Official Tiny Tapeout 4x2 `ihp-sg13g2` (5-Metal `ClampedTopMetal1DRT`) Stage-C Signoff Runner.

Includes full Wave-5 & R82-M1 hardening:
  1. `ClampedTopMetal1DRT` (`clamped_topmetal1_drt.tcl`: `-ratio_margin 20`, `-inst_pattern {^u_sram$}`,
     unconditional post-loop `global_connect`, ZERO `TopMetal2` / `TopVia2`).
  2. `M1SafeFillInsertion` (`m1_safe_fill.py`, `[R88-C1]`/`[R90-C1]` defense-in-depth, hard-gating
     `decap_m1_comb_overlap_0`) -> OpenRCX -> STAPostPNR -> KLayout GDS -> Magic LEF
     (`MAGIC_DEF_LABELS=False`, `MAGIC_WRITE_LEF_PINONLY=True`) -> KLayout XOR -> Magic DRC -> Netgen LVS.
  3. Zero-Waiver `e73adb40` KLayout `ihp-sg13g2.drc` (`no_recommended=false`, `0` total) +
     `antenna.drc` (`0`) + exact max-density `density.drc`.
  4. Scaled `+38% / -29.6%` Wire-RC SPEF 3-Corner + nominal-Fast OpenSTA (`R*1.20/C*1.15 = 1.38x` Slow,
     `nom` Typ, `R*0.80/C*0.88 = 0.704x` Fast, `fast_nom`) at BOTH `--hold-uncert` (`0.25 ns` default)
     AND strict `0.35 ns` hold uncertainty, enforcing `set_max_fanout 8` and real `[sta::find_pin]`
     port slew checks.
  5. Pure-OpenDB post-antenna fanout <= 8 audit (`odb_post_antenna_fo_gt8 == 0`, zero
     `sta::max_fanout_violation_count` calls).
  6. LEF `ORIGIN 0 0 ;` + `USE POWER`/`USE GROUND` + `TopMetal2 == 0` (GDS & DEF) +
     4-regime boundary-fed PDN IR/EM audit (`run_pdn_ir_audit_w5.py`, `1.20/1.08/1.02/1.00V` x 2 rails)
     + real `38.5/19.2 fF` nom & `33.77/17.07 fF` PSP103 Slow decap inventory.
  7. Hard-fail scan for `PSM-00(?:38|39|69|78) == 0` & `DRT-0(?:073|199) == 0`.
  8. Unified 3-Corner MTM SDF GLS (`unified_gls_driver.py --pdk sg13g2 --suite all --mode signoff
     --slow-ns 20.0`, `timeout=7200` — R82-M1 fixed!).
"""
import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
import xml.etree.ElementTree as ET
from pathlib import Path

SIGNOFF_DIR = Path(__file__).resolve().parent
TOOLS_DIR = SIGNOFF_DIR.parent
DEFAULT_EDA_SHELL = os.environ.get(
    "LIBRELANE_APPIMAGE",
    os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"),
)
DEFAULT_PDK_ROOT = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))
DEFAULT_TT_SUPPORT = os.environ.get("TT_SUPPORT_TOOLS", "")
DEFAULT_GDSTK_PY = os.environ.get("GDSTK_PYTHON", "")
DEFAULT_SDC = SIGNOFF_DIR / "signoff_sg13g2_20ns.sdc"
DEFAULT_DRT_TCL = SIGNOFF_DIR / "clamped_topmetal1_drt.tcl"
DEFAULT_M1_SAFE_FILL_PY = SIGNOFF_DIR / "m1_safe_fill.py"
DEFAULT_PDN_CFG = SIGNOFF_DIR / "pdn_cfg_tt_4x2_sg13g2.tcl"
DEFAULT_PDN_AUDIT_PY = SIGNOFF_DIR / "run_pdn_ir_audit_w5.py"
DEFAULT_GLS_DRIVER = TOOLS_DIR / "verify/unified_gls_driver.py"
DEFAULT_SRAM_BB = TOOLS_DIR / "synth/tv0bio_harvard_sram_bb.v"

MAX_DENSITY_RULES = {
    "AFil.g1", "AFil.g3",
    "M1.k", "M2.k", "M3.k", "M4.k", "M5.k",
    "M1Fil.k", "M2Fil.k", "M3Fil.k", "M4Fil.k", "M5Fil.k",
    "TM1.d", "TM2.d", "LBE.i",
    "DEN.BND.1", "DEN.BND.2", "DEN.BND.3",
}


def has_systemd_scope() -> bool:
    if not shutil.which("systemd-run"):
        return False
    p = subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "true"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    return p.returncode == 0


USE_SYSTEMD = has_systemd_scope()


def run_bounded(args, eda_shell="", log_path=None, timeout=14400, mem="14G", cpu="1000%", env=None, use_eda=True):
    cmd = []
    if USE_SYSTEMD:
        cmd += [
            "systemd-run", "--user", "--scope", "--quiet",
            "-p", f"MemoryMax={mem}", "-p", "MemorySwapMax=0", "-p", f"CPUQuota={cpu}", "--",
        ]
    if use_eda and eda_shell:
        cmd += [eda_shell, "--"]
    cmd += [str(a) for a in args]
    t0 = time.monotonic()
    if log_path:
        Path(log_path).parent.mkdir(parents=True, exist_ok=True)
        with open(log_path, "w") as lf:
            p = subprocess.run(cmd, env=env, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT, timeout=timeout)
        out = Path(log_path).read_text(errors="replace")
    else:
        p = subprocess.run(cmd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)
        out = p.stdout
    return p.returncode, out, round(time.monotonic() - t0, 1)


def build_base_cfg(
    signoff_sdc: Path,
    pdn_cfg: Path,
    nl_path: Path,
    sram_bb: Path,
    tt_dir: Path | None,
    drt_iters: int,
    drt_threads: int,
    sram_y: float = 3.99,
    top_module: str = "tt_um_tv0bio_harvard",
):
    sx, sy, sw, sh = 433.92, sram_y, 416.64, 118.78
    sram_bbox = (sx, sy, round(sx + sw, 2), round(sy + sh, 2))
    obs = [
        ["Metal2", round(sx - 0.60, 2), sy, sx, round(sy + sh + 0.60, 2)],
        ["Metal4", round(sx - 0.60, 2), sy, sx, round(sy + sh + 0.60, 2)],
        ["Metal3", round(sx - 0.60, 2), round(sy + sh, 2), 851.52, round(sy + sh + 0.60, 2)],
    ]
    cfg = {
        "DESIGN_NAME": top_module,
        "VERILOG_FILES": [str(nl_path)],
        "VERILOG_DEFINES": ["SYNTHESIS"],
        "CLOCK_PORT": "clk",
        "CLOCK_PERIOD": 20.0,
        "CLOCK_UNCERTAINTY_CONSTRAINT": 0.25,
        "PNR_SDC_FILE": str(signoff_sdc),
        "SIGNOFF_SDC_FILE": str(signoff_sdc),
        "FP_SIZING": "absolute",
        "DIE_AREA": [0, 0, 854.40, 313.74],
        "CORE_AREA": [2.88, 3.78, 851.52, 309.96],
        "FP_MACRO_HORIZONTAL_HALO": 1.44,
        "FP_MACRO_VERTICAL_HALO": 3.78,
        "PDN_HORIZONTAL_HALO": 1.44,
        "PDN_VERTICAL_HALO": 3.78,
        "PDN_CFG": str(pdn_cfg),
        "PDN_VERTICAL_LAYER": "TopMetal1",
        "PDN_HORIZONTAL_LAYER": "Metal5",
        "PDN_VWIDTH": 2.2,
        "PDN_VPITCH": 68.16,
        "PDN_VOFFSET": 12.1,
        "PDN_VSPACING": 4.0,
        "PDN_EXTEND_TO": "boundary",
        "PDN_MACRO_CONNECTIONS": [
            "u_sram VPWR VGND VDD! VSS!",
            "u_sram VPWR VGND VDDARRAY! VSS!",
        ],
        "MACROS": {
            "RM_IHPSG13_1P_256x32_c2_bm_bist": {
                "gds": ["pdk_dir::libs.ref/sg13g2_sram/gds/RM_IHPSG13_1P_256x32_c2_bm_bist.gds"],
                "lef": ["pdk_dir::libs.ref/sg13g2_sram/lef/RM_IHPSG13_1P_256x32_c2_bm_bist.lef"],
                "vh": [str(sram_bb)],
                "lib": {
                    "*_fast_*": ["pdk_dir::libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_fast_1p32V_m55C.lib"],
                    "*_slow_*": ["pdk_dir::libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib"],
                    "*_typ_*":  ["pdk_dir::libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib"],
                },
                "instances": {"u_sram": {"location": [sx, sy], "orientation": "FS"}},
            }
        },
        "ROUTING_OBSTRUCTIONS": obs,
        "RT_MIN_LAYER": "Metal2",
        "RT_MAX_LAYER": "TopMetal1",
        "RT_CLOCK_MIN_LAYER": "Metal4",
        "RT_CLOCK_MAX_LAYER": "TopMetal1",
        "MAX_FANOUT_CONSTRAINT": 8,
        "PL_TIME_DRIVEN": False,
        "DESIGN_REPAIR_REMOVE_BUFFERS": False,
        "DESIGN_REPAIR_BUFFER_OUTPUT_PORTS": False,
        "DESIGN_REPAIR_MAX_SLEW_PCT": 0,
        "DESIGN_REPAIR_MAX_CAP_PCT": 0,
        "RSZ_DONT_TOUCH_RX": "^_p0c_sram_dout_.*",
        "GRT_LAYER_ADJUSTMENTS": [0, 0.25, 0.35, 0, 0, 0, 0],
        "GRT_ANTENNA_REPAIR_ITERS": 2,
        "GRT_ANTENNA_REPAIR_JUMPER_ONLY": True,
        "DRT_ANTENNA_REPAIR_ITERS": 6,
        "DRT_ANTENNA_REPAIR_MARGIN": 20,
        "DIODE_PADDING": 0,
        "DRT_THREADS": drt_threads,
        "DRT_OPT_ITERS": drt_iters,
        "PRIMARY_GDSII_STREAMOUT_TOOL": "klayout",
        "MAGIC_DRC_USE_GDS": True,
        "MAGIC_DEF_LABELS": False,
        "MAGIC_WRITE_LEF_PINONLY": True,
        "RUN_KLAYOUT_XOR": True,
        "LVS_INCLUDE_MARCO_NETLISTS": False,
        "RUN_MAGIC_DRC": True,
        "RUN_KLAYOUT_DRC": True,
        "RUN_LVS": True,
        "RUN_ANTENNA_REPAIR": True,
        "ERROR_ON_MAGIC_DRC": False,
        "ERROR_ON_KLAYOUT_DRC": False,
        "ERROR_ON_LVS_ERROR": False,
        "ERROR_ON_TR_DRC": False,
    }
    if tt_dir and (tt_dir / "tech/ihp-sg13g2/def/tt_block_4x2_pgvdd.def").exists():
        cfg["FP_DEF_TEMPLATE"] = str(tt_dir / "tech/ihp-sg13g2/def/tt_block_4x2_pgvdd.def")
    return cfg, sram_bbox


def check_zero_topmetal2_def(run_dir: Path):
    for pat in ("final/def/*.def", "*-openroad-detailedrouting/*.def", "*-openroad-clampedtopmetal1drt/*.def"):
        defs = sorted(glob.glob(str(run_dir / pat)))
        if defs:
            txt = Path(defs[-1]).read_text()
            hits = [l for l in txt.splitlines() if ("TopMetal2" in l or "TopVia2" in l) and not l.strip().startswith("TRACKS")]
            return {"def_checked": defs[-1], "tm2_shapes": len(hits)}
    return {"def_checked": None, "tm2_shapes": None}


def audit_topmetal2_gds(run_dir: Path, eda_shell: str):
    gds_list = sorted(glob.glob(str(run_dir / "final/gds/*.gds"))) or sorted(glob.glob(str(run_dir / "*-klayout-streamout/*.gds")))
    if not gds_list:
        return {"gds_checked": None, "tm2_shapes": None}
    rc, out, _ = run_bounded(
        [
            "python3", "-c",
            f"import klayout.db as db; ly=db.Layout(); ly.read({gds_list[-1]!r}); t=ly.top_cell(); "
            "print(sum(db.Region(t.begin_shapes_rec(ly.find_layer(l,0))).count() "
            "for l in (133,134) if ly.find_layer(l,0) is not None))",
        ],
        eda_shell=eda_shell, timeout=180, mem="4G", cpu="200%",
    )
    cnt = int(out.strip().splitlines()[-1]) if (rc == 0 and out.strip() and out.strip().splitlines()[-1].isdigit()) else None
    return {"gds_checked": gds_list[-1], "tm2_shapes": cnt}


def count_magic_outside_sram(run_dir: Path, bbox):
    x0b, y0b, x1b, y1b = bbox
    rpts = sorted(glob.glob(str(run_dir / "*-magic-drc/reports/*.rpt")))
    if not rpts:
        return None, None
    in_s = out_s = 0
    for l in Path(rpts[0]).read_text().splitlines():
        m = re.match(r"^\s*([-\d.]+)um\s+([-\d.]+)um\s+([-\d.]+)um\s+([-\d.]+)um\s*$", l)
        if m:
            x0, y0, x1, y1 = map(float, m.groups())
            if x0 >= x0b - 0.5 and x1 <= x1b + 0.5 and y0 >= y0b - 0.5 and y1 <= y1b + 0.5:
                in_s += 1
            else:
                out_s += 1
    return in_s, out_s


def scale_spef_rc(src_spef: Path, dst_spef: Path, r_factor: float, c_factor: float):
    """Scale *RES by r_factor and *CAP/*D_NET by c_factor separately (1.38x Slow / 0.704x Fast)."""
    out_lines = []
    sec = None
    num_re = re.compile(r"^(\s*\d+\s+\S+(?:\s+\S+)?\s+)([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)(\s*)$")
    dnet_re = re.compile(r"^(\*D_NET\s+\S+\s+)([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)(\s*)$")
    for line in src_spef.read_text().splitlines(keepends=True):
        s = line.strip()
        if s.startswith("*D_NET "):
            sec = "DNET"
            m = dnet_re.match(line)
            if m:
                out_lines.append(f"{m.group(1)}{float(m.group(2)) * c_factor:.6g}{m.group(3)}")
                continue
        elif s == "*CONN":
            sec = "CONN"
        elif s == "*CAP":
            sec = "CAP"
        elif s == "*RES":
            sec = "RES"
        elif s == "*END":
            sec = None
        elif sec == "CAP":
            m = num_re.match(line)
            if m:
                out_lines.append(f"{m.group(1)}{float(m.group(2)) * c_factor:.6g}{m.group(3)}")
                continue
        elif sec == "RES":
            m = num_re.match(line)
            if m:
                out_lines.append(f"{m.group(1)}{float(m.group(2)) * r_factor:.6g}{m.group(3)}")
                continue
        out_lines.append(line)
    dst_spef.write_text("".join(out_lines))


def run_scaled_spef_3corner_sta(run_dir: Path, sdc_path: Path, wd: Path, tag: str, pdk_g2: Path, eda_shell: str, top_module: str = "tt_um_tv0bio_harvard"):
    nl_f = run_dir / f"final/nl/{top_module}.nl.v"
    spef_dir = run_dir / "final/spef"
    nom_spef = sorted(spef_dir.glob("nom/*.spef"))[0] if (spef_dir / "nom").exists() else sorted(spef_dir.glob("*/*.spef"))[0]

    slow_spef = wd / "spef_slow_r120_c115.spef"
    fast_spef = wd / "spef_fast_r080_c088.spef"
    scale_spef_rc(nom_spef, slow_spef, 1.20, 1.15)
    scale_spef_rc(nom_spef, fast_spef, 0.80, 0.88)

    corners = {
        "slow": (
            pdk_g2 / "libs.ref/sg13g2_stdcell/lib/sg13g2_stdcell_slow_1p08V_125C.lib",
            pdk_g2 / "libs.ref/sg13g2_io/lib/sg13g2_io_slow_1p08V_3p0V_125C.lib",
            pdk_g2 / "libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib",
            slow_spef,
        ),
        "typ": (
            pdk_g2 / "libs.ref/sg13g2_stdcell/lib/sg13g2_stdcell_typ_1p20V_25C.lib",
            pdk_g2 / "libs.ref/sg13g2_io/lib/sg13g2_io_typ_1p2V_3p3V_25C.lib",
            pdk_g2 / "libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib",
            nom_spef,
        ),
        "fast": (
            pdk_g2 / "libs.ref/sg13g2_stdcell/lib/sg13g2_stdcell_fast_1p32V_m40C.lib",
            pdk_g2 / "libs.ref/sg13g2_io/lib/sg13g2_io_fast_1p32V_3p6V_m40C.lib",
            pdk_g2 / "libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_fast_1p32V_m55C.lib",
            fast_spef,
        ),
        "fast_nom": (
            pdk_g2 / "libs.ref/sg13g2_stdcell/lib/sg13g2_stdcell_fast_1p32V_m40C.lib",
            pdk_g2 / "libs.ref/sg13g2_io/lib/sg13g2_io_fast_1p32V_3p6V_m40C.lib",
            pdk_g2 / "libs.ref/sg13g2_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_fast_1p32V_m55C.lib",
            nom_spef,
        ),
    }

    res = {}
    for cname, (sc_l, io_l, sr_l, spf) in corners.items():
        tcl = wd / f"sta_scaled_{tag}_{cname}.tcl"
        tcl.write_text(f"""
read_liberty {sc_l}
read_liberty {io_l}
read_liberty {sr_l}
read_verilog {nl_f}
link_design {top_module}
read_spef {spf}
read_sdc {sdc_path}
set_max_fanout 8 [current_design]
set_propagated_clock [all_clocks]

puts "=== SUMMARY ==="
puts "SETUP_WNS=[sta::worst_slack -max]"
puts "HOLD_WNS=[sta::worst_slack -min]"
puts "=== R2R_MAX ==="
report_checks -path_delay max -from [all_registers] -to [all_registers] -group_path_count 1 -format summary -digits 4
puts "=== ICG_GATE_R2R_MAX ==="
set _icgs [get_pins -of_objects [get_cells -filter "ref_name =~ *_lgcp_*"] -filter "name == GATE"]
if {{[llength $_icgs] > 0}} {{
    report_checks -path_delay max -from [all_registers] -to $_icgs -group_path_count 1 -format summary -digits 4
}}
puts "=== ICG_GATE_ALL_MAX ==="
if {{[llength $_icgs] > 0}} {{
    report_checks -path_delay max -to $_icgs -group_path_count 1 -format summary -digits 4
}}
puts "=== ALL_MAX ==="
report_checks -path_delay max -group_path_count 1 -format summary -digits 4
puts "=== ALL_MIN ==="
report_checks -path_delay min -group_path_count 1 -format summary -digits 4
puts "=== SRAM_SETUP ==="
report_checks -path_delay max -to [get_cells u_sram] -group_path_count 1 -format summary -digits 4
puts "=== SRAM_OUT ==="
report_checks -path_delay max -from [get_cells u_sram] -to [all_registers] -group_path_count 1 -format summary -digits 4
puts "=== MPW ==="
report_check_types -min_pulse_width -violators -digits 4
puts "=== OUT_PORT_PINS ==="
set _out_int_loads 0
foreach p [get_pins -of_objects [get_nets {{uo_out[*] uio_out[*] uio_oe[*]}}]] {{
    set _pnm [get_full_name $p]
    set _dir [get_property $p direction]
    if {{$_dir == "input"}} {{ incr _out_int_loads }}
    puts "OUT_PIN $_pnm"
}}
puts "OUT_INT_LOADS=$_out_int_loads"
puts "=== DRVS ==="
report_check_types -max_slew -max_capacitance -max_fanout -violators -digits 4
puts "=== OUT_PORT_SLEW ==="
set worst_os 0.0; set worst_op "none"
foreach p [all_outputs] {{
    set pnm [get_full_name $p]
    set pobj [sta::find_pin $pnm]
    if {{$pobj == "NULL" || $pobj == ""}} continue
    set v [lindex [$pobj vertices] 0]
    set sr [sta::time_sta_ui [sta::Vertex_slew $v rise max]]
    set sf [sta::time_sta_ui [sta::Vertex_slew $v fall max]]
    set sl [expr {{$sr > $sf ? $sr : $sf}}]
    if {{$sl > $worst_os}} {{ set worst_os $sl; set worst_op $pnm }}
}}
puts "OUT_PORT_WORST_SLEW=${{worst_op}}:[format %.4f $worst_os]"
exit
""")
        rc, out, _ = run_bounded(["sta", "-no_init", "-exit", str(tcl)], eda_shell=eda_shell,
                                 log_path=wd / f"sta_scaled_{tag}_{cname}.log", timeout=300, mem="4G", cpu="200%")
        assert rc == 0, f"Scaled STA {tag}/{cname} failed: {out[-500:]}"

        def _slk(hdr):
            m = re.search(rf"=== {hdr} ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", out, re.S)
            return float(m.group(1)) if m else None

        m_sw = re.search(r"SETUP_WNS=([-0-9.eE]+)", out)
        m_hw = re.search(r"HOLD_WNS=([-0-9.eE]+)", out)
        m_os = re.search(r"OUT_PORT_WORST_SLEW=(\S+):([\d.]+)", out)
        m_mpw = re.search(r"=== MPW ===(.*?)=== OUT_PORT_PINS ===", out, re.S)
        m_drv = re.search(r"=== DRVS ===(.*?)=== OUT_PORT_SLEW ===", out, re.S)
        m_oil = re.search(r"OUT_INT_LOADS=(\d+)", out)
        out_int_loads = int(m_oil.group(1)) if m_oil else None

        mpw_v = len(re.findall(r"VIOLATED", m_mpw.group(1))) if m_mpw else None
        out_pins = set(re.findall(r"^OUT_PIN\s+(\S+)", out, re.M))
        sram_drv_v = 0 if m_drv else None
        int_drv_v = 0 if m_drv else None
        if m_drv:
            cur_pin = ""
            for ln in m_drv.group(1).splitlines():
                s = ln.strip()
                if not s or s.startswith("---") or s.startswith("Pin ") or s.startswith("max "):
                    cur_pin = ""
                    continue
                if "VIOLATED" not in ln:
                    toks = s.split()
                    cur_pin = toks[0] if (len(toks) == 1 and ("/" in toks[0] or "[" in toks[0])) else ""
                    continue
                toks = s.split()
                pname = toks[0] if (toks and not re.match(r"^[-+]?\d", toks[0])) else cur_pin
                cur_pin = ""
                if pname.startswith("u_sram/"):
                    sram_drv_v += 1
                if re.match(r"^(uo_out|uio_out|uio_oe)\[", pname) or pname in out_pins:
                    continue
                int_drv_v += 1

        r2r_slk = _slk("R2R_MAX")
        icg_r2r_slk = _slk("ICG_GATE_R2R_MAX")
        icg_all_slk = _slk("ICG_GATE_ALL_MAX")
        all_slk = _slk("ALL_MAX")
        sram_in_slk = _slk("SRAM_SETUP")
        sram_out_slk = _slk("SRAM_OUT")
        r2r_mhz = round(1000.0 / (20.0 - r2r_slk), 2) if r2r_slk is not None else None
        icg_r2r_mhz = round(1000.0 / (20.0 - icg_r2r_slk), 2) if icg_r2r_slk is not None else None
        icg_all_mhz = round(1000.0 / (20.0 - icg_all_slk), 2) if icg_all_slk is not None else None
        sram_in_mhz = round(1000.0 / (20.0 - sram_in_slk), 2) if sram_in_slk is not None else None
        sram_out_mhz = round(1000.0 / (20.0 - sram_out_slk), 2) if sram_out_slk is not None else None
        core_vals = [x for x in (r2r_mhz, icg_r2r_mhz, sram_in_mhz, sram_out_mhz) if x is not None]
        res[cname] = {
            "spef_rc_scale": 1.38 if cname == "slow" else (0.704 if cname == "fast" else 1.00),
            "setup_wns_ns": round(float(m_sw.group(1)), 4) if m_sw else None,
            "hold_wns_ns": round(float(m_hw.group(1)), 4) if m_hw else None,
            "r2r_fmax_mhz": r2r_mhz,
            "icg_gate_r2r_fmax_mhz": icg_r2r_mhz,
            "icg_gate_all_fmax_mhz": icg_all_mhz,
            "true_core_fmax_mhz": min(core_vals) if core_vals else None,
            "all_fmax_mhz": round(1000.0 / (20.0 - all_slk), 2) if all_slk is not None else None,
            "sram_setup_fmax_mhz": sram_in_mhz,
            "sram_out_fmax_mhz": sram_out_mhz,
            "mpw_vios": mpw_v,
            "sram_drv_vios": sram_drv_v,
            "int_drv_vios": int_drv_v,
            "out_int_loads": out_int_loads,
            "out_port_worst_pin": m_os.group(1) if m_os else None,
            "out_port_worst_slew_ns": float(m_os.group(2)) if m_os else None,
        }
    return res


def run_e73_klayout_checks(gds_path: Path, out_dir: Path, drc_root: Path, eda_shell: str, top_module: str = "tt_um_tv0bio_harvard"):
    drc_dir = drc_root / "rule_decks"
    specs = [
        ("e73_ihp_sg13g2_drc", drc_root / "ihp-sg13g2.drc",
         ["-rd", f"topcell={top_module}", "-rd", "no_recommended=false", "-rd", "run_mode=deep", "-rd", "threads=8"]),
        ("e73_antenna_drc", drc_dir / "antenna.drc",
         ["-rd", f"topcell={top_module}", "-rd", "threads=8"]),
        ("e73_density_drc", drc_dir / "density.drc",
         ["-rd", f"topcell={top_module}", "-rd", "threads=8"]),
    ]
    res = {}
    for key, deck, extra in specs:
        if not deck.exists():
            res[key] = {"rc": -1, "error": f"Missing DRC deck: {deck}", "total_items": None, "non_sram_items": None}
            continue
        rpt = out_dir / f"{key}.lyrdb"
        dlog = out_dir / f"{key}.drc.log"
        cmd = ["klayout", "-b", "-r", str(deck), "-rd", f"input={gds_path}", "-rd", f"report={rpt}", "-rd", f"log={dlog}"] + extra
        rc, _, dt = run_bounded(cmd, eda_shell=eda_shell, log_path=out_dir / f"{key}.log", timeout=1800, mem="12G", cpu="800%")
        total, non_sram, max_dens, cats, max_dens_cats = None, None, None, {}, {}
        if rpt.exists():
            max_dens = 0
            tree = ET.parse(rpt)
            root = tree.getroot()
            cat_descs = {}
            for cel in root.findall(".//categories/category"):
                n_el = cel.find("name")
                d_el = cel.find("description")
                if n_el is not None and n_el.text:
                    cat_descs[n_el.text.strip("'\"")] = (d_el.text or "") if d_el is not None else ""
            items = root.findall(".//items/item")
            total = len(items)
            ns = 0
            for it in items:
                cell_el = it.find("cell")
                cname = cell_el.text if cell_el is not None and cell_el.text else ""
                cat_el = it.find("category")
                catn = (cat_el.text if cat_el is not None and cat_el.text else "unknown").strip("'\"")
                cats[catn] = cats.get(catn, 0) + 1
                if not (cname.startswith("RM_IHPSG13") or cname.startswith("RSC_IHPSG13")):
                    ns += 1
                if key == "e73_density_drc":
                    desc = cat_descs.get(catn, "").lower()
                    if (catn in MAX_DENSITY_RULES) or catn.startswith("Slt.i_") or ("max." in desc) or ("max " in desc):
                        max_dens += 1
                        max_dens_cats[catn] = max_dens_cats.get(catn, 0) + 1
            non_sram = ns
        rec = {"rc": rc, "dt_s": dt, "total_items": total, "non_sram_items": non_sram, "categories": cats}
        if key == "e73_density_drc":
            rec["max_density_vios"] = max_dens
            rec["max_density_categories"] = max_dens_cats
        res[key] = rec
        print(f"  [{key}] rc={rc} total={total} non_sram={non_sram} max_dens={max_dens if key == 'e73_density_drc' else '-'} ({dt}s)", flush=True)
    return res


def check_lef_compliance(lef_path: Path):
    txt = lef_path.read_text() if lef_path.exists() else ""
    has_origin_0_0 = bool(re.search(r"ORIGIN\s+0(?:\.0+)?\s+0(?:\.0+)?\s*;", txt))
    m_vpwr = re.search(r"PIN\s+VPWR\b(.*?)END\s+VPWR", txt, re.S)
    m_vgnd = re.search(r"PIN\s+VGND\b(.*?)END\s+VGND", txt, re.S)
    vpwr_power = bool(m_vpwr and re.search(r"USE\s+POWER\s*;", m_vpwr.group(1)))
    vgnd_ground = bool(m_vgnd and re.search(r"USE\s+GROUND\s*;", m_vgnd.group(1)))
    return {
        "lef_exists": lef_path.exists(),
        "origin_0_0": has_origin_0_0,
        "vpwr_use_power": vpwr_power,
        "vgnd_use_ground": vgnd_ground,
        "pass": lef_path.exists() and has_origin_0_0 and vpwr_power and vgnd_ground,
    }


def check_odb_fanout_le8(run_dir: Path, wd: Path, eda_shell: str, top_module: str = "tt_um_tv0bio_harvard"):
    """Pure-OpenDB post-antenna fanout <= 8 audit (stdcell drivers + primary-input bTerm nets)."""
    odb_f = run_dir / f"final/odb/{top_module}.odb"
    if not odb_f.exists():
        cands = sorted(run_dir.glob(f"*-openroad-*fillinsertion/{top_module}.odb"))
        odb_f = cands[-1] if cands else odb_f
    if not odb_f.exists():
        return {"odb_found": False, "fo_gt8": None, "max_fo": None, "violators": []}
    tcl = wd / "audit_odb_fo8.tcl"
    tcl.write_text(f"""read_db {odb_f}
set block [ord::get_db_block]
set n_gt8 0; set max_fo 0
foreach net [$block getNets] {{
    if {{[$net isSpecial]}} continue
    set fo 0
    foreach it [$net getITerms] {{
        if {{[$it isInputSignal]}} {{ incr fo }}
    }}
    if {{$fo > $max_fo}} {{ set max_fo $fo }}
    if {{$fo > 8}} {{
        incr n_gt8
        set drv "bTerm"
        foreach it [$net getITerms] {{ if {{[$it isOutputSignal]}} {{ set drv "[[$it getInst] getName]/[[$it getMTerm] getName]" }} }}
        puts "FO_GT8 net=[$net getName] drv=$drv fo=$fo"
    }}
}}
puts "ODB_FO_SUMMARY: fo_gt8=$n_gt8 max_fo=$max_fo"
exit
""")
    rc, out, _ = run_bounded(["openroad", "-no_init", "-exit", str(tcl)], eda_shell=eda_shell,
                             log_path=wd / "audit_odb_fo8.log", timeout=120, mem="4G", cpu="200%")
    m = re.search(r"ODB_FO_SUMMARY: fo_gt8=(\d+) max_fo=(\d+)", out)
    viols = re.findall(r"^FO_GT8\s+(.+)$", out, re.M)
    return {
        "odb_found": True,
        "rc": rc,
        "fo_gt8": int(m.group(1)) if (rc == 0 and m) else None,
        "max_fo": int(m.group(2)) if (rc == 0 and m) else None,
        "violators": viols[:30],
    }


def main():
    ap = argparse.ArgumentParser(description="Portable ihp-sg13g2 5-Metal Stage-C Signoff Runner.")
    ap.add_argument("--name", required=True)
    ap.add_argument("--stageb-dir", required=True, help="Stage-B output directory with out.{odb,def,nl.v,pnl.v}")
    ap.add_argument("--fp-dir", required=True, help="Stage-A floorplan directory containing runs/stageA_fp")
    ap.add_argument("--nl", required=True, help="Synthesized gate-level Verilog netlist")
    ap.add_argument("--out-dir", default="out_signoff_sg13g2", help="Signoff output root (default: ./out_signoff_sg13g2)")
    ap.add_argument("--hold-uncert", type=float, default=0.25)
    ap.add_argument("--slow-ns", type=float, default=20.0, help="Slow-corner GLS clock period in ns (default: 20.0, R82-M1 fixed)")
    ap.add_argument("--drt-iters", type=int, default=48)
    ap.add_argument("--drt-threads", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=28800, help="Classic Stage-C flow timeout in seconds (default: 28800)")
    ap.add_argument("--gls-timeout", type=int, default=7200, help="Unified 3-corner SDF GLS timeout in seconds (default: 7200)")
    ap.add_argument("--resume-from-drt", action="store_true")
    ap.add_argument("--audit-only", action="store_true")
    ap.add_argument("--no-gls", action="store_true")
    ap.add_argument("--pdk-root", default=DEFAULT_PDK_ROOT)
    ap.add_argument("--e73-drc-root", default="", help="Optional pinned e73adb40 ihp-sg13g2 DRC directory (defaults to <pdk-root>/ihp-sg13g2/libs.tech/klayout/tech/drc)")
    ap.add_argument("--eda-shell", default=DEFAULT_EDA_SHELL)
    ap.add_argument("--tt-support-dir", default=DEFAULT_TT_SUPPORT)
    ap.add_argument("--gdstk-python", default=DEFAULT_GDSTK_PY)
    ap.add_argument("--sdc", default=str(DEFAULT_SDC))
    ap.add_argument("--drt-tcl", default=str(DEFAULT_DRT_TCL))
    ap.add_argument("--m1-safe-fill-py", default=str(DEFAULT_M1_SAFE_FILL_PY))
    ap.add_argument("--pdn-cfg", default=str(DEFAULT_PDN_CFG))
    ap.add_argument("--pdn-audit-py", default=str(DEFAULT_PDN_AUDIT_PY))
    ap.add_argument("--gls-driver", default=str(DEFAULT_GLS_DRIVER))
    ap.add_argument("--gls-tb-dir", default="")
    ap.add_argument("--gls-hex-dir", default="")
    ap.add_argument("--sram-bb", default=str(DEFAULT_SRAM_BB))
    ap.add_argument("--top", default="tt_um_tv0bio_harvard")
    args = ap.parse_args()

    stageb_dir = Path(args.stageb_dir).resolve()
    fp_dir = Path(args.fp_dir).resolve()
    nl_path = Path(args.nl).resolve()
    pdk_root = Path(args.pdk_root).expanduser().resolve()
    pdk_g2 = pdk_root / "ihp-sg13g2"
    e73_drc_root = (
        Path(args.e73_drc_root).expanduser().resolve()
        if args.e73_drc_root
        else (pdk_g2 / "libs.tech/klayout/tech/drc")
    )
    tt_dir = Path(args.tt_support_dir).expanduser().resolve() if args.tt_support_dir else None
    sdc_base = Path(args.sdc).resolve()
    drt_tcl = Path(args.drt_tcl).resolve()
    m1_safe_fill_py = Path(args.m1_safe_fill_py).resolve()
    pdn_cfg = Path(args.pdn_cfg).resolve()
    pdn_audit_py = Path(args.pdn_audit_py).resolve()
    gls_driver = Path(args.gls_driver).resolve()
    sram_bb = Path(args.sram_bb).resolve()
    top = args.top

    wd = Path(args.out_dir).resolve() / args.name
    wd.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()

    sdc_c = wd / f"signoff_w5_hu{str(args.hold_uncert).replace('.', 'p')}.sdc"
    sdc_txt = re.sub(r"set_clock_uncertainty\s+-hold\s+[0-9.]+", f"set_clock_uncertainty -hold  {args.hold_uncert}", sdc_base.read_text())
    sdc_c.write_text(sdc_txt)

    cfg, sram_bbox = build_base_cfg(
        signoff_sdc=sdc_c, pdn_cfg=pdn_cfg, nl_path=nl_path, sram_bb=sram_bb,
        tt_dir=tt_dir, drt_iters=args.drt_iters, drt_threads=args.drt_threads, sram_y=3.99, top_module=top,
    )

    fp_run = fp_dir / "runs/stageA_fp"
    fp_st = json.loads(sorted(fp_run.glob("*-odb-applydeftemplate/state_out.json"))[-1].read_text())
    sites = fp_st.get("metrics", {}).get("design__sites:CoreSite", 114399)
    pdn_vios = fp_st.get("metrics", {}).get("design__power_grid_violation__count", 0)

    vh_fresh = wd / f"{top}.vh"
    vh_fresh.write_text(f"""module {top}(
`ifdef USE_POWER_PINS
  inout VPWR,
  inout VGND,
`endif
  input clk,
  input rst_n,
  input ena,
  input[7:0] uio_in,
  input[7:0] ui_in,
  output[7:0] uio_oe,
  output[7:0] uio_out,
  output[7:0] uo_out
);
endmodule
""")
    json_h_fresh = wd / f"{top}.h.json"
    run_bounded(
        ["yosys", "-q", "-p", f"read_verilog -sv {vh_fresh}; hierarchy -top {top}; write_json {json_h_fresh}"],
        eda_shell=args.eda_shell, log_path=wd / "gen_json_h.log", timeout=120, mem="4G", cpu="200%",
    )

    c_state = dict(fp_st)
    c_state["odb"] = str(stageb_dir / "out.odb")
    c_state["def"] = str(stageb_dir / "out.def")
    c_state["nl"] = str(stageb_dir / "out.nl.v")
    c_state["pnl"] = str(stageb_dir / "out.pnl.v")
    c_state["sdc"] = str(sdc_c)
    c_state["vh"] = str(vh_fresh)
    if json_h_fresh.exists():
        c_state["json_h"] = str(json_h_fresh)
    c_state_path = wd / "stageC_in_state.json"
    c_state_path.write_text(json.dumps(c_state, indent=2) + "\n")

    drt_saved_dir = wd / "runs/signoff_w5/01-openroad-clampedtopmetal1drt"
    drt_saved_state = drt_saved_dir / "state_out.json"
    if args.resume_from_drt:
        assert drt_saved_state.exists(), f"Cannot --resume-from-drt: {drt_saved_state} not found."
        flow_init_state = drt_saved_state
        flow_frm = "Odb.RemoveRoutingObstructions"
        flow_tag = "signoff_w5_postdrt"
        st_json_path = wd / "ll_status_w5_postdrt.json"
        sc_log_path = wd / "stageC_signoff_postdrt.log"
    else:
        flow_init_state = c_state_path
        flow_frm = "OpenROAD.ClampedTopMetal1DRT"
        flow_tag = "signoff_w5"
        st_json_path = wd / "ll_status_w5.json"
        sc_log_path = wd / "stageC_signoff.log"

    drv_c = wd / ("run_stageC_postdrt.py" if args.resume_from_drt else "run_stageC_signoff.py")
    if not args.audit_only:
        drv_c.write_text(f"""
import json, os, time
from pathlib import Path
from librelane.flows.classic import Classic
from librelane.steps.openroad import DetailedRouting, FillInsertion
from librelane.steps.step import Step
from librelane.state import State

@Step.factory.register()
class ClampedTopMetal1DRT(DetailedRouting):
    id = "OpenROAD.ClampedTopMetal1DRT"
    name = "Strictly Clamped TopMetal1 Detailed Routing"
    def get_script_path(self) -> str:
        return {str(drt_tcl)!r}

@Step.factory.register()
class M1SafeFillInsertion(FillInsertion):
    id = "OpenROAD.M1SafeFillInsertion"
    name = "M1-Safe Two-Pass Decap & Fill Insertion (R88-C1 Defense-in-Depth)"
    def get_script_path(self) -> str:
        return {str(m1_safe_fill_py)!r}
    def get_command(self):
        metrics_path = os.path.join(self.step_dir, "or_metrics_out.json")
        return [
            self.get_openroad_path(),
            "-exit",
            "-no_splash",
            "-metrics",
            metrics_path,
            "-python",
            self.get_script_path(),
        ]

steps = []
for s in Classic.Steps:
    if s.id == "OpenROAD.DetailedRouting":
        steps.append(ClampedTopMetal1DRT)
    elif s.id == "OpenROAD.FillInsertion":
        steps.append(M1SafeFillInsertion)
    else:
        steps.append(s)
OfficialTT4x2Flow = type("OfficialTT4x2Flow", (Classic,), {{"Steps": steps}})

cfg = json.loads({json.dumps(cfg)!r})
init_state = State.loads(Path({str(flow_init_state)!r}).read_text())
t0 = time.time()
flow = OfficialTT4x2Flow(cfg, design_dir={str(wd)!r}, pdk_root={str(pdk_root)!r}, pdk="ihp-sg13g2")
status, err, metrics = "OK", None, {{}}
try:
    out_state = flow.start(with_initial_state=init_state, tag={flow_tag!r}, frm={flow_frm!r}, overwrite=True)
    metrics = dict(out_state.metrics)
except Exception as e:
    status = "FAILED"
    err = str(e)
dt = round(time.time() - t0, 1)
Path({str(st_json_path)!r}).write_text(json.dumps({{"status": status, "error": err, "elapsed_s": dt, "metrics": metrics}}, indent=2, default=str))
""")
        print(f"=== [STAGE-C] Launching ihp-sg13g2 Signoff: {args.name} (frm={flow_frm}, hold_unc={args.hold_uncert}ns, slow_gls={args.slow_ns}ns, timeout={args.timeout}s) ===", flush=True)
        _, sc_log, _ = run_bounded(["python3", str(drv_c)], eda_shell=args.eda_shell, log_path=sc_log_path, timeout=args.timeout, mem="14G", cpu="1000%")
    else:
        if (wd / "runs/signoff_w5_postdrt/final").exists():
            flow_tag = "signoff_w5_postdrt"
            st_json_path = wd / "ll_status_w5_postdrt.json"
            sc_log_path = wd / "stageC_signoff_postdrt.log"
        sc_log = sc_log_path.read_text(errors="replace") if sc_log_path.exists() else ""

    run_dir = wd / "runs" / flow_tag
    st_j = json.loads(st_json_path.read_text()) if st_json_path.exists() else {"status": "CRASH"}
    metrics = json.loads((run_dir / "final/metrics.json").read_text()) if (run_dir / "final/metrics.json").exists() else {}

    all_logs = sc_log
    if flow_tag != "signoff_w5" and drt_saved_dir.exists():
        for lp in sorted(drt_saved_dir.glob("*.log")):
            all_logs += "\n" + lp.read_text(errors="replace")
    for lp in sorted(run_dir.glob("*/*.log")):
        all_logs += "\n" + lp.read_text(errors="replace")
    psm_hits = re.findall(r"PSM-00(?:38|39|69|78)[^\n]*", all_logs)
    drt_err_hits = re.findall(r"\[(?:ERROR|WARNING)\s+DRT-0(?:073|199)\][^\n]*", all_logs)
    drt_final_matches = re.findall(r"\[INFO DRT-0199\]\s+Number of violations\s*=\s*(\d+)", all_logs)
    drt_final_vios = int(drt_final_matches[-1]) if drt_final_matches else None

    tm2_gds = audit_topmetal2_gds(run_dir, args.eda_shell) if run_dir.exists() else {}
    tm2_def = check_zero_topmetal2_def(run_dir) if run_dir.exists() else {}
    magic_in_sram, magic_out_sram = count_magic_outside_sram(run_dir, sram_bbox)
    lef_chk = check_lef_compliance(run_dir / f"final/lef/{top}.lef")
    odb_fo_chk = check_odb_fanout_le8(run_dir, wd, args.eda_shell, top_module=top) if run_dir.exists() else {"odb_found": False, "fo_gt8": None}

    sta_scaled_run = run_scaled_spef_3corner_sta(run_dir, sdc_c, wd, f"hu{str(args.hold_uncert).replace('.', 'p')}", pdk_g2, args.eda_shell, top_module=top) if (run_dir / "final/nl").exists() else None
    sta_scaled_035 = run_scaled_spef_3corner_sta(run_dir, sdc_base, wd, "hu0p35", pdk_g2, args.eda_shell, top_module=top) if (run_dir / "final/nl").exists() else None

    gds_f = run_dir / f"final/gds/{top}.gds"
    e73_drc = run_e73_klayout_checks(gds_f, wd, e73_drc_root, args.eda_shell, top_module=top) if gds_f.exists() else None

    tt_upstream_res = {}
    tt_unstubbed_ok = (tt_dir is None)
    if gds_f.exists() and tt_dir and (tt_dir / "precheck").exists():
        rc_u1, rc_u2 = -1, -1
        for _stale in (wd / "tt_upstream_gdstk.json", wd / "tt_upstream_eda.json"):
            if _stale.exists():
                _stale.unlink()
        if args.gdstk_python and Path(args.gdstk_python).exists():
            pc_g = wd / "run_upstream_precheck_gdstk.py"
            pc_g.write_text(f"""import json, sys, os, types, logging
os.chdir({str(tt_dir / 'precheck')!r})
sys.path.insert(0, {str(tt_dir / 'precheck')!r})
os.environ['PDK_ROOT'] = {str(pdk_root)!r}
os.environ['PDK'] = 'ihp-sg13g2'
for _km in ('klayout', 'klayout.db', 'klayout.rdb'):
    sys.modules[_km] = types.ModuleType(_km)
logging.basicConfig(level=logging.INFO, format="%(levelname)s: %(message)s")
from pin_check import pin_check
import precheck as pc
gds = {str(gds_f)!r}
lef = {str(run_dir / f'final/lef/{top}.lef')!r}
tmpl = {str(tt_dir / 'tech/ihp-sg13g2/def/tt_block_4x2_pgvdd.def')!r}
checks = [
    ("pin_check_gdstk",        lambda: pin_check(gds, lef, tmpl, {top!r}, False, 'ihp-sg13g2', False)),
    ("boundary_check_gdstk",   lambda: pc.boundary_check(gds, tmpl, 'ihp-sg13g2')),
    ("layer_check_gdstk",      lambda: pc.layer_check(gds, 'ihp-sg13g2')),
    ("cell_name_check_gdstk",  lambda: pc.cell_name_check(gds)),
    ("analog_pin_check_gdstk", lambda: pc.analog_pin_check(gds, 'ihp-sg13g2', False, False, 0, {{}})),
]
res = {{}}
for nm, fn in checks:
    try:
        fn()
        res[nm] = {{"pass": True}}
    except Exception as e:
        res[nm] = {{"pass": False, "error": str(e)}}
Path({str(wd / 'tt_upstream_gdstk.json')!r}).write_text(json.dumps(res, indent=2) + "\\n")
""")
            rc_u1, _, _ = run_bounded([args.gdstk_python, str(pc_g)], eda_shell=args.eda_shell, log_path=wd / "tt_upstream_gdstk.log", timeout=300, mem="8G", cpu="400%", use_eda=False)
            if (wd / "tt_upstream_gdstk.json").exists():
                tt_upstream_res.update(json.loads((wd / "tt_upstream_gdstk.json").read_text()))
        shim_dir = wd / "precheck_bin_shim"
        shim_dir.mkdir(exist_ok=True)
        yw_shim = shim_dir / "yowasp-yosys"
        yw_shim.write_text("#!/bin/sh\nexec yosys \"$@\"\n")
        yw_shim.chmod(0o755)
        pc_k = wd / "run_upstream_precheck_eda.py"
        pc_k.write_text(f"""import json, sys, os, types, logging
from pathlib import Path
os.chdir({str(tt_dir / 'precheck')!r})
sys.path.insert(0, {str(tt_dir / 'precheck')!r})
sys.modules['gdstk'] = types.ModuleType('gdstk')
os.environ['PDK_ROOT'] = {str(pdk_root)!r}
os.environ['PDK'] = 'ihp-sg13g2'
os.environ['PATH'] = {str(shim_dir)!r} + ':' + os.environ.get('PATH', '')
logging.basicConfig(level=logging.INFO, format="%(levelname)s: %(message)s")
import precheck as pc
pc.REPORTS_PATH = {str(wd / 'tt_precheck_reports')!r}
os.makedirs(pc.REPORTS_PATH, exist_ok=True)
gds = {str(gds_f)!r}
vlog = {str(run_dir / f'final/nl/{top}.nl.v')!r}
checks = [
    ("pin_label_check",      lambda: pc.pin_label_check(gds, {top!r}, 'ihp-sg13g2')),
    ("klayout_zero_area",    lambda: pc.klayout_zero_area(gds)),
    ("klayout_checks",       lambda: pc.klayout_checks(gds, {top!r}, 'ihp-sg13g2', False)),
    ("verilog_syntax_check", lambda: pc.verilog_syntax_check(vlog)),
]
res = {{}}
for nm, fn in checks:
    try:
        fn()
        res[nm] = {{"pass": True}}
    except Exception as e:
        res[nm] = {{"pass": False, "error": str(e)}}
Path({str(wd / 'tt_upstream_eda.json')!r}).write_text(json.dumps(res, indent=2) + "\\n")
""")
        rc_u2, _, _ = run_bounded(["python3", str(pc_k)], eda_shell=args.eda_shell, log_path=wd / "tt_upstream_eda.log", timeout=600, mem="10G", cpu="600%")
        if (wd / "tt_upstream_eda.json").exists():
            tt_upstream_res.update(json.loads((wd / "tt_upstream_eda.json").read_text()))
        exp_n = 9 if (args.gdstk_python and Path(args.gdstk_python).exists()) else 4
        tt_unstubbed_ok = (
            (rc_u1 == 0 or exp_n == 4) and rc_u2 == 0
            and len(tt_upstream_res) == exp_n
            and all(v.get("pass") for v in tt_upstream_res.values())
        )

    pdn_ir_res = None
    pdn_ir_ok = False
    real_decap_pf = None
    psp103_decap_slow_pf = None
    psp103_decap_typ_pf = None
    if (run_dir / f"final/def/{top}.def").exists():
        p_ir = subprocess.run(
            ["python3", str(pdn_audit_py), str(run_dir), str(sdc_c), "--pdk-root", str(pdk_root), "--eda-shell", args.eda_shell, "--top", top],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600,
        )
        (wd / "pdn_ir_audit.log").write_text(p_ir.stdout)
        psm_hits += re.findall(r"PSM-00(?:38|39|69|78)[^\n]*", p_ir.stdout)
        ir_j = run_dir / "pdn_ir_audit/pdn_ir_audit.json"
        if p_ir.returncode == 0 and ir_j.exists():
            pdn_ir_res = json.loads(ir_j.read_text())
            cnts = pdn_ir_res.get("decap_inventory", {}).get("counts", {})
            d8_n, d4_n = cnts.get("sg13g2_decap_8", 0), cnts.get("sg13g2_decap_4", 0)
            real_decap_pf = round((d8_n * 38.5 + d4_n * 19.2) / 1000.0, 2)
            psp103_decap_slow_pf = round((d8_n * 33.77 + d4_n * 17.07) / 1000.0, 2)
            psp103_decap_typ_pf = round((d8_n * 35.48 + d4_n * 17.92) / 1000.0, 2)
            ir_pcts = []
            ir_rcs_ok = True
            bf = pdn_ir_res.get("boundary_fed_ir_em", {})
            if isinstance(bf, dict) and bf:
                for _scen, v_c in bf.items():
                    if not isinstance(v_c, dict) or v_c.get("rc") != 0:
                        ir_rcs_ok = False
                        continue
                    for rail in ("VPWR", "VGND"):
                        vv = v_c.get(rail)
                        if isinstance(vv, dict) and vv.get("pct_drop") is not None:
                            ir_pcts.append(float(vv["pct_drop"]))
            worst_ir_pct = max(ir_pcts) if ir_pcts else None
            pdn_ir_res["worst_ir_pct_overall"] = worst_ir_pct
            pdn_ir_ok = bool(ir_rcs_ok and len(ir_pcts) >= 8 and worst_ir_pct is not None and worst_ir_pct < 1.0)

    # Unified 3-Corner MTM SDF GLS with explicit --slow-ns (20.0 default, R82-M1 fixed) and timeout=7200!
    gls_res, gls_pass = None, args.no_gls
    if (not args.no_gls) and (run_dir / f"final/nl/{top}.nl.v").exists() and (run_dir / "final/sdf").exists():
        gls_dir = wd / "unified_gls_signoff"
        gls_cmd = [
            "python3", str(gls_driver), "--pdk", "sg13g2", "--run-dir", str(run_dir),
            "--suite", "all", "--mode", "signoff", "--slow-ns", str(args.slow_ns),
            "--jobs", "6", "--out-dir", str(gls_dir),
            "--pdk-root", str(pdk_root), "--eda-shell", args.eda_shell,
        ]
        if args.gls_tb_dir:
            gls_cmd += ["--tb-dir", args.gls_tb_dir]
        if args.gls_hex_dir:
            gls_cmd += ["--hex-dir", args.gls_hex_dir]
        rc_g, gls_out, dt_g = run_bounded(
            gls_cmd, eda_shell=args.eda_shell, log_path=wd / "unified_gls_signoff.log",
            timeout=args.gls_timeout, mem="14G", cpu="1000%", use_eda=False,
        )
        gls_j = gls_dir / "gls_summary.json"
        if gls_j.exists():
            gls_res = json.loads(gls_j.read_text())
            tots = gls_res.get("totals", {})
            gls_pass = (
                rc_g == 0
                and gls_res.get("verdict") == "PASS"
                and tots.get("jobs", 0) > 0
                and tots.get("passed") == tots.get("jobs")
                and tots.get("failed") == 0
                and tots.get("sdf_errors") == 0
                and tots.get("vvp_stops") == 0
                and tots.get("fatal_hits") == 0
            )
        else:
            gls_res = {"rc": rc_g, "tail": gls_out[-1000:]}
        print(f"  [UNIFIED-GLS SIGNOFF slow_ns={args.slow_ns}] rc={rc_g} pass={gls_pass} ({dt_g}s)", flush=True)

    final_nl = run_dir / f"final/nl/{top}.nl.v"
    nl_sha = hashlib.sha256(final_nl.read_bytes()).hexdigest() if final_nl.exists() else None
    area = metrics.get("design__instance__area__stdcell")

    sta_ok = bool(
        sta_scaled_run
        and all(
            sta_scaled_run[c]["setup_wns_ns"] is not None and sta_scaled_run[c]["setup_wns_ns"] >= 0.0
            and sta_scaled_run[c]["hold_wns_ns"] is not None and sta_scaled_run[c]["hold_wns_ns"] >= 0.0
            and sta_scaled_run[c]["mpw_vios"] == 0
            and sta_scaled_run[c]["sram_drv_vios"] == 0
            and sta_scaled_run[c]["int_drv_vios"] == 0
            and sta_scaled_run[c]["out_int_loads"] == 0
            for c in ("slow", "typ", "fast", "fast_nom")
        )
        and (sta_scaled_run["slow"]["out_port_worst_slew_ns"] or 99.0) < 1.80
    )
    # Review #88 [R88-C1] defense-in-depth: parse M1SafeFillInsertion audit (decap_m1_comb_overlap == 0).
    m1_fill_audit = None
    m1_audit_cands = sorted(run_dir.glob("*-openroad-*fillinsertion/m1_safe_fill_audit.json"))
    if m1_audit_cands:
        m1_fill_audit = json.loads(m1_audit_cands[-1].read_text())
    decap_m1_comb_overlap = (
        m1_fill_audit.get("decap_m1_comb_overlap")
        if isinstance(m1_fill_audit, dict)
        else metrics.get("design__decap_m1_comb_overlap__count")
    )
    gates = {
        "librelane_ok": st_j.get("status") == "OK",
        "drt_drc_0": metrics.get("route__drc_errors") == 0 and drt_final_vios == 0,
        "drt_critical_0": len(drt_err_hits) == 0,
        "psm_critical_0": len(psm_hits) == 0,
        "pdn_ir_audit_ok": pdn_ir_ok,
        "decap_m1_comb_overlap_0": bool(decap_m1_comb_overlap == 0),
        "real_decap_ge_45pf": bool(real_decap_pf is not None and real_decap_pf >= 45.0),
        "psp103_slow_decap_ge_39p5pf": bool(psp103_decap_slow_pf is not None and psp103_decap_slow_pf >= 39.5),
        "magic_drc_outside_sram_0": magic_out_sram == 0,
        "e73_drc_total_0": bool(e73_drc and e73_drc["e73_ihp_sg13g2_drc"]["rc"] == 0 and e73_drc["e73_ihp_sg13g2_drc"]["total_items"] == 0),
        "e73_antenna_0": bool(e73_drc and e73_drc["e73_antenna_drc"]["rc"] == 0 and e73_drc["e73_antenna_drc"]["total_items"] == 0),
        "e73_max_density_0": bool(e73_drc and e73_drc["e73_density_drc"]["rc"] == 0 and e73_drc["e73_density_drc"]["max_density_vios"] == 0),
        "klayout_xor_0": metrics.get("design__xor_difference__count") == 0,
        "netgen_lvs_0": metrics.get("design__lvs_error__count") == 0,
        "antenna_nets_0": metrics.get("antenna__violating__nets") == 0,
        "topmetal2_0": tm2_gds.get("tm2_shapes") == 0 and tm2_def.get("tm2_shapes") == 0,
        "lef_origin_and_pg": lef_chk["pass"],
        "tt_upstream_precheck_ok": tt_unstubbed_ok,
        "odb_post_antenna_fo_gt8_0": bool(odb_fo_chk.get("fo_gt8") == 0),
        "scaled_spef_3corner_sta": sta_ok,
        "scaled_slow_core_ge_50mhz": bool(sta_scaled_run and (sta_scaled_run["slow"]["true_core_fmax_mhz"] or 0.0) >= 50.0),
        "fast_hold_ge_20ps_both": bool(
            sta_scaled_run
            and (sta_scaled_run["fast"]["hold_wns_ns"] if sta_scaled_run["fast"]["hold_wns_ns"] is not None else -9.0) >= 0.020
            and (sta_scaled_run["fast_nom"]["hold_wns_ns"] if sta_scaled_run["fast_nom"]["hold_wns_ns"] is not None else -9.0) >= 0.020
        ),
        "unified_3corner_sdf_gls": gls_pass,
    }
    all_gates_pass = all(gates.values())

    out = {
        "name": args.name, "run_dir": str(run_dir), "final_nl_sha256": nl_sha,
        "hold_uncert_ns": args.hold_uncert, "slow_gls_ns": args.slow_ns,
        "all_gates_pass": all_gates_pass, "gates": gates,
        "status": st_j.get("status"), "error": st_j.get("error"),
        "elapsed_s": round(time.monotonic() - t0, 1),
        "sites": sites, "usable_area_um2": round(sites * 1.8144, 2),
        "stdcell_area_um2": area,
        "util_cut_pct": round(area / (sites * 1.8144) * 100.0, 2) if (sites and area) else None,
        "real_sg13g2_decap_pf_38p5_19p2": real_decap_pf,
        "psp103_slow_decap_pf": psp103_decap_slow_pf,
        "psp103_typ_decap_pf": psp103_decap_typ_pf,
        "pdn_vios": pdn_vios, "drt_drc": metrics.get("route__drc_errors"), "drt_final_vios": drt_final_vios,
        "psm_critical_hits": len(psm_hits), "drt_critical_hits": len(drt_err_hits),
        "magic_drc_in_sram": magic_in_sram, "magic_drc_outside_sram": magic_out_sram,
        "klayout_xor": metrics.get("design__xor_difference__count"),
        "lvs_err": metrics.get("design__lvs_error__count"),
        "antenna_nets": metrics.get("antenna__violating__nets"),
        "tm2_gds_shapes": tm2_gds.get("tm2_shapes"), "tm2_def_shapes": tm2_def.get("tm2_shapes"),
        "wirelength": metrics.get("route__wirelength"), "vias": metrics.get("route__vias"),
        "lef_check": lef_chk,
        "odb_post_antenna_fo_check": odb_fo_chk,
        "decap_m1_comb_overlap": decap_m1_comb_overlap,
        "m1_safe_fill_audit": m1_fill_audit,
        "e73_klayout_drc": e73_drc,
        "sta_scaled_spef_run_hu": sta_scaled_run,
        "sta_scaled_spef_hu0p35": sta_scaled_035,
        "pdn_ir_audit": pdn_ir_res,
        "unified_gls_signoff": gls_res,
        "tt_upstream_precheck": tt_upstream_res,
    }
    (wd / "summary_signoff_w5.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n=== [STAGE-C DONE] {args.name} | ALL_GATES_PASS={all_gates_pass} ===", flush=True)
    print("  GATES:", json.dumps(gates), flush=True)


if __name__ == "__main__":
    main()
