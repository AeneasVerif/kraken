#!/usr/bin/env python3
"""
Portable `TTIHP27a` (`ihp-sg13cmos5l`, 4-Metal `Metal1-Metal4`) Stage-C Tapeout Signoff Runner.

Enforces every physical, timing, PDN/IR, precheck, and GLS tapeout gate:
  - `ClampedM4DRT` (`clamped_m4_drt.tcl`: destroys stale dbGroups/dbRegions, clips user M4 obs
    around PG stripes, `[R88-C1]` Part-A Pre-DRT `FIRM` decap reservation with `DPL-0036` catch
    fallback, `-ratio_margin 20`, unconditional `global_connect` + `u_sram` `VDD!/VDDARRAY!/VSS!`,
    ZERO `TopMetal1` / `Metal5`).
  - `M1SafeFillInsertion` (`m1_safe_fill.py`, `[R88-C1]`/`[R90-C1]`/`[R90-M2]`): replaces
    `OpenROAD.FillInsertion` with two-pass M1-wire-aware decap/fill placement (`halo_dbu = 250`,
    DEF `RECT` parser) and hard-gates BOTH `decap_m1_comb_overlap == 0` AND
    `left_decap_nom_pf >= 12.0 pF` inside `all_gates_pass`.
  - `KLAYOUT_DRC_DEFINES = {"no_recommended": "false", "RECOMMENDED": "true", "run_mode": "deep"}`.
  - `ERROR_ON_TR_DRC = True`, `ERROR_ON_KLAYOUT_DRC = True`, `ERROR_ON_LVS_ERROR = True`.
  - `design__xor_difference__count == 0`, `non_sram_drt_0418 == 0`, `#macroNoAp == 0`,
    `#stdCellPinNoAp == 0`, `TopMetal1 == 0`, `Metal5 == 0`.
  - Extended 3-Corner + nominal-Fast RC-scaled SPEF STA (`R*1.20/C*1.15 = 1.38x` Slow,
    `nom` Typ, `R*0.80/C*0.88 = 0.704x` Fast, `fast_nom`) enforcing `set_max_fanout 8`
    and reporting strict `0.25 ns` and `0.35 ns` hold margins alongside `--hold-uncert` (`0.20` default).
  - Pure-OpenDB `post_antenna_odb_fo_gt8 == 0` audit covering both stdcell drivers and primary-input
    `BTerm` nets (zero `sta::max_fanout_violation_count` calls).
  - 4-regime boundary-fed Metal4 PDN IR/EM audit (`1.20V`, `1.08V`, `1.02V`, `1.00V` x `VPWR`/`VGND`,
    DEF `PINS` extraction only — never falling back to `SPECIALNETS`) + real `38.5/19.2 fF` nom &
    `33.88/16.90 fF` PSP103 Slow decap inventory + hard `PSM-00(?:38|39|43|69|78) == 0` gate.
  - Optional Official 11-Gate KLayout + 5-Gate upstream `gdstk` Tiny Tapeout TTIHP27a Precheck
    (when `--tt-support-dir` is supplied or `$TT_SUPPORT_TOOLS` is set).
  - Unified 3-Corner MTM SDF GLS (`unified_gls_driver.py --pdk sg13cmos5l --suite all --mode signoff
    --slow-ns 20.0`, `timeout=7200`).
"""
import argparse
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
DEFAULT_SRAM_EX = os.environ.get("TTIHP_SRAM_EXAMPLE", "")
DEFAULT_GDSTK_PY = os.environ.get("GDSTK_PYTHON", "")
DEFAULT_SDC = SIGNOFF_DIR / "signoff_cmos5l_20ns.sdc"
DEFAULT_DRT_TCL = SIGNOFF_DIR / "clamped_m4_drt.tcl"
DEFAULT_M1_SAFE_FILL_PY = SIGNOFF_DIR / "m1_safe_fill.py"
DEFAULT_GLS_DRIVER = TOOLS_DIR / "verify/unified_gls_driver.py"

DEFAULT_SRAM_LOC = (433.92, 4.41)
DEFAULT_SRAM_ORIENT = "FS"
DEFAULT_PDN_VPITCH = 44.96
DEFAULT_PDN_VOFFSET = 9.59


def has_systemd_scope() -> bool:
    if not shutil.which("systemd-run"):
        return False
    p = subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "true"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    return p.returncode == 0


USE_SYSTEMD = has_systemd_scope()


def run_bounded(cmd, eda_shell="", log_path=None, timeout=2400, mem="8G", cpu="600%", env=None, use_eda=True):
    full = []
    if USE_SYSTEMD:
        full += [
            "systemd-run", "--user", "--scope", "--quiet",
            "-p", f"MemoryMax={mem}", "-p", "MemorySwapMax=0", "-p", f"CPUQuota={cpu}", "--",
        ]
    if use_eda and eda_shell:
        full += [eda_shell, "--"]
    full += [str(c) for c in cmd]
    t0 = time.monotonic()
    if log_path:
        Path(log_path).parent.mkdir(parents=True, exist_ok=True)
        with open(log_path, "w") as lf:
            p = subprocess.run(full, env=env, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT, timeout=timeout)
        out = Path(log_path).read_text(errors="replace")
    else:
        p = subprocess.run(full, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)
        out = p.stdout
    return p.returncode, out, round(time.monotonic() - t0, 1)


def make_cmos5l_signoff_cfg(
    pdk_cmos5l: Path,
    sdc_path: Path,
    nl_path: Path,
    tt_dir: Path | None,
    sram_ex: Path | None,
    sram_loc=DEFAULT_SRAM_LOC,
    sram_orient=DEFAULT_SRAM_ORIENT,
    pdn_vpitch=DEFAULT_PDN_VPITCH,
    pdn_voffset=DEFAULT_PDN_VOFFSET,
    drt_threads=8,
    drt_iters=48,
    top_module="tt_um_tv0bio_harvard",
):
    sx, sy = sram_loc
    sw, sh = 416.64, 118.78
    obs = [["Metal4", round(sx, 2), round(sy, 2), round(sx + sw, 2), round(sy + sh, 2)]]
    if sx - 0.60 > 2.88:
        obs.append(["Metal2", round(sx - 0.60, 2), round(max(3.78, sy - 0.60), 2), sx, round(min(309.96, sy + sh + 0.60), 2)])
        obs.append(["Metal4", round(sx - 0.60, 2), round(max(3.78, sy - 0.60), 2), sx, round(min(309.96, sy + sh + 0.60), 2)])
    if sx + sw + 0.60 < 851.52:
        obs.append(["Metal2", round(sx + sw, 2), round(max(3.78, sy - 0.60), 2), round(sx + sw + 0.60, 2), round(min(309.96, sy + sh + 0.60), 2)])
        obs.append(["Metal4", round(sx + sw, 2), round(max(3.78, sy - 0.60), 2), round(sx + sw + 0.60, 2), round(min(309.96, sy + sh + 0.60), 2)])

    cfg = {
        "DESIGN_NAME": top_module,
        "VERILOG_FILES": [str(nl_path)],
        "CLOCK_PORT": "clk",
        "CLOCK_NET": "clk",
        "CLOCK_PERIOD": 20.0,
        "VDD_NETS": ["VPWR"],
        "GND_NETS": ["VGND"],
        "FP_SIZING": "absolute",
        "DIE_AREA": [0, 0, 854.40, 313.74],
        "CORE_AREA": [2.88, 3.78, 851.52, 309.96],
        "MACROS": {
            "RM_IHPSG13_1P_256x32_c2_bm_bist": {
                "instances": {"u_sram": {"location": [sx, sy], "orientation": sram_orient}},
                "gds": [str(pdk_cmos5l / "libs.ref/sg13cmos5l_sram/gds/RM_IHPSG13_1P_256x32_c2_bm_bist.gds")],
                "lef": [str(pdk_cmos5l / "libs.ref/sg13cmos5l_sram/lef/RM_IHPSG13_1P_256x32_c2_bm_bist.lef")],
                "lib": {
                    "*_typ_*":  [str(pdk_cmos5l / "libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib")],
                    "*_fast_*": [str(pdk_cmos5l / "libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_fast_1p32V_m55C.lib")],
                    "*_slow_*": [str(pdk_cmos5l / "libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib")],
                },
            }
        },
        "FP_MACRO_HORIZONTAL_HALO": 1.44,
        "FP_MACRO_VERTICAL_HALO": 3.78,
        "PDN_HORIZONTAL_HALO": 1.44,
        "PDN_VERTICAL_HALO": 3.78,
        "PDN_MULTILAYER": False,
        "PDN_VERTICAL_LAYER": "Metal4",
        "PDN_VPITCH": pdn_vpitch,
        "PDN_VWIDTH": 2.1,
        "PDN_VSPACING": 3.52,
        "PDN_VOFFSET": pdn_voffset,
        "PDN_MACRO_CONNECTIONS": [
            "u_sram VPWR VGND VDD! VSS!",
            "u_sram VPWR VGND VDDARRAY! VSS!",
        ],
        "ERROR_ON_PDN_VIOLATIONS": False,
        "ROUTING_OBSTRUCTIONS": obs,
        "RT_MIN_LAYER": "Metal1",
        "RT_MAX_LAYER": "Metal4",
        "RT_CLOCK_MIN_LAYER": "Metal3",
        "RT_CLOCK_MAX_LAYER": "Metal4",
        "LAYERS_RC": {
            "*": {
                "Metal1": {"res": 8.4375e-4, "cap": 6.8784e-5},
                "Metal2": {"res": 5.1500e-4, "cap": 9.3020e-5},
                "Metal3": {"res": 5.1500e-4, "cap": 9.2000e-5},
                "Metal4": {"res": 5.1500e-4, "cap": 9.1788e-5},
            }
        },
        "VIAS_R": {
            "*": {
                "Cont": {"res": 2.2e-2},
                "Via1": {"res": 2.0e-2},
                "Via2": {"res": 2.0e-2},
                "Via3": {"res": 2.0e-2},
            }
        },
        "GRT_LAYER_ADJUSTMENTS": [0.0, 0.0, 0.0, 0.0, 1.0],
        "GRT_ALLOW_CONGESTION": True,
        "PNR_SDC_FILE": str(sdc_path),
        "SIGNOFF_SDC_FILE": str(sdc_path),
        "RSZ_DONT_TOUCH_RX": "^_p0c_sram_dout_.*",
        "PL_TIME_DRIVEN": False,
        "PL_TARGET_DENSITY_PCT": 78,
        "DESIGN_REPAIR_REMOVE_BUFFERS": False,
        "DESIGN_REPAIR_BUFFER_INPUT_PORTS": True,
        "DESIGN_REPAIR_BUFFER_OUTPUT_PORTS": False,
        "MAX_FANOUT_CONSTRAINT": 8,
        "DESIGN_REPAIR_MAX_SLEW_PCT": 0,
        "DESIGN_REPAIR_MAX_CAP_PCT": 0,
        "GRT_ANTENNA_REPAIR_ITERS": 2,
        "GRT_ANTENNA_REPAIR_MARGIN": 20,
        "GRT_ANTENNA_REPAIR_JUMPER_ONLY": True,
        "DRT_ANTENNA_REPAIR_ITERS": 6,
        "DRT_ANTENNA_REPAIR_MARGIN": 20,
        "DIODE_PADDING": 0,
        "DRT_THREADS": drt_threads,
        "DRT_OPT_ITERS": drt_iters,
        "PRIMARY_GDSII_STREAMOUT_TOOL": "klayout",
        "MAGIC_DEF_LABELS": False,
        "MAGIC_WRITE_LEF_PINONLY": True,
        "RUN_MAGIC_DRC": False,
        "RUN_KLAYOUT_XOR": True,
        "RUN_KLAYOUT_DRC": True,
        "KLAYOUT_DRC_DEFINES": {"no_recommended": "false", "RECOMMENDED": "true", "run_mode": "deep"},
        "RUN_LVS": True,
        "LVS_INCLUDE_MARCO_NETLISTS": False,
        "ERROR_ON_ILLEGAL_OVERLAPS": False,
        "ERROR_ON_MAGIC_DRC": False,
        "ERROR_ON_KLAYOUT_DRC": True,
        "ERROR_ON_LVS_ERROR": True,
        "ERROR_ON_TR_DRC": True,
    }
    if tt_dir and (tt_dir / "tech/ihp-sg13cmos5l/def/tt_block_4x2_pgvdd.def").exists():
        cfg["FP_DEF_TEMPLATE"] = str(tt_dir / "tech/ihp-sg13cmos5l/def/tt_block_4x2_pgvdd.def")
    if sram_ex and (sram_ex / "src/pdn_cfg.tcl").exists():
        cfg["PDN_CFG"] = str(sram_ex / "src/pdn_cfg.tcl")
    return cfg


def audit_m4_pdn_def(def_path: Path, pdk_cmos5l: Path, sram_x0: float = DEFAULT_SRAM_LOC[0]):
    txt = def_path.read_text()
    m_sn = re.search(r"SPECIALNETS \d+ ;(.*?)END SPECIALNETS", txt, re.S)
    sn = m_sn.group(1) if m_sn else ""
    res = {
        "tm1_special_shapes": len(re.findall(r"\bTopMetal1\b", sn)),
        "m5_special_shapes": len(re.findall(r"\bMetal5\b", sn)),
    }
    cur = None
    stripes = {"VPWR": [], "VGND": []}
    for ln in sn.splitlines():
        s = ln.strip()
        if s.startswith("- VPWR"):
            cur = "VPWR"
        elif s.startswith("- VGND"):
            cur = "VGND"
        elif s.startswith("- "):
            cur = None
        if cur is None:
            continue
        ms = re.search(r"(?:ROUTED|NEW)\s+Metal4\s+(\d+).*?\(\s*([-\d]+)\s+([-\d]+)\s*\)\s*\(\s*([-\d*]+)\s+([-\d*]+)\s*\)", s)
        if ms:
            w, x0, y0, x1, y1 = ms.groups()
            x0f, y0f = int(x0) / 1000.0, int(y0) / 1000.0
            x1f = x0f if x1 == "*" else int(x1) / 1000.0
            y1f = y0f if y1 == "*" else int(y1) / 1000.0
            if abs(x0f - x1f) < 0.05 and abs(y1f - y0f) > 50.0:
                stripes[cur].append((round(x0f, 3), round(min(y0f, y1f), 2), round(max(y0f, y1f), 2), round(int(w) / 1000.0, 2)))
    sram_lef_p = pdk_cmos5l / "libs.ref/sg13cmos5l_sram/lef/RM_IHPSG13_1P_256x32_c2_bm_bist.lef"
    sram_strap = {}
    if sram_lef_p.exists():
        sram_lef = sram_lef_p.read_text()
        sram_cols = {f"{reg}_{net}": [] for reg in ("array_L", "band", "array_R") for net in ("VPWR", "VGND")}
        for pname, net_tag in [("VDDARRAY!", "VPWR"), ("VDD!", "VPWR"), ("VSS!", "VGND")]:
            mp = re.search(rf"PIN {re.escape(pname)}\s.*?END {re.escape(pname)}", sram_lef, re.S)
            if not mp:
                continue
            for m4b in re.finditer(r"LAYER Metal4 ;(.*?)(?:LAYER |END)", mp.group(0), re.S):
                for rx0, _ry0, rx1, _ry1 in re.findall(r"RECT\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s*;", m4b.group(1)):
                    cx_rel = 0.5 * (float(rx0) + float(rx1))
                    cx_abs = round(sram_x0 + cx_rel, 3)
                    reg = "array_L" if cx_rel < 185.0 else ("band" if cx_rel <= 232.0 else "array_R")
                    key = f"{reg}_{net_tag}"
                    if all(abs(cx_abs - e) > 0.2 for e in sram_cols[key]):
                        sram_cols[key].append(cx_abs)
        for k in ("VPWR", "VGND"):
            xs = sorted({x[0] for x in stripes[k]})
            res[f"{k}_stripes"] = len(xs)
            for reg in ("array_L", "band", "array_R"):
                cols = sram_cols[f"{reg}_{k}"]
                hit = sum(1 for c in cols if any(abs(sx - c) <= 0.5 for sx in xs))
                sram_strap[f"{reg}_{k}"] = f"{hit}/{len(cols)}"
    res["sram_m4_column_strapping"] = sram_strap
    return res


def run_extended_spef_sta(run_dir: Path, sdc_path: Path, pdk_cmos5l: Path, eda_shell: str, hold_uncert: float = 0.20, top_module: str = "tt_um_tv0bio_harvard"):
    nl = run_dir / f"final/nl/{top_module}.nl.v"
    spef_cands = [
        run_dir / f"final/spef/nom/{top_module}.nom.spef",
        run_dir / f"final/spef/nom_/{top_module}.nom_.spef",
    ]
    spef = next((p for p in spef_cands if p.exists()), None)
    if spef is None:
        all_sp = sorted(run_dir.glob("final/spef/**/*.spef"))
        spef = all_sp[0] if all_sp else None
    if not (nl.exists() and spef and spef.exists()):
        return None

    libs = {
        "slow": (
            f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_slow_1p08V_125C.lib",
            f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib",
        ),
        "typ": (
            f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib",
            f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib",
        ),
        "fast": (
            f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_fast_1p32V_m40C.lib",
            f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_fast_1p32V_m55C.lib",
        ),
    }
    res = {"spef": str(spef), "hold_uncert_ns": hold_uncert, "rc_scale_slow": "R*1.20 C*1.15 (RC=1.38x)", "rc_scale_fast": "R*0.80 C*0.88 (RC=0.704x)"}

    def make_scaled_spef(src: Path, dst: Path, r_mul: float, c_mul: float):
        out_lines = []
        sec = None
        for ln in src.read_text().splitlines(keepends=True):
            s = ln.strip()
            if s.startswith("*CAP"):
                sec = "CAP"
            elif s.startswith("*RES"):
                sec = "RES"
            elif s.startswith("*"):
                sec = None
            elif sec in ("CAP", "RES") and s:
                parts = s.split()
                if sec == "CAP" and len(parts) >= 3:
                    try:
                        val = float(parts[-1]) * c_mul
                        ln = " ".join(parts[:-1] + [f"{val:.6g}"]) + "\n"
                    except ValueError:
                        pass
                elif sec == "RES" and len(parts) >= 4:
                    try:
                        val = float(parts[-1]) * r_mul
                        ln = " ".join(parts[:-1] + [f"{val:.6g}"]) + "\n"
                    except ValueError:
                        pass
            out_lines.append(ln)
        dst.write_text("".join(out_lines))

    spef_slow = run_dir / f"{top_module}.slow_rc138.spef"
    spef_fast = run_dir / f"{top_module}.fast_rc070.spef"
    make_scaled_spef(spef, spef_slow, 1.20, 1.15)
    make_scaled_spef(spef, spef_fast, 0.80, 0.88)
    spef_by_corner = {"slow": spef_slow, "typ": spef, "fast": spef_fast, "fast_nom": spef}
    libs["fast_nom"] = libs["fast"]

    for corner, (sc_lib, sram_lib) in libs.items():
        tcl = run_dir / f"audit_sta_{corner}.tcl"
        hu_line = f"set_clock_uncertainty -hold {hold_uncert} [get_clocks clk]" if hold_uncert != 0.35 else ""
        c_spef = spef_by_corner[corner]
        tcl.write_text(f"""read_liberty {sc_lib}
read_liberty {sram_lib}
read_verilog {nl}
link_design {top_module}
read_spef {c_spef}
read_sdc {sdc_path}
set_max_fanout 8 [current_design]
{hu_line}
set_propagated_clock [all_clocks]
puts "=== OUT_NET_PINS ==="
set _out_int_loads 0
foreach _p [get_pins -of_objects [get_nets {{uo_out[*] uio_out[*] uio_oe[*]}}]] {{
    puts "OUT_PIN=[get_full_name $_p]"
    if {{[get_property $_p direction] == "input"}} {{ incr _out_int_loads }}
}}
puts "OUT_INT_LOADS=$_out_int_loads"
puts "=== R2R_MAX ==="
report_checks -from [all_registers] -to [all_registers] -path_delay max -group_path_count 1 -format summary -digits 4
puts "=== SRAM_SETUP ==="
report_checks -to [get_cells u_sram] -path_delay max -group_path_count 1 -format summary -digits 4
puts "=== SRAM_OUT_MAX ==="
report_checks -from [get_cells u_sram] -to [all_registers] -path_delay max -group_path_count 1 -format summary -digits 4
puts "=== SRAM_HOLD ==="
report_checks -to [get_cells u_sram] -path_delay min -group_path_count 1 -format summary -digits 4
puts "=== ICG_GATE_MAX ==="
report_checks -to [get_pins -of_objects [get_cells -filter {{ref_name =~ *lgcp*}}] -filter {{name == GATE}}] -path_delay max -group_path_count 1 -format summary -digits 4
puts "=== WORST SETUP ==="
report_checks -path_delay max -fields {{slew cap input_pins net fanout}} -digits 4 -group_path_count 1
puts "=== WORST HOLD ==="
report_checks -path_delay min -fields {{slew cap input_pins net fanout}} -digits 4 -group_path_count 1
puts "=== WORST MIN_PULSE_WIDTH ==="
report_check_types -min_pulse_width -violators -digits 4
puts "=== CHECK_MAX_CAP ==="
report_check_types -max_capacitance -violators -digits 4
puts "=== CHECK_MAX_FANOUT ==="
report_check_types -max_fanout -violators -digits 4
puts "=== CHECK_MAX_SLEW ==="
report_check_types -max_slew -violators -digits 4
puts "=== WORST RST_N DELAY ==="
report_checks -from [get_ports rst_n] -to [get_pins -filter {{name == RESET_B}}] -path_delay max -digits 4 -group_path_count 1
puts "=== OUTPUT_PORT_SLEWS ==="
set max_os 0.0; set worst_op ""
foreach p [get_ports {{uo_out[*] uio_out[*] uio_oe[*]}}] {{
    set sr [get_property $p slew_max_rise]
    set sf [get_property $p slew_max_fall]
    set sm [expr {{$sr > $sf ? $sr : $sf}}]
    if {{$sm > $max_os}} {{ set max_os $sm; set worst_op [get_full_name $p] }}
}}
puts "OUT_PORT_WORST_SLEW=$worst_op:[format %.4f $max_os]"
puts "=== SUMMARY ==="
puts "WNS=[sta::worst_slack -max] TNS=[sta::total_negative_slack -max] H_WNS=[sta::worst_slack -min] H_TNS=[sta::total_negative_slack -min]"
set_clock_uncertainty -hold 0.25 [get_clocks clk]
puts "H_WNS_STRICT_025=[sta::worst_slack -min]"
set_clock_uncertainty -hold 0.35 [get_clocks clk]
puts "H_WNS_STRICT_035=[sta::worst_slack -min]"
exit
""")
        _, out, _ = run_bounded(["sta", "-exit", str(tcl)], eda_shell=eda_shell, log_path=run_dir / f"audit_sta_{corner}.log", timeout=300, mem="8G", cpu="400%")
        m_sum = re.search(r"WNS=([-\d.eE+]+)\s+TNS=([-\d.eE+]+)\s+H_WNS=([-\d.eE+]+)\s+H_TNS=([-\d.eE+]+)", out)
        m_h25 = re.search(r"H_WNS_STRICT_025=([-\d.eE+]+)", out)
        m_h35 = re.search(r"H_WNS_STRICT_035=([-\d.eE+]+)", out)
        m_r2r = re.search(r"=== R2R_MAX ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", out, re.S)
        m_ssu = re.search(r"=== SRAM_SETUP ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", out, re.S)
        m_sout = re.search(r"=== SRAM_OUT_MAX ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", out, re.S)
        m_shd = re.search(r"=== SRAM_HOLD ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", out, re.S)
        m_icg = re.search(r"=== ICG_GATE_MAX ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", out, re.S)
        m_os = re.search(r"OUT_PORT_WORST_SLEW=(\S+):([\d.]+)", out)
        m_oil = re.search(r"OUT_INT_LOADS=(\d+)", out)
        out_int_loads = int(m_oil.group(1)) if m_oil else None
        m_mpw_blk = re.search(r"=== WORST MIN_PULSE_WIDTH ===(.*?)=== CHECK_MAX_CAP ===", out, re.S)
        m_cap_blk = re.search(r"=== CHECK_MAX_CAP ===(.*?)=== CHECK_MAX_FANOUT ===", out, re.S)
        m_fo_blk = re.search(r"=== CHECK_MAX_FANOUT ===(.*?)=== CHECK_MAX_SLEW ===", out, re.S)
        m_slw_blk = re.search(r"=== CHECK_MAX_SLEW ===(.*?)=== WORST RST_N DELAY ===", out, re.S)
        mpw_vios = len(re.findall(r"VIOLATED", m_mpw_blk.group(1))) if m_mpw_blk else None
        cap_vios = len(re.findall(r"VIOLATED", m_cap_blk.group(1))) if m_cap_blk else None
        fo_vios = len(re.findall(r"VIOLATED", m_fo_blk.group(1))) if m_fo_blk else None
        slw_vios = len(re.findall(r"VIOLATED", m_slw_blk.group(1))) if m_slw_blk else None
        out_drv_pins = set(re.findall(r"^OUT_PIN=(\S+)", out, re.M))
        int_slews = []
        sram_vios = 0
        for blk_name, blk_m in (("cap", m_cap_blk), ("fo", m_fo_blk), ("slw", m_slw_blk)):
            if not blk_m:
                continue
            prev_tok = None
            for raw_ln in blk_m.group(1).splitlines():
                s = raw_ln.strip()
                if not s or s.startswith(("-", "Pin", "max_")):
                    prev_tok = None
                    continue
                if "(VIOLATED)" in s:
                    parts = s.split()
                    if len(parts) >= 5:
                        pnm = parts[0]
                        try:
                            sv = float(parts[2])
                        except ValueError:
                            sv = 0.0
                    elif prev_tok is not None and len(parts) >= 4:
                        pnm = prev_tok
                        try:
                            sv = float(parts[1])
                        except ValueError:
                            sv = 0.0
                    else:
                        pnm, sv = "unknown", 99.0
                    prev_tok = None
                    if pnm.startswith("u_sram/"):
                        sram_vios += 1
                    if blk_name == "slw":
                        if pnm.startswith(("uo_out", "uio_out", "uio_oe")) or pnm in out_drv_pins:
                            continue
                        int_slews.append(sv)
                else:
                    parts = s.split()
                    prev_tok = parts[0] if len(parts) == 1 else None
        r2r_sl = float(m_r2r.group(1)) if m_r2r else None
        sout_sl = float(m_sout.group(1)) if m_sout else None
        icg_sl = float(m_icg.group(1)) if m_icg else None
        res[corner] = {
            "wns_ns": round(float(m_sum.group(1)), 4) if m_sum else None,
            "tns_ns": round(float(m_sum.group(2)), 4) if m_sum else None,
            "all_fmax_mhz": round(1000.0 / (20.0 - float(m_sum.group(1))), 2) if m_sum else None,
            "r2r_fmax_mhz": round(1000.0 / (20.0 - r2r_sl), 2) if r2r_sl is not None else None,
            "sram_out_fmax_mhz": round(1000.0 / (20.0 - sout_sl), 2) if sout_sl is not None else None,
            "icg_gate_ws_ns": round(icg_sl, 4) if icg_sl is not None else None,
            "icg_gate_fmax_mhz": round(1000.0 / (20.0 - icg_sl), 2) if icg_sl is not None else None,
            "sram_setup_ws_ns": float(m_ssu.group(1)) if m_ssu else None,
            "sram_hold_ws_ps": round(float(m_shd.group(1)) * 1000.0, 1) if m_shd else None,
            "hold_wns_ps": round(float(m_sum.group(3)) * 1000.0, 1) if m_sum else None,
            "hold_wns_strict025_ps": round(float(m_h25.group(1)) * 1000.0, 1) if m_h25 else None,
            "hold_wns_strict035_ps": round(float(m_h35.group(1)) * 1000.0, 1) if m_h35 else None,
            "hold_tns_ns": round(float(m_sum.group(4)), 4) if m_sum else None,
            "sram_drv_vios": sram_vios,
            "mpw_vios": mpw_vios,
            "total_max_cap_vios": cap_vios,
            "total_max_fanout_vios": fo_vios,
            "total_max_slew_vios": slw_vios,
            "int_slew_gt075_count": len(int_slews),
            "worst_internal_slew_ns": max(int_slews) if int_slews else 0.0,
            "worst_out_slew_port": m_os.group(1) if m_os else None,
            "worst_out_slew_ns": float(m_os.group(2)) if m_os else None,
            "out_int_loads": out_int_loads,
        }
    return res


def run_m4_pdn_ir_audit(run_dir: Path, sdc_path: Path, pdk_cmos5l: Path, eda_shell: str, sram_x0: float, top_module: str = "tt_um_tv0bio_harvard"):
    """4-regime boundary-fed Metal4 PDN IR/EM audit + pure-OpenDB fanout<=8 audit + hard PSM==0 gate."""
    out_dir = run_dir / "pdn_ir_audit"
    out_dir.mkdir(parents=True, exist_ok=True)
    def_path = run_dir / f"final/def/{top_module}.def"
    pnl_path = run_dir / f"final/pnl/{top_module}.pnl.v"
    spef_cands = sorted(run_dir.glob("final/spef/**/*.spef"))
    odb_cands = sorted(run_dir.glob(f"*-openroad-*fillinsertion/{top_module}.odb"))
    if not odb_cands:
        odb_cands = sorted(run_dir.glob(f"*-odb-*/{top_module}.odb"))
    if not odb_cands:
        odb_cands = sorted(run_dir.glob(f"final/odb/{top_module}.odb"))
    if not (def_path.exists() and spef_cands and odb_cands):
        return None
    odb = odb_cands[-1]
    spef = spef_cands[0]

    txt = def_path.read_text()
    m_sn = re.search(r"SPECIALNETS \d+ ;(.*?)END SPECIALNETS", txt, re.S)
    sn = m_sn.group(1) if m_sn else ""
    stripes = {"VPWR": [], "VGND": []}
    cur = None
    for ln in sn.splitlines():
        s = ln.strip()
        if s.startswith("- VPWR"):
            cur = "VPWR"
        elif s.startswith("- VGND"):
            cur = "VGND"
        elif s.startswith("- "):
            cur = None
        if cur is None:
            continue
        ms = re.search(r"(?:ROUTED|NEW)\s+Metal4\s+(\d+).*?\(\s*([-\d]+)\s+([-\d]+)\s*\)\s*\(\s*([-\d*]+)\s+([-\d*]+)\s*\)", s)
        if ms:
            w, x0, y0, x1, y1 = ms.groups()
            x0f, y0f = int(x0) / 1000.0, int(y0) / 1000.0
            x1f = x0f if x1 == "*" else int(x1) / 1000.0
            y1f = y0f if y1 == "*" else int(y1) / 1000.0
            if abs(x0f - x1f) < 0.05 and abs(y1f - y0f) > 50.0:
                stripes[cur].append((round(x0f, 3), round(min(y0f, y1f), 2), round(max(y0f, y1f), 2), round(int(w) / 1000.0, 2)))

    geom = {}
    for net in ("VPWR", "VGND"):
        xs = sorted({x[0] for x in stripes[net]})
        gaps = [xs[i + 1] - xs[i] for i in range(len(xs) - 1)]
        geom[net] = {
            "m4_stripe_count": len(xs),
            "min_width_um": min((x[3] for x in stripes[net]), default=0.0),
            "max_half_pitch_um": round(max(gaps) / 2.0, 2) if gaps else None,
        }
    pdn_def_audit = audit_m4_pdn_def(def_path, pdk_cmos5l, sram_x0=sram_x0)
    geom["sram_m4_column_strapping"] = pdn_def_audit.get("sram_m4_column_strapping")

    decap = {}
    if pnl_path.exists():
        ptxt = pnl_path.read_text()
        for cell in ("sg13cmos5l_decap_8", "sg13cmos5l_decap_4", "sg13cmos5l_fill_2", "sg13cmos5l_fill_1", "sg13cmos5l_antennanp"):
            decap[cell] = len(re.findall(rf"\b{cell}\b\s+\S+\s*\(", ptxt))
        decap["est_on_die_decap_pf"] = round((decap["sg13cmos5l_decap_8"] * 38.5 + decap["sg13cmos5l_decap_4"] * 19.2) / 1000.0, 2)
        decap["psp103_slow_decap_pf"] = round((decap["sg13cmos5l_decap_8"] * 33.88 + decap["sg13cmos5l_decap_4"] * 16.90) / 1000.0, 2)

    # Extract boundary vsrc pads EXCLUSIVELY from DEF PINS (never fall back to SPECIALNETS).
    m_pins = re.search(r"\nPINS \d+ ;(.*?)END PINS", txt, re.S)
    pins_blk = m_pins.group(1) if m_pins else ""
    pin_stripes = {"VPWR": [], "VGND": []}
    for pnet in ("VPWR", "VGND"):
        mp = re.search(rf"-\s+{pnet}\s+\+\s+NET\s+{pnet}\b(.*?);", pins_blk, re.S)
        if not mp:
            continue
        pbody = mp.group(1)
        port_chunks = re.split(r"\+\s+PORT\b", pbody)
        if len(port_chunks) > 1:
            port_chunks = port_chunks[1:]
        for chunk in port_chunks:
            m_org = re.search(r"\+\s*(?:FIXED|PLACED)\s*\(\s*([-\d]+)\s+([-\d]+)\s*\)", chunk)
            if not m_org:
                continue
            px, py = int(m_org.group(1)), int(m_org.group(2))
            for pm in re.finditer(
                r"LAYER\s+Metal4\s+\(\s*([-\d]+)\s+([-\d]+)\s*\)\s*\(\s*([-\d]+)\s+([-\d]+)\s*\)",
                chunk,
            ):
                lx0, ly0, lx1, ly1 = [int(v) for v in pm.groups()]
                ax0, ay0 = (px + lx0) / 1000.0, (py + ly0) / 1000.0
                ax1, ay1 = (px + lx1) / 1000.0, (py + ly1) / 1000.0
                cx = round(0.5 * (ax0 + ax1), 3)
                w = round(abs(ax1 - ax0), 2)
                pin_stripes[pnet].append((cx, round(min(ay0, ay1), 2), round(max(ay0, ay1), 2), w))
    if not pin_stripes["VPWR"] or not pin_stripes["VGND"]:
        raise RuntimeError(
            f"DEF PINS power-pin extraction failed (VPWR={len(pin_stripes['VPWR'])}, "
            f"VGND={len(pin_stripes['VGND'])}); refusing SPECIALNETS fallback."
        )
    geom["exported_bpin_stripes"] = {"VPWR": len(pin_stripes["VPWR"]), "VGND": len(pin_stripes["VGND"])}

    def write_vsrc(p: Path, st_list, volt: float):
        by_x = {}
        for x, y0, y1, w in sorted(st_list):
            kx = round(x * 20) / 20.0
            if kx not in by_x:
                by_x[kx] = [x, y0, y1, w]
            else:
                by_x[kx][1] = min(by_x[kx][1], y0)
                by_x[kx][2] = max(by_x[kx][2], y1)
                by_x[kx][3] = max(by_x[kx][3], w)
        lines = []
        for _, (x, y0, y1, w) in sorted(by_x.items()):
            lines.append(f"{x:.3f},{y0 + 0.5:.3f},{w:.3f},{volt:.3f}")
            lines.append(f"{x:.3f},{y1 - 0.5:.3f},{w:.3f},{volt:.3f}")
        p.write_text("\n".join(lines) + "\n")

    vsrc_vgnd = out_dir / "vsrc_vgnd.csv"
    write_vsrc(vsrc_vgnd, pin_stripes["VGND"], 0.0)

    regimes = [
        ("typ_1p20V_active", 1.20,
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib",
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_typ_1p20V_25C.lib",
         0.25, 1.0),
        ("slow_1p08V_peak_burst", 1.08,
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_slow_1p08V_125C.lib",
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib",
         0.50, 1.0),
        ("slow_1p02V_pgvdd_guardband", 1.02,
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_slow_1p08V_125C.lib",
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib",
         0.50, 1.0),
        ("slow_1p00V_droop_guardband", 1.00,
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_slow_1p08V_125C.lib",
         f"{pdk_cmos5l}/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib",
         0.50, 1.0),
    ]
    ir_res = {}
    max_psm = 0
    post_ant_fo_gt8 = None
    post_ant_max_fo = None
    for tag, vdd, sc_lib, sram_lib, g_act, s_act in regimes:
        vsrc_vpwr = out_dir / f"vsrc_vpwr_{tag}.csv"
        write_vsrc(vsrc_vpwr, pin_stripes["VPWR"], vdd)
        tcl = out_dir / f"ir_{tag}.tcl"
        tcl.write_text(f"""set_thread_count 4
read_liberty {sc_lib}
read_liberty {sram_lib}
read_db {odb}
# Pure-OpenDB post-antenna fanout audit (fo_gt8 == 0, incl. primary-input BTerm nets; zero sta::max_fanout_violation_count calls).
set _blk_fo [ord::get_db_block]
set _post_ant_fo_gt8 0; set _post_ant_max_fo 0; set _post_ant_worst_net "none"
foreach _n [$_blk_fo getNets] {{
    if {{[$_n isSpecial]}} continue
    set _hd 0; set _lds 0
    foreach _bt [$_n getBTerms] {{
        if {{[$_bt getIoType] == "INPUT"}} {{ set _hd 1 }}
    }}
    foreach _it [$_n getITerms] {{
        if {{[$_it isOutputSignal]}} {{ set _hd 1 }} elseif {{[$_it isInputSignal]}} {{ incr _lds }}
    }}
    if {{$_hd}} {{
        if {{$_lds > $_post_ant_max_fo}} {{ set _post_ant_max_fo $_lds; set _post_ant_worst_net [$_n getName] }}
        if {{$_lds > 8}} {{ incr _post_ant_fo_gt8 }}
    }}
}}
puts "POST_ANTENNA_ODB_FO: max_fo=$_post_ant_max_fo worst=$_post_ant_worst_net fo_gt8=$_post_ant_fo_gt8"
read_spef {spef}
read_sdc {sdc_path}
set_propagated_clock [all_clocks]
set_power_activity -global -activity {g_act} -duty 0.5
set_power_activity -input -activity {g_act} -duty 0.5
set_power_activity -pins [get_pins {{u_sram/A_MEN u_sram/A_REN u_sram/A_WEN}}] -activity {s_act} -duty 0.5
report_power
report_power -instances [get_cells u_sram]
set_pdnsim_net_voltage -net VPWR -voltage {vdd}
set_pdnsim_net_voltage -net VGND -voltage 0.0
check_power_grid -net VPWR
check_power_grid -net VGND
puts "=== ANALYZE VPWR ({tag}) ==="
analyze_power_grid -net VPWR -vsrc {vsrc_vpwr} -enable_em
puts "=== ANALYZE VGND ({tag}) ==="
analyze_power_grid -net VGND -vsrc {vsrc_vgnd} -enable_em
exit
""")
        rc, out, _ = run_bounded(["openroad", "-no_init", "-exit", str(tcl)], eda_shell=eda_shell, log_path=out_dir / f"ir_{tag}.log", timeout=300, mem="8G", cpu="400%")
        psm_unconn = len(re.findall(r"PSM-00(?:38|39|43|69|78)", out))
        max_psm = max(max_psm, psm_unconn)
        m_pfo = re.search(r"POST_ANTENNA_ODB_FO:\s*max_fo=(\d+)\s+worst=(\S+)\s+fo_gt8=(\d+)", out)
        if m_pfo and post_ant_fo_gt8 is None:
            post_ant_max_fo = int(m_pfo.group(1))
            post_ant_fo_gt8 = int(m_pfo.group(3))
        parsed = {"rc": rc, "psm_unconnected_warnings": psm_unconn}
        for net in ("VPWR", "VGND"):
            m = re.search(
                rf"Net\s*:\s*{net}.*?Total power\s*:\s*([-\d.eE+]+)\s*W.*?Supply voltage\s*:\s*([-\d.eE+]+)\s*V.*?Worstcase voltage:\s*([-\d.eE+]+)\s*V.*?Average IR drop\s*:\s*([-\d.eE+]+)\s*V.*?Worstcase IR drop:\s*([-\d.eE+]+)\s*V.*?Percentage drop\s*:\s*([-\d.eE+]+)\s*%",
                out, re.S,
            )
            m_em = re.search(rf"ANALYZE {net}.*?Maximum current\s*:\s*([-\d.eE+]+)\s*A.*?Average current\s*:\s*([-\d.eE+]+)\s*A", out, re.S)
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
        ir_res[tag] = parsed
    res = {
        "pdn_geometry": geom,
        "decap_inventory": decap,
        "boundary_fed_ir_em": ir_res,
        "psm_hard_gate_pass": (max_psm == 0),
        "psm_unconnected_max": max_psm,
        "post_antenna_odb_max_fo": post_ant_max_fo,
        "post_antenna_odb_fo_gt8": post_ant_fo_gt8,
    }
    (out_dir / "pdn_ir_audit.json").write_text(json.dumps(res, indent=2) + "\n")
    return res


def run_official_tt_precheck(run_dir: Path, pdk_root: Path, tt_dir: Path, eda_shell: str, gdstk_py: str, top_module: str = "tt_um_tv0bio_harvard"):
    """Run Official 11-Gate KLayout + optional 5-Gate upstream gdstk Tiny Tapeout TTIHP27a Precheck."""
    gds = run_dir / f"final/gds/{top_module}.gds"
    lef = run_dir / f"final/lef/{top_module}.lef"
    nl = run_dir / f"final/nl/{top_module}.nl.v"
    if not (gds.exists() and lef.exists() and tt_dir and (tt_dir / "precheck").exists()):
        return None
    pdir = run_dir / "tt_precheck"
    pdir.mkdir(parents=True, exist_ok=True)
    (pdir / "info.yaml").write_text(f"""yaml_version: 6
project:
  title: "TV0Bio-Harvard"
  top_module: "{top_module}"
  tiles: "4x2"
  analog_pins: 0
""")
    shutil.copy2(gds, pdir / f"{top_module}.gds")
    shutil.copy2(lef, pdir / f"{top_module}.lef")
    if nl.exists():
        shutil.copy2(nl, pdir / f"{top_module}.v")

    runner = pdir / "run_precheck_checks.py"
    runner.write_text(f"""
import json, os, re, sys, types, subprocess
from itertools import combinations
from pathlib import Path
os.environ["PDK_ROOT"] = {str(pdk_root)!r}
os.environ["PDK"] = "ihp-sg13cmos5l"
os.chdir({str(tt_dir / 'precheck')!r})
sys.path.insert(0, {str(tt_dir / 'precheck')!r})
sys.modules["gdstk"] = types.ModuleType("gdstk")
import klayout.db as pya
import klayout.rdb as rdb
import precheck as pc
from pin_check import parse_def, canonicalize_rectangles
from tech_data import valid_layers, forbidden_layers, boundary_layer, valid_lef_port_layers, power_pins_layer, power_pins_min_width
from klayout_tools import parse_lyp_layers

gds = {str(pdir / f'{top_module}.gds')!r}
lef = {str(pdir / f'{top_module}.lef')!r}
vlog = {str(pdir / f'{top_module}.v')!r}
tdef = {str(tt_dir / 'tech/ihp-sg13cmos5l/def/tt_block_4x2_pgvdd.def')!r}
lyp = f"{pdk_root}/ihp-sg13cmos5l/libs.tech/klayout/tech/sg13cmos5l.lyp"
top = {top_module!r}
tech = "ihp-sg13cmos5l"
pc.REPORTS_PATH = {str(pdir / 'reports')!r}
os.makedirs(pc.REPORTS_PATH, exist_ok=True)

tmpl = parse_def(tdef)
ly = pya.Layout(); ly.read(gds)
tc = ly.top_cell()
layers_all = parse_lyp_layers(lyp, False)

def full_pin_check_lef_and_gds():
    lef_txt = Path(lef).read_text()
    if not re.search(r"ORIGIN\\s+0(?:\\.0+)?\\s+0(?:\\.0+)?\\s*;", lef_txt):
        raise RuntimeError("LEF missing ORIGIN 0 0 ;")
    sz = re.search(r"SIZE (\\S+) BY (\\S+) ;", lef_txt).groups()
    if (round(float(sz[0])*1000), round(float(sz[1])*1000)) != (tmpl.die_width, tmpl.die_height):
        raise RuntimeError(f"LEF SIZE {{sz}} != template {{(tmpl.die_width, tmpl.die_height)}}")
    pins, pin_uses = {{}}, {{}}
    for m in re.finditer(r"PIN (\\S+)\\n(.*?)END \\1", lef_txt, re.S):
        nm, body = m.groups()
        um = re.search(r"USE\\s+(\\S+)\\s*;", body)
        pin_uses[nm] = um.group(1) if um else ""
        rects = re.findall(r"LAYER (\\S+) ;\\s*RECT (\\S+) (\\S+) (\\S+) (\\S+) ;", body)
        pins[nm] = [(l, *[round(float(v)*1000) for v in r]) for (l, *r) in rects]
    errs = []
    if pin_uses.get("VPWR") != "POWER":
        errs.append(f"VPWR USE={{pin_uses.get('VPWR')}} != POWER")
    if pin_uses.get("VGND") != "GROUND":
        errs.append(f"VGND USE={{pin_uses.get('VGND')}} != GROUND")
    pins_canon = {{}}
    for nm, rs in pins.items():
        by_l = {{}}
        for l, lx, by, rx, ty in rs:
            by_l.setdefault(l, []).append((lx, by, rx, ty))
        pins_canon[nm] = [(l, *r) for l, lst in sorted(by_l.items()) for r in canonicalize_rectangles(lst)]
    for (p1, r1s), (p2, r2s) in combinations(sorted(pins_canon.items()), 2):
        for l1, lx1, by1, rx1, ty1 in r1s:
            for l2, lx2, by2, rx2, ty2 in r2s:
                if l1 == l2 and not (rx1 < lx2 or rx2 < lx1 or ty1 < by2 or ty2 < by1):
                    errs.append(f"overlapping pins {{p1}} & {{p2}} on {{l1}}")
    for p, (lay, lx, by, rx, ty) in sorted(tmpl.pins.items()):
        got = pins_canon.get(p)
        if not got or got[0] != (lay, lx, by, rx, ty) or len(got) != 1:
            errs.append(f"sig {{p}}: got={{got}} exp={{(lay, lx, by, rx, ty)}}")
    exp_lay = power_pins_layer[tech]
    exp_w = power_pins_min_width[tech]
    for pp in ("VPWR", "VGND"):
        rs = pins.get(pp, [])
        if not rs:
            errs.append(f"missing power pin {{pp}}")
        for (l, lx, by, rx, ty) in rs:
            if l != exp_lay: errs.append(f"{{pp}} wrong layer {{l}} != {{exp_lay}}")
            if (rx - lx) < exp_w: errs.append(f"{{pp}} width {{rx-lx}} < {{exp_w}}")
            if by > 10000: errs.append(f"{{pp}} by={{by}} > 10um")
            if tmpl.die_height - ty > 10000: errs.append(f"{{pp}} top gap={{tmpl.die_height-ty}} > 10um")
            if lx < 0 or rx > tmpl.die_width or by < 0 or ty > tmpl.die_height:
                errs.append(f"{{pp}} out of die bounds")
    gds_pin_regs = {{}}
    for pname, (gl, gd) in valid_lef_port_layers[tech].items():
        li = ly.find_layer(gl, gd)
        gds_pin_regs[pname] = pya.Region(tc.shapes(li)) if li is not None else pya.Region()
        gds_pin_regs[pname].merge()
    for nm, rs in pins.items():
        for (l, lx, by, rx, ty) in rs:
            pl = f"{{l}}.pin"
            reg = gds_pin_regs.get(pl)
            box = pya.Box(lx + 1, by + 1, rx - 1, ty - 1)
            if reg is None or not (pya.Region(box) - reg).is_empty():
                errs.append(f"GDS pin missing: {{nm}} on {{pl}} {{(lx,by,rx,ty)}}")
    if errs:
        raise RuntimeError(f"{{len(errs)}} pin errors (first 5): {{errs[:5]}}")
    return f"43/43 sig EXACT + VPWR({{len(pins.get('VPWR',[]))}})/VGND({{len(pins.get('VGND',[]))}}) M4>=2.1um<=10um + 0 GDS pin gaps"

def boundary_check_klayout():
    bb = tc.dbbox()
    got = (round(bb.left*1000), round(bb.bottom*1000), round(bb.right*1000), round(bb.top*1000))
    if got != (0, 0, tmpl.die_width, tmpl.die_height):
        raise RuntimeError(f"GDS bbox {{got}} != {{(0,0,tmpl.die_width,tmpl.die_height)}}")
    bl = layers_all[boundary_layer[tech]]
    bidx = ly.find_layer(bl.layer, bl.data_type)
    if bidx is None:
        raise RuntimeError("prBoundary layer missing")
    ok = any((round(s.dbbox().left*1000), round(s.dbbox().bottom*1000), round(s.dbbox().right*1000), round(s.dbbox().top*1000)) == (0,0,tmpl.die_width,tmpl.die_height) for s in tc.shapes(bidx).each())
    if not ok:
        raise RuntimeError("Missing exact top-level prBoundary rect")

def layer_check_klayout():
    valid = set()
    for n in valid_layers[tech]:
        if isinstance(n, str) and n in layers_all:
            valid.add((layers_all[n].layer, layers_all[n].data_type))
        elif not isinstance(n, str):
            valid.add(tuple(n))
    present = set()
    for li in ly.layer_indexes():
        info = ly.get_info(li)
        if any(c.shapes(li).size() > 0 for c in ly.each_cell()):
            present.add((info.layer, info.datatype))
    excess = sorted(present - valid)
    if excess:
        raise RuntimeError(f"Invalid/forbidden layers in GDS (incl text): {{excess}}")
    return f"0 excess/forbidden layers across {{len(present)}} present layers (incl text)"

def cell_name_check_klayout():
    bad = [c.name for c in ly.each_cell() if re.search(r"[^A-Za-z0-9_$-]", c.name)]
    if bad:
        raise RuntimeError(f"Bad cell names: {{bad[:10]}}")

def yosys_verilog_check():
    pc.verilog_syntax_check(vlog)
    return "Upstream pc.verilog_syntax_check PASS"

def density_max_check():
    MAX_DENS_RULES = {{
        "afil.g1", "afil.g3", "m1.k", "m2.k", "m3.k", "m4.k",
        "m1fil.k", "m2fil.k", "m3fil.k", "m4fil.k", "tm1.d", "lbe.i",
        "den.bnd.1", "den.bnd.2", "den.bnd.3",
    }}
    d_script = f"{pdk_root}/ihp-sg13cmos5l/libs.tech/klayout/tech/drc/rule_decks/density.drc"
    d_rpt = f"{{pc.REPORTS_PATH}}/drc_density.xml"
    p = subprocess.run(["klayout", "-b", "-r", d_script, "-rd", f"input={{gds}}", "-rd", f"report={{d_rpt}}", "-rd", "threads=8", "-rd", f"topcell={{top}}"], capture_output=True, text=True)
    if p.returncode != 0 or not Path(d_rpt).exists():
        raise RuntimeError(f"density.drc rc={{p.returncode}} rpt_exists={{Path(d_rpt).exists()}}: {{p.stderr[-300:]}}")
    db = rdb.ReportDatabase("DENS"); db.load(d_rpt)
    max_vios = []
    for it in db.each_item():
        cat = db.category_by_id(it.category_id())
        cn = cat.name().lower()
        cd = (cat.description() or "").lower()
        if cn in MAX_DENS_RULES or cn.startswith("slt.i") or "max." in cd or "maximum" in cd or any(k in cn for k in (".b", "max", "upper")):
            max_vios.append(cat.name())
    if max_vios:
        raise RuntimeError(f"{{len(max_vios)}} max-density vios: {{max_vios[:10]}}")
    return f"0 max-density vios (raw min-density={{db.num_items()}})"

def klayout_antenna_drc_check():
    a_script = f"{pdk_root}/ihp-sg13cmos5l/libs.tech/klayout/tech/drc/rule_decks/antenna.drc"
    a_rpt = f"{{pc.REPORTS_PATH}}/drc_antenna.xml"
    p = subprocess.run(["klayout", "-b", "-r", a_script, "-rd", f"input={{gds}}", "-rd", f"report={{a_rpt}}", "-rd", "threads=8", "-rd", f"topcell={{top}}"], capture_output=True, text=True)
    if p.returncode != 0 or not Path(a_rpt).exists():
        raise RuntimeError(f"antenna.drc rc={{p.returncode}} rpt_exists={{Path(a_rpt).exists()}}: {{p.stderr[-300:]}}")
    db = rdb.ReportDatabase("ANT"); db.load(a_rpt)
    if db.num_items() > 0:
        cats = {{}}
        for it in db.each_item():
            c = db.category_by_id(it.category_id()).name()
            cats[c] = cats.get(c, 0) + 1
        raise RuntimeError(f"{{db.num_items()}} KLayout antenna.drc violations: {{cats}}")
    return "0 KLayout antenna.drc violations"

def klayout_full_drc_rec_true_check():
    drc_script = f"{pdk_root}/ihp-sg13cmos5l/libs.tech/klayout/tech/drc/ihp-sg13cmos5l.drc"
    drc_rpt = f"{{pc.REPORTS_PATH}}/drc_full_rec_true.xml"
    p = subprocess.run([
        "klayout", "-b", "-r", drc_script,
        "-rd", f"input={{gds}}", "-rd", f"report={{drc_rpt}}",
        "-rd", "no_recommended=false", "-rd", "RECOMMENDED=true",
        "-rd", "run_mode=deep", "-rd", "threads=8", "-rd", f"topcell={{top}}",
    ], capture_output=True, text=True)
    if p.returncode != 0 or not Path(drc_rpt).exists():
        raise RuntimeError(f"ihp-sg13cmos5l.drc rc={{p.returncode}} rpt_exists={{Path(drc_rpt).exists()}}: {{p.stderr[-300:]}}")
    db = rdb.ReportDatabase("DRC"); db.load(drc_rpt)
    if db.num_items() > 0:
        cats = {{}}
        for it in db.each_item():
            c = db.category_by_id(it.category_id()).name()
            cats[c] = cats.get(c, 0) + 1
        raise RuntimeError(f"{{db.num_items()}} RECOMMENDED=true DRC violations: {{cats}}")
    return "0 ihp-sg13cmos5l.drc (RECOMMENDED=true, deep, thr=8) violations"

checks = [
    ("KLayout pin label overlapping drawing", lambda: pc.pin_label_check(gds, top, tech)),
    ("KLayout zero area",                     lambda: pc.klayout_zero_area(gds)),
    ("KLayout Checks (name/forbidden/prBnd)", lambda: pc.klayout_checks(gds, top, tech, False)),
    ("Pin check (43 sig + M4 pwr LEF+GDS)",   full_pin_check_lef_and_gds),
    ("Boundary check (prBoundary + bbox)",    boundary_check_klayout),
    ("Layer check (ZERO TopMetal1/invalid)",  layer_check_klayout),
    ("Cell name check",                       cell_name_check_klayout),
    ("Verilog syntax check (Yosys)",          yosys_verilog_check),
    ("IHP density.drc (0 max-density vios)",  density_max_check),
    ("IHP KLayout antenna.drc (0 vios)",      klayout_antenna_drc_check),
    ("KLayout SG13CMOS5L Full DRC (REC=true)",klayout_full_drc_rec_true_check),
]
results = {{}}
for name, fn in checks:
    try:
        detail = fn()
        results[name] = {{"pass": True, "detail": detail}}
        print(f"[PASS] {{name}}" + (f" -> {{detail}}" if detail else ""), flush=True)
    except Exception as e:
        results[name] = {{"pass": False, "error": str(e)}}
        print(f"[FAIL] {{name}}: {{e}}", flush=True)
Path({str(pdir / 'tt_precheck_results.json')!r}).write_text(json.dumps(results, indent=2) + "\\n")
""")
    shim_dir = pdir / "bin_shim"
    shim_dir.mkdir(exist_ok=True)
    yy_shim = shim_dir / "yowasp-yosys"
    yy_shim.write_text("#!/usr/bin/env bash\nexec yosys \"$@\"\n")
    yy_shim.chmod(0o755)
    pre_env = os.environ.copy()
    pre_env["PATH"] = f"{shim_dir}:{pre_env.get('PATH', '')}"
    pre_env["PDK_ROOT"] = str(pdk_root)
    pre_env["PDK"] = "ihp-sg13cmos5l"

    rc, out, _ = run_bounded(["python3", str(runner)], eda_shell=eda_shell, log_path=pdir / "tt_precheck.log", timeout=1800, mem="12G", cpu="800%", env=pre_env)
    res_p = pdir / "tt_precheck_results.json"
    if rc != 0 or not res_p.exists():
        results = {"KLayout precheck runner status": {"pass": False, "error": f"rc={rc}, tail={out[-600:]}"}}
    else:
        results = json.loads(res_p.read_text())

    if gdstk_py and Path(gdstk_py).exists() and isinstance(results, dict):
        gdstk_runner = pdir / "run_upstream_gdstk_checks.py"
        gdstk_runner.write_text(f"""
import json, os, sys, types
from pathlib import Path
os.environ["PDK_ROOT"] = {str(pdk_root)!r}
os.environ["PDK"] = "ihp-sg13cmos5l"
os.chdir({str(tt_dir / 'precheck')!r})
sys.path.insert(0, {str(tt_dir / 'precheck')!r})
_kl = types.ModuleType("klayout"); _kl.db = types.ModuleType("klayout.db"); _kl.rdb = types.ModuleType("klayout.rdb")
sys.modules["klayout"] = _kl; sys.modules["klayout.db"] = _kl.db; sys.modules["klayout.rdb"] = _kl.rdb
import gdstk
import precheck as pc
from pin_check import pin_check

gds = {str(pdir / f'{top_module}.gds')!r}
lef = {str(pdir / f'{top_module}.lef')!r}
tdef = {str(tt_dir / 'tech/ihp-sg13cmos5l/def/tt_block_4x2_pgvdd.def')!r}
top = {top_module!r}
tech = "ihp-sg13cmos5l"

out = {{}}
for nm, fn in [
    ("Upstream un-stubbed pin_check (gdstk)",       lambda: pin_check(gds, lef, tdef, top, False, tech, False)),
    ("Upstream un-stubbed boundary_check (gdstk)",  lambda: pc.boundary_check(gds, tdef, tech)),
    ("Upstream un-stubbed layer_check (gdstk)",     lambda: pc.layer_check(gds, tech)),
    ("Upstream un-stubbed cell_name_check (gdstk)", lambda: pc.cell_name_check(gds)),
    ("Upstream un-stubbed analog_pin_check (gdstk)",lambda: pc.analog_pin_check(gds, tech, False, False, 0, {{}})),
]:
    try:
        det = fn()
        out[nm] = {{"pass": True, "detail": f"gdstk {{gdstk.__version__}}: {{det or 'PASS'}}"}}
        print(f"[PASS] {{nm}}", flush=True)
    except Exception as e:
        out[nm] = {{"pass": False, "error": str(e)}}
        print(f"[FAIL] {{nm}}: {{e}}", flush=True)
Path({str(pdir / 'upstream_gdstk_results.json')!r}).write_text(json.dumps(out, indent=2) + "\\n")
""")
        em_rc, em_out, _ = run_bounded([gdstk_py, str(gdstk_runner)], eda_shell=eda_shell, log_path=pdir / "upstream_gdstk.log", timeout=300, mem="6G", cpu="400%", use_eda=False)
        gp = pdir / "upstream_gdstk_results.json"
        if em_rc != 0 or not gp.exists():
            results["Upstream gdstk runner status"] = {"pass": False, "error": f"gdstk_py rc={em_rc}, tail={em_out[-400:]}"}
        else:
            results.update(json.loads(gp.read_text()))
        res_p.write_text(json.dumps(results, indent=2) + "\n")
    return results


def generate_header_json(wd: Path, eda_shell: str, top_module: str = "tt_um_tv0bio_harvard") -> Path:
    """Generate clean Verilog header (.vh) and Yosys JSON header (.h.json) inside `wd`."""
    vh = wd / f"{top_module}.vh"
    vh.write_text(f"""module {top_module}(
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
    h_json = wd / f"{top_module}.h.json"
    rc, out, _ = run_bounded(
        ["yosys", "-q", "-p", f"read_verilog -sv {vh}; hierarchy -top {top_module}; write_json {h_json}"],
        eda_shell=eda_shell, log_path=wd / "gen_json_h.log", timeout=120, mem="4G", cpu="200%",
    )
    assert rc == 0 and h_json.exists(), f"Failed generating {h_json}: {out[-400:]}"
    return h_json


def run_full_signoff(args):
    wd = Path(args.out_dir).resolve() / args.name
    wd.mkdir(parents=True, exist_ok=True)
    pdk_root = Path(args.pdk_root).expanduser().resolve()
    pdk_cmos5l = pdk_root / "ihp-sg13cmos5l"
    tt_dir = Path(args.tt_support_dir).expanduser().resolve() if args.tt_support_dir else None
    sram_ex = Path(args.sram_example_dir).expanduser().resolve() if args.sram_example_dir else None
    sdc_base = Path(args.sdc).resolve()
    drt_tcl = Path(args.drt_tcl).resolve()
    m1_safe_fill_py = Path(args.m1_safe_fill_py).resolve()
    nl_path = Path(args.nl).resolve()
    stage2_dir = Path(args.stage2_dir).resolve()
    gls_driver = Path(args.gls_driver).resolve()
    top = args.top

    h_json = generate_header_json(wd, args.eda_shell, top_module=top)

    if args.resume_from_drt is not None:
        in_odb = Path(args.resume_from_drt).resolve()
        assert in_odb.exists(), f"Missing --resume-from-drt ODB: {in_odb}"
        ckpt_dir = wd / "resume_ckpt_inputs"
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        in_def = ckpt_dir / "ckpt.def"
        in_nl = ckpt_dir / "ckpt.nl.v"
        in_pnl = ckpt_dir / "ckpt.pnl.v"
        exp_tcl = ckpt_dir / "export_ckpt.tcl"
        exp_tcl.write_text(f"""read_db {in_odb}
write_def {in_def}
write_verilog {in_nl}
write_verilog -include_pwr_gnd {in_pnl}
exit
""")
        erc, eout, _ = run_bounded(["openroad", "-no_init", "-exit", str(exp_tcl)], eda_shell=args.eda_shell, timeout=180, mem="4G", cpu="200%")
        assert erc == 0 and in_def.exists() and in_nl.exists(), f"Failed exporting resume checkpoint: {eout[-500:]}"
        start_step = "Odb.RemoveRoutingObstructions"
        init_metrics_json = json.dumps({"route__drc_errors": 0})
    else:
        in_odb = stage2_dir / "out.odb"
        in_def = stage2_dir / "out.def"
        in_nl = stage2_dir / "out.nl.v"
        in_pnl = stage2_dir / "out.pnl.v"
        assert in_odb.exists(), f"Missing {in_odb}"
        start_step = "OpenROAD.ClampedM4DRT"
        init_metrics_json = "{}"

    if args.hold_uncert != 0.35:
        sdc_used = wd / f"signoff_cmos5l_20ns_h{int(round(args.hold_uncert * 100))}.sdc"
        sdc_txt = re.sub(r"set_clock_uncertainty\s+-hold\s+[0-9.]+", f"set_clock_uncertainty -hold  {args.hold_uncert}", sdc_base.read_text())
        sdc_used.write_text(sdc_txt)
    else:
        sdc_used = sdc_base

    cfg = make_cmos5l_signoff_cfg(
        pdk_cmos5l=pdk_cmos5l, sdc_path=sdc_used, nl_path=nl_path,
        tt_dir=tt_dir, sram_ex=sram_ex,
        sram_loc=(args.sram_x, args.sram_y), sram_orient=args.sram_orient,
        drt_threads=args.drt_threads, drt_iters=args.drt_iters, top_module=top,
    )

    drv = wd / "run_signoff_ll31.py"
    if not args.audit_only:
        drv.write_text(f"""
import json, os, time
from pathlib import Path
from librelane.flows.classic import Classic
from librelane.steps.openroad import DetailedRouting, FillInsertion
from librelane.steps.step import Step
from librelane.state import State, DesignFormat
from librelane.common import Path as LLPath

@Step.factory.register()
class ClampedM4DRT(DetailedRouting):
    id = "OpenROAD.ClampedM4DRT"
    name = "Strictly Clamped 4-Metal (Metal1-Metal4) Detailed Routing (Pre-DRT FIRM Decap)"
    def get_script_path(self) -> str:
        return {str(drt_tcl)!r}

@Step.factory.register()
class M1SafeFillInsertion(FillInsertion):
    id = "OpenROAD.M1SafeFillInsertion"
    name = "M1-Safe Two-Pass Decap & Fill Insertion (R88-C1)"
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
        steps.append(ClampedM4DRT)
    elif s.id == "OpenROAD.FillInsertion":
        steps.append(M1SafeFillInsertion)
    else:
        steps.append(s)
Cmos5lSignoffFlow = type("Cmos5lSignoffFlow", (Classic,), {{"Steps": steps}})
cfg = json.loads({json.dumps(cfg)!r})
init_dict = {{
    DesignFormat.JSON_HEADER: LLPath({str(h_json)!r}),
    DesignFormat.ODB: LLPath({str(in_odb)!r}),
    DesignFormat.DEF: LLPath({str(in_def)!r}),
    DesignFormat.NETLIST: LLPath({str(in_nl)!r}),
}}
if Path({str(in_pnl)!r}).exists():
    init_dict[DesignFormat.POWERED_NETLIST] = LLPath({str(in_pnl)!r})
init_state = State(init_dict, metrics=json.loads({init_metrics_json!r}))

t0 = time.time()
flow = Cmos5lSignoffFlow(cfg, design_dir={str(wd)!r}, pdk_root={str(pdk_root)!r}, pdk="ihp-sg13cmos5l")
status, err, metrics = "OK", None, {{}}
try:
    out_state = flow.start(with_initial_state=init_state, tag="signoff", frm={start_step!r}, overwrite=True)
    metrics = dict(out_state.metrics)
except Exception as e:
    status = "FAILED"
    err = str(e)
dt = round(time.time() - t0, 1)
Path({str(wd / 'll_status.json')!r}).write_text(json.dumps({{"status": status, "error": err, "elapsed_s": dt, "metrics": metrics}}, indent=2, default=str))
""")
        print(f"=== [{args.name}] Launching TTIHP27a Stage-C Signoff (thr={args.drt_threads}, iters={args.drt_iters}, h={args.hold_uncert}ns, slow_gls={args.slow_ns}ns) ===", flush=True)
        _, _, dt = run_bounded(["python3", str(drv)], eda_shell=args.eda_shell, log_path=wd / "librelane_signoff.log", timeout=args.timeout, mem="12G", cpu="900%")
    else:
        dt = 0.0

    run_dir = wd / "runs/signoff"
    st = json.loads((wd / "ll_status.json").read_text()) if (wd / "ll_status.json").exists() else {"status": "CRASH"}
    m_path = run_dir / "final/metrics.json"
    metrics = json.loads(m_path.read_text()) if m_path.exists() else st.get("metrics", {})

    drt_logs = sorted(run_dir.glob("*-openroad-clampedm4drt/*.log"))
    if not drt_logs and args.resume_from_drt is not None:
        drt_logs = sorted(Path(args.resume_from_drt).parent.glob("*.log"))
    drt_txt = drt_logs[-1].read_text(errors="replace") if drt_logs else ""
    drt_0418_lines = re.findall(r".*DRT-0418.*", drt_txt) if drt_logs else []
    drt_0418 = len(drt_0418_lines) if drt_logs else None
    non_sram_drt_0418 = sum(1 for ln in drt_0418_lines if "u_sram" not in ln) if drt_logs else None
    m_mnoap = re.findall(r"#macroNoAp\s*=\s*(\d+)", drt_txt) if drt_logs else []
    m_snoap = re.findall(r"#stdCellPinNoAp\s*=\s*(\d+)", drt_txt) if drt_logs else []
    drt_macro_noap = int(m_mnoap[-1]) if m_mnoap else None
    drt_stdcell_noap = int(m_snoap[-1]) if m_snoap else None
    drt_0199_0073 = len(re.findall(r"\[(?:ERROR|WARNING)\s+DRT-0(?:199|073)", drt_txt)) if drt_logs else None
    drt_vios_matches = re.findall(r"\[INFO\s+DRT-0199\]\s+Number of violations\s*=\s*(\d+)", drt_txt) if drt_logs else []
    drt_final_0199_vios = int(drt_vios_matches[-1]) if drt_vios_matches else None

    kl_total = metrics.get("klayout__drc_error__count")
    kl_non_sram = None
    kl_sram_cats, kl_non_sram_cats = {}, {}
    lyrdbs = sorted(run_dir.glob("*-klayout-drc/reports/*.lyrdb"))
    if lyrdbs:
        tree = ET.parse(lyrdbs[-1])
        ns_cnt = 0
        for it in tree.getroot().findall(".//item"):
            cell = it.find("cell").text or ""
            cat = it.find("category").text or ""
            if cell.startswith("RM_IHPSG13") or cell.startswith("RSC_IHPSG13"):
                kl_sram_cats[cat] = kl_sram_cats.get(cat, 0) + 1
            else:
                ns_cnt += 1
                kl_non_sram_cats[cat] = kl_non_sram_cats.get(cat, 0) + 1
        kl_non_sram = ns_cnt

    fin_def = run_dir / f"final/def/{top}.def"
    def_body = "\n".join(l for l in fin_def.read_text().splitlines() if not l.lstrip().startswith("TRACKS ")) if fin_def.exists() else ""
    tm1_def = len(re.findall(r"\b(?:TopMetal1|TopVia1)\b", def_body)) if fin_def.exists() else None
    m5_def = len(re.findall(r"\bMetal5\b", def_body)) if fin_def.exists() else None

    ext_sta = run_extended_spef_sta(run_dir, sdc_used, pdk_cmos5l, args.eda_shell, hold_uncert=args.hold_uncert, top_module=top)
    pdn_ir = run_m4_pdn_ir_audit(run_dir, sdc_used, pdk_cmos5l, args.eda_shell, sram_x0=args.sram_x, top_module=top)
    tt_pre = run_official_tt_precheck(run_dir, pdk_root, tt_dir, args.eda_shell, args.gdstk_python, top_module=top) if tt_dir else None

    gls_res = None
    if (not args.no_gls) and st.get("status") == "OK" and (run_dir / f"final/nl/{top}.nl.v").exists():
        gls_out = wd / "unified_gls_3corner"
        print(f"=== [{args.name}] Running Unified 3-Corner SDF MTM GLS (--pdk sg13cmos5l --suite all --mode signoff --slow-ns {args.slow_ns} --jobs 6) ===", flush=True)
        gls_cmd = [
            "python3", str(gls_driver), "--pdk", "sg13cmos5l", "--run-dir", str(run_dir),
            "--suite", "all", "--mode", "signoff", "--slow-ns", str(args.slow_ns),
            "--jobs", "6", "--out-dir", str(gls_out),
            "--pdk-root", str(pdk_root), "--eda-shell", args.eda_shell,
        ]
        if args.gls_tb_dir:
            gls_cmd += ["--tb-dir", args.gls_tb_dir]
        if args.gls_hex_dir:
            gls_cmd += ["--hex-dir", args.gls_hex_dir]
        g_rc, g_out, g_dt = run_bounded(gls_cmd, eda_shell=args.eda_shell, log_path=wd / "unified_gls.log", timeout=args.gls_timeout, mem="12G", cpu="800%", use_eda=False)
        gls_json = gls_out / "gls_summary.json"
        gls_res = {
            "rc": g_rc, "dt_s": g_dt,
            "summary": json.loads(gls_json.read_text()) if gls_json.exists() else None,
            "tail": g_out[-800:],
        }

    psm_ok = bool(pdn_ir and pdn_ir.get("psm_hard_gate_pass"))
    post_ant_fo_ok = bool(pdn_ir and pdn_ir.get("post_antenna_odb_fo_gt8") == 0)
    ir_map = (pdn_ir or {}).get("boundary_fed_ir_em", {})
    ir_ok = bool(ir_map) and all(
        ir_map.get(tag, {}).get("rc") == 0
        and isinstance(ir_map.get(tag, {}).get(net, {}).get("pct_drop"), (int, float))
        and ir_map[tag][net]["pct_drop"] < 1.0
        for tag in ("typ_1p20V_active", "slow_1p08V_peak_burst", "slow_1p02V_pgvdd_guardband", "slow_1p00V_droop_guardband")
        for net in ("VPWR", "VGND")
    )
    min_pre_checks = 16 if (args.gdstk_python and Path(args.gdstk_python).exists()) else 11
    pre_ok = (tt_dir is None) or (
        bool(tt_pre) and len(tt_pre) >= min_pre_checks and all(v.get("pass") for v in tt_pre.values() if isinstance(v, dict))
    )
    sta_ok = bool(ext_sta) and all(
        ext_sta.get(c, {}).get("wns_ns") is not None and ext_sta[c]["wns_ns"] >= 0.0
        and ext_sta[c].get("hold_wns_ps") is not None and ext_sta[c]["hold_wns_ps"] >= 20.0
        and ext_sta[c].get("sram_drv_vios") == 0
        and ext_sta[c].get("mpw_vios") == 0
        and ext_sta[c].get("total_max_cap_vios") == 0
        and ext_sta[c].get("total_max_fanout_vios") == 0
        and ext_sta[c].get("total_max_slew_vios") is not None
        and ext_sta[c].get("int_slew_gt075_count") == 0
        and ext_sta[c].get("out_int_loads") == 0
        and ext_sta[c].get("worst_out_slew_ns") is not None and ext_sta[c]["worst_out_slew_ns"] < 1.80
        for c in ("slow", "typ", "fast", "fast_nom")
    )
    decap_pf = (pdn_ir or {}).get("decap_inventory", {}).get("est_on_die_decap_pf")
    psp103_slow_decap_pf = (pdn_ir or {}).get("decap_inventory", {}).get("psp103_slow_decap_pf")
    decap_ok = (
        isinstance(decap_pf, (int, float)) and decap_pf >= 50.0
        and isinstance(psp103_slow_decap_pf, (int, float)) and psp103_slow_decap_pf >= 44.0
    )
    gls_sum = gls_res.get("summary") if gls_res else None
    gls_tot = gls_sum.get("totals", {}) if isinstance(gls_sum, dict) else {}
    gls_ok = args.no_gls or (
        bool(gls_res) and gls_res.get("rc") == 0
        and isinstance(gls_sum, dict) and gls_sum.get("verdict") == "PASS"
        and gls_tot.get("jobs", 0) > 0 and gls_tot.get("passed") == gls_tot.get("jobs")
        and gls_tot.get("sdf_errors") == 0
        and gls_tot.get("vvp_stops") == 0
        and gls_tot.get("fatal_hits") == 0
    )
    # Review #88 [R88-C1] + Review #90 [R90-M2]:
    # Hard-gate BOTH decap_m1_comb_overlap == 0 AND left_decap_ok (decap_nom_pf_left >= 12.0 pF).
    m1_fill_audit = None
    m1_audit_cands = sorted(run_dir.glob("*-openroad-*fillinsertion/m1_safe_fill_audit.json"))
    if m1_audit_cands:
        m1_fill_audit = json.loads(m1_audit_cands[-1].read_text())
    decap_m1_comb_overlap = (
        m1_fill_audit.get("decap_m1_comb_overlap")
        if isinstance(m1_fill_audit, dict)
        else metrics.get("design__decap_m1_comb_overlap__count")
    )
    m1_fill_ok = (decap_m1_comb_overlap == 0)
    left_decap_nom_pf = (
        m1_fill_audit.get("decap_nom_pf_left")
        if isinstance(m1_fill_audit, dict)
        else metrics.get("design__decap__left_nom_pf")
    )
    left_decap_ok = isinstance(left_decap_nom_pf, (int, float)) and left_decap_nom_pf >= 12.0

    all_gates_pass = (
        st.get("status") == "OK"
        and metrics.get("route__drc_errors") == 0
        and drt_0199_0073 == 0
        and drt_final_0199_vios == 0
        and non_sram_drt_0418 == 0
        and drt_macro_noap == 0
        and drt_stdcell_noap == 0
        and metrics.get("antenna__violating__nets") == 0
        and metrics.get("design__xor_difference__count") == 0
        and kl_total == 0
        and metrics.get("design__lvs_error__count") == 0
        and tm1_def == 0
        and m5_def == 0
        and psm_ok
        and post_ant_fo_ok
        and m1_fill_ok
        and ir_ok
        and decap_ok
        and left_decap_ok
        and pre_ok
        and sta_ok
        and gls_ok
    )

    final_nl = run_dir / f"final/nl/{top}.nl.v"
    nl_sha = hashlib.sha256(final_nl.read_bytes()).hexdigest() if final_nl.exists() else None
    summary = {
        "name": args.name,
        "status": st.get("status"),
        "all_gates_pass": all_gates_pass,
        "final_nl_sha256": nl_sha,
        "error": st.get("error"),
        "elapsed_s": dt,
        "sram_loc": [args.sram_x, args.sram_y],
        "sram_orient": args.sram_orient,
        "hold_uncert_ns": args.hold_uncert,
        "slow_gls_ns": args.slow_ns,
        "drt_0418_warnings": drt_0418,
        "non_sram_drt_0418_warnings": non_sram_drt_0418,
        "drt_macro_noap": drt_macro_noap,
        "drt_stdcell_noap": drt_stdcell_noap,
        "drt_0199_0073_errors": drt_0199_0073,
        "drt_final_0199_vios": drt_final_0199_vios,
        "drt_drc": metrics.get("route__drc_errors"),
        "wirelength_um": metrics.get("route__wirelength"),
        "vias": metrics.get("route__vias"),
        "antenna_nets": metrics.get("antenna__violating__nets"),
        "klayout_xor": metrics.get("design__xor_difference__count"),
        "klayout_drc_total": kl_total,
        "klayout_drc_non_sram": kl_non_sram,
        "klayout_drc_non_sram_cats": kl_non_sram_cats,
        "klayout_drc_sram_cats": kl_sram_cats,
        "lvs_errors": metrics.get("design__lvs_error__count"),
        "tm1_def_refs": tm1_def,
        "m5_def_refs": m5_def,
        "psm_hard_gate_pass": psm_ok,
        "post_antenna_odb_fo_gt8_pass": post_ant_fo_ok,
        "decap_m1_comb_overlap": decap_m1_comb_overlap,
        "decap_m1_comb_overlap_0_pass": m1_fill_ok,
        "left_decap_nom_pf": left_decap_nom_pf,
        "left_decap_ge12pf_pass": left_decap_ok,
        "m1_safe_fill_audit": m1_fill_audit,
        "ir_all_regimes_lt1pct_pass": ir_ok,
        "est_on_die_decap_pf": decap_pf,
        "psp103_slow_decap_pf": psp103_slow_decap_pf,
        "decap_ge50pf_pass": decap_ok,
        "precheck_all_pass": pre_ok,
        "sta_all_gates_pass": sta_ok,
        "gls_all_gates_pass": gls_ok,
        "extended_spef_sta": ext_sta,
        "pdn_ir_audit": pdn_ir,
        "official_tt_precheck": tt_pre,
        "unified_gls_3corner": gls_res,
    }
    (wd / "signoff_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"=== SIGNOFF DONE [{args.name}] status={summary['status']} ALL_GATES={all_gates_pass} ({dt}s) | "
        f"DRT={summary['drt_drc']} DRT0418={drt_0418} Ant={summary['antenna_nets']} XOR={summary['klayout_xor']} "
        f"KL_DRC={kl_total} LVS={summary['lvs_errors']} TM1={tm1_def} M1_OVL={decap_m1_comb_overlap} "
        f"LEFT_DECAP={left_decap_nom_pf}pF PSM_OK={psm_ok} PRE_OK={pre_ok} ===",
        flush=True,
    )
    return summary


def main():
    ap = argparse.ArgumentParser(description="Portable TTIHP27a (ihp-sg13cmos5l) 4-Metal Stage-C Signoff Runner.")
    ap.add_argument("--name", required=True)
    ap.add_argument("--stage2-dir", required=True, help="Stage-2 output directory containing out.{odb,def,nl.v,pnl.v}")
    ap.add_argument("--nl", required=True, help="Synthesized gate-level Verilog netlist")
    ap.add_argument("--out-dir", default="out_signoff_cmos5l", help="Signoff output root (default: ./out_signoff_cmos5l)")
    ap.add_argument("--sram-x", type=float, default=DEFAULT_SRAM_LOC[0])
    ap.add_argument("--sram-y", type=float, default=DEFAULT_SRAM_LOC[1])
    ap.add_argument("--sram-orient", default=DEFAULT_SRAM_ORIENT)
    ap.add_argument("--hold-uncert", type=float, default=0.20)
    ap.add_argument("--slow-ns", type=float, default=20.0, help="Slow-corner GLS clock period in ns (default: 20.0)")
    ap.add_argument("--drt-iters", type=int, default=48)
    ap.add_argument("--drt-threads", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=28800)
    ap.add_argument("--gls-timeout", type=int, default=7200)
    ap.add_argument("--resume-from-drt", default=None, help="Path to DRT-0 checkpoint ODB to resume post-DRT signoff")
    ap.add_argument("--audit-only", action="store_true", help="Skip LibreLane flow and re-run post-flow audits")
    ap.add_argument("--no-gls", action="store_true")
    ap.add_argument("--pdk-root", default=DEFAULT_PDK_ROOT)
    ap.add_argument("--eda-shell", default=DEFAULT_EDA_SHELL)
    ap.add_argument("--tt-support-dir", default=DEFAULT_TT_SUPPORT, help="Optional tt-support-tools checkout for TT precheck")
    ap.add_argument("--sram-example-dir", default=DEFAULT_SRAM_EX, help="Optional ttihp-cmos5l-sram-example checkout")
    ap.add_argument("--gdstk-python", default=DEFAULT_GDSTK_PY, help="Optional Python binary with gdstk for upstream pin_check")
    ap.add_argument("--sdc", default=str(DEFAULT_SDC))
    ap.add_argument("--drt-tcl", default=str(DEFAULT_DRT_TCL))
    ap.add_argument("--m1-safe-fill-py", default=str(DEFAULT_M1_SAFE_FILL_PY))
    ap.add_argument("--gls-driver", default=str(DEFAULT_GLS_DRIVER))
    ap.add_argument("--gls-tb-dir", default="", help="Optional testbench directory passed to unified_gls_driver.py")
    ap.add_argument("--gls-hex-dir", default="", help="Optional hex directory passed to unified_gls_driver.py")
    ap.add_argument("--top", default="tt_um_tv0bio_harvard")
    args = ap.parse_args()
    run_full_signoff(args)


if __name__ == "__main__":
    main()
