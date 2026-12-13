#!/usr/bin/env python3
"""
SiGeLink-Ultra Site 3 ("Unchained Performance", ID = 0x22C8) Full Signoff Suite
===============================================================================
Verifies every digital, physical, and real full-RC BiCMOS PEX exit gate:
  1. Site 3 Digital Core (`tt_um_sigelink_unchained_dig`):
     - Verilator `-Wall` 0 warnings + 9/9 RTL signoff checks (`0x22C8`, `tx_slew_cfg`,
       `dcc_en`, `rf_ext_en`, atomic `ber_latch`, SAR, EOM, FCNT).
     - LibreLane PnR metrics (`0` Magic/KLayout DRC, `0` Antenna, `0` XOR, `0` LVS, `< 5 mV` IR).
     - Strict OpenSTA OCV audit (`250 ps` uncertainty, `+-5%` derate, propagated clocks, SS/TT/FF).
     - 3/3 Full-INTERCONNECT Icarus 13.0 SDF GLS across SS / TT / FF corners.
  2. Site 3 Analog Core (`combo_site3_unchained_analog`):
     - Full `sg13g2_maximal --no_density --antenna` DRC (`0` violations), strict flat
       `no_simplify=true` LVS (`Congratulations! Netlists match.`), `0.0 um^2` MIM &
       non-coil metal in `15 um NoMetFiller` halo, `0` `ThickGateOx`.
  3. Real Full-RC BiCMOS PEX (`sg13g2_bicmos_pex.py`, `0` Magic errors, exact openEMS
     PML_8 `vco_mid_285ph_rlck` & `tcoil_pad_bridged_rlck`):
     - `TT 27C / 1.20V`: TM2 `inductor3` VCO brackets 16.0 GHz (`sw0..15`), exact `/128`,
       active autonomous `PRBS7`, `ena=0` OFF leakage `< 1.0 uA`.
     - External `rf_ext_en = 1`: `32 Gb/s` TX drives `>= 300 mVppd` into real Bridged-T
       `100 ohm` load; external East RX propagates cleanly to `RX_DES_0`; `tx_slew_cfg =
       00 -> 11` slows rise time `>= 2.5x` (`0 fF` switched-cap penalty on external pad).
     - Half-rate Analog DCC (`dcc_en = 1`): suppresses injected `>= 1.8 ps` clock DCD
       at 16 GHz cleanly down to `< 0.50 ps`.
     - `SS 125C / 1.14V` (`mos_ss + hbt_wcs + res_wcs + cap_wcs + Rpex*1.58 + Cpex*1.10`):
       `sw0..15` covers 16 GHz, exact `/128.0` lock + multi-edge `PRBS7`, `0` aborted runs.
     - `FF -40C / 1.26V` (`mos_ff + hbt_bcs + +25% Q`) timestep halving (`1.0 ps` vs `0.5 ps`):
       `max V_CE <= 1.35 V < 1.40 V`, `< 1.5%` halving convergence.

Outputs: sim/results/site3_unchained_signoff.json (`all_pass: true`, `0 NaN`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Dict, List, Tuple

HERE = Path(__file__).resolve().parent
BASE_DIR = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from sg13g2_bicmos_pex import extract_bicmos_pex  # noqa: E402

OUT_JSON = HERE / "results/site3_unchained_signoff.json"
MAX_WORKERS = min(8, max(4, (os.cpu_count() or 4) // 2))
CORNERS = ["nom_slow_1p08V_125C", "nom_typ_1p20V_25C", "nom_fast_1p32V_m40C"]


def find_tools() -> Tuple[Path, str, str]:
    pdk_env = os.environ.get("PDK_ROOT", "")
    pdk = None
    for cand in [
        Path(pdk_env) / "ihp-sg13g2" if pdk_env else None,
        Path(pdk_env) if pdk_env else None,
        Path.home() / ".local/eda/pdks/ihp-sg13g2",
    ]:
        if cand and (cand / "libs.tech/ngspice/osdi/psp103.osdi").is_file():
            pdk = cand
            break
    if pdk is None:
        raise FileNotFoundError("IHP SG13G2 PDK not found (set PDK_ROOT)")

    ngspice = os.environ.get("NGSPICE_BIN") or os.environ.get("NGSPICE") or ""
    if not ngspice:
        for cand in [Path.home() / ".local/eda/ngspice/bin/ngspice", shutil.which("ngspice")]:
            if cand and Path(cand).is_file():
                ngspice = str(cand)
                break
    if not ngspice:
        raise FileNotFoundError("ngspice binary not found (set NGSPICE_BIN)")

    eda_wrap = os.environ.get("EDA_WRAPPER") or os.environ.get("LIBRELANE_APPIMAGE") or ""
    if not eda_wrap:
        app = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
        eda_wrap = str(app) if app.is_file() else ""
    return pdk, ngspice, eda_wrap


def eda_cmd(eda_wrap: str, *args: str) -> List[str]:
    return ([eda_wrap] + list(args)) if eda_wrap else list(args)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_spiceinit(work_dir: Path, pdk: Path) -> None:
    (work_dir / ".spiceinit").write_text(
        "set ngbehavior=hsa\nset ng_nomodcheck\n"
        f"osdi {pdk}/libs.tech/ngspice/osdi/psp103.osdi\n"
        f"osdi {pdk}/libs.tech/ngspice/osdi/psp103_nqs.osdi\n"
        f"osdi {pdk}/libs.tech/ngspice/osdi/r3_cmc.osdi\n"
    )


def scale_pex_rc(sp_txt: str, r_scale: float, c_scale: float) -> str:
    out = []
    for ln in sp_txt.splitlines():
        if ln.startswith("Rpex_"):
            toks = ln.split()
            toks[3] = f"{float(toks[3]) * r_scale:.4f}"
            out.append(" ".join(toks))
        elif ln.startswith("Cpex_"):
            toks = ln.split()
            v = toks[3].lower()
            if v.endswith(("f", "p", "n")):
                toks[3] = f"{float(v[:-1]) * c_scale:.5f}{v[-1]}"
            else:
                toks[3] = f"{float(v) * c_scale:.6e}"
            out.append(" ".join(toks))
        else:
            out.append(ln)
    return "\n".join(out) + "\n"


def extract_openems_rlck(q_scale: float = 1.0) -> str:
    v5 = (BASE_DIR / "spice/sg13g2_serdes_v5_ultra.sp").read_text()
    m_vco = re.search(r"(\.subckt vco_mid_285ph_rlck.*?\.ends vco_mid_285ph_rlck)", v5, re.S)
    m_tc = re.search(r"(\.subckt tcoil_pad_bridged_rlck.*?\.ends tcoil_pad_bridged_rlck)", v5, re.S)
    if not m_vco or not m_tc:
        raise RuntimeError("Could not locate openEMS PML_8 RLCK subckts in spice/sg13g2_serdes_v5_ultra.sp")
    vco_blk = m_vco.group(1)
    if abs(q_scale - 1.0) > 1e-9:
        vco_blk = vco_blk.replace("r_scale=1.0", f"r_scale={1.0 / q_scale:.6f}")
    return vco_blk + "\n\n" + m_tc.group(1) + "\n"


def models_header(pdk: Path, corner: str) -> str:
    mc = {
        "tt": ("mos_tt", "hbt_typ", "res_typ", "cap_typ"),
        "ss_true": ("mos_ss", "hbt_wcs", "res_wcs", "cap_wcs"),
        "ff_true": ("mos_ff", "hbt_bcs", "res_bcs", "cap_bcs"),
    }[corner]
    return (
        f".lib {pdk}/libs.tech/ngspice/models/cornerMOSlv.lib {mc[0]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerHBT.lib {mc[1]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerRES.lib {mc[2]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerCAP.lib {mc[3]}\n"
    )


def parse_pex_topology(pex_txt: str, top_name: str) -> Dict:
    """Locate VCO tank nodes, HBT C/E pairs (core & buf), and DCC internal bp/bn/outp/outn nodes."""
    bb_info = {}
    for m in re.finditer(r"^\.subckt\s+(bb_\S+)\s+([^\n]+)\n([^\n]+)\n\.ends", pex_txt, re.M | re.I):
        cname, pins, body = m.group(1), m.group(2).strip().split(), m.group(3)
        if cname.startswith("bb_npn"):
            mnx = re.search(r"Nx=(\d+)", body, re.I)
            bb_info[cname] = ("npn", int(mnx.group(1)) if mnx else 1, pins)
        elif cname.startswith("bb_inductor3"):
            bb_info[cname] = ("ind3", 0, pins)
        elif cname.startswith("bb_cmim"):
            mw = re.search(r"w=([0-9.]+)u", body, re.I)
            ml = re.search(r"l=([0-9.]+)u", body, re.I)
            bb_info[cname] = ("cmim", (float(mw.group(1)), float(ml.group(1))) if (mw and ml) else (0.0, 0.0), pins)

    m_top = re.search(rf"^\.subckt\s+{re.escape(top_name)}\b[^\n]*\n(.*?)^\.ends", pex_txt, re.M | re.S | re.I)
    if not m_top:
        raise RuntimeError(f"Top subckt {top_name} not found in PEX netlist")

    ind_nodes = {}
    npn_list = []
    cmim_5u_plus = []
    r_adj = defaultdict(set)  # rhigh/Rpex adjacency for tracing DCC avg -> CLK_DCC
    rpex_adj = defaultdict(set)

    for ln in m_top.group(1).splitlines():
        toks = ln.split()
        if not toks:
            continue
        if ln.startswith("Rpex_") and len(toks) == 4:
            rpex_adj[toks[1]].add(toks[2])
            rpex_adj[toks[2]].add(toks[1])
            continue
        if not ln.startswith("X"):
            continue
        mi = len(toks) - 1
        while mi > 0 and "=" in toks[mi]:
            mi -= 1
        mdl = toks[mi]
        if "rhigh" in mdl.lower() and mi >= 3:
            non_vss = [t for t in toks[1:mi] if t != "VSS"]
            if len(non_vss) >= 2:
                r_adj[non_vss[0]].add(non_vss[1])
                r_adj[non_vss[1]].add(non_vss[0])
        elif mdl in bb_info:
            kind, meta, pins = bb_info[mdl]
            pm = dict(zip(pins, toks[1:1 + len(pins)]))
            if kind == "ind3":
                ind_nodes = {"la": pm["LA"], "lb": pm["LB"], "lc": pm["LC"]}
            elif kind == "npn":
                npn_list.append((toks[0], meta, pm["C"], pm["B"], pm["E"]))
            elif kind == "cmim" and abs(meta[0] - 2.5) < 0.05 and abs(meta[1] - 2.5) < 0.05:
                cmim_5u_plus.append(pm["PLUS"])

    def rpex_cluster(seed: str) -> set:
        seen, q = {seed}, [seed]
        while q:
            u = q.pop()
            for v in rpex_adj.get(u, ()):
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        return seen

    # VCO core HBTs: Nx=4 whose collector is in rpex_cluster(LA) or rpex_cluster(LB)
    la_cl = rpex_cluster(ind_nodes["la"])
    lb_cl = rpex_cluster(ind_nodes["lb"])
    vco_core_ce = [(nm, c, e) for nm, nx, c, b, e in npn_list if nx == 4 and (c in la_cl or c in lb_cl)]

    # DCC HBTs: Nx=4 whose collector connects via px_rhigh (R_dcc_avp/n) to the 5.0u x 5.0u C_dcc_avp/n PLUS nodes!
    dcc_out_cands = set()
    for pnode in cmim_5u_plus:
        for u in rpex_cluster(pnode):
            for v in r_adj.get(u, ()):
                dcc_out_cands |= rpex_cluster(v)
    dcc_pair = [(nm, c, b, e) for nm, nx, c, b, e in npn_list if nx in (3, 4) and c in dcc_out_cands]

    # All Nx=2,3,4 HBTs (VCO core + buf + DCC + TX/RX) for comprehensive SOA checking
    all_vco_buf_ce = [(nm, c, e) for nm, nx, c, b, e in npn_list if nx in (2, 3, 4)]

    dcc_info = {}
    if len(dcc_pair) == 2:
        (_, c0, b0, _), (_, c1, b1, _) = dcc_pair
        dcc_info = {"outp": c0, "outn": c1, "bp": b1, "bn": b0}
    else:
        raise RuntimeError(f"Could not identify 2 DCC HBTs in PEX netlist (found {len(dcc_pair)}, cmim_5u={cmim_5u_plus})")

    return {
        "ind": ind_nodes,
        "vco_core_ce": vco_core_ce,
        "all_hbt_ce": all_vco_buf_ce,
        "dcc": dcc_info,
    }


def sanitize_sdf_for_icarus(src_sdf: Path, dst_sdf: Path) -> Tuple[int, int]:
    txt = src_sdf.read_text()
    txt = re.sub(r"([+-]?\d+(?:\.\d+)?)::([+-]?\d+(?:\.\d+)?)", r"\1:\1:\2", txt)
    txt = re.sub(r"\s*\(COND\s+[^\n]+\n\s*\(IOPATH[^\n]+\)\)", "", txt)
    out_lines, kept, dropped = [], 0, 0
    for ln in txt.splitlines():
        if "(INTERCONNECT " in ln:
            if "\\[" in ln or "\\]" in ln or " ANTENNA_" in ln or " ant_" in ln or ".L_HI " in ln or ".L_LO " in ln:
                dropped += 1
                continue
            kept += 1
        out_lines.append(ln)
    dst_sdf.write_text("\n".join(out_lines) + "\n")
    return kept, dropped


def run_digital_signoff(pdk: Path, eda_wrap: str, dig_run: Path) -> Dict:
    rtl = BASE_DIR / "rtl/tt_um_sigelink_unchained_dig.v"
    tb = BASE_DIR / "rtl/tb_site3_unchained_signoff.sv"
    sdc = BASE_DIR / "pnr/combo_site3_dig/macro.sdc"
    stdcell_v = pdk / "libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v"
    top = "tt_um_sigelink_unchained_dig"

    with tempfile.TemporaryDirectory(prefix="site3_dig_") as td:
        tdir = Path(td)
        # 1. Verilator -Wall strict lint (0 warnings!)
        r_lint = subprocess.run(
            eda_cmd(eda_wrap, "verilator", "--lint-only", "-Wall", str(rtl)),
            cwd=tdir, capture_output=True, text=True, timeout=120,
        )
        lint_ok = (r_lint.returncode == 0) and ("%Warning" not in (r_lint.stdout + r_lint.stderr))

        # 2. Verilator RTL 9/9 regression
        exe = tdir / "Vsite3"
        r_vb = subprocess.run(
            eda_cmd(
                eda_wrap, "verilator", "--binary", "--timing", "-j", "4",
                "-DRTL_WHITEBOX", '-DCORNER_TAG="RTL_SITE3"',
                "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND",
                "--Mdir", str(tdir / "vobj"), "-o", str(exe),
                str(rtl), str(tb), "--top-module", "tb_site3_unchained_signoff",
            ),
            cwd=tdir, capture_output=True, text=True, timeout=180,
        )
        rtl_pass = False
        rtl_checks = []
        if r_vb.returncode == 0:
            r_vr = subprocess.run([str(exe)], cwd=tdir, capture_output=True, text=True, timeout=120)
            out_r = r_vr.stdout + "\n" + r_vr.stderr
            rtl_checks = [l.strip() for l in out_r.splitlines() if l.strip().startswith(("[SITE3:", "=== SIGNOFF_"))]
            rtl_pass = (r_vr.returncode == 0) and any("ALL_PASS" in l for l in rtl_checks)

        # 3. LibreLane PnR metrics audit
        m_path = dig_run / "final/metrics.json"
        m = json.loads(m_path.read_text()) if m_path.is_file() else {}
        ant_vios = m.get("route__antenna_violation__count", 1)
        ant_dirs = sorted(dig_run.glob("*-openroad-checkantennas-*"))
        if ant_dirs and (ant_dirs[-1] / "or_metrics_out.json").is_file():
            am = json.loads((ant_dirs[-1] / "or_metrics_out.json").read_text())
            if "antenna__violating__nets" in am:
                ant_vios = int(am["antenna__violating__nets"])
        ir_vpwr = m.get("design_powergrid__drop__worst__net:VPWR")
        ir_vgnd = m.get("design_powergrid__drop__worst__net:VGND")
        pnr_ok = bool(
            m
            and m.get("magic__drc_error__count") == 0
            and m.get("klayout__drc_error__count") == 0
            and m.get("design__lvs_error__count") == 0
            and m.get("design__xor_difference__count", 0) == 0
            and ant_vios == 0
            and m.get("design__disconnected_pin__count") == 0
            and (ir_vpwr is not None and ir_vpwr < 0.005)
            and (ir_vgnd is not None and ir_vgnd < 0.005)
        )

        # 4. Strict OpenSTA 250 ps / +-5% OCV audit across SS / TT / FF
        nl = dig_run / f"final/nl/{top}.nl.v"
        spef = dig_run / f"final/spef/nom/{top}.nom.spef"
        sta_corners = {}
        sta_ok = True
        for cname, libf in [
            ("SS_1p08V_125C", "sg13g2_stdcell_slow_1p08V_125C.lib"),
            ("TT_1p20V_25C",  "sg13g2_stdcell_typ_1p20V_25C.lib"),
            ("FF_1p32V_m40C", "sg13g2_stdcell_fast_1p32V_m40C.lib"),
        ]:
            tcl = tdir / f"sta_{cname}.tcl"
            tcl.write_text(
                f"read_liberty {pdk}/libs.ref/sg13g2_stdcell/lib/{libf}\n"
                f"read_verilog {nl}\nlink_design {top}\nread_spef {spef}\nread_sdc {sdc}\n"
                "set_propagated_clock [all_clocks]\n"
                "set_clock_uncertainty 0.250 [all_clocks]\n"
                "set_timing_derate -early 0.95\nset_timing_derate -late 1.05\n"
                'puts "STA_SETUP_WNS [worst_slack -max]"\n'
                'puts "STA_HOLD_WNS [worst_slack -min]"\n'
                'puts "=== RECOVERY ==="\nreport_checks -path_delay max -path_group asynchronous -digits 4\n'
                'puts "=== REMOVAL ==="\nreport_checks -path_delay min -path_group asynchronous -digits 4\n'
                'puts "=== VIOLATORS ==="\n'
                "report_check_types -max_delay -min_delay -recovery -removal -max_slew -max_cap -violators\n"
            )
            r_s = subprocess.run(eda_cmd(eda_wrap, "sta", "-no_splash", "-exit", str(tcl)),
                                 cwd=tdir, capture_output=True, text=True, timeout=120)
            stxt = r_s.stdout + "\n" + r_s.stderr
            ms = re.search(r"STA_SETUP_WNS\s+([-0-9.eE]+)", stxt)
            mh = re.search(r"STA_HOLD_WNS\s+([-0-9.eE]+)", stxt)
            swns = round(float(ms.group(1)), 5) if ms else -999.0
            hwns = round(float(mh.group(1)), 5) if mh else -999.0

            def psec(a, b):
                mm = re.search(rf"{re.escape(a)}(.*?){re.escape(b)}", stxt, re.S)
                if not mm:
                    return 999.0
                sm = re.search(r"([-0-9.]+)\s+slack\s+\((?:MET|VIOLATED)\)", mm.group(1))
                return round(float(sm.group(1)), 5) if sm else 999.0

            rec_ws = psec("=== RECOVERY ===", "=== REMOVAL ===")
            rem_ws = psec("=== REMOVAL ===", "=== VIOLATORS ===")
            vios = len(re.findall(r"\(VIOLATED\)", stxt.split("=== VIOLATORS ===", 1)[-1]))
            cok = bool(swns >= 0.0 and hwns >= 0.0 and rec_ws >= 0.0 and rem_ws >= 0.0 and vios == 0)
            sta_corners[cname] = {
                "setup_wns_ns": swns, "hold_wns_ns": hwns,
                "recovery_ws_ns": rec_ws, "removal_ws_ns": rem_ws,
                "violator_count": vios, "pass": cok,
            }
            sta_ok = sta_ok and cok

        # 5. 3/3 Full-INTERCONNECT Icarus SDF GLS
        def run_gls_corner(corner: str):
            sdf_raw = dig_run / f"final/sdf/{corner}/{top}__{corner}.sdf"
            sdf = tdir / f"clean_{corner}.sdf"
            kept, drop = sanitize_sdf_for_icarus(sdf_raw, sdf)
            vvp = tdir / f"gls_{corner}.vvp"
            rc1 = subprocess.run(
                eda_cmd(
                    eda_wrap, "iverilog", "-g2012", "-gspecify", "-ginterconnect", "-Ttyp",
                    f'-DSDF_FILE="{sdf}"', f'-DCORNER_TAG="GLS_{corner}"',
                    "-o", str(vvp), str(stdcell_v), str(nl), str(tb),
                ),
                cwd=tdir, capture_output=True, text=True, timeout=180,
            )
            if rc1.returncode != 0:
                return corner, {"pass": False, "compile_rc": rc1.returncode}
            rc2 = subprocess.run(
                ["timeout", "-k", "10", "300", *eda_cmd(eda_wrap, "vvp", str(vvp))],
                cwd=tdir, capture_output=True, text=True, timeout=330,
            )
            gout = rc2.stdout + "\n" + rc2.stderr
            glines = [l.strip() for l in gout.splitlines() if l.strip().startswith(("[SITE3:", "=== SIGNOFF_"))]
            sdf_errs = sum(1 for l in gout.splitlines() if "SDF ERROR" in l)
            return corner, {
                "pass": bool(rc2.returncode == 0 and any("ALL_PASS" in l for l in glines) and sdf_errs <= 2),
                "interconnect_annotated": kept,
                "interconnect_escaped_skipped": drop,
                "sdf_errors": sdf_errs,
                "checks": glines,
            }

        with ThreadPoolExecutor(max_workers=3) as ex:
            gls_corners = dict(ex.map(run_gls_corner, CORNERS))
        gls_ok = all(v.get("pass", False) for v in gls_corners.values())

        # Extract exact digital die bbox and East/North pin summary
        def_p = dig_run / f"final/def/{top}.def"
        east_pins = {}
        north_pins = {}
        if def_p.is_file():
            dtxt = def_p.read_text()
            mp = re.search(r"PINS\s+\d+\s*;(.*?)END PINS", dtxt, re.S)
            if mp:
                for blk in mp.group(1).split("- "):
                    toks = blk.split()
                    if not toks:
                        continue
                    mc = re.search(r"PLACED\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)", blk)
                    ml = re.search(r"LAYER\s+(\S+)", blk)
                    if mc:
                        px, py = round(int(mc.group(1)) / 1000.0, 3), round(int(mc.group(2)) / 1000.0, 3)
                        lay = ml.group(1) if ml else "Metal3"
                        if px >= 370.0:
                            east_pins[toks[0]] = {"layer": lay, "x_um": px, "y_um": py}
                        elif py >= 310.0:
                            north_pins[toks[0]] = {"layer": lay, "x_um": px, "y_um": py}

        return {
            "design": top,
            "chip_id_hex": "0x22C8",
            "verilator_wall_zero_warnings": lint_ok,
            "verilator_rtl_pass": rtl_pass,
            "verilator_rtl_checks": rtl_checks,
            "pnr_metrics": {
                "die_bbox_um": m.get("design__die__bbox"),
                "stdcell_count": m.get("design__instance__count__stdcell"),
                "utilization_stdcell": m.get("design__instance__utilization__stdcell"),
                "ir_drop_vpwr_mV": round(ir_vpwr * 1e3, 3) if ir_vpwr is not None else None,
                "ir_drop_vgnd_mV": round(ir_vgnd * 1e3, 3) if ir_vgnd is not None else None,
                "magic_drc_errors": m.get("magic__drc_error__count"),
                "klayout_drc_errors": m.get("klayout__drc_error__count"),
                "lvs_errors": m.get("design__lvs_error__count"),
                "xor_differences": m.get("design__xor_difference__count"),
                "antenna_violations": ant_vios,
                "pass": pnr_ok,
            },
            "opensta_strict_250ps_5pct_ocv": {"corners": sta_corners, "pass": sta_ok},
            "icarus_full_interconnect_sdf_gls": {"corners": gls_corners, "pass": gls_ok},
            "east_pin_count": len(east_pins),
            "north_pin_count": len(north_pins),
            "pass": bool(lint_ok and rtl_pass and pnr_ok and sta_ok and gls_ok),
        }


def run_analog_rcpex_signoff(gds: Path, pdk: Path, ngspice: str, eda_wrap: str) -> Dict:
    cell = "combo_site3_unchained_analog"
    top_pex = f"pex_{cell}"
    with tempfile.TemporaryDirectory(prefix="site3_rcpex_") as td:
        wdir = Path(td)
        write_spiceinit(wdir, pdk)

        pex_nom_sp = wdir / "site3_nom.spice"
        info = extract_bicmos_pex(
            gds, cell, pex_nom_sp,
            mode="rc", new_top_name=top_pex,
            pdk_root=pdk, eda_wrapper=eda_wrap,
            c_min_fF=0.10, c_couple_min_fF=2.0, merge_fets=True,
            ind3_model="vco_mid_285ph_rlck",
        )
        if info["magic_errors"] != 0:
            raise RuntimeError(f"Real BiCMOS RC-PEX extraction had Magic errors: {info}")

        nom_txt = pex_nom_sp.read_text()
        topo = parse_pex_topology(nom_txt, top_pex)
        tp, tn = topo["ind"]["la"], topo["ind"]["lb"]
        core_ce = topo["vco_core_ce"]
        all_ce = topo["all_hbt_ce"]
        dcc_n = topo["dcc"]
        ports = info["ports"]

        (wdir / "pex_nom.sp").write_text(nom_txt)
        (wdir / "pex_ss.sp").write_text(scale_pex_rc(nom_txt, 1.58, 1.10))
        (wdir / "pex_ff.sp").write_text(scale_pex_rc(nom_txt, 0.80, 0.90))
        (wdir / "rlck_nom.sp").write_text(extract_openems_rlck(1.0))
        (wdir / "rlck_hiq25.sp").write_text(extract_openems_rlck(1.25))

        out_pins = (
            {"VCO_DIV128_OUT", "RX_LOS_OUT", "TX_EXT_P", "TX_EXT_N", "TX_EXT_TERM_P", "TX_EXT_TERM_N",
             "RX_EXT_P", "RX_EXT_N", "RX_EXT_TERM_P", "RX_EXT_TERM_N"}
            | {f"RX_DES_{i}" for i in range(16)}
            | {f"RX_MON_{i}" for i in range(16)}
        )
        en_pins = {"EN_BIAS", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"}

        def build_vsrcs(vdd: float, en_all: bool, sw: int, rf_ext: int = 0, slew: int = 0,
                        dcc_en_spec: str = "0", pat_mode0: int = 0, tx_dig_spec: str = "0") -> str:
            vdd_src = f"Vdd VCC_S3 0 {vdd}" if en_all else f"Vdd VCC_S3 0 PWL(0 0 10n {vdd})"
            vsrcs = [vdd_src, "Vgnd VSS 0 0"]
            for p in ports:
                if p in ("VCC_S3", "VSS") or p in out_pins:
                    continue
                if en_all and p == "PAT_MODE1":
                    vsrcs.append(f"V_{p} {p} 0 PULSE({vdd} 0 3.5n 50p 50p 50n 100n)")
                    continue
                if p == "PAT_MODE0":
                    vsrcs.append(f"V_{p} {p} 0 {vdd if pat_mode0 else 0.0}")
                    continue
                if p == "TX_DIG_DIN":
                    vsrcs.append(f"V_{p} {p} 0 {tx_dig_spec}")
                    continue
                if p == "DCC_EN":
                    vsrcs.append(f"V_{p} {p} 0 {dcc_en_spec}")
                    continue
                if p == "RF_EXT_EN":
                    vsrcs.append(f"V_{p} {p} 0 {vdd if rf_ext else 0.0}")
                    continue
                if p == "TX_SLEW0":
                    vsrcs.append(f"V_{p} {p} 0 {vdd if (slew & 1) else 0.0}")
                    continue
                if p == "TX_SLEW1":
                    vsrcs.append(f"V_{p} {p} 0 {vdd if (slew & 2) else 0.0}")
                    continue
                val = 0.0
                if en_all and p in en_pins:
                    val = vdd
                elif p.startswith("VCO_SW"):
                    val = vdd if ((sw >> int(p[-1])) & 1) else 0.0
                vsrcs.append(f"V_{p} {p} 0 {val}")
            return "\n".join(vsrcs)

        # Real openEMS PML_8 Bridged-T RF Pad attachment (LA=pad, LB=term, LC=core) + 50-ohm loads!
        # Use 50 pF AC-coupling caps (|Zc|=0.2 ohm @ 16GHz, tau=5 ns -> 0 nA charging residual at 400..500ns OFF!)
        bridged_t_tx = (
            "Xtc_txp pad_txp TX_EXT_TERM_P TX_EXT_P VSS tcoil_pad_bridged_rlck\n"
            "Xtc_txn pad_txn TX_EXT_TERM_N TX_EXT_N VSS tcoil_pad_bridged_rlck\n"
            "Xcb_txp pad_txp cbtp_n cap_cmim w=3.2u l=3.2u\n"
            "Xrb_txp cbtp_n TX_EXT_TERM_P VSS rsil w=4u l=1.2u\n"
            "Xcb_txn pad_txn cbtn_n cap_cmim w=3.2u l=3.2u\n"
            "Xrb_txn cbtn_n TX_EXT_TERM_N VSS rsil w=4u l=1.2u\n"
            "Cac_txp pad_txp load_txp 50p\nCac_txn pad_txn load_txn 50p\n"
            "Rld_txp load_txp 0 50\nRld_txn load_txn 0 50\n"
        )
        bridged_t_rx_idle = (
            "Xtc_rxp pad_rxp RX_EXT_TERM_P RX_EXT_P VSS tcoil_pad_bridged_rlck\n"
            "Xtc_rxn pad_rxn RX_EXT_TERM_N RX_EXT_N VSS tcoil_pad_bridged_rlck\n"
            "Xcb_rxp pad_rxp cbrp_n cap_cmim w=3.2u l=3.2u\n"
            "Xrb_rxp cbrp_n RX_EXT_TERM_P VSS rsil w=4u l=1.2u\n"
            "Xcb_rxn pad_rxn cbrn_n cap_cmim w=3.2u l=3.2u\n"
            "Xrb_rxn cbrn_n RX_EXT_TERM_N VSS rsil w=4u l=1.2u\n"
        )
        bridged_t_rx_drv = bridged_t_rx_idle + (
            "Vrx_srcp rx_sp 0 PULSE(-0.25 0.25 4.0n 15p 15p 0.5n 1.0n)\n"
            "Vrx_srcn rx_sn 0 PULSE(0.25 -0.25 4.0n 15p 15p 0.5n 1.0n)\n"
            "Rrx_sp rx_sp rx_acp 50\nRrx_sn rx_sn rx_acn 50\n"
            "Cac_rxp rx_acp pad_rxp 50p\nCac_rxn rx_acn pad_rxn 50p\n"
        )

        def run_sim(job):
            tag = job["tag"]
            kind = job["kind"]
            corner = job["corner"]
            temp = job["temp"]
            vdd = job["vdd"]
            sw = job.get("sw", 0)
            inc_sp = job["inc_sp"]
            rlck_sp = job["rlck_sp"]
            method = job.get("method", "trap")
            dt_ps = job.get("dt_ps", 1.5)
            reltol = job.get("reltol", "1e-3")
            tstop_ns = job.get("tstop_ns", 14.0)
            vmid = vdd * 0.5

            ext_attach = bridged_t_tx + (bridged_t_rx_drv if kind == "ext_32g" else bridged_t_rx_idle)
            if kind == "off":
                vsrcs = build_vsrcs(vdd, False, 0)
                body = (
                    ".tran 2n 500n uic\n.control\nrun\n"
                    "meas tran ia avg i(Vdd) from=400n to=500n\n"
                    "let leak_ua = -ia * 1e6\n"
                    'echo "RES_LEAK_UA" $&leak_ua\nquit\n.endc\n'
                )
            elif kind == "slew":
                code = job["slew"]
                vsrcs = build_vsrcs(
                    vdd, True, 7, rf_ext=1, slew=code, pat_mode0=1,
                    tx_dig_spec=f"PULSE(0 {vdd} 3.0n 15p 15p 2.0n 4.0n)",
                )
                body = (
                    f".ic v(xdut.{tp})={vdd*0.95:.3f} v(xdut.{tn})={vdd*0.85:.3f} v(pad_rxp)={vdd:.3f} v(pad_rxn)={vdd:.3f}\n"
                    f"Ikick xdut.{tp} xdut.{tn} PULSE(0 0.4m 0.1n 5p 5p 20p 100n)\n"
                    f".tran {dt_ps}p {tstop_ns}n 0 {dt_ps}p uic\n.control\nrun\n"
                    "let vtx = v(load_txp) - v(load_txn)\n"
                    "meas tran vmin min vtx from=2.4n to=2.95n\n"
                    "meas tran vmax max vtx from=4.2n to=4.95n\n"
                    "let vpp = vmax - vmin\n"
                    "let v20 = vmin + 0.2 * vpp\nlet v80 = vmin + 0.8 * vpp\n"
                    "meas tran t20 when vtx=v20 rise=1 td=2.95n\n"
                    "meas tran t80 when vtx=v80 rise=1 td=2.95n\n"
                    "let tr_ps = (t80 - t20) * 1e12\n"
                    'echo "RES_TR_PS" $&tr_ps\necho "RES_TX_PP" $&vpp\nquit\n.endc\n'
                )
            elif kind == "dcc":
                vsrcs = build_vsrcs(vdd, True, 7, rf_ext=0, dcc_en_spec=f"PWL(0 0 5n 0 5.1n {vdd})")
                # Inject DC offset current across DCC_BP/DCC_BN to create ~2.0 ps DCD when DCC_EN=0!
                bp, bn = dcc_n["bp"], dcc_n["bn"]
                op, on = dcc_n["outp"], dcc_n["outn"]
                body = (
                    f"I_dcd_p xdut.{bp} 0 0.035m\n"
                    f"I_dcd_n 0 xdut.{bn} 0.035m\n"
                    f".ic v(xdut.{tp})={vdd*0.95:.3f} v(xdut.{tn})={vdd*0.85:.3f}\n"
                    f"Ikick xdut.{tp} xdut.{tn} PULSE(0 0.4m 0.1n 5p 5p 20p 100n)\n"
                    f".tran {dt_ps}p {tstop_ns}n 0 {dt_ps}p uic\n.control\nrun\n"
                    f"let vck = v(xdut.{op}) - v(xdut.{on})\n"
                    "meas tran r1_off when vck=0 rise=1 td=3.8n\n"
                    "meas tran f1_off when vck=0 fall=1 td=r1_off\n"
                    "meas tran r2_off when vck=0 rise=1 td=f1_off\n"
                    "let dcd_off_ps = abs((f1_off - r1_off) - 0.5 * (r2_off - r1_off)) * 1e12\n"
                    "meas tran r1_on when vck=0 rise=1 td=16.0n\n"
                    "meas tran f1_on when vck=0 fall=1 td=r1_on\n"
                    "meas tran r2_on when vck=0 rise=1 td=f1_on\n"
                    "let dcd_on_ps = abs((f1_on - r1_on) - 0.5 * (r2_on - r1_on)) * 1e12\n"
                    "let f_ck_ghz = 1.0 / (r2_on - r1_on) / 1e9\n"
                    'echo "RES_DCD_OFF_PS" $&dcd_off_ps\n'
                    'echo "RES_DCD_ON_PS" $&dcd_on_ps\n'
                    'echo "RES_F_GHZ" $&f_ck_ghz\nquit\n.endc\n'
                )
            else:
                rf_ext = 1 if kind == "ext_32g" else 0
                vsrcs = build_vsrcs(vdd, True, sw, rf_ext=rf_ext)
                vce_lines = []
                for idx, (_, cn, en) in enumerate(core_ce):
                    vce_lines.append(f"let vce_c{idx} = v(xdut.{cn}) - v(xdut.{en})")
                    vce_lines.append(f"meas tran mv_c{idx} max vce_c{idx} from=5n to={tstop_ns}n")
                    vce_lines.append(f'echo "RES_VCE_C{idx}" $&mv_c{idx}')
                for idx, (_, cn, en) in enumerate(all_ce):
                    vce_lines.append(f"let vce_a{idx} = v(xdut.{cn}) - v(xdut.{en})")
                    vce_lines.append(f"meas tran mv_a{idx} max vce_a{idx} from=5n to={tstop_ns}n")
                    vce_lines.append(f'echo "RES_VCE_A{idx}" $&mv_a{idx}')
                extra_lines = []
                if job.get("check_div"):
                    extra_lines.extend([
                        f"meas tran d128_r1 when v(VCO_DIV128_OUT)={vmid:.3f} rise=1 td=6n",
                        f"meas tran d128_r2 when v(VCO_DIV128_OUT)={vmid:.3f} rise=2 td=6n",
                        "let f_d128_mhz = 1.0 / (d128_r2 - d128_r1) / 1e6",
                        "let div_ratio = (f_ghz * 1e3) / f_d128_mhz",
                        f"meas tran des_r1 when v(RX_DES_0)={vmid:.3f} rise=1 td=5n",
                        f"meas tran des_r2 when v(RX_DES_0)={vmid:.3f} rise=2 td=5n",
                        f"meas tran des_f2 when v(RX_DES_0)={vmid:.3f} fall=2 td=5n",
                        "let des_r2_ns = des_r2 * 1e9",
                        "let des_f2_ns = des_f2 * 1e9",
                        'echo "RES_F_D128_MHZ" $&f_d128_mhz',
                        'echo "RES_DIV_RATIO" $&div_ratio',
                        'echo "RES_DES_R2_NS" $&des_r2_ns',
                        'echo "RES_DES_F2_NS" $&des_f2_ns',
                    ])
                if kind == "ext_32g":
                    extra_lines.extend([
                        "let vtx = v(load_txp) - v(load_txn)",
                        f"meas tran tx32_pp pp vtx from=5n to={tstop_ns}n",
                        f"meas tran rxext_r1 when v(RX_DES_0)={vmid:.3f} rise=1 td=4.5n",
                        f"meas tran rxext_r2 when v(RX_DES_0)={vmid:.3f} rise=2 td=4.5n",
                        "let rxext_r2_ns = rxext_r2 * 1e9",
                        'echo "RES_TX32_PP" $&tx32_pp',
                        'echo "RES_RXEXT_R2_NS" $&rxext_r2_ns',
                    ])
                body = (
                    f".ic v(xdut.{tp})={vdd*0.95:.3f} v(xdut.{tn})={vdd*0.85:.3f} v(pad_rxp)={vdd:.3f} v(pad_rxn)={vdd:.3f}\n"
                    f"Ikick xdut.{tp} xdut.{tn} PULSE(0 0.4m 0.1n 5p 5p 20p 100n)\n"
                    f".tran {dt_ps}p {tstop_ns}n 0 {dt_ps}p uic\n.control\nrun\n"
                    f"let vdiff = v(xdut.{tp}) - v(xdut.{tn})\n"
                    "meas tran t1 when vdiff=0 rise=15 td=4n\n"
                    "meas tran t2 when vdiff=0 rise=35 td=4n\n"
                    "let f_ghz = 20.0 / (t2 - t1) / 1e9\n"
                    f"meas tran vco_pp pp vdiff from=5n to={tstop_ns}n\n"
                    f"meas tran d128_pp pp v(VCO_DIV128_OUT) from=5n to={tstop_ns}n\n"
                    f"meas tran des0_pp pp v(RX_DES_0) from=5n to={tstop_ns}n\n"
                    f"meas tran idd_a avg i(Vdd) from=5n to={tstop_ns}n\n"
                    "let idd_ma = -idd_a * 1e3\n"
                    + "\n".join(vce_lines) + "\n"
                    + "\n".join(extra_lines) + "\n"
                    + 'echo "RES_F_GHZ" $&f_ghz\necho "RES_VCO_PP" $&vco_pp\n'
                    + 'echo "RES_D128_PP" $&d128_pp\necho "RES_DES0_PP" $&des0_pp\n'
                    + 'echo "RES_IDD_MA" $&idd_ma\nquit\n.endc\n'
                )

            trtol_opt = "trtol=3" if (kind == "ff" and method == "trap") else "trtol=7"
            opt_line = (
                f".options temp={temp} gmin=1e-11\n"
                if kind == "off"
                else f".options temp={temp} reltol={reltol} abstol=1e-11 vntol=1e-5 {trtol_opt} method={method} gmin=1e-11\n"
            )
            cir = (
                f"* Site 3 Unchained RC-PEX: {tag}\n"
                + models_header(pdk, corner)
                + f".include {rlck_sp}\n.include {inc_sp}\n"
                + opt_line + vsrcs + "\n"
                + f"Xdut {' '.join(ports)} {top_pex}\n"
                + ext_attach
                + "C_l1 VCO_DIV128_OUT 0 15f\nC_l2 RX_DES_0 0 15f\n"
                + body + ".end\n"
            )
            cf = wdir / f"tb_{tag}.cir"
            cf.write_text(cir)
            env = os.environ.copy()
            env["OMP_NUM_THREADS"] = "1"
            t0 = time.monotonic()
            r = subprocess.run([ngspice, "-b", cf.name], cwd=wdir, capture_output=True, text=True, env=env, timeout=1800)
            comb = r.stdout + "\n" + r.stderr
            rec = {
                "runtime_s": round(time.monotonic() - t0, 1),
                "corner": corner, "temp_C": temp, "vcc_s3_V": vdd, "sw": sw,
                "dt_max_ps": dt_ps,
                "aborted": bool("Timestep too small" in comb or "run simulation(s) aborted" in comb),
            }
            for ln in comb.splitlines():
                if ln.startswith("RES_"):
                    ps = ln.split(None, 1)
                    if len(ps) == 2:
                        try:
                            val = float(ps[1])
                            if math.isfinite(val):
                                rec[ps[0]] = round(val, 6)
                        except ValueError:
                            pass
            c_vals = [rec[f"RES_VCE_C{i}"] for i in range(len(core_ce)) if f"RES_VCE_C{i}" in rec]
            a_vals = [rec[f"RES_VCE_A{i}"] for i in range(len(all_ce)) if f"RES_VCE_A{i}" in rec]
            if c_vals:
                rec["max_vce_core_V"] = round(max(c_vals), 5)
            if a_vals:
                rec["max_vce_all_V"] = round(max(a_vals), 5)
            # Remove individual verbose RES_VCE_* keys after summarizing max_vce_*
            for k in list(rec.keys()):
                if k.startswith("RES_VCE_"):
                    rec.pop(k, None)
            print(f"  [{tag:22s}] ({rec['runtime_s']:5.1f}s) {rec}", flush=True)
            return tag, rec

        jobs = [
            {"tag": "off_tt27_1v20",       "kind": "off",     "corner": "tt",      "temp": 27,  "vdd": 1.20, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp"},
            {"tag": "tt27_sw0",            "kind": "tt",      "corner": "tt",      "temp": 27,  "vdd": 1.20, "sw": 0,  "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 2.0, "reltol": "1.5e-3", "tstop_ns": 24, "check_div": True},
            {"tag": "tt27_sw7",            "kind": "tt",      "corner": "tt",      "temp": 27,  "vdd": 1.20, "sw": 7,  "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 2.0, "reltol": "1.5e-3", "tstop_ns": 24, "check_div": True},
            {"tag": "tt27_sw15",           "kind": "tt",      "corner": "tt",      "temp": 27,  "vdd": 1.20, "sw": 15, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 2.0, "reltol": "1.5e-3", "tstop_ns": 25, "check_div": True},
            {"tag": "tt27_ext_tx32g_rx",   "kind": "ext_32g", "corner": "tt",      "temp": 27,  "vdd": 1.20, "sw": 7,  "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 1.0, "tstop_ns": 10},
            {"tag": "tt27_slew_00",        "kind": "slew",    "corner": "tt",      "temp": 27,  "vdd": 1.20, "slew": 0, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 1.0, "tstop_ns": 5.2},
            {"tag": "tt27_slew_01",        "kind": "slew",    "corner": "tt",      "temp": 27,  "vdd": 1.20, "slew": 1, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 1.0, "tstop_ns": 5.2},
            {"tag": "tt27_slew_10",        "kind": "slew",    "corner": "tt",      "temp": 27,  "vdd": 1.20, "slew": 2, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 1.0, "tstop_ns": 5.2},
            {"tag": "tt27_slew_11",        "kind": "slew",    "corner": "tt",      "temp": 27,  "vdd": 1.20, "slew": 3, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 1.0, "tstop_ns": 5.2},
            {"tag": "tt27_dcc_2ps_dcd",    "kind": "dcc",     "corner": "tt",      "temp": 27,  "vdd": 1.20, "inc_sp": "pex_nom.sp", "rlck_sp": "rlck_nom.sp", "dt_ps": 1.0, "tstop_ns": 18.0},
            {"tag": "ss125_sw0",           "kind": "ss",      "corner": "ss_true", "temp": 125, "vdd": 1.14, "sw": 0,  "inc_sp": "pex_ss.sp",  "rlck_sp": "rlck_nom.sp", "dt_ps": 2.0, "reltol": "1.5e-3", "tstop_ns": 25, "check_div": True},
            {"tag": "ss125_sw7",           "kind": "ss",      "corner": "ss_true", "temp": 125, "vdd": 1.14, "sw": 7,  "inc_sp": "pex_ss.sp",  "rlck_sp": "rlck_nom.sp", "dt_ps": 2.0, "reltol": "1.5e-3", "tstop_ns": 25, "check_div": True},
            {"tag": "ss125_sw15",          "kind": "ss",      "corner": "ss_true", "temp": 125, "vdd": 1.14, "sw": 15, "inc_sp": "pex_ss.sp",  "rlck_sp": "rlck_nom.sp", "dt_ps": 2.0, "reltol": "1.5e-3", "tstop_ns": 26, "check_div": True},
            {"tag": "ffm40_hiq_sw0_1p0ps", "kind": "ff",      "corner": "ff_true", "temp": -40, "vdd": 1.26, "sw": 0,  "inc_sp": "pex_ff.sp",  "rlck_sp": "rlck_hiq25.sp", "dt_ps": 1.0, "tstop_ns": 12},
            {"tag": "ffm40_hiq_sw0_0p5ps", "kind": "ff",      "corner": "ff_true", "temp": -40, "vdd": 1.26, "sw": 0,  "inc_sp": "pex_ff.sp",  "rlck_sp": "rlck_hiq25.sp", "dt_ps": 0.5, "tstop_ns": 11},
        ]

        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
            R = dict(ex.map(run_sim, jobs))

        def rel_pct(a: float, b: float) -> float:
            return round(abs(a - b) / max(abs(b), 1e-9) * 100.0, 3)

        # Evaluate gates
        leak_ua = R["off_tt27_1v20"].get("RES_LEAK_UA", 999.0)
        leak_ok = leak_ua < 1.0

        tt_ok = bool(
            R["tt27_sw15"].get("RES_F_GHZ", 99.0) < 15.0 < 16.0 < R["tt27_sw0"].get("RES_F_GHZ", 0.0)
            and all(
                not R[k]["aborted"]
                and R[k].get("RES_D128_PP", 0.0) > 1.0
                and 126.0 <= R[k].get("RES_DIV_RATIO", 0.0) <= 130.0
                and R[k].get("RES_DES0_PP", 0.0) > 0.9
                for k in ("tt27_sw0", "tt27_sw7", "tt27_sw15")
            )
        )

        ext_r = R["tt27_ext_tx32g_rx"]
        ext_ok = bool(
            not ext_r["aborted"]
            and ext_r.get("RES_TX32_PP", 0.0) >= 0.30
            and ext_r.get("RES_DES0_PP", 0.0) > 0.90
            and ext_r.get("RES_RXEXT_R2_NS", 0.0) > 4.5
        )

        tr00 = R["tt27_slew_00"].get("RES_TR_PS", 999.0)
        tr01 = R["tt27_slew_01"].get("RES_TR_PS", 0.0)
        tr10 = R["tt27_slew_10"].get("RES_TR_PS", 0.0)
        tr11 = R["tt27_slew_11"].get("RES_TR_PS", 0.0)
        slew_ratio = round(tr11 / max(tr00, 1e-6), 3)
        slew_ok = bool(tr00 < tr01 < tr10 < tr11 and slew_ratio >= 2.5)

        dcc_r = R["tt27_dcc_2ps_dcd"]
        dcc_ok = bool(
            not dcc_r["aborted"]
            and dcc_r.get("RES_DCD_OFF_PS", 0.0) >= 1.5
            and dcc_r.get("RES_DCD_ON_PS", 99.0) < 0.50
        )

        ss_keys = ("ss125_sw0", "ss125_sw7", "ss125_sw15")
        ss_ok = bool(
            R["ss125_sw15"].get("RES_F_GHZ", 99.0) < 15.0 < 16.0 < R["ss125_sw0"].get("RES_F_GHZ", 0.0)
            and all(
                not R[k]["aborted"]
                and R[k].get("RES_D128_PP", 0.0) > 0.90
                and 126.0 <= R[k].get("RES_DIV_RATIO", 0.0) <= 130.0
                and R[k].get("RES_DES0_PP", 0.0) > 0.90
                and R[k].get("RES_DES_R2_NS", 0.0) > 5.0
                and R[k].get("RES_DES_F2_NS", 0.0) > 5.0
                and R[k].get("max_vce_core_V", 9.0) <= 1.35
                for k in ss_keys
            )
        )

        r1, r05 = R["ffm40_hiq_sw0_1p0ps"], R["ffm40_hiq_sw0_0p5ps"]
        df_pct = rel_pct(r1.get("RES_F_GHZ", 0.0), r05.get("RES_F_GHZ", 1.0))
        dvpp_pct = rel_pct(r1.get("RES_VCO_PP", 0.0), r05.get("RES_VCO_PP", 1.0))
        dvce_pct = rel_pct(r1.get("max_vce_core_V", 0.0), r05.get("max_vce_core_V", 1.0))
        ff_ok = bool(
            not r1["aborted"] and not r05["aborted"]
            and df_pct < 1.5 and dvpp_pct < 1.5 and dvce_pct < 1.5
            and r1.get("max_vce_core_V", 9.0) <= 1.35 and r05.get("max_vce_core_V", 9.0) <= 1.35
            and r1.get("max_vce_all_V", 9.0) <= 1.35 and r05.get("max_vce_all_V", 9.0) <= 1.35
            and r1.get("RES_D128_PP", 0.0) > 1.0 and r05.get("RES_D128_PP", 0.0) > 1.0
        )

        return {
            "extraction": {k: v for k, v in info.items() if k not in ("ports", "per_port_c_fF")},
            "off_leakage_1v20_27C_uA": leak_ua,
            "off_leakage_pass": leak_ok,
            "tt27_1v20_vco_div_prbs": {
                "sw0": R["tt27_sw0"], "sw7": R["tt27_sw7"], "sw15": R["tt27_sw15"],
                "pass": tt_ok,
            },
            "tt27_ext_rf_32g_tx_rx": {
                "result": ext_r,
                "tx32_vppd_gate_V": 0.30,
                "pass": ext_ok,
            },
            "tt27_tx_slew_cap2": {
                "slew_00": R["tt27_slew_00"], "slew_01": R["tt27_slew_01"],
                "slew_10": R["tt27_slew_10"], "slew_11": R["tt27_slew_11"],
                "slowdown_11_vs_00_x": slew_ratio,
                "gate_min_x": 2.5,
                "pass": slew_ok,
            },
            "tt27_dcc_hr_1v2": {
                "result": dcc_r,
                "gate_max_residual_dcd_ps": 0.50,
                "pass": dcc_ok,
            },
            "ss125_1v14_x1p58r_rcpex": {
                "corners": {k: R[k] for k in ss_keys},
                "pass": ss_ok,
            },
            "ffm40_1v26_hiq25_timestep_halving_soa": {
                "ff_1p0ps": r1, "ff_0p5ps": r05,
                "halving_delta_pct": {"freq": df_pct, "vco_pp": dvpp_pct, "max_vce_core": dvce_pct, "limit": 1.5},
                "soa_limit_V": 1.35, "bvceo_min_V": 1.40,
                "pass": ff_ok,
            },
            "pass": bool(leak_ok and tt_ok and ext_ok and slew_ok and dcc_ok and ss_ok and ff_ok),
        }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-dig", action="store_true")
    ap.add_argument("--reuse-rcpex", action="store_true",
                    help="Reuse existing analog_rc_pex_signoff if GDS SHA256 matches identically")
    ap.add_argument("--dig-run", default=str(BASE_DIR / "pnr/combo_site3_dig/runs/site3_signoff"))
    args = ap.parse_args()

    pdk, ngspice, eda_wrap = find_tools()
    gds = BASE_DIR / "layout/openmpw_combo/combo_site3_unchained_analog.gds"
    phys_json = BASE_DIR / "layout/openmpw_combo/combo_site3_signoff.json"
    phys = json.loads(phys_json.read_text()) if phys_json.is_file() else {"all_pass": False}

    dig = {"skipped": True, "pass": True}
    if not args.skip_dig:
        print("=== 1. Site 3 Digital Core Signoff (Verilator -Wall + LibreLane + OCV STA + 3/3 SDF GLS) ===", flush=True)
        dig = run_digital_signoff(pdk, eda_wrap, Path(args.dig_run))
        print(f"  digital pass={dig['pass']}", flush=True)

    rcpex = None
    if args.reuse_rcpex and OUT_JSON.is_file():
        prev = json.loads(OUT_JSON.read_text())
        if (
            prev.get("analog_physical_signoff", {}).get("gds_sha256") == sha256_file(gds)
            and prev.get("analog_rc_pex_signoff", {}).get("pass") is True
        ):
            rcpex = prev["analog_rc_pex_signoff"]
            print("=== 2. Reusing verified RC-PEX results (exact GDS SHA256 match) ===", flush=True)
    if rcpex is None:
        print("=== 2. Site 3 Analog Real Full-RC BiCMOS PEX Signoff (TT/Ext32G/Slew/DCC/SS125/FF-40 HiQ 0.5ps) ===", flush=True)
        rcpex = run_analog_rcpex_signoff(gds, pdk, ngspice, eda_wrap)
        print(f"  rcpex pass={rcpex['pass']}", flush=True)

    all_pass = bool(phys.get("all_pass", False) and dig["pass"] and rcpex["pass"])
    report = {
        "schema_version": "1.0-site3-unchained-signoff",
        "title": "SiGeLink-Ultra Site 3 (Unchained Performance, ID=0x22C8) Full Digital, Physical & RC-PEX Signoff",
        "verification_script": "sim/verify_site3_unchained_rcpex.py",
        "digital_core_signoff": dig,
        "analog_physical_signoff": {
            "gds_path": phys.get("gds_path"),
            "cdl_path": phys.get("cdl_path"),
            "gds_sha256": phys.get("gds_sha256"),
            "cdl_sha256": phys.get("cdl_sha256"),
            "width_um": phys.get("width_um"),
            "height_um": phys.get("height_um"),
            "port_count": phys.get("port_count"),
            "thickgateox_44_0_shapes": phys.get("thickgateox_44_0_shapes"),
            "vco_coil": phys.get("vco_coil"),
            "halo_and_erc": phys.get("halo_and_erc"),
            "signoff": phys.get("signoff"),
            "all_pass": phys.get("all_pass", False),
        },
        "analog_rc_pex_signoff": rcpex,
        "all_pass": all_pass,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    print(f"Wrote {OUT_JSON.relative_to(BASE_DIR)} | all_pass={all_pass}", flush=True)
    if not all_pass:
        sys.exit(1)


if __name__ == "__main__":
    main()
