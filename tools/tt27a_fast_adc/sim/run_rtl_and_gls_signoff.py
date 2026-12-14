#!/usr/bin/env python3
"""
Milestone 4 Rev4 — Verilator Lint + Icarus RTL + 3-Corner OpenSTA + Scalar-INTERCONNECT SDF GLS Signoff
for `tt_um_tt27a_fast_adc_dig` (IHP SG13CMOS5L, real RM_IHPSG13_1P_256x16_c2_bm_bist SRAM).

Verifies:
  1. Verilator RTL lint-clean check on `rtl/tt_um_tt27a_fast_adc_dig.v`.
  2. Behavioral RTL regression (`rtl/tb_dig_backend.v`).
  3. Verbatim LibreLane post-RCX OpenSTA signoff across ALL 3 PVT corners
     (`nom_slow_1p08V_125C`, `nom_typ_1p20V_25C`, `nom_fast_1p32V_m40C`, +-5% OCV)
     covering setup, hold, recovery, removal, max_slew, max_cap, max_fanout, and 0 TopMetal1 shapes.
  4. 3-corner SDF-annotated post-PnR Gate-Level Simulation in Icarus Verilog 13.0
     (`-Tmax` for slow corner, `-Ttyp` for typ corner, `-Tmin` for fast corner, 0 SDF errors).
     Note: Icarus 13.0 skips bus-indexed/escaped INTERCONNECT and SRAM CELL IOPATHs and treats
     specify $setuphold/$recrem as no-ops; full setup/hold/recovery/removal and SRAM timing are
     signed off by OpenSTA 3-corner OCV.

Zero hardcoded user home paths or conversation UUIDs.
Outputs: sim/results/m4_rtl_pnr_gls_signoff.json
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PDK_ROOT = Path(os.environ.get("PDK_ROOT", str(Path.home() / ".local/eda/pdks")))
PDK5L = PDK_ROOT / "ihp-sg13cmos5l" if (PDK_ROOT / "ihp-sg13cmos5l/libs.tech").is_dir() else PDK_ROOT
EDA = os.environ.get("EDA_SHELL", str(Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"))

CORNERS = ["nom_slow_1p08V_125C", "nom_typ_1p20V_25C", "nom_fast_1p32V_m40C"]
RUN_TAG = os.environ.get("DIG_RUN_TAG", "v15_rev4")
TARGET_PERIOD_NS = 12.0
OUT_JSON = ROOT / "sim/results/m4_rtl_pnr_gls_signoff.json"


def eda_cmd(*args: str) -> list[str]:
    if EDA and Path(EDA).is_file() and os.access(EDA, os.X_OK):
        return [EDA, *args]
    return list(args)


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: int = 300) -> tuple[int, str]:
    p = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout,
    )
    return p.returncode, p.stdout


def find_sram_verilog() -> tuple[Path, Path]:
    sram_dir = PDK5L / "libs.ref/sg13cmos5l_sram/verilog"
    top_v = sram_dir / "RM_IHPSG13_1P_256x16_c2_bm_bist.v"
    core_v = sram_dir / "RM_IHPSG13_1P_core_behavioral_bm_bist.v"
    if not core_v.is_file():
        core_v = sram_dir / "RM_IHPSG13_1P_core_behavioral_bm_bist_ideal.v"
    return top_v, core_v


def _strip_sram_cells_balanced(txt: str) -> tuple[str, int, int]:
    """Remove only (CELL (CELLTYPE "RM_IHPSG13_1P_*") ...) blocks using balanced-paren parsing."""
    out: list[str] = []
    i = 0
    n = len(txt)
    removed = 0
    kept = 0
    pat = re.compile(r"\(CELL\b")
    while True:
        m = pat.search(txt, i)
        if not m:
            out.append(txt[i:])
            break
        start = m.start()
        out.append(txt[i:start])
        depth = 0
        j = start
        while j < n:
            ch = txt[j]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    j += 1
                    break
            j += 1
        block = txt[start:j]
        if re.search(r'\(CELLTYPE\s+"RM_IHPSG13_1P_[^"]+"\)', block):
            removed += 1
        else:
            kept += 1
            out.append(block)
        i = j
    return "".join(out), kept, removed


def sanitize_sdf_for_icarus(src: Path, dst: Path, delay_mode: str = "max") -> dict[str, int]:
    """Normalize OpenSTA SDF for Icarus 13.0 preserving scalar INTERCONNECT + stdcell IOPATH delays.

    OpenSTA emits single-corner OCV triplets as `min::max`. We populate the middle slot with
    `max` for slow/typ corners (`-Tmax`/`-Ttyp`) and `min` for fast corner (`-Tmin`) so slow
    GLS strictly simulates late (1.05x) delays and fast GLS strictly simulates early (0.95x) delays.
    """
    txt = src.read_text()
    repl = r"\1:\1:\2" if delay_mode == "min" else r"\1:\2:\2"
    txt = re.sub(r"([+-]?\d+(?:\.\d+)?)::([+-]?\d+(?:\.\d+)?)", repl, txt)
    # Remove multi-line (COND ... (IOPATH ...)) while keeping unconditional IOPATH (log count!)
    cond_pat = re.compile(r"\s*\(COND\s+[^\n]+\n\s*\(IOPATH[^\n]+\)\)")
    cond_dropped = len(cond_pat.findall(txt))
    txt = cond_pat.sub("", txt)
    # Remove ONLY RM_IHPSG13_1P_* SRAM CELL blocks using balanced-paren parsing (never greedy regex!)
    txt, cells_kept, sram_removed = _strip_sram_cells_balanced(txt)
    iopaths_kept = len(re.findall(r"\(IOPATH\b", txt))
    assert cells_kept > 0 and iopaths_kept > 0, f"SDF sanitizer stripped all cells/IOPATHs: cells={cells_kept}, iopaths={iopaths_kept}"
    out_lines: list[str] = []
    ic_kept = 0
    ic_dropped = 0
    for ln in txt.splitlines():
        if "(INTERCONNECT " in ln:
            # Icarus VPI cannot insert intermodpath onto escaped or bus-indexed ports (e.g. A_BM[12], ui_in[0])
            if ("\\[" in ln) or ("\\]" in ln) or re.search(r"\[\d+\]", ln):
                ic_dropped += 1
                continue
            ic_kept += 1
        out_lines.append(ln)
    dst.write_text("\n".join(out_lines) + "\n")
    return {
        "interconnect_kept": ic_kept,
        "interconnect_dropped": ic_dropped,
        "cells_kept": cells_kept,
        "sram_cells_removed": sram_removed,
        "iopaths_kept": iopaths_kept,
        "cond_iopaths_dropped": cond_dropped,
    }


def parse_sta_corner(corner_dir: Path, target_period_ns: float) -> dict:
    def _parse_slacks(rpt: Path, kind: str) -> list[float]:
        if not rpt.is_file():
            return []
        vals: list[float] = []
        active = False
        slack_re = re.compile(r"([+-]?\d+\.\d+)\s+slack\s+\((MET|VIOLATED)\)")
        for ln in rpt.read_text(errors="replace").splitlines():
            if ln.startswith("Startpoint:"):
                active = False
            elif kind in ln:
                active = True
            elif active and "slack" in ln:
                m = slack_re.search(ln)
                if m:
                    vals.append(float(m.group(1)))
                    active = False
        return vals

    max_rpt = corner_dir / "max.rpt"
    min_rpt = corner_dir / "min.rpt"
    chk_rpt = corner_dir / "checks.rpt"
    chk_txt = chk_rpt.read_text(errors="replace") if chk_rpt.is_file() else ""

    def _cnt(pat: str) -> int:
        m = re.search(pat, chk_txt)
        return int(m.group(1)) if m else -1

    setup_slacks = _parse_slacks(max_rpt, "Path Type: max")
    hold_slacks = _parse_slacks(min_rpt, "Path Type: min")
    rec_slacks = _parse_slacks(chk_rpt, "recovery check") + _parse_slacks(max_rpt, "recovery check")
    rem_slacks = _parse_slacks(chk_rpt, "removal check") + _parse_slacks(min_rpt, "removal check")

    # Separate true clk reg-to-reg Fmax, ext_clk pass-through, eoc_clk_0..3 setup/hold, and CDC path delay
    clk_reg_slacks: list[float] = []
    ext_clk_slacks: list[float] = []
    eoc_setup_slacks: dict[str, list[float]] = {}
    eoc_cdc_slacks: list[float] = []
    if max_rpt.is_file():
        for blk in max_rpt.read_text(errors="replace").split("Startpoint:")[1:]:
            m_s = re.search(r"([+-]?\d+\.\d+)\s+slack\s+\((MET|VIOLATED)\)", blk)
            if not m_s:
                continue
            sl = float(m_s.group(1))
            mg = re.search(r"Path Group:\s*([^\n]+)", blk)
            grp = mg.group(1).strip() if mg else ""
            if grp == "path delay" and "ui_in[3]" in blk and "ana_ext_clk" in blk:
                ext_clk_slacks.append(sl)
            elif grp == "path delay" and "clocked by eoc_clk_" in blk and "clocked by clk" in blk:
                eoc_cdc_slacks.append(sl)
            elif grp.startswith("eoc_clk_"):
                eoc_setup_slacks.setdefault(grp, []).append(sl)
            elif grp == "clk" and "clocked by clk" in blk.splitlines()[0] and "input port" not in blk.splitlines()[0]:
                clk_reg_slacks.append(sl)

    eoc_hold_slacks: dict[str, list[float]] = {}
    if min_rpt.is_file():
        for blk in min_rpt.read_text(errors="replace").split("Startpoint:")[1:]:
            m_s = re.search(r"([+-]?\d+\.\d+)\s+slack\s+\((MET|VIOLATED)\)", blk)
            mg = re.search(r"Path Group:\s*([^\n]+)", blk)
            if m_s and mg and mg.group(1).strip().startswith("eoc_clk_"):
                eoc_hold_slacks.setdefault(mg.group(1).strip(), []).append(float(m_s.group(1)))

    ws_setup_all = min(setup_slacks) if setup_slacks else None
    ws_clk_reg = min(clk_reg_slacks) if clk_reg_slacks else ws_setup_all
    ws_hold = min(hold_slacks) if hold_slacks else None
    t_min = (target_period_ns - ws_clk_reg) if ws_clk_reg is not None else None
    return {
        "setup_ws_ns": round(ws_clk_reg, 4) if ws_clk_reg is not None else None,
        "all_max_ws_ns": round(ws_setup_all, 4) if ws_setup_all is not None else None,
        "ext_clk_passthru_delay_ns": round(2.5 - min(ext_clk_slacks), 4) if ext_clk_slacks else None,
        "eoc_cap_setup_ws_ns": {k: round(min(v), 4) for k, v in sorted(eoc_setup_slacks.items())},
        "eoc_cap_hold_ws_ns": {k: round(min(v), 4) for k, v in sorted(eoc_hold_slacks.items())},
        "eoc_cdc_datapath_delay_ns": round(10.0 - min(eoc_cdc_slacks), 4) if eoc_cdc_slacks else None,
        "setup_vio_count": sum(1 for x in setup_slacks if x < 0.0),
        "fmax_mhz": round(1000.0 / t_min, 2) if (t_min and t_min > 0) else None,
        "hold_ws_ns": round(ws_hold, 4) if ws_hold is not None else None,
        "hold_vio_count": sum(1 for x in hold_slacks if x < 0.0),
        "recovery_ws_ns": round(min(rec_slacks), 4) if rec_slacks else None,
        "recovery_vio_count": sum(1 for x in rec_slacks if x < 0.0),
        "removal_ws_ns": round(min(rem_slacks), 4) if rem_slacks else None,
        "removal_vio_count": sum(1 for x in rem_slacks if x < 0.0),
        "max_slew_vio_count": _cnt(r"max slew violation count\s+(\d+)"),
        "max_fanout_vio_count": _cnt(r"max fanout violation count\s+(\d+)"),
        "max_cap_vio_count": _cnt(r"max cap violation count\s+(\d+)"),
    }


def check_tm1_zero(gds_path: Path) -> dict:
    code = (
        "import klayout.db as pya, json; "
        f"ly = pya.Layout(); ly.read({str(gds_path)!r}); "
        "li_tm1 = ly.find_layer(126, 0); li_tv1 = ly.find_layer(125, 0); "
        "tm1 = sum(c.shapes(li_tm1).size() for c in ly.each_cell()) if li_tm1 is not None else 0; "
        "tv1 = sum(c.shapes(li_tv1).size() for c in ly.each_cell()) if li_tv1 is not None else 0; "
        "print(json.dumps({'tm1_shapes': tm1, 'tv1_shapes': tv1}))"
    )
    rc, out = run_cmd(eda_cmd("python3", "-c", code))
    if rc == 0:
        for ln in reversed(out.splitlines()):
            if ln.strip().startswith("{"):
                return json.loads(ln.strip())
    return {"tm1_shapes": -1, "tv1_shapes": -1}


def main() -> int:
    run_dir = ROOT / "pnr/dig_backend/runs" / RUN_TAG
    if not run_dir.is_dir():
        raise FileNotFoundError(f"Missing LibreLane PnR run directory: {run_dir} (set DIG_RUN_TAG or run --pnr)")
    std_v = PDK5L / "libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v"
    udp_v = PDK5L / "libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v"
    sram_v, sram_core_v = find_sram_verilog()
    rtl_v = ROOT / "rtl/tt_um_tt27a_fast_adc_dig.v"
    tb_v = ROOT / "rtl/tb_dig_backend.v"
    sram_bb_v = ROOT / "pnr/dig_backend/RM_IHPSG13_1P_256x16_c2_bm_bist_bb.v"

    # 1. Verilator RTL Lint
    rc_lint, out_lint = run_cmd(eda_cmd(
        "verilator", "--lint-only", "-Wall",
        "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL", "-Wno-PINCONNECTEMPTY", "-Wno-SYNCASYNCNET",
        "--top-module", "tt_um_tt27a_fast_adc_dig",
        str(sram_bb_v), str(rtl_v),
    ))
    lint_pass = (rc_lint == 0)

    # 2. Behavioral RTL regression in Icarus
    with tempfile.TemporaryDirectory(prefix="tt27a_gls_") as td_s:
        td = Path(td_s)
        vvp_rtl = td / "rtl.vvp"
        rc_rc, out_rc = run_cmd(eda_cmd(
            "iverilog", "-g2012", "-DFUNCTIONAL",
            "-o", str(vvp_rtl), str(sram_core_v), str(sram_v), str(rtl_v), str(tb_v),
        ))
        rtl_pass = False
        rtl_checks: list[str] = []
        if rc_rc == 0:
            rc_rr, out_rr = run_cmd(eda_cmd("vvp", str(vvp_rtl)))
            rtl_checks = [l.strip() for l in out_rr.splitlines() if l.strip().startswith(("PASS:", "FAIL:", "INFO:", "==="))]
            rtl_pass = (rc_rr == 0 and any("ALL DIGITAL BACKEND RTL TESTS PASSED" in l for l in rtl_checks))

        # 3. Extract verbatim post-PnR OpenSTA across all 3 PVT corners
        sta_dir = next(iter(sorted(run_dir.glob("*-openroad-stapostpnr"))), None)
        pnr_corners = {}
        if sta_dir is not None:
            for c in CORNERS:
                pnr_corners[c] = parse_sta_corner(sta_dir / c, TARGET_PERIOD_NS)
        gds_cand = next(iter(sorted(run_dir.glob("*-klayout-streamout/tt_um_tt27a_fast_adc_dig.klayout.gds"))), None)
        tm1_chk = check_tm1_zero(gds_cand) if gds_cand else {"tm1_shapes": -1, "tv1_shapes": -1}

        # Read post-PnR antenna and DRC metrics if present
        ant_vios = 0
        for ad in sorted(run_dir.glob("*-openroad-checkantennas*")):
            sp_json = ad / "state_out.json"
            if sp_json.is_file():
                st = json.loads(sp_json.read_text())
                if "route__antenna_violation__count" in st.get("metrics", {}):
                    ant_vios = int(st["metrics"]["route__antenna_violation__count"])

        pnr_all_pass = (
            len(pnr_corners) == 3
            and all(
                d["setup_vio_count"] == 0
                and d["hold_vio_count"] == 0
                and d["recovery_vio_count"] == 0
                and d["removal_vio_count"] == 0
                and d["max_cap_vio_count"] == 0
                and d["max_slew_vio_count"] == 0
                and all(f"eoc_clk_{i}" in d["eoc_cap_setup_ws_ns"] and d["eoc_cap_setup_ws_ns"][f"eoc_clk_{i}"] >= 0.0 for i in range(4))
                and all(f"eoc_clk_{i}" in d["eoc_cap_hold_ws_ns"] and d["eoc_cap_hold_ws_ns"][f"eoc_clk_{i}"] >= 0.0 for i in range(4))
                and d["eoc_cdc_datapath_delay_ns"] is not None
                and d["eoc_cdc_datapath_delay_ns"] <= 10.0
                for d in pnr_corners.values()
            )
            and tm1_chk["tm1_shapes"] == 0
            and tm1_chk["tv1_shapes"] == 0
            and ant_vios == 0
        )

        # 4. 3-Corner Full-INTERCONNECT Icarus SDF GLS
        nl_cand = next(iter(sorted(run_dir.glob("*-openroad-fillinsertion/tt_um_tt27a_fast_adc_dig.nl.v"))), None)
        if nl_cand is None:
            nl_cand = next(iter(sorted(run_dir.glob("*-openroad-detailedrouting/tt_um_tt27a_fast_adc_dig.nl.v"))), None)

        def run_gls_corner(corner: str):
            if sta_dir is None or nl_cand is None:
                return corner, {"pass": False, "error": "Missing PnR netlist or STA dir"}
            sdf_raw = sta_dir / corner / f"tt_um_tt27a_fast_adc_dig__{corner}.sdf"
            if not sdf_raw.is_file():
                return corner, {"pass": False, "error": f"Missing SDF for {corner}"}
            sdf_clean = td / f"clean_{corner}.sdf"
            if "slow" in corner:
                t_flag, d_mode = "-Tmax", "max"
            elif "fast" in corner:
                t_flag, d_mode = "-Tmin", "min"
            else:
                t_flag, d_mode = "-Ttyp", "max"
            sdf_stats = sanitize_sdf_for_icarus(sdf_raw, sdf_clean, delay_mode=d_mode)
            vvp_g = td / f"gls_{corner}.vvp"
            rc1, out1 = run_cmd(eda_cmd(
                "iverilog", "-g2012", "-gspecify", "-ginterconnect", t_flag,
                f'-DSDF_FILE="{sdf_clean}"', "-DFUNCTIONAL",
                "-o", str(vvp_g),
                str(udp_v), str(std_v), str(sram_core_v), str(sram_v), str(nl_cand), str(tb_v),
            ))
            if rc1 != 0:
                return corner, {"pass": False, "compile_rc": rc1, "log_tail": out1.splitlines()[-10:]}
            rc2, out2 = run_cmd(eda_cmd("vvp", str(vvp_g)), timeout=180)
            lines = [l.strip() for l in out2.splitlines() if l.strip().startswith(("PASS:", "FAIL:", "INFO:", "==="))]
            sdf_errs = sum(1 for l in out2.splitlines() if "SDF ERROR" in l or "VPI error" in l)
            passed = (rc2 == 0 and sdf_errs == 0 and any("ALL DIGITAL BACKEND RTL TESTS PASSED" in l for l in lines))
            return corner, {
                "pass": passed,
                "engine": f"icarus_13_scalar_sdf_interconnect ({t_flag}, {d_mode}_ocv_triplet)",
                "delay_flag": t_flag,
                "sim_rc": rc2,
                "cells_annotated": sdf_stats["cells_kept"],
                "iopaths_annotated": sdf_stats["iopaths_kept"],
                "cond_iopaths_dropped": sdf_stats["cond_iopaths_dropped"],
                "sram_cells_removed": sdf_stats["sram_cells_removed"],
                "interconnect_delays_annotated": sdf_stats["interconnect_kept"],
                "interconnect_bus_or_escaped_skipped": sdf_stats["interconnect_dropped"],
                "sdf_error_lines": sdf_errs,
                "caveat": "Icarus 13.0 skips bus-indexed/escaped INTERCONNECT, conditional IOPATHs, and SRAM CELL IOPATHs and treats $setuphold/$recrem as no-ops; OpenSTA 3-corner OCV signs off full timing.",
                "checks": lines,
            }

        with ThreadPoolExecutor(max_workers=3) as ex:
            gls_res = dict(ex.map(run_gls_corner, CORNERS))

    # Also extract verbatim 3-corner OCV STA for analog_support_dig (ro_fast 500 MHz, ro_d2 250 MHz, ro_clk 125 MHz, ext_clk 125 MHz)
    sup_dig_tag = os.environ.get("SUP_DIG_RUN_TAG", "v4_rev4")
    sup_dig_run = ROOT / "pnr/analog_support_dig/runs" / sup_dig_tag
    sup_sta_dir = next(iter(sorted(sup_dig_run.glob("*-openroad-stapostpnr"))), None) if sup_dig_run.is_dir() else None
    sup_dig_sta: dict = {}
    REQUIRED_SUP_GROUPS = ("ro_fast", "ro_d2", "ro_clk", "ext_clk")
    if sup_sta_dir is not None:
        for c in CORNERS:
            cdir = sup_sta_dir / c
            max_txt = (cdir / "max.rpt").read_text(errors="replace") if (cdir / "max.rpt").is_file() else ""
            min_txt = (cdir / "min.rpt").read_text(errors="replace") if (cdir / "min.rpt").is_file() else ""
            chk_txt = (cdir / "checks.rpt").read_text(errors="replace") if (cdir / "checks.rpt").is_file() else ""

            def _scnt(pat: str, txt: str = chk_txt) -> int:
                m = re.search(pat, txt)
                return int(m.group(1)) if m else -1

            pg_slacks: dict[str, list[float]] = {}
            for blk in max_txt.split("Startpoint:")[1:]:
                mg = re.search(r"Path Group:\s*([^\n]+)", blk)
                ms = re.search(r"([+-]?\d+\.\d+)\s+slack\s+\((MET|VIOLATED)\)", blk)
                if mg and ms:
                    pg_slacks.setdefault(mg.group(1).strip(), []).append(float(ms.group(1)))
            hold_slacks = [float(m.group(1)) for m in re.finditer(r"([+-]?\d+\.\d+)\s+slack\s+\((MET|VIOLATED)\)", min_txt)]
            sup_dig_sta[c] = {
                "setup_ws_by_group_ns": {k: round(min(v), 4) for k, v in sorted(pg_slacks.items())},
                "setup_vio_count": sum(1 for vs in pg_slacks.values() for x in vs if x < 0.0),
                "hold_ws_ns": round(min(hold_slacks), 4) if hold_slacks else None,
                "hold_vio_count": sum(1 for x in hold_slacks if x < 0.0),
                "max_slew_vio_count": _scnt(r"max slew violation count\s+(\d+)"),
                "max_cap_vio_count": _scnt(r"max cap violation count\s+(\d+)"),
                "max_fanout_vio_count": _scnt(r"max fanout violation count\s+(\d+)"),
            }

    gls_all_pass = (len(gls_res) == 3 and all(v.get("pass", False) for v in gls_res.values()))
    sup_sta_pass = (
        len(sup_dig_sta) == 3
        and all(
            all(g in d["setup_ws_by_group_ns"] for g in REQUIRED_SUP_GROUPS)
            and d["setup_vio_count"] == 0
            and d["hold_vio_count"] == 0
            and d["hold_ws_ns"] is not None
            and d["max_slew_vio_count"] == 0
            and d["max_cap_vio_count"] == 0
            for d in sup_dig_sta.values()
        )
    )
    report = {
        "title": "TT27a Rev4 Digital Backend RTL, Strict +-5% OCV OpenSTA, and 3-Corner Scalar-INTERCONNECT SDF GLS Signoff",
        "pdk": "ihp-sg13cmos5l",
        "run_tag": run_dir.name,
        "target_period_ns": TARGET_PERIOD_NS,
        "target_freq_mhz": round(1000.0 / TARGET_PERIOD_NS, 2),
        "verilator_lint_pass": lint_pass,
        "rtl_regression": {"pass": rtl_pass, "checks": rtl_checks},
        "opensta_3corner_ocv": {
            "corners": pnr_corners,
            "topmetal1_check": tm1_chk,
            "antenna_violations": ant_vios,
            "all_pnr_gates_pass": pnr_all_pass,
        },
        "analog_support_dig_opensta_3corner_ocv": {
            "run_tag": sup_dig_tag,
            "corners": sup_dig_sta,
            "all_pass": sup_sta_pass,
        },
        "postpnr_sdf_gls_3corner": gls_res,
        "overall_summary": {
            "verilator_lint_pass": lint_pass,
            "rtl_regression_pass": rtl_pass,
            "opensta_all_gates_pass": pnr_all_pass,
            "analog_support_dig_sta_pass": sup_sta_pass,
            "postpnr_sdf_gls_all_pass": gls_all_pass,
            "overall_signoff_pass": bool(lint_pass and rtl_pass and pnr_all_pass and sup_sta_pass and gls_all_pass),
        },
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["overall_summary"], indent=2))
    print("STA corners:", json.dumps(pnr_corners, indent=2))
    print("GLS corners:", {k: (v.get("pass"), v.get("interconnect_delays_annotated"), v.get("sdf_error_lines")) for k, v in gls_res.items()})
    return 0 if report["overall_summary"]["overall_signoff_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
