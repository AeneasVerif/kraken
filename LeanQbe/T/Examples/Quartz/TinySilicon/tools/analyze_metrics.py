#!/usr/bin/env python3
"""Compare and analyze LibreLane post-P&R signoff runs for Tiny Silicon / TV0Bio.

Reads `<run_dir>/final/metrics.json`, `<run_dir>/final/nl/*.nl.v`, `<run_dir>/final/sdc/*.sdc`,
and OpenSTA post-P&R corner reports (`*-openroad-stapostpnr/*/clock.rpt`), computes exact
NAND2_1-equivalent Gate Equivalents (GE) using verified PDK `.lib`/`.lef` cell areas, and
prints a crisp Markdown comparison table + stdcell breakdown.

Usage:
  python3 tools/tiny_silicon/analyze_metrics.py <label>=<run_dir> [<label>=<run_dir> ...]
  python3 tools/tiny_silicon/analyze_metrics.py \
      IHP-Base=/path/to/runs/ihp_base IHP-Opt=/path/to/runs/ihp_opt \
      --klayout-drc GF180-Opt=/path/to/klayout_drc.json
"""

from __future__ import annotations

import argparse
import collections
import glob
import json
import math
import os
import re
import sys
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


# Exact verified 2-input NAND (drive 1x) areas from official PDK `.lib` and `.lef` files:
# - ihp-sg13g2:
#     sg13g2_nand2_1: .lib `area : 7.2576;`, .lef `SIZE 1.92 BY 3.78` (= 7.2576 um^2)
#     (Note: sg13g2_inv_1 is 5.4432 um^2 = 1.44 * 3.78)
# - gf180mcuD (gf180mcu_fd_sc_mcu7t5v0):
#     gf180mcu_fd_sc_mcu7t5v0__nand2_1: .lib `area : 10.976000 ;`, .lef `SIZE 2.800 BY 3.920` (= 10.9760 um^2)
# - sky130A (sky130_fd_sc_hd):
#     sky130_fd_sc_hd__nand2_1: .lef `SIZE 1.380 BY 2.720` (= 3.7536 um^2)
PDK_NAND2_INFO: Dict[str, Tuple[str, float]] = {
    "ihp-sg13g2": ("sg13g2_nand2_1", 7.2576),
    "gf180mcuD": ("gf180mcu_fd_sc_mcu7t5v0__nand2_1", 10.9760),
    "gf180mcuC": ("gf180mcu_fd_sc_mcu7t5v0__nand2_1", 10.9760),
    "sky130A": ("sky130_fd_sc_hd__nand2_1", 3.7536),
}

VERILOG_KEYWORDS = {
    "module",
    "endmodule",
    "input",
    "output",
    "inout",
    "wire",
    "reg",
    "logic",
    "assign",
    "parameter",
    "localparam",
    "supply0",
    "supply1",
    "tri",
    "tri0",
    "tri1",
    "begin",
    "end",
    "if",
    "else",
    "for",
    "while",
    "always",
    "initial",
    "function",
    "endfunction",
    "task",
    "endtask",
    "generate",
    "endgenerate",
    "genvar",
}


@dataclass
class CornerTiming:
    corner: Optional[str] = None
    ws: Optional[float] = None
    wns: Optional[float] = None
    tns: Optional[float] = None
    vio_count: Optional[int] = None
    r2r_ws: Optional[float] = None
    fmax_full_mhz: Optional[float] = None
    fmax_r2r_mhz: Optional[float] = None


@dataclass
class NetlistStats:
    path: Optional[str] = None
    cell_counts: Dict[str, int] = field(default_factory=dict)
    ff_count: int = 0
    latch_count: int = 0
    comb_count: int = 0
    buf_inv_count: int = 0
    delay_cell_count: int = 0
    clock_cell_count: int = 0
    tie_count: int = 0
    diode_count: int = 0
    tap_endcap_count: int = 0
    filler_decap_count: int = 0

    @property
    def active_count(self) -> int:
        return (
            self.ff_count
            + self.latch_count
            + self.comb_count
            + self.buf_inv_count
            + self.delay_cell_count
            + self.clock_cell_count
            + self.tie_count
            + self.diode_count
        )

    @property
    def non_filler_count(self) -> int:
        return self.active_count + self.tap_endcap_count


@dataclass
class RunAnalysis:
    label: str
    run_dir: str
    pdk: str
    nand2_cell: str
    nand2_area_um2: float
    clock_period_ns: Optional[float]
    die_area_um2: Optional[float]
    core_area_um2: Optional[float]
    stdcell_area_um2: Optional[float]
    active_area_um2: Optional[float]
    tap_endcap_area_um2: float
    active_ge: Optional[float]
    total_ge: Optional[float]
    stdcell_count: Optional[int]
    active_stdcell_count: Optional[int]
    ff_count: Optional[int]
    utilization_pct: Optional[float]
    wirelength_um: Optional[float]
    vias: Optional[int]
    slow: CornerTiming
    typ: CornerTiming
    hold_ws_ns: Optional[float]
    hold_tns_ns: Optional[float]
    hold_vio_count: Optional[int]
    max_slew_vios: Optional[int]
    max_cap_vios: Optional[int]
    max_fanout_vios: Optional[int]
    power_total_w: Optional[float]
    power_internal_w: Optional[float]
    power_switching_w: Optional[float]
    power_leakage_w: Optional[float]
    magic_drc: Optional[int]
    klayout_drc: Optional[int]
    klayout_drc_source: str
    route_drc: Optional[int]
    antenna_nets: Optional[int]
    antenna_pins: Optional[int]
    antenna_diodes: Optional[int]
    lvs_errors: Optional[int]
    netlist: NetlistStats


def _safe_float(val: Any) -> Optional[float]:
    if val is None:
        return None
    try:
        f = float(val)
    except (TypeError, ValueError):
        return None
    if math.isnan(f) or math.isinf(f):
        return None
    return f


def _safe_int(val: Any) -> Optional[int]:
    if val is None:
        return None
    try:
        return int(val)
    except (TypeError, ValueError):
        return None


def lookup_lib_nand2_area(pdk: str, pdk_root: str) -> Optional[float]:
    """Attempt to read exact nand2_1 area from installed PDK `.lib` file."""
    if pdk not in PDK_NAND2_INFO:
        return None
    cell_name, _ = PDK_NAND2_INFO[pdk]
    if pdk == "ihp-sg13g2":
        candidates = glob.glob(
            os.path.join(pdk_root, "ihp-sg13g2/libs.ref/sg13g2_stdcell/lib/*typ*.lib")
        )
    elif pdk.startswith("gf180mcu"):
        candidates = glob.glob(
            os.path.join(
                pdk_root,
                f"{pdk}/libs.ref/gf180mcu_fd_sc_mcu7t5v0/lib/*tt_025C_5v00*.lib",
            )
        )
    else:
        candidates = []

    if not candidates:
        return None

    cell_re = re.compile(rf'^\s*cell\s*\(\s*"?{re.escape(cell_name)}"?\s*\)\s*\{{')
    area_re = re.compile(r"^\s*area\s*:\s*([0-9.eE+-]+)\s*;")
    try:
        with open(candidates[0], "r", encoding="utf-8", errors="replace") as f:
            in_cell = False
            for line in f:
                if not in_cell:
                    if cell_re.match(line):
                        in_cell = True
                else:
                    m = area_re.match(line)
                    if m:
                        return float(m.group(1))
                    if "}" in line and "cell" not in line and len(line.strip()) == 1:
                        break
    except OSError:
        return None
    return None


def classify_cell(cell_type: str, inst_name: str = "") -> str:
    """Classify a standard cell instance into a functional bucket."""
    low = cell_type.lower()
    # Strip PDK library prefix for clean matching.
    short = low.split("__", 1)[-1]
    if short.startswith("sg13g2_"):
        short = short[len("sg13g2_") :]

    if re.match(r"^(fill|fillcap|decap)(_|$)", short):
        return "filler_decap"
    if re.match(r"^(filltie|endcap|tap|tapvpwrvgnd)(_|$)", short):
        return "tap_endcap"
    if "antenna" in short or "diode" in short:
        return "diode"
    if re.match(r"^(tieh|tiel|tiehi|tielo|conb)(_|$)", short):
        return "tie"
    if re.match(r"^(s?dff|s?dfr|s?dfs|s?dfbb|s?dfxtp|s?dfstp|s?dfrtp)", short):
        return "ff"
    if re.match(r"^(dlh|dll|dlx|lat|latch)", short):
        return "latch"
    if re.match(r"^(icg|lgcp|slgcp|clkg)", short):
        return "clock"
    inst_low = inst_name.lstrip("\\").lower()
    if re.match(r"^(clkbuf|clkinv|clkload)_", inst_low):
        return "clock"
    if re.match(r"^dly", short):
        return "delay"
    if re.match(r"^(buf|inv|bufz|clkbuf|clkinv)(_|$)", short):
        return "buf_inv"
    return "comb"


def parse_netlist(run_dir: str) -> NetlistStats:
    """Parse `<run_dir>/final/nl/*.nl.v` to extract stdcell breakdown and FF count."""
    nl_files = sorted(glob.glob(os.path.join(run_dir, "final", "nl", "*.nl.v")))
    if not nl_files:
        nl_files = sorted(glob.glob(os.path.join(run_dir, "final", "nl", "*.v")))
    if not nl_files:
        return NetlistStats()

    nl_path = nl_files[0]
    counts: collections.Counter[str] = collections.Counter()
    cat_counts: collections.Counter[str] = collections.Counter()
    inst_re = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_$]*)\s+(\\?\S+)\s*\(")

    with open(nl_path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            stripped = line.lstrip()
            if not stripped or stripped.startswith("//") or stripped.startswith("`"):
                continue
            m = inst_re.match(line)
            if not m:
                continue
            cell_type = m.group(1)
            inst_name = m.group(2)
            if cell_type in VERILOG_KEYWORDS:
                continue
            counts[cell_type] += 1
            cat_counts[classify_cell(cell_type, inst_name)] += 1

    return NetlistStats(
        path=nl_path,
        cell_counts=dict(counts),
        ff_count=cat_counts["ff"],
        latch_count=cat_counts["latch"],
        comb_count=cat_counts["comb"],
        buf_inv_count=cat_counts["buf_inv"],
        delay_cell_count=cat_counts["delay"],
        clock_cell_count=cat_counts["clock"],
        tie_count=cat_counts["tie"],
        diode_count=cat_counts["diode"],
        tap_endcap_count=cat_counts["tap_endcap"],
        filler_decap_count=cat_counts["filler_decap"],
    )


def detect_pdk(run_dir: str, metrics: Dict[str, Any], netlist: NetlistStats) -> str:
    """Detect PDK name from resolved.json, netlist cell prefixes, or metrics keys."""
    resolved_path = os.path.join(run_dir, "resolved.json")
    if os.path.isfile(resolved_path):
        try:
            resolved = json.load(open(resolved_path, encoding="utf-8"))
            pdk = resolved.get("PDK")
            if isinstance(pdk, str) and pdk:
                return pdk
        except Exception:
            pass

    for cell in netlist.cell_counts:
        if cell.startswith("sg13g2_"):
            return "ihp-sg13g2"
        if cell.startswith("gf180mcu_"):
            return "gf180mcuD"
        if cell.startswith("sky130_"):
            return "sky130A"

    for k in metrics:
        if "CoreSite" in k or "1p08V_125C" in k:
            return "ihp-sg13g2"
        if "GF018" in k or "ss_125C_4v50" in k or "tt_025C_5v00" in k:
            return "gf180mcuD"
        if "sky130" in k:
            return "sky130A"

    return "unknown"


def parse_clock_period_ns(run_dir: str) -> Optional[float]:
    """Read clock period (ns) from `<run_dir>/final/sdc/*.sdc` or `resolved.json`."""
    sdc_files = sorted(glob.glob(os.path.join(run_dir, "final", "sdc", "*.sdc")))
    period_re = re.compile(r"create_clock\b.*?-period\s+([0-9.eE+-]+)")
    for sdc_path in sdc_files:
        try:
            with open(sdc_path, "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    if line.lstrip().startswith("#"):
                        continue
                    m = period_re.search(line)
                    if m:
                        return float(m.group(1))
        except OSError:
            pass

    resolved_path = os.path.join(run_dir, "resolved.json")
    if os.path.isfile(resolved_path):
        try:
            resolved = json.load(open(resolved_path, encoding="utf-8"))
            return _safe_float(resolved.get("CLOCK_PERIOD"))
        except Exception:
            pass
    return None


def parse_opensta_clock_fmax(run_dir: str, corner: str) -> Optional[float]:
    """Parse `fmax` (MHz) from `<run_dir>/*-openroad-stapostpnr/<corner>/clock.rpt`."""
    patterns = [
        os.path.join(run_dir, "*-openroad-stapostpnr*", corner, "clock.rpt"),
        os.path.join(run_dir, "final", "sta", corner, "clock.rpt"),
    ]
    fmax_re = re.compile(r"period_min\s*=\s*([0-9.eE+-]+)\s+fmax\s*=\s*([0-9.eE+-]+)")
    for pat in patterns:
        matches = sorted(glob.glob(pat))
        if not matches:
            continue
        try:
            with open(matches[-1], "r", encoding="utf-8", errors="replace") as f:
                text = f.read()
            m = fmax_re.search(text)
            if m:
                return _safe_float(m.group(2))
        except OSError:
            pass
    return None


def extract_corner_timing(
    run_dir: str,
    metrics: Dict[str, Any],
    clock_period_ns: Optional[float],
    kind: str,
) -> CornerTiming:
    """Extract worst slow or nominal typical corner setup timing and Fmax."""
    prefix = "timing__setup__ws__corner:"
    corners: Dict[str, float] = {}
    for k, v in metrics.items():
        if k.startswith(prefix):
            val = _safe_float(v)
            if val is not None:
                corners[k[len(prefix) :]] = val

    if not corners:
        return CornerTiming()

    chosen: Optional[str] = None
    if kind == "slow":
        slow_candidates = [
            c for c in corners if ("slow" in c.lower() or "_ss_" in c.lower() or c.lower().startswith("ss_"))
        ]
        if slow_candidates:
            # Pick the worst-case slow corner (lowest setup slack, e.g. max_ss_125C_4v50 on GF180).
            chosen = min(slow_candidates, key=lambda c: corners[c])
        else:
            chosen = min(corners, key=lambda c: corners[c])
    elif kind == "typ":
        typ_candidates = [
            c for c in corners if ("typ" in c.lower() or "_tt_" in c.lower() or c.lower().startswith("tt_"))
        ]
        if typ_candidates:
            nom_typ = [c for c in typ_candidates if c.lower().startswith("nom_")]
            chosen = nom_typ[0] if nom_typ else min(typ_candidates, key=lambda c: corners[c])

    if chosen is None:
        return CornerTiming()

    ws = corners[chosen]
    wns = _safe_float(metrics.get(f"timing__setup__wns__corner:{chosen}"))
    tns = _safe_float(metrics.get(f"timing__setup__tns__corner:{chosen}"))
    vio_cnt = _safe_int(metrics.get(f"timing__setup_vio__count__corner:{chosen}"))
    r2r_ws = _safe_float(metrics.get(f"timing__setup_r2r__ws__corner:{chosen}"))

    fmax_full: Optional[float] = None
    if clock_period_ns is not None and ws is not None:
        t_min = clock_period_ns - ws
        if t_min > 0:
            fmax_full = 1000.0 / t_min

    fmax_r2r = parse_opensta_clock_fmax(run_dir, chosen)
    if fmax_r2r is None and clock_period_ns is not None and r2r_ws is not None:
        t_r2r = clock_period_ns - r2r_ws
        if t_r2r > 0:
            fmax_r2r = 1000.0 / t_r2r

    return CornerTiming(
        corner=chosen,
        ws=ws,
        wns=wns,
        tns=tns,
        vio_count=vio_cnt,
        r2r_ws=r2r_ws,
        fmax_full_mhz=fmax_full,
        fmax_r2r_mhz=fmax_r2r,
    )


def parse_klayout_drc_file(path: str) -> Optional[int]:
    """Parse error count from either a `run_klayout_drc.sh` JSON summary or `.lyrdb` XML file."""
    if not os.path.isfile(path):
        return None
    if path.endswith(".json"):
        try:
            data = json.load(open(path, encoding="utf-8"))
            if "klayout__drc_error__count" in data:
                return _safe_int(data["klayout__drc_error__count"])
            if isinstance(data, dict) and all(isinstance(v, int) for v in data.values()):
                return sum(data.values())
        except Exception:
            return None
    elif path.endswith(".lyrdb") or path.endswith(".xml"):
        try:
            root = ET.parse(path).getroot()
            return len(root.findall("./items/item"))
        except Exception:
            return None
    return None


def analyze_run(
    label: str,
    run_dir: str,
    pdk_root: str,
    klayout_drc_override: Optional[str] = None,
) -> RunAnalysis:
    run_dir_abs = os.path.abspath(run_dir)
    metrics_path = os.path.join(run_dir_abs, "final", "metrics.json")
    if not os.path.isfile(metrics_path):
        raise FileNotFoundError(f"metrics.json not found for '{label}': {metrics_path}")

    with open(metrics_path, "r", encoding="utf-8") as f:
        metrics: Dict[str, Any] = json.load(f)

    netlist = parse_netlist(run_dir_abs)
    pdk = detect_pdk(run_dir_abs, metrics, netlist)

    nand2_cell, default_nand2_area = PDK_NAND2_INFO.get(pdk, ("nand2_1", 1.0))
    lib_area = lookup_lib_nand2_area(pdk, pdk_root)
    nand2_area = lib_area if lib_area is not None else default_nand2_area

    clock_period_ns = parse_clock_period_ns(run_dir_abs)

    die_area = _safe_float(metrics.get("design__die__area"))
    core_area = _safe_float(metrics.get("design__core__area"))
    stdcell_area = _safe_float(metrics.get("design__instance__area__stdcell"))
    tap_area = _safe_float(metrics.get("design__instance__area__class:tap_cell")) or 0.0
    endcap_area = _safe_float(metrics.get("design__instance__area__class:endcap_cell")) or 0.0
    tap_endcap_area = tap_area + endcap_area
    active_area = (stdcell_area - tap_endcap_area) if stdcell_area is not None else None

    total_ge = (stdcell_area / nand2_area) if (stdcell_area is not None and nand2_area > 0) else None
    active_ge = (active_area / nand2_area) if (active_area is not None and nand2_area > 0) else None

    stdcell_count = _safe_int(metrics.get("design__instance__count__stdcell"))
    if netlist.path is not None:
        active_stdcell_count: Optional[int] = netlist.active_count
        ff_count: Optional[int] = netlist.ff_count
    else:
        tap_cnt = _safe_int(metrics.get("design__instance__count__class:tap_cell")) or 0
        endcap_cnt = _safe_int(metrics.get("design__instance__count__class:endcap_cell")) or 0
        active_stdcell_count = (stdcell_count - tap_cnt - endcap_cnt) if stdcell_count is not None else None
        ff_count = _safe_int(metrics.get("design__instance__count__class:sequential_cell"))

    util = _safe_float(metrics.get("design__instance__utilization__stdcell"))
    util_pct = (util * 100.0) if util is not None else None

    wirelength = _safe_float(metrics.get("route__wirelength"))
    vias = _safe_int(metrics.get("route__vias"))

    slow = extract_corner_timing(run_dir_abs, metrics, clock_period_ns, "slow")
    typ = extract_corner_timing(run_dir_abs, metrics, clock_period_ns, "typ")

    hold_ws = _safe_float(metrics.get("timing__hold__ws"))
    hold_tns = _safe_float(metrics.get("timing__hold__tns"))
    hold_vios = _safe_int(metrics.get("timing__hold_vio__count"))

    max_slew = _safe_int(metrics.get("design__max_slew_violation__count"))
    max_cap = _safe_int(metrics.get("design__max_cap_violation__count"))
    max_fanout = _safe_int(metrics.get("design__max_fanout_violation__count"))

    power_total = _safe_float(metrics.get("power__total"))
    power_internal = _safe_float(metrics.get("power__internal__total"))
    power_switching = _safe_float(metrics.get("power__switching__total"))
    power_leakage = _safe_float(metrics.get("power__leakage__total"))

    magic_drc = _safe_int(metrics.get("magic__drc_error__count"))
    klayout_drc = _safe_int(metrics.get("klayout__drc_error__count"))
    klayout_src = "metrics.json"

    if klayout_drc_override:
        parsed = parse_klayout_drc_file(klayout_drc_override)
        if parsed is not None:
            klayout_drc = parsed
            klayout_src = os.path.basename(klayout_drc_override)
    elif klayout_drc is None:
        # Auto-discover standalone run_klayout_drc.sh outputs if stored inside run_dir.
        for pat in (
            os.path.join(run_dir_abs, "klayout_drc", "*.drc.json"),
            os.path.join(run_dir_abs, "final", "klayout_drc", "*.drc.json"),
            os.path.join(run_dir_abs, "klayout_drc", "*.drc.lyrdb"),
        ):
            found = sorted(glob.glob(pat))
            if found:
                parsed = parse_klayout_drc_file(found[-1])
                if parsed is not None:
                    klayout_drc = parsed
                    klayout_src = os.path.basename(found[-1])
                    break

    route_drc = _safe_int(metrics.get("route__drc_errors"))
    ant_nets = _safe_int(metrics.get("antenna__violating__nets"))
    ant_pins = _safe_int(metrics.get("antenna__violating__pins"))
    ant_diodes = _safe_int(metrics.get("antenna_diodes_count"))
    lvs_errors = _safe_int(metrics.get("design__lvs_error__count"))

    return RunAnalysis(
        label=label,
        run_dir=run_dir_abs,
        pdk=pdk,
        nand2_cell=nand2_cell,
        nand2_area_um2=nand2_area,
        clock_period_ns=clock_period_ns,
        die_area_um2=die_area,
        core_area_um2=core_area,
        stdcell_area_um2=stdcell_area,
        active_area_um2=active_area,
        tap_endcap_area_um2=tap_endcap_area,
        active_ge=active_ge,
        total_ge=total_ge,
        stdcell_count=stdcell_count,
        active_stdcell_count=active_stdcell_count,
        ff_count=ff_count,
        utilization_pct=util_pct,
        wirelength_um=wirelength,
        vias=vias,
        slow=slow,
        typ=typ,
        hold_ws_ns=hold_ws,
        hold_tns_ns=hold_tns,
        hold_vio_count=hold_vios,
        max_slew_vios=max_slew,
        max_cap_vios=max_cap,
        max_fanout_vios=max_fanout,
        power_total_w=power_total,
        power_internal_w=power_internal,
        power_switching_w=power_switching,
        power_leakage_w=power_leakage,
        magic_drc=magic_drc,
        klayout_drc=klayout_drc,
        klayout_drc_source=klayout_src,
        route_drc=route_drc,
        antenna_nets=ant_nets,
        antenna_pins=ant_pins,
        antenna_diodes=ant_diodes,
        lvs_errors=lvs_errors,
        netlist=netlist,
    )


def _fmt_num(val: Optional[float], decimals: int = 2, suffix: str = "") -> str:
    if val is None:
        return "N/A"
    return f"{val:,.{decimals}f}{suffix}"


def _fmt_int(val: Optional[int], suffix: str = "") -> str:
    if val is None:
        return "N/A"
    return f"{val:,}{suffix}"


def _fmt_signed(val: Optional[float], decimals: int = 3, suffix: str = "") -> str:
    if val is None:
        return "N/A"
    sign = "+" if val >= 0 else ""
    return f"{sign}{val:.{decimals}f}{suffix}"


def _fmt_power(val_w: Optional[float]) -> str:
    if val_w is None:
        return "N/A"
    mw = val_w * 1e3
    if mw >= 0.1:
        return f"{mw:.3f} mW"
    return f"{val_w * 1e6:.2f} uW"


def _fmt_delta(
    a: Optional[float],
    b: Optional[float],
    unit: str = "",
    lower_is_better: bool = True,
    is_int: bool = False,
) -> str:
    if a is None or b is None or a == 0:
        return "—"
    diff = b - a
    pct = (diff / abs(a)) * 100.0
    sign = "+" if diff >= 0 else ""
    pct_sign = "+" if pct >= 0 else ""
    if is_int:
        d_str = f"{sign}{int(round(diff)):,}{unit}"
    elif abs(diff) >= 100:
        d_str = f"{sign}{diff:,.0f}{unit}"
    elif abs(diff) >= 10:
        d_str = f"{sign}{diff:,.1f}{unit}"
    else:
        d_str = f"{sign}{diff:,.2f}{unit}"
    return f"{d_str} ({pct_sign}{pct:.1f}%)"


def _fmt_corner_slack(c: CornerTiming) -> str:
    if c.ws is None:
        return "N/A"
    tns_s = f"{c.tns:.3f}" if c.tns is not None else "N/A"
    return f"{_fmt_signed(c.ws, 3, ' ns')} (TNS {tns_s})"


def _fmt_corner_fmax(c: CornerTiming) -> str:
    if c.fmax_full_mhz is None and c.fmax_r2r_mhz is None:
        return "N/A"
    if c.fmax_full_mhz is not None and c.fmax_r2r_mhz is not None:
        if abs(c.fmax_full_mhz - c.fmax_r2r_mhz) < 0.2:
            return f"{c.fmax_full_mhz:.2f} MHz"
        return f"{c.fmax_full_mhz:.2f} MHz (r2r {c.fmax_r2r_mhz:.2f})"
    val = c.fmax_full_mhz if c.fmax_full_mhz is not None else c.fmax_r2r_mhz
    return f"{val:.2f} MHz"


def _fmt_drc(val: Optional[int], missing_note: str = "N/A") -> str:
    if val is None:
        return missing_note
    return f"{val} (PASS)" if val == 0 else f"**{val} (FAIL)**"


def render_markdown(runs: List[RunAnalysis], show_delta: bool) -> str:
    lines: List[str] = []
    use_delta = show_delta and len(runs) == 2

    headers = ["Metric"] + [r.label for r in runs]
    if use_delta:
        headers.append(f"Delta ({runs[1].label} vs {runs[0].label})")

    rows: List[List[str]] = []

    def add_row(metric: str, values: List[str], delta: str = "—") -> None:
        row = [metric] + values
        if use_delta:
            row.append(delta)
        rows.append(row)

    add_row("PDK", [r.pdk for r in runs])
    add_row(
        "Clock Period / Target",
        [
            f"{r.clock_period_ns:.2f} ns ({1000.0 / r.clock_period_ns:.1f} MHz)"
            if r.clock_period_ns
            else "N/A"
            for r in runs
        ],
        _fmt_delta(runs[0].clock_period_ns, runs[1].clock_period_ns, " ns") if use_delta else "—",
    )
    add_row(
        "Die / Core Area (um^2)",
        [f"{_fmt_num(r.die_area_um2, 0)} / {_fmt_num(r.core_area_um2, 1)}" for r in runs],
    )
    add_row(
        "Active Logic Area (um^2)",
        [_fmt_num(r.active_area_um2, 2) for r in runs],
        _fmt_delta(runs[0].active_area_um2, runs[1].active_area_um2, " um^2") if use_delta else "—",
    )
    if any(r.tap_endcap_area_um2 > 0 for r in runs):
        add_row(
            "Total Stdcell Area (um^2)",
            [
                f"{_fmt_num(r.stdcell_area_um2, 2)}"
                + (f" (+{_fmt_num(r.tap_endcap_area_um2, 1)} tap/cap)" if r.tap_endcap_area_um2 > 0 else "")
                for r in runs
            ],
            _fmt_delta(runs[0].stdcell_area_um2, runs[1].stdcell_area_um2, " um^2") if use_delta else "—",
        )
    add_row(
        "NAND2_1 Ref Area (um^2)",
        [f"{r.nand2_area_um2:.4f} (`{r.nand2_cell}`)" for r in runs],
    )
    add_row(
        "Gate Equivalents (Active GE)",
        [_fmt_num(r.active_ge, 1, " GE") for r in runs],
        _fmt_delta(runs[0].active_ge, runs[1].active_ge, " GE") if use_delta else "—",
    )
    if any(r.tap_endcap_area_um2 > 0 for r in runs):
        add_row(
            "Total Stdcell GE (incl. tap/cap)",
            [_fmt_num(r.total_ge, 1, " GE") for r in runs],
            _fmt_delta(runs[0].total_ge, runs[1].total_ge, " GE") if use_delta else "—",
        )
    add_row(
        "Stdcells (Active / Total)",
        [
            f"{_fmt_int(r.active_stdcell_count)} / {_fmt_int(r.stdcell_count)}"
            if r.active_stdcell_count != r.stdcell_count
            else _fmt_int(r.stdcell_count)
            for r in runs
        ],
        _fmt_delta(
            float(runs[0].active_stdcell_count) if runs[0].active_stdcell_count is not None else None,
            float(runs[1].active_stdcell_count) if runs[1].active_stdcell_count is not None else None,
            is_int=True,
        )
        if use_delta
        else "—",
    )
    add_row(
        "Flip-Flops (FFs)",
        [_fmt_int(r.ff_count) for r in runs],
        _fmt_delta(
            float(runs[0].ff_count) if runs[0].ff_count is not None else None,
            float(runs[1].ff_count) if runs[1].ff_count is not None else None,
            is_int=True,
        )
        if use_delta
        else "—",
    )
    add_row(
        "Stdcell Utilization",
        [_fmt_num(r.utilization_pct, 2, "%") for r in runs],
        _fmt_delta(runs[0].utilization_pct, runs[1].utilization_pct, " pp") if use_delta else "—",
    )
    add_row(
        "Routed Wirelength (um)",
        [
            f"{_fmt_num(r.wirelength_um, 0)} ({_fmt_int(r.vias)} vias)"
            if r.vias is not None
            else _fmt_num(r.wirelength_um, 0)
            for r in runs
        ],
        _fmt_delta(runs[0].wirelength_um, runs[1].wirelength_um, " um") if use_delta else "—",
    )
    add_row(
        "Slow Corner Setup WS (TNS)",
        [_fmt_corner_slack(r.slow) for r in runs],
        _fmt_delta(runs[0].slow.ws, runs[1].slow.ws, " ns", lower_is_better=False) if use_delta else "—",
    )
    add_row(
        "Slow Corner Fmax",
        [_fmt_corner_fmax(r.slow) for r in runs],
        _fmt_delta(runs[0].slow.fmax_full_mhz, runs[1].slow.fmax_full_mhz, " MHz", lower_is_better=False)
        if use_delta
        else "—",
    )
    add_row(
        "Typ Corner Setup WS (TNS)",
        [_fmt_corner_slack(r.typ) for r in runs],
        _fmt_delta(runs[0].typ.ws, runs[1].typ.ws, " ns", lower_is_better=False) if use_delta else "—",
    )
    add_row(
        "Typ Corner Fmax",
        [_fmt_corner_fmax(r.typ) for r in runs],
        _fmt_delta(runs[0].typ.fmax_full_mhz, runs[1].typ.fmax_full_mhz, " MHz", lower_is_better=False)
        if use_delta
        else "—",
    )
    add_row(
        "Worst Hold WS (TNS)",
        [
            f"{_fmt_signed(r.hold_ws_ns, 3, ' ns')} (TNS {r.hold_tns_ns:.3f})"
            if r.hold_ws_ns is not None and r.hold_tns_ns is not None
            else _fmt_signed(r.hold_ws_ns, 3, " ns")
            for r in runs
        ],
        _fmt_delta(runs[0].hold_ws_ns, runs[1].hold_ws_ns, " ns", lower_is_better=False) if use_delta else "—",
    )
    add_row(
        "Slew / Cap / Fanout Vios",
        [
            f"{_fmt_int(r.max_slew_vios)} / {_fmt_int(r.max_cap_vios)} / {_fmt_int(r.max_fanout_vios)}"
            for r in runs
        ],
    )
    add_row(
        "Total Power (Int / Sw / Leak)",
        [
            f"{_fmt_power(r.power_total_w)} ({_fmt_power(r.power_internal_w)} / {_fmt_power(r.power_switching_w)} / {_fmt_power(r.power_leakage_w)})"
            if r.power_total_w is not None
            else "N/A"
            for r in runs
        ],
        _fmt_delta(
            runs[0].power_total_w * 1e3 if runs[0].power_total_w is not None else None,
            runs[1].power_total_w * 1e3 if runs[1].power_total_w is not None else None,
            " mW",
        )
        if use_delta
        else "—",
    )
    add_row("Magic DRC", [_fmt_drc(r.magic_drc) for r in runs])
    add_row(
        "KLayout DRC",
        [_fmt_drc(r.klayout_drc, missing_note="N/A (run `run_klayout_drc.sh`)") for r in runs],
    )
    add_row("Route DRC", [_fmt_drc(r.route_drc) for r in runs])
    add_row(
        "Antenna (Nets / Pins / Diodes)",
        [
            f"{_fmt_int(r.antenna_nets)} / {_fmt_int(r.antenna_pins)} ({_fmt_int(r.antenna_diodes)} diodes)"
            for r in runs
        ],
    )
    add_row("Netgen LVS", [_fmt_drc(r.lvs_errors) for r in runs])

    lines.append("## Signoff PPA & Verification Comparison")
    lines.append("")
    lines.append("| " + " | ".join(headers) + " |")
    lines.append("| " + " | ".join(["---"] + ["---:"] * (len(headers) - 1)) + " |")
    for row in rows:
        lines.append("| " + " | ".join(row) + " |")

    lines.append("")
    lines.append("### STA Corners Analyzed")
    for r in runs:
        lines.append(
            f"- **{r.label}** (`{r.pdk}`): slow=`{r.slow.corner or 'N/A'}`, typ=`{r.typ.corner or 'N/A'}`"
        )

    lines.append("")
    lines.append("### Post-P&R Netlist Stdcell Breakdown (`final/nl/*.nl.v`)")
    lines.append("")
    bd_headers = [
        "Run",
        "Combinational",
        "FFs",
        "Latches",
        "Buf/Inv",
        "Delay/Hold",
        "Clock",
        "Tie/Diode",
        "Tap/Endcap",
        "Fill/Decap",
    ]
    lines.append("| " + " | ".join(bd_headers) + " |")
    lines.append("| " + " | ".join(["---"] + ["---:"] * (len(bd_headers) - 1)) + " |")
    for r in runs:
        nl = r.netlist
        lines.append(
            "| "
            + " | ".join(
                [
                    r.label,
                    _fmt_int(nl.comb_count),
                    _fmt_int(nl.ff_count),
                    _fmt_int(nl.latch_count),
                    _fmt_int(nl.buf_inv_count),
                    _fmt_int(nl.delay_cell_count),
                    _fmt_int(nl.clock_cell_count),
                    _fmt_int(nl.tie_count + nl.diode_count),
                    _fmt_int(nl.tap_endcap_count),
                    _fmt_int(nl.filler_decap_count),
                ]
            )
            + " |"
        )

    return "\n".join(lines) + "\n"


def parse_args(argv: List[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Analyze and compare LibreLane post-P&R signoff runs."
    )
    parser.add_argument(
        "runs",
        nargs="+",
        metavar="LABEL=RUN_DIR",
        help="One or more `<label>=<run_dir>` (or `<run_dir>`) entries to analyze.",
    )
    parser.add_argument(
        "--pdk-root",
        default=os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks")),
        help="Root directory of installed PDKs for verifying `.lib` nand2_1 areas.",
    )
    parser.add_argument(
        "--klayout-drc",
        action="append",
        default=[],
        metavar="LABEL=PATH",
        help="Attach standalone `run_klayout_drc.sh` `.drc.json` or `.lyrdb` output to a run label.",
    )
    parser.add_argument(
        "--no-delta",
        action="store_true",
        help="Suppress automatic Delta column when comparing exactly 2 runs.",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional path to write structured JSON metrics summary.",
    )
    return parser.parse_args(argv)


def main(argv: List[str]) -> int:
    args = parse_args(argv)

    klayout_overrides: Dict[str, str] = {}
    for entry in args.klayout_drc:
        if "=" not in entry:
            print(f"ERROR: --klayout-drc expects LABEL=PATH, got: {entry}", file=sys.stderr)
            return 2
        k, v = entry.split("=", 1)
        klayout_overrides[k] = v

    analyzed: List[RunAnalysis] = []
    for item in args.runs:
        if "=" in item:
            label, run_dir = item.split("=", 1)
        else:
            run_dir = item
            label = Path(run_dir).resolve().name
        analyzed.append(
            analyze_run(
                label=label,
                run_dir=run_dir,
                pdk_root=args.pdk_root,
                klayout_drc_override=klayout_overrides.get(label),
            )
        )

    md = render_markdown(analyzed, show_delta=not args.no_delta)
    sys.stdout.write(md)

    if args.json_out:
        out_data = []
        for r in analyzed:
            out_data.append(
                {
                    "label": r.label,
                    "run_dir": r.run_dir,
                    "pdk": r.pdk,
                    "nand2_cell": r.nand2_cell,
                    "nand2_area_um2": r.nand2_area_um2,
                    "clock_period_ns": r.clock_period_ns,
                    "die_area_um2": r.die_area_um2,
                    "core_area_um2": r.core_area_um2,
                    "stdcell_area_um2": r.stdcell_area_um2,
                    "active_area_um2": r.active_area_um2,
                    "active_ge": r.active_ge,
                    "total_ge": r.total_ge,
                    "stdcell_count": r.stdcell_count,
                    "active_stdcell_count": r.active_stdcell_count,
                    "ff_count": r.ff_count,
                    "utilization_pct": r.utilization_pct,
                    "wirelength_um": r.wirelength_um,
                    "vias": r.vias,
                    "slow_corner": r.slow.__dict__,
                    "typ_corner": r.typ.__dict__,
                    "hold_ws_ns": r.hold_ws_ns,
                    "hold_tns_ns": r.hold_tns_ns,
                    "hold_vio_count": r.hold_vio_count,
                    "max_slew_vios": r.max_slew_vios,
                    "max_cap_vios": r.max_cap_vios,
                    "max_fanout_vios": r.max_fanout_vios,
                    "power_total_w": r.power_total_w,
                    "magic_drc": r.magic_drc,
                    "klayout_drc": r.klayout_drc,
                    "route_drc": r.route_drc,
                    "antenna_nets": r.antenna_nets,
                    "antenna_pins": r.antenna_pins,
                    "antenna_diodes": r.antenna_diodes,
                    "lvs_errors": r.lvs_errors,
                    "netlist_breakdown": {
                        "combinational": r.netlist.comb_count,
                        "ff": r.netlist.ff_count,
                        "latch": r.netlist.latch_count,
                        "buf_inv": r.netlist.buf_inv_count,
                        "delay": r.netlist.delay_cell_count,
                        "clock": r.netlist.clock_cell_count,
                        "tie": r.netlist.tie_count,
                        "diode": r.netlist.diode_count,
                        "tap_endcap": r.netlist.tap_endcap_count,
                        "filler_decap": r.netlist.filler_decap_count,
                    },
                }
            )
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(out_data, f, indent=2)
            f.write("\n")

    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
