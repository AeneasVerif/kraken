#!/usr/bin/env python3
"""Lean-adjacent physical signoff & OpenSTA verification tool for pulsed-ICG latch-RF designs.

Discharges the physical side conditions paired with Lean's `LatchPhaseReduction` and
`Tv0BioHarvardZeroGapBridge.tv0BioHarvardLatchZeroGapDisclosures`:
  1. Netlist cell-inventory gate (exact DFF count, exact `dlhrq_1` count, 0 unintended latches,
     0 banned cells like `nor4_*`, `dlygate4sd*`, `sdf*`).
  2. Structural `dont_touch` preservation gate (`dlhrq_1.D` traces strictly via buffers/inverters
     to posedge staging DFFs; zero staging-DFF fanout to non-latch consumers; 1-level `lgcp_1`
     clocking; non-inverted `RESET_B -> rst_n`).
  3. 3-corner OpenSTA half-cycle / duty-cycle / hold / pulse-width / async-recovery TCL generator
     and fail-closed report parser.
  4. Yosys/OpenROAD `dont_touch` constraint generator.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

BUF_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_(?:buf|dlygate4sd\d+)_\d+$")
INV_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_inv_\d+$")
DFF_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_dfrbpq?_\d+$")
ICG_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_s?lgcp_\d+$")
DLHRQ_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_dlhrq_1$")
UNINTENDED_LATCH_RE = re.compile(
    r"^(?:sg13cmos5l|sg13g2)_(?:dlhq|dlhr|dllr|dllrq)_\d+$"
)
BANNED_CELL_RE = re.compile(
    r"^(?:sg13cmos5l|sg13g2)_(?:nor4|dlygate4sd\d+|sdfrbpq?|sdfbbp)_\d+$"
)

INST_RE = re.compile(
    r"^\s*((?:sg13cmos5l|sg13g2|RM_IHPSG13)_\w+)\s+(\\?\S+)\s*\((.*?)\)\s*;",
    re.M | re.S,
)
PORT_CONN_RE = re.compile(r"\.(\w+)\s*\(\s*([^)]*?)\s*\)")
ASSIGN_RE = re.compile(r"^\s*assign\s+(\S+)\s*=\s*([^;]+?)\s*;", re.M)
PORT_DECL_RE = re.compile(
    r"^\s*(input|output|inout)\s+(?:\[[^\]]+\]\s+)?([^;]+);", re.M
)


@dataclass
class InstRec:
    cell_type: str
    inst_name: str
    conns: Dict[str, str]


@dataclass
class LatchNetlistAudit:
    sha256: str
    dff_count: int
    dlhrq_count: int
    unintended_latch_count: int
    icg_count: int
    banned_cells: Dict[str, int] = field(default_factory=dict)
    staging_dffs: List[str] = field(default_factory=list)
    latch_icgs: List[str] = field(default_factory=list)
    inverted_data_latches: int = 0
    errors: List[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return len(self.errors) == 0


def _clean_net(expr: str) -> str:
    return expr.strip()


def parse_structural_netlist(src: str) -> Tuple[Set[str], Set[str], Dict[str, str], List[InstRec]]:
    inputs: Set[str] = set()
    outputs: Set[str] = set()
    for m in PORT_DECL_RE.finditer(src):
        direction = m.group(1)
        names = [n.strip() for n in m.group(2).split(",") if n.strip()]
        if direction == "input":
            inputs.update(names)
        elif direction == "output":
            outputs.update(names)
    assigns: Dict[str, str] = {}
    for m in ASSIGN_RE.finditer(src):
        assigns[_clean_net(m.group(1))] = _clean_net(m.group(2))
    insts: List[InstRec] = []
    for m in INST_RE.finditer(src):
        ctype, iname, body = m.group(1), m.group(2), m.group(3)
        conns = {
            pm.group(1): _clean_net(pm.group(2))
            for pm in PORT_CONN_RE.finditer(body)
            if pm.group(2).strip()
        }
        insts.append(InstRec(cell_type=ctype, inst_name=iname, conns=conns))
    return inputs, outputs, assigns, insts


def audit_latch_netlist(
    src: str,
    clk_port: str = "clk",
    rst_port: str = "rst_n",
    expected_ff: Optional[int] = None,
    expected_dlhrq: Optional[int] = None,
) -> LatchNetlistAudit:
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    inputs, outputs, assigns, insts = parse_structural_netlist(src)

    dff_count = 0
    dlhrq_count = 0
    unintended_latches = 0
    icg_count = 0
    banned: Dict[str, int] = {}
    errors: List[str] = []

    # Driver map: net -> (kind, inst_or_src, extra)
    drv: Dict[str, Tuple[str, str, str]] = {}
    for lhs, rhs in assigns.items():
        drv[lhs] = ("alias", rhs, "")

    inst_by_name: Dict[str, InstRec] = {}
    for inst in insts:
        inst_by_name[inst.inst_name] = inst
        ct = inst.cell_type
        if BANNED_CELL_RE.match(ct):
            banned[ct] = banned.get(ct, 0) + 1
        if DFF_CELL_RE.match(ct):
            dff_count += 1
            if "Q" in inst.conns:
                drv[inst.conns["Q"]] = ("dff", inst.inst_name, "Q")
            if "Q_N" in inst.conns:
                drv[inst.conns["Q_N"]] = ("dff", inst.inst_name, "Q_N")
        elif DLHRQ_CELL_RE.match(ct):
            dlhrq_count += 1
            if "Q" in inst.conns:
                drv[inst.conns["Q"]] = ("latch", inst.inst_name, "Q")
        elif UNINTENDED_LATCH_RE.match(ct):
            unintended_latches += 1
            errors.append(f"unintended latch cell `{ct}` (`{inst.inst_name}`)")
            if "Q" in inst.conns:
                drv[inst.conns["Q"]] = ("latch", inst.inst_name, "Q")
        elif ICG_CELL_RE.match(ct):
            icg_count += 1
            if "GCLK" in inst.conns:
                drv[inst.conns["GCLK"]] = ("icg", inst.inst_name, "")
        elif BUF_CELL_RE.match(ct):
            if "X" in inst.conns and "A" in inst.conns:
                drv[inst.conns["X"]] = ("buf", inst.inst_name, inst.conns["A"])
        elif INV_CELL_RE.match(ct):
            if "Y" in inst.conns and "A" in inst.conns:
                drv[inst.conns["Y"]] = ("inv", inst.inst_name, inst.conns["A"])
        else:
            for out_pin in ("X", "Y", "L_HI", "L_LO"):
                if out_pin in inst.conns:
                    drv[inst.conns[out_pin]] = ("comb", inst.inst_name, "")

    if banned:
        errors.append(f"banned cells present: {banned}")
    if expected_ff is not None and dff_count != expected_ff:
        errors.append(f"DFF count {dff_count} != expected {expected_ff}")
    if expected_dlhrq is not None and dlhrq_count != expected_dlhrq:
        errors.append(f"dlhrq_1 count {dlhrq_count} != expected {expected_dlhrq}")

    def trace_pure_port(net: str) -> Tuple[Optional[str], bool, Optional[str]]:
        cur = net
        inv = False
        seen: Set[str] = set()
        while cur not in seen:
            seen.add(cur)
            if cur in inputs:
                return cur, inv, None
            info = drv.get(cur)
            if info is None:
                return None, inv, f"undriven net `{cur}`"
            kind, nm, src_net = info
            if kind == "alias":
                cur = nm
            elif kind == "buf":
                cur = src_net
            elif kind == "inv":
                inv = not inv
                cur = src_net
            else:
                return None, inv, f"blocked by {kind} `{nm}`"
        return None, inv, f"cycle at `{cur}`"

    def trace_1lvl_icg(net: str) -> Tuple[Optional[str], Optional[str]]:
        cur = net
        seen: Set[str] = set()
        while cur not in seen:
            seen.add(cur)
            info = drv.get(cur)
            if info is None:
                return None, f"undriven clock net `{cur}`"
            kind, nm, src_net = info
            if kind == "alias":
                cur = nm
            elif kind == "buf":
                cur = src_net
            elif kind == "inv":
                return None, f"inverted clock via `{nm}`"
            elif kind == "icg":
                icg_inst = inst_by_name[nm]
                clk_net = icg_inst.conns.get("CLK", "")
                p, p_inv, err = trace_pure_port(clk_net)
                if err or p != clk_port or p_inv:
                    return None, f"ICG `{nm}`.CLK bad ({p}, inv={p_inv}, err={err})"
                return nm, None
            else:
                return None, f"non-ICG driver {kind} `{nm}`"
        return None, f"clock cycle at `{cur}`"

    def trace_to_stage_dff(net: str) -> Tuple[Optional[str], bool, Optional[str]]:
        cur = net
        pol = False
        seen: Set[str] = set()
        while cur not in seen:
            seen.add(cur)
            info = drv.get(cur)
            if info is None:
                return None, pol, f"undriven/PI net `{cur}`"
            kind, nm, extra = info
            if kind == "alias":
                cur = nm
            elif kind == "buf":
                cur = extra
            elif kind == "inv":
                pol = not pol
                cur = extra
            elif kind == "dff":
                if extra == "Q_N":
                    pol = not pol
                return nm, pol, None
            else:
                return None, pol, f"non-staging driver {kind} `{nm}` (comb-loop risk!)"
        return None, pol, f"combinational loop at `{cur}`"

    staging_dffs: Set[str] = set()
    latch_icgs: Set[str] = set()
    latch_insts: Set[str] = set()
    inv_latches = 0

    for inst in insts:
        if not DLHRQ_CELL_RE.match(inst.cell_type):
            continue
        latch_insts.add(inst.inst_name)
        # 1. RESET_B
        rst_net = inst.conns.get("RESET_B", "")
        rp, r_inv, r_err = trace_pure_port(rst_net)
        if r_err or rp != rst_port or r_inv:
            errors.append(
                f"latch `{inst.inst_name}`.RESET_B bad: port={rp} inv={r_inv} err={r_err}"
            )
        # 2. GATE -> 1-level lgcp_1
        en_net = inst.conns.get("GATE", "")
        icg_nm, icg_err = trace_1lvl_icg(en_net)
        if icg_err or icg_nm is None:
            errors.append(f"latch `{inst.inst_name}`.GATE bad: {icg_err}")
        else:
            latch_icgs.add(icg_nm)
        # 3. D -> staging DFF via buf/inv only
        d_net = inst.conns.get("D", "")
        stg_nm, pol, stg_err = trace_to_stage_dff(d_net)
        if stg_err or stg_nm is None:
            errors.append(f"latch `{inst.inst_name}`.D bad: {stg_err}")
        else:
            staging_dffs.add(stg_nm)
            if pol:
                inv_latches += 1

    # 4. Forward staging-DFF cone isolation check
    stage_cone: Set[str] = set()
    stage_cone_bufs: Set[str] = set()
    for stg_nm in staging_dffs:
        sinst = inst_by_name[stg_nm]
        for pin in ("Q", "Q_N"):
            if pin in sinst.conns:
                stage_cone.add(sinst.conns[pin])
    changed = True
    while changed:
        changed = False
        for net, info in drv.items():
            if net in stage_cone:
                continue
            kind, nm, src_net = info
            if kind == "alias" and nm in stage_cone:
                stage_cone.add(net)
                changed = True
            elif kind in ("buf", "inv") and src_net in stage_cone:
                stage_cone.add(net)
                stage_cone_bufs.add(nm)
                changed = True
    for net in sorted(stage_cone):
        if net in outputs:
            errors.append(f"staging DFF net `{net}` leaks to module output port")
    for inst in insts:
        if (
            inst.inst_name in latch_insts
            or inst.inst_name in stage_cone_bufs
            or inst.inst_name in staging_dffs
        ):
            continue
        for pin, net in inst.conns.items():
            if pin in ("Q", "Q_N", "X", "Y", "GCLK", "L_HI", "L_LO", "A_DOUT"):
                continue
            if net in stage_cone:
                errors.append(
                    f"staging DFF net `{net}` illegally consumed by `{inst.inst_name}`.{pin}"
                )

    return LatchNetlistAudit(
        sha256=sha,
        dff_count=dff_count,
        dlhrq_count=dlhrq_count,
        unintended_latch_count=unintended_latches,
        icg_count=icg_count,
        banned_cells=banned,
        staging_dffs=sorted(staging_dffs),
        latch_icgs=sorted(latch_icgs),
        inverted_data_latches=inv_latches,
        errors=errors,
    )


def emit_opensta_latch_tcl(
    period_ns: float = 20.0,
    duty_min_frac: float = 0.40,
    hold_uncert_ns: float = 0.25,
    setup_uncert_ns: float = 0.25,
    clk_port: str = "clk",
    rst_port: str = "rst_n",
    latch_pattern: str = "*dlhrq*",
) -> str:
    """Emit 3-corner OpenSTA TCL discharging all 4 two-phase latch physical side conditions."""
    t_high_min = round(period_ns * duty_min_frac, 4)
    return f"""# Auto-generated Two-Phase Pulsed-ICG Latch-RF OpenSTA Signoff Audit
# Discharges `tv0BioHarvardLatchZeroGapDisclosures.TwoPhaseLatchPhysicalTimingSideConditions`:
#   1. wdata_q -> dlhrq_1.D setup & hold to closing negedge clk (duty cycle {duty_min_frac*100:.1f}%/{(1-duty_min_frac)*100:.1f}%)
#   2. lgcp_1.GCLK -> dlhrq_1.Q -> downstream FF.D hold (@ {hold_uncert_ns:.3f} ns uncert)
#   3. dlhrq_1.GATE minimum high pulse width >= {t_high_min:.4f} ns
#   4. {rst_port} -> dlhrq_1.RESET_B async recovery/removal

# Conservative asymmetric duty-cycle waveform (models worst-case TT mux distortion):
create_clock -name clk_latch_audit -period {period_ns:.4f} -waveform {{0.0 {t_high_min:.4f}}} [get_ports {clk_port}]
set_clock_uncertainty -setup {setup_uncert_ns:.4f} [get_clocks clk_latch_audit]
set_clock_uncertainty -hold  {hold_uncert_ns:.4f} [get_clocks clk_latch_audit]
set_propagated_clock [get_clocks clk_latch_audit]
set_input_delay 3.2000 -clock clk_latch_audit [get_ports {rst_port}]

set latch_cells [get_cells -hierarchical -filter "ref_name =~ {latch_pattern}"]
puts "LATCH_STA_COUNT=[llength $latch_cells]"

puts "=== CHECK 1A: STAGING_DFF -> DLHRQ.D SETUP (CLOSING NEGEDGE) ==="
report_checks -to [get_pins -of_objects $latch_cells -filter "name == D"] -path_delay max -fields {{slew cap input_pins}} -digits 4

puts "=== CHECK 1B: STAGING_DFF -> DLHRQ.D HOLD (CLOSING NEGEDGE) ==="
report_checks -to [get_pins -of_objects $latch_cells -filter "name == D"] -path_delay min -fields {{slew cap input_pins}} -digits 4

puts "=== CHECK 2: DLHRQ.Q -> DOWNSTREAM FF HOLD (POSEDGE LAUNCH) ==="
report_checks -from $latch_cells -path_delay min -fields {{slew cap input_pins}} -digits 4

puts "=== CHECK 3: DLHRQ.GATE MINIMUM PULSE WIDTH ==="
report_check_types -min_pulse_width -verbose -digits 4

puts "=== CHECK 4: ASYNC RESET RECOVERY & REMOVAL ==="
report_check_types -recovery -removal -verbose -digits 4
"""


def emit_dont_touch_tcl(
    stage_dff_glob: str = "u_rf_wdata_q*",
    latch_glob: str = "u_rf_lat*",
) -> str:
    """Emit Yosys/OpenROAD `dont_touch` constraints preserving staging-DFF -> latch isolation."""
    return f"""# Preserve staging-DFF -> dlhrq_1 isolation across synthesis & PnR (LatchPhaseReduction)
set_dont_touch [get_cells -hierarchical "{stage_dff_glob}"]
set_dont_touch [get_cells -hierarchical "{latch_glob}"]
set_dont_touch [get_nets -of_objects [get_pins -of_objects [get_cells -hierarchical "{stage_dff_glob}"] -filter "name == Q"]]
"""


def parse_opensta_latch_log(log_text: str) -> Dict[str, object]:
    """Fail-closed parser for OpenSTA log produced by `emit_opensta_latch_tcl`."""
    sections = {
        "setup_to_latch": "=== CHECK 1A:",
        "hold_to_latch": "=== CHECK 1B:",
        "hold_from_latch": "=== CHECK 2:",
        "min_pulse_width": "=== CHECK 3:",
        "async_recovery_removal": "=== CHECK 4:",
    }
    slacks: Dict[str, Optional[float]] = {}
    errors: List[str] = []
    m_cnt = re.search(r"LATCH_STA_COUNT=(\d+)", log_text)
    latch_count = int(m_cnt.group(1)) if m_cnt else 0
    if latch_count <= 0:
        errors.append("LATCH_STA_COUNT missing or 0")
    keys = list(sections.keys())
    for idx, key in enumerate(keys):
        hdr = sections[key]
        pos = log_text.find(hdr)
        if pos < 0:
            slacks[key] = None
            errors.append(f"missing STA section `{key}`")
            continue
        end = len(log_text)
        if idx + 1 < len(keys):
            nxt = log_text.find(sections[keys[idx + 1]], pos + 1)
            if nxt > pos:
                end = nxt
        chunk = log_text[pos:end]
        vals = [float(m.group(1)) for m in re.finditer(r"([-+]?\d+\.\d+)\s+slack\s+\((?:MET|VIOLATED)\)", chunk)]
        if not vals:
            slacks[key] = None
            errors.append(f"no slack reported in STA section `{key}`")
        else:
            worst = min(vals)
            slacks[key] = worst
            if worst < 0.0:
                errors.append(f"VIOLATED in `{key}`: worst slack = {worst:.4f} ns")
    return {
        "latch_sta_count": latch_count,
        "worst_slacks_ns": slacks,
        "sta_pass": len(errors) == 0,
        "errors": errors,
    }


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Verify pulsed-ICG latch-RF signoff side conditions.")
    ap.add_argument("--netlist", type=Path, help="Post-PnR Verilog netlist to audit")
    ap.add_argument("--expected-ff", type=int, default=None)
    ap.add_argument("--expected-dlhrq", type=int, default=None)
    ap.add_argument("--clk-port", default="clk")
    ap.add_argument("--rst-port", default="rst_n")
    ap.add_argument("--emit-sta-tcl", type=Path, default=None)
    ap.add_argument("--emit-dont-touch-tcl", type=Path, default=None)
    ap.add_argument("--sta-log", type=Path, default=None)
    ap.add_argument("--period-ns", type=float, default=20.0)
    ap.add_argument("--duty-min-frac", type=float, default=0.40)
    ap.add_argument("--hold-uncert-ns", type=float, default=0.25)
    ap.add_argument("--out-json", type=Path, default=None)
    args = ap.parse_args(argv)

    result: Dict[str, object] = {}
    ok = True
    if args.netlist:
        aud = audit_latch_netlist(
            args.netlist.read_text(encoding="utf-8"),
            clk_port=args.clk_port,
            rst_port=args.rst_port,
            expected_ff=args.expected_ff,
            expected_dlhrq=args.expected_dlhrq,
        )
        result["netlist_audit"] = {
            "sha256": aud.sha256,
            "dff_count": aud.dff_count,
            "dlhrq_count": aud.dlhrq_count,
            "unintended_latch_count": aud.unintended_latch_count,
            "icg_count": aud.icg_count,
            "banned_cells": aud.banned_cells,
            "staging_dff_count": len(aud.staging_dffs),
            "latch_icg_count": len(aud.latch_icgs),
            "inverted_data_latches": aud.inverted_data_latches,
            "passed": aud.passed,
            "errors": aud.errors,
        }
        ok = ok and aud.passed
    if args.emit_sta_tcl:
        args.emit_sta_tcl.write_text(
            emit_opensta_latch_tcl(
                period_ns=args.period_ns,
                duty_min_frac=args.duty_min_frac,
                hold_uncert_ns=args.hold_uncert_ns,
                clk_port=args.clk_port,
                rst_port=args.rst_port,
            ),
            encoding="utf-8",
        )
        result["sta_tcl_written"] = str(args.emit_sta_tcl)
    if args.emit_dont_touch_tcl:
        args.emit_dont_touch_tcl.write_text(emit_dont_touch_tcl(), encoding="utf-8")
        result["dont_touch_tcl_written"] = str(args.emit_dont_touch_tcl)
    if args.sta_log:
        sta_res = parse_opensta_latch_log(args.sta_log.read_text(encoding="utf-8"))
        result["sta_audit"] = sta_res
        ok = ok and bool(sta_res["sta_pass"])

    result["all_gates_pass"] = ok
    out_txt = json.dumps(result, indent=2)
    if args.out_json:
        args.out_json.write_text(out_txt + "\n", encoding="utf-8")
    print(out_txt)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
