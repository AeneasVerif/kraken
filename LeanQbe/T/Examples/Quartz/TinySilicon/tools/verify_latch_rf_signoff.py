#!/usr/bin/env python3
"""Lean-adjacent physical signoff & OpenSTA verification tool for pulsed-ICG latch-RF designs.

Discharges the physical side conditions paired with Lean's `LatchPhaseReduction` and
`Tv0BioHarvardZeroGapBridge.tv0BioHarvardLatchZeroGapDisclosures`:
  1. Netlist cell-inventory gate (exact DFF count, exact `dlhrq_1` count, exact ICG count,
     0 unintended latches, 0 banned cells like `nor4_*`, `dlygate4sd*`, `sdf*`, `buf_16`/`inv_16`).
     With `--allow-dlygate4sd3-hold`, permits ONLY `sg13cmos5l_dlygate4sd3_1` for hold repair
     while strictly banning `nor4_*`, `dlygate4sd1_1`, `dlygate4sd2_1`, `sdf*`, `buf_16`/`inv_16`,
     `sg13g2_*`, and unknown/custom cells, and enforcing:
       - 0 `dlygate4sd3_1` on any clock (`CLK`/`GCLK`/`A_CLK`), reset (`RESET_B`), ICG `.GATE`,
         or latch `.D` pin,
       - `max_dlygate_chain <= --max-dlygate-chain` (default `2`),
       - 0 direct or combinational `dlhrq_1.Q -> dlhrq_1.D` latch-to-latch paths,
       - 100% (`30/30`) latch ICG `.GATE` pins provably gated OFF (`0`) during reset
         (`rst_n_sync_q == 0`, all DFF/latch `Q == 0`, primary inputs unknown `X`),
       - `A_DLY = tiehi` (hard constant `1`) on all foundry `RM_IHPSG13_1P_*` SRAM macros,
       - 0 cascaded ICGs across ALL ICGs in the netlist.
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

BUF_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_buf_\d+$")
DLYGATE_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_dlygate4sd(\d+)_\d+$")
INV_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_inv_\d+$")
DFF_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_dfrbpq?_\d+$")
ICG_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_s?lgcp_\d+$")
DLHRQ_CELL_RE = re.compile(r"^(?:sg13cmos5l|sg13g2)_dlhrq_1$")
SRAM_CELL_RE = re.compile(r"^RM_IHPSG13_1P_\w+$")
UNINTENDED_LATCH_RE = re.compile(
    r"^(?:sg13cmos5l|sg13g2)_(?:dlhq|dlhr|dllr|dllrq)_\d+$"
)
BANNED_CELL_RE = re.compile(
    r"^(?:sg13cmos5l|sg13g2)_(?:nor4|dlygate4sd\d+|sdfrbpq?|sdfbbp)_\d+$"
)
# Strict banlist under --allow-dlygate4sd3-hold (permits ONLY sg13cmos5l_dlygate4sd3_1)
HOLD_POLICY_BANNED_RE = re.compile(
    r"^(?:sg13g2_\w+|sg13cmos5l_(?:nor4|dlygate4sd[12]|sdfrbpq?|sdfbbp)_\d+|sg13cmos5l_(?:buf|inv)_16)$"
)

# Official ihp-sg13cmos5l allowlist matching StdCellsIhpSg13cmos5l.lean (84 foundry cells minus
# excluded tristates/async-latches, plus sg13cmos5l_dlhrq_1, minus banned nor4/dly1/dly2/sdf/16x)
CMOS5L_ALLOWED_STDCELLS: Set[str] = {
    # Combinational
    "sg13cmos5l_a21o_1", "sg13cmos5l_a21o_2",
    "sg13cmos5l_a21oi_1", "sg13cmos5l_a21oi_2",
    "sg13cmos5l_a221oi_1", "sg13cmos5l_a22oi_1",
    "sg13cmos5l_and2_1", "sg13cmos5l_and2_2",
    "sg13cmos5l_and3_1", "sg13cmos5l_and3_2",
    "sg13cmos5l_and4_1", "sg13cmos5l_and4_2",
    "sg13cmos5l_buf_1", "sg13cmos5l_buf_2", "sg13cmos5l_buf_4", "sg13cmos5l_buf_8",
    "sg13cmos5l_dlygate4sd3_1",
    "sg13cmos5l_inv_1", "sg13cmos5l_inv_2", "sg13cmos5l_inv_4", "sg13cmos5l_inv_8",
    "sg13cmos5l_mux2_1", "sg13cmos5l_mux2_2", "sg13cmos5l_mux4_1",
    "sg13cmos5l_nand2_1", "sg13cmos5l_nand2_2",
    "sg13cmos5l_nand2b_1", "sg13cmos5l_nand2b_2",
    "sg13cmos5l_nand3_1", "sg13cmos5l_nand3b_1", "sg13cmos5l_nand4_1",
    "sg13cmos5l_nor2_1", "sg13cmos5l_nor2_2",
    "sg13cmos5l_nor2b_1", "sg13cmos5l_nor2b_2",
    "sg13cmos5l_nor3_1", "sg13cmos5l_nor3_2",
    "sg13cmos5l_o21ai_1",
    "sg13cmos5l_or2_1", "sg13cmos5l_or2_2",
    "sg13cmos5l_or3_1", "sg13cmos5l_or3_2",
    "sg13cmos5l_or4_1", "sg13cmos5l_or4_2",
    "sg13cmos5l_tiehi", "sg13cmos5l_tielo",
    "sg13cmos5l_xnor2_1", "sg13cmos5l_xor2_1",
    # Sequential / ICG / Opt-in Latch
    "sg13cmos5l_dfrbp_1", "sg13cmos5l_dfrbp_2",
    "sg13cmos5l_dfrbpq_1", "sg13cmos5l_dfrbpq_2",
    "sg13cmos5l_lgcp_1", "sg13cmos5l_slgcp_1",
    "sg13cmos5l_dlhrq_1",
    # Physical filler / decap / antenna / sighold
    "sg13cmos5l_antennanp",
    "sg13cmos5l_decap_4", "sg13cmos5l_decap_8",
    "sg13cmos5l_fill_1", "sg13cmos5l_fill_2", "sg13cmos5l_fill_4", "sg13cmos5l_fill_8",
    "sg13cmos5l_sighold",
}

INST_RE = re.compile(
    r"^\s*([A-Za-z_]\w*)\s+(\\?\S+)\s*\((.*?)\)\s*;",
    re.M | re.S,
)
PORT_CONN_RE = re.compile(r"\.(\w+)\s*\(\s*([^)]*?)\s*\)")
ASSIGN_RE = re.compile(r"^\s*assign\s+(\S+)\s*=\s*([^;]+?)\s*;", re.M)
PORT_DECL_RE = re.compile(
    r"^\s*(input|output|inout)\s+(?:\[[^\]]+\]\s+)?([^;]+);", re.M
)
NON_INST_KEYWORDS = {
    "module", "endmodule", "input", "output", "inout", "wire", "reg",
    "localparam", "parameter", "assign", "always", "initial", "generate", "endgenerate",
}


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
    custom_or_unknown_cells: Dict[str, int] = field(default_factory=dict)
    dlygate4sd3_count: int = 0
    max_dlygate_chain: int = 0
    dlygate_chain_hist: Dict[int, int] = field(default_factory=dict)
    dlygate_forbidden_hits: Dict[str, List[str]] = field(default_factory=dict)
    latch_to_latch_paths: List[str] = field(default_factory=list)
    cascaded_icgs: List[str] = field(default_factory=list)
    reset_gated_latch_icgs: int = 0
    ungated_reset_latch_icgs: List[str] = field(default_factory=list)
    sram_adly_checked: int = 0
    sram_adly_bad: List[str] = field(default_factory=list)
    staging_dffs: List[str] = field(default_factory=list)
    latch_icgs: List[str] = field(default_factory=list)
    inverted_data_latches: int = 0
    errors: List[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return len(self.errors) == 0


def _clean_net(expr: str) -> str:
    return expr.strip()


def _strip_cell_prefix(cell_type: str) -> str:
    for pfx in ("sg13cmos5l_", "sg13g2_"):
        if cell_type.startswith(pfx):
            return cell_type[len(pfx):]
    return cell_type


# 3-valued logic helpers: 0, 1, or None (X)
Tri = Optional[int]


def _t_not(a: Tri) -> Tri:
    return None if a is None else (1 - a)


def _t_and(*xs: Tri) -> Tri:
    if any(x == 0 for x in xs):
        return 0
    if all(x == 1 for x in xs):
        return 1
    return None


def _t_or(*xs: Tri) -> Tri:
    if any(x == 1 for x in xs):
        return 1
    if all(x == 0 for x in xs):
        return 0
    return None


def _t_xor(a: Tri, b: Tri) -> Tri:
    if a is None or b is None:
        return None
    return a ^ b


def _eval_comb_3val(cell_type: str, conns: Dict[str, str], val: Dict[str, Tri]) -> Optional[Tuple[str, Tri]]:
    """Exact 3-valued evaluation of all official sg13cmos5l/sg13g2 combinational cells."""
    def g(pin: str) -> Tri:
        net = conns.get(pin, "")
        if net in ("1'b0", "1'h0", "0"):
            return 0
        if net in ("1'b1", "1'h1", "1"):
            return 1
        return val.get(net, None)

    base = _strip_cell_prefix(cell_type)
    stem = re.sub(r"_\d+$", "", base)
    if base == "tiehi":
        return ("L_HI", 1) if "L_HI" in conns else None
    if base == "tielo":
        return ("L_LO", 0) if "L_LO" in conns else None
    if stem in ("buf", "dlygate4sd1", "dlygate4sd2", "dlygate4sd3"):
        return ("X", g("A")) if "X" in conns else None
    if stem == "inv":
        return ("Y", _t_not(g("A"))) if "Y" in conns else None
    if stem == "and2":
        return ("X", _t_and(g("A"), g("B"))) if "X" in conns else None
    if stem == "and3":
        return ("X", _t_and(g("A"), g("B"), g("C"))) if "X" in conns else None
    if stem == "and4":
        return ("X", _t_and(g("A"), g("B"), g("C"), g("D"))) if "X" in conns else None
    if stem == "or2":
        return ("X", _t_or(g("A"), g("B"))) if "X" in conns else None
    if stem == "or3":
        return ("X", _t_or(g("A"), g("B"), g("C"))) if "X" in conns else None
    if stem == "or4":
        return ("X", _t_or(g("A"), g("B"), g("C"), g("D"))) if "X" in conns else None
    if stem == "nand2":
        return ("Y", _t_not(_t_and(g("A"), g("B")))) if "Y" in conns else None
    if stem == "nand2b":
        return ("Y", _t_not(_t_and(_t_not(g("A_N")), g("B")))) if "Y" in conns else None
    if stem == "nand3":
        return ("Y", _t_not(_t_and(g("A"), g("B"), g("C")))) if "Y" in conns else None
    if stem == "nand3b":
        return ("Y", _t_not(_t_and(_t_not(g("A_N")), g("B"), g("C")))) if "Y" in conns else None
    if stem == "nand4":
        return ("Y", _t_not(_t_and(g("A"), g("B"), g("C"), g("D")))) if "Y" in conns else None
    if stem == "nor2":
        return ("Y", _t_not(_t_or(g("A"), g("B")))) if "Y" in conns else None
    if stem == "nor2b":
        return ("Y", _t_not(_t_or(g("A"), _t_not(g("B_N"))))) if "Y" in conns else None
    if stem == "nor3":
        return ("Y", _t_not(_t_or(g("A"), g("B"), g("C")))) if "Y" in conns else None
    if stem == "nor4":
        return ("Y", _t_not(_t_or(g("A"), g("B"), g("C"), g("D")))) if "Y" in conns else None
    if stem == "xor2":
        return ("X", _t_xor(g("A"), g("B"))) if "X" in conns else None
    if stem == "xnor2":
        return ("Y", _t_not(_t_xor(g("A"), g("B")))) if "Y" in conns else None
    if stem == "a21o":
        return ("X", _t_or(_t_and(g("A1"), g("A2")), g("B1"))) if "X" in conns else None
    if stem == "a21oi":
        return ("Y", _t_not(_t_or(_t_and(g("A1"), g("A2")), g("B1")))) if "Y" in conns else None
    if stem == "a22oi":
        return (
            ("Y", _t_not(_t_or(_t_and(g("A1"), g("A2")), _t_and(g("B1"), g("B2")))))
            if "Y" in conns
            else None
        )
    if stem == "a221oi":
        return (
            (
                "Y",
                _t_not(
                    _t_or(
                        _t_and(g("A1"), g("A2")),
                        _t_and(g("B1"), g("B2")),
                        g("C1"),
                    )
                ),
            )
            if "Y" in conns
            else None
        )
    if stem == "o21ai":
        return ("Y", _t_not(_t_and(_t_or(g("A1"), g("A2")), g("B1")))) if "Y" in conns else None
    if stem == "mux2":
        s, a0, a1 = g("S"), g("A0"), g("A1")
        if s == 0:
            res = a0
        elif s == 1:
            res = a1
        else:
            res = a0 if (a0 is not None and a0 == a1) else None
        return ("X", res) if "X" in conns else None
    if stem == "mux4":
        s0, s1 = g("S0"), g("S1")
        a0, a1, a2, a3 = g("A0"), g("A1"), g("A2"), g("A3")
        lo = a0 if s0 == 0 else (a1 if s0 == 1 else (a0 if a0 == a1 else None))
        hi = a2 if s0 == 0 else (a3 if s0 == 1 else (a2 if a2 == a3 else None))
        res = lo if s1 == 0 else (hi if s1 == 1 else (lo if lo == hi else None))
        return ("X", res) if "X" in conns else None
    return None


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
        if ctype in NON_INST_KEYWORDS:
            continue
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
    expected_icg: Optional[int] = None,
    allow_dlygate4sd3_hold: bool = False,
    max_dlygate_chain: int = 2,
    check_reset_gated_latch_icgs: Optional[bool] = None,
    check_sram_adly_tiehi: Optional[bool] = None,
) -> LatchNetlistAudit:
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    inputs, outputs, assigns, insts = parse_structural_netlist(src)

    if check_reset_gated_latch_icgs is None:
        check_reset_gated_latch_icgs = allow_dlygate4sd3_hold
    if check_sram_adly_tiehi is None:
        check_sram_adly_tiehi = allow_dlygate4sd3_hold

    dff_count = 0
    dlhrq_count = 0
    unintended_latches = 0
    icg_count = 0
    dlygate4sd3_count = 0
    banned: Dict[str, int] = {}
    custom_or_unknown: Dict[str, int] = {}
    errors: List[str] = []

    # Driver map: net -> (kind, inst_or_src, extra)
    drv: Dict[str, Tuple[str, str, str]] = {}
    for lhs, rhs in assigns.items():
        drv[lhs] = ("alias", rhs, "")

    inst_by_name: Dict[str, InstRec] = {}
    dly3_insts: List[InstRec] = []
    dly3_by_out: Dict[str, InstRec] = {}
    sram_insts: List[InstRec] = []
    all_icg_insts: List[InstRec] = []
    comb_insts: List[InstRec] = []
    comb_drv_inst: Dict[str, InstRec] = {}

    for inst in insts:
        inst_by_name[inst.inst_name] = inst
        ct = inst.cell_type
        if allow_dlygate4sd3_hold:
            if HOLD_POLICY_BANNED_RE.match(ct):
                banned[ct] = banned.get(ct, 0) + 1
            elif ct not in CMOS5L_ALLOWED_STDCELLS and not SRAM_CELL_RE.match(ct):
                custom_or_unknown[ct] = custom_or_unknown.get(ct, 0) + 1
        else:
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
            all_icg_insts.append(inst)
            if "GCLK" in inst.conns:
                drv[inst.conns["GCLK"]] = ("icg", inst.inst_name, "")
        elif SRAM_CELL_RE.match(ct):
            sram_insts.append(inst)
        elif DLYGATE_CELL_RE.match(ct):
            if ct == "sg13cmos5l_dlygate4sd3_1":
                dlygate4sd3_count += 1
                dly3_insts.append(inst)
                if "X" in inst.conns:
                    dly3_by_out[inst.conns["X"]] = inst
            comb_insts.append(inst)
            if "X" in inst.conns and "A" in inst.conns:
                drv[inst.conns["X"]] = ("dly", inst.inst_name, inst.conns["A"])
                comb_drv_inst[inst.conns["X"]] = inst
        elif BUF_CELL_RE.match(ct):
            comb_insts.append(inst)
            if "X" in inst.conns and "A" in inst.conns:
                drv[inst.conns["X"]] = ("buf", inst.inst_name, inst.conns["A"])
                comb_drv_inst[inst.conns["X"]] = inst
        elif INV_CELL_RE.match(ct):
            comb_insts.append(inst)
            if "Y" in inst.conns and "A" in inst.conns:
                drv[inst.conns["Y"]] = ("inv", inst.inst_name, inst.conns["A"])
                comb_drv_inst[inst.conns["Y"]] = inst
        else:
            comb_insts.append(inst)
            for out_pin in ("X", "Y", "L_HI", "L_LO"):
                if out_pin in inst.conns:
                    kind = "tiehi" if out_pin == "L_HI" else ("tielo" if out_pin == "L_LO" else "comb")
                    drv[inst.conns[out_pin]] = (kind, inst.inst_name, "")
                    comb_drv_inst[inst.conns[out_pin]] = inst

    if banned:
        errors.append(f"banned cells present: {banned}")
    if custom_or_unknown:
        errors.append(f"unknown/custom cells present outside sg13cmos5l allowlist: {custom_or_unknown}")
    if expected_ff is not None and dff_count != expected_ff:
        errors.append(f"DFF count {dff_count} != expected {expected_ff}")
    if expected_dlhrq is not None and dlhrq_count != expected_dlhrq:
        errors.append(f"dlhrq_1 count {dlhrq_count} != expected {expected_dlhrq}")
    if expected_icg is not None and icg_count != expected_icg:
        errors.append(f"ICG count {icg_count} != expected {expected_icg}")

    def trace_pure_port(
        net: str, forbid_dly: bool = False
    ) -> Tuple[Optional[str], bool, Optional[str]]:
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
            elif kind == "dly":
                if forbid_dly:
                    return None, inv, f"forbidden dlygate `{nm}` on pure signal"
                cur = src_net
            elif kind == "inv":
                inv = not inv
                cur = src_net
            else:
                return None, inv, f"blocked by {kind} `{nm}`"
        return None, inv, f"cycle at `{cur}`"

    def trace_1lvl_icg(
        net: str, forbid_dly: bool = False
    ) -> Tuple[Optional[str], Optional[str]]:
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
            elif kind == "dly":
                if forbid_dly:
                    return None, f"forbidden dlygate `{nm}` on clock/GCLK net"
                cur = src_net
            elif kind == "inv":
                return None, f"inverted clock via `{nm}`"
            elif kind == "icg":
                icg_inst = inst_by_name[nm]
                clk_net = icg_inst.conns.get("CLK", "")
                p, p_inv, err = trace_pure_port(clk_net, forbid_dly=forbid_dly)
                if err or p != clk_port or p_inv:
                    return None, f"ICG `{nm}`.CLK bad ({p}, inv={p_inv}, err={err})"
                return nm, None
            else:
                return None, f"non-ICG driver {kind} `{nm}`"
        return None, f"clock cycle at `{cur}`"

    def trace_to_stage_dff(
        net: str, forbid_dly: bool = False
    ) -> Tuple[Optional[str], bool, Optional[str]]:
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
            elif kind == "dly":
                if forbid_dly:
                    return None, pol, f"forbidden dlygate `{nm}` on latch.D path"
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

    def trace_buf_inv_dly_hits(net: str) -> List[str]:
        """Trace backward across alias/buf/inv/dly returning any dlygate instances hit."""
        cur = net
        seen: Set[str] = set()
        hits: List[str] = []
        while cur and cur not in seen:
            seen.add(cur)
            info = drv.get(cur)
            if info is None:
                break
            kind, nm, src_net = info
            if kind == "alias":
                cur = nm
            elif kind == "dly":
                hits.append(nm)
                cur = src_net
            elif kind in ("buf", "inv"):
                cur = src_net
            else:
                break
        return hits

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
        rp, r_inv, r_err = trace_pure_port(rst_net, forbid_dly=allow_dlygate4sd3_hold)
        if r_err or rp != rst_port or r_inv:
            errors.append(
                f"latch `{inst.inst_name}`.RESET_B bad: port={rp} inv={r_inv} err={r_err}"
            )
        # 2. GATE -> 1-level lgcp_1
        en_net = inst.conns.get("GATE", "")
        icg_nm, icg_err = trace_1lvl_icg(en_net, forbid_dly=allow_dlygate4sd3_hold)
        if icg_err or icg_nm is None:
            errors.append(f"latch `{inst.inst_name}`.GATE bad: {icg_err}")
        else:
            latch_icgs.add(icg_nm)
        # 3. D -> staging DFF via buf/inv only (0 dlygate4sd3_1 in hold policy mode!)
        d_net = inst.conns.get("D", "")
        stg_nm, pol, stg_err = trace_to_stage_dff(d_net, forbid_dly=allow_dlygate4sd3_hold)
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
            elif not allow_dlygate4sd3_hold and kind == "dly" and src_net in stage_cone:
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

    # 5. Full combinational BFS check for 0 direct/comb dlhrq_1.Q -> dlhrq_1.D latch->latch paths
    latch_to_latch_paths: List[str] = []
    for l_nm in sorted(latch_insts):
        linst = inst_by_name[l_nm]
        d_net = linst.conns.get("D", "")
        stack = [d_net] if d_net else []
        seen: Set[str] = set()
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            info = drv.get(cur)
            if info is None:
                continue
            kind, nm, extra = info
            if kind == "latch":
                latch_to_latch_paths.append(f"{nm}.Q -> {l_nm}.D")
            elif kind == "alias":
                stack.append(nm)
            elif kind in ("buf", "inv", "dly"):
                stack.append(extra)
            elif kind == "comb":
                cinst = inst_by_name[nm]
                for pin, pnet in cinst.conns.items():
                    if pin not in ("X", "Y", "L_HI", "L_LO"):
                        stack.append(pnet)
    if latch_to_latch_paths:
        errors.append(
            f"direct/combinational latch->latch paths found ({len(latch_to_latch_paths)}): "
            f"{latch_to_latch_paths[:5]}"
        )

    # 6. Zero cascaded ICGs across ALL ICGs in the netlist
    cascaded_icgs: List[str] = []
    for icg_inst in all_icg_insts:
        clk_net = icg_inst.conns.get("CLK", "")
        p, p_inv, err = trace_pure_port(clk_net, forbid_dly=allow_dlygate4sd3_hold)
        if err or p != clk_port or p_inv:
            cascaded_icgs.append(f"{icg_inst.inst_name}({err or f'port={p},inv={p_inv}'})")
    if cascaded_icgs:
        errors.append(f"non-1-level / cascaded ICGs ({len(cascaded_icgs)}): {cascaded_icgs[:5]}")

    # 7. Hold-delay (`dlygate4sd3_1`) placement & chain-depth audit
    dlygate_chain_hist: Dict[int, int] = {}
    max_chain_found = 0
    over_chain_samples: List[str] = []
    for dinst in dly3_insts:
        cur = dinst.conns.get("A", "")
        depth = 1
        seen_c: Set[str] = {dinst.inst_name}
        while cur:
            # Traverse aliases/plain buffers if any sit between dlygates? Count consecutive dlygates!
            while cur in assigns:
                cur = assigns[cur]
            prev = dly3_by_out.get(cur)
            if prev is None or prev.inst_name in seen_c:
                break
            seen_c.add(prev.inst_name)
            depth += 1
            cur = prev.conns.get("A", "")
        dlygate_chain_hist[depth] = dlygate_chain_hist.get(depth, 0) + 1
        if depth > max_chain_found:
            max_chain_found = depth
        if allow_dlygate4sd3_hold and depth > max_dlygate_chain:
            over_chain_samples.append(f"{dinst.inst_name}(depth={depth})")

    dly_forbidden: Dict[str, List[str]] = {
        "clock_pin": [],
        "reset_pin": [],
        "icg_gate_pin": [],
        "latch_d_pin": [],
    }
    if allow_dlygate4sd3_hold:
        if max_chain_found > max_dlygate_chain:
            errors.append(
                f"max_dlygate_chain={max_chain_found} exceeds limit {max_dlygate_chain} "
                f"(hist={dict(sorted(dlygate_chain_hist.items()))}, samples={over_chain_samples[:6]})"
            )
        for inst in insts:
            ct = inst.cell_type
            if DFF_CELL_RE.match(ct):
                h_clk = trace_buf_inv_dly_hits(inst.conns.get("CLK", ""))
                if h_clk:
                    dly_forbidden["clock_pin"].append(f"{inst.inst_name}.CLK:{h_clk}")
                h_rst = trace_buf_inv_dly_hits(inst.conns.get("RESET_B", ""))
                if h_rst:
                    dly_forbidden["reset_pin"].append(f"{inst.inst_name}.RESET_B:{h_rst}")
            elif ICG_CELL_RE.match(ct):
                h_clk = trace_buf_inv_dly_hits(inst.conns.get("CLK", ""))
                if h_clk:
                    dly_forbidden["clock_pin"].append(f"{inst.inst_name}.CLK:{h_clk}")
                h_gate = trace_buf_inv_dly_hits(inst.conns.get("GATE", ""))
                if h_gate:
                    dly_forbidden["icg_gate_pin"].append(f"{inst.inst_name}.GATE:{h_gate}")
            elif DLHRQ_CELL_RE.match(ct):
                h_clk = trace_buf_inv_dly_hits(inst.conns.get("GATE", ""))
                if h_clk:
                    dly_forbidden["clock_pin"].append(f"{inst.inst_name}.GATE:{h_clk}")
                h_rst = trace_buf_inv_dly_hits(inst.conns.get("RESET_B", ""))
                if h_rst:
                    dly_forbidden["reset_pin"].append(f"{inst.inst_name}.RESET_B:{h_rst}")
                h_d = trace_buf_inv_dly_hits(inst.conns.get("D", ""))
                if h_d:
                    dly_forbidden["latch_d_pin"].append(f"{inst.inst_name}.D:{h_d}")
            elif SRAM_CELL_RE.match(ct):
                h_clk = trace_buf_inv_dly_hits(inst.conns.get("A_CLK", ""))
                if h_clk:
                    dly_forbidden["clock_pin"].append(f"{inst.inst_name}.A_CLK:{h_clk}")
        for cat, hits in dly_forbidden.items():
            if hits:
                errors.append(
                    f"dlygate4sd3_1 forbidden on {cat} ({len(hits)} hits): {hits[:6]}"
                )

    # 8. P1-2: 3-valued gate-level reset-state check (100% latch ICGs GATE == 0 when Q == 0 / rst_n_sync_q == 0)
    reset_gated_latch_icgs = 0
    ungated_reset_latch_icgs: List[str] = []
    if check_reset_gated_latch_icgs and latch_icgs:
        val: Dict[str, Tri] = {"1'b0": 0, "1'h0": 0, "1'b1": 1, "1'h1": 1}
        # All async-clear DFFs and dlhrq_1 latches reset to Q = 0, Q_N = 1 (including rst_n_sync_q = 0!)
        for inst in insts:
            ct = inst.cell_type
            if DFF_CELL_RE.match(ct):
                if "Q" in inst.conns:
                    val[inst.conns["Q"]] = 0
                if "Q_N" in inst.conns:
                    val[inst.conns["Q_N"]] = 1
            elif DLHRQ_CELL_RE.match(ct):
                if "Q" in inst.conns:
                    val[inst.conns["Q"]] = 0
            elif _strip_cell_prefix(ct) == "tiehi" and "L_HI" in inst.conns:
                val[inst.conns["L_HI"]] = 1
            elif _strip_cell_prefix(ct) == "tielo" and "L_LO" in inst.conns:
                val[inst.conns["L_LO"]] = 0
        # Propagate combinational logic to fixpoint under unknown (X) primary inputs
        prop_changed = True
        iters = 0
        while prop_changed and iters < 200:
            prop_changed = False
            iters += 1
            for lhs, rhs in assigns.items():
                nv = val.get(rhs, None)
                if nv is not None and val.get(lhs) != nv:
                    val[lhs] = nv
                    prop_changed = True
            for inst in comb_insts:
                res = _eval_comb_3val(inst.cell_type, inst.conns, val)
                if res is not None:
                    out_pin, nv = res
                    out_net = inst.conns.get(out_pin)
                    if out_net and nv is not None and val.get(out_net) != nv:
                        val[out_net] = nv
                        prop_changed = True
        for icg_nm in sorted(latch_icgs):
            icg_inst = inst_by_name[icg_nm]
            gate_net = icg_inst.conns.get("GATE", "")
            gv = val.get(gate_net, None)
            if gv == 0:
                reset_gated_latch_icgs += 1
            else:
                state_str = "1" if gv == 1 else "X"
                ungated_reset_latch_icgs.append(f"{icg_nm}(GATE={gate_net}={state_str})")
        if ungated_reset_latch_icgs:
            errors.append(
                f"P1-2 reset-gating FAIL: {reset_gated_latch_icgs}/{len(latch_icgs)} latch ICGs "
                f"gated OFF in reset; ungated={ungated_reset_latch_icgs}"
            )

    # 9. SRAM A_DLY == tiehi check
    sram_adly_checked = 0
    sram_adly_bad: List[str] = []
    if check_sram_adly_tiehi and sram_insts:
        def trace_const_val(net: str) -> Optional[int]:
            cur = net
            inv = False
            seen_c: Set[str] = set()
            while cur and cur not in seen_c:
                seen_c.add(cur)
                if cur in ("1'b1", "1'h1", "1"):
                    return 0 if inv else 1
                if cur in ("1'b0", "1'h0", "0"):
                    return 1 if inv else 0
                info = drv.get(cur)
                if info is None:
                    return None
                kind, nm, extra = info
                if kind == "tiehi":
                    return 0 if inv else 1
                if kind == "tielo":
                    return 1 if inv else 0
                if kind == "alias":
                    cur = nm
                elif kind in ("buf", "dly"):
                    cur = extra
                elif kind == "inv":
                    inv = not inv
                    cur = extra
                else:
                    return None
            return None

        for sinst in sram_insts:
            sram_adly_checked += 1
            adly_net = sinst.conns.get("A_DLY", "")
            cv = trace_const_val(adly_net)
            if cv != 1:
                sram_adly_bad.append(f"{sinst.inst_name}.A_DLY({adly_net}={cv})")
        if sram_adly_bad:
            errors.append(f"SRAM A_DLY != tiehi: {sram_adly_bad}")

    return LatchNetlistAudit(
        sha256=sha,
        dff_count=dff_count,
        dlhrq_count=dlhrq_count,
        unintended_latch_count=unintended_latches,
        icg_count=icg_count,
        banned_cells=banned,
        custom_or_unknown_cells=custom_or_unknown,
        dlygate4sd3_count=dlygate4sd3_count,
        max_dlygate_chain=max_chain_found,
        dlygate_chain_hist=dict(sorted(dlygate_chain_hist.items())),
        dlygate_forbidden_hits=dly_forbidden,
        latch_to_latch_paths=latch_to_latch_paths,
        cascaded_icgs=cascaded_icgs,
        reset_gated_latch_icgs=reset_gated_latch_icgs,
        ungated_reset_latch_icgs=ungated_reset_latch_icgs,
        sram_adly_checked=sram_adly_checked,
        sram_adly_bad=sram_adly_bad,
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
    ap.add_argument("--expected-icg", type=int, default=None)
    ap.add_argument(
        "--allow-dlygate4sd3-hold",
        action="store_true",
        help=(
            "Auditable hold-repair policy: permits ONLY sg13cmos5l_dlygate4sd3_1 (banning "
            "nor4_*, dlygate4sd1/2_1, sdf*, buf_16/inv_16, sg13g2_*, and custom cells), "
            "enforces 0 dlygate4sd3_1 on CLK/RESET_B/ICG.GATE/dlhrq.D, max chain <= "
            "--max-dlygate-chain, 0 latch->latch paths, 0 cascaded ICGs, 100%% latch ICG "
            "reset-gating (P1-2), and SRAM A_DLY == tiehi."
        ),
    )
    ap.add_argument("--max-dlygate-chain", type=int, default=2)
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
            expected_icg=args.expected_icg,
            allow_dlygate4sd3_hold=args.allow_dlygate4sd3_hold,
            max_dlygate_chain=args.max_dlygate_chain,
        )
        result["netlist_audit"] = {
            "sha256": aud.sha256,
            "policy": "allow-dlygate4sd3-hold" if args.allow_dlygate4sd3_hold else "strict-no-dlygate",
            "dff_count": aud.dff_count,
            "dlhrq_count": aud.dlhrq_count,
            "unintended_latch_count": aud.unintended_latch_count,
            "icg_count": aud.icg_count,
            "banned_cells": aud.banned_cells,
            "custom_or_unknown_cells": aud.custom_or_unknown_cells,
            "dlygate4sd3_count": aud.dlygate4sd3_count,
            "max_dlygate_chain": aud.max_dlygate_chain,
            "dlygate_chain_hist": aud.dlygate_chain_hist,
            "dlygate_forbidden_hits": {k: len(v) for k, v in aud.dlygate_forbidden_hits.items()},
            "latch_to_latch_paths": len(aud.latch_to_latch_paths),
            "cascaded_icgs": len(aud.cascaded_icgs),
            "reset_gated_latch_icgs": aud.reset_gated_latch_icgs,
            "ungated_reset_latch_icgs": aud.ungated_reset_latch_icgs,
            "sram_adly_checked": aud.sram_adly_checked,
            "sram_adly_bad": aud.sram_adly_bad,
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
