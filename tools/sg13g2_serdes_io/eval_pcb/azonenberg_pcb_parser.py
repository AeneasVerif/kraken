#!/usr/bin/env python3
"""KiCad 8 S-Expression Schematic Netlister & Raw CCW `.kicad_pcb` Geometry Auditor.

Companion parser module imported by `eval_pcb/verify_azonenberg_checklist.py`.
Implements exact KiCad 8 CCW (`trigo.cpp`) footprint/pad transforms, full-bbox
silkscreen collision auditing, Murata/ATC capacitor MPN dielectric & voltage
decoding, and dual-mode workspace snapshot loading (`live_full_pcb` vs
`staged_manifest`). Zero hardcoded user paths or raw UUID literals.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import re
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

CARRIER_SMA_REFS = frozenset({
    "J1", "J2", "J6", "J7", "J9", "J12", "J13", "J14", "J15", "J16", "J17", "J18",
})
COMBO_K_REFS = frozenset({"J21", "J22", "J23", "J24", "J25", "J26"})

MURATA_DIEL = {"5C": "C0G", "R7": "X7R", "R6": "X5R"}
MURATA_VOLT = {"1C": 16.0, "1E": 25.0, "1H": 50.0, "1A": 10.0, "0J": 6.3}

# Authoritative schematic net operating voltages (V, signed) for real C/V derating checks
RAIL_VOLTAGE_V: Dict[str, float] = {
    "+5V0_IN": 5.0, "+5V0_ANA": 5.0, "+5V0_RAW": 5.0, "+5V0_FUSED": 5.0,
    "+5V0_BENCH_RAW": 5.0, "+5V0_USB_RAW": 5.0, "PMOS_RP_G": 5.0, "SMA2_AC_PRE": 5.0,
    "-5V0_ANA": -5.0, "CP_FLY_P": 5.0, "CP_FLY_N": -5.0,
    "+3V3_IO": 3.3, "FT_3V3": 3.3, "FT_VPHY": 3.3, "FT_VPLL": 3.3, "PMOD_VCC": 3.3,
    "VAPWR_LDO": 3.3, "VAPWR_PRE_BT": 3.3, "VAPWR_DUT": 3.3, "VAPWR_SET": 3.3,
    "PAD_VAPWR_S2": 3.3, "SNUB_VAPWR_S2": 3.3, "SNUB_MID": 3.3,
    "UA1_VCO_DIV_ANA": 3.3, "DIV_MUX_PRE": 3.3, "SMA1_RF_IN": 3.3,
    "VREF_2V50": 2.5, "VREF_CL_MID": 2.5, "DAC_VREF": 2.5, "REF_FILT": 2.5,
    "ADC_CAPA": 2.5, "ADC_VCM": 2.5, "ADC_AINP_FILT": 2.5, "RTD_P": 2.5, "RTD_N": 2.5,
    "FT_VCCA": 1.8, "FT_VCCCORE": 1.8, "FT_XCSI": 1.8, "FT_XCSO": 1.8,
    "U3_EXTCAP": 1.8, "U4_EXTCAP": 1.8, "U22_EXTCAP": 1.8, "ADC_CAPD": 1.8,
    "UA1_TAP_IN": 1.65, "CLK_AC_BIAS": 1.65, "ADC_AINN_1V25": 1.25,
    "VDPWR_LDO": 1.2, "VDPWR_DUT": 1.2, "VDPWR_SET": 1.2,
    "VCC_S3_LDO": 1.2, "VCC_S3_BUS": 1.2, "VCC_S3_SET": 1.2,
    "PAD_VDPWR_S1": 1.2, "PAD_VDPWR_S2": 1.2, "PAD_VDD_S3": 1.2,
    "PAD_VCC_S3": 1.2, "PAD_VDD_IO": 1.2, "SNUB_VDPWR_S1": 1.2, "SNUB_VCC_S3": 1.2,
    "PAD_TXP": 1.2, "PAD_TXN": 1.2, "PAD_RXP": 1.2, "PAD_RXN": 1.2,
    "S3_TX_K_P": 0.0, "S3_TX_K_N": 0.0, "S3_RX_K_P": 0.0, "S3_RX_K_N": 0.0,
    "SMA2_RF_OUT": 0.0, "GND": 0.0,
}

# Allowed IC supply voltage bounds (min_V, max_V) keyed by MPN substring
IC_SUPPLY_LIMITS: Dict[str, Tuple[float, float]] = {
    "LT3045": (1.8, 20.0), "AD5270": (2.7, 5.5), "INA228": (2.7, 5.5), "LDL1117": (2.6, 18.0),
    "SN74LVC": (1.65, 5.5), "TPS60403": (1.6, 5.5), "OPA320": (1.8, 5.5), "LTC6268": (3.1, 5.25),
    "LMH6702": (-5.5, 5.5), "REF6225": (2.9, 5.5), "DAC80504": (2.7, 5.5), "ADS127L11": (1.65, 5.5),
    "TMP117": (1.7, 5.5), "MAX31865": (3.0, 3.6), "TCA9534": (1.65, 5.5), "FT232HL": (2.97, 5.25),
    "IHP-SG13G2": (1.08, 3.35),
}

_SEC = {
    "G": "General", "PA": "Passive components", "PI": "Power supply / System power input",
    "PR": "Power supply / Regulators", "PD": "Power supply / Decoupling", "PG": "Power supply / General",
    "PE": "Power supply / Errata", "SD": "Signals / Digital", "SA": "Signals / Analog",
    "SC": "Signals / Clocks", "SS": "Signals / Strap/init pins", "SE": "Signals / External interface protection",
    "SR": "Signals / Debugging / reworkability", "TH": "Thermal", "LD": "Decoupling",
    "DFM": "DFM / yield enhancement", "FP": "Footprints", "DP": "Differential pairs",
    "HS": "High-speed signals", "PW": "Power", "AN": "Sensitive analog", "MC": "Mechanical",
    "SP": "Solder paste", "SM": "Solder mask", "SK": "Silkscreen", "FL": "Flex specific", "CM": "CAM production",
}

_SCH_RAW = [
    ("G", "CAD ERC 100% clean. If some errors are invalid due to toolchain quirks, each exception must be inspected and signed off as invalid."),
    ("G", "Verify pin numbers of all schematic symbols against datasheet or external interface specification document (if not yet board proven)."),
    ("G", "Schematic symbol matches chosen component package"),
    ("G", "Thermal pads are connected to correct power rail (may not always be ground)"),
    ("G", "Debug interfaces are not power gated in sleep mode"),
    ("G", "Verify pinning of all cables to other boards in the system (straight through vs mirror)"),
    ("PA", "Power/voltage/tolerance ratings specified as required"),
    ("PA", "Ceramic capacitors appropriately de-rated for C/V curve"),
    ("PA", "Polarized components specified in schematic if using electrolytic caps etc"),
    ("PI", "Fusing and/or reverse voltage protection at system power inlet"),
    ("PI", "TVS at system power inlet"),
    ("PI", "Check total input capacitance and add inrush limiter if needed"),
    ("PR", "Under/overvoltage protection configured correctly if used"),
    ("PR", "Verify estimated power usage per rail against regulator rating"),
    ("PR", "Current-sense resistors on power rails after regulator output caps, not in switching loop"),
    ("PR", "Remote sense used on low voltage or high current rails"),
    ("PR", "Linear regulators and voltage reference ICs are stable with selected output cap ESR"),
    ("PR", "Confirm power rail sequencing against device datasheets"),
    ("PD", "Decoupling present for all ICs"),
    ("PD", "Decoupling meets/exceeds vendor recommendations if specified"),
    ("PD", "Bulk decoupling present at PSU"),
    ("PG", "All power inputs fed by correct voltage"),
    ("PG", "Check high-power discrete semiconductors and passives to confirm they can handle expected load"),
    ("PG", "Analog rails filtered/isolated from digital circuitry as needed"),
    ("PE", "Read errata sheets (if available) for all major devices"),
    ("PE", "STM32: do not use JTRST pin as an I/O"),
    ("SD", "Signals are correct logic level for input pin"),
    ("SD", "Pullups on all open-drain outputs"),
    ("SD", "Pulldowns on all PECL outputs"),
    ("SD", "Termination on all high-speed signals"),
    ("SD", "AC coupling caps on gigabit transceivers"),
    ("SD", "TX/RX paired correctly for UART, SPI, MGT, etc"),
    ("SD", "Differential pair polarity / pairing correct"),
    ("SD", "Active high/low enable signal polarity correct"),
    ("SD", "I/O banking rules met on FPGAs etc"),
    ("SD", "When using auto-sensing level shifters, ensure the intended receiver doesn't have a pullup/down"),
    ("SA", "RC time constant for attenuators sane given ADC sampling frequency"),
    ("SA", 'Verify frequency response of RF components across entire operating range. Don\'t assume a "1-100 MHz" amplifier has the same gain across the whole range.'),
    ("SA", "Verify polarity of op-amp feedback"),
    ("SC", "All oscillators meet required jitter / frequency tolerance. Be extra cautious with MEMS oscillators as these tend to have higher jitter."),
    ("SC", "Correct load caps provided for discrete crystals"),
    ("SC", "Crystals only used if IC has an integrated crystal driver"),
    ("SC", "Banking / clock capable input rules met for clocks going to FPGAs"),
    ("SC", r"Xilinx FPGAs: single ended clocks use \_P half of differential pairs"),
    ("SC", "If possible, create dummy design with all clocks and other key signals and verify it P&R's properly"),
    ("SS", "Pullup/pulldowns on all signals that need defined state at boot"),
    ("SS", "Strap pins connected to correct rail for desired state"),
    ("SS", "JTAG/ICSP connector provided for all programmable devices"),
    ("SS", "Config/boot flash provided for all FPGAs or MPUs without internal flash"),
    ("SS", "Reference resistors correct value and reference rail"),
    ("SE", "Power outputs (USB etc) current limited"),
    ("SE", "ESD protection on data lines going off board"),
    ("SR", "Use 0-ohm resistors vs direct hard-wiring for strap pins when possible"),
    ("SR", "Provide multiple ground clips/points for scope probes"),
    ("SR", "Dedicated ground in close proximity to analog test points"),
    ("SR", "Test points on all power rails"),
    ("SR", "Test points on interesting signals which may need probing for bringup/debug"),
    ("TH", "Power estimates for all large / high power ICs"),
    ("TH", "Thermal calculations for all large / high power ICs"),
    ("TH", "Specify heatsinks as needed"),
]

_LAY_RAW = [
    ("G", "[Schematic review](schematic-checklist.md) complete and signed off, including pin swaps done during layout"),
    ("G", "Layout DRC 100% clean"),
    ("LD", "Decoupling caps as close to power pins as possible"),
    ("LD", 'Low inductance mounting used for decoupling (prefer ViP if available, otherwise "[]8" shaped side vias)'),
    ("DFM", "All design rules within manufacturer's capability"),
    ("DFM", "Minimize use of vias/traces that push fab limits"),
    ("DFM", "Controlled impedance specified in fab notes if applicable"),
    ("DFM", "Confirm impedance calculations include soldermask, or mask removed from RF traces"),
    ("DFM", "Stackup verified with manufacturer and specified in fab notes"),
    ("DFM", "Board finish specified in fab notes"),
    ("DFM", "If panelizing, add panel location indicators for identifying location-specific reflow issues"),
    ("DFM", "(recommended) Layer number markers specified to ensure correct assembly"),
    ("DFM", "Fiducials present (on both sides of board) if targeting automated assembly"),
    ("DFM", "Fiducial pattern asymmetric to detect rotated or flipped boards"),
    ("DFM", "Soldermask/copper clearance on fiducials respected"),
    ("DFM", "Panelization specified if required"),
    ("FP", "Confirm components are available in the selected package"),
    ("FP", "Confirm components (especially connectors and power regulators) are capable of desired current in the selected package"),
    ("FP", "Verify schematic symbol matches the selected package"),
    ("FP", "Confirm pinout diagram is from top vs bottom of package"),
    ("FP", "FPC connectors: Verify top/bottom entry and validate pinout"),
    ("FP", "(recommended) PCB printed 1:1 on paper and checked against physical parts"),
    ("FP", "3D models obtained (if available) and checked against footprints"),
    ("FP", "Soldermask apertures on all SMT lands and PTH pads"),
    ("DP", "Routed differentially"),
    ("DP", "Skew matched"),
    ("DP", "Correct clearance to non-coupled nets"),
    ("HS", "Sufficient clearance to potential aggressors"),
    ("HS", "Length matched if required"),
    ("HS", "Minimize crossing reference plane splits/slots or changing layers, use caps/stitching vias if unavoidable"),
    ("HS", "Confirm fab can do copper to edge of PCB for edge launch connectors"),
    ("HS", "Double-check pad width on connectors and add plane cutouts if needed to minimize impedance discontinuities"),
    ("HS", "Add stitching vias to ground plane in large top layer ground pads (SMA etc) to avoid resonances"),
    ("PW", "Minimal slots in planes from via antipads"),
    ("PW", "Sufficient width for planes/traces for required current"),
    ("AN", "Guard ring / EMI cages provided if needed"),
    ("AN", "Physically separated from high current SMPS or other noise sources"),
    ("AN", "Consider microphone effect on MLCCs if near strong sound sources"),
    ("MC", "Confirm all connectors to other systems comply with the appropriate mechanical standard (connector orientation, key position, etc)"),
    ("MC", "LEDs, buttons, and other UI elements on outward-facing side of board"),
    ("MC", "Keep-outs around PCB perimeter, card guides, panelization mouse-bites, etc respected"),
    ("MC", "Stress-sensitive components (MLCC) sufficiently clear from V-score or mouse bite locations, and oriented to reduce bending stress"),
    ("MC", "Clearance around large ICs for heatsinks/fans if required"),
    ("MC", "Clearance around pluggable connectors for mating cable/connector"),
    ("MC", "Clearance around mounting holes for screws"),
    ("MC", "Plane keepouts and clearance provided for shielded connectors, magnetics, etc"),
    ("MC", "Confirm PCB dimensions and mounting hole size/placement against enclosure or card rack design"),
    ("MC", "Verify mounting hole connection/isolation"),
    ("MC", "Components not physically overlapping/colliding"),
    ("MC", "Clearance provided around solder-in test points for probe tips"),
    ("MC", "Mounting hole positions compatible with enclosure design rules (keepouts around bends/welds etc respected)"),
    ("TH", "Thermal reliefs used for plane connections (unless via is used for heatsinking)"),
    ("TH", "Solid connections used to planes if heatsinking"),
    ("TH", "Ensure thermal balance on SMT chip components to minimize risk of tombstoning"),
    ("SP", "No uncapped vias in pads (except low-power QFNs where some voiding is acceptable)"),
    ("SP", "QFN paste prints segmented"),
    ("SP", "Small pads 100% size, larger pads reduced to avoid excessive solder volume"),
    ("SP", "No paste apertures on card edge connectors or test points"),
    ("SM", "Confirm SMD vs NSMD pad geometry"),
    ("SM", "Adequate clearance around pads (typ. 50 um)"),
    ("SK", "Text size within fab limits"),
    ("SK", "Text not overlapping drills or component pads"),
    ("SK", "Text removed entirely in, or moved outside of, high component/via density areas"),
    ("SK", "Traceability markings (rev, date, name, etc) provided"),
    ("SK", "Silkscreen box provided for writing/sticking serial number"),
    ("SK", "Text mirrored properly on bottom layer"),
    ("SK", "Test points labeled if space permits"),
    ("FL", "Components oriented to reduce bending forces"),
    ("FL", "Teardrops on all wire-to-pad connections"),
    ("CM", "KiCAD specific: rerun DRC and zone fills before exporting CAM files to ensure proper results"),
    ("CM", "Export gerber/drill files at the same time to ensure consistency"),
    ("CM", "Visually verify final CAM files to ensure no obvious misalignments"),
]
SCH_ITEMS = [(f"SCH-{i:02d}", _SEC[k], t) for i, (k, t) in enumerate(_SCH_RAW, 1)]
LAY_ITEMS = [(f"LAY-{i:02d}", _SEC[k], t) for i, (k, t) in enumerate(_LAY_RAW, 1)]
assert len(SCH_ITEMS) == 60 and len(LAY_ITEMS) == 72


def decode_cap_mpn(mpn: str) -> Optional[Tuple[str, float]]:
    """Decode true (dielectric, rated_V) directly from manufacturer MPN."""
    m = re.match(r"^GRM\d{2}[A-Z0-9](5C|R7|R6)(1C|1E|1H|1A|0J)", mpn.strip())
    if m:
        return MURATA_DIEL[m.group(1)], MURATA_VOLT[m.group(2)]
    if mpn.strip() == "550L104KT16T":
        return "40GHz", 16.0
    return None


def parse_sexpr(text: str) -> Any:
    """Strict KiCad 8 S-expression tokenizer & AST parser."""
    toks: List[Tuple[str, str]] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()":
            toks.append((ch, ch))
            i += 1
        elif ch == '"':
            j, buf = i + 1, []
            while j < n:
                c = text[j]
                if c == "\\" and j + 1 < n:
                    buf.append(text[j + 1])
                    j += 2
                elif c == '"':
                    j += 1
                    break
                else:
                    buf.append(c)
                    j += 1
            else:
                raise ValueError("Unterminated string literal in S-expression")
            toks.append(("S", "".join(buf)))
            i = j
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '()"':
                j += 1
            toks.append(("A", text[i:j]))
            i = j
    stk: List[List[Any]] = [[]]
    for k, v in toks:
        if k == "(":
            lst: List[Any] = []
            stk[-1].append(lst)
            stk.append(lst)
        elif k == ")":
            if len(stk) <= 1:
                raise ValueError("Unbalanced ')' in S-expression")
            stk.pop()
        else:
            stk[-1].append(v)
    if len(stk) != 1 or len(stk[0]) != 1:
        raise ValueError(f"Unbalanced S-expression (depth={len(stk) - 1})")
    return stk[0][0]


def fc(node: List[Any], tag: str) -> Optional[List[Any]]:
    return next((x for x in node[1:] if isinstance(x, list) and x and x[0] == tag), None)


def fcs(node: List[Any], tag: str) -> List[List[Any]]:
    return [x for x in node[1:] if isinstance(x, list) and x and x[0] == tag]


def gprops(node: List[Any]) -> Dict[str, str]:
    return {str(c[1]): str(c[2]) for c in fcs(node, "property") if len(c) >= 3}


def qpt(x: float, y: float) -> Tuple[int, int]:
    return (int(round(x * 100.0)), int(round(y * 100.0)))


def ccw_transform(cx: float, cy: float, lx: float, ly: float, deg: float) -> Tuple[float, float]:
    """Exact KiCad 8 CCW (`trigo.cpp`) footprint-local to board-global transform."""
    r = math.radians(deg)
    c, s = math.cos(r), math.sin(r)
    return cx + lx * c + ly * s, cy - lx * s + ly * c


def pt_seg_dist(px: float, py: float, x1: float, y1: float, x2: float, y2: float) -> float:
    dx, dy = x2 - x1, y2 - y1
    l2 = dx * dx + dy * dy
    t = 0.0 if l2 <= 1e-12 else max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / l2))
    return math.hypot(px - (x1 + t * dx), py - (y1 + t * dy))


def seg_seg_dist(
    x1: float, y1: float, x2: float, y2: float,
    x3: float, y3: float, x4: float, y4: float,
) -> float:
    def _ccw(ax: float, ay: float, bx: float, by: float, cx: float, cy: float) -> float:
        return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)

    if not (
        max(x1, x2) < min(x3, x4) - 1e-9 or max(x3, x4) < min(x1, x2) - 1e-9
        or max(y1, y2) < min(y3, y4) - 1e-9 or max(y3, y4) < min(y1, y2) - 1e-9
    ):
        d1, d2 = _ccw(x3, y3, x4, y4, x1, y1), _ccw(x3, y3, x4, y4, x2, y2)
        d3, d4 = _ccw(x1, y1, x2, y2, x3, y3), _ccw(x1, y1, x2, y2, x4, y4)
        if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)):
            return 0.0
    return min(
        pt_seg_dist(x1, y1, x3, y3, x4, y4), pt_seg_dist(x2, y2, x3, y3, x4, y4),
        pt_seg_dist(x3, y3, x1, y1, x2, y2), pt_seg_dist(x4, y4, x1, y1, x2, y2),
    )


def seg_rect_dist(
    x1: float, y1: float, x2: float, y2: float,
    cx: float, cy: float, sx: float, sy: float,
) -> float:
    rx1, rx2, ry1, ry2 = cx - sx / 2.0, cx + sx / 2.0, cy - sy / 2.0, cy + sy / 2.0
    if any(rx1 <= px <= rx2 and ry1 <= py <= ry2 for px, py in ((x1, y1), (x2, y2))):
        return 0.0
    return min(
        seg_seg_dist(x1, y1, x2, y2, rx1, ry1, rx2, ry1),
        seg_seg_dist(x1, y1, x2, y2, rx2, ry1, rx2, ry2),
        seg_seg_dist(x1, y1, x2, y2, rx2, ry2, rx1, ry2),
        seg_seg_dist(x1, y1, x2, y2, rx1, ry2, rx1, ry1),
    )


def fiducial_asym_mm(pts: List[Tuple[float, float]], bw: float, bh: float) -> float:
    if len(pts) < 3:
        return 0.0
    xfs = [
        [(bw - x, bh - y) for x, y in pts],
        [(bw - x, y) for x, y in pts],
        [(x, bh - y) for x, y in pts],
    ]
    return round(min(
        max(
            max(min(math.hypot(ax - bx, ay - by) for bx, by in tp) for ax, ay in pts),
            max(min(math.hypot(ax - bx, ay - by) for bx, by in pts) for ax, ay in tp),
        )
        for tp in xfs
    ), 3)


def parse_ohms(s: str) -> Optional[float]:
    m = re.match(r"^([0-9]+(?:\.[0-9]+)?)([kKmMrR]?)$", s.strip().split()[0])
    if not m:
        return None
    return float(m.group(1)) * {"k": 1e3, "K": 1e3, "M": 1e6, "m": 1e-3, "r": 1.0, "R": 1.0, "": 1.0}[m.group(2)]


def parse_farads(s: str) -> Optional[float]:
    m = re.match(r"^([0-9]+(?:\.[0-9]+)?)([pnuµm]?)F$", s.strip().split()[0])
    if not m:
        return None
    return float(m.group(1)) * {"p": 1e-12, "n": 1e-9, "u": 1e-6, "µ": 1e-6, "m": 1e-3, "": 1.0}[m.group(2)]


class _UF:
    def __init__(self) -> None:
        self.p: Dict[Any, Any] = {}

    def find(self, x: Any) -> Any:
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a: Any, b: Any) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[ra] = rb


def parse_schematic_texts(root_name: str, sch_texts: Dict[str, str]) -> Dict[str, Any]:
    """Parse KiCad 8 hierarchical schematics into geometric pin-to-net maps, pin types & ERC counts."""
    root_ast = parse_sexpr(sch_texts[root_name])
    sheets = [gprops(sh)["Sheetfile"] for sh in fcs(root_ast, "sheet")]
    uuids = re.findall(r'\(uuid\s+"([^"]+)"\)', sch_texts[root_name])
    uf, comps, pins, nc_pts = _UF(), {}, [], set()

    for sf in sheets:
        sid, txt = Path(sf).stem, sch_texts[sf]
        ast = parse_sexpr(txt)
        uuids.extend(re.findall(r'\(uuid\s+"([^"]+)"\)', txt))
        lpins: Dict[str, List[Tuple[str, str, str, float, float]]] = {}
        ls = fc(ast, "lib_symbols")
        if ls:
            for lsym in fcs(ls, "symbol"):
                lpins[str(lsym[1])] = [
                    (str(nu[1]), str(nm[1]), str(pn[1]), float(at[1]), float(at[2]))
                    for ss in [lsym] + fcs(lsym, "symbol") for pn in fcs(ss, "pin")
                    for at, nm, nu in [(fc(pn, "at"), fc(pn, "name"), fc(pn, "number"))]
                    if at and nm and nu
                ]
        wsegs = []
        for wn in fcs(ast, "wire"):
            pts_n = fc(wn, "pts")
            if pts_n:
                xys = [qpt(float(p[1]), float(p[2])) for p in fcs(pts_n, "xy")]
                for a, b in zip(xys, xys[1:]):
                    wsegs.append((a, b))
                    uf.union(("p", sid, a), ("p", sid, b))
        for jn in fcs(ast, "junction"):
            at = fc(jn, "at")
            if at:
                jp = qpt(float(at[1]), float(at[2]))
                for a, b in wsegs:
                    if (
                        min(a[0], b[0]) <= jp[0] <= max(a[0], b[0])
                        and min(a[1], b[1]) <= jp[1] <= max(a[1], b[1])
                        and (b[0] - a[0]) * (jp[1] - a[1]) == (b[1] - a[1]) * (jp[0] - a[0])
                    ):
                        uf.union(("p", sid, jp), ("p", sid, a))
        for nc in fcs(ast, "no_connect"):
            at = fc(nc, "at")
            if at:
                nc_pts.add((sid, qpt(float(at[1]), float(at[2]))))
        for gl in fcs(ast, "global_label"):
            at = fc(gl, "at")
            if at:
                uf.union(("p", sid, qpt(float(at[1]), float(at[2]))), ("g", str(gl[1])))
        for sym in fcs(ast, "symbol"):
            lib_n, at_n = fc(sym, "lib_id"), fc(sym, "at")
            if not lib_n or not at_n:
                continue
            lid, cx, cy = str(lib_n[1]), float(at_n[1]), float(at_n[2])
            rot = float(at_n[3]) if len(at_n) >= 4 else 0.0
            mir_n = fc(sym, "mirror")
            mir = str(mir_n[1]) if mir_n and len(mir_n) >= 2 else None
            pr = gprops(sym)
            ref = pr.get("Reference", "?")
            if ref.startswith("#"):
                continue  # Virtual #PWR / #FLG symbols (e.g. power:PWR_FLAG)
            comps[ref] = {
                "ref": ref, "value": pr.get("Value", ""), "mpn": pr.get("MPN", ""),
                "footprint": pr.get("Footprint", ""), "pins": {}, "pin_names": {}, "pin_types": {},
            }
            for pnum, pname, ptype, pxl, pyl in lpins.get(lid, []):
                mx = -pxl if mir == "y" else pxl
                my = -pyl if mir == "x" else pyl
                rad = math.radians(rot)
                rx, ry = mx * math.cos(rad) - my * math.sin(rad), mx * math.sin(rad) + my * math.cos(rad)
                pt = qpt(cx + rx, cy - ry)
                key = ("p", sid, pt)
                uf.find(key)
                comps[ref]["pin_names"][pnum] = pname
                comps[ref]["pin_types"][pnum] = ptype
                pins.append((ref, pnum, pname, sid, pt, key))

    rnames: Dict[Any, Set[str]] = defaultdict(set)
    for k in list(uf.p.keys()):
        if isinstance(k, tuple) and k[0] == "g":
            rnames[uf.find(k)].add(k[1])
    nets: Dict[str, List[Tuple[str, str, str]]] = defaultdict(list)
    unconn, exp_nc = [], []
    for ref, pnum, pname, sid, pt, key in pins:
        nms = sorted(rnames.get(uf.find(key), set()))
        if not nms:
            if (sid, pt) in nc_pts:
                comps[ref]["pins"][pnum] = "__NC__"
                exp_nc.append(f"{ref}.{pnum}")
            else:
                unconn.append(f"{ref}.{pnum}")
        else:
            net = "/".join(nms)
            comps[ref]["pins"][pnum] = net
            nets[net].append((ref, pnum, pname))
    return {
        "comps": comps, "nets": dict(nets),
        "single_pin_nets": sorted(k for k, v in nets.items() if len(v) < 2),
        "unconnected_pins": unconn, "explicit_nc_pins": sorted(exp_nc),
        "shorted_nets": [sorted(nms) for nms in rnames.values() if len(nms) > 1],
        "duplicate_uuids": len(uuids) - len(set(uuids)),
    }


def parse_pcb_text(pcb_text: str, bname: str, bw: float, bh: float) -> Dict[str, Any]:
    """Raw KiCad 8 CCW (`trigo.cpp`) geometric parser & DFM/silkscreen/VIP auditor."""
    ast = parse_sexpr(pcb_text)
    if not isinstance(ast, list) or ast[0] != "kicad_pcb":
        raise ValueError(f"{bname} is not a kicad_pcb S-expression")
    uuids = re.findall(r'\(uuid\s+"([^"]+)"\)', pcb_text)
    gen = fc(ast, "general") or []
    th_n = fc(gen, "thickness")
    thickness_mm = float(th_n[1]) if th_n and len(th_n) >= 2 else 0.0
    setup = fc(ast, "setup") or []
    p2m = fc(setup, "pad_to_mask_clearance")
    fin = fc(fc(setup, "stackup") or [], "copper_finish")
    nets = {int(n[1]): str(n[2]) for n in fcs(ast, "net") if len(n) >= 3}

    segs = [
        {"x1": float(a[1]), "y1": float(a[2]), "x2": float(b[1]), "y2": float(b[2]),
         "w": float(w[1]), "layer": str(l[1]), "net": nets.get(int(nt[1]), "")}
        for s in fcs(ast, "segment")
        for a, b, w, l, nt in [(fc(s, "start"), fc(s, "end"), fc(s, "width"), fc(s, "layer"), fc(s, "net"))]
        if a and b and w and l and nt
    ]
    vias = [
        {"x": float(a[1]), "y": float(a[2]), "dia": float(z[1]), "drill": float(d[1]), "net": nets.get(int(nt[1]), "")}
        for v in fcs(ast, "via")
        for a, z, d, nt in [(fc(v, "at"), fc(v, "size"), fc(v, "drill"), fc(v, "net"))]
        if a and z and d and nt
    ]

    gr_texts: List[Dict[str, Any]] = []
    silk_boxes: List[Tuple[str, str, float, float, float, float]] = []
    for gt in fcs(ast, "gr_text"):
        ln, ef, at = fc(gt, "layer"), fc(gt, "effects") or [], fc(gt, "at")
        fn = fc(ef, "font") or []
        sz, th, js = fc(fn, "size"), fc(fn, "thickness"), fc(ef, "justify")
        lay = str(ln[1]) if ln else ""
        fh = float(sz[1]) if sz and len(sz) >= 3 else 0.0
        gr_texts.append({
            "text": str(gt[1]), "layer": lay,
            "size": (fh, float(sz[2])) if sz and len(sz) >= 3 else (0.0, 0.0),
            "thickness": float(th[1]) if th and len(th) >= 2 else 0.0,
            "mirror": bool(js and "mirror" in [str(x) for x in js[1:]]),
        })
        if lay in ("F.SilkS", "B.SilkS") and at and len(at) >= 3:
            gx, gy = float(at[1]), float(at[2])
            tw, th_b = max(0.6, len(str(gt[1])) * max(fh, 0.8) * 0.62), max(fh, 0.8) * 1.1
            silk_boxes.append(("F.Cu" if lay == "F.SilkS" else "B.Cu", f"gr:{str(gt[1])[:16]}", gx - tw / 2, gy - th_b / 2, gx + tw / 2, gy + th_b / 2))

    gr_rects = [{"layer": str(fc(r, "layer")[1]) if fc(r, "layer") else ""} for r in fcs(ast, "gr_rect")]
    gr_lines = [{"layer": str(fc(l, "layer")[1]) if fc(l, "layer") else ""} for l in fcs(ast, "gr_line")]
    edge_rect_cnt = sum(1 for r in gr_rects if r["layer"] == "Edge.Cuts")
    edge_line_cnt = sum(1 for l in gr_lines if l["layer"] == "Edge.Cuts")

    zones = []
    fcu_gnd_clrs: List[float] = []
    for z in fcs(ast, "zone"):
        fl = fc(z, "fill")
        tg, tb = (fc(fl, "thermal_gap"), fc(fl, "thermal_bridge_width")) if fl else (None, None)
        zlay = str(fc(z, "layer")[1]) if fc(z, "layer") else ""
        znet = str(fc(z, "net_name")[1]) if fc(z, "net_name") else ""
        cp_n = fc(z, "connect_pads")
        clr_n = fc(cp_n, "clearance") if cp_n else None
        if zlay == "F.Cu" and znet == "GND" and clr_n and len(clr_n) >= 2:
            fcu_gnd_clrs.append(float(clr_n[1]))
        zones.append({
            "layer": zlay, "net_name": znet, "keepout": fc(z, "keepout") is not None,
            "thermal_gap": float(tg[1]) if tg else 0.0, "thermal_bridge": float(tb[1]) if tb else 0.0,
        })

    fps: Dict[str, Any] = {}
    all_pads: List[Tuple[str, str, str, str, float, float, float, float, List[str], str]] = []
    fid_top, fid_bot, fid_ko, nc_hits, vip_hits = [], [], [], [], []
    pad_rot_err, off_board = [], []
    miss_mask, bad_paste, solid_zc2, asym_pas, unlbl_tp, miss_p1, p1_far = [], [], [], [], [], [], []
    seg_paste: Dict[str, int] = defaultdict(int)
    fid_mask_ok, td_cnt, is_combo = True, 0, (bname == "combo")
    dock_ref = "J20" if is_combo else "J3"
    dock_det: Optional[float] = None
    u14_box: Optional[Tuple[float, float, float, float]] = None
    p1_ic_max_mm = 0.0

    for fp in fcs(ast, "footprint"):
        ref = gprops(fp).get("Reference", "?")
        flay = str(fc(fp, "layer")[1]) if fc(fp, "layer") else "F.Cu"
        at_n = fc(fp, "at")
        cx, cy, frot = float(at_n[1]), float(at_n[2]), float(at_n[3]) if len(at_n) >= 4 else 0.0
        rp = next((p for p in fcs(fp, "property") if len(p) >= 3 and p[1] == "Reference"), None)
        rlay = str(fc(rp, "layer")[1]) if rp and fc(rp, "layer") else ""
        if ref.startswith("TP") and rlay != "F.SilkS":
            unlbl_tp.append(ref)
        if rp and rlay in ("F.SilkS", "B.SilkS"):
            rpat = fc(rp, "at")
            if rpat and len(rpat) >= 3:
                rgx, rgy = ccw_transform(cx, cy, float(rpat[1]), float(rpat[2]), frot)
                ef = fc(rp, "effects")
                fn = fc(ef, "font") if ef else None
                sz = fc(fn, "size") if fn else None
                fh = float(sz[1]) if sz and len(sz) >= 2 else 1.0
                tw, th_b = max(0.6, len(ref) * fh * 0.62), fh * 1.1
                silk_boxes.append(("F.Cu" if rlay == "F.SilkS" else "B.Cu", f"ref:{ref}", rgx - tw / 2, rgy - th_b / 2, rgx + tw / 2, rgy + th_b / 2))

        p1_pts: List[Tuple[float, float]] = []
        for cc_ in fcs(fp, "fp_circle"):
            clay = str(fc(cc_, "layer")[1]) if fc(cc_, "layer") else ""
            if clay in ("F.SilkS", "B.SilkS"):
                ctr = fc(cc_, "center")
                if ctr and len(ctr) >= 3:
                    mgx, mgy = ccw_transform(cx, cy, float(ctr[1]), float(ctr[2]), frot)
                    p1_pts.append((mgx, mgy))
                    silk_boxes.append(("F.Cu" if clay == "F.SilkS" else "B.Cu", f"p1:{ref}", mgx - 0.18, mgy - 0.18, mgx + 0.18, mgy + 0.18))
        for tt_ in fcs(fp, "fp_text"):
            tlay = str(fc(tt_, "layer")[1]) if fc(tt_, "layer") else ""
            if tlay in ("F.SilkS", "B.SilkS") and len(tt_) >= 3 and str(tt_[2]) == ".":
                tat = fc(tt_, "at")
                if tat and len(tat) >= 3:
                    mgx, mgy = ccw_transform(cx, cy, float(tat[1]), float(tat[2]), frot)
                    p1_pts.append((mgx, mgy))
                    silk_boxes.append(("F.Cu" if tlay == "F.SilkS" else "B.Cu", f"p1:{ref}", mgx - 0.18, mgy - 0.18, mgx + 0.18, mgy + 0.18))
        if ref.startswith("U") and not p1_pts:
            miss_p1.append(ref)

        rpads = fcs(fp, "pad")
        if ref[0] in ("R", "C") and len(rpads) == 2 and fc(rpads[0], "size")[1:] != fc(rpads[1], "size")[1:]:
            asym_pas.append(ref)

        pmeta, pads_xy = [], {}
        for pad in rpads:
            pnum, pkind, psh = str(pad[1]), str(pad[2]), str(pad[3])
            pat, psz, pdr = fc(pad, "at"), fc(pad, "size"), fc(pad, "drill")
            plays = [str(x) for x in (fc(pad, "layers")[1:] if fc(pad, "layers") else [])]
            pnn = fc(pad, "net")
            pnet = str(pnn[2]) if pnn and len(pnn) >= 3 else ""
            smm_n = fc(pad, "solder_mask_margin")
            smm = float(smm_n[1]) if smm_n and len(smm_n) >= 2 else 0.0
            if fc(pad, "teardrops"):
                td_cnt += 1
            zc = fc(pad, "zone_connect")
            if zc and str(zc[1]) == "2":
                solid_zc2.append(f"{ref}:{pnum}")
            if pnum == "" and plays == ["F.Paste"]:
                seg_paste[ref] += 1
                continue

            lx, ly = float(pat[1]), float(pat[2])
            prot = float(pat[3]) if len(pat) >= 4 else 0.0
            if int(round(frot)) % 360 != 0 and int(round(prot)) % 360 != int(round(frot)) % 360:
                pad_rot_err.append(f"{ref}:{pnum}(prot={prot}!=frot={frot})")
            gx, gy = ccw_transform(cx, cy, lx, ly, frot)
            sx, sy = (float(psz[2]), float(psz[1])) if int(round(frot)) % 180 == 90 else (float(psz[1]), float(psz[2]))
            pads_xy[pnum] = (gx, gy)
            if not (-0.5 <= gx <= bw + 0.5 and -0.5 <= gy <= bh + 0.5):
                off_board.append(f"{ref}:{pnum}@({gx:.2f},{gy:.2f})")

            has_p, has_m = any("Paste" in l for l in plays), any("Mask" in l for l in plays)
            if pkind != "np_thru_hole" and not has_m:
                miss_mask.append(f"{ref}:{pnum}")
            must_no_paste = (
                ref.startswith(("TP", "FID", "MH"))
                or (not is_combo and ref in CARRIER_SMA_REFS)
                or (is_combo and (ref == "U23" or ref in COMBO_K_REFS))
            )
            if must_no_paste and has_p:
                bad_paste.append(f"{ref}:{pnum}")

            if ref.startswith("FID"):
                (fid_top if flay == "F.Cu" else fid_bot).append((ref, cx, cy))
                if abs(sx - 1.0) > 1e-3 or abs(smm - 0.5) > 1e-3 or has_p:
                    fid_mask_ok = False
                for v in vias:
                    if math.hypot(v["x"] - cx, v["y"] - cy) - v["dia"] / 2.0 < 1.49:
                        fid_ko.append(f"{ref}<-via({v['net']}@{v['x']},{v['y']})")
                for s in segs:
                    if s["layer"] == flay and pt_seg_dist(cx, cy, s["x1"], s["y1"], s["x2"], s["y2"]) - s["w"] / 2.0 < 1.49:
                        fid_ko.append(f"{ref}<-seg({s['net']})")

            # NC/netless pad copper clearance check (excl. MH NPTH & TI TPD4E05U06 D7 flow-through pins 6,7,9,10 for traces)
            if pnet == "" and pkind != "np_thru_hole" and not (ref == "D7" and pnum in ("6", "7", "9", "10")):
                for v in vias:
                    clr = (math.hypot(v["x"] - gx, v["y"] - gy) - (sx + v["dia"]) / 2.0) if psh == "circle" else (
                        math.hypot(max(0.0, abs(v["x"] - gx) - sx / 2.0), max(0.0, abs(v["y"] - gy) - sy / 2.0)) - v["dia"] / 2.0
                    )
                    if clr < 0.126:
                        nc_hits.append(f"{ref}:{pnum}<-via({v['net']})clr={clr:.3f}mm")
                for s in segs:
                    if s["layer"] not in plays:
                        continue
                    clr = (pt_seg_dist(gx, gy, s["x1"], s["y1"], s["x2"], s["y2"]) - (sx + s["w"]) / 2.0) if psh == "circle" else (
                        seg_rect_dist(s["x1"], s["y1"], s["x2"], s["y2"], gx, gy, sx, sy) - s["w"] / 2.0
                    )
                    if clr < 0.126:
                        nc_hits.append(f"{ref}:{pnum}<-seg({s['net']})clr={clr:.3f}mm")

            # Unconditional uncapped non-thermal SMT VIP check (ZERO bypass!)
            if pkind == "smd" and not ref.startswith("FID"):
                allowed_vip = (
                    (ref in ("U1", "U2", "U20") and pnum == "11")
                    or (ref == "U7" and pnum == "17")
                    or (ref == "U18" and pnum == "21")
                    or (is_combo and ref == "U23" and pnum == "32")
                    or (ref in (CARRIER_SMA_REFS | COMBO_K_REFS) and pnum in ("2", "3"))
                )
                if not allowed_vip:
                    for v in vias:
                        if math.hypot(max(0.0, abs(v["x"] - gx) - sx / 2.0), max(0.0, abs(v["y"] - gy) - sy / 2.0)) - v["dia"] / 2.0 < -0.001:
                            vip_hits.append(f"{ref}:{pnum}({pnet or 'NC'})<-via({v['net']}@{v['x']},{v['y']})")
                            break

            drill_v = (float(pdr[2]) if (pdr and str(pdr[1]) == "oval" and len(pdr) >= 3)
                       else (float(pdr[1]) if pdr and len(pdr) >= 2 else 0.0))
            all_pads.append((ref, pnum, pkind, psh, gx, gy, sx, sy, plays, pnet))
            pmeta.append({"num": pnum, "kind": pkind, "drill": drill_v, "net": pnet})

        if ref == dock_ref and {"1", "2", "3"}.issubset(pads_xy):
            p1, p2, p3 = pads_xy["1"], pads_xy["2"], pads_xy["3"]
            dock_det = round((p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0]), 4)
        if ref == "U14":
            u14_box = (cx - 1.0, cy - 1.0, cx + 1.0, cy + 1.0)
        if ref.startswith("U") and "1" in pads_xy and p1_pts:
            d1 = min(math.hypot(px - pads_xy["1"][0], py - pads_xy["1"][1]) for px, py in p1_pts)
            p1_ic_max_mm = max(p1_ic_max_mm, d1)
            if d1 > 2.5:
                p1_far.append(f"{ref}({d1:.2f}mm)")

        fps[ref] = {"ref": ref, "cx": cx, "cy": cy, "rot": frot, "ref_layer": rlay, "pads": pmeta}

    # Full-bbox silkscreen collision check against ALL pads, ALL via drills & Edge.Cuts
    silk_hits: List[str] = []
    for side, sname, x1, y1, x2, y2 in silk_boxes:
        if x1 < 0.0 or x2 > bw or y1 < 0.0 or y2 > bh:
            silk_hits.append(f"{sname}->Edge.Cuts")
        rcx, rcy, rwx, rwy = (x1 + x2) / 2.0, (y1 + y2) / 2.0, x2 - x1, y2 - y1
        for ref, pnum, pkind, _psh, gx, gy, sx, sy, plays, _pnet in all_pads:
            if pkind in ("thru_hole", "np_thru_hole") or side in plays or "*.Cu" in plays:
                if math.hypot(max(0.0, abs(rcx - gx) - (rwx + sx) / 2.0), max(0.0, abs(rcy - gy) - (rwy + sy) / 2.0)) < 0.01:
                    silk_hits.append(f"{sname}->pad:{ref}:{pnum}")
        for v in vias:
            if math.hypot(max(0.0, abs(rcx - v["x"]) - rwx / 2.0), max(0.0, abs(rcy - v["y"]) - rwy / 2.0)) < v["drill"] / 2.0 + 0.01:
                silk_hits.append(f"{sname}->via_drill@{v['x']},{v['y']}")

    # U14 TMP117 underside F.Cu trace check
    u14_hits: List[str] = []
    if u14_box is not None:
        ux1, uy1, ux2, uy2 = u14_box
        for s in segs:
            if s["layer"] == "F.Cu" and max(s["x1"], s["x2"]) >= ux1 + 0.3 and min(s["x1"], s["x2"]) <= ux2 - 0.3 and max(s["y1"], s["y2"]) >= uy1 + 0.3 and min(s["y1"], s["y2"]) <= uy2 - 0.3:
                u14_hits.append(f"{s['net']}({s['x1']},{s['y1']}->{s['x2']},{s['y2']})")

    return {
        "sha256": hashlib.sha256(pcb_text.encode("utf-8")).hexdigest(),
        "bytes": len(pcb_text.encode("utf-8")),
        "duplicate_uuids": len(uuids) - len(set(uuids)),
        "thickness_mm": thickness_mm,
        "edge_rect_count": edge_rect_cnt,
        "edge_line_count": edge_line_cnt,
        "pad_to_mask_mm": float(p2m[1]) if p2m and len(p2m) >= 2 else 0.0,
        "copper_finish": str(fin[1]) if fin and len(fin) >= 2 else "",
        "pad_rot_mismatches": pad_rot_err,
        "off_board_pads": off_board,
        "dock_chirality_det": dock_det,
        "fcu_gnd_pour_clearances": fcu_gnd_clrs,
        "usb_non_fcu_segs": [s for s in segs if s["net"] in ("USB_DP", "USB_DN") and s["layer"] != "F.Cu"],
        "usb_vias": [v for v in vias if v["net"] in ("USB_DP", "USB_DN")],
        "silk_bbox_collisions": silk_hits,
        "pin1_ic_far_hits": p1_far,
        "pin1_ic_max_mm": round(p1_ic_max_mm, 2),
        "u14_underside_hits": u14_hits,
        "segs": segs, "vias": vias, "gr_texts": gr_texts, "gr_rects": gr_rects, "gr_lines": gr_lines,
        "zones": zones, "fps": fps, "fid_top": fid_top, "fid_bot": fid_bot,
        "top_asym_mm": fiducial_asym_mm([(x, y) for _, x, y in fid_top], bw, bh),
        "bot_asym_mm": fiducial_asym_mm([(x, y) for _, x, y in fid_bot], bw, bh),
        "fid_mask_ok": fid_mask_ok, "fid_keepout_hits": fid_ko, "nc_pad_collisions": nc_hits,
        "vip_non_thermal_hits": vip_hits, "missing_mask_pads": miss_mask, "bad_paste_pads": bad_paste,
        "seg_paste_counts": dict(seg_paste), "solid_zc2_pads": solid_zc2,
        "teardrop_pad_count": td_cnt, "asym_passives": asym_pas,
        "unlabeled_tps": unlbl_tp, "missing_ic_pin1": miss_p1,
        "fab_notes_blob": " | ".join(g["text"] for g in gr_texts if g["layer"] == "F.Fab"),
    }


def load_workspace_snapshot(root_dir: Path) -> Dict[str, Any]:
    """Load schematics, BOMs, JSONs, and optional `.kicad_pcb` files into memory."""
    cdir = root_dir / "eval_pcb" / "sigelink_eval_carrier"
    mdir = root_dir / "eval_pcb" / "sigelink_combo_adapter"
    cpcb_p = cdir / "sigelink_eval_carrier.kicad_pcb"
    mpcb_p = mdir / "sigelink_combo_adapter.kicad_pcb"
    pdn_p = root_dir / "sim" / "results" / "eval_pcb_sim_power_pdn.json"
    em_p = root_dir / "sim" / "results" / "eval_pcb_openems_launch.json"

    def _bom(p: Path) -> Dict[str, Dict[str, str]]:
        with p.open("r", newline="") as fp:
            return {r["RefDes"].strip(): r for r in csv.DictReader(fp)}

    return {
        "carrier_sch_texts": {p.name: p.read_text() for p in sorted(cdir.glob("*.kicad_sch"))},
        "combo_sch_texts": {p.name: p.read_text() for p in sorted(mdir.glob("*.kicad_sch"))},
        "carrier_bom": _bom(cdir / "sigelink_eval_bom.csv"),
        "combo_bom": _bom(mdir / "sigelink_combo_adapter_bom.csv"),
        "carrier_erc": json.loads((cdir / "kicad_erc_report.json").read_text()),
        "combo_erc": json.loads((mdir / "combo_adapter_erc_report.json").read_text()),
        "carrier_stackup": json.loads((cdir / "pcb_stackup_and_drc.json").read_text()),
        "combo_stackup": json.loads((mdir / "combo_adapter_stackup.json").read_text()),
        "carrier_drc": json.loads((cdir / "carrier_pcb_drc_report.json").read_text()),
        "combo_drc": json.loads((mdir / "combo_pcb_drc_report.json").read_text()),
        "carrier_pcb_text": cpcb_p.read_text() if cpcb_p.is_file() else None,
        "combo_pcb_text": mpcb_p.read_text() if mpcb_p.is_file() else None,
        "sim_pdn": json.loads(pdn_p.read_text()) if pdn_p.is_file() else None,
        "sim_em": json.loads(em_p.read_text()) if em_p.is_file() else None,
    }
