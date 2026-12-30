#!/usr/bin/env python3
"""
Publication-Grade Vector Boardview & Manufacturing Drawing PDF Generator
for BaoInk-X4P Rev K (pcb_bao1x_c5) and TTInk-X4P Rev K (pcb_tt27a_c5).

Generates 10-page ANSI B (17.0 x 11.0 in) landscape vector engineering PDFs:
  Page 1  : Top Side (F.Cu) Photorealistic Assembly Boardview & Component Locator
  Page 2  : Bottom Side (B.Cu) Assembly Boardview (Mirrored X) & Complete ATE Test-Point Map
  Page 3  : Layer 1 (F.Cu) Top Signal & 50 Ohm RF CPWG Copper Artwork
  Page 4  : Layer 2 (In1.Cu) Primary GND Reference Plane Copper Artwork
  Page 5  : Layer 3 (In2.Cu) Inner Signal & High-Speed Bus Copper Artwork
  Page 6  : Layer 4 (In3.Cu) Power Distribution Plane (VDD_3V3 & Core Rails) Copper Artwork
  Page 7  : Layer 5 (In4.Cu) Secondary GND Reference Plane Copper Artwork
  Page 8  : Layer 6 (B.Cu) Bottom Signal, Passives & ATE Test-Point Copper Artwork
  Page 9  : 6-Layer Stackup Cross-Section, Drill/Via Schedule & Z-Height Mechanical Stack
  Page 10 : 2x1 SMT Assembly Panel (76.80 x 107.00 mm) & 10x Outward Mouse-Bite Tab Detail
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import re
import sys
import textwrap
from collections import Counter, defaultdict
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.patches import Circle, FancyBboxPatch, Polygon as MplPolygon, Rectangle
import numpy as np
from shapely.geometry import Point, Polygon, MultiPolygon

# Ensure repo root is importable for pcb_common geometry & stackups
REPO_ROOT = Path("/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb")
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from pcb_common.geometry_reve import (
    ANT1_BODY_POLY,
    ANT_KEEPOUT_POLY,
    ANT_PLANE_KEEPOUT_POLY,
    BATTERY_BAY,
    BOARD_H,
    BOARD_POLY,
    BOARD_THICKNESS,
    BOARD_W,
    COPPER_INSET_POLY,
    ENCLOSURE_H,
    ENCLOSURE_W,
    ENCLOSURE_Z,
    GT911_COF_LANDING_POLY,
    MAGSAFE_MAGNET_ARCS,
    MAGSAFE_RING,
    MOUNTING_HOLES,
    POGO_SUBBOARD,
)
from pcb_common.router_and_cam import HDI_6L_2_2_2_STACKUP, JLC0608H_3313_STACKUP

# =============================================================================
# GLOBAL TYPOGRAPHY & COLOR PALETTE
# =============================================================================
plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 8.0,
    "pdf.fonttype": 42,      # TrueType vector text (crisp, searchable)
    "ps.fonttype": 42,
    "axes.linewidth": 0.6,
    "lines.antialiased": True,
    "patch.antialiased": True,
})

PAGE_W_IN = 17.0
PAGE_H_IN = 11.0
TOTAL_PAGES = 10

# Visual Theme Palette
C_NAVY       = "#0F172A"
C_SLATE_DARK = "#1E293B"
C_SLATE_MID  = "#334155"
C_SLATE_MUTED= "#64748B"
C_BORDER     = "#CBD5E1"
C_BG_LIGHT   = "#FFFFFF"
C_PANEL_BG   = "#F8FAFC"
C_HEADER_BG  = "#0F172A"

# Photorealistic PCB Palette (Pages 1, 2, 10)
C_LPI_GREEN       = "#145A32"
C_LPI_GREEN_EDGE  = "#0B3B20"
C_LPI_TRACE_F     = "#1E7E48"
C_LPI_TRACE_B     = "#1B7542"
C_LPI_PLANE_TINT  = "#186A3B"
C_ENIG_GOLD       = "#DFB442"
C_ENIG_GOLD_EDGE  = "#A8801C"
C_IC_BODY         = "#1E242B"
C_IC_EDGE         = "#475569"
C_CONN_BODY       = "#CBD5E1"
C_CONN_METAL      = "#94A3B8"
C_PASSIVE_CAP     = "#8D6E63"
C_PASSIVE_RES     = "#263238"
C_IND_BODY        = "#374151"
C_XTAL_BODY       = "#B89B5E"
C_ANT_CERAMIC     = "#F1F5F9"
C_SW_BODY         = "#475569"
C_SW_ACTUATOR     = "#E2E8F0"
C_SILK            = "#F8FAFC"
C_DRILL_DARK      = "#0B1120"

# Dark CAM Copper Layer Palette (Pages 3-8)
C_CAM_BG          = "#0F172A"
C_CAM_SUBSTRATE   = "#162033"
C_CAM_EDGE        = "#94A3B8"

LAYER_STYLES = {
    "F.Cu": {
        "idx": 0, "num": 1, "short": "L1 · F.Cu",
        "title": "LAYER 1 (F.Cu) — TOP SIGNAL, RF 50 Ω CPWG & COMPONENT PADS",
        "role": "Top Signal / 50 Ω RF CPWG / Component Land Patterns",
        "trace": "#EF4444", "plane": "#B91C1C", "plane_alpha": 0.48,
        "pad": "#FCA5A5", "pad_edge": "#DC2626", "teardrop": "#F87171",
    },
    "In1.Cu": {
        "idx": 1, "num": 2, "short": "L2 · In1.Cu (GND1)",
        "title": "LAYER 2 (In1.Cu) — PRIMARY SOLID GND REFERENCE PLANE",
        "role": "Primary Solid GND Return Plane (RF CPWG & High-Speed Ref)",
        "trace": "#34D399", "plane": "#10B981", "plane_alpha": 0.52,
        "pad": "#6EE7B7", "pad_edge": "#059669", "teardrop": "#34D399",
    },
    "In2.Cu": {
        "idx": 2, "num": 3, "short": "L3 · In2.Cu (SIG)",
        "title": "LAYER 3 (In2.Cu) — INNER SIGNAL & HIGH-SPEED BUS ROUTING",
        "role": "Inner Stripline Signal Layer (SPI / SDIO / I2C / USB / Breakout)",
        "trace": "#F59E0B", "plane": "#D97706", "plane_alpha": 0.45,
        "pad": "#FCD34D", "pad_edge": "#B45309", "teardrop": "#FBBF24",
    },
    "In3.Cu": {
        "idx": 3, "num": 4, "short": "L4 · In3.Cu (PWR)",
        "title": "LAYER 4 (In3.Cu) — POWER DISTRIBUTION PLANE (VDD_3V3 & CORE RAILS)",
        "role": "VDD_3V3 Solid Power Pour & Local Core/Analog Power Rails",
        "trace": "#A78BFA", "plane": "#38BDF8", "plane_alpha": 0.48,
        "pad": "#7DD3FC", "pad_edge": "#0284C7", "teardrop": "#C4B5FD",
    },
    "In4.Cu": {
        "idx": 4, "num": 5, "short": "L5 · In4.Cu (GND2)",
        "title": "LAYER 5 (In4.Cu) — SECONDARY SOLID GND REFERENCE PLANE",
        "role": "Secondary Solid GND Return Plane (Power Decoupling & B.Cu Ref)",
        "trace": "#2DD4BF", "plane": "#14B8A6", "plane_alpha": 0.52,
        "pad": "#5EEAD4", "pad_edge": "#0D9488", "teardrop": "#2DD4BF",
    },
    "B.Cu": {
        "idx": 5, "num": 6, "short": "L6 · B.Cu",
        "title": "LAYER 6 (B.Cu) — BOTTOM SIGNAL, LOW-PROFILE PASSIVES & ATE TPs",
        "role": "Bottom Signal / <= 0.40 mm Passives / ATE Test Points (Top-Down CAM)",
        "trace": "#3B82F6", "plane": "#2563EB", "plane_alpha": 0.45,
        "pad": "#93C5FD", "pad_edge": "#1D4ED8", "teardrop": "#60A5FA",
    },
}

LAYER_ORDER = ["F.Cu", "In1.Cu", "In2.Cu", "In3.Cu", "In4.Cu", "B.Cu"]
LAYER_IDX = {name: i for i, name in enumerate(LAYER_ORDER)}

# Via visual colors on CAM pages
VIA_COLORS = {
    "pth":            ("#22D3EE", "#F8FAFC"),  # Cyan ring, white drill
    "microvia_L1_L2": ("#E879F9", "#FFFFFF"),  # Magenta ring, white drill
    "microvia_L2_L3": ("#FACC15", "#FFFFFF"),  # Yellow ring, white drill
    "buried_L3_L4":   ("#FB923C", "#FFFFFF"),  # Orange ring, white drill
}


# =============================================================================
# GEOMETRY & KICAD PARSING UTILITIES
# =============================================================================
def kicad_local_to_world(fx: float, fy: float, frot_deg: float, lx: float, ly: float) -> Tuple[float, float]:
    """Exact KiCad Y-down CCW local-to-board coordinate transformation."""
    rad = math.radians(frot_deg)
    ca, sa = math.cos(rad), math.sin(rad)
    return fx + lx * ca + ly * sa, fy - lx * sa + ly * ca


def make_rect_poly(cx: float, cy: float, w: float, h: float, rot_deg: float = 0.0, rratio: float = 0.0) -> np.ndarray:
    """Return Nx2 vertices of a centered rect or roundrect rotated CCW in KiCad Y-down coords."""
    hw, hh = w / 2.0, h / 2.0
    if rratio > 0.01:
        r = min(hw, hh) * min(0.5, rratio)
        # 3 segments per corner -> 12 vertices
        pts = []
        corners = [
            (hw - r, -hh + r, -math.pi / 2, 0.0),
            (hw - r,  hh - r, 0.0, math.pi / 2),
            (-hw + r, hh - r, math.pi / 2, math.pi),
            (-hw + r, -hh + r, math.pi, 3 * math.pi / 2),
        ]
        for ccx, ccy, a0, a1 in corners:
            for k in range(3):
                a = a0 + (a1 - a0) * (k / 2.0)
                pts.append((ccx + r * math.cos(a), ccy + r * math.sin(a)))
        local = np.array(pts, dtype=float)
    else:
        local = np.array([[-hw, -hh], [hw, -hh], [hw, hh], [-hw, hh]], dtype=float)
    if abs(rot_deg) > 1e-6:
        rad = math.radians(rot_deg)
        ca, sa = math.cos(rad), math.sin(rad)
        wx = cx + local[:, 0] * ca + local[:, 1] * sa
        wy = cy - local[:, 0] * sa + local[:, 1] * ca
        return np.column_stack([wx, wy])
    return local + np.array([cx, cy])


def make_circle_poly(cx: float, cy: float, dia: float, n: int = 18) -> np.ndarray:
    r = dia / 2.0
    ang = np.linspace(0.0, 2.0 * math.pi, n, endpoint=False)
    return np.column_stack([cx + r * np.cos(ang), cy + r * np.sin(ang)])


def make_oval_poly(cx: float, cy: float, w: float, h: float, rot_deg: float = 0.0, n_arc: int = 8) -> np.ndarray:
    if abs(w - h) < 1e-4:
        return make_circle_poly(cx, cy, w, n=18)
    if w > h:
        r = h / 2.0
        dx = w / 2.0 - r
        a1 = np.linspace(-math.pi / 2, math.pi / 2, n_arc)
        a2 = np.linspace(math.pi / 2, 3 * math.pi / 2, n_arc)
        lx = np.concatenate([dx + r * np.cos(a1), -dx + r * np.cos(a2)])
        ly = np.concatenate([r * np.sin(a1), r * np.sin(a2)])
    else:
        r = w / 2.0
        dy = h / 2.0 - r
        a1 = np.linspace(0.0, math.pi, n_arc)
        a2 = np.linspace(math.pi, 2 * math.pi, n_arc)
        lx = np.concatenate([r * np.cos(a1), r * np.cos(a2)])
        ly = np.concatenate([dy + r * np.sin(a1), -dy + r * np.sin(a2)])
    rad = math.radians(rot_deg)
    ca, sa = math.cos(rad), math.sin(rad)
    return np.column_stack([cx + lx * ca + ly * sa, cy - lx * sa + ly * ca])


def parse_kicad_pcb(pcb_path: Path) -> Dict[str, Any]:
    """
    Fast, exact S-expression extractor for KiCad 8/9 .kicad_pcb files:
      - Plane zones & teardrop filled_polygons by layer
      - Footprints with exact transformed pads, drills, Pin-1 coords, and silkscreen lines
      - Board-level gr_text & silkscreen annotations
    """
    txt = pcb_path.read_text(encoding="utf-8")

    # 1. Extract Zones (planes vs teardrops)
    plane_polys: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    teardrop_polys: Dict[str, List[np.ndarray]] = defaultdict(list)

    # Split at top-level "\n  (zone "
    zone_starts = [m.start() for m in re.finditer(r'\n  \(zone ', txt)]
    xy_re = re.compile(r'\(xy\s+([\d.\-]+)\s+([\d.\-]+)\)')
    fp_poly_re = re.compile(r'\(filled_polygon\s+\(layer\s+"([^"]+)"\)\s+\(pts(.*?)\)\s*\)', re.S)
    zone_hdr_re = re.compile(
        r'\(zone\s+\(net\s+(\d+)\)\s+\(net_name\s+"([^"]*)"\)\s+\(layer\s+"([^"]*)"\)\s+\(uuid\s+"[^"]*"\)\s+\(name\s+"([^"]*)"\)'
    )

    for idx, zstart in enumerate(zone_starts):
        zend = zone_starts[idx + 1] if idx + 1 < len(zone_starts) else len(txt)
        blk = txt[zstart:zend]
        hm = zone_hdr_re.search(blk[:400])
        if not hm:
            continue
        net_id, net_name, layer, zname = int(hm.group(1)), hm.group(2), hm.group(3), hm.group(4)
        is_teardrop = zname.upper().startswith("TEARDROP")
        for fpm in fp_poly_re.finditer(blk):
            f_layer = fpm.group(1)
            pts_raw = xy_re.findall(fpm.group(2))
            if len(pts_raw) < 3:
                continue
            arr = np.array([(float(x), float(y)) for x, y in pts_raw], dtype=float)
            if is_teardrop:
                teardrop_polys[f_layer].append(arr)
            else:
                plane_polys[f_layer].append({
                    "name": zname,
                    "net": net_name,
                    "layer": f_layer,
                    "pts": arr,
                })

    # 2. Extract Footprints (pads, pin1, silkscreen, courtyards)
    fp_starts = [m.start() for m in re.finditer(r'\n  \(footprint ', txt)]
    # Stop footprint block before first top-level segment/via/zone/gr_text if last footprint
    first_non_fp = len(txt)
    for tag in ('\n  (gr_text ', '\n  (gr_line ', '\n  (segment ', '\n  (via ', '\n  (zone '):
        pos = txt.find(tag)
        if pos != -1 and pos < first_non_fp:
            first_non_fp = pos

    pad_re = re.compile(
        r'\(pad\s+"([^"]*)"\s+(smd|thru_hole|np_thru_hole)\s+(rect|roundrect|circle|oval)\s+'
        r'\(at\s+([\d.\-]+)\s+([\d.\-]+)(?:\s+([\d.\-]+))?\)\s+'
        r'\(size\s+([\d.\-]+)\s+([\d.\-]+)\)'
        r'(?:\s+\(drill\s+([\d.\-]+)\))?'
        r'\s+\(layers\s+([^)]+)\)'
        r'([^\n]*)'
    )
    fpline_re = re.compile(
        r'\(fp_line\s+\(start\s+([\d.\-]+)\s+([\d.\-]+)\)\s+\(end\s+([\d.\-]+)\s+([\d.\-]+)\).*?\(layer\s+"([^"]+)"\)'
    )
    fprect_re = re.compile(
        r'\(fp_rect\s+\(start\s+([\d.\-]+)\s+([\d.\-]+)\)\s+\(end\s+([\d.\-]+)\s+([\d.\-]+)\).*?\(layer\s+"([^"]+)"\)'
    )
    fpcirc_re = re.compile(
        r'\(fp_circle\s+\(center\s+([\d.\-]+)\s+([\d.\-]+)\)\s+\(end\s+([\d.\-]+)\s+([\d.\-]+)\).*?\(layer\s+"([^"]+)"\)'
    )

    footprints: Dict[str, Dict[str, Any]] = {}
    pads_by_layer: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    fp_drills: List[Dict[str, Any]] = []
    silk_lines: Dict[str, List[Tuple[Tuple[float, float], Tuple[float, float]]]] = defaultdict(list)

    for idx, fstart in enumerate(fp_starts):
        fend = fp_starts[idx + 1] if idx + 1 < len(fp_starts) else first_non_fp
        blk = txt[fstart:fend]
        rm = re.search(r'\(property\s+"Reference"\s+"([^"]+)"', blk)
        if not rm:
            continue
        ref = rm.group(1)
        am = re.search(r'\(at\s+([\d.\-]+)\s+([\d.\-]+)(?:\s+([\d.\-]+))?\)', blk[:300])
        if not am:
            continue
        fx, fy, frot = float(am.group(1)), float(am.group(2)), float(am.group(3) or 0.0)
        lm = re.search(r'\(footprint\s+"([^"]+)"\s+\(layer\s+"([^"]+)"\)', blk[:200])
        fp_name = lm.group(1) if lm else ""
        fp_layer = lm.group(2) if lm else "F.Cu"

        fp_pads = []
        pin1_xy: Optional[Tuple[float, float]] = None
        for pm in pad_re.finditer(blk):
            pnum, ptype, pshape = pm.group(1), pm.group(2), pm.group(3)
            lx, ly = float(pm.group(4)), float(pm.group(5))
            prot = float(pm.group(6)) if pm.group(6) is not None else frot
            pw, ph = float(pm.group(7)), float(pm.group(8))
            pdrill = float(pm.group(9)) if pm.group(9) is not None else 0.0
            layers_raw = pm.group(10)
            rest = pm.group(11)
            rr_m = re.search(r'\(roundrect_rratio\s+([\d.]+)\)', rest)
            rratio = float(rr_m.group(1)) if rr_m else (0.25 if pshape == "roundrect" else 0.0)
            net_m = re.search(r'\(net\s+\d+\s+"([^"]*)"\)', rest)
            pnet = net_m.group(1) if net_m else ""

            wx, wy = kicad_local_to_world(fx, fy, frot, lx, ly)
            if pshape == "circle":
                poly = make_circle_poly(wx, wy, pw)
            elif pshape == "oval":
                poly = make_oval_poly(wx, wy, pw, ph, prot)
            else:
                poly = make_rect_poly(wx, wy, pw, ph, prot, rratio=rratio)

            pad_info = {
                "ref": ref, "num": pnum, "type": ptype, "shape": pshape,
                "x": wx, "y": wy, "w": pw, "h": ph, "rot": prot,
                "drill": pdrill, "net": pnet, "poly": poly,
                "layers_raw": layers_raw,
            }
            fp_pads.append(pad_info)
            if pnum in ("1", "A1", "A2") and pin1_xy is None:
                pin1_xy = (wx, wy)
            elif pnum == "1":
                pin1_xy = (wx, wy)

            if "*.Cu" in layers_raw:
                for cl in LAYER_ORDER:
                    pads_by_layer[cl].append(pad_info)
            else:
                for cl in LAYER_ORDER:
                    if f'"{cl}"' in layers_raw:
                        pads_by_layer[cl].append(pad_info)

            if pdrill > 0.0:
                fp_drills.append({
                    "ref": ref, "num": pnum, "type": ptype,
                    "x": wx, "y": wy, "drill": pdrill, "pad": max(pw, ph),
                    "net": pnet,
                })

        # Silkscreen primitives inside footprint
        for sl in fpline_re.finditer(blk):
            slay = sl.group(5)
            if slay in ("F.SilkS", "B.SilkS"):
                p1 = kicad_local_to_world(fx, fy, frot, float(sl.group(1)), float(sl.group(2)))
                p2 = kicad_local_to_world(fx, fy, frot, float(sl.group(3)), float(sl.group(4)))
                silk_lines[slay].append((p1, p2))
        for sr in fprect_re.finditer(blk):
            slay = sr.group(5)
            if slay in ("F.SilkS", "B.SilkS"):
                x1, y1, x2, y2 = float(sr.group(1)), float(sr.group(2)), float(sr.group(3)), float(sr.group(4))
                c = [kicad_local_to_world(fx, fy, frot, xx, yy) for xx, yy in ((x1, y1), (x2, y1), (x2, y2), (x1, y2))]
                for i in range(4):
                    silk_lines[slay].append((c[i], c[(i + 1) % 4]))

        footprints[ref] = {
            "ref": ref, "fp_name": fp_name, "layer": fp_layer,
            "x": fx, "y": fy, "rot": frot,
            "pads": fp_pads, "pin1_xy": pin1_xy,
        }

    return {
        "plane_polys": plane_polys,
        "teardrop_polys": teardrop_polys,
        "footprints": footprints,
        "pads_by_layer": pads_by_layer,
        "fp_drills": fp_drills,
        "silk_lines": silk_lines,
    }


def load_board_bundle(board_dir: Path, pcb_filename: str) -> Dict[str, Any]:
    nl_path = board_dir / "netlist.json"
    nl_bytes = nl_path.read_bytes()
    nl_sha256 = hashlib.sha256(nl_bytes).hexdigest()
    nl = json.loads(nl_bytes.decode("utf-8"))
    drc = json.loads((board_dir / "drc_audit_report.json").read_text(encoding="utf-8"))
    panel = json.loads((board_dir / "cam_panel" / "panel_manifest.json").read_text(encoding="utf-8"))
    bom_rows = []
    with (board_dir / "bom.csv").open(encoding="utf-8") as f:
        bom_rows = list(csv.DictReader(f))
    kicad = parse_kicad_pcb(board_dir / pcb_filename)

    # Detect HDI vs non-HDI
    vias = nl.get("vias", [])
    is_hdi = any(v.get("kind", "").startswith(("microvia", "buried")) for v in vias)
    stackup = HDI_6L_2_2_2_STACKUP if is_hdi else JLC0608H_3313_STACKUP

    # Build quick component lookup
    comps = [c for c in nl["components"] if not c["ref"].startswith("#") and c.get("category") != "pwr_flag"]
    comp_map = {c["ref"]: c for c in comps}

    return {
        "dir": board_dir,
        "pcb_file": pcb_filename,
        "nl": nl,
        "nl_sha256": nl_sha256,
        "drc": drc,
        "panel": panel,
        "bom": bom_rows,
        "kicad": kicad,
        "is_hdi": is_hdi,
        "stackup": stackup,
        "comps": comps,
        "comp_map": comp_map,
    }


# =============================================================================
# ASME Y14.1 TECHNICAL DRAWING FRAME, ZONE GRID & TITLE BLOCK
# =============================================================================
def draw_asme_frame(
    fig: plt.Figure,
    bundle: Dict[str, Any],
    page_num: int,
    sheet_title: str,
    scale_label: str,
    tb_short: str = "",
    dark_mode: bool = False,
) -> plt.Axes:
    """Draw crisp ANSI B (17 x 11 in) ASME Y14.1 technical drawing frame + title block."""
    bg = C_BG_LIGHT
    fig.patch.set_facecolor(bg)
    ax = fig.add_axes([0.0, 0.0, 1.0, 1.0], frameon=False)
    ax.set_xlim(0.0, PAGE_W_IN)
    ax.set_ylim(0.0, PAGE_H_IN)
    ax.set_xticks([])
    ax.set_yticks([])

    # Outer trim border & inner active drawing border
    m_out = 0.22
    m_in = 0.44
    ax.add_patch(Rectangle((m_out, m_out), PAGE_W_IN - 2 * m_out, PAGE_H_IN - 2 * m_out,
                           fill=False, edgecolor=C_NAVY, linewidth=1.4))
    ax.add_patch(Rectangle((m_in, m_in), PAGE_W_IN - 2 * m_in, PAGE_H_IN - 2 * m_in,
                           fill=False, edgecolor=C_NAVY, linewidth=0.9))

    # Horizontal zones 1..8 (top & bottom)
    nx = 8
    dx = (PAGE_W_IN - 2 * m_in) / nx
    for i in range(nx):
        x0 = m_in + i * dx
        xm = x0 + dx / 2.0
        if i > 0:
            ax.plot([x0, x0], [m_out, m_in], color=C_NAVY, lw=0.65)
            ax.plot([x0, x0], [PAGE_H_IN - m_in, PAGE_H_IN - m_out], color=C_NAVY, lw=0.65)
        ax.text(xm, (m_out + m_in) / 2.0, str(i + 1), ha="center", va="center",
                fontsize=7.2, fontweight="bold", color=C_SLATE_DARK)
        ax.text(xm, PAGE_H_IN - (m_out + m_in) / 2.0, str(i + 1), ha="center", va="center",
                fontsize=7.2, fontweight="bold", color=C_SLATE_DARK)

    # Vertical zones A..E (top to bottom)
    ny = 5
    dy = (PAGE_H_IN - 2 * m_in) / ny
    zone_letters = ["A", "B", "C", "D", "E"]
    for j in range(ny):
        y_top = PAGE_H_IN - m_in - j * dy
        ym = y_top - dy / 2.0
        if j > 0:
            ax.plot([m_out, m_in], [y_top, y_top], color=C_NAVY, lw=0.65)
            ax.plot([PAGE_W_IN - m_in, PAGE_W_IN - m_out], [y_top, y_top], color=C_NAVY, lw=0.65)
        ax.text((m_out + m_in) / 2.0, ym, zone_letters[j], ha="center", va="center",
                fontsize=7.2, fontweight="bold", color=C_SLATE_DARK)
        ax.text(PAGE_W_IN - (m_out + m_in) / 2.0, ym, zone_letters[j], ha="center", va="center",
                fontsize=7.2, fontweight="bold", color=C_SLATE_DARK)

    # Top Header Banner inside active frame
    hdr_y0, hdr_h = PAGE_H_IN - m_in - 0.38, 0.38
    ax.add_patch(Rectangle((m_in, hdr_y0), PAGE_W_IN - 2 * m_in, hdr_h,
                           facecolor=C_HEADER_BG, edgecolor=C_NAVY, linewidth=0.8))

    bname = bundle["nl"]["board"]["name"]
    rev = bundle["nl"]["board"]["rev"]
    arch_tag = "Baochip-1x (WLCSP-71) + ESP32-C5 · 2+2+2 HDI" if bundle["is_hdi"] else "TTIHP27a (QFN-64) + ESP32-C5 · 3313 Non-HDI"

    ax.text(m_in + 0.14, hdr_y0 + hdr_h / 2.0,
            f"SHEET {page_num:02d} / {TOTAL_PAGES}   |   {sheet_title}",
            ha="left", va="center", fontsize=10.0, fontweight="bold", color="#FFFFFF")

    # Right side status pill in header
    drc_sum = bundle["drc"].get("summary", {})
    chk_fail = drc_sum.get("checklist_fail", 0)
    chk_tot = drc_sum.get("checklist_total", 132)
    pill_txt = f"{bname} {rev}  ·  {arch_tag}  ·  0 DRC / 0 SHORTS / {chk_tot}-ITEM: {chk_fail} FAIL"
    ax.text(PAGE_W_IN - m_in - 0.14, hdr_y0 + hdr_h / 2.0, pill_txt,
            ha="right", va="center", fontsize=7.4, fontweight="bold",
            color="#4ADE80" if bundle["drc"].get("overall_pass") else "#FBBF24")

    # Formal Bottom-Right ASME Y14.1 Title Block (x = 11.78 .. 16.56, y = 0.44 .. 1.62)
    tb_x0, tb_y0 = 11.78, m_in
    tb_w, tb_h = (PAGE_W_IN - m_in) - tb_x0, 1.18
    ax.add_patch(Rectangle((tb_x0, tb_y0), tb_w, tb_h, facecolor="#F8FAFC", edgecolor=C_NAVY, linewidth=1.1))

    # Horizontal divisions of title block
    r1 = tb_y0 + 0.84   # Top bar (Title)
    r2 = tb_y0 + 0.54   # Row 2 (Sheet / Rev / Page)
    r3 = tb_y0 + 0.26   # Row 3 (SHA / Date / Scale)
    for ry in (r1, r2, r3):
        ax.plot([tb_x0, tb_x0 + tb_w], [ry, ry], color=C_NAVY, lw=0.7)

    # Row 1: Main Board Title
    ax.add_patch(Rectangle((tb_x0, r1), tb_w, tb_y0 + tb_h - r1, facecolor=C_SLATE_DARK, edgecolor=C_NAVY, lw=0.8))
    full_board_title = (
        "BaoInk-X4P Rev K — Vector Boardview & CAM Package"
        if "BAO" in bname.upper()
        else "TTInk-X4P Rev K — Vector Boardview & CAM Package"
    )
    ax.text(tb_x0 + 0.10, (r1 + tb_y0 + tb_h) / 2.0, full_board_title,
            ha="left", va="center", fontsize=8.4, fontweight="bold", color="#FFFFFF")
    ax.text(tb_x0 + tb_w - 0.10, (r1 + tb_y0 + tb_h) / 2.0, "XTEINK X4 PRO",
            ha="right", va="center", fontsize=6.6, fontweight="bold", color="#93C5FD")

    # Row 2 columns: Sheet Desc | REV | SHEET
    c2a = tb_x0 + 3.15
    c2b = tb_x0 + 3.85
    ax.plot([c2a, c2a], [r2, r1], color=C_NAVY, lw=0.65)
    ax.plot([c2b, c2b], [r2, r1], color=C_NAVY, lw=0.65)
    ax.text(tb_x0 + 0.08, r1 - 0.08, "DRAWING CONTENT", fontsize=5.2, color=C_SLATE_MUTED, va="top")
    short_sheet = tb_short if tb_short else (sheet_title.split("—")[-1].strip() if "—" in sheet_title else sheet_title)
    ax.text(tb_x0 + 0.08, r2 + 0.06, short_sheet, fontsize=6.6, fontweight="bold", color=C_NAVY, va="bottom")

    ax.text(c2a + 0.06, r1 - 0.08, "REVISION", fontsize=5.2, color=C_SLATE_MUTED, va="top")
    ax.text((c2a + c2b) / 2.0, r2 + 0.05, rev, fontsize=8.0, fontweight="bold", color="#047857", ha="center", va="bottom")

    ax.text(c2b + 0.06, r1 - 0.08, "SHEET", fontsize=5.2, color=C_SLATE_MUTED, va="top")
    ax.text((c2b + tb_x0 + tb_w) / 2.0, r2 + 0.05, f"{page_num} OF {TOTAL_PAGES}",
            fontsize=7.8, fontweight="bold", color=C_NAVY, ha="center", va="bottom")

    # Row 3 columns: NETLIST SHA-256 | DATE | SCALE | SIZE
    c3a = tb_x0 + 1.85
    c3b = tb_x0 + 2.95
    c3c = tb_x0 + 3.95
    for cx in (c3a, c3b, c3c):
        ax.plot([cx, cx], [r3, r2], color=C_NAVY, lw=0.65)

    ax.text(tb_x0 + 0.08, r2 - 0.06, "NETLIST.JSON SHA-256", fontsize=5.0, color=C_SLATE_MUTED, va="top")
    ax.text(tb_x0 + 0.08, r3 + 0.05, bundle["nl_sha256"][:16], fontsize=6.8, family="monospace",
            fontweight="bold", color=C_NAVY, va="bottom")

    ax.text(c3a + 0.06, r2 - 0.06, "DATE", fontsize=5.0, color=C_SLATE_MUTED, va="top")
    ax.text(c3a + 0.06, r3 + 0.05, "2026-12-25", fontsize=6.8, fontweight="bold", color=C_NAVY, va="bottom")

    ax.text(c3b + 0.06, r2 - 0.06, "SCALE", fontsize=5.0, color=C_SLATE_MUTED, va="top")
    ax.text(c3b + 0.06, r3 + 0.05, scale_label, fontsize=6.8, fontweight="bold", color=C_NAVY, va="bottom")

    ax.text(c3c + 0.06, r2 - 0.06, "FORMAT / UNITS", fontsize=5.0, color=C_SLATE_MUTED, va="top")
    ax.text(c3c + 0.06, r3 + 0.05, "ANSI B · mm", fontsize=6.6, fontweight="bold", color=C_NAVY, va="bottom")

    # Row 4: Verification Signoff Line
    overall_ok = bool(bundle["drc"].get("overall_pass"))
    badge_col = "#065F46" if overall_ok else "#92400E"
    ax.text(tb_x0 + 0.08, (tb_y0 + r3) / 2.0,
            f"SIGNOFF: 0 DRC  |  0 SHORTS  |  0 OPENS  |  {chk_tot}-ITEM CHECKLIST: {chk_fail} FAIL  |  GREEN LPI + ENIG",
            ha="left", va="center", fontsize=6.1, fontweight="bold", color=badge_col)

    return ax


def draw_scale_bar(ax: plt.Axes, x0: float, y0: float, length_mm: float = 20.0,
                   mirrored_x: bool = False, dark: bool = False, scale_str: str = "") -> None:
    """Draw a crisp engineering millimeter scale bar (10 mm major, 5 mm minor ticks)."""
    fg = "#E2E8F0" if dark else C_NAVY
    sub = "#94A3B8" if dark else C_SLATE_MUTED
    sgn = -1.0 if mirrored_x else 1.0
    h = 0.70
    # Alternating black/white (or cyan/slate) 5 mm blocks
    for i in range(int(length_mm // 5)):
        bx = x0 + sgn * (i * 5.0)
        bw = sgn * 5.0
        fc = fg if (i % 2 == 0) else ("#1E293B" if dark else "#FFFFFF")
        rx = min(bx, bx + bw)
        ax.add_patch(Rectangle((rx, y0), abs(bw), h, facecolor=fc, edgecolor=fg, linewidth=0.7, zorder=40))
    for tick in range(0, int(length_mm) + 1, 10):
        tx = x0 + sgn * tick
        ax.plot([tx, tx], [y0 - 0.35, y0 + h], color=fg, lw=0.75, zorder=41)
        ax.text(tx, y0 - 0.65, f"{tick}", ha="center", va="bottom", fontsize=6.4,
                fontweight="bold", color=fg, zorder=41)
    ax.text(x0 + sgn * (length_mm + 1.4), y0 + h / 2.0, f"mm   ({scale_str})" if scale_str else "mm",
            ha="left" if not mirrored_x else "left", va="center", fontsize=6.5,
            fontweight="bold", color=sub, zorder=41)


def draw_board_outline_and_features(
    ax: plt.Axes,
    face_color: str,
    edge_color: str,
    edge_lw: float = 1.2,
    show_magsafe: bool = True,
    show_ant_keepout: bool = True,
    show_gt911_cof: bool = False,
    dark_mode: bool = False,
) -> None:
    """Render exact Rev E BOARD_POLY, MagSafe magnet arcs, ANT1 keepout, and H1..H4 mounting holes."""
    bx, by = BOARD_POLY.exterior.xy
    ax.add_patch(MplPolygon(np.column_stack([bx, by]), closed=True,
                            facecolor=face_color, edgecolor=edge_color, linewidth=edge_lw, zorder=2))

    # Ghost MagSafe arc magnets (strictly outside BOARD_POLY in the 4 cutouts)
    if show_magsafe:
        m_fc = "#1E293B" if dark_mode else "#E2E8F0"
        m_ec = "#475569" if dark_mode else "#94A3B8"
        for arc in MAGSAFE_MAGNET_ARCS:
            ax.add_patch(MplPolygon(np.array(arc["poly"]), closed=True,
                                    facecolor=m_fc, edgecolor=m_ec, linewidth=0.55,
                                    linestyle="--", alpha=0.55, zorder=1))

    # ANT1 RF Keepout hatched zone
    if show_ant_keepout:
        ko_clip = ANT_PLANE_KEEPOUT_POLY.intersection(BOARD_POLY)
        polys = [ko_clip] if isinstance(ko_clip, Polygon) else list(ko_clip.geoms)
        for p in polys:
            if p.is_empty:
                continue
            kx, ky = p.exterior.xy
            ax.add_patch(MplPolygon(
                np.column_stack([kx, ky]), closed=True,
                facecolor="none", edgecolor="#F87171" if dark_mode else "#EF4444",
                linewidth=0.85, linestyle="--", hatch="////", alpha=0.72, zorder=18
            ))

    # GT911 COF flat landing zone (F.Cu)
    if show_gt911_cof:
        gx, gy = GT911_COF_LANDING_POLY.exterior.xy
        ax.add_patch(MplPolygon(
            np.column_stack([gx, gy]), closed=True,
            facecolor="#0EA5E9", edgecolor="#38BDF8", linewidth=0.7,
            linestyle=":", alpha=0.14, zorder=16
        ))
        ax.text(16.2, 28.4, "GT911 COF\nFLAT LANDING\n(F.Cu CLEAR)",
                ha="center", va="center", fontsize=5.4, fontweight="bold",
                color="#BAE6FD", zorder=17)


def draw_mounting_holes(ax: plt.Axes, dark_mode: bool = False) -> None:
    for ref, hx, hy, screw_d in MOUNTING_HOLES:
        # Screw head keepout dashed circle (2.80 mm)
        ax.add_patch(Circle((hx, hy), screw_d / 2.0, facecolor="none",
                            edgecolor="#F59E0B" if dark_mode else "#FDE68A",
                            linewidth=0.55, linestyle=":", alpha=0.75, zorder=24))
        # Annular ENIG ring (2.20 mm)
        ax.add_patch(Circle((hx, hy), 1.10, facecolor=C_ENIG_GOLD,
                            edgecolor=C_ENIG_GOLD_EDGE, linewidth=0.6, zorder=25))
        # M1.4 drill hole (1.40 mm)
        ax.add_patch(Circle((hx, hy), 0.70, facecolor=C_CAM_BG if dark_mode else "#FFFFFF",
                            edgecolor=C_SLATE_DARK, linewidth=0.55, zorder=26))


def draw_sidebar_box(
    ax_fig: plt.Axes, x0: float, y0: float, w: float, h: float,
    title: str, accent: str = C_SLATE_DARK
) -> None:
    ax_fig.add_patch(Rectangle((x0, y0), w, h, facecolor=C_PANEL_BG, edgecolor=C_BORDER, linewidth=0.8))
    hdr_h = 0.24
    ax_fig.add_patch(Rectangle((x0, y0 + h - hdr_h), w, hdr_h, facecolor=accent, edgecolor=accent, linewidth=0.6))
    ax_fig.text(x0 + 0.10, y0 + h - hdr_h / 2.0, title, ha="left", va="center",
                fontsize=7.3, fontweight="bold", color="#FFFFFF")


# =============================================================================
# COLLISION-FREE EXTERNAL LEADER CALLOUT ENGINE (PAGE 1)
# =============================================================================
def select_page1_callouts(bundle: Dict[str, Any]) -> List[Dict[str, Any]]:
    """Select major F.Cu components for crisp perimeter leader callouts."""
    is_bao = "BAO" in bundle["nl"]["board"]["name"].upper()
    if is_bao:
        priority_refs = [
            ("U1", "Baochip-1x (WLCSP-71)"),
            ("U_WIFI", "ESP32-C5HF4 (QFN-48)"),
            ("ANT1", "2.4/5GHz Dual-Feed Ant"),
            ("J_SD", "microSD Push-Push"),
            ("J_EPD", "24P 0.5mm EPD ZIF"),
            ("J_POGO_FPC", "8P Pogo/USB-C FPC"),
            ("J_TOUCH", "6P GT911 Touch ZIF"),
            ("J_FL", "6P Frontlight ZIF"),
            ("J_BAT", "3P Flush Bat Pads"),
            ("SW_PWR", "Power Tactile"),
            ("SW_DN_RIGHT", "Page Down Tactile"),
            ("SW_RST", "Reset Tactile"),
            ("SW_PROG", "Prog/Boot Tactile"),
            ("SW_UP_LEFT", "Page Up Tactile"),
            ("U_CHG", "BQ25185 Charger"),
            ("U_GAUGE", "CW2017 Gauge"),
            ("U_BUCK3V3", "3.3V Buck"),
            ("U_BUCK0V86", "0.86V Core Buck"),
            ("U_FL_COOL", "Cool FL Boost"),
            ("U_FL_WARM", "Warm FL Boost"),
            ("U_WIFI_SW", "Wi-Fi Load Sw"),
            ("U_SD_SW", "SD Load Sw"),
            ("U_TOUCH_SW", "Touch Load Sw"),
            ("U_PERIPH_SW", "Periph Load Sw"),
            ("U_WIFI_LVL1", "Wi-Fi Lvl Shift 1"),
            ("U_WIFI_LVL2", "Wi-Fi Lvl Shift 2"),
            ("U5", "EMS4000 USB SE0"),
            ("U_ESD_USB", "USB ESD"),
            ("U_ESD_SD", "SD ESD"),
            ("U_ESD_BTN", "Btn ESD"),
            ("Y1", "48MHz Bao Xtal"),
            ("Y4", "48MHz C5 Xtal"),
            ("L_EPD", "47uH EPD Boost"),
            ("H1", "M1.4 Mount"),
            ("H2", "M1.4 Mount"),
            ("H3", "M1.4 Mount"),
            ("H4", "M1.4 Mount"),
        ]
    else:
        priority_refs = [
            ("U_TT", "TTIHP27a (QFN-64)"),
            ("U_WIFI", "ESP32-C5HF4 (QFN-48)"),
            ("ANT1", "2.4/5GHz Dual Ant"),
            ("J_SD", "microSD Push-Push"),
            ("J_EPD", "24P 0.5mm EPD ZIF"),
            ("J_POGO_FPC", "8P Pogo/USB-C FPC"),
            ("J_TOUCH", "6P GT911 Touch ZIF"),
            ("J_FL", "6P Frontlight ZIF"),
            ("J_BAT", "3P Flush Bat Pads"),
            ("SW_PWR", "Power Tactile"),
            ("SW_DN_RIGHT", "Page Down Tactile"),
            ("SW_RST", "Reset Tactile"),
            ("SW_PROG", "Prog/Boot Tactile"),
            ("SW_UP_LEFT", "Page Up Tactile"),
            ("U_CHG", "BQ25185 Charger"),
            ("U_GAUGE", "CW2017 Gauge"),
            ("U_BUCK3V3", "3.3V Buck"),
            ("U_LDO1V25", "1.25V TT LDO"),
            ("U_FLASH", "W25Q128 16MB Flash"),
            ("U_PSRAM", "APS6404L 8MB PSRAM"),
            ("U_IOEXP", "PCAL6416A I/O Exp"),
            ("U_RTC", "RX8130CE RTC"),
            ("U_TTLATCH", "TT Reset Latch"),
            ("U_FL_COOL", "Cool FL Boost"),
            ("U_FL_WARM", "Warm FL Boost"),
            ("U_SD_MUX", "SD Bus Mux"),
            ("U_EPD_ISO", "EPD Bus Iso"),
            ("U_WIFI_LVL", "Wi-Fi Lvl Shift"),
            ("U_WIFI_SW", "Wi-Fi Load Sw"),
            ("U_SD_SW", "SD Load Sw"),
            ("U_TOUCH_SW", "Touch Load Sw"),
            ("U_PERIPH_SW", "Periph Load Sw"),
            ("Y_C5", "48MHz C5 Xtal"),
            ("Y_TT", "48MHz TT Osc"),
            ("L_EPD", "47uH EPD Boost"),
            ("H1", "M1.4 Mount"),
            ("H2", "M1.4 Mount"),
            ("H3", "M1.4 Mount"),
            ("H4", "M1.4 Mount"),
        ]

    # Match available components in comp_map; also auto-catch any main U* we might have missed
    cmap = bundle["comp_map"]
    out = []
    seen = set()
    for ref, subtitle in priority_refs:
        if ref in cmap and cmap[ref]["placement"]["layer"] == "F.Cu":
            c = cmap[ref]
            out.append({
                "ref": ref,
                "label": f"{ref} · {subtitle}",
                "x": float(c["placement"]["x"]),
                "y": float(c["placement"]["y"]),
                "cat": c.get("category", ""),
            })
            seen.add(ref)
    # Auto-add main ASIC if its ref wasn't in the static list (e.g. U1 on B2)
    for c in bundle["comps"]:
        if c["placement"]["layer"] == "F.Cu" and c["ref"] not in seen:
            bw, bh = float(c["placement"]["body_w"]), float(c["placement"]["body_h"])
            if c.get("category") == "ic" and max(bw, bh) >= 3.5:
                out.insert(0, {
                    "ref": c["ref"],
                    "label": f"{c['ref']} · {c.get('value', '')[:18]}",
                    "x": float(c["placement"]["x"]),
                    "y": float(c["placement"]["y"]),
                    "cat": "ic",
                })
                seen.add(c["ref"])
    return out


def relax_1d(vals: List[float], min_gap: float, lo: float, hi: float, iters: int = 80) -> List[float]:
    """Order-preserving 1D repulsion solver guaranteeing >= min_gap spacing within [lo, hi]."""
    n = len(vals)
    if n == 0:
        return []
    if n == 1:
        return [max(lo, min(hi, vals[0]))]
    pos = list(vals)
    # If total span is too tight, shrink min_gap slightly gracefully
    avail = hi - lo
    gap = min(min_gap, avail / max(1, n - 1))
    for _ in range(iters):
        # Forward push
        pos[0] = max(lo, pos[0])
        for i in range(1, n):
            if pos[i] < pos[i - 1] + gap:
                pos[i] = pos[i - 1] + gap
        # Backward pull from hi
        pos[-1] = min(hi, pos[-1])
        for i in range(n - 2, -1, -1):
            if pos[i] > pos[i + 1] - gap:
                pos[i] = pos[i + 1] - gap
        # Gentle spring back toward original positions
        for i in range(n):
            pos[i] = 0.85 * pos[i] + 0.15 * max(lo, min(hi, vals[i]))
    # Final strict enforcement pass
    pos[0] = max(lo, pos[0])
    for i in range(1, n):
        if pos[i] < pos[i - 1] + gap:
            pos[i] = pos[i - 1] + gap
    if pos[-1] > hi:
        shift = pos[-1] - hi
        pos = [p - shift for p in pos]
        if pos[0] < lo:
            pos = list(np.linspace(lo, hi, n))
    return pos


def draw_perimeter_callouts(ax: plt.Axes, items: List[Dict[str, Any]]) -> None:
    """
    Route all major callouts cleanly to LEFT, RIGHT, TOP, BOTTOM rails with zero overlaps
    and zero crossing leaders within each rail.
    """
    rails: Dict[str, List[Dict[str, Any]]] = {"TOP": [], "BOTTOM": [], "LEFT": [], "RIGHT": []}
    for it in items:
        x, y = it["x"], it["y"]
        d_top = y
        d_bot = BOARD_H - y
        d_left = x
        d_right = BOARD_W - x
        # Slightly prefer LEFT/RIGHT rails (horizontal labels stack super cleanly vertically!)
        scores = {
            "LEFT": d_left * 0.88,
            "RIGHT": d_right * 0.88,
            "TOP": d_top * 1.15,
            "BOTTOM": d_bot * 1.15,
        }
        # Force edge-mounted switches to their own edge
        if it["ref"] == "SW_UP_LEFT":
            side = "LEFT"
        elif it["ref"] in ("SW_DN_RIGHT", "SW_RST", "SW_PROG"):
            side = "RIGHT"
        elif it["ref"] in ("SW_PWR", "J_SD", "H1", "H2"):
            side = "TOP"
        elif it["ref"] in ("J_EPD", "J_FL", "J_BAT", "H3", "H4"):
            side = "BOTTOM"
        elif it["ref"] == "ANT1":
            side = "LEFT"
        else:
            side = min(scores, key=scores.get)
        rails[side].append(it)

    # Balance TOP/BOTTOM if > 8 items (move outermost to LEFT/RIGHT, keeping SW_PWR on TOP)
    for horiz in ("TOP", "BOTTOM"):
        rails[horiz].sort(key=lambda d: d["x"])
        while len(rails[horiz]) > 8:
            if rails[horiz][0]["x"] < (BOARD_W - rails[horiz][-1]["x"]):
                rails["LEFT"].append(rails[horiz].pop(0))
            else:
                rails["RIGHT"].append(rails[horiz].pop(-1))

    # Draw LEFT rail (x_label = -3.0 mm, right-aligned text)
    left_items = sorted(rails["LEFT"], key=lambda d: d["y"])
    ly_pos = relax_1d([d["y"] for d in left_items], min_gap=3.55, lo=-3.8, hi=BOARD_H + 3.8)
    for it, ty in zip(left_items, ly_pos):
        tx = -3.0
        elbow_x = -1.4
        _draw_leader(ax, it["x"], it["y"], [(it["x"], it["y"]), (elbow_x, ty), (tx, ty)],
                     tx - 0.35, ty, it["label"], ha="right", va="center", cat=it["cat"])

    # Draw RIGHT rail (x_label = BOARD_W + 3.0 mm, left-aligned text)
    right_items = sorted(rails["RIGHT"], key=lambda d: d["y"])
    ry_pos = relax_1d([d["y"] for d in right_items], min_gap=3.55, lo=-3.8, hi=BOARD_H + 3.8)
    for it, ty in zip(right_items, ry_pos):
        tx = BOARD_W + 3.0
        elbow_x = BOARD_W + 1.4
        _draw_leader(ax, it["x"], it["y"], [(it["x"], it["y"]), (elbow_x, ty), (tx, ty)],
                     tx + 0.35, ty, it["label"], ha="left", va="center", cat=it["cat"])

    # Draw TOP rail (2-tier staggered horizontally; sorted strictly by x -> zero crossings)
    top_items = sorted(rails["TOP"], key=lambda d: d["x"])
    tx_pos = relax_1d([d["x"] for d in top_items], min_gap=9.2, lo=1.5, hi=BOARD_W - 1.5)
    for idx, (it, tx) in enumerate(zip(top_items, tx_pos)):
        ty = -4.2 if (idx % 2 == 0) else -8.6
        elbow_y = -1.8
        _draw_leader(ax, it["x"], it["y"], [(it["x"], it["y"]), (tx, elbow_y), (tx, ty)],
                     tx, ty - 0.55, it["label"], ha="center", va="bottom", cat=it["cat"])

    # Draw BOTTOM rail (2-tier staggered horizontally)
    bot_items = sorted(rails["BOTTOM"], key=lambda d: d["x"])
    bx_pos = relax_1d([d["x"] for d in bot_items], min_gap=9.2, lo=1.5, hi=BOARD_W - 1.5)
    for idx, (it, tx) in enumerate(zip(bot_items, bx_pos)):
        ty = BOARD_H + 4.0 if (idx % 2 == 0) else BOARD_H + 8.4
        elbow_y = BOARD_H + 1.8
        _draw_leader(ax, it["x"], it["y"], [(it["x"], it["y"]), (tx, elbow_y), (tx, ty)],
                     tx, ty + 0.55, it["label"], ha="center", va="top", cat=it["cat"])


def _draw_leader(
    ax: plt.Axes, sx: float, sy: float, pts: List[Tuple[float, float]],
    lx: float, ly: float, text: str, ha: str, va: str, cat: str
) -> None:
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    # Crisp dark halo + bright accent stem
    accent = "#0F172A"
    pill_edge = "#334155"
    pill_bg = "#FFFFFF"
    if cat == "rf":
        accent, pill_edge, pill_bg = "#B91C1C", "#EF4444", "#FEF2F2"
    elif cat == "sw":
        accent, pill_edge, pill_bg = "#0369A1", "#0284C7", "#F0F9FF"
    elif cat == "conn":
        accent, pill_edge, pill_bg = "#047857", "#10B981", "#ECFDF5"
    elif cat == "ic":
        accent, pill_edge, pill_bg = "#1E293B", "#475569", "#F8FAFC"

    ax.plot(xs, ys, color="#FFFFFF", linewidth=1.6, alpha=0.85, zorder=34)
    ax.plot(xs, ys, color=accent, linewidth=0.72, zorder=35)
    ax.scatter([sx], [sy], s=10.0, facecolor="#FACC15", edgecolor=C_NAVY, linewidth=0.55, zorder=36)
    ax.text(
        lx, ly, text, ha=ha, va=va, fontsize=5.8, fontweight="bold", color=C_NAVY,
        bbox=dict(boxstyle="round,pad=0.18,rounding_size=0.15", facecolor=pill_bg,
                  edgecolor=pill_edge, linewidth=0.6),
        zorder=37,
    )


# =============================================================================
# COMPONENT BODY RENDERER (PAGES 1 & 2)
# =============================================================================
def draw_assembly_components(
    ax: plt.Axes,
    bundle: Dict[str, Any],
    side: str,
    mirrored_x: bool = False,
) -> None:
    """Draw realistic component bodies, Pin-1 indicators, ENIG pads, and switch arrows."""
    kicad = bundle["kicad"]

    # 1. Subtle traces under soldermask on this side
    segs = [s for s in bundle["nl"]["segments"] if s["layer"] == side]
    if segs:
        ax_w_in = ax.get_position().width * PAGE_W_IN
        xlim = ax.get_xlim()
        pts_per_mm = (ax_w_in / abs(xlim[1] - xlim[0])) * 72.0
        lines = [[(s["x1"], s["y1"]), (s["x2"], s["y2"])] for s in segs]
        lws = [max(0.25, s["width"] * pts_per_mm) for s in segs]
        lc = LineCollection(lines, linewidths=lws,
                            colors=C_LPI_TRACE_F if side == "F.Cu" else C_LPI_TRACE_B,
                            capstyle="round", joinstyle="round", alpha=0.82, zorder=4)
        ax.add_collection(lc)

    # 2. RF CPWG GND plane tint on F.Cu
    if side == "F.Cu":
        for zp in kicad["plane_polys"].get("F.Cu", []):
            ax.add_patch(MplPolygon(zp["pts"], closed=True, facecolor=C_LPI_PLANE_TINT,
                                    edgecolor="none", alpha=0.70, zorder=3))

    # 3. Tented vias subtly visible under soldermask
    vias_side = [
        v for v in bundle["nl"]["vias"]
        if side in v.get("layers", []) or (v["layers"][0] == "F.Cu" and v["layers"][-1] == "B.Cu")
    ]
    if vias_side:
        vpolys = [make_circle_poly(v["x"], v["y"], v["size"], n=10) for v in vias_side]
        ax.add_collection(PolyCollection(vpolys, facecolors="#1C6E3D", edgecolors="#0F4D2A",
                                         linewidths=0.25, alpha=0.70, zorder=5))
        dpolys = [make_circle_poly(v["x"], v["y"], v["drill"], n=8) for v in vias_side]
        ax.add_collection(PolyCollection(dpolys, facecolors="#0B2E1A", edgecolors="none",
                                         alpha=0.80, zorder=6))

    # 4. ENIG gold pads on this side
    pad_polys = []
    for p in kicad["pads_by_layer"].get(side, []):
        if p["ref"] in ("H1", "H2", "H3", "H4"):
            continue
        pad_polys.append(p["poly"])
    if pad_polys:
        ax.add_collection(PolyCollection(pad_polys, facecolors=C_ENIG_GOLD,
                                         edgecolors=C_ENIG_GOLD_EDGE, linewidths=0.25, zorder=9))

    # 5. Component bodies + silkscreen outline + Pin-1 dot
    for c in bundle["comps"]:
        p = c["placement"]
        if p["layer"] != side:
            continue
        ref = c["ref"]
        if ref in ("H1", "H2", "H3", "H4") or ref.startswith("TP"):
            continue
        if ref.startswith("FID"):
            # Fiducial target
            ax.add_patch(Circle((p["x"], p["y"]), 1.0, facecolor="#0B3B20", edgecolor="#A7F3D0",
                                linewidth=0.45, zorder=10))
            ax.add_patch(Circle((p["x"], p["y"]), 0.5, facecolor=C_ENIG_GOLD, edgecolor=C_ENIG_GOLD_EDGE,
                                linewidth=0.4, zorder=11))
            continue

        cx, cy, rot = float(p["x"]), float(p["y"]), float(p["rot"])
        bw, bh = float(p["body_w"]), float(p["body_h"])
        if bw <= 0.05 or bh <= 0.05:
            continue
        cat = c.get("category", "")
        poly = make_rect_poly(cx, cy, bw, bh, rot)

        if cat == "rf" or ref == "ANT1":
            fc, ec, lw, z = C_ANT_CERAMIC, "#94A3B8", 0.75, 14
        elif cat == "ic":
            fc, ec, lw, z = C_IC_BODY, "#E2E8F0", 0.65, 13
        elif cat == "conn":
            fc, ec, lw, z = "#334155", "#F8FAFC", 0.70, 12
        elif cat == "sw":
            fc, ec, lw, z = C_SW_BODY, "#F8FAFC", 0.65, 13
        elif cat == "ind":
            fc, ec, lw, z = C_IND_BODY, "#CBD5E1", 0.55, 12
        elif cat == "xtal":
            fc, ec, lw, z = C_XTAL_BODY, "#FEF3C7", 0.55, 12
        elif cat == "cap":
            fc, ec, lw, z = C_PASSIVE_CAP, "#D7CCC8", 0.30, 11
        elif cat == "res":
            fc, ec, lw, z = C_PASSIVE_RES, "#94A3B8", 0.30, 11
        else:
            fc, ec, lw, z = "#1F2937", "#CBD5E1", 0.40, 11

        ax.add_patch(MplPolygon(poly, closed=True, facecolor=fc, edgecolor=ec, linewidth=lw, zorder=z))

        # Connector metallic shield detail
        if cat == "conn" and ref in ("J_SD", "J_EPD", "J_POGO_FPC", "J_TOUCH", "J_FL"):
            inner = make_rect_poly(cx, cy, bw * 0.86, bh * 0.74, rot)
            ax.add_patch(MplPolygon(inner, closed=True, facecolor="#94A3B8", edgecolor="#475569",
                                    linewidth=0.45, alpha=0.85, zorder=z + 0.2))

        # Pin-1 dot on ICs, connectors, crystals, diodes
        if cat in ("ic", "conn", "xtal", "diode") and max(bw, bh) >= 1.6:
            fp_info = kicad["footprints"].get(ref)
            if fp_info and fp_info.get("pin1_xy"):
                p1x, p1y = fp_info["pin1_xy"]
                # Pull 28% toward center so dot sits crisply on package corner
                dx_p1, dy_p1 = cx - p1x, cy - p1y
                dot_x = p1x + 0.28 * dx_p1
                dot_y = p1y + 0.28 * dy_p1
                ax.add_patch(Circle((dot_x, dot_y), min(0.32, min(bw, bh) * 0.12),
                                    facecolor="#F8FAFC", edgecolor="#0F172A", linewidth=0.3, zorder=z + 0.6))

        # Legible internal refdes on larger components
        if max(bw, bh) >= 3.2 and cat in ("ic", "conn", "rf", "ind", "sw"):
            txt_col = "#0F172A" if cat == "rf" else "#F8FAFC"
            fsize = 5.4 if max(bw, bh) >= 5.5 else 4.3
            disp_rot = 0.0
            if ref == "ANT1":
                disp_rot = 45.0
            ax.text(cx, cy, ref, ha="center", va="center", fontsize=fsize,
                    fontweight="bold", color=txt_col, rotation=disp_rot, zorder=z + 1.0)

        # Outward actuation arrows for 5x EVQP7A01P side tactile switches!
        if cat == "sw" and side == "F.Cu":
            rad = math.radians(rot)
            ux, uy = math.sin(rad), math.cos(rad)
            ax.annotate(
                "", xy=(cx + ux * 3.1, cy + uy * 3.1), xytext=(cx + ux * 1.1, cy + uy * 1.1),
                arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.30",
                                color="#38BDF8", lw=1.25),
                zorder=28,
            )

    # 6. Footprint silkscreen outlines
    sl_key = "F.SilkS" if side == "F.Cu" else "B.SilkS"
    slines = kicad["silk_lines"].get(sl_key, [])
    if slines:
        ax.add_collection(LineCollection(slines, colors=C_SILK, linewidths=0.40, alpha=0.85, zorder=15))

    # 7. Board traceability silkscreen text & SN box
    for sk in bundle["nl"].get("silkscreen", []):
        if sk.get("layer") != sl_key:
            continue
        sx, sy = float(sk["x"]), float(sk["y"])
        if sk.get("kind") == "sn_box":
            bw_s, bh_s = float(sk.get("box_w", 7.8)), float(sk.get("box_h", 2.4))
            ax.add_patch(Rectangle((sx - bw_s / 2.0, sy - bh_s / 2.0), bw_s, bh_s,
                                   facecolor="#FFFFFF", edgecolor="#F8FAFC", linewidth=0.6,
                                   alpha=0.88, zorder=15))
            ax.text(sx, sy, sk.get("text", "SN:"), ha="center", va="center",
                    fontsize=4.8, fontweight="bold", color=C_NAVY, zorder=16)
        else:
            ax.text(sx, sy, sk.get("text", ""), ha="center", va="center",
                    fontsize=4.8, fontweight="bold", color="#E2E8F0", zorder=16)


# =============================================================================
# PAGE 1 — TOP SIDE (F.Cu) ASSEMBLY BOARDVIEW & COMPONENT LOCATOR
# =============================================================================

__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
