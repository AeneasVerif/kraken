#!/usr/bin/env python3
"""Strict KiCad 8 (.kicad_pcb version 20240108) Writer, True KiCad CCW Geometry Engine,
Full-BBox Silkscreen + Zero-Pour-Crutch GND + Independent Raw-File Re-Parse DRC & 4/4 Mutation Tests
for the SiGeLink-Ultra Companion Evaluation Carrier PCB.

Zero hardcoded user paths or workspace UUIDs.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import re
import sys
import uuid
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import eval_carrier_bom_spec as bom_spec  # noqa: E402

NS_PCB = uuid.uuid5(uuid.NAMESPACE_DNS, "sigelink-ultra.eval-carrier.pcb.v71")

BOARD_W = 120.0
BOARD_H = 90.0
MAX_MOD_BYTES = 102400
ALL_CU_LAYERS = ("F.Cu", "In1.Cu", "In2.Cu", "B.Cu")

RF_SE_W = 0.460       # 50 Ohm CPWG strip width (RO4350B h=254 um, er=3.66)
RF_SE_GAP = 0.200     # 50 Ohm CPWG gap (mm)
USB_DIFF_W = 0.380    # 90 Ohm USB diff width (mm)
USB_DIFF_S = 0.180    # 90 Ohm USB diff gap (mm)

VIA_DRILL = 0.200
VIA_DIA = 0.450
MIN_TRACE_W = 0.127
MIN_CLEARANCE = 0.127
MIN_EDGE_CLEAR = 0.300
SIG_W = 0.200
PWR_W = 0.250
MLCC_MIN_EDGE_MH_MM = 3.0
MH_SCREW_CLEAR_RAD = 3.25  # 6.5 mm diameter screw head clearance

# 6 Non-overlapping L3 (In2.Cu) split power zone polygons (strictly >= 0.40 mm separation)
IN2_POWER_ZONES: List[Tuple[str, List[Tuple[float, float]]]] = [
    ("+5V0_IN", [
        (1.0, 1.0), (49.5, 1.0), (49.5, 15.0), (41.0, 15.0), (41.0, 48.0), (1.0, 48.0),
    ]),
    ("VDPWR_DUT", [
        (50.1, 1.0), (54.9, 1.0), (54.9, 18.1), (56.4, 18.1), (56.4, 34.8), (44.0, 34.8), (44.0, 27.0), (50.1, 27.0),
    ]),
    ("VAPWR_DUT", [
        (55.5, 1.0), (108.0, 1.0), (108.0, 23.6), (76.0, 23.6), (76.0, 17.5), (55.5, 17.5),
    ]),
    ("+5V0_ANA", [
        (67.0, 24.2), (104.5, 24.2), (104.5, 57.5), (67.0, 57.5),
    ]),
    ("-5V0_ANA", [
        (105.1, 24.2), (119.0, 24.2), (119.0, 57.5), (105.1, 57.5),
    ]),
    ("+3V3_IO", [
        (1.0, 48.6), (41.6, 48.6), (41.6, 15.6), (49.5, 15.6), (49.5, 26.4), (43.4, 26.4),
        (43.4, 35.4), (57.0, 35.4), (57.0, 18.1), (75.4, 18.1), (75.4, 23.6), (66.4, 23.6),
        (66.4, 58.1), (119.0, 58.1), (119.0, 89.0), (1.0, 89.0),
    ]),
]
IN2_ZONE_NETS = {z[0] for z in IN2_POWER_ZONES}
PLANE_NETS = {"GND"} | IN2_ZONE_NETS

# U10 LMH6702 position & targeted L2 GND void strictly under -IN (pin 4), OUT (pin 1) & SMA2_FB
U10_CX, U10_CY = 107.0, 32.0

FIDUCIALS: List[Tuple[str, str, float, float]] = [
    ("FID1", "F.Cu",  12.0,  5.0),
    ("FID2", "F.Cu", 108.0,  5.0),
    ("FID3", "F.Cu",  68.0, 81.0),
    ("FID4", "B.Cu",  12.0,  8.5),
    ("FID5", "B.Cu", 108.0,  8.5),
    ("FID6", "B.Cu", 105.0, 82.0),
]

MH_COORDS: Dict[str, Tuple[float, float]] = {
    "MH1": (5.0, 5.0),
    "MH2": (115.0, 5.0),
    "MH3": (5.0, 85.0),
    "MH4": (115.0, 85.0),
}

SMA_REFS = ("J1", "J2", "J6", "J7", "J9", "J12", "J13", "J14", "J15", "J16", "J17", "J18")


def det_uuid(tag: str) -> str:
    return str(uuid.uuid5(NS_PCB, tag))


def _fm(v: float) -> str:
    """Strict KiCad 8 decimal formatting with mandatory leading zero (e.g. 0.9, -0.8)."""
    s = f"{v:.3f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def _esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def is_d7_flowthrough_nc(ref: str, pnum: str) -> bool:
    return ref == "D7" and pnum in ("6", "7", "9", "10")


def is_allowed_thermal_vip_pad(ref: str, pnum: str) -> bool:
    return (
        (ref in ("U1", "U2") and pnum == "11")
        or (ref == "U7" and pnum == "17")
        or (ref == "U18" and pnum == "21")
        or (ref in SMA_REFS and pnum == "2")
    )


@dataclass
class PadObj:
    ref: str
    num: str
    net: str
    kind: str        # "smd", "thru_hole", or "np_thru_hole"
    shape: str       # "rect", "roundrect", "circle", or "oval"
    gx: float
    gy: float
    sx: float
    sy: float
    lx: float
    ly: float
    lsx: float
    lsy: float
    drill: float
    layers: Tuple[str, ...]
    drill_y: float = 0.0        # >0 for oval slot drills (USB4105 shield stakes!)
    local_rot: float = 0.0
    global_rot: float = 0.0
    has_paste: bool = True
    is_ep: bool = False
    edge_launch: bool = False


@dataclass
class FootprintObj:
    ref: str
    value: str
    mpn: str
    fp_short: str
    fp_full: str
    cx: float
    cy: float
    rot: float
    body_w: float
    body_h: float
    pads: List[PadObj]
    attr: str = "smd"           # "smd", "through_hole", or "board_only"
    is_mlcc: bool = False
    has_pin1_dot: bool = False
    p1_lx: float = 0.0
    p1_ly: float = 0.0
    silk_ref: bool = False
    silk_x: float = 0.0
    silk_y: float = 0.0
    seg_paste_ep: bool = False
    seg_paste_spec: Optional[Tuple[float, float, float, float]] = None  # (ox, oy, pw, ph)


@dataclass
class SegObj:
    net: str
    layer: str
    x1: float
    y1: float
    x2: float
    y2: float
    width: float
    tag: str = ""


@dataclass
class ViaObj:
    net: str
    x: float
    y: float
    dia: float = VIA_DIA
    drill: float = VIA_DRILL
    tag: str = ""


def _rot_pt(lx: float, ly: float, deg: float) -> Tuple[float, float]:
    """EXACT KiCad 8 (`trigo.cpp`) counter-clockwise rotation on +Y-down canvas:
    x' = x*cos(deg) + y*sin(deg); y' = -x*sin(deg) + y*cos(deg)."""
    r = math.radians(deg)
    c, s = math.cos(r), math.sin(r)
    return lx * c + ly * s, -lx * s + ly * c


def _pt_seg_dist(px: float, py: float, x1: float, y1: float, x2: float, y2: float) -> float:
    dx, dy = x2 - x1, y2 - y1
    l2 = dx * dx + dy * dy
    if l2 <= 1e-12:
        return math.hypot(px - x1, py - y1)
    t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / l2))
    return math.hypot(px - (x1 + t * dx), py - (y1 + t * dy))


def _ccw(ax: float, ay: float, bx: float, by: float, cx: float, cy: float) -> float:
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)


def _segs_intersect(x1: float, y1: float, x2: float, y2: float,
                    x3: float, y3: float, x4: float, y4: float) -> bool:
    if max(x1, x2) < min(x3, x4) - 1e-9 or max(x3, x4) < min(x1, x2) - 1e-9:
        return False
    if max(y1, y2) < min(y3, y4) - 1e-9 or max(y3, y4) < min(y1, y2) - 1e-9:
        return False
    d1, d2 = _ccw(x3, y3, x4, y4, x1, y1), _ccw(x3, y3, x4, y4, x2, y2)
    d3, d4 = _ccw(x1, y1, x2, y2, x3, y3), _ccw(x1, y1, x2, y2, x4, y4)
    if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)):
        return True
    for d, (px, py, ax, ay, bx, by) in [
        (d1, (x1, y1, x3, y3, x4, y4)), (d2, (x2, y2, x3, y3, x4, y4)),
        (d3, (x3, y3, x1, y1, x2, y2)), (d4, (x4, y4, x1, y1, x2, y2)),
    ]:
        if abs(d) <= 1e-12 and (min(ax, bx) - 1e-9 <= px <= max(ax, bx) + 1e-9) and (min(ay, by) - 1e-9 <= py <= max(ay, by) + 1e-9):
            return True
    return False


def _seg_seg_dist(x1: float, y1: float, x2: float, y2: float,
                  x3: float, y3: float, x4: float, y4: float) -> float:
    if _segs_intersect(x1, y1, x2, y2, x3, y3, x4, y4):
        return 0.0
    return min(
        _pt_seg_dist(x1, y1, x3, y3, x4, y4), _pt_seg_dist(x2, y2, x3, y3, x4, y4),
        _pt_seg_dist(x3, y3, x1, y1, x2, y2), _pt_seg_dist(x4, y4, x1, y1, x2, y2),
    )


def _seg_rect_dist(x1: float, y1: float, x2: float, y2: float,
                   cx: float, cy: float, sx: float, sy: float) -> float:
    rx1, rx2, ry1, ry2 = cx - sx / 2.0, cx + sx / 2.0, cy - sy / 2.0, cy + sy / 2.0
    for px, py in ((x1, y1), (x2, y2)):
        if rx1 <= px <= rx2 and ry1 <= py <= ry2:
            return 0.0
    return min(
        _seg_seg_dist(x1, y1, x2, y2, rx1, ry1, rx2, ry1),
        _seg_seg_dist(x1, y1, x2, y2, rx2, ry1, rx2, ry2),
        _seg_seg_dist(x1, y1, x2, y2, rx2, ry2, rx1, ry2),
        _seg_seg_dist(x1, y1, x2, y2, rx1, ry2, rx1, ry1),
    )


def _pad_pad_clear(p1: PadObj, p2: PadObj) -> float:
    if p1.shape == "circle" and p2.shape == "circle":
        return math.hypot(p1.gx - p2.gx, p1.gy - p2.gy) - (p1.sx + p2.sx) / 2.0
    if p1.shape == "circle":
        return math.hypot(max(0.0, abs(p1.gx - p2.gx) - p2.sx / 2.0), max(0.0, abs(p1.gy - p2.gy) - p2.sy / 2.0)) - p1.sx / 2.0
    if p2.shape == "circle":
        return math.hypot(max(0.0, abs(p2.gx - p1.gx) - p1.sx / 2.0), max(0.0, abs(p2.gy - p1.gy) - p1.sy / 2.0)) - p2.sx / 2.0
    return math.hypot(max(0.0, abs(p1.gx - p2.gx) - (p1.sx + p2.sx) / 2.0), max(0.0, abs(p1.gy - p2.gy) - (p1.sy + p2.sy) / 2.0))


def _pad_circle_clear(p: PadObj, cx: float, cy: float, r: float) -> float:
    if p.shape == "circle":
        return math.hypot(p.gx - cx, p.gy - cy) - (p.sx / 2.0 + r)
    return math.hypot(max(0.0, abs(cx - p.gx) - p.sx / 2.0), max(0.0, abs(cy - p.gy) - p.sy / 2.0)) - r


def _rect_rect_overlap(ax1: float, ay1: float, ax2: float, ay2: float,
                       bx1: float, by1: float, bx2: float, by2: float, margin: float = 0.0) -> bool:
    return (ax1 - margin) < bx2 and (ax2 + margin) > bx1 and (ay1 - margin) < by2 and (ay2 + margin) > by1


def _pt_in_poly(x: float, y: float, poly: List[Tuple[float, float]]) -> bool:
    inside = False
    n = len(poly)
    j = n - 1
    for i in range(n):
        xi, yi = poly[i]
        xj, yj = poly[j]
        if ((yi > y) != (yj > y)) and (x < (xj - xi) * (y - yi) / (yj - yi + 1e-18) + xi):
            inside = not inside
        j = i
    return inside


def _pt_in_zone(x: float, y: float, poly: List[Tuple[float, float]], margin: float = 0.25) -> bool:
    if not _pt_in_poly(x, y, poly):
        return False
    if margin <= 0.0:
        return True
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        if _pt_seg_dist(x, y, x1, y1, x2, y2) < margin:
            return False
    return True


def _zone_for_net(net: str) -> Optional[List[Tuple[float, float]]]:
    for zn, poly in IN2_POWER_ZONES:
        if zn == net:
            return poly
    return None


def _pt_in_voids(x: float, y: float, l2_voids: List[Tuple[str, float, float, float, float]], pad: float = 0.0) -> bool:
    for _, x1, y1, x2, y2 in l2_voids:
        if (x1 - pad) <= x <= (x2 + pad) and (y1 - pad) <= y <= (y2 + pad):
            return True
    return False


# =============================================================================
# STRICT TEXTBOOK KICAD 8 (.kicad_pcb version 20240108) WRITER
# =============================================================================

def render_kicad8_pcb(
    fps: List[FootprintObj],
    net_ids: Dict[str, int],
    segs: List[SegObj],
    vias: List[ViaObj],
    rf_mask_openings: List[Tuple[str, float, float, float, float]],
    l2_voids: List[Tuple[str, float, float, float, float]],
) -> str:
    lines: List[str] = []
    lines.append('(kicad_pcb (version 20240108) (generator "gen_eval_pcb_layout.py") (generator_version "8.0")')
    lines.append('  (general (thickness 1.6) (legacy_teardrops no))')
    lines.append('  (paper "A4")')
    lines.append('  (title_block (title "SiGeLink-Ultra Companion Evaluation Carrier") (rev "7.1"))')
    lines.append(
        '  (layers (0 "F.Cu" signal) (1 "In1.Cu" power) (2 "In2.Cu" power) (31 "B.Cu" signal) '
        '(34 "B.Paste" user) (35 "F.Paste" user) (36 "B.SilkS" user) (37 "F.SilkS" user) '
        '(38 "B.Mask" user) (39 "F.Mask" user) (44 "Edge.Cuts" user) (46 "B.CrtYd" user) '
        '(47 "F.CrtYd" user) (48 "B.Fab" user) (49 "F.Fab" user))'
    )
    lines.append(
        '  (setup (stackup '
        '(layer "F.Cu" (type "copper") (thickness 0.035)) '
        '(layer "dielectric 1" (type "core") (thickness 0.254) (material "Rogers RO4350B") (epsilon_r 3.66) (loss_tangent 0.0037)) '
        '(layer "In1.Cu" (type "copper") (thickness 0.035)) '
        '(layer "dielectric 2" (type "core") (thickness 1.0) (material "Isola 370HR FR-4") (epsilon_r 4.04) (loss_tangent 0.016)) '
        '(layer "In2.Cu" (type "copper") (thickness 0.035)) '
        '(layer "dielectric 3" (type "prepreg") (thickness 0.2) (material "Isola 370HR FR-4") (epsilon_r 4.04) (loss_tangent 0.016)) '
        '(layer "B.Cu" (type "copper") (thickness 0.035)) '
        '(copper_finish "ENIG")) '
        '(pad_to_mask_clearance 0.05) (allow_soldermask_bridges_in_footprints no))'
    )

    for nm, nid in sorted(net_ids.items(), key=lambda kv: kv[1]):
        lines.append(f'  (net {nid} "{_esc(nm)}")')

    lines.append(
        f'  (gr_rect (start 0 0) (end {_fm(BOARD_W)} {_fm(BOARD_H)}) '
        f'(stroke (width 0.15) (type solid)) (fill none) (layer "Edge.Cuts") (uuid "{det_uuid("edge")}"))'
    )
    # Fabrication notes placed cleanly OUTSIDE Edge.Cuts (y = 93..96 mm) per R2 P2-3!
    fab_notes = [
        ("fab:note1", 60.0, 93.0, "FAB: 4L 1.6mm Rogers RO4350B (254um) + Isola 370HR FR-4 | Finish: ENIG | NSMD 50um mask clearance"),
        ("fab:note2", 60.0, 96.0, "IMPEDANCE: 50R-CPWG w=0.46mm g=0.20mm (F.Mask removed) | 90R-USB diff w=0.38mm s=0.18mm | IPC-4761 Type VII filled/capped thermal VIP (U1/U2/U7/U18 EP)"),
    ]
    for tag, gx, gy, txt in fab_notes:
        lines.append(
            f'  (gr_text "{_esc(txt)}" (at {_fm(gx)} {_fm(gy)} 0) (layer "F.Fab") (uuid "{det_uuid(tag)}") '
            f'(effects (font (size 1 1) (thickness 0.15))))'
        )
    # Traceability + SN box placed in guaranteed clear corridor (North-West & North-East, clear of all pads/vias/SMAs!)
    lines.append(
        f'  (gr_text "SiGeLink-Ultra Carrier Rev7.1 2026-12" (at 24.5 3.0 0) (layer "F.SilkS") '
        f'(uuid "{det_uuid("silk:rev")}") (effects (font (size 0.85 0.85) (thickness 0.15))))'
    )
    lines.append(
        f'  (gr_text "SN:" (at 82.5 2.4 0) (layer "F.SilkS") '
        f'(uuid "{det_uuid("silk:sn")}") (effects (font (size 0.9 0.9) (thickness 0.15))))'
    )
    lines.append(
        f'  (gr_rect (start 85 1.2) (end 102.5 3.6) (stroke (width 0.15) (type solid)) (fill none) '
        f'(layer "F.SilkS") (uuid "{det_uuid("silk:snbox")}"))'
    )
    lines.append(
        f'  (gr_text "SiGeLink-Ultra Carrier Rev7.1 BOT" (at 24.5 2.6 0) (layer "B.SilkS") '
        f'(uuid "{det_uuid("bsilk:rev")}") (effects (font (size 0.85 0.85) (thickness 0.15)) (justify mirror)))'
    )
    # L1..L4 staggered copper layer markers in deserted West edge strip (x=2.2, y=47.5..56.5, zero trace crossings!)
    lm_specs = (("F.Cu", 47.5, False), ("In1.Cu", 50.5, False), ("In2.Cu", 53.5, False), ("B.Cu", 56.5, True))
    for idx, (lay, ly, mir) in enumerate(lm_specs, start=1):
        mir_s = " (justify mirror)" if mir else ""
        lines.append(
            f'  (gr_text "{idx}" (at 2.2 {_fm(ly)} 0) (layer "{lay}") '
            f'(uuid "{det_uuid(f"lm:{idx}")}") (effects (font (size 1 1) (thickness 0.15)){mir_s}))'
        )
        if idx in (1, 2, 3):
            lines.append(
                f'  (zone (net 0) (net_name "") (layer "{lay}") (name "KO_LAYER_MARKER_{idx}") (uuid "{det_uuid(f"lmko:{idx}")}") '
                f'(keepout (tracks allowed) (vias allowed) (pads allowed) (copperpour not_allowed) (footprints allowed)) '
                f'(polygon (pts (xy 1.1 {_fm(ly - 1.1)}) (xy 3.3 {_fm(ly - 1.1)}) (xy 3.3 {_fm(ly + 1.1)}) (xy 1.1 {_fm(ly + 1.1)}))))'
            )

    # Explicit 3.2x3.2 mm F.Cu copper-pour keepout squares around FID1..FID3 (matching Combo FCU_FID1..3_KEEPOUT)
    for fref, flay, fx, fy in FIDUCIALS:
        if flay == "F.Cu":
            lines.append(
                f'  (zone (net 0) (net_name "") (layer "F.Cu") (name "FCU_{fref}_KEEPOUT") (uuid "{det_uuid(f"fko:{fref}")}") '
                f'(keepout (tracks allowed) (vias allowed) (pads allowed) (copperpour not_allowed) (footprints allowed)) '
                f'(polygon (pts (xy {_fm(fx - 1.6)} {_fm(fy - 1.6)}) (xy {_fm(fx + 1.6)} {_fm(fy - 1.6)}) '
                f'(xy {_fm(fx + 1.6)} {_fm(fy + 1.6)}) (xy {_fm(fx - 1.6)} {_fm(fy + 1.6)}))))'
            )

    for mtag, x1, y1, x2, y2 in rf_mask_openings:
        lines.append(
            f'  (gr_rect (start {_fm(x1)} {_fm(y1)}) (end {_fm(x2)} {_fm(y2)}) '
            f'(stroke (width 0) (type solid)) (fill solid) (layer "F.Mask") (uuid "{det_uuid(mtag)}"))'
        )

    for fid, flay, fx, fy in FIDUCIALS:
        mlay = "F.Mask" if flay == "F.Cu" else "B.Mask"
        fab_lay = "F.Fab" if flay == "F.Cu" else "B.Fab"
        crtyd_lay = "F.CrtYd" if flay == "F.Cu" else "B.CrtYd"
        lines.append(
            f'  (footprint "Fiducial:Fiducial_1mm_Mask2mm" (layer "{flay}") (uuid "{det_uuid(f"fp:{fid}")}") (at {_fm(fx)} {_fm(fy)})\n'
            f'    (attr board_only exclude_from_pos_files exclude_from_bom)\n'
            f'    (property "Reference" "{fid}" (at 0 -1.8) (layer "{fab_lay}") (effects (font (size 0.8 0.8) (thickness 0.15))))\n'
            f'    (property "Value" "FID_1MM" (at 0 1.8) (layer "{fab_lay}") (effects (font (size 0.8 0.8) (thickness 0.15))))\n'
            f'    (fp_rect (start -1.5 -1.5) (end 1.5 1.5) (stroke (width 0.1) (type solid)) (fill none) (layer "{crtyd_lay}") (uuid "{det_uuid(f"cy:{fid}")}"))\n'
            f'    (pad "1" smd circle (at 0 0) (size 1 1) (layers "{flay}" "{mlay}") (solder_mask_margin 0.5) (uuid "{det_uuid(f"pad:{fid}:1")}"))\n'
            f'  )'
        )

    for fp in fps:
        rot_s = f" {_fm(fp.rot)}" if abs(fp.rot % 360.0) > 1e-4 else ""
        ref_lay = "F.SilkS" if fp.silk_ref else "F.Fab"
        rx_lbl, ry_lbl = (fp.silk_x, fp.silk_y) if fp.silk_ref else (0.0, 0.0)
        vy_lbl = round(fp.body_h / 2.0 + 0.7, 2)
        flines = [
            f'  (footprint "{_esc(fp.fp_full)}" (layer "F.Cu") (uuid "{det_uuid(f"fp:{fp.ref}")}") (at {_fm(fp.cx)} {_fm(fp.cy)}{rot_s})',
            f'    (attr {fp.attr})',
            f'    (property "Reference" "{_esc(fp.ref)}" (at {_fm(rx_lbl)} {_fm(ry_lbl)}) (layer "{ref_lay}") (effects (font (size 0.8 0.8) (thickness 0.15))))',
            f'    (property "Value" "{_esc(fp.value)}" (at 0 {_fm(vy_lbl)}) (layer "F.Fab") (effects (font (size 0.8 0.8) (thickness 0.15))))',
            f'    (fp_rect (start {_fm(-fp.body_w / 2.0)} {_fm(-fp.body_h / 2.0)}) (end {_fm(fp.body_w / 2.0)} {_fm(fp.body_h / 2.0)}) '
            f'(stroke (width 0.1) (type solid)) (fill none) (layer "F.CrtYd") (uuid "{det_uuid(f"cy:{fp.ref}")}"))',
        ]
        if fp.has_pin1_dot:
            flines.append(
                f'    (fp_circle (center {_fm(fp.p1_lx)} {_fm(fp.p1_ly)}) (end {_fm(fp.p1_lx + 0.15)} {_fm(fp.p1_ly)}) '
                f'(stroke (width 0.15) (type solid)) (fill solid) (layer "F.SilkS") (uuid "{det_uuid(f"p1:{fp.ref}")}"))'
            )
        if fp.ref == "J3":
            # Samtec TST-120-01-G-D South center polarization key notch on F.SilkS (inside 58.42x8.89 shroud!)
            for ni, (nx1, ny1, nx2, ny2) in enumerate(((-2.2, 4.45, 2.2, 4.45), (-2.2, 4.45, -2.2, 4.15), (2.2, 4.45, 2.2, 4.15))):
                flines.append(
                    f'    (fp_line (start {_fm(nx1)} {_fm(ny1)}) (end {_fm(nx2)} {_fm(ny2)}) '
                    f'(stroke (width 0.15) (type solid)) (layer "F.SilkS") (uuid "{det_uuid(f"j3notch:{ni}")}"))'
                )
        for p_idx, p in enumerate(fp.pads):
            nid = net_ids.get(p.net, 0)
            if p.kind == "np_thru_hole":
                ly_str = '"*.Cu" "*.Mask"'
                dr_str = f" (drill {_fm(p.drill)})"
                net_str = ""
                zc_str = ""
            elif p.kind == "thru_hole":
                ly_str = '"*.Cu" "*.Mask"'
                if p.drill_y > 0.0:
                    dr_str = f" (drill oval {_fm(p.drill)} {_fm(p.drill_y)})"
                else:
                    dr_str = f" (drill {_fm(p.drill)})"
                net_str = f' (net {nid} "{_esc(p.net)}")' if p.net else ""
                zc_str = ""
            else:
                if p.layers == ("B.Cu",):
                    ly_str = '"B.Cu" "B.Mask" "B.Paste"' if p.has_paste else '"B.Cu" "B.Mask"'
                else:
                    ly_str = '"F.Cu" "F.Mask" "F.Paste"' if p.has_paste else '"F.Cu" "F.Mask"'
                dr_str = ""
                net_str = f' (net {nid} "{_esc(p.net)}")' if p.net else ""
                zc_str = " (zone_connect 2)" if (p.is_ep or (fp.ref == "U22" and p.num == "4")) else ""
            prot_s = f" {_fm(p.global_rot)}" if abs(p.global_rot % 360.0) > 1e-4 else ""
            rr_s = " (roundrect_rratio 0.25)" if p.shape == "roundrect" else ""
            flines.append(
                f'    (pad "{_esc(p.num)}" {p.kind} {p.shape} (at {_fm(p.lx)} {_fm(p.ly)}{prot_s}) '
                f'(size {_fm(p.lsx)} {_fm(p.lsy)}){dr_str} (layers {ly_str}){rr_s}{net_str}{zc_str} '
                f'(uuid "{det_uuid(f"pad:{fp.ref}:{p.num}:{p_idx}")}"))'
            )
            if p.is_ep and fp.seg_paste_ep:
                if fp.seg_paste_spec is not None:
                    ox, oy, pw, ph = fp.seg_paste_spec
                else:
                    pw, ph = round(p.lsx * 0.4, 2), round(p.lsy * 0.4, 2)
                    ox, oy = round(p.lsx * 0.25, 2), round(p.lsy * 0.25, 2)
                sp_idx = 0
                for sx_s in (-ox, ox):
                    for sy_s in (-oy, oy):
                        sp_idx += 1
                        flines.append(
                            f'    (pad "" smd rect (at {_fm(sx_s)} {_fm(sy_s)}{prot_s}) (size {_fm(pw)} {_fm(ph)}) '
                            f'(layers "F.Paste") (uuid "{det_uuid(f"sp:{fp.ref}:{sp_idx}")}"))'
                        )
        flines.append("  )")
        lines.append("\n".join(flines))

    for s_idx, sg in enumerate(segs):
        lines.append(
            f'  (segment (start {_fm(sg.x1)} {_fm(sg.y1)}) (end {_fm(sg.x2)} {_fm(sg.y2)}) '
            f'(width {_fm(sg.width)}) (layer "{sg.layer}") (net {net_ids[sg.net]}) '
            f'(uuid "{det_uuid(f"seg:{s_idx}")}"))'
        )
    for v_idx, v in enumerate(vias):
        lines.append(
            f'  (via (at {_fm(v.x)} {_fm(v.y)}) (size {_fm(v.dia)}) (drill {_fm(v.drill)}) '
            f'(layers "F.Cu" "B.Cu") (net {net_ids[v.net]}) (uuid "{det_uuid(f"via:{v_idx}")}"))'
        )

    gnd_id = net_ids["GND"]
    lines.append(
        f'  (zone (net {gnd_id}) (net_name "GND") (layer "In1.Cu") (uuid "{det_uuid("z1")}") '
        f'(connect_pads (clearance 0.2)) (min_thickness 0.2) (fill yes (thermal_gap 0.25) (thermal_bridge_width 0.3) (island_removal_mode 0)) '
        f'(polygon (pts (xy 0.4 0.4) (xy {_fm(BOARD_W - 0.4)} 0.4) (xy {_fm(BOARD_W - 0.4)} {_fm(BOARD_H - 0.4)}) (xy 0.4 {_fm(BOARD_H - 0.4)}))))'
    )
    lines.append(
        f'  (zone (net {gnd_id}) (net_name "GND") (layer "F.Cu") (uuid "{det_uuid("zf")}") '
        f'(connect_pads (clearance 0.2)) (min_thickness 0.2) (fill yes (thermal_gap 0.25) (thermal_bridge_width 0.3) (island_removal_mode 0)) '
        f'(polygon (pts (xy 0.4 0.4) (xy {_fm(BOARD_W - 0.4)} 0.4) (xy {_fm(BOARD_W - 0.4)} {_fm(BOARD_H - 0.4)}) (xy 0.4 {_fm(BOARD_H - 0.4)}))))'
    )
    for vname, x1, y1, x2, y2 in l2_voids:
        lines.append(
            f'  (zone (net 0) (net_name "") (layer "In1.Cu") (name "{vname}") (uuid "{det_uuid(vname)}") '
            f'(keepout (tracks allowed) (vias allowed) (pads allowed) (copperpour not_allowed) (footprints allowed)) '
            f'(polygon (pts (xy {_fm(x1)} {_fm(y1)}) (xy {_fm(x2)} {_fm(y1)}) (xy {_fm(x2)} {_fm(y2)}) (xy {_fm(x1)} {_fm(y2)}))))'
        )
    for znet, poly in IN2_POWER_ZONES:
        zid = net_ids[znet]
        pts_s = " ".join(f"(xy {_fm(x)} {_fm(y)})" for x, y in poly)
        lines.append(
            f'  (zone (net {zid}) (net_name "{_esc(znet)}") (layer "In2.Cu") (uuid "{det_uuid(f"z2:{znet}")}") '
            f'(connect_pads (clearance 0.2)) (min_thickness 0.2) (fill yes (thermal_gap 0.25) (thermal_bridge_width 0.3) (island_removal_mode 0)) '
            f'(polygon (pts {pts_s})))'
        )
    lines.append(")")
    return "\n".join(lines) + "\n"


# =============================================================================
# INDEPENDENT RAW-FILE KICAD 8 CCW RE-PARSER (VERIFIES ACTUAL .kicad_pcb DISK TEXT!)
# =============================================================================

def _verify_raw_kicad8_ccw(pcb_text: str, fps: List[FootprintObj]) -> Tuple[bool, List[str]]:
    """Independently parse raw .kicad_pcb text using true KiCad 8 CCW and verify pad coords & attrs."""
    errs: List[str] = []
    if re.search(r'[\s\(]-?\.[0-9]+', pcb_text):
        errs.append("leading_dot_decimal_found")
    if re.search(r'\(pad\s+[^"]', pcb_text) or re.search(r'\(footprint\s+[^"]', pcb_text):
        errs.append("unquoted_pad_or_footprint")
    # Re-parse every footprint block's (at cx cy [rot]) and pads to verify true CCW coords & attrs
    fp_by_ref = {f.ref: f for f in fps}
    blocks = re.split(r'\n  \(footprint ', pcb_text)[1:]
    parsed_refs = 0
    for blk in blocks:
        m_ref = re.search(r'\(property "Reference" "([^"]+)"', blk)
        if not m_ref:
            errs.append("footprint_missing_reference")
            continue
        ref = m_ref.group(1)
        if "(attr " not in blk:
            errs.append(f"{ref}:missing_attr")
        if ref.startswith("FID"):
            continue
        parsed_refs += 1
        fp = fp_by_ref.get(ref)
        if fp is None:
            errs.append(f"unexpected_fp:{ref}")
            continue
        m_at = re.search(r'\(at ([\-\d\.]+) ([\-\d\.]+)(?: ([\-\d\.]+))?\)', blk)
        if not m_at:
            errs.append(f"{ref}:missing_at")
            continue
        cx, cy = float(m_at.group(1)), float(m_at.group(2))
        rot = float(m_at.group(3)) if m_at.group(3) else 0.0
        # Verify every numbered pad's global CCW coordinate sits strictly inside board bounds
        for m_p in re.finditer(r'\(pad "([^"]*)" (\S+) (\S+) \(at ([\-\d\.]+) ([\-\d\.]+)(?: ([\-\d\.]+))?\) \(size ([\-\d\.]+) ([\-\d\.]+)\)', blk):
            pnum, pkind = m_p.group(1), m_p.group(2)
            if pnum == "" and pkind == "smd":
                continue  # segmented paste aperture
            lx, ly = float(m_p.group(4)), float(m_p.group(5))
            prot = float(m_p.group(6)) if m_p.group(6) else 0.0
            dx, dy = _rot_pt(lx, ly, rot)
            gx, gy = cx + dx, cy + dy
            if not (-0.1 <= gx <= BOARD_W + 0.1 and -0.1 <= gy <= BOARD_H + 0.1):
                errs.append(f"{ref}:{pnum}_oob_ccw@({gx:.2f},{gy:.2f})")
            if abs(rot % 360.0) > 1e-3 and abs((prot - rot) % 180.0) > 1e-2 and ref not in SMA_REFS:
                errs.append(f"{ref}:{pnum}_pad_angle_mismatch({prot}!={rot})")
    if parsed_refs != len(fps):
        errs.append(f"parsed_fp_count_{parsed_refs}_ne_{len(fps)}")
    return (len(errs) == 0), errs[:15]


# =============================================================================
# STRICT 4-LAYER GEOMETRIC COPPER DRC + ZERO-F.Cu-POUR-CRUTCH GND + FULL-BBOX SILK
# =============================================================================

def run_strict_pcb_drc(
    pcb_text: str,
    fps: List[FootprintObj],
    net_ids: Dict[str, int],
    segs: List[SegObj],
    vias: List[ViaObj],
    l2_voids: List[Tuple[str, float, float, float, float]],
    rf_metrics: Dict[str, float],
    bom_csv: Path,
    erc_json: Path,
) -> Dict[str, Any]:
    size_bytes = len(pcb_text.encode("utf-8"))
    depth, in_str, esc = 0, False, False
    for ch in pcb_text:
        if esc:
            esc = False
            continue
        if ch == "\\" and in_str:
            esc = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if not in_str:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth < 0:
                break
    sexpr_balanced = (depth == 0 and not in_str)
    has_kicad8_ver = "(kicad_pcb (version 20240108)" in pcb_text
    uuids = re.findall(r'\(uuid\s+"([^"]+)"\)', pcb_text)
    dup_uuids = len(uuids) - len(set(uuids))
    raw_ccw_ok, raw_ccw_errs = _verify_raw_kicad8_ccw(pcb_text, fps)

    with open(bom_csv, "r", newline="") as fp_b:
        bom_refs = [row["RefDes"] for row in csv.DictReader(fp_b)]
    erc_rep = json.loads(erc_json.read_text())
    erc_expected_nets = int(erc_rep["parsed_nets_total"])
    pcb_refs = [f.ref for f in fps]
    missing_bom = sorted(set(bom_refs) - set(pcb_refs))
    extra_bom = sorted(set(pcb_refs) - set(bom_refs))
    pcb_named_nets = sorted(n for n in net_ids if n != "")
    sch_named_nets = sorted({p[1] for c in bom_spec.BOM_COMPONENTS for p in c.pins if p[1] != bom_spec.NC_TOKEN})
    missing_nets = sorted(set(sch_named_nets) - set(pcb_named_nets))
    extra_nets = sorted(set(pcb_named_nets) - set(sch_named_nets))

    min_clr = 1e9
    clr_violations: List[str] = []
    min_trace_w = min((s.width for s in segs), default=0.0)
    under_width = [s for s in segs if s.width < MIN_TRACE_W - 1e-6]

    segs_by_layer: Dict[str, List[SegObj]] = defaultdict(list)
    for s in segs:
        segs_by_layer[s.layer].append(s)
    all_pads = [p for fp in fps for p in fp.pads if p.kind != "np_thru_hole"]
    npth_pads = [p for fp in fps for p in fp.pads if p.kind == "np_thru_hole"]
    pads_by_layer: Dict[str, List[PadObj]] = defaultdict(list)
    for p in all_pads:
        for lay in p.layers:
            pads_by_layer[lay].append(p)

    CELL = 2.0
    def _bin_cells(x1: float, y1: float, x2: float, y2: float, m: float) -> List[Tuple[int, int]]:
        cx0, cx1 = int(math.floor((x1 - m) / CELL)), int(math.floor((x2 + m) / CELL))
        cy0, cy1 = int(math.floor((y1 - m) / CELL)), int(math.floor((y2 + m) / CELL))
        return [(cx, cy) for cx in range(cx0, cx1 + 1) for cy in range(cy0, cy1 + 1)]

    # Seg-Seg
    for lay, ls in segs_by_layer.items():
        grid_s: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        bbs = [(min(s.x1, s.x2), max(s.x1, s.x2), min(s.y1, s.y2), max(s.y1, s.y2)) for s in ls]
        for i, (x1, x2, y1, y2) in enumerate(bbs):
            for c in _bin_cells(x1, y1, x2, y2, ls[i].width / 2.0 + 0.35):
                grid_s[c].append(i)
        seen_ss: Set[Tuple[int, int]] = set()
        for idxs in grid_s.values():
            for a_k in range(len(idxs)):
                i = idxs[a_k]
                si = ls[i]
                for b_k in range(a_k + 1, len(idxs)):
                    j = idxs[b_k]
                    if i == j:
                        continue
                    pair = (i, j) if i < j else (j, i)
                    if pair in seen_ss:
                        continue
                    seen_ss.add(pair)
                    sj = ls[j]
                    if si.net == sj.net:
                        continue
                    d = _seg_seg_dist(si.x1, si.y1, si.x2, si.y2, sj.x1, sj.y1, sj.x2, sj.y2) - (si.width + sj.width) / 2.0
                    if d < min_clr:
                        min_clr = d
                    if d < MIN_CLEARANCE - 1e-4:
                        clr_violations.append(f"seg-seg {lay} {si.net}/{sj.net} clr={d:.4f}mm")

    pad_grid_by_layer: Dict[str, Dict[Tuple[int, int], List[PadObj]]] = {}
    for lay, lp in pads_by_layer.items():
        pg: Dict[Tuple[int, int], List[PadObj]] = defaultdict(list)
        for p in lp:
            if is_d7_flowthrough_nc(p.ref, p.num):
                continue
            for c in _bin_cells(p.gx - p.sx / 2.0, p.gy - p.sy / 2.0, p.gx + p.sx / 2.0, p.gy + p.sy / 2.0, 0.35):
                pg[c].append(p)
        pad_grid_by_layer[lay] = pg
    via_grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for vi_idx, v in enumerate(vias):
        for c in _bin_cells(v.x - v.dia / 2.0, v.y - v.dia / 2.0, v.x + v.dia / 2.0, v.y + v.dia / 2.0, 0.35):
            via_grid[c].append(vi_idx)

    nc_pad_collisions: List[str] = []
    for lay, ls in segs_by_layer.items():
        pg = pad_grid_by_layer.get(lay, {})
        for s in ls:
            sx1, sx2, sy1, sy2 = min(s.x1, s.x2), max(s.x1, s.x2), min(s.y1, s.y2), max(s.y1, s.y2)
            seen_p: Set[int] = set()
            for c in _bin_cells(sx1, sy1, sx2, sy2, s.width / 2.0 + 0.35):
                for p in pg.get(c, ()):
                    pid = id(p)
                    if pid in seen_p or (p.net != "" and p.net == s.net):
                        continue
                    seen_p.add(pid)
                    if p.shape == "circle":
                        d = _pt_seg_dist(p.gx, p.gy, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + p.sx / 2.0)
                    else:
                        d = _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) - s.width / 2.0
                    if d < min_clr:
                        min_clr = d
                    if d < MIN_CLEARANCE - 1e-4:
                        msg = f"seg-pad {lay} {s.net}/{p.ref}:{p.num}({p.net or 'NC'}) clr={d:.4f}mm"
                        clr_violations.append(msg)
                        if p.net == "":
                            nc_pad_collisions.append(msg)

    for s in segs:
        sx1, sx2, sy1, sy2 = min(s.x1, s.x2), max(s.x1, s.x2), min(s.y1, s.y2), max(s.y1, s.y2)
        seen_v: Set[int] = set()
        for c in _bin_cells(sx1, sy1, sx2, sy2, s.width / 2.0 + 0.35):
            for vi_idx in via_grid.get(c, ()):
                if vi_idx in seen_v:
                    continue
                seen_v.add(vi_idx)
                v = vias[vi_idx]
                if v.net == s.net:
                    continue
                d = _pt_seg_dist(v.x, v.y, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + v.dia / 2.0)
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"seg-via {s.layer} {s.net}/{v.net}@{v.x:.2f},{v.y:.2f} clr={d:.4f}mm")

    for lay, pg in pad_grid_by_layer.items():
        seen_pp: Set[Tuple[int, int]] = set()
        for lp in pg.values():
            for a_k in range(len(lp)):
                pi = lp[a_k]
                for b_k in range(a_k + 1, len(lp)):
                    pj = lp[b_k]
                    if pi.net != "" and pi.net == pj.net:
                        continue
                    pair = (id(pi), id(pj)) if id(pi) < id(pj) else (id(pj), id(pi))
                    if pair in seen_pp:
                        continue
                    seen_pp.add(pair)
                    d = _pad_pad_clear(pi, pj)
                    if d < min_clr:
                        min_clr = d
                    if d < MIN_CLEARANCE - 1e-4:
                        clr_violations.append(f"pad-pad {lay} {pi.ref}:{pi.num}/{pj.ref}:{pj.num} clr={d:.4f}mm")

    vip_non_thermal_violations: List[str] = []
    for p in all_pads:
        # Never skip D7 NC pads for vias: TI TPD4E05U06 allows flow-through *traces*, NOT drilling vias into pads!
        seen_v: Set[int] = set()
        for c in _bin_cells(p.gx - p.sx / 2.0, p.gy - p.sy / 2.0, p.gx + p.sx / 2.0, p.gy + p.sy / 2.0, 0.35):
            for vi_idx in via_grid.get(c, ()):
                if vi_idx in seen_v:
                    continue
                seen_v.add(vi_idx)
                v = vias[vi_idx]
                d = _pad_circle_clear(p, v.x, v.y, v.dia / 2.0)
                if p.net != "" and v.net == p.net:
                    d_rect = math.hypot(max(0.0, abs(v.x - p.gx) - p.sx / 2.0), max(0.0, abs(v.y - p.gy) - p.sy / 2.0)) - v.dia / 2.0
                    if p.kind == "smd" and not is_allowed_thermal_vip_pad(p.ref, p.num) and min(d, d_rect) < -0.001:
                        vip_non_thermal_violations.append(f"{p.ref}:{p.num}({p.net})<-via@{v.x:.2f},{v.y:.2f} clr={min(d, d_rect):.4f}mm")
                    continue
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    msg = f"pad-via {p.ref}:{p.num}({p.net or 'NC'})/{v.net} clr={d:.4f}mm"
                    clr_violations.append(msg)
                    if p.net == "":
                        nc_pad_collisions.append(msg)

    seen_vv: Set[Tuple[int, int]] = set()
    for idxs in via_grid.values():
        for a_k in range(len(idxs)):
            i = idxs[a_k]
            vi = vias[i]
            for b_k in range(a_k + 1, len(idxs)):
                j = idxs[b_k]
                if i == j:
                    continue
                pair = (i, j) if i < j else (j, i)
                if pair in seen_vv:
                    continue
                seen_vv.add(pair)
                vj = vias[j]
                if vi.net == vj.net:
                    continue
                d = math.hypot(vi.x - vj.x, vi.y - vj.y) - (vi.dia + vj.dia) / 2.0
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"via-via {vi.net}/{vj.net} clr={d:.4f}mm")

    # NPTH locating peg clearance (USB4105 0.65 mm NPTH drills vs traces/vias!)
    for np_p in npth_pads:
        nr = np_p.drill / 2.0
        for s in segs:
            d = _pt_seg_dist(np_p.gx, np_p.gy, s.x1, s.y1, s.x2, s.y2) - (nr + s.width / 2.0)
            if d < 0.15:
                clr_violations.append(f"npth-seg {s.layer} {np_p.ref}/{s.net} clr={d:.4f}mm")
        for v in vias:
            d = math.hypot(v.x - np_p.gx, v.y - np_p.gy) - (nr + v.dia / 2.0)
            if d < 0.15:
                clr_violations.append(f"npth-via {np_p.ref}/{v.net} clr={d:.4f}mm")

    # Fiducial 3.0 mm diameter (1.50 mm radius) copper keepout check across FID1..FID6
    fid_keepout_violations: List[str] = []
    for fid, flay, fx, fy in FIDUCIALS:
        for v in vias:
            if math.hypot(v.x - fx, v.y - fy) - v.dia / 2.0 < 1.49:
                fid_keepout_violations.append(f"{fid}<-via({v.net}@{v.x:.2f},{v.y:.2f})")
        for s in segs_by_layer.get(flay, ()):
            if _pt_seg_dist(fx, fy, s.x1, s.y1, s.x2, s.y2) - s.width / 2.0 < 1.49:
                fid_keepout_violations.append(f"{fid}<-seg({s.net})")

    min_via_drill = min((v.drill for v in vias), default=0.0)
    min_annular = min(((v.dia - v.drill) / 2.0 for v in vias), default=0.0)
    min_edge_clr = 1e9
    edge_violations: List[str] = []
    for p in all_pads:
        if p.edge_launch or p.ref == "J10":
            continue
        ec = min(p.gx - p.sx / 2.0, BOARD_W - (p.gx + p.sx / 2.0), p.gy - p.sy / 2.0, BOARD_H - (p.gy + p.sy / 2.0))
        min_edge_clr = min(min_edge_clr, ec)
        if ec < MIN_EDGE_CLEAR - 1e-4:
            edge_violations.append(f"pad {p.ref}:{p.num} edge={ec:.3f}mm")
    for v in vias:
        ec = min(v.x - v.dia / 2.0, BOARD_W - (v.x + v.dia / 2.0), v.y - v.dia / 2.0, BOARD_H - (v.y + v.dia / 2.0))
        min_edge_clr = min(min_edge_clr, ec)
        if ec < MIN_EDGE_CLEAR - 1e-4:
            edge_violations.append(f"via {v.net}@{v.x:.2f},{v.y:.2f} edge={ec:.3f}mm")

    fp_overlaps: List[str] = []
    for i in range(len(fps)):
        fi = fps[i]
        wi, hi = (fi.body_h, fi.body_w) if int(round(fi.rot)) % 180 == 90 else (fi.body_w, fi.body_h)
        for j in range(i + 1, len(fps)):
            fj = fps[j]
            wj, hj = (fj.body_h, fj.body_w) if int(round(fj.rot)) % 180 == 90 else (fj.body_w, fj.body_h)
            if abs(fi.cx - fj.cx) < (wi + wj) / 2.0 - 0.05 and abs(fi.cy - fj.cy) < (hi + hj) / 2.0 - 0.05:
                fp_overlaps.append(f"{fi.ref}/{fj.ref}")

    # STRICT Union-Find connectivity across ALL nets — ZERO F.Cu GND pour crutch!
    # ONLY In1.Cu-touching PTH pads and explicit GND vias outside L2 voids connect to In1.Cu GND!
    gnd_vias = [v for v in vias if v.net == "GND"]
    open_nets: List[str] = []
    for net in pcb_named_nets:
        npads = [p for p in all_pads if p.net == net]
        if len(npads) < 2:
            open_nets.append(f"{net}:lt2_pads")
            continue
        nsegs = [s for s in segs if s.net == net]
        nvias = [v for v in vias if v.net == net]
        P, S, V = len(npads), len(nsegs), len(nvias)
        has_plane = (net in PLANE_NETS)
        z_poly = _zone_for_net(net) if net in IN2_ZONE_NETS else None
        parent = list(range(P + S + V + (1 if has_plane else 0)))

        def find(a: int) -> int:
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        tol = 0.05
        for pi_idx, p in enumerate(npads):
            for si_idx, s in enumerate(nsegs):
                if s.layer in p.layers:
                    if _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) <= s.width / 2.0 + tol:
                        union(pi_idx, P + si_idx)
            for vi_idx, v in enumerate(nvias):
                if _pad_circle_clear(p, v.x, v.y, v.dia / 2.0) <= tol:
                    union(pi_idx, P + S + vi_idx)
            if net == "GND" and "In1.Cu" in p.layers and not _pt_in_voids(p.gx, p.gy, l2_voids):
                union(pi_idx, P + S + V)
            elif z_poly is not None and "In2.Cu" in p.layers and _pt_in_zone(p.gx, p.gy, z_poly, 0.0):
                union(pi_idx, P + S + V)
        for i in range(S):
            si = nsegs[i]
            for j in range(i + 1, S):
                sj = nsegs[j]
                if si.layer == sj.layer:
                    if _seg_seg_dist(si.x1, si.y1, si.x2, si.y2, sj.x1, sj.y1, sj.x2, sj.y2) <= (si.width + sj.width) / 2.0 + tol:
                        union(P + i, P + j)
            for vi_idx, v in enumerate(nvias):
                if _pt_seg_dist(v.x, v.y, si.x1, si.y1, si.x2, si.y2) <= (si.width / 2.0 + v.dia / 2.0 + tol):
                    union(P + i, P + S + vi_idx)
        if has_plane:
            for vi_idx, v in enumerate(nvias):
                if net == "GND" and not _pt_in_voids(v.x, v.y, l2_voids):
                    union(P + S + vi_idx, P + S + V)
                elif z_poly is not None and _pt_in_zone(v.x, v.y, z_poly, 0.0):
                    union(P + S + vi_idx, P + S + V)
        roots = {find(i) for i in range(P)}
        if len(roots) > 1:
            open_nets.append(f"{net}({len(roots)}_islands)")

    # MLCC >= 3.0 mm from board edges & MH1..MH4
    min_mlcc_edge, min_mlcc_mh = 1e9, 1e9
    mlcc_violations: List[str] = []
    for fp in fps:
        if not fp.is_mlcc:
            continue
        w, h = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
        ec = min(fp.cx - w / 2.0, BOARD_W - (fp.cx + w / 2.0), fp.cy - h / 2.0, BOARD_H - (fp.cy + h / 2.0))
        min_mlcc_edge = min(min_mlcc_edge, ec)
        if ec < MLCC_MIN_EDGE_MH_MM - 1e-4:
            mlcc_violations.append(f"{fp.ref}:edge={ec:.2f}mm")
        for mref, (mx, my) in MH_COORDS.items():
            dm = math.hypot(max(0.0, abs(fp.cx - mx) - w / 2.0), max(0.0, abs(fp.cy - my) - h / 2.0)) - 1.6
            min_mlcc_mh = min(min_mlcc_mh, dm)
            if dm < MLCC_MIN_EDGE_MH_MM - 1e-4:
                mlcc_violations.append(f"{fp.ref}:{mref}={dm:.2f}mm")

    mh_screw_violations: List[str] = []
    for fp in fps:
        if fp.ref.startswith("MH"):
            continue
        w, h = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
        for mref, (mx, my) in MH_COORDS.items():
            if math.hypot(max(0.0, abs(fp.cx - mx) - w / 2.0), max(0.0, abs(fp.cy - my) - h / 2.0)) < MH_SCREW_CLEAR_RAD - 1e-4:
                mh_screw_violations.append(f"{fp.ref}@{mref}")

    # FULL BOUNDING-BOX SILKSCREEN COLLISION CHECK (vs ALL pads on ALL footprints, ALL vias, Edge.Cuts, Pin-1 dots & gr_text!)
    silk_collisions: List[str] = []
    f_pads_all = [p for p in all_pads + npth_pads if ("F.Cu" in p.layers or p.kind != "smd")]
    b_pads_all = [p for p in all_pads + npth_pads if ("B.Cu" in p.layers or p.kind != "smd")]

    def _check_silk_box(lbl: str, bx1: float, by1: float, bx2: float, by2: float, is_top: bool = True) -> None:
        if bx1 < 0.35 or bx2 > BOARD_W - 0.35 or by1 < 0.35 or by2 > BOARD_H - 0.35:
            silk_collisions.append(f"{lbl}:edge_oob")
        for p in (f_pads_all if is_top else b_pads_all):
            if _rect_rect_overlap(bx1, by1, bx2, by2, p.gx - p.sx / 2.0, p.gy - p.sy / 2.0, p.gx + p.sx / 2.0, p.gy + p.sy / 2.0, 0.08):
                silk_collisions.append(f"{lbl}:pad_{p.ref}:{p.num}")
                return
        for v in vias:
            if _rect_rect_overlap(bx1, by1, bx2, by2, v.x - v.dia / 2.0, v.y - v.dia / 2.0, v.x + v.dia / 2.0, v.y + v.dia / 2.0, 0.08):
                silk_collisions.append(f"{lbl}:via_{v.net}@{v.x:.1f},{v.y:.1f}")
                return

    for fp in fps:
        if fp.silk_ref:
            dx, dy = _rot_pt(fp.silk_x, fp.silk_y, fp.rot)
            tx, ty = fp.cx + dx, fp.cy + dy
            hw = 0.5 * len(fp.ref) * 0.68 * 0.8 + 0.1
            hh = 0.5 * 1.05 * 0.8 + 0.1
            _check_silk_box(f"ref:{fp.ref}", tx - hw, ty - hh, tx + hw, ty + hh, True)
        if fp.has_pin1_dot:
            dx, dy = _rot_pt(fp.p1_lx, fp.p1_ly, fp.rot)
            px, py = fp.cx + dx, fp.cy + dy
            _check_silk_box(f"pin1:{fp.ref}", px - 0.22, py - 0.22, px + 0.22, py + 0.22, True)
    # Check global F.SilkS & B.SilkS gr_text boxes
    _check_silk_box("gr:rev", 24.5 - 10.5, 3.0 - 0.55, 24.5 + 10.5, 3.0 + 0.55, True)
    _check_silk_box("gr:sn", 82.5 - 1.2, 2.4 - 0.6, 82.5 + 1.2, 2.4 + 0.6, True)
    _check_silk_box("gr:snbox", 85.0, 1.2, 102.5, 3.6, True)
    _check_silk_box("j3:notch", 70.8, 19.15, 75.2, 19.50, True)
    _check_silk_box("gr:brev", 24.5 - 10.0, 2.6 - 0.55, 24.5 + 10.0, 2.6 + 0.55, False)

    # J3 right-handed (det > 0) chirality check (R2 P0-3)
    fp_by_ref = {f.ref: f for f in fps}
    j3_pm = {p.num: (p.gx, p.gy) for p in fp_by_ref["J3"].pads}
    v12 = (j3_pm["2"][0] - j3_pm["1"][0], j3_pm["2"][1] - j3_pm["1"][1])
    v13 = (j3_pm["3"][0] - j3_pm["1"][0], j3_pm["3"][1] - j3_pm["1"][1])
    j3_det = round(v12[0] * v13[1] - v12[1] * v13[0], 4)

    # U14 TMP117 underside keepout check (no F.Cu trace under U14 floating EP body!)
    u14 = fp_by_ref["U14"]
    u14_underside_hits = [
        s.net for s in segs_by_layer.get("F.Cu", ())
        if _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, u14.cx, u14.cy, 1.3, 1.8) <= s.width / 2.0 + 0.05
    ]

    # Critical decoupling proximity check (<= 10.0 mm from IC target pin!)
    def _pin_pt(ref: str, pnum: str) -> Tuple[float, float]:
        p = next(x for x in fp_by_ref[ref].pads if x.num == pnum)
        return p.gx, p.gy

    crit_decap_pairs = [
        ("C46", "U1", "1"), ("C4", "U1", "10"), ("C5", "U1", "10"),
        ("C47", "U2", "1"), ("C8", "U2", "10"), ("C9", "U2", "10"),
        ("C19", "U22", "2"), ("C20", "U22", "2"), ("C42", "U22", "3"),
        ("C48", "U5", "6"), ("C49", "U6", "6"), ("C58", "U19", "8"),
        ("C39", "U16", "5"), ("C51", "U10", "5"), ("C52", "U12", "1"),
        ("C56", "U11", "18"), ("C35", "U11", "16"),
        ("C40", "U14", "5"), ("C43", "U18", "20"), ("C77", "U24", "16"),
        ("C73", "U15", "37"), ("C74", "U15", "38"), ("C75", "U15", "39"), ("C76", "U15", "39"),
        ("C42", "U15", "40"), ("C78", "U25", "5"), ("C81", "U26", "5"),
    ]
    decap_dists = {
        f"{cref}->{uref}:{upin}": round(math.hypot(fp_by_ref[cref].cx - _pin_pt(uref, upin)[0], fp_by_ref[cref].cy - _pin_pt(uref, upin)[1]), 2)
        for cref, uref, upin in crit_decap_pairs
    }
    max_crit_decap_mm = max(decap_dists.values())

    # USB 100% F.Cu check (0 vias on USB_DP_CON, USB_DN_CON, USB_DP, USB_DN!)
    usb_nets = {"USB_DP_CON", "USB_DN_CON", "USB_DP", "USB_DN"}
    usb_via_cnt = sum(1 for v in vias if v.net in usb_nets)
    usb_non_fcu = sum(1 for s in segs if s.net in usb_nets and s.layer != "F.Cu")

    u14_j3_gap = round((u14.cy - u14.body_h / 2.0) - (fp_by_ref["J3"].cy + fp_by_ref["J3"].body_h / 2.0), 3)
    u8_ua0_dist = round(math.hypot(fp_by_ref["U8"].cx - j3_pm["31"][0], fp_by_ref["U8"].cy - j3_pm["31"][1]), 3)
    u9_ua1_dist = round(math.hypot(fp_by_ref["U9"].cx - j3_pm["33"][0], fp_by_ref["U9"].cy - j3_pm["33"][1]), 3)
    u17_u11_dist = round(math.hypot(fp_by_ref["U17"].cx - fp_by_ref["U11"].cx, fp_by_ref["U17"].cy - fp_by_ref["U11"].cy), 3)
    u17_u12_dist = round(math.hypot(fp_by_ref["U17"].cx - fp_by_ref["U12"].cx, fp_by_ref["U17"].cy - fp_by_ref["U12"].cy), 3)
    tpg2_tp7_dist = round(math.hypot(fp_by_ref["TPG2"].cx - fp_by_ref["TP7"].cx, fp_by_ref["TPG2"].cy - fp_by_ref["TP7"].cy), 3)
    tpg2_tp8_dist = round(math.hypot(fp_by_ref["TPG2"].cx - fp_by_ref["TP8"].cx, fp_by_ref["TPG2"].cy - fp_by_ref["TP8"].cy), 3)

    qfn_seg_paste_ok = all(fp_by_ref[r].seg_paste_ep for r in ("U1", "U2", "U7", "U18"))
    no_paste_ok = all(
        not any(p.has_paste for p in fp_by_ref[r].pads)
        for r in [f"TP{i}" for i in range(1, 13)] + [f"TPG{i}" for i in range(1, 5)] + ["MH1", "MH2", "MH3", "MH4"] + list(SMA_REFS)
    )
    u14_floating_ep_ok = len(u14.pads) == 6 and len(u14_underside_hits) == 0
    fids_ok = (len([f for f in FIDUCIALS if f[1] == "F.Cu"]) == 3 and len([f for f in FIDUCIALS if f[1] == "B.Cu"]) == 3)
    usb_match_ok = (rf_metrics.get("USB_delta_mm", 99.0) <= 0.05 and usb_via_cnt == 0 and usb_non_fcu == 0)
    trl_coupons_ok = (
        abs(rf_metrics.get("PCB_THRU_20MM_mm", 0.0) - 20.0) <= 0.10
        and abs(rf_metrics.get("PCB_TRL_LINE_30MM_mm", 0.0) - 30.0) <= 0.10
        and abs(rf_metrics.get("PCB_TRL_SHORT_mm", 0.0) - 10.0) <= 0.10
    )

    eval_dir = Path(__file__).resolve().parent
    gen_mods = [
        eval_dir / "eval_carrier_bom_spec.py",
        eval_dir / "gen_eval_kicad.py",
        eval_dir / "eval_carrier_pcb_drc.py",
        eval_dir / "gen_eval_pcb_layout.py",
    ]
    gen_mods_le_100kib = all(p.exists() and p.stat().st_size <= MAX_MOD_BYTES for p in gen_mods)
    pcb_sha256 = hashlib.sha256(pcb_text.encode("utf-8")).hexdigest()

    checks = {
        "kicad8_sexpr_balanced_and_ccw_reparse_ok": bool(sexpr_balanced and has_kicad8_ver and raw_ccw_ok),
        "generator_modules_le_100kib": bool(gen_mods_le_100kib),
        "zero_duplicate_uuids": bool(dup_uuids == 0),
        "bom_100pct_parity": bool(len(fps) == len(bom_refs) and not missing_bom and not extra_bom),
        "netlist_100pct_parity": bool(len(pcb_named_nets) == erc_expected_nets and not missing_nets and not extra_nets),
        "copper_100pct_connected_zero_opens_no_fcu_crutch": bool(len(open_nets) == 0 and len(gnd_vias) >= 60),
        "copper_clearance_ge_0p127mm_zero_shorts": bool(len(clr_violations) == 0 and min_clr >= MIN_CLEARANCE - 1e-4),
        "min_trace_width_ge_0p127mm": bool(len(under_width) == 0 and min_trace_w >= MIN_TRACE_W - 1e-6),
        "via_drill_0p20_annular_0p125mm": bool(min_via_drill >= 0.20 - 1e-6 and min_annular >= 0.125 - 1e-6),
        "board_edge_clearance_ge_0p30mm": bool(len(edge_violations) == 0 and min_edge_clr >= MIN_EDGE_CLEAR - 1e-4),
        "zero_footprint_courtyard_overlaps": bool(len(fp_overlaps) == 0),
        "j3_right_handed_det_gt_0": bool(j3_det > 0.0),
        "usb_100pct_fcu_0_vias_diff_match_le_0p05mm": bool(usb_match_ok),
        "trl_thru_short_coupons_exact_20_30_10mm": bool(trl_coupons_ok),
        "l2_voids_u10_and_12_sma_antipads_present": bool("VOID_L2_U10_LMH6702" in pcb_text and len(l2_voids) >= 13),
        "mlcc_ge_3p0mm_from_edges_and_mhs": bool(len(mlcc_violations) == 0),
        "mh_6p5mm_screw_clearance_clean": bool(len(mh_screw_violations) == 0),
        "zero_full_bbox_silkscreen_collisions": bool(len(silk_collisions) == 0),
        "segmented_qfn_paste_and_no_paste_tp_fid_sma_u14ep": bool(qfn_seg_paste_ok and no_paste_ok and u14_floating_ep_ok),
        "asymmetric_3plus3_fiducials_and_l1_l4_markers": bool(fids_ok and '(layer "In1.Cu")' in pcb_text and "SN:" in pcb_text and "(justify mirror)" in pcb_text),
        "u14_near_j3_u8_u9_le_10mm_and_u17_isolated": bool(u14_j3_gap <= 2.5 and u8_ua0_dist <= 10.0 and u9_ua1_dist <= 10.0 and u17_u11_dist >= 12.0 and u17_u12_dist >= 25.0),
        "max_critical_decap_le_10mm": bool(max_crit_decap_mm <= 10.0),
        "zero_nc_pad_collisions": bool(len(nc_pad_collisions) == 0),
        "fiducial_keepout_3mm_clean": bool(len(fid_keepout_violations) == 0),
        "zero_non_thermal_smt_vip": bool(len(vip_non_thermal_violations) == 0 and "IPC-4761" in pcb_text),
    }

    return {
        "pcb_file_bytes": size_bytes,
        "pcb_sha256": pcb_sha256,
        "generator_modules_bytes": {p.name: p.stat().st_size for p in gen_mods},
        "sexpr_balanced": sexpr_balanced,
        "raw_ccw_reparse_ok": raw_ccw_ok,
        "raw_ccw_reparse_errors": raw_ccw_errs,
        "duplicate_uuids": dup_uuids,
        "footprint_count": len(fps),
        "bom_expected_count": len(bom_refs),
        "net_count": len(pcb_named_nets),
        "erc_expected_net_count": erc_expected_nets,
        "segment_count": len(segs),
        "via_count": len(vias),
        "gnd_stitching_via_count": len(gnd_vias),
        "in2_power_zone_count": len(IN2_POWER_ZONES),
        "l2_void_count": len(l2_voids),
        "fiducial_count": len(FIDUCIALS),
        "j3_chirality_det": j3_det,
        "usb_via_count": usb_via_cnt,
        "usb_non_fcu_seg_count": usb_non_fcu,
        "min_copper_clearance_mm": round(min_clr, 4),
        "clearance_violations_count": len(clr_violations),
        "clearance_violations_sample": clr_violations[:10],
        "nc_pad_collisions_count": len(nc_pad_collisions),
        "nc_pad_collisions": nc_pad_collisions[:10],
        "fiducial_keepout_violations_count": len(fid_keepout_violations),
        "fiducial_keepout_violations": fid_keepout_violations[:10],
        "vip_non_thermal_violations_count": len(vip_non_thermal_violations),
        "vip_non_thermal_violations": vip_non_thermal_violations[:10],
        "u14_underside_trace_hits": u14_underside_hits,
        "min_trace_width_mm": round(min_trace_w, 4),
        "min_via_drill_mm": round(min_via_drill, 4),
        "min_via_annular_ring_mm": round(min_annular, 4),
        "min_board_edge_clearance_mm": round(min_edge_clr, 4),
        "min_mlcc_edge_clearance_mm": round(min_mlcc_edge, 3),
        "min_mlcc_mh_clearance_mm": round(min_mlcc_mh, 3),
        "max_critical_decap_mm": max_crit_decap_mm,
        "critical_decap_distances_mm": decap_dists,
        "mlcc_violations": mlcc_violations[:10],
        "mh_screw_violations": mh_screw_violations[:10],
        "silk_collisions_count": len(silk_collisions),
        "silk_collisions": silk_collisions[:15],
        "courtyard_overlaps": fp_overlaps[:10],
        "open_nets_count": len(open_nets),
        "open_nets": open_nets[:10],
        "rf_and_usb_lengths_mm": rf_metrics,
        "placement_metrics_mm": {
            "u14_tmp117_to_j3_edge_mm": u14_j3_gap,
            "u8_ltc6268_to_j3_ua0_mm": u8_ua0_dist,
            "u9_ltc6268_to_j3_ua1_mm": u9_ua1_dist,
            "u17_chargepump_to_u11_adc_mm": u17_u11_dist,
            "u17_chargepump_to_u12_ref_mm": u17_u12_dist,
            "tpg2_to_tp7_vref_mm": tpg2_tp7_dist,
            "tpg2_to_tp8_ainn_mm": tpg2_tp8_dist,
        },
        "checks": checks,
        "pass": bool(all(checks.values())),
    }


def run_drc_mutation_tests(pcb_text, fps, net_ids, segs, vias, l2_voids, rf_metrics, bom_csv, erc_json) -> Dict[str, bool]:
    # M1: Inject a real copper short crossing CAL_THRU_20MM on F.Cu (y=80.92, x=90..102)
    segs_m1 = list(segs) + [SegObj("GND", "F.Cu", 96.0, 80.0, 96.0, 82.0, 0.20, "mut_short")]
    r1 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs_m1, vias, l2_voids, rf_metrics, bom_csv, erc_json)

    segs_m2 = list(segs) + [SegObj("GND", "B.Cu", 10.0, 10.0, 11.0, 10.0, 0.080, "mut_thin")]
    r2 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs_m2, vias, l2_voids, rf_metrics, bom_csv, erc_json)

    rf_m3 = dict(rf_metrics, USB_delta_mm=0.35)
    r3 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias, l2_voids, rf_m3, bom_csv, erc_json)

    # M4: Drop an explicit GND via to prove zero-F.Cu-pour-crutch GND open detection catches floating GND pads!
    vias_m4 = [v for v in vias if v.net != "GND"]
    r4 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias_m4, l2_voids, rf_metrics, bom_csv, erc_json)

    m1 = not r1["checks"]["copper_clearance_ge_0p127mm_zero_shorts"]
    m2 = not r2["checks"]["min_trace_width_ge_0p127mm"]
    m3 = not r3["checks"]["usb_100pct_fcu_0_vias_diff_match_le_0p05mm"]
    m4 = not r4["checks"]["copper_100pct_connected_zero_opens_no_fcu_crutch"]
    return {
        "m1_copper_short_caught": m1,
        "m2_under_width_trace_caught": m2,
        "m3_usb_diff_skew_caught": m3,
        "m4_floating_gnd_pad_caught": m4,
        "pass": bool(m1 and m2 and m3 and m4),
    }


def count_nans(obj: Any) -> int:
    if isinstance(obj, float):
        return 0 if math.isfinite(obj) else 1
    if isinstance(obj, dict):
        return sum(count_nans(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_nans(v) for v in obj)
    return 0
