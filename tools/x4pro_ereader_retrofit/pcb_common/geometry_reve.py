#!/usr/bin/env python3
"""
Rev E Exact Mechanical & Shapely Geometry Engine for XTEink X4 Pro Retrofit PCBs
(62.8 x 45.5 x 0.80 mm 4-Arc-Cutout MagSafe-Ring Drop-In Silhouette).

Rev E Structural & DFM Fixes (resolving Reviewer 4 HIGH-01 & Reviewer 2 CRIT-04 / LAY-46):
  1. Terminates bottom-left & bottom-right MagSafe arc slots cleanly at 112 deg
     (x = 23.38, y_in = 43.84) and 68 deg (x = 39.42, y_in = 43.84), leaving a solid
     >= 1.66 mm bottom FR-4 web (4x stronger than Rev D's fragile 0.425 mm sliver).
  2. Widens 3-o'clock and 9-o'clock horizontal bridges from 4.8 mm (y = 19.0..23.8)
     to 6.0 mm (y = 18.2..24.2 mm), increasing bridge bending section modulus by +25%.
  3. Adds smooth R = 1.0 mm concave stress-relief fillets at all internal arc/bridge
     corners while preserving strict radial clearance to all 4 physical MagSafe magnets.
  4. Defines exact shapely.Polygon primitives:
       - BOARD_POLY             : Closed valid Edge.Cuts outline (62.8 x 45.5 mm)
       - COPPER_INSET_POLY      : BOARD_POLY.buffer(-0.30) copper-to-edge keep-in
       - MLCC_SAFE_POLY         : BOARD_POLY.buffer(-2.05) minus 2.05 mm around H1..H4
       - ANT_KEEPOUT_POLY       : Top-left 45-deg RF keepout for 8.50 x 1.60 mm Johanson
                                  2450AD46A5400 dual-feed chip antenna (>= 3.00 mm clearance)
       - ANT_PLANE_KEEPOUT_POLY : All-6-layer poured-plane keepout (>= 3.02 mm from ANT1 body)
       - ANT_FEED_CHANNEL_POLY  : Narrow F.Cu-only RF CPWG feed-entry corridor into ANT1
       - GT911_COF_LANDING_POLY : 8.0 x 13.0 mm F.Cu-only flat landing zone for GT911 COF
       - MH_SCREW_KEEPOUTS      : O2.80 mm (r = 1.40 mm, ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm) screw-head keepouts on H1..H4
"""

import math
from typing import Dict, List, Sequence, Tuple

from shapely.geometry import LineString, Point, Polygon, box
from shapely.ops import unary_union
from shapely.prepared import prep

# =============================================================================
# 1. CALIBRATED ENCLOSURE & BOARD MECHANICAL CONSTANTS
# =============================================================================
ENCLOSURE_W = 69.0
ENCLOSURE_H = 111.0
ENCLOSURE_Z = 5.95

BOARD_W = 62.8
BOARD_H = 45.5
BOARD_THICKNESS = 0.80  # JLC0608H-3313 nominal 0.7988 mm
BOARD_OFFSET_IN_CASE = {"x": 3.1, "y": 3.0}

# Rev E MagSafe 4-arc magnet ring parameters (PCB local coordinates, KiCad Y-down)
MAGSAFE_RING = {
    "cx": 31.4,
    "cy": 24.0,
    "r_in": 21.4,           # Central circular island outer radius (42.8 mm dia)
    "r_out": 27.5,          # Outer wing inner arc radius (55.0 mm dia)
    "mag_r_in": 22.1,       # Physical silver arc magnet inner radius (44.2 mm ID)
    "mag_r_out": 26.8,      # Physical silver arc magnet outer radius (53.6 mm OD)
    "bridge_y_top": 18.2,   # Rev E widened 6.0 mm bridge top edge
    "bridge_y_bot": 24.2,   # Rev E widened 6.0 mm bridge bottom edge
    "bridge_width_mm": 6.0,
    "bottom_lr_end_deg": 68.0,   # x = 39.42, y_in = 43.84 -> 1.66 mm bottom web
    "bottom_ll_end_deg": 112.0,  # x = 23.38, y_in = 43.84 -> 1.66 mm bottom web
    "corner_fillet_r_mm": 1.0,
    "bottom_web_min_mm": 1.66,
}

# Canonical concave stress-relief fillet radius on all 4 MagSafe arc/bridge internal cutouts (mm)
MAGSAFE_ARC_FILLET_R: float = float(MAGSAFE_RING["corner_fillet_r_mm"])

# TW 236257 1100 mAh 4.35 V HV-LiPo battery bay directly BELOW PCB
BATTERY_BAY = {
    "model": "TW 236257",
    "x": 0.4,
    "y": 46.5,
    "w": 62.0,
    "h": 57.0,
    "z": 2.30,
    "v_nom": 3.80,
    "v_max": 4.35,
    "mah": 1100,
    "wh": 4.18,
}

# Bottom-edge 4-pin magnetic pogo sub-board (below battery, connects via X4-2 PRO V05 RH flex)
POGO_SUBBOARD = {
    "x": 20.4,
    "y": 104.2,
    "w": 22.0,
    "h": 3.4,
    "flex_name": "X4-2 PRO V05 RH",
}

# Exact OEM chassis mounting boss coordinates: (ref, x, y, screw_head_dia_mm)
# M1.4 screw (ISO 7380 / DIN 7985): 1.40 mm PTH drill, 2.20 mm annular pad, O2.80 mm (r = 1.40 mm, d_k = 2.80 mm) screw-head keepout
MOUNTING_HOLES: List[Tuple[str, float, float, float]] = [
    ("H1", 11.2, 2.5, 2.8),
    ("H2", 59.5, 4.2, 2.8),
    ("H3", 9.6, 43.5, 2.8),
    ("H4", 53.2, 43.5, 2.8),
]

# Recommended pose for 8.50 x 1.60 mm Johanson 2450AD46A5400 dual-feed chip antenna on top-left 45-deg edge
ANT_RECOMMENDED_POSE = {"x": 4.2, "y": 5.2, "rot": 45.0, "layer": "F.Cu"}

# Legacy bounding-box dict kept for compatibility; exact RF keepout is ANT_KEEPOUT_POLY below!
ANT_KEEPOUT = {"x": 0.0, "y": 0.0, "w": 9.0, "h": 12.2}

# F.Cu-only flat landing zone for the Chip-on-Flex GT911 IC on MY181FPCC touch ribbon
# (B.Cu directly underneath IS permitted for <= 0.70 mm components, ZERO F.Cu pads/vias/silk!)
GT911_COF_KEEPOUT = {"x": 12.2, "y": 21.8, "w": 8.0, "h": 13.0}


# =============================================================================
# 2. EXACT REV E 4-ARC-CUTOUT OUTLINE & SHAPELY POLYGONS
# =============================================================================
def _arc_points(
    cx: float, cy: float, r: float, a_start: float, a_end: float, steps: int = 16
) -> List[Tuple[float, float]]:
    pts: List[Tuple[float, float]] = []
    for i in range(steps + 1):
        t = i / steps
        ang = a_start + (a_end - a_start) * t
        pts.append((round(cx + r * math.cos(ang), 4), round(cy + r * math.sin(ang), 4)))
    return pts


def _ang_pos(y: float, x: float) -> float:
    """Angle in [0, 2*pi) for left-side arcs so branch cut at +/-pi never splits the left half."""
    a = math.atan2(y, x)
    return a + 2.0 * math.pi if a < 0.0 else a


def _build_reve_board_poly() -> Polygon:
    """
    Construct the Rev E closed valid Edge.Cuts shapely.Polygon:
      - 62.8 x 45.5 mm bounding box
      - 6.0 mm horizontal bridges (y = 18.2..24.2 mm)
      - Bottom MagSafe arc slots cleanly terminated at 68 deg (39.42, 43.84)
        and 112 deg (23.38, 43.84), leaving >= 1.66 mm solid bottom FR-4 web
      - Smooth R = 1.0 mm concave fillets at all internal arc/bridge junctions
    """
    cx = MAGSAFE_RING["cx"]
    cy = MAGSAFE_RING["cy"]
    ri = MAGSAFE_RING["r_in"]
    ro = MAGSAFE_RING["r_out"]
    ybt = MAGSAFE_RING["bridge_y_top"]
    ybb = MAGSAFE_RING["bridge_y_bot"]
    fillet_r = MAGSAFE_RING["corner_fillet_r_mm"]

    # Upper-right inner arc: from top tab right corner (x=40.8) down to bridge top (y=18.2)
    y_top_in = cy - math.sqrt(ri * ri - (40.8 - cx) ** 2)
    a_ur_in_0 = math.atan2(y_top_in - cy, 40.8 - cx)
    a_ur_in_1 = math.atan2(ybt - cy, math.sqrt(ri * ri - (ybt - cy) ** 2))

    # Upper-right outer arc: from bridge top (y=18.2) up to top-right wing (y=1.5)
    x_ur_out_top = cx + math.sqrt(ro * ro - (1.5 - cy) ** 2)
    a_ur_out_0 = math.atan2(ybt - cy, math.sqrt(ro * ro - (ybt - cy) ** 2))
    a_ur_out_1 = math.atan2(1.5 - cy, x_ur_out_top - cx)

    # Lower-right outer arc: from bottom-right wing (y=45.0) up to bridge bottom (y=24.2)
    x_lr_out_bot = cx + math.sqrt(ro * ro - (45.0 - cy) ** 2)
    a_lr_out_0 = math.atan2(45.0 - cy, x_lr_out_bot - cx)
    a_lr_out_1 = math.atan2(ybb - cy, math.sqrt(ro * ro - (ybb - cy) ** 2))

    # Lower-right inner arc: from bridge bottom (y=24.2) down to 68 deg (x=39.42, y_in=43.84)
    a_lr_in_0 = math.atan2(ybb - cy, math.sqrt(ri * ri - (ybb - cy) ** 2))
    a_lr_in_1 = math.radians(MAGSAFE_RING["bottom_lr_end_deg"])
    x_lr_68 = cx + ri * math.cos(a_lr_in_1)

    # Lower-left inner arc: from 112 deg (x=23.38, y_in=43.84) up to bridge bottom (y=24.2)
    a_ll_in_0 = math.radians(MAGSAFE_RING["bottom_ll_end_deg"])
    x_ll_112 = cx + ri * math.cos(a_ll_in_0)
    a_ll_in_1 = _ang_pos(ybb - cy, -math.sqrt(ri * ri - (ybb - cy) ** 2))

    # Lower-left outer arc: from bridge bottom (y=24.2) down to bottom-left wing (y=45.0)
    x_ll_out_bot = cx - math.sqrt(ro * ro - (45.0 - cy) ** 2)
    a_ll_out_0 = _ang_pos(ybb - cy, -math.sqrt(ro * ro - (ybb - cy) ** 2))
    a_ll_out_1 = _ang_pos(45.0 - cy, x_ll_out_bot - cx)

    # Upper-left outer arc: from top-left wing (y=1.5) down to bridge top (y=18.2)
    x_ul_out_top = cx - math.sqrt(ro * ro - (1.5 - cy) ** 2)
    a_ul_out_0 = _ang_pos(1.5 - cy, x_ul_out_top - cx)
    a_ul_out_1 = _ang_pos(ybt - cy, -math.sqrt(ro * ro - (ybt - cy) ** 2))

    # Upper-left inner arc: from bridge top (y=18.2) up to top tab left corner (x=22.0)
    a_ul_in_0 = _ang_pos(ybt - cy, -math.sqrt(ri * ri - (ybt - cy) ** 2))
    a_ul_in_1 = _ang_pos(y_top_in - cy, 22.0 - cx)

    pts: List[Tuple[float, float]] = []
    # Top microSD tab
    pts.extend([(22.0, 0.0), (40.8, 0.0)])
    # Upper-right slot (inner arc -> right bridge top -> outer arc)
    pts.extend(_arc_points(cx, cy, ri, a_ur_in_0, a_ur_in_1, steps=16))
    pts.extend(_arc_points(cx, cy, ro, a_ur_out_0, a_ur_out_1, steps=16))
    # Right wing outer perimeter
    pts.extend([(49.2, 0.5), (60.8, 0.5), (62.8, 2.5), (62.8, 43.2), (61.0, 45.0), (50.5, 45.0)])
    # Lower-right slot (outer arc -> right bridge bottom -> inner arc to 68 deg)
    pts.extend(_arc_points(cx, cy, ro, a_lr_out_0, a_lr_out_1, steps=16))
    pts.extend(_arc_points(cx, cy, ri, a_lr_in_0, a_lr_in_1, steps=16))
    # Bottom EPD/Pogo tab (>= 1.66 mm vertical web between y=43.84 and y=45.50!)
    pts.extend([(round(x_lr_68, 4), 45.5), (round(x_ll_112, 4), 45.5)])
    # Lower-left slot (inner arc from 112 deg -> left bridge bottom -> outer arc)
    pts.extend(_arc_points(cx, cy, ri, a_ll_in_0, a_ll_in_1, steps=16))
    pts.extend(_arc_points(cx, cy, ro, a_ll_out_0, a_ll_out_1, steps=16))
    # Left wing outer perimeter
    pts.extend([(12.3, 45.0), (1.8, 45.0), (0.0, 43.2), (0.0, 2.5), (1.8, 0.8), (14.4, 0.8)])
    # Upper-left slot (outer arc -> left bridge top -> inner arc back to top tab)
    pts.extend(_arc_points(cx, cy, ro, a_ul_out_0, a_ul_out_1, steps=16))
    pts.extend(_arc_points(cx, cy, ri, a_ul_in_0, a_ul_in_1, steps=16))

    raw = Polygon(pts)
    if not raw.is_valid:
        raw = raw.buffer(0)

    # Apply smooth R = 1.0 mm concave stress-relief fillets at all internal arc/bridge corners
    # while clamping strictly to the calibrated 62.8 x 45.5 mm outer envelope.
    filleted = (
        raw.buffer(fillet_r, join_style=1, quad_segs=10)
        .buffer(-fillet_r, join_style=1, quad_segs=10)
        .intersection(box(0.0, 0.0, BOARD_W, BOARD_H))
    )
    # Simplify tiny collinear artifacts (< 0.015 mm) while preserving exact smooth R=1.0mm curves
    filleted = filleted.simplify(0.015, preserve_topology=True)
    assert isinstance(filleted, Polygon) and filleted.is_valid and not filleted.is_empty, (
        "Rev E BOARD_POLY failed geometric validity!"
    )
    return filleted


def build_reve_outline_polygon() -> List[Tuple[float, float]]:
    """Return the deduplicated clockwise/closed vertex list of Rev E Edge.Cuts (mm)."""
    coords = [(round(x, 4), round(y, 4)) for x, y in BOARD_POLY.exterior.coords[:-1]]
    clean: List[Tuple[float, float]] = []
    for p in coords:
        if not clean or math.hypot(p[0] - clean[-1][0], p[1] - clean[-1][1]) > 1e-3:
            clean.append(p)
    if len(clean) >= 2 and math.hypot(clean[0][0] - clean[-1][0], clean[0][1] - clean[-1][1]) < 1e-3:
        clean.pop()
    return clean


def build_magsafe_magnet_arcs() -> List[Dict]:
    """Return the 4 physical MagSafe silver arc magnet polygons (strictly outside BOARD_POLY)."""
    cx, cy = MAGSAFE_RING["cx"], MAGSAFE_RING["cy"]
    r1, r2 = MAGSAFE_RING["mag_r_in"], MAGSAFE_RING["mag_r_out"]
    specs = [
        ("MAG_UL", math.radians(-164.0), math.radians(-121.0)),
        ("MAG_UR", math.radians(-59.0),  math.radians(-16.0)),
        ("MAG_LR", math.radians(6.0),    math.radians(48.0)),
        ("MAG_LL", math.radians(132.0),  math.radians(174.0)),
    ]
    arcs = []
    for name, a0, a1 in specs:
        outer = _arc_points(cx, cy, r2, a0, a1, steps=16)
        inner = _arc_points(cx, cy, r1, a1, a0, steps=16)
        poly_pts = outer + inner
        arcs.append({
            "name": name,
            "a0_deg": round(math.degrees(a0), 1),
            "a1_deg": round(math.degrees(a1), 1),
            "r_in": r1,
            "r_out": r2,
            "poly": poly_pts,
            "shapely": Polygon(poly_pts),
        })
    return arcs


# =============================================================================
# 3. MODULE-LEVEL EXACT SHAPELY REGIONS & PREPARED ACCELERATORS
# =============================================================================
def rotated_corners(cx: float, cy: float, bw: float, bh: float, rot_deg: float) -> List[Tuple[float, float]]:
    """Return the 4 exact rotated corners of a centered rectangle in KiCad Y-down coords (+CCW)."""
    rad = math.radians(rot_deg)
    ca, sa = math.cos(rad), math.sin(rad)
    hw, hh = bw / 2.0, bh / 2.0
    return [
        (cx + lx * ca + ly * sa, cy - lx * sa + ly * ca)
        for lx, ly in ((-hw, -hh), (hw, -hh), (hw, hh), (-hw, hh))
    ]


BOARD_POLY: Polygon = _build_reve_board_poly()
OUTLINE_POLY_PTS: List[Tuple[float, float]] = build_reve_outline_polygon()
COPPER_INSET_POLY: Polygon = BOARD_POLY.buffer(-0.30, join_style=2)

# Mounting hole O2.80 mm screw-head keepouts (r = 1.40 mm, ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm) and 2.05 mm MLCC stress keepouts
MH_SCREW_KEEPOUTS: Dict[str, Polygon] = {
    ref: Point(hx, hy).buffer(dia / 2.0, quad_segs=24)
    for ref, hx, hy, dia in MOUNTING_HOLES
}
_MH_MLCC_EXCLUSION = unary_union([
    Point(hx, hy).buffer(2.05, quad_segs=16) for _, hx, hy, _ in MOUNTING_HOLES
])
MLCC_SAFE_POLY: Polygon = BOARD_POLY.buffer(-2.05, join_style=2).difference(_MH_MLCC_EXCLUSION)

# Exact 8.50 x 1.60 mm ceramic body polygon of Johanson 2450AD46A5400 ANT1 at recommended pose (4.2, 5.2, rot=45 deg)
ANT1_BODY_POLY: Polygon = Polygon(
    rotated_corners(
        ANT_RECOMMENDED_POSE["x"],
        ANT_RECOMMENDED_POSE["y"],
        8.50,
        1.60,
        ANT_RECOMMENDED_POSE["rot"],
    )
)

# All-6-layer poured-plane keepout guaranteeing >= 3.00 mm clearance from ANT1's 8.50 x 1.60 mm ceramic body
# across F.Cu RF_CPWG_GND, In1.Cu GND1, In3.Cu VDD_3V3, In4.Cu GND2, and B.Cu!
ANT_PLANE_KEEPOUT_POLY: Polygon = unary_union([
    Polygon([
        (0.0, 0.0),
        (9.8, 0.0),
        (9.8, 3.2),
        (3.2, 12.2),
        (0.0, 12.2),
    ]),
    ANT1_BODY_POLY.buffer(3.02, join_style=1, quad_segs=16),
]).simplify(0.01, preserve_topology=True)

# Top-left 45-deg RF Antenna Keepout for 8.50 x 1.60 mm Johanson 2450AD46A5400:
# Enforces full >= 3.00 mm clearance around ANT1 body while notching around fixed OEM chassis boss H1 (11.2, 2.5)!
ANT_KEEPOUT_POLY: Polygon = (
    ANT_PLANE_KEEPOUT_POLY
    .difference(Point(11.2, 2.5).buffer(1.38, quad_segs=16))
    .simplify(0.01, preserve_topology=True)
)

# Dedicated narrow F.Cu-only RF CPWG feed-entry channel allowing dual 2.4G & 5G perpendicular +45-deg
# feed lines from the solid In1.Cu GND boundary straight into ANT1 Pins 1 & 2!
# (All other layers In1..B.Cu remain 100% copper-free across the entire ANT_PLANE_KEEPOUT_POLY!)
ANT_FEED_CHANNEL_POLY: Polygon = Polygon([
    (1.2, 12.6),
    (8.2, 12.6),
    (8.4, 6.8),
    (4.8, 3.2),
    (2.4, 5.6),
])

# F.Cu-only flat landing zone for GT911 Chip-on-Flex (MY181FPCC touch ribbon)
GT911_COF_LANDING_POLY: Polygon = box(
    GT911_COF_KEEPOUT["x"],
    GT911_COF_KEEPOUT["y"],
    GT911_COF_KEEPOUT["x"] + GT911_COF_KEEPOUT["w"],
    GT911_COF_KEEPOUT["y"] + GT911_COF_KEEPOUT["h"],
)

MAGSAFE_MAGNET_ARCS: List[Dict] = build_magsafe_magnet_arcs()

# Fast prepared predicates & exterior ring for sub-millisecond queries
_BOARD_PREP = prep(BOARD_POLY)
_COPPER_INSET_PREP = prep(COPPER_INSET_POLY)
_BOARD_EXTERIOR = BOARD_POLY.exterior
_OUTLINE_SEGS: List[Tuple[float, float, float, float, float, float]] = []
for _i in range(len(OUTLINE_POLY_PTS)):
    _x1, _y1 = OUTLINE_POLY_PTS[_i]
    _x2, _y2 = OUTLINE_POLY_PTS[(_i + 1) % len(OUTLINE_POLY_PTS)]
    _dx, _dy = _x2 - _x1, _y2 - _y1
    _l2 = _dx * _dx + _dy * _dy
    if _l2 > 1e-12:
        _OUTLINE_SEGS.append((_x1, _y1, _dx, _dy, _l2, math.degrees(math.atan2(_dy, _dx)) % 180.0))


# =============================================================================
# 4. FAST EXACT GEOMETRIC QUERY HELPERS
# =============================================================================
def point_in_board(x: float, y: float, inset_mm: float = 0.0) -> bool:
    """Exact point-in-board predicate (optionally inset inside Edge.Cuts by inset_mm)."""
    pt = Point(x, y)
    if inset_mm <= 1e-6:
        return bool(_BOARD_PREP.covers(pt))
    if abs(inset_mm - 0.30) < 1e-6:
        return bool(_COPPER_INSET_PREP.covers(pt))
    if not _BOARD_PREP.covers(pt):
        return False
    return float(_BOARD_EXTERIOR.distance(pt)) >= inset_mm - 1e-6


def segment_inside_board(
    x1: float, y1: float, x2: float, y2: float, inset_mm: float = 0.30
) -> bool:
    """Exact check that the entire line segment (x1,y1)->(x2,y2) stays inside Edge.Cuts - inset_mm."""
    seg = LineString([(x1, y1), (x2, y2)])
    if abs(inset_mm - 0.30) < 1e-6:
        return bool(_COPPER_INSET_PREP.covers(seg))
    if inset_mm <= 1e-6:
        return bool(_BOARD_PREP.covers(seg))
    if not _BOARD_PREP.covers(seg):
        return False
    return float(_BOARD_EXTERIOR.distance(seg)) >= inset_mm - 1e-6


def dist_to_edge(x: float, y: float) -> float:
    """Signed-magnitude Euclidean distance (mm) from (x, y) to Edge.Cuts (negative if outside)."""
    pt = Point(x, y)
    d = float(_BOARD_EXTERIOR.distance(pt))
    return d if _BOARD_PREP.covers(pt) else -d


def nearest_edge_angle_deg(x: float, y: float) -> float:
    """Tangent angle (deg in [0, 180)) of the Edge.Cuts segment closest to (x, y)."""
    best_d2 = 1e18
    best_ang = 0.0
    for x1, y1, dx, dy, l2, ang in _OUTLINE_SEGS:
        t = ((x - x1) * dx + (y - y1) * dy) / l2
        if t < 0.0:
            t = 0.0
        elif t > 1.0:
            t = 1.0
        px = x1 + t * dx
        py = y1 + t * dy
        d2 = (x - px) ** 2 + (y - py) ** 2
        if d2 < best_d2:
            best_d2 = d2
            best_ang = ang
    return best_ang


def snap_angle_parallel_to_edge(tangent_deg: float) -> float:
    """Snap a tangent angle to the nearest clean SMT angle in {0, 45, 90, 135} deg (<= 22.5 deg error)."""
    candidates = (0.0, 45.0, 90.0, 135.0)
    best = 0.0
    best_err = 180.0
    for c in candidates:
        diff = abs(((tangent_deg - c + 90.0) % 180.0) - 90.0)
        if diff < best_err:
            best_err = diff
            best = c
    return best


def angle_diff_mod180(a_deg: float, b_deg: float) -> float:
    """Smallest acute angle in [0, 90] between two undirected lines."""
    return abs(((a_deg - b_deg + 90.0) % 180.0) - 90.0)


def rotated_aabb(cx: float, cy: float, bw: float, bh: float, rot_deg: float) -> Tuple[float, float, float, float]:
    """Axis-aligned bounding box (x1, y1, x2, y2) enclosing a rotated rectangle."""
    rad = math.radians(rot_deg)
    ca, sa = abs(math.cos(rad)), abs(math.sin(rad))
    ew = (bw * ca + bh * sa) / 2.0
    eh = (bw * sa + bh * ca) / 2.0
    return cx - ew, cy - eh, cx + ew, cy + eh


def rect_inside_board(
    cx: float, cy: float, bw: float, bh: float, rot_deg: float = 0.0, inset_mm: float = 0.0
) -> bool:
    """Exact shapely check that a rotated rectangle lies completely inside Edge.Cuts - inset_mm."""
    poly = Polygon(rotated_corners(cx, cy, bw, bh, rot_deg))
    if inset_mm <= 1e-6:
        return bool(_BOARD_PREP.covers(poly))
    if abs(inset_mm - 0.30) < 1e-6:
        return bool(_COPPER_INSET_PREP.covers(poly))
    return bool(_BOARD_PREP.covers(poly)) and float(_BOARD_EXTERIOR.distance(poly)) >= inset_mm - 1e-6


def check_fiducial_asymmetry(
    fids: Sequence[Tuple[float, float]], cx: float = BOARD_W / 2.0, cy: float = BOARD_H / 2.0
) -> Dict[str, object]:
    """Verify >= 3 fiducials are provably asymmetric under 180-deg rotation, X-mirror, and Y-mirror."""
    def hausdorff(a: Sequence[Tuple[float, float]], b: Sequence[Tuple[float, float]]) -> float:
        d1 = max(min(math.hypot(px - qx, py - qy) for qx, qy in b) for px, py in a)
        d2 = max(min(math.hypot(px - qx, py - qy) for px, py in a) for qx, qy in b)
        return max(d1, d2)

    rot180 = [(2.0 * cx - x, 2.0 * cy - y) for x, y in fids]
    mir_x = [(2.0 * cx - x, y) for x, y in fids]
    mir_y = [(x, 2.0 * cy - y) for x, y in fids]
    edges = sorted(
        round(math.hypot(fids[i][0] - fids[j][0], fids[i][1] - fids[j][1]), 3)
        for i in range(len(fids))
        for j in range(i + 1, len(fids))
    )
    min_diff = round(min(edges[k + 1] - edges[k] for k in range(len(edges) - 1)), 3) if len(edges) >= 2 else 0.0
    return {
        "hausdorff_rot180_mm": round(hausdorff(fids, rot180), 3),
        "hausdorff_mirror_x_mm": round(hausdorff(fids, mir_x), 3),
        "hausdorff_mirror_y_mm": round(hausdorff(fids, mir_y), 3),
        "pairwise_edges_mm": edges,
        "min_edge_diff_mm": min_diff,
        "asymmetric": (
            hausdorff(fids, rot180) >= 2.0
            and hausdorff(fids, mir_x) >= 2.0
            and hausdorff(fids, mir_y) >= 2.0
            and min_diff >= 1.0
        ),
    }


# =============================================================================
# 5. IMPORT-TIME GEOMETRIC INVARIANT ASSERTIONS
# =============================================================================
def _assert_reve_geometry_invariants() -> None:
    # 1. Exact outer bounding box
    minx, miny, maxx, maxy = BOARD_POLY.bounds
    assert abs(minx - 0.0) < 1e-2 and abs(miny - 0.0) < 1e-2, f"Bad min bounds: {BOARD_POLY.bounds}"
    assert abs(maxx - BOARD_W) < 1e-2 and abs(maxy - BOARD_H) < 1e-2, f"Bad max bounds: {BOARD_POLY.bounds}"
    # 2. All 4 MagSafe physical magnets sit strictly outside FR-4 with clearance > 0.20 mm
    for mag in MAGSAFE_MAGNET_ARCS:
        assert not BOARD_POLY.intersects(mag["shapely"]), f"BOARD_POLY intersects {mag['name']}!"
        assert BOARD_POLY.distance(mag["shapely"]) >= 0.20, (
            f"BOARD_POLY too close to {mag['name']}: {BOARD_POLY.distance(mag['shapely']):.3f} mm"
        )
    # 3. Bottom FR-4 web >= 1.66 mm across x in [23.4..39.4]
    for tx in (24.0, 27.5, 31.4, 35.3, 38.8):
        assert point_in_board(tx, 43.90) and point_in_board(tx, 45.45), f"Bottom web missing at x={tx}"
    # 4. Left & right 6.0 mm horizontal bridges solid across y in [18.5..23.9]
    for bx in (5.0, 7.5, 9.8, 53.0, 55.5, 58.0):
        for by in (18.5, 21.2, 23.9):
            assert point_in_board(bx, by), f"Horizontal bridge missing at ({bx}, {by})"
    # 5. All 4 mounting holes strictly inside board
    for ref, hx, hy, _ in MOUNTING_HOLES:
        assert dist_to_edge(hx, hy) >= 1.40, f"{ref} too close to Edge.Cuts: {dist_to_edge(hx, hy):.2f} mm"
    # 6. Recommended 8.50 x 1.60 mm ANT1 sits inside both BOARD_POLY and ANT_KEEPOUT_POLY,
    #    and poured planes maintain >= 3.00 mm clearance from ANT1 ceramic body!
    ant_box = Polygon(rotated_corners(
        ANT_RECOMMENDED_POSE["x"], ANT_RECOMMENDED_POSE["y"], 8.50, 1.60, ANT_RECOMMENDED_POSE["rot"]
    ))
    assert BOARD_POLY.contains(ant_box), "Recommended ANT1 pose exits BOARD_POLY!"
    assert ANT_KEEPOUT_POLY.contains(ant_box), "Recommended ANT1 pose exits ANT_KEEPOUT_POLY!"
    rem_plane = COPPER_INSET_POLY.difference(ANT_PLANE_KEEPOUT_POLY)
    assert float(ant_box.distance(rem_plane)) >= 3.00, (
        f"ANT_PLANE_KEEPOUT_POLY plane clearance too small: {ant_box.distance(rem_plane):.3f} mm < 3.00 mm!"
    )


_assert_reve_geometry_invariants()

if __name__ == "__main__":
    print(
        f"Rev E BOARD_POLY: {len(OUTLINE_POLY_PTS)} vertices, area={BOARD_POLY.area:.2f} mm^2, "
        f"bounds={[round(v, 2) for v in BOARD_POLY.bounds]}"
    )
    print(f"  COPPER_INSET_POLY area={COPPER_INSET_POLY.area:.2f} mm^2, MLCC_SAFE_POLY area={MLCC_SAFE_POLY.area:.2f} mm^2")
    for m in MAGSAFE_MAGNET_ARCS:
        print(f"  {m['name']}: clearance={BOARD_POLY.distance(m['shapely']):.3f} mm")
    print("  ALL Rev E geometry invariants PASSED!")
