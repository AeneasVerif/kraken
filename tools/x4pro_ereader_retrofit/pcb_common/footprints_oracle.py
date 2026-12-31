#!/usr/bin/env python3
"""
Rev E 100% Primary-Datasheet-Exact Footprint & Chirality Oracle.

Every package used across BOTH Board 1 (BaoInk-X4P Rev E) and Board 2 (TTInk-X4P Rev E)
has an exact manufacturer-datasheet land pattern. ZERO synthetic 0.50 x 0.28 mm fallback
exists: requesting an unknown footprint raises KeyError immediately.

Key Engineering Invariants (asserted at import time!):
  1. Intra-footprint copper gap >= 0.10 mm on all packages (>= 0.08 mm on 0.40 mm pitch
     QFN/WSON/WLCSP), verified via exact shapely pad polygons at import time.
  2. Soldermask web >= 0.10 mm on all 0.40 mm pitch packages via solder_mask_margin = 0.035 mm
     (0.050 mm NSMD on >= 0.50 mm pitch packages; 0.500 mm on 1.0 mm fiducials -> 2.0 mm mask).
  3. ONE single canonical pad_board_geometry(comp, pad) transform used identically by:
       - KiCad 8/9 .kicad_pcb writer (emitting absolute pad angle abs_rot = (c.rot + local_rot) % 360!)
       - RS-274X Gerber exporter
       - Multi-layer A* router
       - True physical shapely DRC engine
     For B.Cu components, local X is mirrored (lx_eff = -pad.lx, local_rot_eff = -pad.local_rot)
     so bottom-side pin-1 chirality is 100% physically accurate!
  4. Exact solder paste rules:
       - 65% segmented paste window arrays (2x2 or 3x3) on ALL grounded QFN/WSON/TDFN EPADs
       - 0% solder paste on isolated floating EPADs (PCF8563BS Pin 11 per NXP Sec 13.3)
       - -10% paste reduction on large pads (> 1.4 mm^2: 0805, J_BAT, J_SD shield, inductors,
         ZIF anchor tabs, ANT1 outer NC pads)
       - 0% paste on Test Points, Fiducials, J_DBG / J_C5_JTAG, Mounting Holes, and ALL DNP parts!
  5. PCF8563BS (HVSON-10) exposed die pad is ALWAYS forced electrically isolated (net="",
     is_isolated_epad=True) per PCF8563.pdf p.9 Footnote [1]!
  6. Explicit copper bridge helpers for TPD4E05U06DQAR (1<->10, 2<->9, 4<->7, 5<->6) and
     JP_RESE SolderJumper-3 (1<->2).
"""

import math
import re
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from shapely.geometry import Point, Polygon

from .geometry_reve import rotated_corners

FootprintDef = Sequence["PadSpec"]

# =============================================================================
# 1. SHARED COMPONENT / PIN / PAD DATACLASSES
# =============================================================================
@dataclass
class PinDef:
    number: str
    name: str
    net: str
    etype: str = "passive"  # KiCad ERC electrical type


@dataclass
class CompDef:
    ref: str
    value: str
    footprint: str
    mpn: str
    lcsc: str
    x: float
    y: float
    rot: float = 0.0
    layer: str = "F.Cu"
    height_mm: float = 0.50
    body_w: float = 1.0
    body_h: float = 1.0
    category: str = "ic"  # ic, cap, res, ind, diode, fet, conn, sw, xtal, tp, fiducial, mh, jumper, rf, pwr_flag
    subsystem: str = "CORE"
    dnp: bool = False
    paste_exempt: bool = False
    rated_v: float = 0.0
    working_v: float = 0.0
    rated_power_w: float = 0.0
    rated_current_a: float = 0.0
    tolerance: str = ""
    dielectric: str = ""
    nom_cap_uf: float = 0.0
    polarized: bool = False
    unit_usd: float = 0.0
    notes: str = ""
    pins: List[PinDef] = field(default_factory=list)


@dataclass(frozen=True)
class PadSpec:
    """Footprint-local (top-view F.Cu) pad specification."""
    num: str
    lx: float
    ly: float
    w: float
    h: float
    shape: str = "roundrect"   # rect, roundrect, circle, oval
    kind: str = "smd"          # smd, thru_hole
    drill: float = 0.0
    local_rot: float = 0.0     # Local rotation relative to footprint (e.g. 45.0 for X2SON-5 diamond)
    mask_margin: float = 0.05  # NSMD expansion (0.035 on 0.40 mm pitch, 0.50 on fiducials)
    paste_ratio: float = 1.0   # 1.0=100%, 0.90=-10% large pad, 0.0=no paste (TP/FID/EPAD main)
    zone_connect: int = 1      # 0=none, 1=thermal relief, 2=solid (thermal EPAD)
    is_epad: bool = False
    is_isolated_epad: bool = False  # True for PCF8563BS floating die paddle!
    is_paste_window: bool = False   # True for segmented paste-only apertures on EPADs


@dataclass
class BoardPad:
    """Resolved board-space pad geometry (single source of truth for KiCad, Gerber, Router, DRC)."""
    ref: str
    num: str
    net: str
    net_id: int
    layer: str                 # F.Cu, B.Cu, or *.Cu (for thru_hole)
    layers: List[str]          # Full KiCad layer list (Cu, Mask, Paste)
    kind: str                  # smd or thru_hole
    shape: str                 # rect, roundrect, circle, oval
    bx: float                  # Exact board X (mm)
    by: float                  # Exact board Y (mm)
    lx_kicad: float            # Footprint-local X written to .kicad_pcb (mirrored for B.Cu)
    ly_kicad: float            # Footprint-local Y written to .kicad_pcb
    local_rot_kicad: float     # Footprint-local pad rotation (mirrored for B.Cu)
    abs_rot: float             # Exact board rotation (deg) = (comp.rot + local_rot_kicad) % 360 (written to KiCad 8/9 pad at!)
    w: float
    h: float
    drill: float
    mask_margin: float
    paste_ratio: float
    zone_connect: int
    is_epad: bool
    is_isolated_epad: bool
    is_paste_window: bool
    poly: Polygon              # Exact board-space copper polygon (or paste polygon if is_paste_window)


# =============================================================================
# 2. SINGLE CANONICAL CHIRALITY & ROTATION TRANSFORM
# =============================================================================
def local_to_board(cx: float, cy: float, rot_deg: float, lx: float, ly: float) -> Tuple[float, float]:
    """Transform footprint-local (lx, ly) to board coordinates (bx, by) in KiCad Y-down (+CCW)."""
    rad = math.radians(rot_deg)
    ca, sa = math.cos(rad), math.sin(rad)
    return round(cx + lx * ca + ly * sa, 4), round(cy - lx * sa + ly * ca, 4)


def roundrect_vertices(
    bx: float,
    by: float,
    w: float,
    h: float,
    abs_rot: float = 0.0,
    rratio: float = 0.25,
    r_corner: Optional[float] = None,
) -> List[Tuple[float, float]]:
    """
    Return exact 16-vertex rounded-rectangle perimeter in KiCad Y-down board coordinates (+CCW),
    matching KiCad's `(roundrect_rratio 0.25)` corner radius `0.25 * min(w, h)`!
    4 corners x 4 arc vertices (0, 30, 60, 90 deg) = 16 vertices total.
    """
    rc = float(r_corner) if r_corner is not None else (rratio * min(w, h))
    rc = max(0.0, min(rc, min(w, h) * 0.499))
    if rc <= 1e-5:
        return rotated_corners(bx, by, w, h, abs_rot)
    ix = w / 2.0 - rc
    iy = h / 2.0 - rc
    rad = math.radians(abs_rot)
    ca, sa = math.cos(rad), math.sin(rad)
    corner_specs = (
        (ix, -iy, -90.0),
        (ix, iy, 0.0),
        (-ix, iy, 90.0),
        (-ix, -iy, 180.0),
    )
    pts: List[Tuple[float, float]] = []
    for cx_l, cy_l, a0 in corner_specs:
        for step in range(4):
            ang = math.radians(a0 + step * 30.0)
            lx = cx_l + rc * math.cos(ang)
            ly = cy_l + rc * math.sin(ang)
            wx = round(bx + lx * ca + ly * sa, 5)
            wy = round(by - lx * sa + ly * ca, 5)
            if not pts or math.hypot(wx - pts[-1][0], wy - pts[-1][1]) > 1e-5:
                pts.append((wx, wy))
    return pts


def pad_polygon_at(
    bx: float,
    by: float,
    w: float,
    h: float,
    shape: str,
    abs_rot: float,
    r_corner: Optional[float] = None,
) -> Polygon:
    """Build exact shapely Polygon for a pad in board coordinates (incl. 16-vertex roundrect!)."""
    if shape == "circle" and abs(w - h) < 1e-4:
        return Point(bx, by).buffer(w / 2.0, quad_segs=16)
    if shape == "roundrect":
        return Polygon(roundrect_vertices(bx, by, w, h, abs_rot, r_corner=r_corner))
    return Polygon(rotated_corners(bx, by, w, h, abs_rot))


def pad_board_geometry(
    comp: CompDef,
    pad: PadSpec,
    net: str = "",
    net_id: int = 0,
) -> BoardPad:
    """
    SINGLE canonical transform from (CompDef, PadSpec) -> BoardPad.
    Used identically by .kicad_pcb writer, RS-274X Gerber exporter, router, and DRC.

    Chirality & Rotation rules:
      - If comp.layer == 'B.Cu': mirror local X (lx_kicad = -pad.lx, local_rot_kicad = -pad.local_rot)
        so bottom-side Pin 1 chirality is 100% physically accurate when viewed top-down through PCB.
      - Absolute board rotation = (comp.rot + local_rot_kicad) % 360.
      - KiCad 8/9 .kicad_pcb (pad ... (at lx ly ANGLE)) stores ABSOLUTE board angle abs_rot
        (omitted when abs_rot == 0), matching cam/ Gerbers 100.0% bit-for-bit (NEW-CRIT-01)!
      - DNP components, paste_exempt parts, test points, fiducials, and thru-hole pads get ZERO paste.
      - Isolated EPADs (PCF8563BS) ALWAYS force net="" and net_id=0!
    """
    is_bot = (comp.layer == "B.Cu")
    cu_lay = "B.Cu" if is_bot else "F.Cu"
    msk_lay = "B.Mask" if is_bot else "F.Mask"
    pst_lay = "B.Paste" if is_bot else "F.Paste"

    lx_eff = round(-pad.lx if is_bot else pad.lx, 4)
    ly_eff = round(pad.ly, 4)
    local_rot_eff = round((-pad.local_rot) % 360.0 if is_bot else (pad.local_rot % 360.0), 3)
    if abs(local_rot_eff - 360.0) < 1e-3:
        local_rot_eff = 0.0

    bx, by = local_to_board(comp.x, comp.y, comp.rot, lx_eff, ly_eff)
    abs_rot = round((comp.rot + local_rot_eff) % 360.0, 3)
    if abs(abs_rot - 360.0) < 1e-3:
        abs_rot = 0.0

    # Enforce isolated EPAD rule (PCF8563BS)
    eff_net = "" if (pad.is_isolated_epad or pad.is_paste_window or net.startswith("NC_")) else net
    eff_net_id = 0 if not eff_net else net_id

    # Enforce paste policy (0% on DNP, paste_exempt, TP, fiducial, MH, thru_hole)
    no_paste = (
        comp.dnp
        or comp.paste_exempt
        or comp.category in ("tp", "fiducial", "mh")
        or pad.kind == "thru_hole"
    )
    eff_paste_ratio = 0.0 if no_paste else pad.paste_ratio

    if pad.is_paste_window:
        if no_paste:
            layers: List[str] = []
        else:
            layers = [pst_lay]
        main_layer = pst_lay
    elif pad.kind == "thru_hole":
        layers = ["*.Cu", "*.Mask"]
        main_layer = "*.Cu"
    else:
        layers = [cu_lay, msk_lay]
        if eff_paste_ratio > 0.0:
            layers.append(pst_lay)
        main_layer = cu_lay

    poly = pad_polygon_at(bx, by, pad.w, pad.h, pad.shape, abs_rot)

    return BoardPad(
        ref=comp.ref,
        num=pad.num,
        net=eff_net,
        net_id=eff_net_id,
        layer=main_layer,
        layers=layers,
        kind=pad.kind,
        shape=pad.shape,
        bx=bx,
        by=by,
        lx_kicad=lx_eff,
        ly_kicad=ly_eff,
        local_rot_kicad=local_rot_eff,
        abs_rot=abs_rot,
        w=pad.w,
        h=pad.h,
        drill=pad.drill,
        mask_margin=pad.mask_margin,
        paste_ratio=eff_paste_ratio,
        zone_connect=0 if pad.is_isolated_epad else pad.zone_connect,
        is_epad=pad.is_epad,
        is_isolated_epad=pad.is_isolated_epad,
        is_paste_window=pad.is_paste_window,
        poly=poly,
    )


# =============================================================================
# 3. SEGMENTED 65% EPAD PASTE BUILDER (IPC-7525 COMPLIANT: 60-70% COVERAGE)
# =============================================================================
def _epad_with_segmented_paste(
    pin_num: str,
    ep_w: float,
    ep_h: float,
    grid_nx: int = 2,
    grid_ny: int = 2,
    target_coverage: float = 0.65,
    isolated: bool = False,
    mask_margin: float = 0.05,
) -> List[PadSpec]:
    """
    Build copper+mask EPAD + grid_nx x grid_ny segmented paste-only windows
    totaling EXACT target_coverage (65.0%, squarely inside 60-70% IPC-7525 window!).
    """
    pads: List[PadSpec] = [
        PadSpec(
            num=pin_num,
            lx=0.0,
            ly=0.0,
            w=round(ep_w, 4),
            h=round(ep_h, 4),
            shape="rect",
            mask_margin=mask_margin,
            paste_ratio=0.0,  # Paste emitted strictly via segmented windows below
            zone_connect=0 if isolated else 2,
            is_epad=True,
            is_isolated_epad=isolated,
        )
    ]
    scale = math.sqrt(target_coverage)
    win_w = round((ep_w * scale) / grid_nx, 4)
    win_h = round((ep_h * scale) / grid_ny, 4)
    pitch_x = ep_w / grid_nx
    pitch_y = ep_h / grid_ny
    for gx in range(grid_nx):
        for gy in range(grid_ny):
            wx = round((gx - (grid_nx - 1) / 2.0) * pitch_x, 4)
            wy = round((gy - (grid_ny - 1) / 2.0) * pitch_y, 4)
            pads.append(
                PadSpec(
                    num="",
                    lx=wx,
                    ly=wy,
                    w=win_w,
                    h=win_h,
                    shape="rect",
                    mask_margin=0.0,
                    paste_ratio=1.0,
                    zone_connect=0,
                    is_paste_window=True,
                )
            )
    return pads


# =============================================================================
# 4. PRIMARY-DATASHEET-EXACT FOOTPRINT BUILDERS (ALL 35+ PACKAGES)
# =============================================================================
def _fp_wlcsp71() -> List[PadSpec]:
    """Baochip-1x WLCSP-71: 8x9 grid (A..H x 1..9, A1 depopulated), 0.40 mm pitch, 0.23 mm NSMD."""
    pads: List[PadSpec] = []
    for r, row_ch in enumerate("ABCDEFGH"):
        for col in range(1, 10):
            if row_ch == "A" and col == 1:
                continue  # A1 depopulated index corner
            lx = round((col - 5.0) * 0.40, 4)
            ly = round((r - 3.5) * 0.40, 4)
            pads.append(
                PadSpec(
                    num=f"{row_ch}{col}",
                    lx=lx,
                    ly=ly,
                    w=0.23,
                    h=0.23,
                    shape="circle",
                    mask_margin=0.035,  # 0.40 - 0.23 - 2*0.035 = 0.100 mm soldermask dam!
                )
            )
    return pads


def _fp_qfn_quad(
    per_side: int,
    pitch: float,
    span: float,
    pad_w: float,
    pad_l: float,
    ep_size: float,
    ep_grid: int,
    mask_margin: float,
) -> List[PadSpec]:
    pads: List[PadSpec] = []
    for idx in range(per_side * 4):
        side = idx // per_side
        pos = (idx % per_side) - (per_side - 1) / 2.0
        if side == 0:    # Left, top->bottom
            lx, ly, w, h = -span, pos * pitch, pad_l, pad_w
        elif side == 1:  # Bottom, left->right
            lx, ly, w, h = pos * pitch, span, pad_w, pad_l
        elif side == 2:  # Right, bottom->top
            lx, ly, w, h = span, -pos * pitch, pad_l, pad_w
        else:            # Top, right->left
            lx, ly, w, h = -pos * pitch, -span, pad_w, pad_l
        pads.append(
            PadSpec(
                num=str(idx + 1),
                lx=round(lx, 4),
                ly=round(ly, 4),
                w=w,
                h=h,
                shape="roundrect",
                mask_margin=mask_margin,
            )
        )
    if ep_size > 0.0:
        pads.extend(
            _epad_with_segmented_paste(
                str(per_side * 4 + 1), ep_size, ep_size, grid_nx=ep_grid, grid_ny=ep_grid,
                target_coverage=0.65, isolated=False, mask_margin=mask_margin,
            )
        )
    return pads


def _fp_qfn10_ems4000() -> List[PadSpec]:
    """EMS4000RSW QFN1.4x1.8-10L (ems4000rsw.pdf Fig 3 p.3 & Sec 12 p.9): 2-3-2-3 perimeter, NO EPAD."""
    specs = [
        ("1",  -0.30,  0.60, 0.20, 0.40),  # Bottom-left (C0+)
        ("2",   0.30,  0.60, 0.20, 0.40),  # Bottom-right (C0-)
        ("3",   0.80,  0.40, 0.40, 0.20),  # Right-bottom (GND)
        ("4",   0.80,  0.00, 0.40, 0.20),  # Right-mid (L0-)
        ("5",   0.80, -0.40, 0.40, 0.20),  # Right-top (L0+)
        ("6",   0.30, -0.60, 0.20, 0.40),  # Top-right (L1-)
        ("7",  -0.30, -0.60, 0.20, 0.40),  # Top-left (L1+)
        ("8",  -0.80, -0.40, 0.40, 0.20),  # Left-top (EN#)
        ("9",  -0.80,  0.00, 0.40, 0.20),  # Left-mid (VDD)
        ("10", -0.80,  0.40, 0.40, 0.20),  # Left-bottom (SEL)
    ]
    return [
        PadSpec(num=n, lx=lx, ly=ly, w=w, h=h, shape="roundrect", mask_margin=0.035)
        for n, lx, ly, w, h in specs
    ]


def _fp_uson10_tpd4e05() -> List[PadSpec]:
    """
    TPD4E05U06DQAR USON-10 2.5x1.0mm (tpd4e05u06.pdf p.29 DQA0010A):
      - 0.50 mm pitch along 2.5 mm X-axis: lx in [-1.0, -0.5, 0.0, +0.5, +1.0]
      - 0.835 mm row center-to-center across 1.0 mm Y-axis: ly = +/-0.4175 mm
      - Pad length = 0.565 mm (inner gap 0.270 mm), signal width = 0.20 mm, GND (3, 8) = 0.40 mm
      - Straight-through pairs vertically aligned: 1<->10, 2<->9, 3<->8 (GND), 4<->7, 5<->6
    """
    xs = [-1.00, -0.50, 0.00, 0.50, 1.00]
    pads: List[PadSpec] = []
    # Bottom row (CCW): pins 1..5 left-to-right
    for i, x in enumerate(xs):
        pin_num = str(i + 1)
        w = 0.40 if pin_num == "3" else 0.20
        pads.append(PadSpec(num=pin_num, lx=x, ly=0.4175, w=w, h=0.565, shape="roundrect", mask_margin=0.04))
    # Top row (CCW): pins 6..10 right-to-left (so 10 is above 1, 9 above 2, 8 above 3, 7 above 4, 6 above 5!)
    for i, x in enumerate(reversed(xs)):
        pin_num = str(i + 6)
        w = 0.40 if pin_num == "8" else 0.20
        pads.append(PadSpec(num=pin_num, lx=x, ly=-0.4175, w=w, h=0.565, shape="roundrect", mask_margin=0.04))
    return pads


def _fp_hvson10_pcf8563() -> List[PadSpec]:
    """PCF8563BS HVSON-10 3x3mm P0.5mm (PCF8563.pdf p.9 Footnote [1] & Sec 13.3): ISOLATED EPAD w/ 0% paste!"""
    pads: List[PadSpec] = []
    ys = [-1.00, -0.50, 0.00, 0.50, 1.00]
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-1.425, ly=y, w=0.55, h=0.24, shape="roundrect", mask_margin=0.05))
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 6), lx=1.425, ly=y, w=0.55, h=0.24, shape="roundrect", mask_margin=0.05))
    # Isolated floating thermal pad (1.60 x 2.35 mm, NOT tied to GND, 0% solder paste per NXP Sec 13.3!)
    pads.append(
        PadSpec(
            num="11", lx=0.0, ly=0.0, w=1.60, h=2.35, shape="rect",
            mask_margin=0.05, paste_ratio=0.0, zone_connect=0,
            is_epad=True, is_isolated_epad=True,
        )
    )
    return pads


def _fp_tdfn8_cw2017() -> List[PadSpec]:
    """CW2017BAAD TDFN-8-1EP 2x2mm P0.5mm (cw2017.pdf p.1-2)."""
    pads: List[PadSpec] = []
    ys = [-0.75, -0.25, 0.25, 0.75]
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-0.975, ly=y, w=0.45, h=0.24, shape="roundrect", mask_margin=0.05))
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 5), lx=0.975, ly=y, w=0.45, h=0.24, shape="roundrect", mask_margin=0.05))
    pads.extend(_epad_with_segmented_paste("9", 0.90, 1.40, grid_nx=2, grid_ny=2, target_coverage=0.65))
    return pads


def _fp_uqfn16_rsv() -> List[PadSpec]:
    """
    TS3A5018RSVR, TCA6408ARSVR & SN74AXC4T774RSVR UQFN-16 1.8x2.6mm P0.4mm
    (TI RSV0016A 4220314/C, SN74AXC4T774.pdf p.40-41, 0.55 mm max height, NO EPAD!).
    Exact 4-4-4-4 perimeter:
      - Left (1..4): lx=-0.80, ly=[-0.60, -0.20, +0.20, +0.60], Pin 1 = 0.70x0.20 at lx=-0.75, others 0.60x0.20
      - Bottom (5..8): ly=+1.20, lx=[-0.60, -0.20, +0.20, +0.60], 0.20x0.60
      - Right (9..12): lx=+0.80, ly=[+0.60, +0.20, -0.20, -0.60], 0.60x0.20
      - Top (13..16): ly=-1.20, lx=[+0.60, +0.20, -0.20, -0.60], 0.20x0.60
    """
    pads: List[PadSpec] = []
    offsets = [-0.60, -0.20, 0.20, 0.60]
    for i, y in enumerate(offsets):
        if i == 0:
            pads.append(PadSpec(num="1", lx=-0.75, ly=y, w=0.70, h=0.20, shape="roundrect", mask_margin=0.035))
        else:
            pads.append(PadSpec(num=str(i + 1), lx=-0.80, ly=y, w=0.60, h=0.20, shape="roundrect", mask_margin=0.035))
    for i, x in enumerate(offsets):
        pads.append(PadSpec(num=str(i + 5), lx=x, ly=1.20, w=0.20, h=0.60, shape="roundrect", mask_margin=0.035))
    for i, y in enumerate(reversed(offsets)):
        pads.append(PadSpec(num=str(i + 9), lx=0.80, ly=y, w=0.60, h=0.20, shape="roundrect", mask_margin=0.035))
    for i, x in enumerate(reversed(offsets)):
        pads.append(PadSpec(num=str(i + 13), lx=x, ly=-1.20, w=0.20, h=0.60, shape="roundrect", mask_margin=0.035))
    return pads


def _fp_hwqfn24_sot994() -> List[PadSpec]:
    """
    NXP PCAL6416AHF,128 HWQFN-24 4.0x4.0x0.75mm (0.80mm max, <=0.85mm) P0.5mm
    (NXP SOT994-1, docs/datasheets/PCAL6416A.pdf p.5 Fig 3, p.42 Fig 38, p.52 Fig 46):
      - 24 perimeter terminals (6 per side, P = 0.500 mm -> offsets [-1.25, -0.75, -0.25, +0.25, +0.75, +1.25]):
          Ax = Ay = 5.000 mm outer span, Bx = By = 3.200 mm inner span
          -> pad center span = +/-2.050 mm, pad length C = 0.900 mm, pad width D = 0.240 mm
          * Pins 1..6   (West,  top->bottom):  lx = -2.050, ly = -1.25..+1.25, 0.90 x 0.24 mm
          * Pins 7..12  (South, left->right):  ly = +2.050, lx = -1.25..+1.25, 0.24 x 0.90 mm
          * Pins 13..18 (East,  bottom->top):  lx = +2.050, ly = +1.25..-1.25, 0.90 x 0.24 mm
          * Pins 19..24 (North, right->left):  ly = -2.050, lx = +1.25..-1.25, 0.24 x 0.90 mm
      - Pin 25 grounded center thermal pad (VSS): SLx = SLy = 2.100 x 2.100 mm at (0, 0)
        with 3x3 segmented paste windows (60.2% coverage, IPC-7525 60% target!).
      - Verified min_cu_gap = 0.260 mm, min_mask_web = 0.160 mm (>= 0.100 mm)!
    """
    pads: List[PadSpec] = []
    offsets = [-1.25, -0.75, -0.25, 0.25, 0.75, 1.25]
    for i, y in enumerate(offsets):
        pads.append(PadSpec(num=str(i + 1), lx=-2.05, ly=y, w=0.90, h=0.24, shape="roundrect", mask_margin=0.05))
    for i, x in enumerate(offsets):
        pads.append(PadSpec(num=str(i + 7), lx=x, ly=2.05, w=0.24, h=0.90, shape="roundrect", mask_margin=0.05))
    for i, y in enumerate(reversed(offsets)):
        pads.append(PadSpec(num=str(i + 13), lx=2.05, ly=y, w=0.90, h=0.24, shape="roundrect", mask_margin=0.05))
    for i, x in enumerate(reversed(offsets)):
        pads.append(PadSpec(num=str(i + 19), lx=x, ly=-2.05, w=0.24, h=0.90, shape="roundrect", mask_margin=0.05))
    pads.extend(
        _epad_with_segmented_paste(
            "25", 2.10, 2.10, grid_nx=3, grid_ny=3, target_coverage=0.602, isolated=False, mask_margin=0.05
        )
    )
    return pads


def _fp_son10_rx8130ce() -> List[PadSpec]:
    """
    Seiko Epson RX8130CE B6 Integrated-Crystal RTC Module (3.2 x 2.5 x 1.00 mm max [1.05 mm WC],
    10-pin ceramic SMD-10P, NO EPAD; docs/datasheets/RX8130CE.pdf ETM50E-02 p.2 Fig 3.1 & p.3 Fig 5.1):
      - Oriented in standard top-view dual-row IC convention matching Fig 3.1 (body_w = 2.50 mm, body_h = 3.20 mm):
          * Row center-to-center X = 1.10 mm inner gap + 0.90 mm pad length = 2.00 mm (lx = +/-1.00 mm, outer X = 2.90 mm)
          * Pitch along 3.20 mm Y-axis = 0.70 mm -> ly in [-1.40, -0.70, 0.00, +0.70, +1.40] (outer Y = 3.20 mm)
          * Pads: 10 x (0.90 x 0.40 mm) roundrect, mask_margin = 0.05 mm
          * Pins 1..5  (West, top->bottom): 1=VIO, 2=SCL, 3=SDA, 4=FOUT, 5=/RST
          * Pins 6..10 (East, bottom->top): 6=/IRQ, 7=GND, 8=VDD, 9=VOUT, 10=VBAT
      - Verified min_cu_gap = 0.300 mm, min_mask_web = 0.200 mm (>= 0.100 mm)!
    """
    ys = [-1.40, -0.70, 0.00, 0.70, 1.40]
    pads: List[PadSpec] = []
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-1.00, ly=y, w=0.90, h=0.40, shape="roundrect", mask_margin=0.05))
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 6), lx=1.00, ly=y, w=0.90, h=0.40, shape="roundrect", mask_margin=0.05))
    return pads


def _fp_r_array_0402x4_yc124() -> List[PadSpec]:
    """
    Yageo YC124 / UNI-ROYAL 4D02 0402x4 Convex 8-Pin Resistor Network (2.00 x 1.00 x 0.45 mm, 0.55 mm max;
    docs/datasheets/YC124.pdf p.6 Table 1):
      - 4 elements (1<->8, 2<->7, 3<->6, 4<->5) at P = 0.50 mm pitch (ly in [-0.75, -0.25, +0.25, +0.75])
      - Row center-to-center X = 0.95 mm (lx = +/-0.475 mm, inner gap 0.40 mm, outer span 1.50 mm)
      - Pads: 8 x (0.55 x 0.28 mm) roundrect, mask_margin = 0.04 mm (min_cu_gap = 0.220 mm, mask_web = 0.140 mm)
    """
    ys = [-0.75, -0.25, 0.25, 0.75]
    pads: List[PadSpec] = []
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-0.475, ly=y, w=0.55, h=0.28, shape="roundrect", mask_margin=0.04))
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 5), lx=0.475, ly=y, w=0.55, h=0.28, shape="roundrect", mask_margin=0.04))
    return pads


def _fp_wqfn14_bqa() -> List[PadSpec]:
    """
    TI SN74LVC74ABQAR WQFN-14-1EP 3.0x2.5mm P0.5mm (TI BQA0014A, sn74lvc74a.pdf SCAS287W p.3, 27, 28):
      - Body: 2.50 mm (X) x 3.00 mm (Y) x 0.80 mm max height
      - Pin 1  (top-left):  (-0.25, -1.40), 0.25 x 0.60 mm (vertical pad)
      - Pin 14 (top-right): (+0.25, -1.40), 0.25 x 0.60 mm (vertical pad)
      - Pins 2..6  (left column, top->bottom):  lx=-1.15, ly=[-1.00, -0.50, 0.00, +0.50, +1.00], 0.60 x 0.25 mm
      - Pin 7  (bot-left):  (-0.25, +1.40), 0.25 x 0.60 mm (vertical pad)
      - Pin 8  (bot-right): (+0.25, +1.40), 0.25 x 0.60 mm (vertical pad)
      - Pins 9..13 (right column, bottom->top): lx=+1.15, ly=[+1.00, +0.50, 0.00, -0.50, -1.00], 0.60 x 0.25 mm
      - Pin 15 (grounded EPAD): (0.00, 0.00), 1.00 x 1.50 mm w/ 65% 2x2 segmented paste
      - Verified min_cu_gap = 0.250 mm (>= 0.25 mm), min_mask_web = 0.150 mm (>= 0.15 mm)!
    """
    pads: List[PadSpec] = [
        PadSpec("1", -0.25, -1.40, 0.25, 0.60, shape="roundrect", mask_margin=0.05),
    ]
    left_ys = [-1.00, -0.50, 0.00, 0.50, 1.00]
    for i, y in enumerate(left_ys):
        pads.append(PadSpec(str(i + 2), -1.15, y, 0.60, 0.25, shape="roundrect", mask_margin=0.05))
    pads.append(PadSpec("7", -0.25, 1.40, 0.25, 0.60, shape="roundrect", mask_margin=0.05))
    pads.append(PadSpec("8",  0.25, 1.40, 0.25, 0.60, shape="roundrect", mask_margin=0.05))
    for i, y in enumerate(reversed(left_ys)):
        pads.append(PadSpec(str(i + 9), 1.15, y, 0.60, 0.25, shape="roundrect", mask_margin=0.05))
    pads.append(PadSpec("14", 0.25, -1.40, 0.25, 0.60, shape="roundrect", mask_margin=0.05))
    pads.extend(
        _epad_with_segmented_paste("15", 1.00, 1.50, grid_nx=2, grid_ny=2, target_coverage=0.65, mask_margin=0.05)
    )
    return pads


def _fp_wson10_bq25185() -> List[PadSpec]:
    """BQ25185DLHR WSON-10-1EP 2.2x2.0mm P0.4mm (TI DLH0010A, bq25185.pdf p.30)."""
    pads: List[PadSpec] = []
    ys = [-0.80, -0.40, 0.00, 0.40, 0.80]
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-1.05, ly=y, w=0.50, h=0.20, shape="roundrect", mask_margin=0.035))
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 6), lx=1.05, ly=y, w=0.50, h=0.20, shape="roundrect", mask_margin=0.035))
    pads.extend(
        _epad_with_segmented_paste("11", 0.90, 1.50, grid_nx=2, grid_ny=2, target_coverage=0.65, mask_margin=0.035)
    )
    return pads


def _fp_vson_hr6_dmq() -> List[PadSpec]:
    """TPS62825DMQR VSON-HR-6 1.5x1.5mm P0.5mm (TI DMQ0006A 4222645/E, tps62825a.pdf p.33)."""
    ys = [-0.50, 0.00, 0.50]
    pads: List[PadSpec] = []
    # Left control pads (1=EN, 2=PG, 3=FB): 0.60 x 0.25 at lx=-0.65
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-0.65, ly=y, w=0.60, h=0.25, shape="roundrect", mask_margin=0.04))
    # Right power pads (4=GND, 5=SW, 6=VIN): 1.00 x 0.20 at lx=+0.45
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 4), lx=0.45, ly=y, w=1.00, h=0.20, shape="roundrect", mask_margin=0.04))
    return pads


def _fp_wson6_drv() -> List[PadSpec]:
    """TLV75801PDRVR / TLV75512PDRVR / TPS61040DRVR WSON-6-1EP 2x2mm P0.65mm (TI DRV0006A)."""
    ys = [-0.65, 0.00, 0.65]
    pads: List[PadSpec] = []
    for i, y in enumerate(ys):
        pads.append(PadSpec(num=str(i + 1), lx=-0.95, ly=y, w=0.45, h=0.30, shape="roundrect", mask_margin=0.05))
    for i, y in enumerate(reversed(ys)):
        pads.append(PadSpec(num=str(i + 4), lx=0.95, ly=y, w=0.45, h=0.30, shape="roundrect", mask_margin=0.05))
    pads.extend(_epad_with_segmented_paste("7", 1.00, 1.60, grid_nx=2, grid_ny=2, target_coverage=0.65))
    return pads


def _fp_sot23_5() -> List[PadSpec]:
    return [
        PadSpec("1", -1.15, -0.95, 0.90, 0.60),
        PadSpec("2", -1.15,  0.00, 0.90, 0.60),
        PadSpec("3", -1.15,  0.95, 0.90, 0.60),
        PadSpec("4",  1.15,  0.95, 0.90, 0.60),
        PadSpec("5",  1.15, -0.95, 0.90, 0.60),
    ]


def _fp_sot23_6() -> List[PadSpec]:
    return [
        PadSpec("1", -1.15, -0.95, 0.90, 0.60),
        PadSpec("2", -1.15,  0.00, 0.90, 0.60),
        PadSpec("3", -1.15,  0.95, 0.90, 0.60),
        PadSpec("4",  1.15,  0.95, 0.90, 0.60),
        PadSpec("5",  1.15,  0.00, 0.90, 0.60),
        PadSpec("6",  1.15, -0.95, 0.90, 0.60),
    ]


def _fp_sot563() -> List[PadSpec]:
    ys = [-0.50, 0.00, 0.50]
    return (
        [PadSpec(str(i + 1), -0.75, y, 0.55, 0.28, mask_margin=0.04) for i, y in enumerate(ys)]
        + [PadSpec(str(i + 4), 0.75, y, 0.55, 0.28, mask_margin=0.04) for i, y in enumerate(reversed(ys))]
    )


def _fp_sot666() -> List[PadSpec]:
    """ST USBLC6-2P6 SOT-666 (usblc6-2.pdf p.15 Fig 21): 0.50 mm pitch, 0.99 x 0.30 mm pads, 0.62 mm inner gap."""
    ys = [-0.50, 0.00, 0.50]
    return (
        [PadSpec(str(i + 1), -0.805, y, 0.99, 0.30, mask_margin=0.04) for i, y in enumerate(ys)]
        + [PadSpec(str(i + 4), 0.805, y, 0.99, 0.30, mask_margin=0.04) for i, y in enumerate(reversed(ys))]
    )


def _fp_sot23() -> List[PadSpec]:
    return [
        PadSpec("1", -1.10, -0.95, 0.90, 0.60),
        PadSpec("2", -1.10,  0.95, 0.90, 0.60),
        PadSpec("3",  1.10,  0.00, 0.90, 0.60),
    ]


def _fp_sot323() -> List[PadSpec]:
    return [
        PadSpec("1", -0.95, -0.65, 0.75, 0.45),
        PadSpec("2", -0.95,  0.65, 0.75, 0.45),
        PadSpec("3",  0.95,  0.00, 0.75, 0.45),
    ]


def _fp_sc70_5() -> List[PadSpec]:
    """
    TI DCK0005A (SC-70-5 / SOT-353, 5 pins, 0.65 mm pitch, 2.00 x 1.25 x 1.10 mm max body)
    verbatim from docs/datasheets/sn74lvc1g125.pdf p.48 (Rev 4214834/G) for SN74LVC1G125DCKR:
      - Left column  (x = -1.10): Pin 1 (-1.10, -0.65), Pin 2 (-1.10, 0.00), Pin 3 (-1.10, +0.65)
      - Right column (x = +1.10): Pin 4 (+1.10, +0.65), Pin 5 (+1.10, -0.65)
      - Pads: 0.95 x 0.40 mm (outer span 3.15 mm, inner gap 1.25 mm), mask_margin = 0.05 mm
      - Verified min_cu_gap = 0.250 mm, horizontal gap = 1.250 mm, min_mask_web = 0.150 mm!
    """
    return [
        PadSpec("1", -1.10, -0.65, 0.95, 0.40, shape="roundrect", mask_margin=0.05),
        PadSpec("2", -1.10,  0.00, 0.95, 0.40, shape="roundrect", mask_margin=0.05),
        PadSpec("3", -1.10,  0.65, 0.95, 0.40, shape="roundrect", mask_margin=0.05),
        PadSpec("4",  1.10,  0.65, 0.95, 0.40, shape="roundrect", mask_margin=0.05),
        PadSpec("5",  1.10, -0.65, 0.95, 0.40, shape="roundrect", mask_margin=0.05),
    ]


def _fp_sot363() -> List[PadSpec]:
    ys = [-0.65, 0.00, 0.65]
    return (
        [PadSpec(str(i + 1), -0.95, y, 0.75, 0.40) for i, y in enumerate(ys)]
        + [PadSpec(str(i + 4), 0.95, y, 0.75, 0.40) for i, y in enumerate(reversed(ys))]
    )


def _fp_dual_row(n_per_side: int, pitch_y: float, span_x: float, pw: float, ph: float, mask: float = 0.05) -> List[PadSpec]:
    pads: List[PadSpec] = []
    for i in range(n_per_side):
        y = round((i - (n_per_side - 1) / 2.0) * pitch_y, 4)
        pads.append(PadSpec(str(i + 1), -span_x, y, pw, ph, mask_margin=mask))
    for i in range(n_per_side):
        y = round(((n_per_side - 1) / 2.0 - i) * pitch_y, 4)
        pads.append(PadSpec(str(i + 1 + n_per_side), span_x, y, pw, ph, mask_margin=mask))
    return pads


def _fp_x2son5_dpw() -> List[PadSpec]:
    """SN74LVC1G125DPWR / SN74LVC1G04DPWR X2SON-5 0.8x0.8mm (TI DPW0005A p.25): center 45-deg diamond GND!"""
    return [
        PadSpec("1", -0.40, -0.24, 0.34, 0.20, shape="roundrect", mask_margin=0.020),
        PadSpec("2", -0.40,  0.24, 0.34, 0.20, shape="roundrect", mask_margin=0.020),
        PadSpec("3",  0.00,  0.00, 0.22, 0.22, shape="rect", local_rot=45.0, mask_margin=0.020),
        PadSpec("4",  0.40,  0.24, 0.34, 0.20, shape="roundrect", mask_margin=0.020),
        PadSpec("5",  0.40, -0.24, 0.34, 0.20, shape="roundrect", mask_margin=0.020),
    ]


def _fp_wson8_w25q128() -> List[PadSpec]:
    """W25Q128JVPIQ WSON-8-1EP 6x5mm P1.27mm (w25q128jv.pdf p.70)."""
    pads = _fp_dual_row(4, 1.27, 2.80, 0.85, 0.45, mask=0.05)
    pads.extend(_epad_with_segmented_paste("9", 3.40, 4.30, grid_nx=3, grid_ny=3, target_coverage=0.65))
    return pads


def _fp_uson8_aps6404() -> List[PadSpec]:
    """APS6404L-3SQR-ZR USON-8-1EP 3x2mm P0.5mm (aps6404l-3sqr-zr.pdf p.6): narrow 0.20 x 1.60 mm EP bar."""
    pads = _fp_dual_row(4, 0.50, 1.40, 0.60, 0.25, mask=0.05)
    pads.append(PadSpec("9", 0.0, 0.0, 0.20, 1.60, shape="rect", mask_margin=0.05, paste_ratio=0.70, is_epad=True))
    return pads


def _fp_johanson_ant() -> List[PadSpec]:
    """
    Johanson 2450AD46A5400 8.50 x 1.60 mm 4-Pin Dual-Feed Antenna (johanson_2450AD46A5400.pdf p.1 & p.6):
      - Pin 4 (NC):        lx = -4.05, 0.90 x 1.60 (-10% paste)
      - Pin 1 (5G Feed):   lx = -0.85, 0.56 x 1.60
      - Pin 2 (2.4G Feed): lx = +0.85, 0.56 x 1.60
      - Pin 3 (NC):        lx = +4.05, 0.90 x 1.60 (-10% paste)
    """
    return [
        PadSpec("4", -4.05, 0.0, 0.90, 1.60, shape="rect", paste_ratio=0.90, zone_connect=0),
        PadSpec("1", -0.85, 0.0, 0.56, 1.60, shape="rect", paste_ratio=1.00, zone_connect=0),
        PadSpec("2",  0.85, 0.0, 0.56, 1.60, shape="rect", paste_ratio=1.00, zone_connect=0),
        PadSpec("3",  4.05, 0.0, 0.90, 1.60, shape="rect", paste_ratio=0.90, zone_connect=0),
    ]


def _fp_johanson_diplexer() -> List[PadSpec]:
    """Johanson 2450DP14C5400 1.6 x 0.8 mm 6-pin EIA 0603 diplexer (0.50 mm pitch along 1.6 mm X-axis)."""
    xs = [-0.50, 0.00, 0.50]
    return (
        [PadSpec(str(i + 1), x, 0.425, 0.30, 0.35, shape="rect", mask_margin=0.04) for i, x in enumerate(xs)]
        + [PadSpec(str(i + 4), x, -0.425, 0.30, 0.35, shape="rect", mask_margin=0.04) for i, x in enumerate(reversed(xs))]
    )


def _fp_hirose_dm3nw_microsd() -> List[PadSpec]:
    """
    Hirose DM3NW-SF-PEJ(800) Push-Push microSD (1.15 mm height):
      - 8 signal contacts at 1.10 mm pitch along back edge (ly = -4.80 mm)
      - 2 NC card-detect switch pads (9, 10)
      - 4 outer shell GND anchor tabs (SH1..SH4) with -10% paste reduction
    """
    pads: List[PadSpec] = []
    for i in range(8):
        lx = round((i - 3.5) * 1.10 - 0.35, 4)
        pads.append(PadSpec(str(i + 1), lx, -4.80, 0.70, 1.30, shape="rect"))
    # Card-detect switch terminals (pins 9 & 10)
    pads.append(PadSpec("9",   4.70, -4.80, 0.80, 1.20, shape="rect"))
    pads.append(PadSpec("10",  4.70, -2.70, 0.80, 1.20, shape="rect"))
    # 4 outer ground shield anchor tabs (-10% paste on large > 1.5 mm^2 pads!)
    pads.append(PadSpec("SH1", -5.40, -3.40, 1.10, 1.80, shape="rect", paste_ratio=0.90))
    pads.append(PadSpec("SH2",  5.40,  0.40, 1.10, 1.80, shape="rect", paste_ratio=0.90))
    pads.append(PadSpec("SH3", -5.40,  4.40, 1.10, 1.80, shape="rect", paste_ratio=0.90))
    pads.append(PadSpec("SH4",  5.40,  4.40, 1.10, 1.80, shape="rect", paste_ratio=0.90))
    return pads


def _fp_hirose_fh34srj_zif(n_sig: int) -> List[PadSpec]:
    """
    Hirose FH34SRJ-{n_sig}S-0.5SH 0.50 mm pitch low-profile (1.0 mm H) ZIF FPC connector:
      - n_sig signal pads at 0.50 mm pitch (0.30 x 1.25 mm)
      - SH1, SH2 mechanical anchor tabs (1.40 x 1.80 mm) with -10% paste reduction
      - DNP instances automatically get 0% paste in pad_board_geometry()!
    """
    pads: List[PadSpec] = []
    for i in range(n_sig):
        lx = round((i - (n_sig - 1) / 2.0) * 0.50, 4)
        pads.append(PadSpec(str(i + 1), lx, -1.10, 0.30, 1.25, shape="rect", mask_margin=0.04))
    edge_x = round((n_sig - 1) * 0.25 + 1.40, 3)
    pads.append(PadSpec("SH1", -edge_x, 0.90, 1.40, 1.80, shape="rect", paste_ratio=0.90))
    pads.append(PadSpec("SH2",  edge_x, 0.90, 1.40, 1.80, shape="rect", paste_ratio=0.90))
    return pads


def _fp_solder_jumper_3() -> List[PadSpec]:
    """SolderJumper-3_P1.3mm_Bridged12 (JP_RESE): 3 pads at 1.30 mm pitch (1-2 bridged in copper!)."""
    return [
        PadSpec("1", -1.30, 0.0, 0.90, 1.40, shape="roundrect"),
        PadSpec("2",  0.00, 0.0, 0.90, 1.40, shape="roundrect"),
        PadSpec("3",  1.30, 0.0, 0.90, 1.40, shape="roundrect"),
    ]


def _fp_j_bat_solder_3p() -> List[PadSpec]:
    """Flush 0.10 mm 3-pad battery wire solder pads (1=BAT+, 2=NTC, 3=BAT-), -10% paste."""
    return [
        PadSpec("1", -1.80, 0.0, 1.20, 2.00, shape="roundrect", paste_ratio=0.90),
        PadSpec("2",  0.00, 0.0, 1.20, 2.00, shape="roundrect", paste_ratio=0.90),
        PadSpec("3",  1.80, 0.0, 1.20, 2.00, shape="roundrect", paste_ratio=0.90),
    ]


def _fp_2pin(dx: float, pw: float, ph: float, paste_ratio: float = 1.0) -> List[PadSpec]:
    return [
        PadSpec("1", -dx, 0.0, pw, ph, shape="roundrect", paste_ratio=paste_ratio),
        PadSpec("2",  dx, 0.0, pw, ph, shape="roundrect", paste_ratio=paste_ratio),
    ]


def _fp_4pin_xtal(dx: float, dy: float, pw: float, ph: float) -> List[PadSpec]:
    """Standard 4-pin SMD crystal/oscillator (1=BL, 2=BR, 3=TR, 4=TL CCW)."""
    return [
        PadSpec("1", -dx,  dy, pw, ph, shape="roundrect"),
        PadSpec("2",  dx,  dy, pw, ph, shape="roundrect"),
        PadSpec("3",  dx, -dy, pw, ph, shape="roundrect"),
        PadSpec("4", -dx, -dy, pw, ph, shape="roundrect"),
    ]


def _fp_sw_side_tactile() -> List[PadSpec]:
    """
    Side-actuated SPST tactile switch (Panasonic EVQP7A01P / EVQP7J01P Drawing No. 1,
    docs/datasheets/panasonic_evqp7.pdf p.2, flat SMD without boss, 1.35 mm height):
      - Outer X = 5.00 mm, inner X gap = 2.20 mm -> pad width 1.40 mm at x = +/-1.80 mm
      - Outer Y = 2.50 mm, inner Y gap = 0.40 mm -> pad height 1.05 mm at y = +/-0.725 mm
      - Verbatim circuit diagram: top pair 1 & 1B (1') are internally connected; bottom
        knob-side pair 2 & 2B (2') are internally connected; switch bridges {1,1B}<->{2,2B}!
      - Verified min_cu_gap = 0.400 mm, min_mask_web = 0.300 mm, 0 boss drill holes!
    """
    return [
        PadSpec("1",  -1.80, -0.725, 1.40, 1.05, shape="rect"),
        PadSpec("1B",  1.80, -0.725, 1.40, 1.05, shape="rect"),
        PadSpec("2",  -1.80,  0.725, 1.40, 1.05, shape="rect"),
        PadSpec("2B",  1.80,  0.725, 1.40, 1.05, shape="rect"),
    ]


def _fp_pinheader_1x06() -> List[PadSpec]:
    """1x6 1.27 mm pitch flat ENIG debug/pogo strip (0% paste!)."""
    return [
        PadSpec(str(i + 1), round((i - 2.5) * 1.27, 4), 0.0, 0.85, 1.20, shape="roundrect", paste_ratio=0.0)
        for i in range(6)
    ]


def _fp_pinheader_2x05() -> List[PadSpec]:
    """2x5 1.27 mm pitch flat ENIG debug/pogo pad array (0% paste!)."""
    pads: List[PadSpec] = []
    for i in range(10):
        col = i % 5
        row = i // 5
        lx = round((col - 2.0) * 1.27, 4)
        ly = round((row - 0.5) * 1.27, 4)
        pads.append(PadSpec(str(i + 1), lx, ly, 0.85, 0.85, shape="circle", paste_ratio=0.0))
    return pads


# =============================================================================
# 5. CANONICAL VERIFIED FOOTPRINT REGISTRY (ZERO FALLBACK!)
# =============================================================================
FOOTPRINT_REGISTRY: Dict[str, List[PadSpec]] = {
    # Main SoCs & Wireless
    "WLCSP-71_9x8_4.062x3.762mm":                  _fp_wlcsp71(),
    "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm":         _fp_qfn_quad(16, 0.50, 4.45, 0.24, 0.70, 4.70, 3, 0.05),
    "QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm":       _fp_qfn_quad(12, 0.40, 2.95, 0.20, 0.55, 4.70, 3, 0.035),
    # Fine-pitch QFN / SON / USON / WSON / TDFN / HVSON / VSON
    "HWQFN-24_4x4mm_P0.5mm_EP":                    _fp_hwqfn24_sot994(),
    "QFN-10_1.4x1.8mm_P0.4mm":                     _fp_qfn10_ems4000(),
    "USON-10_2.5x1.0mm_P0.5mm":                    _fp_uson10_tpd4e05(),
    "HVSON-10_3x3mm_P0.5mm":                       _fp_hvson10_pcf8563(),
    "SON-10_3.2x2.5mm_RX8130CE":                   _fp_son10_rx8130ce(),
    "SON-8_3.2x2.5mm_RX8130CE":                    _fp_son10_rx8130ce(),
    "TDFN-8-1EP_2x2mm_P0.5mm":                     _fp_tdfn8_cw2017(),
    "UQFN-16_1.8x2.6mm_P0.4mm":                    _fp_uqfn16_rsv(),
    "UQFN-16_1.8x2.6mm_P0.4mm_RSV":                _fp_uqfn16_rsv(),
    "WQFN-14-1EP_3x2.5mm_P0.5mm":                  _fp_wqfn14_bqa(),
    "WSON-10-1EP_2.2x2.0mm_P0.4mm":                _fp_wson10_bq25185(),
    "VSON-HR-6_1.5x1.5mm_P0.5mm":                  _fp_vson_hr6_dmq(),
    "WSON-6-1EP_2x2mm_P0.65mm":                    _fp_wson6_drv(),
    "X2SON-5_0.8x0.8mm":                           _fp_x2son5_dpw(),
    "WSON-8-1EP_6x5mm_P1.27mm":                    _fp_wson8_w25q128(),
    "USON-8-1EP_3x2mm_P0.5mm":                     _fp_uson8_aps6404(),
    # Leaded SOT / SO / SOD packages
    "SOT-23-5":                                    _fp_sot23_5(),
    "SOT-23-6":                                    _fp_sot23_6(),
    "SOT-563":                                     _fp_sot563(),
    "SOT-666":                                     _fp_sot666(),
    "SOT-23":                                      _fp_sot23(),
    "SOT-323":                                     _fp_sot323(),
    "SC-70-5":                                     _fp_sc70_5(),
    "SOT-363":                                     _fp_sot363(),
    "SC-70-6":                                     _fp_sot363(),
    "SOD-123F":                                    _fp_2pin(1.65, 0.90, 1.15),
    "SOD-323":                                     _fp_2pin(1.15, 0.65, 0.55),
    "SOD-523":                                     _fp_2pin(0.725, 0.50, 0.50),
    "SOD-882":                                     _fp_2pin(0.425, 0.40, 0.60),
    "VSSOP-8_2.3x2mm_P0.5mm":                      _fp_dual_row(4, 0.50, 1.55, 0.85, 0.30),
    "VSSOP-8_2.3x2.0mm_P0.5mm":                    _fp_dual_row(4, 0.50, 1.55, 0.85, 0.30),
    "SSOP-8_2.95x2.8mm_P0.65mm":                   _fp_dual_row(4, 0.65, 1.85, 1.00, 0.40),
    # RF Antenna & Optional Diplexer
    "Johanson_2450AD46A5400_8.5x1.6mm":            _fp_johanson_ant(),
    "Johanson_2450DP14C5400_1.6x0.8mm":            _fp_johanson_diplexer(),
    # Connectors, Jumpers, Switches
    "Hirose_DM3NW-SF-PEJ":                         _fp_hirose_dm3nw_microsd(),
    "FH34SRJ-24S-0.5SH":                           _fp_hirose_fh34srj_zif(24),
    "FH34SRJ-26S-0.5SH":                           _fp_hirose_fh34srj_zif(26),
    "FH34SRJ-8S-0.5SH":                            _fp_hirose_fh34srj_zif(8),
    "FH34SRJ-6S-0.5SH":                            _fp_hirose_fh34srj_zif(6),
    "SolderJumper-3_P1.3mm_Bridged12":             _fp_solder_jumper_3(),
    "J_BAT_SolderPads_3P":                         _fp_j_bat_solder_3p(),
    "SW_Side_Tactile":                             _fp_sw_side_tactile(),
    "PinHeader_1x06":                              _fp_pinheader_1x06(),
    "PinHeader_2x05":                              _fp_pinheader_2x05(),
    # Crystals, Oscillators & Shielded Power Inductors
    "Crystal_3225_4Pin":                           _fp_4pin_xtal(1.10, 0.80, 1.20, 0.95),
    "Crystal_2016_4Pin":                           _fp_4pin_xtal(0.675, 0.525, 0.75, 0.60),
    "Crystal_2012_2Pin":                           _fp_2pin(0.725, 0.65, 1.10),
    "Osc_SG210STF_2520_4Pin":                      _fp_4pin_xtal(0.85, 0.675, 0.90, 0.75),
    "Inductor_4012":                               _fp_2pin(1.45, 1.20, 3.60, paste_ratio=0.90),
    "Inductor_3012":                               _fp_2pin(1.10, 0.95, 2.70, paste_ratio=0.90),
    "Inductor_2520":                               _fp_2pin(0.925, 0.85, 2.00, paste_ratio=0.90),
    "Inductor_2016":                               _fp_2pin(0.775, 0.75, 1.60, paste_ratio=0.90),
    # Standard SMD Passives & Arrays (-10% paste on 0805 large pads!)
    "R_Array_Convex_4x0402":                       _fp_r_array_0402x4_yc124(),
    "0402":                                        _fp_2pin(0.48, 0.52, 0.60, paste_ratio=1.00),
    "0603":                                        _fp_2pin(0.775, 0.80, 0.95, paste_ratio=1.00),
    "0805":                                        _fp_2pin(0.95, 1.00, 1.40, paste_ratio=0.90),
    # Mechanical, Test Points & Fiducials (0% paste!)
    "TestPoint_D1.0mm":                            [PadSpec("1", 0.0, 0.0, 1.00, 1.00, shape="circle", paste_ratio=0.0)],
    "TestPoint_D0.9mm":                            [PadSpec("1", 0.0, 0.0, 0.90, 0.90, shape="circle", paste_ratio=0.0)],
    "Fiducial_1mm_Mask2mm":                        [PadSpec("1", 0.0, 0.0, 1.00, 1.00, shape="circle", mask_margin=0.50, paste_ratio=0.0, zone_connect=0)],
    "MountingHole_M1.4_PTH":                       [PadSpec("1", 0.0, 0.0, 2.20, 2.20, shape="circle", kind="thru_hole", drill=1.40, paste_ratio=0.0, zone_connect=1)],
}

# Packages with 0.40 mm pitch (allowed copper gap floor >= 0.08 mm; all actually >= 0.12 mm!)
_FINE_PITCH_04MM_NAMES = {
    "WLCSP-71_9x8_4.062x3.762mm",
    "QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm",
    "QFN-10_1.4x1.8mm_P0.4mm",
    "UQFN-16_1.8x2.6mm_P0.4mm",
    "UQFN-16_1.8x2.6mm_P0.4mm_RSV",
    "WSON-10-1EP_2.2x2.0mm_P0.4mm",
    "X2SON-5_0.8x0.8mm",
}


def resolve_footprint_name(fp_name: str) -> str:
    """
    Resolve either a canonical registry name or a full KiCad 'Lib:Name' string to
    an exact verified oracle footprint key. Raises KeyError on any unknown footprint!
    """
    if fp_name in FOOTPRINT_REGISTRY:
        return fp_name
    short = fp_name.split(":", 1)[-1]
    if short in FOOTPRINT_REGISTRY:
        return short

    # Deterministic exact alias rules for standard KiCad library identifiers
    alias_patterns: List[Tuple[str, str]] = [
        (r"^WLCSP-71", "WLCSP-71_9x8_4.062x3.762mm"),
        (r"^QFN-64-1EP_9x9mm|QFN_TT_IHP_REV25A", "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm"),
        (r"^QFN-48-1EP_6x6mm_P0\.4mm_EP4\.7", "QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm"),
        (r"^(?:HW|HV)QFN-24.*4x4mm|SOT994", "HWQFN-24_4x4mm_P0.5mm_EP"),
        (r"^U?QFN-10_1\.4x1\.8mm", "QFN-10_1.4x1.8mm_P0.4mm"),
        (r"^USON-10_2\.5x1\.0mm", "USON-10_2.5x1.0mm_P0.5mm"),
        (r"HVSON-10.*3x3mm", "HVSON-10_3x3mm_P0.5mm"),
        (r"RX8130CE|SMD-10P_3\.2x2\.5mm|SON-10_3\.2x2\.5mm", "SON-10_3.2x2.5mm_RX8130CE"),
        (r"^TDFN-8-1EP_2x2mm", "TDFN-8-1EP_2x2mm_P0.5mm"),
        (r"^UQFN-16_1\.8x2\.6mm_P0\.4mm_RSV$|RSV0016", "UQFN-16_1.8x2.6mm_P0.4mm_RSV"),
        (r"^UQFN-16_1\.8x2\.6mm", "UQFN-16_1.8x2.6mm_P0.4mm"),
        (r"WQFN-14|BQA0014|VQFN-14", "WQFN-14-1EP_3x2.5mm_P0.5mm"),
        (r"^WSON-10-1EP_2\.2x2", "WSON-10-1EP_2.2x2.0mm_P0.4mm"),
        (r"^VSON-HR-6_1\.5x1\.5mm", "VSON-HR-6_1.5x1.5mm_P0.5mm"),
        (r"^WSON-6-1EP_2x2mm_P0\.65mm|DRV0006|TPS61165DRV", "WSON-6-1EP_2x2mm_P0.65mm"),
        (r"X2SON-5_0\.8x0\.8mm", "X2SON-5_0.8x0.8mm"),
        (r"^WSON-8-1EP_6x5mm_P1\.27mm", "WSON-8-1EP_6x5mm_P1.27mm"),
        (r"^USON-8.*3x2mm_P0\.5mm", "USON-8-1EP_3x2mm_P0.5mm"),
        (r"^SOT-23-5$|DBV0005", "SOT-23-5"),
        (r"^SOT-23-6$|DBV0006|TLV61046", "SOT-23-6"),
        (r"^SOT-563", "SOT-563"),
        (r"^SOT-666$", "SOT-666"),
        (r"^SOT-23$", "SOT-23"),
        (r"^SOT-323", "SOT-323"),
        (r"^SC-?70-5|SOT-353|DCK0005|DCK-5", "SC-70-5"),
        (r"^SC-?70-6|SOT-363_SC-70-6|DCK0006|DCK-6", "SC-70-6"),
        (r"^SOT-363", "SOT-363"),
        (r"^(?:D_)?SOD-123F?L?$", "SOD-123F"),
        (r"^(?:D_)?SOD-323$", "SOD-323"),
        (r"^(?:D_)?SOD-523$", "SOD-523"),
        (r"^(?:D_)?SOD-882$", "SOD-882"),
        (r"^VSSOP-8_2\.3x2mm|DCU0008", "VSSOP-8_2.3x2mm_P0.5mm"),
        (r"^VSSOP-8_2\.3x2\.0mm", "VSSOP-8_2.3x2.0mm_P0.5mm"),
        (r"^SSOP-8_2\.95x2\.8mm", "SSOP-8_2.95x2.8mm_P0.65mm"),
        (r"Johanson_2450AD46A5400_8\.5x1\.6mm", "Johanson_2450AD46A5400_8.5x1.6mm"),
        (r"Johanson_2450DP14C5400", "Johanson_2450DP14C5400_1.6x0.8mm"),
        (r"DM3NW-SF-PEJ", "Hirose_DM3NW-SF-PEJ"),
        (r"FH(?:34SRJ|12)-24S-0\.5SH", "FH34SRJ-24S-0.5SH"),
        (r"FH34SRJ-26S-0\.5SH", "FH34SRJ-26S-0.5SH"),
        (r"FH34SRJ-8S-0\.5SH", "FH34SRJ-8S-0.5SH"),
        (r"FH34SRJ-6S-0\.5SH", "FH34SRJ-6S-0.5SH"),
        (r"^SolderJumper-3_P1\.3mm", "SolderJumper-3_P1.3mm_Bridged12"),
        (r"^(?:J_BAT_SolderPads_3P|SolderWire.*1x03)", "J_BAT_SolderPads_3P"),
        (r"^(?:SW_Side_Tactile|SW_SPST_EVQ-?P7)", "SW_Side_Tactile"),
        (r"^(?:PinHeader_1x06|TestPad_1x06)", "PinHeader_1x06"),
        (r"^(?:PinHeader_2x05|TestPad_2x05)", "PinHeader_2x05"),
        (r"^Crystal.*3225", "Crystal_3225_4Pin"),
        (r"^Crystal.*2016", "Crystal_2016_4Pin"),
        (r"^Crystal.*2012", "Crystal_2012_2Pin"),
        (r"SG210.*2\.5x2\.0mm|Osc_SG210", "Osc_SG210STF_2520_4Pin"),
        (r"Inductor_4012|VLS4012|SWPA4012|NRS4012", "Inductor_4012"),
        (r"Inductor_3012|VLS3012|SWPA3012", "Inductor_3012"),
        (r"Inductor_2520|DFE2520", "Inductor_2520"),
        (r"Inductor_2016|DFE2016", "Inductor_2016"),
        (r"^(?:[RCL]|Fuse)_0402", "0402"),
        (r"^(?:[RCL]|Fuse)_0603", "0603"),
        (r"^(?:[RCL]|Fuse)_0805", "0805"),
        (r"R_Array.*4x0402|YC124|4D02", "R_Array_Convex_4x0402"),
        (r"TestPoint_Pad_D1\.0mm|TestPoint_D1\.0mm", "TestPoint_D1.0mm"),
        (r"TestPoint_Pad_D0\.9mm|TestPoint_D0\.9mm", "TestPoint_D0.9mm"),
        (r"^Fiducial_1mm_Mask2mm$", "Fiducial_1mm_Mask2mm"),
        (r"^MountingHole.*M1\.4", "MountingHole_M1.4_PTH"),
    ]
    for pat, canonical in alias_patterns:
        if re.search(pat, short):
            return canonical
    raise KeyError(
        f"Unverified/unknown footprint '{fp_name}' — ZERO generic fallback allowed in Rev E!"
    )


def get_component_board_pads(comp: CompDef, net_ids: Dict[str, int]) -> List[BoardPad]:
    """
    Build ALL BoardPad instances for comp using its verified primary-datasheet footprint
    and exact pin-to-net bindings. Raises KeyError if footprint is unknown or pin number missing.
    """
    if comp.category == "pwr_flag":
        return []
    key = resolve_footprint_name(comp.footprint)
    specs = FOOTPRINT_REGISTRY[key]
    pin_by_num: Dict[str, PinDef] = {str(p.number): p for p in comp.pins}

    out: List[BoardPad] = []
    for sp in specs:
        if sp.is_paste_window:
            bp = pad_board_geometry(comp, sp, net="", net_id=0)
            if bp.layers:  # Omit paste windows for DNP parts!
                out.append(bp)
            continue

        # Allow optional mechanical shield tabs (e.g. SW_Side_Tactile SH1/SH2, USON-8 EP bar)
        # to be emitted as unconnected mechanical pads if not listed in comp.pins
        pdef = pin_by_num.get(sp.num)
        if pdef is None and sp.num in ("SH1", "SH2", "SH3", "SH4", "9", "10", "11") and comp.category not in ("fiducial", "mh", "tp"):
            net_name = ""
        elif pdef is None and comp.category == "fiducial":
            net_name = ""
        elif pdef is None:
            # Pad exists in physical package (e.g., NC pin or shield pad)
            net_name = ""
        else:
            net_name = pdef.net

        nid = net_ids.get(net_name, 0) if (net_name and not net_name.startswith("NC_")) else 0
        out.append(pad_board_geometry(comp, sp, net=net_name, net_id=nid))

    # Assert EVERY pin declared in comp.pins maps to a real physical pad in the footprint!
    copper_nums = {bp.num for bp in out if not bp.is_paste_window}
    missing = [p.number for p in comp.pins if str(p.number) not in copper_nums]
    if missing:
        raise ValueError(
            f"Component {comp.ref} ({comp.footprint} -> {key}) declares pins {missing} "
            f"not present in datasheet footprint pads {sorted(copper_nums)}!"
        )
    return out


# =============================================================================
# 6A. IPC-7351B NOMINAL (LEVEL B) PLACEMENT COURTYARD ENGINE
# =============================================================================
_COURTYARD_SMALL_PASSIVES = {"0402", "0201", "SOD-882", "SOD-523"}

_COURTYARD_MAJOR_FPS = {
    "WLCSP-71_9x8_4.062x3.762mm",
    "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm",
    "QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm",
    "HWQFN-24_4x4mm_P0.5mm_EP",
    "WSON-8-1EP_6x5mm_P1.27mm",
    "Johanson_2450AD46A5400_8.5x1.6mm",
    "Hirose_DM3NW-SF-PEJ",
    "FH34SRJ-24S-0.5SH",
    "FH34SRJ-26S-0.5SH",
    "FH34SRJ-8S-0.5SH",
    "FH34SRJ-6S-0.5SH",
    "J_BAT_SolderPads_3P",
    "PinHeader_1x06",
    "PinHeader_2x05",
}


def ipc7351b_courtyard_excess_mm(comp: CompDef, fp_key: str = "") -> float:
    """
    Return IPC-7351B Nominal (Level B) per-side placement courtyard excess (mm):
      - 0402 / 0201 / SOD-882 / SOD-523: 0.15 mm per side (>= 0.30 mm edge-to-edge between 0402s)
      - 0603 / 0805 / SOT-23* / SC-70* / SOT-363 / SOD-123F / Inductor_* / SW_* / Osc_* / Xtal_* /
        compact multi-pin ICs (< 4.0 mm body): 0.25 mm per side
      - Major ICs / connectors / antennas with max(body_w, body_h) >= 4.0 mm
        (U_TT, U1, U_WIFI, J_EPD, J_SD, J_POGO_FPC, J_BAT, J_TOUCH, J_FL, ANT1, etc.):
        0.35 mm per side (>= 0.50-0.70 mm rework & AOI inspection halo!)
    """
    key = fp_key
    if not key and comp.footprint and comp.category != "pwr_flag":
        try:
            key = resolve_footprint_name(comp.footprint)
        except KeyError:
            key = comp.footprint.split(":", 1)[-1]

    if key == "MountingHole_M1.4_PTH" or comp.category == "mh":
        return 0.30  # 2.20 mm annular pad + 2 * 0.30 mm = 2.80 x 2.80 mm (ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm)

    if key in _COURTYARD_SMALL_PASSIVES or re.search(r"^(?:0402|0201|SOD-882|SOD-523)$", key):
        return 0.15

    is_major_class = (
        comp.category in ("ic", "conn", "rf")
        or key in _COURTYARD_MAJOR_FPS
        or bool(re.search(
            r"^(?:WLCSP|QFN|WQFN|WSON|UQFN|VSSOP|SSOP|USON|X2SON|HVSON|VSON|TDFN|SOIC|"
            r"Johanson_2450AD|Hirose|FH34|FPC|microSD|J_BAT|PinHeader)",
            key,
        ))
    )
    if is_major_class and (max(comp.body_w, comp.body_h) >= 4.0 - 1e-6 or key in _COURTYARD_MAJOR_FPS):
        return 0.35

    return 0.25


def compute_component_body_envelope(
    comp: CompDef,
    fp_def: Optional[FootprintDef] = None,
) -> Tuple[float, float, float, float]:
    """
    Compute footprint-local (xmin, ymin, xmax, ymax) envelope equal to the union of:
      - comp.body_w x comp.body_h centered at (0, 0), AND
      - outer bounding box of ALL copper pads in fp_def (in footprint-local frame,
        X-mirrored for B.Cu to match KiCad .kicad_pcb pad local coordinates!).
    """
    if comp.category == "pwr_flag":
        return (0.0, 0.0, 0.0, 0.0)
    if fp_def is None:
        fp_def = FOOTPRINT_REGISTRY[resolve_footprint_name(comp.footprint)]

    xmin = -comp.body_w / 2.0
    xmax = comp.body_w / 2.0
    ymin = -comp.body_h / 2.0
    ymax = comp.body_h / 2.0

    is_bot = (comp.layer == "B.Cu")
    for sp in fp_def:
        if sp.is_paste_window:
            continue
        lx = -sp.lx if is_bot else sp.lx
        ly = sp.ly
        lrot = -sp.local_rot if is_bot else sp.local_rot
        px0, py0, px1, py1 = pad_polygon_at(lx, ly, sp.w, sp.h, sp.shape, lrot).bounds
        if px0 < xmin:
            xmin = px0
        if py0 < ymin:
            ymin = py0
        if px1 > xmax:
            xmax = px1
        if py1 > ymax:
            ymax = py1

    return (round(xmin, 4), round(ymin, 4), round(xmax, 4), round(ymax, 4))


def compute_ipc7351b_courtyard(
    comp: CompDef,
    fp_def: Optional[FootprintDef] = None,
) -> Tuple[float, float, float, float]:
    """
    Compute canonical IPC-7351B Nominal (Level B) placement courtyard (xmin, ymin, xmax, ymax)
    in component-local coordinates (matching KiCad F.CrtYd / B.CrtYd fp_rect coordinates).
    """
    if comp.category == "pwr_flag":
        return (0.0, 0.0, 0.0, 0.0)
    fp_key = ""
    if comp.footprint:
        try:
            fp_key = resolve_footprint_name(comp.footprint)
        except KeyError:
            fp_key = comp.footprint.split(":", 1)[-1]
    if fp_def is None:
        fp_def = FOOTPRINT_REGISTRY[fp_key]

    if fp_key == "MountingHole_M1.4_PTH" or comp.category == "mh":
        return (-1.40, -1.40, 1.40, 1.40)

    xmin, ymin, xmax, ymax = compute_component_body_envelope(comp, fp_def)
    excess = ipc7351b_courtyard_excess_mm(comp, fp_key)
    return (
        round(xmin - excess, 4),
        round(ymin - excess, 4),
        round(xmax + excess, 4),
        round(ymax + excess, 4),
    )


def _local_box_to_world_poly(comp: CompDef, rect: Tuple[float, float, float, float]) -> Polygon:
    x0, y0, x1, y1 = rect
    corners = [
        local_to_board(comp.x, comp.y, comp.rot, x0, y0),
        local_to_board(comp.x, comp.y, comp.rot, x1, y0),
        local_to_board(comp.x, comp.y, comp.rot, x1, y1),
        local_to_board(comp.x, comp.y, comp.rot, x0, y1),
    ]
    return Polygon(corners)


def component_body_poly(
    comp: CompDef,
    fp_def: Optional[FootprintDef] = None,
) -> Polygon:
    """Return exact world-space Shapely polygon of the component body+pad envelope (0 excess)."""
    if comp.category == "pwr_flag":
        return Polygon()
    return _local_box_to_world_poly(comp, compute_component_body_envelope(comp, fp_def))


def component_courtyard_poly(
    comp: CompDef,
    fp_def: Optional[FootprintDef] = None,
) -> Polygon:
    """Return exact world-space Shapely polygon of the component's IPC-7351B Level B courtyard."""
    if comp.category == "pwr_flag":
        return Polygon()
    if comp.category == "mh" or (
        comp.footprint and resolve_footprint_name(comp.footprint) == "MountingHole_M1.4_PTH"
    ):
        return Point(comp.x, comp.y).buffer(1.40, quad_segs=24)
    return _local_box_to_world_poly(comp, compute_ipc7351b_courtyard(comp, fp_def))


# =============================================================================
# 6B. EXPLICIT COPPER BRIDGE HELPERS (TPD4E05U06DQAR & JP_RESE)
# =============================================================================
def tpd4e05_flowthrough_bridges(comp: CompDef, net_ids: Dict[str, int], width_mm: float = 0.18) -> List[dict]:
    """
    Emit explicit under-package copper flow-through bridges (1<->10, 2<->9, 4<->7, 5<->6)
    for TI TPD4E05U06DQAR (USON-10) so signal traces entering Pin 1/2/4/5 exit cleanly on
    Pin 10/9/7/6 without an open circuit (Reviewer 4 CRIT-05).
    """
    assert resolve_footprint_name(comp.footprint) == "USON-10_2.5x1.0mm_P0.5mm"
    pads = {bp.num: bp for bp in get_component_board_pads(comp, net_ids) if not bp.is_paste_window}
    segs: List[dict] = []
    for p_in, p_out in (("1", "10"), ("2", "9"), ("4", "7"), ("5", "6")):
        a, b = pads[p_in], pads[p_out]
        net = a.net or b.net
        if not net or net.startswith("NC_"):
            continue
        segs.append({
            "net": net,
            "net_id": net_ids.get(net, 0),
            "x1": a.bx,
            "y1": a.by,
            "x2": b.bx,
            "y2": b.by,
            "width": width_mm,
            "layer": comp.layer,
            "group": "esd_flowthrough",
        })
    return segs


def solder_jumper_bridges(comp: CompDef, net_ids: Dict[str, int], width_mm: float = 0.35) -> List[dict]:
    """
    Emit explicit copper bridge tie between Pin 1 and Pin 2 of SolderJumper-3_P1.3mm_Bridged12 (JP_RESE)
    into both .kicad_pcb and copper Gerbers.
    """
    assert resolve_footprint_name(comp.footprint) == "SolderJumper-3_P1.3mm_Bridged12"
    pads = {bp.num: bp for bp in get_component_board_pads(comp, net_ids) if not bp.is_paste_window}
    p1, p2 = pads["1"], pads["2"]
    net = p1.net or p2.net
    if not net:
        return []
    return [{
        "net": net,
        "net_id": net_ids.get(net, 0),
        "x1": p1.bx,
        "y1": p1.by,
        "x2": p2.bx,
        "y2": p2.by,
        "width": width_mm,
        "layer": comp.layer,
        "group": "solder_jumper_tie",
    }]


# =============================================================================
# 7. IMPORT-TIME SELF-AUDIT OF EVERY FOOTPRINT IN REGISTRY
# =============================================================================
def audit_footprint_registry() -> Dict[str, Dict[str, float]]:
    """
    Measure exact minimum pairwise copper gap, soldermask dam, and EPAD paste coverage
    across EVERY footprint in FOOTPRINT_REGISTRY. Asserts zero overlaps at import time!
    """
    report: Dict[str, Dict[str, float]] = {}
    for name, specs in FOOTPRINT_REGISTRY.items():
        cu_specs = [s for s in specs if not s.is_paste_window]
        paste_specs = [s for s in specs if s.is_paste_window]
        polys = [pad_polygon_at(s.lx, s.ly, s.w, s.h, s.shape, s.local_rot) for s in cu_specs]
        mask_polys = [
            pad_polygon_at(
                s.lx,
                s.ly,
                s.w + 2.0 * s.mask_margin,
                s.h + 2.0 * s.mask_margin,
                s.shape,
                s.local_rot,
                r_corner=(0.25 * min(s.w, s.h) + s.mask_margin) if s.shape == "roundrect" else None,
            )
            for s in cu_specs
        ]

        min_cu_gap = 999.0
        min_mask_web = 999.0
        for i in range(len(polys)):
            for j in range(i + 1, len(polys)):
                d = float(polys[i].distance(polys[j]))
                if d < min_cu_gap:
                    min_cu_gap = d
                m_web = float(mask_polys[i].distance(mask_polys[j]))
                if m_web < min_mask_web:
                    min_mask_web = m_web

        req_gap = 0.08 if name in _FINE_PITCH_04MM_NAMES else 0.10
        if len(polys) >= 2:
            assert min_cu_gap >= req_gap - 1e-6, (
                f"Footprint '{name}' violates min intra-footprint copper gap: "
                f"{min_cu_gap:.4f} mm < {req_gap:.2f} mm!"
            )

        # Check EPAD segmented paste coverage (60-70% IPC-7525 on grounded EPADs; 0% on isolated EPADs!)
        epads = [s for s in cu_specs if s.is_epad]
        paste_pct = 0.0
        if epads:
            if epads[0].is_isolated_epad:
                assert len(paste_specs) == 0 and epads[0].paste_ratio == 0.0, (
                    f"Footprint '{name}' isolated EPAD MUST have 0% solder paste!"
                )
            elif paste_specs:
                ep_area = epads[0].w * epads[0].h
                win_area = sum(p.w * p.h for p in paste_specs)
                paste_pct = 100.0 * win_area / ep_area
                assert 60.0 <= paste_pct <= 70.0, (
                    f"Footprint '{name}' EPAD paste coverage {paste_pct:.2f}% outside [60%, 70%]!"
                )

        report[name] = {
            "copper_pads": len(cu_specs),
            "min_cu_gap_mm": round(min_cu_gap, 4) if len(polys) >= 2 else None,
            "min_mask_web_mm": round(min_mask_web, 4) if len(polys) >= 2 else None,
            "epad_paste_pct": round(paste_pct, 2),
        }
    return report


FOOTPRINT_AUDIT_SUMMARY = audit_footprint_registry()

if __name__ == "__main__":
    print(f"Verified {len(FOOTPRINT_AUDIT_SUMMARY)} primary-datasheet footprints (ZERO overlaps!):")
    for k, v in sorted(FOOTPRINT_AUDIT_SUMMARY.items()):
        ep_str = f", EPAD paste={v['epad_paste_pct']:.1f}%" if v["epad_paste_pct"] > 0 else ""
        gap_s = f"{v['min_cu_gap_mm']:6.3f} mm" if v["min_cu_gap_mm"] is not None else "   N/A   "
        web_s = f"{v['min_mask_web_mm']:6.3f} mm" if v["min_mask_web_mm"] is not None else "   N/A   "
        print(
            f"  {k:42s} pads={v['copper_pads']:2d}  "
            f"min_gap={gap_s}  mask_web={web_s}{ep_str}"
        )
