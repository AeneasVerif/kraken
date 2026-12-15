#!/usr/bin/env python3
"""SiGeLink-Ultra 4-Site OpenMPW Combo Die COB Mezzanine —
Exact KiCad 8 CCW Geometry, Post-Route Optimizer, Silkscreen Placer & Strict DRC (Rev 2.1).

Cohesive companion module imported by `eval_pcb/gen_combo_pcb_layout.py` so every
Python module stays strictly <= 102,400 B (100 KiB).

Implements R1/R2/R3 review closures:
  - Exact KiCad 8 `trigo.cpp` CCW coordinate rotation on +Y-down canvas:
      rx = lx * cos(r) + ly * sin(r); ry = -lx * sin(r) + ly * cos(r)
  - Independent raw `.kicad_pcb` text re-parser (`verify_raw_kicad8_ccw_reparse`) verifying
    pad global angles, zero off-board pads, zero shorts, zero opens, and J20 right-handed
    chirality det(p2-p1, p3-p1) > 0 directly from the emitted KiCad 8 file on disk.
  - Strict textbook KiCad 8 syntax verification (100% footprints carry attr/uuid/Reference/
    Value/F.CrtYd, quoted layers, (stroke(width ...)(type solid)), F.Cu CPWG GND pour +
    full w + 0.50 mm RF F.Mask strips, IPC-7351B U20/U21/U22 footprints, C22/C52 & C24/C53
    <= 10.0 mm decap proximity, SHA-256 digest of .kicad_pcb).

Zero hardcoded user paths or raw UUID literals.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import re
import uuid
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

NS_PCB = uuid.uuid5(uuid.NAMESPACE_DNS, "sigelink-ultra.combo-adapter.pcb.v2")

BOARD_W = 75.0
BOARD_H = 65.0
MAX_PCB_BYTES = 102400
ALL_CU_LAYERS = ("F.Cu", "In1.Cu", "In2.Cu", "B.Cu")

# Locked PCB-SIM-3 openEMS RF geometries (Rogers RO4350B h=254 um, er=3.66, 35 um Cu)
RF_SE_W = 0.483       # 50 Ohm CPWG strip width (mm)
RF_DIFF_W = 0.365     # 100 Ohm diff CPWG trace width (mm)
RF_DIFF_S = 0.250     # 100 Ohm diff CPWG intra-pair gap (mm)
RF_DIFF_PITCH = RF_DIFF_W + RF_DIFF_S  # 0.615 mm center-to-center
RF_VIA_PITCH = 0.800  # Coplanar GND via fence pitch (mm)
CPWG_GND_GAP = 0.200  # Coplanar F.Cu GND pour clearance (mm)

DC_ANTIPAD_L = 0.750  # Optimized 0402 ATC 550L L2 antipad length along trace (mm)
DC_ANTIPAD_W = 0.650  # Optimized 0402 ATC 550L L2 antipad width across trace (mm)
K_ANTIPAD_L = 0.250   # Optimized 2.92 mm K-launch L2 antipad depth from edge (mm)
K_ANTIPAD_W = 0.500   # Optimized 2.92 mm K-launch L2 antipad width (mm)

VIA_DRILL = 0.200
VIA_DIA = 0.450
MIN_TRACE_W = 0.127
MIN_CLEARANCE = 0.127
MIN_EDGE_CLEAR = 0.300
MIN_MLCC_STRESS_CLEAR = 3.000
SIG_TRACE_W = 0.200
PWR_TRACE_W = 0.250

# U23 COB bare die center and Site 4 South/East RF probe keepout box (>= 12 mm clearance)
U23_CX, U23_CY = 48.0, 38.0
PROBE_KEEPOUT_POLY = [
    (36.0, 26.0), (70.0, 26.0), (70.0, 60.0), (36.0, 60.0),
]
TALL_HEIGHT_THRESH_MM = 1.0
PROBE_MIN_CLEAR_MM = 12.0

RF_NETS = {
    "PAD_TXP", "PAD_TXN", "S3_TX_K_P", "S3_TX_K_N",
    "PAD_RXP", "PAD_RXN", "S3_RX_K_P", "S3_RX_K_N", "PCB_K_THRU",
}

# Asymmetric global fiducials (3x Top F.Cu, 3x Bottom B.Cu): 1.0 mm pad, 2.0 mm mask, 3.0 mm Cu keepout
FIDUCIAL_SPECS: List[Tuple[str, str, float, float]] = [
    ("FID1", "F.Cu",  3.5, 11.0),
    ("FID2", "F.Cu", 71.5, 11.0),
    ("FID3", "F.Cu", 22.0, 61.5),
    ("FID4", "B.Cu",  3.5, 14.5),
    ("FID5", "B.Cu", 71.5, 14.5),
    ("FID6", "B.Cu", 26.0, 61.5),
]

# Non-overlapping copper layer-number stackup markers along South edge (clear of FID6 & J21!)
LAYER_MARKERS: List[Tuple[str, str, float, float, bool]] = [
    ("L1", "F.Cu",   30.0, 63.0, False),
    ("L2", "In1.Cu", 32.6, 63.0, False),
    ("L3", "In2.Cu", 35.2, 63.0, False),
    ("L4", "B.Cu",   37.8, 63.0, True),
]

# Dedicated drill-free silkscreen traceability zone (South-West terrace)
SILK_TITLE_TEXT = "SiGeLink-Ultra Combo v2.1 2026-12"
SILK_TITLE_POS = (21.5, 53.8)
SILK_SN_LBL_POS = (11.5, 56.2)
SILK_SN_BOX = (14.0, 55.2, 31.0, 57.2)  # x1, y1, x2, y2
BSILK_TEXT = "SiGeLink-Ultra Combo v2.1 2026-12 | RO4350B 4L"
BSILK_POS = (21.5, 55.2)
SILK_PROBE_TEXT = "SITE 4 RF PROBE KEEPOUT (>=12mm SE)"
SILK_PROBE_POS = (52.5, 27.6)


def det_uuid(tag: str) -> str:
    return str(uuid.uuid5(NS_PCB, tag))


@dataclass
class PadObj:
    ref: str
    num: str
    net: str
    kind: str       # "smd", "thru_hole", or "np_thru_hole"
    shape: str      # "rect" or "circle"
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
    edge_launch: bool = False
    paste: bool = True
    mask_margin: float = 0.0
    paste_ratio: float = 0.0
    solid_zone: bool = False
    teardrop: bool = False


@dataclass
class FootprintObj:
    ref: str
    value: str
    mpn: str
    fp_name: str
    cx: float
    cy: float
    rot: float
    height_mm: float
    body_w: float
    body_h: float
    pads: List[PadObj]
    side: str = "F.Cu"
    board_only: bool = False
    pin1_dot: Optional[Tuple[float, float]] = None
    ref_silk_pos: Optional[Tuple[float, float]] = None
    ref_silk_visible: bool = True
    segmented_paste: List[Tuple[float, float, float, float]] = field(default_factory=list)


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


@dataclass
class AntipadObj:
    name: str
    ref: str
    cx: float
    cy: float
    wx: float
    wy: float


def _rot_pt(lx: float, ly: float, deg: float) -> Tuple[float, float]:
    """Exact KiCad 8 `trigo.cpp` CCW rotation on +X-right, +Y-down PCB canvas."""
    r = math.radians(deg)
    c, s = math.cos(r), math.sin(r)
    return lx * c + ly * s, -lx * s + ly * c


def _inv_rot_pt(dx: float, dy: float, deg: float) -> Tuple[float, float]:
    """Exact inverse of KiCad 8 CCW rotation (maps global delta -> footprint-local)."""
    return _rot_pt(dx, dy, -deg)


# ---------------------------------------------------------------------------
# Exact 2D Euclidean Geometry Helpers
# ---------------------------------------------------------------------------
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
    d1 = _ccw(x3, y3, x4, y4, x1, y1)
    d2 = _ccw(x3, y3, x4, y4, x2, y2)
    d3 = _ccw(x1, y1, x2, y2, x3, y3)
    d4 = _ccw(x1, y1, x2, y2, x4, y4)
    if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)):
        return True
    for d, (px, py, ax, ay, bx, by) in [
        (d1, (x1, y1, x3, y3, x4, y4)),
        (d2, (x2, y2, x3, y3, x4, y4)),
        (d3, (x3, y3, x1, y1, x2, y2)),
        (d4, (x4, y4, x1, y1, x2, y2)),
    ]:
        if abs(d) <= 1e-12 and (min(ax, bx) - 1e-9 <= px <= max(ax, bx) + 1e-9) and (min(ay, by) - 1e-9 <= py <= max(ay, by) + 1e-9):
            return True
    return False


def _seg_seg_dist(x1: float, y1: float, x2: float, y2: float,
                  x3: float, y3: float, x4: float, y4: float) -> float:
    if _segs_intersect(x1, y1, x2, y2, x3, y3, x4, y4):
        return 0.0
    return min(
        _pt_seg_dist(x1, y1, x3, y3, x4, y4),
        _pt_seg_dist(x2, y2, x3, y3, x4, y4),
        _pt_seg_dist(x3, y3, x1, y1, x2, y2),
        _pt_seg_dist(x4, y4, x1, y1, x2, y2),
    )


def _seg_rect_dist(x1: float, y1: float, x2: float, y2: float,
                   cx: float, cy: float, sx: float, sy: float) -> float:
    rx1, rx2 = cx - sx / 2.0, cx + sx / 2.0
    ry1, ry2 = cy - sy / 2.0, cy + sy / 2.0
    for px, py in ((x1, y1), (x2, y2)):
        if rx1 <= px <= rx2 and ry1 <= py <= ry2:
            return 0.0
    edges = [
        (rx1, ry1, rx2, ry1), (rx2, ry1, rx2, ry2),
        (rx2, ry2, rx1, ry2), (rx1, ry2, rx1, ry1),
    ]
    return min(_seg_seg_dist(x1, y1, x2, y2, ex1, ey1, ex2, ey2) for ex1, ey1, ex2, ey2 in edges)


def _pad_pad_clear(p1: PadObj, p2: PadObj) -> float:
    if p1.shape == "circle" and p2.shape == "circle":
        return math.hypot(p1.gx - p2.gx, p1.gy - p2.gy) - (p1.sx + p2.sx) / 2.0
    if p1.shape == "circle":
        dx = max(0.0, abs(p1.gx - p2.gx) - p2.sx / 2.0)
        dy = max(0.0, abs(p1.gy - p2.gy) - p2.sy / 2.0)
        return math.hypot(dx, dy) - p1.sx / 2.0
    if p2.shape == "circle":
        dx = max(0.0, abs(p2.gx - p1.gx) - p1.sx / 2.0)
        dy = max(0.0, abs(p2.gy - p1.gy) - p1.sy / 2.0)
        return math.hypot(dx, dy) - p2.sx / 2.0
    dx = max(0.0, abs(p1.gx - p2.gx) - (p1.sx + p2.sx) / 2.0)
    dy = max(0.0, abs(p1.gy - p2.gy) - (p1.sy + p2.sy) / 2.0)
    return math.hypot(dx, dy)


def _pad_circle_clear(p: PadObj, cx: float, cy: float, r: float) -> float:
    if p.shape == "circle":
        return math.hypot(p.gx - cx, p.gy - cy) - (p.sx / 2.0 + r)
    dx = max(0.0, abs(cx - p.gx) - p.sx / 2.0)
    dy = max(0.0, abs(cy - p.gy) - p.sy / 2.0)
    return math.hypot(dx, dy) - r


# ---------------------------------------------------------------------------
# Topology-Safe Exact Euclidean Post-Route Optimizer
# ---------------------------------------------------------------------------
def merge_collinear_segs(raw_segs: List[SegObj]) -> List[SegObj]:
    h_grp: Dict[Tuple[str, str, float, float], List[Tuple[float, float, str]]] = defaultdict(list)
    v_grp: Dict[Tuple[str, str, float, float], List[Tuple[float, float, str]]] = defaultdict(list)
    kept: List[SegObj] = []
    for s in raw_segs:
        if s.tag.startswith("rf_"):
            kept.append(s)
        elif abs(s.y1 - s.y2) < 1e-6:
            h_grp[(s.net, s.layer, round(s.width, 4), round(s.y1, 4))].append((min(s.x1, s.x2), max(s.x1, s.x2), s.tag))
        elif abs(s.x1 - s.x2) < 1e-6:
            v_grp[(s.net, s.layer, round(s.width, 4), round(s.x1, 4))].append((min(s.y1, s.y2), max(s.y1, s.y2), s.tag))
        else:
            kept.append(s)
    for (net, lay, w, y), ivs in h_grp.items():
        ivs.sort()
        c0, c1, tag = ivs[0]
        for a, b, t in ivs[1:]:
            if a <= c1 + 1e-5:
                c1 = max(c1, b)
            else:
                kept.append(SegObj(net, lay, c0, y, c1, y, w, tag))
                c0, c1, tag = a, b, t
        kept.append(SegObj(net, lay, c0, y, c1, y, w, tag))
    for (net, lay, w, x), ivs in v_grp.items():
        ivs.sort()
        c0, c1, tag = ivs[0]
        for a, b, t in ivs[1:]:
            if a <= c1 + 1e-5:
                c1 = max(c1, b)
            else:
                kept.append(SegObj(net, lay, x, c0, x, c1, w, tag))
                c0, c1, tag = a, b, t
        kept.append(SegObj(net, lay, x, c0, x, c1, w, tag))
    return kept


def optimize_routed_netlist(
    fps: List[FootprintObj],
    segs: List[SegObj],
    vias: List[ViaObj],
) -> Tuple[List[SegObj], List[ViaObj]]:
    """Collapse redundant A* bends & layer-switch vias while preserving 100% topology & >=0.16 mm clearance."""
    mh_fps = [fp for fp in fps if fp.ref.startswith("MH")]
    fid_fps = [fp for fp in fps if fp.ref.startswith("FID")]
    th_pads = [p for fp in fps for p in fp.pads if p.kind == "thru_hole"]
    smd_pads = [p for fp in fps for p in fp.pads if p.kind == "smd" and p.layers == ("F.Cu",)]
    pads_by_net: Dict[str, List[PadObj]] = defaultdict(list)
    for fp in fps:
        for p in fp.pads:
            if p.net:
                pads_by_net[p.net].append(p)

    def _pt_k(x: float, y: float) -> Tuple[int, int]:
        return (int(round(x * 1000)), int(round(y * 1000)))

    def _seg_clear_strict(layer: str, net: str, x1: float, y1: float, x2: float, y2: float,
                          w: float, cur_segs: List[SegObj], cur_vias: List[ViaObj]) -> bool:
        hw = w / 2.0
        if min(x1, x2) < 0.6 or max(x1, x2) > BOARD_W - 0.6 or min(y1, y2) < 0.6 or max(y1, y2) > BOARD_H - 0.6:
            return False
        for mh in mh_fps:
            if _pt_seg_dist(mh.cx, mh.cy, x1, y1, x2, y2) < (3.25 + hw + 0.16):
                return False
        for _lbl, mlay, mx, my, _mir in LAYER_MARKERS:
            if mlay == layer and _pt_seg_dist(mx, my, x1, y1, x2, y2) < (1.20 + hw):
                return False
        if layer == "B.Cu":
            for fid in fid_fps:
                if fid.side == "B.Cu" and _pt_seg_dist(fid.cx, fid.cy, x1, y1, x2, y2) < (1.50 + hw + 0.16):
                    return False
        if layer == "F.Cu":
            for fid in fid_fps:
                if fid.side == "F.Cu" and _pt_seg_dist(fid.cx, fid.cy, x1, y1, x2, y2) < (1.50 + hw + 0.16):
                    return False
            for sp in smd_pads:
                if sp.net != net and _seg_rect_dist(x1, y1, x2, y2, sp.gx, sp.gy, sp.sx, sp.sy) < (hw + 0.16):
                    return False
        for sg in cur_segs:
            if sg.layer == layer and sg.net != net:
                if _seg_seg_dist(x1, y1, x2, y2, sg.x1, sg.y1, sg.x2, sg.y2) < (hw + sg.width / 2.0 + 0.16):
                    return False
        for v in cur_vias:
            if v.net != net and _pt_seg_dist(v.x, v.y, x1, y1, x2, y2) < (hw + v.dia / 2.0 + 0.16):
                return False
        for tp in th_pads:
            if tp.net != net and _pt_seg_dist(tp.gx, tp.gy, x1, y1, x2, y2) < (hw + max(tp.sx, tp.sy) / 2.0 + 0.16):
                return False
        return True

    def _has_via_or_th(net: str, x: float, y: float, cur_vias: List[ViaObj]) -> bool:
        return (
            any(v.net == net and math.hypot(v.x - x, v.y - y) < 0.08 for v in cur_vias)
            or any(tp.net == net and math.hypot(tp.gx - x, tp.gy - y) < 0.50 for tp in th_pads)
        )

    def _elbow_candidates(ax: float, ay: float, bx: float, by: float) -> List[Tuple[float, float]]:
        elbows: List[Tuple[float, float]] = [(round(bx, 2), round(ay, 2)), (round(ax, 2), round(by, 2))]
        dx, dy = bx - ax, by - ay
        adx, ady = abs(dx), abs(dy)
        if adx > 0.2 and ady > 0.2:
            if ady >= adx:
                sy = 1.0 if dy > 0 else -1.0
                elbows.append((round(ax, 2), round(by - sy * adx, 2)))
                elbows.append((round(bx, 2), round(ay + sy * adx, 2)))
            else:
                sx = 1.0 if dx > 0 else -1.0
                elbows.append((round(bx - sx * ady, 2), round(ay, 2)))
                elbows.append((round(ax + sx * ady, 2), round(by, 2)))
        return elbows

    def _net_stays_connected(net: str, net_segs: List[SegObj], net_vias: List[ViaObj]) -> bool:
        npads = pads_by_net.get(net, [])
        P, S, V = len(npads), len(net_segs), len(net_vias)
        if P < 2:
            return True
        par = list(range(P + S + V))
        def _f(a: int) -> int:
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a
        def _u(a: int, b: int) -> None:
            ra, rb = _f(a), _f(b)
            if ra != rb:
                par[ra] = rb
        for pi_i, pp in enumerate(npads):
            for si_i, ss in enumerate(net_segs):
                if ss.layer in pp.layers and _seg_rect_dist(ss.x1, ss.y1, ss.x2, ss.y2, pp.gx, pp.gy, pp.sx, pp.sy) <= ss.width / 2.0 + 0.05:
                    _u(pi_i, P + si_i)
            for vi_i, vv in enumerate(net_vias):
                if _pad_circle_clear(pp, vv.x, vv.y, vv.dia / 2.0) <= 0.05:
                    _u(pi_i, P + S + vi_i)
        for si_i in range(S):
            ss = net_segs[si_i]
            for sj_i in range(si_i + 1, S):
                st = net_segs[sj_i]
                if ss.layer == st.layer and _seg_seg_dist(ss.x1, ss.y1, ss.x2, ss.y2, st.x1, st.y1, st.x2, st.y2) <= (ss.width + st.width) / 2.0 + 0.05:
                    _u(P + si_i, P + sj_i)
            for vi_i, vv in enumerate(net_vias):
                if _pt_seg_dist(vv.x, vv.y, ss.x1, ss.y1, ss.x2, ss.y2) <= (ss.width / 2.0 + vv.dia / 2.0 + 0.05):
                    _u(P + si_i, P + S + vi_i)
        return len({_f(i) for i in range(P)}) == 1

    for _pass in range(5):
        changed = False
        # 6a. Same-layer line-of-sight string-pulling on In2.Cu & B.Cu
        for layer in ("In2.Cu", "B.Cu"):
            other_segs = [s for s in segs if s.layer != layer]
            lay_segs = [s for s in segs if s.layer == layer]
            by_net: Dict[str, List[SegObj]] = defaultdict(list)
            for s in lay_segs:
                by_net[s.net].append(s)
            new_lay_segs: List[SegObj] = []
            for net, ns in by_net.items():
                if net in RF_NETS or net == "GND" or len(ns) < 2:
                    new_lay_segs.extend(ns)
                    continue
                tw = ns[0].width
                adj: Dict[Tuple[int, int], List[Tuple[Tuple[int, int], int]]] = defaultdict(list)
                coords: Dict[Tuple[int, int], Tuple[float, float]] = {}
                for idx_s, s in enumerate(ns):
                    ka, kb = _pt_k(s.x1, s.y1), _pt_k(s.x2, s.y2)
                    coords[ka] = (s.x1, s.y1)
                    coords[kb] = (s.x2, s.y2)
                    adj[ka].append((kb, idx_s))
                    adj[kb].append((ka, idx_s))
                pinned: Set[Tuple[int, int]] = set()
                for k, (x, y) in coords.items():
                    touches_mid = any(
                        _pt_k(s.x1, s.y1) != k and _pt_k(s.x2, s.y2) != k
                        and _pt_seg_dist(x, y, s.x1, s.y1, s.x2, s.y2) < 0.12
                        for s in ns
                    )
                    if len(adj[k]) != 2 or touches_mid or _has_via_or_th(net, x, y, vias):
                        pinned.add(k)
                used_e: Set[int] = set()
                net_kept: List[SegObj] = []
                for start_k in list(pinned):
                    for nxt_k, e_idx in adj[start_k]:
                        if e_idx in used_e:
                            continue
                        chain_k = [start_k, nxt_k]
                        used_e.add(e_idx)
                        cur_k = nxt_k
                        while cur_k not in pinned:
                            stepped = False
                            for nb_k, ne_idx in adj[cur_k]:
                                if ne_idx not in used_e:
                                    used_e.add(ne_idx)
                                    chain_k.append(nb_k)
                                    cur_k = nb_k
                                    stepped = True
                                    break
                            if not stepped:
                                break
                        if len(chain_k) <= 2:
                            x1, y1 = coords[chain_k[0]]
                            x2, y2 = coords[chain_k[1]]
                            net_kept.append(SegObj(net, layer, x1, y1, x2, y2, tw, "opt"))
                        else:
                            cur_all = other_segs + new_lay_segs + [s for n2, l2 in by_net.items() if n2 != net for s in l2]
                            i = 0
                            while i < len(chain_k) - 1:
                                best_j = i + 1
                                xi, yi = coords[chain_k[i]]
                                for j in range(len(chain_k) - 1, i + 1, -1):
                                    xj, yj = coords[chain_k[j]]
                                    skips_node = False
                                    for m_i in range(i, j):
                                        xa, ya = coords[chain_k[m_i]]
                                        xb, yb = coords[chain_k[m_i + 1]]
                                        if any(v.net == net and _pt_seg_dist(v.x, v.y, xa, ya, xb, yb) < 0.25 and _pt_seg_dist(v.x, v.y, xi, yi, xj, yj) > 0.15 for v in vias):
                                            skips_node = True
                                            break
                                        if any(tp.net == net and _pt_seg_dist(tp.gx, tp.gy, xa, ya, xb, yb) < 0.55 and _pt_seg_dist(tp.gx, tp.gy, xi, yi, xj, yj) > 0.45 for tp in th_pads):
                                            skips_node = True
                                            break
                                    if not skips_node and _seg_clear_strict(layer, net, xi, yi, xj, yj, tw, cur_all, vias):
                                        best_j = j
                                        changed = True
                                        break
                                xj, yj = coords[chain_k[best_j]]
                                net_kept.append(SegObj(net, layer, xi, yi, xj, yj, tw, "opt"))
                                i = best_j
                for idx_s, s in enumerate(ns):
                    if idx_s not in used_e:
                        net_kept.append(s)
                if _net_stays_connected(net, [s for s in other_segs if s.net == net] + net_kept, [v for v in vias if v.net == net]):
                    new_lay_segs.extend(net_kept)
                else:
                    new_lay_segs.extend(ns)
            segs = other_segs + new_lay_segs

        # 6b. Topology-safe single A* via pruning
        kept_vias: List[ViaObj] = []
        for v_idx, v in enumerate(vias):
            if v.tag != "astar_via":
                kept_vias.append(v)
                continue
            vk = _pt_k(v.x, v.y)
            in2_idx = [i for i, s in enumerate(segs) if s.net == v.net and s.layer == "In2.Cu" and _pt_seg_dist(v.x, v.y, s.x1, s.y1, s.x2, s.y2) < 0.08]
            bcu_idx = [i for i, s in enumerate(segs) if s.net == v.net and s.layer == "B.Cu" and _pt_seg_dist(v.x, v.y, s.x1, s.y1, s.x2, s.y2) < 0.08]
            fcu_hit = any(s.net == v.net and s.layer == "F.Cu" and _pt_seg_dist(v.x, v.y, s.x1, s.y1, s.x2, s.y2) < 0.25 for s in segs)
            if not fcu_hit and len(in2_idx) == 1 and len(bcu_idx) == 1:
                si, sb = segs[in2_idx[0]], segs[bcu_idx[0]]
                if (_pt_k(si.x1, si.y1) == vk or _pt_k(si.x2, si.y2) == vk) and (_pt_k(sb.x1, sb.y1) == vk or _pt_k(sb.x2, sb.y2) == vk):
                    ax, ay = (si.x2, si.y2) if _pt_k(si.x1, si.y1) == vk else (si.x1, si.y1)
                    bx, by = (sb.x2, sb.y2) if _pt_k(sb.x1, sb.y1) == vk else (sb.x1, sb.y1)
                    tw = si.width
                    rem_vias = kept_vias + vias[v_idx + 1:]
                    other_s = [s for idx_s, s in enumerate(segs) if idx_s not in (in2_idx[0], bcu_idx[0])]
                    ax_other_in2 = any(s.net == v.net and s.layer == "In2.Cu" and _pt_seg_dist(ax, ay, s.x1, s.y1, s.x2, s.y2) < 0.08 for s in other_s)
                    bx_other_bcu = any(s.net == v.net and s.layer == "B.Cu" and _pt_seg_dist(bx, by, s.x1, s.y1, s.x2, s.y2) < 0.08 for s in other_s)
                    pruned = False
                    for tgt_lay, can_use in (
                        ("B.Cu", _has_via_or_th(v.net, ax, ay, rem_vias) and not ax_other_in2),
                        ("In2.Cu", _has_via_or_th(v.net, bx, by, rem_vias) and not bx_other_bcu),
                    ):
                        if not can_use:
                            continue
                        rep = None
                        if _seg_clear_strict(tgt_lay, v.net, ax, ay, bx, by, tw, other_s, rem_vias):
                            rep = [SegObj(v.net, tgt_lay, ax, ay, bx, by, tw, "opt_v")]
                        elif tgt_lay == "B.Cu" and _seg_clear_strict("B.Cu", v.net, ax, ay, v.x, v.y, tw, other_s, rem_vias):
                            rep = [SegObj(v.net, "B.Cu", ax, ay, v.x, v.y, tw, "opt_v"), sb]
                        elif tgt_lay == "In2.Cu" and _seg_clear_strict("In2.Cu", v.net, v.x, v.y, bx, by, tw, other_s, rem_vias):
                            rep = [si, SegObj(v.net, "In2.Cu", v.x, v.y, bx, by, tw, "opt_v")]
                        else:
                            for mx, my in _elbow_candidates(ax, ay, bx, by):
                                if (_seg_clear_strict(tgt_lay, v.net, ax, ay, mx, my, tw, other_s, rem_vias)
                                        and _seg_clear_strict(tgt_lay, v.net, mx, my, bx, by, tw, other_s, rem_vias)):
                                    rep = [
                                        SegObj(v.net, tgt_lay, ax, ay, mx, my, tw, "opt_v"),
                                        SegObj(v.net, tgt_lay, mx, my, bx, by, tw, "opt_v"),
                                    ]
                                    break
                        if rep is not None and _net_stays_connected(v.net, [s for s in other_s if s.net == v.net] + rep, [vv for vv in rem_vias if vv.net == v.net]):
                            segs = other_s + rep
                            pruned = True
                            changed = True
                            break
                    if pruned:
                        continue
            kept_vias.append(v)
        vias = kept_vias

        # 6b2. 2-via bridge pruning & direct bridge flip
        v_ids_removed: Set[int] = set()
        for i1 in range(len(vias)):
            if i1 in v_ids_removed or vias[i1].tag != "astar_via":
                continue
            v1 = vias[i1]
            vk1 = _pt_k(v1.x, v1.y)
            for l_mid, l_out in (("In2.Cu", "B.Cu"), ("B.Cu", "In2.Cu")):
                m_idx = [i for i, s in enumerate(segs) if s.net == v1.net and s.layer == l_mid and _pt_seg_dist(v1.x, v1.y, s.x1, s.y1, s.x2, s.y2) < 0.08]
                o1_idx = [i for i, s in enumerate(segs) if s.net == v1.net and s.layer == l_out and _pt_seg_dist(v1.x, v1.y, s.x1, s.y1, s.x2, s.y2) < 0.08]
                f1_hit = any(s.net == v1.net and s.layer == "F.Cu" and _pt_seg_dist(v1.x, v1.y, s.x1, s.y1, s.x2, s.y2) < 0.25 for s in segs)
                if f1_hit or len(m_idx) != 1 or len(o1_idx) != 1:
                    continue
                sm = segs[m_idx[0]]
                if _pt_k(sm.x1, sm.y1) != vk1 and _pt_k(sm.x2, sm.y2) != vk1:
                    continue
                mid_drop = [m_idx[0]]
                cur_x, cur_y = (sm.x2, sm.y2) if _pt_k(sm.x1, sm.y1) == vk1 else (sm.x1, sm.y1)
                vk2 = _pt_k(cur_x, cur_y)
                i2 = next((j for j, vv in enumerate(vias) if j != i1 and j not in v_ids_removed and vv.tag == "astar_via" and vv.net == v1.net and _pt_k(vv.x, vv.y) == vk2), -1)
                if i2 == -1 and not _has_via_or_th(v1.net, cur_x, cur_y, [vv for idx_v, vv in enumerate(vias) if idx_v not in v_ids_removed]):
                    next_m = [i for i, s in enumerate(segs) if i != m_idx[0] and s.net == v1.net and s.layer == l_mid and _pt_seg_dist(cur_x, cur_y, s.x1, s.y1, s.x2, s.y2) < 0.08]
                    if len(next_m) == 1:
                        sm2 = segs[next_m[0]]
                        if _pt_k(sm2.x1, sm2.y1) == vk2 or _pt_k(sm2.x2, sm2.y2) == vk2:
                            cur_x, cur_y = (sm2.x2, sm2.y2) if _pt_k(sm2.x1, sm2.y1) == vk2 else (sm2.x1, sm2.y1)
                            vk2 = _pt_k(cur_x, cur_y)
                            i2 = next((j for j, vv in enumerate(vias) if j != i1 and j not in v_ids_removed and vv.tag == "astar_via" and vv.net == v1.net and _pt_k(vv.x, vv.y) == vk2), -1)
                            if i2 != -1:
                                mid_drop.append(next_m[0])
                if i2 == -1:
                    continue
                v2 = vias[i2]
                m2_idx = [i for i, s in enumerate(segs) if s.net == v2.net and s.layer == l_mid and _pt_seg_dist(v2.x, v2.y, s.x1, s.y1, s.x2, s.y2) < 0.08]
                o2_idx = [i for i, s in enumerate(segs) if s.net == v2.net and s.layer == l_out and _pt_seg_dist(v2.x, v2.y, s.x1, s.y1, s.x2, s.y2) < 0.08]
                f2_hit = any(s.net == v2.net and s.layer == "F.Cu" and _pt_seg_dist(v2.x, v2.y, s.x1, s.y1, s.x2, s.y2) < 0.25 for s in segs)
                if f2_hit or len(m2_idx) != 1 or m2_idx[0] != mid_drop[-1] or len(o2_idx) != 1 or o2_idx[0] == o1_idx[0]:
                    continue
                so1, so2 = segs[o1_idx[0]], segs[o2_idx[0]]
                if (_pt_k(so1.x1, so1.y1) != vk1 and _pt_k(so1.x2, so1.y2) != vk1) or (_pt_k(so2.x1, so2.y1) != vk2 and _pt_k(so2.x2, so2.y2) != vk2):
                    continue
                ax, ay = (so1.x2, so1.y2) if _pt_k(so1.x1, so1.y1) == vk1 else (so1.x1, so1.y1)
                bx, by = (so2.x2, so2.y2) if _pt_k(so2.x1, so2.y1) == vk2 else (so2.x1, so2.y1)
                tw = sm.width
                rem_vias = [vv for idx_v, vv in enumerate(vias) if idx_v not in v_ids_removed and idx_v not in (i1, i2)]
                drop_set = set(mid_drop) | {o1_idx[0], o2_idx[0]}
                other_s = [s for idx_s, s in enumerate(segs) if idx_s not in drop_set]
                rep_segs = None
                if _seg_clear_strict(l_out, v1.net, ax, ay, bx, by, tw, other_s, rem_vias):
                    rep_segs = [SegObj(v1.net, l_out, ax, ay, bx, by, tw, "opt_b")]
                else:
                    mid_segs_orig = [segs[mi] for mi in mid_drop]
                    if all(_seg_clear_strict(l_out, v1.net, ms.x1, ms.y1, ms.x2, ms.y2, ms.width, other_s, rem_vias) for ms in mid_segs_orig):
                        rep_segs = [so1, so2] + [SegObj(v1.net, l_out, ms.x1, ms.y1, ms.x2, ms.y2, ms.width, "opt_bf") for ms in mid_segs_orig]
                if rep_segs is None:
                    for mx, my in _elbow_candidates(ax, ay, bx, by):
                        if (_seg_clear_strict(l_out, v1.net, ax, ay, mx, my, tw, other_s, rem_vias)
                                and _seg_clear_strict(l_out, v1.net, mx, my, bx, by, tw, other_s, rem_vias)):
                            rep_segs = [
                                SegObj(v1.net, l_out, ax, ay, mx, my, tw, "opt_b"),
                                SegObj(v1.net, l_out, mx, my, bx, by, tw, "opt_b"),
                            ]
                            break
                if rep_segs is not None and _net_stays_connected(v1.net, [s for s in other_s if s.net == v1.net] + rep_segs, [vv for vv in rem_vias if vv.net == v1.net]):
                    segs = other_s + rep_segs
                    v_ids_removed.add(i1)
                    v_ids_removed.add(i2)
                    changed = True
                    break
        if v_ids_removed:
            vias = [vv for idx_v, vv in enumerate(vias) if idx_v not in v_ids_removed]
        if not changed:
            break

    # 6c. F.Cu non-RF local chain string-pulling
    fcu_other = [s for s in segs if s.layer != "F.Cu"]
    fcu_segs = [s for s in segs if s.layer == "F.Cu"]
    fcu_by_net: Dict[str, List[SegObj]] = defaultdict(list)
    for s in fcu_segs:
        fcu_by_net[s.net].append(s)
    new_fcu: List[SegObj] = []
    for net, ns in fcu_by_net.items():
        if net in RF_NETS or len(ns) < 2:
            new_fcu.extend(ns)
            continue
        loc_ns = [s for s in ns if s.tag.startswith("loc_")]
        fix_ns = [s for s in ns if not s.tag.startswith("loc_")]
        if len(loc_ns) < 2:
            new_fcu.extend(ns)
            continue
        adj: Dict[Tuple[int, int], List[Tuple[Tuple[int, int], int]]] = defaultdict(list)
        coords: Dict[Tuple[int, int], Tuple[float, float]] = {}
        for idx_s, s in enumerate(loc_ns):
            ka, kb = _pt_k(s.x1, s.y1), _pt_k(s.x2, s.y2)
            coords[ka] = (s.x1, s.y1)
            coords[kb] = (s.x2, s.y2)
            adj[ka].append((kb, idx_s))
            adj[kb].append((ka, idx_s))
        net_pads = pads_by_net.get(net, [])
        pinned: Set[Tuple[int, int]] = set()
        for k, (x, y) in coords.items():
            on_pad = any(math.hypot(p.gx - x, p.gy - y) < 0.25 for p in net_pads)
            on_fix = any(_pt_seg_dist(x, y, s.x1, s.y1, s.x2, s.y2) < 0.12 for s in fix_ns)
            on_via = any(v.net == net and math.hypot(v.x - x, v.y - y) < 0.15 for v in vias)
            if len(adj[k]) != 2 or on_pad or on_fix or on_via:
                pinned.add(k)
        used_e: Set[int] = set()
        kept_loc: List[SegObj] = []
        cur_fcu_other_nets = [s for n2, l2 in fcu_by_net.items() if n2 != net for s in l2]
        for start_k in list(pinned):
            for nxt_k, e_idx in adj[start_k]:
                if e_idx in used_e:
                    continue
                chain_k = [start_k, nxt_k]
                used_e.add(e_idx)
                tw = loc_ns[e_idx].width
                cur_k = nxt_k
                while cur_k not in pinned:
                    stepped = False
                    for nb_k, ne_idx in adj[cur_k]:
                        if ne_idx not in used_e:
                            used_e.add(ne_idx)
                            chain_k.append(nb_k)
                            cur_k = nb_k
                            stepped = True
                            break
                    if not stepped:
                        break
                if len(chain_k) <= 2:
                    x1, y1 = coords[chain_k[0]]
                    x2, y2 = coords[chain_k[1]]
                    kept_loc.append(SegObj(net, "F.Cu", x1, y1, x2, y2, tw, "loc_opt"))
                else:
                    i = 0
                    while i < len(chain_k) - 1:
                        best_j = i + 1
                        xi, yi = coords[chain_k[i]]
                        for j in range(len(chain_k) - 1, i + 1, -1):
                            xj, yj = coords[chain_k[j]]
                            if _seg_clear_strict("F.Cu", net, xi, yi, xj, yj, tw, cur_fcu_other_nets, vias):
                                best_j = j
                                break
                        xj, yj = coords[chain_k[best_j]]
                        kept_loc.append(SegObj(net, "F.Cu", xi, yi, xj, yj, tw, "loc_opt"))
                        i = best_j
        for idx_s, s in enumerate(loc_ns):
            if idx_s not in used_e:
                kept_loc.append(s)
        new_fcu.extend(fix_ns + kept_loc)
    segs = fcu_other + new_fcu

    return merge_collinear_segs(segs), vias


# ---------------------------------------------------------------------------
# Silkscreen Auto-Placement (Zero Pad / Drill / Via Overlaps Guaranteed!)
# ---------------------------------------------------------------------------
def _silk_text_bbox(text: str, cx: float, cy: float, size: float = 0.85) -> Tuple[float, float, float, float]:
    w = max(0.8, len(text) * size * 0.66)
    h = size * 1.15
    return (cx - w / 2.0, cy - h / 2.0, cx + w / 2.0, cy + h / 2.0)


def _rect_clear_of_pads_and_drills(
    rx1: float, ry1: float, rx2: float, ry2: float,
    side: str, all_pads: List[PadObj], vias: List[ViaObj],
    existing_boxes: List[Tuple[float, float, float, float]],
    margin: float = 0.12,
) -> bool:
    if rx1 < 0.4 or rx2 > BOARD_W - 0.4 or ry1 < 0.4 or ry2 > BOARD_H - 0.4:
        return False
    rcx, rcy = (rx1 + rx2) / 2.0, (ry1 + ry2) / 2.0
    rwx, rwy = rx2 - rx1, ry2 - ry1
    for p in all_pads:
        if p.kind in ("thru_hole", "np_thru_hole") or side in p.layers:
            dx = max(0.0, abs(rcx - p.gx) - (rwx + p.sx) / 2.0)
            dy = max(0.0, abs(rcy - p.gy) - (rwy + p.sy) / 2.0)
            if math.hypot(dx, dy) < margin:
                return False
    for v in vias:
        dx = max(0.0, abs(rcx - v.x) - rwx / 2.0)
        dy = max(0.0, abs(rcy - v.y) - rwy / 2.0)
        if math.hypot(dx, dy) < (v.dia / 2.0 + margin):
            return False
    for ex1, ey1, ex2, ey2 in existing_boxes:
        if not (rx2 + 0.08 < ex1 or ex2 + 0.08 < rx1 or ry2 + 0.08 < ey1 or ey2 + 0.08 < ry1):
            return False
    return True


def place_silkscreen_and_pin1_dots(fps: List[FootprintObj], vias: List[ViaObj]) -> None:
    """Place Pin-1 silkscreen dots (J20 SW!) and readable F.SilkS RefDes strictly clear of all pads/drills/vias."""
    all_pads = [p for fp in fps for p in fp.pads]
    placed_f_boxes: List[Tuple[float, float, float, float]] = [
        _silk_text_bbox(SILK_TITLE_TEXT, SILK_TITLE_POS[0], SILK_TITLE_POS[1], 0.90),
        _silk_text_bbox("SN:", SILK_SN_LBL_POS[0], SILK_SN_LBL_POS[1], 0.90),
        SILK_SN_BOX,
        _silk_text_bbox(SILK_PROBE_TEXT, SILK_PROBE_POS[0], SILK_PROBE_POS[1], 0.85),
    ]

    for fp in fps:
        if not fp.ref.startswith(("U", "J")):
            continue
        p1 = next((p for p in fp.pads if p.num == "1"), None)
        if p1 is None:
            continue
        cand_pts: List[Tuple[float, float]] = []
        if fp.ref == "J20":
            # Right-handed det>0: Pin 1 is SW (13.37, 9.27), place Pin-1 dot SW of Pin 1!
            cand_pts = [(11.4, 10.6), (11.2, 9.3), (12.0, 11.2), (13.4, 11.3)]
        elif fp.ref in ("J21", "J22", "J23", "J24", "J25", "J26"):
            for lx, ly in [(2.6, -2.7), (2.6, +2.7), (3.1, -2.2), (3.1, +2.2)]:
                rx, ry = _rot_pt(lx, ly, fp.rot)
                cand_pts.append((round(fp.cx + rx, 3), round(fp.cy + ry, 3)))
        elif fp.ref == "U23":
            cand_pts = [
                (40.6, 34.4), (40.6, 33.2), (40.8, 32.4), (41.6, 31.6),
                (42.4, 36.2), (43.6, 36.2), (44.8, 36.2), (46.0, 36.2),
            ]
            for r_off in (0.8, 1.2, 1.6, 2.0, 2.4):
                for dx, dy in [(-r_off, -r_off), (-r_off, 0), (0, -r_off), (+r_off, +r_off), (0, +r_off)]:
                    cand_pts.append((round(p1.gx + dx, 3), round(p1.gy + dy, 3)))
        else:
            for rad in (0.75, 1.00, 1.25, 1.55, 1.90, 2.30):
                for dx, dy in [
                    (-rad, -rad), (-rad, 0.0), (0.0, -rad), (-rad, +rad),
                    (+rad, -rad), (+rad, 0.0), (0.0, +rad), (+rad, +rad),
                ]:
                    cand_pts.append((round(p1.gx + dx, 3), round(p1.gy + dy, 3)))
        dot_r = 0.22
        placed = False
        for dx_g, dy_g in cand_pts:
            if _rect_clear_of_pads_and_drills(
                dx_g - dot_r, dy_g - dot_r, dx_g + dot_r, dy_g + dot_r,
                "F.Cu", all_pads, vias, placed_f_boxes, margin=0.14,
            ):
                fp.pin1_dot = (dx_g, dy_g)
                placed_f_boxes.append((dx_g - dot_r, dy_g - dot_r, dx_g + dot_r, dy_g + dot_r))
                placed = True
                break
        if not placed:
            raise RuntimeError(f"Could not place clean Pin-1 silkscreen dot for {fp.ref}")

    def _prio(fp: FootprintObj) -> int:
        if fp.ref.startswith("U"): return 0
        if fp.ref.startswith("J") and not fp.ref.startswith("JP"): return 1
        if fp.ref.startswith("TP"): return 2
        if fp.ref.startswith("JP"): return 3
        if fp.ref.startswith("MH"): return 4
        return 5

    for fp in sorted(fps, key=_prio):
        if fp.board_only or fp.ref[0] in ("C", "R"):
            fp.ref_silk_visible = False
            fp.ref_silk_pos = None
            continue
        bw_g, bh_g = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
        sz = 1.00
        cands: List[Tuple[float, float]] = []
        if fp.ref == "J20":
            cands = [(24.0, 2.0), (42.0, 2.0), (50.0, 2.0), (58.0, 2.0), (44.0, 13.4)]
        elif fp.ref == "U23":
            cands = [
                (48.0, 30.6), (48.0, 30.2), (44.0, 30.5), (52.0, 30.5),
                (44.2, 42.8), (51.8, 42.8), (48.0, 47.0), (53.0, 44.0),
                (44.0, 36.2), (52.0, 36.2), (59.5, 31.0), (59.5, 41.5),
            ]
        elif fp.ref in ("J21", "J22"):
            cands = [(fp.cx + 4.4, 63.0), (fp.cx - 4.4, 63.0), (fp.cx, 60.8)]
        elif fp.ref in ("J23", "J24"):
            cands = [(71.8, fp.cy - 3.6), (71.8, fp.cy + 3.6), (69.6, fp.cy)]
        elif fp.ref in ("J25", "J26"):
            cands = [(4.2, fp.cy - 3.6), (4.2, fp.cy + 3.6), (5.5, fp.cy)]
        elif fp.ref.startswith("MH"):
            for dx, dy in [(0.0, +4.1), (0.0, -4.1), (+4.5, 0.0), (-4.5, 0.0), (+3.6, +3.6), (-3.6, -3.6)]:
                cands.append((round(fp.cx + dx, 3), round(fp.cy + dy, 3)))
        else:
            for extra in (0.75, 1.15, 1.60, 2.10, 2.60, 3.10):
                cands.extend([
                    (round(fp.cx, 3), round(fp.cy - bh_g / 2.0 - extra, 3)),
                    (round(fp.cx, 3), round(fp.cy + bh_g / 2.0 + extra, 3)),
                    (round(fp.cx - bw_g / 2.0 - extra - 0.5, 3), round(fp.cy, 3)),
                    (round(fp.cx + bw_g / 2.0 + extra + 0.5, 3), round(fp.cy, 3)),
                    (round(fp.cx - bw_g / 2.0 - extra, 3), round(fp.cy - bh_g / 2.0 - extra, 3)),
                    (round(fp.cx + bw_g / 2.0 + extra, 3), round(fp.cy - bh_g / 2.0 - extra, 3)),
                    (round(fp.cx - bw_g / 2.0 - extra, 3), round(fp.cy + bh_g / 2.0 + extra, 3)),
                    (round(fp.cx + bw_g / 2.0 + extra, 3), round(fp.cy + bh_g / 2.0 + extra, 3)),
                ])
        placed = False
        for tx, ty in cands:
            bx1, by1, bx2, by2 = _silk_text_bbox(fp.ref, tx, ty, sz)
            if _rect_clear_of_pads_and_drills(bx1, by1, bx2, by2, "F.Cu", all_pads, vias, placed_f_boxes, margin=0.14):
                fp.ref_silk_visible = True
                fp.ref_silk_pos = (tx, ty)
                placed_f_boxes.append((bx1, by1, bx2, by2))
                placed = True
                break
        if not placed:
            if fp.ref.startswith(("U", "J", "TP")):
                raise RuntimeError(f"Could not place clean F.SilkS label for critical ref {fp.ref}")
            fp.ref_silk_visible = False
            fp.ref_silk_pos = None


# ---------------------------------------------------------------------------
# Independent Raw-File KiCad 8 CCW Re-Parse Verification (R2 P0-1 & P0-4!)
# ---------------------------------------------------------------------------
def verify_raw_kicad8_ccw_reparse(pcb_text: str, antipads: List[AntipadObj]) -> Dict:
    """Independently re-parse emitted `.kicad_pcb` text using exact KiCad 8 CCW math.

    Verifies:
      - Every pad inside a rotated footprint carries global pad rotation `(at lx ly prot)`.
      - Zero off-board pads after applying KiCad 8 CCW `rx = lx*cos + ly*sin, ry = -lx*sin + ly*cos`.
      - Right-handed J20 chirality `det(p2-p1, p3-p1) > 0` (Pin 1 SW, Pin 2 NW, odd South).
      - Zero copper shorts and zero open nets on the independently re-parsed KiCad 8 geometry.
    """
    net_map: Dict[int, str] = {}
    for m in re.finditer(r'\(net\s+(\d+)\s+"([^"]*)"\)', pcb_text):
        net_map[int(m.group(1))] = m.group(2)

    raw_segs: List[SegObj] = []
    for m in re.finditer(
        r'\(segment\(start\s+([-\d.]+)\s+([-\d.]+)\)\(end\s+([-\d.]+)\s+([-\d.]+)\)'
        r'\(width\s+([-\d.]+)\)\(layer\s+"([^"]+)"\)\(net\s+(\d+)\)\)',
        pcb_text,
    ):
        raw_segs.append(SegObj(
            net_map[int(m.group(7))], m.group(6),
            float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4)), float(m.group(5)),
        ))

    raw_vias: List[ViaObj] = []
    for m in re.finditer(
        r'\(via\(at\s+([-\d.]+)\s+([-\d.]+)\)\(size\s+([-\d.]+)\)\(drill\s+([-\d.]+)\)'
        r'\(layers\s+"[^"]+"\s+"[^"]+"\)\(net\s+(\d+)\)\)',
        pcb_text,
    ):
        raw_vias.append(ViaObj(net_map[int(m.group(5))], float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4))))

    raw_pads: List[PadObj] = []
    pad_rot_mismatches: List[str] = []
    off_board_pads: List[str] = []
    fp_attr_missing: List[str] = []
    fp_crtyd_missing: List[str] = []
    fp_val_missing: List[str] = []
    fp_uuid_missing: List[str] = []
    j20_pins: Dict[str, Tuple[float, float]] = {}

    for blk in re.split(r'\n\(footprint\s+"', pcb_text)[1:]:
        end_i = blk.find("\n)\n")
        if end_i != -1:
            blk = blk[:end_i]
        m_ref = re.search(r'\(property\s+"Reference"\s+"([^"]+)"', blk)
        m_at = re.search(r'\(at\s+([-\d.]+)\s+([-\d.]+)(?:\s+([-\d.]+))?\)', blk)
        if not (m_ref and m_at):
            continue
        ref = m_ref.group(1)
        cx, cy = float(m_at.group(1)), float(m_at.group(2))
        frot = float(m_at.group(3) or 0.0)
        frot_mod = int(round(frot)) % 360
        rad = math.radians(frot)
        ca, sa = math.cos(rad), math.sin(rad)

        if not re.search(r'\(attr\s+(?:smd|through_hole|board_only)[^)]*\)', blk):
            fp_attr_missing.append(ref)
        if ref.startswith(("FID", "MH")) and "(attr board_only exclude_from_pos_files exclude_from_bom)" not in blk:
            fp_attr_missing.append(f"{ref}:board_only_cpl")
        if '(fp_rect(' not in blk:
            fp_crtyd_missing.append(ref)
        if '(property "Value"' not in blk:
            fp_val_missing.append(ref)
        if '(uuid "' not in blk:
            fp_uuid_missing.append(ref)

        for pm in re.finditer(
            r'\(pad\s+"([^"]*)"\s+(\w+)\s+(\w+)\(at\s+([-\d.]+)\s+([-\d.]+)(?:\s+([-\d.]+))?\)'
            r'\(size\s+([-\d.]+)\s+([-\d.]+)\)(?:\(drill\s+([-\d.]+)\))?\(layers\s+([^)]+)\)(?:[^\n]*?\(net\s+(\d+)\s+"([^"]*)"\))?',
            blk,
        ):
            pnum, kind, shape = pm.group(1), pm.group(2), pm.group(3)
            lx, ly = float(pm.group(4)), float(pm.group(5))
            prot = int(round(float(pm.group(6) or 0.0))) % 360
            lsx, lsy = float(pm.group(7)), float(pm.group(8))
            drill = float(pm.group(9) or 0.0)
            ly_raw = pm.group(10)
            pnet = pm.group(12) or ""
            # Skip paste-only segmented apertures (no copper layer)
            if ".Cu" not in ly_raw:
                continue
            if frot_mod != 0 and prot != frot_mod:
                pad_rot_mismatches.append(f"{ref}:{pnum} fp={frot_mod} pad={prot}")
            # Independent exact KiCad 8 trigo.cpp CCW transform (+X right, +Y down)
            gx = round(cx + lx * ca + ly * sa, 4)
            gy = round(cy - lx * sa + ly * ca, 4)
            gsx, gsy = (lsy, lsx) if (prot % 180 == 90) else (lsx, lsy)
            if gx - gsx / 2.0 < -0.02 or gx + gsx / 2.0 > BOARD_W + 0.02 or gy - gsy / 2.0 < -0.02 or gy + gsy / 2.0 > BOARD_H + 0.02:
                off_board_pads.append(f"{ref}:{pnum}@({gx},{gy})")
            if kind in ("thru_hole", "np_thru_hole"):
                pl = ALL_CU_LAYERS
            elif '"B.Cu"' in ly_raw:
                pl = ("B.Cu",)
            else:
                pl = ("F.Cu",)
            if ref == "J20" and pnum in ("1", "2", "3"):
                j20_pins[pnum] = (gx, gy)
            if kind != "np_thru_hole":
                raw_pads.append(PadObj(ref, pnum, pnet, kind, shape, gx, gy, gsx, gsy, lx, ly, lsx, lsy, drill, pl))

    # J20 right-handed chirality check: det(p2 - p1, p3 - p1) > 0
    j20_det = 0.0
    if {"1", "2", "3"}.issubset(j20_pins):
        p1, p2, p3 = j20_pins["1"], j20_pins["2"], j20_pins["3"]
        j20_det = round((p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0]), 4)

    # Independent connectivity & short checks on re-parsed pads
    raw_opens: List[str] = []
    named_nets = sorted({p.net for p in raw_pads if p.net})
    for net in named_nets:
        npads = [p for p in raw_pads if p.net == net]
        if len(npads) < 2:
            raw_opens.append(f"{net}:lt2")
            continue
        nsegs = [s for s in raw_segs if s.net == net]
        nvias = [v for v in raw_vias if v.net == net]
        P, S, V = len(npads), len(nsegs), len(nvias)
        has_gnd = (net == "GND")
        par = list(range(P + S + V + (1 if has_gnd else 0)))
        def find(a: int) -> int:
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a
        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                par[ra] = rb
        tol = 0.05
        for pi, p in enumerate(npads):
            for si, s in enumerate(nsegs):
                if s.layer in p.layers and _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) <= s.width / 2.0 + tol:
                    union(pi, P + si)
            for vi, v in enumerate(nvias):
                if _pad_circle_clear(p, v.x, v.y, v.dia / 2.0) <= tol:
                    union(pi, P + S + vi)
            if has_gnd and "In1.Cu" in p.layers:
                union(pi, P + S + V)
        for i in range(S):
            si = nsegs[i]
            for j in range(i + 1, S):
                sj = nsegs[j]
                if si.layer == sj.layer and _seg_seg_dist(si.x1, si.y1, si.x2, si.y2, sj.x1, sj.y1, sj.x2, sj.y2) <= (si.width + sj.width) / 2.0 + tol:
                    union(P + i, P + j)
            for vi, v in enumerate(nvias):
                if _pt_seg_dist(v.x, v.y, si.x1, si.y1, si.x2, si.y2) <= (si.width / 2.0 + v.dia / 2.0 + tol):
                    union(P + i, P + S + vi)
        if has_gnd:
            for vi, v in enumerate(nvias):
                if not any(abs(v.x - ap.cx) < ap.wx / 2.0 and abs(v.y - ap.cy) < ap.wy / 2.0 for ap in antipads):
                    union(P + S + vi, P + S + V)
        if len({find(i) for i in range(P)}) > 1:
            raw_opens.append(net)

    # Independent pad-to-seg & pad-to-pad & pad-to-via shorts on re-parsed CCW pads
    raw_shorts: List[str] = []
    pads_by_l: Dict[str, List[PadObj]] = defaultdict(list)
    for p in raw_pads:
        for lay in p.layers:
            pads_by_l[lay].append(p)
    for s in raw_segs:
        for p in pads_by_l[s.layer]:
            if p.net == s.net or not p.net:
                continue
            d = (_pt_seg_dist(p.gx, p.gy, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + p.sx / 2.0)) if p.shape == "circle" else (_seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) - s.width / 2.0)
            if d < MIN_CLEARANCE - 1e-4:
                raw_shorts.append(f"seg-pad:{s.layer}:{s.net}/{p.ref}:{p.num}({d:.3f})")
    for p in raw_pads:
        if not p.net:
            continue
        for v in raw_vias:
            if v.net != p.net and _pad_circle_clear(p, v.x, v.y, v.dia / 2.0) < MIN_CLEARANCE - 1e-4:
                raw_shorts.append(f"pad-via:{p.ref}:{p.num}/{v.net}")

    passed = (
        len(pad_rot_mismatches) == 0
        and len(off_board_pads) == 0
        and len(raw_opens) == 0
        and len(raw_shorts) == 0
        and j20_det > 0.0
    )
    return {
        "reparsed_pads_count": len(raw_pads),
        "pad_rot_mismatches": pad_rot_mismatches[:10],
        "off_board_pads": off_board_pads[:10],
        "raw_open_nets": raw_opens[:10],
        "raw_shorts": raw_shorts[:10],
        "j20_chirality_det": j20_det,
        "fp_attr_missing": fp_attr_missing[:10],
        "fp_crtyd_missing": fp_crtyd_missing[:10],
        "fp_val_missing": fp_val_missing[:10],
        "fp_uuid_missing": fp_uuid_missing[:10],
        "textbook_100pct_ok": not (fp_attr_missing or fp_crtyd_missing or fp_val_missing or fp_uuid_missing),
        "pass": passed,
    }


# ---------------------------------------------------------------------------
# Strict Built-In Geometric Copper, DFM, Silkscreen & Checklist DRC Verifier
# ---------------------------------------------------------------------------
def _fiducial_asymmetry_min_shift(pts: List[Tuple[float, float]]) -> float:
    if len(pts) < 3:
        return 0.0
    transforms = [
        [(BOARD_W - x, BOARD_H - y) for x, y in pts],
        [(BOARD_W - x, y) for x, y in pts],
        [(x, BOARD_H - y) for x, y in pts],
    ]
    min_shift = 1e9
    for tpts in transforms:
        h1 = max(min(math.hypot(ax - bx, ay - by) for bx, by in tpts) for ax, ay in pts)
        h2 = max(min(math.hypot(ax - bx, ay - by) for bx, by in pts) for ax, ay in tpts)
        min_shift = min(min_shift, max(h1, h2))
    return min_shift


def run_strict_pcb_drc(
    pcb_text: str,
    fps: List[FootprintObj],
    net_ids: Dict[str, int],
    segs: List[SegObj],
    vias: List[ViaObj],
    antipads: List[AntipadObj],
    rf_lengths: Dict[str, float],
    bom_csv: Path,
    erc_json: Path,
    sch_components,
) -> Dict:
    """Comprehensive geometric copper, DFM, silkscreen, CCW re-parse & checklist DRC verifier."""
    pcb_bytes = pcb_text.encode("utf-8")
    size_bytes = len(pcb_bytes)
    pcb_sha256 = hashlib.sha256(pcb_bytes).hexdigest()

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
    unquoted_layers = re.findall(r'\(layers?\s+(?!")[A-Za-z*]', pcb_text)
    legacy_shape_width = re.findall(r'\((?:fp_rect|fp_circle|gr_rect|gr_line)[^\n]*\)\(width\s', pcb_text)
    prop_lines = [l for l in pcb_text.splitlines() if l.startswith('(property "')]
    bad_props = [l for l in prop_lines if "(at " not in l or "(effects(font(size " not in l or "(thickness " not in l]
    kicad8_strict_syntax_ok = (len(unquoted_layers) == 0 and len(legacy_shape_width) == 0 and len(bad_props) == 0)
    uuids = re.findall(r'\(uuid "([^"]+)"\)', pcb_text)
    dup_uuids = len(uuids) - len(set(uuids))

    raw_ccw = verify_raw_kicad8_ccw_reparse(pcb_text, antipads)

    with open(bom_csv, "r", newline="") as fp_b:
        bom_refs = [row["RefDes"] for row in csv.DictReader(fp_b)]
    erc_rep = json.loads(erc_json.read_text())
    erc_expected_nets = int(erc_rep["strict_netlist_erc"]["total_nets"])
    bom_fps = [f for f in fps if not f.board_only]
    pcb_refs = [f.ref for f in bom_fps]
    missing_bom = sorted(set(bom_refs) - set(pcb_refs))
    extra_bom = sorted(set(pcb_refs) - set(bom_refs))
    pcb_named_nets = sorted(n for n in net_ids if n != "")
    sch_named_nets = sorted({p[1] for c in sch_components for p in c.pins})
    missing_nets = sorted(set(sch_named_nets) - set(pcb_named_nets))
    extra_nets = sorted(set(pcb_named_nets) - set(sch_named_nets))

    min_clr = 1e9
    clr_violations: List[str] = []
    min_trace_w = min((s.width for s in segs), default=0.0)
    under_width = [s for s in segs if s.width < MIN_TRACE_W - 1e-6]

    segs_by_layer: Dict[str, List[SegObj]] = defaultdict(list)
    for s in segs:
        segs_by_layer[s.layer].append(s)
    all_pads = [p for fp in fps for p in fp.pads]
    cu_pads = [p for p in all_pads if p.kind != "np_thru_hole"]
    pads_by_layer: Dict[str, List[PadObj]] = defaultdict(list)
    for p in cu_pads:
        for lay in p.layers:
            pads_by_layer[lay].append(p)

    for lay, ls in segs_by_layer.items():
        n = len(ls)
        bbs = [(min(s.x1, s.x2), max(s.x1, s.x2), min(s.y1, s.y2), max(s.y1, s.y2)) for s in ls]
        for i in range(n):
            si = ls[i]
            x1i, x2i, y1i, y2i = bbs[i]
            for j in range(i + 1, n):
                sj = ls[j]
                if si.net == sj.net:
                    continue
                x1j, x2j, y1j, y2j = bbs[j]
                pad_m = (si.width + sj.width) / 2.0 + min(min_clr, 1.0)
                if x2i + pad_m < x1j or x2j + pad_m < x1i or y2i + pad_m < y1j or y2j + pad_m < y1i:
                    continue
                d = _seg_seg_dist(si.x1, si.y1, si.x2, si.y2, sj.x1, sj.y1, sj.x2, sj.y2) - (si.width + sj.width) / 2.0
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"seg-seg {lay} {si.net}/{sj.net} clr={d:.4f}mm")

    for lay, ls in segs_by_layer.items():
        lp = pads_by_layer[lay]
        for s in ls:
            sx1, sx2 = min(s.x1, s.x2), max(s.x1, s.x2)
            sy1, sy2 = min(s.y1, s.y2), max(s.y1, s.y2)
            for p in lp:
                if p.net == s.net or p.net == "":
                    continue
                pad_m = s.width / 2.0 + max(p.sx, p.sy) / 2.0 + min(min_clr, 1.0)
                if p.gx + pad_m < sx1 or p.gx - pad_m > sx2 or p.gy + pad_m < sy1 or p.gy - pad_m > sy2:
                    continue
                if p.shape == "circle":
                    d = _pt_seg_dist(p.gx, p.gy, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + p.sx / 2.0)
                else:
                    d = _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) - s.width / 2.0
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"seg-pad {lay} {s.net}/{p.ref}:{p.num}({p.net}) clr={d:.4f}mm")

    for s in segs:
        for v in vias:
            if v.net == s.net:
                continue
            d = _pt_seg_dist(v.x, v.y, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + v.dia / 2.0)
            if d < min_clr:
                min_clr = d
            if d < MIN_CLEARANCE - 1e-4:
                clr_violations.append(f"seg-via {s.layer} {s.net}/{v.net}@{v.x:.2f},{v.y:.2f} clr={d:.4f}mm")

    for lay, lp in pads_by_layer.items():
        n = len(lp)
        for i in range(n):
            pi = lp[i]
            if pi.net == "":
                continue
            for j in range(i + 1, n):
                pj = lp[j]
                if pj.net == "" or pi.net == pj.net:
                    continue
                d = _pad_pad_clear(pi, pj)
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"pad-pad {lay} {pi.ref}:{pi.num}/{pj.ref}:{pj.num} clr={d:.4f}mm")

    for p in cu_pads:
        if p.net == "":
            continue
        for v in vias:
            if v.net == p.net:
                continue
            d = _pad_circle_clear(p, v.x, v.y, v.dia / 2.0)
            if d < min_clr:
                min_clr = d
            if d < MIN_CLEARANCE - 1e-4:
                clr_violations.append(f"pad-via {p.ref}:{p.num}({p.net})/{v.net} clr={d:.4f}mm")
    for i in range(len(vias)):
        for j in range(i + 1, len(vias)):
            if vias[i].net == vias[j].net:
                continue
            d = math.hypot(vias[i].x - vias[j].x, vias[i].y - vias[j].y) - (vias[i].dia + vias[j].dia) / 2.0
            if d < min_clr:
                min_clr = d
            if d < MIN_CLEARANCE - 1e-4:
                clr_violations.append(f"via-via {vias[i].net}/{vias[j].net} clr={d:.4f}mm")

    min_via_drill = min((v.drill for v in vias), default=0.0)
    min_annular = min(((v.dia - v.drill) / 2.0 for v in vias), default=0.0)
    min_edge_clr = 1e9
    edge_violations: List[str] = []
    for p in all_pads:
        if p.edge_launch:
            continue
        ec = min(p.gx - p.sx / 2.0, BOARD_W - (p.gx + p.sx / 2.0),
                 p.gy - p.sy / 2.0, BOARD_H - (p.gy + p.sy / 2.0))
        min_edge_clr = min(min_edge_clr, ec)
        if ec < MIN_EDGE_CLEAR - 1e-4:
            edge_violations.append(f"pad {p.ref}:{p.num} edge={ec:.3f}mm")
    for v in vias:
        ec = min(v.x - v.dia / 2.0, BOARD_W - (v.x + v.dia / 2.0),
                 v.y - v.dia / 2.0, BOARD_H - (v.y + v.dia / 2.0))
        min_edge_clr = min(min_edge_clr, ec)
        if ec < MIN_EDGE_CLEAR - 1e-4:
            edge_violations.append(f"via {v.net}@{v.x:.2f},{v.y:.2f} edge={ec:.3f}mm")

    fp_overlaps: List[str] = []
    for i in range(len(fps)):
        fi = fps[i]
        wi, hi = (fi.body_h, fi.body_w) if int(round(fi.rot)) % 180 == 90 else (fi.body_w, fi.body_h)
        fi_th = any(p.kind in ("thru_hole", "np_thru_hole") for p in fi.pads)
        for j in range(i + 1, len(fps)):
            fj = fps[j]
            fj_th = any(p.kind in ("thru_hole", "np_thru_hole") for p in fj.pads)
            if fi.side != fj.side and not (fi_th or fj_th):
                continue
            wj, hj = (fj.body_h, fj.body_w) if int(round(fj.rot)) % 180 == 90 else (fj.body_w, fj.body_h)
            if abs(fi.cx - fj.cx) < (wi + wj) / 2.0 - 0.05 and abs(fi.cy - fj.cy) < (hi + hj) / 2.0 - 0.05:
                fp_overlaps.append(f"{fi.ref}/{fj.ref}")

    open_nets: List[str] = []
    for net in pcb_named_nets:
        npads = [p for p in cu_pads if p.net == net]
        if len(npads) < 2:
            open_nets.append(f"{net}:lt2_pads")
            continue
        nsegs = [s for s in segs if s.net == net]
        nvias = [v for v in vias if v.net == net]
        P, S, V = len(npads), len(nsegs), len(nvias)
        has_gnd_plane = (net == "GND")
        tot_nodes = P + S + V + (1 if has_gnd_plane else 0)
        parent = list(range(tot_nodes))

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
            if has_gnd_plane and "In1.Cu" in p.layers:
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
        if has_gnd_plane:
            for vi_idx, v in enumerate(nvias):
                in_ap = any(abs(v.x - ap.cx) < ap.wx / 2.0 and abs(v.y - ap.cy) < ap.wy / 2.0 for ap in antipads)
                if not in_ap:
                    union(P + S + vi_idx, P + S + V)
        roots = {find(i) for i in range(P)}
        if len(roots) > 1:
            open_nets.append(f"{net}({len(roots)}_islands)")

    kp_x1, kp_y1 = PROBE_KEEPOUT_POLY[0]
    kp_x2, kp_y2 = PROBE_KEEPOUT_POLY[2]
    probe_intrusions: List[str] = []
    min_tall_se_clear = 1e9
    for fp in fps:
        if fp.height_mm <= TALL_HEIGHT_THRESH_MM:
            continue
        w, h = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
        fx1, fx2 = fp.cx - w / 2.0, fp.cx + w / 2.0
        fy1, fy2 = fp.cy - h / 2.0, fp.cy + h / 2.0
        if fx2 > kp_x1 and fx1 < kp_x2 and fy2 > kp_y1 and fy1 < kp_y2:
            probe_intrusions.append(f"{fp.ref}(h={fp.height_mm}mm)@({fp.cx},{fp.cy})")
        if fp.cx >= U23_CX - 10.0 and fp.cy >= U23_CY - 10.0:
            dx = max(0.0, max(fx1 - (U23_CX + 1.0), (U23_CX - 1.0) - fx2))
            dy = max(0.0, max(fy1 - (U23_CY + 1.0), (U23_CY - 1.0) - fy2))
            dist = math.hypot(dx, dy)
            min_tall_se_clear = min(min_tall_se_clear, dist)
            if dist < PROBE_MIN_CLEAR_MM:
                probe_intrusions.append(f"{fp.ref}_dist={dist:.2f}mm<12mm")

    dc_antipads = [a for a in antipads if a.ref in ("C26", "C27", "C28", "C29")]
    k_antipads = [a for a in antipads if a.ref in ("J21", "J22", "J23", "J24", "J25", "J26")]
    antipads_ok = (len(dc_antipads) == 4 and len(k_antipads) == 6)
    rf_match_ok = (
        rf_lengths["TX_delta_mm"] <= 0.05
        and rf_lengths["RX_delta_mm"] <= 0.05
        and abs(rf_lengths["CAL_THRU_mm"] - 20.0) <= 0.10
    )

    silk_overlaps: List[str] = []
    silk_items: List[Tuple[str, str, Tuple[float, float, float, float]]] = [
        ("F.Cu", "title", _silk_text_bbox(SILK_TITLE_TEXT, SILK_TITLE_POS[0], SILK_TITLE_POS[1], 0.90)),
        ("F.Cu", "sn_lbl", _silk_text_bbox("SN:", SILK_SN_LBL_POS[0], SILK_SN_LBL_POS[1], 0.90)),
        ("F.Cu", "sn_box", SILK_SN_BOX),
        ("F.Cu", "probe_lbl", _silk_text_bbox(SILK_PROBE_TEXT, SILK_PROBE_POS[0], SILK_PROBE_POS[1], 0.85)),
        ("B.Cu", "bsilk_title", _silk_text_bbox(BSILK_TEXT, BSILK_POS[0], BSILK_POS[1], 0.90)),
    ]
    for fp in fps:
        if fp.ref_silk_visible and fp.ref_silk_pos is not None:
            silk_items.append(("F.Cu", f"ref:{fp.ref}", _silk_text_bbox(fp.ref, fp.ref_silk_pos[0], fp.ref_silk_pos[1], 1.00)))
        if fp.pin1_dot is not None:
            dx_g, dy_g = fp.pin1_dot
            silk_items.append(("F.Cu", f"pin1:{fp.ref}", (dx_g - 0.18, dy_g - 0.18, dx_g + 0.18, dy_g + 0.18)))

    for side, sname, (bx1, by1, bx2, by2) in silk_items:
        rcx, rcy = (bx1 + bx2) / 2.0, (by1 + by2) / 2.0
        rwx, rwy = bx2 - bx1, by2 - by1
        for p in all_pads:
            if p.kind in ("thru_hole", "np_thru_hole") or side in p.layers:
                dx = max(0.0, abs(rcx - p.gx) - (rwx + p.sx) / 2.0)
                dy = max(0.0, abs(rcy - p.gy) - (rwy + p.sy) / 2.0)
                if math.hypot(dx, dy) < 0.05:
                    silk_overlaps.append(f"{sname}->pad:{p.ref}:{p.num}")
        for v in vias:
            dx = max(0.0, abs(rcx - v.x) - rwx / 2.0)
            dy = max(0.0, abs(rcy - v.y) - rwy / 2.0)
            if math.hypot(dx, dy) < (v.dia / 2.0 + 0.05):
                silk_overlaps.append(f"{sname}->via:{v.net}@{v.x:.1f},{v.y:.1f}")

    missing_pin1 = [fp.ref for fp in fps if fp.ref.startswith(("U", "J")) and fp.pin1_dot is None]
    traceability_ok = (
        SILK_TITLE_TEXT in pcb_text
        and '(gr_text "SN:"' in pcb_text
        and '(layer "B.SilkS")' in pcb_text
        and '(justify mirror)' in pcb_text
    )

    top_fids = [f for f in fps if f.ref.startswith("FID") and f.side == "F.Cu"]
    bot_fids = [f for f in fps if f.ref.startswith("FID") and f.side == "B.Cu"]
    top_asym_mm = _fiducial_asymmetry_min_shift([(f.cx, f.cy) for f in top_fids])
    bot_asym_mm = _fiducial_asymmetry_min_shift([(f.cx, f.cy) for f in bot_fids])
    fid_keepout_violations: List[str] = []
    for fid in top_fids + bot_fids:
        for s in segs_by_layer[fid.side]:
            if _pt_seg_dist(fid.cx, fid.cy, s.x1, s.y1, s.x2, s.y2) - s.width / 2.0 < 1.49:
                fid_keepout_violations.append(f"{fid.ref}->seg:{s.net}")
        for v in vias:
            if math.hypot(fid.cx - v.x, fid.cy - v.y) - v.dia / 2.0 < 1.49:
                fid_keepout_violations.append(f"{fid.ref}->via:{v.net}")
        for p in all_pads:
            if p.ref == fid.ref:
                continue
            if p.kind in ("thru_hole", "np_thru_hole") or fid.side in p.layers:
                if _pad_circle_clear(p, fid.cx, fid.cy, 1.50) < -0.01:
                    fid_keepout_violations.append(f"{fid.ref}->pad:{p.ref}:{p.num}")
    fid_mask_paste_ok = all(
        len(f.pads) == 1 and abs(f.pads[0].sx - 1.0) < 1e-4 and abs(f.pads[0].mask_margin - 0.5) < 1e-4 and not f.pads[0].paste
        for f in top_fids + bot_fids
    )
    fiducials_ok = (
        len(top_fids) == 3 and len(bot_fids) == 3
        and top_asym_mm >= 5.0 and bot_asym_mm >= 5.0
        and len(fid_keepout_violations) == 0
        and fid_mask_paste_ok
    )

    mh_fps = [f for f in fps if f.ref.startswith("MH")]
    mh_cu_violations: List[str] = []
    for mh in mh_fps:
        for s in segs:
            if _pt_seg_dist(mh.cx, mh.cy, s.x1, s.y1, s.x2, s.y2) - s.width / 2.0 < 3.24:
                mh_cu_violations.append(f"{mh.ref}->seg:{s.net}")
        for v in vias:
            if math.hypot(mh.cx - v.x, mh.cy - v.y) - v.dia / 2.0 < 3.24:
                mh_cu_violations.append(f"{mh.ref}->via:{v.net}")
    mh_ok = (
        len(mh_fps) == 4
        and all(len(m.pads) == 1 and m.pads[0].kind == "np_thru_hole" and abs(m.pads[0].drill - 3.2) < 1e-4 and m.body_w >= 6.5 for m in mh_fps)
        and len(mh_cu_violations) == 0
    )

    min_mlcc_edge_clr = 1e9
    min_mlcc_mh_clr = 1e9
    mlcc_stress_violations: List[str] = []
    for fp in fps:
        if not fp.ref.startswith("C"):
            continue
        w, h = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
        ec = min(fp.cx - w / 2.0, BOARD_W - (fp.cx + w / 2.0), fp.cy - h / 2.0, BOARD_H - (fp.cy + h / 2.0))
        min_mlcc_edge_clr = min(min_mlcc_edge_clr, ec)
        if ec < MIN_MLCC_STRESS_CLEAR - 1e-4:
            mlcc_stress_violations.append(f"{fp.ref}:edge={ec:.2f}mm<3mm")
        for mh in mh_fps:
            dx = max(0.0, abs(mh.cx - fp.cx) - w / 2.0)
            dy = max(0.0, abs(mh.cy - fp.cy) - h / 2.0)
            dmh = math.hypot(dx, dy) - 1.60
            min_mlcc_mh_clr = min(min_mlcc_mh_clr, dmh)
            if dmh < MIN_MLCC_STRESS_CLEAR - 1e-4:
                mlcc_stress_violations.append(f"{fp.ref}->{mh.ref}={dmh:.2f}mm<3mm")

    paste_violations: List[str] = []
    for fp in fps:
        must_no_paste = (
            fp.ref.startswith(("TP", "FID"))
            or fp.ref == "U23"
            or fp.ref in ("J21", "J22", "J23", "J24", "J25", "J26")
        )
        for p in fp.pads:
            if must_no_paste and p.paste:
                paste_violations.append(f"{fp.ref}:{p.num}")

    # R3 P0-4: Official KiCad 8 IPC-7351B footprints for U20 (DFN-10-1EP), U21 (VSSOP-10), U22 (MSOP-10)
    u20_fp = next(f for f in fps if f.ref == "U20")
    u21_fp = next(f for f in fps if f.ref == "U21")
    u22_fp = next(f for f in fps if f.ref == "U22")
    u20_ep = next(p for p in u20_fp.pads if p.num == "11")
    u20_leads = [p for p in u20_fp.pads if p.num != "11"]
    u20_paste_area_pct = round(
        100.0 * sum(sw * sh for _, _, sw, sh in u20_fp.segmented_paste) / (u20_ep.lsx * u20_ep.lsy), 2
    )
    u20_seg_paste_ok = (not u20_ep.paste and len(u20_fp.segmented_paste) == 4 and 50.0 <= u20_paste_area_pct <= 70.0)
    u20_u21_u22_ipc_ok = (
        all(abs(abs(p.lx) - 1.45) < 1e-3 and abs(p.lsx - 0.85) < 1e-3 and abs(p.lsy - 0.25) < 1e-3 for p in u20_leads)
        and all(abs(abs(p.lx) - 2.10) < 1e-3 and abs(p.lsx - 1.50) < 1e-3 and abs(p.lsy - 0.30) < 1e-3 for p in u21_fp.pads)
        and all(abs(abs(p.lx) - 2.10) < 1e-3 and abs(p.lsx - 1.50) < 1e-3 and abs(p.lsy - 0.30) < 1e-3 for p in u22_fp.pads)
    )

    # R2 P1-3: C22/C52 <= 10.0 mm of U23:24 (PAD_VDPWR_S2) and C24/C53 <= 10.0 mm of U23:26 (PAD_VDD_S3)
    u23_fp = next(f for f in fps if f.ref == "U23")
    p_u23_24 = next(p for p in u23_fp.pads if p.num == "24")
    p_u23_26 = next(p for p in u23_fp.pads if p.num == "26")
    decap_dist = {}
    for cref, target_p in (("C22", p_u23_24), ("C52", p_u23_24), ("C24", p_u23_26), ("C53", p_u23_26)):
        cf = next(f for f in fps if f.ref == cref)
        decap_dist[cref] = round(math.hypot(cf.cx - target_p.gx, cf.cy - target_p.gy), 3)
    decap_prox_ok = all(d <= 10.0 for d in decap_dist.values())

    vip_violations: List[str] = []
    for p in cu_pads:
        if p.kind != "smd":
            continue
        allowed_vip = (p.ref == "U20" and p.num == "11") or (p.ref == "U23" and p.num == "32") or (p.ref in ("J21", "J22", "J23", "J24", "J25", "J26") and p.num in ("2", "3"))
        if allowed_vip:
            continue
        for v in vias:
            if _pad_circle_clear(p, v.x, v.y, v.dia / 2.0) < 0.0:
                vip_violations.append(f"vip_in_{p.ref}:{p.num}")

    # R2 P0-5: Real F.Cu CPWG GND pour zone (clearance 0.200 mm) + RF F.Mask strips >= w + 0.50 mm!
    rf_segs = [s for s in segs if s.layer == "F.Cu" and s.net in RF_NETS]
    rf_mask_widths = [
        float(m.group(1))
        for m in re.finditer(r'\(gr_line\(start[^)]+\)\(end[^)]+\)\(stroke\(width\s+([-\d.]+)\)\(type solid\)\)\(layer "F\.Mask"\)', pcb_text)
    ]
    rf_mask_ok = (
        len(rf_mask_widths) == len(rf_segs)
        and len(rf_mask_widths) >= 14
        and min(rf_mask_widths, default=0.0) >= RF_DIFF_W + 0.49
    )
    fcu_cpwg_pour_ok = (
        bool(re.search(r'\(zone\s+\(net\s+\d+\)\(net_name "GND"\)\(layer "F\.Cu"\)[^\n]*\(clearance 0\.2\)[^\n]*\(island_removal_mode 0\)', pcb_text))
        and bool(re.search(r'\(zone\s+\(net\s+\d+\)\(net_name "GND"\)\(layer "In1\.Cu"\)[^\n]*\(island_removal_mode 0\)', pcb_text))
        and "FCU_COB_CAVITY_KEEPOUT" in pcb_text
        and "FCU_FID1_KEEPOUT" in pcb_text
    )

    dual_gnd_via_count = sum(1 for v in vias if "gnd8" in v.tag)
    thermal_reliefs_ok = (
        "(thermal_gap 0.25)(thermal_bridge_width 0.3)" in pcb_text
        and pcb_text.count("(zone_connect 2)") == 2
        and dual_gnd_via_count >= 10
    )
    layer_markers_ok = all(
        f'(gr_text "{lbl}"' in pcb_text and f'(layer "{mlay}")' in pcb_text
        for lbl, mlay, _, _, _ in LAYER_MARKERS
    )
    fab_notes_ok = (
        pcb_text.count('(layer "F.Fab")') >= 3
        and "Rogers RO4350B" in pcb_text
        and "ENEPIG" in pcb_text
        and "IPC-4761 Type VII" in pcb_text
        and "F.Mask REMOVED" in pcb_text
        and "IDSD-20-D-04.00-G" in pcb_text
    )

    tp28 = next(f for f in fps if f.ref == "TP28")
    tpg3 = next(f for f in fps if f.ref == "TPG3")
    tp28_tpg3_dist = round(math.hypot(tp28.cx - tpg3.cx, tp28.cy - tpg3.cy), 3)
    tp_fps = [f for f in fps if f.ref.startswith("TP")]
    min_tp_spacing = min(
        math.hypot(tp_fps[i].cx - tp_fps[j].cx, tp_fps[i].cy - tp_fps[j].cy)
        for i in range(len(tp_fps)) for j in range(i + 1, len(tp_fps))
    )
    tp_probe_ok = (tp28_tpg3_dist <= 3.5 and min_tp_spacing >= 2.2)

    # Samtec 0.025" (0.635mm, 0.898mm diag) square-post TH drill >= 1.02 mm (0.040") check on J20 & JP20..JP30
    samtec_th_pads = [p for fp in fps if fp.ref == "J20" or fp.ref.startswith("JP") for p in fp.pads]
    samtec_min_drill = min((p.drill for p in samtec_th_pads), default=0.0)
    samtec_drill_ok = (
        len(samtec_th_pads) == 64
        and samtec_min_drill >= 1.02 - 1e-6
        and all(p.sx >= 1.70 - 1e-6 for p in samtec_th_pads if p.ref == "J20")
        and all(p.sx >= 1.65 - 1e-6 for p in samtec_th_pads if p.ref.startswith("JP"))
    )

    checks = {
        "kicad8_sexpr_balanced_and_version_ok": bool(sexpr_balanced and has_kicad8_ver and kicad8_strict_syntax_ok),
        "kicad8_textbook_attr_crtyd_value_uuid_100pct_ok": bool(raw_ccw["textbook_100pct_ok"]),
        "independent_raw_kicad8_ccw_reparse_0shorts_0opens_0offboard_ok": bool(raw_ccw["pass"]),
        "j20_right_handed_det_gt_0_ok": bool(raw_ccw["j20_chirality_det"] > 0.0),
        "samtec_0p025_post_drill_ge_1p02mm_ok": bool(samtec_drill_ok),
        "zero_duplicate_uuids": bool(dup_uuids == 0),
        "bom_parity_100pct": bool(len(bom_fps) == len(bom_refs) and not missing_bom and not extra_bom),
        "netlist_parity_100pct": bool(len(pcb_named_nets) == erc_expected_nets and not missing_nets and not extra_nets),
        "copper_100pct_connected_zero_opens": bool(len(open_nets) == 0),
        "copper_clearance_ge_0p127mm_zero_shorts": bool(len(clr_violations) == 0 and min_clr >= MIN_CLEARANCE - 1e-4),
        "min_trace_width_ge_0p127mm": bool(len(under_width) == 0 and min_trace_w >= MIN_TRACE_W - 1e-6),
        "via_drill_0p20_annular_0p125mm": bool(min_via_drill >= 0.20 - 1e-6 and min_annular >= 0.125 - 1e-6),
        "board_edge_clearance_ge_0p30mm": bool(len(edge_violations) == 0 and min_edge_clr >= MIN_EDGE_CLEAR - 1e-4),
        "zero_footprint_courtyard_overlaps": bool(len(fp_overlaps) == 0),
        "rf_diff_length_match_le_0p05mm": bool(rf_match_ok),
        "l2_antipads_verified_4dc_6k": bool(antipads_ok),
        "fcu_cpwg_gnd_pour_and_full_rf_mask_w_plus_0p5mm_ok": bool(fcu_cpwg_pour_ok and rf_mask_ok),
        "site4_probe_keepout_ge_12mm_zero_intrusions": bool(len(probe_intrusions) == 0 and min_tall_se_clear >= PROBE_MIN_CLEAR_MM),
        "u20_u21_u22_ipc7351b_footprints_ok": bool(u20_u21_u22_ipc_ok),
        "c22_c52_c24_c53_decap_proximity_le_10mm_ok": bool(decap_prox_ok),
        "silkscreen_zero_pad_drill_overlaps": bool(len(silk_overlaps) == 0),
        "pin1_dots_on_all_ics_connectors_jumpers_ok": bool(len(missing_pin1) == 0),
        "silkscreen_traceability_sn_box_mirrored_bsilks_ok": bool(traceability_ok),
        "fiducials_6x_asymmetric_top_bot_3mm_keepout_ok": bool(fiducials_ok),
        "mounting_holes_4x_m3_isolated_6p5mm_clearance_ok": bool(mh_ok),
        "mlcc_edge_and_mh_clearance_ge_3p0mm_ok": bool(len(mlcc_stress_violations) == 0),
        "paste_exclusions_tp_fid_cob_edgelaunch_ok": bool(len(paste_violations) == 0),
        "u20_qfn_segmented_window_pane_paste_ok": bool(u20_seg_paste_ok),
        "zero_uncapped_vip_in_non_thermal_smt_pads": bool(len(vip_violations) == 0),
        "low_esl_dual_gnd_vias_and_thermal_reliefs_ok": bool(thermal_reliefs_ok),
        "layer_stackup_markers_L1_L2_L3_L4_ok": bool(layer_markers_ok),
        "fab_notes_complete_on_ffab_ok": bool(fab_notes_ok),
        "analog_tp28_adjacent_gnd_tpg3_and_probe_clearance_ok": bool(tp_probe_ok),
    }

    return {
        "pcb_file_bytes": size_bytes,
        "pcb_sha256": pcb_sha256,
        "sexpr_balanced": sexpr_balanced,
        "kicad8_strict_syntax_ok": kicad8_strict_syntax_ok,
        "raw_kicad8_ccw_reparse": raw_ccw,
        "duplicate_uuids": dup_uuids,
        "footprint_count": len(bom_fps),
        "fiducial_count": len(top_fids) + len(bot_fids),
        "total_pcb_footprints": len(fps),
        "bom_expected_count": len(bom_refs),
        "net_count": len(pcb_named_nets),
        "erc_expected_net_count": erc_expected_nets,
        "segment_count": len(segs),
        "via_count": len(vias),
        "dual_gnd_via_count": dual_gnd_via_count,
        "l2_antipad_count": len(antipads),
        "rf_soldermask_removal_strips": len(rf_mask_widths),
        "rf_soldermask_min_width_mm": round(min(rf_mask_widths, default=0.0), 3),
        "fcu_cpwg_gnd_pour_present": fcu_cpwg_pour_ok,
        "min_copper_clearance_mm": round(min_clr, 4),
        "clearance_violations_count": len(clr_violations),
        "clearance_violations_sample": clr_violations[:10],
        "min_trace_width_mm": round(min_trace_w, 4),
        "min_via_drill_mm": round(min_via_drill, 4),
        "min_via_annular_ring_mm": round(min_annular, 4),
        "samtec_header_min_drill_mm": round(samtec_min_drill, 4),
        "min_board_edge_clearance_mm": round(min_edge_clr, 4),
        "min_mlcc_edge_clearance_mm": round(min_mlcc_edge_clr, 3),
        "min_mlcc_mh_clearance_mm": round(min_mlcc_mh_clr, 3),
        "mlcc_stress_violations": mlcc_stress_violations,
        "decap_proximity_to_u23_mm": decap_dist,
        "courtyard_overlaps": fp_overlaps,
        "open_nets_count": len(open_nets),
        "open_nets": open_nets[:10],
        "silkscreen_overlaps_count": len(silk_overlaps),
        "silkscreen_overlaps_sample": silk_overlaps[:10],
        "missing_pin1_dots": missing_pin1,
        "fiducial_top_asymmetry_mm": round(top_asym_mm, 3),
        "fiducial_bot_asymmetry_mm": round(bot_asym_mm, 3),
        "fiducial_keepout_violations": fid_keepout_violations,
        "mh_cu_violations": mh_cu_violations,
        "paste_exclusion_violations": paste_violations,
        "u20_thermal_pad_paste_coverage_pct": u20_paste_area_pct,
        "vip_non_thermal_violations": vip_violations,
        "analog_tp28_to_tpg3_mm": tp28_tpg3_dist,
        "min_testpoint_spacing_mm": round(min_tp_spacing, 3),
        "rf_lengths_mm": rf_lengths,
        "site4_probe_keepout_box_mm": [kp_x1, kp_y1, kp_x2, kp_y2],
        "min_tall_component_se_clearance_mm": round(min_tall_se_clear, 3),
        "probe_keepout_intrusions": probe_intrusions,
        "checks": checks,
        "pass": bool(all(checks.values())),
    }


def run_drc_mutation_tests(
    pcb_text, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components
) -> Dict:
    """Non-vacuity mutation tests proving our geometric copper, CCW & DFM DRC catches real defects."""
    segs_m1 = list(segs) + [SegObj("PAD_TXN", "F.Cu", 42.0, 58.0, 42.0, 62.0, 0.20, "mut_short")]
    r1 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs_m1, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components)

    segs_m2 = list(segs) + [SegObj("GND", "B.Cu", 15.0, 45.0, 16.0, 45.0, 0.080, "mut_thin")]
    r2 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs_m2, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components)

    rf_m3 = dict(rf_lengths, TX_delta_mm=0.25)
    r3 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias, antipads, rf_m3, bom_csv, erc_json, sch_components)

    bad_fp = FootprintObj("JP_BAD", "MUT", "MUT", "MUT", 56.0, 44.0, 0.0, 8.5, 2.5, 5.0, [], ref_silk_visible=False)
    r4 = run_strict_pcb_drc(pcb_text, list(fps) + [bad_fp], net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components)

    bad_silk_fps = list(fps)
    tp20_idx = next(i for i, f in enumerate(bad_silk_fps) if f.ref == "TP20")
    t0 = bad_silk_fps[tp20_idx]
    bad_silk_fps[tp20_idx] = FootprintObj(
        t0.ref, t0.value, t0.mpn, t0.fp_name, t0.cx, t0.cy, t0.rot, t0.height_mm, t0.body_w, t0.body_h,
        t0.pads, t0.side, t0.board_only, t0.pin1_dot, (t0.cx, t0.cy), True, t0.segmented_paste,
    )
    r5 = run_strict_pcb_drc(pcb_text, bad_silk_fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components)

    sym_fps = list(fps)
    f3_idx = next(i for i, f in enumerate(sym_fps) if f.ref == "FID3")
    f3 = sym_fps[f3_idx]
    sym_fps[f3_idx] = FootprintObj(
        f3.ref, f3.value, f3.mpn, f3.fp_name, BOARD_W / 2.0, f3.cy, f3.rot, f3.height_mm, f3.body_w, f3.body_h,
        f3.pads, f3.side, f3.board_only, f3.pin1_dot, f3.ref_silk_pos, f3.ref_silk_visible, f3.segmented_paste,
    )
    r6 = run_strict_pcb_drc(pcb_text, sym_fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components)

    # M7: Mutate J21 rotation from +90 CCW back to +270 (pointing off-board under KiCad 8 CCW!)
    bad_ccw_txt = pcb_text.replace("(at 42 65 90)", "(at 42 65 270)", 1)
    r7 = run_strict_pcb_drc(bad_ccw_txt, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_components)

    muts = {
        "m1_copper_short_caught": (not r1["checks"]["copper_clearance_ge_0p127mm_zero_shorts"]),
        "m2_under_width_trace_caught": (not r2["checks"]["min_trace_width_ge_0p127mm"]),
        "m3_rf_length_skew_caught": (not r3["checks"]["rf_diff_length_match_le_0p05mm"]),
        "m4_probe_keepout_intrusion_caught": (not r4["checks"]["site4_probe_keepout_ge_12mm_zero_intrusions"]),
        "m5_silkscreen_pad_overlap_caught": (not r5["checks"]["silkscreen_zero_pad_drill_overlaps"]),
        "m6_symmetric_fiducials_caught": (not r6["checks"]["fiducials_6x_asymmetric_top_bot_3mm_keepout_ok"]),
        "m7_kicad8_ccw_offboard_flip_caught": (not r7["checks"]["independent_raw_kicad8_ccw_reparse_0shorts_0opens_0offboard_ok"]),
    }
    muts["pass"] = bool(all(muts.values()))
    return muts


def _count_nans(obj) -> int:
    if isinstance(obj, dict):
        return sum(_count_nans(v) for v in obj.values())
    if isinstance(obj, list):
        return sum(_count_nans(v) for v in obj)
    if isinstance(obj, float) and not math.isfinite(obj):
        return 1
    return 0
