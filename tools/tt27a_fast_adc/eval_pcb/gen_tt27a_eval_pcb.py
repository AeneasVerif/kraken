#!/usr/bin/env python3
"""TT27a Fast ADC Companion Evaluation Carrier (Rev 1.1) —
Openable KiCad 8 (.kicad_pcb) 4-Layer Layout Generator + Independent S-Expr DRC Verifier.

Generates under eval_pcb/tt27a_eval_carrier/:
  - tt27a_eval_carrier.kicad_pcb (<= 100 KiB, KiCad 8 version 20240108, 100 x 70 mm)
      4-layer Rogers RO4350B / Isola 370HR ENIG stackup:
        F.Cu (L1):   50 Ohm CPWG SMAs, 50 Ohm 0.4-500 MHz TC1-1T+ RF balun (AT224-1A),
                     100% coupled 100 Ohm length-matched diff UA0/UA1, guard-ringed UA4
        In1.Cu (L2): Solid unbroken GND plane + 5x full-length SMA antipads + T1 core cutout
                     + 4x M3 mounting-hole keepouts + L2/L3 marker keepout
        In2.Cu (L3): 4 strictly disjoint (>=1.0mm) power planes (V5P, V5A, V3V3, VDPWR)
                     + 4x M3 mounting-hole keepouts
        B.Cu (L4):   Low-speed digital escape, SMA straddle GND legs, bottom fiducials,
                     mirrored B.SilkS
      Exact manufacturer-PDF footprints for J1 (USB4125-GF-A 4 oblong shield legs), J2-J6
      (142-0701-851 F.Cu + B.Cu straddle legs), U3 (TPS7A9401DSCR WSON-10 w/ 2x2 segmented
      stencil paste), U4 (INA228AIDGSR VSSOP-10), T1 (TC1-1T+ AT224-1A), U6 (OPA2320),
      D3/D4 (BAT54SDW SOT-363), U9/U10/U13/U14 (USBLC6-4SC6 SOT-23-6).
      Exact KiCad 8 CCW Y-down rotation transform + explicit absolute pad angles.
  - tt27a_eval_drc_report.json
      Independent S-expression re-parse geometric DRC (seg-seg, seg-via, seg-pad incl. NC/FID,
      via-via, via-pad, pad-pad, edge clearance, shortest-path Dijkstra diff skew, MH L2/L3
      keepouts, segmented paste, universal >=1.5mm^2 paste reduction, collision-free silkscreen,
      Union-Find 70/70 net connectivity) + 8/8 non-vacuity mutation tests.

Zero hardcoded user paths or workspace UUIDs.
"""
from __future__ import annotations

import argparse
import heapq
import json
import math
import re
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "eval_pcb"))
import gen_tt27a_eval_kicad as sch_gen  # noqa: E402

OUT_DIR = ROOT / "eval_pcb" / "tt27a_eval_carrier"
from pcb_footprints import (  # noqa: E402
    ALL_CU, BOARD_H, BOARD_W, FIDUCIALS, L3_POWER_ZONES, MAX_FILE_BYTES,
    MH_DRILL, MH_KEEPOUT_R, MIN_CLR, MIN_EDGE_CLR, MIN_W, MOUNTING_HOLES,
    OUT_DIR, PLANE_NETS, PWR_W, RF_DIFF_S, RF_DIFF_W, RF_SE_W, SIG_W,
    VIA_DIA, VIA_DRILL, FootprintObj, KeepoutObj, PadObj, SegObj, ViaObj,
    _f, _f3, _make_pad, _point_in_zone, _rot_pt_kicad, _seg_rect_dist_mod,
    _seg_to_seg_dist, build_placements_and_footprints, emit_kicad_pcb,
    place_collision_free_silkscreen,
)
from pcb_drc_verifier import (  # noqa: E402
    _parse_sexpr, run_drc_mutation_tests, run_strict_drc,
)


def route_board(fps: List[FootprintObj], boost_nets: Tuple[str, ...] = ()) -> Tuple[List[SegObj], List[ViaObj], List[KeepoutObj], List[Tuple[float, float]]]:
    segs: List[SegObj] = []
    vias: List[ViaObj] = []
    keepouts: List[KeepoutObj] = []
    guard_pts: List[Tuple[float, float]] = []

    fp_by_ref = {f.ref: f for f in fps}
    pads_by_net: Dict[str, List[PadObj]] = defaultdict(list)
    all_pads: List[PadObj] = []
    for f in fps:
        for p in f.pads:
            if p.paste_only: continue
            all_pads.append(p)
            if p.net:
                pads_by_net[p.net].append(p)

    def _find_pad(ref: str, pnum: str, layer: Optional[str] = None) -> PadObj:
        return next(p for p in fp_by_ref[ref].pads if p.num == pnum and not p.paste_only and (layer is None or layer in p.layers))

    # 1. Explicit full-length L2 SMA antipads (2.60 x 1.20 mm covering 100% of 2.30mm launch pad!) + twin GND vias + T1 cutout + MH1-MH4 L2/L3 keepouts!
    for jref in ("J2", "J3", "J4", "J5", "J6"):
        jf = fp_by_ref[jref]
        if jf.cy == BOARD_H:
            keepouts.append(KeepoutObj(f"AP_L2_{jref}", ("In1.Cu",), jf.cx, BOARD_H - 1.30, 1.20, 2.60))
            for dx in (-2.54, +2.54):
                vias.append(ViaObj("GND", round(jf.cx + dx, 2), round(BOARD_H - 2.0, 2), tag=f"sma_{jref}"))
        elif jf.cy == 0.0:
            keepouts.append(KeepoutObj(f"AP_L2_{jref}", ("In1.Cu",), jf.cx, 1.30, 1.20, 2.60))
            for dx in (-2.54, +2.54):
                vias.append(ViaObj("GND", round(jf.cx + dx, 2), 2.0, tag=f"sma_{jref}"))
        elif jf.cx == BOARD_W:
            keepouts.append(KeepoutObj(f"AP_L2_{jref}", ("In1.Cu",), BOARD_W - 1.30, jf.cy, 2.60, 1.20))
            for dy in (-2.54, +2.54):
                vias.append(ViaObj("GND", round(BOARD_W - 2.0, 2), round(jf.cy + dy, 2), tag=f"sma_{jref}"))
    t1f = fp_by_ref["T1"]
    keepouts.append(KeepoutObj("AP_L2_T1_MAG", ("In1.Cu",), t1f.cx, t1f.cy, 4.4, 5.2))
    # Explicit 6.6 x 6.6 mm inner-layer keepout zones on BOTH L2 (GND) & L3 (Power) around all 4 isolated M3 mounting holes!
    for mref, mx, my in MOUNTING_HOLES:
        keepouts.append(KeepoutObj(f"KP_{mref}", ("In1.Cu", "In2.Cu"), mx, my, 6.6, 6.6))
    # Keepout window on L2/L3 for copper layer-order markers L1-L4 so L2/L3 text is never a floating island inside a pour!
    keepouts.append(KeepoutObj("KP_L23_MARK", ("In1.Cu", "In2.Cu"), 41.0, 67.5, 13.0, 2.8))

    # 2. Solid thermal heatsink vias inside U3.11 (TPS7A94)
    u3f = fp_by_ref["U3"]
    for dy in (-0.65, 0.0, +0.65):
        vias.append(ViaObj("GND", round(u3f.cx, 2), round(u3f.cy + dy, 2), tag="th_U3", solid_thermal=True))

    # 3. Hand-routed RF CPWG (0.483mm), 100%-Coupled Matched 100 Ohm Diff Pair (UA0/UA1), Guard-Ringed UA4, & J1 GND vias
    j2_1, t1_6 = _find_pad("J2", "1"), _find_pad("T1", "6")
    segs.append(SegObj("VIN", "F.Cu", j2_1.gx, j2_1.gy, j2_1.gx, t1_6.gy, RF_SE_W, tag="rf_vin"))
    if abs(j2_1.gx - t1_6.gx) > 1e-4:
        segs.append(SegObj("VIN", "F.Cu", j2_1.gx, t1_6.gy, t1_6.gx, t1_6.gy, RF_SE_W, tag="rf_vin"))
    # J3 (South -> straight NORTH first to clear GND wings!), J5 (East -> West), J6 (North -> South)
    j3_1, r25_1 = _find_pad("J3", "1"), _find_pad("R25", "1")
    segs.append(SegObj("RC_I", "F.Cu", j3_1.gx, j3_1.gy, j3_1.gx, r25_1.gy, RF_SE_W, tag="rf_J3"))
    segs.append(SegObj("RC_I", "F.Cu", j3_1.gx, r25_1.gy, r25_1.gx, r25_1.gy, RF_SE_W, tag="rf_J3"))
    j4_1, rn10_3 = _find_pad("J4", "1"), _find_pad("RN10", "3")
    segs.append(SegObj("RC_O", "F.Cu", j4_1.gx, j4_1.gy, 93.0, j4_1.gy, RF_SE_W, tag="rf_J4"))
    segs.append(SegObj("RC_O", "F.Cu", 93.0, j4_1.gy, 93.0, rn10_3.gy, RF_SE_W, tag="rf_J4"))
    segs.append(SegObj("RC_O", "F.Cu", 93.0, rn10_3.gy, rn10_3.gx, rn10_3.gy, RF_SE_W, tag="rf_J4"))
    for sref, rref, rpin, nn in (("J5", "R26", "2", "AT_S"), ("J6", "R28", "1", "EC_S")):
        sp, rp = _find_pad(sref, "1"), _find_pad(rref, rpin)
        if abs(sp.gx - rp.gx) > 1e-4: segs.append(SegObj(nn, "F.Cu", sp.gx, sp.gy, rp.gx, sp.gy, RF_SE_W, tag=f"rf_{sref}"))
        if abs(sp.gy - rp.gy) > 1e-4: segs.append(SegObj(nn, "F.Cu", rp.gx, sp.gy, rp.gx, rp.gy, RF_SE_W, tag=f"rf_{sref}"))

    # Symmetric T1 -> R45 -> R23/R24 -> C20 -> 100%-coupled matched 100 Ohm Diff Pair UA0/UA1 -> J8.21/22!
    # Standard F.Cu 2x14 J8 chirality: J8.21 (UA0) @ (76.89, 47.27) South, J8.22 (UA1) @ (76.89, 44.73) North!
    # Coupled trunks at x_p = 75.50, x_n = 76.12 (0.365mm W, 0.250mm gap, center-to-center = 0.620mm)!
    # UA0 jogs cleanly WEST at y=50.2..49.0 -> East to 76.89 at y=48.45 -> straight North into J8.21 (47.27)!
    # UA1 runs straight East at y=49.25 into the 1.14mm corridor x=78.16 between J8.21/22 & J8.23/24 -> North to 44.73 -> West into J8.22!
    r23_2, r24_2 = _find_pad("R23", "2"), _find_pad("R24", "2")
    c20_1, c20_2 = _find_pad("C20", "1"), _find_pad("C20", "2")
    j8_21, j8_22 = _find_pad("J8", "21"), _find_pad("J8", "22")
    d3_6, d3_3 = _find_pad("D3", "6"), _find_pad("D3", "3")
    x_p, x_n = 75.50, 76.12
    x_corr = 78.16  # Dead center of J8.21/22 (76.89) and J8.23/24 (79.43): 0.388mm Cu clearance on BOTH sides!
    y_entry = 52.35
    y_ua0_e, y_ua1_e = 48.55, 49.25
    # Exact electrical lengths R23.2->J8.21 vs R24.2->J8.22 -> match UA0 via clean westward jog (|dL| <= 0.015mm)!
    ln_tot = ((r24_2.gy - y_entry) + abs(r24_2.gx - x_n) + (y_entry - y_ua1_e)
              + (x_corr - x_n) + (y_ua1_e - j8_22.gy) + (x_corr - j8_22.gx))
    lp_base = ((r23_2.gy - y_entry) + abs(x_p - r23_2.gx) + (y_entry - y_ua0_e)
               + (j8_21.gx - x_p) + (y_ua0_e - j8_21.gy))
    jog_p = (ln_tot - lp_base) / 2.0
    xj_p = round(x_p - jog_p, 2)
    segs.extend([
        # UA0 (100% F.Cu, clean westward length-match jog at y=50.1..49.1, zero crossings!)
        SegObj("UA0", "F.Cu", r23_2.gx, r23_2.gy, r23_2.gx, y_entry, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", r23_2.gx, y_entry, x_p, y_entry, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", x_p, y_entry, x_p, 50.10, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", x_p, 50.10, xj_p, 50.10, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", xj_p, 50.10, xj_p, 49.10, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", xj_p, 49.10, x_p, 49.10, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", x_p, 49.10, x_p, y_ua0_e, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", x_p, y_ua0_e, j8_21.gx, y_ua0_e, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", j8_21.gx, y_ua0_e, j8_21.gx, j8_21.gy, RF_DIFF_W, tag="diff_vinp"),
        SegObj("UA0", "F.Cu", x_p, c20_1.gy, c20_1.gx, c20_1.gy, SIG_W, tag="diff_vinp_s"),
        # UA1 (coupled side-by-side at x_n=76.12 -> clean corridor x=78.16 -> North into J8.22!)
        SegObj("UA1", "F.Cu", r24_2.gx, r24_2.gy, r24_2.gx, y_entry, RF_DIFF_W, tag="diff_vinn"),
        SegObj("UA1", "F.Cu", r24_2.gx, y_entry, x_n, y_entry, RF_DIFF_W, tag="diff_vinn"),
        SegObj("UA1", "F.Cu", x_n, y_entry, x_n, y_ua1_e, RF_DIFF_W, tag="diff_vinn"),
        SegObj("UA1", "F.Cu", x_n, y_ua1_e, x_corr, y_ua1_e, RF_DIFF_W, tag="diff_vinn"),
        SegObj("UA1", "F.Cu", x_corr, y_ua1_e, x_corr, j8_22.gy, RF_DIFF_W, tag="diff_vinn"),
        SegObj("UA1", "F.Cu", x_corr, j8_22.gy, j8_22.gx, j8_22.gy, RF_DIFF_W, tag="diff_vinn"),
        SegObj("UA1", "F.Cu", x_n, c20_2.gy, c20_2.gx, c20_2.gy, SIG_W, tag="diff_vinn_s"),
        # D3.3 (UA1) routed cleanly around south of D3 without touching D3.1(GND)/D3.2(UA2)!
        SegObj("UA1", "F.Cu", x_n, y_entry, 77.80, y_entry, SIG_W, tag="diff_vinn_s"),
        SegObj("UA1", "F.Cu", 77.80, y_entry, 77.80, 54.80, SIG_W, tag="diff_vinn_s"),
        SegObj("UA1", "F.Cu", 77.80, 54.80, d3_3.gx, 54.80, SIG_W, tag="diff_vinn_s"),
        SegObj("UA1", "F.Cu", d3_3.gx, 54.80, d3_3.gx, d3_3.gy, SIG_W, tag="diff_vinn_s"),
    ])
    # Tap D3.6 (UA0) cleanly via B.Cu from (74.0, 50.8) -> (d3_6.gx, 50.8) (clear of UA0 jog at y=50.1..49.1!)
    vp1, vp2 = (74.0, 50.8), (round(d3_6.gx, 2), 50.8)
    segs.extend([
        SegObj("UA0", "F.Cu", x_p, 50.8, vp1[0], vp1[1], SIG_W, tag="diff_vinp_s"),
        SegObj("UA0", "B.Cu", vp1[0], vp1[1], vp2[0], vp2[1], SIG_W, tag="diff_vinp_s"),
        SegObj("UA0", "F.Cu", vp2[0], vp2[1], d3_6.gx, d3_6.gy, SIG_W, tag="diff_vinp_s"),
    ])
    vias.append(ViaObj("UA0", vp1[0], vp1[1], tag="dp_v"))
    vias.append(ViaObj("UA0", vp2[0], vp2[1], tag="dp_v"))

    # Guard-ringed UA4 (J8.26 North @ 81.97, 44.73 -> north to y=42.6 -> east to x=86.6 -> south to y=49.0 -> U6.5 @ 88.325, 49.0!)
    j8_26, u6_5 = _find_pad("J8", "26"), _find_pad("U6", "5")
    y_at, x_at = 42.60, 86.60
    segs.extend([
        SegObj("UA4", "F.Cu", j8_26.gx, j8_26.gy, j8_26.gx, y_at, SIG_W, tag="atest_hz"),
        SegObj("UA4", "F.Cu", j8_26.gx, y_at, x_at, y_at, SIG_W, tag="atest_hz"),
        SegObj("UA4", "F.Cu", x_at, y_at, x_at, u6_5.gy, SIG_W, tag="atest_hz"),
        SegObj("UA4", "F.Cu", x_at, u6_5.gy, u6_5.gx, u6_5.gy, SIG_W, tag="atest_hz"),
    ])
    gx_l, gx_r = round(j8_26.gx - 0.60, 2), round(j8_26.gx + 0.60, 2)
    gy_o, gy_i = 42.00, 43.20
    gx_o, gx_i = 87.20, 86.00
    segs.extend([
        SegObj("GND", "F.Cu", gx_l, 43.40, gx_l, gy_o, SIG_W, tag="guard_atest"),
        SegObj("GND", "F.Cu", gx_l, gy_o, gx_o, gy_o, SIG_W, tag="guard_atest"),
        SegObj("GND", "F.Cu", gx_o, gy_o, gx_o, 48.20, SIG_W, tag="guard_atest"),
        SegObj("GND", "F.Cu", gx_r, 43.40, gx_r, gy_i, SIG_W, tag="guard_atest"),
        SegObj("GND", "F.Cu", gx_r, gy_i, gx_i, gy_i, SIG_W, tag="guard_atest"),
        SegObj("GND", "F.Cu", gx_i, gy_i, gx_i, 49.60, SIG_W, tag="guard_atest"),
    ])
    vias.append(ViaObj("GND", gx_l, gy_o, tag="grd_v"))
    vias.append(ViaObj("GND", gx_i, 49.60, tag="grd_v"))
    guard_pts.extend([(gx_l, gy_o), (gx_o, gy_o), (gx_i, 49.60)])

    # Connect J1 USB-C SMD GND pins (A12, B12) straight to adjacent shield PTH legs S4, S3 (ZERO extra vias!)
    for spn, shn in (("B12", "S3"), ("A12", "S4")):
        gp, sh = _find_pad("J1", spn), _find_pad("J1", shn)
        segs.append(SegObj("GND", "F.Cu", gp.gx, gp.gy, sh.gx, sh.gy, PWR_W, tag="j1_g"))

    # Direct F.Cu bridges on adjacent same-net pins (saves redundant fine-pitch vias!)
    bridged_skip: Set[Tuple[str, str]] = set()
    for ref, p1, p2, nn, bw in (
        ("U3", "1", "2", "V5P", 0.22),
        ("U3", "8", "9", "VD_LDO", 0.22),
        ("U3", "9", "10", "VD_LDO", 0.22),
        ("U4", "1", "2", "GND", 0.20),
        ("U5", "5", "6", "VR25", 0.20),
        ("U5", "7", "8", "GND", 0.20),
        ("U6", "6", "7", "AT_B", 0.20),
        ("D3", "2", "5", "UA2", 0.20),
        ("D4", "2", "5", "UA2", 0.20),
        ("RN2", "6", "7", "GND", 0.20),
        ("RN2", "7", "8", "GND", 0.20),
        ("RN3", "3", "4", "GND", 0.20),
        ("RN11", "3", "4", "V3V3", 0.20),
        ("RN5", "3", "4", "V3V3", 0.20),
        ("RN6", "3", "4", "GND", 0.20),
        ("RN7", "3", "4", "GND", 0.20),
        ("RN9", "2", "4", "EC_AC", 0.20),
    ):
        a, b = _find_pad(ref, p1), _find_pad(ref, p2)
        segs.append(SegObj(nn, "F.Cu", a.gx, a.gy, b.gx, b.gy, bw, tag="br"))
        bridged_skip.add((ref, p1))

    pre_routed = {"VIN", "UA0", "UA1", "UA4", "AT_S", "RC_O"}
    used_vias: Set[Tuple[int, int]] = {(int(round(v.x * 10)), int(round(v.y * 10))) for v in vias}
    f_segs: List[SegObj] = [s for s in segs if s.layer == "F.Cu"]
    b_segs: List[SegObj] = [s for s in segs if s.layer == "B.Cu"]

    def _seg_dist_pt(px, py, x1, y1, x2, y2):
        dx, dy = x2 - x1, y2 - y1
        l2 = dx * dx + dy * dy
        if l2 < 1e-12: return math.hypot(px - x1, py - y1)
        t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / l2))
        return math.hypot(px - (x1 + t * dx), py - (y1 + t * dy))

    def pad_clear(x, y, net, r=0.40, b_ex=0.22, v_sp=0.82):
        if x < 1.0 or x > BOARD_W - 1.0 or y < 1.0 or y > BOARD_H - 1.0: return False
        for _, mx, my in MOUNTING_HOLES:
            if math.hypot(x - mx, y - my) < MH_KEEPOUT_R + 0.55: return False
        for _, _, fx, fy in FIDUCIALS:
            if math.hypot(x - fx, y - fy) < 1.60: return False
        for p in all_pads:
            if p.net == net and p.kind == "smd":
                if abs(x - p.gx) < p.sx / 2.0 + 0.24 and abs(y - p.gy) < p.sy / 2.0 + 0.24: return False
                continue
            # Also protect unnetted / NC / fiducial pads!
            if p.net != net and abs(x - p.gx) < p.sx / 2.0 + r and abs(y - p.gy) < p.sy / 2.0 + r:
                return False
        for vx, vy in used_vias:
            if math.hypot(x - vx / 10.0, y - vy / 10.0) < v_sp: return False
        for s in b_segs:
            if s.net != net and _seg_dist_pt(x, y, s.x1, s.y1, s.x2, s.y2) < VIA_DIA / 2.0 + s.width / 2.0 + MIN_CLR + b_ex:
                return False
        for s in f_segs:
            if s.net != net and _seg_dist_pt(x, y, s.x1, s.y1, s.x2, s.y2) < VIA_DIA / 2.0 + s.width / 2.0 + MIN_CLR + 0.05:
                return False
        return True

    def _seg_clear(layer, x1, y1, x2, y2, w, net):
        clr = MIN_CLR + 0.025
        if min(x1, x2) < 1.0 or max(x1, x2) > BOARD_W - 1.0 or min(y1, y2) < 1.0 or max(y1, y2) > BOARD_H - 1.0: return False
        for _, mx, my in MOUNTING_HOLES:
            if _seg_dist_pt(mx, my, x1, y1, x2, y2) < MH_KEEPOUT_R + w / 2.0 + 0.25: return False
        for _, flay, fx, fy in FIDUCIALS:
            if flay == layer and _seg_dist_pt(fx, fy, x1, y1, x2, y2) < 1.45 + w / 2.0: return False
        for p in all_pads:
            if p.net == net: continue
            if layer in p.layers and _seg_rect_dist_mod(x1, y1, x2, y2, p.gx, p.gy, p.sx / 2.0, p.sy / 2.0) < w / 2.0 + clr:
                return False
        for v in vias:
            if v.net != net and _seg_dist_pt(v.x, v.y, x1, y1, x2, y2) < v.dia / 2.0 + w / 2.0 + clr:
                return False
        for s in (b_segs if layer == "B.Cu" else f_segs):
            if s.net == net: continue
            # Extra 3*S clearance around UA0/UA1 differential pair!
            ex_c = 0.12 if (s.net in ("UA0", "UA1") or net in ("UA0", "UA1")) and not ({s.net, net} <= {"UA0", "UA1"}) else 0.0
            pad_d = (s.width + w) / 2.0 + clr + ex_c
            if max(x1, x2) + pad_d < min(s.x1, s.x2) or min(x1, x2) - pad_d > max(s.x1, s.x2): continue
            if max(y1, y2) + pad_d < min(s.y1, s.y2) or min(y1, y2) - pad_d > max(s.y1, s.y2): continue
            if _seg_to_seg_dist(x1, y1, x2, y2, s.x1, s.y1, s.x2, s.y2) < pad_d: return False
        return True

    def _escape_to_via(p, net, zone=None, w_pref=None):
        if p.kind == "thru_hole": return (p.gx, p.gy)
        sw = 0.160 if min(p.sx, p.sy) <= 0.35 else (w_pref or SIG_W)
        pf = fp_by_ref[p.ref]
        ox = -1.0 if p.gx < pf.cx - 0.1 else (1.0 if p.gx > pf.cx + 0.1 else 0.0)
        oy = -1.0 if p.gy < pf.cy - 0.1 else (1.0 if p.gy > pf.cy + 0.1 else 0.0)
        oy_pref = -1.0 if p.gy < pf.cy else 1.0
        ox_pref = -1.0 if p.gx < pf.cx else 1.0
        cands = []
        if ox != 0.0 and p.sx >= p.sy:
            bd = max(1.0, round((3.2 - 1.3 * abs(p.gy - pf.cy)) * 5.0) / 5.0) if min(p.sx, p.sy) <= 0.36 else 1.0
            for d1 in [round(bd + o, 1) for o in (0.0, 0.8, 1.6, 2.6, 3.8, 5.0)] + [0.8, 1.2, 2.0]:
                ex, vy = round((p.gx + ox * d1) * 5.0) / 5.0, round(p.gy * 5.0) / 5.0
                cands.append(([(p.gx, p.gy), (ex, vy)], ex, vy))
        elif oy != 0.0:
            bd = max(1.0, round((2.8 - 1.2 * abs(p.gx - pf.cx)) * 5.0) / 5.0) if min(p.sx, p.sy) <= 0.36 else 1.0
            for d1 in [round(bd + o, 1) for o in (0.0, 0.8, 1.6, 2.6, 3.8, 5.0)] + [0.8, 1.2, 2.0]:
                vx, ey = round(p.gx * 5.0) / 5.0, round((p.gy + oy * d1) * 5.0) / 5.0
                cands.append(([(p.gx, p.gy), (vx, ey)], vx, ey))
            if ox != 0.0:
                for d1 in (1.0, 1.6, 2.2, 3.2, 4.4):
                    ex, vy = round((p.gx + ox * d1) * 5.0) / 5.0, round(p.gy * 5.0) / 5.0
                    cands.append(([(p.gx, p.gy), (ex, vy)], ex, vy))
        for dist in (0.8, 1.0, 1.6, 2.0, 2.8, 3.8, 5.0):
            for dx, dy in ((0, oy_pref * dist), (0, -oy_pref * dist), (ox * dist if ox else -dist, 0), (-ox * dist if ox else dist, 0),
                           (-dist * 0.7, -dist * 0.7), (dist * 0.7, -dist * 0.7), (-dist * 0.7, dist * 0.7), (dist * 0.7, dist * 0.7)):
                vx, vy = round((p.gx + dx) * 5.0) / 5.0, round((p.gy + dy) * 5.0) / 5.0
                cands.append(([(p.gx, p.gy), (vx, vy)], vx, vy))
        if ox != 0.0 and p.sx >= p.sy:
            for d1 in (1.2, 2.0, 3.0, 4.2, 5.6, 7.0):
                ex = round((p.gx + ox * d1) * 5.0) / 5.0
                for dy in (oy_pref * 0.6, oy_pref * 1.0, oy_pref * 1.6, oy_pref * 2.6, oy_pref * 4.0, -oy_pref * 0.6, -oy_pref * 1.6, -oy_pref * 3.0):
                    vy = round((p.gy + dy) * 5.0) / 5.0
                    cands.append(([(p.gx, p.gy), (ex, p.gy), (ex, vy)], ex, vy))
        elif oy != 0.0:
            for d1 in (1.2, 2.0, 3.0, 4.2, 5.6, 7.0):
                ey = round((p.gy + oy * d1) * 5.0) / 5.0
                for dx in (ox_pref * 0.6, ox_pref * 1.0, ox_pref * 1.6, ox_pref * 2.6, ox_pref * 4.0, -ox_pref * 0.6, -ox_pref * 1.6, -ox_pref * 3.0):
                    vx = round((p.gx + dx) * 5.0) / 5.0
                    cands.append(([(p.gx, p.gy), (p.gx, ey), (vx, ey)], vx, ey))
        for b_ex, v_sp in ((0.22, 0.82), (0.04, 0.65)):
            for pts, vx, vy in cands:
                if zone is not None and not _point_in_zone(vx, vy, zone): continue
                if not pad_clear(vx, vy, net, r=0.40, b_ex=b_ex, v_sp=v_sp): continue
                if all((abs(ax - bx) < 1e-4 and abs(ay - by) < 1e-4) or _seg_clear("F.Cu", ax, ay, bx, by, sw, net)
                       for (ax, ay), (bx, by) in zip(pts[:-1], pts[1:])):
                    used_vias.add((int(round(vx * 10)), int(round(vy * 10))))
                    for (ax, ay), (bx, by) in zip(pts[:-1], pts[1:]):
                        if abs(ax - bx) > 1e-4 or abs(ay - by) > 1e-4:
                            st = SegObj(net, "F.Cu", ax, ay, bx, by, sw, tag="vs")
                            f_segs.append(st); segs.append(st)
                    vias.append(ViaObj(net, vx, vy, tag="pv" if zone or net == "GND" else "sv"))
                    return (vx, vy)
        return None

    # 4. Drop GND & L3 power plane vias (critical caps/ICs first, passives share via 1-seg straight lines!)
    plane_unlinked: Dict[str, List[PadObj]] = defaultdict(list)
    plane_linked: Dict[str, List[PadObj]] = defaultdict(list)
    for p in pads_by_net["GND"]:
        if p.kind == "thru_hole" or p.is_thermal_pad:
            plane_linked["GND"].append(p)
    for pname, zbox in L3_POWER_ZONES.items():
        for p in pads_by_net.get(pname, []):
            if p.kind == "thru_hole" and _point_in_zone(p.gx, p.gy, zbox):
                plane_linked[pname].append(p)

    def _try_share_or_drop(p: PadObj, net: str, zbox: Optional[Any], w: float) -> bool:
        is_crit = p.ref in ("C9", "C10", "C11", "C12", "C15", "C18")
        max_r = 3.2 if (is_crit and net != "GND") else (1.6 if is_crit else 18.0)
        targets: List[Tuple[float, float, float]] = []
        for v in vias:
            if v.net == net and not v.solid_thermal and (zbox is None or _point_in_zone(v.x, v.y, zbox)):
                d = math.hypot(p.gx - v.x, p.gy - v.y)
                if d <= max_r: targets.append((d, v.x, v.y))
        if not is_crit:
            for q in plane_linked.get(net, []):
                if q is p: continue
                d = math.hypot(p.gx - q.gx, p.gy - q.gy)
                if d <= max_r: targets.append((d, q.gx, q.gy))
        for _, tx, ty in sorted(targets):
            if _seg_clear("F.Cu", p.gx, p.gy, tx, ty, w, net):
                st = SegObj(net, "F.Cu", p.gx, p.gy, tx, ty, w, tag="sh")
                f_segs.append(st); segs.append(st)
                plane_linked[net].append(p)
                return True
        if _escape_to_via(p, net, zone=zbox, w_pref=w) is not None:
            plane_linked[net].append(p)
            return True
        return False

    def _near_zone(x, y, z, tol=4.5):
        return any(r[0] - tol <= x <= r[2] + tol and r[1] - tol <= y <= r[3] + tol for r in z[0])

    def _plane_prio(p: PadObj) -> int:
        if p.ref in ("C9", "C10", "C11", "C12", "C15", "C18"): return 0
        if p.ref.startswith("C"): return 1
        if p.ref in ("U2", "U3", "U4", "U5", "U6", "U8", "U11", "U12", "Y1", "T1"): return 2
        return 3

    for p in sorted(pads_by_net["GND"], key=_plane_prio):
        if p.kind == "thru_hole" or p.is_thermal_pad or p.edge_launch or (p.ref, p.num) in bridged_skip: continue
        if not _try_share_or_drop(p, "GND", None, SIG_W):
            plane_unlinked["GND"].append(p)
    for pname, zbox in L3_POWER_ZONES.items():
        for p in sorted(pads_by_net.get(pname, []), key=_plane_prio):
            if (p.ref, p.num) in bridged_skip: continue
            if p.kind == "thru_hole" and _point_in_zone(p.gx, p.gy, zbox): continue
            if p.kind == "smd" and _near_zone(p.gx, p.gy, zbox, 4.5):
                if _try_share_or_drop(p, pname, zbox, PWR_W): continue
            plane_unlinked[pname].append(p)

    # 4b. Pre-escape J7 north-row signal pins (even 4..14) straight NORTH on B.Cu cleanly
    hdr_stub_end: Dict[Tuple[str, str], Tuple[float, float]] = {}
    f_hdr_tip: Dict[Tuple[str, str], Tuple[float, float]] = {}
    hf = fp_by_ref["J7"]
    for idx_p, p in enumerate(hf.pads):
        if not p.net or p.net in PLANE_NETS or p.net in pre_routed or p.gy >= hf.cy:
            continue
        dist_e = 1.8 if ((idx_p // 2) % 2 == 0) else 3.0
        ex, ey = round(p.gx, 2), round(p.gy - dist_e, 2)
        if _seg_clear("B.Cu", p.gx, p.gy, ex, ey, SIG_W, p.net):
            st = SegObj(p.net, "B.Cu", p.gx, p.gy, ex, ey, SIG_W, tag="hdr_esc")
            b_segs.append(st); segs.append(st)
            hdr_stub_end[(p.ref, p.num)] = (ex, ey)

    # 4c. Pre-escape fine-pitch SMD IC signal pins (<= 0.65mm pitch) BEFORE general A*
    ic_via_end: Dict[Tuple[str, str], Tuple[float, float]] = {}
    high_curr = {"V5R", "V5F", "VD_LDO", "VD_SW"}
    for f in fps:
        if f.is_mechanical: continue
        for p in f.pads:
            if p.paste_only or p.kind != "smd" or not p.net or p.net in PLANE_NETS or p.net in pre_routed or (p.ref, p.num) in bridged_skip: continue
            if min(p.sx, p.sy) > 0.36: continue
            ps_n = pads_by_net[p.net]
            span_n = (max(q.gx for q in ps_n) - min(q.gx for q in ps_n)) + (max(q.gy for q in ps_n) - min(q.gy for q in ps_n))
            has_pth = any(q.kind == "thru_hole" for q in ps_n)
            if all("F.Cu" in q.layers for q in ps_n) and span_n <= 24.0 and len(ps_n) <= (5 if not has_pth else 4):
                continue
            pt = _escape_to_via(p, p.net, zone=None, w_pref=(PWR_W if p.net in high_curr else SIG_W))
            if pt is None:
                raise RuntimeError(f"Pre-escape failed for fine-pitch pin {p.ref}.{p.num} ({p.net})")
            ic_via_end[(p.ref, p.num)] = pt

    # 5. O(1) 0.20mm metric bitmaps (exact 1-decimal coords + 25% denser routing channels!)
    GRID = 0.20
    GX_MAX, GY_MAX = int(round(BOARD_W / GRID)) + 1, int(round(BOARD_H / GRID)) + 1
    b_occ = [["" for _ in range(GY_MAX)] for _ in range(GX_MAX)]
    f_occ = [["" for _ in range(GY_MAX)] for _ in range(GX_MAX)]

    def _m_disk(occ, cx, cy, r, own):
        for ix in range(max(0, int(math.floor((cx - r) / GRID))), min(GX_MAX, int(math.ceil((cx + r) / GRID)) + 1)):
            px = ix * GRID
            for iy in range(max(0, int(math.floor((cy - r) / GRID))), min(GY_MAX, int(math.ceil((cy + r) / GRID)) + 1)):
                if math.hypot(px - cx, iy * GRID - cy) <= r:
                    cur = occ[ix][iy]
                    if cur == "": occ[ix][iy] = own
                    elif cur != own: occ[ix][iy] = "__BLK__"

    def _m_box(occ, cx, cy, hx, hy, own):
        for ix in range(max(0, int(math.floor((cx - hx) / GRID))), min(GX_MAX, int(math.ceil((cx + hx) / GRID)) + 1)):
            for iy in range(max(0, int(math.floor((cy - hy) / GRID))), min(GY_MAX, int(math.ceil((cy + hy) / GRID)) + 1)):
                cur = occ[ix][iy]
                if cur == "": occ[ix][iy] = own
                elif cur != own: occ[ix][iy] = "__BLK__"

    def _m_seg(occ, x1, y1, x2, y2, w, own):
        ex_c = 0.12 if own in ("UA0", "UA1") else 0.0
        pad = w / 2.0 + 0.105 + MIN_CLR + 0.025 + ex_c
        for ix in range(max(0, int(math.floor((min(x1, x2) - pad) / GRID))), min(GX_MAX, int(math.ceil((max(x1, x2) + pad) / GRID)) + 1)):
            px = ix * GRID
            for iy in range(max(0, int(math.floor((min(y1, y2) - pad) / GRID))), min(GY_MAX, int(math.ceil((max(y1, y2) + pad) / GRID)) + 1)):
                if _seg_dist_pt(px, iy * GRID, x1, y1, x2, y2) <= pad:
                    cur = occ[ix][iy]
                    if cur == "": occ[ix][iy] = own
                    elif cur != own: occ[ix][iy] = "__BLK__"

    for occ in (f_occ, b_occ):
        for ix in range(GX_MAX):
            for iy in range(GY_MAX):
                if ix < 6 or ix > GX_MAX - 7 or iy < 6 or iy > GY_MAX - 7: occ[ix][iy] = "__BLK__"
        for _, mx, my in MOUNTING_HOLES: _m_disk(occ, mx, my, MH_KEEPOUT_R + 0.45, "__BLK__")
    for _, flay, fx, fy in FIDUCIALS: _m_disk(f_occ if flay == "F.Cu" else b_occ, fx, fy, 1.60, "__BLK__")
    for p in all_pads:
        if "F.Cu" in p.layers: _m_box(f_occ, p.gx, p.gy, p.sx / 2.0 + 0.26, p.sy / 2.0 + 0.26, p.net or "__BLK__")
        if "B.Cu" in p.layers: _m_box(b_occ, p.gx, p.gy, p.sx / 2.0 + 0.26, p.sy / 2.0 + 0.26, p.net or "__BLK__")
    for s in f_segs: _m_seg(f_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)
    for s in b_segs: _m_seg(b_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)
    for v in vias:
        _m_disk(f_occ, v.x, v.y, v.dia / 2.0 + 0.29, v.net)
        _m_disk(b_occ, v.x, v.y, v.dia / 2.0 + 0.29, v.net)

    synced_v, synced_f = len(vias), len(f_segs)
    def _sync_bitmaps():
        nonlocal synced_v, synced_f
        for v in vias[synced_v:]:
            _m_disk(f_occ, v.x, v.y, v.dia / 2.0 + 0.29, v.net)
            _m_disk(b_occ, v.x, v.y, v.dia / 2.0 + 0.29, v.net)
        for s in f_segs[synced_f:]:
            _m_seg(f_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)
        synced_v, synced_f = len(vias), len(f_segs)

    def _add_seg(s):
        segs.append(s)
        if s.layer == "B.Cu": b_segs.append(s); _m_seg(b_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)
        else: f_segs.append(s); _m_seg(f_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)

    def _mst_edges(pts):
        conn, rem, edges = [pts[0]], list(pts[1:]), []
        while rem:
            _, u, v = min((abs(u[0] - v[0]) + abs(u[1] - v[1]), u, v) for u in conn for v in rem)
            edges.append((u, v)); conn.append(v); rem.remove(v)
        return edges

    def _astar_2l(x1, y1, x2, y2, net, w, only_layer=None, max_exp=200000, s_both=True, e_both=True):
        sx, sy, tx, ty = int(round(x1 / GRID)), int(round(y1 / GRID)), int(round(x2 / GRID)), int(round(y2 / GRID))
        occs, lnames = (b_occ, f_occ), ("B.Cu", "F.Cu")
        h0 = 5 * (abs(sx - tx) + abs(sy - ty))
        if only_layer is not None:
            if only_layer == 1 and (not s_both or not e_both): return None
            pq, gscore = [(h0, 0, sx, sy, only_layer, -1)], {(sx, sy, only_layer): 0}
        elif not s_both:
            pq, gscore = [(h0, 0, sx, sy, 0, -1)], {(sx, sy, 0): 0}
        else:
            pq = [(h0, 0, sx, sy, 0, -1), (h0 + 16, 16, sx, sy, 1, -1)]
            gscore = {(sx, sy, 0): 0, (sx, sy, 1): 16}
        came, end_st, exp = {}, None, 0
        while pq and exp < max_exp:
            _, gc, cx, cy, cl, pd = heapq.heappop(pq)
            if ((cx, cy) == (tx, ty) or math.hypot(cx * GRID - x2, cy * GRID - y2) <= 0.30) and (e_both or cl == 0):
                end_st = (cx, cy, cl); break
            if gc > gscore.get((cx, cy, cl), 10**9): continue
            exp += 1
            occ = occs[cl]
            for di, (dx, dy) in enumerate(((1, 0), (-1, 0), (0, 1), (0, -1))):
                nx, ny = cx + dx, cy + dy
                if nx < 6 or nx >= GX_MAX - 6 or ny < 6 or ny >= GY_MAX - 6: continue
                ov = occ[nx][ny]
                if ov != "" and ov != net and (nx, ny) != (tx, ty): continue
                # Gentle Manhattan direction bias: B.Cu prefers vertical (N/S), F.Cu prefers horizontal (E/W)
                dir_cost = 4 if ((cl == 0 and dy != 0) or (cl == 1 and dx != 0)) else 5
                ng = gc + dir_cost + (0 if pd in (-1, di) else 24)
                st = (nx, ny, cl)
                if ng < gscore.get(st, 10**9):
                    gscore[st] = ng; came[st] = (cx, cy, cl)
                    heapq.heappush(pq, (ng + 5 * (abs(nx - tx) + abs(ny - ty)), ng, nx, ny, cl, di))
            if only_layer is None:
                nl = 1 - cl
                if (occs[nl][cx][cy] == "" and occs[cl][cx][cy] == ""
                        and all(occs[nl][cx + vx][cy + vy] in ("", net) and occs[cl][cx + vx][cy + vy] in ("", net)
                                for vx in (-1, 0, 1) for vy in (-1, 0, 1))):
                    ng = gc + 300
                    st = (cx, cy, nl)
                    if ng < gscore.get(st, 10**9):
                        gscore[st] = ng; came[st] = (cx, cy, cl)
                        heapq.heappush(pq, (ng + 5 * (abs(cx - tx) + abs(cy - ty)), ng, cx, cy, nl, -1))
        if end_st is None: return None
        raw, cur = [], end_st
        while cur in came:
            raw.append((round(cur[0] * GRID, 3), round(cur[1] * GRID, 3), cur[2])); cur = came[cur]
        raw.append((x1, y1, cur[2])); raw.reverse()
        if math.hypot(raw[-1][0] - x2, raw[-1][1] - y2) > 1e-4: raw.append((x2, y2, raw[-1][2]))
        out_s, out_v, run, cl = [], [], [(raw[0][0], raw[0][1])], raw[0][2]
        def flush(rlay, rpts):
            comp = [rpts[0]]
            for pt in rpts[1:]:
                if len(comp) >= 2 and ((abs(comp[-2][0] - comp[-1][0]) < 1e-4 and abs(comp[-1][0] - pt[0]) < 1e-4)
                                       or (abs(comp[-2][1] - comp[-1][1]) < 1e-4 and abs(comp[-1][1] - pt[1]) < 1e-4)):
                    comp[-1] = pt; continue
                comp.append(pt)
            lay_n = lnames[rlay]
            if len(comp) >= 3:
                simp, i = [comp[0]], 0
                while i < len(comp) - 1:
                    jumped = False
                    ax, ay = comp[i]
                    for j in range(len(comp) - 1, i + 1, -1):
                        bx, by = comp[j]
                        if _seg_clear(lay_n, ax, ay, bx, by, w, net):
                            simp.append((bx, by)); i = j; jumped = True; break
                    if not jumped:
                        simp.append(comp[i + 1]); i += 1
                comp = simp
            for a, b in zip(comp[:-1], comp[1:]):
                if abs(a[0] - b[0]) > 1e-4 or abs(a[1] - b[1]) > 1e-4:
                    if not _seg_clear(lay_n, a[0], a[1], b[0], b[1], w, net): return False
                    out_s.append((lay_n, a[0], a[1], b[0], b[1]))
            return True
        for rx, ry, rl in raw[1:]:
            if rl != cl:
                if not flush(cl, run): return None
                if not pad_clear(rx, ry, net, r=0.40, b_ex=0.04, v_sp=0.65): return None
                out_v.append((rx, ry)); run = [(rx, ry)]; cl = rl
            else:
                run.append((rx, ry))
        if not flush(cl, run): return None
        return (out_s, out_v)

    def _route_pts(pts, net, w, b_only_pts: Optional[Dict[Tuple[float, float], Tuple[float, float]]] = None, allow_diag: bool = False):
        if len(pts) < 2: return True
        b_only_pts = b_only_pts or {}
        _sync_bitmaps()
        tree_nodes: List[Tuple[float, float, bool]] = [(pts[0][0], pts[0][1], pts[0] not in b_only_pts)]
        rem = list(pts[1:])
        while rem:
            _, best_u, best_v = min((abs(u[0] - v[0]) + abs(u[1] - v[1]), u, v) for u in tree_nodes for v in rem)
            rem.remove(best_v)
            x1, y1, sb = best_u
            x2, y2 = best_v
            eb = (best_v not in b_only_pts)
            new_tree_pts: List[Tuple[float, float, bool]] = [(x2, y2, eb)]
            ok = False
            pref_lays = (("B.Cu", "F.Cu") if abs(x2 - x1) >= abs(y2 - y1) else ("F.Cu", "B.Cu")) if (sb and eb) else ("B.Cu",)
            if allow_diag:
                for lay in pref_lays:
                    if _seg_clear(lay, x1, y1, x2, y2, w, net):
                        if abs(x1 - x2) > 1e-4 or abs(y1 - y2) > 1e-4: _add_seg(SegObj(net, lay, x1, y1, x2, y2, w))
                        ok = True; break
                if ok:
                    tree_nodes.extend(new_tree_pts); continue
            for lay in pref_lays:
                for mx, my in ((x2, y1), (x1, y2)):
                    ok1 = (abs(x1 - mx) < 1e-4 and abs(y1 - my) < 1e-4) or _seg_clear(lay, x1, y1, mx, my, w, net)
                    ok2 = (abs(mx - x2) < 1e-4 and abs(my - y2) < 1e-4) or _seg_clear(lay, mx, my, x2, y2, w, net)
                    if ok1 and ok2:
                        if abs(x1 - mx) > 1e-4 or abs(y1 - my) > 1e-4: _add_seg(SegObj(net, lay, x1, y1, mx, my, w))
                        if abs(mx - x2) > 1e-4 or abs(my - y2) > 1e-4: _add_seg(SegObj(net, lay, mx, my, x2, y2, w))
                        if lay == "B.Cu": new_tree_pts.append((mx, my, False))
                        ok = True; break
                if ok: break
            if ok:
                tree_nodes.extend(new_tree_pts); continue
            for lay in pref_lays:
                for off in (0.0, 1.2, -1.2, 2.8, -2.8, 4.8, -4.8, 7.6, -7.6, 11.0, -11.0):
                    ym = round((y1 + y2) / 2.0 + off, 1)
                    if _seg_clear(lay, x1, y1, x1, ym, w, net) and _seg_clear(lay, x1, ym, x2, ym, w, net) and _seg_clear(lay, x2, ym, x2, y2, w, net):
                        for a, b, c, d in ((x1, y1, x1, ym), (x1, ym, x2, ym), (x2, ym, x2, y2)):
                            if abs(a - c) > 1e-4 or abs(b - d) > 1e-4: _add_seg(SegObj(net, lay, a, b, c, d, w))
                        if lay == "B.Cu": new_tree_pts.extend([(x1, ym, False), (x2, ym, False)])
                        ok = True; break
                    xm = round((x1 + x2) / 2.0 + off, 1)
                    if _seg_clear(lay, x1, y1, xm, y1, w, net) and _seg_clear(lay, xm, y1, xm, y2, w, net) and _seg_clear(lay, xm, y2, x2, y2, w, net):
                        for a, b, c, d in ((x1, y1, xm, y1), (xm, y1, xm, y2), (xm, y2, x2, y2)):
                            if abs(a - c) > 1e-4 or abs(b - d) > 1e-4: _add_seg(SegObj(net, lay, a, b, c, d, w))
                        if lay == "B.Cu": new_tree_pts.extend([(xm, y1, False), (xm, y2, False)])
                        ok = True; break
                if ok: break
            if ok:
                tree_nodes.extend(new_tree_pts); continue
            l_cands = []
            if sb: l_cands.extend([("F.Cu", "B.Cu", x2, y1), ("F.Cu", "B.Cu", x1, y2)])
            if eb: l_cands.extend([("B.Cu", "F.Cu", x2, y1), ("B.Cu", "F.Cu", x1, y2)])
            for l1, l2, mx, my in l_cands:
                if abs(x1 - mx) > 0.5 and abs(y2 - my) > 0.5 or (abs(y1 - my) > 0.5 and abs(x2 - mx) > 0.5):
                    if pad_clear(mx, my, net, r=0.40, b_ex=0.05, v_sp=0.70) and _seg_clear(l1, x1, y1, mx, my, w, net) and _seg_clear(l2, mx, my, x2, y2, w, net):
                        used_vias.add((int(round(mx * 10)), int(round(my * 10))))
                        vias.append(ViaObj(net, mx, my, tag="ml"))
                        _m_disk(f_occ, mx, my, VIA_DIA / 2.0 + 0.29, net); _m_disk(b_occ, mx, my, VIA_DIA / 2.0 + 0.29, net)
                        _add_seg(SegObj(net, l1, x1, y1, mx, my, w)); _add_seg(SegObj(net, l2, mx, my, x2, y2, w))
                        new_tree_pts.append((mx, my, True))
                        ok = True; break
            if ok:
                tree_nodes.extend(new_tree_pts); continue
            cands_r = []
            r0 = _astar_2l(x1, y1, x2, y2, net, w, only_layer=0, max_exp=90000, s_both=sb, e_both=eb)
            if r0 is not None: cands_r.append(r0)
            if not cands_r or len(cands_r[0][0]) > 5:
                r1 = _astar_2l(x1, y1, x2, y2, net, w, only_layer=1, max_exp=90000, s_both=sb, e_both=eb)
                if r1 is not None: cands_r.append(r1)
            if not cands_r or min(len(c[0]) for c in cands_r) > 7:
                r2 = _astar_2l(x1, y1, x2, y2, net, w, only_layer=None, max_exp=200000, s_both=sb, e_both=eb)
                if r2 is not None: cands_r.append(r2)
            res = min(cands_r, key=lambda c: len(c[0]) + 3 * len(c[1])) if cands_r else None
            if res is None and (not sb or not eb):
                px1, py1 = b_only_pts.get((x1, y1), (x1, y1))
                px2, py2 = b_only_pts.get((x2, y2), (x2, y2))
                res = (_astar_2l(px1, py1, px2, py2, net, w, only_layer=1, max_exp=25000, s_both=True, e_both=True)
                       or _astar_2l(px1, py1, px2, py2, net, w, only_layer=None, max_exp=200000, s_both=True, e_both=True))
            if res is None: return False
            s_l, v_l = res
            for vx, vy in v_l:
                used_vias.add((int(round(vx * 10)), int(round(vy * 10))))
                vias.append(ViaObj(net, vx, vy, tag="hv"))
                _m_disk(f_occ, vx, vy, VIA_DIA / 2.0 + 0.29, net); _m_disk(b_occ, vx, vy, VIA_DIA / 2.0 + 0.29, net)
                new_tree_pts.append((vx, vy, True))
            for lay, ax, ay, bx, by in s_l:
                _add_seg(SegObj(net, lay, ax, ay, bx, by, w))
                if lay == "B.Cu": new_tree_pts.append((bx, by, False))
            tree_nodes.extend(new_tree_pts)
        return True

    # 6. Route off-zone power pads cleanly into their L3 power planes
    for pname, upads in plane_unlinked.items():
        if not upads: continue
        zbox = L3_POWER_ZONES.get(pname)
        w = PWR_W if pname != "GND" else SIG_W
        b_pts = []
        for p in upads:
            pt = _escape_to_via(p, pname, zone=None, w_pref=w)
            if pt is None: raise RuntimeError(f"No via for {p.ref}.{p.num} ({pname})")
            b_pts.append(pt)
        if pname == "GND": continue
        cx_u, cy_u = sum(pt[0] for pt in b_pts) / len(b_pts), sum(pt[1] for pt in b_pts) / len(b_pts)
        cands = []
        for rx0, ry0, rx1, ry1 in zbox[0]:
            if rx1 - rx0 < 2.5 or ry1 - ry0 < 2.5: continue
            for xi in range(int((rx1 - rx0 - 2.0) / 1.5) + 1):
                for yi in range(int((ry1 - ry0 - 2.0) / 1.5) + 1):
                    vx, vy = round((rx0 + 1.0 + 1.5 * xi) * 5.0) / 5.0, round((ry0 + 1.0 + 1.5 * yi) * 5.0) / 5.0
                    if _point_in_zone(vx, vy, zbox): cands.append((abs(vx - cx_u) + abs(vy - cy_u), vx, vy))
        placed = False
        for _, vx, vy in sorted(cands)[:40]:
            if pad_clear(vx, vy, pname, r=0.40) and _route_pts(b_pts + [(vx, vy)], pname, w):
                used_vias.add((int(round(vx * 10)), int(round(vy * 10))))
                vias.append(ViaObj(pname, vx, vy, tag=f"pe_{pname}"))
                placed = True; break
        if not placed:
            raise RuntimeError(f"Could not route off-zone power pads {[p.ref for p in upads]} ({pname})")

    # 7. Route all remaining signal nets
    sig_nets = [n for n in pads_by_net if n not in PLANE_NETS and n not in pre_routed]
    def net_span(n):
        ps = pads_by_net[n]
        return (max(p.gx for p in ps) - min(p.gx for p in ps)) + (max(p.gy for p in ps) - min(p.gy for p in ps))
    def _prio(n):
        ps, sp = pads_by_net[n], net_span(n)
        if n in boost_nets: return (-1, boost_nets.index(n), -sp)
        if all("F.Cu" in p.layers for p in ps) and sp <= 24.0 and len(ps) <= 4: return (0, 0, sp)
        if n in ("UO2", "UA3", "VD_EN", "VD_LDO", "UI0", "UI1", "UI2", "UO0"): return (1, 0, -sp)
        if n in ("ENA", "RST_N", "UI4", "UI5"): return (1, 1, -sp)
        if len(ps) >= 3: return (2, -len(ps), -sp)
        return (3, 0, -sp)

    for net in sorted(sig_nets, key=_prio):
        ps = [p for p in pads_by_net[net] if (p.ref, p.num) not in bridged_skip]
        if net in ("RC_I", "EC_S"): ps = [p for p in ps if not p.edge_launch]
        if len(ps) < 2: continue
        w = PWR_W if net in high_curr else SIG_W
        if all("F.Cu" in p.layers for p in ps) and all((p.ref, p.num) not in ic_via_end for p in ps) and all((p.ref, p.num) not in hdr_stub_end for p in ps) and net_span(net) <= 60.0:
            _sync_bitmaps()
            pend, ok_all = [], True
            for (x1, y1), (x2, y2) in _mst_edges([(p.gx, p.gy) for p in ps]):
                e_ok = False
                if _seg_clear("F.Cu", x1, y1, x2, y2, w, net):
                    if abs(x1 - x2) > 1e-4 or abs(y1 - y2) > 1e-4: pend.append(SegObj(net, "F.Cu", x1, y1, x2, y2, w))
                    e_ok = True
                if not e_ok:
                    for mx, my in ((x2, y1), (x1, y2)):
                        ok1 = (abs(x1 - mx) < 1e-4 and abs(y1 - my) < 1e-4) or _seg_clear("F.Cu", x1, y1, mx, my, w, net)
                        ok2 = (abs(mx - x2) < 1e-4 and abs(my - y2) < 1e-4) or _seg_clear("F.Cu", mx, my, x2, y2, w, net)
                        if ok1 and ok2:
                            if abs(x1 - mx) > 1e-4 or abs(y1 - my) > 1e-4: pend.append(SegObj(net, "F.Cu", x1, y1, mx, my, w))
                            if abs(mx - x2) > 1e-4 or abs(my - y2) > 1e-4: pend.append(SegObj(net, "F.Cu", mx, my, x2, y2, w))
                            e_ok = True; break
                if not e_ok:
                    for off in (0.0, 1.2, -1.2, 2.6, -2.6, 4.0, -4.0):
                        ym = round((y1 + y2) / 2.0 + off, 1)
                        if _seg_clear("F.Cu", x1, y1, x1, ym, w, net) and _seg_clear("F.Cu", x1, ym, x2, ym, w, net) and _seg_clear("F.Cu", x2, ym, x2, y2, w, net):
                            for a, b, c, d in ((x1, y1, x1, ym), (x1, ym, x2, ym), (x2, ym, x2, y2)):
                                if abs(a - c) > 1e-4 or abs(b - d) > 1e-4: pend.append(SegObj(net, "F.Cu", a, b, c, d, w))
                            e_ok = True; break
                        xm = round((x1 + x2) / 2.0 + off, 1)
                        if _seg_clear("F.Cu", x1, y1, xm, y1, w, net) and _seg_clear("F.Cu", xm, y1, xm, y2, w, net) and _seg_clear("F.Cu", xm, y2, x2, y2, w, net):
                            for a, b, c, d in ((x1, y1, xm, y1), (xm, y1, xm, y2), (xm, y2, x2, y2)):
                                if abs(a - c) > 1e-4 or abs(b - d) > 1e-4: pend.append(SegObj(net, "F.Cu", a, b, c, d, w))
                            e_ok = True; break
                if not e_ok:
                    r1 = _astar_2l(x1, y1, x2, y2, net, w, only_layer=1, max_exp=25000)
                    if r1 is not None and len(r1[0]) <= 6:
                        for lay, ax, ay, bx, by in r1[0]: pend.append(SegObj(net, lay, ax, ay, bx, by, w))
                        e_ok = True
                if not e_ok: ok_all = False; break
            if ok_all:
                for s in pend: _add_seg(s)
                continue
        b_pts, b_only = [], {}
        f_linked_pads: List[PadObj] = []
        # Process already-escaped pins & PTH pads FIRST so nearby SMD pads can cluster directly onto them on F.Cu (0 extra vias!)
        def _pad_esc_prio(p: PadObj) -> int:
            if p.kind == "thru_hole": return 0
            if (p.ref, p.num) in ic_via_end or (p.ref, p.num) in hdr_stub_end: return 1
            return 2
        for p in sorted(ps, key=_pad_esc_prio):
            if (p.ref, p.num) in ic_via_end:
                pt = ic_via_end[(p.ref, p.num)]
                b_pts.append(pt); f_linked_pads.append(p)
            elif (p.ref, p.num) in hdr_stub_end:
                pt = hdr_stub_end[(p.ref, p.num)]
                b_only[pt] = (p.gx, p.gy); b_pts.append(pt); f_linked_pads.append(p)
            elif p.kind == "thru_hole":
                b_pts.append((p.gx, p.gy)); f_linked_pads.append(p)
            else:
                # Try clustering directly on F.Cu (1-seg <= 9mm or short 2-seg L-route <= 6.5mm) to an already-linked pad/via of this net!
                clustered = False
                cand_t: List[Tuple[float, float, float]] = []
                for q in f_linked_pads:
                    if "F.Cu" in q.layers:
                        qx, qy = f_hdr_tip.get((q.ref, q.num), (q.gx, q.gy))
                        d = math.hypot(p.gx - qx, p.gy - qy)
                        if d <= 9.0: cand_t.append((d, qx, qy))
                for vx, vy in b_pts:
                    if (vx, vy) not in b_only:
                        d = math.hypot(p.gx - vx, p.gy - vy)
                        if d <= 9.0: cand_t.append((d, vx, vy))
                for _, tx, ty in sorted(cand_t):
                    if _seg_clear("F.Cu", p.gx, p.gy, tx, ty, w, net):
                        _add_seg(SegObj(net, "F.Cu", p.gx, p.gy, tx, ty, w, tag="cl"))
                        f_linked_pads.append(p); clustered = True; break
                    if math.hypot(p.gx - tx, p.gy - ty) <= 6.5:
                        for mx, my in ((tx, p.gy), (p.gx, ty)):
                            if _seg_clear("F.Cu", p.gx, p.gy, mx, my, w, net) and _seg_clear("F.Cu", mx, my, tx, ty, w, net):
                                if abs(p.gx - mx) > 1e-4 or abs(p.gy - my) > 1e-4: _add_seg(SegObj(net, "F.Cu", p.gx, p.gy, mx, my, w, tag="cl"))
                                if abs(mx - tx) > 1e-4 or abs(my - ty) > 1e-4: _add_seg(SegObj(net, "F.Cu", mx, my, tx, ty, w, tag="cl"))
                                f_linked_pads.append(p); clustered = True; break
                        if clustered: break
                if clustered: continue
                pt = _escape_to_via(p, net, zone=None, w_pref=w)
                if pt is None: raise RuntimeError(f"Could not place via for {p.ref}.{p.num} ({net})")
                b_pts.append(pt); f_linked_pads.append(p)
        if len(b_pts) >= 2 and not _route_pts(b_pts, net, w, b_only_pts=b_only):
            raise RuntimeError(f"A* failed to route net {net} ({len(ps)} pads)")

    # 8. Deduplicate & merge collinear contiguous segments
    seen_s: Set[Tuple[str, str, float, float, float, float, float]] = set()
    dedup: List[SegObj] = []
    for s in segs:
        a, b = (round(s.x1, 3), round(s.y1, 3)), (round(s.x2, 3), round(s.y2, 3))
        if a == b: continue
        if a > b: a, b = b, a
        key = (s.net, s.layer, a[0], a[1], b[0], b[1], round(s.width, 3))
        if key not in seen_s:
            seen_s.add(key); dedup.append(s)
    merged = True
    while merged:
        merged = False
        for i in range(len(dedup)):
            a = dedup[i]
            if a.tag.startswith(("rf_", "diff_", "guard_", "atest_", "vs", "cl", "hdr_esc", "br")): continue
            for j in range(i + 1, len(dedup)):
                b = dedup[j]
                if b.net != a.net or b.layer != a.layer or abs(b.width - a.width) > 1e-4 or b.tag.startswith(("rf_", "diff_", "guard_", "atest_", "vs", "cl", "hdr_esc", "br")):
                    continue
                p1, p2, q1, q2 = (a.x1, a.y1), (a.x2, a.y2), (b.x1, b.y1), (b.x2, b.y2)
                if abs(p1[1] - p2[1]) < 1e-4 and abs(q1[1] - q2[1]) < 1e-4 and abs(p1[1] - q1[1]) < 1e-4:
                    ax0, ax1 = min(p1[0], p2[0]), max(p1[0], p2[0])
                    bx0, bx1 = min(q1[0], q2[0]), max(q1[0], q2[0])
                    if ax1 >= bx0 - 1e-3 and bx1 >= ax0 - 1e-3:
                        dedup[i] = SegObj(a.net, a.layer, min(ax0, bx0), p1[1], max(ax1, bx1), p1[1], a.width, a.tag)
                        dedup.pop(j); merged = True; break
                elif abs(p1[0] - p2[0]) < 1e-4 and abs(q1[0] - q2[0]) < 1e-4 and abs(p1[0] - q1[0]) < 1e-4:
                    ay0, ay1 = min(p1[1], p2[1]), max(p1[1], p2[1])
                    by0, by1 = min(q1[1], q2[1]), max(q1[1], q2[1])
                    if ay1 >= by0 - 1e-3 and by1 >= ay0 - 1e-3:
                        dedup[i] = SegObj(a.net, a.layer, p1[0], min(ay0, by0), p1[0], max(ay1, by1), a.width, a.tag)
                        dedup.pop(j); merged = True; break
            if merged: break

    def _rebuild_pinned(cur_segs: List[SegObj], cur_vias: List[ViaObj]) -> Dict[str, Set[Tuple[float, float]]]:
        pins: Dict[str, Set[Tuple[float, float]]] = defaultdict(set)
        by_nl_p: Dict[Tuple[str, str], List[SegObj]] = defaultdict(list)
        for s in cur_segs: by_nl_p[(s.net, s.layer)].append(s)
        for (nk, lk), slist in by_nl_p.items():
            npads = [p for p in all_pads if p.net == nk and lk in p.layers]
            nvias = [v for v in cur_vias if v.net == nk]
            for i_a, sa in enumerate(slist):
                p1, p2 = (round(sa.x1, 3), round(sa.y1, 3)), (round(sa.x2, 3), round(sa.y2, 3))
                for pt in (p1, p2):
                    if any(abs(pt[0] - p.gx) <= p.sx / 2.0 + 0.05 and abs(pt[1] - p.gy) <= p.sy / 2.0 + 0.05 for p in npads):
                        pins[nk].add(pt)
                    if any(math.hypot(pt[0] - v.x, pt[1] - v.y) <= 0.12 for v in nvias):
                        pins[nk].add(pt)
                    for i_b, sb in enumerate(slist):
                        if i_a == i_b: continue
                        b1, b2 = (round(sb.x1, 3), round(sb.y1, 3)), (round(sb.x2, 3), round(sb.y2, 3))
                        if pt != b1 and pt != b2 and _seg_dist_pt(pt[0], pt[1], sb.x1, sb.y1, sb.x2, sb.y2) <= (sa.width + sb.width) / 2.0 + 0.08:
                            pins[nk].add(pt); pins[nk].add(b1); pins[nk].add(b2)
                # Pin both endpoints ONLY if a pad/via touches the strict INTERIOR of sa (not already at p1 or p2!)
                if any((abs(p1[0] - p.gx) > p.sx / 2.0 + 0.05 or abs(p1[1] - p.gy) > p.sy / 2.0 + 0.05)
                       and (abs(p2[0] - p.gx) > p.sx / 2.0 + 0.05 or abs(p2[1] - p.gy) > p.sy / 2.0 + 0.05)
                       and _seg_rect_dist_mod(sa.x1, sa.y1, sa.x2, sa.y2, p.gx, p.gy, p.sx / 2.0, p.sy / 2.0) <= sa.width / 2.0 + 0.12 for p in npads):
                    pins[nk].add(p1); pins[nk].add(p2)
                if any(math.hypot(p1[0] - v.x, p1[1] - v.y) > 0.12
                       and math.hypot(p2[0] - v.x, p2[1] - v.y) > 0.12
                       and _seg_dist_pt(v.x, v.y, sa.x1, sa.y1, sa.x2, sa.y2) <= v.dia / 2.0 + sa.width / 2.0 + 0.12 for v in nvias):
                    pins[nk].add(p1); pins[nk].add(p2)
        return pins

    def _sc_ok(lay, x1, y1, x2, y2, w, net, cur_segs, cur_vias):
        clr = MIN_CLR + 0.025
        if min(x1, x2) < 1.0 or max(x1, x2) > BOARD_W - 1.0 or min(y1, y2) < 1.0 or max(y1, y2) > BOARD_H - 1.0: return False
        for _, mx, my in MOUNTING_HOLES:
            if _seg_dist_pt(mx, my, x1, y1, x2, y2) < MH_KEEPOUT_R + w / 2.0 + 0.25: return False
        for _, flay, fx, fy in FIDUCIALS:
            if flay == lay and _seg_dist_pt(fx, fy, x1, y1, x2, y2) < 1.45 + w / 2.0: return False
        for p in all_pads:
            if p.net == net or lay not in p.layers: continue
            if _seg_rect_dist_mod(x1, y1, x2, y2, p.gx, p.gy, p.sx / 2.0, p.sy / 2.0) < w / 2.0 + clr: return False
        for v in cur_vias:
            if v.net != net and _seg_dist_pt(v.x, v.y, x1, y1, x2, y2) < v.dia / 2.0 + w / 2.0 + clr: return False
        for s in cur_segs:
            if s.layer != lay or s.net == net: continue
            ex_c = 0.12 if (s.net in ("UA0", "UA1") or net in ("UA0", "UA1")) and not ({s.net, net} <= {"UA0", "UA1"}) else 0.0
            pad_d = (s.width + w) / 2.0 + clr + ex_c
            if max(x1, x2) + pad_d < min(s.x1, s.x2) or min(x1, x2) - pad_d > max(s.x1, s.x2): continue
            if max(y1, y2) + pad_d < min(s.y1, s.y2) or min(y1, y2) - pad_d > max(s.y1, s.y2): continue
            if _seg_to_seg_dist(x1, y1, x2, y2, s.x1, s.y1, s.x2, s.y2) < pad_d: return False
        return True

    def _rubberband_pass(cur_segs: List[SegObj], cur_vias: List[ViaObj]) -> List[SegObj]:
        """In-place visibility-graph rubber-banding for non-RF/non-diff/non-guard chains.
        Updates segment list immediately after each chain collapse -> 0 cross-net conflicts & 0 opens!"""
        cur = list(cur_segs)
        for _rp in range(3):
            changed_r = False
            pins_map = _rebuild_pinned(cur, cur_vias)
            nl_keys = sorted({(s.net, s.layer) for s in cur if not s.tag.startswith(("rf_", "diff_", "guard_", "atest_", "br"))})
            for net_k, lay_k in nl_keys:
                idxs = [i for i, s in enumerate(cur) if s.net == net_k and s.layer == lay_k and not s.tag.startswith(("rf_", "diff_", "guard_", "atest_", "br"))]
                if len(idxs) < 2: continue
                adj: Dict[Tuple[float, float], List[Tuple[Tuple[float, float], int]]] = defaultdict(list)
                for idx_s in idxs:
                    s = cur[idx_s]
                    u, v = (round(s.x1, 3), round(s.y1, 3)), (round(s.x2, 3), round(s.y2, 3))
                    adj[u].append((v, idx_s)); adj[v].append((u, idx_s))
                pins_n = pins_map[net_k]
                used_e: Set[int] = set()
                chains: List[Tuple[List[Tuple[float, float]], List[int], float]] = []
                for start_pt, nbrs in list(adj.items()):
                    if len(nbrs) == 2 and start_pt not in pins_n: continue
                    for nxt_pt, e0 in nbrs:
                        if e0 in used_e: continue
                        chain_pts, chain_e, w0 = [start_pt, nxt_pt], [e0], cur[e0].width
                        cur_pt = nxt_pt
                        while len(adj[cur_pt]) == 2 and cur_pt not in pins_n:
                            cand_n = [(np, ne) for np, ne in adj[cur_pt] if ne != chain_e[-1]]
                            if not cand_n or abs(cur[cand_n[0][1]].width - w0) > 1e-4: break
                            np, ne = cand_n[0]
                            if ne in used_e or np in chain_pts: break
                            chain_pts.append(np); chain_e.append(ne); cur_pt = np
                        used_e.update(chain_e)
                        if len(chain_e) >= 2:
                            chains.append((chain_pts, chain_e, w0))
                if not chains: continue
                drop_net: Set[int] = set()
                add_net: List[SegObj] = []
                for chain_pts, chain_e, w0 in chains:
                    # Also check if moving a >=3-seg chain onto opposite layer gives 1 straight or 2 L segs (when both ends are vias/PTH!)
                    def _pt_both(pt):
                        return (any(p.net == net_k and p.kind == "thru_hole" and abs(pt[0] - p.gx) <= 0.15 and abs(pt[1] - p.gy) <= 0.15 for p in all_pads)
                                or any(v.net == net_k and math.hypot(pt[0] - v.x, pt[1] - v.y) <= 0.15 for v in cur_vias))
                    other_l = "B.Cu" if lay_k == "F.Cu" else "F.Cu"
                    ax0, ay0 = chain_pts[0]
                    bx0, by0 = chain_pts[-1]
                    if len(chain_e) >= 2 and _pt_both(chain_pts[0]) and _pt_both(chain_pts[-1]):
                        if _sc_ok(other_l, ax0, ay0, bx0, by0, w0, net_k, cur, cur_vias):
                            drop_net.update(chain_e)
                            add_net.append(SegObj(net_k, other_l, ax0, ay0, bx0, by0, w0))
                            continue
                        if len(chain_e) >= 3:
                            sw_l = False
                            for mx, my in ((bx0, ay0), (ax0, by0)):
                                if _sc_ok(other_l, ax0, ay0, mx, my, w0, net_k, cur, cur_vias) and _sc_ok(other_l, mx, my, bx0, by0, w0, net_k, cur, cur_vias):
                                    drop_net.update(chain_e)
                                    add_net.extend([SegObj(net_k, other_l, ax0, ay0, mx, my, w0), SegObj(net_k, other_l, mx, my, bx0, by0, w0)])
                                    sw_l = True; break
                            if sw_l: continue
                    # Greedy visibility shortcutting along chain_pts (strictly preserves start & end!)
                    simp: List[Tuple[float, float]] = [chain_pts[0]]
                    ci = 0
                    while ci < len(chain_pts) - 1:
                        jumped = False
                        ax, ay = chain_pts[ci]
                        for cj in range(len(chain_pts) - 1, ci + 1, -1):
                            bx, by = chain_pts[cj]
                            if _sc_ok(lay_k, ax, ay, bx, by, w0, net_k, cur, cur_vias):
                                simp.append((bx, by)); ci = cj; jumped = True; break
                        if not jumped:
                            simp.append(chain_pts[ci + 1]); ci += 1
                    if len(simp) - 1 >= 3:
                        # 2-segment bent shortcut A -> M -> F around obstacles (L-corners + perpendicular midpoint offsets!)
                        dx0, dy0 = bx0 - ax0, by0 - ay0
                        d_ab = math.hypot(dx0, dy0)
                        if d_ab > 0.5:
                            mx0, my0 = (ax0 + bx0) / 2.0, (ay0 + by0) / 2.0
                            nx0, ny0 = -dy0 / d_ab, dx0 / d_ab
                            m_cands = [(bx0, ay0), (ax0, by0)] + [
                                (round(mx0 + s_o * nx0, 1), round(my0 + s_o * ny0, 1))
                                for s_o in (1.0, -1.0, 2.0, -2.0, 3.5, -3.5, 5.5, -5.5, 8.0, -8.0, 11.0, -11.0)
                            ]
                            for mx, my in m_cands:
                                if _sc_ok(lay_k, ax0, ay0, mx, my, w0, net_k, cur, cur_vias) and _sc_ok(lay_k, mx, my, bx0, by0, w0, net_k, cur, cur_vias):
                                    simp = [(ax0, ay0), (mx, my), (bx0, by0)]
                                    break
                    if len(simp) - 1 < len(chain_e):
                        drop_net.update(chain_e)
                        for p_a, p_b in zip(simp[:-1], simp[1:]):
                            if abs(p_a[0] - p_b[0]) > 1e-4 or abs(p_a[1] - p_b[1]) > 1e-4:
                                add_net.append(SegObj(net_k, lay_k, p_a[0], p_a[1], p_b[0], p_b[1], w0))
                if drop_net:
                    cur = [s for ii, s in enumerate(cur) if ii not in drop_net] + add_net
                    changed_r = True
            if not changed_r: break
        return cur

    def _collapse_vias(cur_segs: List[SegObj], cur_vias: List[ViaObj]) -> Tuple[List[SegObj], List[ViaObj]]:
        ds_l, vk_l = list(cur_segs), list(cur_vias)
        for _vp in range(2):
            v_changed = False
            for vi_idx in range(len(vk_l) - 1, -1, -1):
                v = vk_l[vi_idx]
                if v.tag not in ("hv", "ml", "sv") or v.net in PLANE_NETS or v.net in pre_routed:
                    continue
                vpt = (round(v.x, 3), round(v.y, 3))
                if any(p.net == v.net and abs(v.x - p.gx) <= p.sx / 2.0 + 0.35 and abs(v.y - p.gy) <= p.sy / 2.0 + 0.35 for p in all_pads):
                    continue
                inc = [i for i, s in enumerate(ds_l)
                       if s.net == v.net and not s.tag.startswith(("rf_", "diff_", "guard_", "atest_", "br"))
                       and (_seg_dist_pt(v.x, v.y, s.x1, s.y1, s.x2, s.y2) <= v.dia / 2.0 + s.width / 2.0 + 0.05)]
                if len(inc) != 2: continue
                sa, sb = ds_l[inc[0]], ds_l[inc[1]]
                if sa.layer == sb.layer or abs(sa.width - sb.width) > 1e-4: continue
                a1, a2 = (round(sa.x1, 3), round(sa.y1, 3)), (round(sa.x2, 3), round(sa.y2, 3))
                b1, b2 = (round(sb.x1, 3), round(sb.y1, 3)), (round(sb.x2, 3), round(sb.y2, 3))
                if vpt not in (a1, a2) or vpt not in (b1, b2): continue
                end_a = a2 if a1 == vpt else a1
                end_b = b2 if b1 == vpt else b1
                rem_segs = [s for idx_x, s in enumerate(ds_l) if idx_x not in inc]
                if any(s.net == v.net and (
                        (s.layer == sa.layer and ((round(s.x1, 3), round(s.y1, 3)) not in (a1, a2) and _seg_dist_pt(s.x1, s.y1, sa.x1, sa.y1, sa.x2, sa.y2) <= (s.width + sa.width) / 2.0 + 0.08
                                                  or (round(s.x2, 3), round(s.y2, 3)) not in (a1, a2) and _seg_dist_pt(s.x2, s.y2, sa.x1, sa.y1, sa.x2, sa.y2) <= (s.width + sa.width) / 2.0 + 0.08))
                        or (s.layer == sb.layer and ((round(s.x1, 3), round(s.y1, 3)) not in (b1, b2) and _seg_dist_pt(s.x1, s.y1, sb.x1, sb.y1, sb.x2, sb.y2) <= (s.width + sb.width) / 2.0 + 0.08
                                                     or (round(s.x2, 3), round(s.y2, 3)) not in (b1, b2) and _seg_dist_pt(s.x2, s.y2, sb.x1, sb.y1, sb.x2, sb.y2) <= (s.width + sb.width) / 2.0 + 0.08)))
                       for s in rem_segs):
                    continue
                def _has_both(pt, net_q):
                    if any(p.net == net_q and p.kind == "thru_hole" and abs(pt[0] - p.gx) <= 0.15 and abs(pt[1] - p.gy) <= 0.15 for p in all_pads):
                        return True
                    return any(ov is not v and ov.net == net_q and math.hypot(pt[0] - ov.x, pt[1] - ov.y) <= 0.15 for ov in vk_l)
                def _has_fcu_pad(pt, net_q):
                    return any(p.net == net_q and "F.Cu" in p.layers and abs(pt[0] - p.gx) <= p.sx / 2.0 + 0.10 and abs(pt[1] - p.gy) <= p.sy / 2.0 + 0.10 for p in all_pads)
                cand_lays = []
                if _has_both(end_b, v.net) and (sa.layer == "F.Cu" or not _has_fcu_pad(end_a, v.net)): cand_lays.append(sa.layer)
                if _has_both(end_a, v.net) and (sb.layer == "F.Cu" or not _has_fcu_pad(end_b, v.net)): cand_lays.append(sb.layer)
                ok_repl = None
                for tlay in cand_lays:
                    ax, ay = end_a
                    bx, by = end_b
                    if _sc_ok(tlay, ax, ay, bx, by, sa.width, v.net, rem_segs, vk_l):
                        ok_repl = [SegObj(v.net, tlay, ax, ay, bx, by, sa.width)]; break
                    dx_v, dy_v = bx - ax, by - ay
                    d_v = math.hypot(dx_v, dy_v)
                    m_vs = [(bx, ay), (ax, by)]
                    if d_v > 0.5:
                        mx0, my0 = (ax + bx) / 2.0, (ay + by) / 2.0
                        nx_v, ny_v = -dy_v / d_v, dx_v / d_v
                        m_vs.extend((round(mx0 + s_o * nx_v, 1), round(my0 + s_o * ny_v, 1)) for s_o in (1.0, -1.0, 2.2, -2.2, 4.0, -4.0, 6.5, -6.5))
                    for mx, my in m_vs:
                        if _sc_ok(tlay, ax, ay, mx, my, sa.width, v.net, rem_segs, vk_l) and _sc_ok(tlay, mx, my, bx, by, sa.width, v.net, rem_segs, vk_l):
                            ok_repl = [SegObj(v.net, tlay, ax, ay, mx, my, sa.width), SegObj(v.net, tlay, mx, my, bx, by, sa.width)]; break
                    if ok_repl: break
                if ok_repl:
                    ds_l = rem_segs + ok_repl
                    vk_l.pop(vi_idx)
                    v_changed = True
            if not v_changed: break
        for _bp in range(2):
            b_changed = False
            for idx_m in range(len(ds_l) - 1, -1, -1):
                if idx_m >= len(ds_l): continue
                sm = ds_l[idx_m]
                if sm.net in PLANE_NETS or sm.net in pre_routed or sm.tag.startswith(("rf_", "diff_", "guard_", "atest_", "br")):
                    continue
                m1, m2 = (round(sm.x1, 3), round(sm.y1, 3)), (round(sm.x2, 3), round(sm.y2, 3))
                v1_l = [i for i, v in enumerate(vk_l) if v.net == sm.net and v.tag in ("hv", "ml", "sv") and math.hypot(v.x - m1[0], v.y - m1[1]) <= 0.12]
                v2_l = [i for i, v in enumerate(vk_l) if v.net == sm.net and v.tag in ("hv", "ml", "sv") and math.hypot(v.x - m2[0], v.y - m2[1]) <= 0.12]
                if len(v1_l) != 1 or len(v2_l) != 1 or v1_l[0] == v2_l[0]: continue
                v1, v2 = vk_l[v1_l[0]], vk_l[v2_l[0]]
                if any(p.net == sm.net and (abs(v1.x - p.gx) <= p.sx / 2.0 + 0.35 and abs(v1.y - p.gy) <= p.sy / 2.0 + 0.35 or abs(v2.x - p.gx) <= p.sx / 2.0 + 0.35 and abs(v2.y - p.gy) <= p.sy / 2.0 + 0.35) for p in all_pads):
                    continue
                inc1 = [i for i, s in enumerate(ds_l) if i != idx_m and s.net == sm.net and _seg_dist_pt(v1.x, v1.y, s.x1, s.y1, s.x2, s.y2) <= v1.dia / 2.0 + s.width / 2.0 + 0.05]
                inc2 = [i for i, s in enumerate(ds_l) if i != idx_m and s.net == sm.net and _seg_dist_pt(v2.x, v2.y, s.x1, s.y1, s.x2, s.y2) <= v2.dia / 2.0 + s.width / 2.0 + 0.05]
                if len(inc1) != 1 or len(inc2) != 1 or inc1[0] == inc2[0]: continue
                s1, s2 = ds_l[inc1[0]], ds_l[inc2[0]]
                other_l = "B.Cu" if sm.layer == "F.Cu" else "F.Cu"
                if s1.layer != other_l or s2.layer != other_l or abs(s1.width - sm.width) > 1e-4 or abs(s2.width - sm.width) > 1e-4:
                    continue
                p1a, p1b = (round(s1.x1, 3), round(s1.y1, 3)), (round(s1.x2, 3), round(s1.y2, 3))
                p2a, p2b = (round(s2.x1, 3), round(s2.y1, 3)), (round(s2.x2, 3), round(s2.y2, 3))
                if m1 not in (p1a, p1b) or m2 not in (p2a, p2b): continue
                ea = p1b if p1a == m1 else p1a
                eb = p2b if p2a == m2 else p2a
                drop_s = {idx_m, inc1[0], inc2[0]}
                rem_s = [s for ii, s in enumerate(ds_l) if ii not in drop_s]
                repl = None
                if _sc_ok(other_l, ea[0], ea[1], eb[0], eb[1], sm.width, sm.net, rem_s, vk_l):
                    repl = [SegObj(sm.net, other_l, ea[0], ea[1], eb[0], eb[1], sm.width)]
                else:
                    dx_b, dy_b = eb[0] - ea[0], eb[1] - ea[1]
                    d_b = math.hypot(dx_b, dy_b)
                    m_bs = [(eb[0], ea[1]), (ea[0], eb[1])]
                    if d_b > 0.5:
                        mx0, my0 = (ea[0] + eb[0]) / 2.0, (ea[1] + eb[1]) / 2.0
                        nx_b, ny_b = -dy_b / d_b, dx_b / d_b
                        m_bs.extend((round(mx0 + s_o * nx_b, 1), round(my0 + s_o * ny_b, 1)) for s_o in (1.0, -1.0, 2.2, -2.2, 4.0, -4.0, 6.5, -6.5))
                    for mx, my in m_bs:
                        if _sc_ok(other_l, ea[0], ea[1], mx, my, sm.width, sm.net, rem_s, vk_l) and _sc_ok(other_l, mx, my, eb[0], eb[1], sm.width, sm.net, rem_s, vk_l):
                            repl = [SegObj(sm.net, other_l, ea[0], ea[1], mx, my, sm.width), SegObj(sm.net, other_l, mx, my, eb[0], eb[1], sm.width)]
                            break
                if repl:
                    ds_l = rem_s + repl
                    for vi in sorted([v1_l[0], v2_l[0]], reverse=True): vk_l.pop(vi)
                    b_changed = True
            if not b_changed: break
        return ds_l, vk_l

    v_keep = list(vias)

    # 8r. Monotonic 2-pass post-route rip-up & re-route on the top 28 heaviest signal nets!
    # Runs BEFORE _rubberband_pass strips vs/cl tags so every clustered/escaped net participates!
    def _net_cost(nk: str, s_all: List[SegObj], v_all: List[ViaObj]) -> int:
        return sum(72 for s in s_all if s.net == nk) + sum(67 for v in v_all if v.net == nk)

    for _rr_pass in range(2):
        rr_improved = False
        cand_rr = sorted(
            [n for n in sig_nets if n not in ("RC_I", "EC_S")],
            key=lambda nk: -_net_cost(nk, dedup, v_keep),
        )[:28]
        for net in cand_rr:
            old_cost = _net_cost(net, dedup, v_keep)
            if old_cost < 400:
                continue
            keep_n_segs = [s for s in dedup if s.net == net and s.tag in ("vs", "hdr_esc", "br", "cl")]
            keep_n_vias = [v for v in v_keep if v.net == net and v.tag == "sv"]
            other_segs = [s for s in dedup if s.net != net]
            other_vias = [v for v in v_keep if v.net != net]
            ps_n = [p for p in pads_by_net[net] if (p.ref, p.num) not in bridged_skip]
            if len(ps_n) < 2: continue
            terms: List[Tuple[float, float]] = []
            b_only_rr: Dict[Tuple[float, float], Tuple[float, float]] = {}
            f_only_rr: Set[Tuple[float, float]] = set()
            for v in keep_n_vias:
                terms.append((round(v.x, 3), round(v.y, 3)))
            for p in ps_n:
                if (p.ref, p.num) in hdr_stub_end and any(s.tag == "hdr_esc" and abs(s.x1 - p.gx) < 0.05 and abs(s.y1 - p.gy) < 0.05 for s in keep_n_segs):
                    pt = hdr_stub_end[(p.ref, p.num)]
                    terms.append(pt); b_only_rr[pt] = (p.gx, p.gy)
                elif p.kind == "thru_hole":
                    terms.append((round(p.gx, 3), round(p.gy, 3)))
                else:
                    if not any(abs(s.x1 - p.gx) < 0.05 and abs(s.y1 - p.gy) < 0.05 or abs(s.x2 - p.gx) < 0.05 and abs(s.y2 - p.gy) < 0.05 for s in keep_n_segs):
                        pt = (round(p.gx, 3), round(p.gy, 3))
                        terms.append(pt); f_only_rr.add(pt)
            if f_only_rr or len(terms) < 2:
                continue
            uniq_t: List[Tuple[float, float]] = []
            for t in terms:
                if not any(math.hypot(t[0] - u[0], t[1] - u[1]) < 0.15 for u in uniq_t):
                    uniq_t.append(t)
            if len(uniq_t) < 2:
                continue
            w = PWR_W if net in high_curr else SIG_W
            f_segs[:] = [s for s in other_segs if s.layer == "F.Cu"] + [s for s in keep_n_segs if s.layer == "F.Cu"]
            b_segs[:] = [s for s in other_segs if s.layer == "B.Cu"] + [s for s in keep_n_segs if s.layer == "B.Cu"]
            vias[:] = other_vias + keep_n_vias
            used_vias.clear()
            for v in vias: used_vias.add((int(round(v.x * 10)), int(round(v.y * 10))))
            for ix in range(GX_MAX):
                for iy in range(GY_MAX):
                    blk = "__BLK__" if (ix < 6 or ix > GX_MAX - 7 or iy < 6 or iy > GY_MAX - 7) else ""
                    f_occ[ix][iy] = blk; b_occ[ix][iy] = blk
            for occ in (f_occ, b_occ):
                for _, mx, my in MOUNTING_HOLES: _m_disk(occ, mx, my, MH_KEEPOUT_R + 0.50, "__BLK__")
            for _, flay, fx, fy in FIDUCIALS: _m_disk(f_occ if flay == "F.Cu" else b_occ, fx, fy, 1.60, "__BLK__")
            for p in all_pads:
                if "F.Cu" in p.layers: _m_box(f_occ, p.gx, p.gy, p.sx / 2.0 + 0.26, p.sy / 2.0 + 0.26, p.net or "__BLK__")
                if "B.Cu" in p.layers: _m_box(b_occ, p.gx, p.gy, p.sx / 2.0 + 0.26, p.sy / 2.0 + 0.26, p.net or "__BLK__")
            for s in f_segs: _m_seg(f_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)
            for s in b_segs: _m_seg(b_occ, s.x1, s.y1, s.x2, s.y2, s.width, s.net)
            for v in vias:
                _m_disk(f_occ, v.x, v.y, v.dia / 2.0 + 0.29, v.net)
                _m_disk(b_occ, v.x, v.y, v.dia / 2.0 + 0.29, v.net)
            synced_v, synced_f = len(vias), len(f_segs)
            vias_before = len(vias)
            n_f0, n_b0 = len(f_segs), len(b_segs)
            if _route_pts(uniq_t, net, w, b_only_pts=b_only_rr, allow_diag=True):
                new_n_segs = keep_n_segs + f_segs[n_f0:] + b_segs[n_b0:]
                new_n_vias = keep_n_vias + vias[vias_before:]
                new_cost = len(new_n_segs) * 72 + len(new_n_vias) * 67
                if new_cost < old_cost:
                    dedup = other_segs + new_n_segs
                    v_keep = other_vias + new_n_vias
                    rr_improved = True
        if not rr_improved:
            break

    for _opt_iter in range(2):
        dedup = _rubberband_pass(dedup, v_keep)
        dedup, v_keep = _collapse_vias(dedup, v_keep)
    dedup = _rubberband_pass(dedup, v_keep)

    # 8c_plane. Merge redundant non-critical 1-to-2 pad plane vias into nearby same-net vias/PTHs (1-seg straight)
    crit_refs = {"C9", "C10", "C11", "C12", "C15", "C18", "U3", "U5", "U6", "T1", "J2", "J3", "J4", "J5", "J6"}
    for vi_idx in range(len(v_keep) - 1, -1, -1):
        v = v_keep[vi_idx]
        if v.tag != "pv" or v.net not in PLANE_NETS:
            continue
        inc = [i for i, s in enumerate(dedup) if s.net == v.net and s.layer == "F.Cu"
               and _seg_dist_pt(v.x, v.y, s.x1, s.y1, s.x2, s.y2) <= v.dia / 2.0 + s.width / 2.0 + 0.05]
        if not (1 <= len(inc) <= 3):
            continue
        vpt = (round(v.x, 3), round(v.y, 3))
        pad_pts = []
        ok_inc = True
        for ii in inc:
            sa = dedup[ii]
            a1, a2 = (round(sa.x1, 3), round(sa.y1, 3)), (round(sa.x2, 3), round(sa.y2, 3))
            if vpt not in (a1, a2): ok_inc = False; break
            pp = a2 if a1 == vpt else a1
            if any(p.ref in crit_refs and abs(pp[0] - p.gx) <= p.sx / 2.0 + 0.15 and abs(pp[1] - p.gy) <= p.sy / 2.0 + 0.15 for p in all_pads):
                ok_inc = False; break
            pad_pts.append((pp, sa.width))
        if not ok_inc:
            continue
        rem_s = [s for ii, s in enumerate(dedup) if ii not in inc]
        rem_v = [ov for ii, ov in enumerate(v_keep) if ii != vi_idx]
        new_sh: List[SegObj] = []
        all_ok = True
        for pad_pt, sw_p in pad_pts:
            targs: List[Tuple[float, float, float]] = []
            for ov in rem_v:
                if ov.net == v.net and not ov.solid_thermal and (v.net == "GND" or _point_in_zone(ov.x, ov.y, L3_POWER_ZONES[v.net])):
                    d = math.hypot(pad_pt[0] - ov.x, pad_pt[1] - ov.y)
                    if d <= 18.0: targs.append((d, ov.x, ov.y))
            for p in all_pads:
                if p.net == v.net and p.kind == "thru_hole" and (v.net == "GND" or _point_in_zone(p.gx, p.gy, L3_POWER_ZONES[v.net])):
                    d = math.hypot(pad_pt[0] - p.gx, pad_pt[1] - p.gy)
                    if d <= 18.0: targs.append((d, p.gx, p.gy))
            found_p = False
            for _, tx, ty in sorted(targs):
                if _sc_ok("F.Cu", pad_pt[0], pad_pt[1], tx, ty, sw_p, v.net, rem_s + new_sh, rem_v):
                    new_sh.append(SegObj(v.net, "F.Cu", pad_pt[0], pad_pt[1], tx, ty, sw_p, tag="sh"))
                    found_p = True; break
            if not found_p:
                all_ok = False; break
        if all_ok:
            dedup = rem_s + new_sh
            v_keep.pop(vi_idx)

    # 8d. Final collinear segment merge after Step 8b/8c simplifications
    merged2 = True
    while merged2:
        merged2 = False
        for i in range(len(dedup)):
            a = dedup[i]
            if a.tag.startswith(("rf_", "diff_", "guard_", "atest_", "vs", "cl", "hdr_esc", "br")): continue
            for j in range(i + 1, len(dedup)):
                b = dedup[j]
                if b.net != a.net or b.layer != a.layer or abs(b.width - a.width) > 1e-4 or b.tag.startswith(("rf_", "diff_", "guard_", "atest_", "vs", "cl", "hdr_esc", "br")):
                    continue
                p1, p2, q1, q2 = (a.x1, a.y1), (a.x2, a.y2), (b.x1, b.y1), (b.x2, b.y2)
                if abs(p1[1] - p2[1]) < 1e-4 and abs(q1[1] - q2[1]) < 1e-4 and abs(p1[1] - q1[1]) < 1e-4:
                    ax0, ax1 = min(p1[0], p2[0]), max(p1[0], p2[0])
                    bx0, bx1 = min(q1[0], q2[0]), max(q1[0], q2[0])
                    if ax1 >= bx0 - 1e-3 and bx1 >= ax0 - 1e-3:
                        dedup[i] = SegObj(a.net, a.layer, min(ax0, bx0), p1[1], max(ax1, bx1), p1[1], a.width, a.tag)
                        dedup.pop(j); merged2 = True; break
                elif abs(p1[0] - p2[0]) < 1e-4 and abs(q1[0] - q2[0]) < 1e-4 and abs(p1[0] - q1[0]) < 1e-4:
                    ay0, ay1 = min(p1[1], p2[1]), max(p1[1], p2[1])
                    by0, by1 = min(q1[1], q2[1]), max(q1[1], q2[1])
                    if ay1 >= by0 - 1e-3 and by1 >= ay0 - 1e-3:
                        dedup[i] = SegObj(a.net, a.layer, p1[0], min(ay0, by0), p1[0], max(ay1, by1), a.width, a.tag)
                        dedup.pop(j); merged2 = True; break
            if merged2: break

    return dedup, v_keep, keepouts, guard_pts



def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=OUT_DIR)
    args = ap.parse_args()
    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    fps, net_ids = build_placements_and_footprints()
    boost: List[str] = ["UI0", "H_VEN", "UI3"]
    for _attempt in range(16):
        try:
            segs, vias, keepouts, guard_pts = route_board(fps, tuple(boost))
            break
        except RuntimeError as e:
            msg = str(e)
            fn = None
            if "A* failed to route net " in msg:
                fn = msg.split("A* failed to route net ")[1].split()[0]
            elif "Could not place via for " in msg and "(" in msg:
                fn = msg.rsplit("(", 1)[1].rstrip(")")
            if fn and fn not in boost:
                boost.insert(0, fn)
                continue
            raise
    else:
        raise RuntimeError(f"Router did not converge after 16 promotions: boost={boost}")

    # Re-number net IDs 1..N by total (seg+via+pad) frequency so busiest nets use single-digit IDs!
    usage: Dict[str, int] = defaultdict(int)
    for f in fps:
        for p in f.pads:
            if p.net: usage[p.net] += 1
    for s in segs: usage[s.net] += 1
    for v in vias: usage[v.net] += 1
    all_n = set(net_ids.keys()) - {"", "GND"}
    net_ids = {"": 0, "GND": 1}
    for idx_n, n in enumerate(sorted(all_n, key=lambda k: (-usage[k], k)), start=2):
        net_ids[n] = idx_n

    place_collision_free_silkscreen(fps, vias)
    pcb_text = emit_kicad_pcb(fps, net_ids, segs, vias, keepouts)
    (out_dir / "tt27a_eval_carrier.kicad_pcb").write_text(pcb_text)

    drc = run_strict_drc(pcb_text, fps, guard_pts)
    muts = run_drc_mutation_tests(pcb_text, fps, guard_pts)
    report = {
        "schema_version": "1.1-tt27a-eval-drc-report",
        "board_name": "TT27a Fast ADC Companion Evaluation Carrier (Rev1.1)",
        "kicad_pcb_file": "eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_pcb",
        "kicad_format_version": 20240108,
        "board_dimensions_mm": [BOARD_W, BOARD_H],
        "layer_count": 4,
        "drc_tool": "independent_sexpr_reparse_kicad8_geometric_drc (kicad-cli not installed on host)",
        "drc_summary": drc,
        "drc_mutation_tests": muts,
        "all_pass": bool(drc["pass"] and muts["pass"]),
    }
    (out_dir / "tt27a_eval_drc_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"[TT27A-EVAL-PCB] boost={boost} bytes={drc['pcb_file_bytes']}B (<=102400) fps={drc['bom_footprint_count']}+{drc['mechanical_footprint_count']} "
          f"nets={drc['net_count']} segs={drc['segment_count']} vias={drc['via_count']} "
          f"opens={len(drc['open_nets'])} shorts={len(drc['clearance_violations'])} min_clr={drc['min_copper_clearance_mm']}mm "
          f"diff_skew={drc['diff_pair_skew_mm']}mm silk_vios={len(drc['silkscreen_collisions'])} "
          f"muts={sum(muts['tests'].values())}/{len(muts['tests'])} all_pass={report['all_pass']}")
    if not report["all_pass"]:
        print("FAILED CHECKS:", {k: v for k, v in drc["checks"].items() if not v})
        for k in ("open_nets", "clearance_violations", "courtyard_overlaps", "mounting_hole_collisions",
                  "missing_pad_angles", "silkscreen_collisions", "bad_paste_pads", "large_pad_no_paste_reduction",
                  "uncapped_vip", "mlcc_stress_violations"):
            if drc.get(k): print(f"  {k}: {drc[k]}")
        if not muts["pass"]:
            print("  FAILED MUTS:", {k: v for k, v in muts["tests"].items() if not v})
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
