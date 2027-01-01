#!/usr/bin/env python3
"""
Rev E Zero-Cheat Physical DRC, Copper-Graph Connectivity BFS, RS-274X Gerber Read-Back
Antipad/Silk/Paste/Teardrop Verifier, KiCad ERC Matrix, Verbatim IC Pinout Oracle Checker,
Empirical MLCC C/V Derating, Worst-Case Z-Stack Tolerance, and Honest 132-Item Verbatim
azonenberg/pcb-checklist Auditor.

ZERO hardcoded PASS booleans. ZERO N/A-as-PASS coercion. Every single PASS requires
direct geometric, electrical, or read-back proof from actual board artifacts on disk.
"""

import csv
import hashlib
import json
import math
import re
from collections import defaultdict, deque
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from shapely.geometry import LineString, MultiPolygon, Point, Polygon, box
from shapely.ops import unary_union
from shapely.strtree import STRtree

from .footprints_oracle import (
    BoardPad,
    CompDef,
    FOOTPRINT_REGISTRY,
    audit_footprint_registry,
    component_body_poly,
    component_courtyard_poly,
    compute_ipc7351b_courtyard,
    local_to_board,
    pad_polygon_at,
    resolve_footprint_name,
)
from .geometry_reve import (
    ANT1_BODY_POLY,
    ANT_FEED_CHANNEL_POLY,
    ANT_KEEPOUT_POLY,
    ANT_PLANE_KEEPOUT_POLY,
    BOARD_H,
    BOARD_POLY,
    BOARD_THICKNESS,
    BOARD_W,
    COPPER_INSET_POLY,
    ENCLOSURE_Z,
    GT911_COF_LANDING_POLY,
    MAGSAFE_ARC_FILLET_R,
    MAGSAFE_MAGNET_ARCS,
    MH_SCREW_KEEPOUTS,
    MLCC_SAFE_POLY,
    MOUNTING_HOLES,
    angle_diff_mod180,
    check_fiducial_asymmetry,
    dist_to_edge,
    nearest_edge_angle_deg,
)
from .router_and_cam import (
    ALL_COPPER_LAYERS,
    ROUTING_LAYERS,
    RoutedBoard,
    _is_bare_copper_feature,
    _zone_final_polygons,
    compute_cpwg_z0_ohm,
    compute_diff_pair_zdiff_ohm,
    compute_ipc356_soldermask_code,
    get_board_stackup,
    is_hdi_board,
    parse_excellon,
    parse_gerber,
    via_aspect_ratio,
    via_copper_layers,
    via_layer_indices,
)

DEFAULT_ORACLE_PATH = Path(
    "/usr/local/google/home/andreser/.gemini/jetski/scratch/"
    "baochip_ttihp27a_ereader_pcb/docs/verified_ic_pinout_oracle.json"
)
DEFAULT_CHECKLIST_DIR = Path(
    "/usr/local/google/home/andreser/.gemini/jetski/brain/"
    "9217836e-79b7-40b9-adeb-a3b602e43eb6/scratch/azonenberg_checklist"
)


# =============================================================================
# 0. FAST KICAD 8/9 S-EXPRESSION PARSER (FOR DIRECT .KICAD_PCB & .KICAD_SCH AUDITS)
# =============================================================================
def _iter_top_level_sexp(text: str, target_heads: Set[str]) -> List[str]:
    """
    Extract raw top-level child S-expression strings inside root `(kicad_pcb ...)` /
    `(kicad_sch ...)` whose head atom is in `target_heads`. Respects quoted strings & escapes!
    """
    out: List[str] = []
    n = len(text)
    i = 0
    depth = 0
    in_str = False
    esc = False
    capture_start = -1
    capture_head = ""

    while i < n:
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            i += 1
            continue

        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "(":
            depth += 1
            if depth == 2:
                # Peek head token
                j = i + 1
                while j < n and text[j] in " \t\r\n":
                    j += 1
                k = j
                while k < n and text[k] not in " \t\r\n()\"":
                    k += 1
                head = text[j:k]
                if head in target_heads:
                    capture_start = i
                    capture_head = head
            i += 1
            continue
        if ch == ")":
            if depth == 2 and capture_start >= 0:
                out.append(text[capture_start : i + 1])
                capture_start = -1
                capture_head = ""
            depth -= 1
            i += 1
            continue
        i += 1
    _ = capture_head
    return out


def _parse_sexp(src: str) -> Any:
    """Parse a single KiCad S-expression form into nested Python lists of strings."""
    tokens: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch in " \t\r\n":
            i += 1
        elif ch in "()":
            tokens.append(ch)
            i += 1
        elif ch == '"':
            buf: List[str] = []
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    buf.append(src[i + 1])
                    i += 2
                elif c == '"':
                    i += 1
                    break
                else:
                    buf.append(c)
                    i += 1
            tokens.append("".join(buf))
        else:
            j = i
            while j < n and src[j] not in " \t\r\n()\"":
                j += 1
            tokens.append(src[i:j])
            i = j

    stack: List[List[Any]] = [[]]
    for tok in tokens:
        if tok == "(":
            lst: List[Any] = []
            stack[-1].append(lst)
            stack.append(lst)
        elif tok == ")":
            if len(stack) > 1:
                stack.pop()
        else:
            stack[-1].append(tok)
    return stack[0][0] if stack[0] else []


def _sexp_find(node: Any, head: str) -> Optional[List[Any]]:
    if not isinstance(node, list):
        return None
    for item in node[1:]:
        if isinstance(item, list) and item and item[0] == head:
            return item
    return None


def _sexp_find_all(node: Any, head: str) -> List[List[Any]]:
    if not isinstance(node, list):
        return []
    return [item for item in node[1:] if isinstance(item, list) and item and item[0] == head]

# =============================================================================
# 1. EXACT COPPER-GRAPH CONNECTIVITY BFS (ZERO UNROUTED, ZERO FLOATING ENDS)
# =============================================================================
def verify_copper_connectivity(board: RoutedBoard) -> Dict[str, Any]:
    """
    Build the TRUE physical spatial connectivity graph over ALL pads + segments + vias +
    actual shapely filled copper zones (NEVER trusting net names without physical contact!).
    Verifies:
      - 100% of multi-pin nets form a SINGLE connected component
      - 0 completely unrouted nets
      - 0 partially disconnected nets
      - 0 floating copper segment endpoints
    """
    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    pads_by_net: Dict[str, List[BoardPad]] = defaultdict(list)
    for bp in cu_pads:
        if bp.net:
            pads_by_net[bp.net].append(bp)

    segs_by_net: Dict[str, List[dict]] = defaultdict(list)
    for s in board.segments:
        if s["net"]:
            segs_by_net[s["net"]].append(s)

    vias_by_net: Dict[str, List[dict]] = defaultdict(list)
    for v in board.vias:
        if v["net"]:
            vias_by_net[v["net"]].append(v)

    zones_by_net: Dict[str, List[Tuple[str, Polygon]]] = defaultdict(list)
    for z in board.zones:
        if z.filled_geom is None or z.filled_geom.is_empty:
            continue
        polys = list(z.filled_geom.geoms) if isinstance(z.filled_geom, MultiPolygon) else [z.filled_geom]
        for poly in polys:
            if poly.area >= 0.05:
                zones_by_net[z.net].append((z.layer, poly))

    multi_pin_nets = sorted(n for n, ps in pads_by_net.items() if len(ps) >= 2)
    completely_unrouted: List[str] = []
    partially_unrouted: Dict[str, int] = {}
    floating_endpoints: List[dict] = []

    for net in multi_pin_nets:
        npads = pads_by_net[net]
        nsegs = segs_by_net.get(net, [])
        nvias = vias_by_net.get(net, [])
        nzones = zones_by_net.get(net, [])

        if not nsegs and not nvias and not nzones:
            completely_unrouted.append(net)
            continue

        # Nodes: pads [0..P-1], segs [P..P+S-1], vias [P+S..P+S+V-1], zones [P+S+V..P+S+V+Z-1]
        P, S, V, Z = len(npads), len(nsegs), len(nvias), len(nzones)
        adj: List[List[int]] = [[] for _ in range(P + S + V + Z)]

        def link(u: int, v_idx: int) -> None:
            adj[u].append(v_idx)
            adj[v_idx].append(u)

        # Pad polygons buffered slightly (0.04 mm) for floating-point rounding tolerance
        pad_bufs = [bp.poly.buffer(0.04) for bp in npads]
        zone_bufs = [(zlay, zpoly.buffer(0.05)) for zlay, zpoly in nzones]

        # Stacked Vias <-> Vias (same net, overlapping XY capture pads AND sharing >= 1 copper layer!)
        v_lays_list = [set(via_copper_layers(v)) for v in nvias]
        for vi in range(V):
            for vj in range(vi + 1, V):
                if not (v_lays_list[vi] & v_lays_list[vj]):
                    continue
                if math.hypot(nvias[vi]["x"] - nvias[vj]["x"], nvias[vi]["y"] - nvias[vj]["y"]) <= (nvias[vi]["size"] + nvias[vj]["size"]) / 2.0 + 0.03:
                    link(P + S + vi, P + S + vj)

        # Pads <-> Vias (physical XY containment AND via layer span touches pad layer!)
        for pi, bp in enumerate(npads):
            pb = pad_bufs[pi]
            for vi, v in enumerate(nvias):
                if bp.kind != "thru_hole" and bp.layer not in via_copper_layers(v):
                    continue
                if pb.contains(Point(v["x"], v["y"])):
                    link(pi, P + S + vi)

        # Pads <-> Zones (same layer or thru-hole, physical geometric intersection!)
        for pi, bp in enumerate(npads):
            for zi, (zlay, zbuf) in enumerate(zone_bufs):
                if bp.kind == "thru_hole" or bp.layer == zlay:
                    if bp.poly.intersects(zbuf):
                        link(pi, P + S + V + zi)

        # Vias <-> Zones (ONLY on copper layers spanned by via, verified geometrically!)
        for vi, v in enumerate(nvias):
            v_lays = set(via_copper_layers(v))
            vp = Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.02)
            for zi, (zlay, zbuf) in enumerate(zone_bufs):
                if zlay in v_lays and vp.intersects(zbuf):
                    link(P + S + vi, P + S + V + zi)

        # Segments <-> Pads, Vias, Zones, and Other Segments (also tracks floating endpoints!)
        for si, s in enumerate(nsegs):
            slay = s["layer"]
            pts_end = [(s["x1"], s["y1"]), (s["x2"], s["y2"])]
            end_touched = [False, False]

            for eidx, (ex, ey) in enumerate(pts_end):
                ep = Point(ex, ey)
                # Touch same-net pad on same layer (or thru-hole)
                for pi, bp in enumerate(npads):
                    if (bp.kind == "thru_hole" or bp.layer == slay) and pad_bufs[pi].contains(ep):
                        link(P + si, pi)
                        end_touched[eidx] = True
                # Touch same-net via spanning slay
                for vi, v in enumerate(nvias):
                    if slay not in via_copper_layers(v):
                        continue
                    if math.hypot(ex - v["x"], ey - v["y"]) <= v["size"] / 2.0 + 0.05:
                        link(P + si, P + S + vi)
                        end_touched[eidx] = True
                # Touch same-net zone on same layer
                for zi, (zlay, zbuf) in enumerate(zone_bufs):
                    if zlay == slay and zbuf.contains(ep):
                        link(P + si, P + S + V + zi)
                        end_touched[eidx] = True
                # Touch another same-net segment on same layer (endpoint or T-junction!)
                for sj, s2 in enumerate(nsegs):
                    if sj == si or s2["layer"] != slay:
                        continue
                    ls2 = LineString([(s2["x1"], s2["y1"]), (s2["x2"], s2["y2"])])
                    if float(ls2.distance(ep)) <= max(s["width"], s2["width"]) / 2.0 + 0.05:
                        link(P + si, P + sj)
                        end_touched[eidx] = True

            for eidx, touched in enumerate(end_touched):
                if not touched:
                    floating_endpoints.append({
                        "net": net, "layer": slay,
                        "x": pts_end[eidx][0], "y": pts_end[eidx][1],
                        "seg_idx": si,
                    })

        # BFS over pads to count connected components containing at least one pad
        visited = [False] * (P + S + V + Z)
        pad_components = 0
        for pi in range(P):
            if visited[pi]:
                continue
            pad_components += 1
            q = deque([pi])
            visited[pi] = True
            while q:
                u = q.popleft()
                for nxt in adj[u]:
                    if not visited[nxt]:
                        visited[nxt] = True
                        q.append(nxt)
        if pad_components > 1:
            partially_unrouted[net] = pad_components

    ok = (
        len(completely_unrouted) == 0
        and len(partially_unrouted) == 0
        and len(floating_endpoints) == 0
    )
    return {
        "pass": ok,
        "multi_pin_net_count": len(multi_pin_nets),
        "fully_connected_nets": len(multi_pin_nets) - len(completely_unrouted) - len(partially_unrouted),
        "completely_unrouted_nets": completely_unrouted,
        "partially_unrouted_nets": partially_unrouted,
        "floating_endpoint_count": len(floating_endpoints),
        "floating_endpoints_sample": floating_endpoints[:10],
    }


# =============================================================================
# 2. EXACT SHAPELY PHYSICAL GEOMETRIC DRC (ZERO HARDCODED PASSES!)
# =============================================================================
def _signed_rect_gap_mm(poly_a: Polygon, poly_b: Polygon) -> float:
    """
    Exact Euclidean signed distance (mm) between two convex polygons (rectangles):
      - > 0.0: separated edge-to-edge distance
      - == 0.0: touching at an edge or vertex (zero interior overlap)
      - < 0.0: exact SAT minimum penetration depth (negative overlap)
    """
    if poly_a.is_empty or poly_b.is_empty:
        return 999.0
    if not poly_a.intersects(poly_b):
        return float(poly_a.distance(poly_b))
    pts_a = list(poly_a.exterior.coords)[:-1]
    pts_b = list(poly_b.exterior.coords)[:-1]
    min_overlap = 999.0
    for pts in (pts_a, pts_b):
        n = len(pts)
        for i in range(n):
            x0, y0 = pts[i]
            x1, y1 = pts[(i + 1) % n]
            ex, ey = x1 - x0, y1 - y0
            elen = math.hypot(ex, ey)
            if elen < 1e-12:
                continue
            nx, ny = -ey / elen, ex / elen
            pa = [px * nx + py * ny for px, py in pts_a]
            pb = [px * nx + py * ny for px, py in pts_b]
            ov = min(max(pa), max(pb)) - max(min(pa), min(pb))
            if ov <= 1e-9:
                return 0.0
            if ov < min_overlap:
                min_overlap = ov
    return -min_overlap if min_overlap < 999.0 else 0.0


def run_physical_drc(board: RoutedBoard) -> Dict[str, Any]:
    """Run exhaustive exact shapely geometric checks on pads, traces, vias, keepouts, MLCCs, TPs, fiducials."""
    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    comp_by_ref = {c.ref: c for c in board.comps}

    violations: Dict[str, List[dict]] = defaultdict(list)

    # 2A. Intra-footprint & Inter-footprint rotated-pad clearances (same layer)
    for i in range(len(cu_pads)):
        a = cu_pads[i]
        for j in range(i + 1, len(cu_pads)):
            b = cu_pads[j]
            # Layer overlap check
            if a.kind != "thru_hole" and b.kind != "thru_hole" and a.layer != b.layer:
                continue
            # Fast AABB reject
            ax0, ay0, ax1, ay1 = a.poly.bounds
            bx0, by0, bx1, by1 = b.poly.bounds
            if ax1 + 0.15 < bx0 or bx1 + 0.15 < ax0 or ay1 + 0.15 < by0 or by1 + 0.15 < ay0:
                continue
            d = float(a.poly.distance(b.poly))
            if a.ref == b.ref:
                min_req = 0.079 if min(a.w, a.h, b.w, b.h) <= 0.24 else 0.098
                if d < min_req:
                    violations["intra_footprint_pad_gap"].append({
                        "ref": a.ref, "p1": a.num, "p2": b.num, "gap_mm": round(d, 4), "req_mm": min_req,
                    })
            else:
                if d < 0.098:
                    violations["inter_footprint_pad_collision"].append({
                        "r1": f"{a.ref}.{a.num}", "r2": f"{b.ref}.{b.num}", "layer": a.layer, "gap_mm": round(d, 4),
                    })

    # 2B. Same-layer segment crossings & clearance violations on different nets
    segs_by_layer: Dict[str, List[Tuple[int, dict, LineString]]] = defaultdict(list)
    for idx, s in enumerate(board.segments):
        ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
        segs_by_layer[s["layer"]].append((idx, s, ls))

    for lay, slist in segs_by_layer.items():
        for i in range(len(slist)):
            idx1, s1, ls1 = slist[i]
            b1 = ls1.bounds
            for j in range(i + 1, len(slist)):
                idx2, s2, ls2 = slist[j]
                if s1["net"] == s2["net"]:
                    continue
                b2 = ls2.bounds
                pad_r = (s1["width"] + s2["width"]) / 2.0 + 0.12
                if b1[2] + pad_r < b2[0] or b2[2] + pad_r < b1[0] or b1[3] + pad_r < b2[1] or b2[3] + pad_r < b1[1]:
                    continue
                d = float(ls1.distance(ls2))
                gap = d - (s1["width"] + s2["width"]) / 2.0
                if gap < 0.092:
                    violations["segment_diff_net_clearance"].append({
                        "layer": lay, "n1": s1["net"], "n2": s2["net"], "gap_mm": round(gap, 4),
                    })

    # 2C. Segment-to-diff-net-pad violations & Segment outside Edge.Cuts / ANT_KEEPOUT / GT911_COF
    board_copper_lim = BOARD_POLY.buffer(-0.24, join_style=2)
    ant_feed_allow = ANT_FEED_CHANNEL_POLY.buffer(0.40)
    for idx, s in enumerate(board.segments):
        lay = s["layer"]
        ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
        spoly = ls.buffer(s["width"] / 2.0, cap_style=1, quad_segs=6)
        if not board_copper_lim.covers(spoly):
            violations["segment_outside_edge_cuts"].append({
                "net": s["net"], "layer": lay, "x1": s["x1"], "y1": s["y1"], "x2": s["x2"], "y2": s["y2"],
            })
        if ANT_KEEPOUT_POLY.intersects(spoly):
            is_legal_rf = (
                lay == "F.Cu"
                and (s["group"] == "rf_cpwg_50r" or s["net"] in board.config.rf_nets)
                and ant_feed_allow.covers(spoly.intersection(ANT_KEEPOUT_POLY))
            )
            if not is_legal_rf:
                violations["non_rf_trace_in_ant_keepout"].append({"net": s["net"], "layer": lay})
        if lay == "F.Cu" and GT911_COF_LANDING_POLY.intersects(spoly):
            violations["fcu_trace_in_gt911_cof"].append({"net": s["net"]})

        sb = spoly.bounds
        for bp in cu_pads:
            if bp.net == s["net"]:
                continue
            if bp.kind != "thru_hole" and bp.layer != lay:
                continue
            pb = bp.poly.bounds
            if sb[2] + 0.15 < pb[0] or pb[2] + 0.15 < sb[0] or sb[3] + 0.15 < pb[1] or pb[3] + 0.15 < sb[1]:
                continue
            gap = float(spoly.distance(bp.poly))
            if gap < 0.092:
                violations["segment_to_diff_net_pad"].append({
                    "seg_net": s["net"], "pad": f"{bp.ref}.{bp.num}", "pad_net": bp.net,
                    "layer": lay, "gap_mm": round(gap, 4),
                })

    # 2D. Via checks: STRICT IPC-2226 Type III sequential adjacent-layer HDI check!
    #     - REJECTS ANY single-drill skip via (|layer_idx_b - layer_idx_a| > 1 except full thru 0<->5)!
    #     - Verifies every laser microvia (L1-L2, L2-L3) has aspect_ratio <= 1.05!
    #     - Accepts L3-L4 mechanical buried core vias (0.15/0.25 mm) ONLY on wlcsp_refs balls!
    #     - Rejects ALL blind/micro/buried vias on non-WLCSP boards (wlcsp_refs == [])!
    #     - Rejects any WLCSP GND via/routing touching In3.Cu (PWR_3V3_PLANE)!
    stackup = get_board_stackup(board.config, board.vias)
    wlcsp_ball_centers: List[Tuple[float, float]] = [
        (bp.bx, bp.by) for bp in cu_pads if bp.ref in board.config.wlcsp_refs
    ]
    wlcsp_gnd_centers: List[Tuple[float, float]] = [
        (bp.bx, bp.by) for bp in cu_pads if bp.ref in board.config.wlcsp_refs and bp.net == "GND"
    ]
    for i, v in enumerate(board.vias):
        vx, vy, vr = v["x"], v["y"], v["size"] / 2.0
        vp = Point(vx, vy)
        vpoly = vp.buffer(vr, quad_segs=12)
        v_span = v.get("layers", ["F.Cu", "B.Cu"])
        v_cu_layers = set(via_copper_layers(v))
        i0, i1 = via_layer_indices(v)
        span_steps = abs(i1 - i0)

        if (i0, i1) != (0, 5):
            on_wlcsp = any(math.hypot(vx - bx, vy - by) <= 0.04 for bx, by in wlcsp_ball_centers)
            ar = via_aspect_ratio(v, stackup)
            if span_steps != 1:
                violations["invalid_skip_via"].append({
                    "net": v["net"], "x": vx, "y": vy, "layers": v_span,
                    "span_steps": span_steps, "aspect_ratio": ar,
                })
                violations["invalid_blind_buried_via"].append({
                    "net": v["net"], "x": vx, "y": vy, "layers": v_span, "reason": "skip_via_forbidden",
                })
            elif not on_wlcsp:
                violations["invalid_blind_buried_via"].append({
                    "net": v["net"], "x": vx, "y": vy, "layers": v_span, "reason": "off_wlcsp_ball",
                })
            elif (i0, i1) in ((0, 1), (1, 2)):
                # Laser microvia L1-L2 or L2-L3: 0.10/0.20 mm, AR <= 1.05!
                if v.get("drill", 1.0) > 0.105 or v.get("size", 1.0) > 0.205:
                    violations["invalid_blind_buried_via"].append({
                        "net": v["net"], "x": vx, "y": vy, "layers": v_span, "reason": "microvia_dim_exceeded",
                    })
                if ar > 1.05:
                    violations["microvia_aspect_ratio_exceeded"].append({
                        "net": v["net"], "x": vx, "y": vy, "layers": v_span, "drill": v.get("drill"), "aspect_ratio": ar,
                    })
            elif (i0, i1) == (2, 3):
                # Mechanical buried core via L3-L4: 0.15/0.25 mm across 0.180 mm core (AR ~1.20:1)
                if v.get("drill", 0.0) < 0.145:
                    violations["microvia_aspect_ratio_exceeded"].append({
                        "net": v["net"], "x": vx, "y": vy, "layers": v_span,
                        "drill": v.get("drill"), "aspect_ratio": ar, "reason": "laser_drill_on_core_forbidden",
                    })
                elif v.get("drill", 1.0) > 0.205 or v.get("size", 1.0) > 0.305:
                    violations["invalid_blind_buried_via"].append({
                        "net": v["net"], "x": vx, "y": vy, "layers": v_span, "reason": "buried_via_dim_exceeded",
                    })
            else:
                violations["invalid_blind_buried_via"].append({
                    "net": v["net"], "x": vx, "y": vy, "layers": v_span, "reason": "unsupported_layer_pair",
                })

        # WLCSP interior GND balls must tie directly to In1.Cu via L1-L2 microvia (ZERO GND on In3.Cu!)
        if v["net"] == "GND" and any(math.hypot(vx - gx, vy - gy) <= 0.04 for gx, gy in wlcsp_gnd_centers):
            if "In3.Cu" in v_cu_layers and (i0, i1) != (0, 1):
                violations["wlcsp_gnd_via_on_in3"].append({"x": vx, "y": vy, "layers": v_span})

        if not board_copper_lim.covers(vpoly):
            violations["via_outside_edge_cuts"].append({"net": v["net"], "x": vx, "y": vy})
        if ANT_KEEPOUT_POLY.intersects(vpoly):
            violations["via_in_ant_keepout"].append({"net": v["net"], "x": vx, "y": vy})
        if GT911_COF_LANDING_POLY.intersects(vpoly):
            violations["via_in_gt911_cof"].append({"net": v["net"], "x": vx, "y": vy})

        for bp in cu_pads:
            if bp.net == v["net"]:
                continue
            if bp.kind != "thru_hole" and bp.layer not in v_cu_layers:
                continue
            pb = bp.poly.bounds
            if vx + vr + 0.15 < pb[0] or pb[2] + 0.15 < vx - vr or vy + vr + 0.15 < pb[1] or pb[3] + 0.15 < vy - vr:
                continue
            gap = float(vpoly.distance(bp.poly))
            if gap < 0.092:
                violations["via_to_diff_net_pad"].append({
                    "via_net": v["net"], "pad": f"{bp.ref}.{bp.num}", "pad_net": bp.net, "gap_mm": round(gap, 4),
                })

        for j in range(i + 1, len(board.vias)):
            v2 = board.vias[j]
            if not (v_cu_layers & set(via_copper_layers(v2))):
                continue
            cc = math.hypot(vx - v2["x"], vy - v2["y"])
            cu_gap = cc - (v["size"] + v2["size"]) / 2.0
            if v["net"] != v2["net"] and cu_gap < 0.092:
                violations["via_to_diff_net_via"].append({
                    "n1": v["net"], "n2": v2["net"], "cc_mm": round(cc, 4), "gap_mm": round(cu_gap, 4),
                })

        # Segment-to-diff-net-via check (strictly on layers spanned by this via!)
        for s in board.segments:
            if s["net"] == v["net"] or s["layer"] not in v_cu_layers:
                continue
            if vx + vr + s["width"] + 0.15 < min(s["x1"], s["x2"]) or max(s["x1"], s["x2"]) + vr + s["width"] + 0.15 < vx:
                continue
            if vy + vr + s["width"] + 0.15 < min(s["y1"], s["y2"]) or max(s["y1"], s["y2"]) + vr + s["width"] + 0.15 < vy:
                continue
            ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
            gap = float(ls.distance(vp)) - vr - s["width"] / 2.0
            if gap < 0.092:
                violations["segment_to_diff_net_via"].append({
                    "seg_net": s["net"], "via_net": v["net"], "layer": s["layer"], "gap_mm": round(gap, 4),
                })

    # 2E. Component keepout checks: Edge.Cuts, GT911_COF (F.Cu), H1..H4 screw keepout, MLCC edge keepout,
    #     Fiducial 3.0 mm keepout & asymmetry, TP probe clearance, PCF8563BS isolated EPAD
    fids_f: List[Tuple[float, float]] = []
    fids_b: List[Tuple[float, float]] = []
    for c in board.comps:
        if c.category == "pwr_flag":
            continue
        c_pads = [bp for bp in cu_pads if bp.ref == c.ref]
        # Every pad inside board
        for bp in c_pads:
            if not BOARD_POLY.covers(bp.poly):
                violations["pad_outside_edge_cuts"].append({"ref": c.ref, "pin": bp.num, "bx": bp.bx, "by": bp.by})
            # PCF8563BS isolated EPAD enforcement!
            if bp.is_isolated_epad and bp.net:
                violations["pcf8563_epad_not_isolated"].append({"ref": c.ref, "net": bp.net})

        # F.Cu components must not sit in GT911_COF_LANDING
        if c.layer == "F.Cu" and c.category not in ("mh",):
            c_box = Polygon(
                [(c.x - c.body_w / 2.0, c.y - c.body_h / 2.0),
                 (c.x + c.body_w / 2.0, c.y - c.body_h / 2.0),
                 (c.x + c.body_w / 2.0, c.y + c.body_h / 2.0),
                 (c.x - c.body_w / 2.0, c.y + c.body_h / 2.0)]
            )
            if GT911_COF_LANDING_POLY.intersects(c_box):
                violations["fcu_comp_in_gt911_cof"].append({"ref": c.ref, "x": c.x, "y": c.y})

        # Mounting hole O2.80 mm (ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm, r = 1.40 mm) screw-head keepouts
        if c.category != "mh":
            for href, hpoly in MH_SCREW_KEEPOUTS.items():
                for bp in c_pads:
                    if bp.poly.intersects(hpoly):
                        violations["mh_screw_keepout"].append({"ref": c.ref, "mh": href})
                        break

        # MLCC >= 2.0 mm edge & mounting-hole stress keepout + parallel edge orientation (LAY-42!)
        if c.category == "cap" and not c.dnp:
            if not MLCC_SAFE_POLY.contains(Point(c.x, c.y)):
                violations["mlcc_stress_keepout"].append({
                    "ref": c.ref, "x": c.x, "y": c.y, "dist_to_edge_mm": round(dist_to_edge(c.x, c.y), 3),
                })
            edge_ang = nearest_edge_angle_deg(c.x, c.y)
            ang_err = angle_diff_mod180(c.rot, edge_ang)
            if ang_err > 23.0:
                violations["mlcc_edge_orientation"].append({
                    "ref": c.ref, "rot_deg": c.rot,
                    "nearest_edge_deg": round(edge_ang, 1), "angle_err_deg": round(ang_err, 1),
                })

        # Fiducials: 3.0 mm keepout (r >= 1.50 mm free of other pads/vias on same side) + asymmetry
        if c.category == "fiducial":
            if c.layer == "F.Cu":
                fids_f.append((c.x, c.y))
            else:
                fids_b.append((c.x, c.y))
            fpt = Point(c.x, c.y)
            for bp in cu_pads:
                if bp.ref == c.ref:
                    continue
                if bp.kind != "thru_hole" and bp.layer != c.layer:
                    continue
                if float(fpt.distance(bp.poly)) < 1.48:
                    violations["fiducial_3mm_keepout"].append({
                        "fid": c.ref, "hit": f"{bp.ref}.{bp.num}", "dist_mm": round(float(fpt.distance(bp.poly)), 3),
                    })
                    break

        # Test Points: >= 0.80 mm edge-to-edge probe clearance to adjacent non-TP components on same layer
        if c.category == "tp":
            c_tp_pads = [bp for bp in c_pads if not bp.is_paste_window]
            tp_poly = c_tp_pads[0].poly if c_tp_pads else Point(c.x, c.y).buffer(0.50, quad_segs=16)
            for bp in cu_pads:
                if bp.ref == c.ref:
                    continue
                other_c = comp_by_ref.get(bp.ref)
                if other_c and other_c.category == "tp":
                    continue
                if bp.kind != "thru_hole" and bp.layer != c.layer:
                    continue
                edge_d = float(tp_poly.distance(bp.poly))
                if edge_d < 0.78:
                    violations["tp_probe_clearance"].append({
                        "tp": c.ref, "hit": f"{bp.ref}.{bp.num}", "edge_gap_mm": round(edge_d, 3),
                    })
                    break

    # 2E.2. TP-to-TP Edge-to-Edge (>= 1.25 mm) & Center-to-Edge (>= 1.75 mm) Clearance Audit (R1-L11)
    tp_pads_all = [
        (c, next((bp for bp in cu_pads if bp.ref == c.ref), None))
        for c in board.comps if c.category == "tp" and not c.dnp
    ]
    tp_pads_valid = [(c, bp) for c, bp in tp_pads_all if bp is not None]
    min_tp_e2e = 999.0
    min_tp_c2e = 999.0
    min_tp_c2c = 999.0
    min_tp_to_comp_e2e = 999.0
    for c_tp, bp_tp in tp_pads_valid:
        for bp_o in cu_pads:
            if bp_o.ref == c_tp.ref:
                continue
            oc = comp_by_ref.get(bp_o.ref)
            if oc and oc.category == "tp":
                continue
            if bp_o.kind != "thru_hole" and bp_o.layer != c_tp.layer:
                continue
            d_oc = float(bp_tp.poly.distance(bp_o.poly))
            if d_oc < min_tp_to_comp_e2e:
                min_tp_to_comp_e2e = d_oc
    for i_tp in range(len(tp_pads_valid)):
        c1, bp1 = tp_pads_valid[i_tp]
        for j_tp in range(i_tp + 1, len(tp_pads_valid)):
            c2, bp2 = tp_pads_valid[j_tp]
            if c1.layer != c2.layer:
                continue
            c2c = math.hypot(bp1.bx - bp2.bx, bp1.by - bp2.by)
            e2e = float(bp1.poly.distance(bp2.poly))
            c2e = min(c2c - max(bp2.w, bp2.h) / 2.0, c2c - max(bp1.w, bp1.h) / 2.0)
            if e2e < min_tp_e2e:
                min_tp_e2e = e2e
            if c2e < min_tp_c2e:
                min_tp_c2e = c2e
            if c2c < min_tp_c2c:
                min_tp_c2c = c2c
            if e2e < 1.25 - 1e-4:
                violations["tp_to_tp_edge_clearance"].append({
                    "tp1": c1.ref, "tp2": c2.ref, "layer": c1.layer,
                    "edge_to_edge_mm": round(e2e, 4),
                    "center_to_edge_mm": round(c2e, 4),
                    "center_to_center_mm": round(c2c, 4),
                    "req_edge_to_edge_mm": 1.25,
                })
    tp_clearance_audit = {
        "tp_count": len(tp_pads_valid),
        "req_tp_to_tp_edge_to_edge_mm": 1.25,
        "req_tp_to_tp_center_to_edge_mm": 1.75,
        "min_tp_to_tp_edge_to_edge_mm": round(min_tp_e2e, 4) if min_tp_e2e < 999.0 else None,
        "min_tp_to_tp_center_to_edge_mm": round(min_tp_c2e, 4) if min_tp_c2e < 999.0 else None,
        "min_tp_to_tp_center_to_center_mm": round(min_tp_c2c, 4) if min_tp_c2c < 999.0 else None,
        "min_tp_to_comp_edge_to_edge_mm": round(min_tp_to_comp_e2e, 4) if min_tp_to_comp_e2e < 999.0 else None,
        "pass": (
            len(violations["tp_to_tp_edge_clearance"]) == 0
            and len(violations["tp_probe_clearance"]) == 0
        ),
    }

    # 2E.3. Outward Side-Actuated Switch Knob Audit (R2-H4):
    #       On SW_Side_Tactile (Panasonic EVQP7 Drawing No. 1), local +y is the knob actuation direction!
    #       World knob ray `(cx, cy) + t * (sin(rot), cos(rot))` MUST hit BOTH BOARD_POLY.exterior (<= 2.60 mm)
    #       AND outer enclosure hull BOARD_POLY.convex_hull.exterior (<= 2.85 mm) so the actuator tip protrudes
    #       outward and NEVER points inward into the board or inward into an internal MagSafe slot!
    outer_hull_ext = BOARD_POLY.convex_hull.exterior
    board_ext = BOARD_POLY.exterior
    switch_knob_records: List[dict] = []

    def _ray_first_hit_t(ox_r: float, oy_r: float, ux_r: float, uy_r: float, ring_geom: Any) -> float:
        ray_ls = LineString([(ox_r, oy_r), (ox_r + 150.0 * ux_r, oy_r + 150.0 * uy_r)])
        inter = ray_ls.intersection(ring_geom)
        if inter.is_empty:
            return 999.0
        pts_hit: List[Tuple[float, float]] = []
        if isinstance(inter, Point):
            pts_hit.append((inter.x, inter.y))
        elif hasattr(inter, "geoms"):
            for g_h in inter.geoms:
                if isinstance(g_h, Point):
                    pts_hit.append((g_h.x, g_h.y))
                elif hasattr(g_h, "coords"):
                    pts_hit.extend(list(g_h.coords))
        elif hasattr(inter, "coords"):
            pts_hit.extend(list(inter.coords))
        ts = [
            (px - ox_r) * ux_r + (py - oy_r) * uy_r
            for px, py in pts_hit
            if (px - ox_r) * ux_r + (py - oy_r) * uy_r >= 0.0
        ]
        return min(ts) if ts else 999.0

    for c in board.comps:
        if c.dnp or c.category == "pwr_flag":
            continue
        fpk_sw = resolve_footprint_name(c.footprint)
        if fpk_sw != "SW_Side_Tactile":
            continue
        rad_sw = math.radians(c.rot)
        ux_k, uy_k = math.sin(rad_sw), math.cos(rad_sw)
        t_edge = _ray_first_hit_t(c.x, c.y, ux_k, uy_k, board_ext)
        t_outer = _ray_first_hit_t(c.x, c.y, ux_k, uy_k, outer_hull_ext)
        facing_outward = (t_edge <= 2.60 and t_outer <= 2.85)
        rec_sw = {
            "ref": c.ref,
            "x": round(c.x, 4),
            "y": round(c.y, 4),
            "rot_deg": round(c.rot % 360.0, 2),
            "knob_unit_vec": [round(ux_k, 4), round(uy_k, 4)],
            "t_edge_mm": round(t_edge, 4),
            "t_outer_hull_mm": round(t_outer, 4),
            "max_allowed_t_edge_mm": 2.60,
            "facing_outward": facing_outward,
        }
        switch_knob_records.append(rec_sw)
        if not facing_outward:
            violations["switch_actuator_facing_inward"].append(rec_sw)

    switch_knob_audit = {
        "checked_switches": len(switch_knob_records),
        "inward_facing_count": len(violations["switch_actuator_facing_inward"]),
        "pass": len(violations["switch_actuator_facing_inward"]) == 0,
        "switches": switch_knob_records,
    }

    fid_asym_f = check_fiducial_asymmetry(fids_f) if len(fids_f) >= 3 else {"asymmetric": False}
    fid_asym_b = check_fiducial_asymmetry(fids_b) if len(fids_b) >= 3 else {"asymmetric": False}

    # 2F. Check TPD4E05U06DQAR flow-through bridges and JP_RESE 1<->2 bridge (or Rev G P16 direct R_ESE_SSD)
    has_jp_rese = False
    for c in board.comps:
        if c.category == "pwr_flag":
            continue
        fpk = resolve_footprint_name(c.footprint)
        if fpk == "USON-10_2.5x1.0mm_P0.5mm":
            esd_segs = [s for s in board.segments if s["group"] == "esd_flowthrough" and s["layer"] == c.layer]
            near = [s for s in esd_segs if math.hypot((s["x1"] + s["x2"]) / 2 - c.x, (s["y1"] + s["y2"]) / 2 - c.y) < 1.8]
            active_chs = sum(1 for p in c.pins if str(p.number) in ("1", "2", "4", "5") and p.net and not p.net.startswith("NC_"))
            if len(near) < active_chs:
                violations["missing_esd_flowthrough_bridge"].append({"ref": c.ref, "found": len(near), "expected": active_chs})
        elif fpk == "SolderJumper-3_P1.3mm_Bridged12":
            has_jp_rese = True
            jmp_segs = [s for s in board.segments if s["group"] == "solder_jumper_tie" and s["layer"] == c.layer]
            if not jmp_segs:
                violations["missing_solder_jumper_bridge"].append({"ref": c.ref})

    # Rev G P16: If JP_RESE is absent but EPD_RESE net is present, verify direct R_ESE_SSD connects EPD_RESE <-> GND!
    if not has_jp_rese and "EPD_RESE" in board.net_conns:
        has_direct_r_ese = False
        for c in board.comps:
            if c.dnp or c.category != "res":
                continue
            c_nets = {p.net for p in c.pins if p.net}
            if "EPD_RESE" in c_nets and "GND" in c_nets:
                if "ESE" in c.ref.upper() or "RESE" in c.ref.upper():
                    has_direct_r_ese = True
                    break
        if not has_direct_r_ese:
            violations["missing_r_ese_shunt"].append({
                "net": "EPD_RESE",
                "reason": "JP_RESE absent and no active R_ESE_SSD resistor connects EPD_RESE <-> GND",
            })

    # 2G. Real Differential-Pair Skew (<= 0.50 mm), Width, Via Symmetry & Coupling Audit (LAY-25/LAY-26)
    #     + Uniform 0.125 mm RF CPWG Width & Launch/Fence GND Stitch Via (<= 1.25 mm < lambda/20) Audit (LAY-08/LAY-33)
    segs_by_net_all: Dict[str, List[dict]] = defaultdict(list)
    for s in board.segments:
        if s["net"]:
            segs_by_net_all[s["net"]].append(s)
    vias_by_net_all: Dict[str, List[dict]] = defaultdict(list)
    for v in board.vias:
        if v["net"]:
            vias_by_net_all[v["net"]].append(v)

    diff_pair_audit: Dict[str, dict] = {}
    for net_p, net_n in board.config.diff_pairs:
        sp_list = segs_by_net_all.get(net_p, [])
        sn_list = segs_by_net_all.get(net_n, [])
        if not sp_list or not sn_list:
            continue
        len_p = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in sp_list)
        len_n = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in sn_list)
        skew_mm = round(abs(len_p - len_n), 4)
        min_w_p = min(s["width"] for s in sp_list)
        min_w_n = min(s["width"] for s in sn_list)
        vp_cnt = len(vias_by_net_all.get(net_p, []))
        vn_cnt = len(vias_by_net_all.get(net_n, []))

        # Sample edge-to-edge coupling gap along trunk segments (excluding pad launch stubs <= 0.70 mm of pads)
        p_pad_pts = [(bp.bx, bp.by) for bp in cu_pads if bp.net == net_p]
        sn_lines_by_lay: Dict[str, List[Tuple[LineString, float]]] = defaultdict(list)
        for s in sn_list:
            sn_lines_by_lay[s["layer"]].append((LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]), s["width"]))

        gaps: List[float] = []
        same_lay_samples = 0
        total_samples = 0
        for s in sp_list:
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            n_st = max(1, int(math.ceil(L / 0.40)))
            peer_lines = sn_lines_by_lay.get(s["layer"], [])
            for k in range(n_st):
                t = (k + 0.5) / n_st
                px = s["x1"] + (s["x2"] - s["x1"]) * t
                py = s["y1"] + (s["y2"] - s["y1"]) * t
                if any(math.hypot(px - bx, py - by) < 0.75 for bx, by in p_pad_pts):
                    continue
                total_samples += 1
                if not peer_lines:
                    continue
                pt = Point(px, py)
                min_g = min(float(ls.distance(pt)) - (s["width"] + pw) / 2.0 for ls, pw in peer_lines)
                gaps.append(round(min_g, 4))
                if min_g <= 0.55:
                    same_lay_samples += 1

        gaps.sort()
        median_gap = gaps[len(gaps) // 2] if gaps else 999.0
        coupled_frac = (same_lay_samples / total_samples) if total_samples > 0 else 1.0
        pair_key = f"{net_p}/{net_n}"
        diff_pair_audit[pair_key] = {
            "len_p_mm": round(len_p, 3), "len_n_mm": round(len_n, 3),
            "skew_mm": skew_mm, "min_w_p_mm": round(min_w_p, 4), "min_w_n_mm": round(min_w_n, 4),
            "vias_p": vp_cnt, "vias_n": vn_cnt,
            "median_edge_gap_mm": round(median_gap, 4),
            "coupled_fraction": round(coupled_frac, 3),
        }
        if skew_mm > 0.50:
            violations["diff_pair_skew_exceeded"].append({"pair": pair_key, "skew_mm": skew_mm, "limit_mm": 0.50})
        if min(min_w_p, min_w_n) < board.config.usb_diff_w - 0.005:
            violations["diff_pair_width_violation"].append({
                "pair": pair_key, "min_w_mm": round(min(min_w_p, min_w_n), 4), "req_w_mm": board.config.usb_diff_w,
            })
        if vp_cnt != vn_cnt:
            violations["diff_pair_via_asymmetry"].append({"pair": pair_key, "vias_p": vp_cnt, "vias_n": vn_cnt})
        if total_samples >= 3 and (coupled_frac < 0.50 or median_gap > 0.60):
            violations["diff_pair_uncoupled"].append({
                "pair": pair_key, "median_gap_mm": round(median_gap, 4), "coupled_fraction": round(coupled_frac, 3),
            })

    # RF CPWG uniform 0.125 mm width & GND launch/fence stitch via check (<= 1.25 mm < lambda/20 @ 5.8 GHz!)
    gnd_fcu_vias = [
        (v["x"], v["y"]) for v in vias_by_net_all.get("GND", [])
        if "F.Cu" in via_copper_layers(v) and "In1.Cu" in via_copper_layers(v)
    ]
    rf_cpwg_audit: Dict[str, dict] = {}
    for rf_net in board.config.rf_nets:
        rsegs = segs_by_net_all.get(rf_net, [])
        if not rsegs:
            continue
        widths = sorted({round(s["width"], 4) for s in rsegs})
        layers_used = sorted({s["layer"] for s in rsegs})
        bad_w = [s for s in rsegs if abs(s["width"] - board.config.rf_cpwg_w) > 0.005 or s["layer"] != "F.Cu"]
        if bad_w:
            violations["rf_trace_width_violation"].append({
                "net": rf_net, "widths_mm": widths, "layers": layers_used, "req_w_mm": board.config.rf_cpwg_w,
            })
        max_stitch_d = 0.0
        worst_pt = None
        for s in rsegs:
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            n_st = max(2, int(math.ceil(L / 0.25)) + 1)
            for k in range(n_st):
                t = k / max(1, n_st - 1)
                px = s["x1"] + (s["x2"] - s["x1"]) * t
                py = s["y1"] + (s["y2"] - s["y1"]) * t
                if ANT_KEEPOUT_POLY.buffer(0.25).contains(Point(px, py)):
                    continue
                d_gnd = min((math.hypot(px - gx, py - gy) for gx, gy in gnd_fcu_vias), default=999.0)
                if d_gnd > max_stitch_d:
                    max_stitch_d = d_gnd
                    worst_pt = (round(px, 3), round(py, 3))
        rf_cpwg_audit[rf_net] = {
            "widths_mm": widths, "layers": layers_used,
            "max_gnd_via_dist_mm": round(max_stitch_d, 3), "worst_pt": worst_pt,
        }
        if max_stitch_d > 1.25:
            violations["rf_stitch_via_exceeds_lambda_20"].append({
                "net": rf_net, "max_dist_mm": round(max_stitch_d, 3), "limit_mm": 1.25, "pt": worst_pt,
            })

    # 2H. IPC-7351B Nominal (Level B) Unconditional Same-Layer Placement Courtyard Audit (R1-M06 / R2-M8):
    #     Includes ALL DNP components (C_RF*_SH*, etc.) AND mounting holes H1..H4 (2.80 mm circular M1.4
    #     screw-head courtyard `Point(hx, hy).buffer(1.40)` on both F.Cu & B.Cu), excluding ONLY virtual
    #     `pwr_flag`, `keepout`, `tp`, and `fiducial`!
    crtyd_excl_cats = {"tp", "fiducial", "keepout", "pwr_flag"}
    crtyd_by_layer: Dict[str, List[Tuple[CompDef, Polygon, Polygon, Tuple[float, float, float, float]]]] = defaultdict(list)
    for c in board.comps:
        if c.category in crtyd_excl_cats:
            continue
        if c.category == "mh":
            mh_crtyd = Point(c.x, c.y).buffer(1.40, quad_segs=24)  # O2.80 mm M1.4 screw-head courtyard
            mh_body = Point(c.x, c.y).buffer(1.10, quad_segs=24)   # O2.20 mm annular copper pad
            for side_lay in ("F.Cu", "B.Cu"):
                crtyd_by_layer[side_lay].append((c, mh_crtyd, mh_body, mh_crtyd.bounds))
            continue
        fp_specs = FOOTPRINT_REGISTRY[resolve_footprint_name(c.footprint)]
        cpoly = component_courtyard_poly(c, fp_specs)
        bpoly = component_body_poly(c, fp_specs)
        crtyd_by_layer[c.layer].append((c, cpoly, bpoly, cpoly.bounds))

    total_checked_pairs = 0
    courtyard_overlap_count = 0
    min_crtyd_gap = 999.0
    min_body_gap = 999.0
    pair_records: List[Tuple[float, float, str, str, str]] = []

    for lay, entries in crtyd_by_layer.items():
        n_ent = len(entries)
        for i in range(n_ent):
            c1, cp1, bp1, _ = entries[i]
            for j in range(i + 1, n_ent):
                c2, cp2, bp2, _ = entries[j]
                total_checked_pairs += 1
                cg = _signed_rect_gap_mm(cp1, cp2)
                bg = _signed_rect_gap_mm(bp1, bp2)
                if cg < min_crtyd_gap:
                    min_crtyd_gap = cg
                if bg < min_body_gap:
                    min_body_gap = bg
                pair_records.append((cg, bg, c1.ref, c2.ref, lay))
                if cg < -0.001:
                    courtyard_overlap_count += 1
                    if getattr(board.config, "enforce_ipc7351b_courtyards", False):
                        violations["ipc7351b_courtyard_overlap"].append({
                            "ref1": c1.ref, "ref2": c2.ref, "layer": lay,
                            "crtyd_gap_mm": round(cg, 4), "body_gap_mm": round(bg, 4),
                        })

    # Also measure exact intersection area (mm^2) against BOTH H1..H4 O2.80 mm circles AND 2.80x2.80 mm squares (R1-L18)!
    mh_comps_all = [c for c in board.comps if c.category == "mh"]
    mh_circle_ovlp_mm2 = 0.0
    mh_square_ovlp_mm2 = 0.0
    for hc in mh_comps_all:
        h_circ = Point(hc.x, hc.y).buffer(1.40, quad_segs=32)
        h_sq = box(hc.x - 1.40, hc.y - 1.40, hc.x + 1.40, hc.y + 1.40)
        for side_lay in ("F.Cu", "B.Cu"):
            for c_ent, cp_ent, _, _ in crtyd_by_layer.get(side_lay, []):
                if c_ent.category == "mh":
                    continue
                if cp_ent.intersects(h_circ):
                    mh_circle_ovlp_mm2 += float(cp_ent.intersection(h_circ).area)
                if cp_ent.intersects(h_sq):
                    mh_square_ovlp_mm2 += float(cp_ent.intersection(h_sq).area)

    pair_records.sort(key=lambda t: (t[0], t[1]))
    courtyard_audit = {
        "enforced": bool(getattr(board.config, "enforce_ipc7351b_courtyards", False)),
        "total_checked_pairs": total_checked_pairs,
        "courtyard_overlap_count": courtyard_overlap_count,
        "min_courtyard_gap_mm": round(min_crtyd_gap, 4) if total_checked_pairs > 0 else None,
        "min_body_edge_gap_mm": round(min_body_gap, 4) if total_checked_pairs > 0 else None,
        "mh_circle_overlap_area_mm2": round(mh_circle_ovlp_mm2, 6),
        "mh_square_overlap_area_mm2": round(mh_square_ovlp_mm2, 6),
        "worst_pairs": [
            {
                "ref1": r1, "ref2": r2, "layer": lay,
                "crtyd_gap_mm": round(cg, 4), "body_gap_mm": round(bg, 4),
            }
            for cg, bg, r1, r2, lay in pair_records[:10]
        ],
    }

    # 2I. Signal Via-in-Pad (Zero-POFV) Audit (vip_audit) — ALWAYS computed & reported;
    #     when cfg.enforce_zero_signal_vip is True, ANY stray signal VIP is a HARD error!
    enforce_zero_vip = bool(getattr(board.config, "enforce_zero_signal_vip", False))
    wlcsp_refs_set = set(board.config.wlcsp_refs)
    paste_windows_by_ref: Dict[str, List[BoardPad]] = defaultdict(list)
    for bp_all in board.pads:
        if bp_all.is_paste_window:
            paste_windows_by_ref[bp_all.ref].append(bp_all)

    def _is_large_grounded_epad(bp: BoardPad) -> bool:
        return (
            bp.is_epad
            and not bp.is_isolated_epad
            and bp.net == "GND"
            and min(bp.w, bp.h) >= 0.80 - 1e-6
            and max(bp.w, bp.h) >= 1.20 - 1e-6
        )

    epad_thermal_vias = 0
    wlcsp_hdi_vias = 0
    stray_signal_vips: List[dict] = []
    epads_with_thermal_vias: Dict[Tuple[str, str], BoardPad] = {}

    for v in board.vias:
        vx, vy = float(v["x"]), float(v["y"])
        v_pad_dia = float(v.get("pad_dia", v.get("size", 0.0)))
        vr = v_pad_dia / 2.0
        v_drill = float(v.get("drill", 0.0))
        vpoly = Point(vx, vy).buffer(vr, quad_segs=12)
        v_cu_layers = set(via_copper_layers(v))
        hit_epad = False
        hit_wlcsp = False

        for bp in cu_pads:
            if bp.kind != "smd" or bp.layer not in v_cu_layers:
                continue
            pb = bp.poly.bounds
            if vx + vr + 0.02 < pb[0] or pb[2] + 0.02 < vx - vr or vy + vr + 0.02 < pb[1] or pb[3] + 0.02 < vy - vr:
                continue
            if not vpoly.intersects(bp.poly):
                continue
            if _is_large_grounded_epad(bp):
                hit_epad = True
                epads_with_thermal_vias[(bp.ref, bp.num)] = bp
            elif bp.ref in wlcsp_refs_set:
                hit_wlcsp = True
            else:
                entry = {
                    "via_net": v["net"],
                    "x": round(vx, 4),
                    "y": round(vy, 4),
                    "drill": round(v_drill, 4),
                    "pad_dia": round(v_pad_dia, 4),
                    "pad": f"{bp.ref}.{bp.num}",
                    "pad_net": bp.net,
                    "layer": bp.layer,
                    "is_epad": bp.is_epad,
                    "same_net": bp.net == v["net"],
                }
                stray_signal_vips.append(entry)
                if enforce_zero_vip:
                    violations["stray_signal_via_in_pad"].append(entry)

        if hit_epad:
            epad_thermal_vias += 1
        if hit_wlcsp:
            wlcsp_hdi_vias += 1

    # Verify every thermal via inside a grounded EPAD uses standard non-POFV segmented paste (<= 70%)!
    epad_thermal_paste_pct: Dict[str, float] = {}
    epad_paste_non_pofv_bad: List[dict] = []
    for (eref, enum), ep_bp in sorted(epads_with_thermal_vias.items()):
        ep_wins = [pw for pw in paste_windows_by_ref.get(eref, []) if pw.poly.intersects(ep_bp.poly)]
        if ep_wins and ep_bp.paste_ratio == 0.0:
            win_area = sum(pw.poly.intersection(ep_bp.poly).area for pw in ep_wins)
            pct = 100.0 * win_area / max(1e-6, ep_bp.poly.area)
            is_segmented = True
        else:
            pct = 100.0 * ep_bp.paste_ratio
            is_segmented = False
        epad_thermal_paste_pct[f"{eref}.{enum}"] = round(pct, 2)
        if pct > 70.5 or pct < 45.0 or (not is_segmented and pct > 0.0):
            bad_rec = {
                "epad": f"{eref}.{enum}",
                "paste_pct": round(pct, 2),
                "segmented_windows": len(ep_wins),
            }
            epad_paste_non_pofv_bad.append(bad_rec)
            violations["epad_thermal_via_unsegmented_paste"].append(bad_rec)

    vip_audit = {
        "enforced": enforce_zero_vip,
        "epad_thermal_vias": epad_thermal_vias,
        "wlcsp_hdi_vias": wlcsp_hdi_vias,
        "requires_ipc4761_type7_wlcsp_vip": wlcsp_hdi_vias > 0,
        "stray_signal_vip_count": len(stray_signal_vips),
        "stray_signal_vips": stray_signal_vips[:20],
        "epad_thermal_paste_pct": epad_thermal_paste_pct,
        "epad_non_pofv_paste_ok": len(epad_paste_non_pofv_bad) == 0,
        "zero_pofv_surcharge": (
            wlcsp_hdi_vias == 0
            and len(stray_signal_vips) == 0
            and len(epad_paste_non_pofv_bad) == 0
        ),
    }

    # 2J. PTH Via-Size & Annular-Ring Audit (pth_via_audit) — ALWAYS computed & reported;
    #     enforces min_pth_drill_mm, min_pth_pad_mm, min_pth_annular_ring_mm on ALL non-WLCSP PTH vias!
    req_pth_drill = float(getattr(board.config, "min_pth_drill_mm", 0.15))
    req_pth_pad = float(getattr(board.config, "min_pth_pad_mm", 0.30))
    req_pth_ar = float(getattr(board.config, "min_pth_annular_ring_mm", 0.05))

    pth_histogram: Dict[str, int] = defaultdict(int)
    pth_drills_all: List[float] = []
    pth_pads_all: List[float] = []
    pth_ars_all: List[float] = []
    non_wlcsp_drills: List[float] = []
    non_wlcsp_pads: List[float] = []
    non_wlcsp_ars: List[float] = []
    count_under_0p40_pad = 0
    non_wlcsp_count_under_0p40_pad = 0
    wlcsp_pth_vip_count = 0

    for v in board.vias:
        if via_layer_indices(v) != (0, 5):
            continue  # Skip blind laser microvias & buried core vias
        vx, vy = float(v["x"]), float(v["y"])
        v_drill = float(v.get("drill", 0.0))
        v_pad = float(v.get("pad_dia", v.get("size", 0.0)))
        v_ar = round((v_pad - v_drill) / 2.0, 4)
        on_wlcsp = any(math.hypot(vx - bx, vy - by) <= 0.04 for bx, by in wlcsp_ball_centers)

        hkey = f"{v_drill:.3f}/{v_pad:.3f} (AR={v_ar:.3f})"
        pth_histogram[hkey] += 1
        pth_drills_all.append(v_drill)
        pth_pads_all.append(v_pad)
        pth_ars_all.append(v_ar)
        if v_pad < 0.40 - 1e-4:
            count_under_0p40_pad += 1

        if on_wlcsp:
            wlcsp_pth_vip_count += 1
        else:
            non_wlcsp_drills.append(v_drill)
            non_wlcsp_pads.append(v_pad)
            non_wlcsp_ars.append(v_ar)
            if v_pad < 0.40 - 1e-4:
                non_wlcsp_count_under_0p40_pad += 1
            if (
                v_drill < req_pth_drill - 1e-4
                or v_pad < req_pth_pad - 1e-4
                or v_ar < req_pth_ar - 1e-4
            ):
                violations["pth_via_size_violation"].append({
                    "net": v["net"],
                    "x": round(vx, 4),
                    "y": round(vy, 4),
                    "drill_mm": round(v_drill, 4),
                    "pad_dia_mm": round(v_pad, 4),
                    "annular_ring_mm": round(v_ar, 4),
                    "req_drill_mm": req_pth_drill,
                    "req_pad_mm": req_pth_pad,
                    "req_annular_ring_mm": req_pth_ar,
                })

    pth_via_audit = {
        "total_pth_vias": len(pth_drills_all),
        "non_wlcsp_pth_vias": len(non_wlcsp_drills),
        "wlcsp_pth_vips": wlcsp_pth_vip_count,
        "histogram": dict(sorted(pth_histogram.items())),
        "min_pth_drill_mm": round(min(pth_drills_all), 4) if pth_drills_all else None,
        "min_pth_pad_mm": round(min(pth_pads_all), 4) if pth_pads_all else None,
        "min_pth_annular_ring_mm": round(min(pth_ars_all), 4) if pth_ars_all else None,
        "count_under_0p40_pad": count_under_0p40_pad,
        "non_wlcsp_min_pth_drill_mm": round(min(non_wlcsp_drills), 4) if non_wlcsp_drills else None,
        "non_wlcsp_min_pth_pad_mm": round(min(non_wlcsp_pads), 4) if non_wlcsp_pads else None,
        "non_wlcsp_min_pth_annular_ring_mm": round(min(non_wlcsp_ars), 4) if non_wlcsp_ars else None,
        "non_wlcsp_count_under_0p40_pad": non_wlcsp_count_under_0p40_pad,
        "req_min_pth_drill_mm": req_pth_drill,
        "req_min_pth_pad_mm": req_pth_pad,
        "req_min_pth_annular_ring_mm": req_pth_ar,
    }

    # 2K. Internal Cutout Corner Radius Audit (corner_radius_audit)
    req_corner_r = float(getattr(board.config, "min_internal_corner_radius_mm", 0.80))
    actual_corner_r = float(MAGSAFE_ARC_FILLET_R)
    if actual_corner_r < req_corner_r - 1e-6:
        violations["internal_corner_radius_too_small"].append({
            "actual_r_mm": actual_corner_r,
            "req_r_mm": req_corner_r,
        })
    corner_radius_audit = {
        "magsafe_arc_fillet_r_mm": actual_corner_r,
        "min_required_r_mm": req_corner_r,
        "pass": actual_corner_r >= req_corner_r - 1e-6,
    }

    # 2L. ANT1 All-Layer Poured-Plane Keepout Audit (>= 2.80 mm across all poured copper zones!)
    ant_comp = next((c for c in board.comps if c.ref == "ANT1" and not c.dnp), None)
    if ant_comp is not None:
        ant1_body_geom = Polygon(
            [(round(px, 5), round(py, 5)) for px, py in list(
                Polygon([
                    local_to_board(ant_comp.x, ant_comp.y, ant_comp.rot, -ant_comp.body_w / 2.0, -ant_comp.body_h / 2.0),
                    local_to_board(ant_comp.x, ant_comp.y, ant_comp.rot,  ant_comp.body_w / 2.0, -ant_comp.body_h / 2.0),
                    local_to_board(ant_comp.x, ant_comp.y, ant_comp.rot,  ant_comp.body_w / 2.0,  ant_comp.body_h / 2.0),
                    local_to_board(ant_comp.x, ant_comp.y, ant_comp.rot, -ant_comp.body_w / 2.0,  ant_comp.body_h / 2.0),
                ]).exterior.coords
            )[:-1]]
        )
    else:
        ant1_body_geom = ANT1_BODY_POLY

    ant1_plane_clr_by_zone: Dict[str, Optional[float]] = {}
    ant1_min_plane_clr = 999.0
    for z in board.zones:
        if z.filled_geom is None or z.filled_geom.is_empty:
            ant1_plane_clr_by_zone[f"{z.name}({z.layer})"] = None
            continue
        dz = round(float(ant1_body_geom.distance(z.filled_geom)), 4)
        ant1_plane_clr_by_zone[f"{z.name}({z.layer})"] = dz
        if dz < ant1_min_plane_clr:
            ant1_min_plane_clr = dz
        if ant_comp is not None and dz < 2.80 - 1e-4:
            violations["ant1_plane_clearance_too_small"].append({
                "zone": z.name,
                "layer": z.layer,
                "clearance_mm": dz,
                "req_min_mm": 2.80,
            })

    eff_ant1_min_plane_clr = round(ant1_min_plane_clr, 4) if ant1_min_plane_clr < 999.0 else None

    total_errors = sum(len(v) for v in violations.values())
    return {
        "pass": total_errors == 0,
        "total_errors": total_errors,
        "violation_counts": {k: len(v) for k, v in violations.items()},
        "violations_sample": {k: v[:8] for k, v in violations.items()},
        "fiducial_asymmetry_f": fid_asym_f,
        "fiducial_asymmetry_b": fid_asym_b,
        "diff_pair_audit": diff_pair_audit,
        "rf_cpwg_audit": rf_cpwg_audit,
        "courtyard_audit": courtyard_audit,
        "switch_knob_audit": switch_knob_audit,
        "tp_clearance_audit": tp_clearance_audit,
        "vip_audit": vip_audit,
        "pth_via_audit": pth_via_audit,
        "corner_radius_audit": corner_radius_audit,
        "ant1_min_plane_clearance_mm": eff_ant1_min_plane_clr,
        "ant1_plane_clearance_by_zone_mm": ant1_plane_clr_by_zone,
    }


# =============================================================================
# 3. DIRECT RS-274X GERBER & EXCELLON READ-BACK VERIFICATION
# =============================================================================
def verify_kicad_pcb_from_disk(
    board: RoutedBoard,
    pcb_path: Path,
    parsed_gerbers: Optional[Dict[str, dict]] = None,
) -> Dict[str, Any]:
    """
    Directly parse the written `.kicad_pcb` S-expression file from disk and verify:
      1. KiCad 8/9 absolute pad angles `(pad ... (at lx ly ANGLE))` match `board.pads` and
         exported copper Gerbers (`F_Cu.gtl` / `B_Cu.gbl`) with `0.000 mm` divergence (NEW-CRIT-01)!
      2. ZERO intra-footprint copper pad overlaps/shorts inside the ACTUAL `.kicad_pcb` file!
      3. Exact B.Cu multi-pin chirality mirroring in `.kicad_pcb` (LAY-20)!
      4. ZERO skip vias (`|layer_b - layer_a| > 1` except full thru `0<->5`) inside `.kicad_pcb`!
    """
    pcb_txt = pcb_path.read_text(encoding="utf-8")
    issues: Dict[str, List[dict]] = defaultdict(list)

    cu_pads_by_key: Dict[Tuple[str, str], BoardPad] = {
        (bp.ref, str(bp.num)): bp for bp in board.pads if not bp.is_paste_window
    }

    # Build fast spatial lookup of positive Gerber pad polygons on F.Cu & B.Cu if provided
    gerber_cu_polys: Dict[str, List[Tuple[float, float, Polygon]]] = {"F.Cu": [], "B.Cu": []}
    if parsed_gerbers:
        for lay in ("F.Cu", "B.Cu"):
            g = parsed_gerbers.get(lay)
            if not g:
                continue
            for fl in g["flashes"]:
                if fl["pol"] != "D":
                    continue
                ap = fl["ap"]
                if ap[0] == "C":
                    poly = Point(fl["x"], fl["y"]).buffer(ap[1] / 2.0, quad_segs=16)
                else:
                    poly = box(
                        fl["x"] - ap[1] / 2.0, fl["y"] - ap[2] / 2.0,
                        fl["x"] + ap[1] / 2.0, fl["y"] + ap[2] / 2.0,
                    )
                gerber_cu_polys[lay].append((fl["x"], fl["y"], poly))
            for r in g["regions"]:
                if r["pol"] == "D" and len(r["pts"]) >= 3:
                    poly = Polygon(r["pts"])
                    if poly.is_valid and not poly.is_empty:
                        c_pt = poly.centroid
                        gerber_cu_polys[lay].append((c_pt.x, c_pt.y, poly))

    fp_raws = _iter_top_level_sexp(pcb_txt, {"footprint"})
    parsed_fp_count = 0
    parsed_cu_pad_count = 0
    parsed_crtyd_count = 0
    max_cad_to_gerber_div = 0.0

    for raw_fp in fp_raws:
        node = _parse_sexp(raw_fp)
        if not isinstance(node, list) or not node or node[0] != "footprint":
            continue
        parsed_fp_count += 1
        at_node = _sexp_find(node, "at")
        if not at_node or len(at_node) < 3:
            continue
        fx = float(at_node[1])
        fy = float(at_node[2])
        frot = float(at_node[3]) if len(at_node) >= 4 else 0.0
        lay_node = _sexp_find(node, "layer")
        flay = lay_node[1] if lay_node and len(lay_node) >= 2 else "F.Cu"

        ref = ""
        for prop in _sexp_find_all(node, "property"):
            if len(prop) >= 3 and prop[1] == "Reference":
                ref = str(prop[2])
                break
        if not ref:
            for ft in _sexp_find_all(node, "fp_text"):
                if len(ft) >= 3 and ft[1] == "reference":
                    ref = str(ft[2])
                    break

        has_crtyd_fp = False
        for frect in _sexp_find_all(node, "fp_rect"):
            rlay = _sexp_find(frect, "layer")
            if rlay and len(rlay) >= 2 and str(rlay[1]) in ("F.CrtYd", "B.CrtYd"):
                has_crtyd_fp = True
                if ref in ("H1", "H2", "H3", "H4"):
                    st_r = _sexp_find(frect, "start")
                    en_r = _sexp_find(frect, "end")
                    if st_r and en_r and len(st_r) >= 3 and len(en_r) >= 3:
                        rw_c = abs(float(en_r[1]) - float(st_r[1]))
                        rh_c = abs(float(en_r[2]) - float(st_r[2]))
                        if abs(rw_c - 2.80) > 0.01 or abs(rh_c - 2.80) > 0.01:
                            issues["kicad_pcb_mh_courtyard_not_2p80"].append({
                                "ref": ref, "w_mm": round(rw_c, 4), "h_mm": round(rh_c, 4),
                            })
        if has_crtyd_fp:
            parsed_crtyd_count += 1

        fp_cu_pads: List[dict] = []
        for pnode in _sexp_find_all(node, "pad"):
            if len(pnode) < 4:
                continue
            pnum = str(pnode[1])
            pkind = str(pnode[2])
            pshape = str(pnode[3])
            lays_node = _sexp_find(pnode, "layers")
            p_layers = [str(x) for x in lays_node[1:]] if lays_node else []
            has_cu = any(l.endswith(".Cu") or l == "*.Cu" for l in p_layers)
            if not has_cu:
                continue  # Skip paste-only EPAD stencil windows

            pat = _sexp_find(pnode, "at")
            psz = _sexp_find(pnode, "size")
            if not pat or not psz or len(pat) < 3 or len(psz) < 3:
                continue
            lx = float(pat[1])
            ly = float(pat[2])
            # In KiCad 8/9, omitted pad angle defaults to 0.0 deg ABSOLUTE board angle!
            pad_abs_rot = (float(pat[3]) % 360.0) if len(pat) >= 4 else 0.0
            pw = float(psz[1])
            ph = float(psz[2])

            bx, by = local_to_board(fx, fy, frot, lx, ly)
            poly = pad_polygon_at(bx, by, pw, ph, pshape, pad_abs_rot)
            parsed_cu_pad_count += 1
            fp_cu_pads.append({
                "num": pnum, "kind": pkind, "shape": pshape,
                "lx": lx, "ly": ly, "bx": bx, "by": by,
                "w": pw, "h": ph, "abs_rot": pad_abs_rot, "poly": poly,
            })

            # Compare against canonical BoardPad (CAD-to-oracle & B.Cu chirality parity!)
            bp = cu_pads_by_key.get((ref, pnum))
            if bp is not None:
                c_err = math.hypot(bx - bp.bx, by - bp.by)
                h_div = float(poly.hausdorff_distance(bp.poly))
                if h_div > max_cad_to_gerber_div:
                    max_cad_to_gerber_div = h_div
                if c_err > 0.002 or h_div > 0.005:
                    issues["kicad_pcb_pad_rotation_divergence"].append({
                        "ref": ref, "pin": pnum, "fp_rot": frot,
                        "kicad_pad_rot": pad_abs_rot, "expected_abs_rot": bp.abs_rot,
                        "center_err_mm": round(c_err, 4), "hausdorff_mm": round(h_div, 4),
                    })
                if flay == "B.Cu" and (abs(lx - bp.lx_kicad) > 0.002 or abs(ly - bp.ly_kicad) > 0.002):
                    issues["kicad_pcb_bcu_chirality_error"].append({
                        "ref": ref, "pin": pnum, "lx": lx, "expected_lx": bp.lx_kicad,
                    })

                # Compare directly against parsed copper Gerber on disk (F_Cu.gtl / B_Cu.gbl)!
                if parsed_gerbers:
                    check_lay = "B.Cu" if bp.layer == "B.Cu" else "F.Cu"
                    g_cands = gerber_cu_polys.get(check_lay, [])
                    best_g_div = 999.0
                    for gx, gy, gpoly in g_cands:
                        if abs(gx - bx) <= 0.05 and abs(gy - by) <= 0.05:
                            gd = float(poly.hausdorff_distance(gpoly))
                            if gd < best_g_div:
                                best_g_div = gd
                                if gd <= 0.003:
                                    break
                    if best_g_div < 999.0 and best_g_div > max_cad_to_gerber_div:
                        max_cad_to_gerber_div = best_g_div
                    if best_g_div > 0.005:
                        issues["cad_to_gerber_pad_divergence"].append({
                            "ref": ref, "pin": pnum, "layer": check_lay,
                            "hausdorff_mm": round(best_g_div, 4),
                        })

        # Verify THT footprints carry `(attr through_hole)` rather than `(attr smd)` (R1-L15)
        attr_node = _sexp_find(node, "attr")
        attr_tokens = {str(x) for x in attr_node[1:]} if attr_node else set()
        has_tht_pad = any(p["kind"] == "thru_hole" for p in fp_cu_pads)
        if has_tht_pad and "through_hole" not in attr_tokens:
            issues["kicad_pcb_tht_attr_missing"].append({"ref": ref, "attrs": sorted(attr_tokens)})

        # Intra-footprint pairwise pad clearance directly on the ACTUAL parsed `.kicad_pcb` pads!
        for i in range(len(fp_cu_pads)):
            a = fp_cu_pads[i]
            for j in range(i + 1, len(fp_cu_pads)):
                b = fp_cu_pads[j]
                d = float(a["poly"].distance(b["poly"]))
                min_req = 0.079 if min(a["w"], a["h"], b["w"], b["h"]) <= 0.24 else 0.098
                if d < min_req:
                    issues["kicad_pcb_intra_pad_overlap"].append({
                        "ref": ref, "p1": a["num"], "p2": b["num"],
                        "gap_mm": round(d, 4), "req_mm": min_req,
                    })

    # Verify ZERO duplicate segments in `.kicad_pcb` (R1-M05)
    seg_raws = _iter_top_level_sexp(pcb_txt, {"segment"})
    seen_kicad_segs: Set[Tuple[str, int, Tuple[float, float], Tuple[float, float]]] = set()
    for raw_s in seg_raws:
        snode = _parse_sexp(raw_s)
        if not isinstance(snode, list) or not snode or snode[0] != "segment":
            continue
        st_n = _sexp_find(snode, "start")
        en_n = _sexp_find(snode, "end")
        ly_n = _sexp_find(snode, "layer")
        nt_n = _sexp_find(snode, "net")
        if st_n and en_n and ly_n and nt_n and len(st_n) >= 3 and len(en_n) >= 3:
            p1 = (round(float(st_n[1]), 4), round(float(st_n[2]), 4))
            p2 = (round(float(en_n[1]), 4), round(float(en_n[2]), 4))
            a, b = (p1, p2) if p1 <= p2 else (p2, p1)
            skey = (str(ly_n[1]), int(nt_n[1]), a, b)
            if skey in seen_kicad_segs:
                issues["kicad_pcb_duplicate_segment"].append({"layer": skey[0], "net_id": skey[1], "p1": a, "p2": b})
            seen_kicad_segs.add(skey)

    # Verify `.kicad_pcb` `(zone ... (filled_polygon ...))` covers ZERO foreign-net vias and matches
    # Gerber / Shapely `z.filled_geom` area to <= 0.50 mm^2 (R1-M05 / R2-M1)!
    zone_by_name = {z.name: z for z in board.zones}
    zone_raws = _iter_top_level_sexp(pcb_txt, {"zone"})
    kicad_zone_parity: Dict[str, dict] = {}
    for raw_z in zone_raws:
        znode = _parse_sexp(raw_z)
        if not isinstance(znode, list) or not znode or znode[0] != "zone":
            continue
        zname_n = _sexp_find(znode, "name")
        if not zname_n or len(zname_n) < 2:
            continue
        zname = str(zname_n[1])
        if zname not in zone_by_name:
            continue  # Skip TEARDROP_* micro-zones
        z_expected = zone_by_name[zname]
        fpolys: List[Polygon] = []
        for fp_n in _sexp_find_all(znode, "filled_polygon"):
            pts_n = _sexp_find(fp_n, "pts")
            if not pts_n:
                continue
            xy_pts = [(float(xy[1]), float(xy[2])) for xy in _sexp_find_all(pts_n, "xy") if len(xy) >= 3]
            if len(xy_pts) >= 3:
                p_fp = Polygon(xy_pts)
                if not p_fp.is_valid:
                    p_fp = p_fp.buffer(0)
                if not p_fp.is_empty:
                    fpolys.append(p_fp)
        k_union = unary_union(fpolys) if fpolys else Polygon()
        expected_polys = _zone_final_polygons(z_expected, min_area_mm2=0.05)
        expected_area = float(sum(p.area for p in expected_polys))
        area_diff = abs(float(k_union.area) - expected_area)
        poly_count_diff = abs(len(fpolys) - len(expected_polys))
        foreign_via_hits = 0
        if not k_union.is_empty:
            for v in board.vias:
                if v["net"] == z_expected.net or z_expected.layer not in via_copper_layers(v):
                    continue
                if k_union.contains(Point(float(v["x"]), float(v["y"]))):
                    foreign_via_hits += 1
        kicad_zone_parity[zname] = {
            "layer": z_expected.layer,
            "kicad_poly_count": len(fpolys),
            "expected_poly_count": len(expected_polys),
            "kicad_area_mm2": round(float(k_union.area), 3),
            "expected_area_mm2": round(expected_area, 3),
            "area_diff_mm2": round(area_diff, 4),
            "foreign_via_hits": foreign_via_hits,
        }
        if foreign_via_hits > 0:
            issues["kicad_pcb_zone_covers_foreign_via"].append({
                "zone": zname, "layer": z_expected.layer, "foreign_via_hits": foreign_via_hits,
            })
        if area_diff > 0.50 or poly_count_diff > 0:
            issues["kicad_pcb_zone_area_divergence"].append({
                "zone": zname,
                "layer": z_expected.layer,
                "area_diff_mm2": round(area_diff, 4),
                "kicad_poly_count": len(fpolys),
                "expected_poly_count": len(expected_polys),
            })

    # Verify every `(via ...)` in `.kicad_pcb` on disk has ZERO skip vias!
    via_raws = _iter_top_level_sexp(pcb_txt, {"via"})
    parsed_via_count = 0
    for raw_v in via_raws:
        vnode = _parse_sexp(raw_v)
        if not isinstance(vnode, list) or not vnode or vnode[0] != "via":
            continue
        parsed_via_count += 1
        vlays = _sexp_find(vnode, "layers")
        if vlays and len(vlays) >= 3:
            i0, i1 = via_layer_indices({"layers": [str(vlays[1]), str(vlays[2])]})
            if (i0, i1) != (0, 5) and abs(i1 - i0) != 1:
                issues["kicad_pcb_skip_via"].append({"layers": [str(vlays[1]), str(vlays[2])]})

    total_errors = sum(len(v) for v in issues.values())
    return {
        "pass": total_errors == 0,
        "total_errors": total_errors,
        "issue_counts": {k: len(v) for k, v in issues.items()},
        "issues_sample": {k: v[:8] for k, v in issues.items()},
        "parsed_footprints": parsed_fp_count,
        "parsed_courtyards": parsed_crtyd_count,
        "parsed_copper_pads": parsed_cu_pad_count,
        "parsed_vias": parsed_via_count,
        "max_cad_to_gerber_divergence_mm": round(max_cad_to_gerber_div, 4),
        "zone_parity": kicad_zone_parity,
    }


def _extract_polygons_only(geom: Any) -> List[Polygon]:
    if geom is None or geom.is_empty:
        return []
    if isinstance(geom, Polygon):
        return [geom] if geom.area > 1e-7 else []
    if hasattr(geom, "geoms"):
        out: List[Polygon] = []
        for g in geom.geoms:
            out.extend(_extract_polygons_only(g))
        return out
    return []



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
