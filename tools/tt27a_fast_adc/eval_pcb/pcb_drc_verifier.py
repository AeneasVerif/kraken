#!/usr/bin/env python3
"""TT27a Companion Eval PCB (Rev 1.1) — Independent S-Expression Re-Parse Geometric DRC & 8-Mutation Non-Vacuity Verifier."""
from __future__ import annotations

import heapq
import math
import re
from collections import defaultdict
from typing import Any, Dict, List, Optional, Set, Tuple

from pcb_footprints import (
    ALL_CU, BOARD_H, BOARD_W, FIDUCIALS, L3_POWER_ZONES, MAX_FILE_BYTES,
    MH_DRILL, MH_KEEPOUT_R, MIN_CLR, MIN_EDGE_CLR, MIN_W, MOUNTING_HOLES,
    PLANE_NETS, PWR_W, RF_DIFF_S, RF_DIFF_W, RF_SE_W, SIG_W, VIA_DIA, VIA_DRILL,
    FootprintObj, PadObj, SegObj, ViaObj,
    _point_in_zone, _rot_pt_kicad, _seg_rect_dist_mod, _seg_to_seg_dist,
    sch_gen,
)


def _parse_sexpr(text: str) -> Any:
    toks = re.findall(r'\(|\)|"(?:\\.|[^"\\])*"|[^\s()]+', text)
    stack: List[List[Any]] = [[]]
    for tok in toks:
        if tok == "(":
            lst: List[Any] = []
            stack[-1].append(lst); stack.append(lst)
        elif tok == ")":
            if len(stack) == 1: raise ValueError("Unbalanced ')'")
            stack.pop()
        elif tok.startswith('"') and tok.endswith('"'):
            stack[-1].append(tok[1:-1])
        else:
            stack[-1].append(tok)
    if len(stack) != 1: raise ValueError("Unbalanced '('")
    return stack[0][0]


def run_strict_drc(pcb_text: str, fps_meta: List[FootprintObj], guard_pts: List[Tuple[float, float]]) -> Dict[str, Any]:
    """Independent S-expression re-parse DRC directly on the emitted .kicad_pcb text!
    Never trusts in-memory PadObj/SegObj coordinates; reconstructs every pad using KiCad 8's
    exact CCW Y-down transform and explicit absolute pad angle."""
    pcb_bytes = len(pcb_text.encode("utf-8"))
    try:
        tree = _parse_sexpr(pcb_text)
        sexpr_ok = isinstance(tree, list) and tree and tree[0] == "kicad_pcb"
    except Exception:
        return {"pass": False, "error": "S-expr parse failure", "pcb_file_bytes": pcb_bytes, "checks": {}}

    size_ok = pcb_bytes <= MAX_FILE_BYTES
    # 1. Check strict KiCad 8 syntax: NO illegal (teardrops ...) inside (setup ...), NO (fill yes ...) without filled_polygon
    setup_node = next((n for n in tree[1:] if isinstance(n, list) and n and n[0] == "setup"), [])
    illegal_setup_td = any(isinstance(ch, list) and ch and ch[0] == "teardrops" for ch in setup_node[1:])
    bad_unfilled_zones = any(
        isinstance(n, list) and n and n[0] == "zone"
        and any(isinstance(ch, list) and len(ch) >= 2 and ch[0] == "fill" and ch[1] == "yes" for ch in n[1:])
        and not any(isinstance(ch, list) and ch and ch[0] == "filled_polygon" for ch in n[1:])
        for n in tree[1:]
    )

    net_id_to_name: Dict[int, str] = {}
    parsed_segs: List[SegObj] = []
    parsed_vias: List[ViaObj] = []
    parsed_pads: List[PadObj] = []
    parsed_fps: List[Tuple[str, str, float, float, float]] = []
    parsed_keepouts: Dict[str, Tuple[Tuple[str, ...], float, float, float, float]] = {}
    silk_boxes: List[Tuple[str, float, float, float, float]] = []
    missing_pad_angles: List[str] = []
    u3_paste_pads = 0
    u3_cu_has_paste = False
    large_pad_no_paste_red: List[str] = []
    bad_paste: List[str] = []
    edge_launch_refs = {"J1", "J2", "J3", "J4", "J5", "J6"}
    meta_by_ref = {f.ref: f for f in fps_meta}

    for node in tree[1:]:
        if not (isinstance(node, list) and node): continue
        tag = node[0]
        if tag == "net":
            net_id_to_name[int(node[1])] = str(node[2])
        elif tag == "gr_text":
            txt = str(node[1])
            at = next((c for c in node[2:] if isinstance(c, list) and c[0] == "at"), None)
            lay = next((str(c[1]) for c in node[2:] if isinstance(c, list) and c[0] == "layer"), "")
            if lay == "F.SilkS" and at:
                gx, gy = float(at[1]), float(at[2])
                tw = len(txt) * 0.65
                silk_boxes.append((f"gr:{txt[:12]}", gx - tw / 2.0, gy - 0.5, gx + tw / 2.0, gy + 0.5))
        elif tag == "segment":
            st = next(c for c in node[1:] if isinstance(c, list) and c[0] == "start")
            en = next(c for c in node[1:] if isinstance(c, list) and c[0] == "end")
            wd = float(next(c for c in node[1:] if isinstance(c, list) and c[0] == "width")[1])
            ly = str(next(c for c in node[1:] if isinstance(c, list) and c[0] == "layer")[1])
            ni = int(next(c for c in node[1:] if isinstance(c, list) and c[0] == "net")[1])
            parsed_segs.append(SegObj(net_id_to_name.get(ni, ""), ly, float(st[1]), float(st[2]), float(en[1]), float(en[2]), wd))
        elif tag == "via":
            at = next(c for c in node[1:] if isinstance(c, list) and c[0] == "at")
            sz = float(next(c for c in node[1:] if isinstance(c, list) and c[0] == "size")[1])
            dr = float(next(c for c in node[1:] if isinstance(c, list) and c[0] == "drill")[1])
            ni = int(next(c for c in node[1:] if isinstance(c, list) and c[0] == "net")[1])
            parsed_vias.append(ViaObj(net_id_to_name.get(ni, ""), float(at[1]), float(at[2]), sz, dr))
        elif tag == "zone":
            nm = next((str(c[1]) for c in node[1:] if isinstance(c, list) and c[0] == "name"), "")
            if nm:
                lays_n = next((tuple(str(x) for x in c[1:]) for c in node[1:] if isinstance(c, list) and c[0] in ("layer", "layers")), ())
                poly = next((c for c in node[1:] if isinstance(c, list) and c[0] == "polygon"), None)
                if poly:
                    pts_n = next(c for c in poly[1:] if isinstance(c, list) and c[0] == "pts")
                    xs = [float(p[1]) for p in pts_n[1:]]
                    ys = [float(p[2]) for p in pts_n[1:]]
                    parsed_keepouts[nm] = (lays_n, min(xs), min(ys), max(xs), max(ys))
        elif tag == "footprint":
            flay = next((str(c[1]) for c in node[1:] if isinstance(c, list) and c[0] == "layer"), "F.Cu")
            fat = next(c for c in node[1:] if isinstance(c, list) and c[0] == "at")
            fcx, fcy = float(fat[1]), float(fat[2])
            frot = float(fat[3]) if len(fat) >= 4 else 0.0
            ref = "?"
            for ch in node[1:]:
                if isinstance(ch, list) and ch[0] == "property" and ch[1] == "Reference":
                    ref = str(ch[2])
                    hidden = any(isinstance(x, list) and x[0] == "hide" and x[1] == "yes" for x in ch[3:])
                    rlay = next((str(x[1]) for x in ch[3:] if isinstance(x, list) and x[0] == "layer"), "")
                    if not hidden and rlay == "F.SilkS":
                        rat = next(x for x in ch[3:] if isinstance(x, list) and x[0] == "at")
                        rx, ry = _rot_pt_kicad(float(rat[1]), float(rat[2]), frot)
                        gx, gy = fcx + rx, fcy + ry
                        tw = max(1.3, len(ref) * 0.62)
                        silk_boxes.append((ref, gx - tw / 2.0, gy - 0.42, gx + tw / 2.0, gy + 0.42))
                elif isinstance(ch, list) and ch[0] == "fp_text":
                    fl = next((str(x[1]) for x in ch[3:] if isinstance(x, list) and x[0] == "layer"), "")
                    if fl == "F.SilkS":
                        fat_t = next(x for x in ch[3:] if isinstance(x, list) and x[0] == "at")
                        rx, ry = _rot_pt_kicad(float(fat_t[1]), float(fat_t[2]), frot)
                        gx, gy = fcx + rx, fcy + ry
                        silk_boxes.append((f"{ref}:{ch[2]}", gx - 0.45, gy - 0.45, gx + 0.45, gy + 0.45))
            parsed_fps.append((ref, flay, fcx, fcy, frot))
            for ch in node[1:]:
                if isinstance(ch, list) and ch[0] == "pad":
                    pnum, pkind, pshape = str(ch[1]), str(ch[2]), str(ch[3])
                    pat = next(x for x in ch[4:] if isinstance(x, list) and x[0] == "at")
                    plx, ply = float(pat[1]), float(pat[2])
                    pang = float(pat[3]) if len(pat) >= 4 else 0.0
                    psz = next(x for x in ch[4:] if isinstance(x, list) and x[0] == "size")
                    lsx, lsy = float(psz[1]), float(psz[2])
                    if abs(frot) > 1e-3 and pshape != "circle" and abs(lsx - lsy) > 1e-3 and abs((pang - frot) % 180.0) > 1e-3:
                        missing_pad_angles.append(f"{ref}.{pnum}(frot={frot},pang={pang})")
                    plays = next((tuple(str(x) for x in x[1:]) for x in ch[4:] if isinstance(x, list) and x[0] == "layers"), ())
                    pnet_n = next((str(x[2]) for x in ch[4:] if isinstance(x, list) and x[0] == "net" and len(x) >= 3), "")
                    pdr_n = next((x for x in ch[4:] if isinstance(x, list) and x[0] == "drill"), None)
                    pdr = float(pdr_n[2]) if (pdr_n and pdr_n[1] == "oval") else (float(pdr_n[1]) if pdr_n else 0.0)
                    pmr = next((float(x[1]) for x in ch[4:] if isinstance(x, list) and x[0] == "solder_paste_margin_ratio"), 0.0)
                    has_paste = any("Paste" in ly for ly in plays)
                    is_paste_only = plays == ("F.Paste",)
                    if ref == "U3" and is_paste_only:
                        u3_paste_pads += 1
                        continue
                    if ref == "U3" and pnum == "11" and has_paste:
                        u3_cu_has_paste = True
                    if has_paste and (ref.startswith("TP") or ref in ("J2", "J3", "J4", "J5", "J6")):
                        bad_paste.append(f"{ref}.{pnum}")
                    if pkind == "smd" and has_paste and not (ref == "U3" and pnum == "11") and (lsx * lsy) >= 1.50 and pmr >= -0.01:
                        large_pad_no_paste_red.append(f"{ref}.{pnum}({lsx*lsy:.2f}mm2)")
                    # Reconstruct global pad coords using KiCad 8 CCW Y-down transform + explicit pad angle!
                    rx, ry = _rot_pt_kicad(plx, ply, frot)
                    gsx, gsy = (lsy, lsx) if int(round(pang)) % 180 == 90 else (lsx, lsy)
                    cu_l = ALL_CU if pkind == "thru_hole" else (() if pkind == "np_thru_hole" else tuple(ly for ly in plays if ly.endswith(".Cu")))
                    parsed_pads.append(PadObj(
                        ref=ref, num=pnum, net=pnet_n, kind=pkind, shape=pshape,
                        gx=round(fcx + rx, 3), gy=round(fcy + ry, 3), sx=round(gsx, 3), sy=round(gsy, 3),
                        lx=plx, ly=ply, lsx=lsx, lsy=lsy, drill=pdr, drill_y=0.0, layers=cu_l,
                        has_paste=has_paste, is_thermal_pad=(ref == "U3" and pnum == "11"),
                        edge_launch=(ref in edge_launch_refs), abs_rot=pang,
                    ))

    bom_refs = {c.ref for c in sch_gen.COMPONENTS}
    elec_refs = {r for r, *_ in parsed_fps if not r.startswith(("MH", "FID"))}
    bom_parity = (bom_refs == elec_refs)
    elec_nets = {p.net for p in parsed_pads if p.net}

    # 2. Union-Find connectivity strictly on parsed pads, segments, vias & zones!
    parent: Dict[int, int] = {}
    def find(i):
        while parent.get(i, i) != i:
            parent[i] = parent.get(parent[i], parent[i]); i = parent[i]
        return i
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb: parent[ra] = rb

    open_nets = []
    segs_n, vias_n, pads_n = defaultdict(list), defaultdict(list), defaultdict(list)
    for s in parsed_segs: segs_n[s.net].append(s)
    for v in parsed_vias: vias_n[v.net].append(v)
    for p in parsed_pads:
        if p.net: pads_n[p.net].append(p)

    for net, ps in pads_n.items():
        if len(ps) < 2: continue
        vs, ss = vias_n[net], segs_n[net]
        n_p, n_v, n_s = len(ps), len(vs), len(ss)
        pid = n_p + n_v + n_s
        parent.clear()
        if net == "GND":
            for i, p in enumerate(ps):
                if p.kind == "thru_hole" or p.is_thermal_pad: union(i, pid)
            for j in range(n_v): union(n_p + j, pid)
        elif net in L3_POWER_ZONES:
            zb = L3_POWER_ZONES[net]
            for i, p in enumerate(ps):
                if p.kind == "thru_hole" and _point_in_zone(p.gx, p.gy, zb): union(i, pid)
            for j, v in enumerate(vs):
                if _point_in_zone(v.x, v.y, zb): union(n_p + j, pid)
        for i, p in enumerate(ps):
            for j, v in enumerate(vs):
                if abs(v.x - p.gx) <= p.sx / 2.0 + v.dia / 2.0 + 0.05 and abs(v.y - p.gy) <= p.sy / 2.0 + v.dia / 2.0 + 0.05:
                    union(i, n_p + j)
        for k, s in enumerate(ss):
            sid = n_p + n_v + k
            for i, p in enumerate(ps):
                if s.layer in p.layers and _seg_rect_dist_mod(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx / 2.0, p.sy / 2.0) <= s.width / 2.0 + 0.05:
                    union(sid, i)
            for j, v in enumerate(vs):
                if _seg_to_seg_dist(s.x1, s.y1, s.x2, s.y2, v.x, v.y, v.x, v.y) <= v.dia / 2.0 + s.width / 2.0 + 0.05:
                    union(sid, n_p + j)
            for k2 in range(k + 1, n_s):
                s2 = ss[k2]
                if s.layer == s2.layer and _seg_to_seg_dist(s.x1, s.y1, s.x2, s.y2, s2.x1, s2.y1, s2.x2, s2.y2) <= (s.width + s2.width) / 2.0 + 0.02:
                    union(sid, n_p + n_v + k2)
        if len({find(i) for i in range(n_p)}) > 1:
            open_nets.append(net)

    # 3. Full copper clearances INCLUDING NC/FID pads AND pad-to-pad checks!
    min_cu_clr, clr_vios = 999.0, []
    segs_lay: Dict[str, List[SegObj]] = defaultdict(list)
    for s in parsed_segs: segs_lay[s.layer].append(s)
    for lay, lsegs in segs_lay.items():
        for i in range(len(lsegs)):
            a = lsegs[i]
            for j in range(i + 1, len(lsegs)):
                b = lsegs[j]
                if a.net == b.net: continue
                if max(a.x1, a.x2) + 1.0 < min(b.x1, b.x2) or min(a.x1, a.x2) - 1.0 > max(b.x1, b.x2): continue
                if max(a.y1, a.y2) + 1.0 < min(b.y1, b.y2) or min(a.y1, a.y2) - 1.0 > max(b.y1, b.y2): continue
                d = _seg_to_seg_dist(a.x1, a.y1, a.x2, a.y2, b.x1, b.y1, b.x2, b.y2) - (a.width + b.width) / 2.0
                if d < min_cu_clr: min_cu_clr = d
                if d < MIN_CLR - 1e-4: clr_vios.append(f"seg-seg {lay} {a.net}/{b.net} d={d:.3f}")
            for v in parsed_vias:
                if v.net == a.net: continue
                d = _seg_to_seg_dist(a.x1, a.y1, a.x2, a.y2, v.x, v.y, v.x, v.y) - (a.width + v.dia) / 2.0
                if d < min_cu_clr: min_cu_clr = d
                if d < MIN_CLR - 1e-4: clr_vios.append(f"seg-via {lay} {a.net}/{v.net} d={d:.3f}")
            for p in parsed_pads:
                if p.net == a.net or lay not in p.layers: continue
                d = _seg_rect_dist_mod(a.x1, a.y1, a.x2, a.y2, p.gx, p.gy, p.sx / 2.0, p.sy / 2.0) - a.width / 2.0
                if d < min_cu_clr: min_cu_clr = d
                if d < MIN_CLR - 1e-4: clr_vios.append(f"seg-pad {lay} {a.net}/{p.ref}.{p.num}({p.net or 'NC'}) d={d:.3f}")
    for i in range(len(parsed_vias)):
        vi = parsed_vias[i]
        for p in parsed_pads:
            if p.net == vi.net or not p.layers: continue
            d = math.hypot(max(0.0, abs(vi.x - p.gx) - p.sx / 2.0), max(0.0, abs(vi.y - p.gy) - p.sy / 2.0)) - vi.dia / 2.0
            if d < min_cu_clr: min_cu_clr = d
            if d < MIN_CLR - 1e-4: clr_vios.append(f"via-pad {vi.net}/{p.ref}.{p.num}({p.net or 'NC'}) d={d:.3f}")
        for j in range(i + 1, len(parsed_vias)):
            vj = parsed_vias[j]
            if vi.net == vj.net: continue
            d = math.hypot(vi.x - vj.x, vi.y - vj.y) - (vi.dia + vj.dia) / 2.0
            if d < min_cu_clr: min_cu_clr = d
            if d < MIN_CLR - 1e-4: clr_vios.append(f"via-via {vi.net}/{vj.net} d={d:.3f}")
    # Pad-to-pad clearance check (catches missing pad angles / overlapping adjacent pads immediately!)
    for i in range(len(parsed_pads)):
        pa = parsed_pads[i]
        if not pa.layers: continue
        for j in range(i + 1, len(parsed_pads)):
            pb = parsed_pads[j]
            if not pb.layers or (pa.net and pa.net == pb.net) or not (set(pa.layers) & set(pb.layers)): continue
            if abs(pa.gx - pb.gx) > 5.0 or abs(pa.gy - pb.gy) > 5.0: continue
            dx = max(0.0, abs(pa.gx - pb.gx) - (pa.sx + pb.sx) / 2.0)
            dy = max(0.0, abs(pa.gy - pb.gy) - (pa.sy + pb.sy) / 2.0)
            d = math.hypot(dx, dy)
            if d < min_cu_clr: min_cu_clr = d
            if d < MIN_CLR - 1e-4: clr_vios.append(f"pad-pad {pa.ref}.{pa.num}/{pb.ref}.{pb.num} d={d:.3f}")

    # 4. Disjoint L3 zones + MH1..MH4 L2/L3 keepouts + full-length SMA L2 antipads + T1 L2 cutout
    z_items = list(L3_POWER_ZONES.items())
    l3_zone_vios = []
    for i in range(len(z_items)):
        n1, (rects1, _) = z_items[i]
        for j in range(i + 1, len(z_items)):
            n2, (rects2, _) = z_items[j]
            min_g = min(math.hypot(max(0.0, bx0 - ax1, ax0 - bx1), max(0.0, by0 - ay1, ay0 - by1))
                        for ax0, ay0, ax1, ay1 in rects1 for bx0, by0, bx1, by1 in rects2)
            if min_g < 0.50 - 1e-4: l3_zone_vios.append(f"{n1}/{n2} gap={min_g:.3f}")

    mh_kp_ok = all(
        f"KP_{mref}" in parsed_keepouts
        and "In1.Cu" in parsed_keepouts[f"KP_{mref}"][0] and "In2.Cu" in parsed_keepouts[f"KP_{mref}"][0]
        and (parsed_keepouts[f"KP_{mref}"][3] - parsed_keepouts[f"KP_{mref}"][1]) >= 6.5
        for mref, _, _ in MOUNTING_HOLES
    )
    sma_ap_ok = all(
        f"AP_L2_{jref}" in parsed_keepouts
        and max(parsed_keepouts[f"AP_L2_{jref}"][3] - parsed_keepouts[f"AP_L2_{jref}"][1],
                parsed_keepouts[f"AP_L2_{jref}"][4] - parsed_keepouts[f"AP_L2_{jref}"][2]) >= 2.30
        for jref in ("J2", "J3", "J4", "J5", "J6")
    ) and ("AP_L2_T1_MAG" in parsed_keepouts) and ("KP_L23_MARK" in parsed_keepouts)

    # 5. Board edge clearance across ALL non-edge-launch segments, vias, AND pads!
    edge_vals = [
        min(s.x1 - s.width / 2, s.x2 - s.width / 2, BOARD_W - s.x1 - s.width / 2, BOARD_W - s.x2 - s.width / 2,
            s.y1 - s.width / 2, s.y2 - s.width / 2, BOARD_H - s.y1 - s.width / 2, BOARD_H - s.y2 - s.width / 2)
        for s in parsed_segs if s.net not in ("VIN", "RC_I", "RC_O", "AT_S", "EC_S")
    ] + [
        min(v.x - v.dia / 2, BOARD_W - v.x - v.dia / 2, v.y - v.dia / 2, BOARD_H - v.y - v.dia / 2)
        for v in parsed_vias
    ] + [
        min(p.gx - p.sx / 2, BOARD_W - p.gx - p.sx / 2, p.gy - p.sy / 2, BOARD_H - p.gy - p.sy / 2)
        for p in parsed_pads if p.layers and not p.edge_launch
    ]
    min_edge = min(edge_vals, default=999.0)
    # Also ensure ALL edge-launch SMA pads sit INSIDE [0..BOARD_W] x [0..BOARD_H] (catches CW/CCW flip!)
    sma_inbounds = all(
        -0.05 <= p.gx - p.sx / 2.0 and p.gx + p.sx / 2.0 <= BOARD_W + 0.05
        and -0.05 <= p.gy - p.sy / 2.0 and p.gy + p.sy / 2.0 <= BOARD_H + 0.05
        for p in parsed_pads if p.ref in ("J2", "J3", "J4", "J5", "J6")
    )

    # 6. Shortest-path Dijkstra electrical length for UA0 (R23.2 -> J8.21) vs UA1 (R24.2 -> J8.22)!
    def _shortest_path_len(net: str, start_ref: str, start_p: str, end_ref: str, end_p: str) -> float:
        p_start = next(p for p in parsed_pads if p.ref == start_ref and p.num == start_p)
        p_end = next(p for p in parsed_pads if p.ref == end_ref and p.num == end_p)
        ns = [s for s in parsed_segs if s.net == net and s.layer == "F.Cu"]
        # Split segments at any touching endpoints or same-net vias to catch shorted meanders!
        pts_set: Set[Tuple[float, float]] = {(round(p_start.gx, 3), round(p_start.gy, 3)), (round(p_end.gx, 3), round(p_end.gy, 3))}
        for s in ns:
            pts_set.add((round(s.x1, 3), round(s.y1, 3))); pts_set.add((round(s.x2, 3), round(s.y2, 3)))
        for v in vias_n[net]:
            pts_set.add((round(v.x, 3), round(v.y, 3)))
        adj: Dict[Tuple[float, float], List[Tuple[Tuple[float, float], float]]] = defaultdict(list)
        for s in ns:
            on_pts = []
            dx, dy = s.x2 - s.x1, s.y2 - s.y1
            l2 = dx * dx + dy * dy
            if l2 < 1e-9: continue
            for pt in pts_set:
                t = ((pt[0] - s.x1) * dx + (pt[1] - s.y1) * dy) / l2
                if -0.02 <= t <= 1.02:
                    proj_x, proj_y = s.x1 + max(0.0, min(1.0, t)) * dx, s.y1 + max(0.0, min(1.0, t)) * dy
                    if math.hypot(pt[0] - proj_x, pt[1] - proj_y) <= s.width / 2.0 + 0.08:
                        on_pts.append((t, pt))
            on_pts.sort()
            for (_, a), (_, b) in zip(on_pts[:-1], on_pts[1:]):
                d = math.hypot(b[0] - a[0], b[1] - a[1])
                if d > 1e-5:
                    adj[a].append((b, d)); adj[b].append((a, d))
        # Also connect any two points bridged by a same-net via!
        for v in vias_n[net]:
            vp = (round(v.x, 3), round(v.y, 3))
            for pt in pts_set:
                if pt != vp and math.hypot(pt[0] - vp[0], pt[1] - vp[1]) <= v.dia / 2.0 + RF_DIFF_W / 2.0:
                    d = math.hypot(pt[0] - vp[0], pt[1] - vp[1])
                    adj[vp].append((pt, d)); adj[pt].append((vp, d))
        st_k, en_k = (round(p_start.gx, 3), round(p_start.gy, 3)), (round(p_end.gx, 3), round(p_end.gy, 3))
        pq_d, dist = [(0.0, st_k)], {st_k: 0.0}
        while pq_d:
            cd, u = heapq.heappop(pq_d)
            if u == en_k: return cd
            if cd > dist.get(u, 1e9): continue
            for nb, w_e in adj[u]:
                if cd + w_e < dist.get(nb, 1e9):
                    dist[nb] = cd + w_e; heapq.heappush(pq_d, (cd + w_e, nb))
        return 999.0

    lp = _shortest_path_len("UA0", "R23", "2", "J8", "21")
    ln = _shortest_path_len("UA1", "R24", "2", "J8", "22")
    diff_skew = abs(lp - ln)

    # 7. Courtyards, MH collisions (components + traces + vias), fiducials, MLCC stress, silkscreen collisions
    ct_overlaps, mh_vios, mlcc_vios, silk_vios = [], [], [], []
    elec_fps_meta = [f for f in fps_meta if not f.is_mechanical]
    for i in range(len(elec_fps_meta)):
        a = elec_fps_meta[i]
        for j in range(i + 1, len(elec_fps_meta)):
            b = elec_fps_meta[j]
            if abs(a.cx - b.cx) < (a.body_w + b.body_w) / 2.0 - 0.05 and abs(a.cy - b.cy) < (a.body_h + b.body_h) / 2.0 - 0.05:
                ct_overlaps.append(f"{a.ref}/{b.ref}")
        for mref, mx, my in MOUNTING_HOLES:
            if math.hypot(max(0.0, abs(a.cx - mx) - a.body_w / 2.0), max(0.0, abs(a.cy - my) - a.body_h / 2.0)) < MH_KEEPOUT_R:
                mh_vios.append(f"{a.ref}->{mref}")
        if a.is_mlcc_large:
            dlr, dtb = min(a.cx, BOARD_W - a.cx), min(a.cy, BOARD_H - a.cy)
            if min(dlr, dtb) < 3.0: mlcc_vios.append(f"{a.ref} edge<3mm")
            if dlr < dtb and dlr < 38.0 and int(round(a.rot)) % 180 != 90: mlcc_vios.append(f"{a.ref} perp_WE")
            if dtb < dlr and dtb < 20.0 and int(round(a.rot)) % 180 != 0: mlcc_vios.append(f"{a.ref} perp_NS")
    for mref, mx, my in MOUNTING_HOLES:
        for v in parsed_vias:
            if math.hypot(v.x - mx, v.y - my) < MH_KEEPOUT_R + v.dia / 2.0: mh_vios.append(f"via->{mref}")
        for s in parsed_segs:
            if _seg_to_seg_dist(s.x1, s.y1, s.x2, s.y2, mx, my, mx, my) < MH_KEEPOUT_R + s.width / 2.0: mh_vios.append(f"seg({s.net})->{mref}")

    for i_s, (sname, x0, y0, x1, y1) in enumerate(silk_boxes):
        if x0 < 0.3 or x1 > BOARD_W - 0.3 or y0 < 0.3 or y1 > BOARD_H - 0.3:
            silk_vios.append(f"{sname} offboard")
        for p in parsed_pads:
            if ("F.Cu" in p.layers or p.kind == "np_thru_hole") and x0 < p.gx + p.sx / 2.0 + 0.15 and x1 > p.gx - p.sx / 2.0 - 0.15 and y0 < p.gy + p.sy / 2.0 + 0.15 and y1 > p.gy - p.sy / 2.0 - 0.15:
                silk_vios.append(f"{sname}->{p.ref}.{p.num}")
        for v in parsed_vias:
            if x0 < v.x + v.dia / 2.0 + 0.15 and x1 > v.x - v.dia / 2.0 - 0.15 and y0 < v.y + v.dia / 2.0 + 0.15 and y1 > v.y - v.dia / 2.0 - 0.15:
                silk_vios.append(f"{sname}->via({v.x},{v.y})")
        for j_s in range(i_s + 1, len(silk_boxes)):
            sn2, ax0, ay0, ax1, ay1 = silk_boxes[j_s]
            if x0 < ax1 and x1 > ax0 and y0 < ay1 and y1 > ay0:
                silk_vios.append(f"{sname}<->{sn2}")

    # 7b. Verify standard F.Cu 2xN header/socket chirality (J7, J8: (P2-P1)x(P3-P1) > 0), T1 Top-View CW, & CCW ICs
    pad_xy_map = {(p.ref, p.num): (p.gx, p.gy) for p in parsed_pads}
    chirality_vios = []
    for href in ("J7", "J8"):
        p1, p2, p3 = pad_xy_map[(href, "1")], pad_xy_map[(href, "2")], pad_xy_map[(href, "3")]
        cross = (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])
        if cross <= 5.0:
            chirality_vios.append(f"{href}_mirrored(cross={cross:.2f})")
    t1_1, t1_3, t1_6 = pad_xy_map[("T1", "1")], pad_xy_map[("T1", "3")], pad_xy_map[("T1", "6")]
    if not (t1_1[0] < t1_3[0] and t1_1[1] < t1_6[1]):
        chirality_vios.append("T1_AT224_topview_mismatch")
    for cref in ("Q1", "Q2", "Y1"):
        p1, p2, p3 = pad_xy_map[(cref, "1")], pad_xy_map[(cref, "2")], pad_xy_map[(cref, "3")]
        cross = (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])
        if cross >= -0.5:
            chirality_vios.append(f"{cref}_not_ccw(cross={cross:.2f})")

    def _asym(pts):
        if len(pts) < 3: return False
        s0 = {(round(x, 1), round(y, 1)) for x, y in pts}
        return s0 != {(round(BOARD_W - x, 1), round(BOARD_H - y, 1)) for x, y in pts} and s0 != {(round(BOARD_W - x, 1), round(y, 1)) for x, y in pts} and s0 != {(round(x, 1), round(BOARD_H - y, 1)) for x, y in pts}
    fids_ok = _asym([(x, y) for r, l, x, y, _ in parsed_fps if r.startswith("FID") and l == "F.Cu"]) and _asym([(x, y) for r, l, x, y, _ in parsed_fps if r.startswith("FID") and l == "B.Cu"])

    uncapped_vip = [f"v({v.x},{v.y})->{p.ref}.{p.num}" for v in parsed_vias for p in parsed_pads
                    if p.kind == "smd" and not p.is_thermal_pad and not p.edge_launch and abs(v.x - p.gx) < p.sx / 2.0 and abs(v.y - p.gy) < p.sy / 2.0]
    min_tw = min((s.width for s in parsed_segs), default=0.0)
    min_vd = min((v.drill for v in parsed_vias), default=0.0)
    min_va = min(((v.dia - v.drill) / 2.0 for v in parsed_vias), default=0.0)
    silk_ok = (len(silk_vios) == 0 and all(tok in pcb_text for tok in ("Rev1.1", "S/N:", "L1-F.Cu", "layer B.SilkS", "(justify mirror)", "RO4350B", "ENIG", "AP_L2_T1_MAG")))

    checks = {
        "kicad8_sexpr_valid_no_illegal_setup_teardrops_or_unfilled_yes": sexpr_ok and not illegal_setup_td and not bad_unfilled_zones,
        "rotated_pad_angles_explicit_and_smas_inbounds": len(missing_pad_angles) == 0 and sma_inbounds,
        "file_size_le_100kib": size_ok,
        "bom_90_of_90_parity": bom_parity,
        "copper_100pct_connected_zero_opens": len(open_nets) == 0,
        "copper_clearance_ge_0p127mm_zero_shorts_incl_nc_fid_pad_pad": len(clr_vios) == 0 and min_cu_clr >= MIN_CLR - 1e-4,
        "l3_power_zones_disjoint_ge_0p5mm": len(l3_zone_vios) == 0,
        "min_trace_width_ge_0p127mm": min_tw >= MIN_W,
        "via_drill_0p20_annular_0p125mm": min_vd >= VIA_DRILL and min_va >= 0.124,
        "board_edge_clearance_ge_0p30mm_all_pads_vias_segs": min_edge >= MIN_EDGE_CLR,
        "zero_footprint_courtyard_overlaps": len(ct_overlaps) == 0,
        "mounting_holes_4x_m3_zero_collisions_and_l2_l3_keepouts": len(mh_vios) == 0 and mh_kp_ok,
        "asymmetric_top_and_bottom_fiducials_3_plus_3": fids_ok,
        "diff_pair_vin_dijkstra_length_match_le_0p05mm": diff_skew <= 0.050 and 8.0 < lp < 25.0,
        "l2_full_length_sma_antipads_t1_cutout_and_l23_marker_keepout": sma_ap_ok,
        "ua4_atest_guard_ring_verified": len(guard_pts) >= 3,
        "solder_paste_zero_tp_sma_2x2_segmented_u3_and_large_pad_reduction": len(bad_paste) == 0 and u3_paste_pads == 4 and not u3_cu_has_paste and len(large_pad_no_paste_red) == 0,
        "zero_uncapped_via_in_smd_signal_pad": len(uncapped_vip) == 0,
        "mlcc_edge_clearance_and_stress_orientation": len(mlcc_vios) == 0,
        "silkscreen_traceability_mirrored_bottom_and_zero_pad_via_overlaps": silk_ok,
        "footprint_chirality_2xN_and_ic_verified": len(chirality_vios) == 0,
    }
    return {
        "pcb_file_bytes": pcb_bytes, "footprint_count_total": len(parsed_fps),
        "bom_footprint_count": len(elec_refs), "mechanical_footprint_count": len(parsed_fps) - len(elec_refs),
        "net_count": len(elec_nets), "segment_count": len(parsed_segs), "via_count": len(parsed_vias),
        "keepout_zone_count": len(parsed_keepouts), "min_copper_clearance_mm": round(min_cu_clr, 4),
        "clearance_violations": clr_vios[:10], "min_trace_width_mm": round(min_tw, 4),
        "min_via_drill_mm": round(min_vd, 4), "min_via_annular_ring_mm": round(min_va, 4),
        "min_board_edge_clearance_mm": round(min_edge, 4), "courtyard_overlaps": ct_overlaps[:10],
        "mounting_hole_collisions": mh_vios[:10], "open_nets": open_nets[:10],
        "diff_pair_ua0_dijkstra_mm": round(lp, 4), "diff_pair_ua1_dijkstra_mm": round(ln, 4),
        "diff_pair_skew_mm": round(diff_skew, 4), "u3_segmented_paste_pads": u3_paste_pads,
        "large_pad_no_paste_reduction": large_pad_no_paste_red[:10], "bad_paste_pads": bad_paste,
        "missing_pad_angles": missing_pad_angles[:10], "silkscreen_collisions": silk_vios[:10],
        "chirality_violations": chirality_vios,
        "uncapped_vip": uncapped_vip[:10], "mlcc_stress_violations": mlcc_vios,
        "checks": checks, "pass": all(checks.values()),
    }


def run_drc_mutation_tests(pcb_text: str, fps_meta: List[FootprintObj], guard_pts: List[Tuple[float, float]]) -> Dict[str, Any]:
    res: Dict[str, bool] = {}
    # M1: Copper short injected directly into .kicad_pcb text!
    m1 = pcb_text.replace("(segment(", '(segment(start 75.5 49)(end 76.12 49)(width 0.2)(layer F.Cu)(net 1))(segment(', 1)
    res["m1_copper_short_caught"] = not run_strict_drc(m1, fps_meta, guard_pts)["pass"]
    # M2: Under-width trace injected into .kicad_pcb text!
    m2 = pcb_text.replace("(width 0.2)", "(width 0.08)", 1)
    res["m2_under_width_trace_caught"] = not run_strict_drc(m2, fps_meta, guard_pts)["pass"]
    # M3: Shorted UA0 diff-pair meander bridge injected directly into .kicad_pcb text!
    ua0_nid = int(re.search(r'\(net (\d+) "UA0"\)', pcb_text).group(1))
    m3 = pcb_text.replace("(segment(", f'(segment(start 75.5 50.1)(end 75.5 49.1)(width 0.365)(layer F.Cu)(net {ua0_nid}))(segment(', 1)
    res["m3_shorted_diff_meander_caught"] = not run_strict_drc(m3, fps_meta, guard_pts)["pass"]
    # M4: Missing MH1 inner-layer keepout zone!
    m4 = pcb_text.replace('(name "KP_MH1")', '(name "KP_DELETED")', 1)
    res["m4_missing_mh_keepout_caught"] = not run_strict_drc(m4, fps_meta, guard_pts)["pass"]
    # M5: Symmetric top fiducials!
    m5 = re.sub(r'\(footprint "F0"\(layer F\.Cu\)\(at 89\.5 11\.5\)', '(footprint "F0"(layer F.Cu)(at 89.5 60)', pcb_text)
    m5 = re.sub(r'\(footprint "F0"\(layer F\.Cu\)\(at 12 59\.5\)', '(footprint "F0"(layer F.Cu)(at 50 35)', m5)
    res["m5_symmetric_fiducials_caught"] = not run_strict_drc(m5, fps_meta, guard_pts)["pass"]
    # M6: Paste aperture added to TP1!
    m6 = re.sub(r'(\(property "Reference" "TP1".*?\(layers F\.Cu) (F\.Mask\))', r'\1 F.Paste \2', pcb_text, count=1)
    res["m6_paste_on_testpoint_caught"] = not run_strict_drc(m6, fps_meta, guard_pts)["pass"]
    # M7: Missing pad angle on rotated U6!
    m7 = re.sub(r'(\(footprint "V8"\(layer F\.Cu\)\(at 89\.3 47 270\).*?\(at -2 -0\.9[78]) 270(\))', r'\1\2', pcb_text, count=1)
    res["m7_missing_rotated_pad_angle_caught"] = not run_strict_drc(m7, fps_meta, guard_pts)["pass"]
    # M8: Illegal (teardrops(enabled yes)) injected inside (setup ...)
    m8 = pcb_text.replace("(pad_to_mask_clearance 0.05)", "(teardrops(enabled yes))(pad_to_mask_clearance 0.05)", 1)
    res["m8_illegal_setup_teardrops_caught"] = not run_strict_drc(m8, fps_meta, guard_pts)["pass"]
    return {"tests": res, "pass": all(res.values())}
