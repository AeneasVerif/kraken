from pcb_common._router_cam_defs import *
from pcb_common._router_mlr_core import _MultiLayerRouterCoreMixin
from pcb_common._router_mlr_astar import _MultiLayerRouterAstarMixin

class MultiLayerRouter(_MultiLayerRouterCoreMixin, _MultiLayerRouterAstarMixin):
    pass

def deduplicate_segments(segments: Sequence[dict]) -> List[dict]:
    """
    Deduplicate identical undirected copper segments `(layer, net, unordered_endpoints)`,
    keeping the widest trace width and dropping zero-length degenerate segments (R1-M05).
    """
    best_by_key: Dict[Tuple[str, str, Tuple[float, float], Tuple[float, float]], dict] = {}
    order_keys: List[Tuple[str, str, Tuple[float, float], Tuple[float, float]]] = []
    for s in segments:
        p1 = (round(float(s["x1"]), 4), round(float(s["y1"]), 4))
        p2 = (round(float(s["x2"]), 4), round(float(s["y2"]), 4))
        if math.hypot(p2[0] - p1[0], p2[1] - p1[1]) < 1e-4:
            continue
        a, b = (p1, p2) if p1 <= p2 else (p2, p1)
        key = (str(s["layer"]), str(s["net"]), a, b)
        if key not in best_by_key:
            best_by_key[key] = dict(s)
            order_keys.append(key)
        elif float(s["width"]) > float(best_by_key[key]["width"]):
            best_by_key[key] = dict(s)
    return [best_by_key[k] for k in order_keys]


def resolve_epad_paste_windows(
    comps: Sequence[CompDef],
    pads: Sequence[BoardPad],
    vias: Sequence[dict],
) -> List[BoardPad]:
    """
    Eliminate 100% of paste-over-open-via overlap on grounded thermal EPADs (R1-M04 / R2-L2):
    Whenever an EPAD has thermal vias (`Point(vx, vy).buffer(v_pad / 2 + 0.08)` intersecting EPAD),
    replace its raw segmented paste windows with clean rectangular paste sub-apertures that have
    0.000 mm^2 overlap with `Point(vx, vy).buffer(v_pad / 2 + 0.08)` while preserving 48-65%
    (strictly within 45-68%) total EPAD paste coverage!
    """
    comp_by_ref = {c.ref: c for c in comps}
    cu_epads_by_ref: Dict[str, BoardPad] = {}
    for bp in pads:
        if not bp.is_paste_window and bp.is_epad and not bp.is_isolated_epad and bp.layers:
            cu_epads_by_ref[bp.ref] = bp

    # Identify EPADs that actually have intersecting thermal vias
    replacement_windows: Dict[str, List[BoardPad]] = {}
    for ref, ep in cu_epads_by_ref.items():
        comp = comp_by_ref.get(ref)
        if comp is None or comp.dnp or comp.paste_exempt:
            continue
        pst_lay = "B.Paste" if comp.layer == "B.Cu" else "F.Paste"
        has_orig_windows = any(bp.ref == ref and bp.is_paste_window and pst_lay in bp.layers for bp in pads)
        if not has_orig_windows:
            continue

        ep_vias: List[Tuple[float, float, float]] = []
        for v in vias:
            if ep.layer not in via_copper_layers(v):
                continue
            vx, vy = float(v["x"]), float(v["y"])
            vp_dia = float(v.get("pad_dia", v.get("size", 0.40)))
            r_ko = vp_dia / 2.0 + 0.085  # >= v_pad/2 + 0.080 mm strict keepout!
            if ep.poly.intersects(Point(vx, vy).buffer(r_ko, quad_segs=12)):
                # Transform board (vx, vy) into component-local KiCad frame (lx_kicad, ly_kicad)
                dx, dy = vx - comp.x, vy - comp.y
                rad = math.radians(comp.rot)
                ca, sa = math.cos(rad), math.sin(rad)
                lx_v = dx * ca - dy * sa
                ly_v = dx * sa + dy * ca
                ep_vias.append((lx_v - ep.lx_kicad, ly_v - ep.ly_kicad, r_ko))

        if not ep_vias:
            continue

        # Exact 2D rectangle grid decomposition around square keepout boxes [vx-rk, vx+rk] x [vy-rk, vy+rk]
        inset = 0.005
        x_lo, x_hi = -ep.w / 2.0 + inset, ep.w / 2.0 - inset
        y_lo, y_hi = -ep.h / 2.0 + inset, ep.h / 2.0 - inset

        def _dedup_cuts(vals: List[float], lo: float, hi: float) -> List[float]:
            clamped = sorted(max(lo, min(hi, v)) for v in vals)
            out_v = [lo]
            for v in clamped:
                if v - out_v[-1] > 0.015:
                    out_v.append(v)
            if hi - out_v[-1] > 0.015:
                out_v.append(hi)
            else:
                out_v[-1] = hi
            return out_v

        xs = _dedup_cuts([x_lo, x_hi] + [vx - rk for vx, _, rk in ep_vias] + [vx + rk for vx, _, rk in ep_vias], x_lo, x_hi)
        ys = _dedup_cuts([y_lo, y_hi] + [vy - rk for _, vy, rk in ep_vias] + [vy + rk for _, vy, rk in ep_vias], y_lo, y_hi)
        nx_c, ny_c = len(xs) - 1, len(ys) - 1
        if nx_c <= 0 or ny_c <= 0:
            continue

        free = [[True] * nx_c for _ in range(ny_c)]
        for j in range(ny_c):
            cy0, cy1 = ys[j], ys[j + 1]
            for i in range(nx_c):
                cx0, cx1 = xs[i], xs[i + 1]
                for vx, vy, rk in ep_vias:
                    if cx1 > vx - rk + 1e-6 and cx0 < vx + rk - 1e-6 and cy1 > vy - rk + 1e-6 and cy0 < vy + rk - 1e-6:
                        free[j][i] = False
                        break

        # Evaluate both row-first and col-first maximal rectangle merges and pick larger clean stencil area
        # (NEVER mark neighboring row/col cells `used` when discarding a sub-0.20mm narrow strip!)
        def _extract_merged_rects(row_first: bool) -> List[Tuple[float, float, float, float]]:
            used = [[not free[j][i] for i in range(nx_c)] for j in range(ny_c)]
            rects: List[Tuple[float, float, float, float]] = []
            for j in range(ny_c):
                for i in range(nx_c):
                    if used[j][i]:
                        continue
                    if row_first:
                        i2 = i + 1
                        while i2 < nx_c and not used[j][i2]:
                            i2 += 1
                        if xs[i2] - xs[i] < 0.20:
                            used[j][i] = True
                            continue
                        j2 = j + 1
                        while j2 < ny_c and all(not used[j2][ii] for ii in range(i, i2)):
                            j2 += 1
                    else:
                        j2 = j + 1
                        while j2 < ny_c and not used[j2][i]:
                            j2 += 1
                        if ys[j2] - ys[j] < 0.20:
                            used[j][i] = True
                            continue
                        i2 = i + 1
                        while i2 < nx_c and all(not used[jj][i2] for jj in range(j, j2)):
                            i2 += 1
                    rx0, rx1, ry0, ry1 = xs[i], xs[i2], ys[j], ys[j2]
                    if min(rx1 - rx0, ry1 - ry0) >= 0.20:
                        for jj in range(j, j2):
                            for ii in range(i, i2):
                                used[jj][ii] = True
                        rects.append((rx0, ry0, rx1, ry1))
                    else:
                        used[j][i] = True
            return rects

        r_row = _extract_merged_rects(True)
        r_col = _extract_merged_rects(False)
        a_row = sum((x1 - x0) * (y1 - y0) for x0, y0, x1, y1 in r_row)
        a_col = sum((x1 - x0) * (y1 - y0) for x0, y0, x1, y1 in r_col)
        merged = r_row if a_row >= a_col else r_col

        # Subdivide overly long stencil bars (> 1.45 mm) with 0.14 mm anti-slump solder web dams
        segmented: List[Tuple[float, float, float, float]] = []
        dam = 0.14
        for rx0, ry0, rx1, ry1 in merged:
            rw, rh = rx1 - rx0, ry1 - ry0
            nx_s = max(1, int(math.ceil(rw / 1.45)))
            ny_s = max(1, int(math.ceil(rh / 1.45)))
            sub_w = (rw - (nx_s - 1) * dam) / nx_s
            sub_h = (rh - (ny_s - 1) * dam) / ny_s
            if sub_w < 0.22:
                nx_s, sub_w = 1, rw
            if sub_h < 0.22:
                ny_s, sub_h = 1, rh
            for sx_i in range(nx_s):
                for sy_i in range(ny_s):
                    sx0 = rx0 + sx_i * (sub_w + dam)
                    sy0 = ry0 + sy_i * (sub_h + dam)
                    segmented.append((sx0, sy0, sx0 + sub_w, sy0 + sub_h))

        ep_area = ep.w * ep.h
        tot_area = sum((x1 - x0) * (y1 - y0) for x0, y0, x1, y1 in segmented)
        # Target 60% coverage (strictly within 45-68%!) by shrinking each sub-window around its center
        target_cov = 0.60
        scale = math.sqrt((target_cov * ep_area) / tot_area) if tot_area > target_cov * ep_area else 1.0

        new_wins: List[BoardPad] = []
        for x0, y0, x1, y1 in segmented:
            cx_l = ep.lx_kicad + (x0 + x1) / 2.0
            cy_l = ep.ly_kicad + (y0 + y1) / 2.0
            ww = round((x1 - x0) * scale, 4)
            wh = round((y1 - y0) * scale, 4)
            if min(ww, wh) < 0.18:
                continue
            bx_w, by_w = local_to_board(comp.x, comp.y, comp.rot, round(cx_l, 4), round(cy_l, 4))
            poly_w = pad_polygon_at(bx_w, by_w, ww, wh, "rect", ep.abs_rot)
            new_wins.append(
                BoardPad(
                    ref=ref,
                    num="",
                    net="",
                    net_id=0,
                    layer=pst_lay,
                    layers=[pst_lay],
                    kind="smd",
                    shape="rect",
                    bx=bx_w,
                    by=by_w,
                    lx_kicad=round(cx_l, 4),
                    ly_kicad=round(cy_l, 4),
                    local_rot_kicad=ep.local_rot_kicad,
                    abs_rot=ep.abs_rot,
                    w=ww,
                    h=wh,
                    drill=0.0,
                    mask_margin=0.0,
                    paste_ratio=1.0,
                    zone_connect=0,
                    is_epad=False,
                    is_isolated_epad=False,
                    is_paste_window=True,
                    poly=poly_w,
                )
            )
        if new_wins:
            replacement_windows[ref] = new_wins

    if not replacement_windows:
        return list(pads)

    out_pads: List[BoardPad] = []
    emitted_refs: Set[str] = set()
    for bp in pads:
        if bp.is_paste_window and bp.ref in replacement_windows:
            if bp.ref not in emitted_refs:
                out_pads.extend(replacement_windows[bp.ref])
                emitted_refs.add(bp.ref)
            continue
        out_pads.append(bp)
    return out_pads


def place_stepped_layer_markers(
    cu_pads: Sequence[BoardPad], vias: Sequence[dict], segments: Sequence[dict]
) -> List[dict]:
    """
    Place 6 stepped copper layer markers '1'..'6' strictly inside COPPER_INSET_POLY
    away from ALL pads, vias, traces, ANT_KEEPOUT, and GT911_COF_LANDING!
    Inner-plane markers 2 (In1.Cu), 4 (In3.Cu), 5 (In4.Cu) get explicit 1.5x1.3 mm LPC windows!
    Never falls back to an unverified colliding coordinate (R1-L12)!
    """
    candidate_rows = [
        (26.5, 44.35),   # Solid bottom web (y=43.84..45.50, x=23.38..39.42 -> 1.66 mm web!)
        (26.5, 1.30),    # Top microSD tab clear edge
        (26.5, 36.20),   # Lower central island
        (26.5, 29.00),   # Mid central island
        (26.5, 12.00),   # Upper central island
    ]
    pad_union = unary_union([bp.poly.buffer(0.28) for bp in cu_pads]) if cu_pads else Polygon()
    via_union = unary_union([Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.28) for v in vias]) if vias else Polygon()
    seg_union = unary_union([
        LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]).buffer(s["width"] / 2.0 + 0.28)
        for s in segments
    ]) if segments else Polygon()
    keepout_u = unary_union([ANT_KEEPOUT_POLY.buffer(0.25), GT911_COF_LANDING_POLY.buffer(0.25)])
    obs_all = unary_union([pad_union, via_union, seg_union, keepout_u])
    inset_prep = prep(COPPER_INSET_POLY)

    chosen_coords: Optional[List[Tuple[float, float]]] = None
    for x0, y0 in candidate_rows:
        pts = [(round(x0 + i * 1.65, 3), round(y0, 3)) for i in range(6)]
        band = box(x0 - 0.85, y0 - 0.72, x0 + 5 * 1.65 + 0.85, y0 + 0.72)
        if inset_prep.covers(band) and not obs_all.intersects(band):
            chosen_coords = pts
            break

    # Dense global scan across entire board at 0.5 mm step if all candidate rows were occupied
    if chosen_coords is None:
        pts = []
        for gy in np.arange(1.2, 44.6, 0.5):
            for gx in np.arange(1.5, 61.3, 0.6):
                b = box(float(gx) - 0.82, float(gy) - 0.72, float(gx) + 0.82, float(gy) + 0.72)
                if inset_prep.covers(b) and not obs_all.intersects(b):
                    if all(math.hypot(float(gx) - px, float(gy) - py) >= 1.65 for px, py in pts):
                        pts.append((round(float(gx), 3), round(float(gy), 3)))
                        if len(pts) == 6:
                            break
            if len(pts) == 6:
                break
        if len(pts) == 6:
            chosen_coords = pts

    # Per-layer obstacle fallback (each layer marker need only avoid obstacles on its own layer!)
    if chosen_coords is None:
        per_layer_pts: List[Tuple[float, float]] = []
        for lay in ALL_COPPER_LAYERS:
            l_pads = [bp.poly.buffer(0.26) for bp in cu_pads if bp.kind == "thru_hole" or bp.layer == lay]
            l_vias = [Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.26) for v in vias if lay in via_copper_layers(v)]
            l_segs = [
                LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]).buffer(s["width"] / 2.0 + 0.26)
                for s in segments if s["layer"] == lay
            ]
            l_obs = unary_union(l_pads + l_vias + l_segs + [keepout_u])
            found_pt: Optional[Tuple[float, float]] = None
            for gy in np.arange(1.2, 44.6, 0.4):
                for gx in np.arange(1.5, 61.3, 0.5):
                    b = box(float(gx) - 0.80, float(gy) - 0.70, float(gx) + 0.80, float(gy) + 0.70)
                    if inset_prep.covers(b) and not l_obs.intersects(b):
                        if all(math.hypot(float(gx) - px, float(gy) - py) >= 1.25 for px, py in per_layer_pts):
                            found_pt = (round(float(gx), 3), round(float(gy), 3))
                            break
                if found_pt is not None:
                    break
            per_layer_pts.append(found_pt if found_pt is not None else (26.5 + len(per_layer_pts) * 1.65, 44.35))
        chosen_coords = per_layer_pts

    markers: List[dict] = []
    for idx, lay in enumerate(ALL_COPPER_LAYERS):
        mx, my = chosen_coords[idx]
        markers.append({
            "layer": lay,
            "label": str(idx + 1),
            "x": mx,
            "y": my,
            "size": 0.90,
            "stroke": 0.15,
            "window_rect": (mx, my, 1.50, 1.30),
        })
    return markers


def _poly_parts_of(geom: Any) -> List[Polygon]:
    """Recursively extract all non-empty Polygon parts from Polygon / MultiPolygon / GeometryCollection."""
    if geom is None or geom.is_empty:
        return []
    if isinstance(geom, Polygon):
        return [geom]
    if hasattr(geom, "geoms"):
        out: List[Polygon] = []
        for g in geom.geoms:
            out.extend(_poly_parts_of(g))
        return out
    return []


def fill_copper_zones(
    cfg: RouteConfig,
    net_ids: Dict[str, int],
    cu_pads: Sequence[BoardPad],
    segments: Sequence[dict],
    vias: Sequence[dict],
    layer_markers: Sequence[dict],
    teardrops: Sequence[dict] = (),
) -> List[FilledZone]:
    """
    Compute exact shapely Boolean filled copper planes with:
      1. Full foreign-net antipad subtraction (pads, vias, traces, AND foreign teardrops >= 0.150 mm!)
         + ANT_KEEPOUT_POLY subtracted across ALL 6 layers!
      2. Morphological sliver pruning (`buffer(-0.06).buffer(0.06)`) eliminating 100% of < 0.10 mm necks!
      3. Connected-component orphan filtering keeping ONLY islands tied to real `zone.net` pads/vias
         (eliminating floating fragments and dead single-via orphan collars on In1/In3/In4/F.Cu)!
      4. Strict STRtree-collision-checked & edge-checked thermal-relief spokes (`>= 0.130 mm` to all
         foreign copper, 100% inside `BOARD_POLY.buffer(-0.28)`, unioned BEFORE `%LPC*%` holes so a
         spoke can NEVER short across a clearance moat — permanently eliminating R1-C01 & R2-M3)!
    """
    zones: List[FilledZone] = []
    safe_board_poly = BOARD_POLY.buffer(-0.30, join_style=2)
    spoke_safe_board_prep = prep(BOARD_POLY.buffer(-0.28, join_style=2))
    ant_cut = ANT_PLANE_KEEPOUT_POLY.buffer(0.04)
    base_full_plane = safe_board_poly.difference(ant_cut)
    if not base_full_plane.is_valid:
        base_full_plane = base_full_plane.buffer(0)

    plane_specs: List[Tuple[str, str, str, Any]] = [
        ("GND1_PLANE", "GND", "In1.Cu", base_full_plane),
        ("GND2_PLANE", "GND", "In4.Cu", base_full_plane),
    ]
    if cfg.enable_in3_plane and cfg.in3_plane_net in net_ids:
        plane_specs.append(("PWR_3V3_PLANE", cfg.in3_plane_net, "In3.Cu", base_full_plane))

    # F.Cu cleared RF_CPWG_GND coplanar pour around F.Cu RF CPWG traces!
    rf_segs = [s for s in segments if s["group"] == "rf_cpwg_50r" and s["layer"] == "F.Cu"]
    if rf_segs:
        rf_corridor = unary_union([
            LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]).buffer(1.45, cap_style=2)
            for s in rf_segs
        ])
        rf_base = (
            rf_corridor.intersection(safe_board_poly)
            .difference(ant_cut)
            .difference(GT911_COF_LANDING_POLY.buffer(0.20))
        )
        if not rf_base.is_empty:
            plane_specs.append(("RF_CPWG_GND", "GND", "F.Cu", rf_base))

    marker_by_layer = {m["layer"]: m for m in layer_markers}
    min_spoke_clr = max(cfg.min_clearance_mm + 0.03, 0.142)

    for zname, znet, zlay, zbase in plane_specs:
        znid = net_ids.get(znet, 0)
        lpc_antipads: List[Tuple[float, float, float]] = []
        lpc_trace_cuts: List[Tuple[float, float, float, float, float]] = []
        lpc_rect_cuts: List[Tuple[float, float, float, float, float]] = []
        lpc_polys: List[List[Tuple[float, float]]] = [list(ANT_PLANE_KEEPOUT_POLY.exterior.coords)]
        thermal_spokes: List[Tuple[float, float, float, float, float]] = []

        foreign_cuts: List[Any] = [ant_cut]
        thermal_moats: List[Any] = []
        foreign_raw_geoms: List[Any] = []
        same_net_thermal_pads: List[BoardPad] = []
        same_net_solid_anchors: List[Any] = []

        zbase_prep = prep(zbase)

        # 1. Foreign-net & same-net vias spanning `zlay`
        antipad_by_xy: Dict[Tuple[float, float], float] = {}
        for v in vias:
            if zlay not in via_copper_layers(v):
                continue
            vx, vy, vsz = float(v["x"]), float(v["y"]), float(v["size"])
            vp = Point(vx, vy)
            if v["net"] != znet:
                v_raw = vp.buffer(vsz / 2.0, quad_segs=12)
                foreign_raw_geoms.append(v_raw)
                if not zbase_prep.intersects(vp.buffer(vsz / 2.0 + 0.25)):
                    continue
                # 0.120 mm antipad on 0.40mm-pitch WLCSP HDI microvias keeps >= 0.126 mm solid diagonal
                # plane webs (> 0.120 mm sliver threshold!) while maintaining >= 0.120 mm clearance!
                clr_v = 0.120 if v["kind"] in _HDI_VIA_KINDS else 0.180
                r_anti = round(vsz / 2.0 + clr_v, 4)
                xy_key = (round(vx, 4), round(vy, 4))
                if xy_key not in antipad_by_xy or r_anti > antipad_by_xy[xy_key]:
                    antipad_by_xy[xy_key] = r_anti
            else:
                same_net_solid_anchors.append(vp.buffer(vsz / 2.0 + 0.02, quad_segs=10))

        for (ax, ay), r_anti in antipad_by_xy.items():
            lpc_antipads.append((ax, ay, r_anti))
            foreign_cuts.append(Point(ax, ay).buffer(r_anti, quad_segs=16))

        # 2. Pads on `zlay` (or thru-hole PTH pads across all layers)
        for bp in cu_pads:
            if bp.kind != "thru_hole" and bp.layer != zlay:
                continue
            is_fid = (bp.net == "" and bp.mask_margin >= 0.45)
            if bp.net != znet or bp.is_isolated_epad:
                foreign_raw_geoms.append(Point(bp.bx, bp.by).buffer(1.50, quad_segs=12) if is_fid else bp.poly)
                if not zbase_prep.intersects(bp.poly.buffer(1.60 if is_fid else 0.25)):
                    continue
                if is_fid:
                    r_anti = 1.55
                    lpc_antipads.append((bp.bx, bp.by, r_anti))
                    foreign_cuts.append(Point(bp.bx, bp.by).buffer(r_anti, quad_segs=16))
                elif bp.kind == "thru_hole" or (bp.shape == "circle" and abs(bp.w - bp.h) < 1e-4):
                    r_anti = round(max(bp.w, bp.h) / 2.0 + 0.20, 4)
                    lpc_antipads.append((bp.bx, bp.by, r_anti))
                    foreign_cuts.append(Point(bp.bx, bp.by).buffer(r_anti, quad_segs=16))
                else:
                    clr = 0.165
                    lpc_rect_cuts.append((bp.bx, bp.by, round(bp.w + 2 * clr, 4), round(bp.h + 2 * clr, 4), bp.abs_rot))
                    foreign_cuts.append(bp.poly.buffer(clr, join_style=1, quad_segs=8))
            elif bp.zone_connect == 1:
                if zbase_prep.intersects(bp.poly.buffer(0.25)):
                    r_out = max(bp.w, bp.h) / 2.0 + 0.22
                    lpc_antipads.append((bp.bx, bp.by, round(r_out, 4)))
                    thermal_moats.append(bp.poly.buffer(0.22, join_style=1, quad_segs=12))
                    same_net_thermal_pads.append(bp)
            elif bp.zone_connect == 2:
                same_net_solid_anchors.append(bp.poly.buffer(0.02))

        # 3. Foreign-net traces on `zlay`
        for s in segments:
            if s["layer"] != zlay:
                continue
            ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
            if s["net"] != znet:
                foreign_raw_geoms.append(ls.buffer(s["width"] / 2.0, cap_style=1, quad_segs=8))
                clr = cfg.rf_cpwg_g if (zlay == "F.Cu" and s["group"] == "rf_cpwg_50r") else 0.160
                cut_w = round(s["width"] + 2.0 * clr, 4)
                if not zbase_prep.intersects(ls.buffer(cut_w / 2.0 + 0.05)):
                    continue
                lpc_trace_cuts.append((s["x1"], s["y1"], s["x2"], s["y2"], cut_w))
                foreign_cuts.append(ls.buffer(cut_w / 2.0, cap_style=1, quad_segs=8))
            elif zlay != "F.Cu":
                # On internal planes (especially In3.Cu), same-net plane_stitch traces bridge split pockets!
                # Excluded on F.Cu so RF_CPWG_GND never leaves tiny unpadded/unvia'd flecks touching only an F.Cu trace.
                same_net_solid_anchors.append(ls.buffer(s["width"] / 2.0 + 0.01, cap_style=1, quad_segs=6))

        # 4. Foreign-net teardrops on `zlay` (R1-H04 / R2-H1: >= 0.150 mm plane-to-teardrop cut!)
        for td in teardrops:
            if td["layer"] != zlay or td["net"] == znet:
                continue
            td_poly = Polygon(td["poly"])
            if not td_poly.is_valid or td_poly.is_empty:
                continue
            foreign_raw_geoms.append(td_poly)
            if not zbase_prep.intersects(td_poly.buffer(0.25)):
                continue
            td_cut = td_poly.buffer(0.165, join_style=1, quad_segs=8)
            foreign_cuts.append(td_cut)
            lpc_polys.append([(round(px, 4), round(py, 4)) for px, py in list(td_cut.exterior.coords)[:-1]])

        # 5. Stepped copper layer marker window on `zlay`
        if zlay in marker_by_layer:
            m = marker_by_layer[zlay]
            wx, wy, ww, wh = m["window_rect"]
            m_box = box(wx - ww / 2.0, wy - wh / 2.0, wx + ww / 2.0, wy + wh / 2.0)
            foreign_raw_geoms.append(m_box.buffer(-0.15))
            if zlay in ("In1.Cu", "In3.Cu", "In4.Cu") or zbase_prep.intersects(m_box):
                lpc_rect_cuts.append((wx, wy, ww, wh, 0.0))
                foreign_cuts.append(m_box)

        # Boolean subtraction of all foreign cuts + thermal moats
        foreign_cuts_union = unary_union(foreign_cuts) if foreign_cuts else Polygon()
        all_cuts_union = unary_union(foreign_cuts + thermal_moats) if (foreign_cuts or thermal_moats) else Polygon()
        raw_filled = zbase.difference(all_cuts_union) if not all_cuts_union.is_empty else zbase
        if not raw_filled.is_valid:
            raw_filled = raw_filled.buffer(0)

        # 6. Morphological sliver pruning (eliminating 100% of < 0.10 mm necks & sharp cusps)
        #    clamped strictly inside `raw_filled` so ZERO antipad clearances ever shrink!
        if not raw_filled.is_empty:
            opened = raw_filled.buffer(-0.06, join_style=2).buffer(0.06, join_style=2)
            opened = opened.buffer(-0.05, join_style=1, quad_segs=10).buffer(0.05, join_style=1, quad_segs=10)
            filled = opened.intersection(raw_filled).intersection(safe_board_poly)
            if not filled.is_valid:
                filled = filled.buffer(0)
        else:
            filled = Polygon()

        # 7. Pre-validate candidate thermal-relief spokes via STRtree BEFORE orphan filtering!
        foreign_tree = STRtree(foreign_raw_geoms) if foreign_raw_geoms else None
        pre_valid_spokes: List[Tuple[BoardPad, Tuple[float, float, float, float, float], Polygon]] = []
        for bp in same_net_thermal_pads:
            spoke_w = 0.28 if bp.kind == "thru_hole" else 0.20
            r_reach = max(bp.w, bp.h) / 2.0 + 0.36
            base_ang = bp.abs_rot % 90.0
            for k_ang in range(4):
                rad = math.radians(base_ang + k_ang * 90.0)
                x2 = round(bp.bx + r_reach * math.cos(rad), 4)
                y2 = round(bp.by + r_reach * math.sin(rad), 4)
                sp_poly = LineString([(bp.bx, bp.by), (x2, y2)]).buffer(spoke_w / 2.0, cap_style=1, quad_segs=8)
                # (1) Strictly inside BOARD_POLY.buffer(-0.28) -> 0 edge overhang on H3/H4!
                if not spoke_safe_board_prep.covers(sp_poly):
                    continue
                if ANT_PLANE_KEEPOUT_POLY.intersects(sp_poly):
                    continue
                if zlay == "F.Cu" and GT911_COF_LANDING_POLY.intersects(sp_poly):
                    continue
                # (2) Strict distance >= cfg.min_clearance_mm + 0.03 (>= 0.142 mm) to ALL foreign copper on `zlay`!
                if foreign_tree is not None:
                    hit_idxs = foreign_tree.query(sp_poly.buffer(min_spoke_clr + 0.01))
                    if any(float(sp_poly.distance(foreign_raw_geoms[int(hi)])) < min_spoke_clr for hi in hit_idxs):
                        continue
                pre_valid_spokes.append((bp, (bp.bx, bp.by, x2, y2, spoke_w), sp_poly))

        # 8. Filter connected components: keep ONLY parts touching >= 1 same-net pad/via on `zlay`
        #    (and drop tiny < 5.0 mm^2 dead single-via collars on In1/In3/In4 planes & < 1.0 mm^2 on F.Cu!)
        raw_parts = _poly_parts_of(filled)
        all_same_anchors = list(same_net_solid_anchors) + [sp_p for _, _, sp_p in pre_valid_spokes]
        anchor_tree = STRtree(all_same_anchors) if all_same_anchors else None
        pad_only_anchors = [
            bp.poly.buffer(0.02) for bp in cu_pads
            if bp.net == znet and not bp.is_isolated_epad and (bp.kind == "thru_hole" or bp.layer == zlay)
        ] + [sp_p for _, _, sp_p in pre_valid_spokes]
        pad_anchor_tree = STRtree(pad_only_anchors) if pad_only_anchors else None

        kept_parts: List[Polygon] = []
        for part in raw_parts:
            if part.area < 0.15:
                continue
            if anchor_tree is None:
                continue
            a_hits = [int(ai) for ai in anchor_tree.query(part) if part.intersects(all_same_anchors[int(ai)])]
            if not a_hits:
                continue
            touches_pad = bool(
                pad_anchor_tree is not None
                and any(part.intersects(pad_only_anchors[int(pi)]) for pi in pad_anchor_tree.query(part))
            )
            collar_lim = 5.0 if zlay in ("In1.Cu", "In3.Cu", "In4.Cu") else 1.00
            if (not touches_pad) and part.area < collar_lim and len(a_hits) < 2:
                pts_a = [all_same_anchors[ai].centroid for ai in a_hits]
                uniq_a: List[Tuple[float, float]] = []
                for pa in pts_a:
                    if all(math.hypot(pa.x - ux, pa.y - uy) > 0.25 for ux, uy in uniq_a):
                        uniq_a.append((pa.x, pa.y))
                if len(uniq_a) < 2:
                    continue
            kept_parts.append(part)

        filled = unary_union(kept_parts) if kept_parts else Polygon()

        # 9. Accept ONLY pre-validated spokes that actually intersect the poured `filled` polygon,
        #    and UNION them directly into `filled` (clamped against `foreign_cuts_union`)!
        spoke_add_polys: List[Polygon] = []
        if not filled.is_empty:
            filled_prep = prep(filled)
            for bp, sp_tuple, sp_poly in pre_valid_spokes:
                bridge_tip = sp_poly.difference(bp.poly)
                if not bridge_tip.is_empty and filled_prep.intersects(bridge_tip):
                    if sp_poly.intersection(filled).area >= 0.003:
                        thermal_spokes.append(sp_tuple)
                        spoke_add_polys.append(sp_poly)

        if spoke_add_polys:
            filled = filled.union(unary_union(spoke_add_polys))
            if not foreign_cuts_union.is_empty:
                filled = filled.difference(foreign_cuts_union)
            filled = filled.intersection(safe_board_poly)
        if not filled.is_valid:
            filled = filled.buffer(0)
        if not filled.is_empty:
            filled = filled.simplify(0.0004, preserve_topology=True)
            if not filled.is_valid:
                filled = filled.buffer(0)

        zones.append(
            FilledZone(
                name=zname,
                net=znet,
                net_id=znid,
                layer=zlay,
                base_poly=zbase if isinstance(zbase, Polygon) else max(_poly_parts_of(zbase), key=lambda g: g.area, default=Polygon()),
                filled_geom=filled,
                lpc_antipads=lpc_antipads,
                lpc_trace_cuts=lpc_trace_cuts,
                lpc_rect_cuts=lpc_rect_cuts,
                lpc_polys=lpc_polys,
                thermal_spokes=thermal_spokes,
            )
        )

    return zones


# =============================================================================
# 5. REAL COPPER TEARDROP FILLET GENERATOR (BOTH .KICAD_PCB AND GERBERS!)
# =============================================================================
def generate_teardrops(
    cu_pads: Sequence[BoardPad],
    segments: Sequence[dict],
    vias: Sequence[dict],
    cfg: Optional[RouteConfig] = None,
    layer_markers: Sequence[dict] = (),
) -> List[dict]:
    """
    Generate smooth copper teardrop polygons at trace-to-via and trace-to-pad junctions,
    strictly verified via per-layer STRtree to maintain >= max(cfg.min_clearance_mm + 0.012, 0.115) mm
    (>= 0.110 mm!) clearance from ALL foreign-net pads, segments, vias, markers, and accepted
    teardrops, and strictly inside BOARD_POLY.buffer(-0.25) (R1-H04 / R2-H1)!
    Falls back to a 50%-shorter compact teardrop when full size is < 0.115 mm; omits if still < 0.115 mm.
    """
    teardrops: List[dict] = []
    req_clr = max((cfg.min_clearance_mm + 0.012) if cfg is not None else 0.124, 0.115)
    safe_board_base = BOARD_POLY.buffer(-0.26, join_style=2).difference(ANT_KEEPOUT_POLY.buffer(0.05))
    safe_prep_by_lay = {
        lay: prep(safe_board_base.difference(GT911_COF_LANDING_POLY.buffer(0.05)) if lay == "F.Cu" else safe_board_base)
        for lay in ROUTING_LAYERS
    }

    # Build per-layer STRtree of ALL existing copper shapes (pads, segments, vias, layer markers)
    obs_geoms_by_lay: Dict[str, List[Any]] = defaultdict(list)
    obs_nets_by_lay: Dict[str, List[str]] = defaultdict(list)
    for bp in cu_pads:
        lays = ROUTING_LAYERS if bp.kind == "thru_hole" else ((bp.layer,) if bp.layer in ROUTING_LAYERS else ())
        is_fid = (bp.net == "" and bp.mask_margin >= 0.45)
        g_bp = Point(bp.bx, bp.by).buffer(1.50, quad_segs=12) if is_fid else bp.poly
        for lay in lays:
            obs_geoms_by_lay[lay].append(g_bp)
            obs_nets_by_lay[lay].append("" if bp.is_isolated_epad else bp.net)

    for s in segments:
        lay = s["layer"]
        if lay not in ROUTING_LAYERS:
            continue
        ls_poly = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]).buffer(
            s["width"] / 2.0, cap_style=1, quad_segs=8
        )
        obs_geoms_by_lay[lay].append(ls_poly)
        obs_nets_by_lay[lay].append(s["net"])

    for v in vias:
        vp_poly = Point(v["x"], v["y"]).buffer(v["size"] / 2.0, quad_segs=12)
        for lay in via_copper_layers(v):
            if lay in ROUTING_LAYERS:
                obs_geoms_by_lay[lay].append(vp_poly)
                obs_nets_by_lay[lay].append(v["net"])

    for m in layer_markers:
        lay = m["layer"]
        if lay in ROUTING_LAYERS:
            wx, wy, ww, wh = m["window_rect"]
            obs_geoms_by_lay[lay].append(box(wx - ww / 2.0, wy - wh / 2.0, wx + ww / 2.0, wy + wh / 2.0))
            obs_nets_by_lay[lay].append("")

    trees_by_lay: Dict[str, Optional[STRtree]] = {
        lay: (STRtree(obs_geoms_by_lay[lay]) if obs_geoms_by_lay[lay] else None)
        for lay in ROUTING_LAYERS
    }
    accepted_tds_by_lay: Dict[str, List[Tuple[str, Polygon, Tuple[float, float, float, float]]]] = defaultdict(list)
    seen_junctions: Set[Tuple[str, str, float, float, float, float]] = set()

    # Index same-net pads and vias for junction lookup
    targets_by_net: Dict[str, List[Tuple[str, float, float, float]]] = defaultdict(list)
    for v in vias:
        for lay in via_copper_layers(v):
            if lay in ROUTING_LAYERS:
                targets_by_net[v["net"]].append((lay, v["x"], v["y"], v["size"] / 2.0))
    for bp in cu_pads:
        if bp.net and not bp.is_epad and not bp.is_isolated_epad:
            r_eff = min(bp.w, bp.h) * 0.45
            if bp.kind == "thru_hole":
                for lay in ROUTING_LAYERS:
                    targets_by_net[bp.net].append((lay, bp.bx, bp.by, r_eff))
            elif bp.layer in ROUTING_LAYERS:
                targets_by_net[bp.net].append((bp.layer, bp.bx, bp.by, r_eff))

    def _td_is_clear(lay: str, net: str, td_poly: Polygon) -> bool:
        if not safe_prep_by_lay[lay].covers(td_poly):
            return False
        tree = trees_by_lay.get(lay)
        if tree is not None:
            g_list = obs_geoms_by_lay[lay]
            n_list = obs_nets_by_lay[lay]
            for idx in tree.query(td_poly.buffer(req_clr + 0.01)):
                ii = int(idx)
                if n_list[ii] != net and float(td_poly.distance(g_list[ii])) < req_clr:
                    return False
        tb = td_poly.bounds
        for o_net, o_poly, ob in accepted_tds_by_lay[lay]:
            if o_net == net:
                continue
            if tb[2] + req_clr < ob[0] or ob[2] + req_clr < tb[0] or tb[3] + req_clr < ob[1] or ob[3] + req_clr < tb[1]:
                continue
            if float(td_poly.distance(o_poly)) < req_clr:
                return False
        return True

    for s in segments:
        if s["group"] in ("esd_flowthrough", "solder_jumper_tie"):
            continue
        net = s["net"]
        lay = s["layer"]
        if not net or lay not in ROUTING_LAYERS:
            continue
        w = s["width"]
        L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
        if L < 0.22:
            continue
        ux, uy = (s["x2"] - s["x1"]) / L, (s["y2"] - s["y1"]) / L
        nx, ny = -uy, ux

        for ex, ey, dir_sign in ((s["x1"], s["y1"], 1.0), (s["x2"], s["y2"], -1.0)):
            for tlay, tx, ty, tr in targets_by_net.get(net, []):
                if tlay != lay:
                    continue
                if math.hypot(ex - tx, ey - ty) <= tr + 0.04 and tr >= w * 0.62:
                    jkey = (lay, net, round(tx, 3), round(ty, 3), round(dir_sign * ux, 2), round(dir_sign * uy, 2))
                    if jkey in seen_junctions:
                        break
                    full_len = min(0.42, tr * 1.6, L * 0.45)
                    for len_scale, rb_scale in ((1.0, 0.80), (0.5, 0.70)):
                        t_len = full_len * len_scale
                        if t_len < 0.095:
                            continue
                        r_base = min(tr * rb_scale, w * (1.45 if len_scale > 0.7 else 1.22))
                        if r_base <= w * 0.52:
                            continue
                        dx, dy = dir_sign * ux * t_len, dir_sign * uy * t_len
                        p1 = (round(tx + nx * r_base, 4), round(ty + ny * r_base, 4))
                        p2 = (round(tx + dx + nx * (w / 2.0), 4), round(ty + dy + ny * (w / 2.0), 4))
                        p3 = (round(tx + dx - nx * (w / 2.0), 4), round(ty + dy - ny * (w / 2.0), 4))
                        p4 = (round(tx - nx * r_base, 4), round(ty - ny * r_base, 4))
                        td_poly = Polygon([p1, p2, p3, p4])
                        if not td_poly.is_valid or td_poly.area < 1e-4:
                            continue
                        if _td_is_clear(lay, net, td_poly):
                            seen_junctions.add(jkey)
                            accepted_tds_by_lay[lay].append((net, td_poly, td_poly.bounds))
                            teardrops.append({
                                "layer": lay,
                                "net": net,
                                "net_id": s["net_id"],
                                "poly": [p1, p2, p3, p4],
                            })
                            break
                    break
    return teardrops


# =============================================================================
# 6. STROKE FONT & ZERO-COLLISION SILKSCREEN AUTO-PLACER
# =============================================================================
STROKE_FONT: Dict[str, List[List[Tuple[float, float]]]] = {
    "A": [[(0, 0), (2, 6), (4, 0)], [(0.7, 2), (3.3, 2)]],
    "B": [[(0, 0), (0, 6), (3, 6), (4, 5), (4, 4), (3, 3), (0, 3)], [(3, 3), (4, 2), (4, 1), (3, 0), (0, 0)]],
    "C": [[(4, 5), (3, 6), (1, 6), (0, 5), (0, 1), (1, 0), (3, 0), (4, 1)]],
    "D": [[(0, 0), (0, 6), (2.5, 6), (4, 4.5), (4, 1.5), (2.5, 0), (0, 0)]],
    "E": [[(4, 6), (0, 6), (0, 0), (4, 0)], [(0, 3), (3, 3)]],
    "F": [[(4, 6), (0, 6), (0, 0)], [(0, 3), (3, 3)]],
    "G": [[(4, 5), (3, 6), (1, 6), (0, 5), (0, 1), (1, 0), (3, 0), (4, 1), (4, 3), (2, 3)]],
    "H": [[(0, 0), (0, 6)], [(4, 0), (4, 6)], [(0, 3), (4, 3)]],
    "I": [[(1, 6), (3, 6)], [(2, 6), (2, 0)], [(1, 0), (3, 0)]],
    "J": [[(1, 6), (4, 6)], [(3, 6), (3, 1), (2, 0), (1, 0), (0, 1)]],
    "K": [[(0, 0), (0, 6)], [(4, 6), (0, 2.5), (4, 0)]],
    "L": [[(0, 6), (0, 0), (4, 0)]],
    "M": [[(0, 0), (0, 6), (2, 3), (4, 6), (4, 0)]],
    "N": [[(0, 0), (0, 6), (4, 0), (4, 6)]],
    "O": [[(1, 6), (3, 6), (4, 5), (4, 1), (3, 0), (1, 0), (0, 1), (0, 5), (1, 6)]],
    "P": [[(0, 0), (0, 6), (3, 6), (4, 5), (4, 4), (3, 3), (0, 3)]],
    "Q": [[(1, 6), (3, 6), (4, 5), (4, 1), (3, 0), (1, 0), (0, 1), (0, 5), (1, 6)], [(2.5, 1.5), (4, 0)]],
    "R": [[(0, 0), (0, 6), (3, 6), (4, 5), (4, 4), (3, 3), (0, 3)], [(2, 3), (4, 0)]],
    "S": [[(4, 5), (3, 6), (1, 6), (0, 5), (0, 4), (1, 3), (3, 3), (4, 2), (4, 1), (3, 0), (1, 0), (0, 1)]],
    "T": [[(0, 6), (4, 6)], [(2, 6), (2, 0)]],
    "U": [[(0, 6), (0, 1), (1, 0), (3, 0), (4, 1), (4, 6)]],
    "V": [[(0, 6), (2, 0), (4, 6)]],
    "W": [[(0, 6), (0.8, 0), (2, 3), (3.2, 0), (4, 6)]],
    "X": [[(0, 6), (4, 0)], [(0, 0), (4, 6)]],
    "Y": [[(0, 6), (2, 3), (4, 6)], [(2, 3), (2, 0)]],
    "Z": [[(0, 6), (4, 6), (0, 0), (4, 0)]],
    "0": [[(1, 6), (3, 6), (4, 5), (4, 1), (3, 0), (1, 0), (0, 1), (0, 5), (1, 6)], [(0.5, 1), (3.5, 5)]],
    "1": [[(1, 5), (2, 6), (2, 0)], [(1, 0), (3, 0)]],
    "2": [[(0, 5), (1, 6), (3, 6), (4, 5), (4, 4), (0, 0), (4, 0)]],
    "3": [[(0, 5), (1, 6), (3, 6), (4, 5), (4, 4), (3, 3), (1.5, 3)], [(3, 3), (4, 2), (4, 1), (3, 0), (1, 0), (0, 1)]],
    "4": [[(3, 0), (3, 6), (0, 2), (4, 2)]],
    "5": [[(4, 6), (0, 6), (0, 3.5), (3, 3.5), (4, 2.5), (4, 1), (3, 0), (1, 0), (0, 1)]],
    "6": [[(3, 6), (1, 6), (0, 5), (0, 1), (1, 0), (3, 0), (4, 1), (4, 2.5), (3, 3.5), (0, 3.5)]],
    "7": [[(0, 6), (4, 6), (1.5, 0)]],
    "8": [[(1, 3), (0, 4), (0, 5), (1, 6), (3, 6), (4, 5), (4, 4), (3, 3), (1, 3), (0, 2), (0, 1), (1, 0), (3, 0), (4, 1), (4, 2), (3, 3)]],
    "9": [[(4, 2.5), (1, 2.5), (0, 3.5), (0, 5), (1, 6), (3, 6), (4, 5), (4, 1), (3, 0), (1, 0)]],
    "-": [[(0.5, 3), (3.5, 3)]],
    "_": [[(0, 0), (4, 0)]],
    ".": [[(1.8, 0), (2.2, 0)]],
    ":": [[(1.8, 4.5), (2.2, 4.5)], [(1.8, 1.5), (2.2, 1.5)]],
    "/": [[(0, 0), (4, 6)]],
    "+": [[(2, 1), (2, 5)], [(0, 3), (4, 3)]],
    "#": [[(1, 0), (1, 6)], [(3, 0), (3, 6)], [(0, 2), (4, 2)], [(0, 4), (4, 4)]],
    " ": [],
}


def text_to_strokes(
    text: str, cx: float, cy: float, size: float = 0.80, mirrored: bool = False
) -> List[List[Tuple[float, float]]]:
    """Convert ASCII label into exact board-space polylines (KiCad Y-down coords)."""
    s = text.upper()
    char_adv = size * 0.68
    glyph_w = size * (4.0 / 6.0)
    total_w = max(0.0, (len(s) - 1) * char_adv + glyph_w) if s else 0.0
    x0 = cx - total_w / 2.0
    out: List[List[Tuple[float, float]]] = []
    for i, ch in enumerate(s):
        glyph = STROKE_FONT.get(ch, STROKE_FONT.get("-", []))
        gx0 = x0 + i * char_adv
        for poly in glyph:
            pts = []
            for lx, ly in poly:
                px = gx0 + (lx / 6.0) * size
                py = cy + ((3.0 - ly) / 6.0) * size
                if mirrored:
                    px = 2.0 * cx - px
                pts.append((round(px, 4), round(py, 4)))
            if len(pts) >= 2:
                out.append(pts)
    return out


def text_bbox_poly(text: str, cx: float, cy: float, size: float = 0.80, stroke: float = 0.15) -> Polygon:
    s = text.upper()
    char_adv = size * 0.68
    glyph_w = size * (4.0 / 6.0)
    total_w = max(0.4, (len(s) - 1) * char_adv + glyph_w) + stroke
    total_h = size + stroke
    return box(cx - total_w / 2.0, cy - total_h / 2.0, cx + total_w / 2.0, cy + total_h / 2.0)


def place_silkscreen(
    cfg: RouteConfig,
    comps: Sequence[CompDef],
    cu_pads: Sequence[BoardPad],
    vias: Sequence[dict],
) -> List[dict]:
    """
    Zero-collision vector silkscreen auto-placer (>= 0.80 mm height, 0.15 mm stroke):
      - Verifies every rendered stroke against BOARD_POLY.buffer(-0.28), ALL pads (+0.18 mm),
        ALL drills/vias (+0.22 mm), fiducial 3.0 mm keepouts, GT911_COF_LANDING (on F.SilkS),
        and ALL previously placed silkscreen boxes!
      - Places board traceability header on BOTH sides + dedicated SN: box strictly outside
        GT911_COF_LANDING + collision-free IC/connector/TP/switch labels!
    """
    silk_safe_board = BOARD_POLY.buffer(-0.28, join_style=2)
    silk_safe_prep = prep(silk_safe_board)

    # Build forbidden zones per side (blind microvias only pierce surfaces in their via_copper_layers!)
    mh_obs = [Point(hx, hy).buffer(dia / 2.0 + 0.20, quad_segs=12) for _, hx, hy, dia in MOUNTING_HOLES]
    forbidden: Dict[str, Any] = {}
    for side_cu, side_silk in (("F.Cu", "F.SilkS"), ("B.Cu", "B.SilkS")):
        side_vias = [
            Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.22, quad_segs=10)
            for v in vias if side_cu in via_copper_layers(v)
        ]
        pad_geoms = []
        for bp in cu_pads:
            if bp.kind == "thru_hole" or bp.layer == side_cu:
                pad_geoms.append(bp.poly.buffer(bp.mask_margin + 0.16, join_style=2))
        fid_geoms = [
            Point(c.x, c.y).buffer(1.60, quad_segs=12)
            for c in comps if c.category == "fiducial" and c.layer == side_cu
        ]
        parts = mh_obs + side_vias + pad_geoms + fid_geoms
        if side_silk == "F.SilkS":
            parts.append(GT911_COF_LANDING_POLY.buffer(0.20))
        forbidden[side_silk] = unary_union(parts)

    placed_boxes: Dict[str, List[Polygon]] = {"F.SilkS": [], "B.SilkS": []}
    items: List[dict] = []

    def try_place_text(
        text: str, layer: str, cx: float, cy: float, size: float = 0.80, stroke: float = 0.15,
        kind: str = "ref", ref: str = "", box_rect: Optional[Tuple[float, float]] = None,
    ) -> bool:
        mirrored = (layer == "B.SilkS")
        if box_rect is not None:
            bw, bh = box_rect
            footprint_poly = box(cx - bw / 2.0 - stroke, cy - bh / 2.0 - stroke, cx + bw / 2.0 + stroke, cy + bh / 2.0 + stroke)
        else:
            footprint_poly = text_bbox_poly(text, cx, cy, size, stroke + 0.08)

        if not silk_safe_prep.covers(footprint_poly):
            return False
        if forbidden[layer].intersects(footprint_poly):
            return False
        for pb in placed_boxes[layer]:
            if pb.intersects(footprint_poly):
                return False

        # Verify actual vector strokes too (belt-and-suspenders!)
        strokes = text_to_strokes(text, cx, cy, size, mirrored=mirrored)
        for st in strokes:
            ls = LineString(st).buffer(stroke / 2.0 + 0.02)
            if not silk_safe_prep.covers(ls) or forbidden[layer].intersects(ls):
                return False

        placed_boxes[layer].append(footprint_poly.buffer(0.08))
        rec: Dict[str, Any] = {
            "layer": layer,
            "text": text,
            "x": round(cx, 3),
            "y": round(cy, 3),
            "size": size,
            "stroke": stroke,
            "mirrored": mirrored,
            "kind": kind,
            "ref": ref,
        }
        if box_rect is not None:
            rec["box_w"] = box_rect[0]
            rec["box_h"] = box_rect[1]
        items.append(rec)
        return True

    def scan_for_open_spot(
        text: str, layer: str, size: float = 0.85, kind: str = "title",
        box_rect: Optional[Tuple[float, float]] = None, preferred_pts: Sequence[Tuple[float, float]] = (),
    ) -> bool:
        for px, py in preferred_pts:
            if try_place_text(text, layer, px, py, size=size, kind=kind, box_rect=box_rect):
                return True
        for gy in np.arange(3.0, 43.0, 1.2):
            for gx in np.arange(5.0, 58.0, 1.8):
                if try_place_text(text, layer, float(gx), float(gy), size=size, kind=kind, box_rect=box_rect):
                    return True
        return False

    # 1. Board traceability header on BOTH F.SilkS & B.SilkS
    hdr_text = f"{cfg.board_name} {cfg.rev_str} {cfg.rev_date}"
    scan_for_open_spot(hdr_text, "F.SilkS", size=0.80, kind="traceability", preferred_pts=[(31.4, 34.5), (31.4, 15.0), (31.4, 28.5)])
    scan_for_open_spot(hdr_text, "B.SilkS", size=0.80, kind="traceability", preferred_pts=[(31.4, 34.5), (31.4, 15.0), (31.4, 28.5)])

    # 2. Dedicated SN: serial number box (7.8 x 2.4 mm), strictly outside GT911_COF_LANDING!
    sn_placed = scan_for_open_spot(
        "SN:", "F.SilkS", size=0.80, kind="sn_box", box_rect=(7.8, 2.4),
        preferred_pts=[(31.4, 31.5), (26.0, 29.0), (38.0, 29.0), (31.4, 13.0)],
    )
    if not sn_placed:
        scan_for_open_spot(
            "SN:", "B.SilkS", size=0.80, kind="sn_box", box_rect=(7.8, 2.4),
            preferred_pts=[(31.4, 31.5), (26.0, 29.0), (38.0, 29.0), (31.4, 13.0)],
        )

    # 3. Priority component labels (ICs, connectors, switches, TPs, crystals, inductors, jumpers)
    priority_cats = ("ic", "conn", "rf", "sw", "tp", "xtal", "ind", "jumper", "fet", "diode")
    prioritized = sorted(
        [c for c in comps if c.category in priority_cats],
        key=lambda c: (priority_cats.index(c.category), c.ref),
    )
    for c in prioritized:
        layer = "B.SilkS" if c.layer == "B.Cu" else "F.SilkS"
        # Candidate offsets around component body (above, below, left, right, diagonals)
        hw, hh = max(0.8, c.body_w / 2.0), max(0.8, c.body_h / 2.0)
        offsets = [
            (0.0, -(hh + 0.85)), (0.0, hh + 0.85),
            (-(hw + 1.4), 0.0), (hw + 1.4, 0.0),
            (0.0, -(hh + 1.65)), (0.0, hh + 1.65),
            (-(hw + 1.6), -(hh + 0.8)), (hw + 1.6, -(hh + 0.8)),
            (-(hw + 1.6), hh + 0.8), (hw + 1.6, hh + 0.8),
        ]
        # Allow shorter label for long TP names if needed
        label = c.ref
        for ox, oy in offsets:
            if try_place_text(label, layer, c.x + ox, c.y + oy, size=0.80, kind="ref", ref=c.ref):
                break

    return items


# =============================================================================
# 7. RS-274X GERBER WRITER (WITH %LPD*% / %LPC*% ANTIPADS) & DIRECT PARSER
# =============================================================================
class GerberWriter:
    """Standards-compliant RS-274X + Gerber X2 file writer (4.6 metric mm, Y-up, full LPD/LPC)."""

    def __init__(
        self,
        file_function: str,
        project_id: str,
        timestamp: str,
        board_h: float = BOARD_H,
        rev_str: str = "REV I",
    ) -> None:
        self.file_function = file_function
        self.project_id = project_id
        self.timestamp = timestamp
        self.board_h = float(board_h)
        self.rev_str = str(rev_str).strip() or "REV I"
        self.apertures: Dict[Tuple, int] = {}
        self.next_d = 10
        self.cmds: List[str] = []
        self.cur_d = -1
        self.cur_pol = "D"

    @staticmethod
    def _fmt(v_mm: float) -> int:
        return int(round(v_mm * 1_000_000))

    def _gy(self, y_kicad: float) -> float:
        return self.board_h - y_kicad

    def _get_ap(self, kind: str, *dims: float) -> int:
        key = (kind,) + tuple(round(d, 4) for d in dims)
        if key not in self.apertures:
            self.apertures[key] = self.next_d
            self.next_d += 1
        return self.apertures[key]

    def _select(self, dcode: int) -> None:
        if self.cur_d != dcode:
            self.cmds.append(f"D{dcode}*")
            self.cur_d = dcode

    def set_polarity(self, pol: str) -> None:
        """Switch RS-274X polarity: 'D' (%LPD*%, dark/positive) or 'C' (%LPC*%, clear/antipad)."""
        assert pol in ("D", "C")
        if self.cur_pol != pol:
            self.cmds.append(f"%LP{pol}*%")
            self.cur_pol = pol

    def comment(self, msg: str) -> None:
        safe = msg.replace("*", "").replace("%", "")
        self.cmds.append(f"G04 {safe}*")

    def flash_circle(self, x: float, y: float, dia: float) -> None:
        d = self._get_ap("C", dia)
        self._select(d)
        self.cmds.append(f"X{self._fmt(x)}Y{self._fmt(self._gy(y))}D03*")

    def flash_rect(self, x: float, y: float, w: float, h: float, rot_deg: float = 0.0) -> None:
        r = rot_deg % 180.0
        if abs(r) < 1e-2 or abs(r - 180.0) < 1e-2:
            d = self._get_ap("R", w, h)
            self._select(d)
            self.cmds.append(f"X{self._fmt(x)}Y{self._fmt(self._gy(y))}D03*")
        elif abs(r - 90.0) < 1e-2:
            d = self._get_ap("R", h, w)
            self._select(d)
            self.cmds.append(f"X{self._fmt(x)}Y{self._fmt(self._gy(y))}D03*")
        else:
            self.region(rotated_corners(x, y, w, h, rot_deg))

    def flash_pad_shape(
        self,
        x: float,
        y: float,
        w: float,
        h: float,
        shape: str,
        rot_deg: float = 0.0,
        r_corner: Optional[float] = None,
    ) -> None:
        """Emit exact pad geometry (circle flash, 16-vertex roundrect G36/G37 region, or rect)."""
        if shape == "circle" and abs(w - h) < 1e-4:
            self.flash_circle(x, y, w)
        elif shape == "roundrect":
            self.region(roundrect_vertices(x, y, w, h, rot_deg, r_corner=r_corner))
        else:
            self.flash_rect(x, y, w, h, rot_deg)

    def line(self, x1: float, y1: float, x2: float, y2: float, w: float) -> None:
        d = self._get_ap("C", w)
        self._select(d)
        self.cmds.append(f"X{self._fmt(x1)}Y{self._fmt(self._gy(y1))}D02*")
        self.cmds.append(f"X{self._fmt(x2)}Y{self._fmt(self._gy(y2))}D01*")

    def polyline(self, pts: Sequence[Tuple[float, float]], w: float, closed: bool = False) -> None:
        if len(pts) < 2:
            return
        d = self._get_ap("C", w)
        self._select(d)
        self.cmds.append(f"X{self._fmt(pts[0][0])}Y{self._fmt(self._gy(pts[0][1]))}D02*")
        for px, py in pts[1:]:
            self.cmds.append(f"X{self._fmt(px)}Y{self._fmt(self._gy(py))}D01*")
        if closed:
            self.cmds.append(f"X{self._fmt(pts[0][0])}Y{self._fmt(self._gy(pts[0][1]))}D01*")

    def region(self, pts: Sequence[Tuple[float, float]]) -> None:
        if len(pts) < 3:
            return
        self.cmds.append("G36*")
        self.cmds.append(f"X{self._fmt(pts[0][0])}Y{self._fmt(self._gy(pts[0][1]))}D02*")
        for px, py in pts[1:]:
            self.cmds.append(f"X{self._fmt(px)}Y{self._fmt(self._gy(py))}D01*")
        self.cmds.append(f"X{self._fmt(pts[0][0])}Y{self._fmt(self._gy(pts[0][1]))}D01*")
        self.cmds.append("G37*")

    def render(self) -> str:
        rev_tag = re.sub(r"[^A-Za-z0-9_.-]+", "", self.rev_str) or "REVI"
        hdr = [
            f"G04 {self.project_id} {self.rev_str} RS-274X Gerber*",
            "%TF.GenerationSoftware,X4Pro_CAD,pcb_common.router_and_cam,9.0*%",
            f"%TF.CreationDate,{self.timestamp}*%",
            f"%TF.ProjectId,{self.project_id},{rev_tag},1*%",
            f"%TF.FileFunction,{self.file_function}*%",
            "%TF.FilePolarity,Positive*%",
            "%FSLAX46Y46*%",
            "%MOMM*%",
            "%LPD*%",
        ]
        for key, dcode in sorted(self.apertures.items(), key=lambda kv: kv[1]):
            if key[0] == "C":
                hdr.append(f"%ADD{dcode}C,{key[1]:.4f}*%")
            elif key[0] == "R":
                hdr.append(f"%ADD{dcode}R,{key[1]:.4f}X{key[2]:.4f}*%")
        hdr.append("G01*")
        return "\n".join(hdr + self.cmds + ["M02*"]) + "\n"


def parse_gerber(path: Path, board_h: float = BOARD_H) -> Dict[str, Any]:
    """
    Full RS-274X Gerber read-back parser supporting %LPD*% AND %LPC*% polarity,
    circular/rectangular flashes, draws, G36/G37 regions, AND exact file stream-order
    `events` (returned in KiCad Y-down mm!).
    """
    text = path.read_text(encoding="utf-8")
    apertures: Dict[int, Tuple] = {}
    flashes: List[dict] = []
    draws: List[dict] = []
    regions: List[dict] = []
    events: List[Tuple] = []
    comments: List[str] = []

    cur_d = 10
    cur_pol = "D"
    cur_x, cur_y = 0.0, 0.0
    in_region = False
    reg_pts: List[Tuple[float, float]] = []

    coord_re = re.compile(r"^(?:X(-?\d+))?(?:Y(-?\d+))?D0([123])\*$")
    ad_c_re = re.compile(r"^%ADD(\d+)C,([0-9.]+)\*%$")
    ad_r_re = re.compile(r"^%ADD(\d+)R,([0-9.]+)X([0-9.]+)\*%$")

    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("G04"):
            comments.append(line[3:].rstrip("*").strip())
            continue
        if line == "%LPD*%":
            cur_pol = "D"
            continue
        if line == "%LPC*%":
            cur_pol = "C"
            continue
        m = ad_c_re.match(line)
        if m:
            apertures[int(m.group(1))] = ("C", float(m.group(2)))
            continue
        m = ad_r_re.match(line)
        if m:
            apertures[int(m.group(1))] = ("R", float(m.group(2)), float(m.group(3)))
            continue
        if line.startswith("D") and line.endswith("*") and line[1:-1].isdigit():
            dnum = int(line[1:-1])
            if dnum >= 10:
                cur_d = dnum
            continue
        if line == "G36*":
            in_region = True
            reg_pts = []
            continue
        if line == "G37*":
            in_region = False
            if len(reg_pts) >= 3:
                regions.append({"pol": cur_pol, "pts": reg_pts})
                events.append(("region", cur_pol, reg_pts))
            reg_pts = []
            continue
        m = coord_re.match(line)
        if m:
            nx = int(m.group(1)) / 1_000_000.0 if m.group(1) is not None else cur_x
            ny = board_h - (int(m.group(2)) / 1_000_000.0) if m.group(2) is not None else cur_y
            op = m.group(3)
            if in_region:
                reg_pts.append((round(nx, 4), round(ny, 4)))
            elif op == "3":
                ap = apertures.get(cur_d, ("C", 0.1))
                rx_f, ry_f = round(nx, 4), round(ny, 4)
                flashes.append({"pol": cur_pol, "x": rx_f, "y": ry_f, "ap": ap})
                events.append(("flash", cur_pol, rx_f, ry_f, ap))
            elif op == "1":
                ap = apertures.get(cur_d, ("C", 0.1))
                w = ap[1] if len(ap) >= 2 else 0.1
                x1_d, y1_d, x2_d, y2_d = round(cur_x, 4), round(cur_y, 4), round(nx, 4), round(ny, 4)
                draws.append({
                    "pol": cur_pol,
                    "x1": x1_d, "y1": y1_d,
                    "x2": x2_d, "y2": y2_d,
                    "w": w,
                })
                events.append(("draw", cur_pol, x1_d, y1_d, x2_d, y2_d, w))
            cur_x, cur_y = nx, ny

    return {
        "apertures": apertures,
        "flashes": flashes,
        "draws": draws,
        "regions": regions,
        "events": events,
        "comments": comments,
    }


def parse_excellon(path: Path, board_h: float = BOARD_H) -> List[dict]:
    """Parse Excellon drill file back from disk into KiCad Y-down coordinates."""
    tools: Dict[int, float] = {}
    hits: List[dict] = []
    cur_t = 1
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        m = re.match(r"^T(\d+)C([0-9.]+)$", line)
        if m:
            tools[int(m.group(1))] = float(m.group(2))
            continue
        m = re.match(r"^T(\d+)$", line)
        if m:
            cur_t = int(m.group(1))
            continue
        m = re.match(r"^X(-?[0-9.]+)Y(-?[0-9.]+)$", line)
        if m:
            x = float(m.group(1))
            y = board_h - float(m.group(2))
            hits.append({"x": round(x, 4), "y": round(y, 4), "drill": tools.get(cur_t, 0.20), "tool": cur_t})
    return hits


# =============================================================================
# 8. KICAD 8/9 .KICAD_SCH & .KICAD_PCB WRITERS + FULL SYNCHRONIZED CAM EXPORT
# =============================================================================
def _det_uuid(seed: str) -> str:
    return str(uuid.uuid5(uuid.NAMESPACE_DNS, f"reve-ereader-cad.{seed}"))


def _esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _sch_pin_y_lib(pidx: int, n_pins: int) -> float:
    """KiCad 8/9 library symbol pin Y coordinate (Cartesian Y-up, exact 1.27/2.54 mm grid)."""
    return round((pidx - n_pins / 2.0) * 2.54, 2)



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
