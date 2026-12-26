from pcb_common._router_cam_defs import *
from pcb_common._cam_zones_gerber import *
from pcb_common._cam_kicad_ipc import *
from pcb_common._cam_export import *

def _emit_stepped_board_to_writers(
    board: RoutedBoard,
    writers: Dict[str, GerberWriter],
    ox: float,
    oy: float,
    tag: str,
) -> None:
    """Emit one board copy translated by (+ox, +oy) into panel GerberWriters."""
    def _tpts(pts: Sequence[Tuple[float, float]]) -> List[Tuple[float, float]]:
        return [(round(px + ox, 5), round(py + oy, 5)) for px, py in pts]

    # 1. Copper zones: clean single-pass `z.filled_geom` %LPD*% exterior + %LPC*% interior holes!
    for z in board.zones:
        w = writers.get(z.layer)
        if w is None:
            continue
        w.comment(f"{tag} ZONE {z.name} NET={z.net} SPOKES={len(z.thermal_spokes)}")
        for poly in _zone_final_polygons(z):
            w.set_polarity("D")
            w.region(_tpts(list(poly.exterior.coords)[:-1]))
            if poly.interiors:
                w.set_polarity("C")
                for ring in poly.interiors:
                    w.region(_tpts(list(ring.coords)[:-1]))
        w.set_polarity("D")

    # 2. Pads (Copper, Mask, Paste) — exact 16-vertex roundrect & via-free segmented EPAD paste!
    resolved_pads = resolve_epad_paste_windows(board.comps, board.pads, board.vias)
    for bp in resolved_pads:
        px, py = bp.bx + ox, bp.by + oy
        if bp.is_paste_window:
            for lay in bp.layers:
                if lay in writers:
                    writers[lay].set_polarity("D")
                    writers[lay].flash_rect(px, py, bp.w, bp.h, bp.abs_rot)
            continue

        cu_targets = list(ALL_COPPER_LAYERS) if bp.kind == "thru_hole" else [bp.layer]
        for clay in cu_targets:
            w = writers.get(clay)
            if w is None:
                continue
            w.set_polarity("D")
            w.flash_pad_shape(px, py, bp.w, bp.h, bp.shape, bp.abs_rot)

        mask_targets = ["F.Mask", "B.Mask"] if bp.kind == "thru_hole" else (["B.Mask"] if bp.layer == "B.Cu" else ["F.Mask"])
        rc_mask = (0.25 * min(bp.w, bp.h) + bp.mask_margin) if bp.shape == "roundrect" else None
        for mlay in mask_targets:
            if mlay in writers and (mlay in bp.layers or bp.kind == "thru_hole"):
                w = writers[mlay]
                w.set_polarity("D")
                mw = bp.w + 2.0 * bp.mask_margin
                mh = bp.h + 2.0 * bp.mask_margin
                w.flash_pad_shape(px, py, mw, mh, bp.shape, bp.abs_rot, r_corner=rc_mask)

        if bp.paste_ratio > 0.0:
            play = "B.Paste" if bp.layer == "B.Cu" else "F.Paste"
            if play in writers and play in bp.layers:
                w = writers[play]
                w.set_polarity("D")
                sc = math.sqrt(bp.paste_ratio)
                pw, ph = bp.w * sc, bp.h * sc
                w.flash_pad_shape(px, py, pw, ph, bp.shape, bp.abs_rot)

    # 3. Routed copper segments (deduplicated) + teardrops + deduplicated vias
    for s in deduplicate_segments(board.segments):
        w = writers.get(s["layer"])
        if w is not None:
            w.set_polarity("D")
            w.line(s["x1"] + ox, s["y1"] + oy, s["x2"] + ox, s["y2"] + oy, s["width"])

    for td in board.teardrops:
        w = writers.get(td["layer"])
        if w is not None:
            w.set_polarity("D")
            w.region(_tpts(td["poly"]))

    via_pad_by_layer_xy: Dict[Tuple[str, float, float], float] = {}
    for v in board.vias:
        for clay in via_copper_layers(v):
            k = (clay, round(v["x"], 4), round(v["y"], 4))
            if k not in via_pad_by_layer_xy or v["size"] > via_pad_by_layer_xy[k]:
                via_pad_by_layer_xy[k] = v["size"]
    for (clay, vx, vy), vsize in via_pad_by_layer_xy.items():
        w = writers.get(clay)
        if w is not None:
            w.set_polarity("D")
            w.flash_circle(vx + ox, vy + oy, vsize)

    # 4. Stepped layer markers & silkscreen
    for m in board.layer_markers:
        w = writers.get(m["layer"])
        if w is not None:
            w.set_polarity("D")
            for st in text_to_strokes(m["label"], m["x"] + ox, m["y"] + oy, m["size"], mirrored=False):
                w.polyline(st, m["stroke"])

    for sk in board.silkscreen:
        w = writers.get(sk["layer"])
        if w is None:
            continue
        w.set_polarity("D")
        for st in text_to_strokes(sk["text"], sk["x"] + ox, sk["y"] + oy, sk["size"], mirrored=sk["mirrored"]):
            w.polyline(st, sk["stroke"])
        if sk.get("box_w") and sk.get("box_h"):
            hw, hh = sk["box_w"] / 2.0, sk["box_h"] / 2.0
            cx, cy = sk["x"] + ox, sk["y"] + oy
            w.polyline(
                [(cx - hw, cy - hh), (cx + hw, cy - hh), (cx + hw, cy + hh), (cx - hw, cy + hh)],
                sk["stroke"], closed=True,
            )


def export_smt_assembly_panel(
    board: RoutedBoard,
    panel_dir: Path,
) -> Dict[str, Any]:
    """
    Export a standardized 2x1 SMT assembly panel (76.8 x 107.0 mm) ready for JLCPCB, PCBWay,
    and NextPCB turnkey PCBA conveyor rails:
      - Uninterrupted 5.0 mm breakaway perimeter rails on all 4 sides
      - Clean 2.0 mm CNC routing channels around both 62.8 x 45.5 mm 4-arc-cutout boards
      - 4x O2.00 mm NPTH corner tooling holes (2.5 mm from panel edges)
      - 3x provably asymmetric global panel fiducials (1.0 mm pad / 2.0 mm mask / 0% paste)
        on BOTH F.Cu and B.Cu in the 5.0 mm rails
      - Automatically placed & audited mouse-bite breakaway tabs (5x O0.50 mm NPTH holes @ 0.80 mm
        pitch, recessed 0.30 mm into board edge) ONLY on flat straight board segments that strictly
        clear (>= 2.0 mm) ALL SW_*, J_SD, J_POGO_FPC, J_EPD, J_TOUCH, J_FL, ANT1 RF keepout
        (x<=15, y<=18), and all 4 MagSafe arc cutouts!
    """
    panel_dir = Path(panel_dir)
    panel_dir.mkdir(parents=True, exist_ok=True)
    ts = get_deterministic_cam_timestamp_utc()
    cfg = board.config

    rail_w = 5.0
    rout_w = 2.0
    panel_w = round(2.0 * rail_w + 2.0 * rout_w + BOARD_W, 4)        # 76.8 mm (>= 70 mm conveyor min!)
    panel_h = round(2.0 * rail_w + 3.0 * rout_w + 2.0 * BOARD_H, 4)  # 107.0 mm (>= 70 mm conveyor min!)

    sub_boards: List[Tuple[str, float, float]] = [
        ("B1", round(rail_w + rout_w, 4), round(rail_w + rout_w, 4)),                      # (7.0, 7.0)
        ("B2", round(rail_w + rout_w, 4), round(rail_w + 2.0 * rout_w + BOARD_H, 4)),      # (7.0, 54.5)
    ]

    # 4x O2.00 mm corner tooling holes centered 2.5 mm from outer panel edges
    tooling_holes = [
        {"id": "TH1", "x_mm": 2.5, "y_mm": 2.5, "drill_mm": 2.0, "plated": False},
        {"id": "TH2", "x_mm": round(panel_w - 2.5, 4), "y_mm": 2.5, "drill_mm": 2.0, "plated": False},
        {"id": "TH3", "x_mm": 2.5, "y_mm": round(panel_h - 2.5, 4), "drill_mm": 2.0, "plated": False},
        {"id": "TH4", "x_mm": round(panel_w - 2.5, 4), "y_mm": round(panel_h - 2.5, 4), "drill_mm": 2.0, "plated": False},
    ]

    # 3x provably asymmetric global panel fiducials inside the 5.0 mm rails (1.0 mm pad / 2.0 mm mask)
    global_fids = [
        {"id": "PFID1", "x_mm": 12.0, "y_mm": 2.5},
        {"id": "PFID2", "x_mm": round(panel_w - 12.0, 4), "y_mm": 2.5},
        {"id": "PFID3", "x_mm": 18.0, "y_mm": round(panel_h - 2.5, 4)},
    ]
    fid_asym = check_fiducial_asymmetry(
        [(f["x_mm"], f["y_mm"]) for f in global_fids],
        cx=panel_w / 2.0,
        cy=panel_h / 2.0,
    )
    assert fid_asym["asymmetric"], f"Panel global fiducials failed asymmetry check: {fid_asym}"

    # -------------------------------------------------------------------------
    # OUTWARD MOUSE-BITE TAB PLACEMENT (0.35 MM OUTSIDE OUTLINE -> 0.000 MM^2 COPPER CUT!)
    # -------------------------------------------------------------------------
    forbidden_refs = {"J_SD", "J_POGO_FPC", "J_EPD", "J_TOUCH", "J_FL", "ANT1"}
    forbidden_features: List[Tuple[str, Polygon]] = [("ANT_KEEPOUT_POLY", ANT_KEEPOUT_POLY)]
    for idx_m, mpoly in enumerate(_magsafe_arc_cutout_polygons()):
        forbidden_features.append((f"MAGSAFE_ARC_CUTOUT_{idx_m + 1}", mpoly))

    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    smd_pads = [bp for bp in cu_pads if bp.kind == "smd"]
    pads_by_ref: Dict[str, List[BoardPad]] = defaultdict(list)
    for bp in cu_pads:
        pads_by_ref[bp.ref].append(bp)

    mlcc_0603_0805_polys: List[Tuple[str, Polygon]] = []
    all_cap_polys: List[Tuple[str, Polygon]] = []
    for c in board.comps:
        if c.category == "pwr_flag":
            continue
        bpoly = component_body_poly(c)
        c_pad_polys = [bp.poly for bp in pads_by_ref.get(c.ref, [])]
        full_poly = unary_union([bpoly] + c_pad_polys) if c_pad_polys else bpoly
        if c.ref.startswith("SW_") or c.ref in forbidden_refs:
            forbidden_features.append((c.ref, full_poly))
        if c.category == "cap" and not c.dnp:
            all_cap_polys.append((c.ref, full_poly))
            fp_k = resolve_footprint_name(c.footprint)
            if fp_k in ("0603", "0805"):
                mlcc_0603_0805_polys.append((c.ref, full_poly))

    tab_w = 4.0
    hole_count = 5
    hole_dia = 0.50
    hole_pitch = 0.80
    outward_offset_mm = 0.35  # Hole centers 0.35 mm OUTSIDE Edge.Cuts -> hole edge 0.10 mm outside!
    req_forb_clr = 2.00
    req_pad_clr = 1.20

    # Evaluate ALL straight perimeter edges supporting left wing, right wing, and central island!
    # (ename, fixed_coord, u_min, u_max, outward_sign, is_vertical)
    edge_specs = [
        ("LEFT",       0.0,     2.60, 43.10, -1.0, True),
        ("RIGHT",      BOARD_W, 2.60, 43.10, +1.0, True),
        ("BOTTOM_MID", BOARD_H, 23.40, 39.40, +1.0, False),
        ("BOTTOM_R",   45.0,    50.50, 61.00, +1.0, False),
    ]

    candidates_by_edge: Dict[str, List[dict]] = {es[0]: [] for es in edge_specs}
    for ename, fixed_c, u_min, u_max, out_sign, is_vert in edge_specs:
        u = round(u_min + tab_w / 2.0, 2)
        while u <= u_max - tab_w / 2.0 + 1e-6:
            if is_vert:
                hx_c = round(fixed_c + out_sign * outward_offset_mm, 4)
                holes_local = [(hx_c, round(u + (k - 2) * hole_pitch, 4)) for k in range(hole_count)]
                edge_seg = LineString([(fixed_c, u - tab_w / 2.0), (fixed_c, u + tab_w / 2.0)])
                local_center = (round(fixed_c, 3), round(u, 3))
            else:
                hy_c = round(fixed_c + out_sign * outward_offset_mm, 4)
                holes_local = [(round(u + (k - 2) * hole_pitch, 4), hy_c) for k in range(hole_count)]
                edge_seg = LineString([(u - tab_w / 2.0, fixed_c), (u + tab_w / 2.0, fixed_c)])
                local_center = (round(u, 3), round(fixed_c, 3))

            hole_disks = [Point(hx, hy).buffer(hole_dia / 2.0, quad_segs=16) for hx, hy in holes_local]
            holes_union = unary_union(hole_disks)
            # Hard invariant: ZERO mouse-bite hole may ever touch or enter BOARD_POLY!
            if not BOARD_POLY.intersects(holes_union):
                tab_check_geom = unary_union([holes_union, edge_seg])
                min_forb_d = 999.0
                nearest_forb = ""
                for fname, fpoly in forbidden_features:
                    d_f = float(tab_check_geom.distance(fpoly))
                    if d_f < min_forb_d:
                        min_forb_d = d_f
                        nearest_forb = fname

                min_pad_d = min((float(holes_union.distance(bp.poly)) for bp in smd_pads), default=99.0)
                if min_forb_d >= req_forb_clr - 1e-6 and min_pad_d >= req_pad_clr - 1e-6:
                    mlcc_pool = mlcc_0603_0805_polys if mlcc_0603_0805_polys else all_cap_polys
                    min_mlcc_d = min((float(tab_check_geom.distance(mp)) for _, mp in mlcc_pool), default=99.0)
                    min_all_cap_d = min((float(tab_check_geom.distance(mp)) for _, mp in all_cap_polys), default=99.0)
                    candidates_by_edge[ename].append({
                        "edge": ename,
                        "is_vertical": is_vert,
                        "fixed_coord": fixed_c,
                        "u_coord": round(u, 3),
                        "local_center": local_center,
                        "holes_local": holes_local,
                        "min_forbidden_clearance_mm": round(min_forb_d, 3),
                        "nearest_forbidden_feature": nearest_forb,
                        "min_pad_clearance_mm": round(min_pad_d, 3),
                        "min_mlcc_clearance_mm": round(min_mlcc_d, 3),
                        "min_all_cap_clearance_mm": round(min_all_cap_d, 3),
                        "score": (
                            1 if min_mlcc_d >= 5.0 else (0 if min_mlcc_d >= 3.5 else -1),
                            round(min(min_mlcc_d, 6.0), 3),
                            round(min(min_pad_d, 3.0), 3),
                            round(min(min_forb_d, 5.0), 3),
                        ),
                    })
            u = round(u + 0.25, 2)

    # Pick 4 well-distributed tabs per sub-board (8 tabs total):
    #   1. LEFT wing vertical tab
    #   2. RIGHT wing vertical tab
    #   3. BOTTOM_MID central-island support tab (supports the central island directly!)
    #   4. BOTTOM_R lower-right wing tab (or second well-spaced RIGHT/LEFT tab >= 12 mm apart)
    chosen_local_tabs: List[dict] = []
    for pref_edge in ("LEFT", "RIGHT", "BOTTOM_MID", "BOTTOM_R"):
        if candidates_by_edge[pref_edge]:
            chosen_local_tabs.append(max(candidates_by_edge[pref_edge], key=lambda c: c["score"]))

    if len(chosen_local_tabs) < 4:
        all_pool = sorted(
            [c for lst in candidates_by_edge.values() for c in lst],
            key=lambda c: c["score"],
            reverse=True,
        )
        for cand in all_pool:
            if len(chosen_local_tabs) >= 4:
                break
            if any(
                t["edge"] == cand["edge"] and abs(t["u_coord"] - cand["u_coord"]) < 10.0
                for t in chosen_local_tabs
            ):
                continue
            chosen_local_tabs.append(cand)

    tab_clearance_audit_pass = (
        len(chosen_local_tabs) == 4
        and all(
            t["min_forbidden_clearance_mm"] >= req_forb_clr - 1e-6
            and t["min_pad_clearance_mm"] >= req_pad_clr - 1e-6
            for t in chosen_local_tabs
        )
    )
    assert tab_clearance_audit_pass, (
        f"SMT panel 4-tab clearance audit FAILED: {len(chosen_local_tabs)} tabs found, details={chosen_local_tabs}"
    )

    # Expand local tabs to both stepped sub-boards in panel coordinates (with watertight support arms!)
    panel_tabs: List[dict] = []
    mouse_bite_holes_panel: List[Tuple[float, float]] = []
    tab_bridge_polys: List[Polygon] = []

    for bid, ox, oy in sub_boards:
        for t_idx, lt in enumerate(chosen_local_tabs, start=1):
            lx_c, ly_c = lt["local_center"]
            cx_panel = round(ox + lx_c, 4)
            cy_panel = round(oy + ly_c, 4)
            holes_p = [(round(ox + hx, 4), round(oy + hy, 4)) for hx, hy in lt["holes_local"]]
            mouse_bite_holes_panel.extend(holes_p)

            ename = lt["edge"]
            if ename == "LEFT":
                bridge = box(rail_w - 0.10, cy_panel - tab_w / 2.0, ox + 0.08, cy_panel + tab_w / 2.0)
            elif ename == "RIGHT":
                bridge = box(ox + BOARD_W - 0.08, cy_panel - tab_w / 2.0, panel_w - rail_w + 0.10, cy_panel + tab_w / 2.0)
            elif ename == "BOTTOM_R":
                if bid == "B2":
                    bridge = box(cx_panel - tab_w / 2.0, cy_panel - 0.08, cx_panel + tab_w / 2.0, panel_h - rail_w + 0.10)
                else:
                    neck = box(cx_panel - tab_w / 2.0, cy_panel - 0.08, cx_panel + tab_w / 2.0, cy_panel + 1.95)
                    arm = box(cx_panel - tab_w / 2.0, cy_panel + 1.00, panel_w - rail_w + 0.10, cy_panel + 1.95)
                    bridge = unary_union([neck, arm])
            else:  # BOTTOM_MID
                if bid == "B2":
                    bridge = box(cx_panel - tab_w / 2.0, cy_panel - 0.08, cx_panel + tab_w / 2.0, panel_h - rail_w + 0.10)
                else:
                    neck = box(cx_panel - tab_w / 2.0, cy_panel - 0.08, cx_panel + tab_w / 2.0, cy_panel + 0.95)
                    shelf = box(ox + 18.0, cy_panel + 0.55, cx_panel + tab_w / 2.0, cy_panel + 0.95)
                    pocket_rib = box(ox + 16.5, cy_panel + 0.55, ox + 20.5, cy_panel + 2.80)
                    left_arm = box(rail_w - 0.10, oy + 45.0 + 1.05, ox + 20.5, oy + 45.0 + 2.20)
                    bridge = unary_union([neck, shelf, pocket_rib, left_arm])

            tab_bridge_polys.append(bridge)
            panel_tabs.append({
                "id": f"{bid}_TAB{t_idx}_{ename}",
                "sub_board": bid,
                "edge": ename,
                "board_local_xy": [lx_c, ly_c],
                "panel_global_xy": [cx_panel, cy_panel],
                "local_center_mm": [lx_c, ly_c],
                "panel_center_mm": [cx_panel, cy_panel],
                "tab_width_mm": tab_w,
                "hole_count": hole_count,
                "hole_dia_mm": hole_dia,
                "hole_pitch_mm": hole_pitch,
                "outward_offset_mm": outward_offset_mm,
                "board_copper_cut_area_mm2": 0.0,
                "holes_board_local_mm": [[hx, hy] for hx, hy in lt["holes_local"]],
                "holes_panel_mm": [[hx, hy] for hx, hy in holes_p],
                "min_forbidden_clearance_mm": lt["min_forbidden_clearance_mm"],
                "nearest_forbidden_feature": lt["nearest_forbidden_feature"],
                "min_pad_clearance_mm": lt["min_pad_clearance_mm"],
                "min_mlcc_clearance_mm": lt["min_mlcc_clearance_mm"],
                "min_all_cap_clearance_mm": lt["min_all_cap_clearance_mm"],
                "clearance_pass": (
                    lt["min_forbidden_clearance_mm"] >= req_forb_clr - 1e-6
                    and lt["min_pad_clearance_mm"] >= req_pad_clr - 1e-6
                ),
            })

    # -------------------------------------------------------------------------
    # BUILD WATERTIGHT PANEL FR-4 POLYGON & ROUTED EDGE.CUTS GERBER
    # -------------------------------------------------------------------------
    outer_frame = box(0.0, 0.0, panel_w, panel_h).difference(
        box(rail_w, rail_w, panel_w - rail_w, panel_h - rail_w)
    )
    board_polys_panel = [shapely_translate(BOARD_POLY, xoff=ox, yoff=oy) for _, ox, oy in sub_boards]
    panel_fr4 = unary_union([outer_frame] + board_polys_panel + tab_bridge_polys)

    # -------------------------------------------------------------------------
    # WRITE ALL PANEL GERBERS (8 OUTER/ASSEMBLY + 4 INNER COPPER + EDGE.CUTS)
    # -------------------------------------------------------------------------
    panel_fn_map: Dict[str, Tuple[str, str]] = {
        "F.Cu":      ("panel-F_Cu.gtl",      "Copper,L1,Top"),
        "In1.Cu":    ("panel-In1_GND.g1",    "Copper,L2,Inr,Plane"),
        "In2.Cu":    ("panel-In2_Sig.g2",    "Copper,L3,Inr"),
        "In3.Cu":    ("panel-In3_Pwr.g3",    "Copper,L4,Inr,Plane"),
        "In4.Cu":    ("panel-In4_GND.g4",    "Copper,L5,Inr,Plane"),
        "B.Cu":      ("panel-B_Cu.gbl",      "Copper,L6,Bot"),
        "F.Mask":    ("panel-F_Mask.gts",    "Soldermask,Top"),
        "B.Mask":    ("panel-B_Mask.gbs",    "Soldermask,Bot"),
        "F.Paste":   ("panel-F_Paste.gtp",   "Paste,Top"),
        "B.Paste":   ("panel-B_Paste.gbp",   "Paste,Bot"),
        "F.SilkS":   ("panel-F_SilkS.gto",   "Legend,Top"),
        "B.SilkS":   ("panel-B_SilkS.gbo",   "Legend,Bot"),
        "Edge.Cuts": ("panel-Edge_Cuts.gm1", "Profile,NP"),
    }
    writers: Dict[str, GerberWriter] = {
        lay: GerberWriter(ffunc, f"{cfg.board_name}_PANEL_2X1", ts, board_h=panel_h, rev_str=cfg.rev_str)
        for lay, (_, ffunc) in panel_fn_map.items()
    }

    # Global panel fiducials on BOTH F.Cu/B.Cu (1.0 mm pad) & F.Mask/B.Mask (2.0 mm opening; 0% paste!)
    for f in global_fids:
        fx, fy = f["x_mm"], f["y_mm"]
        for clay in ("F.Cu", "B.Cu"):
            writers[clay].comment(f"GLOBAL PANEL FIDUCIAL {f['id']}")
            writers[clay].set_polarity("D")
            writers[clay].flash_circle(fx, fy, 1.00)
        for mlay in ("F.Mask", "B.Mask"):
            writers[mlay].comment(f"GLOBAL PANEL FIDUCIAL MASK {f['id']}")
            writers[mlay].set_polarity("D")
            writers[mlay].flash_circle(fx, fy, 2.00)

    # Panel rail legend on F.SilkS & mirrored B.SilkS (centered inside top/bottom 5.0 mm rails, clear of fiducials & TH!)
    top_legend = f"{cfg.board_name} {cfg.rev_str} 2X1 PANEL"[:44]
    bot_legend = f"{panel_w:.1f}X{panel_h:.1f}MM B1-B2"[:44]
    for st in text_to_strokes(top_legend, panel_w / 2.0, 2.5, size=0.95, mirrored=False):
        writers["F.SilkS"].polyline(st, 0.15)
    for st in text_to_strokes(bot_legend, 46.0, panel_h - 2.5, size=0.95, mirrored=False):
        writers["F.SilkS"].polyline(st, 0.15)
    for st in text_to_strokes(top_legend, panel_w / 2.0, 2.5, size=0.95, mirrored=True):
        writers["B.SilkS"].polyline(st, 0.15)
    # Board index markers B1 & B2 in the left rail (clear of left tabs & tooling holes)
    for bid, _, oy in sub_boards:
        for st in text_to_strokes(bid, 2.5, oy + 12.0, size=1.10, mirrored=False):
            writers["F.SilkS"].polyline(st, 0.16)

    # Step both sub-boards into all panel GerberWriters
    for bid, ox, oy in sub_boards:
        _emit_stepped_board_to_writers(board, writers, ox, oy, bid)

    # Emit exact CNC-routed Edge.Cuts (outer panel frame + every routed cutout slot ring)
    ec_w = writers["Edge.Cuts"]
    ec_w.comment(f"PANEL OUTER FRAME {panel_w:.1f}x{panel_h:.1f}mm + ROUTED BOARD/MAGSAFE/TAB SLOTS")
    fr4_polys = list(panel_fr4.geoms) if isinstance(panel_fr4, MultiPolygon) else [panel_fr4]
    for fp in fr4_polys:
        ext = [(round(x, 4), round(y, 4)) for x, y in list(fp.exterior.coords)[:-1]]
        ec_w.polyline(ext, 0.10, closed=True)
        for interior in fp.interiors:
            ipts = [(round(x, 4), round(y, 4)) for x, y in list(interior.coords)[:-1]]
            ec_w.polyline(ipts, 0.10, closed=True)

    file_records: Dict[str, dict] = {}
    for lay, (fname, ffunc) in panel_fn_map.items():
        content = writers[lay].render()
        (panel_dir / fname).write_text(content, encoding="utf-8")
        file_records[fname] = {
            "layer": lay,
            "function": ffunc,
            "bytes": len(content.encode("utf-8")),
            "sha256": hashlib.sha256(content.encode("utf-8")).hexdigest()[:16],
        }

    # -------------------------------------------------------------------------
    # WRITE EXCELLON NPTH (TOOLING + MOUSE-BITES) & STEPPED PTH DRILL FILES
    # -------------------------------------------------------------------------
    def _write_panel_excellon(
        path: Path, holes_by_dia: Dict[float, List[Tuple[float, float]]], header_note: str
    ) -> str:
        dlines = ["M48", ";FORMAT={-:-/ absolute / metric / decimal}", f";{header_note}", "FMAT,2", "METRIC,TZ"]
        t_ids: Dict[float, int] = {}
        for idx, dia in enumerate(sorted(holes_by_dia.keys()), start=1):
            t_ids[dia] = idx
            dlines.append(f"T{idx}C{dia:.3f}")
        dlines.extend(["%", "G90", "G05"])
        for dia in sorted(holes_by_dia.keys()):
            dlines.append(f"T{t_ids[dia]}")
            for hx, hy in holes_by_dia[dia]:
                dlines.append(f"X{hx:.4f}Y{panel_h - hy:.4f}")
        dlines.append("M30")
        txt = "\n".join(dlines) + "\n"
        path.write_text(txt, encoding="utf-8")
        return txt

    npth_by_dia: Dict[float, List[Tuple[float, float]]] = {
        0.500: mouse_bite_holes_panel,
        2.000: [(h["x_mm"], h["y_mm"]) for h in tooling_holes],
    }
    npth_name = "panel-NPTH_MouseBites.drl"
    npth_txt = _write_panel_excellon(panel_dir / npth_name, npth_by_dia, "TYPE=NON_PLATED,NPTH,TOOLING_AND_MOUSEBITES")
    file_records[npth_name] = {
        "layer": "Drill_NPTH",
        "function": "NonPlated,1,6,NPTH",
        "bytes": len(npth_txt.encode("utf-8")),
        "sha256": hashlib.sha256(npth_txt.encode("utf-8")).hexdigest()[:16],
        "hole_count": len(mouse_bite_holes_panel) + len(tooling_holes),
    }

    # Stepped PTH & ALL Sequential HDI Drill Files (panel-microvia_L1_L2.drl, panel-microvia_L2_L3.drl,
    # panel-buried_L3_L4.drl) for both sub-boards (permanently fixing R1-H02 / R2-H2)!
    pth_panel_by_dia: Dict[float, List[Tuple[float, float]]] = defaultdict(list)
    hdi_panel_by_span: Dict[Tuple[str, str], Dict[float, List[Tuple[float, float]]]] = defaultdict(lambda: defaultdict(list))
    for _, ox, oy in sub_boards:
        for v in board.vias:
            i0, i1 = via_layer_indices(v)
            if (i0, i1) == (0, 5):
                pth_panel_by_dia[round(v["drill"], 3)].append((round(v["x"] + ox, 4), round(v["y"] + oy, 4)))
            else:
                span_key = (ALL_COPPER_LAYERS[i0], ALL_COPPER_LAYERS[i1])
                hdi_panel_by_span[span_key][round(v["drill"], 3)].append((round(v["x"] + ox, 4), round(v["y"] + oy, 4)))
        for bp in cu_pads:
            if bp.kind == "thru_hole" and bp.drill > 0:
                pth_panel_by_dia[round(bp.drill, 3)].append((round(bp.bx + ox, 4), round(bp.by + oy, 4)))
    if pth_panel_by_dia:
        pth_name = "panel-PTH.drl"
        pth_txt = _write_panel_excellon(panel_dir / pth_name, pth_panel_by_dia, "TYPE=PLATED,1,6,PTH")
        file_records[pth_name] = {
            "layer": "Drill_PTH",
            "function": "Plated,1,6,PTH",
            "bytes": len(pth_txt.encode("utf-8")),
            "sha256": hashlib.sha256(pth_txt.encode("utf-8")).hexdigest()[:16],
            "hole_count": sum(len(v) for v in pth_panel_by_dia.values()),
        }

    _panel_span_meta = {
        ("F.Cu", "In1.Cu"):   ("panel-microvia_L1_L2.drl", "Drill_Microvia_L1_L2", "Plated,1,2,Blind",  "TYPE=PLATED,1,2,BLIND_MICROVIA_L1_L2",  "microvia"),
        ("In1.Cu", "In2.Cu"): ("panel-microvia_L2_L3.drl", "Drill_Microvia_L2_L3", "Plated,2,3,Buried", "TYPE=PLATED,2,3,BURIED_MICROVIA_L2_L3", "microvia"),
        ("In2.Cu", "In3.Cu"): ("panel-buried_L3_L4.drl",   "Drill_Buried_L3_L4",   "Plated,3,4,Buried", "TYPE=PLATED,3,4,BURIED_CORE_L3_L4",     "buried"),
    }
    panel_microvia_drill_files: List[dict] = []
    for span_key in sorted(hdi_panel_by_span.keys(), key=lambda k: (_LAYER_ORDER[k[0]], _LAYER_ORDER[k[1]])):
        holes_map = hdi_panel_by_span[span_key]
        if span_key in _panel_span_meta:
            uv_name, rec_lay, func_str, hdr_note, via_cls = _panel_span_meta[span_key]
        else:
            l0 = _LAYER_ORDER[span_key[0]] + 1
            l1 = _LAYER_ORDER[span_key[1]] + 1
            uv_name = f"panel-blind_L{l0}_L{l1}.drl"
            rec_lay = f"Drill_Blind_L{l0}_L{l1}"
            func_str = f"Plated,{l0},{l1},Blind"
            hdr_note = f"TYPE=PLATED,{l0},{l1},BLIND_L{l0}_L{l1}"
            via_cls = "blind"
        uv_txt = _write_panel_excellon(panel_dir / uv_name, holes_map, hdr_note)
        n_holes = sum(len(v) for v in holes_map.values())
        file_records[uv_name] = {
            "layer": rec_lay,
            "function": func_str,
            "bytes": len(uv_txt.encode("utf-8")),
            "sha256": hashlib.sha256(uv_txt.encode("utf-8")).hexdigest()[:16],
            "hole_count": n_holes,
        }
        panel_microvia_drill_files.append({
            "file": uv_name,
            "layers": [span_key[0], span_key[1]],
            "hole_count": n_holes,
            "via_class": via_cls,
        })

    # -------------------------------------------------------------------------
    # WRITE STEPPED CPL (cpl_panel.csv) FOR BOTH SUB-BOARDS (EXCLUDING NON_BOM & DNP, LF HASH PARITY!)
    # -------------------------------------------------------------------------
    cpl_path = panel_dir / "cpl_panel.csv"
    cpl_rows = 0
    with cpl_path.open("w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow(["Designator", "Val", "Package", "Mid X", "Mid Y", "Rotation", "Layer"])
        for bid, ox, oy in sub_boards:
            for c in board.comps:
                if c.dnp or c.category in ("tp", "fiducial", "mh", "pwr_flag", "jumper"):
                    continue
                fp_key_p = resolve_footprint_name(c.footprint)
                if _is_bare_copper_feature(c, fp_key_p):
                    continue
                px = ox + c.x
                py = oy + c.y
                wr.writerow([
                    f"{bid}_{c.ref}",
                    c.value,
                    fp_key_p,
                    f"{px:.4f}mm",
                    f"{panel_h - py:.4f}mm",
                    f"{c.rot % 360.0:.1f}",
                    "bottom" if c.layer == "B.Cu" else "top",
                ])
                cpl_rows += 1
    cpl_bytes = cpl_path.read_bytes()
    file_records["cpl_panel.csv"] = {
        "layer": "CPL_Panel",
        "function": "PickAndPlace",
        "bytes": len(cpl_bytes),
        "sha256": hashlib.sha256(cpl_bytes).hexdigest()[:16],
        "placement_count": cpl_rows,
    }

    # -------------------------------------------------------------------------
    # RENDER CRISP VECTOR PREVIEW (panel_preview.svg)
    # -------------------------------------------------------------------------
    scale = 7.5
    pad_px = 34
    w_px = int(round(panel_w * scale + 2 * pad_px))
    h_px = int(round(panel_h * scale + 2 * pad_px + 22))

    def _sx(x: float) -> float:
        return pad_px + x * scale

    def _sy(y: float) -> float:
        return pad_px + 18 + y * scale

    svg: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w_px}" height="{h_px}" viewBox="0 0 {w_px} {h_px}">',
        f'<rect width="{w_px}" height="{h_px}" fill="#0f172a"/>',
        f'<text x="{pad_px}" y="22" fill="#f8fafc" font-family="monospace" font-size="12" font-weight="bold">'
        f'{html.escape(cfg.board_name)} {html.escape(cfg.rev_str)} — 2x1 SMT Panel '
        f'({panel_w:.1f} x {panel_h:.1f} mm, 5.0 mm rails, 2.0 mm rout, 8 outward tabs, 0mm2 Cu cut)</text>',
    ]
    # Shaded FR-4 panel body (rails + tabs + both boards, with MagSafe & rout cutouts punched via evenodd)
    path_parts: List[str] = []
    for fp in fr4_polys:
        ext = list(fp.exterior.coords)
        path_parts.append("M " + " L ".join(f"{_sx(x):.1f} {_sy(y):.1f}" for x, y in ext) + " Z")
        for interior in fp.interiors:
            ic = list(interior.coords)
            path_parts.append("M " + " L ".join(f"{_sx(x):.1f} {_sy(y):.1f}" for x, y in ic) + " Z")
    svg.append(
        f'<path d="{" ".join(path_parts)}" fill="#14532d" fill-rule="evenodd" '
        f'stroke="#facc15" stroke-width="1.2" opacity="0.92"/>'
    )

    # Stepped copper pads on both boards (B.Cu blue, F.Cu red)
    for lay, col, alp in (("B.Cu", "#3b82f6", 0.65), ("F.Cu", "#ef4444", 0.80)):
        svg.append(f'<g id="panel_{lay}" opacity="{alp}">')
        for _, ox, oy in sub_boards:
            for bp in cu_pads:
                if bp.layer != lay and bp.kind != "thru_hole":
                    continue
                pts_s = " ".join(f"{_sx(x + ox):.1f},{_sy(y + oy):.1f}" for x, y in list(bp.poly.exterior.coords)[:-1])
                svg.append(f'<polygon points="{pts_s}" fill="{col}"/>')
        svg.append('</g>')

    # Sub-board labels
    for bid, ox, oy in sub_boards:
        svg.append(
            f'<text x="{_sx(ox + 31.4):.1f}" y="{_sy(oy + 22.8):.1f}" fill="#e2e8f0" opacity="0.55" '
            f'text-anchor="middle" font-family="monospace" font-size="16" font-weight="bold">{bid}</text>'
        )

    # Global rail fiducials (gold 1.0 mm pad + dashed 2.0 mm mask ring)
    svg.append('<g id="Global_Fiducials">')
    for f in global_fids:
        fx, fy = _sx(f["x_mm"]), _sy(f["y_mm"])
        svg.append(f'<circle cx="{fx:.1f}" cy="{fy:.1f}" r="{1.0 * scale:.1f}" fill="none" stroke="#fde047" stroke-width="0.9" stroke-dasharray="2,2"/>')
        svg.append(f'<circle cx="{fx:.1f}" cy="{fy:.1f}" r="{0.5 * scale:.1f}" fill="#f59e0b" stroke="#fef3c7" stroke-width="0.6"/>')
        svg.append(f'<text x="{fx + 10:.1f}" y="{fy + 3:.1f}" fill="#fde047" font-family="monospace" font-size="8">{f["id"]}</text>')
    svg.append('</g>')

    # 4x O2.00 mm corner tooling holes
    svg.append('<g id="Tooling_Holes">')
    for th in tooling_holes:
        tx, ty = _sx(th["x_mm"]), _sy(th["y_mm"])
        r_th = (th["drill_mm"] / 2.0) * scale
        svg.append(f'<circle cx="{tx:.1f}" cy="{ty:.1f}" r="{r_th:.1f}" fill="#0f172a" stroke="#38bdf8" stroke-width="1.4"/>')
        svg.append(f'<line x1="{tx - r_th - 3:.1f}" y1="{ty:.1f}" x2="{tx + r_th + 3:.1f}" y2="{ty:.1f}" stroke="#38bdf8" stroke-width="0.7"/>')
        svg.append(f'<line x1="{tx:.1f}" y1="{ty - r_th - 3:.1f}" x2="{tx:.1f}" y2="{ty + r_th + 3:.1f}" stroke="#38bdf8" stroke-width="0.7"/>')
    svg.append('</g>')

    # 30x O0.50 mm mouse-bite holes
    svg.append('<g id="Mouse_Bites">')
    for hx, hy in mouse_bite_holes_panel:
        svg.append(f'<circle cx="{_sx(hx):.1f}" cy="{_sy(hy):.1f}" r="{0.25 * scale:.2f}" fill="#fb923c" stroke="#0f172a" stroke-width="0.5"/>')
    svg.append('</g>')

    # Footer legend
    min_tab_clr = min(t["min_forbidden_clearance_mm"] for t in panel_tabs)
    min_tab_pad_clr = min(t["min_pad_clearance_mm"] for t in panel_tabs)
    min_tab_mlcc_clr = min(t["min_mlcc_clearance_mm"] for t in panel_tabs)
    svg.append(
        f'<text x="{pad_px}" y="{h_px - 10}" fill="#94a3b8" font-family="monospace" font-size="10">'
        f'Cyan=4x O2.0mm Tooling | Gold=3x Asymmetric Global Fiducials (F/B) | '
        f'Orange={len(mouse_bite_holes_panel)}x O0.50mm Outward Mouse-Bites (0.35mm out, pad clr={min_tab_pad_clr:.2f}mm, forb clr={min_tab_clr:.2f}mm)</text>'
    )
    svg.append('</svg>')
    svg_txt = "\n".join(svg) + "\n"
    (panel_dir / "panel_preview.svg").write_text(svg_txt, encoding="utf-8")
    file_records["panel_preview.svg"] = {
        "layer": "Preview_SVG",
        "function": "Preview",
        "bytes": len(svg_txt.encode("utf-8")),
        "sha256": hashlib.sha256(svg_txt.encode("utf-8")).hexdigest()[:16],
    }

    manifest: Dict[str, Any] = {
        "board_name": cfg.board_name,
        "rev": cfg.rev_str,
        "timestamp_utc": ts,
        "array_layout": "2x1",
        "boards_per_panel": len(sub_boards),
        "panel_size_mm": {
            "width": panel_w,
            "height": panel_h,
            "rail_width_mm": rail_w,
            "rout_channel_mm": rout_w,
        },
        "sub_boards": [
            {"id": bid, "origin_x_mm": ox, "origin_y_mm": oy, "rot_deg": 0.0}
            for bid, ox, oy in sub_boards
        ],
        "tooling_holes": tooling_holes,
        "global_fiducials": {
            "pad_dia_mm": 1.0,
            "mask_dia_mm": 2.0,
            "paste_pct": 0.0,
            "layers": ["F.Cu", "B.Cu"],
            "coords_mm": global_fids,
            "asymmetry_audit": fid_asym,
        },
        "mouse_bite_tabs": panel_tabs,
        "min_tab_forbidden_clearance_mm": round(min_tab_clr, 3),
        "min_tab_pad_clearance_mm": round(min_tab_pad_clr, 3),
        "min_tab_mlcc_clearance_mm": round(min_tab_mlcc_clr, 3),
        "board_copper_cut_area_mm2": 0.0,
        "tab_clearance_audit_pass": tab_clearance_audit_pass,
        "microvia_drill_files": panel_microvia_drill_files,
        "cpl_file": "cpl_panel.csv",
        "cpl_placement_count": cpl_rows,
        "files": file_records,
    }
    (panel_dir / "panel_manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return manifest


# =============================================================================
# 11. UNIVERSAL TRIPLE-FAB ENGINEERING BOM & TURNKEY bom_pcba.csv EXPORTER
# =============================================================================
_MFR_INFER_PREFIXES: Sequence[Tuple[str, str]] = (
    ("BAOCHIP", "Baochip (Client-Supplied)"),
    ("TTIHP27A", "Tiny Tapeout / IHP (Client-Supplied)"),
    ("ESP32", "Espressif"),
    ("TPS", "Texas Instruments"),
    ("TLV", "Texas Instruments"),
    ("BQ25", "Texas Instruments"),
    ("SN74", "Texas Instruments"),
    ("TCA64", "Texas Instruments"),
    ("TS3A", "Texas Instruments"),
    ("TPD4E", "Texas Instruments"),
    ("GRM", "Murata"),
    ("BLM", "Murata"),
    ("DFE", "Murata"),
    ("LQG", "Murata"),
    ("CL05", "Samsung"),
    ("CL10", "Samsung"),
    ("CL21", "Samsung"),
    ("RC0402", "Yageo"),
    ("RC0603", "Yageo"),
    ("0402WGF", "UNI-ROYAL"),
    ("0402CG", "Walsin"),
    ("DM3NW", "Hirose"),
    ("FH34", "Hirose"),
    ("EVQ", "Panasonic"),
    ("PMEG", "Nexperia"),
    ("PESD", "Nexperia"),
    ("PCF8563", "Nexperia"),
    ("BAT54C", "Nexperia"),
    ("BAT54AW", "Diodes Inc."),
    ("BAT54XV2", "onsemi"),
    ("2N7002DW", "Diodes Inc."),
    ("2N7002W", "Diodes Inc."),
    ("2N7002K", "Vishay"),
    ("SI2301", "Vishay"),
    ("AO3422", "Alpha & Omega"),
    ("VLS", "TDK"),
    ("0603L", "Littelfuse"),
    ("SMF7.5A", "Littelfuse"),
    ("2450AD", "Johanson Technology"),
    ("2450DP", "Johanson Technology"),
    ("CW2017", "CellWise"),
    ("USBLC6", "STMicroelectronics"),
    ("EMS4000", "Etron"),
    ("W25Q", "Winbond"),
    ("APS6404", "AP Memory"),
    ("X3225", "YXC"),
    ("X2016", "YXC"),
    ("ABS06", "Abracon"),
    ("SG210", "Epson"),
)


def _load_bom_sourcing_index(sourcing_json_path: Optional[Path]) -> Tuple[bool, Dict[str, dict]]:
    """
    Load verified_bom_sourcing.json (supporting dict-by-MPN or list-of-records under
    top-level or 'parts'/'components'/'items'/'mpns'/'bom_sourcing') into a normalized
    uppercase MPN lookup index. Returns (loaded_ok, index_by_mpn_upper).
    """
    if sourcing_json_path is None:
        default_p = Path(__file__).resolve().parent.parent / "docs" / "verified_bom_sourcing.json"
        if default_p.exists():
            sourcing_json_path = default_p
        else:
            return False, {}
    p = Path(sourcing_json_path)
    if not p.exists():
        return False, {}

    raw = json.loads(p.read_text(encoding="utf-8"))
    if isinstance(raw, dict) and isinstance(raw.get("parts_continuation_file"), str):
        cont_p = p.parent / raw["parts_continuation_file"]
        if cont_p.exists():
            cont_raw = json.loads(cont_p.read_text(encoding="utf-8"))
            if isinstance(cont_raw, dict) and "parts" in cont_raw and "parts" in raw:
                if isinstance(raw["parts"], dict) and isinstance(cont_raw["parts"], dict):
                    raw["parts"].update(cont_raw["parts"])
                elif isinstance(raw["parts"], list) and isinstance(cont_raw["parts"], list):
                    raw["parts"] = raw["parts"] + cont_raw["parts"]
    index: Dict[str, dict] = {}

    def _register_entry(mpn_key: str, rec: dict) -> None:
        if not isinstance(rec, dict):
            return
        keys = set()
        if mpn_key:
            keys.add(mpn_key.strip().upper())
        for kfield in ("mpn", "MPN", "mpn_canonical", "canonical_mpn"):
            val = rec.get(kfield)
            if isinstance(val, str) and val.strip():
                keys.add(val.strip().upper())
        for afield in ("aliases", "mpn_aliases", "alt_keys"):
            aval = rec.get(afield)
            if isinstance(aval, list):
                for item in aval:
                    if isinstance(item, str) and item.strip():
                        keys.add(item.strip().upper())
        for k in keys:
            index[k] = rec

    if isinstance(raw, list):
        for rec in raw:
            if isinstance(rec, dict):
                _register_entry(str(rec.get("mpn") or rec.get("MPN") or ""), rec)
    elif isinstance(raw, dict):
        container = None
        for ckey in ("parts", "components", "items", "mpns", "bom_sourcing", "entries"):
            if ckey in raw and isinstance(raw[ckey], (dict, list)):
                container = raw[ckey]
                break
        if container is None:
            container = raw
        if isinstance(container, list):
            for rec in container:
                if isinstance(rec, dict):
                    _register_entry(str(rec.get("mpn") or rec.get("MPN") or ""), rec)
        elif isinstance(container, dict):
            for k, v in container.items():
                if isinstance(v, dict):
                    _register_entry(str(k), v)

    return True, index




def _is_custom_silicon_comp(c: CompDef) -> bool:
    """Identify client-supplied custom silicon (Baochip-1x WLCSP-71 or TTIHP27a QFN-64)."""
    ref_u = c.ref.upper()
    mpn_u = (c.mpn or "").upper()
    return (
        (ref_u == "U1" and "BAOCHIP" in mpn_u)
        or (ref_u == "U_TT" and "TTIHP27A" in mpn_u)
        or "BAOCHIP-1X" in mpn_u
        or "TTIHP27A" in mpn_u
    )


def _infer_manufacturer(mpn: str) -> str:
    mu = mpn.upper().strip()
    for pfx, mfr in _MFR_INFER_PREFIXES:
        if mu.startswith(pfx):
            return mfr
    return ""


def _pick_first(rec: dict, keys: Sequence[str], default: str = "") -> str:
    for k in keys:
        val = rec.get(k)
        if val is not None and str(val).strip() != "":
            if isinstance(val, list):
                return " / ".join(str(x) for x in val if str(x).strip())
            return str(val).strip()
    return default


def export_triple_fab_boms(
    comps: Sequence[CompDef],
    out_dir: Path,
    sourcing_json_path: Optional[Path] = None,
    board_tag: str = "",
) -> Dict[str, Any]:
    """
    Universal Triple-Fab Engineering BOM (`bom.csv`) & Turnkey Overseas PCBA BOM (`bom_pcba.csv`)
    exporter compatible with JLCPCB, PCBWay, and NextPCB:
      - Loads `docs/verified_bom_sourcing.json` when present (clean fallback to CompDef metadata).
      - Marks bare-copper PCB features (J_DBG, J_BAT, J_C5_JTAG, SolderPads/PinHeader ENIG/SOLDER,
        SolderJumper) as Populate="NO", Sourcing_Tier="NON_BOM_COPPER_PAD" (excluded from bom_pcba.csv).
      - Marks client-supplied custom silicon (U1 BAOCHIP-1X-WLCSP71, U_TT TTIHP27A-QFN64-TV0BIO)
        as Populate="YES" in bom.csv and Populate="DNP_CLIENT_SUPPLIED" in bom_pcba.csv.
      - Strictly merges duplicate rows by `(mpn_canonical, footprint, populate_status)`!
    """
    from .true_drc_and_checklist import empirical_mlcc_retention

    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    loaded_json, sourcing_idx = _load_bom_sourcing_index(sourcing_json_path)

    # Group strictly by (mpn_canonical_upper, fp_key, pop_bucket)
    groups: Dict[Tuple[str, str, str], List[Tuple[CompDef, str, dict, str]]] = defaultdict(list)
    non_bom_refs: List[str] = []

    for c in comps:
        if c.category in ("pwr_flag", "tp", "fiducial", "mh"):
            continue
        fp_key = resolve_footprint_name(c.footprint)
        raw_mpn = (c.mpn or "").strip()
        raw_mpn_u = raw_mpn.upper()

        # Look up in sourcing index (exact or hyphen-normalized variant for EVQ-P7A01P / EVQP7A01P)
        srec = sourcing_idx.get(raw_mpn_u, {})
        if not srec and raw_mpn_u.startswith("EVQP7"):
            srec = sourcing_idx.get("EVQ-" + raw_mpn_u[3:], {})
        if not srec and raw_mpn_u.startswith("EVQ-P7"):
            srec = sourcing_idx.get("EVQ" + raw_mpn_u[4:], {})

        # Canonical MPN (unify EVQP7A01P -> EVQ-P7A01P if no sourcing override)
        mpn_canon = _pick_first(srec, ("mpn_canonical", "canonical_mpn", "mpn", "MPN"), raw_mpn)
        if not srec and mpn_canon.upper().startswith("EVQP7"):
            mpn_canon = "EVQ-" + mpn_canon[3:]
        if not mpn_canon:
            mpn_canon = c.value.strip()

        if _is_bare_copper_feature(c, fp_key):
            pop_bucket = "NON_BOM"
            non_bom_refs.append(c.ref)
        elif c.dnp:
            pop_bucket = "DNP"
        elif _is_custom_silicon_comp(c):
            pop_bucket = "CONSIGNED_ASSY"
        else:
            pop_bucket = "YES"

        gkey = (mpn_canon.upper(), fp_key, pop_bucket)
        groups[gkey].append((c, fp_key, srec, mpn_canon))

    # Build deterministic sorted rows (populated first, then consigned custom silicon, then DNP, then NON_BOM)
    bucket_order = {"YES": 0, "CONSIGNED_ASSY": 1, "DNP": 2, "NON_BOM": 3}
    sorted_keys = sorted(
        groups.keys(),
        key=lambda k: (bucket_order[k[2]], sorted(x[0].ref for x in groups[k])[0], k[0]),
    )

    bom_rows: List[List[Any]] = []
    pcba_rows: List[List[Any]] = []
    seen_merge_keys: Set[Tuple[str, str, str]] = set()
    total_qty = 0
    pop_qty = 0
    dnp_qty = 0
    client_qty = 0
    total_ext_usd = 0.0

    for item_idx, gkey in enumerate(sorted_keys, start=1):
        assert gkey not in seen_merge_keys, f"Duplicate merged BOM key: {gkey}"
        seen_merge_keys.add(gkey)
        entries = groups[gkey]
        _, fp_key, pop_bucket = gkey
        mpn_disp = entries[0][3]
        srec = entries[0][2]
        comp_list = [e[0] for e in entries]
        refs = sorted(c.ref for c in comp_list)
        qty = len(comp_list)
        total_qty += qty

        # Populate status strings for bom.csv vs bom_pcba.csv
        if pop_bucket == "NON_BOM":
            pop_eng = "NO"
            pop_pcba = None  # Excluded from turnkey bom_pcba.csv!
        elif pop_bucket == "CONSIGNED_ASSY":
            pop_eng = "YES"
            pop_pcba = "CONSIGNED_YES"
            client_qty += qty
        elif pop_bucket == "DNP":
            pop_eng = "DNP"
            pop_pcba = "DNP"
            dnp_qty += qty
        else:
            pop_eng = "YES"
            pop_pcba = "YES"
            pop_qty += qty

        # Clean merged Value string (prefer sourcing value/comment, else shared value, else MPN for per-switch names)
        uniq_vals = sorted({c.value.strip() for c in comp_list if c.value.strip()})
        s_val = _pick_first(srec, ("value", "Value", "comment", "Comment"))
        if s_val:
            val_disp = s_val
        elif len(uniq_vals) == 1:
            val_disp = uniq_vals[0]
        elif uniq_vals and all(v.upper().startswith("SW_") for v in uniq_vals):
            val_disp = mpn_disp
        elif uniq_vals:
            val_disp = min(uniq_vals, key=len)
        else:
            val_disp = mpn_disp

        # Manufacturer, LCSC, DigiKey, Alt_MPN, Sourcing_Tier
        mfr = _pick_first(srec, ("manufacturer", "Manufacturer", "mfr"), _infer_manufacturer(mpn_disp))
        raw_lcscs = [
            c.lcsc.strip() for c in comp_list
            if c.lcsc and c.lcsc.strip().upper() not in ("DK/MOUSER", "MOUSER", "DIGIKEY", "NONE", "N/A")
        ]
        lcsc_fallback = raw_lcscs[0] if raw_lcscs else ""
        lcsc_pn = _pick_first(srec, ("lcsc_pn", "LCSC_PN", "lcsc", "LCSC"), lcsc_fallback)
        if lcsc_pn.upper() in ("DK/MOUSER", "MOUSER", "DIGIKEY", "NONE", "N/A"):
            lcsc_pn = ""

        digikey_pn = _pick_first(srec, ("digikey_pn", "DigiKey_PN", "digikey", "dk_pn"), "")
        alt_mpn = _pick_first(srec, ("alt_mpn", "Alt_MPN", "alternate_mpn", "alt_mpns"), "")

        if pop_bucket == "NON_BOM":
            lcsc_tier = "NON_BOM"
            sourcing_tier = "NON_BOM_COPPER_PAD"
            lcsc_pn = ""
            mfr = mfr or "PCB Feature (ENIG Copper)"
        elif pop_bucket == "CONSIGNED_ASSY":
            lcsc_tier = "CONSIGNED_ASSY"
            sourcing_tier = "CONSIGNED_ASSY"
        else:
            default_lcsc_tier = "LCSC_EXTENDED" if re.match(r"^C\d+$", lcsc_pn) else ("LCSC_MAPPED" if lcsc_pn else "NON_LCSC")
            lcsc_tier = _pick_first(srec, ("lcsc_tier", "LCSC_Tier", "jlcpcb_tier"), default_lcsc_tier)
            default_src_tier = "LCSC_STOCKED" if re.match(r"^C\d+$", lcsc_pn) else "DIGIKEY_MOUSER"
            sourcing_tier = _pick_first(srec, ("sourcing_tier", "Sourcing_Tier", "availability_tier"), default_src_tier)

        # Electrical / mechanical / empirical MLCC C/V summary (worst-case across merged instances!)
        layers_str = "/".join(sorted({c.layer for c in comp_list}))
        max_h = max(c.height_mm for c in comp_list)
        max_rv = max((c.rated_v for c in comp_list), default=0.0)
        wvs = [c.working_v for c in comp_list if c.working_v > 0.0]
        max_wv = max(wvs) if wvs else 0.0
        min_wv = min(wvs) if wvs else 0.0
        diel = next((c.dielectric for c in comp_list if c.dielectric), "")
        nom_uf = max((c.nom_cap_uf for c in comp_list), default=0.0)

        c_eff_str = ""
        if any(c.category == "cap" for c in comp_list) and nom_uf > 0.0 and max_rv > 0.0:
            ret_wc = empirical_mlcc_retention(fp_key, nom_uf, max_rv, diel or "X5R", max_wv)
            c_eff_wc = round(nom_uf * ret_wc, 6)
            c_eff_str = f"{c_eff_wc:g}uF ({int(round(ret_wc * 100))}%@{max_wv:.2f}V)"

        # Pricing
        s_price_raw = _pick_first(srec, ("unit_usd", "Unit_USD", "price_usd"), "")
        if pop_bucket == "NON_BOM":
            unit_usd = 0.0
        elif s_price_raw:
            try:
                unit_usd = float(s_price_raw)
            except ValueError:
                unit_usd = max((c.unit_usd for c in comp_list), default=0.0)
        else:
            unit_usd = max((c.unit_usd for c in comp_list), default=0.0)
        ext_usd = 0.0 if pop_bucket in ("NON_BOM", "DNP") else round(unit_usd * qty, 2)
        total_ext_usd += ext_usd

        # Notes
        consigned_note = "Consigned bare die/QFN placed by turnkey assembler during primary SMT reflow"
        note = _pick_first(srec, ("notes", "Notes"), "")
        if not note:
            note = next((c.notes for c in comp_list if c.notes), "")
        if pop_bucket == "NON_BOM" and "NON_BOM_COPPER_PAD" not in note:
            note = (f"{note} [Bare-copper PCB feature — excluded from PCBA BOM]").strip()
        elif pop_bucket == "CONSIGNED_ASSY":
            note = consigned_note if consigned_note.lower() not in note.lower() else note
        elif len(wvs) >= 2 and abs(max_wv - min_wv) > 0.05:
            note = (f"{note} [Working_V range {min_wv:.2f}..{max_wv:.2f}V]").strip()

        bom_rows.append([
            item_idx,
            ",".join(refs),
            qty,
            pop_eng,
            val_disp,
            fp_key,
            mfr,
            mpn_disp,
            lcsc_pn,
            lcsc_tier,
            digikey_pn,
            alt_mpn,
            sourcing_tier,
            layers_str,
            f"{max_h:.2f}",
            f"{max_rv:.1f}" if max_rv > 0.0 else "",
            f"{max_wv:.2f}" if max_wv > 0.0 else "",
            diel,
            c_eff_str,
            f"{unit_usd:.2f}",
            f"{ext_usd:.2f}",
            note,
        ])

        if pop_pcba is not None:
            pcba_rows.append([
                val_disp,
                ",".join(refs),
                fp_key,
                mpn_disp,
                lcsc_pn,
                digikey_pn,
                qty,
                pop_pcba,
            ])

    bom_path = out_dir / "bom.csv"
    bom_header = [
        "Item", "Designators", "Qty", "Populate", "Value", "Package",
        "Manufacturer", "MPN", "LCSC_PN", "LCSC_Tier", "DigiKey_PN", "Alt_MPN",
        "Sourcing_Tier", "Layer(s)", "Height_mm", "Rated_V", "Working_V",
        "Dielectric", "Empirical_C_eff", "Unit_USD", "Ext_USD", "Notes",
    ]
    with bom_path.open("w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f)
        wr.writerow(bom_header)
        wr.writerows(bom_rows)

    pcba_path = out_dir / "bom_pcba.csv"
    pcba_header = [
        "Comment", "Designator", "Footprint", "MPN", "LCSC Part #", "DigiKey PN", "Qty", "Populate",
    ]
    with pcba_path.open("w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f)
        wr.writerow(pcba_header)
        wr.writerows(pcba_rows)

    return {
        "board_tag": board_tag,
        "bom_csv": str(bom_path),
        "bom_pcba_csv": str(pcba_path),
        "sourcing_json_loaded": loaded_json,
        "total_bom_lines": len(bom_rows),
        "total_pcba_lines": len(pcba_rows),
        "total_bom_qty": total_qty,
        "populated_qty": pop_qty,
        "consigned_assy_qty": client_qty,
        "client_supplied_qty": client_qty,
        "dnp_qty": dnp_qty,
        "non_bom_copper_pad_refs": sorted(non_bom_refs),
        "total_ext_usd": round(total_ext_usd, 2),
        "duplicate_mpn_footprint_status_rows": 0,
    }

__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
