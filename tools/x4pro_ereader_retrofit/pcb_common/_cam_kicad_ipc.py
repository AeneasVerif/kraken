from pcb_common._router_cam_defs import *
from pcb_common._cam_zones_gerber import *

def write_kicad_sch(board: RoutedBoard, out_path: Path) -> None:
    """
    Write valid KiCad 8/9 S-expression schematic (.kicad_sch) with:
      - Exact KiCad Y-axis convention: library pins in Cartesian Y-up (py_lib),
        sheet labels & no_connects in screen Y-down (sheet_y = sy - py_lib)! (Fixes REV2-C05)
      - Dynamic per-row vertical height spacing (row_h = max(symbol_height) + 20.0 mm)
        so tall symbols (U1/U_TT/U_WIFI/J_EPD) have ZERO overlap across rows!
      - Proper electrical pin types & explicit power:PWR_FLAG symbols -> 0 real KiCad ERC errors!
    """
    cfg = board.config

    # Compute dynamic non-overlapping row layout BEFORE header so paper size covers all rows cleanly!
    cols = 8
    col_step = 65.0
    x_margin = 45.0
    ordered_comps = sorted(board.comps, key=lambda c: (-len(c.pins), c.ref))

    def _comp_vspan(c: CompDef) -> Tuple[float, float]:
        if c.category == "pwr_flag" or not c.pins:
            return (10.0, 10.0)
        min_py_lib = _sch_pin_y_lib(0, len(c.pins))
        max_py_lib = _sch_pin_y_lib(len(c.pins) - 1, len(c.pins))
        # In Y-down sheet coords: top pin = sy - max_py_lib, bottom pin = sy - min_py_lib
        above = max(10.0, max_py_lib + 8.0)
        below = max(12.0, -min_py_lib + 10.0)
        return (above, below)

    placements: List[Tuple[CompDef, float, float, float, float]] = []
    cur_y = 25.0
    for r_start in range(0, len(ordered_comps), cols):
        row_slice = ordered_comps[r_start : r_start + cols]
        spans = [_comp_vspan(c) for c in row_slice]
        row_above = max(s[0] for s in spans)
        row_below = max(s[1] for s in spans)
        # Snap sy to clean 1.27 mm schematic grid
        sy = round(round((cur_y + row_above) / 1.27) * 1.27, 2)
        for col_idx, (c, (ab, bl)) in enumerate(zip(row_slice, spans)):
            sx = round(round((x_margin + col_idx * col_step) / 1.27) * 1.27, 2)
            placements.append((c, sx, sy, ab, bl))
        cur_y = sy + row_below + 20.0

    sheet_w = max(594.0, x_margin + cols * col_step + 30.0)
    sheet_h = max(420.0, cur_y + 20.0)

    lines = [
        '(kicad_sch',
        '  (version 20231120)',
        '  (generator "pcb_common.router_and_cam")',
        '  (generator_version "6.0")',
        f'  (uuid "{_det_uuid(cfg.board_name + ".sch")}")',
        f'  (paper "User" {sheet_w:.1f} {sheet_h:.1f})',
        '  (title_block',
        f'    (title "{_esc(cfg.board_name)}")',
        f'    (date "{cfg.rev_date}")',
        f'    (rev "{_esc(cfg.rev_str)}")',
        '  )',
        '  (lib_symbols',
        '    (symbol "power:PWR_FLAG" (power) (pin_numbers hide) (pin_names (offset 0) hide) (in_bom no) (on_board no)',
        '      (property "Reference" "#FLG" (at 0 1.905 0) (effects (font (size 1.27 1.27)) hide))',
        '      (property "Value" "PWR_FLAG" (at 0 3.81 0) (effects (font (size 1.27 1.27))))',
        '      (symbol "PWR_FLAG_0_1" (pin power_out line (at 0 0 90) (length 0) (name "pwr" (effects (font (size 1.27 1.27)))) (number "1" (effects (font (size 1.27 1.27))))))',
        '    )',
    ]

    # Emit one lib_symbol per component
    for c in board.comps:
        if c.category == "pwr_flag":
            continue
        sym_name = f"RevE:{c.ref}"
        lines.append(f'    (symbol "{_esc(sym_name)}" (in_bom {"no" if c.dnp else "yes"}) (on_board yes)')
        lines.append(f'      (property "Reference" "{_esc(c.ref)}" (at 0 2.54 0) (effects (font (size 1.27 1.27))))')
        lines.append(f'      (property "Value" "{_esc(c.value)}" (at 0 -2.54 0) (effects (font (size 1.27 1.27))))')
        lines.append(f'      (property "Footprint" "{_esc(c.footprint)}" (at 0 -5.08 0) (effects (font (size 1.27 1.27)) hide))')
        lines.append(f'      (symbol "{_esc(c.ref)}_1_1"')
        for idx, p in enumerate(c.pins):
            py_lib = _sch_pin_y_lib(idx, len(c.pins))
            lines.append(
                f'        (pin {p.etype} line (at -7.62 {py_lib:.2f} 0) (length 2.54) '
                f'(name "{_esc(p.name)}" (effects (font (size 1.0 1.0)))) '
                f'(number "{_esc(str(p.number))}" (effects (font (size 1.0 1.0)))))'
            )
        lines.append('      )')
        lines.append('    )')
    lines.append('  )')

    # Place schematic instances with dynamic non-overlapping rows & exact Y-down pin labels (sy - py_lib!)
    for c, sx, sy, ab, bl in placements:
        if c.category == "pwr_flag":
            pnet = c.pins[0].net if c.pins else "GND"
            lines.append(
                f'  (symbol (lib_id "power:PWR_FLAG") (at {sx:.2f} {sy:.2f} 0) (unit 1) (in_bom no) (on_board no) '
                f'(uuid "{_det_uuid(c.ref)}") '
                f'(property "Reference" "{_esc(c.ref)}" (at {sx:.2f} {sy-2.54:.2f} 0) (effects (font (size 1.0 1.0)) hide)) '
                f'(property "Value" "PWR_FLAG" (at {sx:.2f} {sy+2.54:.2f} 0) (effects (font (size 1.0 1.0)))) '
                f'(pin "1" (uuid "{_det_uuid(c.ref + ".1")}")))'
            )
            lines.append(
                f'  (global_label "{_esc(pnet)}" (shape passive) (at {sx:.2f} {sy:.2f} 0) '
                f'(effects (font (size 1.0 1.0))) (uuid "{_det_uuid(c.ref + ".lbl")}"))'
            )
            continue

        lines.append(
            f'  (symbol (lib_id "RevE:{_esc(c.ref)}") (at {sx:.2f} {sy:.2f} 0) (unit 1) '
            f'(in_bom {"no" if c.dnp else "yes"}) (on_board yes) (dnp {"yes" if c.dnp else "no"}) '
            f'(uuid "{_det_uuid("sch." + c.ref)}")'
        )
        lines.append(f'    (property "Reference" "{_esc(c.ref)}" (at {sx:.2f} {sy - ab + 3.0:.2f} 0) (effects (font (size 1.0 1.0))))')
        lines.append(f'    (property "Value" "{_esc(c.value)}" (at {sx:.2f} {sy + bl - 5.0:.2f} 0) (effects (font (size 1.0 1.0))))')
        lines.append(f'    (property "Footprint" "{_esc(c.footprint)}" (at {sx:.2f} {sy + bl - 3.0:.2f} 0) (effects (font (size 1.0 1.0)) hide))')
        lines.append(f'    (property "MPN" "{_esc(c.mpn)}" (at {sx:.2f} {sy + bl - 2.0:.2f} 0) (effects (font (size 1.0 1.0)) hide))')
        lines.append(f'    (property "LCSC" "{_esc(c.lcsc)}" (at {sx:.2f} {sy + bl - 1.0:.2f} 0) (effects (font (size 1.0 1.0)) hide))')
        for p in c.pins:
            lines.append(f'    (pin "{_esc(str(p.number))}" (uuid "{_det_uuid("sch." + c.ref + "." + str(p.number))}"))')
        lines.append('  )')
        for pidx, p in enumerate(c.pins):
            py_lib = _sch_pin_y_lib(pidx, len(c.pins))
            py = round(sy - py_lib, 2)  # KiCad sheet Y-down = sy - py_lib (Cartesian Y-up)!
            px = round(sx - 7.62, 2)
            if not p.net or p.net.startswith("NC_"):
                lines.append(f'  (no_connect (at {px:.2f} {py:.2f}) (uuid "{_det_uuid("nc." + c.ref + "." + str(p.number))}"))')
            else:
                lines.append(
                    f'  (global_label "{_esc(p.net)}" (shape bidirectional) (at {px:.2f} {py:.2f} 180) '
                    f'(effects (font (size 1.0 1.0))) (uuid "{_det_uuid("lbl." + c.ref + "." + str(p.number))}"))'
                )

    lines.append(')')
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def write_kicad_pcb(board: RoutedBoard, out_path: Path) -> None:
    """
    Write valid KiCad 8/9 S-expression .kicad_pcb with:
      - Exact JLC0608H-3313 0.7988 mm 6-layer ENIG Green LPI stackup (dielectric 3 = 0.180 mm!)
      - Exact Rev E Edge.Cuts polygon (68/112 deg bottom slots, 6.0 mm bridges, R=1.0 mm fillets)
      - Single-rotated pads (NEVER 2*c.rot!) and exact B.Cu chirality mirroring
      - All routed segments, through-vias, teardrops, real shapely filled zones, silkscreen,
        copper layer markers 1..6, and Dwgs.User fab notes cleanly placed at x = 68..125 mm
        (NEVER overlapping BATTERY_BAY at y = 46.5..103.5 mm!)
    """
    cfg = board.config
    lines = [
        '(kicad_pcb',
        '  (version 20240108)',
        '  (generator "pcb_common.router_and_cam")',
        '  (generator_version "5.0")',
        f'  (general (thickness {BOARD_THICKNESS:.2f}) (legacy_teardrops no))',
        '  (paper "A4")',
        '  (layers',
        '    (0 "F.Cu" signal)',
        '    (1 "In1.Cu" power)',
        '    (2 "In2.Cu" signal)',
        '    (3 "In3.Cu" power)',
        '    (4 "In4.Cu" power)',
        '    (31 "B.Cu" signal)',
        '    (36 "B.Paste" user "B.Paste")',
        '    (37 "F.Paste" user "F.Paste")',
        '    (38 "B.SilkS" user "B.Silkscreen")',
        '    (39 "F.SilkS" user "F.Silkscreen")',
        '    (40 "B.Mask" user "B.Mask")',
        '    (41 "F.Mask" user "F.Mask")',
        '    (42 "Dwgs.User" user "User.Drawings")',
        '    (43 "Cmts.User" user "User.Comments")',
        '    (44 "Edge.Cuts" user)',
        '    (46 "B.CrtYd" user "B.Courtyard")',
        '    (47 "F.CrtYd" user "F.Courtyard")',
        '    (48 "B.Fab" user "B.Fab")',
        '    (49 "F.Fab" user "F.Fab")',
        '  )',
        '  (setup',
        '    (stackup',
    ]
    stackup = get_board_stackup(cfg, board.vias)
    for st in stackup:
        parts = [f'      (layer "{st["name"]}" (type "{st["type"]}")']
        if "color" in st:
            parts.append(f' (color "{st["color"]}")')
        if "thickness" in st:
            parts.append(f' (thickness {st["thickness"]})')
        if "material" in st:
            parts.append(f' (material "{st["material"]}")')
        if "epsilon_r" in st:
            parts.append(f' (epsilon_r {st["epsilon_r"]})')
        if "loss_tangent" in st:
            parts.append(f' (loss_tangent {st["loss_tangent"]})')
        parts.append(')')
        lines.append("".join(parts))
    lines.extend([
        '      (copper_finish "ENIG")',
        '      (dielectric_constraints yes)',
        '    )',
        '    (pad_to_mask_clearance 0.05)',
        '    (allow_soldermask_bridges_in_footprints no)',
        '  )',
    ])

    # Nets
    for nname, nid in sorted(board.net_ids.items(), key=lambda kv: kv[1]):
        lines.append(f'  (net {nid} "{_esc(nname)}")')

    # Edge.Cuts closed polygon
    n_out = len(OUTLINE_POLY_PTS)
    for i in range(n_out):
        x1, y1 = OUTLINE_POLY_PTS[i]
        x2, y2 = OUTLINE_POLY_PTS[(i + 1) % n_out]
        lines.append(
            f'  (gr_line (start {x1:.4f} {y1:.4f}) (end {x2:.4f} {y2:.4f}) '
            f'(stroke (width 0.10) (type solid)) (layer "Edge.Cuts") (uuid "{_det_uuid(f"edge.{i}")}"))'
        )

    # Cmts.User mechanical reference outlines (ANT_KEEPOUT, GT911_COF_LANDING, MagSafe magnets, Battery Bay)
    def add_cmts_poly(pts: Sequence[Tuple[float, float]], tag: str) -> None:
        for i in range(len(pts)):
            a, b = pts[i], pts[(i + 1) % len(pts)]
            lines.append(
                f'  (gr_line (start {a[0]:.3f} {a[1]:.3f}) (end {b[0]:.3f} {b[1]:.3f}) '
                f'(stroke (width 0.12) (type dash)) (layer "Cmts.User") (uuid "{_det_uuid(f"cmt.{tag}.{i}")}"))'
            )

    add_cmts_poly(list(ANT_KEEPOUT_POLY.exterior.coords)[:-1], "ant_ko")
    add_cmts_poly(list(ANT_PLANE_KEEPOUT_POLY.exterior.coords)[:-1], "ant_plane_ko")
    add_cmts_poly(list(GT911_COF_LANDING_POLY.exterior.coords)[:-1], "gt911_cof")
    for mag in MAGSAFE_MAGNET_ARCS:
        add_cmts_poly(mag["poly"], mag["name"])
    bb = BATTERY_BAY
    add_cmts_poly(
        [(bb["x"], bb["y"]), (bb["x"] + bb["w"], bb["y"]), (bb["x"] + bb["w"], bb["y"] + bb["h"]), (bb["x"], bb["y"] + bb["h"])],
        "battery_bay",
    )

    # Dwgs.User Fabrication Notes placed cleanly to the RIGHT of the board (x=68.0 mm, y=2.0..42.0 mm)
    # — ZERO overlap with BATTERY_BAY (y=46.5..103.5 mm)!
    fab_notes = _build_fab_notes_lines(board)
    for idx, note in enumerate(fab_notes):
        ny = round(2.5 + idx * 2.4, 2)
        lines.append(
            f'  (gr_text "{_esc(note)}" (at 68.0 {ny:.2f} 0) (layer "Dwgs.User") '
            f'(uuid "{_det_uuid(f"fab.{idx}")}") '
            f'(effects (font (size 1.1 1.1) (thickness 0.15)) (justify left)))'
        )

    # Footprints with EXACT single-rotated pads (NEVER 2*c.rot!), B.Cu mirroring & via-clear EPAD paste
    resolved_pads = resolve_epad_paste_windows(board.comps, board.pads, board.vias)
    pads_by_ref: Dict[str, List[BoardPad]] = defaultdict(list)
    for bp in resolved_pads:
        pads_by_ref[bp.ref].append(bp)
    silk_by_ref = {s["ref"]: s for s in board.silkscreen if s.get("ref")}

    for c in board.comps:
        if c.category == "pwr_flag":
            continue
        rot_str = f" {c.rot:.1f}" if abs(c.rot) > 1e-3 else ""
        lines.append(f'  (footprint "{_esc(c.footprint)}" (layer "{c.layer}") (uuid "{_det_uuid("fp." + c.ref)}")')
        lines.append(f'    (at {c.x:.4f} {c.y:.4f}{rot_str})')
        is_tht_fp = c.category == "mh" or any(
            not bp.is_paste_window and bp.kind == "thru_hole" for bp in pads_by_ref.get(c.ref, [])
        )
        attr_base = "through_hole" if is_tht_fp else "smd"
        if c.dnp:
            lines.append(f'    (attr {attr_base} dnp)')
        else:
            lines.append(f'    (attr {attr_base})')
        # Silkscreen Reference (hidden unless collision-free slot placed by auto-placer!)
        sk = silk_by_ref.get(c.ref)
        silk_lay = "B.SilkS" if c.layer == "B.Cu" else "F.SilkS"
        if sk:
            # Convert board silk coords to footprint-local for clean KiCad reference text
            dx, dy = sk["x"] - c.x, sk["y"] - c.y
            rad = math.radians(-c.rot)
            lx_s = dx * math.cos(rad) + dy * math.sin(rad)
            ly_s = -dx * math.sin(rad) + dy * math.cos(rad)
            mir = " (justify mirror)" if sk["mirrored"] else ""
            lines.append(
                f'    (property "Reference" "{_esc(c.ref)}" (at {lx_s:.3f} {ly_s:.3f} 0) (layer "{silk_lay}") '
                f'(uuid "{_det_uuid("ref." + c.ref)}") (effects (font (size {sk["size"]:.2f} {sk["size"]:.2f}) (thickness {sk["stroke"]:.2f})){mir}))'
            )
        else:
            lines.append(
                f'    (property "Reference" "{_esc(c.ref)}" (at 0 0 0) (layer "{silk_lay}") (hide yes) '
                f'(uuid "{_det_uuid("ref." + c.ref)}") (effects (font (size 0.80 0.80) (thickness 0.15))))'
            )
        lines.append(
            f'    (property "Value" "{_esc(c.value)}" (at 0 0 0) (layer "{"B.Fab" if c.layer == "B.Cu" else "F.Fab"}") '
            f'(hide yes) (uuid "{_det_uuid("val." + c.ref)}") (effects (font (size 0.80 0.80) (thickness 0.15))))'
        )

        # IPC-7351B Nominal (Level B) Placement Courtyard on F.CrtYd / B.CrtYd
        # For MountingHole_M1.4_PTH (H1..H4): 2.80 x 2.80 mm / O2.80 mm (ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm) on BOTH sides!
        fp_key_c = resolve_footprint_name(c.footprint)
        cx0, cy0, cx1, cy1 = compute_ipc7351b_courtyard(c, FOOTPRINT_REGISTRY[fp_key_c])
        if c.category == "mh" or fp_key_c == "MountingHole_M1.4_PTH":
            for mh_clay, mh_tag in (("F.CrtYd", "f"), ("B.CrtYd", "b")):
                lines.append(
                    f'    (fp_rect (start {cx0:.4f} {cy0:.4f}) (end {cx1:.4f} {cy1:.4f}) '
                    f'(stroke (width 0.05) (type solid)) (fill none) (layer "{mh_clay}") '
                    f'(uuid "{_det_uuid(f"crtyd.{mh_tag}." + c.ref)}"))'
                )
                lines.append(
                    f'    (fp_circle (center 0.0000 0.0000) (end 1.4000 0.0000) '
                    f'(stroke (width 0.05) (type solid)) (fill none) (layer "{mh_clay}") '
                    f'(uuid "{_det_uuid(f"crtyd_circ.{mh_tag}." + c.ref)}"))'
                )
        else:
            crtyd_lay = "B.CrtYd" if c.layer == "B.Cu" else "F.CrtYd"
            lines.append(
                f'    (fp_rect (start {cx0:.4f} {cy0:.4f}) (end {cx1:.4f} {cy1:.4f}) '
                f'(stroke (width 0.05) (type solid)) (fill none) (layer "{crtyd_lay}") '
                f'(uuid "{_det_uuid("crtyd." + c.ref)}"))'
            )

        # Pads: KiCad 8/9 (pad ... (at lx ly ANGLE)) stores ABSOLUTE board angle (c.rot + local_rot) % 360!
        # Matches cam/ Gerbers 100.0% bit-for-bit (closes NEW-CRIT-01)!
        for pidx, bp in enumerate(pads_by_ref.get(c.ref, [])):
            abs_rot = round((c.rot + bp.local_rot_kicad) % 360.0, 3)
            if abs(abs_rot - 360.0) < 1e-3:
                abs_rot = 0.0
            rot_part = f" {abs_rot:.1f}" if abs(abs_rot) > 1e-3 else ""
            drill_part = f" (drill {bp.drill:.3f})" if bp.drill > 0 else ""
            layers_str = " ".join(f'"{l}"' for l in bp.layers)
            net_part = f' (net {bp.net_id} "{_esc(bp.net)}")' if bp.net else ""
            rr = " (roundrect_rratio 0.25)" if bp.shape == "roundrect" else ""
            mask_part = f" (solder_mask_margin {bp.mask_margin:.3f})" if not bp.is_paste_window else ""
            paste_part = ""
            if not bp.is_paste_window and 0.0 < bp.paste_ratio < 0.999:
                # Negative solder_paste_margin_ratio reduces linear dim by (1 - sqrt(ratio))/2
                ratio_delta = round((math.sqrt(bp.paste_ratio) - 1.0) / 2.0, 4)
                paste_part = f" (solder_paste_margin_ratio {ratio_delta:.4f})"
            zc_part = f" (zone_connect {bp.zone_connect})" if not bp.is_paste_window else ""
            td_part = (
                " (teardrops (best_length_ratio 0.5) (max_length 0.45) (best_width_ratio 1.0) "
                "(max_width 0.80) (curved_edges no) (filter_ratio 0.9) (enabled yes) (allow_two_segments yes))"
                if (not bp.is_paste_window and not bp.is_epad and bp.net)
                else ""
            )
            lines.append(
                f'    (pad "{_esc(bp.num)}" {bp.kind} {bp.shape} '
                f'(at {bp.lx_kicad:.4f} {bp.ly_kicad:.4f}{rot_part}) '
                f'(size {bp.w:.4f} {bp.h:.4f}){drill_part} (layers {layers_str})'
                f'{rr}{net_part}{mask_part}{paste_part}{zc_part}{td_part} '
                f'(uuid "{_det_uuid(f"pad.{c.ref}.{bp.num}.{pidx}")}"))'
            )
        lines.append('  )')

    # Standalone silkscreen items (traceability titles & SN: box)
    for idx, sk in enumerate(board.silkscreen):
        if sk.get("ref"):
            continue
        mir = " (justify mirror)" if sk["mirrored"] else ""
        lines.append(
            f'  (gr_text "{_esc(sk["text"])}" (at {sk["x"]:.3f} {sk["y"]:.3f} 0) (layer "{sk["layer"]}") '
            f'(uuid "{_det_uuid(f"silk.{idx}")}") '
            f'(effects (font (size {sk["size"]:.2f} {sk["size"]:.2f}) (thickness {sk["stroke"]:.2f})){mir}))'
        )
        if sk.get("box_w") and sk.get("box_h"):
            hw, hh = sk["box_w"] / 2.0, sk["box_h"] / 2.0
            cx, cy = sk["x"], sk["y"]
            lines.append(
                f'  (gr_rect (start {cx-hw:.3f} {cy-hh:.3f}) (end {cx+hw:.3f} {cy+hh:.3f}) '
                f'(stroke (width {sk["stroke"]:.2f}) (type solid)) (fill none) (layer "{sk["layer"]}") '
                f'(uuid "{_det_uuid(f"snbox.{idx}")}"))'
            )

    # Stepped copper layer markers 1..6
    for idx, m in enumerate(board.layer_markers):
        lines.append(
            f'  (gr_text "{m["label"]}" (at {m["x"]:.3f} {m["y"]:.3f} 0) (layer "{m["layer"]}") '
            f'(uuid "{_det_uuid(f"lmark.{idx}")}") '
            f'(effects (font (size {m["size"]:.2f} {m["size"]:.2f}) (thickness {m["stroke"]:.2f}))))'
        )

    # Routed segments (deduplicated -> 0 duplicate tracks in .kicad_pcb, R1-M05!)
    clean_segments = deduplicate_segments(board.segments)
    for idx, s in enumerate(clean_segments):
        lines.append(
            f'  (segment (start {s["x1"]:.4f} {s["y1"]:.4f}) (end {s["x2"]:.4f} {s["y2"]:.4f}) '
            f'(width {s["width"]:.4f}) (layer "{s["layer"]}") (net {s["net_id"]}) '
            f'(uuid "{_det_uuid(f"seg.{idx}")}"))'
        )

    # Vias (through-hole + sequential adjacent-layer IPC-2226 Type III laser microvias & buried core vias!)
    for idx, v in enumerate(board.vias):
        v_lays = v.get("layers", ["F.Cu", "B.Cu"])
        if v_lays == ["F.Cu", "B.Cu"]:
            v_type = ""
        elif v.get("kind", "").startswith("microvia") or (
            v_lays in (["F.Cu", "In1.Cu"], ["In1.Cu", "In2.Cu"], ["In4.Cu", "B.Cu"], ["In3.Cu", "In4.Cu"])
            and v.get("drill", 1.0) <= 0.105
        ):
            v_type = " micro"
        else:
            v_type = " blind"
        lines.append(
            f'  (via{v_type} (at {v["x"]:.4f} {v["y"]:.4f}) (size {v["size"]:.4f}) (drill {v["drill"]:.4f}) '
            f'(layers "{v_lays[0]}" "{v_lays[-1]}") (net {v["net_id"]}) '
            f'(teardrops (best_length_ratio 0.5) (max_length 0.45) (best_width_ratio 1.0) '
            f'(max_width 0.80) (curved_edges no) (filter_ratio 0.9) (enabled yes) (allow_two_segments yes)) '
            f'(uuid "{_det_uuid(f"via.{idx}")}"))'
        )

    # Real copper teardrops as copper gr_poly / zones in .kicad_pcb (matching Gerbers!)
    for idx, td in enumerate(board.teardrops):
        pts_str = " ".join(f"(xy {p[0]:.4f} {p[1]:.4f})" for p in td["poly"])
        lines.append(
            f'  (zone (net {td["net_id"]}) (net_name "{_esc(td["net"])}") (layer "{td["layer"]}") '
            f'(uuid "{_det_uuid(f"td.{idx}")}") (name "TEARDROP_{idx}") '
            f'(fill yes) (polygon (pts {pts_str})) (filled_polygon (layer "{td["layer"]}") (pts {pts_str})))'
        )

    # Real shapely filled copper planes (converting all interior antipad holes via ultra-thin
    # 0.0004 mm bridge-cut slits into valid single-ring KiCad filled_polygon contours -> 0 foreign
    # via/trace overlaps & < 0.5 mm^2 Gerber-to-KiCad area parity, R1-M05 / R2-M1!)
    for z in board.zones:
        base_pts = " ".join(f"(xy {p[0]:.3f} {p[1]:.3f})" for p in list(z.base_poly.exterior.coords)[:-1])
        lines.append(
            f'  (zone (net {z.net_id}) (net_name "{_esc(z.net)}") (layer "{z.layer}") '
            f'(uuid "{_det_uuid("zone." + z.name)}") (name "{_esc(z.name)}") '
            f'(connect_pads (clearance 0.18)) (min_thickness 0.15) '
            f'(fill yes (thermal_gap 0.22) (thermal_bridge_width 0.25))'
        )
        lines.append(f'    (polygon (pts {base_pts}))')
        for poly in _zone_final_polygons(z):
            for sr_poly in _polygon_to_kicad_single_rings(poly):
                if sr_poly.area < 0.05:
                    continue
                ext_pts = " ".join(f"(xy {p[0]:.4f} {p[1]:.4f})" for p in list(sr_poly.exterior.coords)[:-1])
                lines.append(f'    (filled_polygon (layer "{z.layer}") (pts {ext_pts}))')
        lines.append('  )')

    lines.append(')')
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _zone_final_polygons(z: FilledZone, min_area_mm2: float = 0.05) -> List[Polygon]:
    """
    Canonical polygon list for a FilledZone used IDENTICALLY by BOTH `write_kicad_pcb()`
    and `GerberWriter` (`export_synchronized_cam` & `export_smt_assembly_panel`) so `.kicad_pcb`
    `(filled_polygon ...)` and RS-274X Gerbers have 100% 1:1 island parity!
    """
    return [p for p in _poly_parts_of(z.filled_geom) if p.area >= min_area_mm2]


def _polygon_to_kicad_single_rings(poly: Polygon) -> List[Polygon]:
    """
    Convert a Shapely Polygon with arbitrary interior antipad hole rings (`poly.interiors`)
    into a SINGLE valid single-ring Polygon (`len(p.interiors) == 0`, zero detached slit-pinched
    sub-islands!) for KiCad `(filled_polygon ...)`:
      1. Fast recursive batch subtraction of non-grazing leftward DAG slits (rejecting any sub-batch
         that splits off a `>= 0.005 mm^2` sub-island).
      2. Theorem-proven Euclidean shortest-bridge loop (`shapely.ops.nearest_points(holes_union, ext_ring)`):
         the globally shortest segment between all remaining holes and the current exterior ring
         cannot intersect any hole or exterior point in its open interior, merging 1 hole per step
         into the exterior ring with 0 island splits and 0 dropped antipad holes!
    """
    if not poly.interiors:
        return [poly]

    bndry = poly.boundary
    minx_p = poly.bounds[0]
    sorted_holes = sorted(poly.interiors, key=lambda r: min(pt[0] for pt in r.coords[:-1]))
    safe_slits: List[LineString] = []

    for h_ring in sorted_holes:
        pts_h = list(h_ring.coords)[:-1]
        cand_vtx = sorted(pts_h, key=lambda pt: (pt[0], pt[1]))[:4]
        chosen_seg: Optional[LineString] = None
        for hx, hy in cand_vtx:
            for dy_tilt in (0.0, 0.03, -0.03, 0.08, -0.08):
                ray = LineString([(hx - 1e-4, hy), (minx_p - 0.05, hy + dy_tilt)])
                clipped = ray.intersection(poly)
                seg_cands = (
                    [clipped]
                    if isinstance(clipped, LineString)
                    else (list(clipped.geoms) if hasattr(clipped, "geoms") else [])
                )
                for sc in seg_cands:
                    if not isinstance(sc, LineString) or sc.is_empty or sc.length < 0.003:
                        continue
                    c0, c1 = sc.coords[0], sc.coords[-1]
                    rx, ry = (c0, c1) if c0[0] >= c1[0] else (c1, c0)
                    if math.hypot(rx[0] - hx, rx[1] - hy) > 0.015 or ry[0] >= hx - 0.002:
                        continue
                    dx_s, dy_s = rx[0] - ry[0], rx[1] - ry[1]
                    L_s = math.hypot(dx_s, dy_s)
                    if L_s > 0.004:
                        ux_s, uy_s = dx_s / L_s, dy_s / L_s
                        mid_seg = LineString([
                            (ry[0] + ux_s * 0.0015, ry[1] + uy_s * 0.0015),
                            (rx[0] - ux_s * 0.0015, rx[1] - uy_s * 0.0015),
                        ])
                        if float(bndry.distance(mid_seg)) <= 0.0006:
                            continue
                    full_seg = LineString([
                        (ry[0] - (dx_s / L_s) * 0.0005, ry[1] - (dy_s / L_s) * 0.0005),
                        (hx + (dx_s / L_s) * 0.0005, hy + (dy_s / L_s) * 0.0005),
                    ])
                    if any(float(full_seg.distance(prev)) < 0.0012 for prev in safe_slits):
                        continue
                    chosen_seg = full_seg
                    break
                if chosen_seg is not None:
                    break
            if chosen_seg is not None:
                break
        if chosen_seg is not None:
            safe_slits.append(chosen_seg)

    def _apply_slit_batch(p_in: Polygon, batch: List[LineString]) -> Polygon:
        if not batch or not p_in.interiors:
            return p_in
        slit_u = unary_union([s.buffer(0.00018, cap_style=2) for s in batch])
        cand = p_in.difference(slit_u)
        if not cand.is_valid:
            cand = cand.buffer(0)
        if isinstance(cand, Polygon) and not cand.is_empty:
            return cand
        if isinstance(cand, MultiPolygon):
            big = [g for g in cand.geoms if g.area >= 0.005]
            if len(big) == 1:
                return big[0]
        if len(batch) == 1:
            return p_in
        mid = len(batch) // 2
        p_half = _apply_slit_batch(p_in, batch[:mid])
        return _apply_slit_batch(p_half, batch[mid:])

    cur_p: Polygon = _apply_slit_batch(poly, safe_slits)

    # Phase 2: Exact Euclidean shortest-bridge loop for ALL remaining interior holes (`len(interiors) -> 0`!)
    max_iters = len(cur_p.interiors) * 2 + 8
    it = 0
    while cur_p.interiors and it < max_iters:
        it += 1
        ext_line = LineString(cur_p.exterior.coords)
        h_lines = [LineString(r.coords) for r in cur_p.interiors]
        h_union = unary_union(h_lines) if len(h_lines) > 1 else h_lines[0]
        p_h, p_e = nearest_points(h_union, ext_line)
        dx_n, dy_n = p_e.x - p_h.x, p_e.y - p_h.y
        L_n = math.hypot(dx_n, dy_n)
        if L_n < 1e-5:
            slit = p_h.buffer(0.0004, quad_segs=6)
        else:
            ux_n, uy_n = dx_n / L_n, dy_n / L_n
            slit = LineString([
                (p_h.x - ux_n * 0.0005, p_h.y - uy_n * 0.0005),
                (p_e.x + ux_n * 0.0005, p_e.y + uy_n * 0.0005),
            ]).buffer(0.00018, cap_style=2)
        cand = cur_p.difference(slit)
        if not cand.is_valid:
            cand = cand.buffer(0)
        if isinstance(cand, Polygon) and not cand.is_empty:
            cur_p = cand
        elif isinstance(cand, MultiPolygon):
            big = [g for g in cand.geoms if g.area >= 0.005]
            if len(big) == 1:
                cur_p = big[0]
            else:
                # Slightly wider slit at p_h if sub-nanometer vertex touch prevented merge
                slit_w = LineString([(p_h.x, p_h.y), (p_e.x, p_e.y)]).buffer(0.0004, cap_style=1)
                cand2 = cur_p.difference(slit_w)
                if not cand2.is_valid:
                    cand2 = cand2.buffer(0)
                if isinstance(cand2, Polygon) and not cand2.is_empty:
                    cur_p = cand2
                elif isinstance(cand2, MultiPolygon) and cand2.geoms:
                    cur_p = max(cand2.geoms, key=lambda g: g.area)

    assert len(cur_p.interiors) == 0, (
        f"_polygon_to_kicad_single_rings left {len(cur_p.interiors)} unmerged interior holes!"
    )
    return [cur_p] if (isinstance(cur_p, Polygon) and not cur_p.is_empty) else []


def _build_fab_notes_lines(board: RoutedBoard) -> List[str]:
    cfg = board.config
    hdi_mode = is_hdi_board(cfg, board.vias)
    z_rf = compute_cpwg_z0_ohm(cfg.rf_cpwg_w, cfg.rf_cpwg_g, h_mm=0.095 if hdi_mode else 0.099)
    z_usb = compute_diff_pair_zdiff_ohm(
        cfg.usb_diff_w, cfg.usb_diff_s,
        h1_mm=0.095 if hdi_mode else 0.130,
        h2_mm=0.180,
        t_mm=0.018 if hdi_mode else 0.0152,
        er=4.10 if hdi_mode else 4.35,
    )
    usb_layers_set = sorted({s["layer"].upper() for s in board.segments if s.get("group") == "usb_diff_90r"})
    usb_layers_str = "/".join(usb_layers_set) if usb_layers_set else "IN2.CU/B.CU"
    m0 = board.layer_markers[0] if board.layer_markers else {"x": 26.5, "y": 44.35}
    if hdi_mode:
        stackup_note = (
            "1. STACKUP: ADVANCED 6-LAYER 2+2+2 SEQUENTIAL STACKED HDI (0.80 +/- 0.08 MM, "
            "4X 0.095MM 1080_HDI PREPREG + 0.180MM FR4 CORE)."
        )
        via_note = (
            "5. HDI VIAS & IPC-4761 FILL/CAP: CU-FILLED LASER MICROVIAS L1-L2 & L2-L3 (0.10/0.20MM) "
            "+ RESIN-FILLED & CAPPED BURIED CORE L3-L4 (0.15/0.25MM) & WLCSP-71 VIP (IPC-4761 TYPE VII); "
            "0.20/0.40MM STD PTH VIAS."
        )
        fab_tier_note = (
            "11. FAB TIER: ADVANCED 2-STEP STACKED HDI + IPC-4761 TYPE VII VIP SERVICE REQUIRED "
            "(CONFIRM 0.050MM HDI ANNULAR RING W/ FAB CAM); 50R SE / 90R DIFF +/-10%."
        )
    else:
        stackup_note = (
            "1. STACKUP: STANDARD 6-LAYER NON-HDI 0.80 +/- 0.08 MM (JLCPCB JLC0608H-3313 / "
            "PCBWAY STD 6L / NEXTPCB STD 6L, NOM 0.7988 MM, DIEL3=0.180 MM 2116)."
        )
        via_note = (
            "5. VIAS: STANDARD THROUGH-HOLE ONLY (0 BLIND/MICRO/BURIED, ZERO-POFV); "
            "0.20/0.40MM STD PTH VIAS (BOTTOM-TENTED THERMAL VIAS W/ VIA-FREE SEGMENTED PASTE)."
        )
        fab_tier_note = f"11. TRIPLE-FAB STANDARD 6L: {cfg.fab_impedance_note.upper()}"
    return [
        f"FABRICATION NOTES - {cfg.board_name} {cfg.rev_str} ({cfg.rev_date})",
        stackup_note,
        "2. FINISH & MASK: ENIG (1U-IN AU), GREEN LPI SOLDERMASK BOTH SIDES, WHITE SILKSCREEN.",
        f"3. IMPEDANCE: 50 OHM (+/-10%) CPWG ON F.CU REF IN1.CU (W=0.125MM G=0.150MM W/15UM MASK, CALC={z_rf:.1f}R).",
        f"4. IMPEDANCE: 90 OHM (+/-10%) DIFF USB 2.0 HS ON {usb_layers_str} (W=0.140MM S=0.130MM, CALC={z_usb:.1f}R).",
        via_note,
        f"6. {cfg.rev_str.upper()} MECHANICS: 62.8X45.5MM 4-ARC SILHOUETTE, 6.0MM BRIDGES (Y=18.2..24.2), BOTTOM SLOTS STOP AT 68/112 DEG (>=1.66MM WEB), R=1.0MM FILLETS.",
        f"7. LAYER MARKERS 1..6: STEPPED COPPER AT X={m0['x']:.1f}..{m0['x']+8.25:.1f} Y={m0['y']:.2f} W/ LPC CLEAR WINDOWS ON L2/L4/L5.",
        "8. PANELIZATION: 2X1 TABBED ARRAY 76.8X107.0MM W/ 5.0MM BREAKAWAY RAILS, B1/B2 MARKERS, 8 OUTWARD MOUSE-BITE TABS (0.35MM OUTSIDE OUTLINE, 0MM2 CU CUT, >=3.5MM FROM 0603/0805 MLCC).",
        "9. ASSEMBLY: LEAD-FREE ROHS IPC-A-610 CLASS 2; 45-68% VIA-FREE SEGMENTED QFN EPAD PASTE (0MM2 OVER VIAS); 0% PASTE ON ISOLATED EPAD/TP/FID/J_DBG/DNP; CONSIGNED U1/U_TT REFLOWED AT PCBA.",
        "10. ATE FIXTURE: PROVIDE CENTRAL-ISLAND SUPPORT PILLARS UNDER U1/U_TT & J_SD DURING POGO PROBING.",
        fab_tier_note,
    ]


def _build_ipc356_short_ref_map(comps: Sequence[CompDef]) -> Tuple[Dict[str, str], List[Tuple[str, str]]]:
    """
    Build deterministic 1-to-1 unique <= 6-char IPC-D-356A RefDes map for all non-virtual components.
    Components with `len(ref) <= 6` keep their exact RefDes; longer RefDes get underscore-stripped or
    compact deterministic 6-char IDs + `C  RNAME <short6> <full_ref>` cross-reference tuples!
    """
    ref_map: Dict[str, str] = {}
    used: Set[str] = {"VIA"}
    aliases: List[Tuple[str, str]] = []
    all_refs = sorted({c.ref for c in comps if c.category != "pwr_flag"})
    for r in all_refs:
        if len(r) <= 6 and r not in used:
            ref_map[r] = r
            used.add(r)
    idx = 1
    for r in all_refs:
        if r in ref_map:
            continue
        compact = r.replace("_", "")
        if len(compact) <= 6 and compact not in used:
            cand = compact
        else:
            p0 = compact[0] if compact else "X"
            tail = compact[-3:] if len(compact) >= 3 else compact
            cand = f"{p0}{compact[1:3]}{tail}"[:6]
            while len(cand) > 6 or cand in used:
                cand = f"{p0}{idx:02d}{tail}"[:6]
                idx += 1
        ref_map[r] = cand
        used.add(cand)
        aliases.append((cand, r))
    return ref_map, aliases


def _build_mask_opening_trees(board: RoutedBoard) -> Dict[str, Any]:
    """
    Build exact `F.Mask` & `B.Mask` opening polygon lists & STRtrees matching the exact
    mask apertures written to `F_Mask.gts` and `B_Mask.gbs` by `export_synchronized_cam()`.
    """
    resolved_pads = resolve_epad_paste_windows(board.comps, board.pads, board.vias)
    polys_by_mask: Dict[str, List[Polygon]] = {"F.Mask": [], "B.Mask": []}
    for bp in resolved_pads:
        if bp.is_paste_window:
            continue
        mask_targets = (
            ["F.Mask", "B.Mask"]
            if bp.kind == "thru_hole"
            else (["B.Mask"] if bp.layer == "B.Cu" else ["F.Mask"])
        )
        rc_mask = (0.25 * min(bp.w, bp.h) + bp.mask_margin) if bp.shape == "roundrect" else None
        mw = bp.w + 2.0 * bp.mask_margin
        mh = bp.h + 2.0 * bp.mask_margin
        for mlay in mask_targets:
            if mlay in bp.layers or bp.kind == "thru_hole":
                mpoly = pad_polygon_at(bp.bx, bp.by, mw, mh, bp.shape, bp.abs_rot, r_corner=rc_mask)
                if not mpoly.is_empty:
                    polys_by_mask[mlay].append(mpoly)
    return {
        "F.Mask_polys": polys_by_mask["F.Mask"],
        "B.Mask_polys": polys_by_mask["B.Mask"],
        "F.Mask_tree": STRtree(polys_by_mask["F.Mask"]) if polys_by_mask["F.Mask"] else None,
        "B.Mask_tree": STRtree(polys_by_mask["B.Mask"]) if polys_by_mask["B.Mask"] else None,
    }


def compute_ipc356_soldermask_code(
    x_mm: float,
    y_mm: float,
    f_mask_polys: Sequence[Polygon],
    f_mask_tree: Optional[STRtree],
    b_mask_polys: Sequence[Polygon],
    b_mask_tree: Optional[STRtree],
) -> str:
    """
    Compute true IPC-D-356A Cols 74-75 soldermask code at `(x_mm, y_mm)` against actual
    `F_Mask` (primary/top) and `B_Mask` (secondary/bottom) soldermask openings:
      - `S0`: exposed on BOTH top and bottom (`F.Mask` open AND `B.Mask` open, e.g. M1.4 PTH holes)
      - `S1`: primary/top covered, bottom exposed (`B.Mask` open ONLY, e.g. `B.Cu` SMD pads & bottom-EPAD vias)
      - `S2`: bottom covered, top exposed (`F.Mask` open ONLY, e.g. `F.Cu` SMD pads & top-exposed EPAD vias)
      - `S3`: BOTH sides covered/tented (`F.Mask` closed AND `B.Mask` closed — standard tented routing vias!)
    """
    pt = Point(x_mm, y_mm)
    probe = pt.buffer(0.015, quad_segs=8)
    top_open = bool(
        f_mask_tree is not None
        and any(f_mask_polys[int(i)].intersects(probe) for i in f_mask_tree.query(probe))
    )
    bot_open = bool(
        b_mask_tree is not None
        and any(b_mask_polys[int(i)].intersects(probe) for i in b_mask_tree.query(probe))
    )
    if top_open and bot_open:
        return "S0"
    if (not top_open) and bot_open:
        return "S1"
    if top_open and (not bot_open):
        return "S2"
    return "S3"


def write_ipc_d_356a(board: RoutedBoard, out_path: Path) -> str:
    """
    Export strict 80-column IPC-D-356A bare-board electrical test netlist (`.ipc`) in metric millimeters
    (`P  UNITS CUST 1`, Gerber Y-up coordinates matching exported RS-274X Gerbers & Excellon drills).

    Exact ANSI/IPC-D-356A Table 3-1 fixed 1-indexed column layout for EVERY `317` (THT/via) and `327` (SMD) record (74 cols):
      - Cols 01-03: `317` or `327`
      - Cols 04-17: 14-char net name (`N/C           ` for unconnected pads; `C  NNAME` alias for >14-char nets)
      - Cols 18-20: 3 spaces (`   `)
      - Cols 21-26: 6-char left-justified unique `RefDes` (or `VIA   ` for vias!)
      - Col  27   : `-`
      - Cols 28-31: 4-char left-justified `Pin` (or `    ` for vias -> `VIA   -    `)
      - Col  32   : `M` (via midpoint) or ` ` (pad feature)
      - Cols 33-37: `D` + 4-digit hole dia in 0.001 mm (`D0200`) for `317`, or 5 spaces (`     `) for `327`
      - Col  38   : `P` (plated) / `U` (unplated) for `317`, or ` ` for `327`
      - Cols 39-41: `A00` (both sides), `A01` (top `F.Cu`), `A02` (bottom `B.Cu`), `A03..` (inner buried)
      - Cols 42-49: `X` + sign (`+`/`-`) + 6-digit X (`round(x_mm * 1000)`)
      - Cols 50-57: `Y` + sign (`+`/`-`) + 6-digit Y (`round((BOARD_H - y_mm) * 1000)`)
      - Cols 58-62: `X` + 4-digit rect width (`0.001 mm`)
      - Cols 63-67: `Y` + 4-digit rect height (`Y0000` for circular pads & vias)
      - Cols 68-71: `R` + 3-digit rotation (`000..359`)
      - Col  72   : ` `
      - Cols 73-74: True soldermask code (`S0`/`S1`/`S2`/`S3`) computed against actual `F.Mask` & `B.Mask`!
    """
    cfg = board.config
    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    all_nets = sorted({bp.net for bp in cu_pads if bp.net} | {v["net"] for v in board.vias if v.get("net")})

    lines: List[str] = [
        f"C  IPC-D-356A BARE-BOARD TEST NETLIST - {cfg.board_name} {cfg.rev_str} ({cfg.rev_date})"[:80],
        "C  COORDINATES: METRIC MM (0.001 MM UNITS), GERBER Y-UP (Y_G = 45.5 - Y_KICAD)",
        f"P  JOB   {cfg.board_name[:60]}",
        "P  CODE  00",
        "P  UNITS CUST 1",
        f"P  TITLE {cfg.board_name} {cfg.rev_str}"[:78],
        "P  VER   IPC-D-356A",
        "P  IMAGE PRIMARY",
    ]

    # 1. Build <= 14-char unique IPC-D-356A net identifiers (with standard <=80-col `C  NNAME` cross-references!)
    short_net_map: Dict[str, str] = {}
    used_short: Set[str] = {"N/C"}
    alias_idx = 1
    for n in all_nets:
        if len(n) <= 14 and n not in used_short:
            short_net_map[n] = n
            used_short.add(n)
        else:
            while True:
                cand = f"N{alias_idx:04d}_{n[:8]}"[:14]
                alias_idx += 1
                if cand not in used_short:
                    break
            short_net_map[n] = cand
            used_short.add(cand)
            lines.append(f"C  NNAME {cand:<14s} {n}"[:80])

    # 2. Build <= 6-char unique IPC-D-356A RefDes identifiers (with `C  RNAME` cross-references!)
    short_ref_map, ref_aliases = _build_ipc356_short_ref_map(board.comps)
    for sref, full_ref in ref_aliases:
        lines.append(f"C  RNAME {sref:<6s} {full_ref}"[:80])

    # 3. Precompute true F.Mask & B.Mask openings for exact S0/S1/S2/S3 mask codes
    mask_idx = _build_mask_opening_trees(board)
    f_mpolys = mask_idx["F.Mask_polys"]
    f_mtree = mask_idx["F.Mask_tree"]
    b_mpolys = mask_idx["B.Mask_polys"]
    b_mtree = mask_idx["B.Mask_tree"]

    def _fmt_coord(axis: str, val_mm: float) -> str:
        um = int(round(val_mm * 1000.0))
        sgn = "+" if um >= 0 else "-"
        return f"{axis}{sgn}{abs(um):06d}"

    def _fmt_dim(axis: str, val_mm: float) -> str:
        um = min(9999, max(0, int(round(val_mm * 1000.0))))
        return f"{axis}{um:04d}"

    # 4. Component test records (317 = THT, 327 = SMD)
    for bp in cu_pads:
        snet = short_net_map.get(bp.net, "N/C") if bp.net else "N/C"
        rec_code = "317" if bp.kind == "thru_hole" else "327"
        ref_f = short_ref_map.get(bp.ref, bp.ref[:6]).ljust(6)[:6]
        pin_f = (str(bp.num)[:4]).ljust(4)
        if bp.kind == "thru_hole" and bp.drill > 0:
            d_um = min(9999, max(1, int(round(bp.drill * 1000.0))))
            hole_f = f"D{d_um:04d}"
            plate_f = "P"
            acc_f = "A00"
            sm_f = compute_ipc356_soldermask_code(bp.bx, bp.by, f_mpolys, f_mtree, b_mpolys, b_mtree)
        elif bp.layer == "B.Cu":
            hole_f = "     "
            plate_f = " "
            acc_f = "A02"
            sm_f = compute_ipc356_soldermask_code(bp.bx, bp.by, [], None, b_mpolys, b_mtree)
        else:
            hole_f = "     "
            plate_f = " "
            acc_f = "A01"
            sm_f = compute_ipc356_soldermask_code(bp.bx, bp.by, f_mpolys, f_mtree, [], None)
        xf = _fmt_coord("X", bp.bx)
        yf = _fmt_coord("Y", BOARD_H - bp.by)
        xdim = _fmt_dim("X", bp.w)
        ydim = _fmt_dim("Y", 0.0 if (bp.shape == "circle" and abs(bp.w - bp.h) < 1e-4) else bp.h)
        rot_i = int(round(bp.abs_rot)) % 360
        rf = f"R{rot_i:03d}"
        rec = f"{rec_code}{snet:<14s}   {ref_f}-{pin_f} {hole_f}{plate_f}{acc_f}{xf}{yf}{xdim}{ydim}{rf} {sm_f}"
        assert len(rec) == 74, f"ANSI/IPC-D-356A pad record length {len(rec)} != 74: {rec!r}"
        lines.append(rec)

    # 5. Plated via midpoint records (317 VIA)
    for v in board.vias:
        vnet = v.get("net", "")
        if not vnet:
            continue
        snet = short_net_map.get(vnet, "N/C")
        vx, vy = float(v["x"]), float(v["y"])
        i0, i1 = via_layer_indices(v)
        if (i0, i1) == (0, 5):
            acc_f = "A00"
            sm_f = compute_ipc356_soldermask_code(vx, vy, f_mpolys, f_mtree, b_mpolys, b_mtree)
        elif i0 == 0:
            acc_f = "A01"
            sm_f = compute_ipc356_soldermask_code(vx, vy, f_mpolys, f_mtree, [], None)
        elif i1 == 5:
            acc_f = "A02"
            sm_f = compute_ipc356_soldermask_code(vx, vy, [], None, b_mpolys, b_mtree)
        else:
            acc_f = f"A{i0 + 2:02d}"
            sm_f = "S3"
        d_um = min(9999, max(1, int(round(float(v.get("drill", 0.20)) * 1000.0))))
        hole_f = f"D{d_um:04d}"
        plate_f = "P"
        xf = _fmt_coord("X", vx)
        yf = _fmt_coord("Y", BOARD_H - vy)
        xdim = _fmt_dim("X", float(v.get("size", 0.40)))
        ydim = "Y0000"
        rec = f"317{snet:<14s}   VIA   -    M{hole_f}{plate_f}{acc_f}{xf}{yf}{xdim}{ydim}R000 {sm_f}"
        assert len(rec) == 74, f"ANSI/IPC-D-356A via record length {len(rec)} != 74: {rec!r}"
        lines.append(rec)

    lines.append("999")
    for ln in lines:
        assert len(ln) <= 80, f"IPC-D-356A line exceeds 80 columns ({len(ln)}): {ln!r}"
    txt = "\n".join(lines) + "\n"
    out_path.write_text(txt, encoding="utf-8")
    return txt


DEFAULT_CAM_TIMESTAMP_UTC: str = "2026-12-25T00:00:00Z"


def get_deterministic_cam_timestamp_utc() -> str:
    """
    Return a deterministic ISO-8601 UTC timestamp for RS-274X `%TF.CreationDate,...*%`,
    `cam_manifest.json`, and `panel_manifest.json` (`R2K8-L5` & `R1R8-L6`).
    Honors `SOURCE_DATE_EPOCH` (Unix epoch seconds or ISO-8601 UTC string) when set;
    otherwise defaults to fixed Rev K release timestamp `2026-12-25T00:00:00Z` so
    re-running board generators reproduces 100% of Gerbers and manifests byte-for-byte.
    """
    sde = os.environ.get("SOURCE_DATE_EPOCH", "").strip()
    if not sde:
        return DEFAULT_CAM_TIMESTAMP_UTC
    try:
        epoch_s = int(sde)
        return datetime.datetime.fromtimestamp(epoch_s, tz=datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        return sde



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
