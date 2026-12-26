from pcb_common._router_cam_defs import *
from pcb_common._cam_zones_gerber import *
from pcb_common._cam_kicad_ipc import *

def export_synchronized_cam(
    board: RoutedBoard, out_dir: Path, file_prefix: str = ""
) -> Dict[str, Any]:
    """
    Synchronously export ALL production files in a single atomic pass:
      - 14 RS-274X Gerbers (with %LPC*% antipads, real teardrops, mirrored B.SilkS, Fab_Notes.gbr)
      - Excellon drill file (.drl)
      - Pick-and-place (cpl.csv)
      - cam_manifest.json
      - cam_preview.svg (rendered directly by parsing back the exported Gerbers & .drl from disk!)
      - checksheet_1to1.svg (true 1:1 mm printable footprint checksheet!)
      - .kicad_sch & .kicad_pcb & netlist.json
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    cam_dir = out_dir / "cam"
    cam_dir.mkdir(parents=True, exist_ok=True)
    ts = get_deterministic_cam_timestamp_utc()
    cfg = board.config
    pfx = f"{file_prefix}-" if file_prefix else ""

    # Deduplicate identical copper segments once upfront so .kicad_pcb, Gerbers, netlist.json,
    # and board.route_stats["segment_count"] report the exact same deduplicated count (R2K8-L1)!
    clean_segments = deduplicate_segments(board.segments)
    board.segments = clean_segments
    if isinstance(board.route_stats, dict):
        board.route_stats["segment_count"] = len(clean_segments)

    # 1. Write KiCad schematic & PCB
    sch_name = f"{file_prefix or cfg.board_name.lower().replace(' ', '_')}.kicad_sch"
    pcb_name = f"{file_prefix or cfg.board_name.lower().replace(' ', '_')}.kicad_pcb"
    write_kicad_sch(board, out_dir / sch_name)
    write_kicad_pcb(board, out_dir / pcb_name)

    # 2. Build all 14 RS-274X Gerber writers simultaneously
    fn_map = {
        "F.Cu":       (f"{pfx}F_Cu.gtl",      "Copper,L1,Top"),
        "In1.Cu":     (f"{pfx}In1_GND.g1",    "Copper,L2,Inr,Plane"),
        "In2.Cu":     (f"{pfx}In2_Sig.g2",    "Copper,L3,Inr"),
        "In3.Cu":     (f"{pfx}In3_Pwr.g3",    "Copper,L4,Inr,Plane"),
        "In4.Cu":     (f"{pfx}In4_GND.g4",    "Copper,L5,Inr,Plane"),
        "B.Cu":       (f"{pfx}B_Cu.gbl",      "Copper,L6,Bot"),
        "F.Mask":     (f"{pfx}F_Mask.gts",    "Soldermask,Top"),
        "B.Mask":     (f"{pfx}B_Mask.gbs",    "Soldermask,Bot"),
        "F.Paste":    (f"{pfx}F_Paste.gtp",   "Paste,Top"),
        "B.Paste":    (f"{pfx}B_Paste.gbp",   "Paste,Bot"),
        "F.SilkS":    (f"{pfx}F_SilkS.gto",   "Legend,Top"),
        "B.SilkS":    (f"{pfx}B_SilkS.gbo",   "Legend,Bot"),
        "Edge.Cuts":  (f"{pfx}Edge_Cuts.gm1", "Profile,NP"),
        "Dwgs.User":  (f"{pfx}Fab_Notes.gbr", "Other,FabNotes"),
    }
    writers: Dict[str, GerberWriter] = {
        lay: GerberWriter(ffunc, cfg.board_name, ts, rev_str=cfg.rev_str)
        for lay, (_, ffunc) in fn_map.items()
    }

    # 2A. Copper Planes FIRST: export the exact pruned, antipad-subtracted, legal-spoke-unioned
    #     `z.filled_geom` directly as clean single-pass G36/G37 %LPD*% exterior polygons + %LPC*%
    #     interior hole cutouts (`poly.interiors`) — ZERO post-%LPC% spoke draws (eliminates R1-C01 & R2-M9)!
    for z in board.zones:
        w = writers[z.layer]
        w.comment(f"ZONE {z.name} NET={z.net} SPOKES={len(z.thermal_spokes)}")
        for poly in _zone_final_polygons(z):
            w.set_polarity("D")
            w.region([(round(px, 5), round(py, 5)) for px, py in list(poly.exterior.coords)[:-1]])
            if poly.interiors:
                w.set_polarity("C")
                w.comment(f"LPC ZONE_INTERIOR_HOLES={len(poly.interiors)}")
                for ring in poly.interiors:
                    w.region([(round(px, 5), round(py, 5)) for px, py in list(ring.coords)[:-1]])
        w.set_polarity("D")

    # 2B. Pads (Copper, Mask, Paste) — exact 16-vertex roundrect parity & 0.000 mm^2 paste over thermal vias!
    resolved_pads = resolve_epad_paste_windows(board.comps, board.pads, board.vias)
    for bp in resolved_pads:
        if bp.is_paste_window:
            for lay in bp.layers:
                if lay in writers:
                    writers[lay].set_polarity("D")
                    writers[lay].flash_rect(bp.bx, bp.by, bp.w, bp.h, bp.abs_rot)
            continue

        # Copper layers
        cu_targets = list(ALL_COPPER_LAYERS) if bp.kind == "thru_hole" else [bp.layer]
        for clay in cu_targets:
            w = writers[clay]
            w.set_polarity("D")
            w.flash_pad_shape(bp.bx, bp.by, bp.w, bp.h, bp.shape, bp.abs_rot)

        # Mask layers (NSMD expansion = +2 * mask_margin; parallel corner radius offset for roundrect!)
        mask_targets = ["F.Mask", "B.Mask"] if bp.kind == "thru_hole" else (["B.Mask"] if bp.layer == "B.Cu" else ["F.Mask"])
        rc_mask = (0.25 * min(bp.w, bp.h) + bp.mask_margin) if bp.shape == "roundrect" else None
        for mlay in mask_targets:
            if mlay in bp.layers or bp.kind == "thru_hole":
                w = writers[mlay]
                w.set_polarity("D")
                mw = bp.w + 2.0 * bp.mask_margin
                mh = bp.h + 2.0 * bp.mask_margin
                w.flash_pad_shape(bp.bx, bp.by, mw, mh, bp.shape, bp.abs_rot, r_corner=rc_mask)

        # Paste layer (strictly obeying paste_ratio: 0% on TP/FID/J_DBG/MH/DNP/EPAD-main, -10% on large pads!)
        if bp.paste_ratio > 0.0:
            play = "B.Paste" if bp.layer == "B.Cu" else "F.Paste"
            if play in bp.layers:
                w = writers[play]
                w.set_polarity("D")
                sc = math.sqrt(bp.paste_ratio)
                pw, ph = bp.w * sc, bp.h * sc
                w.flash_pad_shape(bp.bx, bp.by, pw, ph, bp.shape, bp.abs_rot)

    # 2C. Routed Copper Segments (deduplicated) + Real Teardrop Polygons + Through-Vias
    clean_segments = deduplicate_segments(board.segments)
    for s in clean_segments:
        w = writers[s["layer"]]
        w.set_polarity("D")
        w.line(s["x1"], s["y1"], s["x2"], s["y2"], s["width"])

    for td in board.teardrops:
        w = writers[td["layer"]]
        w.set_polarity("D")
        w.comment(f"TEARDROP NET={td['net']}")
        w.region(td["poly"])

    # Deduplicate stacked HDI capture-pad flashes per (layer, x, y), keeping max pad size
    via_pad_by_layer_xy: Dict[Tuple[str, float, float], float] = {}
    for v in board.vias:
        for clay in via_copper_layers(v):
            k = (clay, round(v["x"], 4), round(v["y"], 4))
            if k not in via_pad_by_layer_xy or v["size"] > via_pad_by_layer_xy[k]:
                via_pad_by_layer_xy[k] = v["size"]
    for (clay, vx, vy), vsize in via_pad_by_layer_xy.items():
        w = writers[clay]
        w.set_polarity("D")
        w.flash_circle(vx, vy, vsize)

    # 2D. Stepped Copper Layer Markers 1..6 (inside explicit LPC windows on L2/L4/L5!)
    for m in board.layer_markers:
        w = writers[m["layer"]]
        w.set_polarity("D")
        w.comment(f"LAYER_MARKER {m['label']}")
        for st in text_to_strokes(m["label"], m["x"], m["y"], m["size"], mirrored=False):
            w.polyline(st, m["stroke"])

    # 2E. Zero-Collision Silkscreen (F.SilkS & mirrored B.SilkS)
    for sk in board.silkscreen:
        w = writers[sk["layer"]]
        w.set_polarity("D")
        for st in text_to_strokes(sk["text"], sk["x"], sk["y"], sk["size"], mirrored=sk["mirrored"]):
            w.polyline(st, sk["stroke"])
        if sk.get("box_w") and sk.get("box_h"):
            hw, hh = sk["box_w"] / 2.0, sk["box_h"] / 2.0
            cx, cy = sk["x"], sk["y"]
            w.polyline(
                [(cx - hw, cy - hh), (cx + hw, cy - hh), (cx + hw, cy + hh), (cx - hw, cy + hh)],
                sk["stroke"], closed=True,
            )

    # 2F. Edge.Cuts & Fab_Notes.gbr
    writers["Edge.Cuts"].polyline(OUTLINE_POLY_PTS, 0.10, closed=True)
    fab_w = writers["Dwgs.User"]
    fab_w.polyline(OUTLINE_POLY_PTS, 0.15, closed=True)
    for idx, note in enumerate(_build_fab_notes_lines(board)):
        ny = round(2.5 + idx * 2.4, 2)
        for st in text_to_strokes(note, 68.0 + len(note) * 0.34, ny, size=0.90, mirrored=False):
            fab_w.polyline(st, 0.12)

    # Write all 14 Gerbers to disk & record SHA-256 checksums
    file_records: Dict[str, dict] = {}
    for lay, (fname, ffunc) in fn_map.items():
        fpath = cam_dir / fname
        content = writers[lay].render()
        fpath.write_text(content, encoding="utf-8")
        file_records[fname] = {
            "layer": lay,
            "function": ffunc,
            "bytes": len(content.encode("utf-8")),
            "sha256": hashlib.sha256(content.encode("utf-8")).hexdigest()[:16],
        }

    # 3. Excellon Drill Files (PTH through-hole + separate blind microvia drill files when WLCSP HDI is used!)
    def _write_excellon(path: Path, holes_by_dia: Dict[float, List[Tuple[float, float]]], header_note: str) -> str:
        dlines = ["M48", ";FORMAT={-:-/ absolute / metric / decimal}", f";{header_note}", "FMAT,2", "METRIC,TZ"]
        t_ids: Dict[float, int] = {}
        for idx, dia in enumerate(sorted(holes_by_dia.keys()), start=1):
            t_ids[dia] = idx
            dlines.append(f"T{idx}C{dia:.3f}")
        dlines.extend(["%", "G90", "G05"])
        for dia in sorted(holes_by_dia.keys()):
            dlines.append(f"T{t_ids[dia]}")
            for hx, hy in holes_by_dia[dia]:
                dlines.append(f"X{hx:.4f}Y{BOARD_H - hy:.4f}")
        dlines.append("M30")
        txt = "\n".join(dlines) + "\n"
        path.write_text(txt, encoding="utf-8")
        return txt

    base_slug = cfg.board_name.lower().replace(" ", "_")
    drl_name = f"{pfx}{base_slug}.drl"
    pth_by_dia: Dict[float, List[Tuple[float, float]]] = defaultdict(list)
    hdi_by_span: Dict[Tuple[str, str], Dict[float, List[Tuple[float, float]]]] = defaultdict(lambda: defaultdict(list))

    for v in board.vias:
        v_lays = v.get("layers", ["F.Cu", "B.Cu"])
        i0, i1 = via_layer_indices(v)
        if (i0, i1) == (0, 5):
            pth_by_dia[round(v["drill"], 3)].append((v["x"], v["y"]))
        else:
            span_key = (ALL_COPPER_LAYERS[i0], ALL_COPPER_LAYERS[i1])
            hdi_by_span[span_key][round(v["drill"], 3)].append((v["x"], v["y"]))
    for bp in board.pads:
        if bp.kind == "thru_hole" and bp.drill > 0:
            pth_by_dia[round(bp.drill, 3)].append((bp.bx, bp.by))

    drl_txt = _write_excellon(cam_dir / drl_name, pth_by_dia, "TYPE=PLATED,1,6,PTH")
    file_records[drl_name] = {
        "layer": "Drill",
        "function": "Plated,1,6,PTH",
        "bytes": len(drl_txt.encode("utf-8")),
        "sha256": hashlib.sha256(drl_txt.encode("utf-8")).hexdigest()[:16],
        "hole_count": sum(len(v) for v in pth_by_dia.values()),
    }

    # Sequential adjacent-layer HDI drill files (L1-L2 laser microvia, L2-L3 buried laser microvia, L3-L4 buried core via!)
    _span_meta = {
        ("F.Cu", "In1.Cu"):   ("microvia_L1_L2.drl", "Drill_Microvia_L1_L2", "Plated,1,2,Blind",  "TYPE=PLATED,1,2,BLIND_MICROVIA_L1_L2",  "microvia"),
        ("In1.Cu", "In2.Cu"): ("microvia_L2_L3.drl", "Drill_Microvia_L2_L3", "Plated,2,3,Buried", "TYPE=PLATED,2,3,BURIED_MICROVIA_L2_L3", "microvia"),
        ("In2.Cu", "In3.Cu"): ("buried_L3_L4.drl",   "Drill_Buried_L3_L4",   "Plated,3,4,Buried", "TYPE=PLATED,3,4,BURIED_CORE_L3_L4",     "buried"),
    }
    microvia_drill_files: List[dict] = []
    for span_key in sorted(hdi_by_span.keys(), key=lambda k: (_LAYER_ORDER[k[0]], _LAYER_ORDER[k[1]])):
        holes_map = hdi_by_span[span_key]
        if span_key in _span_meta:
            suffix, rec_lay, func_str, hdr_note, via_cls = _span_meta[span_key]
        else:
            l0 = _LAYER_ORDER[span_key[0]] + 1
            l1 = _LAYER_ORDER[span_key[1]] + 1
            suffix = f"blind_L{l0}_L{l1}.drl"
            rec_lay = f"Drill_Blind_L{l0}_L{l1}"
            func_str = f"Plated,{l0},{l1},Blind"
            hdr_note = f"TYPE=PLATED,{l0},{l1},BLIND_L{l0}_L{l1}"
            via_cls = "blind"
        uv_name = f"{pfx}{base_slug}-{suffix}"
        uv_txt = _write_excellon(cam_dir / uv_name, holes_map, hdr_note)
        n_holes = sum(len(v) for v in holes_map.values())
        file_records[uv_name] = {
            "layer": rec_lay,
            "function": func_str,
            "bytes": len(uv_txt.encode("utf-8")),
            "sha256": hashlib.sha256(uv_txt.encode("utf-8")).hexdigest()[:16],
            "hole_count": n_holes,
        }
        microvia_drill_files.append({
            "file": uv_name,
            "layers": [span_key[0], span_key[1]],
            "hole_count": n_holes,
            "via_class": via_cls,
        })

    # 4. Pick-and-Place cpl.csv (JLCPCB format, LF line endings, excluding DNP / TP / Fiducial / MH / PWR_FLAG / NON_BOM_COPPER_PAD!)
    cpl_path = cam_dir / "cpl.csv"
    with cpl_path.open("w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow(["Designator", "Val", "Package", "Mid X", "Mid Y", "Rotation", "Layer"])
        for c in board.comps:
            if c.dnp or c.category in ("tp", "fiducial", "mh", "pwr_flag", "jumper"):
                continue
            fp_key_cpl = resolve_footprint_name(c.footprint)
            if _is_bare_copper_feature(c, fp_key_cpl):
                continue
            wr.writerow([
                c.ref, c.value, fp_key_cpl,
                f"{c.x:.4f}mm", f"{BOARD_H - c.y:.4f}mm", f"{c.rot % 360.0:.1f}",
                "bottom" if c.layer == "B.Cu" else "top",
            ])
    cpl_bytes = cpl_path.read_bytes()
    file_records["cpl.csv"] = {
        "layer": "CPL",
        "function": "PickAndPlace",
        "bytes": len(cpl_bytes),
        "sha256": hashlib.sha256(cpl_bytes).hexdigest()[:16],
    }

    # 4B. Standard IPC-D-356A Bare-Board Electrical Test Netlist (cam/<prefix>-IPC-D-356.ipc)
    ipc_name = f"{pfx}IPC-D-356.ipc" if file_prefix else f"{base_slug}-IPC-D-356.ipc"
    ipc_path = cam_dir / ipc_name
    write_ipc_d_356a(board, ipc_path)
    ipc_bytes = ipc_path.read_bytes()
    file_records[ipc_name] = {
        "layer": "Netlist_IPC356A",
        "function": "IPC-D-356A,BareBoardTest",
        "bytes": len(ipc_bytes),
        "sha256": hashlib.sha256(ipc_bytes).hexdigest()[:16],
    }

    # 5. Machine-readable netlist.json
    hdi_mode = is_hdi_board(cfg, board.vias)
    netlist_payload = {
        "board": {
            "name": cfg.board_name,
            "rev": cfg.rev_str,
            "date": cfg.rev_date,
            "width_mm": BOARD_W,
            "height_mm": BOARD_H,
            "thickness_mm": BOARD_THICKNESS,
            "stackup_code": "IPC2226-TYPE3-6L-2+2+2-HDI" if hdi_mode else "JLC0608H-3313",
            "stackup_nominal_mm": 0.732 if hdi_mode else 0.7988,
            "outline_polygon_mm": OUTLINE_POLY_PTS,
        },
        "route_stats": board.route_stats,
        "components": [
            {
                "ref": c.ref, "value": c.value, "footprint": c.footprint,
                "canonical_footprint": resolve_footprint_name(c.footprint) if c.category != "pwr_flag" else "PWR_FLAG",
                "mpn": c.mpn, "lcsc": c.lcsc, "category": c.category, "subsystem": c.subsystem,
                "dnp": c.dnp, "height_mm": c.height_mm, "rated_v": c.rated_v, "working_v": c.working_v,
                "nom_cap_uf": c.nom_cap_uf, "dielectric": c.dielectric, "tolerance": c.tolerance,
                "placement": {"x": c.x, "y": c.y, "rot": c.rot, "layer": c.layer, "body_w": c.body_w, "body_h": c.body_h},
                "pins": [{"number": p.number, "name": p.name, "net": p.net, "etype": p.etype} for p in c.pins],
            }
            for c in board.comps
        ],
        "nets": board.net_conns,
        "segments": clean_segments,
        "vias": board.vias,
        "teardrop_count": len(board.teardrops),
        "layer_markers": board.layer_markers,
        "silkscreen": board.silkscreen,
    }
    (out_dir / "netlist.json").write_text(json.dumps(netlist_payload, indent=2), encoding="utf-8")

    # 6. Render cam_preview.svg by reading BACK exported RS-274X Gerbers & .drl from disk!
    _render_cam_preview_svg(cam_dir, fn_map, drl_name, out_dir / "cam_preview.svg", cfg.board_name)

    # 7. Render true 1:1 mm printable checksheet_1to1.svg (LAY-22)
    _render_checksheet_1to1_svg(board, out_dir / "checksheet_1to1.svg")

    manifest = {
        "board_name": cfg.board_name,
        "rev": cfg.rev_str,
        "timestamp_utc": ts,
        "kicad_sch": sch_name,
        "kicad_pcb": pcb_name,
        "gerber_files": {lay: fname for lay, (fname, _) in fn_map.items()},
        "drill_file": drl_name,
        "microvia_drill_files": microvia_drill_files,
        "cpl_file": "cpl.csv",
        "ipc356_file": ipc_name,
        "files": file_records,
    }
    (cam_dir / "cam_manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return manifest


def _render_cam_preview_svg(
    cam_dir: Path, fn_map: Dict[str, Tuple[str, str]], drl_name: str, out_svg: Path, title: str
) -> None:
    """Parse exported RS-274X Gerbers + Excellon .drl back from disk and render composite SVG."""
    scale = 12.0
    pad_px = 30
    w_px = int(BOARD_W * scale + 2 * pad_px)
    h_px = int(BOARD_H * scale + 2 * pad_px)

    def sx(x: float) -> float:
        return pad_px + x * scale

    def sy(y: float) -> float:
        return pad_px + y * scale

    svg: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w_px}" height="{h_px}" viewBox="0 0 {w_px} {h_px}">',
        f'<rect width="{w_px}" height="{h_px}" fill="#0f172a"/>',
        f'<text x="{pad_px}" y="20" fill="#e2e8f0" font-family="monospace" font-size="13">'
        f'{html.escape(title)} — RS-274X Read-Back CAM Preview (incl. %LPC*% Antipads &amp; Teardrops)</text>',
    ]

    layer_styles = [
        ("In1.Cu",    "#14532d", 0.35),
        ("In3.Cu",    "#713f12", 0.30),
        ("B.Cu",      "#2563eb", 0.72),
        ("In2.Cu",    "#a855f7", 0.78),
        ("F.Cu",      "#ef4444", 0.85),
        ("B.SilkS",   "#93c5fd", 0.75),
        ("F.SilkS",   "#f8fafc", 0.92),
        ("Edge.Cuts", "#facc15", 1.00),
    ]
    for lay, color, alpha in layer_styles:
        gpath = cam_dir / fn_map[lay][0]
        parsed = parse_gerber(gpath)
        svg.append(f'<g id="{lay}" opacity="{alpha}">')
        for r in parsed["regions"]:
            fill = "#0f172a" if r["pol"] == "C" else color
            pts_str = " ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in r["pts"])
            svg.append(f'<polygon points="{pts_str}" fill="{fill}" stroke="none"/>')
        for d in parsed["draws"]:
            stroke = "#0f172a" if d["pol"] == "C" else color
            svg.append(
                f'<line x1="{sx(d["x1"]):.1f}" y1="{sy(d["y1"]):.1f}" '
                f'x2="{sx(d["x2"]):.1f}" y2="{sy(d["y2"]):.1f}" '
                f'stroke="{stroke}" stroke-width="{max(0.8, d["w"]*scale):.2f}" stroke-linecap="round"/>'
            )
        for fl in parsed["flashes"]:
            fill = "#0f172a" if fl["pol"] == "C" else color
            ap = fl["ap"]
            if ap[0] == "C":
                svg.append(f'<circle cx="{sx(fl["x"]):.1f}" cy="{sy(fl["y"]):.1f}" r="{ap[1]*scale/2:.2f}" fill="{fill}"/>')
            else:
                rw, rh = ap[1] * scale, ap[2] * scale
                svg.append(f'<rect x="{sx(fl["x"])-rw/2:.1f}" y="{sy(fl["y"])-rh/2:.1f}" width="{rw:.2f}" height="{rh:.2f}" fill="{fill}"/>')
        svg.append('</g>')

    # Excellon drill hits
    drills = parse_excellon(cam_dir / drl_name)
    svg.append('<g id="Excellon_Drills">')
    for h in drills:
        svg.append(f'<circle cx="{sx(h["x"]):.1f}" cy="{sy(h["y"]):.1f}" r="{max(1.0, h["drill"]*scale/2):.2f}" fill="#fde047" stroke="#000" stroke-width="0.4"/>')
    svg.append('</g></svg>')
    out_svg.write_text("\n".join(svg) + "\n", encoding="utf-8")


def _render_checksheet_1to1_svg(board: RoutedBoard, out_svg: Path) -> None:
    """Render true 1:1 physical millimeter checksheet SVG (print at 100% scale to verify parts!)."""
    w_mm = BOARD_W + 10.0
    h_mm = BOARD_H + 16.0
    ox, oy = 5.0, 5.0
    svg: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w_mm:.2f}mm" height="{h_mm:.2f}mm" viewBox="0 0 {w_mm:.2f} {h_mm:.2f}">',
        f'<rect width="{w_mm:.2f}" height="{h_mm:.2f}" fill="#ffffff"/>',
        # Exact 1:1 Edge.Cuts outline
        '<polygon points="'
        + " ".join(f"{ox+x:.3f},{oy+y:.3f}" for x, y in OUTLINE_POLY_PTS)
        + '" fill="#f8fafc" stroke="#000000" stroke-width="0.15"/>',
    ]
    # Component pads (F.Cu red, B.Cu blue)
    for bp in board.pads:
        if bp.is_paste_window:
            continue
        col = "#dc2626" if bp.layer == "F.Cu" else ("#2563eb" if bp.layer == "B.Cu" else "#16a34a")
        pts = " ".join(f"{ox+x:.3f},{oy+y:.3f}" for x, y in list(bp.poly.exterior.coords)[:-1])
        svg.append(f'<polygon points="{pts}" fill="{col}" fill-opacity="0.45" stroke="{col}" stroke-width="0.05"/>')
    # Calibration 50.00 mm ruler bar at bottom
    ry = oy + BOARD_H + 6.0
    svg.append(f'<line x1="{ox:.2f}" y1="{ry:.2f}" x2="{ox+50.0:.2f}" y2="{ry:.2f}" stroke="#000" stroke-width="0.25"/>')
    for tick in range(0, 51, 10):
        svg.append(f'<line x1="{ox+tick:.2f}" y1="{ry-1.5:.2f}" x2="{ox+tick:.2f}" y2="{ry+1.5:.2f}" stroke="#000" stroke-width="0.20"/>')
    svg.append(
        f'<text x="{ox:.2f}" y="{ry+4.5:.2f}" font-family="sans-serif" font-size="2.6" fill="#000">'
        f'{html.escape(board.config.board_name)} {html.escape(board.config.rev_str)} — TRUE 1:1 CHECKSHEET (VERIFY BAR = 50.00 mm)</text>'
    )
    svg.append('</svg>')
    out_svg.write_text("\n".join(svg) + "\n", encoding="utf-8")


# =============================================================================
# 9. ONE-CALL BOARD ROUTING & FULL BUILD PIPELINE
# =============================================================================
def _stitch_split_plane_islands(
    router: MultiLayerRouter, zones: List[FilledZone]
) -> bool:
    """
    Post-zone-fill verification & automatic split-plane island stitcher:
    Checks whether heavy signal routing on a split power plane (e.g. In3.Cu VDD_3V3)
    carved any same-net pads/vias into disconnected copper islands in `filled_geom`.
    If so, routes clean copper bridge trace(s) on other routing layers (F.Cu, In2.Cu, B.Cu)
    connecting every isolated island to the main plane component!
    Returns True if any stitching trace/via was added (caller should re-fill zones).
    """
    stitched_any = False
    for z in zones:
        if z.layer not in ("In3.Cu", "In1.Cu", "In4.Cu"):
            continue
        if z.filled_geom is None or z.filled_geom.is_empty:
            continue
        polys = list(z.filled_geom.geoms) if isinstance(z.filled_geom, MultiPolygon) else [z.filled_geom]
        polys = [p for p in polys if p.area >= 0.05]
        if not polys:
            continue

        # Identify which polygon each same-net via & pad touches on z.layer, and build real connectivity
        pnet = z.net
        npads = router.pads_by_net.get(pnet, [])
        nvias = router.vias_by_net.get(pnet, [])
        nsegs = router.segs_by_net.get(pnet, [])
        if len(npads) < 2:
            continue

        P, S, V, Z = len(npads), len(nsegs), len(nvias), len(polys)
        parent = list(range(P + S + V + Z))

        def find(a: int) -> int:
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        p_bufs = [bp.poly.buffer(0.04) for bp in npads]
        z_bufs = [zp.buffer(0.05) for zp in polys]

        for pi, bp in enumerate(npads):
            for vi, v in enumerate(nvias):
                if (bp.kind == "thru_hole" or bp.layer in via_copper_layers(v)) and p_bufs[pi].contains(Point(v["x"], v["y"])):
                    union(pi, P + S + vi)
            if bp.kind == "thru_hole" or bp.layer == z.layer:
                for zi, zb in enumerate(z_bufs):
                    if bp.poly.intersects(zb):
                        union(pi, P + S + V + zi)

        # Stacked Vias <-> Vias (same net, overlapping XY capture pads AND sharing >= 1 copper layer!)
        v_lays_list = [set(via_copper_layers(v)) for v in nvias]
        for vi in range(V):
            for vj in range(vi + 1, V):
                if not (v_lays_list[vi] & v_lays_list[vj]):
                    continue
                if math.hypot(nvias[vi]["x"] - nvias[vj]["x"], nvias[vi]["y"] - nvias[vj]["y"]) <= (nvias[vi]["size"] + nvias[vj]["size"]) / 2.0 + 0.03:
                    union(P + S + vi, P + S + vj)

        for vi, v in enumerate(nvias):
            if z.layer in via_copper_layers(v):
                vp = Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.02)
                for zi, zb in enumerate(z_bufs):
                    if vp.intersects(zb):
                        union(P + S + vi, P + S + V + zi)

        for si, s in enumerate(nsegs):
            slay = s["layer"]
            ep1, ep2 = Point(s["x1"], s["y1"]), Point(s["x2"], s["y2"])
            for pi, bp in enumerate(npads):
                if (bp.kind == "thru_hole" or bp.layer == slay) and (p_bufs[pi].contains(ep1) or p_bufs[pi].contains(ep2)):
                    union(P + si, pi)
            for vi, v in enumerate(nvias):
                if slay in via_copper_layers(v):
                    vr = v["size"] / 2.0 + 0.05
                    if math.hypot(s["x1"] - v["x"], s["y1"] - v["y"]) <= vr or math.hypot(s["x2"] - v["x"], s["y2"] - v["y"]) <= vr:
                        union(P + si, P + S + vi)
            for sj in range(si + 1, S):
                s2 = nsegs[sj]
                if s2["layer"] != slay:
                    continue
                if any(
                    math.hypot(a[0] - b[0], a[1] - b[1]) <= 0.06
                    for a in ((s["x1"], s["y1"]), (s["x2"], s["y2"]))
                    for b in ((s2["x1"], s2["y1"]), (s2["x2"], s2["y2"]))
                ):
                    union(P + si, P + sj)

        # Group pads by real connected component
        cc_map: Dict[int, List[BoardPad]] = defaultdict(list)
        for pi, bp in enumerate(npads):
            cc_map[find(pi)].append(bp)
        ccs = sorted(cc_map.values(), key=lambda lst: -len(lst))
        if len(ccs) <= 1:
            continue

        # Stitch every isolated island back to the main plane component using non-split layers!
        main_pads = ccs[0]
        pref = (0, 1, 3) if z.layer == "In3.Cu" else (1, 2, 0, 3)
        for island_pads in ccs[1:]:
            ok = router._route_components_steiner(
                pnet, island_pads, main_pads, width=0.20, group="plane_stitch",
                prefer_layers=pref, max_expansions=45_000, include_all_plane_vias=False,
            )
            if not ok:
                ok = router._route_components_steiner(
                    pnet, island_pads, main_pads, width=router.cfg.min_trace_w, group="plane_stitch",
                    prefer_layers=(0, 1, 2, 3), max_expansions=55_000, include_all_plane_vias=False,
                )
            if ok:
                stitched_any = True
    return stitched_any


def prune_dangling_plane_vias_and_islands_raw(
    cfg: RouteConfig,
    net_ids: Dict[str, int],
    cu_pads: Sequence[BoardPad],
    segments: Sequence[dict],
    vias: Sequence[dict],
    zones: List[FilledZone],
    layer_markers: Sequence[dict] = (),
    teardrops: Sequence[dict] = (),
) -> Tuple[List[dict], List[FilledZone], List[dict], Dict[str, int]]:
    """
    Build the full 6-layer physical connectivity graph of `(zone_subpolygons + segments + pads + vias)`
    across all nets (especially plane nets `GND`, `VDD_3V3`):
      1. Identify the single main connected component containing each net's primary SMD/THT pads.
      2. Remove ANY zone `MultiPolygon` sub-polygon that is NOT in that main connected component
         (even > 5 mm^2 islands touching a lone stub via!).
      3. Remove ANY via that is NOT in its net's main connected component, plus ANY unused dead-end
         plane stub via (`GND` / `cfg.in3_plane_net`) with zero trace segments and zero pads attached
         that does not tie >= 2 main plane layers together!
      4. If any via was pruned, regenerate teardrops & re-fill zones so antipads heal cleanly, then
         normalize every `z.filled_geom` to the exact `>= 0.05 mm^2` polygon list emitted to `.kicad_pcb` & Gerbers!
    """
    cur_vias = list(vias)
    cur_segs = list(segments)
    cur_zones = list(zones)
    cur_tds = list(teardrops)
    total_pruned_vias = 0
    total_pruned_segs = 0
    total_pruned_islands = 0

    non_Window_pads = [bp for bp in cu_pads if not bp.is_paste_window]
    pads_by_net: Dict[str, List[BoardPad]] = defaultdict(list)
    for bp in non_Window_pads:
        if bp.net:
            pads_by_net[bp.net].append(bp)

    for _pass_idx in range(6):
        segs_by_net_idx: Dict[str, List[Tuple[int, dict]]] = defaultdict(list)
        for g_si, s in enumerate(cur_segs):
            if s.get("net"):
                segs_by_net_idx[s["net"]].append((g_si, s))

        vias_by_net_idx: Dict[str, List[Tuple[int, dict]]] = defaultdict(list)
        for g_vi, v in enumerate(cur_vias):
            if v.get("net"):
                vias_by_net_idx[v["net"]].append((g_vi, v))

        zparts_by_net: Dict[str, List[Tuple[int, int, str, Polygon]]] = defaultdict(list)
        zparts_by_zone: List[List[Polygon]] = []
        for zi_idx, z in enumerate(cur_zones):
            parts = _zone_final_polygons(z, min_area_mm2=0.05)
            zparts_by_zone.append(parts)
            for p_idx, p_poly in enumerate(parts):
                zparts_by_net[z.net].append((zi_idx, p_idx, z.layer, p_poly))

        dead_via_global_idxs: Set[int] = set()
        dead_seg_global_idxs: Set[int] = set()
        dead_zone_parts: Set[Tuple[int, int]] = set()
        target_nets = sorted(set(vias_by_net_idx.keys()) | set(zparts_by_net.keys()) | set(segs_by_net_idx.keys()))

        for net in target_nets:
            npads = pads_by_net.get(net, [])
            nsegs_indexed = segs_by_net_idx.get(net, [])
            nsegs = [s for _, s in nsegs_indexed]
            nvias_indexed = vias_by_net_idx.get(net, [])
            nzparts = zparts_by_net.get(net, [])

            P = len(npads)
            S = len(nsegs)
            V = len(nvias_indexed)
            Z = len(nzparts)
            if P == 0:
                for g_vi, _ in nvias_indexed:
                    dead_via_global_idxs.add(g_vi)
                for g_si, _ in nsegs_indexed:
                    dead_seg_global_idxs.add(g_si)
                for zi_idx, p_idx, _, _ in nzparts:
                    dead_zone_parts.add((zi_idx, p_idx))
                continue

            parent = list(range(P + S + V + Z))

            def find(a: int) -> int:
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a

            def union(a: int, b: int) -> None:
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[ra] = rb

            pad_bufs = [bp.poly.buffer(0.04) for bp in npads]
            z_bufs = [(zlay, zp.buffer(0.04)) for _, _, zlay, zp in nzparts]
            v_lays_list = [set(via_copper_layers(v)) for _, v in nvias_indexed]

            via_has_pad = [False] * V
            via_has_seg = [False] * V
            via_has_stacked_via = [False] * V
            via_pad_layers: List[Set[str]] = [set() for _ in range(V)]
            via_seg_layers: List[Set[str]] = [set() for _ in range(V)]
            via_zone_layers: List[Set[str]] = [set() for _ in range(V)]

            # Stacked / overlapping Vias <-> Vias
            for vi in range(V):
                _, v1 = nvias_indexed[vi]
                for vj in range(vi + 1, V):
                    if not (v_lays_list[vi] & v_lays_list[vj]):
                        continue
                    _, v2 = nvias_indexed[vj]
                    if math.hypot(v1["x"] - v2["x"], v1["y"] - v2["y"]) <= (v1["size"] + v2["size"]) / 2.0 + 0.03:
                        union(P + S + vi, P + S + vj)
                        via_has_stacked_via[vi] = True
                        via_has_stacked_via[vj] = True

            # Pads <-> Vias & Pads <-> Zones
            for pi, bp in enumerate(npads):
                pb = pad_bufs[pi]
                for vi, (_, v) in enumerate(nvias_indexed):
                    if bp.kind != "thru_hole" and bp.layer not in v_lays_list[vi]:
                        continue
                    if pb.contains(Point(v["x"], v["y"])):
                        union(pi, P + S + vi)
                        via_has_pad[vi] = True
                        if bp.kind == "thru_hole":
                            via_pad_layers[vi].update(v_lays_list[vi])
                        else:
                            via_pad_layers[vi].add(bp.layer)
                for zi, (zlay, zbuf) in enumerate(z_bufs):
                    if (bp.kind == "thru_hole" or bp.layer == zlay) and bp.poly.intersects(zbuf):
                        union(pi, P + S + V + zi)

            # Vias <-> Zones
            for vi, (_, v) in enumerate(nvias_indexed):
                vp = Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.02)
                for zi, (zlay, zbuf) in enumerate(z_bufs):
                    if zlay in v_lays_list[vi] and vp.intersects(zbuf):
                        union(P + S + vi, P + S + V + zi)

            # Segments <-> Pads, Vias, Zones, Segments
            seg_lines = [
                (s["layer"], LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]), float(s["width"]))
                for s in nsegs
            ]
            for si, (slay, ls, sw) in enumerate(seg_lines):
                s = nsegs[si]
                pts_end = (Point(s["x1"], s["y1"]), Point(s["x2"], s["y2"]))
                for pi, bp in enumerate(npads):
                    if bp.kind == "thru_hole" or bp.layer == slay:
                        if pad_bufs[pi].contains(pts_end[0]) or pad_bufs[pi].contains(pts_end[1]) or pad_bufs[pi].intersects(ls):
                            union(P + si, pi)
                for vi, (_, v) in enumerate(nvias_indexed):
                    if slay not in v_lays_list[vi]:
                        continue
                    vr = v["size"] / 2.0 + sw / 2.0 + 0.04
                    if float(ls.distance(Point(v["x"], v["y"]))) <= vr:
                        union(P + si, P + S + vi)
                        via_has_seg[vi] = True
                        via_seg_layers[vi].add(slay)
                for zi, (zlay, zbuf) in enumerate(z_bufs):
                    if zlay == slay and zbuf.intersects(ls):
                        union(P + si, P + S + V + zi)
                for sj in range(si + 1, S):
                    slay2, ls2, sw2 = seg_lines[sj]
                    if slay2 != slay:
                        continue
                    if float(ls.distance(ls2)) <= (sw + sw2) / 2.0 + 0.04:
                        union(P + si, P + sj)

            # Identify single main connected component containing the net's primary pads
            pad_counts_by_root: Dict[int, int] = defaultdict(int)
            for pi in range(P):
                pad_counts_by_root[find(pi)] += 1
            main_root = max(pad_counts_by_root.keys(), key=lambda r: (pad_counts_by_root[r], -r))

            # Mark ANY zone sub-polygon NOT in `main_root` for removal!
            for zi, (zi_idx, p_idx, zlay, _) in enumerate(nzparts):
                if find(P + S + V + zi) != main_root:
                    dead_zone_parts.add((zi_idx, p_idx))

            # Record which main-component zone layers each via actually touches
            for vi, (_, v) in enumerate(nvias_indexed):
                vp = Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.02)
                for zi, (zi_idx, p_idx, zlay, _) in enumerate(nzparts):
                    if (zi_idx, p_idx) in dead_zone_parts:
                        continue
                    if zlay in v_lays_list[vi] and vp.intersects(z_bufs[zi][1]):
                        via_zone_layers[vi].add(zlay)

            # Mark ANY dangling / dead-end / single-layer-only stub PTH via for removal (R1-L16)!
            # (Never prune intermediate/buried vias of a connected stacked 2+2+2 HDI via tower!)
            is_single_plane_pwr = (net == cfg.in3_plane_net and net != "GND")
            net_dead_via_local: Set[int] = set()
            for vi, (g_vi, v) in enumerate(nvias_indexed):
                active_cu_layers = via_pad_layers[vi] | via_seg_layers[vi] | via_zone_layers[vi]
                is_pth_full = (v.get("layers", ["F.Cu", "B.Cu"]) == ["F.Cu", "B.Cu"])
                if find(P + S + vi) != main_root:
                    dead_via_global_idxs.add(g_vi)
                    net_dead_via_local.add(vi)
                elif (
                    is_pth_full
                    and (not via_has_stacked_via[vi])
                    and len(active_cu_layers) < 2
                ):
                    # R1-L16: PTH via touching copper on <= 1 layer connects ZERO layers together!
                    dead_via_global_idxs.add(g_vi)
                    net_dead_via_local.add(vi)
                elif (
                    is_single_plane_pwr
                    and (not via_has_seg[vi])
                    and (not via_has_pad[vi])
                    and (not via_has_stacked_via[vi])
                ):
                    dead_via_global_idxs.add(g_vi)
                    net_dead_via_local.add(vi)
                elif (
                    net == "GND"
                    and (not via_has_seg[vi])
                    and (not via_has_pad[vi])
                    and (not via_has_stacked_via[vi])
                    and len(via_zone_layers[vi]) < 2
                ):
                    dead_via_global_idxs.add(g_vi)
                    net_dead_via_local.add(vi)

            # If caller passed a mutable `segments` list, also trim any dead-end stub segment
            # whose endpoint was ONLY anchored by a pruned stub via (keeping 0 floating endpoints!).
            if isinstance(segments, list) and S > 0:
                zone_bufs_kept = [
                    (zlay, z_bufs[zi][1])
                    for zi, (zi_idx, p_idx, zlay, _) in enumerate(nzparts)
                    if (zi_idx, p_idx) not in dead_zone_parts
                ]
                for si, (g_si, s) in enumerate(nsegs_indexed):
                    if find(P + si) != main_root:
                        dead_seg_global_idxs.add(g_si)
                        continue
                    slay = s["layer"]
                    for ex, ey in ((s["x1"], s["y1"]), (s["x2"], s["y2"])):
                        ep = Point(ex, ey)
                        touched = False
                        for pi, bp in enumerate(npads):
                            if (bp.kind == "thru_hole" or bp.layer == slay) and pad_bufs[pi].contains(ep):
                                touched = True
                                break
                        if not touched:
                            for vi, (_, v) in enumerate(nvias_indexed):
                                if vi in net_dead_via_local or slay not in v_lays_list[vi]:
                                    continue
                                if math.hypot(ex - v["x"], ey - v["y"]) <= v["size"] / 2.0 + 0.05:
                                    touched = True
                                    break
                        if not touched:
                            for zlay, zbuf in zone_bufs_kept:
                                if zlay == slay and zbuf.contains(ep):
                                    touched = True
                                    break
                        if not touched:
                            for sj, (g_sj, s2) in enumerate(nsegs_indexed):
                                if sj == si or g_sj in dead_seg_global_idxs or s2["layer"] != slay:
                                    continue
                                ls2 = seg_lines[sj][1]
                                if float(ls2.distance(ep)) <= max(s["width"], s2["width"]) / 2.0 + 0.05:
                                    touched = True
                                    break
                        if not touched:
                            dead_seg_global_idxs.add(g_si)
                            break

        if dead_zone_parts:
            total_pruned_islands += len(dead_zone_parts)
            for zi_idx, z in enumerate(cur_zones):
                kept = [
                    p for p_idx, p in enumerate(zparts_by_zone[zi_idx])
                    if (zi_idx, p_idx) not in dead_zone_parts
                ]
                z.filled_geom = unary_union(kept) if kept else Polygon()
                if z.thermal_spokes and not z.filled_geom.is_empty:
                    fg_prep = prep(z.filled_geom)
                    z.thermal_spokes = [
                        sp for sp in z.thermal_spokes
                        if fg_prep.intersects(LineString([(sp[0], sp[1]), (sp[2], sp[3])]).buffer(sp[4] / 2.0))
                    ]
                elif z.filled_geom.is_empty:
                    z.thermal_spokes = []

        if (dead_via_global_idxs or dead_seg_global_idxs) and _pass_idx < 5:
            total_pruned_vias += len(dead_via_global_idxs)
            total_pruned_segs += len(dead_seg_global_idxs)
            if dead_via_global_idxs:
                cur_vias = [v for g_vi, v in enumerate(cur_vias) if g_vi not in dead_via_global_idxs]
            if dead_seg_global_idxs:
                cur_segs = [s for g_si, s in enumerate(cur_segs) if g_si not in dead_seg_global_idxs]
            cur_tds = generate_teardrops(non_Window_pads, cur_segs, cur_vias, cfg=cfg, layer_markers=layer_markers)
            cur_zones = fill_copper_zones(
                cfg, net_ids, non_Window_pads, cur_segs, cur_vias, layer_markers, teardrops=cur_tds
            )
            continue
        break

    if isinstance(segments, list) and len(cur_segs) != len(segments):
        segments[:] = cur_segs

    # Final canonical normalization of `z.filled_geom` so `.kicad_pcb` & Gerbers share 100% identical polygon lists!
    for z in cur_zones:
        final_parts = _zone_final_polygons(z, min_area_mm2=0.05)
        if not final_parts:
            z.filled_geom = Polygon()
        elif len(final_parts) == 1:
            z.filled_geom = final_parts[0]
        else:
            z.filled_geom = MultiPolygon(final_parts)

    return cur_vias, cur_zones, cur_tds, {
        "pruned_dangling_vias": total_pruned_vias,
        "pruned_stub_segments": total_pruned_segs,
        "pruned_orphan_zone_islands": total_pruned_islands,
    }


def prune_dangling_plane_vias_and_islands(board: RoutedBoard) -> Dict[str, int]:
    """In-place post-zone cleanup on a `RoutedBoard` eliminating 100% of dangling vias & orphan islands."""
    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    new_vias, new_zones, new_tds, pstats = prune_dangling_plane_vias_and_islands_raw(
        board.config,
        board.net_ids,
        cu_pads,
        board.segments,
        board.vias,
        board.zones,
        layer_markers=board.layer_markers,
        teardrops=board.teardrops,
    )
    board.vias = new_vias
    board.zones = new_zones
    board.teardrops = new_tds
    board.pads = resolve_epad_paste_windows(board.comps, cu_pads, board.vias)
    board.route_stats["via_count"] = len(board.vias)
    board.route_stats["teardrop_count"] = len(board.teardrops)
    board.route_stats["zone_count"] = len(board.zones)
    board.route_stats.update(pstats)
    return pstats


def route_board(comps: List[CompDef], config: RouteConfig) -> RoutedBoard:
    """
    Execute the complete Rev I physical CAD pipeline on `comps`:
      1. Multi-layer A* pad-to-pad routing (all 5 priorities + 4-ring WLCSP 2-step microvia HDI)
      2. Segment deduplication + preliminary zone fill & automatic split-plane island stitching
      3. Stepped copper layer markers 1..6 placement (AFTER all routing & stitching -> 0 marker collisions!)
      4. Strict STRtree-clearance-checked teardrop generation (>= 0.115 mm to all foreign copper!)
      5. Final Boolean zone fill subtracting foreign teardrops (>= 0.150 mm!), morphological sliver
         pruning, connected-component orphan filtering, and collision-free thermal-relief spokes!
      6. Via-free segmented EPAD paste aperture generation (0.000 mm^2 paste over open thermal vias!)
      7. Zero-collision vector silkscreen auto-placement
    """
    router = MultiLayerRouter(comps, config)
    stats = router.route_all()
    router.segments = deduplicate_segments(router.segments)

    # Stitch any split In3.Cu/plane islands BEFORE placing layer markers & teardrops!
    zones_pre = fill_copper_zones(config, router.net_ids, router.cu_pads, router.segments, router.vias, [])
    for _ in range(3):
        if not _stitch_split_plane_islands(router, zones_pre):
            break
        router.segments = deduplicate_segments(router.segments)
        zones_pre = fill_copper_zones(config, router.net_ids, router.cu_pads, router.segments, router.vias, [])

    markers = place_stepped_layer_markers(router.cu_pads, router.vias, router.segments)
    teardrops = generate_teardrops(router.cu_pads, router.segments, router.vias, cfg=config, layer_markers=markers)
    zones = fill_copper_zones(
        config, router.net_ids, router.cu_pads, router.segments, router.vias, markers, teardrops=teardrops
    )
    if _stitch_split_plane_islands(router, zones):
        router.segments = deduplicate_segments(router.segments)
        markers = place_stepped_layer_markers(router.cu_pads, router.vias, router.segments)
        teardrops = generate_teardrops(router.cu_pads, router.segments, router.vias, cfg=config, layer_markers=markers)
        zones = fill_copper_zones(
            config, router.net_ids, router.cu_pads, router.segments, router.vias, markers, teardrops=teardrops
        )

    router.vias, zones, teardrops, prune_stats = prune_dangling_plane_vias_and_islands_raw(
        config, router.net_ids, router.cu_pads, router.segments, router.vias, zones,
        layer_markers=markers, teardrops=teardrops,
    )
    stats.update(prune_stats)
    resolved_pads = resolve_epad_paste_windows(comps, router.pads, router.vias)
    silk = place_silkscreen(config, comps, router.cu_pads, router.vias)
    stats["segment_count"] = len(router.segments)
    stats["via_count"] = len(router.vias)
    stats["teardrop_count"] = len(teardrops)
    stats["silkscreen_count"] = len(silk)
    stats["zone_count"] = len(zones)

    return RoutedBoard(
        config=config,
        comps=comps,
        net_ids=router.net_ids,
        net_conns=router.net_conns,
        pads=resolved_pads,
        segments=router.segments,
        vias=router.vias,
        zones=zones,
        teardrops=teardrops,
        layer_markers=markers,
        silkscreen=silk,
        route_stats=stats,
    )


# =============================================================================
# 10. STANDARDIZED 2x1 SMT ASSEMBLY PANEL EXPORTER (Q4 GUARDRAIL #2 COMPLIANT)
# =============================================================================
def _magsafe_arc_cutout_polygons() -> List[Polygon]:
    """Return the exact 4 MagSafe arc cutout slot polygons carved out of the 62.8 x 45.5 mm board."""
    cx, cy = MAGSAFE_RING["cx"], MAGSAFE_RING["cy"]
    ring = Point(cx, cy).buffer(MAGSAFE_RING["r_out"], quad_segs=32).difference(
        Point(cx, cy).buffer(MAGSAFE_RING["r_in"], quad_segs=32)
    )
    slots = ring.intersection(box(0.0, 0.0, BOARD_W, BOARD_H)).difference(BOARD_POLY)
    geoms = list(slots.geoms) if isinstance(slots, MultiPolygon) else ([slots] if isinstance(slots, Polygon) else [])
    return [g for g in geoms if not g.is_empty and g.area > 5.0]



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
