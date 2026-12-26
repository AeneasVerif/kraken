from pcb_common._drc_physical import *

def reconstruct_gerber_layer_polygon(parsed_g: Dict[str, Any]) -> Any:
    """
    Replay ALL RS-274X Gerber primitives (`region`, `flash`, `draw`) in EXACT file stream order,
    applying `%LPD*%` union and `%LPC*%` difference sequentially (grouping consecutive same-polarity
    runs via exact associative Boolean algebra for C++/GEOS speed).
    """
    events = parsed_g.get("events", [])
    if not events:
        # Backward-compatible fallback if a synthetic dict without `events` was passed
        events = (
            [("region", r["pol"], r["pts"]) for r in parsed_g.get("regions", [])]
            + [("flash", f["pol"], f["x"], f["y"], f["ap"]) for f in parsed_g.get("flashes", [])]
            + [("draw", d["pol"], d["x1"], d["y1"], d["x2"], d["y2"], d["w"]) for d in parsed_g.get("draws", [])]
        )

    runs: List[Tuple[str, List[Any]]] = []
    for ev in events:
        kind = ev[0]
        pol = ev[1]
        geom: Optional[Any] = None
        if kind == "region":
            pts = ev[2]
            if len(pts) >= 3:
                p = Polygon(pts)
                if not p.is_valid:
                    p = p.buffer(0)
                if not p.is_empty:
                    geom = p
        elif kind == "flash":
            fx, fy, ap = float(ev[2]), float(ev[3]), ev[4]
            if ap[0] == "C":
                r = float(ap[1]) / 2.0
                if r > 1e-6:
                    geom = Point(fx, fy).buffer(r, quad_segs=16)
            else:
                hw, hh = float(ap[1]) / 2.0, float(ap[2]) / 2.0
                if hw > 1e-6 and hh > 1e-6:
                    geom = box(fx - hw, fy - hh, fx + hw, fy + hh)
        elif kind == "draw":
            x1, y1, x2, y2, w = float(ev[2]), float(ev[3]), float(ev[4]), float(ev[5]), float(ev[6])
            hw = max(1e-5, w / 2.0)
            if math.hypot(x2 - x1, y2 - y1) < 1e-6:
                geom = Point(x1, y1).buffer(hw, quad_segs=12)
            else:
                geom = LineString([(x1, y1), (x2, y2)]).buffer(hw, cap_style=1, quad_segs=10)

        if geom is None or geom.is_empty:
            continue
        if runs and runs[-1][0] == pol:
            runs[-1][1].append(geom)
        else:
            runs.append((pol, [geom]))

    cur_cu: Any = Polygon()
    for pol, geoms in runs:
        batch = unary_union(geoms)
        if not batch.is_valid:
            batch = batch.buffer(0)
        if pol == "D":
            cur_cu = batch if cur_cu.is_empty else cur_cu.union(batch)
        else:
            if not cur_cu.is_empty:
                cur_cu = cur_cu.difference(batch)
        if not cur_cu.is_valid:
            cur_cu = cur_cu.buffer(0)
    return cur_cu


def extract_and_verify_gerber_netlist(
    cam_dir: Path,
    board: RoutedBoard,
    panel_dir: Optional[Path] = None,
    parsed_gerbers_cache: Optional[Dict[str, dict]] = None,
) -> Dict[str, Any]:
    """
    TRUE 6-Layer RS-274X Gerber + Sequential Excellon Physical Polygon Netlist Extractor (R1-C01 / R1-H04):
      - Reconstructs actual physical copper polygons across ALL 6 copper Gerbers (`F_Cu.gtl`, `In1_GND.g1`,
        `In2_Sig.g2`, `In3_Pwr.g3`, `In4_GND.g4`, `B_Cu.gbl`) applying `%LPD*%` union & `%LPC*%` difference
        in exact file stream order!
      - Links copper polygons across layers using ALL plated Excellon `.drl` files (`PTH` + sequential HDI)!
      - Directly verifies on reconstructed physical Gerber copper:
          1. `gerber_shorted_nets == []` (no physical copper component touches pads of >= 2 distinct nets!)
          2. `gerber_open_nets == []` (every multi-pin CAD net lies in ONE physical Gerber+drill component,
             AND re-verifies after subtracting `cam_panel/panel-NPTH_MouseBites.drl` when present!)
          3. `gerber_min_diff_net_clearance_mm >= 0.095` via per-layer STRtree across all 6 layers!
          4. `gerber_min_copper_to_edge_mm >= 0.20` (`BOARD_POLY.exterior.distance(layer_cu) >= 0.20`)!
    """
    cam_dir = Path(cam_dir)
    manifest = json.loads((cam_dir / "cam_manifest.json").read_text(encoding="utf-8"))
    gfiles = manifest["gerber_files"]

    # 1. Reconstruct physical copper geometry on all 6 copper layers
    layer_cu: Dict[str, Any] = {}
    polys_by_lay: Dict[str, List[Polygon]] = {}
    trees_by_lay: Dict[str, Optional[STRtree]] = {}

    for lay in ALL_COPPER_LAYERS:
        if parsed_gerbers_cache is not None and lay in parsed_gerbers_cache:
            pg = parsed_gerbers_cache[lay]
        else:
            gpath = cam_dir / gfiles[lay]
            pg = parse_gerber(gpath) if gpath.exists() else {"events": []}
        cu_geom = reconstruct_gerber_layer_polygon(pg)
        layer_cu[lay] = cu_geom
        plist = _extract_polygons_only(cu_geom)
        polys_by_lay[lay] = plist
        trees_by_lay[lay] = STRtree(plist) if plist else None

    # 2. Parse all plated Excellon drill files with their exact spanned copper layers
    drill_spans: List[Tuple[Tuple[str, ...], List[dict]]] = []
    pth_path = cam_dir / manifest["drill_file"]
    if pth_path.exists():
        drill_spans.append((ALL_COPPER_LAYERS, parse_excellon(pth_path)))
    for uv_entry in manifest.get("microvia_drill_files", []):
        uv_path = cam_dir / uv_entry["file"]
        if uv_path.exists():
            i0, i1 = via_layer_indices({"layers": uv_entry.get("layers", ["F.Cu", "B.Cu"])})
            drill_spans.append((ALL_COPPER_LAYERS[i0 : i1 + 1], parse_excellon(uv_path)))

    def _run_3d_netlist_extraction(cur_polys_by_lay: Dict[str, List[Polygon]], cur_trees: Dict[str, Optional[STRtree]]) -> Tuple[
        List[List[str]],
        List[str],
        List[dict],
        Dict[Tuple[str, int], int],
        Dict[int, Set[str]],
        Dict[str, Set[int]],
        Set[int],
        Set[Tuple[str, int]],
    ]:
        # Assign global node IDs to all 2D copper polygons across all 6 layers
        node_id_of: Dict[Tuple[str, int], int] = {}
        total_nodes = 0
        for lay in ALL_COPPER_LAYERS:
            for idx in range(len(cur_polys_by_lay[lay])):
                node_id_of[(lay, idx)] = total_nodes
                total_nodes += 1

        parent = list(range(total_nodes))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        anchored_2d_nodes: Set[Tuple[str, int]] = set()

        # Link across layers via plated drill barrels
        for span_lays, hits in drill_spans:
            for h in hits:
                barrel = Point(float(h["x"]), float(h["y"])).buffer(float(h["drill"]) / 2.0 + 0.015, quad_segs=10)
                touched_nodes: List[int] = []
                for slay in span_lays:
                    tr = cur_trees.get(slay)
                    if tr is None:
                        continue
                    plist = cur_polys_by_lay[slay]
                    for pidx in tr.query(barrel):
                        ii = int(pidx)
                        if plist[ii].intersects(barrel):
                            touched_nodes.append(node_id_of[(slay, ii)])
                            anchored_2d_nodes.add((slay, ii))
                if len(touched_nodes) >= 2:
                    n0 = touched_nodes[0]
                    for nk in touched_nodes[1:]:
                        union(n0, nk)

        # Map every CAD copper pad (incl. single-pin, fiducials, TPs, MHs, isolated EPADs, NC tabs)
        # to its physical 3D Gerber connected component!
        cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
        nets_by_root: Dict[int, Set[str]] = defaultdict(set)
        isolated_epad_roots: Dict[int, str] = {}
        roots_by_net: Dict[str, Set[int]] = defaultdict(set)
        all_pad_roots: Set[int] = set()
        missing_pad_copper: List[dict] = []

        for bp in cu_pads:
            pad_lays = ALL_COPPER_LAYERS if bp.kind == "thru_hole" else (bp.layer,)
            pt = Point(bp.bx, bp.by)
            probe_disk = pt.buffer(0.025, quad_segs=8)
            hit_root: Optional[int] = None
            for play in pad_lays:
                tr = cur_trees.get(play)
                if tr is None:
                    continue
                plist = cur_polys_by_lay[play]
                for pidx in tr.query(probe_disk):
                    ii = int(pidx)
                    if plist[ii].intersects(probe_disk):
                        anchored_2d_nodes.add((play, ii))
                        r_hit = find(node_id_of[(play, ii)])
                        all_pad_roots.add(r_hit)
                        if hit_root is None:
                            hit_root = r_hit
            if hit_root is None:
                if bp.net:
                    probe_lay = "F.Cu" if bp.kind == "thru_hole" else bp.layer
                    missing_pad_copper.append({"ref": bp.ref, "pin": bp.num, "net": bp.net, "layer": probe_lay})
                continue
            if bp.is_isolated_epad:
                isolated_epad_roots[hit_root] = f"{bp.ref}.{bp.num}"
            elif bp.net:
                nets_by_root[hit_root].add(bp.net)
                roots_by_net[bp.net].add(hit_root)

        shorted_groups: List[List[str]] = []
        for root, nset in sorted(nets_by_root.items(), key=lambda kv: sorted(kv[1])):
            if len(nset) >= 2:
                shorted_groups.append(sorted(nset))
            elif root in isolated_epad_roots and len(nset) >= 1:
                shorted_groups.append(sorted(list(nset) + [f"ISOLATED_EPAD:{isolated_epad_roots[root]}"]))

        pads_count_by_net: Dict[str, int] = defaultdict(int)
        for bp in cu_pads:
            if bp.net:
                pads_count_by_net[bp.net] += 1

        open_nets: List[str] = []
        for net_name, cnt in sorted(pads_count_by_net.items()):
            if cnt < 2:
                continue
            if any(m["net"] == net_name for m in missing_pad_copper) or len(roots_by_net.get(net_name, set())) != 1:
                open_nets.append(net_name)

        root_of_node = {k: find(nid) for k, nid in node_id_of.items()}
        return (
            shorted_groups,
            open_nets,
            missing_pad_copper,
            root_of_node,
            nets_by_root,
            roots_by_net,
            all_pad_roots,
            anchored_2d_nodes,
        )

    (
        shorted_nets,
        open_nets,
        missing_pads,
        root_of_node,
        nets_by_root,
        roots_by_net,
        all_pad_roots,
        anchored_2d_nodes,
    ) = _run_3d_netlist_extraction(polys_by_lay, trees_by_lay)

    # 2B. HARD-ENFORCE ZERO DANGLING VIAS (`gerber_dangling_vias == []`) across ALL `board.vias`
    #     AND ALL net-carrying test points in `IPC-D-356.ipc`!
    gerber_dangling_vias: List[dict] = []
    for v in board.vias:
        vnet = v.get("net", "")
        vx, vy = float(v["x"]), float(v["y"])
        vlays = via_copper_layers(v)
        vd = Point(vx, vy).buffer(0.025, quad_segs=8)
        via_roots: Set[int] = set()
        missing_cu_lays: List[str] = []
        for vlay in vlays:
            tr = trees_by_lay.get(vlay)
            hit_any = False
            if tr is not None:
                plist = polys_by_lay[vlay]
                for pidx in tr.query(vd):
                    ii = int(pidx)
                    if plist[ii].intersects(vd):
                        via_roots.add(root_of_node[(vlay, ii)])
                        hit_any = True
            if not hit_any:
                missing_cu_lays.append(vlay)
        expected_roots = roots_by_net.get(vnet, set()) if vnet else set()
        if (
            missing_cu_lays
            or len(via_roots) != 1
            or (vnet and (len(expected_roots) != 1 or via_roots != expected_roots))
        ):
            gerber_dangling_vias.append({
                "source": "board_via",
                "net": vnet,
                "x": round(vx, 4),
                "y": round(vy, 4),
                "layers": list(v.get("layers", ["F.Cu", "B.Cu"])),
                "kind": v.get("kind", ""),
                "missing_copper_layers": missing_cu_lays,
            })

    ipc_fname_nl = manifest.get("ipc356_file", "")
    ipc_path_nl = cam_dir / ipc_fname_nl if ipc_fname_nl else None
    ipc_d356a_records_checked = 0
    ipc_d356a_mismatch_count = 0
    if ipc_path_nl is not None and ipc_path_nl.exists():
        nname_nl: Dict[str, str] = {}
        ipc_raw_lines = ipc_path_nl.read_text(encoding="utf-8").splitlines()
        for ln_i in ipc_raw_lines:
            if ln_i.startswith("C  NNAME "):
                toks = ln_i[9:].strip().split(None, 1)
                if len(toks) == 2:
                    nname_nl[toks[0].strip()] = toks[1].strip()
        for ln_i in ipc_raw_lines:
            if not ln_i.startswith(("317", "327")) or len(ln_i) < 72:
                continue
            ipc_d356a_records_checked += 1
            snet_i = ln_i[3:17].strip()
            ref_pin_i = ln_i[20:31].strip()
            acc_i = ln_i[38:41]
            if ln_i[41] != "X" or ln_i[49] != "Y":
                ipc_d356a_mismatch_count += 1
                gerber_dangling_vias.append({
                    "source": "ipc_d356a",
                    "net": snet_i or "N/C",
                    "ref_pin": ref_pin_i,
                    "reason": "malformed_74col_xy_prefix",
                    "acc": acc_i,
                })
                continue
            try:
                x_mm_i = int(ln_i[42:49]) / 1000.0
                y_mm_i = round(BOARD_H - (int(ln_i[50:57]) / 1000.0), 4)
            except ValueError:
                ipc_d356a_mismatch_count += 1
                gerber_dangling_vias.append({
                    "source": "ipc_d356a",
                    "net": snet_i or "N/C",
                    "ref_pin": ref_pin_i,
                    "reason": "malformed_74col_xy_digits",
                    "acc": acc_i,
                })
                continue
            if acc_i in ("A00", "A01"):
                play_i = "F.Cu"
            elif acc_i == "A02":
                play_i = "B.Cu"
            elif acc_i.startswith("A") and acc_i[1:].isdigit() and 3 <= int(acc_i[1:]) <= 6:
                play_i = ALL_COPPER_LAYERS[int(acc_i[1:]) - 2]
            else:
                play_i = "F.Cu"
            tr_i = trees_by_lay.get(play_i)
            pd_i = Point(x_mm_i, y_mm_i).buffer(0.030, quad_segs=8)
            hit_roots_i: Set[int] = set()
            if tr_i is not None:
                plist_i = polys_by_lay[play_i]
                for pidx in tr_i.query(pd_i):
                    ii = int(pidx)
                    if plist_i[ii].intersects(pd_i):
                        hit_roots_i.add(root_of_node[(play_i, ii)])
            if not snet_i or snet_i == "N/C":
                if not hit_roots_i or any(bool(nets_by_root.get(r_nc)) for r_nc in hit_roots_i):
                    ipc_d356a_mismatch_count += 1
                    gerber_dangling_vias.append({
                        "source": "ipc_d356a",
                        "net": "N/C",
                        "ref_pin": ref_pin_i,
                        "x": round(x_mm_i, 4),
                        "y": round(y_mm_i, 4),
                        "acc": acc_i,
                    })
                continue
            full_net_i = nname_nl.get(snet_i, snet_i)
            exp_r_i = roots_by_net.get(full_net_i, set())
            if not exp_r_i or not (hit_roots_i & exp_r_i):
                ipc_d356a_mismatch_count += 1
                gerber_dangling_vias.append({
                    "source": "ipc_d356a",
                    "net": full_net_i,
                    "ref_pin": ref_pin_i,
                    "x": round(x_mm_i, 4),
                    "y": round(y_mm_i, 4),
                    "acc": acc_i,
                })

    # 2C. HARD-ENFORCE ZERO ORPHAN COPPER ISLANDS (`gerber_orphan_islands == []`) across ALL 6 layers!
    #     Every copper polygon must belong to a 3D Gerber+Excellon component touching >= 1 real pad/fiducial
    #     OR intentional stepped copper layer-marker, AND be anchored in 2D on its layer by a pad, drill, or marker!
    marker_roots: Set[int] = set()
    for m in board.layer_markers:
        mlay = m["layer"]
        tr_m = trees_by_lay.get(mlay)
        if tr_m is None:
            continue
        wx, wy, ww, wh = m.get("window_rect", (m["x"], m["y"], 1.3, 1.3))
        mbox = box(wx - ww / 2.0, wy - wh / 2.0, wx + ww / 2.0, wy + wh / 2.0)
        plist_m = polys_by_lay[mlay]
        for pidx in tr_m.query(mbox):
            ii = int(pidx)
            if plist_m[ii].area < 2.0 and plist_m[ii].intersects(mbox):
                marker_roots.add(root_of_node[(mlay, ii)])
                anchored_2d_nodes.add((mlay, ii))

    gerber_orphan_islands: List[dict] = []
    for lay in ALL_COPPER_LAYERS:
        for idx, p_cu in enumerate(polys_by_lay[lay]):
            r_cu = root_of_node[(lay, idx)]
            in_valid_3d = (r_cu in all_pad_roots) or (r_cu in marker_roots)
            in_valid_2d = (lay, idx) in anchored_2d_nodes
            if not (in_valid_3d and in_valid_2d):
                cpt = p_cu.centroid
                gerber_orphan_islands.append({
                    "layer": lay,
                    "area_mm2": round(float(p_cu.area), 4),
                    "centroid_xy": [round(float(cpt.x), 3), round(float(cpt.y), 3)],
                    "has_3d_pad_or_marker": in_valid_3d,
                    "has_2d_pad_drill_or_marker": in_valid_2d,
                })

    # 3. Measure exact minimum different-net physical copper clearance across all 6 layers via STRtree!
    min_diff_clr_global = 999.0
    min_diff_clr_by_lay: Dict[str, Optional[float]] = {}
    worst_clr_pair: Optional[dict] = None

    for lay in ALL_COPPER_LAYERS:
        plist = polys_by_lay[lay]
        tr = trees_by_lay[lay]
        if tr is None or len(plist) < 2:
            min_diff_clr_by_lay[lay] = None
            continue
        net_labels: List[str] = []
        for idx in range(len(plist)):
            r = root_of_node[(lay, idx)]
            nset = nets_by_root.get(r, set())
            if not nset:
                net_labels.append("")
            elif len(nset) == 1:
                net_labels.append(next(iter(nset)))
            else:
                net_labels.append("__SHORT__:" + "+".join(sorted(nset)))

        lay_min = 999.0
        large_idxs = [i for i, p in enumerate(plist) if p.area > 10.0]
        small_idxs = [i for i, p in enumerate(plist) if p.area <= 10.0]

        # Query small polygons buffered by 0.35 mm against ALL polygons (small + large!)
        search_r = 0.35
        for i in small_idxs:
            n1 = net_labels[i]
            p1 = plist[i]
            for j_raw in tr.query(p1.buffer(search_r)):
                j = int(j_raw)
                if j == i:
                    continue
                if j in small_idxs and j < i:
                    continue
                n2 = net_labels[j]
                if n1 == n2:
                    continue
                if n1 == "" and n2 == "":
                    continue
                d = float(p1.distance(plist[j]))
                if d < lay_min:
                    lay_min = d
                if d < min_diff_clr_global:
                    min_diff_clr_global = d
                    c_pt = p1.centroid
                    worst_clr_pair = {
                        "layer": lay,
                        "net1": n1 or "(unassigned)",
                        "net2": n2 or "(unassigned)",
                        "clearance_mm": round(d, 4),
                        "near_xy": [round(float(c_pt.x), 3), round(float(c_pt.y), 3)],
                    }

        # Also check Large <-> Large pairs directly (at most 1-2 plane polygons, 0 buffering needed!)
        for idx_a in range(len(large_idxs)):
            ia = large_idxs[idx_a]
            for idx_b in range(idx_a + 1, len(large_idxs)):
                ib = large_idxs[idx_b]
                na, nb = net_labels[ia], net_labels[ib]
                if na == nb or (na == "" and nb == ""):
                    continue
                d = float(plist[ia].distance(plist[ib]))
                if d < lay_min:
                    lay_min = d
                if d < min_diff_clr_global:
                    min_diff_clr_global = d
                    worst_clr_pair = {
                        "layer": lay,
                        "net1": na or "(unassigned)",
                        "net2": nb or "(unassigned)",
                        "clearance_mm": round(d, 4),
                    }

        min_diff_clr_by_lay[lay] = round(lay_min, 4) if lay_min < 999.0 else None

    # 4. Measure physical copper-to-board-edge clearance across all 6 layers (`>= 0.20 mm`, 0 overhangs!)
    board_ext = BOARD_POLY.exterior
    min_edge_global = 999.0
    min_edge_by_lay: Dict[str, Optional[float]] = {}
    outside_area_by_lay: Dict[str, float] = {}

    for lay in ALL_COPPER_LAYERS:
        cu_g = layer_cu[lay]
        if cu_g is None or cu_g.is_empty:
            min_edge_by_lay[lay] = None
            outside_area_by_lay[lay] = 0.0
            continue
        out_diff = cu_g.difference(BOARD_POLY)
        out_a = round(float(out_diff.area), 6) if not out_diff.is_empty else 0.0
        outside_area_by_lay[lay] = out_a
        if out_a > 1e-6:
            d_edge = 0.0
        else:
            d_edge = float(board_ext.distance(cu_g))
        min_edge_by_lay[lay] = round(d_edge, 4)
        if d_edge < min_edge_global:
            min_edge_global = d_edge

    # 5. Re-verify connectivity & 0.000 mm^2 copper cut when `cam_panel/panel-NPTH_MouseBites.drl` exists!
    panel_npth_checked = False
    panel_npth_copper_cut_mm2 = 0.0
    panel_post_mb_open_nets: List[str] = []
    if panel_dir is not None:
        pdir = Path(panel_dir)
        pman_path = pdir / "panel_manifest.json"
        pnpth_path = pdir / "panel-NPTH_MouseBites.drl"
        if pman_path.exists() and pnpth_path.exists():
            panel_npth_checked = True
            pman = json.loads(pman_path.read_text(encoding="utf-8"))
            ph_mm = float(pman["panel_size_mm"]["height"])
            npth_hits = parse_excellon(pnpth_path, board_h=ph_mm)
            local_npth_disks: List[Polygon] = []
            for sb in pman.get("sub_boards", []):
                ox_s = float(sb["origin_x_mm"])
                oy_s = float(sb["origin_y_mm"])
                for h in npth_hits:
                    lx_h = float(h["x"]) - ox_s
                    ly_h = float(h["y"]) - oy_s
                    if -2.0 <= lx_h <= BOARD_W + 2.0 and -2.0 <= ly_h <= BOARD_H + 2.0:
                        local_npth_disks.append(Point(lx_h, ly_h).buffer(float(h["drill"]) / 2.0, quad_segs=12))
            if local_npth_disks:
                npth_union = unary_union(local_npth_disks)
                for lay in ALL_COPPER_LAYERS:
                    if not layer_cu[lay].is_empty and layer_cu[lay].intersects(npth_union):
                        panel_npth_copper_cut_mm2 += float(layer_cu[lay].intersection(npth_union).area)
                if panel_npth_copper_cut_mm2 > 1e-6:
                    post_polys: Dict[str, List[Polygon]] = {}
                    post_trees: Dict[str, Optional[STRtree]] = {}
                    for lay in ALL_COPPER_LAYERS:
                        cut_cu = layer_cu[lay].difference(npth_union) if not layer_cu[lay].is_empty else Polygon()
                        pl = _extract_polygons_only(cut_cu)
                        post_polys[lay] = pl
                        post_trees[lay] = STRtree(pl) if pl else None
                    _, panel_post_mb_open_nets, _, _, _, _, _, _ = _run_3d_netlist_extraction(post_polys, post_trees)

    eff_min_clr = round(min_diff_clr_global, 4) if min_diff_clr_global < 999.0 else None
    eff_min_edge = round(min_edge_global, 4) if min_edge_global < 999.0 else None
    ok = (
        len(shorted_nets) == 0
        and len(open_nets) == 0
        and len(missing_pads) == 0
        and len(gerber_dangling_vias) == 0
        and len(gerber_orphan_islands) == 0
        and len(panel_post_mb_open_nets) == 0
        and panel_npth_copper_cut_mm2 <= 1e-5
        and (eff_min_clr is None or eff_min_clr >= 0.095)
        and (eff_min_edge is None or eff_min_edge >= 0.20)
    )
    return {
        "pass": ok,
        "gerber_shorted_nets": shorted_nets,
        "gerber_open_nets": open_nets,
        "gerber_missing_pad_copper": missing_pads,
        "gerber_dangling_vias": gerber_dangling_vias,
        "gerber_orphan_islands": gerber_orphan_islands,
        "gerber_min_diff_net_clearance_mm": eff_min_clr,
        "gerber_min_diff_net_clearance_by_layer_mm": min_diff_clr_by_lay,
        "gerber_worst_clearance_pair": worst_clr_pair,
        "gerber_min_copper_to_edge_mm": eff_min_edge,
        "gerber_min_copper_to_edge_by_layer_mm": min_edge_by_lay,
        "gerber_outside_board_area_by_layer_mm2": outside_area_by_lay,
        "panel_mousebite_checked": panel_npth_checked,
        "panel_npth_copper_cut_area_mm2": round(panel_npth_copper_cut_mm2, 6),
        "panel_post_mousebite_open_nets": panel_post_mb_open_nets,
        "ipc_d356a_records_checked": ipc_d356a_records_checked,
        "ipc_d356a_net_mismatch_count": ipc_d356a_mismatch_count,
        "_reconstructed_layer_cu": layer_cu,
    }


def verify_ipc_d_356a_from_disk(
    board: RoutedBoard,
    ipc_path: Path,
    parsed_gerbers: Dict[str, dict],
) -> Dict[str, Any]:
    """
    Strict 74-column ANSI/IPC-D-356A Table 3-1 bare-board test netlist parser & verifier reading `ipc_path`
    and `F_Mask.gts` / `B_Mask.gbs` directly from disk:
      - Verifies EVERY line is <= 80 columns, valid IPC-D-356A record prefix (`C  `, `P  `, `317`, `327`, `999`),
        no invalid `P  NNAME` parameter lines, and ends with `999`.
      - Verifies EVERY `317` and `327` test record is exact 74 chars at exact fixed 1-indexed columns `01..74`.
      - Verifies 100% of `317`/`327` records match an actual `BoardPad` or `board.vias` entry within `<= 0.001 mm`
        (and vice versa: 0 missing pads/vias!).
      - Verifies Cols `73-74` soldermask codes (`S0`/`S1`/`S2`/`S3`) match actual reconstructed `F_Mask.gts` &
        `B_Mask.gbs` openings on disk (standard tented routing vias = `S3`, top-exposed SMD/EPAD vias = `S2`,
        bottom-exposed SMD = `S1`, both-exposed PTH M1.4 holes = `S0`)!
    """
    if not ipc_path.exists():
        return {"pass": False, "error": f"missing_file:{ipc_path.name}"}

    raw_lines = ipc_path.read_text(encoding="utf-8").splitlines()
    f_mask_polys = (
        _extract_polygons_only(reconstruct_gerber_layer_polygon(parsed_gerbers["F.Mask"]))
        if "F.Mask" in parsed_gerbers else []
    )
    b_mask_polys = (
        _extract_polygons_only(reconstruct_gerber_layer_polygon(parsed_gerbers["B.Mask"]))
        if "B.Mask" in parsed_gerbers else []
    )
    f_mask_tree = STRtree(f_mask_polys) if f_mask_polys else None
    b_mask_tree = STRtree(b_mask_polys) if b_mask_polys else None

    column_errors: List[dict] = []
    coord_mismatches: List[dict] = []
    mask_mismatches: List[dict] = []
    header_errors: List[dict] = []

    valid_p_keys = {"JOB", "CODE", "UNITS", "TITLE", "NUM", "REV", "VER", "IMAGE", "DIM"}
    nname_map: Dict[str, str] = {}
    rname_map: Dict[str, str] = {}

    non_empty = [ln for ln in raw_lines if ln.strip() != ""]
    if not non_empty or non_empty[-1] != "999":
        header_errors.append({"line": len(raw_lines), "reason": "missing_exact_999_eof"})

    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    pad_pool: Dict[Tuple[str, str], List[Tuple[int, BoardPad]]] = defaultdict(list)
    for pidx, bp in enumerate(cu_pads):
        pad_pool[(bp.ref, str(bp.num)[:4])].append((pidx, bp))
    matched_pad_idxs: Set[int] = set()

    net_vias = [(vidx, v) for vidx, v in enumerate(board.vias) if v.get("net")]
    matched_via_idxs: Set[int] = set()

    rec_317 = 0
    rec_327 = 0
    s_hist: Dict[str, int] = {"S0": 0, "S1": 0, "S2": 0, "S3": 0}
    tented_via_s3_count = 0

    re_hole = re.compile(r"^D\d{4}$")
    re_acc = re.compile(r"^A\d{2}$")
    re_x = re.compile(r"^X[+-]\d{6}$")
    re_y = re.compile(r"^Y[+-]\d{6}$")
    re_w = re.compile(r"^X\d{4}$")
    re_h = re.compile(r"^Y\d{4}$")
    re_r = re.compile(r"^R\d{3}$")

    for lno, ln in enumerate(raw_lines, start=1):
        if len(ln) > 80:
            column_errors.append({"line": lno, "reason": "exceeds_80_cols", "len": len(ln)})
        if not ln:
            header_errors.append({"line": lno, "reason": "blank_line"})
            continue
        if ln == "999":
            continue
        if ln.startswith("C  "):
            if ln.startswith("C  NNAME "):
                toks = ln[9:].strip().split(None, 1)
                if len(toks) == 2:
                    nname_map[toks[0].strip()] = toks[1].strip()
            elif ln.startswith("C  RNAME "):
                toks = ln[9:].strip().split(None, 1)
                if len(toks) == 2:
                    rname_map[toks[0].strip()] = toks[1].strip()
            continue
        if ln.startswith("P  "):
            pkey = ln[3:9].strip().split()[0] if ln[3:].strip() else ""
            if pkey not in valid_p_keys:
                header_errors.append({"line": lno, "reason": f"invalid_P_keyword:{pkey}", "raw": ln})
            continue
        if not ln.startswith(("317", "327")):
            header_errors.append({"line": lno, "reason": "unknown_record_type", "raw": ln[:16]})
            continue

        if len(ln) != 74:
            column_errors.append({"line": lno, "reason": f"len_{len(ln)}_not_74", "raw": ln})
            continue

        rcode = ln[0:3]
        if rcode == "317":
            rec_317 += 1
        else:
            rec_327 += 1

        net14 = ln[3:17]
        sp18_20 = ln[17:20]
        ref6 = ln[20:26]
        dash27 = ln[26]
        pin4 = ln[27:31]
        mid32 = ln[31]
        hole33_37 = ln[32:37]
        plate38 = ln[37]
        acc39_41 = ln[38:41]
        x42_49 = ln[41:49]
        y50_57 = ln[49:57]
        w58_62 = ln[57:62]
        h63_67 = ln[62:67]
        r68_71 = ln[67:71]
        sp72 = ln[71]
        sm73_74 = ln[72:74]

        is_via = (ref6 == "VIA   ")
        col_bad: List[str] = []
        if not net14.strip():
            col_bad.append("empty_net_cols_04_17")
        if sp18_20 != "   ":
            col_bad.append("cols_18_20_not_spaces")
        if not ref6.strip() or ref6[0] == " ":
            col_bad.append("bad_ref_cols_21_26")
        if dash27 != "-":
            col_bad.append(f"col_27_not_dash:{dash27!r}")
        if is_via:
            if pin4 != "    ":
                col_bad.append(f"via_pin_cols_28_31_not_blank:{pin4!r}")
            if mid32 != "M":
                col_bad.append(f"via_col_32_not_M:{mid32!r}")
        else:
            if not pin4.strip() or pin4[0] == " ":
                col_bad.append(f"pad_pin_cols_28_31_bad:{pin4!r}")
            if mid32 not in (" ", "M"):
                col_bad.append(f"pad_col_32_bad:{mid32!r}")

        if rcode == "317":
            if not re_hole.match(hole33_37):
                col_bad.append(f"bad_317_hole_cols_33_37:{hole33_37!r}")
            if plate38 not in ("P", "U"):
                col_bad.append(f"bad_317_plate_col_38:{plate38!r}")
        else:
            if hole33_37 != "     ":
                col_bad.append(f"bad_327_hole_cols_33_37:{hole33_37!r}")
            if plate38 != " ":
                col_bad.append(f"bad_327_plate_col_38:{plate38!r}")
            if acc39_41 not in ("A01", "A02"):
                col_bad.append(f"bad_327_acc_cols_39_41:{acc39_41!r}")

        if not re_acc.match(acc39_41):
            col_bad.append(f"bad_acc:{acc39_41!r}")
        if not re_x.match(x42_49):
            col_bad.append(f"bad_x:{x42_49!r}")
        if not re_y.match(y50_57):
            col_bad.append(f"bad_y:{y50_57!r}")
        if not re_w.match(w58_62):
            col_bad.append(f"bad_w:{w58_62!r}")
        if not re_h.match(h63_67):
            col_bad.append(f"bad_h:{h63_67!r}")
        if not re_r.match(r68_71) or not (0 <= int(r68_71[1:]) <= 359):
            col_bad.append(f"bad_rot:{r68_71!r}")
        if sp72 != " ":
            col_bad.append("col_72_not_space")
        if sm73_74 not in ("S0", "S1", "S2", "S3"):
            col_bad.append(f"bad_sm:{sm73_74!r}")

        if col_bad:
            column_errors.append({"line": lno, "errors": col_bad, "raw": ln})
            continue

        s_hist[sm73_74] += 1
        snet_s = net14.strip()
        full_net = "" if snet_s == "N/C" else nname_map.get(snet_s, snet_s)
        x_mm = int(x42_49[1:]) / 1000.0
        y_gerb_mm = int(y50_57[1:]) / 1000.0
        y_mm = BOARD_H - y_gerb_mm

        # Verify true soldermask code against actual parsed F_Mask.gts & B_Mask.gbs on disk!
        # Single-sided features (A01 = top-only SMD/microvia, A02 = bottom-only SMD/microvia) check only
        # their own surface's soldermask; through-hole features (A00) check both F.Mask and B.Mask!
        acc_num = int(acc39_41[1:])
        if acc_num >= 3:
            exp_sm = "S3"
        elif acc39_41 == "A01":
            exp_sm = compute_ipc356_soldermask_code(x_mm, y_mm, f_mask_polys, f_mask_tree, [], None)
        elif acc39_41 == "A02":
            exp_sm = compute_ipc356_soldermask_code(x_mm, y_mm, [], None, b_mask_polys, b_mask_tree)
        else:
            exp_sm = compute_ipc356_soldermask_code(x_mm, y_mm, f_mask_polys, f_mask_tree, b_mask_polys, b_mask_tree)

        if sm73_74 != exp_sm:
            mask_mismatches.append({
                "line": lno,
                "ref_pin": f"{ref6.strip()}-{pin4.strip()}",
                "x": round(x_mm, 4),
                "y": round(y_mm, 4),
                "acc": acc39_41,
                "actual_sm": sm73_74,
                "expected_sm": exp_sm,
            })

        if is_via:
            if sm73_74 == "S3":
                tented_via_s3_count += 1
            drill_mm = int(hole33_37[1:]) / 1000.0
            best_vi: Optional[int] = None
            best_vd = 999.0
            for vidx, v in net_vias:
                if vidx in matched_via_idxs:
                    continue
                if v.get("net", "") != full_net:
                    continue
                if abs(float(v.get("drill", 0.20)) - drill_mm) > 0.0015:
                    continue
                dx_v = abs(float(v["x"]) - x_mm)
                dy_v = abs(float(v["y"]) - y_mm)
                if dx_v <= 0.0011 and dy_v <= 0.0011:
                    d_v = math.hypot(dx_v, dy_v)
                    if d_v < best_vd:
                        best_vd = d_v
                        best_vi = vidx
            if best_vi is None:
                coord_mismatches.append({
                    "line": lno, "kind": "via", "net": full_net,
                    "x": round(x_mm, 4), "y": round(y_mm, 4), "drill": drill_mm,
                })
            else:
                matched_via_idxs.add(best_vi)
        else:
            sref_s = ref6.strip()
            full_ref = rname_map.get(sref_s, sref_s)
            pin_s = pin4.strip()
            cands = pad_pool.get((full_ref, pin_s), [])
            best_pi: Optional[int] = None
            best_pd = 999.0
            for pidx, bp in cands:
                if pidx in matched_pad_idxs:
                    continue
                bp_net = bp.net if bp.net else ""
                if bp_net != full_net:
                    continue
                dx_p = abs(bp.bx - x_mm)
                dy_p = abs(bp.by - y_mm)
                if dx_p <= 0.0011 and dy_p <= 0.0011:
                    d_p = math.hypot(dx_p, dy_p)
                    if d_p < best_pd:
                        best_pd = d_p
                        best_pi = pidx
            if best_pi is None:
                coord_mismatches.append({
                    "line": lno, "kind": "pad", "ref": full_ref, "pin": pin_s,
                    "net": full_net, "x": round(x_mm, 4), "y": round(y_mm, 4),
                })
            else:
                matched_pad_idxs.add(best_pi)

    unmatched_pads = len(cu_pads) - len(matched_pad_idxs)
    unmatched_vias = len(net_vias) - len(matched_via_idxs)
    ok_ipc = (
        len(header_errors) == 0
        and len(column_errors) == 0
        and len(coord_mismatches) == 0
        and len(mask_mismatches) == 0
        and unmatched_pads == 0
        and unmatched_vias == 0
    )
    return {
        "pass": ok_ipc,
        "record_317_count": rec_317,
        "record_327_count": rec_327,
        "s_code_histogram": s_hist,
        "tented_via_s3_count": tented_via_s3_count,
        "header_error_count": len(header_errors),
        "column_error_count": len(column_errors),
        "coord_mismatch_count": len(coord_mismatches),
        "mask_mismatch_count": len(mask_mismatches),
        "unmatched_pads_count": unmatched_pads,
        "unmatched_vias_count": unmatched_vias,
        "header_errors_sample": header_errors[:8],
        "column_errors_sample": column_errors[:8],
        "coord_mismatches_sample": coord_mismatches[:8],
        "mask_mismatches_sample": mask_mismatches[:8],
    }


def verify_gerbers_from_disk(board: RoutedBoard, out_dir: Path) -> Dict[str, Any]:
    """
    Read ALL 14 RS-274X Gerbers, Excellon .drl, IPC-D-356.ipc, cpl.csv, and .kicad_pcb DIRECTLY FROM DISK
    and verify:
      - Full 6-layer physical Gerber+Excellon netlist extraction (`0` shorts, `0` opens, `>= 0.095 mm`
        physical clearance, `>= 0.20 mm` copper-to-edge clearance, `0.000 mm^2` panel mouse-bite cut)!
      - Every non-net drill/via & trace inside every copper plane has an explicit %LPC*% antipad/cutout!
      - 0 silkscreen strokes hit pads, drills, Edge.Cuts, GT911_COF, or other silk labels!
      - 0 paste apertures on TPs, Fiducials, J_DBG/J_C5_JTAG, Mounting Holes, or DNP components!
      - 45-68% via-clear segmented paste coverage on grounded EPADs with `paste_over_via_area_mm2 == 0.0`!
      - Exact SHA-256 & byte-count parity across `cam_manifest.json` (incl. LF-normalized `cpl.csv` & `IPC-D-356.ipc`)!
    """
    cam_dir = out_dir / "cam"
    manifest = json.loads((cam_dir / "cam_manifest.json").read_text(encoding="utf-8"))
    gfiles = manifest["gerber_files"]
    pth_drills = parse_excellon(cam_dir / manifest["drill_file"])
    microvia_drills: List[dict] = []
    for uv_entry in manifest.get("microvia_drill_files", []):
        uv_path = cam_dir / uv_entry["file"]
        if not uv_path.exists():
            continue
        for h in parse_excellon(uv_path):
            h["layers"] = uv_entry.get("layers", ["F.Cu", "In2.Cu"])
            microvia_drills.append(h)
    drills = pth_drills + microvia_drills
    cu_pads = [bp for bp in board.pads if not bp.is_paste_window]
    comp_by_ref = {c.ref: c for c in board.comps}

    issues: Dict[str, List[dict]] = defaultdict(list)

    # 3A. Verify all 14 Gerber files exist, are non-empty, and match cam_manifest.json SHA-256 & byte size!
    if len(gfiles) < 14:
        issues["missing_gerber_files"].append({"count": len(gfiles), "expected": 14})

    for fname_m, frec in manifest.get("files", {}).items():
        fp_m = cam_dir / fname_m
        if not fp_m.exists():
            issues["missing_manifest_file"].append({"file": fname_m})
            continue
        raw_b = fp_m.read_bytes()
        sha_actual = hashlib.sha256(raw_b).hexdigest()[:16]
        if len(raw_b) != int(frec.get("bytes", -1)) or sha_actual != frec.get("sha256"):
            issues["manifest_hash_or_size_mismatch"].append({
                "file": fname_m,
                "actual_bytes": len(raw_b),
                "manifest_bytes": frec.get("bytes"),
                "actual_sha256": sha_actual,
                "manifest_sha256": frec.get("sha256"),
            })

    # 3A.1. Parse all 14 Gerbers from disk first, then run strict 80-col IPC-D-356A & cpl.csv verification!
    parsed_gerbers: Dict[str, dict] = {}
    for lay, fname in gfiles.items():
        p = cam_dir / fname
        if not p.exists() or p.stat().st_size == 0:
            issues["missing_gerber_files"].append({"layer": lay, "file": fname})
        else:
            parsed_gerbers[lay] = parse_gerber(p)

    ipc_fname = manifest.get("ipc356_file", "")
    ipc_d356_audit: Dict[str, Any] = {"pass": False}
    if not ipc_fname or not (cam_dir / ipc_fname).exists():
        issues["missing_ipc356_netlist"].append({"file": ipc_fname})
    else:
        ipc_d356_audit = verify_ipc_d_356a_from_disk(board, cam_dir / ipc_fname, parsed_gerbers)
        if not ipc_d356_audit.get("pass", False):
            issues["invalid_ipc356_netlist"].append({
                "file": ipc_fname,
                "header_errors": ipc_d356_audit.get("header_error_count", 0),
                "column_errors": ipc_d356_audit.get("column_error_count", 0),
                "coord_mismatches": ipc_d356_audit.get("coord_mismatch_count", 0),
                "mask_mismatches": ipc_d356_audit.get("mask_mismatch_count", 0),
                "unmatched_pads": ipc_d356_audit.get("unmatched_pads_count", 0),
                "unmatched_vias": ipc_d356_audit.get("unmatched_vias_count", 0),
            })

    cpl_path_disk = cam_dir / manifest.get("cpl_file", "cpl.csv")
    if cpl_path_disk.exists():
        with cpl_path_disk.open(encoding="utf-8") as cf_d:
            for row_c in csv.DictReader(cf_d):
                d_ref = row_c.get("Designator", "").strip()
                c_obj = comp_by_ref.get(d_ref)
                if c_obj is not None:
                    fp_kc = resolve_footprint_name(c_obj.footprint) if c_obj.category != "pwr_flag" else ""
                    if c_obj.dnp or _is_bare_copper_feature(c_obj, fp_kc):
                        issues["cpl_includes_excluded_part"].append({"ref": d_ref, "dnp": c_obj.dnp})

    # 3A.2. Run TRUE 6-Layer Gerber + Excellon Physical Polygon Netlist Extraction!
    gerber_netlist_raw = extract_and_verify_gerber_netlist(
        cam_dir, board, panel_dir=out_dir / "cam_panel", parsed_gerbers_cache=parsed_gerbers
    )
    reconstructed_cu = gerber_netlist_raw.pop("_reconstructed_layer_cu", {})
    for s_grp in gerber_netlist_raw["gerber_shorted_nets"]:
        issues["gerber_netlist_short"].append({"shorted_nets": s_grp})
    for o_net in gerber_netlist_raw["gerber_open_nets"]:
        issues["gerber_netlist_open"].append({"net": o_net})
    for m_pad in gerber_netlist_raw["gerber_missing_pad_copper"]:
        issues["gerber_missing_pad_copper"].append(m_pad)
    for d_via in gerber_netlist_raw["gerber_dangling_vias"]:
        issues["gerber_dangling_via"].append(d_via)
    for o_isl in gerber_netlist_raw["gerber_orphan_islands"]:
        issues["gerber_orphan_island"].append(o_isl)
    if (
        gerber_netlist_raw["gerber_min_diff_net_clearance_mm"] is not None
        and gerber_netlist_raw["gerber_min_diff_net_clearance_mm"] < 0.095
    ):
        issues["gerber_diff_net_clearance_violation"].append(
            gerber_netlist_raw["gerber_worst_clearance_pair"]
            or {"min_clearance_mm": gerber_netlist_raw["gerber_min_diff_net_clearance_mm"]}
        )
    if (
        gerber_netlist_raw["gerber_min_copper_to_edge_mm"] is not None
        and gerber_netlist_raw["gerber_min_copper_to_edge_mm"] < 0.20
    ):
        issues["gerber_copper_to_edge_violation"].append({
            "min_copper_to_edge_mm": gerber_netlist_raw["gerber_min_copper_to_edge_mm"],
            "by_layer_mm": gerber_netlist_raw["gerber_min_copper_to_edge_by_layer_mm"],
        })
    if gerber_netlist_raw["panel_npth_copper_cut_area_mm2"] > 1e-5 or gerber_netlist_raw["panel_post_mousebite_open_nets"]:
        issues["panel_mousebite_cuts_board_copper"].append({
            "cut_area_mm2": gerber_netlist_raw["panel_npth_copper_cut_area_mm2"],
            "severed_open_nets": gerber_netlist_raw["panel_post_mousebite_open_nets"],
        })

    # 3B. Verify explicit %LPC*% antipad & trace-cut clearances on EVERY plane layer (In1, In3, In4, F.Cu RF pour)!
    #     Reconstruct the actual Gerber ZONE pour (`zone_only_cu`) from the leading G36/G37 `region` events
    #     before any pad flash or trace draw so same-net pads/escape traces don't mask zone clearance checks,
    #     while stripping `%LPC*%` (Mutation 3) fills in the interior hole regions and fails immediately!
    ant_comp_g = next((c for c in board.comps if c.ref == "ANT1" and not c.dnp), None)
    if ant_comp_g is not None:
        ant1_body_g = Polygon([
            local_to_board(ant_comp_g.x, ant_comp_g.y, ant_comp_g.rot, -ant_comp_g.body_w / 2.0, -ant_comp_g.body_h / 2.0),
            local_to_board(ant_comp_g.x, ant_comp_g.y, ant_comp_g.rot,  ant_comp_g.body_w / 2.0, -ant_comp_g.body_h / 2.0),
            local_to_board(ant_comp_g.x, ant_comp_g.y, ant_comp_g.rot,  ant_comp_g.body_w / 2.0,  ant_comp_g.body_h / 2.0),
            local_to_board(ant_comp_g.x, ant_comp_g.y, ant_comp_g.rot, -ant_comp_g.body_w / 2.0,  ant_comp_g.body_h / 2.0),
        ])
    else:
        ant1_body_g = ANT1_BODY_POLY
    gerber_ant1_min_plane_clr = 999.0
    gerber_ant1_plane_clr_by_lay: Dict[str, Optional[float]] = {}

    plane_antipad_stats: Dict[str, dict] = {}
    for z in board.zones:
        g = parsed_gerbers.get(z.layer)
        if not g:
            continue
        lpc_circles = [
            (fl["x"], fl["y"], fl["ap"][1] / 2.0)
            for fl in g["flashes"] if fl["pol"] == "C" and fl["ap"][0] == "C"
        ]
        lpc_lines = [d for d in g["draws"] if d["pol"] == "C"]
        lpc_rects = [fl for fl in g["flashes"] if fl["pol"] == "C" and fl["ap"][0] == "R"]
        lpc_regions = [r for r in g["regions"] if r["pol"] == "C"]

        zone_events: List[Tuple] = []
        for ev in g.get("events", []):
            if ev[0] != "region":
                break
            zone_events.append(ev)
        zone_only_cu = reconstruct_gerber_layer_polygon({"events": zone_events}) if zone_events else Polygon()
        if not zone_only_cu.is_empty:
            dz_g = round(float(ant1_body_g.distance(zone_only_cu)), 4)
            gerber_ant1_plane_clr_by_lay[z.layer] = dz_g
            if dz_g < gerber_ant1_min_plane_clr:
                gerber_ant1_min_plane_clr = dz_g
            if ant_comp_g is not None and dz_g < 2.80 - 1e-4:
                issues["gerber_ant1_plane_clearance_too_small"].append({
                    "layer": z.layer, "zone": z.name, "clearance_mm": dz_g, "req_min_mm": 2.80,
                })
        else:
            gerber_ant1_plane_clr_by_lay[z.layer] = None

        # Check every non-net via spanning `z.layer` has an open copper-free antipad in `zone_only_cu`!
        missing_via_antipads = 0
        checked_vias = 0
        for v in board.vias:
            if v["net"] == z.net or z.layer not in via_copper_layers(v):
                continue
            if not z.base_poly.contains(Point(v["x"], v["y"])):
                continue
            checked_vias += 1
            r_req = float(v["size"]) / 2.0 + 0.110
            if not zone_only_cu.is_empty and zone_only_cu.intersects(Point(v["x"], v["y"]).buffer(r_req, quad_segs=12)):
                missing_via_antipads += 1
                issues["missing_gerber_lpc_antipad"].append({"layer": z.layer, "via_net": v["net"], "x": v["x"], "y": v["y"]})

        # Check every non-net trace on `z.layer` has an open copper-free clearance moat in `zone_only_cu`!
        missing_trace_cuts = 0
        for s in board.segments:
            if s["layer"] != z.layer or s["net"] == z.net:
                continue
            ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
            if not z.base_poly.intersects(ls):
                continue
            s_check = ls.buffer(s["width"] / 2.0 + 0.125, cap_style=1, quad_segs=8)
            if not zone_only_cu.is_empty and zone_only_cu.intersects(s_check):
                missing_trace_cuts += 1
                issues["missing_gerber_lpc_trace_cut"].append({"layer": z.layer, "net": s["net"]})

        # Check inner-plane layer marker has an explicit LPC clear window in `zone_only_cu`!
        if z.layer in ("In1.Cu", "In3.Cu", "In4.Cu"):
            m_list = [m for m in board.layer_markers if m["layer"] == z.layer]
            if m_list:
                m = m_list[0]
                has_win = (
                    any(
                        math.hypot(fl["x"] - m["x"], fl["y"] - m["y"]) < 0.10 and fl["ap"][1] >= 1.2 and fl["ap"][2] >= 1.1
                        for fl in lpc_rects
                    )
                    or any(
                        Polygon(r["pts"]).contains(Point(m["x"], m["y"])) for r in lpc_regions if len(r["pts"]) >= 3
                    )
                    or (not zone_only_cu.is_empty and not zone_only_cu.intersects(Point(m["x"], m["y"]).buffer(0.45)))
                    or zone_only_cu.is_empty
                )
                if not has_win:
                    issues["missing_layer_marker_lpc_window"].append({"layer": z.layer, "label": m["label"]})

        plane_antipad_stats[z.layer] = {
            "zone": z.name, "net": z.net,
            "checked_non_net_vias": checked_vias,
            "missing_via_antipads": missing_via_antipads,
            "missing_trace_cuts": missing_trace_cuts,
            "lpc_circle_count": len(lpc_circles),
            "lpc_region_hole_count": len(lpc_regions),
            "lpc_line_count": len(lpc_lines),
        }

    # 3C. Verify silkscreen strokes from F_SilkS.gto & B_SilkS.gbo against pads, surface-piercing drills, Edge.Cuts, GT911_COF!
    f_surface_uv = [h for h in microvia_drills if "F.Cu" in h.get("layers", [])]
    b_surface_uv = [h for h in microvia_drills if "B.Cu" in h.get("layers", [])]
    drill_f_pts = [Point(h["x"], h["y"]).buffer(h["drill"] / 2.0 + 0.05) for h in pth_drills + f_surface_uv]
    drill_b_pts = [Point(h["x"], h["y"]).buffer(h["drill"] / 2.0 + 0.05) for h in pth_drills + b_surface_uv]
    drill_union_by_side = {
        "F.SilkS": unary_union(drill_f_pts) if drill_f_pts else Polygon(),
        "B.SilkS": unary_union(drill_b_pts) if drill_b_pts else Polygon(),
    }
    silk_stats: Dict[str, dict] = {}
    for cu_lay, silk_lay in (("F.Cu", "F.SilkS"), ("B.Cu", "B.SilkS")):
        g = parsed_gerbers.get(silk_lay)
        if not g:
            continue
        side_pads = unary_union([bp.poly for bp in cu_pads if bp.kind == "thru_hole" or bp.layer == cu_lay])
        drill_union = drill_union_by_side[silk_lay]
        pad_hits, drill_hits, edge_hits, cof_hits = 0, 0, 0, 0
        for d in g["draws"]:
            if d["pol"] != "D":
                continue
            ls = LineString([(d["x1"], d["y1"]), (d["x2"], d["y2"])]).buffer(d["w"] / 2.0)
            if not BOARD_POLY.covers(ls):
                edge_hits += 1
            if not side_pads.is_empty and side_pads.intersects(ls):
                pad_hits += 1
            if not drill_union.is_empty and drill_union.intersects(ls):
                drill_hits += 1
            if silk_lay == "F.SilkS" and GT911_COF_LANDING_POLY.intersects(ls):
                cof_hits += 1
        if pad_hits:
            issues["gerber_silk_pad_hits"].append({"layer": silk_lay, "count": pad_hits})
        if drill_hits:
            issues["gerber_silk_drill_hits"].append({"layer": silk_lay, "count": drill_hits})
        if edge_hits:
            issues["gerber_silk_outside_edge"].append({"layer": silk_lay, "count": edge_hits})
        if cof_hits:
            issues["gerber_silk_in_gt911_cof"].append({"layer": silk_lay, "count": cof_hits})
        silk_stats[silk_lay] = {
            "stroke_count": len(g["draws"]), "pad_hits": pad_hits,
            "drill_hits": drill_hits, "edge_hits": edge_hits, "cof_hits": cof_hits,
        }

    # 3D. Verify Paste Gerbers: 0% on TP/FID/J_DBG/MH/DNP + 60-70% segmented EPAD paste!
    paste_polys: Dict[str, List[Polygon]] = {"F.Paste": [], "B.Paste": []}
    for play in ("F.Paste", "B.Paste"):
        g = parsed_gerbers.get(play)
        if not g:
            continue
        for fl in g["flashes"]:
            if fl["pol"] != "D":
                continue
            ap = fl["ap"]
            if ap[0] == "C":
                paste_polys[play].append(Point(fl["x"], fl["y"]).buffer(ap[1] / 2.0, quad_segs=12))
            else:
                paste_polys[play].append(box(fl["x"] - ap[1] / 2.0, fl["y"] - ap[2] / 2.0, fl["x"] + ap[1] / 2.0, fl["y"] + ap[2] / 2.0))
        for r in g["regions"]:
            if r["pol"] == "D" and len(r["pts"]) >= 3:
                paste_polys[play].append(Polygon(r["pts"]))

    paste_union = {k: (unary_union(v) if v else Polygon()) for k, v in paste_polys.items()}
    epad_paste_measured: Dict[str, float] = {}
    isolated_epad_paste_measured: Dict[str, float] = {}
    for bp in cu_pads:
        c = comp_by_ref.get(bp.ref)
        play = "B.Paste" if bp.layer == "B.Cu" else "F.Paste"
        pu = paste_union.get(play, Polygon())
        # Check forbidden paste on TP, Fiducial, MH, J_DBG/J_C5_JTAG, DNP, or ISOLATED EPAD (PCF8563BS Pin 11)!
        is_exempt = bool(
            (c and (c.dnp or c.paste_exempt or c.category in ("tp", "fiducial", "mh") or c.ref in ("J_DBG", "J_C5_JTAG")))
            or bp.kind == "thru_hole"
            or bp.is_isolated_epad
        )
        if is_exempt:
            inter = pu.intersection(bp.poly.buffer(-0.02)) if not pu.is_empty else Polygon()
            if bp.is_isolated_epad:
                pct_iso = 100.0 * inter.area / max(1e-6, bp.poly.area)
                isolated_epad_paste_measured[f"{bp.ref}.{bp.num}"] = round(pct_iso, 2)
            if not inter.is_empty and inter.area > 1e-4:
                issues["forbidden_paste_aperture"].append({"ref": bp.ref, "pin": bp.num, "layer": play, "isolated_epad": bp.is_isolated_epad})
        # Check 45-68% via-clear segmented EPAD paste coverage on GROUNDED thermal EPADs (60-70% if 0 thermal vias)!
        elif bp.is_epad and (bp.w * bp.h) >= 1.0:
            inter = pu.intersection(bp.poly) if not pu.is_empty else Polygon()
            pct = 100.0 * inter.area / max(1e-6, bp.poly.area)
            epad_paste_measured[f"{bp.ref}.{bp.num}"] = round(pct, 2)
            has_ep_vias = any(
                bp.layer in via_copper_layers(v) and bp.poly.intersects(Point(v["x"], v["y"]).buffer(v["size"] / 2.0 + 0.08))
                for v in board.vias
            )
            lo_pct = 45.0 if has_ep_vias else 59.5
            if not (lo_pct <= pct <= 70.5):
                issues["epad_paste_coverage_out_of_range"].append({
                    "epad": f"{bp.ref}.{bp.num}", "pct": round(pct, 2), "has_thermal_vias": has_ep_vias,
                })

    # 3D1.5. Verify ZERO paste overlap over ANY open thermal via pad/drill (`paste_over_via_area_mm2 == 0.0`, R1-M04 / R2-L2)!
    wlcsp_refs_set_g = set(board.config.wlcsp_refs)
    wlcsp_pad_centers_g = [(bp.bx, bp.by) for bp in cu_pads if bp.ref in wlcsp_refs_set_g]
    paste_over_via_area = 0.0
    for side_cu, play in (("F.Cu", "F.Paste"), ("B.Cu", "B.Paste")):
        pu = paste_union.get(play, Polygon())
        if pu.is_empty:
            continue
        open_via_disks: List[Polygon] = []
        for v in board.vias:
            if side_cu not in via_copper_layers(v):
                continue
            # Exclude IPC-4761 Type VII copper-filled & capped WLCSP-71 ball-centered microvias/VIPs
            if side_cu == "F.Cu" and any(math.hypot(v["x"] - wx, v["y"] - wy) <= 0.04 for wx, wy in wlcsp_pad_centers_g):
                continue
            open_via_disks.append(Point(v["x"], v["y"]).buffer(float(v["size"]) / 2.0, quad_segs=12))
        if open_via_disks:
            ov_u = unary_union(open_via_disks)
            if pu.intersects(ov_u):
                ov_area = float(pu.intersection(ov_u).area)
                paste_over_via_area += ov_area
                if ov_area > 1e-5:
                    issues["paste_over_via_violation"].append({"layer": play, "overlap_area_mm2": round(ov_area, 6)})
    paste_over_via_area = round(paste_over_via_area, 6)

    # 3D2. Verify ALL F_Mask.gts & B_Mask.gbs opening pairs against cfg.min_inter_mask_web_mm!
    req_mask_web = float(getattr(board.config, "min_inter_mask_web_mm", 0.075))
    inter_mask_web_min: Dict[str, Optional[float]] = {"F.Mask": None, "B.Mask": None}
    for mlay in ("F.Mask", "B.Mask"):
        g = parsed_gerbers.get(mlay)
        if not g:
            continue
        m_items: List[Tuple[bool, float, float, float, Polygon, Tuple[float, float, float, float]]] = []
        for fl in g["flashes"]:
            if fl["pol"] != "D":
                continue
            ap = fl["ap"]
            fx, fy = float(fl["x"]), float(fl["y"])
            if ap[0] == "C":
                r = float(ap[1]) / 2.0
                p = Point(fx, fy).buffer(r, quad_segs=16)
                m_items.append((True, fx, fy, r, p, (fx - r, fy - r, fx + r, fy + r)))
            else:
                hw, hh = float(ap[1]) / 2.0, float(ap[2]) / 2.0
                p = box(fx - hw, fy - hh, fx + hw, fy + hh)
                m_items.append((False, fx, fy, 0.0, p, (fx - hw, fy - hh, fx + hw, fy + hh)))
        for reg in g["regions"]:
            if reg["pol"] == "D" and len(reg["pts"]) >= 3:
                p = Polygon(reg["pts"])
                if p.is_valid and not p.is_empty:
                    cpt = p.centroid
                    m_items.append((False, float(cpt.x), float(cpt.y), 0.0, p, p.bounds))

        n_m = len(m_items)
        if n_m >= 2:
            min_web = 999.0
            for i in range(n_m):
                ic1, x1, y1, r1, p1, b1 = m_items[i]
                for j in range(i + 1, n_m):
                    ic2, x2, y2, r2, p2, b2 = m_items[j]
                    s_lim = max(min_web, req_mask_web + 0.02) if min_web < 999.0 else 999.0
                    if (
                        b1[2] + s_lim < b2[0]
                        or b2[2] + s_lim < b1[0]
                        or b1[3] + s_lim < b2[1]
                        or b2[3] + s_lim < b1[1]
                    ):
                        continue
                    if ic1 and ic2:
                        d = max(0.0, math.hypot(x1 - x2, y1 - y2) - (r1 + r2))
                    else:
                        d = float(p1.distance(p2))
                    if d < min_web:
                        min_web = d
                    if d < req_mask_web - 1e-4:
                        issues["inter_mask_web_violation"].append({
                            "layer": mlay,
                            "gap_mm": round(d, 4),
                            "req_mm": req_mask_web,
                            "pt1": [round(x1, 3), round(y1, 3)],
                            "pt2": [round(x2, 3), round(y2, 3)],
                        })
            inter_mask_web_min[mlay] = round(min_web, 4) if min_web < 999.0 else None

    # 3E. Verify teardrops exist in copper Gerbers!
    gerber_teardrop_count = sum(
        sum(1 for cm in parsed_gerbers[lay]["comments"] if cm.startswith("TEARDROP"))
        for lay in ROUTING_LAYERS if lay in parsed_gerbers
    )
    if len(board.segments) > 0 and gerber_teardrop_count == 0:
        issues["missing_gerber_teardrops"].append({"count": 0})

    # 3F. Verify stepped copper layer markers 1..6 inside Edge.Cuts
    for m in board.layer_markers:
        if not BOARD_POLY.contains(Point(m["x"], m["y"])):
            issues["layer_marker_outside_edge"].append({"layer": m["layer"], "label": m["label"]})

    # 3G. Verify Excellon drill counts (PTH + blind microvia drill files) match vias + PTH pads 100%!
    expected_pth = sum(1 for v in board.vias if v.get("layers", ["F.Cu", "B.Cu"]) == ["F.Cu", "B.Cu"]) + sum(
        1 for bp in cu_pads if bp.kind == "thru_hole" and bp.drill > 0
    )
    expected_uv = sum(1 for v in board.vias if v.get("layers", ["F.Cu", "B.Cu"]) != ["F.Cu", "B.Cu"])
    if len(pth_drills) != expected_pth or len(microvia_drills) != expected_uv:
        issues["drill_count_mismatch"].append({
            "excellon_pth": len(pth_drills), "expected_pth": expected_pth,
            "excellon_microvia": len(microvia_drills), "expected_microvia": expected_uv,
        })

    # 3H. Verify .kicad_pcb stackup thickness (diel3 = 0.180) + DIRECT S-expression pad-rotation,
    #     intra-footprint overlap, B.Cu chirality & 0.000 mm CAD-to-Gerber pad parity audit!
    pcb_path = out_dir / manifest["kicad_pcb"]
    pcb_txt = pcb_path.read_text(encoding="utf-8")
    if "(thickness 0.18)" not in pcb_txt and "(thickness 0.180)" not in pcb_txt:
        issues["kicad_pcb_diel3_not_0p180"].append({"file": manifest["kicad_pcb"]})

    kicad_pcb_audit = verify_kicad_pcb_from_disk(board, pcb_path, parsed_gerbers=parsed_gerbers)
    for k_err, sample_list in kicad_pcb_audit["issues_sample"].items():
        issues[k_err].extend(sample_list)

    eff_gerber_ant1_clr = round(gerber_ant1_min_plane_clr, 4) if gerber_ant1_min_plane_clr < 999.0 else None
    total_errors = sum(len(v) for v in issues.values())
    return {
        "pass": total_errors == 0,
        "total_errors": total_errors,
        "issue_counts": {k: len(v) for k, v in issues.items()},
        "issues_sample": {k: v[:8] for k, v in issues.items()},
        "plane_antipads": plane_antipad_stats,
        "silkscreen_readback": silk_stats,
        "epad_paste_pct": epad_paste_measured,
        "isolated_epad_paste_pct": isolated_epad_paste_measured,
        "paste_over_via_area_mm2": paste_over_via_area,
        "gerber_netlist": gerber_netlist_raw,
        "ipc_d356_audit": ipc_d356_audit,
        "ant1_min_plane_clearance_mm": eff_gerber_ant1_clr,
        "ant1_plane_clearance_by_layer_mm": gerber_ant1_plane_clr_by_lay,
        "gerber_teardrop_count": gerber_teardrop_count,
        "excellon_hole_count": len(drills),
        "excellon_pth_count": len(pth_drills),
        "excellon_microvia_count": len(microvia_drills),
        "inter_mask_web_min_f_mm": inter_mask_web_min["F.Mask"],
        "inter_mask_web_min_b_mm": inter_mask_web_min["B.Mask"],
        "min_inter_mask_web_req_mm": req_mask_web,
        "kicad_pcb_audit": kicad_pcb_audit,
    }


# =============================================================================
# 4. FULL KICAD 8/9 ERC PIN-TYPE MATRIX CHECK (DIRECTLY PARSING .KICAD_SCH!)
# =============================================================================

__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
