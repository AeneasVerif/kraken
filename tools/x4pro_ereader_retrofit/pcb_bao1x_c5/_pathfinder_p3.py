from _pathfinder_defs import *

class _PathFinderP3Mixin:
    def close_rf_stitch_gaps(self, max_allowed_mm: float = 1.18) -> int:
        """Post-routing fine 0.025mm-grid RF CPWG GND stitch gap closer (zero perturbation to PathFinder!)."""
        self._rebuild_flat_lists()
        added = 0

        def _gnd_fcu_vias():
            return [
                (v["x"], v["y"]) for v in self.vias_by_net.get("GND", [])
                if "F.Cu" in via_copper_layers(v) and "In1.Cu" in via_copper_layers(v)
            ]

        for _ in range(12):
            gv = _gnd_fcu_vias()
            worst_d = 0.0
            worst_pt = None
            for rf_net in self.cfg.rf_nets:
                for s in self.segs_by_net.get(rf_net, []):
                    L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
                    n_st = max(2, int(math.ceil(L / 0.25)) + 1)
                    for k in range(n_st):
                        t = k / max(1, n_st - 1)
                        px = s["x1"] + (s["x2"] - s["x1"]) * t
                        py = s["y1"] + (s["y2"] - s["y1"]) * t
                        if ANT_KEEPOUT_POLY.buffer(0.25).contains(Point(px, py)):
                            continue
                        d_g = min((math.hypot(px - gx, py - gy) for gx, gy in gv), default=999.0)
                        if d_g > worst_d:
                            worst_d = d_g
                            worst_pt = (px, py)
            if worst_pt is None or worst_d <= max_allowed_mm:
                break
            wx, wy = worst_pt
            cands = []
            step = 0.025
            n_r = int(math.ceil(1.22 / step))
            for dy_i in range(-n_r, n_r + 1):
                for dx_i in range(-n_r, n_r + 1):
                    vx = round(round(wx / step) * step + dx_i * step, 4)
                    vy = round(round(wy / step) * step + dy_i * step, 4)
                    d = math.hypot(vx - wx, vy - wy)
                    if 0.34 <= d <= 1.22:
                        cands.append((d, vx, vy))
            cands.sort()
            placed = False
            for d, vx, vy in cands:
                if self._pf_exact_via_legal(vx, vy, "GND"):
                    self._pf_add_via("GND", vx, vy, kind="rf_cpwg_stitch", locked=True)
                    self._rebuild_flat_lists()
                    added += 1
                    placed = True
                    print(f"      [PostRFStitch] Added GND stitch via at ({vx:.3f},{vy:.3f}), d={d:.3f}mm to ({wx:.2f},{wy:.2f})")
                    break
            if not placed:
                break
        return added

    def stitch_split_planes(self, zones) -> int:
        stitched = 0
        self._rebuild_flat_lists()
        plane_nets = ["GND", self.cfg.in3_plane_net] if self.cfg.enable_in3_plane else ["GND"]
        usb_set = {n for dp in self.cfg.diff_pairs for n in dp}

        for pnet in plane_nets:
            npads = self.pads_by_net.get(pnet, [])
            if len(npads) < 2:
                continue
            ccs, find, z_polys, _ = self._zone_ccs(pnet, zones)
            if len(ccs) <= 1:
                continue
            nsegs = list(self.segs_by_net.get(pnet, []))
            nvias = list(self.vias_by_net.get(pnet, []))
            P, S, V, Z = len(npads), len(nsegs), len(nvias), len(z_polys)
            is_in3 = (pnet == self.cfg.in3_plane_net)
            pref = (0, 1, 3) if is_in3 else (1, 2, 0, 3)
            main_pads = ccs[0]
            main_roots = {find(npads.index(p)) for p in main_pads}
            main_z_polys = [zp for zi, (zl, zp) in enumerate(z_polys) if zl == "In3.Cu" and find(P + S + V + zi) in main_roots]
            z_main_safe = unary_union(main_z_polys).buffer(-0.20) if main_z_polys else None
            main_landing_cells = []
            if is_in3 and z_main_safe is not None and not z_main_safe.is_empty:
                zm_p = prep(z_main_safe)
                x0, y0, x1, y1 = z_main_safe.bounds
                for gy in range(max(1, int(y0 / self.res)), min(self.ny - 2, int(y1 / self.res)) + 1, 2):
                    for gx in range(max(1, int(x0 / self.res)), min(self.nx - 2, int(x1 / self.res)) + 1, 2):
                        if not self.hard_via_blk[gy, gx] and self.route_via_occ[gy, gx] == 0:
                            mx, my = gx * self.res, gy * self.res
                            if zm_p.contains(Point(mx, my)) and self._pf_exact_via_legal(mx, my, pnet):
                                main_landing_cells.append((2, gx, gy, (mx, my)))

            plane_excl = {"GND", pnet}
            for isl_pads in ccs[1:]:
                isl_roots = {find(npads.index(p)) for p in isl_pads}
                isl_vias = [v for vi, v in enumerate(nvias) if find(P + S + vi) in isl_roots]
                isl_z_polys = [zp for zi, (zl, zp) in enumerate(z_polys) if zl == "In3.Cu" and find(P + S + V + zi) in isl_roots]
                isl_landing_cells = []
                if is_in3 and isl_z_polys:
                    z_isl_safe = unary_union(isl_z_polys).buffer(-0.18)
                    if z_isl_safe is not None and not z_isl_safe.is_empty:
                        zi_p = prep(z_isl_safe)
                        ix0, iy0, ix1, iy1 = z_isl_safe.bounds
                        for gy in range(max(1, int(iy0 / self.res)), min(self.ny - 2, int(iy1 / self.res)) + 1, 2):
                            for gx in range(max(1, int(ix0 / self.res)), min(self.nx - 2, int(ix1 / self.res)) + 1, 2):
                                if not self.hard_via_blk[gy, gx] and self.route_via_occ[gy, gx] == 0:
                                    mx, my = gx * self.res, gy * self.res
                                    if zi_p.contains(Point(mx, my)) and self._pf_exact_via_legal(mx, my, pnet):
                                        isl_landing_cells.append((2, gx, gy, (mx, my)))

                self._pf_unstamp_own_pads_and_routes(pnet)
                start_map, goal_map = {}, {}
                try:
                    for pa in isl_pads:
                        for li, gx, gy, pt in self._pf_pad_escapes(pa):
                            start_map.setdefault((li, gx, gy), pt)
                    for pb in main_pads:
                        for li, gx, gy, pt in self._pf_pad_escapes(pb):
                            goal_map.setdefault((li, gx, gy), pt)
                    for vi, v in enumerate(nvias):
                        r_v = find(P + S + vi)
                        vgx, vgy = self._to_grid(v["x"], v["y"])
                        v_lis = via_routing_layer_indices(v)
                        for li in v_lis:
                            if li not in pref and not (r_v in isl_roots and li in v_lis):
                                continue
                            if self.hard_occ[li, vgy, vgx] == 0 and not self.static_blocked[li, vgy, vgx]:
                                if r_v in isl_roots:
                                    start_map.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                                elif r_v in main_roots:
                                    goal_map.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                    for li_i, gx_i, gy_i, pt_i in isl_landing_cells:
                        start_map.setdefault((li_i, gx_i, gy_i), pt_i)
                    for li_m, gx_m, gy_m, pt_m in main_landing_cells:
                        if (li_m, gx_m, gy_m) not in start_map:
                            goal_map.setdefault((li_m, gx_m, gy_m), pt_m)
                    best_b = min(main_pads, key=lambda pb: min(math.hypot(pa.bx - pb.bx, pa.by - pb.by) for pa in isl_pads))
                    path = self._pf_astar(
                        list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                        present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=400_000, ignore_hist=True, avoid_in3=is_in3,
                    )
                finally:
                    self._pf_restamp_own_pads_and_routes(pnet)
                if path is not None:
                    sp = start_map.get(path[0], (isl_pads[0].bx, isl_pads[0].by))
                    ep = goal_map.get(path[-1], (main_pads[0].bx, main_pads[0].by))
                    if self._pf_commit_path(pnet, path, sp, ep, 0.10, "plane_stitch", strict=True, locked=False):
                        self._pf_sync_net_stamps(pnet)
                        self._rebuild_flat_lists()
                        stitched += 1
                    continue

                # Strategy B (In3.Cu Plane Healing): Evict slicing In3.Cu signal traces around this island!
                pts_i = [(p.bx, p.by) for p in isl_pads] + [(v["x"], v["y"]) for v in isl_vias]
                if is_in3:
                    z_isl_u = unary_union(isl_z_polys) if isl_z_polys else None
                    in3_slicers = {}
                    for seg in self.segments:
                        on = seg["net"]
                        if seg["layer"] != "In3.Cu" or on in self.locked_nets or on in plane_excl:
                            continue
                        mx, my = (seg["x1"] + seg["x2"]) * 0.5, (seg["y1"] + seg["y2"]) * 0.5
                        d = min(math.hypot(mx - px, my - py) for px, py in pts_i)
                        if z_isl_u is not None:
                            d = min(d, float(z_isl_u.distance(Point(mx, my))))
                        if d < 3.5 and (on not in in3_slicers or d < in3_slicers[on]):
                            in3_slicers[on] = d
                    healed_any = False
                    for slicer_net in [on for on, _ in sorted(in3_slicers.items(), key=lambda kv: kv[1])[:4]]:
                        ss_b = list(self.segs_by_net[slicer_net])
                        sv_b = list(self.vias_by_net[slicer_net])
                        bw = self.cfg.usb_diff_w if slicer_net in usb_set else self.cfg.min_trace_w
                        bgrp = "usb_diff_90r" if slicer_net in usb_set else ("power_trunk" if slicer_net in self.cfg.power_nets else "signal")
                        self._pf_rip_up(slicer_net)
                        self._rebuild_flat_lists()
                        ok_ev = self._pf_route_net(
                            slicer_net, width=bw, group=bgrp, present_fac=100.0, strict=True,
                            prefer_layers=(1, 0, 3), max_expansions=400_000, ignore_hist=True, avoid_in3=True,
                        )
                        self._rebuild_flat_lists()
                        old_in3_cnt = sum(1 for s in ss_b if s["layer"] == "In3.Cu")
                        new_in3_cnt = sum(1 for s in self.segs_by_net[slicer_net] if s["layer"] == "In3.Cu")
                        if ok_ev and new_in3_cnt < old_in3_cnt:
                            healed_any = True
                            stitched += 1
                        else:
                            self._pf_rip_up(slicer_net)
                            self.segs_by_net[slicer_net] = ss_b
                            self.vias_by_net[slicer_net] = sv_b
                            self._pf_sync_net_stamps(slicer_net)
                            self._rebuild_flat_lists()
                    if healed_any:
                        continue

                # Strategy C (Minimal-Cut-Set Path-Guided Stitching)
                self._pf_unstamp_own_pads_and_routes(pnet)
                try:
                    p_ns = self._pf_astar(
                        list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                        present_fac=12.0, strict=False, prefer_layers=pref, max_expansions=400_000, ignore_hist=True, avoid_in3=False,
                    )
                finally:
                    self._pf_restamp_own_pads_and_routes(pnet)
                blockers = []
                if p_ns is not None:
                    sl_l = self._stride_l
                    path_seg_cells = {li * sl_l + gy * self.nx + gx for li, gx, gy in p_ns}
                    path_via_cells = {
                        p_ns[k][2] * self.nx + p_ns[k][1]
                        for k in range(1, len(p_ns))
                        if p_ns[k][0] != p_ns[k - 1][0]
                    }
                    hit_counts = {}
                    for cand_n, arr_s in self.pf_seg_flat.items():
                        if cand_n in self.locked_nets or cand_n == pnet or arr_s.size == 0:
                            continue
                        c_hits = sum(1 for c_id in path_seg_cells if int(np.searchsorted(arr_s, c_id)) < arr_s.size and arr_s[int(np.searchsorted(arr_s, c_id))] == c_id)
                        if c_hits > 0:
                            hit_counts[cand_n] = hit_counts.get(cand_n, 0) + c_hits
                    for cand_n, arr_v in self.pf_via_flat.items():
                        if cand_n in self.locked_nets or cand_n == pnet or not path_via_cells or arr_v.size == 0:
                            continue
                        v_hits = sum(1 for v_id in path_via_cells if int(np.searchsorted(arr_v, v_id)) < arr_v.size and arr_v[int(np.searchsorted(arr_v, v_id))] == v_id)
                        if v_hits > 0:
                            hit_counts[cand_n] = hit_counts.get(cand_n, 0) + 3 * v_hits
                    blockers = [n_b for n_b, _ in sorted(hit_counts.items(), key=lambda kv: -kv[1])[:10]]
                if not blockers:
                    continue
                path_pts_2d = [(gx * self.res, gy * self.res) for _, gx, gy in p_ns]
                snap_s = {b: list(self.segs_by_net[b]) for b in blockers}
                snap_v = {b: list(self.vias_by_net[b]) for b in blockers}
                snap_ps = list(self.segs_by_net[pnet])
                snap_pv = list(self.vias_by_net[pnet])
                for b in blockers:
                    if b in ("GND", self.cfg.in3_plane_net):
                        self._pf_rip_up_plane_near_pts(b, path_pts_2d, radius=0.9)
                    else:
                        self._pf_rip_up(b)
                self._rebuild_flat_lists()
                self._pf_unstamp_own_pads_and_routes(pnet)
                try:
                    path2 = self._pf_astar(
                        list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                        present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=400_000, ignore_hist=True, avoid_in3=False,
                    )
                finally:
                    self._pf_restamp_own_pads_and_routes(pnet)
                ok_st = False
                if path2 is not None:
                    sp = start_map.get(path2[0], (isl_pads[0].bx, isl_pads[0].by))
                    ep = goal_map.get(path2[-1], (main_pads[0].bx, main_pads[0].by))
                    if self._pf_commit_path(pnet, path2, sp, ep, 0.10, "plane_stitch", strict=True, locked=False):
                        self._pf_sync_net_stamps(pnet)
                        self._rebuild_flat_lists()
                        ok_st = True
                if ok_st:
                    all_ok = True
                    for b in sorted(blockers, key=lambda x: (1 if x in ("GND", self.cfg.in3_plane_net) else 0, x)):
                        if b in ("GND", self.cfg.in3_plane_net):
                            if not self._pf_route_plane_net(b, present_fac=100.0, strict=True, max_expansions=400_000):
                                all_ok = False
                                break
                        else:
                            bw = self.cfg.usb_diff_w if b in usb_set else self.cfg.min_trace_w
                            bgrp = "usb_diff_90r" if b in usb_set else ("power_trunk" if b in self.cfg.power_nets else "signal")
                            ok_b = self._pf_route_net(b, width=bw, group=bgrp, present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=400_000, ignore_hist=True)
                            self._rebuild_flat_lists()
                            if not ok_b:
                                all_ok = False
                                break
                        self._rebuild_flat_lists()
                    if all_ok:
                        stitched += 1
                    else:
                        self._pf_rip_up(pnet)
                        self.segs_by_net[pnet] = snap_ps
                        self.vias_by_net[pnet] = snap_pv
                        self._pf_sync_net_stamps(pnet)
                        for b in blockers:
                            self._pf_rip_up(b)
                            self.segs_by_net[b] = snap_s[b]
                            self.vias_by_net[b] = snap_v[b]
                            self._pf_sync_net_stamps(b)
                        self._rebuild_flat_lists()
                else:
                    for b in blockers:
                        self._pf_rip_up(b)
                        self.segs_by_net[b] = snap_s[b]
                        self.vias_by_net[b] = snap_v[b]
                        self._pf_sync_net_stamps(b)
                    self._rebuild_flat_lists()

        for pn in plane_nets:
            if pn in self.segs_by_net:
                self._prune_floating_segs(pn)
        self._rebuild_flat_lists()
        return stitched

    def resolve_remaining_plane_islands(self, zones, pass_idx: int = 1) -> int:
        t0 = time.time()
        self._rebuild_flat_lists()
        plane_nets = ["GND", self.cfg.in3_plane_net] if self.cfg.enable_in3_plane else ["GND"]
        for pnet_l in plane_nets:
            st_segs = [s for s in self.segs_by_net.get(pnet_l, []) if s["group"] == "plane_stitch"]
            if not st_segs:
                continue
            for s in st_segs:
                s["group"] = "plane_stitch_locked"
                if s["layer"] in ROUTING_LAYERS:
                    li = ROUTING_LAYERS.index(s["layer"])
                    half_r = s["width"] / 2.0 + self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0
                    ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], half_r)
                    v_ry, v_rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], s["width"] / 2.0 + self.cfg.std_via_pad / 2.0 + 0.11)
                    self.hard_occ[li, ry, rx] += 1
                    self.hard_via_blk[v_ry, v_rx] = True
                    self.hard_via_u8[v_ry, v_rx] = 1
            for v in self.vias_by_net.get(pnet_l, []):
                if v["kind"] in _KEEP_VK:
                    continue
                if any(
                    math.hypot(v["x"] - s["x1"], v["y"] - s["y1"]) <= 0.25 or math.hypot(v["x"] - s["x2"], v["y"] - s["y2"]) <= 0.25
                    for s in st_segs
                ):
                    v["kind"] = "plane_stitch_via"
                    p = v["size"]
                    r_trace = p / 2.0 + self.cfg.min_clearance_mm + max(self.cfg.min_trace_w, self.cfg.usb_diff_w) / 2.0
                    ry, rx = self._rasterize_disk_cells(v["x"], v["y"], r_trace)
                    r_vv = max(p + 0.11, self.cfg.via_to_via_min_mm) + 0.02
                    vry, vrx = self._rasterize_disk_cells(v["x"], v["y"], r_vv)
                    for li in via_routing_layer_indices(v):
                        self.hard_occ[li, ry, rx] += 1
                    self.hard_via_blk[vry, vrx] = True
                    self.hard_via_u8[vry, vrx] = 1
            self._pf_sync_net_stamps(pnet_l)

        usb_set = {n for dp in self.cfg.diff_pairs for n in dp}
        plane_set = set(plane_nets)
        multi = [n for n, ps in self.pads_by_net.items() if len(ps) >= 2]
        neg_nets = [n for n in multi if n not in self.locked_nets]

        def net_group(n: str) -> str:
            if n in usb_set: return "usb_diff_90r"
            if n in self.cfg.power_nets: return "power_trunk"
            if n in plane_set: return "plane_connect"
            return "signal"

        def net_sort_key(n: str):
            ps = self.pads_by_net[n]
            span = (max(p.bx for p in ps) - min(p.bx for p in ps)) + (max(p.by for p in ps) - min(p.by for p in ps))
            return (0 if n in usb_set else (2 if n in plane_set else 1), span, n)

        ripped_blockers: Set[str] = set()
        committed_islands = 0

        for pnet in plane_nets:
            npads = self.pads_by_net.get(pnet, [])
            if len(npads) < 2:
                continue
            ccs, find, z_polys, _ = self._zone_ccs(pnet, zones)
            if len(ccs) <= 1:
                continue
            nsegs = list(self.segs_by_net.get(pnet, []))
            nvias = list(self.vias_by_net.get(pnet, []))
            P, S, V, Z = len(npads), len(nsegs), len(nvias), len(z_polys)
            is_in3 = (pnet == self.cfg.in3_plane_net)
            main_pads = ccs[0]
            main_roots = {find(npads.index(p)) for p in main_pads}
            pref = (0, 1, 3) if is_in3 else (1, 2, 0, 3)
            main_z_polys = [zp for zi, (zl, zp) in enumerate(z_polys) if zl == "In3.Cu" and find(P + S + V + zi) in main_roots]
            z_main_safe = unary_union(main_z_polys).buffer(-0.20) if main_z_polys else None
            main_landing_cells = []
            if is_in3 and z_main_safe is not None and not z_main_safe.is_empty:
                zm_p = prep(z_main_safe)
                x0, y0, x1, y1 = z_main_safe.bounds
                for gy in range(max(1, int(y0 / self.res)), min(self.ny - 2, int(y1 / self.res)) + 1, 2):
                    for gx in range(max(1, int(x0 / self.res)), min(self.nx - 2, int(x1 / self.res)) + 1, 2):
                        if not self.hard_via_blk[gy, gx] and self.route_via_occ[gy, gx] == 0:
                            mx, my = gx * self.res, gy * self.res
                            if zm_p.contains(Point(mx, my)) and self._pf_exact_via_legal(mx, my, pnet):
                                main_landing_cells.append((2, gx, gy, (mx, my)))

            for isl_pads in ccs[1:]:
                isl_roots = {find(npads.index(p)) for p in isl_pads}
                self._pf_unstamp_own_pads_and_routes(pnet)
                start_map, goal_map = {}, {}
                try:
                    for pa in isl_pads:
                        for li, gx, gy, pt in self._pf_pad_escapes(pa):
                            start_map.setdefault((li, gx, gy), pt)
                    for pb in main_pads:
                        for li, gx, gy, pt in self._pf_pad_escapes(pb):
                            goal_map.setdefault((li, gx, gy), pt)
                    for vi, v in enumerate(nvias):
                        r_v = find(P + S + vi)
                        vgx, vgy = self._to_grid(v["x"], v["y"])
                        v_lis = via_routing_layer_indices(v)
                        for li in v_lis:
                            if li not in pref and not (r_v in isl_roots and li in v_lis):
                                continue
                            if self.hard_occ[li, vgy, vgx] == 0 and not self.static_blocked[li, vgy, vgx]:
                                if r_v in isl_roots:
                                    start_map.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                                elif r_v in main_roots:
                                    goal_map.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                    for li_m, gx_m, gy_m, pt_m in main_landing_cells:
                        if (li_m, gx_m, gy_m) not in start_map:
                            goal_map.setdefault((li_m, gx_m, gy_m), pt_m)
                    best_b = min(main_pads, key=lambda pb: min(math.hypot(pa.bx - pb.bx, pa.by - pb.by) for pa in isl_pads))
                    p_ns = self._pf_astar(
                        list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                        present_fac=12.0, strict=False, prefer_layers=pref, max_expansions=400_000, ignore_hist=True, avoid_in3=False,
                    )
                finally:
                    self._pf_restamp_own_pads_and_routes(pnet)
                if p_ns is None:
                    continue
                sl_l = self._stride_l
                p_seg_c = {li * sl_l + gy * self.nx + gx for li, gx, gy in p_ns}
                p_via_c = {p_ns[k][2] * self.nx + p_ns[k][1] for k in range(1, len(p_ns)) if p_ns[k][0] != p_ns[k - 1][0]}
                cut_nets = set()
                for cand_n, arr_s in self.pf_seg_flat.items():
                    if cand_n in self.locked_nets or cand_n == pnet or arr_s.size == 0:
                        continue
                    if any(int(np.searchsorted(arr_s, cid)) < arr_s.size and arr_s[int(np.searchsorted(arr_s, cid))] == cid for cid in p_seg_c):
                        cut_nets.add(cand_n)
                for cand_n, arr_v in self.pf_via_flat.items():
                    if cand_n in self.locked_nets or cand_n == pnet or arr_v.size == 0 or not p_via_c:
                        continue
                    if any(int(np.searchsorted(arr_v, vid)) < arr_v.size and arr_v[int(np.searchsorted(arr_v, vid))] == vid for vid in p_via_c):
                        cut_nets.add(cand_n)
                path_pts_2d = [(gx * self.res, gy * self.res) for _, gx, gy in p_ns]
                for cn in cut_nets:
                    if cn in plane_set:
                        self._pf_rip_up_plane_near_pts(cn, path_pts_2d, radius=0.95)
                    else:
                        self._pf_rip_up(cn)
                    ripped_blockers.add(cn)
                self._rebuild_flat_lists()
                self._pf_unstamp_own_pads_and_routes(pnet)
                try:
                    p_st = self._pf_astar(
                        list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                        present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=400_000, ignore_hist=True, avoid_in3=False,
                    )
                finally:
                    self._pf_restamp_own_pads_and_routes(pnet)
                if p_st is not None:
                    sp = start_map.get(p_st[0], (isl_pads[0].bx, isl_pads[0].by))
                    ep = goal_map.get(p_st[-1], (main_pads[0].bx, main_pads[0].by))
                    if self._pf_commit_path(pnet, p_st, sp, ep, 0.10, "plane_stitch_locked", strict=True, locked=True):
                        for v in self.vias_by_net[pnet]:
                            if v["kind"] == "signal_via":
                                v["kind"] = "plane_stitch_via"
                        for v in self.vias_by_net[pnet]:
                            if v["kind"] == "plane_via" and (
                                math.hypot(v["x"] - sp[0], v["y"] - sp[1]) <= 0.25 or math.hypot(v["x"] - ep[0], v["y"] - ep[1]) <= 0.25
                            ):
                                v["kind"] = "plane_stitch_via"
                                p = v["size"]
                                r_trace = p / 2.0 + self.cfg.min_clearance_mm + max(self.cfg.min_trace_w, self.cfg.usb_diff_w) / 2.0
                                ry, rx = self._rasterize_disk_cells(v["x"], v["y"], r_trace)
                                r_vv = max(p + 0.11, self.cfg.via_to_via_min_mm) + 0.02
                                vry, vrx = self._rasterize_disk_cells(v["x"], v["y"], r_vv)
                                for li in via_routing_layer_indices(v):
                                    self.hard_occ[li, ry, rx] += 1
                                self.hard_via_blk[vry, vrx] = True
                                self.hard_via_u8[vry, vrx] = 1
                        self._pf_sync_net_stamps(pnet)
                        self._rebuild_flat_lists()
                        committed_islands += 1
                        print(f"      [PostStitchLock] Locked bridge for {pnet} ({[p.ref+'.'+p.num for p in isl_pads[:2]]}), cut_nets={sorted(cut_nets)}")

        unr_init = [n for n in multi if len(self._fast_ccs(n)) > 1 and n not in self.locked_nets]
        if committed_islands == 0 and not unr_init:
            return 0
        pre_db_s = {k: list(v) for k, v in self.segs_by_net.items()} if committed_islands == 0 else None
        pre_db_v = {k: list(v) for k, v in self.vias_by_net.items()} if committed_islands == 0 else None
        ripped_blockers.update(unr_init)
        if committed_islands == 0 and unr_init:
            u_pts = []
            for un in unr_init:
                ccs_u = self._fast_ccs(un)
                sm_u = min(ccs_u, key=len)
                for idx_p in sm_u:
                    bp = self.pads_by_net[un][idx_p]
                    u_pts.append((bp.bx, bp.by))
            prox_u = {}
            for seg in self.segments:
                on = seg["net"]
                if on in self.locked_nets or on in plane_set or on in ripped_blockers:
                    continue
                mx, my = (seg["x1"] + seg["x2"]) * 0.5, (seg["y1"] + seg["y2"]) * 0.5
                d = min(math.hypot(mx - px, my - py) for px, py in u_pts)
                if d < 3.0 + pass_idx * 0.6 and (on not in prox_u or d < prox_u[on]):
                    prox_u[on] = d
            for v_b in self.vias:
                on = v_b["net"]
                if on in self.locked_nets or on in plane_set or on in ripped_blockers:
                    continue
                d = min(math.hypot(v_b["x"] - px, v_b["y"] - py) for px, py in u_pts)
                if d < 3.0 + pass_idx * 0.6 and (on not in prox_u or d < prox_u[on]):
                    prox_u[on] = d
            extra_nb = [on for on, _ in sorted(prox_u.items(), key=lambda kv: kv[1])[: min(8, 3 + pass_idx)]]
            for nb in extra_nb:
                self._pf_rip_up(nb)
                ripped_blockers.add(nb)
            self._rebuild_flat_lists()
            print(f"      [DeadlockBreak pass {pass_idx}] Perturbing {len(unr_init)} unr ({unr_init}) + {len(extra_nb)} neighbors")

        self.hist_occ.fill(0.0)
        self.hist_via.fill(0.0)
        ro_flat = self.route_occ.ravel()
        rv_flat = self.route_via_occ.ravel()
        ho_flat = self.hist_occ.ravel()
        hv_flat = self.hist_via.ravel()
        pf_p = 10.0 if (committed_islands == 0 and unr_init) else 25.0
        for n in sorted(ripped_blockers, key=net_sort_key):
            if n in plane_set:
                self._pf_route_plane_net(n, present_fac=pf_p, strict=False, max_expansions=400_000)
            else:
                w_u = self.cfg.usb_diff_w if n in usb_set else self.cfg.min_trace_w
                self._pf_route_net(n, width=w_u, group=net_group(n), present_fac=pf_p, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=400_000)

        best_sc = 10**9
        best_sn = None
        stale = 0
        for rnd in range(1, 86):
            unr = [n for n in multi if len(self._fast_ccs(n)) > 1]
            gbad = set()
            bs_c, bv_c = [], []
            for n, cs in self.pf_seg_core.items():
                h = cs[ro_flat[cs] >= 2]
                if h.size > 0: gbad.add(n); bs_c.append(h)
            for n, cv in self.pf_via_core.items():
                h = cv[rv_flat[cv] >= 2]
                if h.size > 0: gbad.add(n); bv_c.append(h)
            ov_s = sum(a.size for a in bs_c); ov_v = sum(a.size for a in bv_c)
            print(f"      [PostStitchPF Rd {rnd:2d} @ {time.time()-t0:4.1f}s] conn={len(multi)-len(unr)}/{len(multi)}, ov_nets={len(gbad)}, seg_hits={ov_s}, via_hits={ov_v}")
            sc = len(unr) * 500 + ov_s + 6 * ov_v
            if sc < best_sc:
                best_sc = sc; stale = 0
                best_sn = ({k: list(v) for k, v in self.segs_by_net.items()}, {k: list(v) for k, v in self.vias_by_net.items()})
            else:
                stale += 1
            if (not unr and not gbad) or (not gbad and stale >= 5) or (not unr and stale >= 8 and len(gbad) <= 2):
                break
            if bs_c:
                ub = np.unique(np.concatenate(bs_c)); ho_flat[ub] = np.minimum(45.0, ho_flat[ub] + 1.5)
            if bv_c:
                ub = np.unique(np.concatenate(bv_c)); hv_flat[ub] = np.minimum(60.0, hv_flat[ub] + 2.5)
                if self.cfg.std_via_pad >= 0.38:
                    ys_v, xs_v = np.divmod(ub, self.nx)
                    for dy_v in (-1, 0, 1):
                        for dx_v in (-1, 0, 1):
                            if dx_v == 0 and dy_v == 0:
                                continue
                            nb_flat = np.clip(ys_v + dy_v, 0, self.ny - 1) * self.nx + np.clip(xs_v + dx_v, 0, self.nx - 1)
                            hv_flat[nb_flat] = np.minimum(60.0, hv_flat[nb_flat] + 1.2)
            pf_p = min(95.0, pf_p * 1.10) if self.cfg.std_via_pad >= 0.38 else min(220.0, pf_p * 1.15)
            for n in sorted((gbad | set(unr)) - self.locked_nets, key=net_sort_key, reverse=(rnd % 2 == 0)):
                if n in plane_set:
                    self._pf_rip_up_plane_grid_conflicts(n)
                    self._pf_route_plane_net(n, present_fac=pf_p, strict=False, max_expansions=400_000)
                else:
                    self._pf_rip_up(n)
                    w_u = self.cfg.usb_diff_w if n in usb_set else self.cfg.min_trace_w
                    self._pf_route_net(n, width=w_u, group=net_group(n), present_fac=pf_p, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=400_000)

        if best_sn is not None:
            self.segs_by_net = defaultdict(list, {k: list(v) for k, v in best_sn[0].items()})
            self.vias_by_net = defaultdict(list, {k: list(v) for k, v in best_sn[1].items()})
            self.route_occ.fill(0); self.route_via_occ.fill(0)
            self.pf_seg_flat.clear(); self.pf_via_flat.clear()
            self.pf_seg_core.clear(); self.pf_via_core.clear()
            for n in neg_nets: self._pf_sync_net_stamps(n)

        best_ex_sc = (10**9, 10**9, 10**9)
        best_ex_sn = None
        stale_ex = 0
        for ernd in range(1, 7):
            self._rebuild_flat_lists()
            bn, bs, bv = self._find_exact_conflicts()
            unr_e = [n for n in multi if len(self._fast_ccs(n)) > 1]
            print(f"      [PostStitchExact Rd {ernd} @ {time.time()-t0:4.1f}s] conn={len(multi)-len(unr_e)}/{len(multi)}, bad_nets={len(bn)}, seg_hits={len(bs)}, via_hits={len(bv)}")
            ex_sc = (len(unr_e), len(bn), len(bs) + 2 * len(bv))
            if ex_sc < best_ex_sc:
                best_ex_sc = ex_sc; stale_ex = 0
                best_ex_sn = ({k: list(v) for k, v in self.segs_by_net.items()}, {k: list(v) for k, v in self.vias_by_net.items()})
            else:
                stale_ex += 1
            if (not bn and not unr_e) or stale_ex >= 2:
                break
            for li_b, sx_b, sy_b in bs:
                gx_b, gy_b = self._to_grid(sx_b, sy_b)
                self.hist_occ[li_b, max(0, gy_b-2):min(self.ny, gy_b+3), max(0, gx_b-2):min(self.nx, gx_b+3)] += 12.0
            for vx_b, vy_b in bv:
                gx_b, gy_b = self._to_grid(vx_b, vy_b)
                self.hist_via[max(0, gy_b-3):min(self.ny, gy_b+4), max(0, gx_b-3):min(self.nx, gx_b+4)] += 20.0
            for n in sorted((bn | set(unr_e)) - self.locked_nets, key=net_sort_key, reverse=(ernd % 2 == 0)):
                if n in plane_set:
                    self._pf_rip_up_plane_near_pts(n, [(x, y) for _, x, y in bs] + list(bv), radius=0.60)
                    self._pf_route_plane_net(n, present_fac=220.0, strict=False, max_expansions=400_000)
                else:
                    self._pf_rip_up(n)
                    w_u = self.cfg.usb_diff_w if n in usb_set else self.cfg.min_trace_w
                    self._pf_route_net(n, width=w_u, group=net_group(n), present_fac=220.0, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=400_000)
        if best_ex_sn is not None:
            self.segs_by_net = defaultdict(list, {k: list(v) for k, v in best_ex_sn[0].items()})
            self.vias_by_net = defaultdict(list, {k: list(v) for k, v in best_ex_sn[1].items()})
            self.route_occ.fill(0); self.route_via_occ.fill(0)
            self.pf_seg_flat.clear(); self.pf_via_flat.clear()
            self.pf_seg_core.clear(); self.pf_via_core.clear()
            for n in neg_nets: self._pf_sync_net_stamps(n)

        self._rebuild_flat_lists()
        for _chk in range(4):
            bn, bs, bv = self._find_exact_conflicts()
            if not bn:
                break
            for n in sorted(bn - self.locked_nets - plane_set):
                self._pf_rip_up(n)
            for pn in sorted(bn & plane_set):
                self._pf_rip_up_plane_near_pts(pn, [(x, y) for _, x, y in bs] + list(bv), radius=0.65)
            self._rebuild_flat_lists()
        for n in sorted([x for x in multi if len(self._fast_ccs(x)) > 1 and x not in self.locked_nets], key=net_sort_key):
            if n in plane_set:
                self._pf_route_plane_net(n, present_fac=100.0, strict=True, max_expansions=400_000)
            else:
                w_u = self.cfg.usb_diff_w if n in usb_set else self.cfg.min_trace_w
                self._pf_route_net(n, width=w_u, group=net_group(n), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=400_000, ignore_hist=True)
            self._rebuild_flat_lists()

        for prnd in range(1, 13):
            unr_p = [n for n in multi if len(self._fast_ccs(n)) > 1 and n not in self.locked_nets]
            if not unr_p:
                break
            print(f"      [PostStitchStrict Rd {prnd} @ {time.time()-t0:4.1f}s] conn={len(multi)-len(unr_p)}/{len(multi)}, unr={unr_p}")
            for sn in list(unr_p):
                ccs_c, _, seg_cc, via_cc = self._fast_ccs_detailed(sn)
                if len(ccs_c) <= 1:
                    continue
                pads_s = self.pads_by_net[sn]
                best_pair = min(
                    ((min(math.hypot(pads_s[a].bx - pads_s[b].bx, pads_s[a].by - pads_s[b].by) for a in ccs_c[i] for b in ccs_c[j]), i, j)
                     for i in range(len(ccs_c)) for j in range(i + 1, len(ccs_c))),
                    key=lambda x: x[0],
                )
                _, ci, cj = best_pair
                if len(ccs_c[ci]) > len(ccs_c[cj]):
                    ci, cj = cj, ci
                pa_l = [pads_s[k] for k in ccs_c[ci]]
                pb_l = [pads_s[k] for k in ccs_c[cj]]
                self._pf_unstamp_own_pads_and_routes(sn)
                smap_p, gmap_p = {}, {}
                try:
                    for pa in pa_l:
                        for li, gx, gy, pt in self._pf_pad_escapes(pa): smap_p.setdefault((li, gx, gy), pt)
                    for pb in pb_l:
                        for li, gx, gy, pt in self._pf_pad_escapes(pb): gmap_p.setdefault((li, gx, gy), pt)
                    for vi, v in enumerate(self.vias_by_net.get(sn, [])):
                        vcc = via_cc.get(vi)
                        if vcc == ci or vcc == cj:
                            tgt = smap_p if vcc == ci else gmap_p
                            oth = gmap_p if vcc == ci else smap_p
                            vgx, vgy = self._to_grid(v["x"], v["y"])
                            for li in via_routing_layer_indices(v):
                                if self.hard_occ[li, vgy, vgx] == 0 and not self.static_blocked[li, vgy, vgx] and (li, vgx, vgy) not in oth:
                                    tgt.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                    best_pb = min(pb_l, key=lambda pb: min(math.hypot(pa.bx - pb.bx, pa.by - pb.by) for pa in pa_l))
                    p_ns = self._pf_astar(
                        list(smap_p.keys()), set(gmap_p.keys()), self._to_grid(best_pb.bx, best_pb.by),
                        present_fac=12.0 + prnd * 5.0, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=400_000, ignore_hist=True,
                    )
                finally:
                    self._pf_restamp_own_pads_and_routes(sn)

                blks = []
                path_pts = []
                if p_ns is not None:
                    sl_l = self._stride_l
                    p_sc = {li * sl_l + gy * self.nx + gx for li, gx, gy in p_ns}
                    p_vc = {p_ns[k][2] * self.nx + p_ns[k][1] for k in range(1, len(p_ns)) if p_ns[k][0] != p_ns[k - 1][0]}
                    hc = {}
                    for cn, arr_s in self.pf_seg_flat.items():
                        if cn in self.locked_nets or cn == sn or arr_s.size == 0:
                            continue
                        c_h = sum(1 for cid in p_sc if int(np.searchsorted(arr_s, cid)) < arr_s.size and arr_s[int(np.searchsorted(arr_s, cid))] == cid)
                        if c_h > 0: hc[cn] = hc.get(cn, 0) + c_h
                    for cn, arr_v in self.pf_via_flat.items():
                        if cn in self.locked_nets or cn == sn or arr_v.size == 0 or not p_vc:
                            continue
                        v_h = sum(1 for vid in p_vc if int(np.searchsorted(arr_v, vid)) < arr_v.size and arr_v[int(np.searchsorted(arr_v, vid))] == vid)
                        if v_h > 0: hc[cn] = hc.get(cn, 0) + 3 * v_h
                    blks = [cn for cn, _ in sorted(hc.items(), key=lambda kv: -kv[1])[:8]]
                    path_pts = [(gx * self.res, gy * self.res) for _, gx, gy in p_ns]
                if not blks or prnd % 3 == 0:
                    sm = min(ccs_c, key=len)
                    pts_s = [(pads_s[i].bx, pads_s[i].by) for i in sm]
                    prox = {}
                    for seg in self.segments:
                        on = seg["net"]
                        if on in self.locked_nets or on == sn: continue
                        mx, my = (seg["x1"] + seg["x2"]) * 0.5, (seg["y1"] + seg["y2"]) * 0.5
                        d = min(math.hypot(mx - px, my - py) for px, py in pts_s)
                        if d < 2.8 + prnd * 0.4 and (on not in prox or d < prox[on]): prox[on] = d
                    ranked_p = [on for on, _ in sorted(prox.items(), key=lambda kv: kv[1])]
                    k_r = min(7, 3 + prnd // 2)
                    sh = (prnd - 1) % max(1, len(ranked_p) - k_r + 1) if len(ranked_p) > k_r else 0
                    blks = list(dict.fromkeys(blks + ranked_p[sh : sh + k_r]))[:8]
                    path_pts = path_pts or pts_s
                if not blks:
                    continue
                amod = [sn] + blks
                bsum = sum(len(self._fast_ccs(m)) - 1 for m in amod)
                ss = {m: list(self.segs_by_net[m]) for m in amod}
                sv = {m: list(self.vias_by_net[m]) for m in amod}
                for b in blks:
                    if b in plane_set:
                        self._pf_rip_up_plane_near_pts(b, path_pts, radius=1.2)
                    else:
                        self._pf_rip_up(b)
                self._rebuild_flat_lists()
                if sn in plane_set:
                    self._pf_route_plane_net(sn, present_fac=100.0, strict=True, max_expansions=400_000)
                else:
                    wu = self.cfg.usb_diff_w if sn in usb_set else self.cfg.min_trace_w
                    self._pf_route_net(sn, width=wu, group=net_group(sn), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=400_000, ignore_hist=True)
                    self._rebuild_flat_lists()
                    if len(self._fast_ccs(sn)) >= len(ccs_c):
                        self._pf_rip_up(sn)
                        self._rebuild_flat_lists()
                        self._pf_route_net(sn, width=wu, group=net_group(sn), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=400_000, ignore_hist=True)
                self._rebuild_flat_lists()
                for b in sorted(blks, key=lambda x: (1 if x in plane_set else 0, x)):
                    if b in plane_set:
                        self._pf_route_plane_net(b, present_fac=100.0, strict=True, max_expansions=400_000)
                    else:
                        bw = self.cfg.usb_diff_w if b in usb_set else self.cfg.min_trace_w
                        self._pf_route_net(b, width=bw, group=net_group(b), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=400_000, ignore_hist=True)
                    self._rebuild_flat_lists()
                asum = sum(len(self._fast_ccs(m)) - 1 for m in amod)
                if not (asum < bsum or (asum == bsum and len(self._fast_ccs(sn)) < len(ccs_c) and prnd % 2 == 1)):
                    for m in amod:
                        self._pf_rip_up(m); self.segs_by_net[m] = ss[m]; self.vias_by_net[m] = sv[m]; self._pf_sync_net_stamps(m)
                    self._rebuild_flat_lists()
        if pre_db_s is not None:
            unr_after = [n for n in multi if len(self._fast_ccs(n)) > 1 and n not in self.locked_nets]
            if len(unr_after) > len(unr_init):
                self.segs_by_net = defaultdict(list, {k: list(v) for k, v in pre_db_s.items()})
                self.vias_by_net = defaultdict(list, {k: list(v) for k, v in pre_db_v.items()})
                self.route_occ.fill(0); self.route_via_occ.fill(0)
                self.pf_seg_flat.clear(); self.pf_via_flat.clear()
                self.pf_seg_core.clear(); self.pf_via_core.clear()
                for n in neg_nets: self._pf_sync_net_stamps(n)
                self._rebuild_flat_lists()
        for pn in plane_set:
            self._prune_floating_segs(pn)
        self._rebuild_flat_lists()
        return committed_islands + len(unr_init)
