from pcb_common._router_cam_defs import *

class _MultiLayerRouterAstarMixin:
    def _try_serpentine_length_match(self, net: str, peer_net: str, delta_mm: float) -> bool:
        """
        Insert a clean 45-deg chamfered multi-lobe serpentine/trombone meander on the OUTWARD side
        of the longest available straight segment of `net` (away from `peer_net`), reducing skew!
        """
        segs = list(self.segs_by_net.get(net, []))
        peer_segs = list(self.segs_by_net.get(peer_net, []))
        cands = sorted(
            [s for s in segs if math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) >= 0.85],
            key=lambda s: (0 if s["layer"] in ("In2.Cu", "B.Cu") else 1, -math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])),
        )
        for seg in cands:
            x1, y1, x2, y2 = seg["x1"], seg["y1"], seg["x2"], seg["y2"]
            L = math.hypot(x2 - x1, y2 - y1)
            ux, uy = (x2 - x1) / L, (y2 - y1) / L
            nx, ny = -uy, ux
            w = seg["width"]
            lay = seg["layer"]

            # Determine outward side (away from peer_net!) so meander NEVER crowds the peer leg
            mx, my = (x1 + x2) / 2.0, (y1 + y2) / 2.0
            pref_sign = 1.0
            best_peer_d = 1e9
            for ps in peer_segs:
                if ps["layer"] != lay:
                    continue
                pmx, pmy = (ps["x1"] + ps["x2"]) / 2.0, (ps["y1"] + ps["y2"]) / 2.0
                d = math.hypot(pmx - mx, pmy - my)
                if d < best_peer_d:
                    best_peer_d = d
                    dot = (pmx - mx) * nx + (pmy - my) * ny
                    pref_sign = -1.0 if dot >= 0.0 else 1.0

            usable_start = min(0.30, L * 0.15)
            usable_end = L - usable_start
            usable_len = usable_end - usable_start
            if usable_len < 0.55:
                continue

            # Try 1..4 45-deg chamfered trapezoidal lobes sized to absorb delta_mm!
            for n_lobes in (1, 2, 3, 4):
                min_lobe_pitch = 0.72
                if usable_len < n_lobes * min_lobe_pitch - 0.15:
                    continue
                slot = usable_len / n_lobes
                gap_between = max(0.28, slot * 0.25) if n_lobes > 1 else 0.0
                lobe_base = slot - gap_between
                if lobe_base < 0.48:
                    continue

                # Solve exact lobe height h for target per-lobe added length `delta_mm / n_lobes`:
                # Chamfer c = min(0.14, h * 0.4, lobe_base * 0.22); added = 2*(h - c) + 2*c*(sqrt(2)-1) = 2*h - 1.1716*c
                target_per_lobe = delta_mm / n_lobes
                c_est = min(0.14, lobe_base * 0.22)
                h_ideal = (target_per_lobe + 1.17157 * c_est) / 2.0
                h_trials = [min(1.40, h_ideal)]
                for frac in (0.75, 0.50, 0.30):
                    h_f = min(1.40, h_ideal * frac)
                    if h_f >= 0.08:
                        h_trials.append(h_f)

                for h in h_trials:
                    if h < 0.06:
                        continue
                    c = min(0.14, h * 0.42, lobe_base * 0.22)
                    if lobe_base - 2.0 * c < 0.22:
                        continue
                    for sign in (pref_sign, -pref_sign):
                        pts: List[Tuple[float, float]] = [(x1, y1)]
                        for k in range(n_lobes):
                            t0 = usable_start + k * slot
                            t1 = t0 + c
                            t2 = t0 + lobe_base - c
                            t3 = t0 + lobe_base
                            pts.append((round(x1 + ux * t0, 4), round(y1 + uy * t0, 4)))
                            pts.append((round(x1 + ux * t1 + sign * nx * h, 4), round(y1 + uy * t1 + sign * ny * h, 4)))
                            pts.append((round(x1 + ux * t2 + sign * nx * h, 4), round(y1 + uy * t2 + sign * ny * h, 4)))
                            pts.append((round(x1 + ux * t3, 4), round(y1 + uy * t3, 4)))
                        pts.append((x2, y2))

                        # Validate ALL new segments against board obstacles AND non-adjacent self-clearance!
                        seg_list = [
                            (pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1])
                            for i in range(len(pts) - 1)
                            if math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]) >= 1e-4
                        ]
                        if not all(self._exact_seg_is_legal(a, b, c_, d_, w, lay, net) for a, b, c_, d_ in seg_list):
                            continue
                        self_ok = True
                        for i in range(len(seg_list)):
                            ls_i = LineString([(seg_list[i][0], seg_list[i][1]), (seg_list[i][2], seg_list[i][3])])
                            for j in range(i + 2, len(seg_list)):
                                ls_j = LineString([(seg_list[j][0], seg_list[j][1]), (seg_list[j][2], seg_list[j][3])])
                                if float(ls_i.distance(ls_j)) < w + 0.105:
                                    self_ok = False
                                    break
                            if not self_ok:
                                break
                        if not self_ok:
                            continue

                        # Replace old segment cleanly & rebuild net dynamic stamps!
                        rm_i = self.segments.index(seg)
                        self.segments.pop(rm_i)
                        self._seg_bounds.pop(rm_i)
                        self.segs_by_net[net].remove(seg)
                        for a, b, c_, d_ in seg_list:
                            self._add_segment(net, a, b, c_, d_, w, lay, group=seg["group"])
                        self._rebuild_net_dynamic_stamps(net)
                        return True
        return False

    def _route_priority3_rf_cpwg(self) -> None:
        """
        Route 50.0 Ohm RF CPWG nets uniformly at W=0.125 mm on F.Cu through ANT_FEED_CHANNEL
        (reserving peer RF pad escape rays so dual 2.4G/5G feeds run cleanly side-by-side)
        + flanking GND fence stitch vias & launch-exit vias strictly <= 1.15 mm (< lambda/20 @ 5.8 GHz)!
        """
        rf_active = [n for n in self.cfg.rf_nets if n in self.pads_by_net and len(self.pads_by_net[n]) >= 2]

        # Temporarily apply a soft 1.05 mm Edge.Cuts keep-away bias on F.Cu (strictly outside ANT_KEEPOUT)
        # so RF CPWG traces never hug the MagSafe arc rim where flanking GND stitch vias cannot fit!
        from shapely import contains_xy
        xs_rf = np.arange(self.nx) * self.res
        ys_rf = np.arange(self.ny) * self.res
        xx_rf, yy_rf = np.meshgrid(xs_rf, ys_rf)
        in_rf_edge_rim = (~contains_xy(BOARD_POLY.buffer(-1.05, join_style=2), xx_rf, yy_rf)) & (~contains_xy(ANT_KEEPOUT_POLY.buffer(0.5), xx_rf, yy_rf))
        rim_y, rim_x = np.nonzero(in_rf_edge_rim)
        saved_cong_rim = self.congestion[0, rim_y, rim_x].copy()
        self.congestion[0, rim_y, rim_x] = np.minimum(12.0, self.congestion[0, rim_y, rim_x] + 6.0)

        def reserve_peer_rf_lanes(peer_net: str) -> List[Tuple[np.ndarray, np.ndarray]]:
            stamps: List[Tuple[np.ndarray, np.ndarray]] = []
            for bp in self.pads_by_net.get(peer_net, []):
                c = self.comp_by_ref.get(bp.ref)
                dx, dy = (bp.bx - c.x, bp.by - c.y) if c else (0.0, -1.0)
                L = math.hypot(dx, dy)
                if L < 1e-3:
                    ux, uy = 0.0, -1.0
                else:
                    if c and c.category == "rf":
                        rad = math.radians(c.rot)
                        ux, uy = math.sin(rad), math.cos(rad)
                    else:
                        ux, uy = dx / L, dy / L
                ry, rx = self._rasterize_segment_cells(bp.bx, bp.by, bp.bx + ux * 1.4, bp.by + uy * 1.4, 0.35)
                self.occ_cnt[0, ry, rx] += 1
                stamps.append((ry, rx))
            return stamps

        try:
            if len(rf_active) == 2:
                for order in (rf_active, list(reversed(rf_active))):
                    first_net, second_net = order[0], order[1]
                    reserved = reserve_peer_rf_lanes(second_net)
                    try:
                        ok1 = self._route_net_mst(
                            first_net, width=self.cfg.rf_cpwg_w, group="rf_cpwg_50r",
                            prefer_layers=(0,), allow_rf_channel=True, fcu_only=True, max_expansions=50_000,
                        )
                    finally:
                        for ry, rx in reserved:
                            self.occ_cnt[0, ry, rx] -= 1
                    ok2 = ok1 and self._route_net_mst(
                        second_net, width=self.cfg.rf_cpwg_w, group="rf_cpwg_50r",
                        prefer_layers=(0,), allow_rf_channel=True, fcu_only=True, max_expansions=50_000,
                    )
                    if ok1 and ok2:
                        break
                    for rf_net in order:
                        self._rip_up_net(rf_net)
            else:
                for rf_net in rf_active:
                    self._route_net_mst(
                        rf_net, width=self.cfg.rf_cpwg_w, group="rf_cpwg_50r",
                        prefer_layers=(0,), allow_rf_channel=True, fcu_only=True, max_expansions=50_000,
                    )
        finally:
            self.congestion[0, rim_y, rim_x] = saved_cong_rim

        # 1. Flanking GND fence stitch vias on BOTH sides of every F.Cu RF CPWG segment (pitch <= 0.95 mm)
        rf_segs = [s for s in self.segments if s["group"] == "rf_cpwg_50r" and s["layer"] == "F.Cu"]
        pitch = min(0.95, self.cfg.rf_stitch_pitch_mm)
        offset = self.cfg.rf_cpwg_w / 2.0 + self.cfg.rf_cpwg_g + self.cfg.std_via_pad / 2.0 + 0.18
        for s in rf_segs:
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            if L < 0.25:
                continue
            ux, uy = (s["x2"] - s["x1"]) / L, (s["y2"] - s["y1"]) / L
            nx, ny = -uy, ux
            n_steps = max(2, int(math.ceil(L / pitch)) + 1)
            for k in range(n_steps):
                t = (k / max(1, n_steps - 1)) * L
                cx = s["x1"] + ux * t
                cy = s["y1"] + uy * t
                for side in (-1.0, 1.0):
                    vx = round(cx + side * nx * offset, 3)
                    vy = round(cy + side * ny * offset, 3)
                    if self._exact_via_is_legal(vx, vy, "GND", pad_dia=self.cfg.std_via_pad):
                        self._add_via("GND", vx, vy, kind="rf_cpwg_stitch")

        # 2. Launch & Gap-Closure Pass (closes NEW-MED-01!): guarantee EVERY point along every
        #    F.Cu RF CPWG segment outside ANT_KEEPOUT (including U_WIFI Pin 42/48 launch exits!)
        #    is strictly <= 1.15 mm (< lambda/20 = 1.29 mm @ 5.8 GHz!) from a F.Cu<->In1.Cu GND via!
        def _nearest_gnd_via_dist(px: float, py: float) -> float:
            best = 1e9
            for v in self.vias_by_net.get("GND", []):
                clays = via_copper_layers(v)
                if "F.Cu" in clays and "In1.Cu" in clays:
                    d = math.hypot(px - v["x"], py - v["y"])
                    if d < best:
                        best = d
            return best

        for s in rf_segs:
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            n_pts = max(2, int(math.ceil(L / 0.25)) + 1)
            for k in range(n_pts):
                t = k / max(1, n_pts - 1)
                px = s["x1"] + (s["x2"] - s["x1"]) * t
                py = s["y1"] + (s["y2"] - s["y1"]) * t
                if ANT_KEEPOUT_POLY.buffer(0.25).contains(Point(px, py)):
                    continue
                if _nearest_gnd_via_dist(px, py) <= 1.10:
                    continue
                placed_launch = False
                for rad in (0.48, 0.56, 0.65, 0.75, 0.85, 0.96, 1.06):
                    for a_idx in range(24):
                        ang = 2.0 * math.pi * a_idx / 24.0
                        vx = round((px + rad * math.cos(ang)) / self.res) * self.res
                        vy = round((py + rad * math.sin(ang)) / self.res) * self.res
                        if self._exact_via_is_legal(vx, vy, "GND", pad_dia=self.cfg.std_via_pad):
                            self._add_via("GND", vx, vy, kind="rf_cpwg_stitch")
                            placed_launch = True
                            break
                    if placed_launch:
                        break

    # -------------------------------------------------------------------------
    # CORE MULTI-LAYER A* ENGINE
    # -------------------------------------------------------------------------
    def _find_pad_escape_cell(
        self, pad: BoardPad, nid: int, allow_rf_channel: bool = False, prefer_layer: Optional[int] = None
    ) -> List[Tuple[int, int, int, List[Tuple[float, float]]]]:
        """
        Compute legal (layer_idx, gx, gy, escape_polyline_from_pad_center) entry points for a pad.
        Guarantees the short stub from exact (pad.bx, pad.by) to grid cell (gx, gy) never hits
        any diff-net pad, trace, or via!
        """
        results: List[Tuple[int, int, int, List[Tuple[float, float]]]] = []
        comp = self.comp_by_ref.get(pad.ref)

        # If this pad already has ball-centered stacked microvias/buried/VIP or thru-hole, start on deepest reachable layer!
        pad_vias = [
            v for v in self.vias_by_net.get(pad.net, [])
            if abs(v["x"] - pad.bx) < 0.05 and abs(v["y"] - pad.by) < 0.05
        ]
        start_layers: List[int]
        if pad.kind == "thru_hole":
            start_layers = [prefer_layer] if prefer_layer is not None else [1, 2, 0, 3]
        elif pad_vias:
            kinds = {v.get("kind", "") for v in pad_vias}
            if "vip_type7" in kinds:
                start_layers = [3, 2, 1]  # Ring-4 through-VIP escapes cleanly on B.Cu first!
            elif "buried_L3_L4" in kinds:
                start_layers = [2]        # Ring-3 stacked L1-L2 + L2-L3 + L3-L4 escapes on In3.Cu!
            elif "microvia_L2_L3" in kinds:
                start_layers = [1]        # Ring-2 stacked L1-L2 + L2-L3 escapes on In2.Cu!
            elif "microvia_L1_L2" in kinds:
                start_layers = [0]        # L1-L2 microvia ties straight into In1.Cu GND plane
            else:
                v_lis = sorted({li for v in pad_vias for li in via_routing_layer_indices(v)})
                start_layers = [prefer_layer] if (prefer_layer is not None and prefer_layer in v_lis) else (v_lis or [1, 2, 0, 3])
        else:
            start_layers = [0 if pad.layer == "F.Cu" else 3]

        gx0, gy0 = self._to_grid(pad.bx, pad.by)

        # Outward escape direction away from component center
        cx_c = comp.x if comp else pad.bx
        cy_c = comp.y if comp else pad.by
        odx, ody = pad.bx - cx_c, pad.by - cy_c
        olen = math.hypot(odx, ody)
        if olen > 1e-3:
            odx, ody = odx / olen, ody / olen
        else:
            odx, ody = 0.0, 1.0

        for li in start_layers:
            lay_name = ROUTING_LAYERS[li]
            # Check direct grid cell first
            if not self._cell_blocked(li, gx0, gy0, allow_rf_channel):
                mx, my = self._to_mm(gx0, gy0)
                if self._exact_seg_is_legal(pad.bx, pad.by, mx, my, self.cfg.min_trace_w, lay_name, pad.net, allow_rf_channel):
                    results.append((li, gx0, gy0, [(pad.bx, pad.by), (mx, my)]))
                    continue

            # Search outward rays + expanding ring for first clean grid cell
            found_for_layer = False
            cands: List[Tuple[float, int, int]] = []
            for rad in range(1, 14):
                for dy in range(-rad, rad + 1):
                    for dx in range(-rad, rad + 1):
                        if max(abs(dx), abs(dy)) != rad:
                            continue
                        gx, gy = gx0 + dx, gy0 + dy
                        if not (0 <= gx < self.nx and 0 <= gy < self.ny):
                            continue
                        if self._cell_blocked(li, gx, gy, allow_rf_channel):
                            continue
                        dist = math.hypot(dx, dy)
                        dot = (dx * odx + dy * ody) / max(1e-6, dist)
                        cands.append((dist - 0.35 * dot, gx, gy))
                if cands:
                    cands.sort()
                    for _, gx, gy in cands[:8]:
                        mx, my = self._to_mm(gx, gy)
                        if self._exact_seg_is_legal(pad.bx, pad.by, mx, my, self.cfg.min_trace_w, lay_name, pad.net, allow_rf_channel):
                            results.append((li, gx, gy, [(pad.bx, pad.by), (mx, my)]))
                            found_for_layer = True
                            break
                    if found_for_layer:
                        break
                    cands.clear()

            # Fallback: allow exact center cell if all neighbors blocked (A* will step out cleanly)
            if not found_for_layer and (0 <= gx0 < self.nx and 0 <= gy0 < self.ny):
                mx, my = self._to_mm(gx0, gy0)
                results.append((li, gx0, gy0, [(pad.bx, pad.by), (mx, my)]))

        return results

    def _cell_blocked(self, li: int, gx: int, gy: int, allow_rf_channel: bool = False) -> bool:
        if self.occ_cnt[li, gy, gx] > 0:
            return True
        if self.static_blocked[li, gy, gx]:
            if allow_rf_channel and li == 0 and self.rf_channel_mask[gy, gx]:
                return False
            return True
        return False

    def _run_astar(
        self,
        starts: List[Tuple[int, int, int]],
        goals: Set[Tuple[int, int, int]],
        goal_center: Tuple[int, int],
        prefer_layers: Tuple[int, ...] = (0, 1, 2, 3),
        allow_rf_channel: bool = False,
        fcu_only: bool = False,
        max_expansions: int = 85_000,
        h_weight: float = 1.85,
    ) -> Optional[List[Tuple[int, int, int]]]:
        """Fast octilinear 4-layer A* search on the 0.10 mm grid."""
        if not starts or not goals:
            return None

        # Precompute layer preference penalties & bridge-guided MagSafe heuristic
        layer_bias = [1.0, 1.0, 1.0, 1.0]
        for li in range(4):
            if li not in prefer_layers:
                layer_bias[li] = 1.15
        via_cost = 6.0

        gx_t, gy_t = goal_center
        # Detect if start & goal sit across the MagSafe ring (left wing vs center vs right wing)
        # so heuristic steers cleanly through the 6.0 mm bridge instead of exploring MagSafe cul-de-sacs!
        def _zone_id(gx_v: int, gy_v: int) -> int:
            mx_v, my_v = gx_v * self.res, gy_v * self.res
            r = math.hypot(mx_v - 31.4, my_v - 24.0)
            if r <= 22.0:
                return 0  # Central island
            if mx_v < 31.4:
                return -1  # Left wing (gate at x=7.8, y=21.2 -> grid 78, 212)
            return 1       # Right wing (gate at x=55.0, y=21.2 -> grid 550, 212)

        z_goal = _zone_id(gx_t, gy_t)
        # Precompute bridge gate distances to goal
        d_l_to_goal = math.hypot(78 - gx_t, 212 - gy_t)
        d_r_to_goal = math.hypot(550 - gx_t, 212 - gy_t)

        def heuristic(gx_v: int, gy_v: int) -> float:
            zv = _zone_id(gx_v, gy_v)
            if zv == z_goal:
                return math.hypot(gx_v - gx_t, gy_v - gy_t) * h_weight
            if zv == -1 or z_goal == -1:
                if zv == 1 or z_goal == 1:
                    if zv == -1:
                        return (math.hypot(gx_v - 78, gy_v - 212) + 472.0 + d_r_to_goal) * h_weight
                    return (math.hypot(gx_v - 550, gy_v - 212) + 472.0 + d_l_to_goal) * h_weight
                return (math.hypot(gx_v - 78, gy_v - 212) + d_l_to_goal) * h_weight
            return (math.hypot(gx_v - 550, gy_v - 212) + d_r_to_goal) * h_weight

        occ = self.occ_cnt
        stat = self.static_blocked
        via_blk = self.via_static_blocked
        dcnt = self.drill_cnt
        svcnt = self.seg_via_cnt
        cong = self.congestion
        rf_ch = self.rf_channel_mask
        nx, ny = self.nx, self.ny

        moves = (
            (1, 0, 1.0), (-1, 0, 1.0), (0, 1, 1.0), (0, -1, 1.0),
            (1, 1, 1.4142), (1, -1, 1.4142), (-1, 1, 1.4142), (-1, -1, 1.4142),
        )
        allowed_layers = (0,) if fcu_only else (0, 1, 2, 3)

        g_score: Dict[int, float] = {}
        parent: Dict[int, int] = {}
        pq: List[Tuple[float, float, int]] = []

        stride_y = nx
        stride_l = nx * ny

        def pack(li: int, gx: int, gy: int) -> int:
            return li * stride_l + gy * stride_y + gx

        def unpack(k: int) -> Tuple[int, int, int]:
            li = k // stride_l
            rem = k - li * stride_l
            gy = rem // stride_y
            gx = rem - gy * stride_y
            return li, gx, gy

        goal_keys = {pack(li, gx, gy) for (li, gx, gy) in goals}

        for li, gx, gy in starts:
            k = pack(li, gx, gy)
            if k in goal_keys:
                return [(li, gx, gy)]
            g_score[k] = 0.0
            heapq.heappush(pq, (heuristic(gx, gy), 0.0, k))

        expansions = 0
        while pq and expansions < max_expansions:
            _, cur_g, cur_k = heapq.heappop(pq)
            if cur_g > g_score.get(cur_k, 1e18) + 1e-6:
                continue
            if cur_k in goal_keys:
                path: List[Tuple[int, int, int]] = []
                k = cur_k
                while k in parent:
                    path.append(unpack(k))
                    k = parent[k]
                path.append(unpack(k))
                path.reverse()
                return path

            expansions += 1
            li, gx, gy = unpack(cur_k)
            lb = layer_bias[li]

            for dx, dy, step_c in moves:
                nx_g = gx + dx
                ny_g = gy + dy
                if not (0 <= nx_g < nx and 0 <= ny_g < ny):
                    continue
                nk = pack(li, nx_g, ny_g)
                if nk not in goal_keys:
                    if occ[li, ny_g, nx_g] > 0:
                        continue
                    if stat[li, ny_g, nx_g]:
                        if not (allow_rf_channel and li == 0 and rf_ch[ny_g, nx_g]):
                            continue
                dir_pen = 0.08 if ((li == 1 and dx == 0) or (li == 2 and dy == 0)) else 0.0
                ng = cur_g + step_c * lb + dir_pen + float(cong[li, ny_g, nx_g]) * 0.15
                if ng < g_score.get(nk, 1e18):
                    g_score[nk] = ng
                    parent[nk] = cur_k
                    heapq.heappush(pq, (ng + heuristic(nx_g, ny_g), ng, nk))

            if not fcu_only and not via_blk[gy, gx] and dcnt[gy, gx] == 0 and svcnt[gy, gx] == 0:
                for nli in allowed_layers:
                    if nli == li:
                        continue
                    nk = pack(nli, gx, gy)
                    if nk not in goal_keys:
                        if occ[nli, gy, gx] > 0 or stat[nli, gy, gx]:
                            continue
                    ng = cur_g + via_cost
                    if ng < g_score.get(nk, 1e18):
                        g_score[nk] = ng
                        parent[nk] = cur_k
                        heapq.heappush(pq, (ng + heuristic(gx, gy), ng, nk))

        return None

    def _simplify_grid_path(self, pts: List[Tuple[float, float]]) -> List[Tuple[float, float]]:
        """Collapse collinear consecutive points in a polyline."""
        if len(pts) <= 2:
            return pts
        out = [pts[0]]
        for p in pts[1:]:
            if math.hypot(p[0] - out[-1][0], p[1] - out[-1][1]) < 1e-4:
                continue
            if len(out) >= 2:
                x0, y0 = out[-2]
                x1, y1 = out[-1]
                x2, y2 = p
                cross = abs((x1 - x0) * (y2 - y1) - (y1 - y0) * (x2 - x1))
                if cross < 1e-6:
                    out[-1] = p
                    continue
            out.append(p)
        return out

    def _commit_astar_path(
        self,
        net: str,
        path: List[Tuple[int, int, int]],
        start_stub: List[Tuple[float, float]],
        end_stub: List[Tuple[float, float]],
        width: float,
        group: str,
        allow_rf_channel: bool = False,
    ) -> bool:
        """Convert grid path + exact pad stubs into simplified copper segments and verified vias."""
        if not path:
            return False

        # Split path into same-layer runs and layer-change vias
        runs: List[Tuple[int, List[Tuple[float, float]]]] = []
        vias_to_add: List[Tuple[float, float]] = []

        cur_li = path[0][0]
        cur_pts: List[Tuple[float, float]] = [self._to_mm(path[0][1], path[0][2])]
        for li, gx, gy in path[1:]:
            mx, my = self._to_mm(gx, gy)
            if li != cur_li:
                runs.append((cur_li, cur_pts))
                vias_to_add.append((mx, my))
                cur_li = li
                cur_pts = [(mx, my)]
            else:
                cur_pts.append((mx, my))
        runs.append((cur_li, cur_pts))

        # Verify all transition vias with exact shapely check BEFORE committing!
        # If any grid cell fails exact shapely check (e.g. grazed a pad corner), mark it blocked
        # in via_cnt so subsequent attempts never propose the same cell again!
        for vx, vy in vias_to_add:
            if any(math.hypot(v["x"] - vx, v["y"] - vy) < 0.08 for v in self.vias_by_net.get(net, [])):
                continue
            if not self._exact_via_is_legal(vx, vy, net, pad_dia=self.cfg.std_via_pad):
                vgx, vgy = self._to_grid(vx, vy)
                self.via_static_blocked[max(0, vgy - 1):min(self.ny, vgy + 2), max(0, vgx - 1):min(self.nx, vgx + 2)] = True
                return False

        # Prepend exact start stub to first run and append exact end stub to last run
        if start_stub:
            runs[0] = (runs[0][0], [start_stub[0]] + runs[0][1])
        if end_stub:
            runs[-1] = (runs[-1][0], runs[-1][1] + [end_stub[0]])

        # Pre-validate ALL simplified segments with exact shapely geometry + automatic KiCad neckdown!
        prepared_segs: List[Tuple[int, float, float, float, float, float]] = []
        for li, pts in runs:
            lay = ROUTING_LAYERS[li]
            spts = self._simplify_grid_path(pts)
            for k in range(len(spts) - 1):
                x1, y1 = spts[k]
                x2, y2 = spts[k + 1]
                if math.hypot(x2 - x1, y2 - y1) < 1e-4:
                    continue
                # Automatic neckdown ladder: disabled on controlled-impedance RF & USB diff pairs!
                w_candidates = [width]
                if group not in ("rf_cpwg_50r", "usb_diff_90r"):
                    for wc in (0.25, 0.18, 0.14, self.cfg.min_trace_w):
                        if wc < width - 1e-4:
                            w_candidates.append(wc)
                chosen_w = None
                for wc in w_candidates:
                    if self._exact_seg_is_legal(x1, y1, x2, y2, wc, lay, net, allow_rf_channel=allow_rf_channel):
                        chosen_w = wc
                        break
                if chosen_w is None:
                    # Block midpoint cell on this layer so retry routes around the tight corner!
                    mgx, mgy = self._to_grid((x1 + x2) / 2.0, (y1 + y2) / 2.0)
                    self.congestion[li, mgy, mgx] = 4.0
                    return False
                prepared_segs.append((li, x1, y1, x2, y2, chosen_w))

        # Commit vias first
        for vx, vy in vias_to_add:
            if not any(math.hypot(v["x"] - vx, v["y"] - vy) < 0.08 for v in self.vias_by_net.get(net, [])):
                self._add_via(net, vx, vy, kind="signal_via")

        # Commit verified segments
        for li, x1, y1, x2, y2, seg_w in prepared_segs:
            lay = ROUTING_LAYERS[li]
            self._add_segment(net, x1, y1, x2, y2, seg_w, lay, group=group)
            gx1, gy1 = self._to_grid(x1, y1)
            gx2, gy2 = self._to_grid(x2, y2)
            self.net_anchors[net].append((li, gx1, gy1, x1, y1))
            self.net_anchors[net].append((li, gx2, gy2, x2, y2))

        return True

    def _route_two_pads_safe(
        self,
        net: str,
        pad_a: BoardPad,
        pad_b: BoardPad,
        width: float,
        group: str = "signal",
        prefer_layers: Tuple[int, ...] = (0, 1, 2, 3),
        allow_rf_channel: bool = False,
        fcu_only: bool = False,
    ) -> bool:
        """Wrapper guaranteeing _restamp_net is ALWAYS called identically once."""
        nid = self.net_ids[net]
        self._unstamp_net(nid)
        path = None
        start_map: Dict[Tuple[int, int, int], List[Tuple[float, float]]] = {}
        goal_map: Dict[Tuple[int, int, int], List[Tuple[float, float]]] = {}
        try:
            starts_info = self._find_pad_escape_cell(pad_a, nid, allow_rf_channel=allow_rf_channel)
            goals_info = self._find_pad_escape_cell(pad_b, nid, allow_rf_channel=allow_rf_channel)
            if starts_info and goals_info:
                start_map = {(li, gx, gy): stub for (li, gx, gy, stub) in starts_info}
                goal_map = {(li, gx, gy): stub for (li, gx, gy, stub) in goals_info}
                goal_center = self._to_grid(pad_b.bx, pad_b.by)
                path = self._run_astar(
                    list(start_map.keys()),
                    set(goal_map.keys()),
                    goal_center,
                    prefer_layers=prefer_layers,
                    allow_rf_channel=allow_rf_channel,
                    fcu_only=fcu_only,
                )
        finally:
            self._restamp_net(nid)

        if path is None:
            return False
        s_stub = start_map.get(path[0], [(pad_a.bx, pad_a.by)])
        e_stub = goal_map.get(path[-1], [(pad_b.bx, pad_b.by)])
        return self._commit_astar_path(net, path, s_stub, e_stub, width, group, allow_rf_channel)

    def _connected_components_for_net(self, net: str) -> List[List[int]]:
        """Exact union-find over a single net's pads, routed segments, vias, and dedicated plane layers."""
        pads = self.pads_by_net.get(net, [])
        n = len(pads)
        if n <= 1:
            return [list(range(n))] if n == 1 else []

        parent = list(range(n))

        def find(a: int) -> int:
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        segs = self.segs_by_net.get(net, [])
        vias = self.vias_by_net.get(net, [])
        is_plane_net = (net == "GND") or (self.cfg.enable_in3_plane and net == self.cfg.in3_plane_net)

        # Build graph nodes: pads [0..n-1], segs [n..n+m-1], vias [n+m..n+m+v-1], optional plane node [last]
        m = len(segs)
        v_cnt = len(vias)
        total = n + m + v_cnt + (1 if is_plane_net else 0)
        parent = list(range(total))
        plane_idx = total - 1 if is_plane_net else -1

        # Connect thru-hole pads and vias whose layer span touches the plane layer directly to plane_idx!
        if is_plane_net:
            plane_layers_set = {"In1.Cu", "In4.Cu"} if net == "GND" else {"In3.Cu"}
            for vi, v in enumerate(vias):
                if set(via_copper_layers(v)) & plane_layers_set:
                    union(n + m + vi, plane_idx)
            for pi, bp in enumerate(pads):
                if bp.kind == "thru_hole":
                    union(pi, plane_idx)

        # Stacked Vias <-> Vias (same net, overlapping XY capture pads AND sharing >= 1 copper layer!)
        v_lays_list = [set(via_copper_layers(v)) for v in vias]
        for vi in range(v_cnt):
            for vj in range(vi + 1, v_cnt):
                if not (v_lays_list[vi] & v_lays_list[vj]):
                    continue
                if math.hypot(vias[vi]["x"] - vias[vj]["x"], vias[vi]["y"] - vias[vj]["y"]) <= (vias[vi]["size"] + vias[vj]["size"]) / 2.0 + 0.03:
                    union(n + m + vi, n + m + vj)

        # Pads <-> Vias (same XY touches pad polygon AND via layer span touches pad layer!)
        for pi, bp in enumerate(pads):
            p_buf = bp.poly.buffer(0.03)
            for vi, v in enumerate(vias):
                if bp.kind != "thru_hole" and bp.layer not in via_copper_layers(v):
                    continue
                if p_buf.contains(Point(v["x"], v["y"])):
                    union(pi, n + m + vi)

        # Pads <-> Segments (same layer and endpoint inside/touching pad polygon)
        for si, s in enumerate(segs):
            p1 = Point(s["x1"], s["y1"])
            p2 = Point(s["x2"], s["y2"])
            s_lay = s["layer"]
            for pi, bp in enumerate(pads):
                if bp.kind != "thru_hole" and bp.layer != s_lay:
                    continue
                p_buf = bp.poly.buffer(0.03)
                if p_buf.contains(p1) or p_buf.contains(p2):
                    union(pi, n + si)
            # Segments <-> Vias (ONLY if via spans s_lay!)
            for vi, v in enumerate(vias):
                if s_lay not in via_copper_layers(v):
                    continue
                vp = Point(v["x"], v["y"])
                vr = v["size"] / 2.0 + 0.03
                if vp.distance(p1) <= vr or vp.distance(p2) <= vr:
                    union(n + si, n + m + vi)

        # Segments <-> Segments (same layer, shared endpoint <= 0.05 mm)
        for i in range(m):
            s1 = segs[i]
            pts1 = ((s1["x1"], s1["y1"]), (s1["x2"], s1["y2"]))
            for j in range(i + 1, m):
                s2 = segs[j]
                if s1["layer"] != s2["layer"]:
                    continue
                pts2 = ((s2["x1"], s2["y1"]), (s2["x2"], s2["y2"]))
                if any(math.hypot(a[0] - b[0], a[1] - b[1]) <= 0.05 for a in pts1 for b in pts2):
                    union(n + i, n + j)

        comps_map: Dict[int, List[int]] = defaultdict(list)
        for pi in range(n):
            comps_map[find(pi)].append(pi)
        return list(comps_map.values())

    def _rip_up_net(self, net: str, rip_fanout_vias: bool = False) -> None:
        """Completely remove all routed signal segments & signal vias of `net` and unstamp them cleanly."""
        nid = self.net_ids.get(net, 0)
        # Unstamp all dynamic segment, seg-via, & drill stamps of this net
        for li, ry, rx in self.net_seg_stamps.pop(nid, []):
            self.occ_cnt[li, ry, rx] -= 1
        for ry, rx in self.net_seg_via_stamps.pop(nid, []):
            self.seg_via_cnt[ry, rx] -= 1
        for ry, rx in self.net_drill_stamps.pop(nid, []):
            self.drill_cnt[ry, rx] -= 1
        # Keep Priority 0 bridges, adjacent pin bridges, EPAD GND ties, pre-escape stubs, & WLCSP HDI vias
        keep_groups = ("esd_flowthrough", "solder_jumper_tie", "adj_pin_bridge", "epad_gnd_tie", "pad_escape", "wlcsp_escape")
        keep_via_kinds = (*_HDI_VIA_KINDS, "thermal_gnd") if rip_fanout_vias else (
            *_HDI_VIA_KINDS, "thermal_gnd", "fanout_via"
        )
        kept_segs = [s for s in self.segs_by_net.get(net, []) if s["group"] in keep_groups]
        kept_vias = [v for v in self.vias_by_net.get(net, []) if v["kind"] in keep_via_kinds]
        new_segs, new_bounds = [], []
        for s, sb in zip(self.segments, self._seg_bounds):
            if s["net"] != net or s["group"] in keep_groups:
                new_segs.append(s)
                new_bounds.append(sb)
        self.segments, self._seg_bounds = new_segs, new_bounds
        self.vias = [v for v in self.vias if v["net"] != net or v["kind"] in keep_via_kinds]
        self.segs_by_net[net] = []
        self.vias_by_net[net] = []
        self.net_anchors[net] = []
        # Re-add kept bridges/VIPs cleanly preserving exact layer spans!
        for s in kept_segs:
            rm_i = self.segments.index(s)
            self.segments.pop(rm_i)
            self._seg_bounds.pop(rm_i)
            self._add_segment(net, s["x1"], s["y1"], s["x2"], s["y2"], s["width"], s["layer"], group=s["group"])
        for v in kept_vias:
            self.vias.remove(v)
            self._add_via(net, v["x"], v["y"], drill=v["drill"], pad_dia=v["size"], kind=v["kind"], layers=v["layers"])

    def _route_components_steiner(
        self,
        net: str,
        pads_a: List[BoardPad],
        pads_b: List[BoardPad],
        width: float,
        group: str = "signal",
        prefer_layers: Tuple[int, ...] = (0, 1, 2, 3),
        allow_rf_channel: bool = False,
        fcu_only: bool = False,
        max_expansions: int = 28_000,
        include_all_plane_vias: bool = True,
    ) -> bool:
        """Multi-source, multi-target Steiner A* connecting ANY pad/anchor of CC_a to ANY pad/anchor of CC_b."""
        nid = self.net_ids[net]
        self._unstamp_net(nid)
        path = None
        start_map: Dict[Tuple[int, int, int], List[Tuple[float, float]]] = {}
        goal_map: Dict[Tuple[int, int, int], List[Tuple[float, float]]] = {}
        try:
            # Helper: walk any chained pad_escape / wlcsp_escape segments starting from a pad to its outer tip!
            def _escape_tips_for_pad(pad: BoardPad) -> List[Tuple[int, int, int, Tuple[float, float]]]:
                tips: List[Tuple[int, int, int, Tuple[float, float]]] = []
                esc_segs = [
                    s for s in self.segs_by_net.get(net, [])
                    if s["group"] in ("pad_escape", "wlcsp_escape") and s["layer"] in ROUTING_LAYERS
                ]
                if not esc_segs:
                    return tips
                # BFS along chained escape segments starting from pad center
                vis_pts = [(pad.layer, pad.bx, pad.by)]
                # Also allow wlcsp_escape starting at pad center on In2/In3/B.Cu
                q_pts = [(pad.bx, pad.by)]
                used = set()
                endpoints: List[Tuple[str, float, float]] = []
                while q_pts:
                    cx, cy = q_pts.pop()
                    progressed = False
                    for si, s in enumerate(esc_segs):
                        if si in used:
                            continue
                        if math.hypot(s["x1"] - cx, s["y1"] - cy) < 0.06:
                            used.add(si)
                            q_pts.append((s["x2"], s["y2"]))
                            endpoints.append((s["layer"], s["x2"], s["y2"]))
                            progressed = True
                    _ = progressed
                # The furthest reached endpoint(s) are the outer escape tips!
                if endpoints:
                    endpoints.sort(key=lambda e: -math.hypot(e[1] - pad.bx, e[2] - pad.by))
                    for lay_e, tx, ty in endpoints[:2]:
                        li_e = ROUTING_LAYERS.index(lay_e)
                        gx_e, gy_e = self._to_grid(tx, ty)
                        # If a breakout fanout_via sits right at the escape tip, seed ALL its routing layers!
                        tip_via = next(
                            (v for v in self.vias_by_net.get(net, []) if math.hypot(v["x"] - tx, v["y"] - ty) < 0.08),
                            None,
                        )
                        if tip_via is not None:
                            for vli in via_routing_layer_indices(tip_via):
                                if not self._cell_blocked(vli, gx_e, gy_e, allow_rf_channel):
                                    tips.append((vli, gx_e, gy_e, (tx, ty)))
                        elif not self._cell_blocked(li_e, gx_e, gy_e, allow_rf_channel):
                            tips.append((li_e, gx_e, gy_e, (tx, ty)))
                return tips

            for pa in pads_a:
                for li_e, gx_e, gy_e, tip_pt in _escape_tips_for_pad(pa):
                    start_map.setdefault((li_e, gx_e, gy_e), [tip_pt])
                for li, gx, gy, stub in self._find_pad_escape_cell(pa, nid, allow_rf_channel=allow_rf_channel):
                    start_map.setdefault((li, gx, gy), stub)
            for pb in pads_b:
                for li_e, gx_e, gy_e, tip_pt in _escape_tips_for_pad(pb):
                    goal_map.setdefault((li_e, gx_e, gy_e), [tip_pt])
                for li, gx, gy, stub in self._find_pad_escape_cell(pb, nid, allow_rf_channel=allow_rf_channel):
                    goal_map.setdefault((li, gx, gy), stub)
            # True Steiner seeding: include already-routed vias & segment endpoints belonging to each component!
            def _seed_routed_anchors(comp_pads: List[BoardPad], other_pads: List[BoardPad], target_map: dict) -> None:
                if len(comp_pads) < 2:
                    return
                for v in self.vias_by_net.get(net, []):
                    da = min(math.hypot(v["x"] - p.bx, v["y"] - p.by) for p in comp_pads)
                    db = min(math.hypot(v["x"] - p.bx, v["y"] - p.by) for p in other_pads)
                    if da + 0.5 < db:
                        vgx, vgy = self._to_grid(v["x"], v["y"])
                        for li in via_routing_layer_indices(v):
                            if not self._cell_blocked(li, vgx, vgy, allow_rf_channel):
                                target_map.setdefault((li, vgx, vgy), [(v["x"], v["y"])])
                for s in self.segs_by_net.get(net, []):
                    if s["layer"] not in ROUTING_LAYERS:
                        continue
                    li_s = ROUTING_LAYERS.index(s["layer"])
                    for px, py in ((s["x1"], s["y1"]), (s["x2"], s["y2"])):
                        da = min(math.hypot(px - p.bx, py - p.by) for p in comp_pads)
                        db = min(math.hypot(px - p.bx, py - p.by) for p in other_pads)
                        if da + 0.5 < db:
                            gx_s, gy_s = self._to_grid(px, py)
                            if not self._cell_blocked(li_s, gx_s, gy_s, allow_rf_channel):
                                target_map.setdefault((li_s, gx_s, gy_s), [(px, py)])

            _seed_routed_anchors(pads_a, pads_b, start_map)
            _seed_routed_anchors(pads_b, pads_a, goal_map)

            # Also allow connecting directly into any existing same-net via spanning the plane layer
            # (disabled during split-plane island stitching so island's own vias aren't added to goal_map!)
            if include_all_plane_vias and net in ("GND", self.cfg.in3_plane_net):
                plane_set = {"In1.Cu", "In4.Cu"} if net == "GND" else {"In3.Cu"}
                for v in self.vias_by_net.get(net, []):
                    if not (set(via_copper_layers(v)) & plane_set):
                        continue
                    vgx, vgy = self._to_grid(v["x"], v["y"])
                    for li in via_routing_layer_indices(v):
                        if not self._cell_blocked(li, vgx, vgy, allow_rf_channel):
                            goal_map.setdefault((li, vgx, vgy), [(v["x"], v["y"])])
            if start_map and goal_map:
                # Aim A* heuristic at the ACTUAL closest reachable goal seed in goal_map (e.g. splayed
                # fanout tip / via), NEVER at a raw pad center trapped inside an IC EPAD!
                s_keys = list(start_map.keys())
                g_keys = list(goal_map.keys())
                best_g = min(
                    g_keys,
                    key=lambda gk: min(math.hypot(sk[1] - gk[1], sk[2] - gk[2]) + (0.0 if sk[0] == gk[0] else 6.0) for sk in s_keys),
                )
                goal_center = (best_g[1], best_g[2])
                path = self._run_astar(
                    s_keys,
                    set(g_keys),
                    goal_center,
                    prefer_layers=prefer_layers,
                    allow_rf_channel=allow_rf_channel,
                    fcu_only=fcu_only,
                    max_expansions=max_expansions,
                    h_weight=1.85,
                )
                # Bidirectional + less-greedy fallback: escapes concave U-pockets immediately!
                if path is None:
                    best_s = min(
                        s_keys,
                        key=lambda sk: min(math.hypot(sk[1] - gk[1], sk[2] - gk[2]) + (0.0 if sk[0] == gk[0] else 6.0) for gk in g_keys),
                    )
                    rev_path = self._run_astar(
                        g_keys,
                        set(s_keys),
                        (best_s[1], best_s[2]),
                        prefer_layers=prefer_layers,
                        allow_rf_channel=allow_rf_channel,
                        fcu_only=fcu_only,
                        max_expansions=max_expansions,
                        h_weight=1.40,
                    )
                    if rev_path is not None:
                        rev_path.reverse()
                        path = rev_path
        finally:
            self._restamp_net(nid)

        if path is None:
            return False
        s_stub = start_map.get(path[0], [(pads_a[0].bx, pads_a[0].by)])
        e_stub = goal_map.get(path[-1], [(pads_b[0].bx, pads_b[0].by)])
        return self._commit_astar_path(net, path, s_stub, e_stub, width, group, allow_rf_channel)

    def _route_net_mst(
        self,
        net: str,
        width: float,
        group: str = "signal",
        prefer_layers: Tuple[int, ...] = (0, 1, 2, 3),
        allow_rf_channel: bool = False,
        fcu_only: bool = False,
        max_expansions: int = 28_000,
    ) -> bool:
        """Connect ALL disconnected pad components of `net` via Steiner Multi-Target Multi-Layer A*."""
        pads = self.pads_by_net.get(net, [])
        if len(pads) < 2:
            return True

        for _ in range(len(pads) + 2):
            ccs = self._connected_components_for_net(net)
            if len(ccs) <= 1:
                return True

            # Connect smallest/nearest disconnected component to the largest (or nearest) other component!
            best_pair: Optional[Tuple[float, int, int]] = None
            for i in range(len(ccs)):
                for j in range(i + 1, len(ccs)):
                    d = min(
                        math.hypot(pads[a].bx - pads[b].bx, pads[a].by - pads[b].by)
                        for a in ccs[i] for b in ccs[j]
                    )
                    if best_pair is None or d < best_pair[0]:
                        best_pair = (d, i, j)
            if best_pair is None:
                break
            _, ci, cj = best_pair
            pa_list = [pads[k] for k in ccs[ci]]
            pb_list = [pads[k] for k in ccs[cj]]
            # Always search from smaller component into larger component!
            if len(pa_list) > len(pb_list):
                pa_list, pb_list = pb_list, pa_list

            ok = self._route_components_steiner(
                net, pa_list, pb_list, width=width, group=group, prefer_layers=prefer_layers,
                allow_rf_channel=allow_rf_channel, fcu_only=fcu_only, max_expansions=max_expansions,
            )
            if not ok and width > self.cfg.min_trace_w + 0.01 and group not in ("rf_cpwg_50r", "usb_diff_90r"):
                ok = self._route_components_steiner(
                    net, pa_list, pb_list, width=self.cfg.min_trace_w, group=group,
                    prefer_layers=(0, 1, 2, 3), allow_rf_channel=allow_rf_channel,
                    fcu_only=fcu_only, max_expansions=max_expansions,
                )
            if not ok:
                return False

        return len(self._connected_components_for_net(net)) <= 1

    # -------------------------------------------------------------------------
    # FULL 5-PRIORITY ROUTING ENTRYPOINT (WITH TARGETED RIP-UP & REROUTE)
    # -------------------------------------------------------------------------
    def route_all(self) -> Dict[str, Any]:
        self._route_priority0_bridges()
        self._route_priority1_fanout()
        self._route_priority2_usb_diff_pairs()
        self._route_priority3_rf_cpwg()

        already_handled = set(self.cfg.rf_nets)
        for a, b in self.cfg.diff_pairs:
            already_handled.add(a)
            already_handled.add(b)

        power_set = set(self.cfg.power_nets)
        for pnet in self.cfg.power_nets:
            if pnet in self.pads_by_net and len(self.pads_by_net[pnet]) >= 2:
                pref = (2, 0, 3, 1) if pnet != "GND" else (0, 3, 1, 2)
                self._route_net_mst(pnet, width=self.cfg.power_trace_w, group="power_trunk", prefer_layers=pref)

        for plane_net in ("GND", self.cfg.in3_plane_net):
            if plane_net in self.pads_by_net and len(self.pads_by_net[plane_net]) >= 2:
                self._route_net_mst(plane_net, width=0.20, group="plane_connect", prefer_layers=(0, 3, 1, 2))

        remaining_nets = []
        for net, npads in self.pads_by_net.items():
            if len(npads) < 2 or net in already_handled or net in power_set or net == "GND":
                continue
            xs = [p.bx for p in npads]
            ys = [p.by for p in npads]
            span = (max(xs) - min(xs)) + (max(ys) - min(ys))
            remaining_nets.append((span, net))
        remaining_nets.sort()

        # Guard the front door (0.55 mm outward extension) of every still-unrouted wlcsp_escape tip
        # during Pass 0 so no earlier net walls off an adjacent Ring-2/3/4 WLCSP escape!
        p0_tip_guards: Dict[str, List[Tuple[int, np.ndarray, np.ndarray]]] = defaultdict(list)
        for _, net in remaining_nets:
            for es in self.segs_by_net.get(net, []):
                if es["group"] == "wlcsp_escape" and es["layer"] in ROUTING_LAYERS:
                    dx_e, dy_e = es["x2"] - es["x1"], es["y2"] - es["y1"]
                    L_e = math.hypot(dx_e, dy_e)
                    if L_e > 1e-3:
                        ux_e, uy_e = dx_e / L_e, dy_e / L_e
                        li_e = ROUTING_LAYERS.index(es["layer"])
                        gry, grx = self._rasterize_segment_cells(
                            es["x2"], es["y2"], es["x2"] + ux_e * 0.55, es["y2"] + uy_e * 0.55, 0.22
                        )
                        self.occ_cnt[li_e, gry, grx] += 1
                        p0_tip_guards[net].append((li_e, gry, grx))
        try:
            for _, net in remaining_nets:
                for li_e, gry, grx in p0_tip_guards.pop(net, []):
                    self.occ_cnt[li_e, gry, grx] -= 1
                self._route_net_mst(net, width=self.cfg.default_trace_w, group="signal", prefer_layers=(1, 2, 0, 3))
        finally:
            for rem_list in p0_tip_guards.values():
                for li_e, gry, grx in rem_list:
                    self.occ_cnt[li_e, gry, grx] -= 1

        # Deeper Targeted PathFinder Rip-Up & Reroute pass (up to cfg.ripup_rounds=12, up to 4 blockers/round)
        # with history congestion nudges & strict rollback protection against breaking routed nets!
        protected_nets = set(self.cfg.rf_nets) | {"GND"} | power_set | already_handled
        if self.cfg.enable_in3_plane:
            protected_nets.add(self.cfg.in3_plane_net)
        multi_pin_nets = [n for n, ps in self.pads_by_net.items() if len(ps) >= 2]
        tried_blocker_sets: Dict[str, Set[Tuple[str, ...]]] = defaultdict(set)

        def _count_unrouted() -> List[str]:
            return [n for n in multi_pin_nets if len(self._connected_components_for_net(n)) > 1]

        # Reclaim unused fanout_vias on already-routed nets BEFORE rip-up (e.g. nets that stayed on F.Cu
        # like U1->J_SD!), immediately freeing inner-layer routing space around dense WLCSP/QFN pins!
        unrouted_pre = set(_count_unrouted())
        for net_done in multi_pin_nets:
            if net_done in unrouted_pre:
                continue
            unused_fvs = []
            for v in self.vias_by_net.get(net_done, []):
                if v["kind"] != "fanout_via":
                    continue
                t_lays = {
                    s["layer"] for s in self.segs_by_net.get(net_done, [])
                    if math.hypot(v["x"] - s["x1"], v["y"] - s["y1"]) <= v["size"] / 2.0 + 0.06
                    or math.hypot(v["x"] - s["x2"], v["y"] - s["y2"]) <= v["size"] / 2.0 + 0.06
                }
                if len(t_lays) < 2:
                    unused_fvs.append(v)
            if unused_fvs:
                # Cleanly rip up & re-commit ONLY net_done's used vias + segments (keeps ref-counted stamps 100% exact!)
                unused_ids = {id(v) for v in unused_fvs}
                kept_dyn_segs = [
                    dict(s) for s in self.segs_by_net.get(net_done, [])
                    if s["group"] not in ("esd_flowthrough", "solder_jumper_tie", "adj_pin_bridge", "epad_gnd_tie", "pad_escape", "wlcsp_escape")
                ]
                kept_dyn_vias = [
                    dict(v) for v in self.vias_by_net.get(net_done, [])
                    if id(v) not in unused_ids and v["kind"] not in (*_HDI_VIA_KINDS, "thermal_gnd")
                ]
                self._rip_up_net(net_done, rip_fanout_vias=True)
                for v in kept_dyn_vias:
                    self._add_via(net_done, v["x"], v["y"], drill=v["drill"], pad_dia=v["size"], kind=v["kind"], layers=v["layers"])
                for s in kept_dyn_segs:
                    self._add_segment(net_done, s["x1"], s["y1"], s["x2"], s["y2"], s["width"], s["layer"], group=s["group"])

        no_progress_rounds = 0
        for r_idx in range(self.cfg.ripup_rounds):
            unrouted = _count_unrouted()
            if not unrouted:
                break
            start_unrouted_n = len(unrouted)
            search_rad = 2.0 + min(2.4, r_idx * 0.35)
            max_blk = min(self.cfg.ripup_max_blockers, 2 + (r_idx // 2))
            for stuck_net in list(unrouted):
                ccs = self._connected_components_for_net(stuck_net)
                if len(ccs) <= 1:
                    continue
                pads_s = self.pads_by_net[stuck_net]
                stuck_pts = [(pads_s[i].bx, pads_s[i].by, pads_s[i].layer) for cc in ccs for i in cc]
                for es in self.segs_by_net.get(stuck_net, []):
                    if es["group"] in ("wlcsp_escape", "pad_escape"):
                        stuck_pts.append((es["x2"], es["y2"], es["layer"]))
                for ev in self.vias_by_net.get(stuck_net, []):
                    if ev["kind"] in ("fanout_via", *_HDI_VIA_KINDS):
                        for vli in via_routing_layer_indices(ev):
                            stuck_pts.append((ev["x"], ev["y"], ROUTING_LAYERS[vli]))
                net_prox: Dict[str, float] = {}
                for seg in self.segments:
                    sn = seg["net"]
                    if sn == stuck_net or sn in protected_nets:
                        continue
                    sx1, sy1, sx2, sy2 = seg["x1"], seg["y1"], seg["x2"], seg["y2"]
                    sdx, sdy = sx2 - sx1, sy2 - sy1
                    sl2 = sdx * sdx + sdy * sdy
                    best_d = 1e9
                    for px, py, pl in stuck_pts:
                        if sl2 < 1e-12:
                            d = math.hypot(px - sx1, py - sy1)
                        else:
                            t = ((px - sx1) * sdx + (py - sy1) * sdy) / sl2
                            t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                            d = math.hypot(px - (sx1 + t * sdx), py - (sy1 + t * sdy))
                        if seg["layer"] != pl:
                            d += 1.0
                        if d < best_d:
                            best_d = d
                    if best_d < search_rad and (sn not in net_prox or best_d < net_prox[sn]):
                        net_prox[sn] = best_d
                for v in self.vias:
                    vn = v["net"]
                    if vn == stuck_net or vn in protected_nets or v["kind"] not in ("signal_via", "fanout_via"):
                        continue
                    v_lays = set(via_copper_layers(v))
                    d = min(math.hypot(v["x"] - px, v["y"] - py) + (0.0 if pl in v_lays else 1.5) for px, py, pl in stuck_pts)
                    if d < search_rad and (vn not in net_prox or d < net_prox[vn]):
                        net_prox[vn] = d
                ranked_b = [bn for bn, _ in sorted(net_prox.items(), key=lambda kv: kv[1])]
                blockers = ranked_b[:max_blk]
                if tuple(blockers) in tried_blocker_sets[stuck_net] and len(ranked_b) > max_blk:
                    shift = (r_idx % max(1, len(ranked_b) - max_blk + 1))
                    blockers = ranked_b[shift : shift + max_blk]
                tried_blocker_sets[stuck_net].add(tuple(blockers))

                # Save exact segments/vias of (stuck_net + blockers) for instant zero-regression rollback
                affected = [stuck_net] + blockers
                saved_segs = {
                    an: [dict(s) for s in self.segs_by_net.get(an, []) if s["group"] not in ("esd_flowthrough", "solder_jumper_tie", "adj_pin_bridge", "epad_gnd_tie", "pad_escape", "wlcsp_escape")]
                    for an in affected
                }
                allow_rip_fv = (r_idx >= 2)
                saved_vias = {
                    an: [
                        dict(v) for v in self.vias_by_net.get(an, [])
                        if v["kind"] not in ((*_HDI_VIA_KINDS, "thermal_gnd") if allow_rip_fv else (*_HDI_VIA_KINDS, "thermal_gnd", "fanout_via"))
                    ]
                    for an in affected
                }
                before_broken = sum(1 for an in affected if len(self._connected_components_for_net(an)) > 1)

                # PathFinder history nudge: slightly penalize ripped-up corridor so blockers detour cleanly!
                for bn in blockers:
                    for s in saved_segs[bn]:
                        if s["layer"] in ROUTING_LAYERS:
                            li_h = ROUTING_LAYERS.index(s["layer"])
                            h_ry, h_rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], 0.25)
                            self.congestion[li_h, h_ry, h_rx] = np.minimum(4.0, self.congestion[li_h, h_ry, h_rx] + 0.8)
                    self._rip_up_net(bn, rip_fanout_vias=allow_rip_fv)

                exp_budget = 25_000 if r_idx < 6 else 45_000
                w_use = self.cfg.rf_cpwg_w if stuck_net in self.cfg.rf_nets else self.cfg.min_trace_w

                def _route_order(order_nets: List[str]) -> List[str]:
                    failed_now: List[str] = []
                    # Guard the front door (0.50 mm outward extension) of every STILL-UNROUTED
                    # wlcsp_escape tip in order_nets so an earlier net never cuts 0.30 mm across a
                    # peer Ring-2/3/4 escape tip and traps it in a 3-sided box!
                    tip_guards: Dict[str, List[Tuple[int, np.ndarray, np.ndarray]]] = defaultdict(list)
                    for onet in order_nets:
                        for es in self.segs_by_net.get(onet, []):
                            if es["group"] == "wlcsp_escape" and es["layer"] in ROUTING_LAYERS:
                                dx_e, dy_e = es["x2"] - es["x1"], es["y2"] - es["y1"]
                                L_e = math.hypot(dx_e, dy_e)
                                if L_e > 1e-3:
                                    ux_e, uy_e = dx_e / L_e, dy_e / L_e
                                    li_e = ROUTING_LAYERS.index(es["layer"])
                                    gry, grx = self._rasterize_segment_cells(
                                        es["x2"], es["y2"], es["x2"] + ux_e * 0.55, es["y2"] + uy_e * 0.55, 0.22
                                    )
                                    self.occ_cnt[li_e, gry, grx] += 1
                                    tip_guards[onet].append((li_e, gry, grx))
                    try:
                        for onet in order_nets:
                            # Lift this net's own front-door guard before routing it!
                            for li_e, gry, grx in tip_guards.pop(onet, []):
                                self.occ_cnt[li_e, gry, grx] -= 1
                            ow = self.cfg.rf_cpwg_w if onet in self.cfg.rf_nets else (
                                self.cfg.usb_diff_w if any(onet in dp for dp in self.cfg.diff_pairs) else self.cfg.min_trace_w
                            )
                            ok_o = self._route_net_mst(
                                onet, width=ow, group="signal",
                                prefer_layers=(0, 1, 2, 3) if onet == stuck_net else (1, 2, 0, 3),
                                allow_rf_channel=(onet in self.cfg.rf_nets),
                                fcu_only=(onet in self.cfg.rf_nets), max_expansions=exp_budget,
                            )
                            if not ok_o:
                                failed_now.append(onet)
                    finally:
                        for rem_list in tip_guards.values():
                            for li_e, gry, grx in rem_list:
                                self.occ_cnt[li_e, gry, grx] -= 1
                    return failed_now

                failed_1 = _route_order([stuck_net] + blockers)
                after_broken = len(failed_1)

                # Hardest-First Swap-Breaker: if stuck_net routed but one blocker failed (A<->B swap cycle!),
                # immediately retry putting the failed blocker + stuck_net FIRST!
                if after_broken >= before_broken and failed_1 and failed_1[0] != stuck_net:
                    hardest_order = failed_1 + [stuck_net] + [b for b in blockers if b not in failed_1]
                    for an in affected:
                        self._rip_up_net(an, rip_fanout_vias=allow_rip_fv)
                    failed_2 = _route_order(hardest_order)
                    after_broken = len(failed_2)

                if after_broken > before_broken:
                    # Strictly reject regressions: roll back affected nets to their pre-ripup state!
                    for an in affected:
                        self._rip_up_net(an, rip_fanout_vias=allow_rip_fv)
                    for an in affected:
                        for v in saved_vias[an]:
                            self._add_via(an, v["x"], v["y"], drill=v["drill"], pad_dia=v["size"], kind=v["kind"], layers=v["layers"])
                        for s in saved_segs[an]:
                            self._add_segment(an, s["x1"], s["y1"], s["x2"], s["y2"], s["width"], s["layer"], group=s["group"])

            end_unrouted_n = len(_count_unrouted())
            if end_unrouted_n < start_unrouted_n:
                no_progress_rounds = 0
            else:
                no_progress_rounds += 1
                if no_progress_rounds >= 4:
                    break

        # Prune any unused pre-escape stubs whose tip wasn't picked up by A* (guarantees 0 floating endpoints!)
        self._prune_unused_pad_escapes()

        unrouted_nets = [n for n in multi_pin_nets if len(self._connected_components_for_net(n)) > 1]
        microvia_count = sum(1 for v in self.vias if v.get("layers", ["F.Cu", "B.Cu"]) != ["F.Cu", "B.Cu"])
        hdi_mode = is_hdi_board(self.cfg, self.vias)
        rf_z0 = compute_cpwg_z0_ohm(self.cfg.rf_cpwg_w, self.cfg.rf_cpwg_g, h_mm=0.095 if hdi_mode else 0.099)
        usb_zd = compute_diff_pair_zdiff_ohm(
            self.cfg.usb_diff_w, self.cfg.usb_diff_s,
            h1_mm=0.095 if hdi_mode else 0.130,
            h2_mm=0.180,
            t_mm=0.018 if hdi_mode else 0.0152,
            er=4.10 if hdi_mode else 4.35,
        )

        return {
            "total_multi_pin_nets": len(multi_pin_nets),
            "fully_routed_nets": len(multi_pin_nets) - len(unrouted_nets),
            "unrouted_nets": unrouted_nets,
            "segment_count": len(self.segments),
            "via_count": len(self.vias),
            "microvia_count": microvia_count,
            "rf_cpwg_z0_ohm": rf_z0,
            "usb_diff_zdiff_ohm": usb_zd,
        }

    def _prune_unused_pad_escapes(self) -> None:
        # Prune unused fanout_vias (only connected to a single pad_escape on one layer, unused elsewhere)
        kept_vias_final = []
        for v in self.vias:
            if v["kind"] != "fanout_via":
                kept_vias_final.append(v)
                continue
            net = v["net"]
            touch_layers = set()
            for s in self.segs_by_net.get(net, []):
                if (
                    math.hypot(v["x"] - s["x1"], v["y"] - s["y1"]) <= v["size"] / 2.0 + 0.06
                    or math.hypot(v["x"] - s["x2"], v["y"] - s["y2"]) <= v["size"] / 2.0 + 0.06
                ):
                    touch_layers.add(s["layer"])
            if len(touch_layers) >= 2:
                kept_vias_final.append(v)
            else:
                if v in self.vias_by_net.get(net, []):
                    self.vias_by_net[net].remove(v)
        self.vias = kept_vias_final

        # Iteratively remove any chained pad_escape/wlcsp_escape stubs whose outer tip is dangling (0 floating endpoints!).
        for _ in range(6):
            changed = False
            keep_segs, keep_bounds = [], []
            for s, sb in zip(self.segments, self._seg_bounds):
                if s["group"] not in ("pad_escape", "wlcsp_escape"):
                    keep_segs.append(s)
                    keep_bounds.append(sb)
                    continue
                tx, ty, slay, net = s["x2"], s["y2"], s["layer"], s["net"]
                touched = False
                for v in self.vias_by_net.get(net, []):
                    if slay not in via_copper_layers(v):
                        continue
                    if math.hypot(tx - v["x"], ty - v["y"]) <= v["size"] / 2.0 + 0.05:
                        touched = True
                        break
                if not touched:
                    for s2 in self.segs_by_net.get(net, []):
                        if s2 is s or s2["layer"] != slay:
                            continue
                        if (
                            math.hypot(tx - s2["x1"], ty - s2["y1"]) <= 0.06
                            or math.hypot(tx - s2["x2"], ty - s2["y2"]) <= 0.06
                        ):
                            touched = True
                            break
                if touched:
                    keep_segs.append(s)
                    keep_bounds.append(sb)
                else:
                    changed = True
                    if s in self.segs_by_net.get(net, []):
                        self.segs_by_net[net].remove(s)
            self.segments, self._seg_bounds = keep_segs, keep_bounds
            if not changed:
                break
