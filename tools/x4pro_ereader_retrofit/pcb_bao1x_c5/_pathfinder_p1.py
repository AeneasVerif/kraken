from _pathfinder_defs import *

class _PathFinderP1Mixin:
    """True PathFinder negotiated-congestion 4-layer HDI A* router with exact shapely DRC convergence."""

    def __init__(self, comps, config: RouteConfig) -> None:
        super().__init__(comps, config)
        self._pad_buf_cache = {
            id(bp): (bp.poly.buffer(0.03), bp.poly.buffer(0.03).bounds)
            for bp in self.cu_pads
        }
        self.wlcsp_via_by_pad: Dict[int, dict] = {}
        self.isolated_in1_gnd_via_ids: Set[int] = set()

        # Hard pad occupancy (0.148mm fine-pitch halo keeps every 0.40mm WLCSP/QFN pad center open while >=0.10mm clear)
        self.hard_occ = np.zeros((4, self.ny, self.nx), dtype=np.int32)
        self.net_pad_stamps: Dict[int, List[Tuple[int, np.ndarray, np.ndarray]]] = defaultdict(list)
        for bp in self.cu_pads:
            is_fine = min(bp.w, bp.h) <= 0.25
            t_halo = 0.148 if is_fine else (self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0)
            ry, rx = self._rasterize_poly_cells(bp.poly.buffer(t_halo, quad_segs=6))
            if bp.kind == "thru_hole":
                for li in range(4):
                    self.hard_occ[li, ry, rx] += 1
                    self.net_pad_stamps[bp.net_id].append((li, ry, rx))
            else:
                li = 0 if bp.layer == "F.Cu" else 3
                self.hard_occ[li, ry, rx] += 1
                self.net_pad_stamps[bp.net_id].append((li, ry, rx))

        # Recompute hard_via_blk with exact std_via_pad/2 + 0.115 mm halo
        xs = np.arange(self.nx) * self.res
        ys = np.arange(self.ny) * self.res
        xx, yy = np.meshgrid(xs, ys)
        in_vs = contains_xy(BOARD_POLY.buffer(-(0.32 + self.cfg.std_via_pad / 2.0), join_style=2), xx, yy)
        in_ak = contains_xy(ANT_KEEPOUT_POLY.buffer(self.cfg.std_via_pad / 2.0 + 0.08), xx, yy)
        in_gt = contains_xy(GT911_COF_LANDING_POLY.buffer(self.cfg.std_via_pad / 2.0 + 0.08), xx, yy)
        in_mh = contains_xy(unary_union([Point(hx, hy).buffer(1.65) for _, hx, hy, _ in MOUNTING_HOLES]), xx, yy)
        self.hard_via_blk = (~in_vs) | in_ak | in_gt | in_mh
        via_halo = self.cfg.std_via_pad / 2.0 + 0.102
        for bp in self.cu_pads:
            comp = self.comp_by_ref.get(bp.ref)
            if comp and comp.category == "fiducial":
                fry, frx = self._rasterize_disk_cells(bp.bx, bp.by, 1.52 + self.cfg.std_via_pad / 2.0)
                self.hard_via_blk[fry, frx] = True
            else:
                vry, vrx = self._rasterize_poly_cells(bp.poly.buffer(via_halo, quad_segs=6))
                self.hard_via_blk[vry, vrx] = True

        # Restrict rf_channel_mask inside ANT_KEEPOUT_POLY to strictly the two perpendicular +45-deg final launch slots
        # into ANT1.1 (3.599, 5.801) & ANT1.2 (4.801, 4.599), forcing both CPWG feeds to route completely OUTSIDE
        # the >= 3.00 mm ANT_KEEPOUT_POLY over solid In1.Cu GND plane until the final launch!
        launch_slots = unary_union([
            LineString([(3.599, 5.801), (6.65, 8.85)]).buffer(0.32),
            LineString([(4.801, 4.599), (7.85, 7.65)]).buffer(0.32),
        ]).intersection(ANT_FEED_CHANNEL_POLY.buffer(0.25))
        in_launch = contains_xy(launch_slots, xx, yy)
        in_ant_strict = contains_xy(ANT_KEEPOUT_POLY, xx, yy)
        self.rf_channel_mask = (self.rf_channel_mask & (~in_ant_strict)) | in_launch

        self.static_blocked_u8 = np.ascontiguousarray(self.static_blocked, dtype=np.uint8)
        self.rf_channel_u8 = np.ascontiguousarray(self.rf_channel_mask, dtype=np.uint8)
        self.hard_via_u8 = np.ascontiguousarray(self.hard_via_blk, dtype=np.uint8)
        self.congestion = np.ascontiguousarray(self.congestion, dtype=np.float32)
        self._zero_hist_occ = np.zeros((4, self.ny, self.nx), dtype=np.float32)
        self._zero_hist_via = np.zeros((self.ny, self.nx), dtype=np.float32)
        self._out_buf = np.empty(3 * 16384, dtype=np.int32)

        # Precompute 16-landmark ALT exact 2D geodesic distances on BOARD_POLY
        self.n_lm = 16
        self.lm_dist = np.full((self.n_lm, self.ny, self.nx), 1e9, dtype=np.float32)
        blk1 = np.ascontiguousarray(self.static_blocked_u8[1], dtype=np.uint8)
        sx, sy = self._to_grid(31.4, 24.0)
        _PF_LIB.pf_compute_bfs2d(self.nx, self.ny, blk1.ctypes.data, sx, sy, self.lm_dist[0].ctypes.data)
        valid_mask = self.lm_dist[0] < 1e7
        min_d = np.where(valid_mask, self.lm_dist[0], -1.0)
        for k in range(self.n_lm):
            if k > 0:
                idx = int(np.argmax(min_d))
                ly, lx = divmod(idx, self.nx)
                _PF_LIB.pf_compute_bfs2d(self.nx, self.ny, blk1.ctypes.data, lx, ly, self.lm_dist[k].ctypes.data)
                min_d = np.where(valid_mask, np.minimum(min_d, self.lm_dist[k]), -1.0)
        idx0 = int(np.argmax(min_d))
        ly0, lx0 = divmod(idx0, self.nx)
        _PF_LIB.pf_compute_bfs2d(self.nx, self.ny, blk1.ctypes.data, lx0, ly0, self.lm_dist[0].ctypes.data)
        self.lm_dist = np.ascontiguousarray(self.lm_dist, dtype=np.float32)

        # Negotiable dynamic routing occupancy
        self.route_occ = np.zeros((4, self.ny, self.nx), dtype=np.int32)
        self.route_via_occ = np.zeros((self.ny, self.nx), dtype=np.int32)
        self.hist_occ = np.zeros((4, self.ny, self.nx), dtype=np.float32)
        self.hist_via = np.zeros((self.ny, self.nx), dtype=np.float32)

        self.pf_seg_flat: Dict[str, np.ndarray] = {}
        self.pf_via_flat: Dict[str, np.ndarray] = {}
        self.pf_seg_core: Dict[str, np.ndarray] = {}
        self.pf_via_core: Dict[str, np.ndarray] = {}
        self.locked_nets: Set[str] = set()
        self._stride_l = self.nx * self.ny

        # Mild soft congestion around fine-pitch IC perimeters on F.Cu/B.Cu
        for c in comps:
            if c.category in ("ic", "conn") and len(c.pins) >= 6:
                li = 0 if c.layer == "F.Cu" else 3
                x0 = max(0, int((c.x - c.body_w / 2.0 - 0.9) / self.res))
                x1 = min(self.nx, int((c.x + c.body_w / 2.0 + 0.9) / self.res))
                y0 = max(0, int((c.y - c.body_h / 2.0 - 0.9) / self.res))
                y1 = min(self.ny, int((c.y + c.body_h / 2.0 + 0.9) / self.res))
                self.congestion[li, y0:y1, x0:x1] = np.maximum(self.congestion[li, y0:y1, x0:x1], 2.5)

    # -------------------------------------------------------------------------
    # LAYER-SPAN-EXACT CONNECTED-COMPONENTS CHECK (MATCHES pcb_common 100%)
    # -------------------------------------------------------------------------
    def _fast_ccs_detailed(self, net: str) -> Tuple[List[List[int]], Dict[int, int], Dict[int, int], Dict[int, int]]:
        pads = self.pads_by_net.get(net, [])
        n = len(pads)
        if n == 0:
            return [], {}, {}, {}
        if n == 1:
            return [[0]], {0: 0}, {}, {}
        segs = self.segs_by_net.get(net, [])
        vias = self.vias_by_net.get(net, [])
        is_plane = (net == "GND") or (self.cfg.enable_in3_plane and net == self.cfg.in3_plane_net)
        m, v_cnt = len(segs), len(vias)
        total = n + m + v_cnt + (1 if is_plane else 0)
        parent = list(range(total))
        plane_idx = total - 1 if is_plane else -1

        def find(a: int) -> int:
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        via_cu_sets = [set(via_copper_layers(v)) for v in vias]

        # Stacked HDI Vias <-> Vias (same net, overlapping XY capture pads AND sharing >= 1 copper layer!)
        for vi in range(v_cnt):
            for vj in range(vi + 1, v_cnt):
                if not (via_cu_sets[vi] & via_cu_sets[vj]):
                    continue
                if math.hypot(vias[vi]["x"] - vias[vj]["x"], vias[vi]["y"] - vias[vj]["y"]) <= (vias[vi]["size"] + vias[vj]["size"]) / 2.0 + 0.03:
                    union(n + m + vi, n + m + vj)

        if is_plane:
            for vi, v in enumerate(vias):
                v_cu = via_cu_sets[vi]
                if net == "GND":
                    if ("In1.Cu" in v_cu or "In4.Cu" in v_cu) and id(v) not in self.isolated_in1_gnd_via_ids:
                        union(n + m + vi, plane_idx)
                else:
                    if "In3.Cu" in v_cu:
                        union(n + m + vi, plane_idx)
            for pi, bp in enumerate(pads):
                if bp.kind == "thru_hole":
                    union(pi, plane_idx)

        pinfo = [self._pad_buf_cache[id(bp)] for bp in pads]
        for pi, (pb, (x0, y0, x1, y1)) in enumerate(pinfo):
            bp = pads[pi]
            for vi, v in enumerate(vias):
                if bp.kind != "thru_hole" and bp.layer not in via_cu_sets[vi]:
                    continue
                if x0 <= v["x"] <= x1 and y0 <= v["y"] <= y1 and pb.contains(Point(v["x"], v["y"])):
                    union(pi, n + m + vi)

        for si, s in enumerate(segs):
            sx1, sy1, sx2, sy2, s_lay = s["x1"], s["y1"], s["x2"], s["y2"], s["layer"]
            p1, p2 = Point(sx1, sy1), Point(sx2, sy2)
            for pi, bp in enumerate(pads):
                if bp.kind != "thru_hole" and bp.layer != s_lay:
                    continue
                pb, (x0, y0, x1, y1) = pinfo[pi]
                if (x0 <= sx1 <= x1 and y0 <= sy1 <= y1 and pb.contains(p1)) or (
                    x0 <= sx2 <= x1 and y0 <= sy2 <= y1 and pb.contains(p2)
                ):
                    union(pi, n + si)
            for vi, v in enumerate(vias):
                if s_lay not in via_cu_sets[vi]:
                    continue
                vr = v["size"] / 2.0 + 0.03
                if (abs(v["x"] - sx1) <= vr and abs(v["y"] - sy1) <= vr and math.hypot(v["x"] - sx1, v["y"] - sy1) <= vr) or (
                    abs(v["x"] - sx2) <= vr and abs(v["y"] - sy2) <= vr and math.hypot(v["x"] - sx2, v["y"] - sy2) <= vr
                ):
                    union(n + si, n + m + vi)

        by_lay: Dict[str, List[Tuple[int, float, float, float, float]]] = defaultdict(list)
        for si, s in enumerate(segs):
            by_lay[s["layer"]].append((si, s["x1"], s["y1"], s["x2"], s["y2"]))
        for slist in by_lay.values():
            L = len(slist)
            for i in range(L):
                i1, ax1, ay1, ax2, ay2 = slist[i]
                for j in range(i + 1, L):
                    i2, bx1, by1, bx2, by2 = slist[j]
                    if (
                        (abs(ax1 - bx1) <= 0.05 and abs(ay1 - by1) <= 0.05)
                        or (abs(ax1 - bx2) <= 0.05 and abs(ay1 - by2) <= 0.05)
                        or (abs(ax2 - bx1) <= 0.05 and abs(ay2 - by1) <= 0.05)
                        or (abs(ax2 - bx2) <= 0.05 and abs(ay2 - by2) <= 0.05)
                    ):
                        union(n + i1, n + i2)

        comps_map: Dict[int, List[int]] = defaultdict(list)
        for pi in range(n):
            comps_map[find(pi)].append(pi)
        root_order = list(comps_map.keys())
        root_to_cc = {r: idx for idx, r in enumerate(root_order)}
        ccs = [comps_map[r] for r in root_order]
        pad_cc = {pi: root_to_cc[find(pi)] for pi in range(n)}
        seg_cc = {si: root_to_cc[find(n + si)] for si in range(m) if find(n + si) in root_to_cc}
        via_cc = {vi: root_to_cc[find(n + m + vi)] for vi in range(v_cnt) if find(n + m + vi) in root_to_cc}
        return ccs, pad_cc, seg_cc, via_cc

    def _fast_ccs(self, net: str) -> List[List[int]]:
        ccs, _, _, _ = self._fast_ccs_detailed(net)
        return ccs

    # -------------------------------------------------------------------------
    # DEDUPLICATED NEGOTIABLE GRID STAMPING / UNSTAMPING FOR A SINGLE NET
    # -------------------------------------------------------------------------
    def _fast_seg_flat_indices(self, li: int, x1: float, y1: float, x2: float, y2: float, half_r: float) -> Tuple[np.ndarray, np.ndarray]:
        res = self.res
        nx, ny = self.nx, self.ny
        ix0 = max(0, int(math.floor((min(x1, x2) - half_r) / res)))
        ix1 = min(nx - 1, int(math.ceil((max(x1, x2) + half_r) / res)))
        iy0 = max(0, int(math.floor((min(y1, y2) - half_r) / res)))
        iy1 = min(ny - 1, int(math.ceil((max(y1, y2) + half_r) / res)))
        if ix1 < ix0 or iy1 < iy0:
            empty = np.empty(0, dtype=np.int32)
            return empty, empty
        if abs(x1 - x2) < 1e-3 or abs(y1 - y2) < 1e-3:
            while ix0 <= ix1 and min(abs(ix0 * res - x1), abs(ix0 * res - x2)) > half_r + 1e-6 and ix0 * res < min(x1, x2):
                ix0 += 1
            while ix1 >= ix0 and min(abs(ix1 * res - x1), abs(ix1 * res - x2)) > half_r + 1e-6 and ix1 * res > max(x1, x2):
                ix1 -= 1
            while iy0 <= iy1 and min(abs(iy0 * res - y1), abs(iy0 * res - y2)) > half_r + 1e-6 and iy0 * res < min(y1, y2):
                iy0 += 1
            while iy1 >= iy0 and min(abs(iy1 * res - y1), abs(iy1 * res - y2)) > half_r + 1e-6 and iy1 * res > max(y1, y2):
                iy1 -= 1
            if ix1 < ix0 or iy1 < iy0:
                empty = np.empty(0, dtype=np.int32)
                return empty, empty
            ys = np.arange(iy0, iy1 + 1, dtype=np.int32)
            xs = np.arange(ix0, ix1 + 1, dtype=np.int32)
            dx_c = np.maximum(0.0, np.maximum(min(x1, x2) - xs * res, xs * res - max(x1, x2)))
            dy_c = np.maximum(0.0, np.maximum(min(y1, y2) - ys * res, ys * res - max(y1, y2)))
            mask = (dy_c[:, None] ** 2 + dx_c[None, :] ** 2) <= (half_r + 1e-6) ** 2
            my, mx = np.nonzero(mask)
            flat2d = (ys[my] * nx + xs[mx]).astype(np.int32)
            return li * self._stride_l + flat2d, flat2d
        ry, rx = self._rasterize_segment_cells(x1, y1, x2, y2, half_r)
        if not ry.size:
            empty = np.empty(0, dtype=np.int32)
            return empty, empty
        flat2d = ry * nx + rx
        return li * self._stride_l + flat2d, flat2d

    def _pf_sync_net_stamps(self, net: str) -> None:
        old_s = self.pf_seg_flat.pop(net, None)
        if old_s is not None and old_s.size > 0:
            self.route_occ.ravel()[old_s] -= 1
        old_v = self.pf_via_flat.pop(net, None)
        if old_v is not None and old_v.size > 0:
            self.route_via_occ.ravel()[old_v] -= 1
        self.pf_seg_core.pop(net, None)
        self.pf_via_core.pop(net, None)

        if net in self.locked_nets:
            return
        seg_parts = []
        via_parts = []
        core_seg_parts = []
        core_via_parts = []
        sl = self._stride_l
        nx = self.nx
        for s in self.segs_by_net.get(net, []):
            if s["group"] in _KEEP_GRP or s["layer"] not in ROUTING_LAYERS:
                continue
            li = ROUTING_LAYERS.index(s["layer"])
            half_r = s["width"] / 2.0 + self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0
            f3, _ = self._fast_seg_flat_indices(li, s["x1"], s["y1"], s["x2"], s["y2"], half_r)
            if f3.size:
                seg_parts.append(f3)
            c3, _ = self._fast_seg_flat_indices(li, s["x1"], s["y1"], s["x2"], s["y2"], 0.55 * self.res)
            if c3.size:
                core_seg_parts.append(c3)
            _, v2 = self._fast_seg_flat_indices(li, s["x1"], s["y1"], s["x2"], s["y2"], s["width"] / 2.0 + self.cfg.std_via_pad / 2.0 + self.cfg.min_clearance_mm)
            if v2.size:
                via_parts.append(v2)
        for v in self.vias_by_net.get(net, []):
            if v["kind"] in _KEEP_VK:
                continue
            p = v["size"]
            r_trace = p / 2.0 + self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0
            ry, rx = self._rasterize_disk_cells(v["x"], v["y"], r_trace)
            v_lis = via_routing_layer_indices(v)
            if ry.size:
                base = ry * nx + rx
                for li in v_lis:
                    seg_parts.append(li * sl + base)
            r_vv = max(p + self.cfg.min_clearance_mm, self.cfg.via_to_via_min_mm)
            vry, vrx = self._rasterize_disk_cells(v["x"], v["y"], r_vv)
            if vry.size:
                via_parts.append(vry * nx + vrx)
            vgx, vgy = self._to_grid(v["x"], v["y"])
            core_via_parts.append(np.array([vgy * nx + vgx], dtype=np.int32))
            for li in v_lis:
                core_seg_parts.append(np.array([li * sl + vgy * nx + vgx], dtype=np.int32))

        if seg_parts:
            u_s = np.unique(np.concatenate(seg_parts))
            self.route_occ.ravel()[u_s] += 1
            self.pf_seg_flat[net] = u_s
        if via_parts:
            u_v = np.unique(np.concatenate(via_parts))
            self.route_via_occ.ravel()[u_v] += 1
            self.pf_via_flat[net] = u_v
        if core_seg_parts:
            self.pf_seg_core[net] = np.unique(np.concatenate(core_seg_parts))
        if core_via_parts:
            self.pf_via_core[net] = np.unique(np.concatenate(core_via_parts))

    def _rebuild_flat_lists(self) -> None:
        self.segments = [s for sl in self.segs_by_net.values() for s in sl]
        self._seg_bounds = [
            (min(s["x1"], s["x2"]) - s["width"] / 2.0, min(s["y1"], s["y2"]) - s["width"] / 2.0,
             max(s["x1"], s["x2"]) + s["width"] / 2.0, max(s["y1"], s["y2"]) + s["width"] / 2.0)
            for s in self.segments
        ]
        self.vias = [v for vl in self.vias_by_net.values() for v in vl]

    def _pf_add_seg(self, net: str, x1: float, y1: float, x2: float, y2: float, w: float, layer: str, group: str, locked: bool = False) -> None:
        if math.hypot(x2 - x1, y2 - y1) < 1e-4:
            return
        nid = self.net_ids.get(net, 0)
        seg = {
            "net": net, "net_id": nid,
            "x1": round(x1, 4), "y1": round(y1, 4),
            "x2": round(x2, 4), "y2": round(y2, 4),
            "width": round(w, 4), "layer": layer, "group": group,
        }
        self.segs_by_net[net].append(seg)
        if locked:
            self.segments.append(seg)
            hw = w / 2.0
            self._seg_bounds.append((min(x1, x2) - hw, min(y1, y2) - hw, max(x1, x2) + hw, max(y1, y2) + hw))
            if layer in ROUTING_LAYERS:
                li = ROUTING_LAYERS.index(layer)
                other_w = self.cfg.rf_cpwg_w + 0.06 if group == "rf_cpwg_50r" else self.cfg.min_trace_w
                half_r = w / 2.0 + self.cfg.min_clearance_mm + other_w / 2.0
                ry, rx = self._rasterize_segment_cells(x1, y1, x2, y2, half_r)
                v_ry, v_rx = self._rasterize_segment_cells(x1, y1, x2, y2, w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.11)
                self.hard_occ[li, ry, rx] += 1
                self.net_pad_stamps[nid].append((li, ry, rx))
                self.hard_via_blk[v_ry, v_rx] = True
                self.hard_via_u8[v_ry, v_rx] = 1

    def _pf_add_via(
        self, net: str, x: float, y: float, kind: str = "signal_via",
        locked: bool = False, drill: Optional[float] = None,
        pad_dia: Optional[float] = None, layers: Optional[List[str]] = None,
    ) -> dict:
        nid = self.net_ids.get(net, 0)
        d = self.cfg.std_via_drill if drill is None else drill
        p = self.cfg.std_via_pad if pad_dia is None else pad_dia
        v_layers = list(layers) if layers is not None else ["F.Cu", "B.Cu"]
        via = {
            "net": net, "net_id": nid,
            "x": round(x, 4), "y": round(y, 4),
            "drill": round(d, 4), "size": round(p, 4),
            "layers": v_layers, "kind": kind,
        }
        self.vias_by_net[net].append(via)
        if locked:
            self.vias.append(via)
            is_wlcsp_uv = kind in ("vip_type7", "microvia_L1_L2", "microvia_L2_L3", "buried_L3_L4")
            if is_wlcsp_uv:
                # Exact clearance halo (< 0.40 mm ball pitch so adjacent balls stay 100% open on their escape layer!)
                r_trace = p / 2.0 + 0.100 + self.cfg.min_trace_w / 2.0
                r_vv = p / 2.0 + self.cfg.std_via_pad / 2.0 + 0.115
            else:
                r_trace = p / 2.0 + self.cfg.min_clearance_mm + max(self.cfg.min_trace_w, self.cfg.usb_diff_w) / 2.0
                r_vv = max(p + 0.11, self.cfg.via_to_via_min_mm) + 0.02
            ry, rx = self._rasterize_disk_cells(x, y, r_trace)
            vry, vrx = self._rasterize_disk_cells(x, y, r_vv)
            for li in via_routing_layer_indices(via):
                self.hard_occ[li, ry, rx] += 1
                self.net_pad_stamps[nid].append((li, ry, rx))
            self.hard_via_blk[vry, vrx] = True
            self.hard_via_u8[vry, vrx] = 1
        return via

    def _pf_rip_up(self, net: str) -> None:
        old_s = self.pf_seg_flat.pop(net, None)
        if old_s is not None and old_s.size > 0:
            self.route_occ.ravel()[old_s] -= 1
        old_v = self.pf_via_flat.pop(net, None)
        if old_v is not None and old_v.size > 0:
            self.route_via_occ.ravel()[old_v] -= 1
        self.pf_seg_core.pop(net, None)
        self.pf_via_core.pop(net, None)
        self.segs_by_net[net] = [s for s in self.segs_by_net[net] if s["group"] in _KEEP_GRP]
        self.vias_by_net[net] = [v for v in self.vias_by_net[net] if v["kind"] in _KEEP_VK]

    def _pf_unstamp_own_pads_and_routes(self, net: str) -> None:
        nid = self.net_ids[net]
        for li, ry, rx in self.net_pad_stamps.get(nid, []):
            self.hard_occ[li, ry, rx] -= 1
        old_s = self.pf_seg_flat.get(net)
        if old_s is not None and old_s.size > 0:
            self.route_occ.ravel()[old_s] -= 1
        old_v = self.pf_via_flat.get(net)
        if old_v is not None and old_v.size > 0:
            self.route_via_occ.ravel()[old_v] -= 1

    def _pf_restamp_own_pads_and_routes(self, net: str) -> None:
        nid = self.net_ids[net]
        for li, ry, rx in self.net_pad_stamps.get(nid, []):
            self.hard_occ[li, ry, rx] += 1
        old_s = self.pf_seg_flat.get(net)
        if old_s is not None and old_s.size > 0:
            self.route_occ.ravel()[old_s] += 1
        old_v = self.pf_via_flat.get(net)
        if old_v is not None and old_v.size > 0:
            self.route_via_occ.ravel()[old_v] += 1

    # -------------------------------------------------------------------------
    # NEGOTIATED-CONGESTION 4-LAYER HVH A* (WLCSP MICROVIA-AWARE!)
    # -------------------------------------------------------------------------
    def _pf_pad_escapes(self, pad, allow_rf_channel: bool = False) -> List[Tuple[int, int, int, Tuple[float, float]]]:
        gx0, gy0 = self._to_grid(pad.bx, pad.by)
        wv = self.wlcsp_via_by_pad.get(id(pad))
        if wv is not None:
            vk = wv["kind"]
            if vk == "microvia_L1_L2":
                layers = [0]
            elif vk == "microvia_L2_L3":
                layers = [1]
            elif vk == "buried_L3_L4":
                layers = [2]
            else:
                layers = [3]
        elif pad.kind == "thru_hole":
            layers = [1, 2, 0, 3]
        else:
            layers = [0 if pad.layer == "F.Cu" else 3]

        out = []
        for l_i in layers:
            if self.hard_occ[l_i, gy0, gx0] == 0 and (
                not self.static_blocked[l_i, gy0, gx0]
                or (allow_rf_channel and l_i == 0 and self.rf_channel_mask[gy0, gx0])
            ):
                out.append((l_i, gx0, gy0, (pad.bx, pad.by)))
                continue
            comp = self.comp_by_ref.get(pad.ref)
            odx, ody = (pad.bx - comp.x, pad.by - comp.y) if comp else (0.0, 1.0)
            olen = math.hypot(odx, ody)
            odx, ody = (odx / olen, ody / olen) if olen > 1e-3 else (0.0, 1.0)
            found = False
            for rad in range(1, max(12, int(round(1.0 / self.res)))):
                cands = []
                for dy in range(-rad, rad + 1):
                    for dx in range(-rad, rad + 1):
                        if max(abs(dx), abs(dy)) != rad:
                            continue
                        gx, gy = gx0 + dx, gy0 + dy
                        if not (0 <= gx < self.nx and 0 <= gy < self.ny):
                            continue
                        if self.hard_occ[l_i, gy, gx] > 0:
                            continue
                        if self.static_blocked[l_i, gy, gx] and not (allow_rf_channel and l_i == 0 and self.rf_channel_mask[gy, gx]):
                            continue
                        dist = math.hypot(dx, dy)
                        dot = (dx * odx + dy * ody) / max(1e-6, dist)
                        cands.append((dist - 0.35 * dot, gx, gy))
                if cands:
                    cands.sort()
                    _, gx, gy = cands[0]
                    out.append((l_i, gx, gy, (pad.bx, pad.by)))
                    found = True
                    break
            if not found:
                out.append((l_i, gx0, gy0, (pad.bx, pad.by)))
        return out

    def _pf_astar(
        self,
        starts: List[Tuple[int, int, int]],
        goals: Set[Tuple[int, int, int]],
        goal_center: Tuple[int, int],
        present_fac: float,
        strict: bool = False,
        fcu_only: bool = False,
        allow_rf_channel: bool = False,
        prefer_layers: Tuple[int, ...] = (1, 2, 0, 3),
        max_expansions: int = 350_000,
        ignore_hist: bool = False,
        avoid_in3: bool = False,
    ) -> Optional[List[Tuple[int, int, int]]]:
        if not starts or not goals:
            return None
        lb = np.array([1.0 if li in prefer_layers else 1.22 for li in range(4)], dtype=np.float32)
        if 2 in prefer_layers and len(prefer_layers) >= 3:
            lb[2] = 1.24
        if avoid_in3:
            lb[2] = 6.5
        s_arr = np.array([v for t in starts for v in t], dtype=np.int32)
        g_arr = np.array([v for t in goals for v in t], dtype=np.int32)
        ho_ptr = self._zero_hist_occ.ctypes.data if ignore_hist else self.hist_occ.ctypes.data
        hv_ptr = self._zero_hist_via.ctypes.data if ignore_hist else self.hist_via.ctypes.data
        via_base_mm = 6.2 if self.cfg.std_via_pad >= 0.38 else 3.8
        via_cost_cells = round(min(150.0, via_base_mm / self.res + (0.40 * present_fac if not strict else 0.0)), 1)
        plen = _PF_LIB.pf_astar_solve(
            self.nx, self.ny, float(self.res),
            self.hard_occ.ctypes.data,
            self.route_occ.ctypes.data,
            ho_ptr,
            self.static_blocked_u8.ctypes.data,
            self.hard_via_u8.ctypes.data,
            self.route_via_occ.ctypes.data,
            hv_ptr,
            self.congestion.ctypes.data,
            self.rf_channel_u8.ctypes.data,
            self.lm_dist.ctypes.data, int(self.n_lm),
            s_arr.ctypes.data, len(starts),
            g_arr.ctypes.data, len(goals),
            int(goal_center[0]), int(goal_center[1]),
            float(present_fac), int(strict), int(fcu_only), int(allow_rf_channel),
            lb.ctypes.data, via_cost_cells, int(max_expansions),
            self._out_buf.ctypes.data, 16384,
        )
        if plen <= 0:
            return None
        b = self._out_buf[: 3 * plen]
        return [(int(b[3 * i]), int(b[3 * i + 1]), int(b[3 * i + 2])) for i in range(plen)]

    def _pf_commit_path(
        self, net: str, path: List[Tuple[int, int, int]],
        start_pt: Tuple[float, float], end_pt: Tuple[float, float],
        width: float, group: str, strict: bool = False, allow_rf_channel: bool = False,
        locked: bool = False,
    ) -> bool:
        runs: List[Tuple[int, List[Tuple[float, float]]]] = []
        vias_to_add: List[Tuple[float, float]] = []
        cur_li = path[0][0]
        cur_pts = [self._to_mm(path[0][1], path[0][2])]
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
        runs[0] = (runs[0][0], [start_pt] + runs[0][1])
        runs[-1] = (runs[-1][0], runs[-1][1] + [end_pt])

        if strict:
            for vx, vy in vias_to_add:
                if any(math.hypot(v["x"] - vx, v["y"] - vy) < 0.08 and v.get("layers", ["F.Cu", "B.Cu"]) == ["F.Cu", "B.Cu"] for v in self.vias_by_net.get(net, [])):
                    continue
                if not self._pf_exact_via_legal(vx, vy, net):
                    return False

        prepared = []
        for li, pts in runs:
            lay = ROUTING_LAYERS[li]
            spts = self._simplify_grid_path(pts)
            for k in range(len(spts) - 1):
                x1, y1 = spts[k]
                x2, y2 = spts[k + 1]
                if math.hypot(x2 - x1, y2 - y1) < 1e-4:
                    continue
                w_use = width
                if strict:
                    chosen = None
                    w_cands = (width,) if group in ("rf_cpwg_50r", "usb_diff_90r") else (width, 0.14, self.cfg.min_trace_w)
                    for wc in w_cands:
                        if wc > width + 1e-4:
                            continue
                        if self._pf_exact_seg_legal(x1, y1, x2, y2, wc, lay, net, allow_rf_channel=allow_rf_channel):
                            chosen = wc
                            break
                    if chosen is None:
                        return False
                    w_use = chosen
                prepared.append((lay, x1, y1, x2, y2, w_use))

        for vx, vy in vias_to_add:
            if not any(math.hypot(v["x"] - vx, v["y"] - vy) < 0.08 and v.get("layers", ["F.Cu", "B.Cu"]) == ["F.Cu", "B.Cu"] for v in self.vias_by_net.get(net, [])):
                self._pf_add_via(net, vx, vy, kind="signal_via", locked=locked)
        for lay, x1, y1, x2, y2, sw in prepared:
            self._pf_add_seg(net, x1, y1, x2, y2, sw, lay, group=group, locked=locked)
        return True

    def _pf_exact_via_legal(self, x: float, y: float, net: str, allow_on_own_epad: bool = False) -> bool:
        p = self.cfg.std_via_pad
        r = p / 2.0
        if not point_in_board(x, y, inset_mm=0.32 + r):
            return False
        pt = Point(x, y)
        vpoly = pt.buffer(r, quad_segs=12)
        if ANT_KEEPOUT_POLY.buffer(0.06).intersects(vpoly) or GT911_COF_LANDING_POLY.buffer(0.06).intersects(vpoly):
            return False
        for _, hx, hy, dia in MOUNTING_HOLES:
            if math.hypot(x - hx, y - hy) < dia / 2.0 + r + 0.14:
                return False
        for v in self.vias:
            min_cc = (p + v["size"]) / 2.0 + 0.105
            if abs(p - v["size"]) < 0.02 and p >= 0.35:
                min_cc = max(min_cc, self.cfg.via_to_via_min_mm)
            if math.hypot(x - v["x"], y - v["y"]) < min_cc:
                return False
        enforce_zero_vip = bool(getattr(self.cfg, "enforce_zero_signal_vip", False))
        same_net_smd_clr = 0.08 if enforce_zero_vip else 0.04
        m_pad = r + 0.14
        for idx, bp in enumerate(self.cu_pads):
            is_large_gnd_epad = (
                bp.is_epad
                and not bp.is_isolated_epad
                and bp.net == "GND"
                and min(bp.w, bp.h) >= 0.80 - 1e-6
                and max(bp.w, bp.h) >= 1.20 - 1e-6
            )
            if bp.net == net and allow_on_own_epad and is_large_gnd_epad:
                continue
            comp = self.comp_by_ref.get(bp.ref)
            if comp and comp.category == "fiducial":
                if math.hypot(x - bp.bx, y - bp.by) < 1.50 + r:
                    return False
                continue
            bx0, by0, bx1, by1 = self._pad_bounds[idx]
            if x + m_pad < bx0 or bx1 + m_pad < x or y + m_pad < by0 or by1 + m_pad < y:
                continue
            if bp.net != net:
                if float(vpoly.distance(bp.poly)) < 0.095:
                    return False
            elif bp.kind == "smd" and vpoly.intersects(bp.poly.buffer(same_net_smd_clr)):
                return False
        for idx, s in enumerate(self.segments):
            if s["net"] == net:
                continue
            sx0, sy0, sx1, sy1 = self._seg_bounds[idx]
            if x + m_pad < sx0 or sx1 + m_pad < x or y + m_pad < sy0 or sy1 + m_pad < y:
                continue
            if float(LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]).distance(pt)) < r + s["width"] / 2.0 + 0.095:
                return False
        return True

    def _pf_exact_seg_legal(self, x1: float, y1: float, x2: float, y2: float, w: float, layer: str, net: str, allow_rf_channel: bool = False) -> bool:
        if math.hypot(x2 - x1, y2 - y1) < 1e-4:
            return True
        if not segment_inside_board(x1, y1, x2, y2, inset_mm=0.26 + w / 2.0):
            return False
        ls = LineString([(x1, y1), (x2, y2)])
        seg_poly = ls.buffer(w / 2.0, cap_style=1, quad_segs=6)
        if ANT_KEEPOUT_POLY.intersects(seg_poly):
            if not (allow_rf_channel and layer == "F.Cu" and ANT_FEED_CHANNEL_POLY.buffer(0.40).covers(seg_poly.intersection(ANT_KEEPOUT_POLY))):
                return False
        if layer == "F.Cu" and GT911_COF_LANDING_POLY.intersects(seg_poly):
            return False
        sbx0, sby0, sbx1, sby1 = seg_poly.bounds
        m = 0.11
        for idx, bp in enumerate(self.cu_pads):
            if bp.net == net or (bp.kind != "thru_hole" and bp.layer != layer):
                continue
            pbx0, pby0, pbx1, pby1 = self._pad_bounds[idx]
            if sbx1 + m < pbx0 or pbx1 + m < sbx0 or sby1 + m < pby0 or pby1 + m < sby0:
                continue
            if float(seg_poly.distance(bp.poly)) < 0.095:
                return False
        for v in self.vias:
            if v["net"] == net or layer not in via_copper_layers(v):
                continue
            vr = v["size"] / 2.0
            if sbx1 + vr + m < v["x"] or v["x"] + vr + m < sbx0 or sby1 + vr + m < v["y"] or v["y"] + vr + m < sby0:
                continue
            if float(ls.distance(Point(v["x"], v["y"]))) < w / 2.0 + vr + 0.095:
                return False
        for idx, s in enumerate(self.segments):
            if s["layer"] != layer or s["net"] == net:
                continue
            ox0, oy0, ox1, oy1 = self._seg_bounds[idx]
            is_cross_rf_band = (
                ("WIFI_RF_2G" in net and "WIFI_RF_5G" in s["net"])
                or ("WIFI_RF_5G" in net and "WIFI_RF_2G" in s["net"])
            )
            req_clr = 0.64 if is_cross_rf_band else 0.095
            m_seg = req_clr + 0.03
            if sbx1 + m_seg < ox0 or ox1 + m_seg < sbx0 or sby1 + m_seg < oy0 or oy1 + m_seg < sby0:
                continue
            if float(ls.distance(LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]))) < (w + s["width"]) / 2.0 + req_clr:
                return False
        return True

    def _pf_route_net(
        self, net: str, width: float, group: str, present_fac: float,
        strict: bool = False, fcu_only: bool = False, allow_rf_channel: bool = False,
        prefer_layers: Tuple[int, ...] = (1, 2, 0, 3), max_expansions: int = 30_000,
        locked: bool = False, ignore_hist: bool = False, avoid_in3: bool = False,
    ) -> bool:
        pads = self.pads_by_net.get(net, [])
        if len(pads) < 2:
            return True
        is_plane = (net == "GND") or (self.cfg.enable_in3_plane and net == self.cfg.in3_plane_net)

        for _ in range(len(pads) + 2):
            ccs, _pad_cc, seg_cc, via_cc = self._fast_ccs_detailed(net)
            if len(ccs) <= 1:
                break
            best_pair = None
            for i in range(len(ccs)):
                for j in range(i + 1, len(ccs)):
                    d = min(math.hypot(pads[a].bx - pads[b].bx, pads[a].by - pads[b].by) for a in ccs[i] for b in ccs[j])
                    if best_pair is None or d < best_pair[0]:
                        best_pair = (d, i, j)
            if best_pair is None:
                break
            _, ci, cj = best_pair
            if len(ccs[ci]) > len(ccs[cj]):
                ci, cj = cj, ci
            pa_list = [pads[k] for k in ccs[ci]]
            pb_list = [pads[k] for k in ccs[cj]]

            self._pf_unstamp_own_pads_and_routes(net)
            path = None
            start_map: Dict[Tuple[int, int, int], Tuple[float, float]] = {}
            goal_map: Dict[Tuple[int, int, int], Tuple[float, float]] = {}
            try:
                for pa in pa_list:
                    for li, gx, gy, pt in self._pf_pad_escapes(pa, allow_rf_channel):
                        start_map.setdefault((li, gx, gy), pt)
                for pb in pb_list:
                    for li, gx, gy, pt in self._pf_pad_escapes(pb, allow_rf_channel):
                        goal_map.setdefault((li, gx, gy), pt)
                for vi, v in enumerate(self.vias_by_net.get(net, [])):
                    vcc = via_cc.get(vi)
                    v_lis = via_routing_layer_indices(v)
                    if is_plane:
                        v_cu = set(via_copper_layers(v))
                        touches_main = (("In1.Cu" in v_cu or "In4.Cu" in v_cu) and id(v) not in self.isolated_in1_gnd_via_ids) if net == "GND" else ("In3.Cu" in v_cu)
                        if not touches_main:
                            continue
                        vgx, vgy = self._to_grid(v["x"], v["y"])
                        for li in v_lis:
                            if self.hard_occ[li, vgy, vgx] == 0 and not self.static_blocked[li, vgy, vgx]:
                                if (li, vgx, vgy) not in start_map:
                                    goal_map.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                    elif vcc == ci or vcc == cj:
                        tgt = start_map if vcc == ci else goal_map
                        other = goal_map if vcc == ci else start_map
                        vgx, vgy = self._to_grid(v["x"], v["y"])
                        for li in v_lis:
                            if self.hard_occ[li, vgy, vgx] == 0 and not self.static_blocked[li, vgy, vgx] and (li, vgx, vgy) not in other:
                                tgt.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                if not is_plane:
                    for si, s in enumerate(self.segs_by_net.get(net, [])):
                        scc = seg_cc.get(si)
                        if (scc != ci and scc != cj) or s["layer"] not in ROUTING_LAYERS:
                            continue
                        tgt = start_map if scc == ci else goal_map
                        other = goal_map if scc == ci else start_map
                        li_s = ROUTING_LAYERS.index(s["layer"])
                        for px, py in ((s["x1"], s["y1"]), (s["x2"], s["y2"])):
                            gx_s, gy_s = self._to_grid(px, py)
                            if self.hard_occ[li_s, gy_s, gx_s] == 0 and not self.static_blocked[li_s, gy_s, gx_s] and (li_s, gx_s, gy_s) not in other:
                                tgt.setdefault((li_s, gx_s, gy_s), (px, py))

                best_b = min(pb_list, key=lambda pb: min(math.hypot(pa.bx - pb.bx, pa.by - pb.by) for pa in pa_list))
                path = self._pf_astar(
                    list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                    present_fac=present_fac, strict=strict, fcu_only=fcu_only,
                    allow_rf_channel=allow_rf_channel, prefer_layers=prefer_layers,
                    max_expansions=max_expansions, ignore_hist=ignore_hist, avoid_in3=avoid_in3,
                )
                if path is None and not strict:
                    path = self._pf_astar(
                        list(start_map.keys()), set(goal_map.keys()), self._to_grid(best_b.bx, best_b.by),
                        present_fac=0.1, strict=False, fcu_only=fcu_only,
                        allow_rf_channel=allow_rf_channel, prefer_layers=prefer_layers,
                        max_expansions=max_expansions, ignore_hist=True,
                    )
            finally:
                self._pf_restamp_own_pads_and_routes(net)

            if path is None:
                break
            sp = start_map.get(path[0], (pa_list[0].bx, pa_list[0].by))
            ep = goal_map.get(path[-1], (pb_list[0].bx, pb_list[0].by))
            if not self._pf_commit_path(net, path, sp, ep, width, group, strict=strict, allow_rf_channel=allow_rf_channel, locked=locked):
                if not locked:
                    self._pf_sync_net_stamps(net)
                return False
        if not locked:
            self._pf_sync_net_stamps(net)
        return len(self._fast_ccs(net)) <= 1

    # -------------------------------------------------------------------------
    # LAYER-SPAN-EXACT SHAPELY CONFLICT DETECTOR
    # -------------------------------------------------------------------------
    def _find_exact_conflicts(self, target_nets: Optional[Set[str]] = None) -> Tuple[Set[str], List[Tuple[int, float, float]], List[Tuple[float, float]]]:
        bad_nets: Set[str] = set()
        bad_seg_pts: List[Tuple[int, float, float]] = []
        bad_via_pts: List[Tuple[float, float]] = []

        via_cu_sets = [set(via_copper_layers(v)) for v in self.vias]

        by_lay: Dict[str, List[Tuple[dict, LineString, Tuple[float, float, float, float]]]] = defaultdict(list)
        for s, sb in zip(self.segments, self._seg_bounds):
            by_lay[s["layer"]].append((s, LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])]), sb))
        for lay, slist in by_lay.items():
            li = ROUTING_LAYERS.index(lay) if lay in ROUTING_LAYERS else 0
            L = len(slist)
            for i in range(L):
                s1, ls1, b1 = slist[i]
                in1 = (target_nets is None) or (s1["net"] in target_nets)
                for j in range(i + 1, L):
                    s2, ls2, b2 = slist[j]
                    if s1["net"] == s2["net"]:
                        continue
                    if not in1 and s2["net"] not in target_nets:
                        continue
                    if b1[2] + 0.11 < b2[0] or b2[2] + 0.11 < b1[0] or b1[3] + 0.11 < b2[1] or b2[3] + 0.11 < b1[1]:
                        continue
                    gap = float(ls1.distance(ls2)) - (s1["width"] + s2["width"]) / 2.0
                    if gap < 0.095:
                        bad_nets.add(s1["net"])
                        bad_nets.add(s2["net"])
                        p1, p2 = nearest_points(ls1, ls2)
                        bad_seg_pts.append((li, (p1.x + p2.x) / 2.0, (p1.y + p2.y) / 2.0))

        for lay, slist in by_lay.items():
            li = ROUTING_LAYERS.index(lay) if lay in ROUTING_LAYERS else 0
            for s, ls, sb in slist:
                in_s = (target_nets is None) or (s["net"] in target_nets)
                hw = s["width"] / 2.0
                if in_s:
                    for idx, bp in enumerate(self.cu_pads):
                        if bp.net == s["net"] or (bp.kind != "thru_hole" and bp.layer != lay):
                            continue
                        pb = self._pad_bounds[idx]
                        if sb[2] + 0.11 < pb[0] or pb[2] + 0.11 < sb[0] or sb[3] + 0.11 < pb[1] or pb[3] + 0.11 < sb[1]:
                            continue
                        if float(ls.distance(bp.poly)) - hw < 0.095:
                            bad_nets.add(s["net"])
                            p1, _ = nearest_points(ls, bp.poly)
                            bad_seg_pts.append((li, p1.x, p1.y))
                for vi, v in enumerate(self.vias):
                    if v["net"] == s["net"] or lay not in via_cu_sets[vi]:
                        continue
                    if not in_s and v["net"] not in target_nets:
                        continue
                    vr = v["size"] / 2.0
                    if sb[2] + vr + 0.11 < v["x"] or v["x"] + vr + 0.11 < sb[0] or sb[3] + vr + 0.11 < v["y"] or v["y"] + vr + 0.11 < sb[1]:
                        continue
                    if float(ls.distance(Point(v["x"], v["y"]))) - hw - vr < 0.095:
                        bad_nets.add(s["net"])
                        bad_nets.add(v["net"])
                        bad_seg_pts.append((li, v["x"], v["y"]))
                        bad_via_pts.append((v["x"], v["y"]))

        for i, v1 in enumerate(self.vias):
            in1 = (target_nets is None) or (v1["net"] in target_nets)
            r1 = v1["size"] / 2.0
            vp1 = Point(v1["x"], v1["y"])
            v1_cu = via_cu_sets[i]
            for j in range(i + 1, len(self.vias)):
                v2 = self.vias[j]
                if v1["net"] == v2["net"] or not (v1_cu & via_cu_sets[j]):
                    continue
                if not in1 and v2["net"] not in target_nets:
                    continue
                cc = math.hypot(v1["x"] - v2["x"], v1["y"] - v2["y"])
                if cc - (r1 + v2["size"] / 2.0) < 0.095:
                    bad_nets.add(v1["net"])
                    bad_nets.add(v2["net"])
                    bad_via_pts.append(((v1["x"] + v2["x"]) / 2.0, (v1["y"] + v2["y"]) / 2.0))
            if in1:
                enforce_zero_vip = bool(getattr(self.cfg, "enforce_zero_signal_vip", False))
                wlcsp_set = set(self.cfg.wlcsp_refs)
                v1_poly = vp1.buffer(r1, quad_segs=12) if enforce_zero_vip else None
                for idx, bp in enumerate(self.cu_pads):
                    if bp.kind != "thru_hole" and bp.layer not in v1_cu:
                        continue
                    pb = self._pad_bounds[idx]
                    if v1["x"] + r1 + 0.11 < pb[0] or pb[2] + 0.11 < v1["x"] - r1 or v1["y"] + r1 + 0.11 < pb[1] or pb[3] + 0.11 < v1["y"] - r1:
                        continue
                    if bp.net != v1["net"]:
                        if float(vp1.distance(bp.poly)) - r1 < 0.095:
                            bad_nets.add(v1["net"])
                            bad_via_pts.append((v1["x"], v1["y"]))
                    elif enforce_zero_vip and bp.kind == "smd" and bp.ref not in wlcsp_set:
                        is_large_gnd_epad = (
                            bp.is_epad
                            and not bp.is_isolated_epad
                            and bp.net == "GND"
                            and min(bp.w, bp.h) >= 0.80 - 1e-6
                            and max(bp.w, bp.h) >= 1.20 - 1e-6
                        )
                        if not is_large_gnd_epad and v1_poly.intersects(bp.poly):
                            bad_nets.add(v1["net"])
                            bad_via_pts.append((v1["x"], v1["y"]))

        bad_nets -= self.locked_nets
        return bad_nets, bad_seg_pts, bad_via_pts

    # -------------------------------------------------------------------------
    # MAIN ENTRYPOINT: WLCSP-71 2-STEP HDI + LOCKED RF/BRIDGES + PATHFINDER
    # -------------------------------------------------------------------------
