from pcb_common._router_cam_defs import *

class _MultiLayerRouterCoreMixin:
    """
    Grid-accelerated multi-layer A* PCB router with exact ref-counted occupancy,
    exact shapely verification on pad escapes/vias, WLCSP-71 VIP fanout,
    coupled 90 Ohm USB differential pairs, 50 Ohm RF CPWG + GND fence vias,
    and automatic rip-up/reroute escalation.
    """

    def __init__(self, comps: List[CompDef], config: RouteConfig) -> None:
        self.comps = comps
        self.cfg = config
        self.res = config.grid_res_mm
        self.nx = int(round(BOARD_W / self.res)) + 1
        self.ny = int(round(BOARD_H / self.res)) + 1
        self.net_ids, self.net_conns = build_net_map(comps)
        self.comp_by_ref = {c.ref: c for c in comps}

        # Build ALL board pads via single canonical footprint oracle
        self.pads: List[BoardPad] = []
        self.pads_by_ref: Dict[str, List[BoardPad]] = defaultdict(list)
        self.pads_by_net: Dict[str, List[BoardPad]] = defaultdict(list)
        for c in comps:
            cpads = get_component_board_pads(c, self.net_ids)
            self.pads.extend(cpads)
            for bp in cpads:
                if not bp.is_paste_window:
                    self.pads_by_ref[c.ref].append(bp)
                    if bp.net:
                        self.pads_by_net[bp.net].append(bp)

        self.cu_pads: List[BoardPad] = [bp for bp in self.pads if not bp.is_paste_window]
        # Precompute fast AABB tuples (minx, miny, maxx, maxy) for 30x faster exact shapely queries
        self._pad_bounds: List[Tuple[float, float, float, float]] = [bp.poly.bounds for bp in self.cu_pads]
        self._seg_bounds: List[Tuple[float, float, float, float]] = []

        # Routing outputs
        self.segments: List[dict] = []
        self.vias: List[dict] = []
        self.segs_by_net: Dict[str, List[dict]] = defaultdict(list)
        self.vias_by_net: Dict[str, List[dict]] = defaultdict(list)

        # Static obstacle grids: 4 routing layers (0=F.Cu, 1=In2.Cu, 2=In3.Cu, 3=B.Cu)
        self.static_blocked = np.ones((4, self.ny, self.nx), dtype=bool)
        self.rf_channel_mask = np.zeros((self.ny, self.nx), dtype=bool)
        self.via_static_blocked = np.ones((self.ny, self.nx), dtype=bool)

        # Dynamic ref-counted obstacle grids:
        #   - occ_cnt     : copper trace/pad/via clearance per routing layer
        #   - drill_cnt   : drill-to-drill spacing (>=0.50mm); NEVER unstamped (cannot drill 2 holes <0.50mm even same-net!)
        #   - seg_via_cnt : trace-to-via clearance; ALWAYS unstamped for own net so a net CAN drop a via on its own escape tip!
        self.occ_cnt = np.zeros((4, self.ny, self.nx), dtype=np.int32)
        self.drill_cnt = np.zeros((self.ny, self.nx), dtype=np.int32)
        self.seg_via_cnt = np.zeros((self.ny, self.nx), dtype=np.int32)
        self.congestion = np.zeros((4, self.ny, self.nx), dtype=np.float32)

        # Per-net stamped coordinate index sets (for exact unstamp/restamp during A*)
        self.net_pad_stamps: Dict[int, List[Tuple[int, np.ndarray, np.ndarray]]] = defaultdict(list)
        self.net_seg_stamps: Dict[int, List[Tuple[int, np.ndarray, np.ndarray]]] = defaultdict(list)
        self.net_seg_via_stamps: Dict[int, List[Tuple[np.ndarray, np.ndarray]]] = defaultdict(list)
        self.net_drill_stamps: Dict[int, List[Tuple[np.ndarray, np.ndarray]]] = defaultdict(list)

        # Track connected grid anchor points per net: net -> list of (layer_idx, gx, gy, bx, by)
        self.net_anchors: Dict[str, List[Tuple[int, int, int, float, float]]] = defaultdict(list)

        self._init_static_grids()
        self._stamp_all_pads()

    def _to_grid(self, x: float, y: float) -> Tuple[int, int]:
        gx = max(0, min(self.nx - 1, int(round(x / self.res))))
        gy = max(0, min(self.ny - 1, int(round(y / self.res))))
        return gx, gy

    def _to_mm(self, gx: int, gy: int) -> Tuple[float, float]:
        return round(gx * self.res, 4), round(gy * self.res, 4)

    def _init_static_grids(self) -> None:
        """Rasterize exact shapely board keep-in & keepout regions onto the 0.10 mm grid."""
        xs = np.arange(self.nx) * self.res
        ys = np.arange(self.ny) * self.res

        # Vectorized containment via shapely.contains_xy (fast in Shapely 2.x!)
        from shapely import contains_xy

        xx, yy = np.meshgrid(xs, ys)
        in_trace_safe = contains_xy(BOARD_POLY.buffer(-0.38, join_style=2), xx, yy)
        in_via_safe = contains_xy(BOARD_POLY.buffer(-0.55, join_style=2), xx, yy)
        in_ant_ko = contains_xy(ANT_KEEPOUT_POLY.buffer(0.15), xx, yy)
        in_ant_ch = contains_xy(ANT_FEED_CHANNEL_POLY, xx, yy)
        in_gt911 = contains_xy(GT911_COF_LANDING_POLY.buffer(0.18), xx, yy)

        # Mounting hole drill/pad + screw-head keepouts
        mh_drill_ko = unary_union([Point(hx, hy).buffer(1.35) for _, hx, hy, _ in MOUNTING_HOLES])
        mh_screw_ko = unary_union([Point(hx, hy).buffer(1.65) for _, hx, hy, _ in MOUNTING_HOLES])
        in_mh_drill = contains_xy(mh_drill_ko, xx, yy)
        in_mh_screw = contains_xy(mh_screw_ko, xx, yy)

        for li in range(4):
            blocked = (~in_trace_safe) | in_ant_ko | in_mh_drill
            if li == 0:  # F.Cu: keep GT911 COF landing & screw heads clear
                blocked |= in_gt911 | in_mh_screw
            self.static_blocked[li] = blocked

        self.rf_channel_mask = in_trace_safe & in_ant_ch & (~in_mh_drill)
        self.via_static_blocked = (~in_via_safe) | in_ant_ko | in_gt911 | in_mh_drill | in_mh_screw

    def _rasterize_poly_cells(self, poly: Polygon) -> Tuple[np.ndarray, np.ndarray]:
        minx, miny, maxx, maxy = poly.bounds
        ix0 = max(0, int(math.floor(minx / self.res)))
        ix1 = min(self.nx - 1, int(math.ceil(maxx / self.res)))
        iy0 = max(0, int(math.floor(miny / self.res)))
        iy1 = min(self.ny - 1, int(math.ceil(maxy / self.res)))
        if ix1 < ix0 or iy1 < iy0:
            return np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32)
        from shapely import contains_xy

        xs = np.arange(ix0, ix1 + 1) * self.res
        ys = np.arange(iy0, iy1 + 1) * self.res
        xx, yy = np.meshgrid(xs, ys)
        mask = contains_xy(poly, xx, yy)
        ry, rx = np.nonzero(mask)
        return (ry + iy0).astype(np.int32), (rx + ix0).astype(np.int32)

    def _rasterize_disk_cells(self, cx: float, cy: float, radius: float) -> Tuple[np.ndarray, np.ndarray]:
        ix0 = max(0, int(math.floor((cx - radius) / self.res)))
        ix1 = min(self.nx - 1, int(math.ceil((cx + radius) / self.res)))
        iy0 = max(0, int(math.floor((cy - radius) / self.res)))
        iy1 = min(self.ny - 1, int(math.ceil((cy + radius) / self.res)))
        if ix1 < ix0 or iy1 < iy0:
            return np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32)
        xs = np.arange(ix0, ix1 + 1) * self.res - cx
        ys = np.arange(iy0, iy1 + 1) * self.res - cy
        d2 = ys[:, None] ** 2 + xs[None, :] ** 2
        ry, rx = np.nonzero(d2 <= radius * radius + 1e-9)
        return (ry + iy0).astype(np.int32), (rx + ix0).astype(np.int32)

    def _rasterize_segment_cells(
        self, x1: float, y1: float, x2: float, y2: float, half_r: float
    ) -> Tuple[np.ndarray, np.ndarray]:
        minx = min(x1, x2) - half_r
        maxx = max(x1, x2) + half_r
        miny = min(y1, y2) - half_r
        maxy = max(y1, y2) + half_r
        ix0 = max(0, int(math.floor(minx / self.res)))
        ix1 = min(self.nx - 1, int(math.ceil(maxx / self.res)))
        iy0 = max(0, int(math.floor(miny / self.res)))
        iy1 = min(self.ny - 1, int(math.ceil(maxy / self.res)))
        if ix1 < ix0 or iy1 < iy0:
            return np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32)
        xs = np.arange(ix0, ix1 + 1) * self.res
        ys = np.arange(iy0, iy1 + 1) * self.res
        xx, yy = np.meshgrid(xs, ys)
        dx, dy = x2 - x1, y2 - y1
        l2 = dx * dx + dy * dy
        if l2 < 1e-12:
            d2 = (xx - x1) ** 2 + (yy - y1) ** 2
        else:
            t = np.clip(((xx - x1) * dx + (yy - y1) * dy) / l2, 0.0, 1.0)
            px = x1 + t * dx
            py = y1 + t * dy
            d2 = (xx - px) ** 2 + (yy - py) ** 2
        ry, rx = np.nonzero(d2 <= half_r * half_r + 1e-9)
        return (ry + iy0).astype(np.int32), (rx + ix0).astype(np.int32)

    def _stamp_all_pads(self) -> None:
        """Stamp every copper pad's clearance halo onto its routing layer(s) and via exclusion grid."""
        # Trace clearance halo = min_clearance + half of standard signal trace
        pad_trace_halo = 0.11 + self.cfg.default_trace_w / 2.0  # 0.18 mm (fits cleanly inside 0.40 mm pitch!)
        eff_via_pad = max(self.cfg.std_via_pad, self.cfg.min_pth_pad_mm)
        pad_via_halo = eff_via_pad / 2.0 + 0.13                 # 0.33 mm from pad edge to via center

        for bp in self.cu_pads:
            # Fine-pitch 0.40 mm pads use 0.165 mm halo (> 0.098 + 0.055 = 0.153 mm -> guarantees
            # occ_cnt==0 mathematically satisfies _exact_seg_is_legal >= 0.11 mm, while 0.10+0.165=0.265 < 0.30
            # still keeps adjacent 0.40 mm pitch pad centers completely clear!)
            is_fine = min(bp.w, bp.h) <= 0.24
            t_halo = 0.165 if is_fine else pad_trace_halo
            poly_t = bp.poly.buffer(t_halo, quad_segs=6)
            ry, rx = self._rasterize_poly_cells(poly_t)

            if bp.kind == "thru_hole":
                for li in range(4):
                    self.occ_cnt[li, ry, rx] += 1
                    self.net_pad_stamps[bp.net_id].append((li, ry, rx))
            else:
                li = 0 if bp.layer == "F.Cu" else 3
                self.occ_cnt[li, ry, rx] += 1
                self.net_pad_stamps[bp.net_id].append((li, ry, rx))
                # Soft bounded congestion halo (0.50 mm) around SMT pads so earlier traces swing
                # cleanly around unrouted neighbor pins without blowing up A* cost!
                c_ry, c_rx = self._rasterize_disk_cells(bp.bx, bp.by, max(bp.w, bp.h) / 2.0 + 0.45)
                self.congestion[li, c_ry, c_rx] = np.minimum(4.0, self.congestion[li, c_ry, c_rx] + 1.5)

            # Stamp pad exclusion into via_static_blocked (no std via punches any component pad/EPAD!)
            # Note: fiducials get extra 1.50 mm radial keepout!
            comp = self.comp_by_ref.get(bp.ref)
            if comp and comp.category == "fiducial":
                f_ry, f_rx = self._rasterize_disk_cells(bp.bx, bp.by, 1.55)
                self.via_static_blocked[f_ry, f_rx] = True
                li_f = 0 if bp.layer == "F.Cu" else 3
                self.static_blocked[li_f, f_ry, f_rx] = True
            else:
                poly_v = bp.poly.buffer(pad_via_halo, quad_segs=6)
                vry, vrx = self._rasterize_poly_cells(poly_v)
                self.via_static_blocked[vry, vrx] = True

    def _add_segment(
        self,
        net: str,
        x1: float,
        y1: float,
        x2: float,
        y2: float,
        w: float,
        layer: str,
        group: str = "signal",
        clearance_override: Optional[float] = None,
    ) -> None:
        if math.hypot(x2 - x1, y2 - y1) < 1e-4:
            return
        nid = self.net_ids.get(net, 0)
        seg = {
            "net": net,
            "net_id": nid,
            "x1": round(x1, 4),
            "y1": round(y1, 4),
            "x2": round(x2, 4),
            "y2": round(y2, 4),
            "width": round(w, 4),
            "layer": layer,
            "group": group,
        }
        self.segments.append(seg)
        self.segs_by_net[net].append(seg)
        hw = w / 2.0
        self._seg_bounds.append((min(x1, x2) - hw, min(y1, y2) - hw, max(x1, x2) + hw, max(y1, y2) + hw))

        if layer in ROUTING_LAYERS:
            li = ROUTING_LAYERS.index(layer)
            clr = clearance_override if clearance_override is not None else self.cfg.min_clearance_mm
            # Fine-pitch escape traces & narrow stubs use tight exact halo (0.207 mm for 0.105 mm
            # trace) so 0.40 mm pitch lanes (including half-grid .x5 offsets!) NEVER falsely quantize
            # and block adjacent neighbor pins; exact shapely DRC still enforces >= 0.098 mm!
            if group in ("pad_escape", "wlcsp_escape", "adj_pin_bridge", "epad_gnd_tie"):
                half_r = w / 2.0 + 0.100 + self.cfg.min_trace_w / 2.0
            else:
                half_r = w / 2.0 + 0.104 + self.cfg.min_trace_w / 2.0
            ry, rx = self._rasterize_segment_cells(x1, y1, x2, y2, half_r)
            self.occ_cnt[li, ry, rx] += 1
            self.net_seg_stamps[nid].append((li, ry, rx))
            # Bounded soft congestion nudge (never exceeds 4.0 so A* stays laser-focused!)
            c_ry, c_rx = self._rasterize_segment_cells(x1, y1, x2, y2, half_r + 0.20)
            self.congestion[li, c_ry, c_rx] = np.minimum(4.0, self.congestion[li, c_ry, c_rx] + 1.0)
            # Prevent OTHER nets' through-vias from landing on this trace (unstamped for own net!)
            v_ry, v_rx = self._rasterize_segment_cells(x1, y1, x2, y2, w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.115)
            self.seg_via_cnt[v_ry, v_rx] += 1
            self.net_seg_via_stamps[nid].append((v_ry, v_rx))

    def _add_via(
        self,
        net: str,
        x: float,
        y: float,
        drill: Optional[float] = None,
        pad_dia: Optional[float] = None,
        kind: str = "through",
        layers: Optional[List[str]] = None,
    ) -> dict:
        nid = self.net_ids.get(net, 0)
        d = drill if drill is not None else self.cfg.std_via_drill
        p = pad_dia if pad_dia is not None else self.cfg.std_via_pad
        lay_span = list(layers) if layers is not None else ["F.Cu", "B.Cu"]
        via = {
            "net": net,
            "net_id": nid,
            "x": round(x, 4),
            "y": round(y, 4),
            "drill": round(d, 4),
            "size": round(p, 4),
            "layers": lay_span,
            "kind": kind,
        }
        self.vias.append(via)
        self.vias_by_net[net].append(via)

        # Stamp via pad clearance ONLY on routing layers actually intersected by this via's span!
        # (L1-L2 microvia touches F.Cu only; L2-L3 touches In2.Cu; L3-L4 buried touches In2.Cu & In3.Cu!)
        is_wlcsp_vip = kind in _HDI_VIA_KINDS
        r_trace = (p / 2.0 + 0.148) if is_wlcsp_vip else (p / 2.0 + 0.108 + self.cfg.min_trace_w / 2.0)
        ry, rx = self._rasterize_disk_cells(x, y, r_trace)
        for li in via_routing_layer_indices(via):
            self.occ_cnt[li, ry, rx] += 1
            self.net_seg_stamps[nid].append((li, ry, rx))

        # Stamp via-to-via drill spacing exclusion (NEVER unstamped during A*, only on rip-up!)
        r_vv = 0.42 if kind in ("microvia_L1_L2", "microvia_L2_L3") else (
            0.46 if kind in ("vip_type7", "buried_L3_L4") else (self.cfg.via_to_via_min_mm + 0.04)
        )
        vry, vrx = self._rasterize_disk_cells(x, y, r_vv)
        self.drill_cnt[vry, vrx] += 1
        self.net_drill_stamps[nid].append((vry, vrx))
        return via

    def _unstamp_net(self, nid: int) -> None:
        for li, ry, rx in self.net_pad_stamps.get(nid, []):
            self.occ_cnt[li, ry, rx] -= 1
        for li, ry, rx in self.net_seg_stamps.get(nid, []):
            self.occ_cnt[li, ry, rx] -= 1
        for ry, rx in self.net_seg_via_stamps.get(nid, []):
            self.seg_via_cnt[ry, rx] -= 1
        # NEVER unstamp drill_cnt! Even same-net drills cannot be drilled < 0.50 mm apart!

    def _restamp_net(self, nid: int) -> None:
        for li, ry, rx in self.net_pad_stamps.get(nid, []):
            self.occ_cnt[li, ry, rx] += 1
        for li, ry, rx in self.net_seg_stamps.get(nid, []):
            self.occ_cnt[li, ry, rx] += 1
        for ry, rx in self.net_seg_via_stamps.get(nid, []):
            self.seg_via_cnt[ry, rx] += 1

    def _exact_via_is_legal(self, x: float, y: float, net: str, pad_dia: float = 0.40, allow_on_own_epad: bool = False) -> bool:
        """Exact shapely verification that a through-via at (x, y) violates ZERO physical rules."""
        r = pad_dia / 2.0
        if not point_in_board(x, y, inset_mm=0.35 + r):
            return False
        pt = Point(x, y)
        via_poly = pt.buffer(r, quad_segs=12)
        if ANT_KEEPOUT_POLY.buffer(0.15).intersects(via_poly):
            return False
        if GT911_COF_LANDING_POLY.buffer(0.15).intersects(via_poly):
            return False
        for _, hx, hy, dia in MOUNTING_HOLES:
            if math.hypot(x - hx, y - hy) < dia / 2.0 + r + 0.15:
                return False
        # Check via-to-via spacing against ALL existing vias
        for v in self.vias:
            min_cc = (pad_dia + v["size"]) / 2.0 + 0.105
            is_hdi = v["kind"] in _HDI_VIA_KINDS
            if math.hypot(x - v["x"], y - v["y"]) < max(min_cc, 0.495 if not is_hdi else min_cc):
                return False
        # Check copper clearance to ALL pads on F.Cu & B.Cu (fast AABB reject!)
        # When enforce_zero_signal_vip=True, strictly keep non-WLCSP vias clear of ALL non-EPAD SMD pads!
        m_pad = r + 0.14
        same_net_smd_clr = 0.08 if self.cfg.enforce_zero_signal_vip else 0.05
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
                if float(via_poly.distance(bp.poly)) < 0.112:
                    return False
            else:
                if bp.kind == "smd" and via_poly.intersects(bp.poly.buffer(same_net_smd_clr)):
                    return False
        # Check clearance to ALL diff-net routed segments (fast AABB reject!)
        for idx, s in enumerate(self.segments):
            if s["net"] == net:
                continue
            sx0, sy0, sx1, sy1 = self._seg_bounds[idx]
            if x + m_pad < sx0 or sx1 + m_pad < x or y + m_pad < sy0 or sy1 + m_pad < y:
                continue
            ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
            if float(ls.distance(pt)) < r + s["width"] / 2.0 + 0.105:
                return False
        return True

    def _exact_seg_is_legal(
        self, x1: float, y1: float, x2: float, y2: float, w: float, layer: str, net: str, allow_rf_channel: bool = False
    ) -> bool:
        """Exact shapely verification that a single copper segment violates ZERO physical rules."""
        if math.hypot(x2 - x1, y2 - y1) < 1e-4:
            return True
        if not segment_inside_board(x1, y1, x2, y2, inset_mm=0.28 + w / 2.0):
            return False
        ls = LineString([(x1, y1), (x2, y2)])
        seg_poly = ls.buffer(w / 2.0, cap_style=1, quad_segs=6)
        # Keepout checks
        if ANT_KEEPOUT_POLY.intersects(seg_poly):
            if not (allow_rf_channel and layer == "F.Cu" and ANT_FEED_CHANNEL_POLY.buffer(0.40).covers(seg_poly.intersection(ANT_KEEPOUT_POLY))):
                return False
        if layer == "F.Cu" and GT911_COF_LANDING_POLY.intersects(seg_poly):
            return False
        # Fast AABB-filtered pad clearances on this layer
        sbx0, sby0, sbx1, sby1 = seg_poly.bounds
        m = 0.12
        for idx, bp in enumerate(self.cu_pads):
            if bp.net == net:
                continue
            if bp.kind != "thru_hole" and bp.layer != layer:
                continue
            pbx0, pby0, pbx1, pby1 = self._pad_bounds[idx]
            if sbx1 + m < pbx0 or pbx1 + m < sbx0 or sby1 + m < pby0 or pby1 + m < sby0:
                continue
            if float(seg_poly.distance(bp.poly)) < 0.098:
                return False
        # Fast AABB-filtered via clearances on diff nets (ONLY vias spanning `layer`!)
        for v in self.vias:
            if v["net"] == net:
                continue
            if layer not in via_copper_layers(v):
                continue
            vr = v["size"] / 2.0
            if sbx1 + vr + m < v["x"] or v["x"] + vr + m < sbx0 or sby1 + vr + m < v["y"] or v["y"] + vr + m < sby0:
                continue
            if float(ls.distance(Point(v["x"], v["y"]))) < w / 2.0 + vr + 0.096:
                return False
        # Fast AABB-filtered segment clearances on this layer
        for idx, s in enumerate(self.segments):
            if s["layer"] != layer or s["net"] == net:
                continue
            ox0, oy0, ox1, oy1 = self._seg_bounds[idx]
            if sbx1 + m < ox0 or ox1 + m < sbx0 or sby1 + m < oy0 or oy1 + m < sby0:
                continue
            s_ls = LineString([(s["x1"], s["y1"]), (s["x2"], s["y2"])])
            if float(ls.distance(s_ls)) < (w + s["width"]) / 2.0 + 0.098:
                return False
        return True

    # -------------------------------------------------------------------------
    # PRIORITY 0: EXPLICIT COPPER BRIDGES + ADJACENT SAME-NET PERIMETER BRIDGING
    # -------------------------------------------------------------------------
    def _route_priority0_bridges(self) -> None:
        # 0A. TPD4E05U06DQAR flow-through bridges & JP_RESE solder jumper tie
        for c in self.comps:
            if c.category == "pwr_flag":
                continue
            try:
                fp_key = resolve_footprint_name(c.footprint)
            except KeyError:
                continue
            if fp_key == "USON-10_2.5x1.0mm_P0.5mm":
                for seg in tpd4e05_flowthrough_bridges(c, self.net_ids, width_mm=0.18):
                    self._add_segment(
                        seg["net"], seg["x1"], seg["y1"], seg["x2"], seg["y2"],
                        seg["width"], seg["layer"], group="esd_flowthrough", clearance_override=0.095,
                    )
            elif fp_key == "SolderJumper-3_P1.3mm_Bridged12":
                for seg in solder_jumper_bridges(c, self.net_ids, width_mm=0.35):
                    self._add_segment(
                        seg["net"], seg["x1"], seg["y1"], seg["x2"], seg["y2"],
                        seg["width"], seg["layer"], group="solder_jumper_tie",
                    )

        # 0B. Pre-bridge directly adjacent same-net perimeter pins on multi-pin ICs
        # (e.g. ESP32-C5HF4 Pins 40-41 & 44-45-46 VDD_3V3_WIFI_RF, TCA6408A 14-15 VCCP/VCCI)
        # so multi-pin power/signal banks need only ONE escape trace instead of 5!
        for c in self.comps:
            if c.category in ("pwr_flag", "fiducial", "mh", "tp") or len(c.pins) < 6:
                continue
            if c.ref in self.cfg.wlcsp_refs:
                continue  # WLCSP ball grid handled by 4-ring HDI fanout below
            perim_pads = [bp for bp in self.pads_by_ref.get(c.ref, []) if not bp.is_epad and bp.net and bp.kind == "smd"]
            by_net_c: Dict[str, List[BoardPad]] = defaultdict(list)
            for bp in perim_pads:
                by_net_c[bp.net].append(bp)
            for net_c, plist in by_net_c.items():
                if len(plist) < 2:
                    continue
                for i in range(len(plist)):
                    for j in range(i + 1, len(plist)):
                        a, b = plist[i], plist[j]
                        if a.layer != b.layer:
                            continue
                        d = math.hypot(a.bx - b.bx, a.by - b.by)
                        # Adjacent pins along the same edge (0.40, 0.50, or 0.65 mm pitch)
                        same_axis = (abs(a.bx - b.bx) < 0.08) or (abs(a.by - b.by) < 0.08)
                        if same_axis and 0.25 <= d <= 0.72:
                            w_br = min(0.16, min(a.w, a.h, b.w, b.h))
                            if self._exact_seg_is_legal(a.bx, a.by, b.bx, b.by, w_br, a.layer, net_c):
                                self._add_segment(net_c, a.bx, a.by, b.bx, b.by, w_br, a.layer, group="adj_pin_bridge", clearance_override=0.095)

    # -------------------------------------------------------------------------
    # PRIORITY 1: 4-RING WLCSP-71 IPC-2226 TYPE III STACKED 2+2+2 HDI + EPAD GND TIES + PLANE FANOUT
    # -------------------------------------------------------------------------
    def _route_priority1_fanout(self) -> None:
        # 1A. 100% Manufacturable IPC-2226 Type III / JLCPCB 6L Stacked 2+2+2 HDI strictly on WLCSP-71:
        #   - Ring 1 (outer perimeter): escapes directly on F.Cu (NO via in pad!)
        #   - Interior GND balls (Rings 2/3/4): SINGLE adjacent-layer L1-L2 laser microvia
        #       ["F.Cu", "In1.Cu"] (0.10/0.20 mm, 0.95:1 AR) straight into In1.Cu GND1_PLANE!
        #       ZERO GND routing on In3.Cu PWR_3V3_PLANE!
        #   - Ring 2 non-GND balls: TWO stacked adjacent-layer laser microvias:
        #       L1-L2 ["F.Cu", "In1.Cu"] (0.10/0.20) + L2-L3 ["In1.Cu", "In2.Cu"] (0.10/0.20) -> escapes on In2.Cu!
        #   - Ring 3 non-GND balls: THREE stacked adjacent-layer vias:
        #       L1-L2 ["F.Cu", "In1.Cu"] (0.10/0.20) + L2-L3 ["In1.Cu", "In2.Cu"] (0.10/0.20)
        #       + L3-L4 ["In2.Cu", "In3.Cu"] (0.15/0.25 mechanical buried core via, 1.20:1 AR!) -> escapes on In3.Cu!
        #   - Ring 4 non-GND balls: through-hole VIP ["F.Cu", "B.Cu"] (0.15/0.25 mm) -> escapes cleanly on B.Cu!
        wlcsp_escape_tasks: List[Tuple[BoardPad, int, int, int, str]] = []
        in3_plane = self.cfg.in3_plane_net if self.cfg.enable_in3_plane else ""
        for wref in self.cfg.wlcsp_refs:
            comp = self.comp_by_ref.get(wref)
            if not comp:
                continue
            for bp in self.pads_by_ref.get(wref, []):
                if not bp.net or len(bp.num) < 2 or bp.num[0] not in "ABCDEFGH":
                    continue
                r_idx = "ABCDEFGH".index(bp.num[0])
                c_idx = int(bp.num[1:]) - 1
                ring = min(r_idx, 7 - r_idx, c_idx, 8 - c_idx)  # 0=Ring1, 1=Ring2, 2=Ring3, 3=Ring4
                if ring == 0:
                    continue  # Ring 1: outer perimeter escapes directly on F.Cu!
                if bp.net == "GND":
                    # ALL interior GND balls tie straight to In1.Cu GND1_PLANE via single L1-L2 microvia!
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        kind="microvia_L1_L2", layers=["F.Cu", "In1.Cu"],
                    )
                    continue
                if ring == 1:
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        kind="microvia_L1_L2", layers=["F.Cu", "In1.Cu"],
                    )
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        kind="microvia_L2_L3", layers=["In1.Cu", "In2.Cu"],
                    )
                    wlcsp_escape_tasks.append((bp, ring, r_idx, c_idx, "In2.Cu"))
                elif ring == 2:
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        kind="microvia_L1_L2", layers=["F.Cu", "In1.Cu"],
                    )
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        kind="microvia_L2_L3", layers=["In1.Cu", "In2.Cu"],
                    )
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.buried_drill, pad_dia=self.cfg.buried_pad,
                        kind="buried_L3_L4", layers=["In2.Cu", "In3.Cu"],
                    )
                    if bp.net != in3_plane:
                        wlcsp_escape_tasks.append((bp, ring, r_idx, c_idx, "In3.Cu"))
                else:
                    self._add_via(
                        bp.net, bp.bx, bp.by,
                        drill=self.cfg.vip_drill, pad_dia=self.cfg.vip_pad,
                        kind="vip_type7", layers=["F.Cu", "B.Cu"],
                    )
                    if bp.net != in3_plane:
                        wlcsp_escape_tasks.append((bp, ring, r_idx, c_idx, "B.Cu"))

        # Emit clean staggered outward radial escape fanout stubs on each WLCSP ring's dedicated unobstructed layer!
        # (Ring 2 on In2.Cu, Ring 3 on In3.Cu where Ring 2 doesn't exist, Ring 4 on B.Cu where Rings 2 & 3 don't exist!)
        for bp, ring, r_idx, c_idx, esc_lay in wlcsp_escape_tasks:
            r_min, r_max = ring, 7 - ring
            c_min, c_max = ring, 8 - ring
            ux, uy = 0.0, 0.0
            if r_idx == r_min:
                uy = -1.0
            elif r_idx == r_max:
                uy = 1.0
            if c_idx == c_min:
                ux = -1.0
            elif c_idx == c_max:
                ux = 1.0
            if ux != 0.0 and uy != 0.0:
                inv = 1.0 / math.sqrt(2.0)
                ux, uy = ux * inv, uy * inv
            elif ux == 0.0 and uy == 0.0:
                uy = -1.0 if r_idx <= 3 else 1.0

            # Staggered pyramid depth along each ring edge so adjacent Ring-2/3 tips never end at identical Y/X!
            edge_pos = c_idx - c_min if abs(uy) > 0.9 else (r_idx - r_min if abs(ux) > 0.9 else 0)
            edge_span = (c_max - c_min) if abs(uy) > 0.9 else ((r_max - r_min) if abs(ux) > 0.9 else 0)
            stagger_d = min(edge_pos, max(0, edge_span - edge_pos))
            base_len = 0.40 * (ring + 1) + 0.45 + 0.30 * stagger_d
            w_esc = 0.105
            li_e = ROUTING_LAYERS.index(esc_lay)
            for try_len in (base_len, max(0.75, base_len - 0.30), 0.70, 0.45):
                if try_len < 0.35:
                    continue
                if abs(ux) > 0.99:
                    ex = round((bp.bx + ux * try_len) / self.res) * self.res
                    ey = bp.by
                elif abs(uy) > 0.99:
                    ex = bp.bx
                    ey = round((bp.by + uy * try_len) / self.res) * self.res
                else:
                    ex = round((bp.bx + ux * try_len) / self.res) * self.res
                    ey = round((bp.by + uy * try_len) / self.res) * self.res
                if self._exact_seg_is_legal(bp.bx, bp.by, ex, ey, w_esc, esc_lay, bp.net):
                    self._add_segment(bp.net, bp.bx, bp.by, ex, ey, w_esc, esc_lay, group="wlcsp_escape")
                    gx, gy = self._to_grid(ex, ey)
                    self.net_anchors[bp.net].append((li_e, gx, gy, ex, ey))
                    break

        # 1B. Grounded thermal EPAD vias (ONLY on large grounded EPADs >= 0.80 x 1.20 mm;
        #     NEVER on isolated PCF8563BS EPAD or narrow APS6404L bar!)
        grounded_epads_by_ref: Dict[str, BoardPad] = {}
        for bp in self.cu_pads:
            if not (bp.is_epad and not bp.is_isolated_epad and bp.net == "GND"):
                continue
            grounded_epads_by_ref[bp.ref] = bp
            if min(bp.w, bp.h) < 0.80 - 1e-6 or max(bp.w, bp.h) < 1.20 - 1e-6:
                continue
            nx_v = max(1, min(3, int(bp.w // 1.1)))
            ny_v = max(1, min(3, int(bp.h // 1.1)))
            if bp.w < 1.0 or bp.h < 1.0:
                nx_v, ny_v = 1, 1
            dx = min(1.10, max(0.0, (bp.w - 0.85) / max(1, nx_v - 1))) if nx_v > 1 else 0.0
            dy = min(1.10, max(0.0, (bp.h - 0.85) / max(1, ny_v - 1))) if ny_v > 1 else 0.0
            for ix in range(nx_v):
                for iy in range(ny_v):
                    vx = bp.bx + (ix - (nx_v - 1) / 2.0) * dx
                    vy = bp.by + (iy - (ny_v - 1) / 2.0) * dy
                    v_disk = Point(vx, vy).buffer(self.cfg.std_via_pad / 2.0, quad_segs=12)
                    if not bp.poly.covers(v_disk):
                        continue
                    if self._exact_via_is_legal(vx, vy, "GND", pad_dia=self.cfg.std_via_pad, allow_on_own_epad=True):
                        self._add_via("GND", vx, vy, kind="thermal_gnd")

        # 1B.5. Grounded-EPAD inward GND pin shorting!
        # Route perimeter GND pins (e.g. ESP32-C5HF4 pins 2, 43, 47; BQ25185 pin 5; TTIHP27a GND pins)
        # directly INWARD into their own grounded EPAD instead of dropping bulky outer vias across
        # the 0.40 mm signal escape corridor! (NEVER applied to PCF8563BS whose EPAD is isolated!)
        self._epad_tied_gnd_pads: Set[Tuple[str, str]] = set()
        for ref, epad in grounded_epads_by_ref.items():
            ep_inner = epad.poly.buffer(-0.08)
            if ep_inner.is_empty:
                ep_inner = epad.poly
            for bp in self.pads_by_ref.get(ref, []):
                if bp.is_epad or bp.net != "GND" or bp.layer != epad.layer:
                    continue
                # Nearest point inside the grounded EPAD directly inward from the GND perimeter pad
                from shapely.ops import nearest_points
                _, pt_ep = nearest_points(Point(bp.bx, bp.by), ep_inner)
                w_tie = min(0.18, max(0.11, min(bp.w, bp.h)))
                if self._exact_seg_is_legal(bp.bx, bp.by, pt_ep.x, pt_ep.y, w_tie, bp.layer, "GND"):
                    self._add_segment("GND", bp.bx, bp.by, pt_ep.x, pt_ep.y, w_tie, bp.layer, group="epad_gnd_tie", clearance_override=0.095)
                    self._epad_tied_gnd_pads.add((bp.ref, bp.num))

        # 1C. Standard GND pads (and decoupling caps) -> short dogbone trace to legal GND via!
        self._fanout_plane_net_pads("GND")
        if self.cfg.enable_in3_plane and self.cfg.in3_plane_net in self.pads_by_net:
            self._fanout_plane_net_pads(self.cfg.in3_plane_net)

        # 1D. Pre-escape unconnected fine-pitch perimeter signal pads (0.40/0.50 mm WLCSP/QFN/ZIF)
        # with exact non-drifting staggered pyramid outward stubs!
        self._pre_escape_fine_pitch_pads()

    def _pre_escape_fine_pitch_pads(self) -> None:
        """
        Emit staggered pyramid outward escape stubs on unconnected fine-pitch perimeter signal pads
        (0.40/0.50 mm WLCSP/QFN/UQFN/ZIF) without drifting off-center on the perpendicular axis,
        so interior pins extend past outer pins before turning and never get trapped!
        """
        plane_nets = {"GND", self.cfg.in3_plane_net} if self.cfg.enable_in3_plane else {"GND"}
        diff_nets = {n for pair in self.cfg.diff_pairs for n in pair}
        skip_nets = plane_nets | set(self.cfg.rf_nets) | diff_nets
        vip_coords = {(round(v["x"], 3), round(v["y"], 3)) for v in self.vias}

        # Helper: identify connected bank ID of a pad via adj_pin_bridge segments so TWO separate
        # bridged banks of the same net on one IC (e.g. ESP32-C5 40-41 vs 44-45-46!) BOTH get escaped!
        def _bridge_bank_key(bp: BoardPad) -> Tuple[str, str, int]:
            # Union-find over adj_pin_bridge segments of this component & net
            b_segs = [
                s for s in self.segs_by_net.get(bp.net, [])
                if s["group"] == "adj_pin_bridge" and s["layer"] == bp.layer
            ]
            if not b_segs:
                return (bp.ref, bp.net, hash(bp.num))
            # BFS over bridged pads of this comp/net
            c_pads = [p for p in self.pads_by_ref.get(bp.ref, []) if p.net == bp.net and p.layer == bp.layer and not p.is_epad]
            vis = {bp.num}
            q = [bp]
            while q:
                cur = q.pop()
                for s in b_segs:
                    p1_hit = math.hypot(s["x1"] - cur.bx, s["y1"] - cur.by) < 0.05
                    p2_hit = math.hypot(s["x2"] - cur.bx, s["y2"] - cur.by) < 0.05
                    if not (p1_hit or p2_hit):
                        continue
                    ox, oy = (s["x2"], s["y2"]) if p1_hit else (s["x1"], s["y1"])
                    for cand in c_pads:
                        if cand.num not in vis and math.hypot(cand.bx - ox, cand.by - oy) < 0.05:
                            vis.add(cand.num)
                            q.append(cand)
            return (bp.ref, bp.net, hash(tuple(sorted(vis))))

        bridged_done_keys: Set[Tuple[str, str, int]] = set()
        edge_groups: Dict[Tuple[str, float, float], List[BoardPad]] = defaultdict(list)
        for bp in self.cu_pads:
            if not bp.net or bp.net in skip_nets or bp.is_epad or bp.kind != "smd":
                continue
            if len(self.pads_by_net.get(bp.net, [])) < 2:
                continue
            if min(bp.w, bp.h) > 0.31:
                continue
            if (round(bp.bx, 3), round(bp.by, 3)) in vip_coords:
                continue
            comp = self.comp_by_ref.get(bp.ref)
            if not comp or len(comp.pins) < 6:
                continue
            bkey = _bridge_bank_key(bp)
            if bkey in bridged_done_keys:
                continue
            bridged_done_keys.add(bkey)

            dx, dy = bp.bx - comp.x, bp.by - comp.y
            if abs(dx) < 1e-3 and abs(dy) < 1e-3:
                continue
            if abs(dx) > abs(dy) * 1.15:
                ux, uy = (1.0 if dx > 0 else -1.0), 0.0
            elif abs(dy) > abs(dx) * 1.15:
                ux, uy = 0.0, (1.0 if dy > 0 else -1.0)
            else:
                ux, uy = (0.0, 1.0 if dy > 0 else -1.0) if abs(dy) >= abs(dx) else (1.0 if dx > 0 else -1.0, 0.0)
            edge_groups[(bp.ref, ux, uy)].append(bp)

        w_esc = 0.105  # 0.105 mm -> 0.295 mm copper gap on 0.40 mm pitch!
        for (_, ux, uy), g_pads in edge_groups.items():
            # Sort along the edge tangent (X for top/bottom edges, Y for left/right edges)
            is_horiz_edge = abs(uy) > 0.5
            g_pads.sort(key=lambda p: p.bx if is_horiz_edge else p.by)
            n = len(g_pads)
            mid = (n - 1) / 2.0
            center_t = sum((p.bx if is_horiz_edge else p.by) for p in g_pads) / max(1, n)

            # Determine if this edge is fine-pitch (min adjacent spacing <= 0.52 mm) and multi-pin (>= 3)
            min_pitch = min(
                (abs((g_pads[k + 1].bx - g_pads[k].bx) if is_horiz_edge else (g_pads[k + 1].by - g_pads[k].by))
                 for k in range(n - 1)),
                default=1.0,
            )
            use_splay = (n >= 3 and min_pitch <= 0.55)
            # Process from OUTERMOST pins inward when splaying so 45-deg wings fan cleanly outward!
            order = sorted(range(n), key=lambda k: -abs(k - mid))
            for idx in order:
                bp = g_pads[idx]
                depth = min(idx, n - 1 - idx)
                cur_t = bp.bx if is_horiz_edge else bp.by
                if use_splay:
                    # True 1.07 mm diagonal checkerboard fanout splay (0.65 mm pitch x 0.85 mm stagger):
                    #   - Diagonal even<->odd via pitch = hypot(0.65, 0.85) = 1.070 mm (> 0.726 mm -> +0.34 mm 4L freeway!)
                    #   - Same-row even<->even via pitch = 1.300 mm (+0.57 mm 4L freeway!)
                    # Every single pin (both even & odd!) gets immediate unobstructed 4-layer access!
                    target_t = round((center_t + (idx - mid) * 0.65) / self.res) * self.res
                    dt = target_t - cur_t
                    launch = 0.35
                    diag_n = abs(dt)
                    stagger = 0.85 if (idx % 2 == 1) else 0.0
                    p1x = bp.bx + ux * launch
                    p1y = bp.by + uy * launch
                    if is_horiz_edge:
                        p2x = target_t
                        p2y = round((p1y + uy * (diag_n + 0.10)) / self.res) * self.res
                        p3x = target_t
                        p3y = round((p2y + uy * (0.35 + stagger)) / self.res) * self.res
                    else:
                        p2x = round((p1x + ux * (diag_n + 0.10)) / self.res) * self.res
                        p2y = target_t
                        p3x = round((p2x + ux * (0.35 + stagger)) / self.res) * self.res
                        p3y = target_t

                    poly_pts = [(bp.bx, bp.by), (p1x, p1y), (p2x, p2y), (p3x, p3y)]
                    clean_pts = [poly_pts[0]]
                    for pt in poly_pts[1:]:
                        if math.hypot(pt[0] - clean_pts[-1][0], pt[1] - clean_pts[-1][1]) >= 0.06:
                            clean_pts.append(pt)
                    if len(clean_pts) >= 2 and all(
                        self._exact_seg_is_legal(clean_pts[k][0], clean_pts[k][1], clean_pts[k + 1][0], clean_pts[k + 1][1], w_esc, bp.layer, bp.net)
                        for k in range(len(clean_pts) - 1)
                    ):
                        for k in range(len(clean_pts) - 1):
                            self._add_segment(bp.net, clean_pts[k][0], clean_pts[k][1], clean_pts[k + 1][0], clean_pts[k + 1][1], w_esc, bp.layer, group="pad_escape")
                        tip_x, tip_y = clean_pts[-1]
                        li = 0 if bp.layer == "F.Cu" else 3
                        gx, gy = self._to_grid(tip_x, tip_y)
                        self.net_anchors[bp.net].append((li, gx, gy, tip_x, tip_y))
                        # Pre-collect other nets' wlcsp_escape tips so a Ring-1 fanout_via NEVER corks
                        # the mouth of an inner-layer Ring-2/3/4 WLCSP escape stub!
                        wlcsp_tips = [
                            (s["x2"], s["y2"]) for s in self.segments
                            if s["group"] == "wlcsp_escape" and s["net"] != bp.net
                        ]
                        via_placed = False
                        via_cands = [(0.0, 0.0)]
                        for ext in (0.3, 0.5, 0.7, 0.9):
                            for lat in (0.0, 0.2, -0.2, 0.4, -0.4):
                                dx_v = ux * ext + (lat if is_horiz_edge else 0.0)
                                dy_v = uy * ext + (0.0 if is_horiz_edge else lat)
                                via_cands.append((round(dx_v, 2), round(dy_v, 2)))
                        for dx_v, dy_v in via_cands:
                            vx = round((tip_x + dx_v) / self.res) * self.res
                            vy = round((tip_y + dy_v) / self.res) * self.res
                            if any(math.hypot(vx - wtx, vy - wty) < 0.82 for wtx, wty in wlcsp_tips):
                                continue
                            if not self._exact_via_is_legal(vx, vy, bp.net, pad_dia=self.cfg.std_via_pad):
                                continue
                            if (abs(vx - tip_x) > 1e-3 or abs(vy - tip_y) > 1e-3):
                                if not self._exact_seg_is_legal(tip_x, tip_y, vx, vy, w_esc, bp.layer, bp.net):
                                    continue
                                self._add_segment(bp.net, tip_x, tip_y, vx, vy, w_esc, bp.layer, group="pad_escape")
                            self._add_via(bp.net, vx, vy, kind="fanout_via")
                            vgx, vgy = self._to_grid(vx, vy)
                            for vli in (1, 2, 0, 3):
                                self.net_anchors[bp.net].append((vli, vgx, vgy, vx, vy))
                            via_placed = True
                            break
                        _ = via_placed
                        continue

                # Fallback: clean straight pyramid stub (perpendicular axis exact!)
                pref_len = min(2.20, 0.45 + depth * 0.35)
                for stub_len in (pref_len, max(0.45, pref_len - 0.35), 0.42):
                    if abs(ux) > 0.5:
                        ex = round((bp.bx + ux * stub_len) / self.res) * self.res
                        ey = bp.by
                    else:
                        ex = bp.bx
                        ey = round((bp.by + uy * stub_len) / self.res) * self.res
                    if self._exact_seg_is_legal(bp.bx, bp.by, ex, ey, w_esc, bp.layer, bp.net):
                        self._add_segment(bp.net, bp.bx, bp.by, ex, ey, w_esc, bp.layer, group="pad_escape")
                        li = 0 if bp.layer == "F.Cu" else 3
                        gx, gy = self._to_grid(ex, ey)
                        self.net_anchors[bp.net].append((li, gx, gy, ex, ey))
                        break

    def _fanout_plane_net_pads(self, plane_net: str) -> None:
        """Connect pads of a plane net (GND or VDD_3V3) to nearby legal through-vias via short dogbones."""
        pads = [
            bp for bp in self.pads_by_net.get(plane_net, [])
            if bp.kind == "smd" and not bp.is_epad
        ]
        # Skip interior WLCSP balls that already have a ball-centered VIP/microvia touching this plane!
        plane_cu = "In1.Cu" if plane_net == "GND" else "In3.Cu"
        vip_coords = {
            (round(v["x"], 3), round(v["y"], 3))
            for v in self.vias_by_net.get(plane_net, [])
            if plane_cu in via_copper_layers(v)
        }
        # Track bridged bank IDs (per connected bank, NOT per IC!) so separate same-net banks
        # like ESP32-C5 40-41 and 44-45-46 BOTH get their own plane via!
        def _plane_bank_key(bp: BoardPad) -> Tuple[str, int]:
            b_segs = [
                s for s in self.segs_by_net.get(plane_net, [])
                if s["group"] == "adj_pin_bridge" and s["layer"] == bp.layer
            ]
            if not b_segs:
                return (bp.ref, hash(bp.num))
            c_pads = [p for p in self.pads_by_ref.get(bp.ref, []) if p.net == plane_net and p.layer == bp.layer and not p.is_epad]
            vis = {bp.num}
            q = [bp]
            while q:
                cur = q.pop()
                for s in b_segs:
                    p1_hit = math.hypot(s["x1"] - cur.bx, s["y1"] - cur.by) < 0.05
                    p2_hit = math.hypot(s["x2"] - cur.bx, s["y2"] - cur.by) < 0.05
                    if not (p1_hit or p2_hit):
                        continue
                    ox, oy = (s["x2"], s["y2"]) if p1_hit else (s["x1"], s["y1"])
                    for cand in c_pads:
                        if cand.num not in vis and math.hypot(cand.bx - ox, cand.by - oy) < 0.05:
                            vis.add(cand.num)
                            q.append(cand)
            return (bp.ref, hash(tuple(sorted(vis))))

        bridged_fanned: Set[Tuple[str, int]] = set()

        spiral: List[Tuple[float, float]] = []
        for r_step in range(5, 22):
            r = r_step * 0.12
            n_ang = max(12, int(round(2.0 * math.pi * r / 0.25)))
            for k in range(n_ang):
                a = 2.0 * math.pi * k / n_ang
                spiral.append((round(r * math.cos(a), 3), round(r * math.sin(a), 3)))

        for bp in pads:
            if (round(bp.bx, 3), round(bp.by, 3)) in vip_coords:
                continue
            if plane_net == "GND" and (bp.ref, bp.num) in getattr(self, "_epad_tied_gnd_pads", set()):
                continue
            bkey = _plane_bank_key(bp)
            if bkey in bridged_fanned:
                continue

            comp = self.comp_by_ref.get(bp.ref)
            is_decap = bool(comp and comp.category == "cap")
            w_dog = self.cfg.decap_trace_w if is_decap else (0.13 if min(bp.w, bp.h) <= 0.24 else 0.20)
            w_dog = min(w_dog, max(0.11, min(bp.w, bp.h)))

            # First check if an existing same-net via spanning this plane is within 1.15 mm!
            best_existing = None
            best_d = 1.15
            for v in self.vias_by_net.get(plane_net, []):
                if plane_cu not in via_copper_layers(v) or bp.layer not in via_copper_layers(v):
                    continue
                d = math.hypot(bp.bx - v["x"], bp.by - v["y"])
                if d < best_d and self._exact_seg_is_legal(bp.bx, bp.by, v["x"], v["y"], w_dog, bp.layer, plane_net):
                    best_d = d
                    best_existing = v
            if best_existing is not None:
                self._add_segment(
                    plane_net, bp.bx, bp.by, best_existing["x"], best_existing["y"],
                    w_dog, bp.layer, group="decap_fanout" if is_decap else "plane_fanout",
                )
                bridged_fanned.add(bkey)
                continue

            placed = False
            cx_c = comp.x if comp else bp.bx
            cy_c = comp.y if comp else bp.by
            odx, ody = bp.bx - cx_c, bp.by - cy_c
            olen = math.hypot(odx, ody)
            if olen > 1e-3:
                odx, ody = odx / olen, ody / olen
            else:
                odx, ody = 1.0, 0.0

            ranked = sorted(
                spiral,
                key=lambda o: math.hypot(o[0], o[1]) - 0.18 * (o[0] * odx + o[1] * ody),
            )
            for ox, oy in ranked:
                vx = round((bp.bx + ox) / self.res) * self.res
                vy = round((bp.by + oy) / self.res) * self.res
                if not self._exact_via_is_legal(vx, vy, plane_net, pad_dia=self.cfg.std_via_pad):
                    continue
                if not self._exact_seg_is_legal(bp.bx, bp.by, vx, vy, w_dog, bp.layer, plane_net):
                    continue
                self._add_via(plane_net, vx, vy, kind="decap_via" if is_decap else "plane_via")
                self._add_segment(
                    plane_net, bp.bx, bp.by, vx, vy, w_dog, bp.layer,
                    group="decap_fanout" if is_decap else "plane_fanout",
                )
                bridged_fanned.add(bkey)
                placed = True
                break
            _ = placed

    # -------------------------------------------------------------------------
    # PRIORITY 2 & 3: COUPLED 90R USB DIFF PAIRS & 50R RF CPWG + LAUNCH STITCH VIAS
    # -------------------------------------------------------------------------
    def _rebuild_net_dynamic_stamps(self, net: str) -> None:
        """Unstamp and cleanly re-stamp all dynamic segments/vias of `net` (100% exact ref-counts)."""
        nid = self.net_ids.get(net, 0)
        for li, ry, rx in self.net_seg_stamps.pop(nid, []):
            self.occ_cnt[li, ry, rx] -= 1
        for ry, rx in self.net_seg_via_stamps.pop(nid, []):
            self.seg_via_cnt[ry, rx] -= 1
        for ry, rx in self.net_drill_stamps.pop(nid, []):
            self.drill_cnt[ry, rx] -= 1

        for s in self.segs_by_net.get(net, []):
            lay = s["layer"]
            if lay not in ROUTING_LAYERS:
                continue
            li = ROUTING_LAYERS.index(lay)
            w = s["width"]
            if s["group"] in ("pad_escape", "wlcsp_escape", "adj_pin_bridge", "epad_gnd_tie"):
                half_r = w / 2.0 + 0.100 + self.cfg.min_trace_w / 2.0
            else:
                half_r = w / 2.0 + 0.104 + self.cfg.min_trace_w / 2.0
            ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], half_r)
            self.occ_cnt[li, ry, rx] += 1
            self.net_seg_stamps[nid].append((li, ry, rx))
            v_ry, v_rx = self._rasterize_segment_cells(
                s["x1"], s["y1"], s["x2"], s["y2"], w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.115
            )
            self.seg_via_cnt[v_ry, v_rx] += 1
            self.net_seg_via_stamps[nid].append((v_ry, v_rx))

        for v in self.vias_by_net.get(net, []):
            p = v["size"]
            kind = v["kind"]
            is_wlcsp_vip = kind in _HDI_VIA_KINDS
            r_trace = (p / 2.0 + 0.148) if is_wlcsp_vip else (p / 2.0 + 0.108 + self.cfg.min_trace_w / 2.0)
            ry, rx = self._rasterize_disk_cells(v["x"], v["y"], r_trace)
            for li in via_routing_layer_indices(v):
                self.occ_cnt[li, ry, rx] += 1
                self.net_seg_stamps[nid].append((li, ry, rx))
            r_vv = 0.42 if kind in ("microvia_L1_L2", "microvia_L2_L3") else (
                0.46 if kind in ("vip_type7", "buried_L3_L4") else (self.cfg.via_to_via_min_mm + 0.04)
            )
            vry, vrx = self._rasterize_disk_cells(v["x"], v["y"], r_vv)
            self.drill_cnt[vry, vrx] += 1
            self.net_drill_stamps[nid].append((vry, vrx))

    def _route_priority2_usb_diff_pairs(self) -> None:
        """Route coupled 90 Ohm USB 2.0 HS differential pairs (W=0.140, S=0.130, skew <= 0.35 mm, matched vias)."""
        for net_p, net_n in self.cfg.diff_pairs:
            if net_p not in self.pads_by_net or net_n not in self.pads_by_net:
                continue
            pads_p = self.pads_by_net[net_p]
            pads_n = self.pads_by_net[net_n]
            if len(pads_p) < 2 or len(pads_n) < 2:
                continue
            self._route_diff_pair(net_p, net_n)

    def _find_symmetric_diff_vias(
        self,
        net_p: str,
        p_pad: BoardPad,
        net_n: str,
        n_pad: BoardPad,
        toward_x: float,
        toward_y: float,
        w: float,
    ) -> Optional[Tuple[Tuple[float, float], Tuple[float, float]]]:
        """Find a symmetric legal staggered via pair (vp, vn) near (p_pad, n_pad) with clean 0.140 mm stubs."""
        min_vv = max(self.cfg.via_to_via_min_mm, self.cfg.std_via_pad + 0.115)
        vp_cands: List[Tuple[float, float, float]] = []
        vn_cands: List[Tuple[float, float, float]] = []

        for net, pad, out_list in ((net_p, p_pad, vp_cands), (net_n, n_pad, vn_cands)):
            c = self.comp_by_ref.get(pad.ref)
            odx, ody = (pad.bx - c.x, pad.by - c.y) if c else (toward_x - pad.bx, toward_y - pad.by)
            ol = math.hypot(odx, ody)
            odx, ody = (odx / ol, ody / ol) if ol > 1e-3 else (0.0, 1.0)
            tx, ty = toward_x - pad.bx, toward_y - pad.by
            tl = math.hypot(tx, ty)
            tx, ty = (tx / tl, ty / tl) if tl > 1e-3 else (odx, ody)

            seen_xy: Set[Tuple[float, float]] = set()
            for rad in (0.55, 0.75, 0.95, 1.20, 1.50, 1.85, 2.25):
                n_ang = 16 if rad < 1.2 else 24
                for k in range(n_ang):
                    a = 2.0 * math.pi * k / n_ang
                    vx = round((pad.bx + rad * math.cos(a)) / self.res) * self.res
                    vy = round((pad.by + rad * math.sin(a)) / self.res) * self.res
                    if (vx, vy) in seen_xy:
                        continue
                    seen_xy.add((vx, vy))
                    if not self._exact_via_is_legal(vx, vy, net, pad_dia=self.cfg.std_via_pad):
                        continue
                    if not self._exact_seg_is_legal(pad.bx, pad.by, vx, vy, w, pad.layer, net):
                        continue
                    d_stub = math.hypot(vx - pad.bx, vy - pad.by)
                    align = ((vx - pad.bx) * tx + (vy - pad.by) * ty) / max(1e-6, d_stub)
                    out_list.append((d_stub - 0.35 * align, vx, vy))
            out_list.sort()

        best: Optional[Tuple[float, Tuple[float, float], Tuple[float, float]]] = None
        for _, vpx, vpy in vp_cands[:28]:
            ls_p = LineString([(p_pad.bx, p_pad.by), (vpx, vpy)])
            pt_vp = Point(vpx, vpy)
            len_p = ls_p.length
            for _, vnx, vny in vn_cands[:28]:
                d_vv = math.hypot(vpx - vnx, vpy - vny)
                if d_vv < min_vv or d_vv > 2.20:
                    continue
                ls_n = LineString([(n_pad.bx, n_pad.by), (vnx, vny)])
                # Cross-check P-stub vs N-stub and P-stub vs N-via and N-stub vs P-via!
                if p_pad.layer == n_pad.layer and float(ls_p.distance(ls_n)) < w + 0.105:
                    continue
                if float(ls_p.distance(Point(vnx, vny))) < w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.105:
                    continue
                if float(ls_n.distance(pt_vp)) < w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.105:
                    continue
                len_n = ls_n.length
                score = abs(len_p - len_n) * 1.5 + 0.45 * (len_p + len_n) + 0.40 * d_vv
                if best is None or score < best[0]:
                    best = (score, (vpx, vpy), (vnx, vny))
        if best is None:
            return None
        return best[1], best[2]

    def _run_coupled_centerline_astar(
        self,
        li: int,
        start_cands: List[Tuple[int, int]],
        goal_cands: Set[Tuple[int, int]],
        goal_center: Tuple[int, int],
        pair_blk: np.ndarray,
        max_expansions: int = 45_000,
    ) -> Optional[List[Tuple[float, float]]]:
        """Single-layer 2D octilinear A* for coupled diff-pair centerline with turn-smoothing."""
        if not start_cands or not goal_cands:
            return None
        nx, ny = self.nx, self.ny
        gx_t, gy_t = goal_center
        cong = self.congestion[li]
        moves = (
            (1, 0, 1.0), (-1, 0, 1.0), (0, 1, 1.0), (0, -1, 1.0),
            (1, 1, 1.4142), (1, -1, 1.4142), (-1, 1, 1.4142), (-1, -1, 1.4142),
        )
        g_score: Dict[int, float] = {}
        parent: Dict[int, int] = {}
        dir_in: Dict[int, int] = {}
        pq: List[Tuple[float, float, int]] = []
        goal_keys = {gy * nx + gx for gx, gy in goal_cands}

        for gx, gy in start_cands:
            k = gy * nx + gx
            if k in goal_keys:
                return [self._to_mm(gx, gy)]
            g_score[k] = 0.0
            dir_in[k] = -1
            heapq.heappush(pq, (math.hypot(gx - gx_t, gy - gy_t) * 1.35, 0.0, k))

        expansions = 0
        while pq and expansions < max_expansions:
            _, cur_g, cur_k = heapq.heappop(pq)
            if cur_g > g_score.get(cur_k, 1e18) + 1e-6:
                continue
            if cur_k in goal_keys:
                pts: List[Tuple[float, float]] = []
                k = cur_k
                while k in parent:
                    gy, gx = divmod(k, nx)
                    pts.append(self._to_mm(gx, gy))
                    k = parent[k]
                gy, gx = divmod(k, nx)
                pts.append(self._to_mm(gx, gy))
                pts.reverse()
                return pts
            expansions += 1
            gy, gx = divmod(cur_k, nx)
            prev_d = dir_in.get(cur_k, -1)
            for di, (dx, dy, step_c) in enumerate(moves):
                nx_g, ny_g = gx + dx, gy + dy
                if not (0 <= nx_g < nx and 0 <= ny_g < ny):
                    continue
                nk = ny_g * nx + nx_g
                if nk not in goal_keys and pair_blk[ny_g, nx_g]:
                    continue
                turn_pen = 0.28 if (prev_d != -1 and prev_d != di) else 0.0
                ng = cur_g + step_c + turn_pen + float(cong[ny_g, nx_g]) * 0.10
                if ng < g_score.get(nk, 1e18):
                    g_score[nk] = ng
                    parent[nk] = cur_k
                    dir_in[nk] = di
                    heapq.heappush(pq, (ng + math.hypot(nx_g - gx_t, ny_g - gy_t) * 1.35, ng, nk))
        return None

    @staticmethod
    def _expand_centerline_to_pair(
        center_pts: List[Tuple[float, float]], d_half: float
    ) -> Tuple[List[Tuple[float, float]], List[Tuple[float, float]]]:
        """Expand a simplified centerline polyline into two exact mitered parallel rails (+/- d_half)."""
        if len(center_pts) < 2:
            return list(center_pts), list(center_pts)
        # Drop micro-jogs (< 0.25 mm) to prevent sharp miter spikes
        clean = [center_pts[0]]
        for p in center_pts[1:-1]:
            if math.hypot(p[0] - clean[-1][0], p[1] - clean[-1][1]) >= 0.25:
                clean.append(p)
        if math.hypot(center_pts[-1][0] - clean[-1][0], center_pts[-1][1] - clean[-1][1]) >= 0.05:
            clean.append(center_pts[-1])
        if len(clean) < 2:
            clean = [center_pts[0], center_pts[-1]]

        dirs: List[Tuple[float, float]] = []
        for i in range(len(clean) - 1):
            dx = clean[i + 1][0] - clean[i][0]
            dy = clean[i + 1][1] - clean[i][1]
            L = math.hypot(dx, dy)
            dirs.append((dx / L, dy / L) if L > 1e-9 else (1.0, 0.0))

        r_plus: List[Tuple[float, float]] = []
        r_minus: List[Tuple[float, float]] = []
        n = len(clean)
        for i, (cx, cy) in enumerate(clean):
            if i == 0:
                nx, ny = -dirs[0][1], dirs[0][0]
                ox, oy = nx * d_half, ny * d_half
            elif i == n - 1:
                nx, ny = -dirs[-1][1], dirs[-1][0]
                ox, oy = nx * d_half, ny * d_half
            else:
                n0x, n0y = -dirs[i - 1][1], dirs[i - 1][0]
                n1x, n1y = -dirs[i][1], dirs[i][0]
                mx, my = n0x + n1x, n0y + n1y
                ml = math.hypot(mx, my)
                if ml < 1e-4:
                    ox, oy = n0x * d_half, n0y * d_half
                else:
                    mx, my = mx / ml, my / ml
                    dot = max(0.68, mx * n0x + my * n0y)
                    scale = min(1.45 * d_half, d_half / dot)
                    ox, oy = mx * scale, my * scale
            r_plus.append((round(cx + ox, 4), round(cy + oy, 4)))
            r_minus.append((round(cx - ox, 4), round(cy - oy, 4)))
        return r_plus, r_minus

    def _route_coupled_hop(
        self,
        net_p: str,
        pA: BoardPad,
        pB: BoardPad,
        net_n: str,
        nA: BoardPad,
        nB: BoardPad,
    ) -> bool:
        """
        Route ONE hop (pA, nA) -> (pB, nB) strictly as a coupled parallel 90 Ohm differential pair
        (W=0.140 mm, S=0.130 mm -> P_cc=0.270 mm) on In2.Cu or B.Cu with symmetric matched vias!
        """
        w = self.cfg.usb_diff_w
        d_half = (self.cfg.usb_diff_w + self.cfg.usb_diff_s) / 2.0  # 0.135 mm -> 0.270 mm c-c!
        nid_p = self.net_ids[net_p]
        nid_n = self.net_ids[net_n]

        pref_layers = ("B.Cu", "In2.Cu", "F.Cu") if (
            pA.layer == "B.Cu" and pB.layer == "B.Cu" and nA.layer == "B.Cu" and nB.layer == "B.Cu"
        ) else ("In2.Cu", "B.Cu", "F.Cu")

        def _connected_via_for_pad(net: str, pad: BoardPad) -> Optional[dict]:
            """Return an existing via of `net` ONLY if physically connected to `pad` on `pad.layer`!"""
            for v in self.vias_by_net.get(net, []):
                if math.hypot(v["x"] - pad.bx, v["y"] - pad.by) > 2.5:
                    continue
                if pad.layer not in via_copper_layers(v):
                    continue
                for s in self.segs_by_net.get(net, []):
                    if s["layer"] != pad.layer:
                        continue
                    e1_pad = pad.poly.buffer(0.05).contains(Point(s["x1"], s["y1"]))
                    e2_pad = pad.poly.buffer(0.05).contains(Point(s["x2"], s["y2"]))
                    e1_via = math.hypot(s["x1"] - v["x"], s["y1"] - v["y"]) <= v["size"] / 2.0 + 0.06
                    e2_via = math.hypot(s["x2"] - v["x"], s["y2"] - v["y"]) <= v["size"] / 2.0 + 0.06
                    if (e1_pad and e2_via) or (e2_pad and e1_via):
                        return v
            return None

        for tlay in pref_layers:
            li_t = ROUTING_LAYERS.index(tlay)

            # 1. Symmetric via placement (reusing ONLY vias already physically wired to pad!) at End A and End B
            existing_vAp = _connected_via_for_pad(net_p, pA)
            existing_vAn = _connected_via_for_pad(net_n, nA)
            existing_vBp = _connected_via_for_pad(net_p, pB)
            existing_vBn = _connected_via_for_pad(net_n, nB)

            new_vias_p: List[Tuple[float, float]] = []
            new_vias_n: List[Tuple[float, float]] = []
            launch_segs_p: List[Tuple[str, float, float, float, float]] = []
            launch_segs_n: List[Tuple[str, float, float, float, float]] = []

            if pA.layer == tlay and nA.layer == tlay:
                a_p, a_n = (pA.bx, pA.by), (nA.bx, nA.by)
            elif existing_vAp is not None and existing_vAn is not None:
                a_p, a_n = (existing_vAp["x"], existing_vAp["y"]), (existing_vAn["x"], existing_vAn["y"])
            else:
                vp_vn_A = self._find_symmetric_diff_vias(net_p, pA, net_n, nA, (pB.bx + nB.bx) / 2.0, (pB.by + nB.by) / 2.0, w)
                if vp_vn_A is None:
                    continue
                a_p, a_n = vp_vn_A
                new_vias_p.append(a_p)
                new_vias_n.append(a_n)
                launch_segs_p.append((pA.layer, pA.bx, pA.by, a_p[0], a_p[1]))
                launch_segs_n.append((nA.layer, nA.bx, nA.by, a_n[0], a_n[1]))

            if pB.layer == tlay and nB.layer == tlay:
                b_p, b_n = (pB.bx, pB.by), (nB.bx, nB.by)
            elif existing_vBp is not None and existing_vBn is not None:
                b_p, b_n = (existing_vBp["x"], existing_vBp["y"]), (existing_vBn["x"], existing_vBn["y"])
            else:
                # Avoid End B vias colliding with newly planned End A vias!
                vp_vn_B = self._find_symmetric_diff_vias(net_p, pB, net_n, nB, (pA.bx + nA.bx) / 2.0, (pA.by + nA.by) / 2.0, w)
                if vp_vn_B is None:
                    continue
                b_p, b_n = vp_vn_B
                min_vv = max(self.cfg.via_to_via_min_mm, self.cfg.std_via_pad + 0.115)
                if any(math.hypot(bx - ax, by - ay) < min_vv for (bx, by) in (b_p, b_n) for (ax, ay) in new_vias_p + new_vias_n):
                    continue
                new_vias_p.append(b_p)
                new_vias_n.append(b_n)
                launch_segs_p.append((pB.layer, pB.bx, pB.by, b_p[0], b_p[1]))
                launch_segs_n.append((nB.layer, nB.bx, nB.by, b_n[0], b_n[1]))

            # 2. Build dilated coupled-pair obstacle mask on `tlay` and solve centerline A*
            self._unstamp_net(nid_p)
            self._unstamp_net(nid_n)
            center_raw = None
            try:
                base_blk = (self.occ_cnt[li_t] > 0) | self.static_blocked[li_t]
                # Dilate by 2 grid cells (0.20 mm >= d_half + 0.065) so BOTH rails stay clear of obstacles!
                pair_blk = base_blk.copy()
                for dy in (-2, -1, 0, 1, 2):
                    for dx in (-2, -1, 0, 1, 2):
                        if dx * dx + dy * dy > 5:
                            continue
                        y0s, y1s = max(0, -dy), self.ny - max(0, dy)
                        x0s, x1s = max(0, -dx), self.nx - max(0, dx)
                        y0d, y1d = max(0, dy), self.ny - max(0, -dy)
                        x0d, x1d = max(0, dx), self.nx - max(0, -dx)
                        pair_blk[y0d:y1d, x0d:x1d] |= base_blk[y0s:y1s, x0s:x1s]

                mAx, mAy = (a_p[0] + a_n[0]) / 2.0, (a_p[1] + a_n[1]) / 2.0
                mBx, mBy = (b_p[0] + b_n[0]) / 2.0, (b_p[1] + b_n[1]) / 2.0

                def _center_seeds(mx: float, my: float, ux_t: float, uy_t: float, p_pt: Tuple[float, float], n_pt: Tuple[float, float]) -> List[Tuple[int, int]]:
                    gx0, gy0 = self._to_grid(mx, my)
                    cands: List[Tuple[float, int, int]] = []
                    for r_g in range(3, 18):
                        for dy in range(-r_g, r_g + 1):
                            for dx in range(-r_g, r_g + 1):
                                if max(abs(dx), abs(dy)) != r_g:
                                    continue
                                gx, gy = gx0 + dx, gy0 + dy
                                if not (0 <= gx < self.nx and 0 <= gy < self.ny) or pair_blk[gy, gx]:
                                    continue
                                cx, cy = self._to_mm(gx, gy)
                                # Must clear both launch vias by >= 0.40 mm so approach legs fan in cleanly
                                if min(math.hypot(cx - p_pt[0], cy - p_pt[1]), math.hypot(cx - n_pt[0], cy - n_pt[1])) < 0.42:
                                    continue
                                d = math.hypot(dx, dy)
                                dot = (dx * ux_t + dy * uy_t) / max(1e-6, d)
                                cands.append((d - 0.50 * dot, gx, gy))
                        if len(cands) >= 12:
                            break
                    cands.sort()
                    return [(gx, gy) for _, gx, gy in cands[:12]]

                abx, aby = mBx - mAx, mBy - mAy
                abl = math.hypot(abx, aby)
                uabx, uaby = (abx / abl, aby / abl) if abl > 1e-3 else (1.0, 0.0)
                s_cands = _center_seeds(mAx, mAy, uabx, uaby, a_p, a_n)
                g_cands = _center_seeds(mBx, mBy, -uabx, -uaby, b_p, b_n)
                if s_cands and g_cands:
                    center_raw = self._run_coupled_centerline_astar(
                        li_t, s_cands, set(g_cands), self._to_grid(mBx, mBy), pair_blk
                    )
            finally:
                self._restamp_net(nid_p)
                self._restamp_net(nid_n)

            if center_raw is None or len(center_raw) < 2:
                continue

            center_simp = self._simplify_grid_path(center_raw)
            r_plus, r_minus = self._expand_centerline_to_pair(center_simp, d_half)

            # Pick polarity assignment minimizing End-A fan-in distance without crossing
            d_same = math.hypot(a_p[0] - r_plus[0][0], a_p[1] - r_plus[0][1]) + math.hypot(a_n[0] - r_minus[0][0], a_n[1] - r_minus[0][1])
            d_flip = math.hypot(a_p[0] - r_minus[0][0], a_p[1] - r_minus[0][1]) + math.hypot(a_n[0] - r_plus[0][0], a_n[1] - r_plus[0][1])
            rail_p, rail_n = (r_plus, r_minus) if d_same <= d_flip else (r_minus, r_plus)

            # Build full trunk polylines (with clean detour at End B if straight fan-in would cross!)
            def _connect_pair_end(
                end_p: Tuple[float, float], end_n: Tuple[float, float],
                via_p: Tuple[float, float], via_n: Tuple[float, float],
            ) -> Optional[Tuple[List[Tuple[float, float]], List[Tuple[float, float]]]]:
                ls_p = LineString([end_p, via_p])
                ls_n = LineString([end_n, via_n])
                if float(ls_p.distance(ls_n)) >= w + 0.102:
                    return [end_p, via_p], [end_n, via_n]
                # Straight approach crosses -> swing one leg around outside the peer via!
                vx, vy = via_n[0] - via_p[0], via_n[1] - via_p[1]
                vl = math.hypot(vx, vy)
                if vl < 1e-3:
                    return None
                ux, uy = vx / vl, vy / vl
                nx_v, ny_v = -uy, ux
                for swing_n in (True, False):
                    for sgn in (1.0, -1.0):
                        for off in (0.52, 0.68, 0.85):
                            if swing_n:
                                wp1 = (round(via_p[0] - ux * off + sgn * nx_v * off, 4), round(via_p[1] - uy * off + sgn * ny_v * off, 4))
                                wp2 = (round(via_n[0] + sgn * nx_v * off, 4), round(via_n[1] + sgn * ny_v * off, 4))
                                cand_p, cand_n = [end_p, via_p], [end_n, wp1, wp2, via_n]
                            else:
                                wp1 = (round(via_n[0] + ux * off + sgn * nx_v * off, 4), round(via_n[1] + uy * off + sgn * ny_v * off, 4))
                                wp2 = (round(via_p[0] + sgn * nx_v * off, 4), round(via_p[1] + sgn * ny_v * off, 4))
                                cand_p, cand_n = [end_p, wp1, wp2, via_p], [end_n, via_n]
                            lp_s = LineString(cand_p)
                            ln_s = LineString(cand_n)
                            if float(lp_s.distance(ln_s)) >= w + 0.102:
                                if (
                                    float(lp_s.distance(Point(via_n))) >= w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.10
                                    and float(ln_s.distance(Point(via_p))) >= w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.10
                                ):
                                    return cand_p, cand_n
                return None

            conn_A = _connect_pair_end(rail_p[0], rail_n[0], a_p, a_n)
            conn_B = _connect_pair_end(rail_p[-1], rail_n[-1], b_p, b_n)
            if conn_A is None or conn_B is None:
                continue

            full_p = list(reversed(conn_A[0])) + rail_p[1:-1] + conn_B[0]
            full_n = list(reversed(conn_A[1])) + rail_n[1:-1] + conn_B[1]
            full_p = self._simplify_grid_path(full_p)
            full_n = self._simplify_grid_path(full_n)

            # 3. Exact shapely validation of BOTH rails against ALL board obstacles AND against each other!
            segs_p = [(full_p[k][0], full_p[k][1], full_p[k + 1][0], full_p[k + 1][1]) for k in range(len(full_p) - 1) if math.hypot(full_p[k + 1][0] - full_p[k][0], full_p[k + 1][1] - full_p[k][1]) >= 1e-4]
            segs_n = [(full_n[k][0], full_n[k][1], full_n[k + 1][0], full_n[k + 1][1]) for k in range(len(full_n) - 1) if math.hypot(full_n[k + 1][0] - full_n[k][0], full_n[k + 1][1] - full_n[k][1]) >= 1e-4]
            if not segs_p or not segs_n:
                continue

            ok_p = all(self._exact_seg_is_legal(x1, y1, x2, y2, w, tlay, net_p) for x1, y1, x2, y2 in segs_p)
            ok_n = ok_p and all(self._exact_seg_is_legal(x1, y1, x2, y2, w, tlay, net_n) for x1, y1, x2, y2 in segs_n)
            if not ok_n:
                continue

            # Pairwise P <-> N clearance check + new via-to-peer-segment clearance check!
            pair_ok = True
            for x1, y1, x2, y2 in segs_p:
                lsp = LineString([(x1, y1), (x2, y2)])
                for nx1, ny1, nx2, ny2 in segs_n:
                    if float(lsp.distance(LineString([(nx1, ny1), (nx2, ny2)]))) < w + 0.098:
                        pair_ok = False
                        break
                if not pair_ok:
                    break
                for vnx, vny in new_vias_n:
                    if float(lsp.distance(Point(vnx, vny))) < w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.098:
                        pair_ok = False
                        break
                if not pair_ok:
                    break
            if pair_ok:
                for nx1, ny1, nx2, ny2 in segs_n:
                    lsn = LineString([(nx1, ny1), (nx2, ny2)])
                    for vpx, vpy in new_vias_p:
                        if float(lsn.distance(Point(vpx, vpy))) < w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.098:
                            pair_ok = False
                            break
                    if not pair_ok:
                        break
            if not pair_ok:
                continue

            # 4. Commit symmetric vias, launch stubs, and coupled parallel trunk!
            for vpx, vpy in new_vias_p:
                self._add_via(net_p, vpx, vpy, kind="usb_diff_via")
            for vnx, vny in new_vias_n:
                self._add_via(net_n, vnx, vny, kind="usb_diff_via")
            for lay_s, x1, y1, x2, y2 in launch_segs_p:
                self._add_segment(net_p, x1, y1, x2, y2, w, lay_s, group="usb_diff_90r")
            for lay_s, x1, y1, x2, y2 in launch_segs_n:
                self._add_segment(net_n, x1, y1, x2, y2, w, lay_s, group="usb_diff_90r")
            for x1, y1, x2, y2 in segs_p:
                self._add_segment(net_p, x1, y1, x2, y2, w, tlay, group="usb_diff_90r")
            for x1, y1, x2, y2 in segs_n:
                self._add_segment(net_n, x1, y1, x2, y2, w, tlay, group="usb_diff_90r")
            return True

        return False

    def _route_diff_pair(self, net_p: str, net_n: str) -> None:
        """
        Route BOTH USB differential legs strictly together as a coupled 90 Ohm parallel pair
        (W=0.140, S=0.130, ZERO 0.10 mm segments, equal via counts, <= 0.35 mm skew via serpentine matching!).
        """
        pads_p = list(self.pads_by_net.get(net_p, []))
        pads_n = list(self.pads_by_net.get(net_n, []))
        w = self.cfg.usb_diff_w

        # Pair pads into (p, n) stations matching component ref first, then nearest partner
        used_n: Set[int] = set()
        stations: List[Tuple[BoardPad, BoardPad]] = []
        for pp in pads_p:
            best_j = None
            best_key = (2, 1e9)
            for j, npad in enumerate(pads_n):
                if j in used_n:
                    continue
                same_ref = 0 if pp.ref == npad.ref else 1
                key = (same_ref, math.hypot(pp.bx - npad.bx, pp.by - npad.by))
                if key < best_key:
                    best_key = key
                    best_j = j
            if best_j is not None:
                used_n.add(best_j)
                stations.append((pp, pads_n[best_j]))

        if len(stations) < 2:
            self._route_net_mst(net_p, width=w, group="usb_diff_90r", prefer_layers=(1, 3))
            self._route_net_mst(net_n, width=w, group="usb_diff_90r", prefer_layers=(1, 3))
            return

        # Order stations into a clean chain starting from extremal station
        cx = sum((s[0].bx + s[1].bx) / 2.0 for s in stations) / len(stations)
        cy = sum((s[0].by + s[1].by) / 2.0 for s in stations) / len(stations)
        start_i = max(range(len(stations)), key=lambda i: math.hypot((stations[i][0].bx + stations[i][1].bx) / 2.0 - cx, (stations[i][0].by + stations[i][1].by) / 2.0 - cy))
        chain = [stations[start_i]]
        rem = [stations[i] for i in range(len(stations)) if i != start_i]
        while rem:
            last = chain[-1]
            lx, ly = (last[0].bx + last[1].bx) / 2.0, (last[0].by + last[1].by) / 2.0
            nxt_i = min(range(len(rem)), key=lambda i: math.hypot((rem[i][0].bx + rem[i][1].bx) / 2.0 - lx, (rem[i][0].by + rem[i][1].by) / 2.0 - ly))
            chain.append(rem.pop(nxt_i))

        # Route each hop as a coupled parallel pair on In2.Cu / B.Cu
        for h_idx in range(len(chain) - 1):
            pA, nA = chain[h_idx]
            pB, nB = chain[h_idx + 1]
            # Handle same-component flow-through pins (e.g. USBLC6-2P6 1<->6 / 3<->4) directly on pad layer
            if pA.ref == pB.ref and pA.layer == pB.layer and math.hypot(pA.bx - pB.bx, pA.by - pB.by) <= 2.2:
                if self._exact_seg_is_legal(pA.bx, pA.by, pB.bx, pB.by, w, pA.layer, net_p) and self._exact_seg_is_legal(nA.bx, nA.by, nB.bx, nB.by, w, nA.layer, net_n):
                    self._add_segment(net_p, pA.bx, pA.by, pB.bx, pB.by, w, pA.layer, group="usb_diff_90r")
                    self._add_segment(net_n, nA.bx, nA.by, nB.bx, nB.by, w, nA.layer, group="usb_diff_90r")
                    continue
            ok_hop = self._route_coupled_hop(net_p, pA, pB, net_n, nA, nB)
            if not ok_hop:
                # Strict-width fallback on In2.Cu / B.Cu (ZERO 0.10 mm neckdown!)
                pref = (3, 1) if (pA.layer == "B.Cu" and pB.layer == "B.Cu") else (1, 3)
                self._route_two_pads_safe(net_p, pA, pB, width=w, group="usb_diff_90r", prefer_layers=pref)
                self._route_two_pads_safe(net_n, nA, nB, width=w, group="usb_diff_90r", prefer_layers=pref)

        # Ensure any remaining unpaired pads are connected at exact usb_diff_w
        if len(self._connected_components_for_net(net_p)) > 1:
            self._route_net_mst(net_p, width=w, group="usb_diff_90r", prefer_layers=(1, 3))
        if len(self._connected_components_for_net(net_n)) > 1:
            self._route_net_mst(net_n, width=w, group="usb_diff_90r", prefer_layers=(1, 3))

        # Iterative serpentine/trombone length-matching targeting <= 0.15 mm (strictly <= 0.35 mm!)
        for _ in range(10):
            lp = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_p, []))
            ln = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_n, []))
            delta = abs(lp - ln)
            if delta <= 0.12:
                break
            short_net, peer_net = (net_p, net_n) if lp < ln else (net_n, net_p)
            if not self._try_serpentine_length_match(short_net, peer_net, delta):
                break
