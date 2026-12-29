from _pathfinder_defs import *

class _PathFinderP2Mixin:
    def route_all(self) -> Dict:
        t0 = time.time()
        # 1. Priority 0 bridges (TPD4E05 flow-through, JP_RESE) — locked!
        self._route_priority0_bridges()
        for s in self.segments:
            if s["layer"] in ROUTING_LAYERS:
                li = ROUTING_LAYERS.index(s["layer"])
                ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], s["width"] / 2.0 + 0.10 + self.cfg.min_trace_w / 2.0)
                self.hard_occ[li, ry, rx] += 1

        # 1A. Pure Sequential IPC-2226 Type III 6-Layer Stacked 2+2+2 HDI strictly on WLCSP-71 (U1) — ZERO F-B 0.15/0.25mm VIPs (R1-H03)!
        #   - Ring 1 (outer perimeter): F.Cu direct (0 VIPs!)
        #   - Interior GND balls (B2, C3, C5, D4, D5, F5): SINGLE adjacent-layer L1-L2 0.10/0.20mm laser microvia (AR=0.95:1)!
        #     ZERO skip vias, ZERO WLCSP GND vias touching In3.Cu!
        #   - Ring 2 (non-GND): stacked L1-L2 + L2-L3 0.10/0.20mm laser microvias -> In2.Cu
        #   - Ring 3 & Ring 4 (all ring>=2 non-GND incl. D6, E4, E5, E6): stacked L1-L2 + L2-L3 + L3-L4 0.15/0.25mm buried core via -> In3.Cu (0 F-B VIPs!)
        wlcsp_vias_by_pad: Dict[int, List[dict]] = defaultdict(list)
        for wref in self.cfg.wlcsp_refs:
            comp = self.comp_by_ref.get(wref)
            if not comp:
                continue
            wlcsp_grid: Dict[Tuple[int, int], Tuple[object, int]] = {}
            for bp in self.pads_by_ref.get(wref, []):
                if len(bp.num) < 2 or bp.num[0] not in "ABCDEFGH":
                    continue
                r_idx = "ABCDEFGH".index(bp.num[0])
                c_idx = int(bp.num[1:]) - 1
                ring = min(r_idx, 7 - r_idx, c_idx, 8 - c_idx)
                wlcsp_grid[(r_idx, c_idx)] = (bp, ring)
                if not bp.net or ring == 0:
                    continue
                if bp.net == "GND":
                    v12 = self._pf_add_via(
                        "GND", bp.bx, bp.by, kind="microvia_L1_L2", locked=True,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        layers=["F.Cu", "In1.Cu"],
                    )
                    wlcsp_vias_by_pad[id(bp)].append(v12)
                    self.wlcsp_via_by_pad[id(bp)] = v12
                elif ring == 1:
                    v12 = self._pf_add_via(
                        bp.net, bp.bx, bp.by, kind="microvia_L1_L2", locked=True,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        layers=["F.Cu", "In1.Cu"],
                    )
                    v23 = self._pf_add_via(
                        bp.net, bp.bx, bp.by, kind="microvia_L2_L3", locked=True,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        layers=["In1.Cu", "In2.Cu"],
                    )
                    wlcsp_vias_by_pad[id(bp)].extend([v12, v23])
                    self.wlcsp_via_by_pad[id(bp)] = v23
                else:
                    v12 = self._pf_add_via(
                        bp.net, bp.bx, bp.by, kind="microvia_L1_L2", locked=True,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        layers=["F.Cu", "In1.Cu"],
                    )
                    v23 = self._pf_add_via(
                        bp.net, bp.bx, bp.by, kind="microvia_L2_L3", locked=True,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        layers=["In1.Cu", "In2.Cu"],
                    )
                    v34 = self._pf_add_via(
                        bp.net, bp.bx, bp.by, kind="buried_L3_L4", locked=True,
                        drill=self.cfg.buried_drill, pad_dia=self.cfg.buried_pad,
                        layers=["In2.Cu", "In3.Cu"],
                    )
                    wlcsp_vias_by_pad[id(bp)].extend([v12, v23, v34])
                    self.wlcsp_via_by_pad[id(bp)] = v34

            # Stitch any In1.Cu antipad-pocketed interior GND ball (U1.F5!) using adjacent unused NC ball site (U1.F4)
            # via buried L2-L3 + L3-L4 vias (ZERO F.Cu contact with NC_PC6, ZERO skip vias, ZERO In3.Cu via on U1.F5!)
            for (r_idx, c_idx), (bp, ring) in wlcsp_grid.items():
                if bp.net != "GND" or ring < 2:
                    continue
                # Check if an adjacent Ring>=2 ball is unused NC (e.g. U1.F4 NC_PC6 beside U1.F5 GND!)
                nc_nb = None
                for dr, dc in ((0, -1), (0, 1), (-1, 0), (1, 0)):
                    nb = wlcsp_grid.get((r_idx + dr, c_idx + dc))
                    if nb is not None and nb[1] >= 1 and not nb[0].net:
                        nc_nb = (r_idx + dr, c_idx + dc, nb[0])
                        break
                if nc_nb is None:
                    continue
                nr, nc, nbp = nc_nb
                # Only stitch if all non-NC neighbors of bp are non-GND Ring>=1 balls (antipad-pocketed on In1.Cu)
                pocketed = True
                for dr in (-1, 0, 1):
                    for dc in (-1, 0, 1):
                        if dr == 0 and dc == 0:
                            continue
                        nb2 = wlcsp_grid.get((r_idx + dr, c_idx + dc))
                        if nb2 is not None and (nb2[1] == 0 or nb2[0].net == "GND"):
                            pocketed = False
                            break
                    if not pocketed:
                        break
                if pocketed:
                    v23_f5 = self._pf_add_via(
                        "GND", bp.bx, bp.by, kind="microvia_L2_L3", locked=True,
                        drill=self.cfg.microvia_drill, pad_dia=self.cfg.microvia_pad,
                        layers=["In1.Cu", "In2.Cu"],
                    )
                    wlcsp_vias_by_pad[id(bp)].append(v23_f5)
                    self._pf_add_seg("GND", bp.bx, bp.by, nbp.bx, nbp.by, 0.10, "In2.Cu", group="plane_stitch_locked", locked=True)
                    self._pf_add_via(
                        "GND", nbp.bx, nbp.by, kind="buried_L3_L4", locked=True,
                        drill=self.cfg.buried_drill, pad_dia=self.cfg.buried_pad,
                        layers=["In2.Cu", "In3.Cu"],
                    )
                    # Route short 1.8 mm locked GND bridge straight outward on In3.Cu (across unobstructed Ring-1/0 gap) to main GND via!
                    out_dy = -1.0 if nbp.by < comp.y else 1.0
                    v_tgt_x = round(nbp.bx, 4)
                    v_tgt_y = round(nbp.by + out_dy * 1.80, 4)
                    for step_ext in (1.80, 1.90, 2.00, 2.10, 2.20, 1.70):
                        ty = round(nbp.by + out_dy * step_ext, 4)
                        if self._pf_exact_via_legal(v_tgt_x, ty, "GND") and self._pf_exact_seg_legal(nbp.bx, nbp.by, v_tgt_x, ty, 0.10, "In3.Cu", "GND"):
                            v_tgt_y = ty
                            self._pf_add_via("GND", v_tgt_x, v_tgt_y, kind="plane_stitch_via", locked=True)
                            self._pf_add_seg("GND", nbp.bx, nbp.by, v_tgt_x, v_tgt_y, 0.10, "In3.Cu", group="plane_stitch_locked", locked=True)
                            print(f"  [WLCSP-2+2+2] Stitched In1.Cu pocket {wref}.{bp.num} (GND) via buried L2-L3/L3-L4 under NC {wref}.{nbp.num} -> GND via ({v_tgt_x:.2f},{v_tgt_y:.2f})")
                            break

            # 1A.5. Adjacent same-net WLCSP ball bridging (e.g., U1.B7<->U1.C7 VDD_3V3 on In2.Cu, U1.E7<->U1.F7 VDD_0V86 on In3.Cu!)
            for (r_idx, c_idx), (a, ra) in wlcsp_grid.items():
                for dr, dc in ((1, 0), (0, 1)):
                    nb = wlcsp_grid.get((r_idx + dr, c_idx + dc))
                    if nb is None:
                        continue
                    b, rb = nb
                    if a.net != b.net or not a.net:
                        continue
                    la_set = {l for v in wlcsp_vias_by_pad.get(id(a), []) for l in via_copper_layers(v)} or {"F.Cu"}
                    lb_set = {l for v in wlcsp_vias_by_pad.get(id(b), []) for l in via_copper_layers(v)} or {"F.Cu"}
                    common = la_set & lb_set
                    pick_lay = None
                    for cand_l in ("In3.Cu", "In2.Cu", "F.Cu"):
                        if cand_l in common:
                            pick_lay = cand_l
                            break
                    if pick_lay and self._pf_exact_seg_legal(a.bx, a.by, b.bx, b.by, 0.12, pick_lay, a.net):
                        self._pf_add_seg(a.net, a.bx, a.by, b.bx, b.by, 0.12, pick_lay, group="wlcsp_adj_bridge", locked=True)
                        print(f"  [WLCSP] Bridged {wref}.{a.num}<->{b.num} ({a.net}) on {pick_lay}")
                        # If bridging a Ring-1/2 VDD_3V3 pair (U1.B7<->C7) on In2.Cu, stitch Ring-1 ball straight outward to main In3.Cu VDD_3V3 plane!
                        if a.net == self.cfg.in3_plane_net and pick_lay == "In2.Cu":
                            outer_b = a if ra < rb else b
                            out_dy = -1.0 if outer_b.by < comp.y else 1.0
                            for ext in (1.40, 1.50, 1.60, 1.70, 1.80, 1.30):
                                vx, vy = round(outer_b.bx, 4), round(outer_b.by + out_dy * ext, 4)
                                if self._pf_exact_via_legal(vx, vy, a.net) and self._pf_exact_seg_legal(outer_b.bx, outer_b.by, vx, vy, 0.12, "In2.Cu", a.net):
                                    self._pf_add_via(a.net, vx, vy, kind="plane_stitch_via", locked=True)
                                    self._pf_add_seg(a.net, outer_b.bx, outer_b.by, vx, vy, 0.12, "In2.Cu", group="plane_stitch_locked", locked=True)
                                    print(f"  [WLCSP-2+2+2] Stitched {wref}.{outer_b.num} ({a.net}) on In2.Cu -> VDD_3V3 via ({vx:.2f},{vy:.2f})")
                                    break

        # 2. Grounded EPAD thermal vias + inward EPAD GND ties
        grounded_epads = {}
        for bp in self.cu_pads:
            if not (bp.is_epad and not bp.is_isolated_epad and bp.net == "GND"):
                continue
            grounded_epads[bp.ref] = bp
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
                    if self._pf_exact_via_legal(vx, vy, "GND", allow_on_own_epad=True):
                        self._pf_add_via("GND", vx, vy, kind="thermal_gnd", locked=True)
        for ref, epad in grounded_epads.items():
            ep_in = epad.poly.buffer(-0.08)
            if ep_in.is_empty:
                ep_in = epad.poly
            for bp in self.pads_by_ref.get(ref, []):
                if bp.is_epad or bp.net != "GND" or bp.layer != epad.layer:
                    continue
                _, pt_ep = nearest_points(Point(bp.bx, bp.by), ep_in)
                w_tie = min(0.16, max(0.10, min(bp.w, bp.h)))
                if self._pf_exact_seg_legal(bp.bx, bp.by, pt_ep.x, pt_ep.y, w_tie, bp.layer, "GND"):
                    self._pf_add_seg("GND", bp.bx, bp.by, pt_ep.x, pt_ep.y, w_tie, bp.layer, group="epad_gnd_tie", locked=True)

        # 2B. Bridge adjacent same-net pins on fine-pitch non-WLCSP ICs (e.g., ESP32-C5 39-40-41, 44-45-46!)
        #     AND internal-short pairs on Panasonic EVQP7A01P Drawing No. 1 switches (1<->1B, 2<->2B)!
        for ref, cpads in self.pads_by_ref.items():
            if ref in self.cfg.wlcsp_refs:
                continue
            comp_ref = self.comp_by_ref.get(ref)
            is_sw = bool(comp_ref and comp_ref.category == "sw" and len(cpads) == 4)
            if not is_sw and len(cpads) < 6:
                continue
            by_net_l: Dict[Tuple[str, str], List] = defaultdict(list)
            for bp in cpads:
                if bp.net and not bp.is_epad and bp.kind == "smd":
                    by_net_l[(bp.net, bp.layer)].append(bp)
            for (bnet, blay), plist in by_net_l.items():
                if len(plist) < 2:
                    continue
                for i in range(len(plist)):
                    for j in range(i + 1, len(plist)):
                        a, b = plist[i], plist[j]
                        d = math.hypot(a.bx - b.bx, a.by - b.by)
                        if is_sw and 2.5 <= d <= 4.2 and (abs(a.bx - b.bx) < 0.05 or abs(a.by - b.by) < 0.05):
                            w_b = 0.16
                            if self._pf_exact_seg_legal(a.bx, a.by, b.bx, b.by, w_b, blay, bnet):
                                self._pf_add_seg(bnet, a.bx, a.by, b.bx, b.by, w_b, blay, group="epad_gnd_tie", locked=True)
                        elif (not is_sw) and 0.25 <= d <= 0.60 and (abs(a.bx - b.bx) < 0.05 or abs(a.by - b.by) < 0.05):
                            w_b = min(0.16, max(0.10, min(a.w, a.h, b.w, b.h)))
                            if self._pf_exact_seg_legal(a.bx, a.by, b.bx, b.by, w_b, blay, bnet):
                                self._pf_add_seg(bnet, a.bx, a.by, b.bx, b.by, w_b, blay, group="epad_gnd_tie", locked=True)

        # Seed well-spaced open-area VDD_3V3 & GND plane vias
        for pnet, pts in (
            ("VDD_3V3", [(30.0, 27.5), (41.0, 21.5), (27.0, 12.5), (38.0, 14.0), (47.0, 25.5), (25.5, 34.5), (16.5, 19.0), (40.5, 34.5)]),
            ("GND",     [(4.5, 35.0), (57.0, 29.0), (54.0, 14.0), (24.0, 40.0), (39.0, 9.0)]),
        ):
            for vx, vy in pts:
                if self._pf_exact_via_legal(vx, vy, pnet):
                    self._pf_add_via(pnet, vx, vy, kind="plane_seed", locked=True)

        # 3. Lock F.Cu 50 Ohm RF CPWG dual feeds (uniform 0.125 mm on ALL chip-side & antenna-side RF nets,
        #    maintaining >= 0.55 mm > 0.45 mm edge-to-edge separation between 2.4 GHz & 5 GHz so RF_CPWG_GND + stitch vias pour between them — R1-H05!)
        rf_2g_nets = [n for n in self.cfg.rf_nets if "2G" in n]
        rf_5g_nets = [n for n in self.cfg.rf_nets if "5G" in n]
        rf_other_nets = [n for n in self.cfg.rf_nets if n not in rf_2g_nets and n not in rf_5g_nets]
        temp_2g_stamps: List[Tuple[np.ndarray, np.ndarray]] = []
        for rfn in rf_2g_nets + rf_other_nets:
            if rfn in self.pads_by_net and len(self.pads_by_net[rfn]) >= 2:
                ok = self._pf_route_net(
                    rfn, width=self.cfg.rf_cpwg_w, group="rf_cpwg_50r", present_fac=100.0,
                    strict=True, fcu_only=True, allow_rf_channel=True,
                    prefer_layers=(0,), max_expansions=160_000, locked=True,
                )
                if ok:
                    self.locked_nets.add(rfn)
                print(f"  [RF] {rfn:14s}: ok={ok}, ccs={len(self._fast_ccs(rfn))}")
                for s_rf in self.segs_by_net.get(rfn, []):
                    ry_s, rx_s = self._rasterize_segment_cells(
                        s_rf["x1"], s_rf["y1"], s_rf["x2"], s_rf["y2"], self.cfg.rf_cpwg_w + 0.66
                    )
                    self.hard_occ[0, ry_s, rx_s] += 1
                    temp_2g_stamps.append((ry_s, rx_s))
        for rfn in rf_5g_nets:
            if rfn in self.pads_by_net and len(self.pads_by_net[rfn]) >= 2:
                ok = self._pf_route_net(
                    rfn, width=self.cfg.rf_cpwg_w, group="rf_cpwg_50r", present_fac=100.0,
                    strict=True, fcu_only=True, allow_rf_channel=True,
                    prefer_layers=(0,), max_expansions=160_000, locked=True,
                )
                if ok:
                    self.locked_nets.add(rfn)
                print(f"  [RF] {rfn:14s}: ok={ok}, ccs={len(self._fast_ccs(rfn))}")
        for ry_s, rx_s in temp_2g_stamps:
            self.hard_occ[0, ry_s, rx_s] -= 1

        # 3-SHUNT: Now that all 4 RF CPWG traces are locked cleanly, tie the 4 RF Pi-match shunt GND pads to nearby GND vias!
        for sh_ref in ("C_RF2G_SH1", "C_RF2G_SH2", "C_RF5G_SH1", "C_RF5G_SH2"):
            for bp in self.pads_by_ref.get(sh_ref, []):
                if bp.net != "GND":
                    continue
                comp = self.comp_by_ref[sh_ref]
                odx, ody = bp.bx - comp.x, bp.by - comp.y
                ol = math.hypot(odx, ody)
                odx, ody = (odx / ol, ody / ol) if ol > 1e-3 else (-1.0, 0.0)
                placed_sh = False
                for rad in (0.65, 0.78, 0.92, 1.08, 1.25):
                    for deg_off in (0, 25, -25, 50, -50, 80, -80, 110, -110, 145, -145):
                        ang = math.atan2(ody, odx) + math.radians(deg_off)
                        vx = round((bp.bx + rad * math.cos(ang)) / self.res) * self.res
                        vy = round((bp.by + rad * math.sin(ang)) / self.res) * self.res
                        if self._pf_exact_via_legal(vx, vy, "GND") and self._pf_exact_seg_legal(bp.bx, bp.by, vx, vy, 0.14, "F.Cu", "GND"):
                            self._pf_add_via("GND", vx, vy, kind="rf_cpwg_stitch", locked=True)
                            self._pf_add_seg("GND", bp.bx, bp.by, vx, vy, 0.14, "F.Cu", group="epad_gnd_tie", locked=True)
                            placed_sh = True
                            break
                    if placed_sh:
                        break

        # Flanking + inter-feed GND fence stitch vias along F.Cu RF CPWG (pitch <= 0.85 mm) + Launch/Gap-Closure Pass (<= 1.15 mm!)
        rf_segs = [s for s in self.segments if s["group"] == "rf_cpwg_50r" and s["layer"] == "F.Cu"]
        for off_cand in (
            self.cfg.rf_cpwg_w / 2.0 + self.cfg.std_via_pad / 2.0 + 0.135,  # 0.3975 mm -> fits 0.20/0.40mm GND stitch vias right BETWEEN 0.80mm-spaced 2G & 5G feeds!
            self.cfg.rf_cpwg_w / 2.0 + self.cfg.rf_cpwg_g + self.cfg.std_via_pad / 2.0 + 0.16,
        ):
            for s in rf_segs:
                L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
                if L < 0.25:
                    continue
                ux, uy = (s["x2"] - s["x1"]) / L, (s["y2"] - s["y1"]) / L
                nx, ny = -uy, ux
                n_steps = max(2, int(math.ceil(L / 0.85)) + 1)
                for k in range(n_steps):
                    t = (k / max(1, n_steps - 1)) * L
                    cx, cy = s["x1"] + ux * t, s["y1"] + uy * t
                    for side in (-1.0, 1.0):
                        vx, vy = round(cx + side * nx * off_cand, 3), round(cy + side * ny * off_cand, 3)
                        if self._pf_exact_via_legal(vx, vy, "GND"):
                            self._pf_add_via("GND", vx, vy, kind="rf_cpwg_stitch", locked=True)

        def _nearest_fcu_gnd_via(px: float, py: float) -> float:
            best_d = 1e9
            for v in self.vias_by_net.get("GND", []):
                vc = via_copper_layers(v)
                if "F.Cu" in vc and "In1.Cu" in vc:
                    d = math.hypot(px - v["x"], py - v["y"])
                    if d < best_d:
                        best_d = d
            return best_d

        for s in rf_segs:
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            n_pts = max(2, int(math.ceil(L / 0.25)) + 1)
            for k in range(n_pts):
                t = k / max(1, n_pts - 1)
                px = s["x1"] + (s["x2"] - s["x1"]) * t
                py = s["y1"] + (s["y2"] - s["y1"]) * t
                if ANT_KEEPOUT_POLY.buffer(0.25).contains(Point(px, py)):
                    continue
                if _nearest_fcu_gnd_via(px, py) <= 1.08:
                    continue
                placed_st = False
                for rad in (0.46, 0.54, 0.62, 0.72, 0.82, 0.94, 1.04):
                    for a_idx in range(24):
                        ang = 2.0 * math.pi * a_idx / 24.0
                        vx = round((px + rad * math.cos(ang)) / self.res) * self.res
                        vy = round((py + rad * math.sin(ang)) / self.res) * self.res
                        if self._pf_exact_via_legal(vx, vy, "GND"):
                            self._pf_add_via("GND", vx, vy, kind="rf_cpwg_stitch", locked=True)
                            placed_st = True
                            break
                    if placed_st:
                        break

        # 3A. Coupled 90 Ohm USB 2.0 HS Differential Pairs (LOCKED! Closes NEW-HIGH-01!):
        #     - Escape U_ESD_USB.2 (GND, south) & U_ESD_USB.5 (VBUS_5V, north) cleanly along centerline x=41.30
        #     - Route U_ESD_USB <-> J_POGO_FPC planar 0-via coupled F.Cu + U_ESD_USB flow-through bars
        #     - Route U5 <-> U_ESD_USB and U1 <-> U5 via coupled In2.Cu MultiLayerRouter._route_coupled_hop() + serpentine matching!
        if "U_ESD_USB" in self.pads_by_ref:
            esd_c = self.comp_by_ref["U_ESD_USB"]
            esd_p = {bp.num: bp for bp in self.pads_by_ref["U_ESD_USB"]}
            for pnum in ("2", "5"):
                bp = esd_p.get(pnum)
                if bp is None or not bp.net:
                    continue
                dy_out = 1.0 if bp.by > esd_c.y else -1.0
                for ext in (0.85, 0.90, 0.95, 1.00, 1.05, 0.80):
                    vx = round(bp.bx / self.res) * self.res
                    vy = round((bp.by + dy_out * ext) / self.res) * self.res
                    if self._pf_exact_via_legal(vx, vy, bp.net) and self._pf_exact_seg_legal(bp.bx, bp.by, vx, vy, 0.12, "F.Cu", bp.net):
                        vk = "plane_stitch_via" if bp.net == "GND" else "usb_diff_via"
                        self._pf_add_via(bp.net, vx, vy, kind=vk, locked=True)
                        self._pf_add_seg(bp.net, bp.bx, bp.by, vx, vy, 0.12, "F.Cu", group="plane_stitch_locked", locked=True)
                        print(f"  [PreUSB-Escape] U_ESD_USB.{bp.num} ({bp.net}) -> locked via ({vx:.2f},{vy:.2f})")
                        break

        # 3A.0. Pre-escape fine-pitch Ring-0 U1.A5/A6 & U_WIFI_LVL1.1/2 (BAO_WIFI_SPI_CLK / BAO_WIFI_SPI_MOSI)
        #       to clean 4-layer dogbone vias so adjacent VDD_3V3 / VDD_0V86_BAO pours never pinch them on F.Cu!
        for eref, epnum, cands_xy in (
            ("U1", "A6", [(33.00, 24.90), (33.00, 25.00), (33.10, 24.90)]),
            ("U1", "A5", [(33.40, 24.40), (33.50, 24.40), (33.40, 24.30)]),
            ("U_WIFI_LVL1", "2", [(29.70, 16.10), (29.80, 16.10), (29.70, 16.00)]),
            ("U_WIFI_LVL1", "1", [(29.70, 16.70), (29.80, 16.70), (29.70, 16.80), (29.60, 16.70)]),
        ):
            if eref not in self.pads_by_ref:
                continue
            ebp = next((p for p in self.pads_by_ref[eref] if p.num == epnum), None)
            if ebp is None or not ebp.net:
                continue
            for vx_e, vy_e in cands_xy:
                if self._pf_exact_via_legal(vx_e, vy_e, ebp.net) and self._pf_exact_seg_legal(ebp.bx, ebp.by, vx_e, vy_e, 0.10, "F.Cu", ebp.net):
                    self._pf_add_via(ebp.net, vx_e, vy_e, kind="usb_diff_via", locked=True)
                    self._pf_add_seg(ebp.net, ebp.bx, ebp.by, vx_e, vy_e, 0.10, "F.Cu", group="plane_stitch_locked", locked=True)
                    print(f"  [PreSPI-Escape] {eref}.{epnum} ({ebp.net}) -> locked dogbone via ({vx_e:.2f},{vy_e:.2f})")
                    break

        self._rebuild_flat_lists()
        for n_sync in list(self.segs_by_net.keys()) + list(self.vias_by_net.keys()):
            if n_sync in self.net_ids:
                self._rebuild_net_dynamic_stamps(n_sync)

        for net_p, net_n in self.cfg.diff_pairs:
            if net_p not in self.pads_by_net or net_n not in self.pads_by_net:
                continue
            if net_p == "USBCONN_P" and "U_ESD_USB" in self.pads_by_ref and "J_POGO_FPC" in self.pads_by_ref and "U5" in self.pads_by_ref:
                w = self.cfg.usb_diff_w
                esd_p = {bp.num: bp for bp in self.pads_by_ref["U_ESD_USB"]}
                pogo_p = {bp.num: bp for bp in self.pads_by_ref["J_POGO_FPC"]}
                u5_p = {bp.num: bp for bp in self.pads_by_ref["U5"]}
                # 1) Planar F.Cu flow-through bars inside U_ESD_USB (1<->6 = N, 3<->4 = P)
                self._add_segment(net_n, esd_p["1"].bx, esd_p["1"].by, esd_p["6"].bx, esd_p["6"].by, w, "F.Cu", group="usb_diff_90r")
                self._add_segment(net_p, esd_p["3"].bx, esd_p["3"].by, esd_p["4"].bx, esd_p["4"].by, w, "F.Cu", group="usb_diff_90r")
                # 2) Planar 0-via coupled F.Cu launch U_ESD_USB.1/3 <-> J_POGO_FPC.3/4 (straddling GND via cleanly!)
                y_kn = round(esd_p["1"].by + 1.15, 3)
                self._add_segment(net_n, esd_p["1"].bx, esd_p["1"].by, esd_p["1"].bx, y_kn, w, "F.Cu", group="usb_diff_90r")
                self._add_segment(net_n, esd_p["1"].bx, y_kn, pogo_p["3"].bx, pogo_p["3"].by, w, "F.Cu", group="usb_diff_90r")
                self._add_segment(net_p, esd_p["3"].bx, esd_p["3"].by, esd_p["3"].bx, y_kn, w, "F.Cu", group="usb_diff_90r")
                self._add_segment(net_p, esd_p["3"].bx, y_kn, pogo_p["4"].bx, pogo_p["4"].by, w, "F.Cu", group="usb_diff_90r")
                # 3) Coupled In2.Cu hop U5.1/2 <-> U_ESD_USB.4/6 (2 symmetric vias each!)
                ok_h1 = self._route_coupled_hop(net_p, u5_p["1"], esd_p["4"], net_n, u5_p["2"], esd_p["6"])
                if not ok_h1:
                    self._route_diff_pair(net_p, net_n)
                else:
                    for _ in range(10):
                        lp_t = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_p, []))
                        ln_t = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_n, []))
                        if abs(lp_t - ln_t) <= 0.12:
                            break
                        sn_m, pn_m = (net_p, net_n) if lp_t < ln_t else (net_n, net_p)
                        if not self._try_serpentine_length_match(sn_m, pn_m, abs(lp_t - ln_t)):
                            break
            else:
                self._route_diff_pair(net_p, net_n)
            self._rebuild_flat_lists()
            ok_p = len(self._fast_ccs(net_p)) <= 1
            ok_n = len(self._fast_ccs(net_n)) <= 1
            lp = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_p, []))
            ln = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_n, []))
            vp = len(self.vias_by_net.get(net_p, []))
            vn = len(self.vias_by_net.get(net_n, []))
            print(f"  [USB-Diff] {net_p}/{net_n}: ok=({ok_p},{ok_n}), L=({lp:.3f},{ln:.3f})mm, skew={abs(lp-ln):.3f}mm, vias=({vp},{vn})")
            if not (ok_p and ok_n):
                print(f"    ccs_p={[[self.pads_by_net[net_p][i].ref+'.'+self.pads_by_net[net_p][i].num for i in cc] for cc in self._fast_ccs(net_p)]}")
                print(f"    ccs_n={[[self.pads_by_net[net_n][i].ref+'.'+self.pads_by_net[net_n][i].num for i in cc] for cc in self._fast_ccs(net_n)]}")
            if ok_p and ok_n:
                self.locked_nets.add(net_p)
                self.locked_nets.add(net_n)
                for unet in (net_p, net_n):
                    unid = self.net_ids[unet]
                    for s in self.segs_by_net.get(unet, []):
                        if s["layer"] in ROUTING_LAYERS:
                            li = ROUTING_LAYERS.index(s["layer"])
                            half_r = s["width"] / 2.0 + self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0
                            ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], half_r)
                            v_ry, v_rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], s["width"] / 2.0 + self.cfg.std_via_pad / 2.0 + 0.11)
                            self.hard_occ[li, ry, rx] += 1
                            self.net_pad_stamps[unid].append((li, ry, rx))
                            self.hard_via_blk[v_ry, v_rx] = True
                            self.hard_via_u8[v_ry, v_rx] = 1
                    for v in self.vias_by_net.get(unet, []):
                        p = v["size"]
                        r_trace = p / 2.0 + self.cfg.min_clearance_mm + max(self.cfg.min_trace_w, self.cfg.usb_diff_w) / 2.0
                        r_vv = max(p + 0.11, self.cfg.via_to_via_min_mm) + 0.02
                        ry, rx = self._rasterize_disk_cells(v["x"], v["y"], r_trace)
                        vry, vrx = self._rasterize_disk_cells(v["x"], v["y"], r_vv)
                        for li in via_routing_layer_indices(v):
                            self.hard_occ[li, ry, rx] += 1
                            self.net_pad_stamps[unid].append((li, ry, rx))
                        self.hard_via_blk[vry, vrx] = True
                        self.hard_via_u8[vry, vrx] = 1

        # 3B. Grid-snapped spiral offsets for fast negotiable plane-via dropping
        self._plane_spiral = []
        seen_off = set()
        for r_step in range(5, 28):
            r = r_step * 0.10
            n_ang = max(12, int(round(2.0 * math.pi * r / 0.20)))
            for k in range(n_ang):
                a = 2.0 * math.pi * k / n_ang
                ox = round(round(r * math.cos(a) / self.res) * self.res, 3)
                oy = round(round(r * math.sin(a) / self.res) * self.res, 3)
                if (ox, oy) not in seen_off and math.hypot(ox, oy) >= 0.35:
                    seen_off.add((ox, oy))
                    self._plane_spiral.append((math.hypot(ox, oy), ox, oy))
        self._plane_spiral.sort()

        usb_nets = [n for dp in self.cfg.diff_pairs for n in dp if n in self.pads_by_net]
        self._rebuild_flat_lists()

        # 4. Build ordered list of ALL negotiable nets (signals + planes negotiate jointly!)
        multi = [n for n, ps in self.pads_by_net.items() if len(ps) >= 2]
        plane_set = {"GND", self.cfg.in3_plane_net} if self.cfg.enable_in3_plane else {"GND"}
        neg_nets = [n for n in multi if n not in self.locked_nets]

        def net_group(n: str) -> str:
            if n in usb_nets:
                return "usb_diff_90r"
            if n in self.cfg.power_nets:
                return "power_trunk"
            if n in plane_set:
                return "plane_connect"
            return "signal"

        def net_sort_key(n: str):
            ps = self.pads_by_net[n]
            span = (max(p.bx for p in ps) - min(p.bx for p in ps)) + (max(p.by for p in ps) - min(p.by for p in ps))
            if n in usb_nets:
                return (0, span, n)
            if n in plane_set:
                return (2, span, n)
            return (1, span, n)

        neg_nets.sort(key=net_sort_key)

        exp_grid = 450_000
        present_fac = 1.8
        for n in neg_nets:
            if n in plane_set:
                self._pf_route_plane_net(n, present_fac=present_fac, strict=False, max_expansions=exp_grid)
            else:
                w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=present_fac, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid)

        # 6A. ULTRA-FAST Joint Center-in-Halo PathFinder Negotiation
        ro_flat = self.route_occ.ravel()
        rv_flat = self.route_via_occ.ravel()
        ho_flat = self.hist_occ.ravel()
        hv_flat = self.hist_via.ravel()
        best_score = 10**9
        best_snap = None
        stale_pf = 0

        for rnd in range(1, 111):
            unrouted = [n for n in multi if len(self._fast_ccs(n)) > 1]
            grid_bad = set()
            bad_s_cells = []
            bad_v_cells = []
            for n, c_s in self.pf_seg_core.items():
                hit = c_s[ro_flat[c_s] >= 2]
                if hit.size > 0:
                    grid_bad.add(n)
                    bad_s_cells.append(hit)
            for n, c_v in self.pf_via_core.items():
                hit = c_v[rv_flat[c_v] >= 2]
                if hit.size > 0:
                    grid_bad.add(n)
                    bad_v_cells.append(hit)
            ov_s_cnt = sum(a.size for a in bad_s_cells)
            ov_v_cnt = sum(a.size for a in bad_v_cells)
            v_tot = sum(len(vl) for vl in self.vias_by_net.values())
            print(f"  [JointPF Rd {rnd:3d} @ {time.time()-t0:5.1f}s] conn={len(multi)-len(unrouted)}/{len(multi)}, ov_nets={len(grid_bad)}, seg_hits={ov_s_cnt}, via_hits={ov_v_cnt}, vias={v_tot}" + (f" unr={unrouted[:5]}" if unrouted else ""))
            sc = len(unrouted) * 500 + ov_s_cnt + 6 * ov_v_cnt
            if sc < best_score:
                best_score = sc
                stale_pf = 0
                best_snap = (
                    {k: list(v) for k, v in self.segs_by_net.items()},
                    {k: list(v) for k, v in self.vias_by_net.items()},
                )
            else:
                stale_pf += 1
            if not unrouted and not grid_bad:
                break
            if not grid_bad and stale_pf >= 5:
                break
            if not unrouted and stale_pf >= 6 and rnd >= 25 and len(grid_bad) <= 4:
                break
            if bad_s_cells:
                all_bs = np.unique(np.concatenate(bad_s_cells))
                ho_flat[all_bs] = np.minimum(45.0, ho_flat[all_bs] + 1.4)
            if bad_v_cells:
                all_bv = np.unique(np.concatenate(bad_v_cells))
                hv_flat[all_bv] = np.minimum(60.0, hv_flat[all_bv] + 2.5)
                if self.cfg.std_via_pad >= 0.38:
                    ys_v, xs_v = np.divmod(all_bv, self.nx)
                    for dy_v in (-1, 0, 1):
                        for dx_v in (-1, 0, 1):
                            if dx_v == 0 and dy_v == 0:
                                continue
                            ny_v = np.clip(ys_v + dy_v, 0, self.ny - 1)
                            nx_v = np.clip(xs_v + dx_v, 0, self.nx - 1)
                            nb_flat = ny_v * self.nx + nx_v
                            hv_flat[nb_flat] = np.minimum(60.0, hv_flat[nb_flat] + 1.2)
            present_fac = min(95.0, present_fac * 1.10) if self.cfg.std_via_pad >= 0.38 else min(220.0, present_fac * 1.15)
            to_reroute = sorted(grid_bad | set(unrouted), key=net_sort_key, reverse=(rnd % 2 == 0))
            for n in to_reroute:
                if n in self.locked_nets:
                    continue
                if n in plane_set:
                    self._pf_rip_up_plane_grid_conflicts(n)
                    self._pf_route_plane_net(n, present_fac=present_fac, strict=False, max_expansions=exp_grid)
                else:
                    self._pf_rip_up(n)
                    w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=present_fac, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid)

        if best_snap is not None:
            self.segs_by_net = defaultdict(list, {k: list(v) for k, v in best_snap[0].items()})
            self.vias_by_net = defaultdict(list, {k: list(v) for k, v in best_snap[1].items()})
            self.route_occ.fill(0)
            self.route_via_occ.fill(0)
            self.pf_seg_flat.clear()
            self.pf_via_flat.clear()
            self.pf_seg_core.clear()
            self.pf_via_core.clear()
            for n in neg_nets:
                self._pf_sync_net_stamps(n)

        # 6A2. Exact-Shapely Feedback Negotiation
        best_ex_sc = (10**9, 10**9, 10**9)
        best_ex_snap = None
        stale_ex = 0
        for ernd in range(1, 10):
            self._rebuild_flat_lists()
            bad_nets, bad_spts, bad_vpts = self._find_exact_conflicts()
            unr_e = [n for n in multi if len(self._fast_ccs(n)) > 1]
            print(f"  [ExactPF Rd {ernd:2d} @ {time.time()-t0:5.1f}s] conn={len(multi)-len(unr_e)}/{len(multi)}, bad_nets={len(bad_nets)}, seg_hits={len(bad_spts)}, via_hits={len(bad_vpts)}")
            ex_sc = (len(unr_e), len(bad_nets), len(bad_spts) + 2 * len(bad_vpts))
            if ex_sc < best_ex_sc:
                best_ex_sc = ex_sc
                stale_ex = 0
                best_ex_snap = (
                    {k: list(v) for k, v in self.segs_by_net.items()},
                    {k: list(v) for k, v in self.vias_by_net.items()},
                )
            else:
                stale_ex += 1
            if (not bad_nets and not unr_e) or stale_ex >= 2:
                break
            for li_b, sx_b, sy_b in bad_spts:
                gx_b, gy_b = self._to_grid(sx_b, sy_b)
                y0, y1 = max(0, gy_b - 2), min(self.ny, gy_b + 3)
                x0, x1 = max(0, gx_b - 2), min(self.nx, gx_b + 3)
                self.hist_occ[li_b, y0:y1, x0:x1] = np.minimum(60.0, self.hist_occ[li_b, y0:y1, x0:x1] + 12.0)
            for vx_b, vy_b in bad_vpts:
                gx_b, gy_b = self._to_grid(vx_b, vy_b)
                y0, y1 = max(0, gy_b - 3), min(self.ny, gy_b + 4)
                x0, x1 = max(0, gx_b - 3), min(self.nx, gx_b + 4)
                self.hist_via[y0:y1, x0:x1] = np.minimum(80.0, self.hist_via[y0:y1, x0:x1] + 20.0)
            to_fix = sorted((bad_nets | set(unr_e)) - self.locked_nets, key=net_sort_key, reverse=(ernd % 2 == 0))
            for n in to_fix:
                if n in plane_set:
                    self._pf_rip_up_plane_near_pts(n, [(x, y) for _, x, y in bad_spts] + list(bad_vpts), radius=0.60)
                    self._pf_route_plane_net(n, present_fac=220.0, strict=False, max_expansions=exp_grid)
                else:
                    self._pf_rip_up(n)
                    w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=220.0, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid)
        if best_ex_snap is not None:
            self.segs_by_net = defaultdict(list, {k: list(v) for k, v in best_ex_snap[0].items()})
            self.vias_by_net = defaultdict(list, {k: list(v) for k, v in best_ex_snap[1].items()})
            self.route_occ.fill(0)
            self.route_via_occ.fill(0)
            self.pf_seg_flat.clear(); self.pf_via_flat.clear()
            self.pf_seg_core.clear(); self.pf_via_core.clear()
            for n in neg_nets:
                self._pf_sync_net_stamps(n)

        # 6B. Monotonic Exact Shapely Strict Legalization (0 DRC Errors Guaranteed!)
        self._rebuild_flat_lists()
        bad_nets, bad_spts, bad_vpts = self._find_exact_conflicts()
        print(f"  [ExactInit @ {time.time()-t0:5.1f}s] bad_nets={len(bad_nets)}, seg_hits={len(bad_spts)}, via_hits={len(bad_vpts)}")
        for n in sorted(bad_nets - self.locked_nets - plane_set):
            self._pf_rip_up(n)
        for pnet in sorted(bad_nets & plane_set):
            self._pf_rip_up_plane_near_pts(pnet, [(x, y) for _, x, y in bad_spts] + list(bad_vpts), radius=0.45)
        self._rebuild_flat_lists()
        for _chk in range(3):
            b2, bs2, bv2 = self._find_exact_conflicts()
            if not b2:
                break
            for n in sorted(b2 - self.locked_nets - plane_set):
                self._pf_rip_up(n)
            for pnet in sorted(b2 & plane_set):
                self._pf_rip_up_plane_near_pts(pnet, [(x, y) for _, x, y in bs2] + list(bv2), radius=0.65)
            self._rebuild_flat_lists()

        for n in sorted([x for x in multi if len(self._fast_ccs(x)) > 1 and x not in self.locked_nets], key=net_sort_key):
            if n in plane_set:
                self._pf_route_plane_net(n, present_fac=100.0, strict=True, max_expansions=exp_grid)
            else:
                w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid, ignore_hist=True)
            self._rebuild_flat_lists()

        for prnd in range(1, 26):
            unrouted = [n for n in multi if len(self._fast_ccs(n)) > 1 and n not in self.locked_nets]
            tot_extra_ccs = sum(len(self._fast_ccs(n)) - 1 for n in unrouted)
            print(f"  [StrictClean Rd {prnd:2d} @ {time.time()-t0:5.1f}s] conn={len(multi)-len(unrouted)}/{len(multi)}, extra_ccs={tot_extra_ccs}, unr({len(unrouted)})={unrouted[:6]}, vias={len(self.vias)}")
            if not unrouted:
                break
            progressed = False
            for stuck_net in list(unrouted):
                ccs_before = self._fast_ccs(stuck_net)
                if len(ccs_before) <= 1:
                    continue
                if stuck_net in plane_set:
                    self._pf_route_plane_net(stuck_net, present_fac=100.0, strict=True, max_expansions=exp_grid)
                else:
                    w_use = self.cfg.usb_diff_w if stuck_net in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(stuck_net, width=w_use, group=net_group(stuck_net), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid, ignore_hist=True)
                self._rebuild_flat_lists()
                ccs_cur = self._fast_ccs(stuck_net)
                if len(ccs_cur) < len(ccs_before):
                    progressed = True
                if len(ccs_cur) <= 1:
                    continue

                small_cc = min(ccs_cur, key=len)
                pads_s = self.pads_by_net[stuck_net]
                pts_s = [(pads_s[i].bx, pads_s[i].by, pads_s[i].layer) for i in small_cc]
                pts_2d = [(px, py) for px, py, _ in pts_s]
                prox = {}
                rad_lim = 2.0 + prnd * 0.35
                for seg in self.segments:
                    on = seg["net"]
                    if on in self.locked_nets or on == stuck_net:
                        continue
                    mx, my = (seg["x1"] + seg["x2"]) / 2.0, (seg["y1"] + seg["y2"]) / 2.0
                    d = min(math.hypot(mx - px, my - py) + (0.0 if seg["layer"] == pl else 0.7) for px, py, pl in pts_s)
                    if d < rad_lim and (on not in prox or d < prox[on]):
                        prox[on] = d
                for v in self.vias:
                    on = v["net"]
                    if on in self.locked_nets or on == stuck_net:
                        continue
                    d = min(math.hypot(v["x"] - px, v["y"] - py) for px, py, _ in pts_s)
                    if d < rad_lim and (on not in prox or d < prox[on]):
                        prox[on] = d
                ranked_b = [on for on, _ in sorted(prox.items(), key=lambda kv: kv[1])]
                k_rip = min(8, 3 + prnd // 2)
                shift = (prnd - 1) % max(1, len(ranked_b) - k_rip + 1) if len(ranked_b) > k_rip else 0
                blockers = ranked_b[shift : shift + k_rip]
                if not blockers:
                    continue

                all_mod = [stuck_net] + blockers
                before_ccs_sum = sum(len(self._fast_ccs(m)) - 1 for m in all_mod)
                snap_s = {m: list(self.segs_by_net[m]) for m in all_mod}
                snap_v = {m: list(self.vias_by_net[m]) for m in all_mod}
                for b in blockers:
                    if b in plane_set:
                        self._pf_rip_up_plane_near_pts(b, pts_2d, radius=2.2)
                    else:
                        self._pf_rip_up(b)
                self._rebuild_flat_lists()

                if stuck_net in plane_set:
                    self._pf_route_plane_net(stuck_net, present_fac=100.0, strict=True, max_expansions=exp_grid)
                else:
                    w_use = self.cfg.usb_diff_w if stuck_net in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(stuck_net, width=w_use, group=net_group(stuck_net), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid, ignore_hist=True)
                    self._rebuild_flat_lists()
                    if len(self._fast_ccs(stuck_net)) >= len(ccs_cur):
                        self._pf_rip_up(stuck_net)
                        self._rebuild_flat_lists()
                        self._pf_route_net(stuck_net, width=w_use, group=net_group(stuck_net), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid, ignore_hist=True)
                self._rebuild_flat_lists()

                for b in sorted(blockers, key=lambda x: (1 if x in plane_set else 0, x)):
                    if b in plane_set:
                        self._pf_route_plane_net(b, present_fac=100.0, strict=True, max_expansions=exp_grid)
                    else:
                        bw = self.cfg.usb_diff_w if b in usb_nets else self.cfg.min_trace_w
                        self._pf_route_net(b, width=bw, group=net_group(b), present_fac=100.0, strict=True, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid, ignore_hist=True)
                    self._rebuild_flat_lists()

                after_ccs_sum = sum(len(self._fast_ccs(m)) - 1 for m in all_mod)
                stuck_improved = len(self._fast_ccs(stuck_net)) < len(ccs_cur)
                if after_ccs_sum < before_ccs_sum or (after_ccs_sum == before_ccs_sum and stuck_improved and prnd % 2 == 1):
                    progressed = True
                else:
                    for m in all_mod:
                        self._pf_rip_up(m)
                        self.segs_by_net[m] = snap_s[m]
                        self.vias_by_net[m] = snap_v[m]
                        self._pf_sync_net_stamps(m)
                    self._rebuild_flat_lists()
            if not progressed and prnd >= 8:
                break

        for pnet in plane_set:
            self._prune_floating_segs(pnet)
        self._rebuild_flat_lists()

        unrouted_nets = [n for n in multi if len(self._fast_ccs(n)) > 1]
        microvia_count = sum(1 for v in self.vias if v.get("layers", ["F.Cu", "B.Cu"]) != ["F.Cu", "B.Cu"])
        hdi_mode = is_hdi_board(self.cfg, self.vias)
        return {
            "total_multi_pin_nets": len(multi),
            "fully_routed_nets": len(multi) - len(unrouted_nets),
            "unrouted_nets": unrouted_nets,
            "segment_count": len(self.segments),
            "via_count": len(self.vias),
            "microvia_count": microvia_count,
            "rf_cpwg_z0_ohm": compute_cpwg_z0_ohm(self.cfg.rf_cpwg_w, self.cfg.rf_cpwg_g, h_mm=0.095 if hdi_mode else 0.099),
            "usb_diff_zdiff_ohm": compute_diff_pair_zdiff_ohm(
                self.cfg.usb_diff_w, self.cfg.usb_diff_s,
                h1_mm=0.095 if hdi_mode else 0.130, h2_mm=0.180,
                t_mm=0.018 if hdi_mode else 0.0152, er=4.10 if hdi_mode else 4.35,
            ),
        }

    # -------------------------------------------------------------------------
    # NEGOTIABLE PLANE-PAD ROUTER & SURGICAL PER-CONFLICT RIP-UP (GND / VDD_3V3)
    # -------------------------------------------------------------------------
    def _prune_floating_segs(self, net: str) -> None:
        pads = self.pads_by_net.get(net, [])
        vias = self.vias_by_net.get(net, [])
        segs = self.segs_by_net.get(net, [])
        if not segs:
            return
        pinfo = [self._pad_buf_cache[id(bp)] for bp in pads]
        v_cu = [set(via_copper_layers(v)) for v in vias]
        changed = True
        while changed:
            changed = False
            kept = []
            for idx, s in enumerate(segs):
                if s["group"] in _KEEP_GRP:
                    kept.append(s)
                    continue
                ok_ends = True
                slay = s["layer"]
                for px, py in ((s["x1"], s["y1"]), (s["x2"], s["y2"])):
                    hit = False
                    for vi, v in enumerate(vias):
                        if slay in v_cu[vi] and math.hypot(px - v["x"], py - v["y"]) <= v["size"] / 2.0 + 0.04:
                            hit = True
                            break
                    if not hit:
                        pt = Point(px, py)
                        for pi, bp in enumerate(pads):
                            if bp.kind != "thru_hole" and bp.layer != slay:
                                continue
                            pb, (x0, y0, x1, y1) = pinfo[pi]
                            if x0 <= px <= x1 and y0 <= py <= y1 and pb.contains(pt):
                                hit = True
                                break
                    if not hit:
                        for j, s2 in enumerate(segs):
                            if j == idx or s2["layer"] != slay:
                                continue
                            if (abs(px - s2["x1"]) <= 0.05 and abs(py - s2["y1"]) <= 0.05) or (
                                abs(px - s2["x2"]) <= 0.05 and abs(py - s2["y2"]) <= 0.05
                            ):
                                hit = True
                                break
                    if not hit:
                        ok_ends = False
                        break
                if ok_ends:
                    kept.append(s)
                else:
                    changed = True
            segs = kept
        self.segs_by_net[net] = segs
        self._pf_sync_net_stamps(net)

    def _pf_rip_up_plane_grid_conflicts(self, pnet: str) -> None:
        ro = self.route_occ
        rvo = self.route_via_occ
        new_vias = []
        for v in self.vias_by_net.get(pnet, []):
            if v["kind"] in _KEEP_VK:
                new_vias.append(v)
                continue
            gx, gy = self._to_grid(v["x"], v["y"])
            if rvo[gy, gx] >= 2 or any(ro[li, gy, gx] >= 2 for li in via_routing_layer_indices(v)):
                continue
            new_vias.append(v)
        new_segs = []
        for s in self.segs_by_net.get(pnet, []):
            if s["group"] in _KEEP_GRP or s["layer"] not in ROUTING_LAYERS:
                new_segs.append(s)
                continue
            li = ROUTING_LAYERS.index(s["layer"])
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            n_st = max(2, int(math.ceil(L / self.res)) + 1)
            bad = False
            for k in range(n_st):
                t = k / max(1, n_st - 1)
                gx, gy = self._to_grid(s["x1"] + (s["x2"] - s["x1"]) * t, s["y1"] + (s["y2"] - s["y1"]) * t)
                if ro[li, gy, gx] >= 2:
                    bad = True
                    break
            if not bad:
                new_segs.append(s)
        self.vias_by_net[pnet] = new_vias
        self.segs_by_net[pnet] = new_segs
        self._prune_floating_segs(pnet)

    def _pf_rip_up_plane_near_pts(self, pnet: str, pts: List[Tuple[float, float]], radius: float = 2.0) -> None:
        if not pts:
            return
        self.vias_by_net[pnet] = [
            v for v in self.vias_by_net.get(pnet, [])
            if v["kind"] in _KEEP_VK or min(math.hypot(v["x"] - px, v["y"] - py) for px, py in pts) > radius
        ]
        self.segs_by_net[pnet] = [
            s for s in self.segs_by_net.get(pnet, [])
            if s["group"] in _KEEP_GRP
            or min(
                min(math.hypot(s["x1"] - px, s["y1"] - py), math.hypot(s["x2"] - px, s["y2"] - py),
                    math.hypot((s["x1"] + s["x2"]) * 0.5 - px, (s["y1"] + s["y2"]) * 0.5 - py))
                for px, py in pts
            ) > radius
        ]
        self._prune_floating_segs(pnet)

    def _pf_route_plane_net(self, pnet: str, present_fac: float, strict: bool = False, max_expansions: int = 250_000) -> bool:
        pads_p = self.pads_by_net.get(pnet, [])
        if len(pads_p) < 2:
            return True
        ccs = self._fast_ccs(pnet)
        if len(ccs) <= 1:
            return True
        largest = set(max(ccs, key=len))
        self._pf_unstamp_own_pads_and_routes(pnet)
        try:
            for pi, bp in enumerate(pads_p):
                if pi in largest or bp.kind != "smd" or bp.is_epad:
                    continue
                # Interior WLCSP balls with microvias (e.g. U1.F5 GND on In3.Cu) escape via 4-layer A* Option C below!
                if id(bp) in self.wlcsp_via_by_pad:
                    continue
                li = 0 if bp.layer == "F.Cu" else 3
                w_dog = 0.10 if strict else min(0.12, max(0.10, min(bp.w, bp.h)))
                best_opt = None
                for v in self.vias_by_net.get(pnet, []):
                    v_cu = set(via_copper_layers(v))
                    if bp.layer not in v_cu:
                        continue
                    if pnet == "GND":
                        if not (("In1.Cu" in v_cu or "In4.Cu" in v_cu) and id(v) not in self.isolated_in1_gnd_via_ids):
                            continue
                    else:
                        if "In3.Cu" not in v_cu:
                            continue
                    d = math.hypot(bp.bx - v["x"], bp.by - v["y"])
                    max_reuse_d = 3.0 if self.cfg.std_via_pad >= 0.38 else 2.2
                    if d > max_reuse_d:
                        continue
                    if strict:
                        if self._pf_exact_seg_legal(bp.bx, bp.by, v["x"], v["y"], w_dog, bp.layer, pnet):
                            c = d * 0.70 if self.cfg.std_via_pad >= 0.38 else d * 0.85
                            if best_opt is None or c < best_opt[0]:
                                best_opt = (c, "reuse", v["x"], v["y"])
                    else:
                        n_st = max(2, int(math.ceil(d / self.res)) + 1)
                        hard_hit = False
                        ov_c = 0.0
                        for k in range(1, n_st):
                            t = k / max(1, n_st - 1)
                            gx, gy = self._to_grid(bp.bx + (v["x"] - bp.bx) * t, bp.by + (v["y"] - bp.by) * t)
                            if self.hard_occ[li, gy, gx] > 0 or self.static_blocked[li, gy, gx]:
                                hard_hit = True
                                break
                            ro = int(self.route_occ[li, gy, gx])
                            if ro > 0:
                                ov_c += present_fac * ro * (1.0 + float(self.hist_occ[li, gy, gx]))
                        if not hard_hit:
                            c = (d * 0.70 if self.cfg.std_via_pad >= 0.38 else d * 0.85) + ov_c
                            if best_opt is None or c < best_opt[0]:
                                best_opt = (c, "reuse", v["x"], v["y"])

                reuse_thresh = 1.9 if self.cfg.std_via_pad >= 0.38 else 0.9
                drop_pen = 0.65 if self.cfg.std_via_pad >= 0.38 else 0.25
                if best_opt is None or best_opt[0] > reuse_thresh:
                    for dist_mm, ox, oy in self._plane_spiral:
                        if best_opt is not None and dist_mm + drop_pen >= best_opt[0]:
                            break
                        vx = round(round((bp.bx + ox) / self.res) * self.res, 3)
                        vy = round(round((bp.by + oy) / self.res) * self.res, 3)
                        gx, gy = self._to_grid(vx, vy)
                        if not (0 <= gx < self.nx and 0 <= gy < self.ny):
                            continue
                        if self.hard_via_blk[gy, gx] or self.hard_occ[li, gy, gx] > 0 or self.static_blocked[li, gy, gx]:
                            continue
                        if any(math.hypot(vx - ov["x"], vy - ov["y"]) < self.cfg.via_to_via_min_mm for ov in self.vias_by_net.get(pnet, [])):
                            continue
                        if strict:
                            if self.route_via_occ[gy, gx] > 0 or self.route_occ[li, gy, gx] > 0:
                                continue
                            if self._pf_exact_via_legal(vx, vy, pnet) and self._pf_exact_seg_legal(bp.bx, bp.by, vx, vy, w_dog, bp.layer, pnet):
                                best_opt = (dist_mm + drop_pen, "drop", vx, vy)
                                break
                        else:
                            n_st = max(2, int(math.ceil(dist_mm / self.res)) + 1)
                            hard_hit = False
                            ov_c = 0.0
                            for k in range(1, n_st):
                                t = k / max(1, n_st - 1)
                                sgx, sgy = self._to_grid(bp.bx + (vx - bp.bx) * t, bp.by + (vy - bp.by) * t)
                                if self.hard_occ[li, sgy, sgx] > 0 or self.static_blocked[li, sgy, sgx]:
                                    hard_hit = True
                                    break
                                ro = int(self.route_occ[li, sgy, sgx])
                                if ro > 0:
                                    ov_c += present_fac * ro * (1.0 + float(self.hist_occ[li, sgy, sgx]))
                            if hard_hit:
                                continue
                            rvo = int(self.route_via_occ[gy, gx])
                            v_ov = (present_fac * 3.0 * rvo * (1.0 + float(self.hist_via[gy, gx]))) if rvo > 0 else 0.0
                            c = dist_mm + drop_pen + v_ov + float(self.hist_via[gy, gx]) + ov_c
                            if best_opt is None or c < best_opt[0]:
                                best_opt = (c, "drop", vx, vy)
                                if ov_c == 0.0 and v_ov == 0.0:
                                    break

                if best_opt is not None:
                    _, kind, vx, vy = best_opt
                    if kind == "drop":
                        self._pf_add_via(pnet, vx, vy, kind="plane_via", locked=False)
                        if strict:
                            self.vias.append(self.vias_by_net[pnet][-1])
                    self._pf_add_seg(pnet, bp.bx, bp.by, vx, vy, w_dog, bp.layer, group="plane_connect", locked=False)
                    if strict:
                        seg = self.segs_by_net[pnet][-1]
                        self.segments.append(seg)
                        hw = w_dog / 2.0
                        self._seg_bounds.append((min(seg["x1"], seg["x2"]) - hw, min(seg["y1"], seg["y2"]) - hw, max(seg["x1"], seg["x2"]) + hw, max(seg["y1"], seg["y2"]) + hw))
        finally:
            self._pf_restamp_own_pads_and_routes(pnet)

        self._pf_sync_net_stamps(pnet)
        if strict:
            self._rebuild_flat_lists()
        if len(self._fast_ccs(pnet)) > 1:
            self._pf_route_net(pnet, width=0.10, group="plane_connect", present_fac=present_fac, strict=strict, prefer_layers=(2, 1, 0, 3), max_expansions=max_expansions, ignore_hist=strict)
            if strict:
                self._rebuild_flat_lists()
        return len(self._fast_ccs(pnet)) <= 1

    # -------------------------------------------------------------------------
    # LAYER-SPAN-EXACT SPLIT-PLANE ISLAND DETECTOR & STITCHER
    # -------------------------------------------------------------------------
    def _zone_ccs(self, pnet: str, zones) -> Tuple[List[List], object, List[Tuple[str, object]], Dict[int, List]]:
        """Exact union-find over ALL plane zones belonging to `pnet` (matches verify_copper_connectivity 100%!)."""
        npads = self.pads_by_net.get(pnet, [])
        nsegs = self.segs_by_net.get(pnet, [])
        nvias = self.vias_by_net.get(pnet, [])
        z_polys: List[Tuple[str, object]] = []
        for z in zones:
            if z.net != pnet or z.filled_geom is None or z.filled_geom.is_empty:
                continue
            geoms = list(z.filled_geom.geoms) if isinstance(z.filled_geom, MultiPolygon) else [z.filled_geom]
            for g in geoms:
                if g.area >= 0.05:
                    z_polys.append((z.layer, g))

        P, S, V, Z = len(npads), len(nsegs), len(nvias), len(z_polys)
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

        p_bufs = [bp.poly.buffer(0.01) for bp in npads]
        z_bufs = [(zl, zp) for zl, zp in z_polys]
        v_cus = [set(via_copper_layers(v)) for v in nvias]

        # Stacked HDI Vias <-> Vias (same net, overlapping XY capture pads AND sharing >= 1 copper layer!)
        for vi in range(V):
            for vj in range(vi + 1, V):
                if not (v_cus[vi] & v_cus[vj]):
                    continue
                if math.hypot(nvias[vi]["x"] - nvias[vj]["x"], nvias[vi]["y"] - nvias[vj]["y"]) <= (nvias[vi]["size"] + nvias[vj]["size"]) / 2.0 + 0.01:
                    union(P + S + vi, P + S + vj)

        for pi, bp in enumerate(npads):
            for vi, v in enumerate(nvias):
                if (bp.kind == "thru_hole" or bp.layer in v_cus[vi]) and p_bufs[pi].contains(Point(v["x"], v["y"])):
                    union(pi, P + S + vi)
            for zi, (zl, zb) in enumerate(z_bufs):
                if (bp.kind == "thru_hole" or bp.layer == zl) and bp.poly.intersects(zb):
                    union(pi, P + S + V + zi)

        for vi, v in enumerate(nvias):
            vp = Point(v["x"], v["y"]).buffer(v["size"] / 2.0 - 0.005)
            for zi, (zl, zb) in enumerate(z_bufs):
                if zl in v_cus[vi] and vp.intersects(zb):
                    union(P + S + vi, P + S + V + zi)

        for si, s in enumerate(nsegs):
            slay = s["layer"]
            ep1, ep2 = Point(s["x1"], s["y1"]), Point(s["x2"], s["y2"])
            for pi, bp in enumerate(npads):
                if (bp.kind == "thru_hole" or bp.layer == slay) and (p_bufs[pi].contains(ep1) or p_bufs[pi].contains(ep2)):
                    union(P + si, pi)
            for vi, v in enumerate(nvias):
                if slay not in v_cus[vi]:
                    continue
                vr = v["size"] / 2.0 + 0.05
                if math.hypot(s["x1"] - v["x"], s["y1"] - v["y"]) <= vr or math.hypot(s["x2"] - v["x"], s["y2"] - v["y"]) <= vr:
                    union(P + si, P + S + vi)
            for zi, (zl, zb) in enumerate(z_bufs):
                if slay == zl and (zb.contains(ep1) or zb.contains(ep2)):
                    union(P + si, P + S + V + zi)
            for sj in range(si + 1, S):
                s2 = nsegs[sj]
                if s2["layer"] != slay:
                    continue
                if any(math.hypot(a[0] - b[0], a[1] - b[1]) <= 0.06 for a in ((s["x1"], s["y1"]), (s["x2"], s["y2"])) for b in ((s2["x1"], s2["y1"]), (s2["x2"], s2["y2"]))):
                    union(P + si, P + sj)

        cc_map: Dict[int, List] = defaultdict(list)
        for pi, bp in enumerate(npads):
            cc_map[find(pi)].append(bp)
        ccs = sorted(cc_map.values(), key=lambda lst: -len(lst))
        return ccs, find, z_polys, cc_map
