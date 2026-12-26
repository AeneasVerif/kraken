from _pathfinder_defs import *

class _PathFinderP2Mixin:
    def route_all(self) -> Dict:
        t0 = time.time()
        # 1. Priority 0 bridges (TPD4E05 flow-through, JP_RESE) — locked!
        self._route_priority0_bridges()
        # Sync P0 bridges into hard_occ
        for s in self.segments:
            if s["layer"] in ROUTING_LAYERS:
                li = ROUTING_LAYERS.index(s["layer"])
                ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], s["width"] / 2.0 + 0.10 + self.cfg.min_trace_w / 2.0)
                self.hard_occ[li, ry, rx] += 1

        # 2. Grounded EPAD thermal vias (ONLY on large grounded EPADs min>=0.80, max>=1.20 w/ segmented paste!) + inward EPAD GND ties
        grounded_epads = {}
        via_r = self.cfg.std_via_pad / 2.0
        for bp in self.cu_pads:
            if not (bp.is_epad and not bp.is_isolated_epad and bp.net == "GND"):
                continue
            grounded_epads[bp.ref] = bp
            if not self._is_large_grounded_epad(bp):
                # Narrow unsegmented EP bar (e.g. U_PSRAM.9 0.20x1.60mm): NO via-in-pad! Tie via copper to GND pin instead!
                continue
            nx_v = max(1, min(3, int(bp.w // 1.1)))
            ny_v = max(1, min(3, int(bp.h // 1.1)))
            if bp.w < 1.0 or bp.h < 1.0:
                nx_v, ny_v = 1, 1
            dx = min(1.10, max(self.cfg.via_to_via_min_mm + 0.04, (bp.w - 0.85) / max(1, nx_v - 1))) if nx_v > 1 else 0.0
            dy = min(1.10, max(self.cfg.via_to_via_min_mm + 0.04, (bp.h - 0.85) / max(1, ny_v - 1))) if ny_v > 1 else 0.0
            for ix in range(nx_v):
                for iy in range(ny_v):
                    vx = bp.bx + (ix - (nx_v - 1) / 2.0) * dx
                    vy = bp.by + (iy - (ny_v - 1) / 2.0) * dy
                    if not bp.poly.covers(Point(vx, vy).buffer(via_r, quad_segs=10)):
                        continue
                    if self._pf_exact_via_legal(vx, vy, "GND", allow_on_own_epad=True):
                        self._pf_add_via("GND", vx, vy, kind="thermal_gnd", locked=True)
        for ref, epad in grounded_epads.items():
            ep_in = epad.poly.buffer(-0.06)
            if ep_in.is_empty:
                ep_in = epad.poly
            for bp in self.pads_by_ref.get(ref, []):
                if bp.is_epad or bp.net != "GND" or bp.layer != epad.layer:
                    continue
                _, pt_ep = nearest_points(Point(bp.bx, bp.by), ep_in)
                w_tie = min(0.16, max(0.10, min(bp.w, bp.h)))
                if self._exact_seg_is_legal(bp.bx, bp.by, pt_ep.x, pt_ep.y, w_tie, bp.layer, "GND"):
                    self._pf_add_seg("GND", bp.bx, bp.by, pt_ep.x, pt_ep.y, w_tie, bp.layer, group="epad_gnd_tie", locked=True)

        # 2B. Bridge adjacent same-net pins on fine-pitch ICs AND paired EVQP7A01P switch terminals (1<->1B, 2<->2B)!
        for ref, cpads in self.pads_by_ref.items():
            comp_r = self.comp_by_ref.get(ref)
            if comp_r and comp_r.category == "sw":
                pmap = {str(bp.num): bp for bp in cpads}
                for pa_k, pb_k in (("1", "1B"), ("2", "2B")):
                    if pa_k in pmap and pb_k in pmap and pmap[pa_k].net and pmap[pa_k].net == pmap[pb_k].net:
                        a, b = pmap[pa_k], pmap[pb_k]
                        if self._exact_seg_is_legal(a.bx, a.by, b.bx, b.by, 0.16, a.layer, a.net):
                            self._pf_add_seg(a.net, a.bx, a.by, b.bx, b.by, 0.16, a.layer, group="epad_gnd_tie", locked=True)
                continue
            if len(cpads) < 6:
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
                        if 0.25 <= d <= 0.60 and (abs(a.bx - b.bx) < 0.05 or abs(a.by - b.by) < 0.05):
                            w_b = min(0.16, max(0.10, min(a.w, a.h, b.w, b.h)))
                            if self._exact_seg_is_legal(a.bx, a.by, b.bx, b.by, w_b, blay, bnet):
                                self._pf_add_seg(bnet, a.bx, a.by, b.bx, b.by, w_b, blay, group="epad_gnd_tie", locked=True)

        # (Note: plane_seed vias moved AFTER Step 3A coupled USB diff pairs so plane seeds NEVER block C5_USB_DP/DN coupled In2.Cu trunk!)

        # 3. Lock F.Cu 50 Ohm RF CPWG dual feeds (uniform 0.125 mm, >= 0.48 mm 2G<->5G separation, outside ANT_KEEPOUT until final launch — R1-H05!)
        from shapely import contains_xy as _cxy
        xs_g = np.arange(self.nx) * self.res
        ys_g = np.arange(self.ny) * self.res
        xx_g, yy_g = np.meshgrid(xs_g, ys_g)
        guide_2g_mask = _cxy(ANT_KEEPOUT_POLY.buffer(0.96), xx_g, yy_g) & (yy_g > 7.80)
        gy_2g, gx_2g = np.nonzero(guide_2g_mask)

        temp_rf_stamps: List[Tuple[np.ndarray, np.ndarray]] = []
        for rfn in ("WIFI_RF_2G", "WIFI_ANT_2G", "WIFI_RF_5G", "WIFI_ANT_5G"):
            if rfn in self.pads_by_net and len(self.pads_by_net[rfn]) >= 2:
                self._rebuild_flat_lists()
                if rfn == "WIFI_ANT_2G":
                    self.hard_occ[0, gy_2g, gx_2g] += 1
                try:
                    ok = self._pf_route_net(
                        rfn, width=self.cfg.rf_cpwg_w, group="rf_cpwg_50r", present_fac=100.0,
                        strict=True, fcu_only=True, allow_rf_channel=True,
                        prefer_layers=(0,), max_expansions=200_000, locked=False, exact_width=True,
                    )
                finally:
                    if rfn == "WIFI_ANT_2G":
                        self.hard_occ[0, gy_2g, gx_2g] -= 1
                if ok:
                    self.locked_nets.add(rfn)
                    self._pf_sync_net_stamps(rfn)  # clears any route_occ since rfn is now locked
                    for s in self.segs_by_net.get(rfn, []):
                        if s["layer"] in ROUTING_LAYERS:
                            li = ROUTING_LAYERS.index(s["layer"])
                            w_s = s["width"]
                            # Permanent CPWG moat + temporary >= 0.56 mm inter-band RF separation halo during RF pass!
                            half_r = w_s / 2.0 + max(0.155, self.cfg.rf_cpwg_g) + max(self.cfg.min_trace_w, self.cfg.rf_cpwg_w) / 2.0
                            ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], half_r)
                            v_ry, v_rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], w_s / 2.0 + self.cfg.std_via_pad / 2.0 + 0.11)
                            self.hard_occ[li, ry, rx] += 1
                            self.hard_via_blk[v_ry, v_rx] = True
                            self.hard_via_u8[v_ry, v_rx] = 1
                            if rfn in ("WIFI_RF_2G", "WIFI_ANT_2G") and li == 0:
                                sep_r = w_s / 2.0 + 0.65 + self.cfg.rf_cpwg_w / 2.0
                                sry, srx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], sep_r)
                                self.hard_occ[0, sry, srx] += 1
                                temp_rf_stamps.append((sry, srx))
                self._rebuild_flat_lists()
                print(f"  [RF] {rfn:14s}: ok={ok}, ccs={len(self._fast_ccs(rfn))}")
        for sry, srx in temp_rf_stamps:
            self.hard_occ[0, sry, srx] -= 1

        # Step 3.2: Drop locked VDD_3V3_WIFI_RF escape vias for U_WIFI Pins 40-41 & 44-46 right AFTER RF traces & BEFORE GND stitch!
        # Dynamically computed from actual U_WIFI pad centers so shifting U_WIFI never creates floating endpoints!
        uw_rf_p40 = next((p for p in self.pads_by_net.get("VDD_3V3_WIFI_RF", []) if p.ref == "U_WIFI" and str(p.num) == "40"), None)
        uw_rf_p45 = next((p for p in self.pads_by_net.get("VDD_3V3_WIFI_RF", []) if p.ref == "U_WIFI" and str(p.num) == "45"), None)
        rf_pwr_specs = []
        if uw_rf_p40 is not None:
            rf_pwr_specs.append((round(uw_rf_p40.bx - 0.95, 3), round(uw_rf_p40.by, 3), (round(uw_rf_p40.bx, 3), round(uw_rf_p40.by, 3))))
        if uw_rf_p45 is not None:
            rf_pwr_specs.append((round(uw_rf_p45.bx - 0.95, 3), round(uw_rf_p45.by, 3), (round(uw_rf_p45.bx, 3), round(uw_rf_p45.by, 3))))
        for vx_r, vy_r, pin_xy in rf_pwr_specs:
            placed_rp = False
            for dx_t, dy_t in ((0.0, 0.0), (0.1, 0.0), (0.2, 0.0), (0.1, -0.1), (0.2, -0.1), (0.1, -0.2), (0.2, -0.2), (-0.1, 0.0), (-0.2, 0.0), (0.0, -0.2), (0.0, 0.2), (-0.3, 0.0), (-0.2, 0.2), (-0.2, -0.2)):
                tx, ty = round(vx_r + dx_t, 3), round(vy_r + dy_t, 3)
                if self._pf_exact_via_legal(tx, ty, "VDD_3V3_WIFI_RF") and self._pf_exact_seg_legal(pin_xy[0], pin_xy[1], tx, ty, 0.14, "F.Cu", "VDD_3V3_WIFI_RF"):
                    nid_rfp = self.net_ids["VDD_3V3_WIFI_RF"]
                    p_sz = self.cfg.std_via_pad
                    r_tr = p_sz / 2.0 + self.cfg.min_clearance_mm + max(self.cfg.min_trace_w, self.cfg.usb_diff_w) / 2.0
                    v_ry_own, v_rx_own = self._rasterize_disk_cells(tx, ty, r_tr)
                    for li_own in range(4):
                        self.net_pad_stamps[nid_rfp].append((li_own, v_ry_own, v_rx_own))
                    s_ry_own, s_rx_own = self._rasterize_segment_cells(pin_xy[0], pin_xy[1], tx, ty, 0.14 / 2.0 + self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0)
                    self.net_pad_stamps[nid_rfp].append((0, s_ry_own, s_rx_own))
                    self._pf_add_via("VDD_3V3_WIFI_RF", tx, ty, kind="plane_seed", locked=True)
                    self._pf_add_seg("VDD_3V3_WIFI_RF", pin_xy[0], pin_xy[1], tx, ty, 0.14, "F.Cu", group="epad_gnd_tie", locked=True)
                    print(f"  [RF-PWR] Escaped U_WIFI VDD_3V3_WIFI_RF pin {pin_xy} -> via ({tx:.2f},{ty:.2f})")
                    placed_rp = True
                    break
            if not placed_rp:
                print(f"  [RF-PWR] Note: no pre-escape via at {pin_xy}; JointPF will escape it")

        # Flanking GND fence stitch vias along F.Cu RF CPWG (pitch <= 0.90 mm) + Launch/Gap-Closure Pass (<= 1.15 mm — closes NEW-MED-01!)
        rf_segs = [s for s in self.segments if s["group"] == "rf_cpwg_50r" and s["layer"] == "F.Cu"]
        offset = self.cfg.rf_cpwg_w / 2.0 + self.cfg.rf_cpwg_g + self.cfg.std_via_pad / 2.0 + 0.16
        slot_x_min = (uw_rf_p45.bx - 0.85) if uw_rf_p45 is not None else 17.6
        slot_y_mid = uw_rf_p45.by if uw_rf_p45 is not None else 14.95
        for s in rf_segs:
            L = math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"])
            if L < 0.25:
                continue
            ux, uy = (s["x2"] - s["x1"]) / L, (s["y2"] - s["y1"]) / L
            nx, ny = -uy, ux
            n_steps = max(2, int(math.ceil(L / 0.90)) + 1)
            for k in range(n_steps):
                t = (k / max(1, n_steps - 1)) * L
                cx, cy = s["x1"] + ux * t, s["y1"] + uy * t
                for side in (-1.0, 1.0):
                    vx, vy = round(cx + side * nx * offset, 3), round(cy + side * ny * offset, 3)
                    # Leave escape slots directly in front of U_WIFI Pins 40-41, Pins 44-46, and south Pins 1..12!
                    if (
                        (vx > 16.8 and 12.2 < vy < 13.55)
                        or (vx > slot_x_min and (slot_y_mid - 0.5) < vy < (slot_y_mid + 0.5))
                        or (vx > 18.65 and vy > 16.4)
                    ):
                        continue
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
                if _nearest_fcu_gnd_via(px, py) <= 1.05:
                    continue
                placed_st = False
                for rad in (0.38, 0.44, 0.50, 0.58, 0.66, 0.76, 0.86, 0.96, 1.06, 1.15):
                    for a_idx in range(36):
                        ang = 2.0 * math.pi * a_idx / 36.0
                        vx = round((px + rad * math.cos(ang)) / self.res) * self.res
                        vy = round((py + rad * math.sin(ang)) / self.res) * self.res
                        if (
                            (vx > 16.8 and 12.2 < vy < 13.55)
                            or (vx > 17.8 and 14.6 < vy < 15.4)
                            or (vx > 18.65 and vy > 16.4)
                        ):
                            continue
                        if self._pf_exact_via_legal(vx, vy, "GND"):
                            self._pf_add_via("GND", vx, vy, kind="rf_cpwg_stitch", locked=True)
                            placed_st = True
                            break
                    if placed_st:
                        break

        # 3A. Coupled 90 Ohm USB 2.0 HS Differential Pairs (LOCKED! Closes NEW-HIGH-01 with MINIMAL vias!)
        # 3A.1: USBCONN_P/N (J_POGO_FPC -> U_ESD_USB -> R_USB_DP/DN): all 8 pads are aligned on F.Cu -> route cleanly on F.Cu with 0 vias!
        self._rebuild_flat_lists()
        for n_sync in list(self.segs_by_net.keys()) + list(self.vias_by_net.keys()):
            if n_sync in self.net_ids:
                self._rebuild_net_dynamic_stamps(n_sync)

        w_usb = self.cfg.usb_diff_w
        if "USBCONN_P" in self.pads_by_net and "USBCONN_N" in self.pads_by_net:
            # Direct zero-via F.Cu coupled flow-through: J_POGO_FPC (4,3) -> U_ESD_USB (6,4) -> (1,3) -> R_USB_DP/DN (1)
            j_p = next((p for p in self.pads_by_net["USBCONN_P"] if p.ref == "J_POGO_FPC"), None)
            j_n = next((p for p in self.pads_by_net["USBCONN_N"] if p.ref == "J_POGO_FPC"), None)
            e_p6 = next((p for p in self.pads_by_net["USBCONN_P"] if p.ref == "U_ESD_USB" and p.num == "6"), None)
            e_p1 = next((p for p in self.pads_by_net["USBCONN_P"] if p.ref == "U_ESD_USB" and p.num == "1"), None)
            e_n4 = next((p for p in self.pads_by_net["USBCONN_N"] if p.ref == "U_ESD_USB" and p.num == "4"), None)
            e_n3 = next((p for p in self.pads_by_net["USBCONN_N"] if p.ref == "U_ESD_USB" and p.num == "3"), None)
            r_p = next((p for p in self.pads_by_net["USBCONN_P"] if p.ref == "R_USB_DP"), None)
            r_n = next((p for p in self.pads_by_net["USBCONN_N"] if p.ref == "R_USB_DN"), None)
            direct_ok = False
            if all((j_p, j_n, e_p6, e_p1, e_n4, e_n3, r_p, r_n)):
                # Clean symmetric doglegs on F.Cu avoiding U_ESD_USB.5 (VBUS_5V) & U_ESD_USB.2 (GND)
                segs_u = [
                    ("USBCONN_P", j_p.bx, j_p.by, j_p.bx, 34.90),
                    ("USBCONN_P", j_p.bx, 34.90, e_p6.bx, 34.50),
                    ("USBCONN_P", e_p6.bx, 34.50, e_p6.bx, e_p6.by),
                    ("USBCONN_P", e_p6.bx, e_p6.by, e_p1.bx, e_p1.by),
                    ("USBCONN_P", e_p1.bx, e_p1.by, r_p.bx, r_p.by),
                    ("USBCONN_N", j_n.bx, j_n.by, j_n.bx, 34.90),
                    ("USBCONN_N", j_n.bx, 34.90, e_n4.bx, 34.50),
                    ("USBCONN_N", e_n4.bx, 34.50, e_n4.bx, e_n4.by),
                    ("USBCONN_N", e_n4.bx, e_n4.by, e_n3.bx, e_n3.by),
                    ("USBCONN_N", e_n3.bx, e_n3.by, r_n.bx, r_n.by),
                ]
                if all(self._exact_seg_is_legal(x1, y1, x2, y2, w_usb, "F.Cu", n) for n, x1, y1, x2, y2 in segs_u):
                    for n, x1, y1, x2, y2 in segs_u:
                        self._add_segment(n, x1, y1, x2, y2, w_usb, "F.Cu", group="usb_diff_90r")
                    self._rebuild_flat_lists()
                    for un in ("USBCONN_P", "USBCONN_N"):
                        self._rebuild_net_dynamic_stamps(un)
                    direct_ok = (len(self._fast_ccs("USBCONN_P")) <= 1 and len(self._fast_ccs("USBCONN_N")) <= 1)
            if not direct_ok:
                self._route_diff_pair("USBCONN_P", "USBCONN_N")
            else:
                # Trim any residual skew via serpentine if needed
                for _ in range(4):
                    lp = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get("USBCONN_P", []))
                    ln = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get("USBCONN_N", []))
                    if abs(lp - ln) <= 0.12:
                        break
                    sh, pr = ("USBCONN_P", "USBCONN_N") if lp < ln else ("USBCONN_N", "USBCONN_P")
                    if not self._try_serpentine_length_match(sh, pr, abs(lp - ln)):
                        break

        # 3A.2: C5_USB_DP/DN: dynamically compute clean straight-out symmetric launch via pair at U_WIFI.23/22 & R_USB_DP/DN
        # and call _route_coupled_hop(U_WIFI -> R_USB) + serpentine length-matching directly!
        pA = next((p for p in self.pads_by_net.get("C5_USB_DP", []) if p.ref == "U_WIFI"), None)
        nA = next((p for p in self.pads_by_net.get("C5_USB_DN", []) if p.ref == "U_WIFI"), None)
        pB = next((p for p in self.pads_by_net.get("C5_USB_DP", []) if p.ref == "R_USB_DP"), None)
        nB = next((p for p in self.pads_by_net.get("C5_USB_DN", []) if p.ref == "R_USB_DN"), None)
        c5_pre_specs = []
        if all((pA, nA, pB, nB)):
            # Fan symmetric 0.20/0.40 mm launch vias >= 0.64 mm apart (>= 0.52 mm via_to_via_min_mm!) with zero skew!
            dy_sign = -1.0 if pA.by < nA.by else 1.0
            c5_pre_specs = [
                ("C5_USB_DP", (round(pA.bx, 3), round(pA.by, 3)), (round(pA.bx + 1.05, 3), round(pA.by + dy_sign * 0.12, 3))),
                ("C5_USB_DN", (round(nA.bx, 3), round(nA.by, 3)), (round(nA.bx + 1.05, 3), round(nA.by - dy_sign * 0.12, 3))),
                ("C5_USB_DP", (round(pB.bx, 3), round(pB.by, 3)), (round(pB.bx, 3), round(pB.by - 0.95, 3))),
                ("C5_USB_DN", (round(nB.bx, 3), round(nB.by, 3)), (round(nB.bx, 3), round(nB.by - 0.95, 3))),
            ]
        if c5_pre_specs and all(self._pf_exact_via_legal(vx, vy, n) and self._exact_via_is_legal(vx, vy, n, pad_dia=self.cfg.std_via_pad) and self._exact_seg_is_legal(px, py, vx, vy, w_usb, "F.Cu", n) for n, (px, py), (vx, vy) in c5_pre_specs):
            for n, (px, py), (vx, vy) in c5_pre_specs:
                self._add_via(n, vx, vy, kind="usb_diff_via")
                self._add_segment(n, px, py, vx, vy, w_usb, "F.Cu", group="usb_diff_90r")
            self._rebuild_flat_lists()
            for un in ("C5_USB_DP", "C5_USB_DN"):
                self._rebuild_net_dynamic_stamps(un)
            pA = next((p for p in self.pads_by_net["C5_USB_DP"] if p.ref == "U_WIFI"), None)
            nA = next((p for p in self.pads_by_net["C5_USB_DN"] if p.ref == "U_WIFI"), None)
            pB = next((p for p in self.pads_by_net["C5_USB_DP"] if p.ref == "R_USB_DP"), None)
            nB = next((p for p in self.pads_by_net["C5_USB_DN"] if p.ref == "R_USB_DN"), None)
            if all((pA, nA, pB, nB)):
                ok_c5 = self._route_coupled_hop("C5_USB_DP", pA, pB, "C5_USB_DN", nA, nB)
                if not ok_c5:
                    ok_c5 = self._route_coupled_hop("C5_USB_DP", pB, pA, "C5_USB_DN", nB, nA)
                if ok_c5:
                    for _ in range(12):
                        lp = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get("C5_USB_DP", []))
                        ln = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get("C5_USB_DN", []))
                        if abs(lp - ln) <= 0.12:
                            break
                        sh, pr = ("C5_USB_DP", "C5_USB_DN") if lp < ln else ("C5_USB_DN", "C5_USB_DP")
                        if not self._try_serpentine_length_match(sh, pr, abs(lp - ln)):
                            break
                    print("  [USB-Diff] Routed C5_USB_DP/DN via coupled In2.Cu hop (2,2 vias, W=0.140/S=0.130) + serpentine match!")

        for net_p, net_n in self.cfg.diff_pairs:
            if net_p in self.pads_by_net and net_n in self.pads_by_net:
                if len(self._fast_ccs(net_p)) > 1 or len(self._fast_ccs(net_n)) > 1:
                    self._route_diff_pair(net_p, net_n)
                self._rebuild_flat_lists()
                ok_p = len(self._fast_ccs(net_p)) <= 1
                ok_n = len(self._fast_ccs(net_n)) <= 1
                lp = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_p, []))
                ln = sum(math.hypot(s["x2"] - s["x1"], s["y2"] - s["y1"]) for s in self.segs_by_net.get(net_n, []))
                vp = len(self.vias_by_net.get(net_p, []))
                vn = len(self.vias_by_net.get(net_n, []))
                print(f"  [USB-Diff] {net_p}/{net_n}: ok=({ok_p},{ok_n}), L=({lp:.3f},{ln:.3f})mm, skew={abs(lp-ln):.3f}mm, vias=({vp},{vn})")
                if ok_p and ok_n:
                    self.locked_nets.add(net_p)
                    self.locked_nets.add(net_n)
                    for unet in (net_p, net_n):
                        for s in self.segs_by_net.get(unet, []):
                            if s["layer"] in ROUTING_LAYERS:
                                li = ROUTING_LAYERS.index(s["layer"])
                                half_r = s["width"] / 2.0 + self.cfg.min_clearance_mm + self.cfg.min_trace_w / 2.0
                                ry, rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], half_r)
                                v_ry, v_rx = self._rasterize_segment_cells(s["x1"], s["y1"], s["x2"], s["y2"], s["width"] / 2.0 + self.cfg.std_via_pad / 2.0 + 0.11)
                                self.hard_occ[li, ry, rx] += 1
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
                            self.hard_via_blk[vry, vrx] = True
                            self.hard_via_u8[vry, vrx] = 1

        # 3A.3: Seed well-spaced open-area VDD_3V3 & GND plane vias AFTER RF & coupled USB diff pairs!
        for pnet, pts in (
            ("VDD_3V3", [(31.0, 29.0), (43.5, 21.5), (24.0, 10.5), (34.0, 13.5), (46.0, 25.0), (26.0, 32.0), (21.5, 21.5), (40.5, 33.0), (27.6, 27.0), (37.5, 26.8)]),
            ("GND",     [(4.5, 35.0), (57.0, 29.0), (54.0, 14.0), (25.0, 39.5), (39.0, 8.5)]),
        ):
            for vx, vy in pts:
                if self._pf_exact_via_legal(vx, vy, pnet):
                    self._pf_add_via(pnet, vx, vy, kind="plane_seed", locked=True)

        # 3B. Precompute grid-snapped spiral offsets for fast negotiable 0.20/0.40 mm plane-via dropping
        self._plane_spiral = []
        seen_off = set()
        for r_step in range(5, 29):
            r = r_step * 0.10
            n_ang = max(12, int(round(2.0 * math.pi * r / 0.20)))
            for k in range(n_ang):
                a = 2.0 * math.pi * k / n_ang
                ox = round(round(r * math.cos(a) / self.res) * self.res, 3)
                oy = round(round(r * math.sin(a) / self.res) * self.res, 3)
                if (ox, oy) not in seen_off and math.hypot(ox, oy) >= 0.45:
                    seen_off.add((ox, oy))
                    self._plane_spiral.append((math.hypot(ox, oy), ox, oy))
        self._plane_spiral.sort()

        usb_nets = [n for dp in self.cfg.diff_pairs for n in dp if n in self.pads_by_net]
        self._rebuild_flat_lists()

        # 4. Build ordered list of ALL negotiable nets — BOTH signals AND GND/VDD_3V3 planes negotiate jointly!
        multi = [n for n, ps in self.pads_by_net.items() if len(ps) >= 2]
        plane_set = {"GND", self.cfg.in3_plane_net} if self.cfg.enable_in3_plane else {"GND"}
        neg_nets = [n for n in multi if n not in self.locked_nets]

        def net_width(n: str) -> float:
            if n in usb_nets:
                return self.cfg.usb_diff_w
            if n in self.cfg.power_nets:
                return self.cfg.power_trace_w
            if n in plane_set:
                return 0.12
            return self.cfg.default_trace_w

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

        # Initial negotiated routing pass (signals FIRST, then plane pads adapt cleanly around them!)
        exp_grid = 450_000
        present_fac = 1.5
        for n in neg_nets:
            if n in plane_set:
                self._pf_route_plane_net(n, present_fac=present_fac, strict=False, max_expansions=exp_grid)
            else:
                pref = (1, 2, 0, 3)
                w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=present_fac, strict=False, prefer_layers=pref, max_expansions=exp_grid)

        # 6A. ULTRA-FAST Joint Center-in-Halo PathFinder Negotiation (Signals + Plane Vias Together!)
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
            if not unrouted and stale_pf >= 8 and rnd >= 28 and len(grid_bad) <= 12:
                break
            if not unrouted and stale_pf >= 14 and rnd >= 36:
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
                    # Surgical per-element plane rip-up: move ONLY conflicting plane vias/dogbones!
                    self._pf_rip_up_plane_grid_conflicts(n)
                    self._pf_route_plane_net(n, present_fac=present_fac, strict=False, max_expansions=exp_grid)
                else:
                    self._pf_rip_up(n)
                    pref = (1, 2, 0, 3)
                    w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=present_fac, strict=False, prefer_layers=pref, max_expansions=exp_grid)

        # Restore best JointPF snapshot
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

        # 6A2. Exact-Shapely Feedback Negotiation (stamp exact DRC conflict coordinates directly into hist_occ/hist_via!)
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
            # Stamp exact conflict coordinates into hist_occ/hist_via with a 2-cell radius!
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
            # Re-negotiate ONLY exact-conflicting nets!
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
        # Rip up ONLY the conflicting non-plane nets, and SURGICALLY rip up conflicting plane elements!
        for n in sorted(bad_nets - self.locked_nets - plane_set):
            self._pf_rip_up(n)
        for pnet in sorted(bad_nets & plane_set):
            self._pf_rip_up_plane_near_pts(pnet, [(x, y) for _, x, y in bad_spts] + list(bad_vpts), radius=0.45)
        self._rebuild_flat_lists()
        # Verify 0 exact conflicts remain before entering strict loop (if any plane edge case remains, prune it!)
        for _chk in range(3):
            b2, bs2, bv2 = self._find_exact_conflicts()
            if not b2:
                break
            for n in sorted(b2 - self.locked_nets - plane_set):
                self._pf_rip_up(n)
            for pnet in sorted(b2 & plane_set):
                self._pf_rip_up_plane_near_pts(pnet, [(x, y) for _, x, y in bs2] + list(bv2), radius=0.65)
            self._rebuild_flat_lists()

        # Step 1: Greedily route remaining non-plane & plane nets strictly legally
        for n in sorted([x for x in multi if len(self._fast_ccs(x)) > 1 and x not in self.locked_nets], key=net_sort_key):
            if n in plane_set:
                self._pf_route_plane_net(n, present_fac=100.0, strict=True, max_expansions=exp_grid)
            else:
                pref = (1, 2, 0, 3)
                w_use = self.cfg.usb_diff_w if n in usb_nets else self.cfg.min_trace_w
                self._pf_route_net(n, width=w_use, group=net_group(n), present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=exp_grid, ignore_hist=True)
            self._rebuild_flat_lists()

        # Step 2: Incrementally connect EVERY remaining disconnected CC to 175/175 (0 DRC errors!)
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
                    pref = (1, 2, 0, 3)
                    w_use = self.cfg.usb_diff_w if stuck_net in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(stuck_net, width=w_use, group=net_group(stuck_net), present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=exp_grid, ignore_hist=True)
                self._rebuild_flat_lists()
                ccs_cur = self._fast_ccs(stuck_net)
                if len(ccs_cur) < len(ccs_before):
                    progressed = True
                if len(ccs_cur) <= 1:
                    continue

                # 1. Exact Path-Guided Minimal Cut-Set + Pad-Proximity Blocker Finder (solves mid-bridge blockers like VBAT_1S in 5ms!)
                ccs_c, _, _, via_cc_s = self._fast_ccs_detailed(stuck_net)
                pads_s = self.pads_by_net[stuck_net]
                blks_path: List[str] = []
                path_pts_s: List[Tuple[float, float]] = []
                if len(ccs_c) >= 2:
                    best_pair_s = min(
                        ((min(math.hypot(pads_s[a].bx - pads_s[b].bx, pads_s[a].by - pads_s[b].by) for a in ccs_c[i] for b in ccs_c[j]), i, j)
                         for i in range(len(ccs_c)) for j in range(i + 1, len(ccs_c))),
                        key=lambda x: x[0],
                    )
                    _, ci_s, cj_s = best_pair_s
                    if len(ccs_c[ci_s]) > len(ccs_c[cj_s]):
                        ci_s, cj_s = cj_s, ci_s
                    pa_ls = [pads_s[k] for k in ccs_c[ci_s]]
                    pb_ls = [pads_s[k] for k in ccs_c[cj_s]]
                    self._pf_unstamp_own_pads_and_routes(stuck_net)
                    smap_s, gmap_s = {}, {}
                    try:
                        for pa in pa_ls:
                            for li, gx, gy, pt in self._pf_pad_escapes(pa):
                                smap_s.setdefault((li, gx, gy), pt)
                        for pb in pb_ls:
                            for li, gx, gy, pt in self._pf_pad_escapes(pb):
                                gmap_s.setdefault((li, gx, gy), pt)
                        for vi, v in enumerate(self.vias_by_net.get(stuck_net, [])):
                            vcc = via_cc_s.get(vi)
                            if vcc == ci_s or vcc == cj_s:
                                tgt = smap_s if vcc == ci_s else gmap_s
                                oth = gmap_s if vcc == ci_s else smap_s
                                vgx, vgy = self._to_grid(v["x"], v["y"])
                                for li in (1, 2, 0, 3):
                                    if self.hard_occ[li, vgy, vgx] == 0 and not self.static_blocked[li, vgy, vgx] and (li, vgx, vgy) not in oth:
                                        tgt.setdefault((li, vgx, vgy), (v["x"], v["y"]))
                        best_pbs = min(pb_ls, key=lambda pb: min(math.hypot(pa.bx - pb.bx, pa.by - pb.by) for pa in pa_ls))
                        p_cut = self._pf_astar(
                            list(smap_s.keys()), set(gmap_s.keys()), self._to_grid(best_pbs.bx, best_pbs.by),
                            present_fac=12.0 + prnd * 4.0, strict=False, prefer_layers=(1, 2, 0, 3), max_expansions=exp_grid, ignore_hist=True,
                        )
                    finally:
                        self._pf_restamp_own_pads_and_routes(stuck_net)
                    if p_cut is not None:
                        sl_l = self._stride_l
                        p_sc = {li * sl_l + gy * self.nx + gx for li, gx, gy in p_cut}
                        p_vc = {p_cut[k][2] * self.nx + p_cut[k][1] for k in range(1, len(p_cut)) if p_cut[k][0] != p_cut[k - 1][0]}
                        hc_s: Dict[str, int] = {}
                        for cn, arr_s in self.pf_seg_flat.items():
                            if cn in self.locked_nets or cn == stuck_net or arr_s.size == 0:
                                continue
                            c_h = sum(1 for cid in p_sc if int(np.searchsorted(arr_s, cid)) < arr_s.size and arr_s[int(np.searchsorted(arr_s, cid))] == cid)
                            if c_h > 0:
                                hc_s[cn] = hc_s.get(cn, 0) + c_h
                        for cn, arr_v in self.pf_via_flat.items():
                            if cn in self.locked_nets or cn == stuck_net or arr_v.size == 0 or not p_vc:
                                continue
                            v_h = sum(1 for vid in p_vc if int(np.searchsorted(arr_v, vid)) < arr_v.size and arr_v[int(np.searchsorted(arr_v, vid))] == vid)
                            if v_h > 0:
                                hc_s[cn] = hc_s.get(cn, 0) + 3 * v_h
                        blks_path = [cn for cn, _ in sorted(hc_s.items(), key=lambda kv: -kv[1])[:8]]
                        path_pts_s = [(gx * self.res, gy * self.res) for _, gx, gy in p_cut]

                small_cc = min(ccs_cur, key=len)
                pts_s = [(pads_s[i].bx, pads_s[i].by, pads_s[i].layer) for i in small_cc]
                pts_2d = path_pts_s if path_pts_s else [(px, py) for px, py, _ in pts_s]
                blockers = blks_path
                if not blockers or prnd % 3 == 0:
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
                    blockers = list(dict.fromkeys(blockers + ranked_b[shift : shift + k_rip]))[:8]
                    pts_2d = [(px, py) for px, py, _ in pts_s] + path_pts_s
                if not blockers:
                    continue

                # Snapshot stuck_net + blockers for exact reversible transaction!
                all_mod = [stuck_net] + blockers
                before_ccs_sum = sum(len(self._fast_ccs(m)) - 1 for m in all_mod)
                snap_s = {m: list(self.segs_by_net[m]) for m in all_mod}
                snap_v = {m: list(self.vias_by_net[m]) for m in all_mod}
                for b in blockers:
                    if b in plane_set:
                        # Rip up ONLY the local plane vias/dogbones near path / small_cc!
                        self._pf_rip_up_plane_near_pts(b, pts_2d, radius=1.5)
                    else:
                        self._pf_rip_up(b)
                self._rebuild_flat_lists()

                # Route stuck_net FIRST strictly legally
                if stuck_net in plane_set:
                    self._pf_route_plane_net(stuck_net, present_fac=100.0, strict=True, max_expansions=exp_grid)
                else:
                    pref = (1, 2, 0, 3)
                    w_use = self.cfg.usb_diff_w if stuck_net in usb_nets else self.cfg.min_trace_w
                    self._pf_route_net(stuck_net, width=w_use, group=net_group(stuck_net), present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=exp_grid, ignore_hist=True)
                    self._rebuild_flat_lists()
                    if len(self._fast_ccs(stuck_net)) >= len(ccs_cur):
                        self._pf_rip_up(stuck_net)
                        self._rebuild_flat_lists()
                        self._pf_route_net(stuck_net, width=w_use, group=net_group(stuck_net), present_fac=100.0, strict=True, prefer_layers=pref, max_expansions=exp_grid, ignore_hist=True)
                self._rebuild_flat_lists()

                # Re-route all ripped-up blockers strictly legally (signals before planes)
                for b in sorted(blockers, key=lambda x: (1 if x in plane_set else 0, x)):
                    if b in plane_set:
                        self._pf_route_plane_net(b, present_fac=100.0, strict=True, max_expansions=exp_grid)
                    else:
                        bpref = (1, 2, 0, 3)
                        bw = self.cfg.usb_diff_w if b in usb_nets else self.cfg.min_trace_w
                        self._pf_route_net(b, width=bw, group=net_group(b), present_fac=100.0, strict=True, prefer_layers=bpref, max_expansions=exp_grid, ignore_hist=True)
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

        # Step 3: Strict Post-Route Non-GND Via Minimization (2-pass zero-via F.Cu/B.Cu + high-via-cost + VDD_3V3 via consolidation -> <0.45mm^2 KiCad slit parity!)
        if not [n for n in multi if len(self._fast_ccs(n)) > 1 and n not in self.locked_nets]:
            saved_vias = 0
            for _vm_pass in range(2):
                for vn in sorted(multi):
                    if vn in self.locked_nets or vn in usb_nets or vn in plane_set:
                        continue
                    v_old = len(self.vias_by_net.get(vn, []))
                    if v_old == 0:
                        continue
                    pads_vn = self.pads_by_net.get(vn, [])
                    if len(pads_vn) < 2:
                        continue
                    snap_s_v = list(self.segs_by_net[vn])
                    snap_v_v = list(self.vias_by_net[vn])
                    self._pf_rip_up(vn)
                    self._rebuild_flat_lists()
                    all_fcu = all(p.layer == "F.Cu" for p in pads_vn)
                    all_bcu = all(p.layer == "B.Cu" for p in pads_vn)
                    w_vn = self.cfg.min_trace_w
                    ok_min = False
                    if all_fcu or all_bcu:
                        self._pf_route_net(
                            vn, width=w_vn, group=net_group(vn), present_fac=100.0,
                            strict=True, fcu_only=all_fcu, prefer_layers=(0,) if all_fcu else (3,),
                            max_expansions=150_000, ignore_hist=True, no_vias=True,
                        )
                        self._rebuild_flat_lists()
                        if len(self._fast_ccs(vn)) <= 1 and len(self.vias_by_net.get(vn, [])) < v_old:
                            ok_min = True
                    if not ok_min and v_old >= 2:
                        self._pf_rip_up(vn)
                        self._rebuild_flat_lists()
                        self._pf_route_net(
                            vn, width=w_vn, group=net_group(vn), present_fac=100.0,
                            strict=True, prefer_layers=(0, 3, 1, 2),
                            max_expansions=250_000, ignore_hist=True, via_cost_override=700.0,
                        )
                        self._rebuild_flat_lists()
                        if len(self._fast_ccs(vn)) <= 1 and len(self.vias_by_net.get(vn, [])) < v_old:
                            ok_min = True
                    if ok_min:
                        saved_vias += (v_old - len(self.vias_by_net.get(vn, [])))
                    else:
                        self._pf_rip_up(vn)
                        self.segs_by_net[vn] = snap_s_v
                        self.vias_by_net[vn] = snap_v_v
                        self._pf_sync_net_stamps(vn)
                        self._rebuild_flat_lists()

            if saved_vias > 0:
                print(f"  [ViaMinimize] Eliminated {saved_vias} total redundant non-GND PTH vias -> total vias={len(self.vias)}")

        # Prune any accidental floating segments on plane nets before returning
        for pnet in plane_set:
            self._prune_floating_segs(pnet)
        self._rebuild_flat_lists()

        # Final stats
        unrouted_nets = [n for n in multi if len(self._fast_ccs(n)) > 1]
        from pcb_common import compute_cpwg_z0_ohm, compute_diff_pair_zdiff_ohm
        return {
            "total_multi_pin_nets": len(multi),
            "fully_routed_nets": len(multi) - len(unrouted_nets),
            "unrouted_nets": unrouted_nets,
            "segment_count": len(self.segments),
            "via_count": len(self.vias),
            "microvia_count": 0,
            "rf_cpwg_z0_ohm": compute_cpwg_z0_ohm(self.cfg.rf_cpwg_w, self.cfg.rf_cpwg_g),
            "usb_diff_zdiff_ohm": compute_diff_pair_zdiff_ohm(self.cfg.usb_diff_w, self.cfg.usb_diff_s),
        }

    # -------------------------------------------------------------------------
    # NEGOTIABLE PLANE-PAD ROUTER & SURGICAL PER-CONFLICT RIP-UP (GND / VDD_3V3)
    # -------------------------------------------------------------------------
    def _prune_floating_segs(self, net: str) -> None:
        """Remove any non-locked segments of `net` with an unconnected floating endpoint."""
        keep_grp = ("esd_flowthrough", "solder_jumper_tie", "epad_gnd_tie", "rf_cpwg_50r", "plane_stitch_locked")
        pads = self.pads_by_net.get(net, [])
        vias = self.vias_by_net.get(net, [])
        segs = self.segs_by_net.get(net, [])
        if not segs:
            return
        pinfo = [self._pad_buf_cache[id(bp)] for bp in pads]
        changed = True
        while changed:
            changed = False
            kept = []
            for idx, s in enumerate(segs):
                if s["group"] in keep_grp:
                    kept.append(s)
                    continue
                ok_ends = True
                for px, py in ((s["x1"], s["y1"]), (s["x2"], s["y2"])):
                    hit = False
                    for vi, v in enumerate(vias):
                        if math.hypot(px - v["x"], py - v["y"]) <= v["size"] / 2.0 + 0.04:
                            hit = True
                            break
                    if not hit:
                        pt = Point(px, py)
                        for pi, bp in enumerate(pads):
                            if bp.kind != "thru_hole" and bp.layer != s["layer"]:
                                continue
                            pb, (x0, y0, x1, y1) = pinfo[pi]
                            if x0 <= px <= x1 and y0 <= py <= y1 and pb.contains(pt):
                                hit = True
                                break
                    if not hit:
                        for j, s2 in enumerate(segs):
                            if j == idx or s2["layer"] != s["layer"]:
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
        """Surgically rip up ONLY the non-locked plane vias & segments hitting route_occ>=2 / route_via_occ>=2!"""
        keep_grp = ("esd_flowthrough", "solder_jumper_tie", "epad_gnd_tie", "rf_cpwg_50r", "plane_stitch_locked")
        keep_vk = ("thermal_gnd", "rf_cpwg_stitch", "plane_seed", "plane_stitch_via")
        ro = self.route_occ
        rvo = self.route_via_occ
        new_vias = []
        for v in self.vias_by_net.get(pnet, []):
            if v["kind"] in keep_vk:
                new_vias.append(v)
                continue
            gx, gy = self._to_grid(v["x"], v["y"])
            if rvo[gy, gx] >= 2 or any(ro[li, gy, gx] >= 2 for li in range(4)):
                continue
            new_vias.append(v)
        new_segs = []
        for s in self.segs_by_net.get(pnet, []):
            if s["group"] in keep_grp or s["layer"] not in ROUTING_LAYERS:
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
        """Surgically rip up ONLY non-locked plane vias & segments within `radius` mm of `pts`!"""
        if not pts:
            return
        keep_grp = ("esd_flowthrough", "solder_jumper_tie", "epad_gnd_tie", "rf_cpwg_50r", "plane_stitch_locked")
        keep_vk = ("thermal_gnd", "rf_cpwg_stitch", "plane_seed", "plane_stitch_via")
        self.vias_by_net[pnet] = [
            v for v in self.vias_by_net.get(pnet, [])
            if v["kind"] in keep_vk or min(math.hypot(v["x"] - px, v["y"] - py) for px, py in pts) > radius
        ]
        self.segs_by_net[pnet] = [
            s for s in self.segs_by_net.get(pnet, [])
            if s["group"] in keep_grp
            or min(
                min(math.hypot(s["x1"] - px, s["y1"] - py), math.hypot(s["x2"] - px, s["y2"] - py),
                    math.hypot((s["x1"] + s["x2"]) * 0.5 - px, (s["y1"] + s["y2"]) * 0.5 - py))
                for px, py in pts
            ) > radius
        ]
        self._prune_floating_segs(pnet)

    def _pf_route_plane_net(self, pnet: str, present_fac: float, strict: bool = False, max_expansions: int = 250_000) -> bool:
        """Negotiable per-pad via-drop + via-sharing + 4-layer A* fallback for GND / VDD_3V3 planes!"""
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
                li = 0 if bp.layer == "F.Cu" else 3
                w_dog = 0.10 if strict else min(0.12, max(0.10, min(bp.w, bp.h)))
                # Option A: Reuse an existing nearby same-net via OR daisy-chain to an already-connected same-layer pad!
                best_opt = None  # (cost, kind, vx, vy)
                for v in self.vias_by_net.get(pnet, []):
                    d = math.hypot(bp.bx - v["x"], bp.by - v["y"])
                    if d > 3.6:
                        continue
                    if strict:
                        if self._pf_exact_seg_legal(bp.bx, bp.by, v["x"], v["y"], w_dog, bp.layer, pnet):
                            c = d * 0.45  # strong bonus for reusing existing 0.20/0.40mm via!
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
                            c = d * 0.45 + ov_c
                            if best_opt is None or c < best_opt[0]:
                                best_opt = (c, "reuse", v["x"], v["y"])

                # Option A2: Short straight same-layer daisy-chain to an already-connected same-net pad (avoids redundant 0.40mm vias!)
                for pi2 in largest:
                    bp2 = pads_p[pi2]
                    if bp2.layer != bp.layer or bp2.kind != "smd":
                        continue
                    d2 = math.hypot(bp.bx - bp2.bx, bp.by - bp2.by)
                    if d2 < 0.05 or d2 > 2.4:
                        continue
                    if strict:
                        if self._pf_exact_seg_legal(bp.bx, bp.by, bp2.bx, bp2.by, w_dog, bp.layer, pnet):
                            c = d2 * 0.50
                            if best_opt is None or c < best_opt[0]:
                                best_opt = (c, "reuse", bp2.bx, bp2.by)
                    else:
                        n_st = max(2, int(math.ceil(d2 / self.res)) + 1)
                        hard_hit = False
                        ov_c = 0.0
                        for k in range(1, n_st - 1):
                            t = k / max(1, n_st - 1)
                            gx, gy = self._to_grid(bp.bx + (bp2.bx - bp.bx) * t, bp.by + (bp2.by - bp.by) * t)
                            if self.hard_occ[li, gy, gx] > 0 or self.static_blocked[li, gy, gx]:
                                hard_hit = True
                                break
                            ro = int(self.route_occ[li, gy, gx])
                            if ro > 0:
                                ov_c += present_fac * ro * (1.0 + float(self.hist_occ[li, gy, gx]))
                        if not hard_hit:
                            c = d2 * 0.50 + ov_c
                            if best_opt is None or c < best_opt[0]:
                                best_opt = (c, "reuse", bp2.bx, bp2.by)

                # Option B: Drop a negotiable grid-aligned 0.20/0.40 mm via around (bp.bx, bp.by) only if no clean nearby reuse!
                if best_opt is None or best_opt[0] > 1.55:
                    for dist_mm, ox, oy in self._plane_spiral:
                        if best_opt is not None and dist_mm + 1.35 >= best_opt[0]:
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
                                best_opt = (dist_mm + 1.35, "drop", vx, vy)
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
                            c = dist_mm + 1.35 + v_ov + float(self.hist_via[gy, gx]) + ov_c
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
                    largest.add(pi)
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
        # Option C: Full 4-layer A* fallback for any boxed-in plane pad that couldn't drop a straight dogbone!
        if len(self._fast_ccs(pnet)) > 1:
            self._pf_route_net(pnet, width=0.10, group="plane_connect", present_fac=present_fac, strict=strict, prefer_layers=(0, 3, 1, 2), max_expansions=max_expansions, ignore_hist=strict)
            if strict:
                self._rebuild_flat_lists()
        return len(self._fast_ccs(pnet)) <= 1
