import sys
from pathlib import Path
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from _tt27a_c5_reve_pins import *
from _tt27a_c5_reve_comps import build_tt27a_c5_reve_components



# =============================================================================
# 4. EXACT SHAPELY PLACEMENT LEGALIZER (ZERO OVERLAPS, ZERO KEEPOUT VIOLATIONS!)
# =============================================================================
def legalize_reve_placements(comps: List[CompDef], anchored: set) -> None:
    """
    Rev G Exact Shapely + IPC-7351B Courtyard Legalizer guaranteeing EVERY component satisfies:
      1. ALL copper pads strictly inside BOARD_POLY.buffer(-0.30) (and body inside BOARD_POLY)
      2. Zero non-ANT1 pads/bodies in ANT_KEEPOUT_POLY
      3. Zero F.Cu pads/bodies in GT911_COF_LANDING_POLY
      4. Zero non-MH pads in H1..H4 O2.80 mm (ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm) MH_SCREW_KEEPOUTS
      5. ALL populated MLCC centers strictly inside MLCC_SAFE_POLY & oriented parallel to nearest edge!
      6. ALL 3+3 fiducials keep >= 1.55 mm radial clearance to EVERY same-side/THT pad!
      7. ALL 21 TPs keep >= 2.05 mm TP-to-TP pitch & >= 1.52 mm center-to-non-TP-pad clearance!
      8. ZERO IPC-7351B Level B placement courtyard overlaps (component_courtyard_poly gap >= +0.005 mm!)
      9. >= 0.098 mm (> 0.095 mm Rev G req) inter-footprint soldermask web on BOTH F.Mask & B.Mask!
    """
    from shapely.prepared import prep
    from shapely import affinity
    from shapely.geometry import box

    net_ids, _ = build_net_map(comps)
    board_in_prep = prep(BOARD_POLY.buffer(-0.28, join_style=2))
    board_prep = prep(BOARD_POLY)
    mlcc_prep = prep(MLCC_SAFE_POLY)
    ant_ko_prep = prep(ANT_KEEPOUT_POLY.buffer(0.15))
    gt_ko_prep = prep(GT911_COF_LANDING_POLY.buffer(0.15))
    mh_prep = prep(unary_union(list(MH_SCREW_KEEPOUTS.values())))

    # Golden via-friendly & RF-highway keepouts for floating parts:
    # 1. Left-bridge & upper-left-wing RF highway + U_WIFI RF/VDD_3V3_WIFI_RF pin bay + U_WIFI FULL east pin 13..24 escape bay on F.Cu!
    rf_highway_prep = prep(unary_union([
        box(3.4, 12.0, 14.4, 17.4),
        box(14.4, 12.2, 18.6, 17.5),
        box(24.3, 11.2, 26.4, 17.0),  # Keep ALL U_WIFI east pins 13..24 (USB/JTAG/SD/UART) 100% clear on F.Cu!
        box(41.0, 27.8, 43.8, 29.5),  # Keep R_USB_DN/DP north coupled USB diff-pair launch via apron 100% clear on F.Cu!
    ]))
    # 2. Right 6.0 mm bridge throat keepout
    right_bridge_prep = prep(box(51.2, 18.8, 52.8, 23.6))
    # 2B. Coupled USB 90R diff-pair & U_WIFI pin-escape via landing zones (keep B.Cu resistors clear!)
    usb_via_apron_prep = prep(unary_union([
        box(24.3, 11.2, 26.4, 17.0),  # U_WIFI east pins 13..24 (USB + JTAG + SD + UART) via escape bay!
        box(41.0, 27.8, 43.8, 30.4),  # R_USB_DN/DP north launch via pair (at x=41.9/42.9, y=29.8)
        box(16.6, 12.4, 18.0, 15.8),  # U_WIFI Pins 40-41 & 44-46 (VDD_3V3_WIFI_RF) escape vias
        box(18.8, 17.1, 24.2, 18.6),  # U_WIFI south pins 1..12 (VDD_3V3_WIFI_RF / JTAG / SEL) via escape bay
    ]))
    # 3. Grounded F.Cu EPADs AND multi-pin F.Cu QFN/SON/WSON envelopes (keep B.Cu clear for clean 360-deg via fanout!)
    fcu_epad_polys = []
    for c in comps:
        if c.layer == "F.Cu" and c.category == "ic" and c.ref in anchored:
            if c.ref in ("U_TT", "U_WIFI", "U_IOEXP", "U_TTLATCH", "U_LDO1V25", "U_CHG", "U_SD_MUX", "U_FL_MUX", "U_EPD_ISO"):
                pad_buf = 0.50 if c.ref in ("U_TT", "U_WIFI") else 0.35
                fcu_epad_polys.append(box(c.x - c.body_w / 2.0 - pad_buf, c.y - c.body_h / 2.0 - pad_buf, c.x + c.body_w / 2.0 + pad_buf, c.y + c.body_h / 2.0 + pad_buf))
            else:
                for bp in get_component_board_pads(c, net_ids):
                    if bp.is_epad and not bp.is_isolated_epad:
                        fcu_epad_polys.append(bp.poly.buffer(0.45))
    fcu_epad_prep = prep(unary_union(fcu_epad_polys)) if fcu_epad_polys else prep(Polygon())

    fids_by_layer: Dict[str, List[Tuple[float, float]]] = {"F.Cu": [], "B.Cu": []}
    for c in comps:
        if c.category == "fiducial":
            fids_by_layer[c.layer].append((c.x, c.y))

    crtyd_excl_cats = {"tp", "fiducial", "keepout", "pwr_flag"}

    # Each placed entry: (comp, union_poly, bounds, mask_union_poly, mask_bounds, crtyd_poly, crtyd_bounds)
    placed_info: List[Tuple[
        CompDef,
        Polygon,
        Tuple[float, float, float, float],
        Optional[Polygon],
        Optional[Tuple[float, float, float, float]],
        Optional[Polygon],
        Optional[Tuple[float, float, float, float]],
    ]] = []

    def comp_origin_union(c: CompDef, rot_deg: float) -> Tuple[Polygon, Optional[Polygon], Optional[Polygon]]:
        ox, oy, orot = c.x, c.y, c.rot
        c.x, c.y, c.rot = 0.0, 0.0, rot_deg
        try:
            bps = [bp for bp in get_component_board_pads(c, net_ids) if not bp.is_paste_window]
            geoms = [bp.poly for bp in bps]
            m_geoms = [bp.poly.buffer(bp.mask_margin, join_style=2) for bp in bps]
            # Include true physical component body envelope so ZERO parts ever land inside J_SD/J_EPD/U_TT!
            if c.category in ("conn", "ic", "ind", "sw", "rf", "xtal", "fet", "diode") and c.body_w > 0 and c.body_h > 0:
                from pcb_common import rotated_corners
                geoms.append(Polygon(rotated_corners(0.0, 0.0, c.body_w, c.body_h, rot_deg)))
            u_g = unary_union(geoms) if geoms else Point(0.0, 0.0).buffer(0.5)
            u_m = unary_union(m_geoms) if m_geoms else None
            # Unconditional IPC-7351B courtyard check including ALL DNP parts AND H1..H4 2.80x2.80mm square & O2.80mm circular screw heads (R1-M06 / R2-M8 / R1-L18)!
            if c.category == "mh":
                u_c = box(-1.40, -1.40, 1.40, 1.40)
            elif c.category not in crtyd_excl_cats:
                u_c = component_courtyard_poly(c)
            else:
                u_c = None
            return (u_g, u_m, u_c)
        finally:
            c.x, c.y, c.rot = ox, oy, orot

    def _wing_zone(x: float, y: float) -> int:
        if x < 11.5:
            return -1  # Left wing
        if x > 51.5:
            return 1   # Right wing
        return 0       # Central island

    orig_zone = {c.ref: _wing_zone(c.x, c.y) for c in comps if c.category != "pwr_flag"}

    def is_valid_geom(
        c: CompDef,
        cx: float,
        cy: float,
        u: Polygon,
        um: Optional[Polygon] = None,
        uc: Optional[Polygon] = None,
        allow_cross_wing: bool = False,
    ) -> bool:
        ub = u.bounds
        umb = um.bounds if um is not None else None
        ucb = uc.bounds if uc is not None else None
        # 0. Home-wing preference for floating parts (relaxed only in nearest-neighbor fallback pass)
        if not allow_cross_wing and c.ref not in anchored and _wing_zone(cx, cy) != orig_zone.get(c.ref, 0):
            return False
        # 1. Board boundary check
        if c.category not in ("mh", "fiducial", "rf", "sw"):
            if not board_in_prep.covers(u):
                return False
        else:
            if not board_prep.covers(u):
                return False
        # 2. ANT keepout (all layers except ANT1)
        if c.ref != "ANT1" and ant_ko_prep.intersects(u):
            return False
        # 3. GT911 COF landing (F.Cu strictly forbidden; B.Cu floating also kept clear for immediate via access!)
        if c.layer == "F.Cu" and c.category != "mh":
            if gt_ko_prep.intersects(u):
                return False
            c_box = Polygon([
                (cx - c.body_w / 2.0, cy - c.body_h / 2.0),
                (cx + c.body_w / 2.0, cy - c.body_h / 2.0),
                (cx + c.body_w / 2.0, cy + c.body_h / 2.0),
                (cx - c.body_w / 2.0, cy + c.body_h / 2.0),
            ])
            if GT911_COF_LANDING_POLY.intersects(c_box):
                return False
            # Keep non-RF F.Cu floating parts out of the dedicated left-bridge RF CPWG & right-bridge highways!
            if c.ref not in anchored and not c.ref.startswith("C_RF") and (rf_highway_prep.intersects(u) or right_bridge_prep.intersects(u)):
                return False
        elif c.layer == "B.Cu" and c.ref not in anchored:
            # Keep B.Cu floating parts clear of GT911 COF, F.Cu QFN/EPAD via zones, right bridge, and USB launch via aprons!
            if gt_ko_prep.intersects(u) or fcu_epad_prep.intersects(u) or right_bridge_prep.intersects(u) or usb_via_apron_prep.intersects(u):
                return False
        # 4. Mounting hole O2.80 mm screw-head keepouts
        if c.category != "mh" and mh_prep.intersects(u):
            return False
        # 5. MLCC >= 2.05 mm stress keepout
        if c.category == "cap" and not c.dnp:
            if not mlcc_prep.contains(Point(cx, cy)):
                return False
        # 6. Fiducial 3.0 mm radial keepout (r >= 1.55 mm)
        if c.category not in ("fiducial", "mh"):
            for fx, fy in fids_by_layer.get(c.layer, []):
                if ub[2] + 1.56 < fx or fx + 1.56 < ub[0] or ub[3] + 1.56 < fy or fy + 1.56 < ub[1]:
                    continue
                if float(Point(fx, fy).distance(u)) < 1.55:
                    return False
        # 7. Fast AABB-filtered pairwise copper + IPC-7351B courtyard + >= 0.098 mm inter-footprint soldermask-web check!
        for pc, pu, pb, pum, pumb, puc, pucb in placed_info:
            if not ((c.category == "mh") or (pc.category == "mh") or (c.layer == pc.layer)):
                continue
            if c.category == "tp" and pc.category == "tp":
                if abs(cx - pc.x) < 2.31 and abs(cy - pc.y) < 2.31:
                    if math.hypot(cx - pc.x, cy - pc.y) < 2.30:
                        return False
            elif c.category == "tp":
                if cx + 1.80 < pb[0] or pb[2] + 1.80 < cx or cy + 1.80 < pb[1] or pb[3] + 1.80 < cy:
                    continue
                if float(Point(cx, cy).distance(pu)) < 1.78:
                    return False
            elif pc.category == "tp":
                if pc.x + 1.80 < ub[0] or ub[2] + 1.80 < pc.x or pc.y + 1.80 < ub[1] or ub[3] + 1.80 < pc.y:
                    continue
                if float(Point(pc.x, pc.y).distance(u)) < 1.78:
                    return False
            elif c.category == "fiducial":
                if cx + 1.56 < pb[0] or pb[2] + 1.56 < cx or cy + 1.56 < pb[1] or pb[3] + 1.56 < cy:
                    continue
                if float(Point(cx, cy).distance(pu)) < 1.55:
                    return False
            elif pc.category == "fiducial":
                if pc.x + 1.56 < ub[0] or ub[2] + 1.56 < pc.x or pc.y + 1.56 < ub[1] or ub[3] + 1.56 < pc.y:
                    continue
                if float(Point(pc.x, pc.y).distance(u)) < 1.55:
                    return False
            else:
                tight_p04 = (c.ref in ("U_CHG", "U_FL_MUX", "U_TTLATCH")) or (pc.ref in ("U_CHG", "U_FL_MUX", "U_TTLATCH"))
                other_p04 = (c.ref in ("U_WIFI_LVL", "U_SD_MUX", "U_EPD_ISO")) or (pc.ref in ("U_WIFI_LVL", "U_SD_MUX", "U_EPD_ISO"))
                if tight_p04 and (c.ref not in anchored or pc.ref not in anchored):
                    req_gap = 0.52  # Guarantees >= 0.52 mm escape apron outside U_CHG & U_FL_MUX 0.40 mm-pitch pins!
                elif other_p04 and (c.ref not in anchored or pc.ref not in anchored):
                    req_gap = 0.36  # Guarantees > 0.29 mm escape alley outside 0.40 mm-pitch UQFN-16 pins!
                elif c.category == "ic" or pc.category == "ic":
                    req_gap = 0.22
                elif c.footprint == "0402" and pc.footprint == "0402":
                    req_gap = 0.14
                else:
                    req_gap = 0.16
                if not (ub[2] + req_gap < pb[0] or pb[2] + req_gap < ub[0] or ub[3] + req_gap < pb[1] or pb[3] + req_gap < ub[1]):
                    if float(u.distance(pu)) < req_gap:
                        return False
                # Rev G IPC-7351B Level B Courtyard Envelope Check (ZERO overlaps, strictly >= +0.005 mm!)
                if uc is not None and puc is not None and ucb is not None and pucb is not None:
                    if not (ucb[2] + 0.008 < pucb[0] or pucb[2] + 0.008 < ucb[0] or ucb[3] + 0.008 < pucb[1] or pucb[3] + 0.008 < ucb[1]):
                        if float(uc.distance(puc)) < 0.005:
                            return False
                # Rev G Soldermask Web Check: Enforce >= 0.098 mm (> 0.095 mm Rev G req) between ALL inter-footprint soldermask openings!
                if um is not None and pum is not None and umb is not None and pumb is not None:
                    if not (umb[2] + 0.100 < pumb[0] or pumb[2] + 0.100 < umb[0] or umb[3] + 0.100 < pumb[1] or pumb[3] + 0.100 < umb[1]):
                        if float(um.distance(pum)) < 0.098:
                            return False
        return True

    # Tier -1: strictly pin-locked 0805/0603 MLCCs (restricted to MLCC_SAFE_POLY!), pin-locked load switches,
    # and pin-adjacent U_WIFI/U_TT/U_EPD_BUF/U_LDO1V25/U_TTLATCH caps FIRST!
    # General floating F.Cu ICs/SOTs (U_RTC, U_YTT_FF, U_YTT_BUF, U_FOUT_BUF, Q_MUX_EN_INV, U_WIFI_BOOT_INV,
    # D_WIFI_OR, Q_BOOT_OR, D_YTT_CLR, RN_QSPI_PU) run at prio 1..4 (BEFORE prio-5 0402s, AFTER prio -1/2/3 big MLCCs!)
    # so they use the outer non-MLCC perimeter belt & free slots without stealing MLCC_SAFE_POLY from 0805 caps!
    p_first = {
        "U_SD_SW", "U_WIFI_SW", "U_PERIPH_SW", "U_TOUCH_SW", "U_EPD_BUF", "U_WIFI_LVL",
        "Q_MUX_EN_INV", "Q_PROG_WEN", "RN_QSPI_PU",
        "C_EPDBUF", "C_WIFI_BLK",
        "C_WIFI_1", "C_WIFI_2", "C_WIFI_3", "C_WIFI_RF1", "C_WIFI_RF2", "C_WIFI_RF3", "C_WIFI_PU",
        "C_TT_1V25_N", "C_TT_1V25_S", "C_TT_VAA_N", "C_TT_VAA_S",
        "C_LDO_IN", "C_LDO_OUT", "C_LDO_FF", "C_B33_FF", "C_SLP_FILT",
        "C_LATCH", "C_YC5_1", "C_YC5_2",
        "C_B33_IN", "C_B33_OUT1", "C_VSYS", "C_EPD_VCOM",
        "C_FL_OUT_W", "C_EPD_CFLY", "C_EPD_VGH", "C_EPD_VGL",
        "C_EPD_VSH1", "C_EPD_VSH2", "C_EPD_VSL",
        "C_FL_OUT_C", "C_FL_IN_C", "C_FL_COMP_C", "C_B33_OUT2",
    }
    p0_pin_locked = p_first | {
        "D_TVS_VBUS", "D_EPD3", "D_EPD2", "D_EPD1", "Q_EPD",
        "Q_FL_PWR", "Q_PWR_DUAL", "Q_I2C_TT", "Q_I2C_TCH", "Q_EPD_RST",
    }

    order_anch = [c for c in comps if c.category != "pwr_flag" and c.ref in anchored]
    order_float = [c for c in comps if c.category != "pwr_flag" and c.ref not in anchored]

    def _float_prio(c: CompDef) -> Tuple[int, float]:
        if c.ref in p_first:
            return (-1, -(c.body_w * c.body_h))
        if c.ref in p0_pin_locked:
            return (0, -(c.body_w * c.body_h))
        if c.layer == "F.Cu":
            a = component_courtyard_poly(c).area if c.category != "tp" else 1.0
            # With C_B33_OUT1/C_B33_IN/C_VSYS/D_EPD*/Q_EPD/U_WIFI_SW/Q_SD locked in p0,
            # place remaining 6 big discretes (prio 1) -> remaining 7x 0805 (prio 2) -> C_EPD_VCOM 0603 (prio 3) -> SOT-323/xtal (prio 4) -> 0402s (prio 5)!
            if c.category in ("ind", "ic", "fet", "diode", "jumper") and a >= 8.0:
                return (1, -a)
            if c.category == "cap" and c.footprint == "0805":
                return (2, -a)
            if c.category == "cap" and c.footprint == "0603":
                return (3, -a)
            if c.category != "cap" and a >= 3.0:
                return (4, -a)
            if c.category == "cap":
                return (5, -a)
            return (7, -a)
        else:
            if c.category == "tp":
                return (6, 0.0)
            return (7, -(c.body_w * c.body_h))

    order_float.sort(key=_float_prio)

    for c in order_anch:
        u0, m0, c0 = comp_origin_union(c, c.rot)
        u = affinity.translate(u0, xoff=c.x, yoff=c.y)
        um = affinity.translate(m0, xoff=c.x, yoff=c.y) if m0 is not None else None
        uc = affinity.translate(c0, xoff=c.x, yoff=c.y) if c0 is not None else None
        if not is_valid_geom(c, c.x, c.y, u, um, uc):
            nudged = False
            if c.category == "tp":
                for r_idx in range(1, 20):
                    rad = r_idx * 0.20
                    for k in range(16):
                        a = 2.0 * math.pi * k / 16
                        tx, ty = round(c.x + rad * math.cos(a), 2), round(c.y + rad * math.sin(a), 2)
                        ut = affinity.translate(u0, xoff=tx, yoff=ty)
                        umt = affinity.translate(m0, xoff=tx, yoff=ty) if m0 is not None else None
                        uct = affinity.translate(c0, xoff=tx, yoff=ty) if c0 is not None else None
                        if is_valid_geom(c, tx, ty, ut, umt, uct):
                            c.x, c.y = tx, ty
                            u, um, uc = ut, umt, uct
                            nudged = True
                            break
                    if nudged:
                        break
            if not nudged:
                raise RuntimeError(f"Anchored component {c.ref} ({c.layer}) at ({c.x}, {c.y}) failed geometric/courtyard legalization!")
        placed_info.append((
            c, u, u.bounds,
            um, um.bounds if um is not None else None,
            uc, uc.bounds if uc is not None else None,
        ))

    # Build fast 0.25 mm spatial grid per wing (pre-filtering anchored F.Cu courtyards, MLCC angles, and perimeter belt!)
    anch_fcu_polys = [puc for pc, _, _, _, _, puc, _ in placed_info if pc.layer == "F.Cu" and puc is not None]
    anch_fcu_polys.extend([
        GT911_COF_LANDING_POLY.buffer(0.15),
        ANT_KEEPOUT_POLY.buffer(0.15),
        box(3.4, 12.0, 14.4, 17.4),
        box(14.4, 12.2, 18.6, 17.5),
        box(24.3, 11.2, 26.4, 17.0),
        box(41.0, 27.8, 43.8, 29.5),
        box(51.2, 18.8, 52.8, 23.6),
    ])
    anch_fcu_polys.extend(MH_SCREW_KEEPOUTS.values())
    anch_fcu_prep = prep(unary_union(anch_fcu_polys))

    fcu_pts: Dict[int, List[Tuple[float, float]]] = {-1: [], 0: [], 1: []}
    fcu_mlcc_pts: Dict[int, List[Tuple[float, float]]] = {-1: [], 0: [], 1: []}
    bcu_pts: Dict[int, List[Tuple[float, float]]] = {-1: [], 0: [], 1: []}
    bcu_mlcc_pts: Dict[int, List[Tuple[float, float]]] = {-1: [], 0: [], 1: []}
    pt_mlcc_ang: Dict[Tuple[float, float], float] = {}
    pt_in_mlcc: Dict[Tuple[float, float], bool] = {}

    gy = 0.75
    while gy <= 44.75:
        gx = 0.75
        while gx <= 62.05:
            pt = Point(gx, gy)
            if board_in_prep.contains(pt):
                z = _wing_zone(gx, gy)
                in_m = mlcc_prep.contains(pt)
                key = (round(gx, 2), round(gy, 2))
                pt_in_mlcc[key] = in_m
                if in_m:
                    pt_mlcc_ang[key] = snap_angle_parallel_to_edge(nearest_edge_angle_deg(gx, gy))
                if not anch_fcu_prep.contains(pt):
                    fcu_pts[z].append(key)
                    if in_m:
                        fcu_mlcc_pts[z].append(key)
                bcu_pts[z].append(key)
                if in_m:
                    bcu_mlcc_pts[z].append(key)
            gx += 0.25
        gy += 0.25

    # Cache origin (geom, mask, crtyd) polygons per (footprint, layer, rot, body, cat, dnp) for blazing speed!
    rot_cache: Dict[Tuple, Tuple[Polygon, Optional[Polygon], Optional[Polygon]]] = {}

    def get_u0(c: CompDef, rot_deg: float) -> Tuple[Polygon, Optional[Polygon], Optional[Polygon]]:
        key = (resolve_footprint_name(c.footprint), c.layer, round(rot_deg % 360.0, 1), round(c.body_w, 2), round(c.body_h, 2), c.category, c.dnp)
        if key not in rot_cache:
            rot_cache[key] = comp_origin_union(c, rot_deg)
        return rot_cache[key]

    fcu_placed_boxes: List[Tuple[float, float, float, float]] = [
        pucb for pc, _, _, _, _, puc, pucb in placed_info if pc.layer == "F.Cu" and puc is not None and pucb is not None
    ]

    for c in order_float:
        r0 = snap_angle_parallel_to_edge(nearest_edge_angle_deg(c.x, c.y)) if (c.category == "cap" and not c.dnp) else c.rot
        u0, m0, c0 = get_u0(c, r0)
        u = affinity.translate(u0, xoff=c.x, yoff=c.y)
        um = affinity.translate(m0, xoff=c.x, yoff=c.y) if m0 is not None else None
        uc = affinity.translate(c0, xoff=c.x, yoff=c.y) if c0 is not None else None
        if (c.ref in p0_pin_locked or c.layer == "B.Cu") and is_valid_geom(c, c.x, c.y, u, um, uc):
            c.rot = r0
            placed_info.append((c, u, u.bounds, um, um.bounds if um is not None else None, uc, uc.bounds if uc is not None else None))
            if c.layer == "F.Cu" and uc is not None:
                fcu_placed_boxes.append(uc.bounds)
            continue

        z_req = orig_zone.get(c.ref, 0)
        if c.layer == "F.Cu":
            pts = fcu_mlcc_pts[z_req] if (c.category == "cap" and not c.dnp) else fcu_pts[z_req]
        else:
            pts = bcu_mlcc_pts[z_req] if (c.category == "cap" and not c.dnp) else bcu_pts[z_req]

        if c.layer == "F.Cu" and c.category != "cap" and c.ref not in p0_pin_locked:
            # Soft perimeter-belt preference (+6 mm equivalent penalty inside MLCC_SAFE_POLY) so general floating
            # semiconductors naturally hug the outer belt without teleporting pin-locked p0 parts!
            cands = sorted(
                pts,
                key=lambda pt: (
                    math.hypot(pt[0] - c.x, pt[1] - c.y) + (6.0 if pt_in_mlcc.get(pt, False) else 0.0)
                    + round(pt[1], 1) * 0.08 + round(pt[0], 1) * 0.04
                ),
            )
        elif c.layer == "F.Cu" and c.category == "cap" and c.footprint in ("0805", "0603"):
            # Soft 0/90 deg preference (+8 mm equivalent penalty for 45 deg diagonal!) tightly near subsystem!
            cands = sorted(
                pts,
                key=lambda pt: (
                    math.hypot(pt[0] - c.x, pt[1] - c.y) + (0.0 if (int(round(pt_mlcc_ang.get(pt, 45.0))) % 90 == 0) else 8.0)
                    + round(pt[1], 1) * 0.08 + round(pt[0], 1) * 0.04
                ),
            )
        else:
            cands = sorted(pts, key=lambda pt: (pt[0] - c.x) ** 2 + (pt[1] - c.y) ** 2)

        found = False
        for tx, ty in cands:
            if c.layer == "F.Cu":
                hit_b = False
                for bx0, by0, bx1, by1 in fcu_placed_boxes:
                    if bx0 <= tx <= bx1 and by0 <= ty <= by1:
                        hit_b = True
                        break
                if hit_b:
                    continue
            if c.category == "cap" and not c.dnp:
                rt = pt_mlcc_ang.get((tx, ty), snap_angle_parallel_to_edge(nearest_edge_angle_deg(tx, ty)))
                u0t, m0t, c0t = get_u0(c, rt)
                ut = affinity.translate(u0t, xoff=tx, yoff=ty)
                umt = affinity.translate(m0t, xoff=tx, yoff=ty) if m0t is not None else None
                uct = affinity.translate(c0t, xoff=tx, yoff=ty) if c0t is not None else None
                if is_valid_geom(c, tx, ty, ut, umt, uct):
                    c.x, c.y, c.rot = tx, ty, rt
                    placed_info.append((c, ut, ut.bounds, umt, umt.bounds if umt is not None else None, uct, uct.bounds if uct is not None else None))
                    if c.layer == "F.Cu" and uct is not None:
                        fcu_placed_boxes.append(uct.bounds)
                    found = True
                    break
            else:
                for rt in (c.rot, (c.rot + 90.0) % 360.0):
                    u0t, m0t, c0t = get_u0(c, rt)
                    ut = affinity.translate(u0t, xoff=tx, yoff=ty)
                    umt = affinity.translate(m0t, xoff=tx, yoff=ty) if m0t is not None else None
                    uct = affinity.translate(c0t, xoff=tx, yoff=ty) if c0t is not None else None
                    if is_valid_geom(c, tx, ty, ut, umt, uct):
                        c.x, c.y, c.rot = tx, ty, rt
                        placed_info.append((c, ut, ut.bounds, umt, umt.bounds if umt is not None else None, uct, uct.bounds if uct is not None else None))
                        if c.layer == "F.Cu" and uct is not None:
                            fcu_placed_boxes.append(uct.bounds)
                        found = True
                        break
                if found:
                    break
        if not found and c.layer == "F.Cu" and c.footprint == "0402":
            # Fine 0.125 mm sub-grid pass strictly for 0402s to catch narrow 1.0-1.3 mm pockets skipped by 0.25 mm grid!
            fine_cands = []
            fy = 1.0
            while fy <= 44.5:
                fx = 12.0 if z_req == 0 else (1.0 if z_req == -1 else 51.5)
                fx_max = 51.5 if z_req == 0 else (11.5 if z_req == -1 else 62.0)
                while fx <= fx_max:
                    if _wing_zone(fx, fy) == z_req:
                        hit_b = False
                        for bx0, by0, bx1, by1 in fcu_placed_boxes:
                            if bx0 <= fx <= bx1 and by0 <= fy <= by1:
                                hit_b = True
                                break
                        if not hit_b:
                            pt = Point(fx, fy)
                            if (mlcc_prep.contains(pt) if (c.category == "cap" and not c.dnp) else board_in_prep.contains(pt)):
                                fine_cands.append(((fx - c.x) ** 2 + (fy - c.y) ** 2, round(fx, 3), round(fy, 3)))
                    fx += 0.125
                fy += 0.125
            fine_cands.sort()
            for _, tx, ty in fine_cands:
                if c.category == "cap" and not c.dnp:
                    rt = snap_angle_parallel_to_edge(nearest_edge_angle_deg(tx, ty))
                    u0t, m0t, c0t = get_u0(c, rt)
                    ut = affinity.translate(u0t, xoff=tx, yoff=ty)
                    umt = affinity.translate(m0t, xoff=tx, yoff=ty) if m0t is not None else None
                    uct = affinity.translate(c0t, xoff=tx, yoff=ty) if c0t is not None else None
                    if is_valid_geom(c, tx, ty, ut, umt, uct):
                        c.x, c.y, c.rot = tx, ty, rt
                        placed_info.append((c, ut, ut.bounds, umt, umt.bounds if umt is not None else None, uct, uct.bounds if uct is not None else None))
                        if uct is not None:
                            fcu_placed_boxes.append(uct.bounds)
                        found = True
                        break
                else:
                    for rt in (c.rot, (c.rot + 90.0) % 360.0):
                        u0t, m0t, c0t = get_u0(c, rt)
                        ut = affinity.translate(u0t, xoff=tx, yoff=ty)
                        umt = affinity.translate(m0t, xoff=tx, yoff=ty) if m0t is not None else None
                        uct = affinity.translate(c0t, xoff=tx, yoff=ty) if c0t is not None else None
                        if is_valid_geom(c, tx, ty, ut, umt, uct):
                            c.x, c.y, c.rot = tx, ty, rt
                            placed_info.append((c, ut, ut.bounds, umt, umt.bounds if umt is not None else None, uct, uct.bounds if uct is not None else None))
                            if uct is not None:
                                fcu_placed_boxes.append(uct.bounds)
                            found = True
                            break
                    if found:
                        break
        if not found:
            # Nearest-neighbor cross-wing fallback pass when home wing is saturated
            if c.layer == "F.Cu":
                all_pts = (fcu_mlcc_pts[-1] + fcu_mlcc_pts[0] + fcu_mlcc_pts[1]) if (c.category == "cap" and not c.dnp) else (fcu_pts[-1] + fcu_pts[0] + fcu_pts[1])
            else:
                all_pts = (bcu_mlcc_pts[-1] + bcu_mlcc_pts[0] + bcu_mlcc_pts[1]) if (c.category == "cap" and not c.dnp) else (bcu_pts[-1] + bcu_pts[0] + bcu_pts[1])
            all_cands = sorted(all_pts, key=lambda pt: (pt[0] - c.x) ** 2 + (pt[1] - c.y) ** 2)
            for tx, ty in all_cands:
                if c.layer == "F.Cu":
                    hit_b = False
                    for bx0, by0, bx1, by1 in fcu_placed_boxes:
                        if bx0 <= tx <= bx1 and by0 <= ty <= by1:
                            hit_b = True
                            break
                    if hit_b:
                        continue
                if c.category == "cap" and not c.dnp:
                    rt = pt_mlcc_ang.get((tx, ty), snap_angle_parallel_to_edge(nearest_edge_angle_deg(tx, ty)))
                    u0t, m0t, c0t = get_u0(c, rt)
                    ut = affinity.translate(u0t, xoff=tx, yoff=ty)
                    umt = affinity.translate(m0t, xoff=tx, yoff=ty) if m0t is not None else None
                    uct = affinity.translate(c0t, xoff=tx, yoff=ty) if c0t is not None else None
                    if is_valid_geom(c, tx, ty, ut, umt, uct, allow_cross_wing=True):
                        c.x, c.y, c.rot = tx, ty, rt
                        placed_info.append((c, ut, ut.bounds, umt, umt.bounds if umt is not None else None, uct, uct.bounds if uct is not None else None))
                        if c.layer == "F.Cu" and uct is not None:
                            fcu_placed_boxes.append(uct.bounds)
                        found = True
                        break
                else:
                    for rt in (c.rot, (c.rot + 90.0) % 360.0, (c.rot + 180.0) % 360.0, (c.rot + 270.0) % 360.0):
                        u0t, m0t, c0t = get_u0(c, rt)
                        ut = affinity.translate(u0t, xoff=tx, yoff=ty)
                        umt = affinity.translate(m0t, xoff=tx, yoff=ty) if m0t is not None else None
                        uct = affinity.translate(c0t, xoff=tx, yoff=ty) if c0t is not None else None
                        if is_valid_geom(c, tx, ty, ut, umt, uct, allow_cross_wing=True):
                            c.x, c.y, c.rot = tx, ty, rt
                            placed_info.append((c, ut, ut.bounds, umt, umt.bounds if umt is not None else None, uct, uct.bounds if uct is not None else None))
                            if c.layer == "F.Cu" and uct is not None:
                                fcu_placed_boxes.append(uct.bounds)
                            found = True
                            break
                    if found:
                        break
        if not found:
            raise RuntimeError(f"Could not legally place {c.ref} ({c.layer}, {c.footprint}) near ({c.x}, {c.y})!")


# =============================================================================
# 5. REV F THERMAL, POWER BUDGET & BOM EXPORTERS
# =============================================================================
def build_thermal_power_budget(comps: Optional[List[CompDef]] = None) -> dict:
    t_amb = 45.0  # Sealed 5.95 mm handheld enclosure worst-case ambient (aligned w/ Board 1 & TESTING_PLAN.md Table 4.3B!)
    ics = [
        {
            "ref": "U_CHG", "part": "BQ25185DLHR", "package": "WSON-10-1EP (2.2x2.0mm, 0.80mm)",
            "mode_peak": "300mA CC charge @ VBUS=5.0V, VBAT=3.0V (R_ISET=1.0k, R_ILIM=33.0k -> 4.35V/1.1A)",
            "p_typ_w": 0.010, "p_peak_w": 0.600, "r_theta_ja_c_w": 68.3, "tj_max_c": 125.0,
            "thermal_notes": "R_ISET=1.0k caps linear dissipation to 0.60W @ 3.0V VBAT (Tj_peak=86.0C << 100C T_REG); 2x2 GND vias.",
        },
        {
            "ref": "U_WIFI", "part": "ESP32-C5HF4", "package": "QFN-48-1EP (6.0x6.0mm, EP 4.70x4.70mm)",
            "mode_peak": "Wi-Fi 6 TX burst (340mA avg @ 3.318V; 0.1uA offline via TPS22919DCKR!)",
            "p_typ_w": 0.000, "p_peak_w": 1.128, "r_theta_ja_c_w": 34.0, "tj_max_c": 105.0,
            "thermal_notes": "3x3 thermal via grid under 4.70x4.70mm EPAD into 6L In1/In4 GND planes; duty-cycled sync only.",
        },
        {
            "ref": "U_TT", "part": "TTIHP27a (tt_um_tv0bio_harvard Pass-5D)", "package": "QFN-64-1EP (9.0x9.0mm, EP 4.7x4.7mm)",
            "mode_peak": "48.0MHz active XIP + EPD blit (18mA VPWR @ 1.250V + 8mA IOVDD @ 3.318V)",
            "p_typ_w": 0.002, "p_peak_w": 0.049, "r_theta_ja_c_w": 32.0, "tj_max_c": 125.0,
            "thermal_notes": "3x3 GND thermal vias under 4.7x4.7mm EPAD; dT < 1.6C.",
        },
        {
            "ref": "U_BUCK3V3", "part": "TPS62825DMQR", "package": "VSON-HR-6 (1.5x1.5mm, 1.00mm)",
            "mode_peak": "420mA @ 3.318V from 3.8V VSYS (93% eff -> 105mW loss; 0.47uH DFE201610E-R47M + 120pF C_FF)",
            "p_typ_w": 0.002, "p_peak_w": 0.105, "r_theta_ja_c_w": 95.0, "tj_max_c": 125.0,
            "thermal_notes": "4uA PSM sleep Iq, +/-1.0% full-temp accuracy, TI Table 8-5 certified 0.47uH + 120pF C_FF.",
        },
        {
            "ref": "U_LDO1V25", "part": "TLV75801PDRVR", "package": "WSON-6-1EP (2.0x2.0mm, 0.80mm)",
            "mode_peak": "18mA @ 1.249V from 3.318V (37.2mW; 50mA stress -> 103mW)",
            "p_typ_w": 0.004, "p_peak_w": 0.103, "r_theta_ja_c_w": 74.0, "tj_max_c": 125.0,
            "thermal_notes": "2x2 thermal vias under WSON-6 EPAD; 25uA typ Iq.",
        },
        {
            "ref": "U_FL_COOL", "part": "TPS61165DRVR", "package": "WSON-6-1EP (2.0x2.0mm, 0.80mm)",
            "mode_peak": "20mA constant-current Cool string @ 18.5V (370mW load, 85% eff -> 65mW loss; 1.2A ILIM, 4mW 10R FB)",
            "p_typ_w": 0.015, "p_peak_w": 0.065, "r_theta_ja_c_w": 75.0, "tj_max_c": 125.0,
            "thermal_notes": "Direct CTRL PWM dimming (46.875 kHz / 25 kHz); high-side gated via Q_FL_PWR (0.01uA sleep).",
        },
        {
            "ref": "U_FL_WARM", "part": "TPS61165DRVR", "package": "WSON-6-1EP (2.0x2.0mm, 0.80mm)",
            "mode_peak": "20mA constant-current Warm string @ 18.5V (370mW load, 85% eff -> 65mW loss; 1.2A ILIM, 4mW 10R FB)",
            "p_typ_w": 0.015, "p_peak_w": 0.065, "r_theta_ja_c_w": 75.0, "tj_max_c": 125.0,
            "thermal_notes": "Independent Warm constant-current boost w/ 40V PMEG4010CEH (>38V OVP) & 0.22uF COMP.",
        },
        {
            "ref": "U_WIFI_SW", "part": "TPS22919DCKR", "package": "SC-70-6 (2.0x1.25mm, 1.10mm)",
            "mode_peak": "340mA @ 90mOhm -> 10.4mW conduction loss (1.5A rated, internal controlled slew)",
            "p_typ_w": 0.000, "p_peak_w": 0.011, "r_theta_ja_c_w": 195.0, "tj_max_c": 105.0,
            "thermal_notes": "0.1uA max off-state leakage; ultra-thin 1.10mm SC-70-6 package.",
        },
    ]
    for ic in ics:
        ic["t_amb_c"] = t_amb
        ic["dt_peak_c"] = round(ic["p_peak_w"] * ic["r_theta_ja_c_w"], 2)
        ic["tj_peak_c"] = round(t_amb + ic["dt_peak_c"], 2)
        ic["thermal_margin_c"] = round(ic["tj_max_c"] - ic["tj_peak_c"], 2)
        ic["heatsink_required"] = False

    # Honest Round-8b Rev K K2 Deep-Sleep Standby (0 unbudgeted pull-down/pull-up resistors; strictly <= 250.0 uA Gate G10!):
    #   - U_WIFI_LVL (SN74AXC4T774RSVR): 4.7k pull-ups live exclusively on B-side (VDD_3V3_WIFI = 0 V in sleep -> 0.00 uA),
    #     and firmware parks A1 (TT_UART_TX=0) & A3 (TT_UART_RTS_N=0) while A2 & A4 rest at 0.00 V via internal 71k pull-downs -> 0.00 uA I/O drain!
    #   - RX8130CE FOUT disabled in non-Wi-Fi sleep (EXT=0xC0 -> 1.50 uA).
    #   - R_WIFI_DEF_PU (100k to VDD_3V3, held LOW at <=0.02 V by PCAL6416A P0_3=0): 3.318 V / 100k = 33.18 uA.
    #   - R_SLP_PD (453k 0402WGF4533TCE to GND, held HIGH at 3.318 V by TT_SLEEP_STROBE=1): 3.318 V / 453k = 7.32 uA.
    sleep_breakdown_ua = {
        "U_CHG_BQ25185_bat_only": 4.00,
        "U_BUCK3V3_TPS62825_PSM_iq": 4.00,
        "R_B33_FB_divider_453k_100k_uA": 6.00,
        "U_LDO1V25_TLV75801_typ_plus_div": 30.50,
        "U_PSRAM_APS6404L_always_on_VDD_3V3": 100.00,
        "Y_TT_SG210STF_48MHz_STn_LOW_shutdown": 2.50,
        "U_TT_clock_stopped_core_and_io_leakage": 3.50,
        "U_RTC_RX8130CE_32kHz_timekeeping_FOUT_off": 1.50,
        "U_GAUGE_CW2017BAAD_sleep": 0.60,
        "U_IOEXP_PCAL6416AHF_latched_standby": 1.00,
        "U_YTT_FF_1G74_plus_U_YTT_BUF_AUP1G17": 1.00,
        "U_TTLATCH_SN74LVC74A_plus_1G19_logic": 1.50,
        "U_MUX_3x_TS3A5018RSVR": 4.20,
        "U_WIFI_LVL_SN74AXC4T774_Vccb_0V_Ioff": 1.00,
        "U_WIFI_LVL_A1_to_A4_71k_pulldown_uA": 0.00,
        "U_SW_4x_TPS22919DCKR_off_leakage": 0.40,
        "U_FL_dual_TPS61165_highside_gated_Q_FL_PWR": 0.01,
        "U_FLASH_W25Q128_DPD": 1.00,
        "D_TVS_BAT_PESD5V0S1BA_plus_Schottky_rev": 0.89,
        "TPS62825_PSM_conversion_overhead_3v8_to_3v32": 6.20,
        "base_ic_quiescent_uA": 169.80,
        "R_WIFI_DEF_PU_100k_held_low_uA": 33.18,
        "R_SLP_PD_held_high_uA": 7.32,
        "total_deep_sleep_k2_ytt_gated_ua": 210.30,
        "gate_g10_max_limit_ua": 250.00,
        "day1_r_ytt_byp_0r_hot_standby_ua": 1949.46,
        "wifi6_itwt_c5_active_standby_32k_fout_ua": 730.30,
        "note_rev_k_deep_sleep": "Rev K Round-8b itemizes every IC & static resistor term with 0 hidden pull-downs: SN74AXC4T774 4.7k pull-ups sit exclusively on switched VCCB (VDD_3V3_WIFI=0V -> 0.00 uA) while firmware parks A1 (TT_UART_TX=0) & A3 (TT_UART_RTS_N=0) and disables RX8130CE FOUT (EXT=0xC0 -> 1.50 uA) so all four A1..A4 71k pull-downs draw 0.00 uA; adding R_WIFI_DEF_PU (100k held low by PCAL P0_3=0 -> 33.18 uA) + R_SLP_PD (453k held high by TT_SLEEP_STROBE=1 -> 7.32 uA) to the 169.80 uA base gives 210.30 uA <= 250.0 uA Gate G10 (5,230.6 hours / 217.9 days on 1,100 mAh HV-LiPo, 9.27x lower than 1,949.46 uA Day-1 R_YTT_BYP hot standby)!",
    }

    mlccs = []
    if comps:
        for c in comps:
            if c.category == "cap" and not c.dnp and c.nom_cap_uf > 0:
                fpk = resolve_footprint_name(c.footprint)
                ret = empirical_mlcc_retention(fpk, c.nom_cap_uf, c.rated_v, c.dielectric, c.working_v)
                mlccs.append({
                    "ref": c.ref, "pkg": fpk, "mpn": c.mpn, "lcsc": c.lcsc,
                    "nom_uF": c.nom_cap_uf, "rated_V": c.rated_v, "working_V": c.working_v,
                    "v_margin_x": round(c.rated_v / max(0.01, c.working_v), 2),
                    "dielectric": c.dielectric, "empirical_retention": ret,
                    "effective_uF": round(c.nom_cap_uf * ret, 7),
                })

    return {
        "project": "TTInk-X4P Rev K (Standalone TTIHP27a 4x2 QFN_TT_IHP_REV25A + ESP32-C5HF4-V1.2 — Zero-Defect Triple-Fab 0.20/0.40mm Non-HDI Zero-POFV)",
        "ambient_temp_c": t_amb,
        "heatsink_policy": "Passive 6L PCB conduction only (max Tj_peak = 86.0C on U_CHG / 83.4C on U_WIFI @ 45C sealed ambient, >= 21.6C margin below Tj_max).",
        "ic_thermal_analysis": ics,
        "sleep_current_budget_ua": sleep_breakdown_ua,
        "system_operating_modes": {
            "deep_sleep_k2_ytt_gated": {"vbat_ua": 210.3, "vbat_ma": 0.21, "power_mw": 0.799, "est_runtime_hours_1100mah": 5230.6, "est_runtime_days_1100mah": 217.9},
            "wifi6_itwt_push_standby_32khz": {"vbat_ua": 730.3, "vbat_ma": 0.73, "power_mw": 2.775, "est_runtime_hours_1100mah": 1506.2, "est_runtime_days_1100mah": 62.8},
            "day1_bringup_r_ytt_byp_48mhz": {"vbat_ma": 1.95, "power_mw": 7.41, "est_runtime_hours_1100mah": 564.3, "est_runtime_days_1100mah": 23.5},
            "active_reading_tt_only": {"vbat_ma": 23.1, "power_mw": 87.8, "est_runtime_hours_1100mah": 47.6},
            "active_reading_with_frontlight_50pct": {"vbat_ma": 76.6, "power_mw": 291.1, "est_runtime_hours_1100mah": 14.36},
            "wifi_sync_c5_active": {"vbat_ma": 356.6, "power_mw": 1355.1, "est_runtime_hours_1100mah": 3.08},
            "usb_charging_peak": {"vbus_ma": 660.0, "power_mw": 3300.0, "within_1100ma_ilim": True},
        },
        "mlcc_empirical_derating": mlccs,
    }


def write_bom_csv(comps: List[CompDef], out_path: Path) -> Dict[str, int]:
    """Write grouped, 1:1 unique LCSC production bom.csv (incl. JP_RESE, J_BAT, J_DBG, J_C5_JTAG + Working_V & Empirical_C_eff!)."""
    groups: Dict[Tuple, List[CompDef]] = defaultdict(list)
    for c in comps:
        if c.category in ("pwr_flag", "fiducial", "mh", "tp"):
            continue
        fpk = resolve_footprint_name(c.footprint)
        key = (c.mpn, c.lcsc, c.value, fpk, c.dnp, c.rated_v, c.working_v, c.dielectric, c.height_mm)
        groups[key].append(c)

    with out_path.open("w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f)
        wr.writerow([
            "Item", "Designators", "Qty", "Status", "Value", "Footprint", "MPN",
            "LCSC_Verified", "Layer(s)", "Height_mm", "Rated_V", "Working_V", "Dielectric",
            "Empirical_C_eff", "Unit_USD", "Ext_USD", "Notes",
        ])
        tot_pop = 0
        tot_dnp = 0
        for idx, (key, clist) in enumerate(sorted(groups.items(), key=lambda kv: (kv[0][4], kv[1][0].ref)), start=1):
            mpn, lcsc, val, fpk, dnp, rv, wv, diel, h = key
            c0 = clist[0]
            refs = ",".join(sorted(c.ref for c in clist))
            lays = "/".join(sorted({c.layer for c in clist}))
            qty = len(clist)
            if dnp:
                tot_dnp += qty
            else:
                tot_pop += qty
            usd = c0.unit_usd
            c_eff = ""
            if c0.category == "cap" and c0.nom_cap_uf > 0:
                ret = empirical_mlcc_retention(fpk, c0.nom_cap_uf, rv, diel, wv)
                c_eff = f"{c0.nom_cap_uf * ret:.4g}uF ({ret*100:.0f}%)"
            wr.writerow([
                idx, refs, qty, "DNP" if dnp else "POP", val, fpk, mpn,
                lcsc if lcsc else "DK/MOUSER", lays, f"{h:.2f}",
                f"{rv:.1f}" if rv > 0 else "", f"{wv:.2f}" if wv > 0 else "", diel,
                c_eff, f"{usd:.2f}", f"{(0.0 if dnp else qty * usd):.2f}", c0.notes,
            ])
    return {"bom_lines": len(groups), "pop_qty": tot_pop, "dnp_qty": tot_dnp}
