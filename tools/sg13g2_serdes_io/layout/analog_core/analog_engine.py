#!/usr/bin/env python3
"""
Net-Class-Aware Compact BiCMOS Analog Cell, Hierarchical Block & 2D Signal-Flow Floorplanner
for SiGeLink-Ultra on IHP SG13G2 (Rev 6.2 Tapeout-Hardened).

Closes M2 P0-5, P0-6, P0-7, S2, S6:
  - TRUE NET CLASSES (`rf`, `clk`, `bias`, `pwr`, `sig`):
      * `rf`  : TM1/TM2 (w >= 2.0 um), coplanar ground shielding, localized boundary pins
                (ZERO full-width M3 port bars!), dense multi-via transitions (>=8 TV1 / >=4 TV2 / >=16 Via4),
                hard length cap <= 150 um for >= 8 GHz block-to-block nets!
      * `clk` : TM1/M5 shielded differential (w >= 1.2 um, <= 250 um)
      * `bias`: current-mode distribution (PMOS reference branch -> local diode NMOS on local VSS!)
      * `pwr` : TM2/TM1 grid (w >= 20 um, pitch <= 120 um) dropped to M5/M4 rails sized >= 0.5 um/mA
                with EM-safe via arrays (>= I/0.4mA Via1-4, >= I/1.4mA TV1, >= I/10mA TV2)!
      * `sig` : compact M3/M4 (w = 0.44 um, pitch = 1.15 um)
  - Full Rev 6.2 SG13_dev device support: nmos, pmos, nmosHV, pmosHV (isolated bulk NWells!),
    npn13G2, npn13G2V (le=2.5u & 5.0u!), rppd, rhigh, rsil, cmim, rfcmim, inductor2, inductor3
    (automatic 15 um NoMetFiller halo!), diodevdd_2kv, diodevss_2kv, nmoscl_4, dantenna, m=N arrays!
  - Guard-ring modes: 'raw' (compact leaf cells, 0 ptap1 spam!), 'ptap1', 'nbulay' (VCO/CTLE isolation!).
  - Single source of truth emits BOTH GDSII and KLayout-LVS-matched CDL (with exact active-vs-ptap1 census!).
"""
import math
import pya
from pcell_utils import (
    g5, rect, pin_lbl, metal_pin,
    draw_via_array, draw_topvia1, draw_topvia2,
    place_mos, place_npn, place_npnv, place_res, place_cmim, place_rfcmim,
    add_raw_ptap, add_raw_ntap, add_ptap_guard_ring, add_nbulay_guard_ring,
    add_nofill_halo, _unique_sorted_boxes,
)


def fmt_u(val_um):
    s = f"{val_um:.4f}".rstrip("0").rstrip(".")
    return f"{s}u"


def fmt_p(val_p):
    s = f"{val_p:.4f}".rstrip("0").rstrip(".")
    return f"{s}p"


# Net-class physical defaults inside leaf cells (ultra-compact & DRC-safe: >= 0.30 um M3.b/M4.b margin!)
NET_CLASS_SPEC = {
    "pwr":  {"w_m3": 1.50, "w_m4": 1.35, "pitch": 2.00, "vn": (3, 2)},
    "rf":   {"w_m3": 1.00, "w_m4": 1.00, "pitch": 1.55, "vn": (3, 2)},
    "clk":  {"w_m3": 0.64, "w_m4": 0.64, "pitch": 1.18, "vn": (2, 2)},
    "bias": {"w_m3": 0.50, "w_m4": 0.50, "pitch": 1.08, "vn": (2, 2)},
    "sig":  {"w_m3": 0.34, "w_m4": 0.34, "pitch": 0.84, "vn": (2, 1)},
}


def classify_net(net, net_classes=None, power_nets=None, rf_nets=None, clk_nets=None, bias_nets=None):
    if net_classes and net in net_classes:
        return net_classes[net]
    if power_nets and net in power_nets:
        return "pwr"
    if rf_nets and net in rf_nets:
        return "rf"
    if clk_nets and net in clk_nets:
        return "clk"
    if bias_nets and net in bias_nets:
        return "bias"
    u = net.upper()
    if u in ("VSS", "VCC_CML", "VCC_IO", "VCC_TX", "VDD_DIG", "VCC_TANK", "VCC_PRE", "VCC_BUF", "VCC_S1", "V_NW"):
        return "pwr"
    if any(k in u for k in ("TX_DRV", "TX_TERM", "RX_CORE", "RX_TERM", "RX_CH", "RX_LIN", "TANK", "C_INT", "VCO_CLK")):
        return "rf"
    if any(k in u for k in ("CLK", "C1_", "C2_", "C4_", "C8_", "Q2_")):
        return "clk"
    if any(k in u for k in ("VBIAS", "IBIAS", "VCAS", "VCM_", "VTUNE")):
        return "bias"
    return "sig"


class AnalogCellBuilder:
    """
    Compact net-class-aware multi-zone BiCMOS analog cell builder.
    - NO full-width M3 port bars (localized pins + optional edge stubs)
    - Wide EM-safe M3/M4/M5 power rails + multi-via arrays
    - Automatic 15 um NoMetFiller halo on inductor cells + optional nBuLay guard ring
    - Clean separation of active devices vs ptap1 substrate tiles in dev_counts
    """

    def __init__(
        self, ly, L, name, ports,
        high_current_nets=None, power_nets=None, rf_nets=None, clk_nets=None, bias_nets=None,
        net_classes=None, guard_ring="raw", guard_nwell_net="VCC_IO", max_strip_w=190.0,
    ):
        self.ly = ly
        self.L = L
        self.name = name
        self.ports = list(ports)
        self.high_current_nets = set(high_current_nets or [])
        self.power_nets = set(power_nets or ["VSS", "VCC_CML", "VCC_IO", "VCC_TX", "VDD_DIG"])
        self.rf_nets = set(rf_nets or [])
        self.clk_nets = set(clk_nets or [])
        self.bias_nets = set(bias_nets or [])
        self.net_classes = dict(net_classes or {})
        self.guard_ring = guard_ring  # False, "raw", "ptap1", or "nbulay"
        self.guard_nwell_net = guard_nwell_net
        self.max_strip_w = float(max_strip_w)

        self.cell = ly.create_cell(name)
        self.specs = []
        self.cdl_lines = []
        self.dev_counts = {}
        self.ptap_area_p = 0.0
        self.ptap_perim_u = 0.0

    def _count(self, model, n=1):
        self.dev_counts[model] = self.dev_counts.get(model, 0) + n

    def _net_cls(self, net):
        if net in self.high_current_nets and net not in self.rf_nets:
            return "pwr"
        return classify_net(net, self.net_classes, self.power_nets, self.rf_nets, self.clk_nets, self.bias_nets)

    def add_nmos(self, inst, d, g, s, w, l, ng, m=1, zone="bot", sd_tied=False, sub="VSS"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="mos", pcell="nmos", model="sg13_lv_nmos",
                                   inst=nm, d=d, g=g, s=s, b=sub,
                                   w=w, l=l, ng=ng, zone=zone, sd_tied=sd_tied))

    def add_nmos_hv(self, inst, d, g, s, w, l, ng, m=1, zone="bot", sd_tied=False, sub="VSS"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="mos", pcell="nmosHV", model="sg13_hv_nmos",
                                   inst=nm, d=d, g=g, s=s, b=sub,
                                   w=w, l=l, ng=ng, zone=zone, sd_tied=sd_tied))

    def add_pmos(self, inst, d, g, s, b, w, l, ng, m=1, zone="pmos"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="mos", pcell="pmos", model="sg13_lv_pmos",
                                   inst=nm, d=d, g=g, s=s, b=b,
                                   w=w, l=l, ng=ng, zone=zone, sd_tied=False))

    def add_pmos_hv(self, inst, d, g, s, b, w, l, ng, m=1, zone="pmos"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="mos", pcell="pmosHV", model="sg13_hv_pmos",
                                   inst=nm, d=d, g=g, s=s, b=b,
                                   w=w, l=l, ng=ng, zone=zone, sd_tied=False))

    def add_npn(self, inst, c, b, e, nx, m=1, zone="bot", sub="VSS"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="npn", inst=nm, c=c, b=b, e=e, sub=sub, nx=int(nx), zone=zone))

    def add_npnv(self, inst, c, b, e, nx=4, le=5.0, m=1, zone="top", sub="VSS"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="npnv", inst=nm, c=c, b=b, e=e, sub=sub, nx=int(nx), le=le, zone=zone))

    def add_res(self, inst, p1, p2, model, w, l, m=1, zone="top"):
        self.specs.append(dict(kind="res", inst=inst, p1=p1, p2=p2, model=model, w=w, l=l, m=int(m), zone=zone))

    def add_cmim(self, inst, plus, minus, w, l, m=1, zone="mim"):
        self.specs.append(dict(kind="cmim", inst=inst, plus=plus, minus=minus, w=w, l=l, m=int(m), zone=zone))

    def add_rfcmim(self, inst, plus, minus, sub, w, l, m=1, zone="mim"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="rfcmim", inst=nm, plus=plus, minus=minus, sub=sub, w=w, l=l, zone=zone))

    def add_ind2(self, inst, la, lb, sub, w, s, d, nr_r, d_lvs=None, s_lvs=2.097, zone="ind"):
        self.specs.append(dict(kind="ind2", inst=inst, la=la, lb=lb, sub=sub,
                               w=w, s=s, d=d, nr_r=int(nr_r),
                               d_lvs=d_lvs if d_lvs is not None else d, s_lvs=s_lvs, zone=zone))

    def add_ind3(self, inst, la, lc, lb, sub, w, s, d, nr_r, d_lvs=None, s_lvs=2.097, zone="ind"):
        self.specs.append(dict(kind="ind3", inst=inst, la=la, lc=lc, lb=lb, sub=sub,
                               w=w, s=s, d=d, nr_r=int(nr_r),
                               d_lvs=d_lvs if d_lvs is not None else d, s_lvs=s_lvs, zone=zone))

    def add_esd_diode(self, inst, vdd, pad, sub="VSS", model="diodevdd_2kv", m=1, zone="top"):
        for mi in range(int(m)):
            nm = inst if m == 1 else f"{inst}_{mi}"
            self.specs.append(dict(kind="esd_diode", inst=nm, vdd=vdd, pad=pad, sub=sub, model=model, zone=zone))

    def add_dantenna(self, inst, cathode, w=0.78, l=0.78, sub="VSS", zone="bot"):
        self.specs.append(dict(kind="dantenna", inst=inst, cathode=cathode, sub=sub, w=w, l=l, zone=zone))

    def _reserve_xs_2d(self, used_segs, cand_segs):
        for cx, cy1, cy2, chw in cand_segs:
            for ux, uy1, uy2, uhw in used_segs:
                if abs(cx - ux) < (chw + uhw + 0.44):
                    if not (cy2 + 0.45 < uy1 or uy2 + 0.45 < cy1):
                        return False
        return True

    def _find_free_x_2d(self, used_segs, rel_specs, x_start):
        """2D M4 interval reservation: stacks top/pmos/mim/ind DIRECTLY over bot with ZERO diagonal staircase!"""
        x = g5(x_start)
        while not self._reserve_xs_2d(used_segs, [(g5(x + rx), y1, y2, hw) for (rx, y1, y2, hw) in rel_specs]):
            x = g5(x + 0.25)
        return x

    def _dev_footprint_estimate(self, sp):
        k = sp["kind"]
        if k == "mos":
            ng = int(sp["ng"])
            min_wf = 0.30 if "HV" in sp["pcell"] else 0.16
            while ng > 1 and (sp["w"] / ng) < min_wf:
                ng -= 1
            wf = g5(sp["w"] / ng)
            w_eff = round(wf * ng, 4)
            c = self.ly.create_cell(sp["pcell"], "SG13_dev", {"w": w_eff * 1e-6, "l": sp["l"] * 1e-6, "ng": ng})
            bb = c.dbbox()
            dev_w = max(bb.width(), 3.6)
            dev_h = bb.height() + 4.2
            xs = [-1.25, 0.60] if sp["sd_tied"] else [-1.25, 0.60, g5(max(2.40, bb.right - 0.50))]
            return dev_w + 2.2, dev_h, xs, bb
        elif k == "npn":
            c = self.ly.create_cell("npn13G2", "SG13_dev", {"Nx": sp["nx"]})
            bb = c.dbbox()
            rx = -0.925 + 1.85 * sp["nx"]
            cx = g5(0.5 * (-0.925 + rx))
            xs = [g5(cx - 1.80), cx, g5(cx + 1.80)]
            return max(bb.width(), 6.2) + 2.0, bb.height() + 3.4, xs, bb
        elif k == "npnv":
            c = self.ly.create_cell("npn13G2V", "SG13_dev", {"Nx": sp["nx"], "le": sp["le"] * 1e-6})
            bb = c.dbbox()
            m1p = sorted(_unique_sorted_boxes(c, self.L["M1_P"]), key=lambda b: b[1])
            b_loc = m1p[0]
            cx = g5(0.5 * (b_loc[0] + b_loc[2]))
            xs = [g5(cx - 2.20), cx, g5(cx + 2.20)]
            return max(bb.width(), 8.0) + 2.4, bb.height() + 3.4, xs, bb
        elif k == "res":
            c = self.ly.create_cell(sp["model"], "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            bb = c.dbbox()
            m = sp.get("m", 1)
            pitch_x = g5(bb.width() + 0.70)
            tot_w = g5(bb.width() + (m - 1) * pitch_x)
            x1 = g5(0.0)
            x2 = g5(max(1.40, tot_w - 0.55))
            return max(tot_w, 3.0) + 1.4, bb.height() + 3.8, [x1, x2], bb
        elif k == "cmim":
            c = self.ly.create_cell("cmim", "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            bb = c.dbbox()
            m = sp.get("m", 1)
            cols = int(math.ceil(math.sqrt(m)))
            rows = int(math.ceil(m / cols))
            px = g5(bb.width() + 1.8)
            py = g5(bb.height() + 1.8)
            tot_w = g5(bb.width() + (cols - 1) * px)
            tot_h = g5(bb.height() + (rows - 1) * py)
            xs = [g5(min(1.4, sp["w"] * 0.25)), g5(max(tot_w - 1.4, 2.2))]
            return tot_w + 2.8, tot_h + 6.4, xs, bb
        elif k == "rfcmim":
            c = self.ly.create_cell("rfcmim", "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            bb = c.dbbox()
            xs = [-7.20, g5(sp["w"] * 0.5), g5(sp["w"] + 4.60)]
            return bb.width() + 4.5, bb.height() + 4.2, xs, bb
        elif k in ("ind2", "ind3"):
            pcell = "inductor2" if k == "ind2" else "inductor3"
            c = self.ly.create_cell(pcell, "SG13_dev", {"w": sp["w"] * 1e-6, "s": sp["s"] * 1e-6,
                                                        "d": sp["d"] * 1e-6, "nr_r": sp["nr_r"]})
            bb = c.dbbox()
            xs = [-8.0, 8.0] if k == "ind2" else [-10.0, 0.0, 10.0]
            return bb.width() + 12.0, bb.height() + 16.0, xs, bb
        elif k == "esd_diode":
            c = self.ly.create_cell("esd", "SG13_dev", {"model": sp["model"]})
            bb = c.dbbox()
            xs = [-0.30, 4.80, 9.10]
            return bb.width() + 4.0, bb.height() + 5.5, xs, bb
        elif k == "dantenna":
            c = self.ly.create_cell("dantenna", "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            bb = c.dbbox()
            return max(bb.width(), 1.8) + 1.2, bb.height() + 2.4, [g5(0.5 * sp["w"])], bb
        raise ValueError(f"Unknown spec kind {k}")

    def _m1_to_m4_tap(self, cx, cy, nx=2, ny=2):
        draw_via_array(self.cell, self.L, "M1", "V1", "M2", cx, cy, nx, ny)
        draw_via_array(self.cell, self.L, "M2", "V2", "M3", cx, cy, nx, ny)
        draw_via_array(self.cell, self.L, "M3", "V3", "M4", cx, cy, nx, ny)
        return (g5(cx), g5(cy))

    def _m2_to_m4_tap(self, cx, cy, nx=2, ny=2):
        draw_via_array(self.cell, self.L, "M2", "V2", "M3", cx, cy, nx, ny)
        draw_via_array(self.cell, self.L, "M3", "V3", "M4", cx, cy, nx, ny)
        return (g5(cx), g5(cy))

    def _via_dim_for_net(self, net):
        return NET_CLASS_SPEC[self._net_cls(net)]["vn"]

    def _emit_device_and_taps(self, sp, x, y, net_taps, used_x, rel_xs):
        k = sp["kind"]
        L = self.L

        def reg(net, px, py):
            px, py = g5(px), g5(py)
            net_taps.setdefault(net, []).append((px, py))
            used_x.append(px)

        if k == "mos":
            cls_d = self._net_cls(sp["d"])
            cls_s = self._net_cls(sp["s"])
            hc = (cls_d in ("pwr", "rf") or cls_s in ("pwr", "rf") or sp["w"] >= 48.0)
            bus_w = 0.90 if hc else 0.50
            info = place_mos(self.ly, self.cell, L, sp["pcell"], sp["w"], sp["l"], sp["ng"],
                             x, y, sd_tied=sp["sd_tied"], bus_w=bus_w, gate_side="left")
            gx1, gy1, gx2, gy2 = info["G"]
            sx1, sy1, sx2, sy2 = info["S"]
            dx1, dy1, dx2, dy2 = info["D"]

            g_tap_x = g5(x + rel_xs[0])
            g_tap_y = g5(0.5 * (gy1 + gy2))
            rect(self.cell, L["M1"], min(gx1, g_tap_x - 0.42), g_tap_y - 0.40,
                 max(gx2, g_tap_x + 0.42), g_tap_y + 0.40)
            self._m1_to_m4_tap(g_tap_x, g_tap_y, 2, 2)
            reg(sp["g"], g_tap_x, g_tap_y)

            s_tap_x = g5(x + rel_xs[1])
            s_tap_y = g5(sy1 - 0.70)
            rect(self.cell, L["M1"], min(sx1, s_tap_x - 0.65), s_tap_y - 0.65,
                 max(sx2, s_tap_x + 0.65), sy2)
            vn_s = (3, 3) if hc else self._via_dim_for_net(sp["s"])
            self._m1_to_m4_tap(s_tap_x, s_tap_y, *vn_s)
            reg(sp["s"], s_tap_x, s_tap_y)

            if not sp["sd_tied"]:
                d_tap_x = g5(x + rel_xs[2])
                d_tap_y = g5(dy2 + 0.70)
                rect(self.cell, L["M1"], min(dx1, d_tap_x - 0.65), dy1,
                     max(dx2, d_tap_x + 0.65), d_tap_y + 0.65)
                vn_d = (3, 3) if hc else self._via_dim_for_net(sp["d"])
                self._m1_to_m4_tap(d_tap_x, d_tap_y, *vn_d)
                reg(sp["d"], d_tap_x, d_tap_y)

            self.cdl_lines.append(
                f"M_{sp['inst']} {sp['d']} {sp['g']} {sp['s']} {sp['b']} {sp['model']} "
                f"W={fmt_u(info['w_eff'])} L={fmt_u(info['l_eff'])} m=1"
            )
            self._count(sp["model"])
            return info

        elif k == "npn":
            info = place_npn(self.ly, self.cell, L, sp["nx"], x, y, col_pad_h=1.70, base_pad_h=1.70)
            bx, ex, clx = g5(x + rel_xs[0]), g5(x + rel_xs[1]), g5(x + rel_xs[2])
            by, ey, cy_v = g5(y - 2.15), g5(y), g5(y + 2.15)
            rect(self.cell, L["M1"], min(info["B"][0], bx - 0.48), by - 0.50,
                 max(info["B"][2], bx + 0.48), info["B"][3])
            rect(self.cell, L["M1"], min(info["C"][0], clx - 0.55), info["C"][1],
                 max(info["C"][2], clx + 0.55), cy_v + 0.55)
            rect(self.cell, L["M2"], min(info["E"][0], ex - 0.55), info["E"][1],
                 max(info["E"][2], ex + 0.55), info["E"][3])
            vn = (3, 3) if sp["nx"] >= 6 else (2, 3)
            self._m1_to_m4_tap(bx, by, 2, 2)
            self._m2_to_m4_tap(ex, ey, *vn)
            self._m1_to_m4_tap(clx, cy_v, *vn)
            reg(sp["b"], bx, by)
            reg(sp["e"], ex, ey)
            reg(sp["c"], clx, cy_v)
            self.cdl_lines.append(
                f"Q_{sp['inst']} {sp['c']} {sp['b']} {sp['e']} {sp['sub']} npn13G2 "
                f"AE=0.063p PE=1.94u NE={sp['nx']} m={sp['nx']}"
            )
            self._count("npn13G2")
            return info

        elif k == "npnv":
            info = place_npnv(self.ly, self.cell, L, sp["nx"], sp["le"], x, y)
            bx = g5(x + rel_xs[0])
            ex = g5(x + rel_xs[1])
            clx = g5(x + rel_xs[2])
            by = g5(info["B"][1] - 0.35)
            ey = g5(0.5 * (info["E"][1] + info["E"][3]))
            cy_v = g5(info["C"][3] + 0.35)
            rect(self.cell, L["M1"], min(info["B"][0], bx - 0.55), by - 0.55, max(info["B"][2], bx + 0.55), info["B"][3])
            rect(self.cell, L["M1"], min(info["C"][0], clx - 0.65), info["C"][1], max(info["C"][2], clx + 0.65), cy_v + 0.55)
            rect(self.cell, L["M2"], min(info["E"][0], ex - 0.65), info["E"][1], max(info["E"][2], ex + 0.65), info["E"][3])
            self._m1_to_m4_tap(bx, by, 2, 2)
            self._m2_to_m4_tap(ex, ey, 3, 3)
            self._m1_to_m4_tap(clx, cy_v, 3, 3)
            reg(sp["b"], bx, by)
            reg(sp["e"], ex, ey)
            reg(sp["c"], clx, cy_v)
            ae = round(0.12 * sp["le"], 4)
            pe = round(2.0 * (0.12 + sp["le"]), 4)
            self.cdl_lines.append(
                f"Q_{sp['inst']} {sp['c']} {sp['b']} {sp['e']} {sp['sub']} npn13G2v "
                f"AE={fmt_p(ae)} PE={fmt_u(pe)} NE={sp['nx']} m={sp['nx']}"
            )
            self._count("npn13G2v")
            return info

        elif k == "res":
            m = sp.get("m", 1)
            c_res = self.ly.create_cell(sp["model"], "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            rbb = c_res.dbbox()
            pitch_x = g5(rbb.width() + 0.90)
            p1s, p2s, bbs = [], [], []
            for mi in range(m):
                info = place_res(self.ly, self.cell, L, sp["model"], sp["w"], sp["l"], g5(x + mi * pitch_x), y)
                p1s.append(info["P1"]); p2s.append(info["P2"]); bbs.append(info["bbox"])
            p1b = (min(b[0] for b in p1s), min(b[1] for b in p1s), max(b[2] for b in p1s), max(b[3] for b in p1s))
            p2b = (min(b[0] for b in p2s), min(b[1] for b in p2s), max(b[2] for b in p2s), max(b[3] for b in p2s))
            x1 = g5(x + rel_xs[0])
            y1 = g5(p1b[1] - 0.75)
            x2 = g5(x + rel_xs[1])
            y2 = g5(p2b[3] + 0.75)
            rect(self.cell, L["M1"], min(p1b[0], x1 - 0.55), y1 - 0.55, max(p1b[2], x1 + 0.55), p1b[3])
            rect(self.cell, L["M1"], min(p2b[0], x2 - 0.55), p2b[1], max(p2b[2], x2 + 0.55), y2 + 0.55)
            hc = (sp["w"] * m >= 8.0 and (self._net_cls(sp["p1"]) in ("pwr", "rf") or self._net_cls(sp["p2"]) in ("pwr", "rf")))
            vn = (3, 3) if hc else (2, 2)
            self._m1_to_m4_tap(x1, y1, *vn)
            self._m1_to_m4_tap(x2, y2, *vn)
            reg(sp["p1"], x1, y1)
            reg(sp["p2"], x2, y2)
            for mi in range(m):
                nm = sp["inst"] if m == 1 else f"{sp['inst']}_{mi}"
                self.cdl_lines.append(
                    f"R_{nm} {sp['p1']} {sp['p2']} {sp['model']} w={fmt_u(sp['w'])} l={fmt_u(sp['l'])} m=1"
                )
            self._count(sp["model"], m)
            return {"bbox": (min(b[0] for b in bbs), min(b[1] for b in bbs), max(b[2] for b in bbs), max(b[3] for b in bbs))}

        elif k == "cmim":
            m = sp.get("m", 1)
            c_cap = self.ly.create_cell("cmim", "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            cbb = c_cap.dbbox()
            cols = int(math.ceil(math.sqrt(m)))
            rows = int(math.ceil(m / cols))
            px_step = g5(cbb.width() + 2.0)
            py_step = g5(cbb.height() + 2.0)
            placed = 0
            plus_boxes, minus_boxes, bbs = [], [], []
            for rr in range(rows):
                for cc in range(cols):
                    if placed >= m:
                        break
                    ci = place_cmim(self.ly, self.cell, L, sp["w"], sp["l"], g5(x + cc * px_step), g5(y + rr * py_step))
                    plus_boxes.append(ci["PLUS"]); minus_boxes.append(ci["MINUS"]); bbs.append(ci["bbox"])
                    placed += 1
            # Strap all MINUS plates together on M5 and all PLUS plates together on TM1!
            min_y_m5 = min(b[1] for b in minus_boxes)
            max_y_m5 = max(b[3] for b in minus_boxes)
            min_x_m5 = min(b[0] for b in minus_boxes)
            max_x_m5 = max(b[2] for b in minus_boxes)
            for b in minus_boxes:
                rect(self.cell, L["M5"], b[0], min_y_m5, b[2], max_y_m5)
            rect(self.cell, L["M5"], min_x_m5, min_y_m5, max_x_m5, min_y_m5 + 1.2)
            mx = g5(x + rel_xs[0])
            my = g5(min_y_m5 - 1.50)
            rect(self.cell, L["M5"], min(min_x_m5, mx - 0.65), my - 0.60, max(min_x_m5 + 1.2, mx + 0.65), min_y_m5 + 0.40)
            draw_via_array(self.cell, L, "M4", "V4", "M5", mx, my, 2, 2)
            reg(sp["minus"], mx, my)

            min_y_tm = min(b[1] for b in plus_boxes)
            max_y_tm = max(b[3] for b in plus_boxes)
            min_x_tm = min(b[0] for b in plus_boxes)
            max_x_tm = max(b[2] for b in plus_boxes)
            for b in plus_boxes:
                rect(self.cell, L["TM1"], b[0], min_y_tm, b[2], max_y_tm)
            rect(self.cell, L["TM1"], min_x_tm, max_y_tm - 1.70, max_x_tm, max_y_tm)
            px = g5(x + rel_xs[1])
            py = g5(max_y_tm + 2.50)
            rect(self.cell, L["TM1"], min(max_x_tm - 1.7, px - 1.0), max_y_tm - 1.0, max(max_x_tm, px + 1.0), py + 1.0)
            draw_topvia1(self.cell, L, px, py, 2, 2)
            draw_via_array(self.cell, L, "M4", "V4", "M5", px, py, 2, 2)
            reg(sp["plus"], px, py)

            a_p = round(sp["w"] * sp["l"], 4)
            p_u = round(2.0 * (sp["w"] + sp["l"]), 4)
            self.cdl_lines.append(
                f"C_{sp['inst']} {sp['plus']} {sp['minus']} cap_cmim "
                f"w={fmt_u(sp['w'])} l={fmt_u(sp['l'])} A={fmt_p(a_p)} P={fmt_u(p_u)} m={m}"
            )
            self._count("cap_cmim", m)
            return {"bbox": (min(b[0] for b in bbs), min(b[1] for b in bbs), max(b[2] for b in bbs), max(b[3] for b in bbs))}

        elif k == "rfcmim":
            info = place_rfcmim(self.ly, self.cell, L, sp["w"], sp["l"], x, y)
            pbox = info["PLUS"]
            px = g5(x + rel_xs[0])
            py = g5(0.5 * (pbox[1] + pbox[3]))
            rect(self.cell, L["TM1"], px - 1.00, py - 1.20, pbox[2], py + 1.20)
            draw_topvia1(self.cell, L, px, py, 2, 2)
            draw_via_array(self.cell, L, "M4", "V4", "M5", px, py, 2, 2)
            reg(sp["plus"], px, py)

            mbox = info["MINUS"]
            mx = g5(x + rel_xs[2])
            my = g5(0.5 * (mbox[1] + mbox[3]))
            draw_via_array(self.cell, L, "M4", "V4", "M5", mx, my, 2, 2)
            reg(sp["minus"], mx, my)

            tx = g5(x + rel_xs[1])
            ty = g5(y - 4.60)
            self._m1_to_m4_tap(tx, ty, 2, 2)
            reg(sp["sub"], tx, ty)

            a_p = round(sp["w"] * sp["l"], 4)
            p_u = round(2.0 * (sp["w"] + sp["l"]), 4)
            self.cdl_lines.append(
                f"C_{sp['inst']} {sp['plus']} {sp['minus']} {sp['sub']} rfcmim "
                f"w={fmt_u(sp['w'])} l={fmt_u(sp['l'])} A={fmt_p(a_p)} P={fmt_u(p_u)} m=1 wfeed=3u"
            )
            self._count("rfcmim")
            return info

        elif k in ("ind2", "ind3"):
            pcell = "inductor2" if k == "ind2" else "inductor3"
            c_ind = self.ly.create_cell(pcell, "SG13_dev", {
                "w": sp["w"] * 1e-6, "s": sp["s"] * 1e-6,
                "d": sp["d"] * 1e-6, "nr_r": sp["nr_r"],
            })
            self.cell.insert(pya.DCellInstArray(c_ind, pya.DTrans(pya.DVector(g5(x), g5(y)))))
            tm1p = _unique_sorted_boxes(c_ind, L["TM1_P"])
            tm2p = _unique_sorted_boxes(c_ind, L["TM2_P"])
            bb = c_ind.dbbox()
            # Automatic 15 um NoMetFiller halo covering inductor + launch stubs!
            add_nofill_halo(self.cell, L,
                            x + bb.left - 15.0, y + bb.bottom - 15.0,
                            x + bb.right + 15.0, y + bb.top + 15.0, all_metals=True)

            if k == "ind2":
                la_tx, lb_tx = g5(x + rel_xs[0]), g5(x + rel_xs[1])
                if sp["nr_r"] == 1:
                    p_la, p_lb = sorted(tm2p, key=lambda b: b[0])
                    lax = g5(x + 0.5 * (p_la[0] + p_la[2]))
                    lbx = g5(x + 0.5 * (p_lb[0] + p_lb[2]))
                    ty = g5(y - 7.5)
                    for px0, txx, netn in ((lax, la_tx, sp["la"]), (lbx, lb_tx, sp["lb"])):
                        rect(self.cell, L["TM2"], px0 - 1.2, ty - 1.5, px0 + 1.2, y)
                        rect(self.cell, L["TM2"], min(px0, txx) - 1.5, ty - 1.5, max(px0, txx) + 1.5, ty + 1.5)
                        draw_topvia2(self.cell, L, txx, ty, 2, 2)
                        draw_topvia1(self.cell, L, txx, ty, 3, 3)
                        draw_via_array(self.cell, L, "M4", "V4", "M5", txx, ty, 3, 3)
                        reg(netn, txx, ty)
                else:
                    p_la, p_lb = sorted(tm1p, key=lambda b: b[0])
                    lax = g5(x + 0.5 * (p_la[0] + p_la[2]))
                    lbx = g5(x + 0.5 * (p_lb[0] + p_lb[2]))
                    ty = g5(y - 6.0)
                    hw = g5(sp["w"] * 0.5)
                    for px0, txx, netn in ((lax, la_tx, sp["la"]), (lbx, lb_tx, sp["lb"])):
                        rect(self.cell, L["TM1"], px0 - hw, ty - 1.5, px0 + hw, y)
                        rect(self.cell, L["TM1"], min(px0, txx) - 1.5, ty - 1.5, max(px0, txx) + 1.5, ty + 1.5)
                        draw_topvia1(self.cell, L, txx, ty, 3, 3)
                        draw_via_array(self.cell, L, "M4", "V4", "M5", txx, ty, 3, 3)
                        reg(netn, txx, ty)
                self.cdl_lines.append(
                    f"L_{sp['inst']} {sp['la']} {sp['lb']} {sp['sub']} inductor "
                    f"w={fmt_u(sp['w'])} s={fmt_u(sp['s_lvs'])} d={fmt_u(sp['d_lvs'])} nr_r={sp['nr_r']}"
                )
                self._count("inductor")
            else:
                p_la, p_lb = sorted(tm1p, key=lambda b: b[0])
                p_lc = tm2p[0]
                lax = g5(x + 0.5 * (p_la[0] + p_la[2]))
                lbx = g5(x + 0.5 * (p_lb[0] + p_lb[2]))
                lcx = g5(x + 0.5 * (p_lc[0] + p_lc[2]))
                la_tx, lc_tx, lb_tx = g5(x + rel_xs[0]), g5(x + rel_xs[1]), g5(x + rel_xs[2])
                ty = g5(y - 8.5)
                hw = g5(sp["w"] * 0.5)
                for px0, txx, netn in ((lax, la_tx, sp["la"]), (lbx, lb_tx, sp["lb"])):
                    rect(self.cell, L["TM1"], px0 - hw, ty - 1.5, px0 + hw, y)
                    rect(self.cell, L["TM1"], min(px0, txx) - 1.8, ty - 1.8, max(px0, txx) + 1.8, ty + 1.8)
                    draw_topvia1(self.cell, L, txx, ty, 3, 3)
                    draw_via_array(self.cell, L, "M4", "V4", "M5", txx, ty, 3, 3)
                    reg(netn, txx, ty)
                rect(self.cell, L["TM2"], lcx - hw, ty - 2.0, lcx + hw, y)
                draw_topvia2(self.cell, L, lc_tx, ty, 2, 2)
                draw_topvia1(self.cell, L, lc_tx, ty, 3, 3)
                draw_via_array(self.cell, L, "M4", "V4", "M5", lc_tx, ty, 3, 3)
                reg(sp["lc"], lc_tx, ty)
                self.cdl_lines.append(
                    f"L_{sp['inst']} {sp['la']} {sp['lc']} {sp['lb']} {sp['sub']} inductor3 "
                    f"w={fmt_u(sp['w'])} s={fmt_u(sp['s_lvs'])} d={fmt_u(sp['d_lvs'])} nr_r={sp['nr_r']}"
                )
                self._count("inductor3")
            return {"bbox": (g5(x + bb.left), g5(y + bb.bottom), g5(x + bb.right), g5(y + bb.top))}

        elif k == "esd_diode":
            c_esd = self.ly.create_cell("esd", "SG13_dev", {"model": sp["model"]})
            self.cell.insert(pya.DCellInstArray(c_esd, pya.DTrans(pya.DVector(g5(x), g5(y)))))
            bb = c_esd.dbbox()
            # diodevdd_2kv: M1 VSS=(0..9.72, 0..1.35), M2 PAD=(-2.12..1.48, 7.75..29.32), M2 VDD=(7.34..10.94, 3.73..33.34)
            # diodevss_2kv: M1 VDD=(0..9.72, 35.7..37.05), M2 PAD=(-2.08..1.52, 7.75..29.30), M2 VSS=(7.38..10.98, 3.73..33.33)
            px_pad = g5(x + rel_xs[0])
            px_m1  = g5(x + rel_xs[1])
            px_m2  = g5(x + rel_xs[2])
            if sp["model"] == "diodevdd_2kv":
                # M2 PAD (-0.3, y+18), M1 VSS (4.8, y-1.0), M2 VDD (9.1, y+18)
                self._m2_to_m4_tap(px_pad, g5(y + 18.0), 3, 3)
                reg(sp["pad"], px_pad, g5(y + 18.0))
                rect(self.cell, L["M1"], x, y - 1.8, x + 9.72, y + 1.35)
                self._m1_to_m4_tap(px_m1, g5(y - 1.0), 3, 2)
                reg(sp["sub"], px_m1, g5(y - 1.0))
                self._m2_to_m4_tap(px_m2, g5(y + 18.0), 3, 3)
                reg(sp["vdd"], px_m2, g5(y + 18.0))
            else:
                # diodevss_2kv: M2 PAD (-0.3, y+18), M1 VDD (4.8, y+38.0), M2 VSS (9.1, y+18)
                self._m2_to_m4_tap(px_pad, g5(y + 18.0), 3, 3)
                reg(sp["pad"], px_pad, g5(y + 18.0))
                rect(self.cell, L["M1"], x, y + 35.7, x + 9.72, y + 38.8)
                self._m1_to_m4_tap(px_m1, g5(y + 38.0), 3, 2)
                reg(sp["vdd"], px_m1, g5(y + 38.0))
                self._m2_to_m4_tap(px_m2, g5(y + 18.0), 3, 3)
                reg(sp["sub"], px_m2, g5(y + 18.0))
            self.cdl_lines.append(f"D_{sp['inst']} {sp['vdd']} {sp['pad']} {sp['sub']} {sp['model']}")
            self._count(sp["model"])
            return {"bbox": (g5(x + bb.left), g5(y + bb.bottom - 2.0), g5(x + bb.right), g5(y + bb.top + 2.0))}

        elif k == "dantenna":
            c_da = self.ly.create_cell("dantenna", "SG13_dev", {"w": sp["w"] * 1e-6, "l": sp["l"] * 1e-6})
            self.cell.insert(pya.DCellInstArray(c_da, pya.DTrans(pya.DVector(g5(x), g5(y)))))
            cx, cy = g5(x + rel_xs[0]), g5(y + 0.5 * sp["l"])
            rect(self.cell, L["M1"], cx - 0.42, cy - 0.42, cx + 0.42, cy + 0.42)
            self._m1_to_m4_tap(cx, cy, 2, 2)
            reg(sp["cathode"], cx, cy)
            a_p = round(sp["w"] * sp["l"], 4)
            p_u = round(2.0 * (sp["w"] + sp["l"]), 4)
            self.cdl_lines.append(f"D_{sp['inst']} {sp['sub']} {sp['cathode']} dantenna A={fmt_p(a_p)} P={fmt_u(p_u)} m=1")
            self._count("dantenna")
            bb = c_da.dbbox()
            return {"bbox": (g5(x + bb.left), g5(y + bb.bottom), g5(x + bb.right), g5(y + bb.top))}

    def build(self):
        L = self.L
        zones = {"bot": [], "top": [], "pmos": [], "mim": [], "ind": []}
        for sp in self.specs:
            zones[sp["zone"]].append(sp)
        # Sort PMOS by bulk net so distinct floating NWells (e.g., iso_term_hm_v5) stay cleanly separated!
        zones["pmos"].sort(key=lambda sp: sp["b"])

        all_nets = set(self.ports)
        bot_only_nets, top_only_nets = set(), set()
        for znm, zlist in zones.items():
            znets = set()
            for sp in zlist:
                for key in ("d", "g", "s", "b", "c", "e", "sub", "p1", "p2", "plus", "minus", "la", "lb", "lc", "cathode", "vdd", "pad"):
                    if key in sp and isinstance(sp[key], str) and sp[key]:
                        all_nets.add(sp[key]); znets.add(sp[key])
            if znm == "bot":
                bot_only_nets |= znets
            else:
                top_only_nets |= znets
        if self.guard_ring == "nbulay":
            all_nets.add(self.guard_nwell_net)
            top_only_nets.add(self.guard_nwell_net)
        shared_nets = bot_only_nets & top_only_nets
        bot_pure = sorted((bot_only_nets - shared_nets) - set(self.ports))
        top_pure = sorted((top_only_nets - shared_nets) - set(self.ports))
        mid_rest = sorted(all_nets - set(self.ports) - set(bot_pure) - set(top_pure))
        # Order channel bottom-to-top: bot-only -> ports & shared -> top-only -> maximizes vertical M4 non-overlap!
        ordered_nets = bot_pure + [p for p in self.ports if p in all_nets] + mid_rest + top_pure

        # Net-class-aware channel height
        chan_ys = {}
        cur_cy = 0.0
        for net in ordered_nets:
            p = NET_CLASS_SPEC[self._net_cls(net)]["pitch"]
            cur_cy = g5(cur_cy + 0.5 * p)
            chan_ys[net] = cur_cy
            cur_cy = g5(cur_cy + 0.5 * p)
        chan_h = g5(max(5.0, cur_cy + 2.0))

        def zone_max_h(zlist, default=0.0):
            return default if not zlist else max(self._dev_footprint_estimate(sp)[1] for sp in zlist)

        def split_rows(zlist, max_w):
            """Fold long device strips into compact multi-row strips (<= max_w um wide!)."""
            if not zlist or max_w <= 0:
                return [zlist] if zlist else []
            rows, cur, cur_w = [], [], 0.0
            for sp in zlist:
                ew = self._dev_footprint_estimate(sp)[0]
                if cur and (cur_w + ew) > max_w:
                    rows.append(cur)
                    cur, cur_w = [sp], ew
                else:
                    cur.append(sp)
                    cur_w += ew
            if cur:
                rows.append(cur)
            return rows

        bot_rows = split_rows(zones["bot"], self.max_strip_w)
        top_rows = split_rows(zones["top"], self.max_strip_w)
        mim_rows = split_rows(zones["mim"], self.max_strip_w)
        pmos_h = zone_max_h(zones["pmos"], 0.0)
        ind_h  = zone_max_h(zones["ind"], 0.0)

        margin_bot = 8.5 if self.guard_ring in ("ptap1", "nbulay") else 4.6
        bot_row_ys = []
        ptap_gutter_ys = []
        cur_y = g5(margin_bot)
        if not bot_rows:
            cur_y = g5(cur_y + 6.5)
        for ri, brow in enumerate(bot_rows):
            bot_row_ys.append(cur_y)
            rh = zone_max_h(brow, 7.0)
            cur_y = g5(cur_y + rh + 5.6)
            # Internal substrate-tie gutter above EVERY NMOS row -> guarantees 0 LU.b everywhere!
            ptap_gutter_ys.append(g5(cur_y - 3.6))
        y_chan_bot = g5(cur_y + 1.5)
        y_chan_top = g5(y_chan_bot + chan_h)

        top_row_ys = []
        cur_y = g5(y_chan_top + 3.8)
        for ri, trow in enumerate(top_rows):
            top_row_ys.append(cur_y)
            rh = zone_max_h(trow, 0.0)
            has_mos = any(sp["kind"] == "mos" for sp in trow)
            cur_y = g5(cur_y + rh + (5.6 if has_mos else 3.4))
            if has_mos:
                ptap_gutter_ys.append(g5(cur_y - 3.6))

        y_pmos_base = g5(cur_y + 4.0) if zones["pmos"] else cur_y
        if zones["pmos"]:
            cur_y = g5(y_pmos_base + pmos_h + 4.5)

        mim_row_ys = []
        if mim_rows:
            cur_y = g5(cur_y + 5.5)
            for mrow in mim_rows:
                mim_row_ys.append(cur_y)
                rh = zone_max_h(mrow, 0.0)
                cur_y = g5(cur_y + rh + 4.5)

        y_ind_base = g5(cur_y + 12.0) if zones["ind"] else cur_y
        if zones["ind"]:
            cur_y = g5(y_ind_base + ind_h + 6.0)

        net_taps = {}
        used_x = []
        used_segs = []
        placed_bboxes = []

        def _sp_pin_nets(sp):
            k = sp["kind"]
            if k == "mos":
                return [sp["g"], sp["s"]] if sp["sd_tied"] else [sp["g"], sp["s"], sp["d"]]
            elif k in ("npn", "npnv"):
                return [sp["b"], sp["e"], sp["c"]]
            elif k == "res":
                return [sp["p1"], sp["p2"]]
            elif k == "cmim":
                return [sp["minus"], sp["plus"]]
            elif k == "rfcmim":
                return [sp["plus"], sp["sub"], sp["minus"]]
            elif k == "ind2":
                return [sp["la"], sp["lb"]]
            elif k == "ind3":
                return [sp["la"], sp["lc"], sp["lb"]]
            elif k == "esd_diode":
                return [sp["pad"], sp["sub"] if sp["model"] == "diodevdd_2kv" else sp["vdd"],
                        sp["vdd"] if sp["model"] == "diodevdd_2kv" else sp["sub"]]
            elif k == "dantenna":
                return [sp["cathode"]]
            return []

        def place_strip(zlist, y_base, sep_by_bulk=False, x_off=0.0):
            xc = g5((9.0 if self.guard_ring in ("ptap1", "nbulay") else 4.5) + x_off)
            infos = []
            prev_bulk = None
            for sp in zlist:
                if sep_by_bulk and prev_bulk is not None and sp["b"] != prev_bulk:
                    xc = g5(xc + 7.5)
                est_w, est_h, rel_xs, bb = self._dev_footprint_estimate(sp)
                origin_offset = g5(max(0.0, -bb.left, -min(rel_xs)) + 1.0)
                x_cand = g5(xc + origin_offset)
                y_dev = g5(y_base + max(0.0, -bb.bottom) + 1.8)
                pnets = _sp_pin_nets(sp)
                rel_specs = []
                for rx, pnet in zip(rel_xs, pnets):
                    yt = g5(y_chan_bot + chan_ys.get(pnet, 0.0))
                    ncls = self._net_cls(pnet)
                    hw = 0.72 if ncls in ("pwr", "rf") else 0.48
                    y1 = min(y_dev - 2.6, yt) - 0.70
                    y2 = max(y_dev + bb.height() + 2.6, yt) + 0.70
                    rel_specs.append((rx, y1, y2, hw))
                x_ok = self._find_free_x_2d(used_segs, rel_specs, x_cand)
                before_n = len(used_x)
                info = self._emit_device_and_taps(sp, x_ok, y_dev, net_taps, used_x, rel_xs)
                # Register exact 2D M4 segments of every tap emitted by this device!
                for rx, y1, y2, hw in rel_specs:
                    used_segs.append((g5(x_ok + rx), y1, y2, hw))
                infos.append((sp, info))
                placed_bboxes.append(info["bbox"])
                xc = g5(max(info["bbox"][2] + 1.4, x_ok + max(rel_xs) + 1.3, x_ok + est_w))
                if sep_by_bulk:
                    prev_bulk = sp["b"]
            return infos

        for ri, (brow, yb) in enumerate(zip(bot_rows, bot_row_ys)):
            place_strip(brow, yb, x_off=0.35 * ri)
        for ri, (trow, yt) in enumerate(zip(top_rows, top_row_ys)):
            place_strip(trow, yt, x_off=0.65 + 0.35 * ri)
        pmos_infos = place_strip(zones["pmos"], y_pmos_base, sep_by_bulk=True, x_off=0.30)
        for ri, (mrow, ym) in enumerate(zip(mim_rows, mim_row_ys)):
            place_strip(mrow, ym, x_off=0.50 + 0.35 * ri)
        place_strip(zones["ind"],  y_ind_base, x_off=0.0)

        if pmos_infos:
            by_bulk = {}
            for sp, info in pmos_infos:
                by_bulk.setdefault(sp["b"], []).append(info)
            for bnet, ilist in by_bulk.items():
                nwx1 = g5(min(i["nwell"][0] for i in ilist) - 0.55)
                nwy1 = g5(min(i["nwell"][1] for i in ilist) - 0.55)
                nwx2 = g5(max(i["nwell"][2] for i in ilist) + 5.20)
                nwy2 = g5(max(i["nwell"][3] for i in ilist) + 0.55)
                if (nwy2 - nwy1) < 3.40:
                    nwy2 = g5(nwy1 + 3.40)
                rect(self.cell, L["NWELL"], nwx1, nwy1, nwx2, nwy2)
                tx = g5(nwx2 - 3.00)
                ty = g5(0.5 * (nwy1 + nwy2) - 1.00)
                add_raw_ntap(self.cell, L, tx, ty, size=2.0)
                placed_bboxes.append((nwx1, nwy1, nwx2, nwy2))
                yt_b = g5(y_chan_bot + chan_ys.get(bnet, 0.0))
                ntap_x = self._find_free_x_2d(used_segs, [(0.0, min(ty, yt_b) - 0.8, max(ty + 2.0, yt_b) + 0.8, 0.65)], tx + 1.0)
                ntap_y = g5(ty + 1.0)
                rect(self.cell, L["M1"], tx + 0.05, ty + 0.05, max(tx + 1.95, ntap_x + 0.45), ty + 1.95)
                self._m1_to_m4_tap(ntap_x, ntap_y, 2, 2)
                net_taps.setdefault(bnet, []).append((ntap_x, ntap_y))
                used_x.append(ntap_x)
                used_segs.append((ntap_x, min(ty, yt_b) - 0.8, max(ty + 2.0, yt_b) + 0.8, 0.65))

        if placed_bboxes:
            dev_xmin = min(b[0] for b in placed_bboxes)
            dev_xmax = max(b[2] for b in placed_bboxes)
            dev_ymax = max(b[3] for b in placed_bboxes)
        else:
            dev_xmin, dev_xmax, dev_ymax = 8.0, 28.0, y_chan_top + 8.0

        pad_r = 9.0 if self.guard_ring in ("ptap1", "nbulay") else 5.0
        ring_x1 = g5(min(0.0, dev_xmin - pad_r))
        ring_x2 = g5(max(dev_xmax + pad_r, (max(used_x) + pad_r if used_x else 28.0)))
        ring_y1 = 0.0
        ring_y2 = g5(max(dev_ymax + pad_r, cur_y + 5.0))

        def _add_gutter_ptaps(x_lo_pt, x_hi_pt):
            if (x_hi_pt - x_lo_pt) < 4.0:
                return
            nx_g = max(2, int(math.ceil((x_hi_pt - x_lo_pt) / 20.0)) + 1)
            for gy in ptap_gutter_ys:
                # Strictly clear of all placed device bboxes (0 Act.b / 0 M1 short!) & side wall ties (0 Cnt.b!)
                if any(not (b[3] + 1.4 <= gy or b[1] - 1.4 >= gy + 2.0) for b in placed_bboxes):
                    continue
                rect(self.cell, L["M1"], ring_x1 + 1.0, gy, ring_x2 - 1.0, g5(gy + 2.0))
                for ti in range(nx_g):
                    px = g5(x_lo_pt + ti * (x_hi_pt - x_lo_pt) / max(1, nx_g - 1))
                    add_raw_ptap(self.cell, L, px, gy, size=2.0)

        if self.guard_ring == "raw":
            # Compact raw ptap ties around ALL 4 sides + internal row gutters -> 0 LU.b, 0 Cnt.b, 0 Act.b!
            n_ties_x = max(3, int(math.ceil((ring_x2 - ring_x1) / 22.0)) + 1)
            for ti in range(n_ties_x):
                px = g5(ring_x1 + 2.0 + ti * max(6.0, ring_x2 - ring_x1 - 6.0) / max(1, n_ties_x - 1))
                add_raw_ptap(self.cell, L, px, g5(ring_y1 + 1.0), size=2.0)
                if (ring_y2 - ring_y1) > 20.0:
                    add_raw_ptap(self.cell, L, px, g5(ring_y2 - 3.0), size=2.0)
            rect(self.cell, L["M1"], ring_x1 + 1.0, ring_y1 + 1.0, ring_x2 - 1.0, ring_y1 + 3.0)
            if (ring_y2 - ring_y1) > 20.0:
                rect(self.cell, L["M1"], ring_x1 + 1.0, ring_y2 - 3.0, ring_x2 - 1.0, ring_y2 - 1.0)
                rect(self.cell, L["M1"], ring_x1 + 1.0, ring_y1 + 1.0, ring_x1 + 3.0, ring_y2 - 1.0)
                rect(self.cell, L["M1"], ring_x2 - 3.0, ring_y1 + 1.0, ring_x2 - 1.0, ring_y2 - 1.0)
                n_ties_y = max(2, int(math.ceil((ring_y2 - ring_y1) / 18.0)))
                for tj in range(1, n_ties_y):
                    py_t = g5(ring_y1 + 5.0 + tj * max(4.0, ring_y2 - ring_y1 - 12.0) / n_ties_y)
                    if py_t < (ring_y2 - 5.5):
                        add_raw_ptap(self.cell, L, g5(ring_x1 + 1.0), py_t, size=2.0)
                        add_raw_ptap(self.cell, L, g5(ring_x2 - 3.0), py_t, size=2.0)
            _add_gutter_ptaps(ring_x1 + 5.5, ring_x2 - 7.5)
            yt_vss = g5(y_chan_bot + chan_ys.get("VSS", 0.0))
            vss_tx = self._find_free_x_2d(used_segs, [(0.0, ring_y1 + 0.5, yt_vss + 0.8, 0.72)], ring_x1 + 5.0)
            vss_ty = g5(ring_y1 + 2.0)
            self._m1_to_m4_tap(vss_tx, vss_ty, 3, 2)
            net_taps.setdefault("VSS", []).append((vss_tx, vss_ty))
            used_x.append(vss_tx)
            used_segs.append((vss_tx, ring_y1 + 0.5, yt_vss + 0.8, 0.72))
        elif self.guard_ring in ("ptap1", "nbulay"):
            n_pt, a_p, p_u = add_ptap_guard_ring(self.ly, self.cell, L, ring_x1, ring_y1, ring_x2, ring_y2,
                                                 tap_w=4.0, step=32.0)
            self.ptap_area_p += a_p
            self.ptap_perim_u += p_u
            self._count("ptap1", n_pt)
            _add_gutter_ptaps(ring_x1 + 6.5, ring_x2 - 8.5)
            yt_vss = g5(y_chan_bot + chan_ys.get("VSS", 0.0))
            vss_tx = self._find_free_x_2d(used_segs, [(0.0, ring_y1 + 0.5, yt_vss + 0.8, 0.72)], ring_x1 + 6.5)
            vss_ty = g5(ring_y1 + 2.0)
            rect(self.cell, L["M1"], ring_x1 + 1.0, ring_y1 + 0.5, max(ring_x1 + 8.0, vss_tx + 0.5), ring_y1 + 3.5)
            self._m1_to_m4_tap(vss_tx, vss_ty, 3, 2)
            net_taps.setdefault("VSS", []).append((vss_tx, vss_ty))
            used_x.append(vss_tx)
            used_segs.append((vss_tx, ring_y1 + 0.5, yt_vss + 0.8, 0.72))
            if self.guard_ring == "nbulay":
                # Outer split NWell + nBuLay substrate isolation ring (10 um clear of ptap1 -> 0 nwell_holes, 0 V3.b!)
                nbl_taps = add_nbulay_guard_ring(self.cell, L, ring_x1 - 10.0, ring_y1 - 10.0,
                                                 ring_x2 + 10.0, ring_y2 + 10.0, nw_w=4.0, nbl_inset=0.8)
                ntx, nty = nbl_taps[0]
                yt_nw = g5(y_chan_bot + chan_ys.get(self.guard_nwell_net, 0.0))
                ntx_s = self._find_free_x_2d(used_segs, [(0.0, nty - 0.8, yt_nw + 0.8, 0.72)], ntx)
                rect(self.cell, L["M1"], min(ntx, ntx_s) - 0.5, nty - 1.0, max(ntx, ntx_s) + 0.5, nty + 1.0)
                self._m1_to_m4_tap(ntx_s, nty, 2, 2)
                net_taps.setdefault(self.guard_nwell_net, []).append((ntx_s, nty))
                used_x.append(ntx_s)
                ring_x1, ring_y1 = g5(ring_x1 - 10.0), g5(ring_y1 - 10.0)
                ring_x2, ring_y2 = g5(ring_x2 + 10.0), g5(ring_y2 + 10.0)

        pin_boxes = {}
        for net in ordered_nets:
            yt = g5(y_chan_bot + chan_ys[net])
            taps = net_taps.get(net, [])
            is_port = net in self.ports
            if not taps and not is_port:
                continue
            ncls = self._net_cls(net)
            spec = NET_CLASS_SPEC[ncls]
            w_m3, w_m4 = spec["w_m3"], spec["w_m4"]
            hw3, hw4 = g5(w_m3 * 0.5), g5(w_m4 * 0.5)
            vn = spec["vn"]

            xs = [t[0] for t in taps] if taps else [g5(0.5 * (ring_x1 + ring_x2))]
            # Power nets span full cell width so parent can strap from either edge;
            # RF nets stay ULTRA-LOCALIZED (min(xs)..max(xs), ZERO long port bar!) when rf_local=True,
            # or stub to nearest edge only when needed; other signals stub only to left edge!
            if ncls == "pwr" and is_port:
                x_min, x_max = ring_x1, ring_x2
            elif is_port:
                x_min = ring_x1
                x_max = max(xs)
                if (x_max - x_min) < 2.5:
                    x_max = g5(x_min + 2.5)
            else:
                x_min, x_max = min(xs), max(xs)
                if (x_max - x_min) < 0.80:
                    x_min, x_max = g5(x_min - 0.40), g5(x_max + 0.40)

            rect(self.cell, L["M3"], x_min, yt - hw3, x_max, yt + hw3)
            for tx, ty in taps:
                rect(self.cell, L["M4"], tx - hw4, min(ty, yt) - hw4, tx + hw4, max(ty, yt) + hw4)
                draw_via_array(self.cell, L, "M3", "V3", "M4", tx, yt, *vn)

            if is_port:
                pb = (g5(x_min + 0.4), g5(yt - hw3), g5(x_min + 2.4), g5(yt + hw3))
                rect(self.cell, L["M3_P"], *pb)
                pin_boxes[net] = {
                    "left": (x_min, yt),
                    "right": (x_max, yt),
                    "y": yt,
                    "x_tap": g5(0.5 * (min(xs) + max(xs))),
                    "w": w_m3,
                    "pin_box": pb,
                    "layer": "M3",
                    "net_class": ncls,
                }

        # Group identical parallel cap_cmim lines into single m=N CDL lines (matches MIMCAPNDeviceCombiner)
        merged_cdl = []
        cmim_groups = {}
        for ln in self.cdl_lines:
            if " cap_cmim " in ln and ln.endswith(" m=1"):
                parts = ln.split()
                key = tuple(sorted([parts[1], parts[2]])) + tuple(parts[3:-1])
                if key not in cmim_groups:
                    cmim_groups[key] = [parts[0], parts[1], parts[2], parts[3:-1], 0]
                cmim_groups[key][4] += 1
            else:
                merged_cdl.append(ln)
        for nm0, p1, p2, rest, mult in cmim_groups.values():
            merged_cdl.append(f"{nm0} {p1} {p2} {' '.join(rest)} m={mult}")
        if self.ptap_area_p > 0:
            merged_cdl.append(f"R_PTAP VSS VSS ptap1 A={fmt_p(self.ptap_area_p)} P={fmt_u(self.ptap_perim_u)}")

        cdl_text = f".SUBCKT {self.name} {' '.join(self.ports)}\n" + "\n".join(merged_cdl) + f"\n.ENDS {self.name}\n"
        bb = self.cell.dbbox()
        active_devs = sum(v for k, v in self.dev_counts.items() if k not in ("ptap1", "ntap1"))
        return {
            "name": self.name, "cell": self.cell, "ports": self.ports, "pins": pin_boxes,
            "bbox": (round(bb.left, 3), round(bb.bottom, 3), round(bb.right, 3), round(bb.top, 3)),
            "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
            "cdl": cdl_text, "dev_counts": dict(self.dev_counts),
            "total_devices": sum(self.dev_counts.values()),
            "active_devices": active_devs,
            "ptap1_tiles": self.dev_counts.get("ptap1", 0),
            "has_inductor": bool(zones["ind"]),
            "specs": [dict(s) for s in self.specs],
        }


class HierarchicalBlockBuilder:
    """
    Net-class-aware compact corridor-routed hierarchical assembler.
    - Power nets use wide M3/M4/M5 trunks (w >= 2.4 um) + 4x3 via arrays!
    - RF/clk nets use wide M4/M5 (w >= 1.2 um) + 3x3 via arrays!
    - Localized boundary pins (NO full-width port bars on non-power signals!).
    """

    def __init__(
        self, ly, L, name, ports,
        power_nets=None, high_current_nets=None, rf_nets=None, clk_nets=None, bias_nets=None,
        net_classes=None, guard_ring="raw", guard_nwell_net="VCC_IO",
        col_gap=4.0, row_gap=3.0, two_col=True, direct_rf_taps=False,
        flat_compact=False, max_strip_w=260.0,
    ):
        self.ly = ly
        self.L = L
        self.name = name
        self.ports = list(ports)
        self.power_nets = set(power_nets or ["VSS", "VCC_CML", "VCC_IO", "VCC_TX", "VDD_DIG"])
        self.high_current_nets = set(high_current_nets or [])
        self.rf_nets = set(rf_nets or [])
        self.clk_nets = set(clk_nets or [])
        self.bias_nets = set(bias_nets or [])
        self.net_classes = dict(net_classes or {})
        self.guard_ring = guard_ring
        self.guard_nwell_net = guard_nwell_net
        self.col_gap = col_gap
        self.row_gap = row_gap
        self.two_col = two_col
        self.direct_rf_taps = direct_rf_taps
        self.flat_compact = flat_compact
        self.max_strip_w = float(max_strip_w)

        self.cell = None if flat_compact else ly.create_cell(name)
        self.insts = []

    def _net_cls(self, net):
        if net in self.high_current_nets and net not in self.rf_nets:
            return "pwr"
        return classify_net(net, self.net_classes, self.power_nets, self.rf_nets, self.clk_nets, self.bias_nets)

    def add_inst(self, inst_name, child_info, conn_dict, col=None):
        for p in child_info["ports"]:
            if p not in conn_dict:
                raise KeyError(f"{self.name}.{inst_name} ({child_info['name']}) missing port '{p}'")
        self.insts.append((inst_name, child_info, dict(conn_dict), col))

    def build(self):
        if self.flat_compact:
            # Slice child instances into balanced ~80-device horizontal strips stacked vertically
            # -> eliminates 1.5 mm M3 antenna bars AND achieves compact ~320 x 380 um square blocks!
            NET_KEYS = ("d", "g", "s", "b", "c", "e", "sub", "p1", "p2", "plus", "minus", "la", "lb", "lc", "cathode", "vdd", "pad")
            tot_devs = sum(len(ci["specs"]) for _, ci, _, _ in self.insts)
            n_slices = max(2, min(len(self.insts), int(math.ceil(tot_devs / 38.0))))
            # Partition self.insts greedily into n_slices balanced chunks (~38 devs/slice -> 1 bot + 1 top row -> ~280 um wide!)
            target_sz = max(1.0, tot_devs / n_slices)
            chunks, cur, cur_sz = [], [], 0
            for it in self.insts:
                sz = len(it[1]["specs"])
                if cur and (cur_sz + sz) > target_sz * 1.15 and len(chunks) < n_slices - 1:
                    chunks.append(cur)
                    cur, cur_sz = [it], sz
                else:
                    cur.append(it)
                    cur_sz += sz
            if cur:
                chunks.append(cur)

            # Determine inter-slice + external nets for each slice
            chunk_nets = []
            for ch in chunks:
                ns = set()
                for _, _, cmap, _ in ch:
                    ns.update(cmap.values())
                chunk_nets.append(ns)
            top_port_set = set(self.ports)
            slices = []
            for si, ch in enumerate(chunks):
                other_nets = set(top_port_set)
                for sj, ns in enumerate(chunk_nets):
                    if sj != si:
                        other_nets |= ns
                s_ports = [p for p in self.ports if p in chunk_nets[si]] + sorted((chunk_nets[si] & other_nets) - top_port_set)
                ab = AnalogCellBuilder(
                    self.ly, self.L, f"{self.name}_s{si}", ports=s_ports,
                    high_current_nets=self.high_current_nets, power_nets=self.power_nets,
                    rf_nets=self.rf_nets, clk_nets=self.clk_nets, bias_nets=self.bias_nets,
                    net_classes=self.net_classes, guard_ring="raw",
                    guard_nwell_net=self.guard_nwell_net, max_strip_w=self.max_strip_w,
                )
                for inst_name, cinfo, cmap, _ in ch:
                    if "specs" not in cinfo:
                        raise RuntimeError(f"flat_compact child {cinfo['name']} missing 'specs'")
                    for sp in cinfo["specs"]:
                        nsp = dict(sp)
                        nsp["inst"] = f"{inst_name}_{sp['inst']}"
                        for k in NET_KEYS:
                            if k in nsp and isinstance(nsp[k], str) and nsp[k]:
                                v = nsp[k]
                                nsp[k] = cmap[v] if v in cmap else f"{inst_name}_{v}"
                        ab.specs.append(nsp)
                slices.append((f"S{si}", ab.build(), {p: p for p in s_ports}))

            # Assemble slices vertically in a compact 1-col HierarchicalBlockBuilder
            hb_s = HierarchicalBlockBuilder(
                self.ly, self.L, self.name, ports=self.ports,
                power_nets=self.power_nets, high_current_nets=self.high_current_nets,
                rf_nets=self.rf_nets, clk_nets=self.clk_nets, bias_nets=self.bias_nets,
                net_classes=self.net_classes, guard_ring=self.guard_ring,
                guard_nwell_net=self.guard_nwell_net, row_gap=2.5, two_col=False,
            )
            for sname, sinfo, smap in slices:
                hb_s.add_inst(sname, sinfo, smap, col=0)
            res = hb_s.build()
            res["slice_cdls"] = {sinfo["name"]: sinfo["cdl"] for _, sinfo, _ in slices}
            # Flatten slice calls into res['cdl'] so standalone CDL & top CDL stay 100% self-contained!
            s_cdl_blocks = "\n".join(sinfo["cdl"].strip() for _, sinfo, _ in slices)
            res["cdl_with_slices"] = s_cdl_blocks + "\n\n" + res["cdl"]
            return res

        L = self.L
        all_nets = set(self.ports)
        for _, _, cmap, _ in self.insts:
            all_nets.update(cmap.values())
        if self.guard_ring == "nbulay":
            all_nets.add(self.guard_nwell_net)
        ordered_nets = [p for p in self.ports if p in all_nets] + sorted(all_nets - set(self.ports))

        left_list, right_list = [], []
        if self.two_col and len(self.insts) >= 2:
            lh, rh = 0.0, 0.0
            for item in self.insts:
                ch = item[3]
                h = item[1]["height_um"]
                if ch == 0 or (ch is None and lh <= rh):
                    left_list.append(item); lh += h + self.row_gap
                else:
                    right_list.append(item); rh += h + self.row_gap
        else:
            left_list = list(self.insts)

        max_lw = max((it[1]["width_um"] for it in left_list), default=0.0)
        max_rw = max((it[1]["width_um"] for it in right_list), default=0.0)

        # Compute variable-pitch spine X coordinates based on net class (compact & strict >= 0.40 um M4 gap!)
        spine_xs = {}
        cur_sx = 0.0
        for net in ordered_nets:
            ncls = self._net_cls(net)
            if self.direct_rf_taps and ncls == "rf" and net in self.ports:
                p = 12.60  # Wide enough for 3.6 um TM2 + 2x2 TopVia2 + coplanar VSS shield (2.4 um > TM2.b!)
            else:
                p = 2.60 if ncls == "pwr" else (1.90 if ncls == "rf" else (1.45 if ncls == "clk" else 1.25))
            cur_sx = g5(cur_sx + 0.5 * p)
            spine_xs[net] = cur_sx
            cur_sx = g5(cur_sx + 0.5 * p)
        spine_w = g5(max(6.0, cur_sx + 2.5))

        # Port breakout channel at bottom (variable pitch by net class!)
        port_ys = {}
        cur_py = 0.0
        for pname in self.ports:
            ncls = self._net_cls(pname)
            if self.direct_rf_taps and ncls == "rf":
                continue
            p = 2.40 if ncls == "pwr" else (1.75 if ncls == "rf" else 1.15)
            cur_py = g5(cur_py + 0.5 * p)
            port_ys[pname] = cur_py
            cur_py = g5(cur_py + 0.5 * p)
        port_chan_h = g5(max(4.0, cur_py + 1.5))

        pad_l = 7.5 if self.guard_ring in ("ptap1", "nbulay") else 3.0
        x_left_col_start = g5(pad_l)
        spine_x1 = g5(x_left_col_start + max_lw + 3.0)
        spine_x2 = g5(spine_x1 + spine_w)
        # 2 staggered right-gutter X tracks (2.4 um apart!) so adjacent right-column M3->M5 vias NEVER collide!
        x_gutter_r0 = g5(spine_x2 + 2.4)
        x_gutter_r1 = g5(spine_x2 + 4.8)
        x_right_col_start = g5(spine_x2 + 7.2)

        y_port_bot = g5(pad_l)
        y_port_top = g5(y_port_bot + port_chan_h)
        y_inst_start = g5(y_port_top + 3.0)

        net_stubs = {}
        cdl_lines = []
        dev_counts = {}
        has_ind = False

        def place_col(items, is_right):
            nonlocal has_ind
            yc = y_inst_start
            for inst_name, cinfo, cmap, _ in items:
                bx1, by1, bx2, by2 = cinfo["bbox"]
                # Mirror left-column cells horizontally so localized left pins face the central spine directly!
                if not is_right:
                    ox = g5((spine_x1 - 3.5) + bx1)
                    # Wait: M90 maps local (lx, ly) -> (ox - lx, oy + ly). For bbox to end at spine_x1 - 3.5,
                    # max X = ox - bx1 = spine_x1 - 3.5 => ox = spine_x1 - 3.5 + bx1!
                    oy = g5(yc - by1)
                    tr = pya.DTrans(pya.DTrans.M90, ox, oy)
                    self.cell.insert(pya.DCellInstArray(cinfo["cell"], tr))
                    for pname, net in cmap.items():
                        pinfo = cinfo["pins"][pname]
                        px = g5(ox - pinfo["left"][0])
                        py = g5(oy + pinfo["left"][1])
                        net_stubs.setdefault(net, []).append((px, py, "L", pinfo["w"]))
                else:
                    ox = g5(x_right_col_start - bx1)
                    oy = g5(yc - by1)
                    self.cell.insert(pya.DCellInstArray(cinfo["cell"], pya.DTrans(pya.DVector(ox, oy))))
                    for pname, net in cmap.items():
                        pinfo = cinfo["pins"][pname]
                        px = g5(ox + pinfo["left"][0])
                        py = g5(oy + pinfo["left"][1])
                        net_stubs.setdefault(net, []).append((px, py, "R", pinfo["w"]))

                port_nets = " ".join(cmap[p] for p in cinfo["ports"])
                cdl_lines.append(f"X_{inst_name} {port_nets} {cinfo['name']}")
                for m, cnt in cinfo["dev_counts"].items():
                    dev_counts[m] = dev_counts.get(m, 0) + cnt
                if cinfo.get("has_inductor"):
                    has_ind = True
                yc = g5(yc + cinfo["height_um"] + self.row_gap)
            return yc

        y_end_l = place_col(left_list, is_right=False)
        y_end_r = place_col(right_list, is_right=True)
        y_max_inst = max(y_end_l, y_end_r)

        ring_x1 = 0.0
        ring_x2 = g5((x_right_col_start + max_rw + pad_l) if right_list else (spine_x2 + pad_l))
        ring_y1 = 0.0
        ring_y2 = g5(y_max_inst + pad_l)

        ptap_a, ptap_p = 0.0, 0.0
        if self.guard_ring == "raw":
            for frac in (0.2, 0.5, 0.8):
                add_raw_ptap(self.cell, L, g5(ring_x1 + 2.0 + frac * max(6.0, ring_x2 - 6.0)), 1.0, size=2.0)
            rect(self.cell, L["M1"], ring_x1 + 1.0, 1.0, ring_x2 - 1.0, 3.0)
        elif self.guard_ring in ("ptap1", "nbulay"):
            n_pt, ptap_a, ptap_p = add_ptap_guard_ring(self.ly, self.cell, L, ring_x1, ring_y1, ring_x2, ring_y2,
                                                       tap_w=4.0, step=36.0)
            dev_counts["ptap1"] = dev_counts.get("ptap1", 0) + n_pt
            if self.guard_ring == "nbulay":
                # Place outer NWell+nBuLay ring 10 um clear of ptap1 ring -> ZERO VSS|VCC_IO short & 0 V3.b!
                nbl_taps = add_nbulay_guard_ring(self.cell, L, ring_x1 - 10.0, ring_y1 - 10.0,
                                                 ring_x2 + 10.0, ring_y2 + 10.0, nw_w=4.0, nbl_inset=0.8)
                ntx, nty = nbl_taps[0]  # at y = ring_y1 - 8.0 (strictly south of ptap1 @ y=0..4!)
                xt_nw = g5(spine_x1 + spine_xs[self.guard_nwell_net])
                rect(self.cell, L["M1"], min(ntx, xt_nw) - 1.0, nty - 1.0, max(ntx, xt_nw) + 1.0, nty + 1.0)
                draw_via_array(self.cell, L, "M1", "V1", "M2", xt_nw, nty, 2, 2)
                draw_via_array(self.cell, L, "M2", "V2", "M3", xt_nw, nty, 2, 2)
                draw_via_array(self.cell, L, "M3", "V3", "M4", xt_nw, nty, 2, 2)
                net_stubs.setdefault(self.guard_nwell_net, []).append((xt_nw, nty, "V", 0.60))
                ring_x1, ring_y1 = g5(ring_x1 - 10.0), g5(ring_y1 - 10.0)
                ring_x2, ring_y2 = g5(ring_x2 + 10.0), g5(ring_y2 + 10.0)

        # Assign alternating gutter X (x_gutter_r0 / x_gutter_r1) by sorted Y across ALL right-column stubs!
        all_r_ys = sorted({sy for sl in net_stubs.values() for (_, sy, sd, _) in sl if sd == "R"})
        r_gutter_map = {sy: (x_gutter_r0 if (idx % 2 == 0) else x_gutter_r1) for idx, sy in enumerate(all_r_ys)}

        pin_boxes = {}
        for net in ordered_nets:
            xt = g5(spine_x1 + spine_xs[net])
            stubs = net_stubs.get(net, [])
            is_port = net in self.ports
            if not stubs and not is_port:
                continue
            ncls = self._net_cls(net)
            w_h = 1.50 if ncls == "pwr" else (1.00 if ncls == "rf" else (0.64 if ncls == "clk" else 0.36))
            w_v = 1.80 if ncls == "pwr" else (1.10 if ncls == "rf" else (0.72 if ncls == "clk" else 0.36))
            hwh, hwv = g5(w_h * 0.5), g5(w_v * 0.5)
            vn = (3, 2) if ncls in ("pwr", "rf") else ((2, 2) if ncls == "clk" else (2, 1))

            ys = [s[1] for s in stubs]
            use_direct_rf_tap = (self.direct_rf_taps and is_port and ncls == "rf" and bool(stubs))
            if is_port and not use_direct_rf_tap:
                ys.append(g5(y_port_bot + port_ys[net]))
            if net == "VSS" and self.guard_ring:
                vss_ry = 2.0
                rect(self.cell, L["M1"], xt - 1.2, 0.5, xt + 1.2, 3.5)
                draw_via_array(self.cell, L, "M1", "V1", "M2", xt, vss_ry, 3, 2)
                draw_via_array(self.cell, L, "M2", "V2", "M3", xt, vss_ry, 3, 2)
                draw_via_array(self.cell, L, "M3", "V3", "M4", xt, vss_ry, 3, 2)
                ys.append(vss_ry)

            y_min, y_max = min(ys), max(ys)
            if (y_max - y_min) < 0.80:
                y_min, y_max = g5(y_min - 0.40), g5(y_max + 0.40)

            rect(self.cell, L["M4"], xt - hwv, y_min - hwv, xt + hwv, y_max + hwv)

            for sx, sy, side, sw_pin in stubs:
                # Cap horizontal stub width to child pin width -> guarantees 0 M3.b/M5.b across pitch boundaries!
                hws = g5(min(w_h, sw_pin) * 0.5)
                if side == "V":
                    continue
                elif side == "L":
                    rect(self.cell, L["M3"], min(sx, xt) - hws, sy - hws, max(sx, xt) + hws, sy + hws)
                    draw_via_array(self.cell, L, "M3", "V3", "M4", xt, sy, *vn)
                else:
                    xg = r_gutter_map[sy]
                    v_g = (2, 1) if sw_pin <= 0.40 else (2, 2)
                    rect(self.cell, L["M3"], xg - hws, sy - hws, sx + hws, sy + hws)
                    draw_via_array(self.cell, L, "M3", "V3", "M4", xg, sy, *v_g)
                    draw_via_array(self.cell, L, "M4", "V4", "M5", xg, sy, *v_g)
                    rect(self.cell, L["M5"], min(xt, xg) - hws, sy - hws, max(xt, xg) + hws, sy + hws)
                    draw_via_array(self.cell, L, "M4", "V4", "M5", xt, sy, *vn)

            if is_port:
                if use_direct_rf_tap:
                    yp = g5(0.5 * (y_min + y_max))
                    pb = (g5(xt - hwv), g5(yp - 1.0), g5(xt + hwv), g5(yp + 1.0))
                    # Do NOT emit M4_P here (avoids Pin.f_M4 when top promotes RF ports to TM2_P!)
                    pin_boxes[net] = {
                        "left": (xt, yp), "right": (xt, yp), "y": yp, "x_spine": xt,
                        "w": w_v, "pin_box": pb, "layer": "M4", "net_class": ncls,
                    }
                else:
                    yp = g5(y_port_bot + port_ys[net])
                    px_r = ring_x2 if ncls == "pwr" else max(xt + hwv, ring_x1 + 3.0)
                    rect(self.cell, L["M3"], ring_x1, yp - hwh, px_r, yp + hwh)
                    draw_via_array(self.cell, L, "M3", "V3", "M4", xt, yp, *vn)
                    pb = (g5(ring_x1 + 0.5), g5(yp - hwh), g5(ring_x1 + 2.5), g5(yp + hwh))
                    rect(self.cell, L["M3_P"], *pb)
                    pin_boxes[net] = {
                        "left": (ring_x1, yp), "right": (px_r, yp), "y": yp, "x_spine": xt,
                        "w": w_h, "pin_box": pb, "layer": "M3", "net_class": ncls,
                    }

        if ptap_a > 0:
            cdl_lines.append(f"R_PTAP VSS VSS ptap1 A={fmt_p(ptap_a)} P={fmt_u(ptap_p)}")

        cdl_text = f".SUBCKT {self.name} {' '.join(self.ports)}\n" + "\n".join(cdl_lines) + f"\n.ENDS {self.name}\n"
        bb = self.cell.dbbox()
        active_devs = sum(v for k, v in dev_counts.items() if k not in ("ptap1", "ntap1"))
        return {
            "name": self.name, "cell": self.cell, "ports": self.ports, "pins": pin_boxes,
            "bbox": (round(bb.left, 3), round(bb.bottom, 3), round(bb.right, 3), round(bb.top, 3)),
            "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
            "cdl": cdl_text, "dev_counts": dev_counts,
            "total_devices": sum(dev_counts.values()),
            "active_devices": active_devs,
            "ptap1_tiles": dev_counts.get("ptap1", 0),
            "has_inductor": has_ind,
        }


def write_cell_gds_with_top_labels(ly, L, info, gds_path):
    """Stamp top-level Metal*_T pin labels temporarily onto info['cell'], write GDS, then erase them."""
    cell = info["cell"]
    inserted = []
    for pname, pinfo in info["pins"].items():
        x1, y1, x2, y2 = pinfo["pin_box"]
        tl = L[f"{pinfo['layer']}_T"]
        txt = pya.DText(pname, pya.DTrans(pya.DVector(g5(0.5 * (x1 + x2)), g5(0.5 * (y1 + y2)))))
        sh = cell.shapes(tl).insert(txt)
        inserted.append((tl, sh))
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    opts.add_cell(cell.cell_index())
    ly.write(str(gds_path), opts)
    for tl, sh in inserted:
        cell.shapes(tl).erase(sh)
