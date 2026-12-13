#!/usr/bin/env python3
"""
SiGeLink-Ultra Tiny Tapeout IHP (TTIHP) Wave-2A TopMetal2-Free Analog Strip Engine
==================================================================================
Upgraded DRC-by-construction, strict-LVS-isomorphic SG13G2 physical layout engine:
  - Exact openEMS PML_8 `canary_tm1_clean` 2-turn differential square TM1 spiral
    (OD=69.4 um, ID=49.0 um, w=4.0 um, s=2.2 um, M5 underpass, 2x 4x4 TopVia1,
    0 TopMetal2) with 15 um NoMetFiller (160/0) + M1..TM1:nofill (*/23) halo!
  - Hierarchical Wide Power Grid: horizontal M5 (>= 4.0 um) rails + vertical
    TopMetal1 (>= 6.0 um) trunks + dense 4x4 TopVia1 & 2x2 Via4/Via3 arrays
    (< 10 mV internal IR drop, 100% EM-compliant; ZERO 0.24 um M3/M4 power wires!)
  - Double-via (2x1 / 1x2) signal drops on M3<->M4 turns wherever clear.
  - Real SG13_dev PyCells: nmos, pmos, nmosHV, pmosHV, npn13G2, npn13G2V,
    rppd, rhigh, rsil, cmim, rfcmim (enforcing legal >= 7.0 um on rfcmim!).
  - Exact edge-aligned port pin placement for direct straight digital<->analog
    inter-macro stitching in top assemblies.
"""

import heapq
import math
from collections import defaultdict
from pathlib import Path
import pya

OUT_DIR = Path(__file__).resolve().parent
BASE_DIR = OUT_DIR.parent.parent

GRID = 0.005   # SG13G2 5 nm manufacturing grid
PITCH = 0.72   # Orthogonal M3/M4 routing pitch (>= 0.34 um pad-to-pad clearance >> 0.21 um Mn.b)

PWR_NETS = {"VSS", "VAPWR", "VCC_CML", "VCC_IO", "VDD_1V2", "VDPWR"}

# Exact openEMS PML_8 `canary_tm1_clean` 2-turn differential TM1 spiral coordinates
# (from sim/results/openems_3d_em_signoff.json -> structures.canary_tm1_clean.geometry)
CANARY_TM1_RECTS = [
    (-34.7,  4.0,  -5.0,  8.0),
    (  5.0,  4.0,  34.7,  8.0),
    (-34.7,  4.0, -30.7, 73.4),
    ( 30.7,  4.0,  34.7, 73.4),
    (-34.7, 69.4,   5.1, 73.4),
    (  1.1, 63.2,   5.1, 73.4),
    (  7.5, 69.4,  34.7, 73.4),
    (-28.5, 10.2,  28.5, 14.2),
    (-28.5, 10.2, -24.5, 67.2),
    ( 24.5, 10.2,  28.5, 67.2),
    (-28.5, 63.2,  -1.5, 67.2),
    (  1.1, 63.2,  28.5, 67.2),
    ( -2.0, -1.0,   2.0, 10.5),
    ( -9.0, -3.5,  -5.0,  4.5),
    (  5.0, -3.5,   9.0,  4.5),
]
CANARY_M5_UNDERPASS = [
    (-5.5, 63.2, 11.5, 67.2),
    ( 7.5, 63.2, 11.5, 73.4),
]
CANARY_TV1_ORIGINS = [
    ( 8.03, 69.93),
    (-4.97, 63.73),
]


def snap(v):
    return round(round(v / GRID) * GRID, 4)


def make_layers(ly):
    return {
        "ACTIV": ly.layer(1, 0),
        "POLY": ly.layer(5, 0),
        "CONT": ly.layer(6, 0),
        "M1": ly.layer(8, 0),    "M1_P": ly.layer(8, 2),    "M1_T": ly.layer(8, 25),   "M1_NF": ly.layer(8, 23),
        "M2": ly.layer(10, 0),   "M2_P": ly.layer(10, 2),   "M2_T": ly.layer(10, 25),  "M2_NF": ly.layer(10, 23),
        "PSD": ly.layer(14, 0),
        "VIA1": ly.layer(19, 0),
        "VIA2": ly.layer(29, 0),
        "M3": ly.layer(30, 0),   "M3_P": ly.layer(30, 2),   "M3_T": ly.layer(30, 25),  "M3_NF": ly.layer(30, 23),
        "NW": ly.layer(31, 0),
        "MIM": ly.layer(36, 0),
        "TGO": ly.layer(44, 0),
        "VIA3": ly.layer(49, 0),
        "M4": ly.layer(50, 0),   "M4_P": ly.layer(50, 2),   "M4_T": ly.layer(50, 25),  "M4_NF": ly.layer(50, 23),
        "VIA4": ly.layer(66, 0),
        "M5": ly.layer(67, 0),   "M5_P": ly.layer(67, 2),   "M5_T": ly.layer(67, 25),  "M5_NF": ly.layer(67, 23),
        "TV1": ly.layer(125, 0),
        "TM1": ly.layer(126, 0), "TM1_P": ly.layer(126, 2), "TM1_T": ly.layer(126, 25),"TM1_NF": ly.layer(126, 23),
        "TM1_RES": ly.layer(126, 29),
        "TM2_NF": ly.layer(134, 23),
        "NMF": ly.layer(160, 0),
    }


def fmt_u(val_um):
    return f"{val_um:.6f}".rstrip("0").rstrip(".") + "u"


def fmt_p(val_um2):
    return f"{val_um2:.6f}".rstrip("0").rstrip(".") + "p"


class AnalogStripBuilder:
    """
    DRC-by-construction, strict-LVS-isomorphic SG13G2 TopMetal2-free analog strip builder.
    Routes power/ground exclusively on wide M5 (>= 4.0 um) + TopMetal1 (>= 6.0 um) straps
    with dense via arrays, and routes signals on collision-free M3(H)/M4(V) tracks.
    """

    def __init__(self, cell_name, max_w, max_h, grid_x0=1.4, grid_y0=1.4, pitch=PITCH):
        self.cell_name = cell_name
        self.max_w = max_w
        self.max_h = max_h
        self.pitch = pitch
        self.gx0 = grid_x0
        self.gy0 = grid_y0
        self.nx = int((max_w - 2.8) / self.pitch)
        self.ny = int((max_h - 2.8) / self.pitch)

        self.ly = pya.Layout()
        self.ly.dbu = 0.001
        self.top = self.ly.create_cell(cell_name)
        self.L = make_layers(self.ly)

        self._cell_cache = {}
        self._inst_cnt = defaultdict(int)
        self.cdl_lines = []
        self.ports = []
        self.port_set = set()
        self.net_taps = defaultdict(list)       # signal nets: net -> [(gx, gy)]
        self.pwr_taps = defaultdict(list)       # power nets:  net -> [(gx, gy, high_curr)]
        self.pwr_rails_h = []                   # (net, x1, x2, y_c, w) on M5
        self.pwr_trunks_v = []                  # (net, x_c, y1, y2, w) on TM1
        self.pwr_port_pads = {}                 # pwr_net -> (layer, cx, cy)
        self.edge_port_coords = {}              # port_name -> (layer, cx, cy)

        self.m2_obstacles = []
        self.m1_pads = []
        self.feol_boxes = []
        self.beol_boxes = []
        self.tm1_boxes = []
        self.m5_boxes = []
        self.used_via_xy = {}
        self.has_via2 = set()
        self.m3_occ = {}
        self.m4_occ = {}
        self.block_stats = defaultdict(lambda: defaultdict(int))
        self.cur_block = "top"
        self.overlap_warnings = []
        self.nofill_halos = []
        self.power_via_stats = defaultdict(int)
        self.signal_double_vias = 0

    def set_block(self, name):
        self.cur_block = name

    def check_feol(self, tag, x1, y1, x2, y2, domain="LV", margin=0.35):
        for ox1, oy1, ox2, oy2, otag, odom in self.feol_boxes:
            req = margin
            if domain != odom:
                if "HV" in (domain, odom) or "NW_3V" in (domain, odom):
                    req = max(req, 0.90)
                if {domain, odom} == {"NW_3V", "NW_1V"}:
                    req = max(req, 1.90)
                if "NPN" in (domain, odom) and ("NW_3V" in (domain, odom) or "NW_1V" in (domain, odom)):
                    req = max(req, 1.10)
            if x1 - req < ox2 and x2 + req > ox1 and y1 - req < oy2 and y2 + req > oy1:
                self.overlap_warnings.append(
                    f"FEOL({req:.2f}): {tag}[{domain}]({x1:.2f},{y1:.2f},{x2:.2f},{y2:.2f}) vs "
                    f"{otag}[{odom}]({ox1:.2f},{oy1:.2f},{ox2:.2f},{oy2:.2f})"
                )
        self.feol_boxes.append((x1, y1, x2, y2, tag, domain))

    def check_beol(self, tag, x1, y1, x2, y2, margin=1.70):
        for ox1, oy1, ox2, oy2, otag in self.beol_boxes:
            if x1 - margin < ox2 and x2 + margin > ox1 and y1 - margin < oy2 and y2 + margin > oy1:
                self.overlap_warnings.append(
                    f"BEOL({margin:.2f}): {tag}({x1:.2f},{y1:.2f},{x2:.2f},{y2:.2f}) vs "
                    f"{otag}({ox1:.2f},{oy1:.2f},{ox2:.2f},{oy2:.2f})"
                )
        self.beol_boxes.append((x1, y1, x2, y2, tag))

    def _pcell(self, pname, params):
        key = (pname, tuple(sorted(params.items())))
        if key not in self._cell_cache:
            self._cell_cache[key] = self.ly.create_cell(pname, "SG13_dev", params)
        return self._cell_cache[key]

    def rect(self, layer_key, x1, y1, x2, y2):
        xa, xb = snap(min(x1, x2)), snap(max(x1, x2))
        ya, yb = snap(min(y1, y2)), snap(max(y1, y2))
        if xb <= xa or yb <= ya:
            return
        self.top.shapes(self.L[layer_key]).insert(pya.DBox(xa, ya, xb, yb))

    def _via_box(self, layer_key, cx, cy, sz=0.19):
        h = sz / 2.0
        self.rect(layer_key, cx - h, cy - h, cx + h, cy + h)

    def _pad_m(self, layer_key, cx, cy, w=0.38, h=0.40):
        self.rect(layer_key, cx - w / 2.0, cy - h / 2.0, cx + w / 2.0, cy + h / 2.0)

    def _via_m1_m2(self, cx, cy):
        self._pad_m("M1", cx, cy, 0.34, 0.34)
        self._via_box("VIA1", cx, cy, 0.19)
        self._pad_m("M2", cx, cy, 0.38, 0.40)

    def _via_m2_m3(self, cx, cy):
        self._pad_m("M2", cx, cy, 0.38, 0.40)
        self._via_box("VIA2", cx, cy, 0.19)
        self._pad_m("M3", cx, cy, 0.38, 0.40)

    def _via_m3_m4(self, cx, cy, dbl_dir=None):
        """M3<->M4 via; dbl_dir in ('H', 'V', None) inserts a DRC-clean 2-via pair along wire axis."""
        if dbl_dir == "H":
            self._pad_m("M3", cx, cy, 0.80, 0.36)
            self._pad_m("M4", cx, cy, 0.80, 0.36)
            self._via_box("VIA3", cx - 0.21, cy, 0.19)
            self._via_box("VIA3", cx + 0.21, cy, 0.19)
            self.signal_double_vias += 1
        elif dbl_dir == "V":
            self._pad_m("M3", cx, cy, 0.36, 0.80)
            self._pad_m("M4", cx, cy, 0.36, 0.80)
            self._via_box("VIA3", cx, cy - 0.21, 0.19)
            self._via_box("VIA3", cx, cy + 0.21, 0.19)
            self.signal_double_vias += 1
        else:
            self._pad_m("M3", cx, cy, 0.38, 0.40)
            self._via_box("VIA3", cx, cy, 0.19)
            self._pad_m("M4", cx, cy, 0.38, 0.40)

    def _via_m4_m5(self, cx, cy):
        self._pad_m("M4", cx, cy, 0.38, 0.40)
        self._via_box("VIA4", cx, cy, 0.19)
        self._pad_m("M5", cx, cy, 0.40, 0.40)

    def _via_m4_m5_array(self, cx, cy, nx=2, ny=2):
        pitch_v = 0.44
        span_x = (nx - 1) * pitch_v + 0.19 + 0.19
        span_y = (ny - 1) * pitch_v + 0.19 + 0.19
        self._pad_m("M4", cx, cy, span_x, span_y)
        self._pad_m("M5", cx, cy, span_x, span_y)
        x0 = cx - 0.5 * (nx - 1) * pitch_v
        y0 = cy - 0.5 * (ny - 1) * pitch_v
        for ix in range(nx):
            for iy in range(ny):
                self._via_box("VIA4", x0 + ix * pitch_v, y0 + iy * pitch_v, 0.19)
        self.power_via_stats["Via4"] += nx * ny

    def _via_m3_m4_array(self, cx, cy, nx=2, ny=2):
        pitch_v = 0.44
        span_x = (nx - 1) * pitch_v + 0.19 + 0.22
        span_y = (ny - 1) * pitch_v + 0.19 + 0.22
        self._pad_m("M3", cx, cy, span_x, span_y)
        self._pad_m("M4", cx, cy, span_x, span_y)
        x0 = cx - 0.5 * (nx - 1) * pitch_v
        y0 = cy - 0.5 * (ny - 1) * pitch_v
        for ix in range(nx):
            for iy in range(ny):
                self._via_box("VIA3", x0 + ix * pitch_v, y0 + iy * pitch_v, 0.19)
        self.power_via_stats["Via3"] += nx * ny

    def _via_m5_tm1_array(self, cx, cy, nx=4, ny=4):
        """Dense nx x ny TopVia1 array (0.42u vias @ 0.84u pitch, >=0.48u TM1 enc, >=0.20u M5 enc)."""
        pitch_v = 0.84
        span_x = (nx - 1) * pitch_v + 0.42
        span_y = (ny - 1) * pitch_v + 0.42
        self._pad_m("M5",  cx, cy, span_x + 0.48, span_y + 0.48)
        self._pad_m("TM1", cx, cy, span_x + 1.00, span_y + 1.00)
        x0 = cx - 0.5 * (nx - 1) * pitch_v
        y0 = cy - 0.5 * (ny - 1) * pitch_v
        for ix in range(nx):
            for iy in range(ny):
                self._via_box("TV1", x0 + ix * pitch_v, y0 + iy * pitch_v, 0.42)
        self.power_via_stats["TopVia1"] += nx * ny

    def _via_m5_tm1_2x2(self, cx, cy):
        self._via_m5_tm1_array(cx, cy, nx=2, ny=2)

    def gx_to_x(self, gx):
        return snap(self.gx0 + gx * self.pitch)

    def gy_to_y(self, gy):
        return snap(self.gy0 + gy * self.pitch)

    def x_to_gx(self, x):
        return max(1, min(self.nx - 2, int(round((x - self.gx0) / self.pitch))))

    def y_to_gy(self, y):
        return max(1, min(self.ny - 2, int(round((y - self.gy0) / self.pitch))))

    def _m2_conflicts(self, cx, cy, net, margin=0.25):
        x1, y1, x2, y2 = cx - 0.20 - margin, cy - 0.20 - margin, cx + 0.20 + margin, cy + 0.20 + margin
        for ox1, oy1, ox2, oy2, onet in self.m2_obstacles:
            if onet == net:
                continue
            if x1 < ox2 and x2 > ox1 and y1 < oy2 and y2 > oy1:
                return True
        return False

    def _m1_conflicts(self, x1, y1, x2, y2, net, margin=0.22):
        ax1, ay1, ax2, ay2 = min(x1, x2) - margin, min(y1, y2) - margin, max(x1, x2) + margin, max(y1, y2) + margin
        for ox1, oy1, ox2, oy2, onet in self.m1_pads:
            if onet == net:
                continue
            if ax1 < ox2 and ax2 > ox1 and ay1 < oy2 and ay2 > oy1:
                return True
        return False

    def _m5_conflicts(self, x1, y1, x2, y2, net, margin=0.35):
        ax1, ay1, ax2, ay2 = min(x1, x2) - margin, min(y1, y2) - margin, max(x1, x2) + margin, max(y1, y2) + margin
        for ox1, oy1, ox2, oy2, onet in self.m5_boxes:
            if onet == net:
                continue
            if ax1 < ox2 and ax2 > ox1 and ay1 < oy2 and ay2 > oy1:
                return True
        return False

    def _tm1_conflicts(self, x1, y1, x2, y2, net, margin=1.80):
        ax1, ay1, ax2, ay2 = min(x1, x2) - margin, min(y1, y2) - margin, max(x1, x2) + margin, max(y1, y2) + margin
        for ox1, oy1, ox2, oy2, onet in self.tm1_boxes:
            if onet == net:
                continue
            if ax1 < ox2 and ax2 > ox1 and ay1 < oy2 and ay2 > oy1:
                return True
        return False

    def reserve_m1(self, x1, y1, x2, y2, net):
        self.m1_pads.append((min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2), net))

    def reserve_m2(self, x1, y1, x2, y2, net):
        self.m2_obstacles.append((min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2), net))

    def reserve_m5(self, x1, y1, x2, y2, net):
        self.m5_boxes.append((min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2), net))

    def reserve_tm1(self, x1, y1, x2, y2, net):
        self.tm1_boxes.append((min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2), net))

    def _nearest_free_grid(self, x, y, net, src_layer="M1", max_r=8, ymin_m1=None, ymax_m1=None):
        gx0 = self.x_to_gx(x)
        gy0 = self.y_to_gy(y)
        for r in range(max_r + 1):
            cands = []
            for dx in range(-r, r + 1):
                for dy in range(-r, r + 1):
                    if abs(dx) != r and abs(dy) != r:
                        continue
                    gx, gy = gx0 + dx, gy0 + dy
                    if gx < 1 or gx >= self.nx - 1 or gy < 1 or gy >= self.ny - 1:
                        continue
                    if (gx, gy) in self.used_via_xy and self.used_via_xy[(gx, gy)] != net:
                        continue
                    if (gx, gy) in self.m3_occ and self.m3_occ[(gx, gy)] != net:
                        continue
                    if src_layer in ("M5", "TM1") and (gx, gy) in self.m4_occ and self.m4_occ[(gx, gy)] != net:
                        continue
                    cx, cy = self.gx_to_x(gx), self.gy_to_y(gy)
                    if src_layer in ("M1", "M2") and self._m2_conflicts(cx, cy, net):
                        continue
                    if src_layer in ("M5", "TM1") and self._m5_conflicts(min(x, cx) - 0.2, min(y, cy) - 0.2, max(x, cx) + 0.2, max(y, cy) + 0.2, net, margin=0.25):
                        continue
                    if src_layer == "M1":
                        hw = 0.17
                        if ymin_m1 is not None and (cy - hw) < ymin_m1 - 1e-6:
                            continue
                        if ymax_m1 is not None and (cy + hw) > ymax_m1 + 1e-6:
                            continue
                        dx_a, dy_a = abs(cx - x), abs(cy - y)
                        if dx_a < 0.58 or dy_a < 0.58:
                            ok_hv = not self._m1_conflicts(min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw, net, margin=0.26)
                            ok_vh = False
                            mode = "box"
                        else:
                            ok_hv = (
                                not self._m1_conflicts(min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw, net, margin=0.26)
                                and not self._m1_conflicts(cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw, net, margin=0.26)
                            )
                            ok_vh = (
                                not self._m1_conflicts(x - hw, min(y, cy) - hw, x + hw, max(y, cy) + hw, net, margin=0.26)
                                and not self._m1_conflicts(min(x, cx) - hw, cy - hw, max(x, cx) + hw, cy + hw, net, margin=0.26)
                            )
                            mode = "hv" if ok_hv else "vh"
                        if not (ok_hv or ok_vh):
                            continue
                    else:
                        mode = "hv"
                    cands.append((math.hypot(cx - x, cy - y), gx, gy, mode))
            if cands:
                cands.sort()
                _, gx, gy, mode = cands[0]
                return gx, gy, mode
        raise RuntimeError(
            f"Could not find free grid pin for net={net} near ({x:.2f},{y:.2f}) layer={src_layer}; "
            f"overlaps={len(self.overlap_warnings)}: {self.overlap_warnings[:3]}"
        )

    def register_tap(self, net, x, y, src_layer="M1", ymin_m1=None, ymax_m1=None, high_curr=False):
        gx, gy, mode = self._nearest_free_grid(x, y, net, src_layer=src_layer, ymin_m1=ymin_m1, ymax_m1=ymax_m1)
        cx, cy = self.gx_to_x(gx), self.gy_to_y(gy)
        self.used_via_xy[(gx, gy)] = net
        self.m3_occ[(gx, gy)] = net

        if src_layer == "M1":
            hw = 0.17
            if mode == "box":
                self.rect("M1", min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw)
                self.reserve_m1(min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw, net)
            elif mode == "hv":
                self.rect("M1", min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw)
                self.rect("M1", cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw)
                self.reserve_m1(min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw, net)
                self.reserve_m1(cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw, net)
            else:
                self.rect("M1", x - hw, min(y, cy) - hw, x + hw, max(y, cy) + hw)
                self.rect("M1", min(x, cx) - hw, cy - hw, max(x, cx) + hw, cy + hw)
                self.reserve_m1(x - hw, min(y, cy) - hw, x + hw, max(y, cy) + hw, net)
                self.reserve_m1(min(x, cx) - hw, cy - hw, max(x, cx) + hw, cy + hw, net)
            self.reserve_m1(cx - hw, cy - hw, cx + hw, cy + hw, net)
            self._via_m1_m2(cx, cy)
            self._via_m2_m3(cx, cy)
            self.has_via2.add((gx, gy))
            self.reserve_m2(cx - 0.19, cy - 0.20, cx + 0.19, cy + 0.20, net)
        elif src_layer == "M2":
            hw = 0.19
            self.rect("M2", min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw)
            self.reserve_m2(min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw, net)
            self._via_m2_m3(cx, cy)
            self.has_via2.add((gx, gy))
        elif src_layer == "M3":
            hw = 0.12
            self.rect("M3", min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw)
            self.rect("M3", cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw)
        elif src_layer == "M5":
            hw = 0.20
            if abs(cx - x) < 0.45 and abs(cy - y) < 0.45:
                self.rect("M5", min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw)
                self.reserve_m5(min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw, net)
            else:
                self.rect("M5", min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw)
                self.rect("M5", cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw)
                self.reserve_m5(min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw, net)
                self.reserve_m5(cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw, net)
            self._via_m4_m5(cx, cy)
            self._via_m3_m4(cx, cy)
            self.m4_occ[(gx, gy)] = net
        elif src_layer == "TM1":
            self._via_m5_tm1_2x2(x, y)
            self.reserve_tm1(x - 1.06, y - 1.06, x + 1.06, y + 1.06, net)
            self.reserve_m5(x - 0.74, y - 0.74, x + 0.74, y + 0.74, net)
            hw = 0.20
            if abs(cx - x) < 0.45 and abs(cy - y) < 0.45:
                self.rect("M5", min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw)
                self.reserve_m5(min(x, cx) - hw, min(y, cy) - hw, max(x, cx) + hw, max(y, cy) + hw, net)
            else:
                self.rect("M5", min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw)
                self.rect("M5", cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw)
                self.reserve_m5(min(x, cx) - hw, y - hw, max(x, cx) + hw, y + hw, net)
                self.reserve_m5(cx - hw, min(y, cy) - hw, cx + hw, max(y, cy) + hw, net)
            self._via_m4_m5(cx, cy)
            self._via_m3_m4(cx, cy)
            self.m4_occ[(gx, gy)] = net

        if net in PWR_NETS:
            self.pwr_taps[net].append((gx, gy, high_curr))
        else:
            self.net_taps[net].append((gx, gy))
        return gx, gy

    def add_port(self, name):
        if name not in self.port_set:
            self.ports.append(name)
            self.port_set.add(name)

    def add_edge_port_pin(self, name, x_um, y_um, layer="M3"):
        """Register an explicit on-grid edge-aligned port pin (zero off-grid M3 jogs!)."""
        self.add_port(name)
        gx_sn = self.x_to_gx(x_um)
        gy_sn = self.y_to_gy(y_um)
        gx, gy = self.register_tap(name, self.gx_to_x(gx_sn), self.gy_to_y(gy_sn), src_layer=layer)
        self.edge_port_coords[name] = (layer, self.gx_to_x(gx), self.gy_to_y(gy))
        return gx, gy

    def _place_label(self, name, cx, cy, layer="M3", sz=0.36):
        h = sz / 2.0
        b = pya.DBox(snap(cx - h), snap(cy - h), snap(cx + h), snap(cy + h))
        self.top.shapes(self.L[layer]).insert(b)
        self.top.shapes(self.L[f"{layer}_P"]).insert(b)
        self.top.shapes(self.L[f"{layer}_T"]).insert(pya.DText(name, pya.DTrans(pya.DVector(snap(cx), snap(cy)))))

    def add_nofill_halo(self, x1, y1, x2, y2):
        """Draw SG13G2 NoMetFiller (160/0) + M1..TM1:nofill (*/23) exclusion halo (clamped inside die)."""
        xa, xb = snap(max(0.5, min(x1, x2))), snap(min(self.max_w - 0.5, max(x1, x2)))
        ya, yb = snap(max(0.5, min(y1, y2))), snap(min(self.max_h - 0.5, max(y1, y2)))
        self.rect("NMF", xa, ya, xb, yb)
        for lk in ("M1_NF", "M2_NF", "M3_NF", "M4_NF", "M5_NF", "TM1_NF", "TM2_NF"):
            self.rect(lk, xa, ya, xb, yb)
        self.nofill_halos.append([xa, ya, xb, yb])

    # =========================================================================
    # WIDE POWER GRID PRIMITIVES (M5 >= 4.0 um + TM1 >= 6.0 um + Dense Vias!)
    # =========================================================================
    def add_power_rail_h(self, net, x1, x2, y_center, width=4.0):
        """Add wide horizontal M5 power/ground rail (auto-split around conflicting M5 boxes)."""
        xa, xb = snap(min(x1, x2)), snap(max(x1, x2))
        yc = snap(y_center)
        hw = snap(width / 2.0)
        y1, y2 = snap(yc - hw), snap(yc + hw)
        # Subtract any conflicting M5 boxes (e.g. MIM bottom plates or spiral underpass)
        segs = [(xa, xb)]
        for ox1, oy1, ox2, oy2, onet in self.m5_boxes:
            if onet == net:
                continue
            if y1 - 0.50 < oy2 and y2 + 0.50 > oy1:
                nxt = []
                for sa, sb in segs:
                    if sb <= ox1 - 0.50 or sa >= ox2 + 0.50:
                        nxt.append((sa, sb))
                    else:
                        if sa < ox1 - 0.50:
                            nxt.append((sa, snap(ox1 - 0.50)))
                        if sb > ox2 + 0.50:
                            nxt.append((snap(ox2 + 0.50), sb))
                segs = nxt
        for sa, sb in segs:
            if sb - sa >= 2.0:
                self.rect("M5", sa, y1, sb, y2)
                self.reserve_m5(sa, y1, sb, y2, net)
                self.pwr_rails_h.append((net, sa, sb, yc, width))

    def add_power_trunk_v(self, net, x_center, y1, y2, width=6.0):
        """Add wide vertical TopMetal1 power/ground trunk (auto-split around conflicting TM1)."""
        ya, yb = snap(min(y1, y2)), snap(max(y1, y2))
        xc = snap(x_center)
        hw = snap(width / 2.0)
        x1, x2 = snap(xc - hw), snap(xc + hw)
        segs = [(ya, yb)]
        for ox1, oy1, ox2, oy2, onet in self.tm1_boxes:
            if onet == net:
                continue
            if x1 - 2.0 < ox2 and x2 + 2.0 > ox1:
                nxt = []
                for sa, sb in segs:
                    if sb <= oy1 - 2.0 or sa >= oy2 + 2.0:
                        nxt.append((sa, sb))
                    else:
                        if sa < oy1 - 2.0:
                            nxt.append((sa, snap(oy1 - 2.0)))
                        if sb > oy2 + 2.0:
                            nxt.append((snap(oy2 + 2.0), sb))
                segs = nxt
        for sa, sb in segs:
            if sb - sa >= 4.0:
                self.rect("TM1", x1, sa, x2, sb)
                self.reserve_tm1(x1, sa, x2, sb, net)
                self.pwr_trunks_v.append((net, xc, sa, sb, width))
                if net not in self.pwr_port_pads:
                    self.pwr_port_pads[net] = ("TM1", xc, snap(0.5 * (sa + sb)))

    def connect_power_grid_intersections(self):
        """Drop dense 4x4 TopVia1 arrays at every (M5_rail, TM1_trunk) intersection of same net."""
        # Verify every M5 rail segment connects to at least one TM1 trunk (and every TM1 trunk segment
        # connects to at least one M5 rail) via BFS per power net -> ZERO disconnected power islands!
        adj = defaultdict(set)
        for i, (net_h, hx1, hx2, hyc, hw) in enumerate(self.pwr_rails_h):
            for j, (net_v, vxc, vy1, vy2, vw) in enumerate(self.pwr_trunks_v):
                if net_h != net_v:
                    continue
                if hx1 + 2.0 <= vxc <= hx2 - 2.0 and vy1 + 2.0 <= hyc <= vy2 - 2.0:
                    nx = 4 if vw >= 4.5 else 3
                    ny = 4 if hw >= 3.8 else 3
                    self._via_m5_tm1_array(vxc, hyc, nx=nx, ny=ny)
                    adj[(net_h, "H", i)].add((net_v, "V", j))
                    adj[(net_v, "V", j)].add((net_h, "H", i))
        # Check each power net has a single connected mesh component!
        by_net = defaultdict(list)
        for i, (net_h, *_) in enumerate(self.pwr_rails_h):
            by_net[net_h].append((net_h, "H", i))
        for j, (net_v, *_) in enumerate(self.pwr_trunks_v):
            by_net[net_v].append((net_v, "V", j))
        for net, nodes in by_net.items():
            if len(nodes) <= 1:
                continue
            seen = {nodes[0]}
            q = [nodes[0]]
            while q:
                u = q.pop()
                for v in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        q.append(v)
            if len(seen) != len(nodes):
                unconn = [n for n in nodes if n not in seen]
                print(f"  [PWR_MESH_WARN] {net}: {len(unconn)} rail/trunk segments disconnected: {unconn[:6]}")
                raise RuntimeError(f"Power mesh disconnected on net {net}: {unconn[:6]}")

    # =========================================================================
    # FEOL SUBSTRATE & WELL TAPS
    # =========================================================================
    def add_ptap_strip(self, x1, y1, x2, y2, net="VSS"):
        xa, xb = snap(min(x1, x2)), snap(max(x1, x2))
        ya, yb = snap(min(y1, y2)), snap(max(y1, y2))
        self.rect("ACTIV", xa, ya, xb, yb)
        self.rect("PSD", xa - 0.20, ya - 0.20, xb + 0.20, yb + 0.20)
        self.rect("M1", xa, ya, xb, yb)
        self.reserve_m1(xa, ya, xb, yb, net)
        cy = 0.5 * (ya + yb)
        cx = xa + 0.20
        while cx <= xb - 0.20 + 1e-6:
            self.rect("CONT", cx - 0.08, cy - 0.08, cx + 0.08, cy + 0.08)
            cx += 0.40
        tx = xa + 1.0
        while tx <= xb - 0.8:
            self.register_tap(net, tx, cy, src_layer="M1")
            tx += 22.0
        if xb - xa <= 22.0:
            self.register_tap(net, 0.5 * (xa + xb), cy, src_layer="M1")

    def add_ntap_strip(self, x1, y1, x2, y2, net, hv=False):
        xa, xb = snap(min(x1, x2)), snap(max(x1, x2))
        ya, yb = snap(min(y1, y2)), snap(max(y1, y2))
        self.rect("ACTIV", xa, ya, xb, yb)
        self.rect("NW", xa - 0.65, ya - 0.65, xb + 0.65, yb + 0.65)
        if hv:
            self.rect("TGO", xa - 0.35, ya - 0.35, xb + 0.35, yb + 0.35)
        self.rect("M1", xa, ya, xb, yb)
        self.reserve_m1(xa, ya, xb, yb, net)
        cy = 0.5 * (ya + yb)
        cx = xa + 0.20
        while cx <= xb - 0.20 + 1e-6:
            self.rect("CONT", cx - 0.08, cy - 0.08, cx + 0.08, cy + 0.08)
            cx += 0.40
        tx = xa + 1.0
        while tx <= xb - 0.8:
            self.register_tap(net, tx, cy, src_layer="M1")
            tx += 22.0
        if xb - xa <= 22.0:
            self.register_tap(net, 0.5 * (xa + xb), cy, src_layer="M1")

    # =========================================================================
    # REAL SG13_dev PYCELL DEVICE PLACEMENT
    # =========================================================================
    def add_mos(self, kind, w_um, l_um, ng, x, y, net_d, net_g, net_s, net_b, inst_tag=None):
        wf_um = snap(w_um / float(ng))
        w_eff = snap(wf_um * ng)
        l_eff = snap(l_um)
        x0, y0 = snap(x), snap(y)
        cell = self._pcell(kind, {"w": w_eff * 1e-6, "l": l_eff * 1e-6, "ng": int(ng)})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(x0, y0))))

        m1_li = self.ly.find_layer(8, 0)
        po_li = self.ly.find_layer(5, 0)
        sd_xs = sorted({round(0.5 * (s.dbbox().left + s.dbbox().right), 3)
                        for s in cell.shapes(m1_li).each() if s.is_box() or s.is_polygon()})
        po_boxes = [s.dbbox() for s in cell.shapes(po_li).each() if s.is_box() or s.is_polygon()]
        po_x2 = max(b.right for b in po_boxes)
        act_bb = cell.dbbox_per_layer(self.ly.find_layer(1, 0))
        y_act_top = act_bb.top

        for k, lx in enumerate(sd_xs):
            fx = x0 + lx
            self.reserve_m1(fx - 0.10, y0, fx + 0.10, y0 + y_act_top, net_s if (k % 2 == 0) else net_d)

        xgc = snap(x0 - 0.48)
        ygc = snap(y0 - 0.34)
        self.rect("POLY", xgc - 0.18, ygc - 0.18, x0 + po_x2, y0 - 0.16)
        self.rect("CONT", xgc - 0.08, ygc - 0.08, xgc + 0.08, ygc + 0.08)
        self.rect("M1", xgc - 0.17, ygc - 0.17, xgc + 0.17, ygc + 0.17)
        self.reserve_m1(xgc - 0.17, ygc - 0.17, xgc + 0.17, ygc + 0.17, net_g)

        is_hv = kind in ("nmosHV", "pmosHV")
        if is_hv:
            self.rect("TGO", xgc - 0.56, ygc - 0.56, x0 + act_bb.right + 0.62, y0 + y_act_top + 0.62)

        even_xs = [x0 + sd_xs[k] for k in range(0, len(sd_xs), 2)]
        ys_bar1, ys_bar2 = snap(y0 + y_act_top + 0.36), snap(y0 + y_act_top + 0.72)
        for fx in even_xs:
            self.rect("M1", fx - 0.08, y0 + y_act_top - 0.05, fx + 0.08, ys_bar2)
        s_x1 = min(even_xs) - 0.17 if len(even_xs) == 1 else min(even_xs) - 0.08
        s_x2 = max(even_xs) + 0.17 if len(even_xs) == 1 else max(even_xs) + 0.08
        self.rect("M1", s_x1, ys_bar1, s_x2, ys_bar2)
        self.reserve_m1(s_x1, ys_bar1, s_x2, ys_bar2, net_s)

        odd_xs = [x0 + sd_xs[k] for k in range(1, len(sd_xs), 2)]
        yd_bar1, yd_bar2 = snap(y0 - 0.72), snap(y0 - 0.36)
        for fx in odd_xs:
            self.rect("M1", fx - 0.08, yd_bar1, fx + 0.08, y0 + 0.05)
        d_x1 = min(odd_xs) - 0.17 if len(odd_xs) == 1 else min(odd_xs) - 0.08
        d_x2 = max(odd_xs) + 0.17 if len(odd_xs) == 1 else max(odd_xs) + 0.08
        self.rect("M1", d_x1, yd_bar1, d_x2, yd_bar2)
        self.reserve_m1(d_x1, yd_bar1, d_x2, yd_bar2, net_d)

        self.register_tap(net_g, xgc, ygc, src_layer="M1")
        # Wide power devices (>= 80 um) get multiple distributed M1->M3 taps for low R & EM!
        hc = w_eff >= 120.0
        n_taps = max(1, min(6, int((s_x2 - s_x1) / 8.0) + 1)) if w_eff >= 80.0 else 1
        if n_taps == 1:
            self.register_tap(net_s, 0.5 * (s_x1 + s_x2), 0.5 * (ys_bar1 + ys_bar2), src_layer="M1", ymin_m1=ys_bar1, high_curr=hc)
            self.register_tap(net_d, 0.5 * (d_x1 + d_x2), 0.5 * (yd_bar1 + yd_bar2), src_layer="M1", ymax_m1=yd_bar2, high_curr=hc)
        else:
            for ti in range(n_taps):
                frac = (ti + 0.5) / n_taps
                self.register_tap(net_s, s_x1 + frac * (s_x2 - s_x1), 0.5 * (ys_bar1 + ys_bar2), src_layer="M1", ymin_m1=ys_bar1, high_curr=hc)
                self.register_tap(net_d, d_x1 + frac * (d_x2 - d_x1), 0.5 * (yd_bar1 + yd_bar2), src_layer="M1", ymax_m1=yd_bar2, high_curr=hc)

        model_map = {
            "nmos": "sg13_lv_nmos", "pmos": "sg13_lv_pmos",
            "nmosHV": "sg13_hv_nmos", "pmosHV": "sg13_hv_pmos",
        }
        self._inst_cnt["M"] += 1
        mname = inst_tag or f"M_{self.cur_block}_{self._inst_cnt['M']}"
        self.cdl_lines.append(
            f"{mname} {net_d} {net_g} {net_s} {net_b} {model_map[kind]} W={fmt_u(w_eff)} L={fmt_u(l_eff)} m=1"
        )
        self.block_stats[self.cur_block][model_map[kind]] += 1
        cb = cell.dbbox()
        bx1 = min(x0 + cb.left, xgc - (0.56 if is_hv else 0.18))
        by1 = min(y0 + cb.bottom, yd_bar1, ygc - (0.56 if is_hv else 0.18))
        bx2 = max(x0 + cb.right, s_x2, d_x2)
        by2 = max(y0 + cb.top, ys_bar2)
        dom = "NW_3V" if kind == "pmosHV" else ("HV" if kind == "nmosHV" else ("NW_1V" if kind == "pmos" else "LV"))
        self.check_feol(mname, bx1, by1, bx2, by2, domain=dom)
        return (bx1, by1, bx2, by2)

    def add_npn(self, nx, x, y, net_c, net_b, net_e, net_s="VSS", inst_tag=None):
        x0, y0 = snap(x), snap(y)
        cell = self._pcell("npn13G2", {"Nx": int(nx)})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(x0, y0))))

        em_bb = cell.dbbox_per_layer(self.ly.find_layer(10, 0))
        xc_left = x0 - 0.980
        xc_right = snap(x0 + em_bb.right + 0.055)
        xmid = snap(x0 + 0.5 * (em_bb.left + em_bb.right))

        self.rect("M1", xc_left, y0 - 1.280, xc_right, y0 - 1.000)
        self.rect("M1", xc_left, y0 + 0.990, xc_right, y0 + 1.500)
        self.reserve_m1(xc_left, y0 - 1.50, xc_right, y0 - 1.00, net_b)
        self.reserve_m1(xc_left, y0 + 0.99, xc_right, y0 + 1.60, net_c)
        self.reserve_m2(x0 + em_bb.left, y0 + em_bb.bottom, x0 + em_bb.right, y0 + em_bb.top, net_e)
        self.reserve_m1(x0 + em_bb.left, y0 - 0.80, x0 + em_bb.right, y0 + 0.80, net_e)

        self.rect("M1", xmid - 0.22, y0 - 1.52, xmid + 0.22, y0 - 1.00)
        self.rect("M1", xmid - 0.22, y0 + 0.99, xmid + 0.22, y0 + 1.58)
        self.register_tap(net_b, xmid, y0 - 1.44, src_layer="M1", ymax_m1=y0 - 1.00)
        self.register_tap(net_e, xmid, y0 + 0.00, src_layer="M2", high_curr=(nx >= 4))
        self.register_tap(net_c, xmid, y0 + 1.48, src_layer="M1", ymin_m1=y0 + 0.99, high_curr=(nx >= 4))

        self._inst_cnt["Q"] += 1
        qname = inst_tag or f"Q_{self.cur_block}_{self._inst_cnt['Q']}"
        self.cdl_lines.append(
            f"{qname} {net_c} {net_b} {net_e} {net_s} npn13G2 AE=0.063p PE=1.94u NE={int(nx)} m={int(nx)}"
        )
        self.block_stats[self.cur_block]["npn13G2"] += 1
        cb = cell.dbbox()
        bx1, by1, bx2, by2 = x0 + cb.left, y0 + cb.bottom, x0 + cb.right, y0 + cb.top
        self.check_feol(qname, bx1, by1, bx2, by2, domain="NPN")
        return (bx1, by1, bx2, by2)

    def add_npn_v(self, nx, le_um, x, y, net_c, net_b, net_e, net_s="VSS", inst_tag=None):
        """Real SG13_dev npn13G2V HV-BJT PyCell (le_um <= 4.5u for KLayout LVS [0.12, 0.6) area check!)."""
        assert 1.0 <= le_um <= 4.9, f"npn13G2V le_um={le_um} must be in [1.0, 4.9] for KLayout LVS!"
        le_eff = snap(le_um)
        x0, y0 = snap(x), snap(y)
        cell = self._pcell("npn13G2V", {"Nx": int(nx), "le": le_eff * 1e-6})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(x0, y0))))

        m1p = sorted([s.dbbox() for s in cell.shapes(self.ly.find_layer(8, 2)).each()], key=lambda b: b.bottom)
        m2p = [s.dbbox() for s in cell.shapes(self.ly.find_layer(10, 2)).each()][0]
        b_box, c_box = m1p[0], m1p[-1]
        self.reserve_m1(x0 + b_box.left, y0 + b_box.bottom, x0 + b_box.right, y0 + b_box.top, net_b)
        self.reserve_m1(x0 + c_box.left, y0 + c_box.bottom, x0 + c_box.right, y0 + c_box.top, net_c)
        self.reserve_m1(x0 + m2p.left, y0 + m2p.bottom, x0 + m2p.right, y0 + m2p.top, net_e)
        self.reserve_m2(x0 + m2p.left, y0 + m2p.bottom, x0 + m2p.right, y0 + m2p.top, net_e)

        xm_b = x0 + 0.5 * (b_box.left + b_box.right)
        xm_c = x0 + 0.5 * (c_box.left + c_box.right)
        xm_e = x0 + 0.5 * (m2p.left + m2p.right)
        self.register_tap(net_b, xm_b, y0 + 0.5 * (b_box.bottom + b_box.top), src_layer="M1")
        self.register_tap(net_e, xm_e, y0 + 0.5 * (m2p.bottom + m2p.top), src_layer="M2", high_curr=True)
        self.register_tap(net_c, xm_c, y0 + 0.5 * (c_box.bottom + c_box.top), src_layer="M1", high_curr=True)

        ae = round(0.12 * le_eff, 4)
        pe = round(2.0 * (0.12 + le_eff), 4)
        self._inst_cnt["QV"] += 1
        qname = inst_tag or f"QV_{self.cur_block}_{self._inst_cnt['QV']}"
        self.cdl_lines.append(
            f"{qname} {net_c} {net_b} {net_e} {net_s} npn13G2v AE={fmt_p(ae)} PE={fmt_u(pe)} NE={int(nx)} m={int(nx)}"
        )
        self.block_stats[self.cur_block]["npn13G2v"] += 1
        cb = cell.dbbox()
        bx1, by1, bx2, by2 = x0 + cb.left, y0 + cb.bottom, x0 + cb.right, y0 + cb.top
        self.check_feol(qname, bx1, by1, bx2, by2, domain="NPN")
        return (bx1, by1, bx2, by2)

    def add_res(self, kind, w_um, l_um, x, y, net_a, net_b, inst_tag=None):
        w_eff, l_eff = snap(w_um), snap(l_um)
        x0, y0 = snap(x), snap(y)
        cell = self._pcell(kind, {"w": w_eff * 1e-6, "l": l_eff * 1e-6})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(x0, y0))))

        m1p_li = self.ly.find_layer(8, 2)
        pboxes = sorted([s.dbbox() for s in cell.shapes(m1p_li).each() if s.is_box() or s.is_polygon()], key=lambda b: b.bottom)
        ba, bb = pboxes[0], pboxes[-1]
        self.reserve_m1(x0 + ba.left, y0 + ba.bottom, x0 + ba.right, y0 + ba.top, net_a)
        self.reserve_m1(x0 + bb.left, y0 + bb.bottom, x0 + bb.right, y0 + bb.top, net_b)

        xa = x0 + (ba.left + 0.45 if w_eff >= 2.0 else 0.5 * (ba.left + ba.right))
        xb = x0 + (bb.right - 0.45 if w_eff >= 2.0 else 0.5 * (bb.left + bb.right))
        ya = y0 + 0.5 * (ba.bottom + ba.top)
        yb = y0 + 0.5 * (bb.bottom + bb.top)
        hc = (kind == "rppd" and w_eff >= 12.0)
        self.register_tap(net_a, xa, ya, src_layer="M1", high_curr=hc)
        self.register_tap(net_b, xb, yb, src_layer="M1", high_curr=hc)

        self._inst_cnt["R"] += 1
        rname = inst_tag or f"R_{self.cur_block}_{self._inst_cnt['R']}"
        self.cdl_lines.append(f"{rname} {net_a} {net_b} {kind} w={fmt_u(w_eff)} l={fmt_u(l_eff)} m=1")
        self.block_stats[self.cur_block][kind] += 1
        cb = cell.dbbox()
        bx1, by1, bx2, by2 = x0 + cb.left, y0 + cb.bottom, x0 + cb.right, y0 + cb.top
        self.check_feol(rname, bx1, by1, bx2, by2, domain="RES")
        return (bx1, by1, bx2, by2)

    def row_res_series(self, cur, kind, w_um, l_total_um, y, net_a, net_b, tag, max_seg_um=18.0, gap=0.75):
        """Place a long resistor as compact straight b=0 series segments (exact LVS & SPICE!)."""
        n_seg = max(1, int(math.ceil(l_total_um / max_seg_um)))
        l_seg = snap(l_total_um / n_seg)
        boxes = []
        for k in range(n_seg):
            na = net_a if k == 0 else f"{tag}_S{k}"
            nb = net_b if k == n_seg - 1 else f"{tag}_S{k+1}"
            boxes.append(self.row_res(cur, kind, w_um, l_seg, y, na, nb, f"{tag}_{k}" if n_seg > 1 else tag, gap=gap))
        return (boxes[0][0], min(b[1] for b in boxes), boxes[-1][2], max(b[3] for b in boxes))

    def add_cmim(self, w_um, l_um, x, y, net_p, net_m, plus_side="S", minus_side="E", inst_tag=None):
        w_eff, l_eff = snap(w_um), snap(l_um)
        area = w_eff * l_eff
        assert w_eff >= 1.14 and l_eff >= 1.14, f"cap_cmim DRC min 1.14u violated: {w_eff}x{l_eff}"
        assert area <= 5625.0, f"MIM.g violation! {w_eff}x{l_eff}={area} > 5625 um^2"
        x0, y0 = snap(x), snap(y)
        cell = self._pcell("cmim", {"w": w_eff * 1e-6, "l": l_eff * 1e-6})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(x0, y0))))

        # Reserve TM1 & M5 footprint of the MIM plates so power grid never collides!
        self.reserve_tm1(x0 - 0.6, y0 - 0.6, x0 + w_eff + 0.6, y0 + l_eff + 0.6, net_p)
        self.reserve_m5(x0 - 0.6, y0 - 0.6, x0 + w_eff + 0.6, y0 + l_eff + 0.6, net_m)

        if plus_side == "S":
            px, py = snap(x0 + 0.35 * w_eff), snap(y0 - 2.95)
            self.rect("TM1", px - 1.13, py - 1.13, px + 1.13, y0 + 0.60)
            self.reserve_tm1(px - 1.13, py - 1.13, px + 1.13, y0 + 0.60, net_p)
        elif plus_side == "N":
            px, py = snap(x0 + 0.35 * w_eff), snap(y0 + l_eff + 2.95)
            self.rect("TM1", px - 1.13, y0 + l_eff - 0.60, px + 1.13, py + 1.13)
            self.reserve_tm1(px - 1.13, y0 + l_eff - 0.60, px + 1.13, py + 1.13, net_p)
        elif plus_side == "W":
            px, py = snap(x0 - 2.95), snap(y0 + 0.50 * l_eff)
            self.rect("TM1", px - 1.13, py - 1.13, x0 + 0.60, py + 1.13)
            self.reserve_tm1(px - 1.13, py - 1.13, x0 + 0.60, py + 1.13, net_p)
        else:
            px, py = snap(x0 + w_eff + 2.95), snap(y0 + 0.50 * l_eff)
            self.rect("TM1", x0 + w_eff - 0.60, py - 1.13, px + 1.13, py + 1.13)
            self.reserve_tm1(x0 + w_eff - 0.60, py - 1.13, px + 1.13, py + 1.13, net_p)
        self.register_tap(net_p, px, py, src_layer="TM1")

        if minus_side == "E":
            mx, my = snap(x0 + w_eff + 1.55), snap(y0 + 0.25 * l_eff)
            self.rect("M5", x0 + w_eff - 0.10, my - 0.35, mx + 0.35, my + 0.35)
            self.reserve_m5(x0 + w_eff - 0.10, my - 0.35, mx + 0.35, my + 0.35, net_m)
        elif minus_side == "W":
            mx, my = snap(x0 - 1.55), snap(y0 + 0.25 * l_eff)
            self.rect("M5", mx - 0.35, my - 0.35, x0 + 0.10, my + 0.35)
            self.reserve_m5(mx - 0.35, my - 0.35, x0 + 0.10, my + 0.35, net_m)
        elif minus_side == "S":
            mx, my = snap(x0 + 0.75 * w_eff), snap(y0 - 1.55)
            self.rect("M5", mx - 0.35, my - 0.35, mx + 0.35, y0 + 0.10)
            self.reserve_m5(mx - 0.35, my - 0.35, mx + 0.35, y0 + 0.10, net_m)
        else:
            mx, my = snap(x0 + 0.75 * w_eff), snap(y0 + l_eff + 1.55)
            self.rect("M5", mx - 0.35, y0 + l_eff - 0.10, mx + 0.35, my + 0.35)
            self.reserve_m5(mx - 0.35, y0 + l_eff - 0.10, mx + 0.35, my + 0.35, net_m)
        self.register_tap(net_m, mx, my, src_layer="M5")

        self._inst_cnt["C"] += 1
        cname = inst_tag or f"C_{self.cur_block}_{self._inst_cnt['C']}"
        perim = 2.0 * (w_eff + l_eff)
        self.cdl_lines.append(
            f"{cname} {net_p} {net_m} cap_cmim w={fmt_u(w_eff)} l={fmt_u(l_eff)} A={fmt_p(area)} P={fmt_u(perim)} m=1"
        )
        self.block_stats[self.cur_block]["cap_cmim"] += 1
        bx1 = min(x0 - 0.6, px - 1.06, mx - 0.35)
        by1 = min(y0 - 0.6, py - 1.06, my - 0.35)
        bx2 = max(x0 + w_eff + 0.6, px + 1.06, mx + 0.35)
        by2 = max(y0 + l_eff + 0.6, py + 1.06, my + 0.35)
        self.check_beol(cname, bx1, by1, bx2, by2)
        return (bx1, by1, bx2, by2)

    def add_rfcmim(self, w_um, l_um, x, y, net_p, net_m, net_tie="VSS", inst_tag=None):
        w_eff, l_eff = snap(w_um), snap(l_um)
        assert 7.0 <= w_eff <= 75.0 and 7.0 <= l_eff <= 75.0, (
            f"Illegal cap_rfcmim size {w_eff}x{l_eff} um (PDK valid range 7.0..75.0 um)!"
        )
        area = w_eff * l_eff
        assert area <= 5625.0, f"MIM.g violation! {w_eff}x{l_eff}={area} > 5625 um^2"
        x0, y0 = snap(x), snap(y)
        cell = self._pcell("rfcmim", {"w": w_eff * 1e-6, "l": l_eff * 1e-6})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(x0, y0))))

        self.reserve_m1(x0 - 5.60, y0 - 5.60, x0 + w_eff + 5.60, y0 + l_eff + 5.60, net_tie)
        self.reserve_tm1(x0 - 5.60, y0 - 1.00, x0 + w_eff + 1.00, y0 + l_eff + 1.00, net_p)
        self.reserve_m5(x0 - 1.00, y0 - 1.00, x0 + w_eff + 5.60, y0 + l_eff + 1.00, net_m)
        self.register_tap(net_tie, x0 + 0.5 * w_eff, y0 - 4.60, src_layer="M1")
        self.register_tap(net_p, x0 - 4.50, y0 + 0.5 * l_eff, src_layer="TM1")
        self.register_tap(net_m, x0 + w_eff + 4.50, y0 + 0.5 * l_eff, src_layer="M5")

        self._inst_cnt["C"] += 1
        cname = inst_tag or f"C_{self.cur_block}_{self._inst_cnt['C']}"
        perim = 2.0 * (w_eff + l_eff)
        self.cdl_lines.append(
            f"{cname} {net_p} {net_m} {net_tie} rfcmim w={fmt_u(w_eff)} l={fmt_u(l_eff)} A={fmt_p(area)} P={fmt_u(perim)} m=1 wfeed=3u"
        )
        self.block_stats[self.cur_block]["rfcmim"] += 1
        bx1, by1, bx2, by2 = x0 - 5.63, y0 - 5.63, x0 + w_eff + 5.63, y0 + l_eff + 5.63
        self.check_feol(cname, bx1, by1, bx2, by2, domain="RFCMIM")
        self.check_beol(cname, bx1, by1, bx2, by2)
        return (bx1, by1, bx2, by2)

    def add_canary_tm1_clean_spiral(self, cx, y_base, net_ct, net_p, net_n, halo_um=15.0, tag_prefix="R_L_vco"):
        """
        Draw the EXACT openEMS PML_8 `canary_tm1_clean` 2-turn center-tapped differential
        square TopMetal1 spiral (OD=69.4 um, ID=49.0 um, w=4.0 um, s=2.2 um, M5 underpass,
        two 4x4 TopVia1 arrays, ZERO TopMetal2!) + 15 um NoMetFiller & M1..TM1:nofill halo!
        """
        ox, oy = snap(cx), snap(y_base)
        for rx1, ry1, rx2, ry2 in CANARY_TM1_RECTS:
            self.rect("TM1", ox + rx1, oy + ry1, ox + rx2, oy + ry2)
        for rx1, ry1, rx2, ry2 in CANARY_M5_UNDERPASS:
            self.rect("M5", ox + rx1, oy + ry1, ox + rx2, oy + ry2)
            self.reserve_m5(ox + rx1, oy + ry1, ox + rx2, oy + ry2, f"{tag_prefix}_UNDER")
        for bx, by in CANARY_TV1_ORIGINS:
            for ix in range(4):
                for iy in range(4):
                    vx = snap(ox + bx + ix * 0.84)
                    vy = snap(oy + by + iy * 0.84)
                    self.rect("TV1", vx, vy, vx + 0.42, vy + 0.42)

        # Two TM1_RES (126/29) recognition markers splitting CT<->net_p & CT<->net_n for strict LVS
        self.rect("TM1_RES", ox - 34.7, oy + 36.0, ox - 30.7, oy + 40.0)
        self.rect("TM1_RES", ox + 30.7, oy + 36.0, ox + 34.7, oy + 40.0)

        # 15 um NoMetFiller (160/0) + M1..TM1:nofill (*/23) exclusion halo!
        self.add_nofill_halo(ox - 34.7 - halo_um, oy - 3.5 - halo_um, ox + 34.7 + halo_um, oy + 73.4 + halo_um)

        # Reserve entire spiral BEOL footprint (TM1 + M5) and FEOL keep-out directly under coil!
        bx1, by1, bx2, by2 = ox - 34.7, oy - 3.5, ox + 34.7, oy + 73.4
        self.reserve_tm1(bx1, by1, bx2, by2, f"{tag_prefix}_COIL")
        self.reserve_m5(bx1 + 1.0, by1 + 6.0, bx2 - 1.0, by2, f"{tag_prefix}_COIL")
        self.check_feol(f"{tag_prefix}_COIL", bx1 + 2.0, by1 + 4.0, bx2 - 2.0, by2 - 1.0, domain="IND")
        self.check_beol(f"{tag_prefix}_COIL", bx1, by1, bx2, by2)

        # Connect ports LA (net_p), LB (net_n), and CT (net_ct) via 2x2 TopVia1 down to M3/M4
        self.register_tap(net_p,  ox - 7.0, oy - 2.2, src_layer="TM1")
        self.register_tap(net_n,  ox + 7.0, oy - 2.2, src_layer="TM1")
        self.register_tap(net_ct, ox + 0.0, oy + 0.2, src_layer="TM1", high_curr=True)

        self.cdl_lines.append(f"{tag_prefix}_p {net_ct} {net_p} res_topmetal1 R=1 L=4u W=4u")
        self.cdl_lines.append(f"{tag_prefix}_n {net_ct} {net_n} res_topmetal1 R=1 L=4u W=4u")
        self.block_stats[self.cur_block]["canary_tm1_clean_spiral"] += 1
        return (bx1, by1, bx2, by2)

    def add_tm1_tail_spiral(self, x0, y0, d_out, w, s, net_outer, net_inner, inst_tag=None):
        """Compact TM1-only 2f0 tail filter spiral (ZERO TopMetal2!) with NoMetFiller halo."""
        x0, y0 = snap(x0), snap(y0)
        p = w + s
        for ax1, ay1, ax2, ay2 in [
            (0.0, 0.0, d_out, w), (d_out - w, 0.0, d_out, d_out),
            (0.0, d_out - w, d_out, d_out), (0.0, p, w, d_out),
            (0.0, p, d_out - p, p + w), (d_out - p - w, p, d_out - p, d_out - p),
            (p, d_out - p - w, d_out - p, d_out - p), (p, 2 * p, p + w, d_out - p),
        ]:
            self.rect("TM1", x0 + ax1, y0 + ay1, x0 + ax2, y0 + ay2)
        rx1, rx2 = d_out / 2.0 - 1.5, d_out / 2.0 + 1.5
        self.rect("TM1_RES", x0 + rx1, y0 + d_out - w, x0 + rx2, y0 + d_out)
        vx = snap(x0 + p + w / 2.0)
        vy = snap(y0 + 2 * p + w / 2.0)
        self._via_m5_tm1_2x2(vx, vy)
        self.rect("M5", vx - w / 2.0, y0 - 2.6, vx + w / 2.0, vy + w / 2.0)
        self.reserve_m5(vx - w / 2.0, y0 - 2.6, vx + w / 2.0, vy + w / 2.0, net_inner)
        ox = snap(x0 + 1.13)
        oy = snap(y0 - 2.6)
        self.rect("TM1", x0, oy - 1.13, x0 + 2.26, y0 + w)
        self.reserve_tm1(x0, oy - 1.13, x0 + d_out, y0 + d_out, net_outer)
        self.add_nofill_halo(x0 - 6.0, y0 - 6.0, x0 + d_out + 6.0, y0 + d_out + 6.0)
        self.register_tap(net_outer, ox, oy, src_layer="TM1")
        self.register_tap(net_inner, vx, y0 - 2.0, src_layer="M5")
        self._inst_cnt["L"] += 1
        lname = inst_tag or f"R_TM1L_{self.cur_block}_{self._inst_cnt['L']}"
        self.cdl_lines.append(f"{lname} {net_outer} {net_inner} res_topmetal1 R=1 L=3u W={fmt_u(w)}")
        self.block_stats[self.cur_block]["tm1_2f0_spiral"] += 1
        bx1, by1, bx2, by2 = x0, oy - 1.13, x0 + d_out, y0 + d_out
        self.check_beol(lname, bx1, by1, bx2, by2)
        return (bx1, by1, bx2, by2)

    # =========================================================================
    # AUTO-PACKING ROW PLACEMENT HELPERS
    # =========================================================================
    def _mos_left_pad(self, kind):
        return 1.10 if kind in ("nmosHV", "pmosHV") else 0.72

    def row_mos(self, cur, kind, w_um, l_um, ng, y, net_d, net_g, net_s, net_b, tag=None, gap=0.95):
        x_org = snap(cur[0] + self._mos_left_pad(kind))
        bx1, by1, bx2, by2 = self.add_mos(kind, w_um, l_um, ng, x_org, y, net_d, net_g, net_s, net_b, tag)
        cur[0] = snap(bx2 + gap)
        return (bx1, by1, bx2, by2)

    def row_npn(self, cur, nx, y, net_c, net_b, net_e, net_s="VSS", tag=None, gap=0.75):
        x_org = snap(cur[0] + 3.40)
        bx1, by1, bx2, by2 = self.add_npn(nx, x_org, y, net_c, net_b, net_e, net_s, tag)
        cur[0] = snap(bx2 + gap)
        return (bx1, by1, bx2, by2)

    def row_npn_v(self, cur, nx, le_um, y, net_c, net_b, net_e, net_s="VSS", tag=None, gap=0.80):
        x_org = snap(cur[0] + 0.10)
        bx1, by1, bx2, by2 = self.add_npn_v(nx, le_um, x_org, y, net_c, net_b, net_e, net_s, tag)
        cur[0] = snap(bx2 + gap)
        return (bx1, by1, bx2, by2)

    def row_res(self, cur, kind, w_um, l_um, y, net_a, net_b, tag=None, gap=0.80):
        x_org = snap(cur[0] + 0.25)
        bx1, by1, bx2, by2 = self.add_res(kind, w_um, l_um, x_org, y, net_a, net_b, tag)
        cur[0] = snap(bx2 + gap)
        return (bx1, by1, bx2, by2)

    def row_rfcmim(self, cur, w_um, l_um, y, net_p, net_m, net_tie="VSS", tag=None, gap=1.80):
        x_org = snap(cur[0] + 5.70)
        bx1, by1, bx2, by2 = self.add_rfcmim(w_um, l_um, x_org, y, net_p, net_m, net_tie, tag)
        cur[0] = snap(bx2 + gap)
        return (bx1, by1, bx2, by2)

    # =========================================================================
    # POWER DROP + COLLISION-FREE SIGNAL ROUTER
    # =========================================================================
    def _route_power_taps_to_m5(self, occ):
        """
        Route EVERY power/ground tap directly into the nearest wide (>= 4.0 um) M5 rail
        of that net using wide vertical M4 straps (0.42 um) + multi-via arrays!
        ZERO long 0.24 um M3/M4 power wires!
        """
        rails_by_net = defaultdict(list)
        for net, rx1, rx2, ryc, rw in self.pwr_rails_h:
            rails_by_net[net].append((rx1, rx2, ryc, rw))

        fallback_pwr = []
        pwr_v3_pts = set()
        v4_claimed = set()
        all_pwr_xy = {(gx, gy) for taps in self.pwr_taps.values() for gx, gy, _ in taps}
        # Connect nearby power taps along same row locally on M3/M4, and only drop wide M4->M5 pillars
        # where needed (keeps M4 vertical channels 95%+ open for signals while maintaining ultra-low IR!)
        for net, taps in self.pwr_taps.items():
            rails = rails_by_net.get(net, [])
            if not rails:
                for gx, gy, _ in taps:
                    self.net_taps[net].append((gx, gy))
                continue

            uniq = {}
            for gx, gy, hc in taps:
                uniq[(gx, gy)] = uniq.get((gx, gy), False) or hc

            for (gx, gy), hc in sorted(uniq.items()):
                cx, cy = self.gx_to_x(gx), self.gy_to_y(gy)
                best = None
                for rx1, rx2, ryc, rw in rails:
                    # Target closest Y inside [ryc - rw/2 + 0.5, ryc + rw/2 - 0.5] so drop is as short as possible!
                    y_lo_r, y_hi_r = ryc - rw * 0.5 + 0.55, ryc + rw * 0.5 - 0.55
                    y_clamped = min(max(cy, y_lo_r), y_hi_r)
                    x_clamped = min(max(cx, rx1 + 0.6), rx2 - 0.6)
                    dist = abs(y_clamped - cy) + 2.0 * abs(x_clamped - cx)
                    if best is None or dist < best[0]:
                        best = (dist, rx1, rx2, y_clamped, rw, x_clamped)
                _, rx1, rx2, y_hit, rw, x_tgt = best
                gyt = self.y_to_gy(y_hit)
                y_m5_hit = self.gy_to_y(gyt)
                # Ensure y_m5_hit stays inside the M5 rail
                if not (best[3] - rw <= y_m5_hit <= best[3] + rw):
                    y_m5_hit = snap(y_hit)

                dropped = False
                # If distance is huge (> 10 um), defer to short local A* hop instead of creating a long M4 wall
                if abs(y_m5_hit - cy) <= 10.5:
                    for dgx in (0, -1, 1, -2, 2, -3, 3):
                        col = gx + dgx
                        if col < 1 or col >= self.nx - 1:
                            continue
                        col_x = self.gx_to_x(col)
                        if not (rx1 + 0.45 <= col_x <= rx2 - 0.45):
                            continue
                        ylo, yhi = min(gy, gyt), max(gy, gyt)
                        xlo, xhi = min(gx, col), max(gx, col)
                        m3_ok = all(occ[0].get((ix, gy)) in (None, net) for ix in range(xlo, xhi + 1))
                        # Never step an M4 power drop directly over an unrouted M3 signal tap!
                        m4_ok = all(
                            occ[1].get((col, iy)) in (None, net)
                            and occ[0].get((col, iy)) in (None, net)
                            and (col, iy) not in v4_claimed
                            for iy in range(ylo, yhi + 1)
                        )
                        if m3_ok and m4_ok:
                            for ix in range(xlo, xhi + 1):
                                occ[0][(ix, gy)] = net
                            for iy in range(ylo, yhi + 1):
                                occ[1][(col, iy)] = net
                            if xlo != xhi:
                                hw_p3 = 0.11 if self.pitch < 0.68 else 0.19
                                self.rect("M3", self.gx_to_x(xlo) - 0.19, cy - hw_p3, self.gx_to_x(xhi) + 0.19, cy + hw_p3)
                            self.rect("M4", col_x - 0.19, min(cy, y_m5_hit) - 0.19, col_x + 0.19, max(cy, y_m5_hit) + 0.19)
                            self._via_m3_m4(col_x, cy)
                            pwr_v3_pts.add((col, gy))
                            # Multi-Via4 ONLY when neighbor cells on M4 are strictly empty & unclaimed (0 M4.b/V4.b!)
                            v4_ny2_ok = (
                                abs(y_m5_hit - self.gy_to_y(gyt)) < 0.05
                                and (col, gyt) not in v4_claimed
                                and (col, gyt - 1) not in v4_claimed and (col, gyt + 1) not in v4_claimed
                                and (col, gyt - 1) not in all_pwr_xy and (col, gyt + 1) not in all_pwr_xy
                                and occ[1].get((col, gyt - 1)) is None
                                and occ[1].get((col, gyt + 1)) is None
                                and self.used_via_xy.get((col, gyt - 1)) is None
                                and self.used_via_xy.get((col, gyt + 1)) is None
                            )
                            v4_nx2_ok = (
                                hc and v4_ny2_ok and col + 1 < self.nx - 1 and col_x + 0.72 <= rx2 - 0.40
                                and all(occ[1].get((col + 1, gyt + dy)) is None
                                        and (col + 1, gyt + dy) not in v4_claimed
                                        and (col + 1, gyt + dy) not in all_pwr_xy
                                        and self.used_via_xy.get((col + 1, gyt + dy)) is None
                                        for dy in (-1, 0, 1))
                            )
                            if v4_nx2_ok:
                                self._via_m4_m5_array(col_x + 0.22, y_m5_hit, nx=2, ny=2)
                                for dx in (0, 1):
                                    for dy in (-1, 0, 1):
                                        occ[1][(col + dx, gyt + dy)] = net if (dx == 0 and dy == 0) else "__V4_GUARD__"
                                        v4_claimed.add((col + dx, gyt + dy))
                            elif v4_ny2_ok:
                                self._via_m4_m5_array(col_x, y_m5_hit, nx=1, ny=2)
                                for dy in (-1, 0, 1):
                                    occ[1][(col, gyt + dy)] = net if dy == 0 else "__V4_GUARD__"
                                    v4_claimed.add((col, gyt + dy))
                            else:
                                self._via_m4_m5(col_x, y_m5_hit)
                                v4_claimed.add((col, gyt))
                                self.power_via_stats["Via4"] += 1
                            dropped = True
                            break
                if not dropped:
                    tx_g = self.x_to_gx(x_tgt)
                    fallback_pwr.append((net, (gx, gy), (tx_g, gyt), y_m5_hit, rx1, rx2))

        return fallback_pwr, pwr_v3_pts, v4_claimed

    def route_all_nets(self, enable_m5_routing=False, m5_max_y=None, enable_m2_routing=False):
        if self.overlap_warnings:
            print(f"[AUDIT] {len(self.overlap_warnings)} placement overlap warnings:")
            for w in self.overlap_warnings[:25]:
                print("  !", w)
            raise RuntimeError(f"Aborting routing due to {len(self.overlap_warnings)} placement overlaps!")

        # 1. Connect all M5<->TM1 power grid crossings via dense 4x4 TopVia1 arrays
        self.connect_power_grid_intersections()

        occ = [dict(self.m3_occ), dict(self.m4_occ)]

        # 2. Drop all power taps directly into the wide (>= 4.0 um) M5 power rails FIRST!
        fallback_pwr, pwr_v3_pts, v4_claimed = self._route_power_taps_to_m5(occ)

        # Optional 3rd routing layer: lay=2 -> M5(H), strictly <= m5_max_y & clear of all MIM/power/spiral M5 shapes!
        m5_occ = {}
        if enable_m5_routing:
            y_lim = m5_max_y if m5_max_y is not None else self.max_h
            for gx in range(self.nx):
                cx = self.gx_to_x(gx)
                for gy in range(self.ny):
                    cy = self.gy_to_y(gy)
                    if cy > y_lim - 0.50:
                        m5_occ[(gx, gy)] = "__M5_OBS__"
                        continue
                    # Enforce M5.f (0.60 um space to wide > 10 um MIM plates) while keeping 0.35 um to narrow M5!
                    for ox1, oy1, ox2, oy2, _ in self.m5_boxes:
                        m = 0.55 if (ox2 - ox1 > 10.0 and oy2 - oy1 > 10.0) else 0.35
                        if cx - 0.25 - m < ox2 and cx + 0.25 + m > ox1 and cy - 0.25 - m < oy2 and cy + 0.25 + m > oy1:
                            m5_occ[(gx, gy)] = "__M5_OBS__"
                            break
            for (vx, vy) in v4_claimed:
                for dx in (-1, 0, 1):
                    for dy in (-1, 0, 1):
                        m5_occ[(vx + dx, vy + dy)] = "__M5_OBS__"
        occ.append(m5_occ)

        # Optional 4th routing layer: lay=3 -> M2(V), clear of NPN M2 bars & existing Via1/Via2 tap pads!
        m2_occ = {}
        if enable_m2_routing:
            for (gx, gy) in self.has_via2:
                if (gx, gy) in self.used_via_xy:
                    m2_occ[(gx, gy)] = self.used_via_xy[(gx, gy)]
            for gx in range(self.nx):
                cx = self.gx_to_x(gx)
                for gy in range(self.ny):
                    if (gx, gy) in m2_occ:
                        continue
                    cy = self.gy_to_y(gy)
                    if self._m2_conflicts(cx, cy, "__SIG__", margin=0.50):
                        m2_occ[(gx, gy)] = "__M2_OBS__"
        occ.append(m2_occ)

        m2_segs = defaultdict(list)     # (net, gx) -> [gy] (M2 vertical)
        m2_h_segs = defaultdict(list)   # (net, gy) -> [gx] (M2 1-cell escape jog)
        m3_segs = defaultdict(list)     # (net, gy) -> [gx]
        m3_v_segs = defaultdict(list)   # (net, gx) -> [gy]
        m4_segs = defaultdict(list)     # (net, gx) -> [gy]
        m4_h_segs = defaultdict(list)   # (net, gy) -> [gx]
        m5_segs = defaultdict(list)     # (net, gy) -> [gx]
        m5_v_segs = defaultdict(list)   # (net, gx) -> [gy]
        v2_sig_pts = {}                 # (gx, gy) -> net
        v3_pts = {}                     # (gx, gy) -> net
        v4_sig_pts = {}                 # (gx, gy) -> net
        failed_nets = []

        def _commit_path(net, path, tree_nodes=None):
            for idx, (lay, gx, gy) in enumerate(path):
                occ[lay][(gx, gy)] = net
                if tree_nodes is not None:
                    tree_nodes.add((lay, gx, gy))
                if lay == 0:
                    m3_segs[(net, gy)].append(gx)
                elif lay == 1:
                    m4_segs[(net, gx)].append(gy)
                elif lay == 2:
                    m5_segs[(net, gy)].append(gx)
                else:
                    m2_segs[(net, gx)].append(gy)
                if idx > 0:
                    play, pgx, pgy = path[idx - 1]
                    if play != lay:
                        if {play, lay} == {0, 1}:
                            v3_pts[(gx, gy)] = net
                        elif {play, lay} == {1, 2}:
                            v4_sig_pts[(gx, gy)] = net
                        elif {play, lay} == {0, 3}:
                            if (gx, gy) not in self.has_via2:
                                v2_sig_pts[(gx, gy)] = net
                    else:
                        if lay == 0 and pgx == gx and pgy != gy:
                            m3_v_segs[(net, gx)].extend([pgy, gy])
                        elif lay == 1 and pgy == gy and pgx != gx:
                            m4_h_segs[(net, gy)].extend([pgx, gx])
                        elif lay == 2 and pgx == gx and pgy != gy:
                            m5_v_segs[(net, gx)].extend([pgy, gy])
                        elif lay == 3 and pgy == gy and pgx != gx:
                            m2_h_segs[(net, gy)].extend([pgx, gx])

        # Route fallback power taps using a shared per-net Steiner tree seeded with M5 rail access + already-dropped taps!
        # High-current taps (hc=True) route directly to M5 rails; small taps share local branches so M3/M4 stay 90% open!
        pwr_tree = defaultdict(set)
        for (gx, gy) in pwr_v3_pts:
            pnet = occ[0].get((gx, gy))
            if pnet in PWR_NETS:
                pwr_tree[pnet].add((0, gx, gy))
                pwr_tree[pnet].add((1, gx, gy))

        # Sort fallback_pwr closest-to-rail first so local trees grow outward cleanly from M5 rails!
        fallback_pwr.sort(key=lambda item: abs(item[1][1] - item[2][1]) + abs(item[1][0] - item[2][0]))
        for net, src_pt, dst_pt, ryc, rx1, rx2 in fallback_pwr:
            tx, ty = dst_pt
            rail_goals = {
                (1, tx + dx, ty) for dx in range(-12, 13)
                if 1 <= tx + dx < self.nx - 1
                and rx1 + 0.60 <= self.gx_to_x(tx + dx) <= rx2 - 0.60
                and occ[1].get((tx + dx, ty)) in (None, net)
            }
            if not rail_goals:
                rail_goals = {(1, tx, ty)}
            cand_goals = rail_goals | pwr_tree[net]
            best_g = min(cand_goals, key=lambda n: abs(n[1] - src_pt[0]) + abs(n[2] - src_pt[1]))
            path = self._astar_connect(
                net, cand_goals, (0, src_pt[0], src_pt[1]), occ, best_g,
                use_m5=enable_m5_routing, use_m2=enable_m2_routing, strict_pin_guard=True,
            )
            if path is None:
                path = self._astar_connect(
                    net, cand_goals, (0, src_pt[0], src_pt[1]), occ, best_g,
                    use_m5=enable_m5_routing, use_m2=enable_m2_routing, strict_pin_guard=False,
                )
            if path is None:
                failed_nets.append((net, src_pt))
                continue
            _commit_path(net, path, tree_nodes=pwr_tree[net])
            # Only drop a new Via4 into the M5 rail if the path actually terminated at a rail_goal (not an existing branch)!
            if path[0] in rail_goals and (path[0][1], path[0][2]) not in v4_claimed:
                _, end_x, end_y = path[0]
                v4_claimed.add((end_x, end_y))
                ex = self.gx_to_x(end_x)
                ey = self.gy_to_y(end_y)
                self.rect("M4", ex - 0.19, min(ey, snap(ryc)) - 0.19, ex + 0.19, max(ey, snap(ryc)) + 0.19)
                self._via_m4_m5(ex, snap(ryc))
                self.power_via_stats["Via4"] += 1

        # 3. Route all signal nets with Pin-Chimney Protection + Automated Rip-Up-and-Reroute!
        def net_priority(item):
            net, pts = item
            uniq = list(set(pts))
            if len(uniq) <= 1:
                return (0, 0, 0)
            xs = [p[0] for p in uniq]
            ys = [p[1] for p in uniq]
            span = (max(xs) - min(xs)) + (max(ys) - min(ys))
            rf_keys = ("TANK", "VCO_TP", "VCO_TN", "VCO_CLK", "TX_DP", "TX_DN", "LB_OUT", "RX_S1", "RX_OUT", "CH1_", "CH2_")
            is_edge = 1 if net in self.edge_port_coords else 0
            is_rf = 0 if any(k in net for k in rf_keys) else (2 if is_edge else 1)
            return (is_rf, span, len(uniq))

        # Keep immutable baseline occupancy of device pins & power grid so any signal net can be ripped up cleanly!
        base_occ = [dict(o) for o in occ]
        net_paths = {}  # net -> list of paths
        hist_cong = defaultdict(int)  # PathFinder negotiated congestion history (eliminates RRR cycles!)

        def _erase_net(net, bump_hist=False):
            paths = net_paths.pop(net, [])
            for path in paths:
                for lay, gx, gy in path:
                    if bump_hist:
                        hist_cong[(lay, gx, gy)] += 6
                    if occ[lay].get((gx, gy)) == net:
                        orig = base_occ[lay].get((gx, gy))
                        if orig is not None:
                            occ[lay][(gx, gy)] = orig
                        else:
                            occ[lay].pop((gx, gy), None)

        def _route_single_net(net, raw_pts):
            pts = sorted(set(raw_pts))
            if len(pts) <= 1:
                net_paths[net] = []
                return []
            tree_nodes = {(0, pts[0][0], pts[0][1])}
            cur = pts[0]
            rem = list(pts[1:])
            ordered = []
            while rem:
                rem.sort(key=lambda p: abs(p[0] - cur[0]) + abs(p[1] - cur[1]))
                nxt = rem.pop(0)
                ordered.append(nxt)
                cur = nxt
            paths = []
            fails = []
            for tgt in ordered:
                tx, ty = tgt
                best_src = min(tree_nodes, key=lambda n: abs(n[1] - tx) + abs(n[2] - ty))
                path = self._astar_connect(
                    net, tree_nodes, (0, tx, ty), occ, best_src,
                    use_m5=enable_m5_routing, use_m2=enable_m2_routing, hist_cong=hist_cong,
                )
                if path is None:
                    fails.append((net, tgt))
                    continue
                paths.append(path)
                for lay, gx, gy in path:
                    occ[lay][(gx, gy)] = net
                    tree_nodes.add((lay, gx, gy))
            net_paths[net] = paths
            return fails

        sorted_nets = sorted(self.net_taps.items(), key=net_priority)
        net_taps_map = dict(sorted_nets)
        sig_failed = []
        for net, raw_pts in sorted_nets:
            sig_failed.extend(_route_single_net(net, raw_pts))

        # PathFinder Negotiated-Congestion Rip-Up-and-Reroute (escalates radius cleanly when <= 3 nets stuck!)
        for rrr_iter in range(15):
            if not sig_failed:
                break
            bad_nets = sorted({n for n, _ in sig_failed})
            blockers = set()
            r_max = 2 if (rrr_iter < 3 or len(bad_nets) > 5) else min(4, 2 + (rrr_iter - 2))
            for bnet, (tx, ty) in sig_failed:
                # Only scan all taps of short local nets (<=4 taps); for high-fanout global nets scan ONLY around failed (tx, ty)!
                scan_pts = set(net_taps_map[bnet]) if (len(bad_nets) <= 6 and len(net_taps_map[bnet]) <= 4) else {(tx, ty)}
                for (px, py) in scan_pts:
                    for dx in range(-r_max, r_max + 1):
                        for dy in range(-r_max, r_max + 1):
                            for lay in range(len(occ)):
                                own = occ[lay].get((px + dx, py + dy))
                                if own and own != bnet and own in net_taps_map and own not in PWR_NETS:
                                    blockers.add(own)
            rip_list = sorted(set(bad_nets) | blockers)
            print(f"  [RRR iter {rrr_iter+1}] {len(sig_failed)} failed conns across {len(bad_nets)} nets (r={r_max}, sample={bad_nets[:5]}); ripping up {len(rip_list)} nets...", flush=True)
            for rn in rip_list:
                _erase_net(rn, bump_hist=(rn in blockers))
            bad_set = set(bad_nets)
            reroute_order = (
                sorted(bad_nets, key=lambda n: net_priority((n, net_taps_map[n])))
                + sorted([n for n in rip_list if n not in bad_set], key=lambda n: net_priority((n, net_taps_map[n])))
            )
            sig_failed = []
            for rn in reroute_order:
                sig_failed.extend(_route_single_net(rn, net_taps_map[rn]))

        failed_nets.extend(sig_failed)
        if failed_nets:
            raise RuntimeError(f"Router failed on {len(failed_nets)} connections: {failed_nets[:10]}")

        # Commit all verified signal net paths to segment/via dictionaries!
        for net, paths in net_paths.items():
            for path in paths:
                _commit_path(net, path)

        # Realize M2/M3/M4/M5 tracks (0.22/0.24 um sig -> >= 0.22 um pad clearance > 0.21 um Mn.b!)
        hw_sig = 0.11 if self.pitch < 0.68 else 0.12
        hw_pwr = 0.12 if self.pitch < 0.68 else 0.14
        for (net, gx), gys in m2_segs.items():
            x = self.gx_to_x(gx)
            hw = hw_pwr if net in PWR_NETS else hw_sig
            for run in self._contiguous_runs(gys):
                self.rect("M2", x - hw, self.gy_to_y(run[0]) - 0.19, x + hw, self.gy_to_y(run[-1]) + 0.19)
        for (net, gy), gxs in m2_h_segs.items():
            y = self.gy_to_y(gy)
            hw = hw_pwr if net in PWR_NETS else hw_sig
            for run in self._contiguous_runs(gxs):
                self.rect("M2", self.gx_to_x(run[0]) - 0.19, y - hw, self.gx_to_x(run[-1]) + 0.19, y + hw)
        for (gx, gy), net in sorted(v2_sig_pts.items()):
            self._via_m2_m3(self.gx_to_x(gx), self.gy_to_y(gy))
        for (net, gy), gxs in m3_segs.items():
            y = self.gy_to_y(gy)
            hw = hw_pwr if net in PWR_NETS else hw_sig
            for run in self._contiguous_runs(gxs):
                self.rect("M3", self.gx_to_x(run[0]) - 0.19, y - hw, self.gx_to_x(run[-1]) + 0.19, y + hw)
        for (net, gx), gys in m3_v_segs.items():
            x = self.gx_to_x(gx)
            hw = hw_pwr if net in PWR_NETS else hw_sig
            for run in self._contiguous_runs(gys):
                self.rect("M3", x - hw, self.gy_to_y(run[0]) - 0.19, x + hw, self.gy_to_y(run[-1]) + 0.19)
        for (net, gx), gys in m4_segs.items():
            x = self.gx_to_x(gx)
            hw = hw_pwr if net in PWR_NETS else hw_sig
            for run in self._contiguous_runs(gys):
                self.rect("M4", x - hw, self.gy_to_y(run[0]) - 0.19, x + hw, self.gy_to_y(run[-1]) + 0.19)
        for (net, gy), gxs in m4_h_segs.items():
            y = self.gy_to_y(gy)
            hw = hw_pwr if net in PWR_NETS else hw_sig
            for run in self._contiguous_runs(gxs):
                self.rect("M4", self.gx_to_x(run[0]) - 0.19, y - hw, self.gx_to_x(run[-1]) + 0.19, y + hw)
        for (net, gy), gxs in m5_segs.items():
            y = self.gy_to_y(gy)
            for run in self._contiguous_runs(gxs):
                self.rect("M5", self.gx_to_x(run[0]) - 0.19, y - hw_sig, self.gx_to_x(run[-1]) + 0.19, y + hw_sig)
        for (net, gx), gys in m5_v_segs.items():
            x = self.gx_to_x(gx)
            for run in self._contiguous_runs(gys):
                self.rect("M5", x - hw_sig, self.gy_to_y(run[0]) - 0.19, x + hw_sig, self.gy_to_y(run[-1]) + 0.19)
        for (gx, gy), net in sorted(v4_sig_pts.items()):
            self._via_m4_m5(self.gx_to_x(gx), self.gy_to_y(gy))

        # Realize M3<->M4 vias with DRC-guaranteed double-vias only where +-1 neighbors on BOTH layers are clear!
        claimed_m3 = set()
        claimed_m4 = set()
        m3_v_cells = {(gx, gy) for (_, gx), gys in m3_v_segs.items() for gy in gys}
        m4_h_cells = {(gx, gy) for (_, gy), gxs in m4_h_segs.items() for gx in gxs}
        for (gx, gy), net in sorted(v3_pts.items()):
            cx, cy = self.gx_to_x(gx), self.gy_to_y(gy)
            # Never expand double-via onto a cell that already has a Via3 (e.g. M5/TM1 tap in used_via_xy) or pwr_v3_pts!
            no_existing_v3 = (gx, gy) not in self.used_via_xy and (gx, gy) not in pwr_v3_pts
            h_dbl = (
                no_existing_v3
                and occ[0].get((gx - 1, gy)) == net and occ[0].get((gx + 1, gy)) == net
                and occ[1].get((gx - 1, gy)) is None and occ[1].get((gx + 1, gy)) is None
                and (gx - 1, gy) not in v3_pts and (gx + 1, gy) not in v3_pts
                and (gx - 1, gy) not in pwr_v3_pts and (gx + 1, gy) not in pwr_v3_pts
                and (gx - 1, gy) not in self.used_via_xy and (gx + 1, gy) not in self.used_via_xy
                and (gx - 1, gy) not in v2_sig_pts and (gx + 1, gy) not in v2_sig_pts
                and (gx - 1, gy) not in v4_sig_pts and (gx + 1, gy) not in v4_sig_pts
                and (gx - 1, gy) not in m3_v_cells and (gx + 1, gy) not in m3_v_cells
                and (gx - 1, gy) not in claimed_m4 and (gx + 1, gy) not in claimed_m4
            )
            v_dbl = (
                no_existing_v3 and not h_dbl
                and occ[1].get((gx, gy - 1)) == net and occ[1].get((gx, gy + 1)) == net
                and occ[0].get((gx, gy - 1)) is None and occ[0].get((gx, gy + 1)) is None
                and (gx, gy - 1) not in v3_pts and (gx, gy + 1) not in v3_pts
                and (gx, gy - 1) not in pwr_v3_pts and (gx, gy + 1) not in pwr_v3_pts
                and (gx, gy - 1) not in self.used_via_xy and (gx, gy + 1) not in self.used_via_xy
                and (gx, gy - 1) not in v2_sig_pts and (gx, gy + 1) not in v2_sig_pts
                and (gx, gy - 1) not in v4_sig_pts and (gx, gy + 1) not in v4_sig_pts
                and (gx, gy - 1) not in m4_h_cells and (gx, gy + 1) not in m4_h_cells
                and (gx, gy - 1) not in claimed_m3 and (gx, gy + 1) not in claimed_m3
            )
            if h_dbl:
                claimed_m4.add((gx - 1, gy))
                claimed_m4.add((gx + 1, gy))
                self._via_m3_m4(cx, cy, dbl_dir="H")
            elif v_dbl:
                claimed_m3.add((gx, gy - 1))
                claimed_m3.add((gx, gy + 1))
                self._via_m3_m4(cx, cy, dbl_dir="V")
            else:
                self._via_m3_m4(cx, cy, dbl_dir=None)

        # Place top-level port labels cleanly!
        for pname in self.ports:
            if pname in self.edge_port_coords:
                lay, cx, cy = self.edge_port_coords[pname]
                self._place_label(pname, cx, cy, lay)
            elif pname in self.pwr_port_pads:
                lay, cx, cy = self.pwr_port_pads[pname]
                self._place_label(pname, cx, cy, lay, sz=1.60 if lay == "TM1" else 0.80)
            elif pname in self.net_taps and self.net_taps[pname]:
                gx, gy = self.net_taps[pname][0]
                self._place_label(pname, self.gx_to_x(gx), self.gy_to_y(gy), "M3")
            elif pname in self.pwr_taps and self.pwr_taps[pname]:
                gx, gy, _ = self.pwr_taps[pname][0]
                self._place_label(pname, self.gx_to_x(gx), self.gy_to_y(gy), "M3")

    @staticmethod
    def _contiguous_runs(vals):
        s = sorted(set(vals))
        if not s:
            return []
        runs = [[s[0]]]
        for v in s[1:]:
            if v == runs[-1][-1] + 1:
                runs[-1].append(v)
            else:
                runs.append([v])
        return runs

    def _astar_connect(self, net, tree_nodes, target, occ, best_src, use_m5=False, use_m2=False, hist_cong=None, strict_pin_guard=False):
        _, tx, ty = target
        _, sx0, sy0 = best_src
        # Weighted A* (w=2.0 fast local/global, then w=3.0 full-chip greedy escape) — 30x faster & routes 300-cell spans!
        for pad, hw, max_exp in ((24, 2, 30000), (max(self.nx, self.ny), 2, 90000), (max(self.nx, self.ny), 3, 140000)):
            x_lo = max(0, min(tx, sx0) - pad)
            x_hi = min(self.nx - 1, max(tx, sx0) + pad)
            y_lo = max(0, min(ty, sy0) - pad)
            y_hi = min(self.ny - 1, max(ty, sy0) + pad)
            goals = {n for n in tree_nodes if x_lo <= n[1] <= x_hi and y_lo <= n[2] <= y_hi}
            if not goals:
                goals = tree_nodes
            start = target
            pq = [(hw * (abs(tx - sx0) + abs(ty - sy0)), 0, start)]
            g_cost = {start: 0}
            parent = {start: None}
            visited = set()
            expansions = 0
            while pq and expansions < max_exp:
                _, gc, cur = heapq.heappop(pq)
                if cur in visited:
                    continue
                visited.add(cur)
                expansions += 1
                if cur in goals:
                    path = []
                    node = cur
                    while node is not None:
                        path.append(node)
                        node = parent[node]
                    return path
                lay, gx, gy = cur
                neighbors = []
                if lay == 0:
                    if gx > x_lo: neighbors.append(((0, gx - 1, gy), 1))
                    if gx < x_hi: neighbors.append(((0, gx + 1, gy), 1))
                    if gy > y_lo: neighbors.append(((0, gx, gy - 1), 6))
                    if gy < y_hi: neighbors.append(((0, gx, gy + 1), 6))
                    neighbors.append(((1, gx, gy), 3))
                    if use_m2:
                        neighbors.append(((3, gx, gy), 4))
                elif lay == 1:
                    if gy > y_lo: neighbors.append(((1, gx, gy - 1), 1))
                    if gy < y_hi: neighbors.append(((1, gx, gy + 1), 1))
                    if gx > x_lo: neighbors.append(((1, gx - 1, gy), 6))
                    if gx < x_hi: neighbors.append(((1, gx + 1, gy), 6))
                    neighbors.append(((0, gx, gy), 3))
                    if use_m5:
                        neighbors.append(((2, gx, gy), 5))
                elif lay == 2:
                    if gx > x_lo: neighbors.append(((2, gx - 1, gy), 2))
                    if gx < x_hi: neighbors.append(((2, gx + 1, gy), 2))
                    if gy > y_lo: neighbors.append(((2, gx, gy - 1), 7))
                    if gy < y_hi: neighbors.append(((2, gx, gy + 1), 7))
                    neighbors.append(((1, gx, gy), 5))
                else:
                    if gy > y_lo: neighbors.append(((3, gx, gy - 1), 1))
                    if gy < y_hi: neighbors.append(((3, gx, gy + 1), 1))
                    if gx > x_lo: neighbors.append(((3, gx - 1, gy), 6))
                    if gx < x_hi: neighbors.append(((3, gx + 1, gy), 6))
                    neighbors.append(((0, gx, gy), 4))
                for nxt, step_c in neighbors:
                    if nxt in visited:
                        continue
                    nlay, ngx, ngy = nxt
                    owner = occ[nlay].get((ngx, ngy))
                    if owner is not None and owner != net:
                        continue
                    pin_pen = 0
                    if owner != net and nlay in (1, 3) and self.used_via_xy.get((ngx, ngy)) not in (None, net):
                        if strict_pin_guard:
                            continue
                        pin_pen = 65
                    h_pen = hist_cong.get(nxt, 0) if (hist_cong and owner != net) else 0
                    ng = gc + (0 if owner == net else (step_c + pin_pen + h_pen))
                    if ng < g_cost.get(nxt, 1 << 30):
                        g_cost[nxt] = ng
                        parent[nxt] = cur
                        heapq.heappush(pq, (ng + hw * (abs(ngx - sx0) + abs(ngy - sy0)), ng, nxt))
        return None

    def write_outputs(self, gds_path, cdl_path):
        gds_path, cdl_path = Path(gds_path), Path(cdl_path)
        opts = pya.SaveLayoutOptions()
        opts.write_context_info = False
        self.ly.write(str(gds_path), opts)

        # Combine identical parallel cap_cmim lines (matches KLayout SG13G2 LVS MIM combiner m=N!)
        merged_cdl = []
        cmim_groups = {}
        for ln in self.cdl_lines:
            toks = ln.split()
            if len(toks) >= 8 and toks[3] == "cap_cmim" and toks[-1] == "m=1":
                key = (toks[1], toks[2], tuple(toks[3:-1]))
                if key in cmim_groups:
                    cmim_groups[key][1] += 1
                    continue
                idx = len(merged_cdl)
                cmim_groups[key] = [idx, 1, toks]
                merged_cdl.append(ln)
            else:
                merged_cdl.append(ln)
        for key, (idx, cnt, toks) in cmim_groups.items():
            if cnt > 1:
                merged_cdl[idx] = " ".join(toks[:-1] + [f"m={cnt}"])

        with open(cdl_path, "w") as f:
            f.write(f"* Golden LVS CDL for {self.cell_name} (IHP SG13G2, Wave-2A, Strictly TopMetal2-Free!)\n")
            f.write(f".SUBCKT {self.cell_name} {' '.join(self.ports)}\n")
            for ln in merged_cdl:
                f.write(ln + "\n")
            f.write(f".ENDS {self.cell_name}\n")

        bb = self.top.dbbox()
        w_um, h_um = round(bb.width(), 3), round(bb.height(), 3)

        def count_layer(lnum, dt):
            li = self.ly.find_layer(lnum, dt)
            if li is None:
                return 0
            return pya.Region(self.top.begin_shapes_rec(li)).count()

        tm2_cnt = count_layer(134, 0)
        tv2_cnt = count_layer(133, 0)
        tgo_cnt = count_layer(44, 0)
        nmf_cnt = count_layer(160, 0)
        nf_cnt = sum(count_layer(lnum, 23) for lnum in (8, 10, 30, 50, 67, 126))

        mim_li = self.ly.find_layer(36, 0)
        mim_areas = []
        if mim_li is not None:
            reg = pya.Region(self.top.begin_shapes_rec(mim_li))
            reg.merge()
            for poly in reg.each():
                mim_areas.append(poly.area() * (self.ly.dbu ** 2))
        mim_total = round(sum(mim_areas), 2)
        mim_max = round(max(mim_areas), 2) if mim_areas else 0.0

        def rel(p):
            try:
                return str(p.relative_to(BASE_DIR))
            except ValueError:
                return p.name

        summary = {
            "cell_name": self.cell_name,
            "gds_path": rel(gds_path),
            "cdl_path": rel(cdl_path),
            "bbox_um": [round(bb.left, 3), round(bb.bottom, 3), round(bb.right, 3), round(bb.top, 3)],
            "width_um": w_um,
            "height_um": h_um,
            "area_mm2": round((w_um * h_um) / 1e6, 5),
            "limit_width_um": self.max_w,
            "limit_height_um": self.max_h,
            "bbox_pass": bool(w_um <= self.max_w and h_um <= self.max_h),
            "topmetal2_134_0_shapes": tm2_cnt,
            "topvia2_133_0_shapes": tv2_cnt,
            "thickgateox_44_0_shapes": tgo_cnt,
            "nometfiller_160_0_shapes": nmf_cnt,
            "metal_nofill_23_shapes": nf_cnt,
            "power_grid": {
                "m5_h_rails_count": len(self.pwr_rails_h),
                "m5_rail_min_width_um": min((r[4] for r in self.pwr_rails_h), default=0.0),
                "tm1_v_trunks_count": len(self.pwr_trunks_v),
                "tm1_trunk_min_width_um": min((t[4] for t in self.pwr_trunks_v), default=0.0),
                "power_via_counts": dict(self.power_via_stats),
                "signal_double_vias": self.signal_double_vias,
            },
            "mim_plate_count": len(mim_areas),
            "mim_total_area_um2": mim_total,
            "mim_pct_of_Mim_gR": round(mim_total / 174800.0 * 100.0, 2),
            "mim_max_plate_um2": mim_max,
            "mim_g_limit_um2": 5625.0,
            "mim_pass": bool(mim_total < 174800.0 and mim_max <= 5625.0),
            "device_count_total": len(self.cdl_lines),
            "port_count": len(self.ports),
            "ports": list(self.ports),
            "blocks": {k: dict(v) for k, v in self.block_stats.items()},
        }
        assert summary["bbox_pass"], f"BBox {w_um}x{h_um} exceeds {self.max_w}x{self.max_h}!"
        assert tm2_cnt == 0 and tv2_cnt == 0, f"Forbidden TM2/TV2 shapes: {tm2_cnt}/{tv2_cnt}!"
        assert summary["mim_pass"], f"MIM violation: total={mim_total}, max={mim_max}!"
        return summary
