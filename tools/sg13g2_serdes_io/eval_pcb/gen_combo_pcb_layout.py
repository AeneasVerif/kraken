#!/usr/bin/env python3
"""SiGeLink-Ultra 4-Site OpenMPW Combo Die COB Mezzanine —
Real Openable Textbook KiCad 8 (.kicad_pcb) Layout Generator (Rev 2.1).

Imports exact KiCad 8 CCW geometry, topology-safe post-route optimizer, silkscreen
auto-placer, raw-file CCW re-parser, and strict 32-check DRC + 7/7 mutation suite
from `eval_pcb/combo_pcb_drc.py` so every Python module stays <= 102,400 B (100 KiB).

R1/R2/R3 closures implemented:
  - Exact KiCad 8 `trigo.cpp` CCW rotation + explicit `(at lx ly pad_rot)` on all rotated pads.
  - Right-handed `det(p2-p1, p3-p1) > 0` J20 (Samtec TST-120-01-G-D on F.Cu, Pin 1 SW,
    key notch South, mating 1:1 via Samtec IDSD-20-D-04.00-G ribbon cable to Carrier J3).
  - Real `F.Cu` coplanar GND pour zone (`clearance 0.200 mm` matching openEMS PCB-SIM-3,
    with COB cavity / FID1..3 / L1 keepouts) + full `w + 0.50 mm` RF `F.Mask` strips.
  - Official KiCad 8 IPC-7351B footprints for U20 (DFN-10-1EP: ±1.45, 0.85x0.25, 4x 0.67x0.96
    paste) and U21/U22 (VSSOP/MSOP-10: ±2.10, 1.50x0.30).
  - Complete textbook KiCad 8 footprints (100% carry attr/uuid/Reference/Value/F.CrtYd,
    quoted layers, `(stroke(width ...)(type solid))`), plus C22/C52 (<=10mm of U23:24),
    C24/C53 (<=10mm of U23:26), and TP32 (PAD_VDPWR_S2).

Zero hardcoded user paths or raw UUID literals.
"""

from __future__ import annotations

import argparse
import heapq
import json
import math
import sys
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "eval_pcb"))
import gen_combo_adapter_kicad as sch_gen  # noqa: E402
from combo_pcb_drc import (  # noqa: E402
    ALL_CU_LAYERS,
    BOARD_H,
    BOARD_W,
    BSILK_POS,
    BSILK_TEXT,
    CPWG_GND_GAP,
    DC_ANTIPAD_L,
    DC_ANTIPAD_W,
    FIDUCIAL_SPECS,
    K_ANTIPAD_L,
    K_ANTIPAD_W,
    LAYER_MARKERS,
    MAX_PCB_BYTES,
    PROBE_KEEPOUT_POLY,
    PWR_TRACE_W,
    RF_DIFF_PITCH,
    RF_DIFF_S,
    RF_DIFF_W,
    RF_NETS,
    RF_SE_W,
    RF_VIA_PITCH,
    SIG_TRACE_W,
    SILK_PROBE_POS,
    SILK_PROBE_TEXT,
    SILK_SN_BOX,
    SILK_SN_LBL_POS,
    SILK_TITLE_POS,
    SILK_TITLE_TEXT,
    U23_CX,
    U23_CY,
    VIA_DIA,
    VIA_DRILL,
    AntipadObj,
    FootprintObj,
    PadObj,
    SegObj,
    ViaObj,
    _count_nans,
    _inv_rot_pt,
    _pad_circle_clear,
    _pad_pad_clear,
    _pt_seg_dist,
    _rot_pt,
    _seg_rect_dist,
    _seg_seg_dist,
    det_uuid,
    optimize_routed_netlist,
    place_silkscreen_and_pin1_dots,
    run_drc_mutation_tests,
    run_strict_pcb_drc,
)


def _make_pad(
    ref: str, num: str, net: str, kind: str, shape: str,
    fcx: float, fcy: float, frot: float,
    lx: float, ly: float, lsx: float, lsy: float,
    drill: float = 0.0, edge_launch: bool = False,
    paste: bool = True, side: str = "F.Cu",
    mask_margin: float = 0.0, paste_ratio: float = 0.0,
    solid_zone: bool = False, teardrop: bool = False,
) -> PadObj:
    rx, ry = _rot_pt(lx, ly, frot)
    if int(round(frot)) % 180 == 90:
        gsx, gsy = lsy, lsx
    else:
        gsx, gsy = lsx, lsy
    if kind in ("thru_hole", "np_thru_hole"):
        layers = ALL_CU_LAYERS
        paste = False
    else:
        layers = (side,)
    return PadObj(
        ref=ref, num=num, net=net, kind=kind, shape=shape,
        gx=round(fcx + rx, 4), gy=round(fcy + ry, 4),
        sx=round(gsx, 4), sy=round(gsy, 4),
        lx=round(lx, 4), ly=round(ly, 4),
        lsx=round(lsx, 4), lsy=round(lsy, 4),
        drill=drill, layers=layers, edge_launch=edge_launch,
        paste=paste, mask_margin=mask_margin, paste_ratio=paste_ratio,
        solid_zone=solid_zone, teardrop=teardrop,
    )


def build_placements_and_footprints() -> Tuple[List[FootprintObj], Dict[str, int]]:
    """Place all 97 BOM components + 6 asymmetric global fiducials using exact KiCad 8 CCW rotations."""
    comp_map = {c.ref: c for c in sch_gen.COMPONENTS}
    pin_net_map: Dict[Tuple[str, str], str] = {}
    all_nets: Set[str] = set()
    for c in sch_gen.COMPONENTS:
        for p in c.pins:
            pin_net_map[(c.ref, p[0])] = p[1]
            all_nets.add(p[1])

    net_ids = {"": 0}
    for idx, n in enumerate(sorted(all_nets), start=1):
        net_ids[n] = idx

    def pnet(ref: str, pnum: str) -> str:
        return pin_net_map.get((ref, pnum), "")

    # Exact mechanical placements: (cx, cy, rot_deg_CCW, height_mm)
    place: Dict[str, Tuple[float, float, float, float]] = {
        # 4x M3 Isolated NPTH Mounting Holes (6.5 mm screw-head clearance)
        "MH1":  ( 4.0,  4.0,   0.0, 0.0),
        "MH2":  (71.0,  4.0,   0.0, 0.0),
        "MH3":  (14.0, 61.0,   0.0, 0.0),
        "MH4":  (71.0, 61.0,   0.0, 0.0),

        # North Centered Keyed Shrouded 2x20 Carrier Dock (right-handed det>0: Pin 1 SW, odd South, even North!)
        "J20":  (37.5,  8.0,   0.0, 8.8),

        # North Strip (y=2.0: direct 1-segment F.Cu taps straight to J20 even pins on y=6.73!)
        "TP30": (13.37, 2.0,   0.0, 0.0),   # +5V0_IN -> J20:2
        "TP31": (15.91, 2.0,   0.0, 0.0),   # +3V3_IO -> J20:4
        "TPG1": (18.45, 2.0,   0.0, 0.0),   # Dedicated GND clip #1 -> J20:6
        "R38":  (29.8,  2.0, 180.0, 0.45),  # 100k PD on COMB_SAFE_KILL_HI -> Pin 1 facing TP29
        "TP29": (33.69, 2.0,   0.0, 0.0),   # COMB_SAFE_KILL_HI -> J20:18

        # South-of-J20 Strip (y=13.6: direct 1-segment F.Cu taps straight to J20 odd pins on y=9.27!)
        "TP26": (23.53, 13.6,  0.0, 0.0),   # PAD_SPI_SCK -> J20:9
        "TP25": (33.69, 13.6,  0.0, 0.0),   # PAD_SAFE_KILL_N -> J20:17
        "TP27": (38.77, 13.6,  0.0, 0.0),   # PAD_UO_DIV_MON -> J20:21
        "TP24": (48.93, 13.6,  0.0, 0.0),   # VCC_S3_PG -> J20:29
        "R22":  (52.6,  13.6, 180.0, 0.45), # 10.0k VCC_S3_PG PU: Pin 2 -> TP24, Pin 1 -> JP28:1
        "TP28": (61.63, 13.6,  0.0, 0.0),   # PAD_UA5_KELVIN analog TP -> J20:39
        "TPG3": (64.60, 13.6,  0.0, 0.0),   # Dedicated analog GND clip #3 (2.97 mm from TP28!)

        # NW / West: Bounded 1.20 V Site 3 LT3045 LDO, U24 Kill Gate, AD5270, INA228 (0x44) & Decaps
        "C43":  (11.6, 16.0,   0.0, 1.25),  # U20 +5V0_IN 10uF bulk (dual []8 GND vias)
        "C44":  (14.8, 16.0,   0.0, 0.50),  # U20 +5V0_IN 100nF HF beside IN1/IN2
        "C20":  (18.0, 16.0,   0.0, 1.25),  # U20 VCC_S3_LDO 10uF bulk (dual []8 GND vias)
        "C51":  (22.4, 16.0,   0.0, 1.25),  # +3V3_IO bulk 10uF 0805
        "C48":  (26.4, 16.0,   0.0, 0.50),  # U22 +5V0_IN 100nF HF beside VDD

        "JP20": ( 5.6, 24.4,   0.0, 8.5),   # 3-pin SPDT EN selector
        "U20":  (15.2, 21.6,   0.0, 0.80),  # LT3045EDD#PBF (IPC DFN-10-1EP, apron x=10.4..20.0)
        "U22":  (25.6, 20.4,   0.0, 1.10),  # AD5270BRMZ-50 (IPC MSOP-10, apron x=20.6..30.6)
        "U24":  ( 9.6, 26.8,   0.0, 1.15),  # SN74LVC1G08DBVR hardware AND kill gate
        "C46":  ( 9.6, 30.0,   0.0, 0.50),  # U24 local 100nF decap
        "R21":  ( 9.6, 32.2,   0.0, 0.45),  # 4.70k POR PD on VCC_S3_EN_REQ (0.195V << 0.80V)

        "R20":  (14.0, 25.4,   0.0, 0.45),  # 1.50k ILIM
        "R34":  (17.6, 25.4,   0.0, 0.45),  # 22.1k PGFB top
        "R39":  (14.0, 27.6,   0.0, 0.45),  # 100k PD on VCC_S3_EN
        "R35":  (17.6, 27.6, 180.0, 0.45),  # 10.0k PGFB bot: Pin 1 -> R34:2, Pin 2 -> R39:2 GND
        "C45":  (17.6, 29.8, 180.0, 0.85),  # U20 mandatory 4.7uF C_SET: Pin 2 -> R35:2 GND

        "R36":  (23.2, 24.6,   0.0, 0.45),  # 0R U21 A1=+3V3_IO strap (I2C 0x44)
        "C47":  (27.6, 24.6,   0.0, 0.85),  # U22 mandatory 1uF EXT_CAP
        "U21":  (25.6, 28.8,   0.0, 1.10),  # INA228AIDGSR (IPC VSSOP-10, VBUS upstream on VCC_S3_LDO!)
        "R37":  (23.2, 32.6,   0.0, 0.45),  # 0R U21 A0=GND strap (I2C 0x44)
        "C49":  (27.2, 32.6,   0.0, 0.50),  # U21 local 100nF VS decap

        "JP21": ( 5.6, 36.4,   0.0, 8.5),   # 3-pin SPDT SAFE/TRIM selector
        "JP22": (10.4, 36.4,   0.0, 8.5),   # 2-pin JP_SLEEP_S3 shunt bypass
        "R26":  (16.4, 33.2,   0.0, 0.60),  # 0.100 1206 CSR1206FTR100 shunt
        "R27":  (16.4, 35.8,   0.0, 0.45),  # 10.0k sleep shunt (R_eff=9.020k)
        "R23":  (16.4, 38.2,   0.0, 0.45),  # 12.0k POR setpoint
        "R25":  (16.4, 40.6,   0.0, 0.45),  # 2.37k open-pot parallel cap
        "R24":  (16.4, 43.0,   0.0, 0.45),  # 10.8k Susumu E192 RG1608P-1082-B-T5

        # Per-Site Power & Enable Jumpers (North-Central & NE, y <= 23.6, strictly outside y>=26 keepout!)
        "JP23": (35.0, 17.8,   0.0, 8.5),
        "JP24": (39.0, 17.8,   0.0, 8.5),
        "JP25": (43.0, 17.8,   0.0, 8.5),
        "JP26": (47.0, 17.8,   0.0, 8.5),
        "JP27": (51.0, 17.8,   0.0, 8.5),
        "JP28": (56.5, 17.8,   0.0, 8.5),
        "JP29": (60.5, 17.8,   0.0, 8.5),
        "JP30": (64.5, 17.8,   0.0, 8.5),
        "R28":  (56.5, 22.8, 270.0, 0.45),  # CCW 270 -> Pin 1 North -> JP28:2, Pin 2 South -> GND bus
        "R29":  (60.5, 22.8, 270.0, 0.45),
        "R30":  (64.5, 22.8, 270.0, 0.45),

        # Bare-Die 2.0x2.0 mm COB Site (Center-SE)
        "U23":  (U23_CX, U23_CY, 0.0, 0.35),
        # Local 0402 COB Bypass Caps (CCW 270 -> Pad 1 South toward U23:2/U23:4 escape vias!)
        "C50":  (42.4, 30.2, 270.0, 0.50),  # PAD_IOVDD (+3V3_IO)
        "C30":  (44.0, 30.2, 270.0, 0.50),  # PAD_VDD_IO (VDPWR_DUT)

        # Site 2 Digital Rail (PAD_VDPWR_S2): C52 (9.78mm) & C22 (7.21mm) <=10mm from U23:24 + TP32!
        "TP32": (31.2, 31.8,   0.0, 0.0),   # PAD_VDPWR_S2 test point (no paste)
        "C52":  (34.4, 31.8, 270.0, 1.25),  # 10uF 0805 bulk (x<=35.15 outside keepout, 9.78mm to U23:24!)
        "C22":  (37.6, 31.8,  90.0, 0.50),  # 100nF 0402 local (h=0.50mm, 7.21mm to U23:24!)

        # PCB-SIM-2 Hardened 4-Decade MLCC + 1.0 Ohm / 100 nF Snubber Banks (exact KiCad 8 CCW angles!)
        # Bank 1: PAD_VDPWR_S1 (y_rail = 34.4)
        "TP20": (25.6, 34.4,   0.0, 0.0),
        "C34":  (29.8, 35.35,   0.0, 0.50),
        "R31":  (32.0, 34.875, 270.0, 0.45),
        "C31":  (34.4, 35.35,  270.0, 1.25),
        "C32":  (36.8, 34.875,  90.0, 0.50),
        "C21":  (38.4, 34.875,  90.0, 0.50),
        "C33":  (39.8, 34.68,  270.0, 0.30),
        # Bank 2: PAD_VAPWR_S2 (y_rail = 38.4)
        "TP21": (25.6, 38.4,   0.0, 0.0),
        "C38":  (29.8, 39.35,   0.0, 0.50),
        "R32":  (32.0, 38.875, 270.0, 0.45),
        "C35":  (34.4, 39.35,  270.0, 1.25),
        "C36":  (36.8, 38.875,  90.0, 0.50),
        "C23":  (38.4, 38.875,  90.0, 0.50),
        "C37":  (39.8, 38.68,  270.0, 0.30),
        # Site 3 Digital Rail (PAD_VDD_S3): C53 (9.16mm) & C24 (6.35mm) <=10mm from U23:26 + TP23!
        "TP23": (31.2, 42.85,  0.0, 0.0),   # PAD_VDD_S3 test point (no paste)
        "C53":  (34.4, 42.85, 270.0, 1.25), # 10uF 0805 bulk (x<=35.15 outside keepout, 9.16mm to U23:26!)
        "C24":  (37.6, 42.85,  90.0, 0.50), # 100nF 0402 local (h=0.50mm, 6.35mm to U23:26!)
        # Bank 3: PAD_VCC_S3 (y_rail = 45.4)
        "TP22": (25.6, 45.4,   0.0, 0.0),
        "C42":  (29.8, 46.35,   0.0, 0.50),
        "R33":  (32.0, 45.875, 270.0, 0.45),
        "C39":  (34.4, 46.35,  270.0, 1.25),
        "C40":  (36.8, 45.875,  90.0, 0.50),
        "C25":  (38.4, 45.875,  90.0, 0.50),
        "C41":  (39.8, 45.68,  270.0, 0.30),
        "TPG2": (25.6, 49.4,   0.0, 0.0),   # Dedicated GND clip #2 (PDN terrace)

        # 40 GHz ATC 550L 0402 DC Blocks (CCW 270 -> Pad 1 North PAD_TXP/N, Pad 2 South S3_TX_K_P/N!)
        "C26":  (42.0, 55.5, 270.0, 0.50),
        "C27":  (54.0, 55.5, 270.0, 0.50),
        "C28":  (65.5, 33.0,   0.0, 0.50),
        "C29":  (65.5, 45.0,   0.0, 0.50),
        # 6x Cinch Johnson 145-0701-841 40 GHz 2.92 mm End-Launch K-Connectors (CCW +90 points NORTH inside board!)
        "J21":  (42.0, 65.0,  90.0, 9.5),
        "J22":  (54.0, 65.0,  90.0, 9.5),
        "J23":  (75.0, 33.0, 180.0, 9.5),
        "J24":  (75.0, 45.0, 180.0, 9.5),
        "J25":  ( 0.0, 43.0,   0.0, 9.5),
        "J26":  ( 0.0, 57.0,   0.0, 9.5),
    }
    assert set(place.keys()) == set(comp_map.keys()), (
        f"Placement/BOM RefDes mismatch: missing={set(comp_map)-set(place)} extra={set(place)-set(comp_map)}"
    )

    fps: List[FootprintObj] = []
    for c in sch_gen.COMPONENTS:
        cx, cy, rot, h_mm = place[c.ref]
        pads: List[PadObj] = []
        bw, bh = 2.0, 2.0
        seg_paste: List[Tuple[float, float, float, float]] = []

        if c.ref == "J20":
            # IEC 60603-13 right-handed det>0 TST-120-01-G-D: Pin 1 SW (-24.13,+1.27), Pin 2 NW (-24.13,-1.27);
            # Samtec 0.025" (0.635mm) square post (0.898mm diag) -> 1.02 mm (0.040") finished drill, 1.70 mm pad!
            bw, bh = 56.0, 8.4
            for col in range(20):
                lx = (col - 9.5) * 2.54
                p_odd = str(2 * col + 1)   # South row (ly = +1.27)
                p_even = str(2 * col + 2)  # North row (ly = -1.27)
                pads.append(_make_pad(c.ref, p_odd, pnet(c.ref, p_odd), "thru_hole", "circle",
                                      cx, cy, rot, lx, +1.27, 1.70, 1.70, drill=1.02))
                pads.append(_make_pad(c.ref, p_even, pnet(c.ref, p_even), "thru_hole", "circle",
                                      cx, cy, rot, lx, -1.27, 1.70, 1.70, drill=1.02))

        elif c.ref.startswith("JP"):
            # Samtec TSW-10x-07-G-S 0.025" square post -> 1.02 mm (0.040") finished drill, 1.65 mm pad!
            n_p = 3 if c.ref in ("JP20", "JP21") else 2
            bw, bh = 2.54, n_p * 2.54
            for i in range(n_p):
                ly = (i - 0.5 * (n_p - 1)) * 2.54
                pn = str(i + 1)
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "thru_hole", "circle",
                                      cx, cy, rot, 0.0, ly, 1.65, 1.65, drill=1.02))

        elif c.ref == "U20":
            # Official KiCad 8 IPC-7351B DFN-10-1EP_3x3mm_P0.5mm_EP1.65x2.38mm (R3 P0-4)
            bw, bh = 4.3, 3.5
            for i in range(5):
                ly = (i - 2.0) * 0.50
                p_l, p_r = str(i + 1), str(10 - i)
                pads.append(_make_pad(c.ref, p_l, pnet(c.ref, p_l), "smd", "rect", cx, cy, rot, -1.45, ly, 0.85, 0.25, paste=True))
                pads.append(_make_pad(c.ref, p_r, pnet(c.ref, p_r), "smd", "rect", cx, cy, rot, +1.45, ly, 0.85, 0.25, paste=True))
            pads.append(_make_pad(c.ref, "11", pnet(c.ref, "11"), "smd", "rect", cx, cy, rot, 0.0, 0.0, 1.65, 2.38, paste=False, solid_zone=True))
            for sx_s in (-0.41, +0.41):
                for sy_s in (-0.595, +0.595):
                    seg_paste.append((sx_s, sy_s, 0.67, 0.96))

        elif c.ref in ("U21", "U22"):
            # Official KiCad 8 IPC-7351B MSOP-10 / VSSOP-10_3x3mm_P0.5mm (x=±2.10, 1.50x0.30, 5.70mm span!)
            bw, bh = 6.2, 3.5
            for i in range(5):
                ly = (i - 2.0) * 0.50
                p_l, p_r = str(i + 1), str(10 - i)
                pads.append(_make_pad(c.ref, p_l, pnet(c.ref, p_l), "smd", "rect", cx, cy, rot, -2.10, ly, 1.50, 0.30, paste=True))
                pads.append(_make_pad(c.ref, p_r, pnet(c.ref, p_r), "smd", "rect", cx, cy, rot, +2.10, ly, 1.50, 0.30, paste=True))

        elif c.ref == "U24":
            bw, bh = 3.4, 3.0
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -1.10, -0.95, 0.95, 0.55))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, -1.10,  0.00, 0.95, 0.55))
            pads.append(_make_pad(c.ref, "3", pnet(c.ref, "3"), "smd", "rect", cx, cy, rot, -1.10, +0.95, 0.95, 0.55))
            pads.append(_make_pad(c.ref, "4", pnet(c.ref, "4"), "smd", "rect", cx, cy, rot, +1.10, +0.95, 0.95, 0.55))
            pads.append(_make_pad(c.ref, "5", pnet(c.ref, "5"), "smd", "rect", cx, cy, rot, +1.10, -0.95, 0.95, 0.55))

        elif c.ref == "U23":
            bw, bh = 14.2, 11.4
            pads.append(_make_pad(c.ref, "32", "GND", "smd", "rect", cx, cy, rot, 0.0, 0.0, 2.20, 2.20, paste=False, solid_zone=True))
            for i in range(16):
                pn = str(i + 1)
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, -6.40 + i * 0.80, -3.20, 0.30, 0.65, paste=False))
            for j in range(6):
                pn = str(17 + j)
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, +6.80, -5.60 + j * 0.80, 0.65, 0.30, paste=False))
            for j in range(5):
                pn = str(23 + j)
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, -5.20, -2.40 + j * 1.20, 0.70, 0.35, paste=False))
            pads.append(_make_pad(c.ref, "28", pnet(c.ref, "28"), "smd", "rect", cx, cy, rot, -RF_DIFF_PITCH / 2.0, +2.40, RF_DIFF_W, 0.60, paste=False))
            pads.append(_make_pad(c.ref, "29", pnet(c.ref, "29"), "smd", "rect", cx, cy, rot, +RF_DIFF_PITCH / 2.0, +2.40, RF_DIFF_W, 0.60, paste=False))
            pads.append(_make_pad(c.ref, "30", pnet(c.ref, "30"), "smd", "rect", cx, cy, rot, +2.40, 1.00 - RF_DIFF_PITCH / 2.0, 0.60, RF_DIFF_W, paste=False))
            pads.append(_make_pad(c.ref, "31", pnet(c.ref, "31"), "smd", "rect", cx, cy, rot, +2.40, 1.00 + RF_DIFF_PITCH / 2.0, 0.60, RF_DIFF_W, paste=False))

        elif c.ref in ("J21", "J22", "J23", "J24", "J25", "J26"):
            bw, bh = 2.6, 5.2
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, 0.25, 0.0, 0.40, 0.30, edge_launch=True, paste=False))
            pads.append(_make_pad(c.ref, "2", "GND", "smd", "rect", cx, cy, rot, 1.10, -1.65, 2.00, 1.60, edge_launch=True, paste=False))
            pads.append(_make_pad(c.ref, "3", "GND", "smd", "rect", cx, cy, rot, 1.10, +1.65, 2.00, 1.60, edge_launch=True, paste=False))

        elif c.ref.startswith("TP"):
            bw, bh = 1.8, 1.8
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "circle", cx, cy, rot, 0.0, 0.0, 1.20, 1.20, paste=False))

        elif c.ref.startswith("MH"):
            bw, bh = 6.5, 6.5
            pads.append(_make_pad(c.ref, "", "", "np_thru_hole", "circle", cx, cy, rot, 0.0, 0.0, 3.20, 3.20, drill=3.20, paste=False))

        elif c.ref in ("C26", "C27", "C28", "C29"):
            bw, bh = 1.65, 0.85
            if c.ref in ("C28", "C29"):
                pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, +0.475, 0.0, 0.50, 0.55))
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, -0.475, 0.0, 0.50, 0.55))
            else:
                pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -0.475, 0.0, 0.50, 0.55))
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +0.475, 0.0, 0.50, 0.55))

        elif c.ref.startswith("C") and "0402" in c.footprint:
            bw, bh = 1.65, 0.85
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, +0.475, 0.0, 0.50, 0.55))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, -0.475, 0.0, 0.50, 0.55))

        elif c.ref.startswith("C") and "0201" in c.footprint:
            bw, bh = 1.10, 0.65
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -0.28, 0.0, 0.28, 0.32))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +0.28, 0.0, 0.28, 0.32))

        elif c.ref.startswith("C") and "0603" in c.footprint:
            bw, bh = 2.4, 1.1
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -0.80, 0.0, 0.75, 0.85))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +0.80, 0.0, 0.75, 0.85))

        elif c.ref.startswith("C") and "0805" in c.footprint:
            bw, bh = 2.8, 1.5
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -0.95, 0.0, 0.90, 1.25))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +0.95, 0.0, 0.90, 1.25))

        elif c.ref.startswith("R") and "0402" in c.footprint:
            bw, bh = 1.65, 0.85
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -0.475, 0.0, 0.50, 0.55))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +0.475, 0.0, 0.50, 0.55))

        elif c.ref == "R26":
            bw, bh = 3.8, 1.8
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -1.50, 0.0, 0.95, 1.60, paste_ratio=-0.10))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +1.50, 0.0, 0.95, 1.60, paste_ratio=-0.10))

        else:
            bw, bh = 2.4, 1.1
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -0.80, 0.0, 0.75, 0.85))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +0.80, 0.0, 0.75, 0.85))

        fps.append(FootprintObj(
            ref=c.ref, value=c.value, mpn=c.mpn, fp_name=c.footprint,
            cx=cx, cy=cy, rot=rot, height_mm=h_mm, body_w=bw, body_h=bh,
            pads=pads, side="F.Cu", board_only=False, segmented_paste=seg_paste,
        ))

    for fref, fside, fx, fy in FIDUCIAL_SPECS:
        fpad = _make_pad(fref, "1", "", "smd", "circle", fx, fy, 0.0, 0.0, 0.0, 1.00, 1.00, paste=False, side=fside, mask_margin=0.50)
        fps.append(FootprintObj(
            ref=fref, value="FID_1MM_M2MM", mpn="PCB-FID-1MM",
            fp_name="Fiducial:Fiducial_1mm_Mask2mm",
            cx=fx, cy=fy, rot=0.0, height_mm=0.0, body_w=3.0, body_h=3.0,
            pads=[fpad], side=fside, board_only=True, ref_silk_visible=False,
        ))

    return fps, net_ids


def _poly_len(pts: List[Tuple[float, float]]) -> float:
    return sum(math.hypot(x2 - x1, y2 - y1) for (x1, y1), (x2, y2) in zip(pts, pts[1:]))


def _add_polyline(segs: List[SegObj], net: str, layer: str, pts: List[Tuple[float, float]],
                  width: float, tag: str = "") -> float:
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        if math.hypot(x2 - x1, y2 - y1) > 1e-6:
            segs.append(SegObj(net, layer, round(x1, 4), round(y1, 4), round(x2, 4), round(y2, 4), width, tag))
    return _poly_len(pts)


def route_all_nets(fps: List[FootprintObj]) -> Tuple[List[SegObj], List[ViaObj], List[AntipadObj], Dict[str, float]]:
    """Route all 63 nets with 0 shorts, 0 airwires, exact RF match, L2 antipads & post-optimization."""
    segs: List[SegObj] = []
    vias: List[ViaObj] = []
    antipads: List[AntipadObj] = []

    pad_lookup: Dict[Tuple[str, str], PadObj] = {}
    pads_by_net: Dict[str, List[PadObj]] = defaultdict(list)
    for fp in fps:
        for p in fp.pads:
            if p.num:
                pad_lookup[(fp.ref, p.num)] = p
            if p.net:
                pads_by_net[p.net].append(p)

    mh_fps = [fp for fp in fps if fp.ref.startswith("MH")]
    fid_fps = [fp for fp in fps if fp.ref.startswith("FID")]

    # 1. Exact L2 (In1.Cu) RF Antipad Cutouts (10x from PCB-SIM-3 openEMS)
    for cref in ("C26", "C27"):
        fp = next(f for f in fps if f.ref == cref)
        antipads.append(AntipadObj(f"AP_L2_{cref}", cref, fp.cx, fp.cy, DC_ANTIPAD_W, DC_ANTIPAD_L))
    for cref in ("C28", "C29"):
        fp = next(f for f in fps if f.ref == cref)
        antipads.append(AntipadObj(f"AP_L2_{cref}", cref, fp.cx, fp.cy, DC_ANTIPAD_L, DC_ANTIPAD_W))
    for jref, cx, cy, wx, wy in [
        ("J21", 42.0, 65.0 - K_ANTIPAD_L / 2.0, K_ANTIPAD_W, K_ANTIPAD_L),
        ("J22", 54.0, 65.0 - K_ANTIPAD_L / 2.0, K_ANTIPAD_W, K_ANTIPAD_L),
        ("J23", 75.0 - K_ANTIPAD_L / 2.0, 33.0, K_ANTIPAD_L, K_ANTIPAD_W),
        ("J24", 75.0 - K_ANTIPAD_L / 2.0, 45.0, K_ANTIPAD_L, K_ANTIPAD_W),
        ("J25", K_ANTIPAD_L / 2.0, 43.0, K_ANTIPAD_L, K_ANTIPAD_W),
        ("J26", K_ANTIPAD_L / 2.0, 57.0, K_ANTIPAD_L, K_ANTIPAD_W),
    ]:
        antipads.append(AntipadObj(f"AP_L2_{jref}", jref, cx, cy, wx, wy))

    # 2. High-Speed 100 Ohm Diff RF Pairs & 20.00 mm 50 Ohm Thru Cal (F.Cu)
    p_txp_die, p_txn_die = pad_lookup[("U23", "28")], pad_lookup[("U23", "29")]
    p_c26_1, p_c26_2 = pad_lookup[("C26", "1")], pad_lookup[("C26", "2")]
    p_c27_1, p_c27_2 = pad_lookup[("C27", "1")], pad_lookup[("C27", "2")]
    p_j21, p_j22 = pad_lookup[("J21", "1")], pad_lookup[("J22", "1")]

    dx_tx = abs(p_txp_die.gx - p_c26_1.gx)
    y_tx_split = 46.0
    l_txp_1 = _add_polyline(segs, "PAD_TXP", "F.Cu", [
        (p_txp_die.gx, p_txp_die.gy), (p_txp_die.gx, y_tx_split),
        (p_c26_1.gx, y_tx_split + dx_tx), (p_c26_1.gx, p_c26_1.gy),
    ], RF_DIFF_W, "rf_txp")
    l_txn_1 = _add_polyline(segs, "PAD_TXN", "F.Cu", [
        (p_txn_die.gx, p_txn_die.gy), (p_txn_die.gx, y_tx_split),
        (p_c27_1.gx, y_tx_split + dx_tx), (p_c27_1.gx, p_c27_1.gy),
    ], RF_DIFF_W, "rf_txn")
    l_txp_2 = _add_polyline(segs, "S3_TX_K_P", "F.Cu", [(p_c26_2.gx, p_c26_2.gy), (p_j21.gx, p_j21.gy)], RF_SE_W, "rf_txp_k")
    l_txn_2 = _add_polyline(segs, "S3_TX_K_N", "F.Cu", [(p_c27_2.gx, p_c27_2.gy), (p_j22.gx, p_j22.gy)], RF_SE_W, "rf_txn_k")

    p_rxp_die, p_rxn_die = pad_lookup[("U23", "30")], pad_lookup[("U23", "31")]
    p_c28_2, p_c28_1 = pad_lookup[("C28", "2")], pad_lookup[("C28", "1")]
    p_c29_2, p_c29_1 = pad_lookup[("C29", "2")], pad_lookup[("C29", "1")]
    p_j23, p_j24 = pad_lookup[("J23", "1")], pad_lookup[("J24", "1")]

    dy_rx = abs(p_rxp_die.gy - p_c28_2.gy)
    x_rx_split = 56.0
    l_rxp_1 = _add_polyline(segs, "PAD_RXP", "F.Cu", [
        (p_rxp_die.gx, p_rxp_die.gy), (x_rx_split, p_rxp_die.gy),
        (x_rx_split + dy_rx, p_c28_2.gy), (p_c28_2.gx, p_c28_2.gy),
    ], RF_DIFF_W, "rf_rxp")
    l_rxn_1 = _add_polyline(segs, "PAD_RXN", "F.Cu", [
        (p_rxn_die.gx, p_rxn_die.gy), (x_rx_split, p_rxn_die.gy),
        (x_rx_split + dy_rx, p_c29_2.gy), (p_c29_2.gx, p_c29_2.gy),
    ], RF_DIFF_W, "rf_rxn")
    l_rxp_2 = _add_polyline(segs, "S3_RX_K_P", "F.Cu", [(p_c28_1.gx, p_c28_1.gy), (p_j23.gx, p_j23.gy)], RF_SE_W, "rf_rxp_k")
    l_rxn_2 = _add_polyline(segs, "S3_RX_K_N", "F.Cu", [(p_c29_1.gx, p_c29_1.gy), (p_j24.gx, p_j24.gy)], RF_SE_W, "rf_rxn_k")

    p_j25, p_j26 = pad_lookup[("J25", "1")], pad_lookup[("J26", "1")]
    m_cal = 1.50
    x_cal_mid = round(0.25 + m_cal + 0.5 * (20.0 - 11.0 - 2.0 * m_cal * math.sqrt(2.0)), 4)
    l_cal_thru = _add_polyline(segs, "PCB_K_THRU", "F.Cu", [
        (p_j25.gx, p_j25.gy), (x_cal_mid - m_cal, p_j25.gy),
        (x_cal_mid, p_j25.gy + m_cal), (x_cal_mid, p_j26.gy - m_cal),
        (x_cal_mid - m_cal, p_j26.gy), (p_j26.gx, p_j26.gy),
    ], RF_SE_W, "rf_cal_thru")

    rf_lengths = {
        "TXP_total_mm": round(l_txp_1 + l_txp_2, 4),
        "TXN_total_mm": round(l_txn_1 + l_txn_2, 4),
        "TX_delta_mm": round(abs((l_txp_1 + l_txp_2) - (l_txn_1 + l_txn_2)), 4),
        "RXP_total_mm": round(l_rxp_1 + l_rxp_2, 4),
        "RXN_total_mm": round(l_rxn_1 + l_rxn_2, 4),
        "RX_delta_mm": round(abs((l_rxp_1 + l_rxp_2) - (l_rxn_1 + l_rxn_2)), 4),
        "CAL_THRU_mm": round(l_cal_thru, 4),
    }

    # 3. RF Coplanar GND Stitching Via Fences + U23 & U20 Thermal VIP Arrays
    for dx_v in (-0.70, 0.0, +0.70):
        for dy_v in (-0.70, 0.0, +0.70):
            vias.append(ViaObj("GND", round(U23_CX + dx_v, 4), round(U23_CY + dy_v, 4), tag="u23_therm"))
    u20_fp = next(f for f in fps if f.ref == "U20")
    for dx_v in (-0.40, +0.40):
        for dy_v in (-0.60, +0.60):
            vias.append(ViaObj("GND", round(u20_fp.cx + dx_v, 4), round(u20_fp.cy + dy_v, 4), tag="u20_therm"))

    for yv in [41.8, 43.4, 45.0]:
        for xv in (U23_CX - 1.25, U23_CX + 1.25):
            vias.append(ViaObj("GND", round(xv, 4), yv, tag="rf_fence_tx"))
    for xk in (42.0, 54.0):
        for yv in [57.6, 59.4, 61.2]:
            for sgn in (-1, 1):
                vias.append(ViaObj("GND", round(xk + sgn * 0.90, 4), yv, tag="rf_fence_tx_k"))
    for xv in [53.6, 55.2]:
        vias.append(ViaObj("GND", xv, round(39.0 - 1.25, 4), tag="rf_fence_rx"))
    for xv in [52.0, 53.6, 55.2]:
        vias.append(ViaObj("GND", xv, round(39.0 + 1.25, 4), tag="rf_fence_rx"))
    for yk in (33.0, 45.0):
        for xv in [67.6, 69.4, 71.2]:
            for sgn in (-1, 1):
                vias.append(ViaObj("GND", xv, round(yk + sgn * 0.90, 4), tag="rf_fence_rx_k"))
    for yv in [46.6, 49.0, 51.4, 53.6]:
        vias.append(ViaObj("GND", round(x_cal_mid - 0.95, 4), yv, tag="rf_fence_cal"))
        vias.append(ViaObj("GND", round(x_cal_mid + 0.95, 4), yv, tag="rf_fence_cal"))

    # 3b. Direct Low-Inductance F.Cu PDN Bank Buses (PCB-SIM-2 + "[]8" Dual GND Vias)
    PDN_BANKS = [
        ("PAD_VDPWR_S1", "SNUB_VDPWR_S1", 34.4, "C31", "C32", "C21", "C33", "R31", "C34", "TP20"),
        ("PAD_VAPWR_S2", "SNUB_VAPWR_S2", 38.4, "C35", "C36", "C23", "C37", "R32", "C38", "TP21"),
        ("PAD_VCC_S3",   "SNUB_VCC_S3",   45.4, "C39", "C40", "C25", "C41", "R33", "C42", "TP22"),
    ]
    bank_handled_pads: Set[Tuple[str, str]] = set()
    bank_rail_via: Dict[str, Tuple[float, float]] = {}
    bank_snub_nets: Set[str] = set()
    for rail_net, snub_net, y_rail, c10u, c1u, c100n, c10n, r_snub, c_snub, tp_ref in PDN_BANKS:
        y_gnd = round(y_rail + 2.0, 4)
        y_snub = round(y_rail + 0.95, 4)
        y_gnd_snub = round(y_rail + 0.8, 4)
        p_tp = pad_lookup[(tp_ref, "1")]
        segs.append(SegObj(rail_net, "F.Cu", p_tp.gx, y_rail, 40.4, y_rail, PWR_TRACE_W, "pdn_rail_bus"))
        vias.append(ViaObj(rail_net, 40.4, y_rail, tag=f"pdn_via_{rail_net}"))
        bank_rail_via[rail_net] = (40.4, y_rail)
        bank_handled_pads.add((tp_ref, "1"))
        segs.append(SegObj(snub_net, "F.Cu", 30.275, y_snub, 32.0, y_snub, PWR_TRACE_W, "pdn_snub"))
        bank_snub_nets.add(snub_net)
        segs.append(SegObj("GND", "F.Cu", 29.325, y_snub, 28.0, y_gnd_snub, SIG_TRACE_W, "pdn_gnd"))
        vias.append(ViaObj("GND", 28.0, y_gnd_snub, tag=f"pdn_gnd_{c_snub}"))
        segs.append(SegObj("GND", "F.Cu", 34.4, y_gnd, 39.8, y_gnd, PWR_TRACE_W, "pdn_gnd_bus"))
        segs.append(SegObj("GND", "F.Cu", 36.8, y_snub, 36.8, y_gnd, SIG_TRACE_W, "pdn_gnd"))
        segs.append(SegObj("GND", "F.Cu", 38.4, y_snub, 38.4, y_gnd, SIG_TRACE_W, "pdn_gnd"))
        segs.append(SegObj("GND", "F.Cu", 39.8, round(y_rail + 0.56, 4), 39.8, y_gnd, SIG_TRACE_W, "pdn_gnd"))
        vias.append(ViaObj("GND", 36.8, y_gnd, tag=f"pdn_gnd8a_{c10u}"))
        vias.append(ViaObj("GND", 37.6, y_gnd, tag=f"pdn_gnd8b_{c10u}"))
        for ref in (c10u, c1u, c100n, c10n, r_snub, c_snub):
            bank_handled_pads.add((ref, "1"))
            bank_handled_pads.add((ref, "2"))

    # 4. Obstacle Checks & Direct Low-Inductance Local F.Cu Ties
    th_pads = [p for fp in fps for p in fp.pads if p.kind == "thru_hole"]
    smd_pads = [p for fp in fps for p in fp.pads if p.kind == "smd" and p.layers == ("F.Cu",)]

    def _g4(val: float) -> float:
        return round(round(val / 0.40) * 0.40, 4)

    def _in_silk_reserved(vx: float, vy: float) -> bool:
        return (
            (7.5 <= vx <= 35.5 and 52.8 <= vy <= 57.6)
            or (39.0 <= vx <= 66.0 and 26.6 <= vy <= 28.6)
            or (28.8 <= vx <= 39.0 and vy >= 61.8)
        )

    def _clear_of_all_obstacles(vx: float, vy: float, net: str, own_pad: Optional[PadObj] = None) -> bool:
        if vx < 0.70 or vx > BOARD_W - 0.70 or vy < 0.70 or vy > BOARD_H - 0.70:
            return False
        vr = VIA_DIA / 2.0
        if own_pad is not None and own_pad.kind == "smd" and _pad_circle_clear(own_pad, vx, vy, vr) < 0.14:
            return False
        for mh in mh_fps:
            if math.hypot(vx - mh.cx, vy - mh.cy) < (3.25 + vr + 0.15):
                return False
        for fid in fid_fps:
            if math.hypot(vx - fid.cx, vy - fid.cy) < (1.50 + vr + 0.15):
                return False
        for v in vias:
            min_d = (vr + v.dia / 2.0 + 0.18) if v.net != net else (vr + v.dia / 2.0 + 0.05)
            if math.hypot(vx - v.x, vy - v.y) < min_d:
                return False
        for tp in th_pads:
            if tp.net != net and math.hypot(vx - tp.gx, vy - tp.gy) < (vr + max(tp.sx, tp.sy) / 2.0 + 0.18):
                return False
        for sp in smd_pads:
            if sp.net != net:
                if _pad_circle_clear(sp, vx, vy, vr) < 0.18:
                    return False
            else:
                allowed = (sp.ref == "U20" and sp.num == "11") or (sp.ref == "U23" and sp.num == "32") or (sp.ref in ("J21", "J22", "J23", "J24", "J25", "J26") and sp.num in ("2", "3"))
                if not allowed and _pad_circle_clear(sp, vx, vy, vr) < 0.12:
                    return False
        for sg in segs:
            if sg.layer == "F.Cu" and sg.net != net and _pt_seg_dist(vx, vy, sg.x1, sg.y1, sg.x2, sg.y2) < (vr + sg.width / 2.0 + 0.20):
                return False
        for ap in antipads:
            if abs(vx - ap.cx) < (ap.wx / 2.0 + vr + 0.15) and abs(vy - ap.cy) < (ap.wy / 2.0 + vr + 0.15):
                return False
        return True

    def _fcu_seg_clear(net: str, x1: float, y1: float, x2: float, y2: float, w: float) -> bool:
        hw = w / 2.0
        if min(x1, x2) < 0.6 or max(x1, x2) > BOARD_W - 0.6 or min(y1, y2) < 0.6 or max(y1, y2) > BOARD_H - 0.6:
            return False
        for mh in mh_fps:
            if _pt_seg_dist(mh.cx, mh.cy, x1, y1, x2, y2) < (3.25 + hw + 0.15):
                return False
        for fid in fid_fps:
            if fid.side == "F.Cu" and _pt_seg_dist(fid.cx, fid.cy, x1, y1, x2, y2) < (1.50 + hw + 0.15):
                return False
        for sg in segs:
            if sg.layer == "F.Cu" and sg.net != net and _seg_seg_dist(x1, y1, x2, y2, sg.x1, sg.y1, sg.x2, sg.y2) < (hw + sg.width / 2.0 + 0.16):
                return False
        for v in vias:
            if v.net != net and _pt_seg_dist(v.x, v.y, x1, y1, x2, y2) < (hw + v.dia / 2.0 + 0.16):
                return False
        for tp in th_pads:
            if tp.net != net and _pt_seg_dist(tp.gx, tp.gy, x1, y1, x2, y2) < (hw + max(tp.sx, tp.sy) / 2.0 + 0.16):
                return False
        for sp in smd_pads:
            if sp.net != net and _seg_rect_dist(x1, y1, x2, y2, sp.gx, sp.gy, sp.sx, sp.sy) < (hw + 0.16):
                return False
        return True

    # "[]8" Side-by-side dual GND vias on U20 bulk input cap C43 & output bulk cap C20
    for cref in ("C43", "C20"):
        gp = pad_lookup[(cref, "2")]
        vx_g, vy_a, vy_b = round(gp.gx + 0.85, 4), round(gp.gy - 0.40, 4), round(gp.gy + 0.40, 4)
        if _clear_of_all_obstacles(vx_g, vy_a, "GND", gp) and _clear_of_all_obstacles(vx_g, vy_b, "GND", gp):
            segs.append(SegObj("GND", "F.Cu", gp.gx, gp.gy, vx_g, vy_a, PWR_TRACE_W, f"gnd8_{cref}"))
            segs.append(SegObj("GND", "F.Cu", gp.gx, gp.gy, vx_g, vy_b, PWR_TRACE_W, f"gnd8_{cref}"))
            vias.append(ViaObj("GND", vx_g, vy_a, tag=f"gnd8a_{cref}"))
            vias.append(ViaObj("GND", vx_g, vy_b, tag=f"gnd8b_{cref}"))
            bank_handled_pads.add((cref, "2"))

    def _try_fcu_route(p1: PadObj, p2: PadObj, w: float) -> Optional[List[Tuple[float, float]]]:
        net = p1.net
        mx, my = round((p1.gx + p2.gx) / 2.0, 3), round((p1.gy + p2.gy) / 2.0, 3)
        cands = [
            [(p1.gx, p1.gy), (p2.gx, p2.gy)],
            [(p1.gx, p1.gy), (p2.gx, p1.gy), (p2.gx, p2.gy)],
            [(p1.gx, p1.gy), (p1.gx, p2.gy), (p2.gx, p2.gy)],
            [(p1.gx, p1.gy), (mx, p1.gy), (mx, p2.gy), (p2.gx, p2.gy)],
            [(p1.gx, p1.gy), (p1.gx, my), (p2.gx, my), (p2.gx, p2.gy)],
        ]
        for poly in cands:
            if all(_fcu_seg_clear(net, ax, ay, bx, by, w) for (ax, ay), (bx, by) in zip(poly, poly[1:])):
                return poly
        return None

    fcu_merged_into: Dict[Tuple[str, str], Tuple[str, str]] = {}
    local_fcu_pairs = [
        # Adjacent same-net IC/dock ties (Note: U21.8 VBUS is now VCC_S3_LDO, NOT tied to U21.9 INM!)
        ("J20", "1",  "J20", "2",  PWR_TRACE_W),
        ("U20", "1",  "U20", "2",  0.16),
        ("U20", "10", "U20", "9",  0.16),
        ("U20", "11", "U20", "8",  0.20),
        ("U22", "3",  "U22", "4",  0.16),
        # North & South-of-J20 Test Points tapped directly to right-handed J20 rows on F.Cu!
        ("J20", "2",  "TP30", "1", SIG_TRACE_W),
        ("J20", "4",  "TP31", "1", SIG_TRACE_W),
        ("J20", "6",  "TPG1", "1", SIG_TRACE_W),
        ("J20", "18", "TP29", "1", SIG_TRACE_W),
        ("TP29", "1", "R38", "1",  SIG_TRACE_W),
        ("J20", "9",  "TP26", "1", SIG_TRACE_W),
        ("J20", "17", "TP25", "1", SIG_TRACE_W),
        ("J20", "21", "TP27", "1", SIG_TRACE_W),
        ("J20", "29", "TP24", "1", SIG_TRACE_W),
        ("TP24", "1", "R22", "2",  SIG_TRACE_W),
        ("R22", "1",  "JP28", "1", SIG_TRACE_W),
        ("J20", "39", "TP28", "1", SIG_TRACE_W),
        # Local power & decap F.Cu ties
        ("C43", "1",  "C44", "1",  PWR_TRACE_W),
        ("C43", "1",  "J20", "1",  PWR_TRACE_W),
        ("C44", "1",  "U20", "1",  PWR_TRACE_W),
        ("C20", "1",  "U20", "10", PWR_TRACE_W),
        ("C20", "1",  "R34", "1",  PWR_TRACE_W),
        ("U21", "6",  "C49", "1",  0.16),
        ("J20", "7",  "JP25", "1", PWR_TRACE_W),
        ("J20", "5",  "JP23", "1", PWR_TRACE_W),
        ("JP23", "1", "JP24", "1", PWR_TRACE_W),
        ("JP28", "1", "JP29", "1", PWR_TRACE_W),
        ("JP29", "1", "JP30", "1", PWR_TRACE_W),
        ("JP28", "2", "R28", "1",  SIG_TRACE_W),
        ("JP29", "2", "R29", "1",  SIG_TRACE_W),
        ("JP30", "2", "R30", "1",  SIG_TRACE_W),
        # Site 2 & Site 3 digital decap + TP local F.Cu ties (<=10mm from U23:24/26!)
        ("C52", "1",  "C22", "1",  PWR_TRACE_W),
        ("TP32", "1", "C52", "1",  SIG_TRACE_W),
        ("C52", "2",  "C22", "2",  SIG_TRACE_W),
        ("C53", "1",  "C24", "1",  PWR_TRACE_W),
        ("TP23", "1", "C53", "1",  SIG_TRACE_W),
        ("C53", "2",  "C24", "2",  SIG_TRACE_W),
        # Shared GND buses on adjacent low-speed pull-downs & caps
        ("R28", "2",  "R29", "2",  SIG_TRACE_W),
        ("R29", "2",  "R30", "2",  SIG_TRACE_W),
        ("R20", "2",  "R39", "2",  SIG_TRACE_W),
        ("R39", "2",  "R35", "2",  SIG_TRACE_W),
        ("R35", "2",  "C45", "2",  SIG_TRACE_W),
        ("R23", "2",  "R25", "2",  SIG_TRACE_W),
        ("R37", "2",  "C49", "2",  SIG_TRACE_W),
        ("C50", "2",  "C30", "2",  SIG_TRACE_W),
        ("U24", "3",  "C46", "2",  SIG_TRACE_W),
        ("C46", "2",  "R21", "2",  SIG_TRACE_W),
        ("C44", "2",  "C43", "2",  SIG_TRACE_W),
        ("C51", "2",  "C48", "2",  SIG_TRACE_W),
        ("C47", "2",  "U22", "6",  SIG_TRACE_W),
        # Local power/resistor/IC pairs
        ("R34", "2",  "R35", "1",  SIG_TRACE_W),
        ("R26", "1",  "R27", "1",  PWR_TRACE_W),
        ("R34", "1",  "R26", "1",  PWR_TRACE_W),
        ("R24", "2",  "R25", "1",  SIG_TRACE_W),
        ("JP21", "1", "R23", "1",  SIG_TRACE_W),
        ("JP21", "3", "R24", "1",  SIG_TRACE_W),
        ("JP22", "1", "R26", "2",  PWR_TRACE_W),
        ("JP22", "2", "R27", "2",  SIG_TRACE_W),
        ("U24", "1",  "R21", "1",  SIG_TRACE_W),
        ("U24", "5",  "C46", "1",  SIG_TRACE_W),
        ("U24", "4",  "R39", "1",  SIG_TRACE_W),
        ("JP20", "2", "U24", "1",  SIG_TRACE_W),
        ("C49", "1",  "R36", "2",  SIG_TRACE_W),
        ("U20", "5",  "R20", "1",  0.16),
        ("U20", "6",  "R34", "2",  0.16),
        ("U22", "5",  "C47", "1",  0.16),
        ("U22", "1",  "C48", "1",  0.16),
        ("U21", "1",  "R36", "1",  0.16),
        ("U23", "23", "C33", "1",  PWR_TRACE_W),
        ("U23", "25", "C37", "1",  PWR_TRACE_W),
        ("U23", "27", "C41", "1",  PWR_TRACE_W),
    ]
    for ra, pa, rb, pb, w in local_fcu_pairs:
        p1, p2 = pad_lookup[(ra, pa)], pad_lookup[(rb, pb)]
        assert p1.net == p2.net and p1.net != "", f"Local F.Cu net mismatch: {ra}:{pa} vs {rb}:{pb}"
        net = p1.net
        poly = _try_fcu_route(p1, p2, w)
        if poly is not None:
            _add_polyline(segs, net, "F.Cu", poly, w, f"loc_{ra}_{rb}")
            if net == "GND":
                if p1.kind == "thru_hole" or (ra, pa) in bank_handled_pads:
                    bank_handled_pads.add((rb, pb))
                elif p2.kind == "thru_hole" or (rb, pb) in bank_handled_pads:
                    bank_handled_pads.add((ra, pa))
                else:
                    bank_handled_pads.add((rb, pb))
            else:
                if (rb, pb) in bank_handled_pads or p2.kind == "thru_hole":
                    fcu_merged_into[(ra, pa)] = (rb, pb)
                else:
                    fcu_merged_into[(rb, pb)] = (ra, pa)

    p_jp24_1, p_jp26_1 = pad_lookup[("JP24", "1")], pad_lookup[("JP26", "1")]
    hop_poly = [(p_jp24_1.gx, p_jp24_1.gy), (p_jp24_1.gx, 15.0), (p_jp26_1.gx, 15.0), (p_jp26_1.gx, p_jp26_1.gy)]
    if all(_fcu_seg_clear("VDPWR_DUT", ax, ay, bx, by, PWR_TRACE_W) for (ax, ay), (bx, by) in zip(hop_poly, hop_poly[1:])):
        _add_polyline(segs, "VDPWR_DUT", "F.Cu", hop_poly, PWR_TRACE_W, "loc_JP24_JP26")
        fcu_merged_into[("JP26", "1")] = ("JP24", "1")

    def _ic_monotone_fanout(p: PadObj, fp_ic: FootprintObj) -> Tuple[float, float]:
        """Monotone non-crossing fanout tailored to IPC-7351B U20 (DFN) & U21/U22 (VSSOP/MSOP)."""
        pn = int(p.num)
        sgn_x = -1.0 if p.gx < fp_ic.cx else +1.0
        row = (pn - 1) if pn <= 5 else (10 - pn)
        vy = _g4(fp_ic.cy + (row - 2.0) * 0.80)
        # Account for wider 1.50 mm pads on U21/U22 (x=±2.10, outer edge ±2.85) vs U20 (x=±1.45, edge ±1.875)
        if fp_ic.ref in ("U21", "U22"):
            d_near, d_far = 1.60, 2.80
        else:
            d_near, d_far = 1.35, 2.55
        vx = _g4(p.gx + sgn_x * (d_near if row in (0, 2, 4) else d_far))
        segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, 0.16, f"esc_{p.ref}_{p.num}"))
        vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
        return vx, vy

    for gp in pads_by_net["GND"]:
        if gp.kind == "thru_hole" or (gp.ref, gp.num) in bank_handled_pads:
            continue
        if (gp.ref == "U23" and gp.num == "32") or (gp.ref == "U20" and gp.num == "11"):
            continue
        if gp.ref in ("J21", "J22", "J23", "J24", "J25", "J26"):
            vias.append(ViaObj("GND", gp.gx, gp.gy, tag=f"gnd_{gp.ref}_{gp.num}"))
            continue
        if gp.ref == "U23" and gp.num in ("1", "3"):
            vx, vy = gp.gx, 33.6
            segs.append(SegObj("GND", "F.Cu", gp.gx, gp.gy, vx, vy, 0.16, "gnd_esc"))
            vias.append(ViaObj("GND", vx, vy, tag=f"gnd_{gp.ref}_{gp.num}"))
            continue
        if gp.ref in ("U20", "U21", "U22"):
            fp_ic = next(f for f in fps if f.ref == gp.ref)
            _ic_monotone_fanout(gp, fp_ic)
            continue
        d_start = 1.20 if gp.ref.startswith("TP") else 0.95
        placed_g = False
        for d_off in (d_start, d_start + 0.35, d_start + 0.70, d_start + 1.10, d_start + 1.50):
            for vx, vy in [
                (_g4(gp.gx - d_off), _g4(gp.gy)), (_g4(gp.gx + d_off), _g4(gp.gy)),
                (_g4(gp.gx), _g4(gp.gy - d_off)), (_g4(gp.gx), _g4(gp.gy + d_off)),
                (_g4(gp.gx - d_off), _g4(gp.gy - d_off)), (_g4(gp.gx + d_off), _g4(gp.gy + d_off)),
            ]:
                if _clear_of_all_obstacles(vx, vy, "GND", gp) and _fcu_seg_clear("GND", gp.gx, gp.gy, vx, vy, SIG_TRACE_W):
                    segs.append(SegObj("GND", "F.Cu", gp.gx, gp.gy, vx, vy, SIG_TRACE_W, "gnd_esc"))
                    vias.append(ViaObj("GND", vx, vy, tag=f"gnd_{gp.ref}_{gp.num}"))
                    placed_g = True
                    break
            if placed_g:
                break
        if not placed_g:
            raise RuntimeError(f"Could not place GND via for {gp.ref}:{gp.num}")

    pin_access: Dict[Tuple[str, str], Tuple[float, float, bool]] = {}
    non_rf_nets = sorted(n for n in pads_by_net if n not in RF_NETS and n != "GND" and n not in bank_snub_nets)

    def _escape_smd_pad(p: PadObj) -> Tuple[float, float]:
        if p.ref == "U23":
            pn = int(p.num)
            if 1 <= pn <= 16:
                vx, vy = p.gx, (33.6 if (pn - 1) % 2 == 0 else 32.4)
                segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, 0.16, f"esc_{p.ref}_{p.num}"))
                vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                return vx, vy
            if 17 <= pn <= 22:
                vx, vy = (56.0 if (pn - 17) % 2 == 0 else 57.2), p.gy
                segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, 0.16, f"esc_{p.ref}_{p.num}"))
                vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                return vx, vy
            if 23 <= pn <= 27:
                vx, vy = 41.6, p.gy
                segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, PWR_TRACE_W, f"esc_{p.ref}_{p.num}"))
                vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                return vx, vy
        if p.ref in ("U20", "U21", "U22"):
            return _ic_monotone_fanout(p, next(f for f in fps if f.ref == p.ref))
        if p.ref == "C50" and p.num == "1":
            segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, 42.4, 32.4, SIG_TRACE_W, "loc_C50_U23"))
            return 42.4, 32.4
        if p.ref == "C30" and p.num == "1":
            segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, 44.0, 32.4, SIG_TRACE_W, "loc_C30_U23"))
            return 44.0, 32.4

        fp_c = next(f for f in fps if f.ref == p.ref)
        sgn_x = -1.0 if p.gx < fp_c.cx else +1.0
        d_start = 1.20 if p.ref.startswith("TP") else 0.95
        for d_off in (d_start, d_start + 0.35, d_start + 0.70, d_start + 1.10, d_start + 1.50):
            for vx, vy in [
                (_g4(p.gx + sgn_x * d_off), _g4(p.gy)),
                (_g4(p.gx), _g4(p.gy - d_off)),
                (_g4(p.gx), _g4(p.gy + d_off)),
                (_g4(p.gx - sgn_x * d_off), _g4(p.gy)),
                (_g4(p.gx + sgn_x * d_off), _g4(p.gy - d_off)),
                (_g4(p.gx + sgn_x * d_off), _g4(p.gy + d_off)),
            ]:
                if _clear_of_all_obstacles(vx, vy, p.net, p) and _fcu_seg_clear(p.net, p.gx, p.gy, vx, vy, SIG_TRACE_W):
                    segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, SIG_TRACE_W, f"esc_{p.ref}_{p.num}"))
                    vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                    return vx, vy
        raise RuntimeError(f"Failed SMD escape for {p.ref}:{p.num} ({p.net})")

    def _resolve_root(key: Tuple[str, str]) -> Tuple[str, str]:
        seen = set()
        while key in fcu_merged_into and key not in seen:
            seen.add(key)
            key = fcu_merged_into[key]
        return key

    fully_local_nets = {
        net for net in non_rf_nets
        if len({_resolve_root((p.ref, p.num)) for p in pads_by_net[net]}) == 1
    }
    for net in non_rf_nets:
        if net in fully_local_nets:
            continue
        for p in pads_by_net[net]:
            k = (p.ref, p.num)
            if k in fcu_merged_into:
                continue
            if k in bank_handled_pads:
                pin_access[k] = (*bank_rail_via[net], False)
            elif p.kind == "thru_hole":
                pin_access[k] = (p.gx, p.gy, True)
            else:
                pin_access[k] = (*_escape_smd_pad(p), False)
        for p in pads_by_net[net]:
            k = (p.ref, p.num)
            if k in fcu_merged_into:
                pin_access[k] = pin_access[_resolve_root(k)]

    # 5. Conflict-Free 2-Layer (In2.Cu / B.Cu) Direct + Steiner Grid A* PCB Router
    GRID = 0.40
    NX, NY = int(round(BOARD_W / GRID)), int(round(BOARD_H / GRID))
    LAYS = ("In2.Cu", "B.Cu")

    def _seg_clear_on_layer(layer: str, net: str, x1: float, y1: float, x2: float, y2: float, w: float) -> bool:
        hw = w / 2.0
        if min(x1, x2) < 0.6 or max(x1, x2) > BOARD_W - 0.6 or min(y1, y2) < 0.6 or max(y1, y2) > BOARD_H - 0.6:
            return False
        for mh in mh_fps:
            if _pt_seg_dist(mh.cx, mh.cy, x1, y1, x2, y2) < (3.25 + hw + 0.15):
                return False
        for _lbl, mlay, mx, my, _mir in LAYER_MARKERS:
            if mlay == layer and _pt_seg_dist(mx, my, x1, y1, x2, y2) < (1.20 + hw):
                return False
        if layer == "B.Cu":
            for fid in fid_fps:
                if fid.side == "B.Cu" and _pt_seg_dist(fid.cx, fid.cy, x1, y1, x2, y2) < (1.50 + hw + 0.15):
                    return False
        for sg in segs:
            if sg.layer == layer and sg.net != net and _seg_seg_dist(x1, y1, x2, y2, sg.x1, sg.y1, sg.x2, sg.y2) < (hw + sg.width / 2.0 + 0.15):
                return False
        for v in vias:
            if v.net != net and _pt_seg_dist(v.x, v.y, x1, y1, x2, y2) < (hw + v.dia / 2.0 + 0.15):
                return False
        for tp in th_pads:
            if tp.net != net and _pt_seg_dist(tp.gx, tp.gy, x1, y1, x2, y2) < (hw + max(tp.sx, tp.sy) / 2.0 + 0.15):
                return False
        return True

    def _via_clear_all_layers(vx: float, vy: float, net: str) -> bool:
        vr = VIA_DIA / 2.0
        if vx < 0.7 or vx > BOARD_W - 0.7 or vy < 0.7 or vy > BOARD_H - 0.7 or _in_silk_reserved(vx, vy):
            return False
        for mh in mh_fps:
            if math.hypot(vx - mh.cx, vy - mh.cy) < (3.25 + vr + 0.18):
                return False
        for fid in fid_fps:
            if math.hypot(vx - fid.cx, vy - fid.cy) < (1.50 + vr + 0.18):
                return False
        for v in vias:
            if v.net != net and math.hypot(vx - v.x, vy - v.y) < 1.05:
                return False
        for tp in th_pads:
            if tp.net != net and math.hypot(vx - tp.gx, vy - tp.gy) < (vr + max(tp.sx, tp.sy) / 2.0 + 0.55):
                return False
        for sp in smd_pads:
            if _pad_circle_clear(sp, vx, vy, vr) < 0.15:
                return False
        for sg in segs:
            if sg.net != net and _pt_seg_dist(vx, vy, sg.x1, sg.y1, sg.x2, sg.y2) < (vr + sg.width / 2.0 + 0.15):
                return False
        for ap in antipads:
            if abs(vx - ap.cx) < (ap.wx / 2.0 + vr + 0.14) and abs(vy - ap.cy) < (ap.wy / 2.0 + vr + 0.14):
                return False
        return True

    occ_seg: List[Dict[Tuple[int, int], str]] = [{}, {}]
    occ_via: Dict[Tuple[int, int], str] = {}
    fcu_via_blocked: Set[Tuple[int, int]] = set()

    def _mark_circle_occ(target_dict: Dict[Tuple[int, int], str], cx: float, cy: float, r_block: float, net_lbl: str) -> None:
        ix0, ix1 = max(1, int(math.floor((cx - r_block) / GRID))), min(NX - 1, int(math.ceil((cx + r_block) / GRID)))
        iy0, iy1 = max(1, int(math.floor((cy - r_block) / GRID))), min(NY - 1, int(math.ceil((cy + r_block) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if math.hypot(ix * GRID - cx, iy * GRID - cy) < r_block:
                    target_dict[(ix, iy)] = net_lbl if (ix, iy) not in target_dict else "__MULTI__"

    def _mark_seg_occ(li: int, x1: float, y1: float, x2: float, y2: float, tw: float, net: str) -> None:
        rad = tw / 2.0 + 0.30
        ix0, ix1 = max(1, int(math.floor((min(x1, x2) - rad) / GRID))), min(NX - 1, int(math.ceil((max(x1, x2) + rad) / GRID)))
        iy0, iy1 = max(1, int(math.floor((min(y1, y2) - rad) / GRID))), min(NY - 1, int(math.ceil((max(y1, y2) + rad) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if _pt_seg_dist(ix * GRID, iy * GRID, x1, y1, x2, y2) < rad:
                    occ_seg[li][(ix, iy)] = net if (ix, iy) not in occ_seg[li] else "__MULTI__"

    for mh in mh_fps:
        _mark_circle_occ(occ_via, mh.cx, mh.cy, 3.25 + 0.30, "__MH__")
    for fid in fid_fps:
        if fid.side == "B.Cu":
            _mark_circle_occ(occ_seg[1], fid.cx, fid.cy, 1.50 + 0.30, "__FID__")
        ix0, ix1 = max(1, int(math.floor((fid.cx - 2.0) / GRID))), min(NX - 1, int(math.ceil((fid.cx + 2.0) / GRID)))
        iy0, iy1 = max(1, int(math.floor((fid.cy - 2.0) / GRID))), min(NY - 1, int(math.ceil((fid.cy + 2.0) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if math.hypot(ix * GRID - fid.cx, iy * GRID - fid.cy) < 1.95:
                    fcu_via_blocked.add((ix, iy))
    for _lbl, mlay, mx, my, _mir in LAYER_MARKERS:
        if mlay == "In2.Cu":
            _mark_circle_occ(occ_seg[0], mx, my, 1.30, "__LMARK__")
        elif mlay == "B.Cu":
            _mark_circle_occ(occ_seg[1], mx, my, 1.30, "__LMARK__")

    vr_chk = VIA_DIA / 2.0 + 0.16
    for sp in smd_pads:
        ix0, ix1 = max(1, int(math.floor((sp.gx - sp.sx / 2.0 - vr_chk) / GRID))), min(NX - 1, int(math.ceil((sp.gx + sp.sx / 2.0 + vr_chk) / GRID)))
        iy0, iy1 = max(1, int(math.floor((sp.gy - sp.sy / 2.0 - vr_chk) / GRID))), min(NY - 1, int(math.ceil((sp.gy + sp.sy / 2.0 + vr_chk) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if _pad_circle_clear(sp, ix * GRID, iy * GRID, vr_chk) < 0.0:
                    fcu_via_blocked.add((ix, iy))
    for ap in antipads:
        ix0, ix1 = max(1, int(math.floor((ap.cx - ap.wx / 2.0 - vr_chk) / GRID))), min(NX - 1, int(math.ceil((ap.cx + ap.wx / 2.0 + vr_chk) / GRID)))
        iy0, iy1 = max(1, int(math.floor((ap.cy - ap.wy / 2.0 - vr_chk) / GRID))), min(NY - 1, int(math.ceil((ap.cy + ap.wy / 2.0 + vr_chk) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                fcu_via_blocked.add((ix, iy))
    for sg in segs:
        if sg.layer == "F.Cu":
            rad = sg.width / 2.0 + vr_chk
            ix0, ix1 = max(1, int(math.floor((min(sg.x1, sg.x2) - rad) / GRID))), min(NX - 1, int(math.ceil((max(sg.x1, sg.x2) + rad) / GRID)))
            iy0, iy1 = max(1, int(math.floor((min(sg.y1, sg.y2) - rad) / GRID))), min(NY - 1, int(math.ceil((max(sg.y1, sg.y2) + rad) / GRID)))
            for ix in range(ix0, ix1 + 1):
                for iy in range(iy0, iy1 + 1):
                    if _pt_seg_dist(ix * GRID, iy * GRID, sg.x1, sg.y1, sg.x2, sg.y2) < rad:
                        fcu_via_blocked.add((ix, iy))

    for tp in th_pads:
        _mark_circle_occ(occ_via, tp.gx, tp.gy, max(tp.sx, tp.sy) / 2.0 + 0.28, tp.net or "__NC__")
    for v in vias:
        _mark_circle_occ(occ_via, v.x, v.y, v.dia / 2.0 + 0.27, v.net)

    def _snap_pin_to_grid(px: float, py: float, net: str, tw: float, is_th: bool = False) -> Tuple[int, int, int, bool]:
        ix_c = max(2, min(NX - 2, int(round(px / GRID))))
        iy_c = max(2, min(NY - 2, int(round(py / GRID))))
        if math.hypot(ix_c * GRID - px, iy_c * GRID - py) < (0.45 if is_th else 1e-3):
            if occ_via.get((ix_c, iy_c), net) == net and occ_seg[0].get((ix_c, iy_c), net) == net and occ_seg[1].get((ix_c, iy_c), net) == net:
                return ix_c, iy_c, 0, True
        cands = []
        j20_top, j20_bot = (abs(py - 6.73) < 0.25), (abs(py - 9.27) < 0.25)
        for rad in range(0, 7):
            for dx in range(-rad, rad + 1):
                for dy in range(-rad, rad + 1):
                    if max(abs(dx), abs(dy)) != rad:
                        continue
                    ix, iy = ix_c + dx, iy_c + dy
                    if ix < 2 or ix > NX - 2 or iy < 2 or iy > NY - 2 or occ_via.get((ix, iy), net) != net:
                        continue
                    bias = 5.0 if ((j20_top and iy * GRID > py + 0.1) or (j20_bot and iy * GRID < py - 0.1)) else 0.0
                    cands.append((math.hypot(ix * GRID - px, iy * GRID - py) + bias, ix, iy))
        cands.sort()
        for _, ix, iy in cands:
            gx, gy = round(ix * GRID, 4), round(iy * GRID, 4)
            for li in ((1, 0) if (j20_top or j20_bot) else (0, 1)):
                if occ_seg[li].get((ix, iy), net) == net and _seg_clear_on_layer(LAYS[li], net, px, py, gx, gy, tw):
                    if math.hypot(gx - px, gy - py) > 1e-4:
                        segs.append(SegObj(net, LAYS[li], px, py, gx, gy, tw, "pin_snap"))
                    occ_seg[li][(ix, iy)] = net
                    return ix, iy, li, False
        raise RuntimeError(f"Could not snap pin ({px},{py}) of net {net} onto routing grid")

    own_via_grid: Dict[str, Set[Tuple[int, int]]] = defaultdict(set)
    for v in vias:
        own_via_grid[v.net].add((int(round(v.x / GRID)), int(round(v.y / GRID))))
    for tp in th_pads:
        if tp.net:
            ix_t, iy_t = int(round(tp.gx / GRID)), int(round(tp.gy / GRID))
            if math.hypot(ix_t * GRID - tp.gx, iy_t * GRID - tp.gy) < 0.45:
                own_via_grid[tp.net].add((ix_t, iy_t))

    def _astar_connect(net: str, starts: List[Tuple[int, int, int]], targets: Set[Tuple[int, int, int]],
                       tw: float) -> List[Tuple[int, int, int]]:
        tgt_xy = [(t[0], t[1]) for t in targets]
        own_v_set = own_via_grid[net]
        via_clr_cache: Dict[Tuple[int, int], bool] = {}

        def h_fn(ix: int, iy: int) -> float:
            return min(abs(ix - tx) + abs(iy - ty) for tx, ty in tgt_xy)

        pq: List[Tuple[float, float, int, int, int, int]] = []
        best_g: Dict[Tuple[int, int, int, int], float] = {}
        prev: Dict[Tuple[int, int, int, int], Tuple[int, int, int, int]] = {}
        for st in starts:
            k0 = (st[0], st[1], st[2], 0)
            best_g[k0] = 0.0
            heapq.heappush(pq, (h_fn(st[0], st[1]), 0.0, st[0], st[1], st[2], 0))

        while pq:
            _, g_cur, ix, iy, li, ld = heapq.heappop(pq)
            st = (ix, iy, li, ld)
            if (ix, iy, li) in targets:
                path = [(ix, iy, li)]
                cur = st
                while cur in prev:
                    cur = prev[cur]
                    path.append((cur[0], cur[1], cur[2]))
                path.reverse()
                return path
            if g_cur > best_g.get(st, 1e18) + 1e-9:
                continue
            for dx, dy, nd in ((1, 0, 1), (-1, 0, 1), (0, 1, 2), (0, -1, 2)):
                nx, ny = ix + dx, iy + dy
                if nx < 2 or nx > NX - 2 or ny < 2 or ny > NY - 2:
                    continue
                if (nx, ny, li) not in targets:
                    if occ_via.get((nx, ny), net) != net or occ_seg[li].get((nx, ny), net) != net:
                        continue
                pref = (dy == 0) if li == 0 else (dx == 0)
                wrong_pen = 18.0 if (li == 1 and dy == 0 and 12 <= ny <= 27 and 24 <= nx <= 165) else 5.5
                ng = g_cur + (1.0 if pref else wrong_pen) + (6.0 if (ld != 0 and ld != nd) else 0.0)
                nst = (nx, ny, li, nd)
                if ng < best_g.get(nst, 1e18):
                    best_g[nst] = ng
                    prev[nst] = st
                    heapq.heappush(pq, (ng + 1.25 * h_fn(nx, ny), ng, nx, ny, li, nd))
            nli = 1 - li
            has_own_via = (ix, iy) in own_v_set
            can_via = has_own_via
            if not can_via and (ix, iy) not in fcu_via_blocked and occ_via.get((ix, iy), net) == net and occ_seg[nli].get((ix, iy), net) == net:
                cached = via_clr_cache.get((ix, iy))
                if cached is None:
                    cached = _via_clear_all_layers(round(ix * GRID, 4), round(iy * GRID, 4), net)
                    via_clr_cache[(ix, iy)] = cached
                can_via = cached
            if can_via:
                ng = g_cur + (0.5 if has_own_via else 20.0)
                nst = (ix, iy, nli, 0)
                if ng < best_g.get(nst, 1e18):
                    best_g[nst] = ng
                    prev[nst] = st
                    heapq.heappush(pq, (ng + 1.25 * h_fn(ix, iy), ng, ix, iy, nli, 0))
        raise RuntimeError(f"A* router found no DRC-clean path for net {net}")

    def _try_direct_l_route(net: str, sx: int, sy: int, starts: List[Tuple[int, int, int]],
                            targets: Set[Tuple[int, int, int]], tw: float) -> Optional[List[Tuple[int, int, int]]]:
        tx_list = sorted(targets, key=lambda t: abs(t[0] - sx) + abs(t[1] - sy))[:6]

        def _grid_line_ok(x0: int, y0: int, x1: int, y1: int, li: int) -> bool:
            if x0 != x1 and y0 != y1:
                return False
            dx = 0 if x1 == x0 else (1 if x1 > x0 else -1)
            dy = 0 if y1 == y0 else (1 if y1 > y0 else -1)
            cx, cy = x0, y0
            while True:
                if cx < 2 or cx > NX - 2 or cy < 2 or cy > NY - 2:
                    return False
                if (cx, cy) != (x0, y0) and (cx, cy) != (x1, y1):
                    if occ_via.get((cx, cy), net) != net or occ_seg[li].get((cx, cy), net) != net:
                        return False
                if cx == x1 and cy == y1:
                    break
                cx += dx
                cy += dy
            return _seg_clear_on_layer(LAYS[li], net, round(x0 * GRID, 4), round(y0 * GRID, 4), round(x1 * GRID, 4), round(y1 * GRID, 4), tw)

        def _expand_line(x0: int, y0: int, x1: int, y1: int, li: int) -> List[Tuple[int, int, int]]:
            dx = 0 if x1 == x0 else (1 if x1 > x0 else -1)
            dy = 0 if y1 == y0 else (1 if y1 > y0 else -1)
            pts_l = [(x0, y0, li)]
            cx, cy = x0, y0
            while (cx, cy) != (x1, y1):
                cx += dx
                cy += dy
                pts_l.append((cx, cy, li))
            return pts_l

        for tx, ty, tli in tx_list:
            for s_x, s_y, sli in starts:
                if sli != tli:
                    continue
                if (s_x == tx or s_y == ty) and _grid_line_ok(s_x, s_y, tx, ty, sli):
                    return _expand_line(s_x, s_y, tx, ty, sli)
                for mx, my in ((tx, s_y), (s_x, ty)):
                    if occ_via.get((mx, my), net) == net and occ_seg[sli].get((mx, my), net) == net:
                        if _grid_line_ok(s_x, s_y, mx, my, sli) and _grid_line_ok(mx, my, tx, ty, sli):
                            return _expand_line(s_x, s_y, mx, my, sli) + _expand_line(mx, my, tx, ty, sli)[1:]
        for tx, ty, tli in tx_list:
            for s_x, s_y, sli in starts:
                if sli == tli:
                    continue
                mx, my = (tx, s_y) if sli == 0 else (s_x, ty)
                if (mx, my) not in fcu_via_blocked and occ_via.get((mx, my), net) == net and occ_seg[0].get((mx, my), net) == net and occ_seg[1].get((mx, my), net) == net:
                    if _via_clear_all_layers(round(mx * GRID, 4), round(my * GRID, 4), net):
                        if _grid_line_ok(s_x, s_y, mx, my, sli) and _grid_line_ok(mx, my, tx, ty, tli):
                            return _expand_line(s_x, s_y, mx, my, sli) + _expand_line(mx, my, tx, ty, tli)
        return None

    def _try_direct_0via_poly(net: str, x1: float, y1: float, x2: float, y2: float, tw: float) -> Optional[Tuple[int, List[Tuple[float, float]]]]:
        dx, dy = x2 - x1, y2 - y1
        adx, ady = abs(dx), abs(dy)
        lay_order = (1, 0) if ady >= adx else (0, 1)
        cands: List[List[Tuple[float, float]]] = [[(x1, y1), (x2, y2)]]
        if adx > 0.2 and ady > 0.2:
            if ady >= adx:
                s_y = 1.0 if dy > 0 else -1.0
                cands.append([(x1, y1), (round(x1, 2), round(y2 - s_y * adx, 2)), (x2, y2)])
                cands.append([(x1, y1), (round(x2, 2), round(y1 + s_y * adx, 2)), (x2, y2)])
            else:
                s_x = 1.0 if dx > 0 else -1.0
                cands.append([(x1, y1), (round(x2 - s_x * ady, 2), round(y1, 2)), (x2, y2)])
                cands.append([(x1, y1), (round(x1 + s_x * ady, 2), round(y2, 2)), (x2, y2)])
            cands.append([(x1, y1), (round(x2, 2), round(y1, 2)), (x2, y2)])
            cands.append([(x1, y1), (round(x1, 2), round(y2, 2)), (x2, y2)])
        for poly in cands:
            for li in lay_order:
                if all(_seg_clear_on_layer(LAYS[li], net, ax, ay, bx, by, tw) for (ax, ay), (bx, by) in zip(poly, poly[1:])):
                    return li, poly
        return None

    def _net_span(n: str) -> float:
        pts = list(dict.fromkeys(pin_access[(p.ref, p.num)] for p in pads_by_net[n]))
        return (max(t[0] for t in pts) - min(t[0] for t in pts)) + (max(t[1] for t in pts) - min(t[1] for t in pts))

    for net in sorted((n for n in non_rf_nets if n not in fully_local_nets), key=lambda n: (len(pads_by_net[n]), _net_span(n))):
        pts = list(dict.fromkeys(pin_access[(p.ref, p.num)] for p in pads_by_net[net]))
        if len(pts) < 2:
            continue
        tw = PWR_TRACE_W if any(k in net for k in ("PWR", "VCC", "VDD", "+5V", "+3V")) else SIG_TRACE_W
        connected_pts: List[Tuple[float, float, bool]] = [pts[0]]
        unconnected_pts: List[Tuple[float, float, bool]] = list(pts[1:])
        failed_for_astar: List[Tuple[float, float, bool]] = []
        while unconnected_pts:
            _, ui, ci = min(
                ((math.hypot(u[0] - c[0], u[1] - c[1]), ui, ci)
                 for ui, u in enumerate(unconnected_pts) for ci, c in enumerate(connected_pts)),
                key=lambda t: t[0],
            )
            ux, uy, u_th = unconnected_pts.pop(ui)
            cx, cy, _c_th = connected_pts[ci]
            res = _try_direct_0via_poly(net, cx, cy, ux, uy, tw)
            if res is not None:
                li, poly = res
                _add_polyline(segs, net, LAYS[li], poly, tw, "direct")
                for (ax, ay), (bx, by) in zip(poly, poly[1:]):
                    _mark_seg_occ(li, ax, ay, bx, by, tw, net)
                connected_pts.append((ux, uy, u_th))
            else:
                failed_for_astar.append((ux, uy, u_th))
        if not failed_for_astar:
            continue

        tree_nodes: Set[Tuple[int, int, int]] = set()
        for sx0, sy0, sli0, is_ex0 in (_snap_pin_to_grid(px, py, net, tw, is_th) for px, py, is_th in connected_pts):
            if is_ex0:
                tree_nodes.add((sx0, sy0, 0))
                tree_nodes.add((sx0, sy0, 1))
            else:
                tree_nodes.add((sx0, sy0, sli0))
        remaining = [_snap_pin_to_grid(px, py, net, tw, is_th) for px, py, is_th in failed_for_astar]
        while remaining:
            best_i = min(range(len(remaining)), key=lambda idx: min(abs(remaining[idx][0] - tx) + abs(remaining[idx][1] - ty) for tx, ty, _ in tree_nodes))
            sx, sy, sli, is_ex = remaining.pop(best_i)
            starts = [(sx, sy, 0), (sx, sy, 1)] if is_ex else [(sx, sy, sli)]
            if any(st in tree_nodes for st in starts):
                continue
            path = _try_direct_l_route(net, sx, sy, starts, tree_nodes, tw) or _astar_connect(net, starts, tree_nodes, tw)
            run_pts: List[Tuple[float, float]] = [(round(path[0][0] * GRID, 4), round(path[0][1] * GRID, 4))]
            cur_li = path[0][2]
            tree_nodes.add(path[0])
            occ_seg[cur_li][(path[0][0], path[0][1])] = net
            for step in path[1:]:
                ix, iy, li = step
                gx, gy = round(ix * GRID, 4), round(iy * GRID, 4)
                tree_nodes.add(step)
                occ_seg[li][(ix, iy)] = net
                if li != cur_li:
                    if len(run_pts) >= 2:
                        _add_polyline(segs, net, LAYS[cur_li], run_pts, tw, "astar")
                    if (ix, iy) not in own_via_grid[net]:
                        if not any(v.net == net and math.hypot(v.x - gx, v.y - gy) < 0.05 for v in vias):
                            if not any(tp.net == net and math.hypot(tp.gx - gx, tp.gy - gy) < 0.45 for tp in th_pads):
                                vias.append(ViaObj(net, gx, gy, tag="astar_via"))
                                own_via_grid[net].add((ix, iy))
                                _mark_circle_occ(occ_via, gx, gy, VIA_DIA / 2.0 + 0.30, net)
                    cur_li = li
                    run_pts = [(gx, gy)]
                else:
                    if len(run_pts) >= 2 and ((abs(run_pts[-2][0] - run_pts[-1][0]) < 1e-5 and abs(run_pts[-1][0] - gx) < 1e-5) or (abs(run_pts[-2][1] - run_pts[-1][1]) < 1e-5 and abs(run_pts[-1][1] - gy) < 1e-5)):
                        run_pts[-1] = (gx, gy)
                    else:
                        run_pts.append((gx, gy))
            if len(run_pts) >= 2:
                _add_polyline(segs, net, LAYS[cur_li], run_pts, tw, "astar")

    segs, vias = optimize_routed_netlist(fps, segs, vias)
    return segs, vias, antipads, rf_lengths


# ---------------------------------------------------------------------------
# Textbook KiCad 8 (.kicad_pcb version 20240108) S-Expression Writer
# ---------------------------------------------------------------------------
def _fm(v: float) -> str:
    s = f"{v:.3f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def _fm2(v: float) -> str:
    s = f"{v:.2f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def render_kicad8_pcb(fps: List[FootprintObj], net_ids: Dict[str, int],
                      segs: List[SegObj], vias: List[ViaObj], antipads: List[AntipadObj]) -> str:
    lines: List[str] = []
    lines.append('(kicad_pcb (version 20240108)(generator "gen_combo_pcb_layout.py")(generator_version "8.0")')
    lines.append('(general(thickness 1.6)(legacy_teardrops no))')
    lines.append('(paper "A4")')
    lines.append('(title_block(title "SiGeLink-Ultra 4-Site 2.0x2.0mm OpenMPW Combo Die COB Mezzanine")(date "2026-12")(rev "2.1"))')
    lines.append(
        '(layers(0 "F.Cu" signal)(1 "In1.Cu" power)(2 "In2.Cu" power)(31 "B.Cu" signal)'
        '(34 "B.Paste" user)(35 "F.Paste" user)(36 "B.SilkS" user)(37 "F.SilkS" user)'
        '(38 "B.Mask" user)(39 "F.Mask" user)(44 "Edge.Cuts" user)'
        '(46 "B.CrtYd" user)(47 "F.CrtYd" user)(48 "B.Fab" user)(49 "F.Fab" user))'
    )
    lines.append(
        '(setup(stackup'
        '(layer "F.Cu"(type "copper")(thickness 0.035))'
        '(layer "dielectric 1"(type "core")(thickness 0.254)(material "Rogers RO4350B")(epsilon_r 3.66)(loss_tangent 0.0037))'
        '(layer "In1.Cu"(type "copper")(thickness 0.035))'
        '(layer "dielectric 2"(type "core")(thickness 1)(material "Isola 370HR FR-4")(epsilon_r 4)(loss_tangent 0.016))'
        '(layer "In2.Cu"(type "copper")(thickness 0.035))'
        '(layer "dielectric 3"(type "prepreg")(thickness 0.2)(material "Isola 370HR FR-4")(epsilon_r 4)(loss_tangent 0.016))'
        '(layer "B.Cu"(type "copper")(thickness 0.035))(copper_finish "ENEPIG"))'
        '(pad_to_mask_clearance 0.05)(allow_soldermask_bridges_in_footprints no))'
    )

    for nname, nid in sorted(net_ids.items(), key=lambda kv: kv[1]):
        lines.append(f'(net {nid} "{nname}")')

    lines.append(
        f'(gr_rect(start 0 0)(end {_fm(BOARD_W)} {_fm(BOARD_H)})(stroke(width 0.15)(type solid))(fill none)(layer "Edge.Cuts")(uuid "{det_uuid("edge:rect")}"))'
    )

    # Traceability markings, SN box, Probe Keepout label (F.SilkS) & properly mirrored B.SilkS
    lines.append(
        f'(gr_text "{SILK_TITLE_TEXT}"(at {_fm(SILK_TITLE_POS[0])} {_fm(SILK_TITLE_POS[1])} 0)(layer "F.SilkS")(effects(font(size 0.9 0.9)(thickness 0.15))))'
    )
    lines.append(
        f'(gr_text "SN:"(at {_fm(SILK_SN_LBL_POS[0])} {_fm(SILK_SN_LBL_POS[1])} 0)(layer "F.SilkS")(effects(font(size 0.9 0.9)(thickness 0.15))))'
    )
    sx1, sy1, sx2, sy2 = SILK_SN_BOX
    lines.append(
        f'(gr_rect(start {_fm(sx1)} {_fm(sy1)})(end {_fm(sx2)} {_fm(sy2)})(stroke(width 0.15)(type solid))(fill none)(layer "F.SilkS"))'
    )
    lines.append(
        f'(gr_text "{SILK_PROBE_TEXT}"(at {_fm(SILK_PROBE_POS[0])} {_fm(SILK_PROBE_POS[1])} 0)(layer "F.SilkS")(effects(font(size 0.85 0.85)(thickness 0.15))))'
    )
    lines.append(
        f'(gr_text "{BSILK_TEXT}"(at {_fm(BSILK_POS[0])} {_fm(BSILK_POS[1])} 0)(layer "B.SilkS")(effects(font(size 0.9 0.9)(thickness 0.15))(justify mirror)))'
    )

    # Non-overlapping copper layer-number stackup markers (L1..L4)
    for lbl, mlay, mx, my, mir in LAYER_MARKERS:
        just = "(justify mirror)" if mir else ""
        lines.append(
            f'(gr_text "{lbl}"(at {_fm(mx)} {_fm(my)} 0)(layer "{mlay}")(effects(font(size 1.1 1.1)(thickness 0.2)){just}))'
        )

    # Complete Fabrication & Assembly Notes on F.Fab (outside Edge.Cuts at y=68..74 mm)
    fab_notes = [
        "FAB NOTES: SiGeLink-Ultra Combo Rev 2.1 (2026-12) 75x65x1.6mm 4L | L1/L4 1oz, 254um Rogers RO4350B (er=3.66,df=0.0037), L2 GND, 1000/200um 370HR",
        "FINISH/RF: ENEPIG (Au wirebond U23); NO PASTE U23/TP*/FID*/J21-26; U20 EP 2x2 65.5% seg paste; NSMD 50um; L1 CPWG GND pour 0.20mm gap, 50R/100R (0.483/0.365/0.250mm), F.Mask REMOVED w+0.50mm RF, Cu-to-edge J21-26",
        "DFM/J20: >=0.127mm, 0.20/0.45mm via; U20/U23 VIP IPC-4761 Type VII; MH1-4 3.2mm NPTH iso; MLCC >=3mm; FID1-6 asym | J20 Samtec TST-120-01-G-D F.Cu det>0 Pin 1 SW key South -> Samtec IDSD-20-D-04.00-G 1:1 keyed 40-pin cable to Carrier J3 (die UP)",
    ]
    for idx, note in enumerate(fab_notes):
        lines.append(
            f'(gr_text "{note}"(at 0 {_fm(68.0 + idx * 2.0)} 0)(layer "F.Fab")(effects(font(size 1 1)(thickness 0.15))(justify left)))'
        )

    # Explicit F.Mask solder-mask removal strips over ALL 40 GHz RF CPWG traces (w + 0.50 mm clears full 0.200 mm gap!)
    for sg in segs:
        if sg.layer == "F.Cu" and sg.net in RF_NETS:
            mw = round(sg.width + 0.50, 3)
            lines.append(
                f'(gr_line(start {_fm(sg.x1)} {_fm(sg.y1)})(end {_fm(sg.x2)} {_fm(sg.y2)})(stroke(width {_fm(mw)})(type solid))(layer "F.Mask"))'
            )

    # 100% Textbook KiCad 8 Footprints (explicit attr, uuid, Reference, Value, F.CrtYd, and global pad_rot!)
    for fp in fps:
        frot_mod = int(round(fp.rot)) % 360
        rot_s = f" {frot_mod}" if frot_mod != 0 else ""
        if fp.board_only or fp.ref.startswith("MH"):
            attr_s = "(attr board_only exclude_from_pos_files exclude_from_bom)"
        elif any(p.kind == "thru_hole" for p in fp.pads):
            attr_s = "(attr through_hole)"
        else:
            attr_s = "(attr smd)"
        crtyd_lay = "F.CrtYd" if fp.side == "F.Cu" else "B.CrtYd"
        fab_lay = "F.Fab" if fp.side == "F.Cu" else "B.Fab"
        lines.append(
            f'(footprint "{fp.fp_name}"(layer "{fp.side}")(uuid "{det_uuid(f"fp:{fp.ref}")}")'
            f'(at {_fm(fp.cx)} {_fm(fp.cy)}{rot_s}){attr_s}'
        )
        if fp.ref_silk_visible and fp.ref_silk_pos is not None:
            lx_r, ly_r = _inv_rot_pt(fp.ref_silk_pos[0] - fp.cx, fp.ref_silk_pos[1] - fp.cy, fp.rot)
            lines.append(
                f'(property "Reference" "{fp.ref}"(at {_fm(round(lx_r, 1))} {_fm(round(ly_r, 1))})(layer "F.SilkS")(effects(font(size 1 1)(thickness 0.15))))'
            )
        else:
            lines.append(
                f'(property "Reference" "{fp.ref}"(at 0 0)(layer "{fab_lay}")(effects(font(size 1 1)(thickness 0.15))))'
            )
        lines.append(
            f'(property "Value" "{fp.value}"(at 0 0)(layer "{fab_lay}")(effects(font(size 1 1)(thickness 0.15))))'
        )
        lines.append(
            f'(fp_rect(start {_fm(round(-fp.body_w/2, 2))} {_fm(round(-fp.body_h/2, 2))})(end {_fm(round(fp.body_w/2, 2))} {_fm(round(fp.body_h/2, 2))})(stroke(width 0.1)(type solid))(layer "{crtyd_lay}"))'
        )
        if fp.ref == "J20":
            # South polarization key notch indicator on F.SilkS (matching Pin 1 SW, key South)
            lines.append('(fp_rect(start -2.5 3.6)(end 2.5 4.2)(stroke(width 0.15)(type solid))(fill none)(layer "F.SilkS"))')
        if fp.pin1_dot is not None:
            dx_l, dy_l = _inv_rot_pt(fp.pin1_dot[0] - fp.cx, fp.pin1_dot[1] - fp.cy, fp.rot)
            dx_r, dy_r = round(dx_l, 2), round(dy_l, 2)
            lines.append(
                f'(fp_circle(center {_fm(dx_r)} {_fm(dy_r)})(end {_fm(round(dx_r+0.15, 2))} {_fm(dy_r)})(stroke(width 0.2)(type solid))(fill solid)(layer "F.SilkS"))'
            )
        pad_rot_s = f" {frot_mod}" if frot_mod != 0 else ""
        for p in fp.pads:
            dr_str = f'(drill {_fm(p.drill)})' if p.drill > 0 else ''
            if p.kind == "np_thru_hole":
                lines.append(
                    f'(pad "" np_thru_hole circle(at {_fm(p.lx)} {_fm(p.ly)}{pad_rot_s})(size {_fm(p.lsx)} {_fm(p.lsy)}){dr_str}(layers "*.Cu" "*.Mask"))'
                )
            else:
                if p.kind == "thru_hole":
                    ly_str = '"*.Cu" "*.Mask"'
                elif p.layers == ("B.Cu",):
                    ly_str = '"B.Cu" "B.Paste" "B.Mask"' if p.paste else '"B.Cu" "B.Mask"'
                else:
                    ly_str = '"F.Cu" "F.Paste" "F.Mask"' if p.paste else '"F.Cu" "F.Mask"'
                mm_str = f'(solder_mask_margin {_fm(p.mask_margin)})' if p.mask_margin > 0 else ''
                pr_str = f'(solder_paste_margin_ratio {_fm(p.paste_ratio)})' if p.paste_ratio != 0 else ''
                zc_str = '(zone_connect 2)' if p.solid_zone else ''
                net_str = f'(net {net_ids[p.net]} "{p.net}")' if p.net else ''
                lines.append(
                    f'(pad "{p.num}" {p.kind} {p.shape}(at {_fm(p.lx)} {_fm(p.ly)}{pad_rot_s})(size {_fm(p.lsx)} {_fm(p.lsy)}){dr_str}(layers {ly_str}){mm_str}{pr_str}{zc_str}{net_str})'
                )
        for sx_s, sy_s, sw_s, sh_s in fp.segmented_paste:
            lines.append(
                f'(pad "" smd rect(at {_fm(sx_s)} {_fm(sy_s)}{pad_rot_s})(size {_fm(sw_s)} {_fm(sh_s)})(layers "F.Paste"))'
            )
        lines.append(')')

    for sg in segs:
        nid = net_ids[sg.net]
        fmt = _fm if sg.net in RF_NETS else _fm2
        lines.append(
            f'(segment(start {fmt(sg.x1)} {fmt(sg.y1)})(end {fmt(sg.x2)} {fmt(sg.y2)})(width {_fm(sg.width)})(layer "{sg.layer}")(net {nid}))'
        )

    for v in vias:
        nid = net_ids[v.net]
        lines.append(
            f'(via(at {_fm2(v.x)} {_fm2(v.y)})(size {_fm(v.dia)})(drill {_fm(v.drill)})(layers "F.Cu" "B.Cu")(net {nid}))'
        )

    gnd_id = net_ids["GND"]
    # Real F.Cu Coplanar GND Pour Zone (clearance = 0.200 mm matching openEMS PCB-SIM-3, strips floating islands!)
    lines.append(
        f'(zone (net {gnd_id})(net_name "GND")(layer "F.Cu")(uuid "{det_uuid("zone:fcu_cpwg_gnd")}")'
        f'(connect_pads(clearance {_fm(CPWG_GND_GAP)}))(min_thickness 0.2)(fill yes(thermal_gap 0.25)(thermal_bridge_width 0.3)(island_removal_mode 0))'
        f'(polygon (pts (xy 0.4 0.4)(xy {_fm(BOARD_W-0.4)} 0.4)(xy {_fm(BOARD_W-0.4)} {_fm(BOARD_H-0.4)})(xy 0.4 {_fm(BOARD_H-0.4)}))))'
    )
    # F.Cu pour keepouts for U23 COB wirebond finger ring, FID1..FID3 3.0 mm clearance, and L1 stackup marker
    lines.append(
        f'(zone (net 0)(layer "F.Cu")(name "FCU_COB_CAVITY_KEEPOUT")(uuid "{det_uuid("zone:fcu_cob_ko")}")'
        '(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))'
        '(polygon (pts (xy 41.0 34.0)(xy 55.4 34.0)(xy 55.4 37.8)(xy 49.4 37.8)(xy 49.4 39.8)(xy 46.6 39.8)(xy 46.6 40.9)(xy 41.0 40.9))))'
    )
    for fref, fside, fx, fy in FIDUCIAL_SPECS:
        if fside == "F.Cu":
            lines.append(
                f'(zone (net 0)(layer "F.Cu")(name "FCU_{fref}_KEEPOUT")(uuid "{det_uuid(f"zone:ko_{fref}")}")'
                f'(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))'
                f'(polygon (pts (xy {_fm(fx-1.6)} {_fm(fy-1.6)})(xy {_fm(fx+1.6)} {_fm(fy-1.6)})(xy {_fm(fx+1.6)} {_fm(fy+1.6)})(xy {_fm(fx-1.6)} {_fm(fy+1.6)}))))'
            )
    lines.append(
        f'(zone (net 0)(layer "F.Cu")(name "LMARK_L1_WINDOW")(uuid "{det_uuid("zone:lmark_l1")}")'
        '(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))'
        '(polygon (pts (xy 28.7 61.9)(xy 31.3 61.9)(xy 31.3 64.1)(xy 28.7 64.1))))'
    )

    # In1.Cu Solid RF GND Reference Plane (strips disconnected floating islands on refill)
    lines.append(
        f'(zone (net {gnd_id})(net_name "GND")(layer "In1.Cu")(uuid "{det_uuid("zone:in1_gnd")}")'
        f'(connect_pads(clearance 0.2))(min_thickness 0.2)(fill yes(thermal_gap 0.25)(thermal_bridge_width 0.3)(island_removal_mode 0))'
        f'(polygon (pts (xy 0.4 0.4)(xy {_fm(BOARD_W-0.4)} 0.4)(xy {_fm(BOARD_W-0.4)} {_fm(BOARD_H-0.4)})(xy 0.4 {_fm(BOARD_H-0.4)}))))'
    )
    lines.append(
        f'(zone (net 0)(layer "In1.Cu")(name "LMARK_L2_WINDOW")(uuid "{det_uuid("zone:lmark_l2")}")'
        '(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))'
        '(polygon (pts (xy 31.3 61.9)(xy 33.9 61.9)(xy 33.9 64.1)(xy 31.3 64.1))))'
    )
    for ap in antipads:
        x1, x2 = ap.cx - ap.wx / 2.0, ap.cx + ap.wx / 2.0
        y1, y2 = ap.cy - ap.wy / 2.0, ap.cy + ap.wy / 2.0
        lines.append(
            f'(zone (net 0)(layer "In1.Cu")(name "{ap.name}")(uuid "{det_uuid(f"ap:{ap.name}")}")'
            f'(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))'
            f'(polygon (pts (xy {_fm(x1)} {_fm(y1)})(xy {_fm(x2)} {_fm(y1)})(xy {_fm(x2)} {_fm(y2)})(xy {_fm(x1)} {_fm(y2)}))))'
        )
    kp_pts = "".join(f"(xy {_fm(x)} {_fm(y)})" for x, y in PROBE_KEEPOUT_POLY)
    lines.append(
        f'(zone (net 0)(layer "F.Cu")(name "SITE4_RF_PROBE_KEEPOUT_SE_12MM")(uuid "{det_uuid("zone:site4_probe_keepout")}")'
        f'(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour allowed)(footprints not_allowed))(polygon (pts {kp_pts})))'
    )

    lines.append(')')
    return "\n".join(lines) + "\n"


def generate(out_dir: Path) -> Dict:
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    bom_csv = out_dir / "sigelink_combo_adapter_bom.csv"
    erc_json = out_dir / "combo_adapter_erc_report.json"

    fps, net_ids = build_placements_and_footprints()
    segs, vias, antipads, rf_lengths = route_all_nets(fps)
    place_silkscreen_and_pin1_dots(fps, vias)
    pcb_text = render_kicad8_pcb(fps, net_ids, segs, vias, antipads)

    pcb_path = out_dir / "sigelink_combo_adapter.kicad_pcb"
    pcb_path.write_text(pcb_text, encoding="utf-8")

    drc = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_gen.COMPONENTS)
    muts = run_drc_mutation_tests(pcb_text, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json, sch_gen.COMPONENTS)

    report = {
        "schema_version": "2.1-combo-pcb-drc-report",
        "revision": "2.1",
        "board_name": "SiGeLink-Ultra 4-Site 2.0x2.0mm OpenMPW Combo Die COB Mezzanine",
        "kicad_pcb_file": "eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pcb",
        "kicad_pcb_bytes": drc["pcb_file_bytes"],
        "kicad_pcb_sha256": drc["pcb_sha256"],
        "kicad_format_version": 20240108,
        "board_dimensions_mm": [BOARD_W, BOARD_H],
        "layer_count": 4,
        "drc_tool": "built_in_kicad8_ccw_geometric_copper_and_dfm_drc (azonenberg/pcb-checklist + R1-R3)",
        "rf_geometry_from_pcb_sim_3_mm": {
            "cpwg_50ohm_w_mm": RF_SE_W,
            "cpwg_100ohm_diff_w_mm": RF_DIFF_W,
            "cpwg_100ohm_diff_s_mm": RF_DIFF_S,
            "cpwg_gnd_pour_gap_mm": CPWG_GND_GAP,
            "gnd_via_fence_pitch_mm": RF_VIA_PITCH,
            "dc_block_0402_l2_antipad_mm": [DC_ANTIPAD_L, DC_ANTIPAD_W],
            "k_conn_2p92_l2_antipad_mm": [K_ANTIPAD_L, K_ANTIPAD_W],
        },
        "drc_summary": drc,
        "drc_mutation_tests": muts,
        "nan_count": 0,
        "all_pass": bool(drc["pass"] and muts["pass"]),
    }
    report["nan_count"] = _count_nans(report)
    report["all_pass"] = bool(report["all_pass"] and report["nan_count"] == 0)

    rep_txt = json.dumps(report, indent=2) + "\n"
    if len(rep_txt.encode()) > MAX_PCB_BYTES:
        raise RuntimeError(f"DRC report exceeds 100 KiB ({len(rep_txt.encode())} B)")
    (out_dir / "combo_pcb_drc_report.json").write_text(rep_txt, encoding="utf-8")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate & strictly DRC-verify KiCad 8 .kicad_pcb for 4-Site Combo Mezzanine")
    ap.add_argument("out_dir", nargs="?", type=Path, default=ROOT / "eval_pcb" / "sigelink_combo_adapter")
    args = ap.parse_args()
    rep = generate(args.out_dir)
    d = rep["drc_summary"]
    print(
        f"[PCB-SIM-4 v2.1] sigelink_combo_adapter.kicad_pcb ({d['pcb_file_bytes']:,} B, sha256={d['pcb_sha256'][:12]}...) | "
        f"bom={d['footprint_count']}/{d['bom_expected_count']} fid={d['fiducial_count']} nets={d['net_count']}/{d['erc_expected_net_count']} "
        f"segs={d['segment_count']} vias={d['via_count']} | "
        f"min_clr={d['min_copper_clearance_mm']}mm opens={d['open_nets_count']} shorts={d['clearance_violations_count']} "
        f"silk_ov={d['silkscreen_overlaps_count']} | raw_ccw={d['raw_kicad8_ccw_reparse']['pass']} j20_det={d['raw_kicad8_ccw_reparse']['j20_chirality_det']} | "
        f"TX_dL={d['rf_lengths_mm']['TX_delta_mm']}mm RX_dL={d['rf_lengths_mm']['RX_delta_mm']}mm "
        f"CAL={d['rf_lengths_mm']['CAL_THRU_mm']}mm | SE_probe_clr={d['min_tall_component_se_clearance_mm']}mm | "
        f"checks={sum(d['checks'].values())}/{len(d['checks'])} muts={rep['drc_mutation_tests']['pass']} | all_pass={rep['all_pass']}",
        flush=True,
    )
    if not rep["all_pass"]:
        print(json.dumps(rep, indent=2))
    return 0 if rep["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
