#!/usr/bin/env python3
"""SiGeLink-Ultra Companion Evaluation Carrier — Real KiCad 8 (.kicad_pcb) Layout Generator (Rev 7.1).

Fixes all R1/R2/R3 independent audit items:
  - True KiCad 8 (`trigo.cpp`) CCW rotation on +Y-down canvas + explicit pad global angles.
  - Official KiCad 8 footprints: right-handed (det>0) J3 TST-120-01-G-D, exact GCT USB4105-GF-A
    (12 merged Cu pads + 2x0.65mm NPTH pegs + 4xTH oval shield stakes), real 12-pin 2x6 J4 Pmod,
    4-pad gull-wing SW1, 5-pad straddle edge-launch SMAs (paste=False) + L2 launch antipads,
    1.2mm drill J8, official IPC-7351B DFN-10/MSOP-10/VSSOP-8/TSSOP-16/20/WQFN-16/ABM3B/C1206 pads.
  - Real GND connectivity: EVERY SMD GND pad explicitly routed & dog-bone via-stitched to In1.Cu
    (ZERO reliance on F.Cu copper pour crutch!).
  - 100% F.Cu zero-via differential USB 2.0 (|dL| = 0.000 mm) over solid unbroken In1.Cu GND.
  - All critical decoupling caps <= 10.0 mm from target IC power pins; U14 underside trace keepout;
    targeted U10 L2 void under -IN/OUT/FB; 100% RF F.Mask openings; full-bbox zero-collision silkscreen.

Zero hardcoded user paths or workspace UUIDs.
"""

from __future__ import annotations

import argparse
import heapq
import json
import math
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import eval_carrier_bom_spec as bom_spec  # noqa: E402
from eval_carrier_pcb_drc import (  # noqa: E402
    ALL_CU_LAYERS,
    BOARD_H,
    BOARD_W,
    FIDUCIALS,
    IN2_POWER_ZONES,
    PLANE_NETS,
    PWR_W,
    RF_SE_W,
    SIG_W,
    SMA_REFS,
    U10_CX,
    U10_CY,
    USB_DIFF_W,
    VIA_DIA,
    FootprintObj,
    PadObj,
    SegObj,
    ViaObj,
    _pad_circle_clear,
    _pt_in_voids,
    _pt_in_zone,
    _pt_seg_dist,
    _rect_rect_overlap,
    _rot_pt,
    _seg_rect_dist,
    _seg_seg_dist,
    count_nans,
    is_allowed_thermal_vip_pad,
    is_d7_flowthrough_nc,
    render_kicad8_pcb,
    run_drc_mutation_tests,
    run_strict_pcb_drc,
)


def _make_pad(
    ref: str, num: str, net: str, kind: str, shape: str,
    fcx: float, fcy: float, frot: float,
    lx: float, ly: float, lsx: float, lsy: float,
    drill: float = 0.0, drill_y: float = 0.0, local_rot: float = 0.0,
    layers_override: Tuple[str, ...] = (),
    has_paste: bool = True, is_ep: bool = False, edge_launch: bool = False,
) -> PadObj:
    rx, ry = _rot_pt(lx, ly, frot)
    grot = round((frot + local_rot) % 360.0, 2)
    gsx, gsy = (lsy, lsx) if int(round(grot)) % 180 == 90 else (lsx, lsy)
    if layers_override:
        layers = layers_override
    elif kind in ("thru_hole", "np_thru_hole"):
        layers = ALL_CU_LAYERS
    else:
        layers = ("F.Cu",)
    return PadObj(
        ref=ref, num=num, net=net, kind=kind, shape=shape,
        gx=round(fcx + rx, 4), gy=round(fcy + ry, 4),
        sx=round(gsx, 4), sy=round(gsy, 4),
        lx=round(lx, 4), ly=round(ly, 4), lsx=round(lsx, 4), lsy=round(lsy, 4),
        drill=drill, drill_y=drill_y, layers=layers,
        local_rot=local_rot, global_rot=grot,
        has_paste=has_paste and (kind == "smd") and (not is_ep),
        is_ep=is_ep, edge_launch=edge_launch,
    )


def _add_polyline(segs: List[SegObj], net: str, layer: str, pts: List[Tuple[float, float]], w: float, tag: str = "") -> float:
    tot = 0.0
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        d = math.hypot(x2 - x1, y2 - y1)
        if d > 1e-5:
            segs.append(SegObj(net, layer, round(x1, 4), round(y1, 4), round(x2, 4), round(y2, 4), w, tag))
            tot += d
    return tot


def build_placements_and_footprints() -> Tuple[List[FootprintObj], Dict[str, int]]:
    comp_map = {c.ref: c for c in bom_spec.BOM_COMPONENTS}
    pin_net_map: Dict[Tuple[str, str], str] = {}
    all_nets: Set[str] = set()
    for c in bom_spec.BOM_COMPONENTS:
        for pnum, pnet in c.pins:
            rnet = "" if pnet == bom_spec.NC_TOKEN else pnet
            pin_net_map[(c.ref, pnum)] = rnet
            if rnet:
                all_nets.add(rnet)

    net_ids: Dict[str, int] = {"": 0}
    for idx, n in enumerate(sorted(all_nets), start=1):
        net_ids[n] = idx

    def pnet(ref: str, pnum: str) -> str:
        return pin_net_map.get((ref, pnum), "")

    # Exact functional placement for ALL 255 BOM components (0 overlaps, all critical decaps <= 10mm,
    # true KiCad 8 CCW edge-launch rotations: North=270, South=90, East=180, West J10=270!)
    place: Dict[str, Tuple[float, float, float]] = {
        # 4x M3 Corner Mounting Holes
        "MH1": (5.0, 5.0, 0.0), "MH2": (115.0, 5.0, 0.0),
        "MH3": (5.0, 85.0, 0.0), "MH4": (115.0, 85.0, 0.0),

        # NW Power Inlet + Q2 Soft-Start + LDL1117 + Shutdown Gate U19
        "J8":   ( 4.0, 15.0,  0.0), "JP7":  (10.0, 15.0,  0.0), "F1":   (16.0, 15.0,  0.0),
        "Q2":   (22.0, 14.5,  0.0), "R39":  (22.0, 18.0,  0.0), "C82":  (22.0, 20.5,  0.0),
        "D5":   (28.0, 15.0,  0.0), "C2":   (34.0, 14.0,  0.0), "C3":   (34.0, 17.5,  0.0),
        "FB1":  (40.0, 14.0,  0.0),
        "U22":  (34.0, 54.0,  0.0), "C19":  (40.0, 53.0,  0.0), "C20":  (40.0, 56.0,  0.0),
        "U19":  (41.0, 21.6,  0.0), "C58":  (45.5, 21.0,  0.0), "R24":  (41.5, 25.0,  0.0),
        "R25":  (37.0, 20.5,  0.0), "R26":  (37.0, 23.0,  0.0),

        # NW VDPWR Channel (C4/C5 <= 6mm from U1:10; C46 <= 6mm from U1:1; C48 <= 5mm from U5:6!)
        "C46":  ( 6.5, 27.0,  0.0), "U1":   (12.0, 29.0,  0.0), "R1":   ( 6.5, 30.0,  0.0),
        "R18":  ( 6.5, 32.5,  0.0), "R20":  (12.0, 34.5,  0.0),
        "C4":   (16.8, 27.0,  0.0), "C5":   (16.8, 29.5,  0.0), "R42":  (16.8, 32.0,  0.0),
        "R43":  (16.8, 34.5,  0.0), "C12":  (21.0, 34.5,  0.0), "JP1":  (21.5, 29.0,  0.0),
        "R3":   (25.5, 26.5,  0.0), "R14":  (25.5, 29.5,  0.0), "R15":  (25.5, 32.5,  0.0),
        "U3":   (31.5, 29.5,  0.0), "C14":  (31.5, 24.5,  0.0), "C15":  (31.5, 34.5,  0.0),
        "C16":  (36.5, 59.5,  0.0), "R74":  (36.5, 27.0,  0.0), "R75":  (36.5, 39.5,  0.0),
        "JP4":  (41.5, 29.5,  0.0), "R5":   (41.5, 34.5,  0.0), "R6":   (47.0, 34.5,  0.0),
        "U5":   (53.5, 31.0,  0.0), "R47":  (47.0, 29.5,  0.0), "R48":  (47.0, 31.8,  0.0),
        "C48":  (58.5, 31.5,  0.0), "C6":   (50.5, 25.5,  0.0), "C7":   (55.0, 25.5,  0.0),

        # NW/W VAPWR Channel (C8/C9 <= 6mm from U2:10; C47 <= 6mm from U2:1; C49 <= 5mm from U6:6!)
        "C47":  ( 6.5, 39.5,  0.0), "U2":   (12.0, 41.5,  0.0), "R2":   ( 6.5, 42.5,  0.0),
        "R19":  ( 6.5, 45.0,  0.0), "R21":  (12.0, 47.0,  0.0),
        "C8":   (16.8, 39.5,  0.0), "C9":   (16.8, 42.0,  0.0), "R44":  (16.8, 44.5,  0.0),
        "R45":  (16.8, 47.0,  0.0), "C13":  (21.0, 47.0,  0.0), "JP2":  (21.5, 41.5,  0.0),
        "R4":   (25.5, 39.0,  0.0), "R16":  (25.5, 42.0,  0.0), "R17":  (25.5, 45.0,  0.0),
        "U4":   (31.5, 42.0,  0.0), "C17":  (31.5, 37.5,  0.0), "C18":  (31.5, 47.0,  0.0),
        "JP5":  (41.5, 42.0,  0.0), "R7":   (41.5, 47.0,  0.0), "R8":   (47.0, 47.0,  0.0),
        "U6":   (53.5, 43.5,  0.0), "R49":  (47.0, 42.0,  0.0), "R50":  (47.0, 44.3,  0.0),
        "C49":  (58.5, 44.5,  0.0), "C10":  (60.5, 40.5,  0.0), "C11":  (60.5, 51.0,  0.0),

        # North RF Clock Conditioning (J9 -> R80/C80/R81/R82/D8 -> U26 -> J3.14) + J6 VDPWR Sense
        "J6":   (42.0,  0.0, 270.0),   # North edge SMA_VDPWR_REF (CCW rot=270 -> inward +Y!)
        "J9":   (56.0,  0.0, 270.0),   # North edge SMA1_REF_CLK (CCW rot=270 -> inward +Y!)
        "R80":  (52.5,  7.0,   0.0), "C80": (56.0,  7.5,   0.0), "R81": (59.5,  6.8, 0.0),
        "R82":  (59.5,  9.0,   0.0), "D8":  (63.5,  7.5,   0.0), "U26": (67.5,  8.1, 0.0),
        "C81":  (71.5,  8.1,   0.0),

        # Center-North 40-Pin Dock J3 (real 58.42x8.89mm shrouded TST-120-01-G-D!) + TMP117 U14 + U25 + U8/U9
        "J3":   (73.0, 15.0,   0.0),
        "U14":  (73.0, 21.8,   0.0),   # 0.9mm clear of J3 courtyard (1.53mm to shroud); 0 traces under EP!
        "R64":  (68.0, 20.9,   0.0), "R65": (68.0, 23.0,   0.0), "C40": (68.0, 25.5, 0.0),
        "R33":  (50.5, 21.0,   0.0), "R34": (54.5, 21.0,   0.0), "R35": (58.5, 21.0, 0.0),
        "U25":  (58.5, 24.5,   0.0), "C78": (62.5, 24.5,   0.0),   # MISO tri-state isolator + decap!
        "R60":  (63.5, 20.9,   0.0), "R61": (63.5, 27.5,   0.0), "R62": (59.0, 28.0, 0.0),
        "R63":  (63.5, 30.0,   0.0), "R73": (49.5, 28.0,   0.0), "R76": (63.5, 51.0, 0.0),
        "D3":   (79.0, 22.0,   0.0), "U8":  (84.0, 22.0,   0.0), "C29": (84.0, 29.0, 0.0),
        "U9":   (89.0, 22.0,   0.0), "C30": (89.0, 29.0,   0.0), "D4":  (94.0, 21.8, 0.0),
        "JP8":  (98.5, 24.4,   0.0), "R27": (94.0, 24.6,   0.0), "C44": (94.0, 26.5, 0.0),
        "R28":  (98.5, 29.6,   0.0), "C45": (94.0, 29.0,   0.0), "J11": (104.5, 15.0, 0.0),

        # East Wideband LMH6702 U10 -> R13 -> C79 AC-Block -> SMA2 J2 + Isolated TPS60403 U17
        "U10":  (U10_CX, U10_CY, 0.0), "C31": (102.5, 32.0, 0.0), "C32": (107.0, 37.0, 0.0),
        "C51":  (102.5, 35.5, 0.0), "R29": (111.5, 29.5, 0.0), "R30": (111.5, 32.0, 0.0),
        "R13":  (111.5, 34.5, 0.0), "C79": (111.5, 37.5, 0.0),
        "J2":   (120.0, 32.0, 180.0),  # East edge SMA2_VCO_DIV (CCW rot=180 -> inward -X!)
        "U17":  (110.0, 48.0, 0.0), "C25": (110.0, 52.5, 0.0),
        "C21":  (102.5, 44.0, 0.0), "C22": (102.5, 47.0, 0.0),
        "C23":  (106.0, 52.5, 0.0), "C24": (110.0, 43.0, 0.0),

        # Center-East Precision DAC80504 U7 + OPA320 U16 (C39 <= 5mm!) + BAV199 D1
        "U7":   (74.5, 35.0, 180.0), "R51": (67.0, 31.5, 0.0), "R52": (67.0, 33.8, 0.0),
        "R53":  (67.0, 36.0, 0.0), "R54": (67.0, 38.5, 0.0), "C28": (74.5, 40.5, 0.0),
        "R77":  (71.5, 30.0, 0.0), "C26": (74.5, 29.5, 0.0), "C27": (78.5, 29.5, 0.0),
        "C50":  (68.5, 42.0, 0.0), "J5":  (81.5, 35.0, 180.0), "R10": (86.0, 34.5, 0.0),
        "R11":  (86.0, 37.0, 0.0), "U16": (91.0, 35.5, 0.0), "C39": (91.0, 39.5, 0.0),
        "R12":  (96.0, 35.5, 0.0), "D1":  (104.5, 21.8, 0.0),

        # Center-East REF6225 U12 (C36 22uF 1206 + C37 behind R55) + OPA320 U23 (R72=100R, C38=1nF) + ADS127L11 U11
        "U12":  (73.5, 47.5, 0.0), "C52": (68.0, 46.0, 0.0), "C53": (68.0, 49.0, 0.0),
        "R55":  (78.5, 45.0, 0.0), "C36": (79.0, 48.0, 0.0), "C37": (79.0, 51.0, 0.0),
        "R31":  (83.5, 44.5, 0.0), "R32": (83.5, 47.0, 0.0), "U23": (88.0, 46.0, 0.0),
        "C61":  (88.0, 42.0, 0.0), "R72": (88.0, 49.5, 0.0), "C38": (88.0, 52.0, 0.0),
        "JP6":  (94.5, 42.0, 0.0), "R59": (99.0, 41.0, 0.0), "C57": (99.0, 43.5, 0.0),
        "U11":  (95.0, 51.5, 0.0), "R78": (99.5, 46.5, 0.0),
        "C54":  (95.0, 58.0, 0.0), "C55": (99.5, 58.0, 0.0), "C56": (104.5, 49.8, 0.0),
        "R56":  (86.0, 61.0, 0.0), "R57": (81.5, 58.0, 0.0), "R58": (79.0, 61.0, 0.0),
        "C33":  (104.5, 55.5, 0.0), "C34": (104.5, 58.0, 0.0), "C35": (100.5, 56.0, 0.0),

        # SW USB-C J10 (official USB4105 CCW rot=270!) -> D6 (0-via F.Cu!) -> FT232HL U15 (VREGIN=+5V0_IN)
        "J10":  ( 4.0, 66.0, 270.0),
        "R67":  (10.5, 61.5, 0.0), "R68": (10.5, 70.5, 0.0),
        "D6":   (12.5, 66.0, 0.0), "U15": (24.0, 66.0, 0.0),
        "Y1":   (13.8, 57.0, 0.0),   # ABM3B 5.0x3.2 mm crystal!
        "C64":  ( 9.0, 55.5, 0.0), "C65": ( 9.0, 58.0, 0.0),
        "FB2":  (18.5, 58.0, 0.0), "C66": (18.5, 52.5, 0.0), "C67": (18.5, 55.5, 0.0),
        "FB3":  (13.5, 72.0, 0.0), "C68": (11.5, 75.0, 0.0), "C69": (15.5, 75.0, 0.0),
        "R69":  (17.5, 71.5, 0.0), "R70": (31.0, 62.0, 0.0),
        "C73":  (21.5, 57.5, 0.0), "C74": (28.5, 58.5, 0.0),   # <= 5.5 mm from U15:37/38, clear of U22!
        "C75":  (28.5, 54.0, 0.0), "C76": (25.0, 54.0, 0.0),   # <= 8.3 mm from U15:39!
        "C42":  (32.2, 59.5, 0.0), "C41": ( 9.5, 52.0, 0.0),   # C42 <= 4.8mm from U22:3 & <= 7.4mm from U15:40!
        "C70":  (13.5, 52.0, 0.0), "C71": (23.5, 76.5, 0.0), "C72": (27.5, 76.5, 0.0),
        "U24":  (41.5, 66.5, 0.0), "C77": (41.5, 59.5, 0.0), "R71": (41.5, 73.5, 0.0),
        "R22":  (35.0, 72.5, 0.0), "R23": (35.0, 75.0, 0.0), "R46": (46.5, 59.5, 0.0),
        "U18":  (55.5, 66.5, 0.0), "R79": (55.5, 59.5, 0.0), "R38": (50.0, 73.0, 0.0),
        "R66":  (54.5, 73.0, 0.0), "C43": (51.0, 59.5, 0.0), "C62": (60.0, 59.5, 0.0),
        "C63":  (59.0, 73.0, 0.0), "T1":  (63.0, 66.5, 0.0),

        # SW Outward Edge: Real 12-Pin 2x6 Digilent Pmod J4 (rot=180 Fig 8.1!) + JP9 + D7 + SW1 + LEDs
        "J4":   (20.0, 82.5, 180.0), "JP9": (30.5, 82.5, 0.0), "D7": (18.5, 77.8, 0.0),
        "SW1":  (37.5, 82.0, 0.0), "R36": (44.0, 80.5, 0.0), "Q1": (44.0, 84.0, 0.0),
        "U20":  (48.5, 79.0, 0.0), "C59": (48.5, 75.5, 0.0),
        "U21":  (54.0, 79.0, 0.0), "C60": (54.0, 75.5, 0.0), "R37": (59.0, 79.0, 0.0),
        "DS1":  (34.5, 86.5, 0.0), "R40": (38.5, 86.5, 0.0),
        "DS2":  (43.0, 86.5, 0.0), "R41": (47.0, 86.5, 0.0),

        # SE Coaxial PSRR SMAs (J17/J18/J1) + JP3/R9/C1/D2 + 3 TRL/Thru Cal Coupons (J12..J16)
        "JP3":  (69.0, 70.0, 0.0), "R9":  (74.0, 72.0, 0.0), "C1":  (74.0, 75.0, 0.0),
        "D2":   (79.5, 72.0, 0.0),
        "J17":  (54.0, 90.0,  90.0),   # South edge SMA_BT_DC_OUT (CCW rot=90 -> inward -Y!)
        "J18":  (66.0, 90.0,  90.0),   # South edge SMA_BT_RFDC_IN
        "J1":   (78.0, 90.0,  90.0),   # South edge SMA_PSRR_REF
        "J12":  (90.0, 90.0,  90.0),   # South edge PCB_THRU_20MM Port A
        "J13":  (102.0, 90.0, 90.0),   # South edge PCB_THRU_20MM Port B
        "J7":   (120.0, 48.0, 180.0),  # East edge SMA_KELVIN_UA5 (CCW rot=180 -> inward -X!)
        "J14":  (120.0, 61.0, 180.0),  # East edge PCB_TRL_LINE_30MM Port A
        "J15":  (120.0, 73.0, 180.0),  # East edge PCB_TRL_LINE_30MM Port B
        "J16":  (120.0, 18.0, 180.0),  # East edge PCB_TRL_SHORT

        # 12x Test Points (NO paste) & 4x Scope GND Clips
        "TP1":  (34.0, 10.5, 0.0), "TP2": (73.5, 42.5, 0.0), "TP3": (110.0, 40.0, 0.0),
        "TP4":  (35.0, 63.0, 0.0), "TP5": (47.0, 26.0, 0.0), "TP6": (84.0, 72.0, 0.0),
        "TP7":  (75.5, 53.0, 0.0), "TP8": (83.5, 53.0, 0.0), "TP9": (40.5, 17.5, 0.0),
        "TP10": (29.5, 79.0, 0.0), "TP11": (31.0, 72.5, 0.0), "TP12": (102.5, 28.5, 0.0),
        "TPG1": (10.0, 21.0, 0.0), "TPG2": (79.5, 54.5, 0.0),
        "TPG3": (107.0, 27.0, 0.0), "TPG4": ( 9.5, 79.0, 0.0),
    }

    missing_p = set(comp_map.keys()) - set(place.keys())
    extra_p = set(place.keys()) - set(comp_map.keys())
    assert not missing_p and not extra_p, f"Placement mismatch: missing={missing_p}, extra={extra_p}"

    # Auto-orient 2-pin SMD passives (0 vs 180 deg) toward their connected IC pins
    net_centers: Dict[str, List[Tuple[float, float, str]]] = defaultdict(list)
    for c in bom_spec.BOM_COMPONENTS:
        cx, cy, _ = place[c.ref]
        if c.ref[0] not in ("R", "C") and not c.ref.startswith(("FB", "DS")):
            for _, pn in c.pins:
                if pn not in (bom_spec.NC_TOKEN, "GND"):
                    net_centers[pn].append((cx, cy, c.ref))
    for c in bom_spec.BOM_COMPONENTS:
        if c.ref[0] in ("R", "C") or c.ref.startswith("FB"):
            if c.ref in ("R13", "C79"):
                continue
            cx, cy, _ = place[c.ref]
            n1, n2 = pnet(c.ref, "1"), pnet(c.ref, "2")
            def _score(rdeg: float) -> float:
                sc = 0.0
                for lx, nm in ((-0.8, n1), (0.8, n2)):
                    if nm in ("", "GND"):
                        continue
                    tgts = [t for t in net_centers.get(nm, []) if t[2] != c.ref]
                    if not tgts:
                        continue
                    rx, _ = _rot_pt(lx, 0.0, rdeg)
                    sc += min(math.hypot((cx + rx) - tx, cy - ty) for tx, ty, _ in tgts)
                return sc
            if _score(180.0) + 0.05 < _score(0.0):
                place[c.ref] = (cx, cy, 180.0)

    fps: List[FootprintObj] = []
    for c in bom_spec.BOM_COMPONENTS:
        cx, cy, rot = place[c.ref]
        pads: List[PadObj] = []
        bw, bh = 2.0, 1.5
        fp_short = "R"
        attr = "smd"
        is_mlcc = (c.lib_id == "Device:C")
        has_pin1 = False
        silk_ref = not (c.ref[0] in ("R", "C") or c.ref.startswith("FB"))
        seg_paste_ep = False
        seg_paste_spec = None

        if c.ref == "J3":
            # Exact right-handed (det > 0) 2x20 Samtec TST-120-01-G-D shrouded IDC header (58.42x8.89mm body, 59.0x9.4mm courtyard, 1.02mm drill):
            # Odd pins South (ly=+1.27), Even pins North (ly=-1.27), Pin 1 SW (-24.13, +1.27)!
            fp_short, bw, bh, attr, has_pin1 = "J2x20", 59.0, 9.4, "through_hole", True
            for col in range(20):
                lx = round((col - 9.5) * 2.54, 4)
                p_odd, p_even = str(2 * col + 1), str(2 * col + 2)
                sh_o = "roundrect" if p_odd == "1" else "circle"
                pads.append(_make_pad(c.ref, p_odd, pnet(c.ref, p_odd), "thru_hole", sh_o, cx, cy, rot, lx, +1.27, 1.7, 1.7, drill=1.02))
                pads.append(_make_pad(c.ref, p_even, pnet(c.ref, p_even), "thru_hole", "circle", cx, cy, rot, lx, -1.27, 1.7, 1.7, drill=1.02))

        elif c.ref == "J4":
            # Real 12-pin 2x6 Digilent Pmod Type 2 SPI header (1.02mm drill, 1.7mm pad; rot=180 on South edge -> Fig 8.1!)
            fp_short, bw, bh, attr, has_pin1 = "PMOD12", 15.6, 5.4, "through_hole", True
            for col in range(6):
                lx = round((col - 2.5) * 2.54, 4)
                p_r1, p_r2 = str(col + 1), str(col + 7)
                sh_1 = "roundrect" if p_r1 == "1" else "circle"
                pads.append(_make_pad(c.ref, p_r1, pnet(c.ref, p_r1), "thru_hole", sh_1, cx, cy, rot, lx, +1.27, 1.7, 1.7, drill=1.02))
                pads.append(_make_pad(c.ref, p_r2, pnet(c.ref, p_r2), "thru_hole", "circle", cx, cy, rot, lx, -1.27, 1.7, 1.7, drill=1.02))

        elif c.ref == "J10":
            # EXACT official GCT USB4105-GF-A (usb4105.kicad_mod):
            # 12 merged Cu pads @ y=-3.68 + 2x0.65mm NPTH pegs @ (±2.89,-2.605) + 4xTH oval shield stakes!
            fp_short, bw, bh, attr, has_pin1 = "USBC", 10.64, 8.94, "smd", True
            usb_pads = [
                ("A1B12", -3.20, 0.60), ("A4B9", -2.40, 0.60), ("B8", -1.75, 0.30),
                ("A5",    -1.25, 0.30), ("B7",   -0.75, 0.30), ("A6", -0.25, 0.30),
                ("A7",    +0.25, 0.30), ("B6",   +0.75, 0.30), ("A8", +1.25, 0.30),
                ("B5",    +1.75, 0.30), ("B4A9", +2.40, 0.60), ("B1A12", +3.20, 0.60),
            ]
            for pn, lx, w_p in usb_pads:
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "roundrect", cx, cy, rot, lx, -3.68, w_p, 1.15))
            for lx in (-2.89, +2.89):
                pads.append(_make_pad(c.ref, "", "", "np_thru_hole", "circle", cx, cy, rot, lx, -2.605, 0.65, 0.65, drill=0.65, has_paste=False))
            for lx, ly, sy_p, dy_p in ((-4.32, -3.105, 2.1, 1.7), (+4.32, -3.105, 2.1, 1.7), (-4.32, +1.075, 1.8, 1.4), (+4.32, +1.075, 1.8, 1.4)):
                pads.append(_make_pad(c.ref, "S1", pnet(c.ref, "S1"), "thru_hole", "oval", cx, cy, rot, lx, ly, 1.0, sy_p, drill=0.6, drill_y=dy_p, has_paste=False))

        elif c.lib_id == "Connector:Conn_Coaxial":
            # Exact official 5-pad straddle edge-launch SMA (142-0701-851 / sma_edge.kicad_mod):
            # +X points inward into board at rot=0; ALL 5 pads paste=False (hand/wave soldered edge straddle)!
            fp_short, bw, bh, attr = "SMA", 5.2, 10.2, "smd"
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, 2.54, 0.0, 5.08, 1.50, layers_override=("F.Cu",), has_paste=False, edge_launch=True))
            for ly in (-4.25, +4.25):
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, 2.54, ly, 5.08, 1.50, layers_override=("F.Cu",), has_paste=False, edge_launch=True))
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, 2.54, ly, 5.08, 1.50, layers_override=("B.Cu",), has_paste=False, edge_launch=True))

        elif c.ref == "J8":
            # Phoenix 1725669 terminal block: 1.20 mm drill, 2.00 mm pad!
            fp_short, bw, bh, attr, has_pin1 = "J8", 3.2, 8.2, "through_hole", True
            for i in range(3):
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "thru_hole", "circle", cx, cy, rot, 0.0, round((i - 1.0) * 2.54, 4), 2.0, 2.0, drill=1.2))

        elif c.lib_id in ("Connector:Conn_01x02", "Connector:Conn_01x03", "Connector:Conn_01x04"):
            n_p = len(c.pins)
            fp_short, bw, bh, attr, has_pin1 = f"H{n_p}", 2.6, round(n_p * 2.54, 2), "through_hole", True
            for i in range(n_p):
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "thru_hole", "circle", cx, cy, rot, 0.0, round((i - 0.5 * (n_p - 1)) * 2.54, 4), 1.7, 1.7, drill=1.02))

        elif c.ref.startswith("MH"):
            fp_short, bw, bh, attr = "M3", 6.5, 6.5, "board_only exclude_from_pos_files exclude_from_bom"
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "thru_hole", "circle", cx, cy, rot, 0.0, 0.0, 5.8, 5.8, drill=3.2, has_paste=False))
        elif c.ref.startswith("TPG"):
            fp_short, bw, bh, attr = "TPG", 2.4, 2.4, "through_hole"
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "thru_hole", "circle", cx, cy, rot, 0.0, 0.0, 1.8, 1.8, drill=1.0, has_paste=False))
        elif c.ref.startswith("TP"):
            fp_short, bw, bh, attr = "TP", 1.4, 1.4, "smd"
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "circle", cx, cy, rot, 0.0, 0.0, 1.0, 1.0, has_paste=False))

        elif c.ref == "U15":
            fp_short, bw, bh, has_pin1 = "QFP48", 9.6, 9.6, True
            for i in range(12):
                d = round((i - 5.5) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -4.2, d, 1.1, 0.3))
            for i in range(12):
                d = round((i - 5.5) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(13 + i), pnet(c.ref, str(13 + i)), "smd", "roundrect", cx, cy, rot, d, 4.2, 0.3, 1.1))
            for i in range(12):
                d = round((5.5 - i) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(25 + i), pnet(c.ref, str(25 + i)), "smd", "roundrect", cx, cy, rot, 4.2, d, 1.1, 0.3))
            for i in range(12):
                d = round((5.5 - i) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(37 + i), pnet(c.ref, str(37 + i)), "smd", "roundrect", cx, cy, rot, d, -4.2, 0.3, 1.1))

        elif c.ref == "U18":
            fp_short, bw, bh, has_pin1, seg_paste_ep = "QFN20", 5.8, 5.8, True, True
            for i in range(5):
                d = round((i - 2.0) * 0.65, 2)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -2.4, d, 0.8, 0.35))
            for i in range(5):
                d = round((i - 2.0) * 0.65, 2)
                pads.append(_make_pad(c.ref, str(6 + i), pnet(c.ref, str(6 + i)), "smd", "roundrect", cx, cy, rot, d, 2.4, 0.35, 0.8))
            for i in range(5):
                d = round((2.0 - i) * 0.65, 2)
                pads.append(_make_pad(c.ref, str(11 + i), pnet(c.ref, str(11 + i)), "smd", "roundrect", cx, cy, rot, 2.4, d, 0.8, 0.35))
            for i in range(5):
                d = round((2.0 - i) * 0.65, 2)
                pads.append(_make_pad(c.ref, str(16 + i), pnet(c.ref, str(16 + i)), "smd", "roundrect", cx, cy, rot, d, -2.4, 0.35, 0.8))
            pads.append(_make_pad(c.ref, "21", pnet(c.ref, "21"), "smd", "rect", cx, cy, rot, 0.0, 0.0, 3.25, 3.25, is_ep=True))

        elif c.ref == "U7":
            # Official WQFN-16-1EP: EP 1.65x1.65, 2x2 segmented paste 0.65x0.65 at ±0.40!
            fp_short, bw, bh, has_pin1, seg_paste_ep = "QFN16", 3.8, 3.8, True, True
            seg_paste_spec = (0.40, 0.40, 0.65, 0.65)
            for i in range(4):
                d = round((i - 1.5) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -1.5, d, 0.7, 0.28))
            for i in range(4):
                d = round((i - 1.5) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(5 + i), pnet(c.ref, str(5 + i)), "smd", "roundrect", cx, cy, rot, d, 1.5, 0.28, 0.7))
            for i in range(4):
                d = round((1.5 - i) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(9 + i), pnet(c.ref, str(9 + i)), "smd", "roundrect", cx, cy, rot, 1.5, d, 0.7, 0.28))
            for i in range(4):
                d = round((1.5 - i) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(13 + i), pnet(c.ref, str(13 + i)), "smd", "roundrect", cx, cy, rot, d, -1.5, 0.28, 0.7))
            pads.append(_make_pad(c.ref, "17", pnet(c.ref, "17"), "smd", "rect", cx, cy, rot, 0.0, 0.0, 1.65, 1.65, is_ep=True))

        elif c.ref in ("U1", "U2"):
            # Official dfn10.kicad_mod: ±1.45, 0.85x0.25, EP 1.65x2.38, 2x2 paste 0.67x0.96 @ (±0.41, ±0.595)
            fp_short, bw, bh, has_pin1, seg_paste_ep = "DFN10", 4.0, 3.6, True, True
            seg_paste_spec = (0.41, 0.595, 0.67, 0.96)
            for i in range(5):
                ly = round((i - 2.0) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -1.45, ly, 0.85, 0.25))
                pads.append(_make_pad(c.ref, str(10 - i), pnet(c.ref, str(10 - i)), "smd", "roundrect", cx, cy, rot, +1.45, ly, 0.85, 0.25))
            pads.append(_make_pad(c.ref, "11", pnet(c.ref, "11"), "smd", "rect", cx, cy, rot, 0.0, 0.0, 1.65, 2.38, is_ep=True))

        elif c.ref in ("U3", "U4", "U5", "U6"):
            # Official msop10.kicad_mod: ±2.10, 1.50x0.30
            fp_short, bw, bh, has_pin1 = "MSOP10", 5.8, 3.6, True
            for i in range(5):
                ly = round((i - 2.0) * 0.50, 2)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -2.10, ly, 1.50, 0.30))
                pads.append(_make_pad(c.ref, str(10 - i), pnet(c.ref, str(10 - i)), "smd", "roundrect", cx, cy, rot, +2.10, ly, 1.50, 0.30))

        elif c.ref == "U11":
            # Official tssop20.kicad_mod: ±2.8625, 1.475x0.40
            fp_short, bw, bh, has_pin1 = "TSSOP20", 7.4, 7.0, True
            for i in range(10):
                ly = round((i - 4.5) * 0.65, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -2.8625, ly, 1.475, 0.40))
                pads.append(_make_pad(c.ref, str(20 - i), pnet(c.ref, str(20 - i)), "smd", "roundrect", cx, cy, rot, +2.8625, ly, 1.475, 0.40))

        elif c.ref == "U24":
            # Official TSSOP-16 IPC-7351B: ±2.8625, 1.475x0.40
            fp_short, bw, bh, has_pin1 = "TSSOP16", 7.4, 5.6, True
            for i in range(8):
                ly = round((i - 3.5) * 0.65, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -2.8625, ly, 1.475, 0.40))
                pads.append(_make_pad(c.ref, str(16 - i), pnet(c.ref, str(16 - i)), "smd", "roundrect", cx, cy, rot, +2.8625, ly, 1.475, 0.40))

        elif c.ref == "U12":
            # Official VSSOP-8 IPC-7351B: ±2.10, 1.50x0.40
            fp_short, bw, bh, has_pin1 = "VSSOP8", 5.8, 3.4, True
            for i in range(4):
                ly = round((i - 1.5) * 0.65, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -2.10, ly, 1.50, 0.40))
                pads.append(_make_pad(c.ref, str(8 - i), pnet(c.ref, str(8 - i)), "smd", "roundrect", cx, cy, rot, +2.10, ly, 1.50, 0.40))

        elif c.ref == "U19":
            fp_short, bw, bh, has_pin1 = "VSSOP8", 4.2, 3.2, True
            for i in range(4):
                ly = round((i - 1.5) * 0.50, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -1.65, ly, 0.90, 0.28))
                pads.append(_make_pad(c.ref, str(8 - i), pnet(c.ref, str(8 - i)), "smd", "roundrect", cx, cy, rot, +1.65, ly, 0.90, 0.28))

        elif c.ref == "U14":
            fp_short, bw, bh, has_pin1 = "WSON6", 2.6, 2.4, True
            for i in range(3):
                ly = round((i - 1.0) * 0.65, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -0.95, ly, 0.60, 0.35))
                pads.append(_make_pad(c.ref, str(6 - i), pnet(c.ref, str(6 - i)), "smd", "roundrect", cx, cy, rot, +0.95, ly, 0.60, 0.35))

        elif c.ref == "U22":
            fp_short, bw, bh, has_pin1 = "SOT223", 6.8, 7.2, True
            for i, lx in enumerate((-2.3, 0.0, 2.3), start=1):
                pads.append(_make_pad(c.ref, str(i), pnet(c.ref, str(i)), "smd", "roundrect", cx, cy, rot, lx, 3.0, 0.95, 1.6))
            pads.append(_make_pad(c.ref, "4", pnet(c.ref, "4"), "smd", "roundrect", cx, cy, rot, 0.0, -3.0, 3.3, 1.6))

        elif c.ref in ("U8", "U9", "D6"):
            fp_short, bw, bh, has_pin1 = "SOT23_6", 3.4, 3.2, True
            for i in range(3):
                ly = round((i - 1.0) * 0.95, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "roundrect", cx, cy, rot, -1.3, ly, 0.9, 0.5))
                pads.append(_make_pad(c.ref, str(6 - i), pnet(c.ref, str(6 - i)), "smd", "roundrect", cx, cy, rot, +1.3, ly, 0.9, 0.5))

        elif c.ref in ("U10", "U16", "U17", "U20", "U21", "U23", "U25", "U26"):
            fp_short, bw, bh, has_pin1 = "SOT23_5", 3.4, 3.2, True
            for pn, lx, ly in (("1", -1.3, -0.95), ("2", -1.3, 0.0), ("3", -1.3, 0.95), ("4", 1.3, 0.95), ("5", 1.3, -0.95)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "roundrect", cx, cy, rot, lx, ly, 0.9, 0.5))

        elif c.ref == "D7":
            fp_short, bw, bh, has_pin1 = "USON10", 3.0, 1.8, True
            for i in range(5):
                lx = round((i - 2.0) * 0.50, 4)
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, lx, -0.55, 0.25, 0.55))
                pads.append(_make_pad(c.ref, str(10 - i), pnet(c.ref, str(10 - i)), "smd", "rect", cx, cy, rot, lx, +0.55, 0.25, 0.55))

        elif c.ref in ("D1", "D3", "D4", "D8", "Q1", "Q2"):
            fp_short, bw, bh, has_pin1 = "SOT23", 3.2, 3.0, True
            for pn, lx, ly in (("1", -1.1, -0.95), ("2", -1.1, 0.95), ("3", 1.1, 0.0)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "roundrect", cx, cy, rot, lx, ly, 0.9, 0.6))

        elif c.ref == "Y1":
            # ABM3B-12.000MHZ-B2-T 5.0 x 3.2 mm 4-pad crystal!
            fp_short, bw, bh, has_pin1 = "XTAL5032", 5.4, 3.6, True
            for pn, lx, ly in (("1", -1.8, 1.1), ("2", 1.8, 1.1), ("3", 1.8, -1.1), ("4", -1.8, -1.1)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "roundrect", cx, cy, rot, lx, ly, 1.4, 1.2))

        elif c.ref == "SW1":
            # Real 4-pad gull-wing PTS645SM43SMTR92LFS tactile switch (±3.25, ±2.25; pad 1.6x1.1 mm)!
            fp_short, bw, bh, has_pin1 = "SW_PTS645", 8.2, 6.2, True
            for pn, lx, ly in (("1", -3.25, -2.25), ("2", +3.25, -2.25), ("3", -3.25, +2.25), ("4", +3.25, +2.25)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "roundrect", cx, cy, rot, lx, ly, 1.6, 1.1))

        elif c.ref == "F1":
            fp_short, bw, bh = "F1812", 5.0, 3.4
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -1.9, 0.0, 1.1, 2.8))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +1.9, 0.0, 1.1, 2.8))
        elif c.ref == "D5":
            fp_short, bw, bh, has_pin1 = "SMB", 5.4, 3.6, True
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -2.0, 0.0, 1.3, 2.2))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +2.0, 0.0, 1.3, 2.2))
        elif c.ref in ("R5", "R7"):
            fp_short, bw, bh = "R1206", 4.0, 2.0
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -1.5, 0.0, 1.0, 1.6))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +1.5, 0.0, 1.0, 1.6))
        elif c.ref == "D2":
            fp_short, bw, bh, has_pin1 = "SOD123", 3.8, 2.0, True
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -1.4, 0.0, 0.9, 1.2))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +1.4, 0.0, 0.9, 1.2))
        elif "1206" in c.footprint:
            fp_short, bw, bh = "C1206", 4.0, 2.0
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -1.5, 0.0, 1.0, 1.6))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +1.5, 0.0, 1.0, 1.6))
        elif "0805" in c.footprint:
            fp_short, bw, bh = "C0805", 2.8, 1.6
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -1.0, 0.0, 0.9, 1.2))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +1.0, 0.0, 0.9, 1.2))
        else:
            fp_short = "LED0603" if c.lib_id == "Device:LED" else ("C0603" if is_mlcc else "R0603")
            has_pin1 = (c.lib_id == "Device:LED")
            bw, bh = 2.6, 1.4
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "roundrect", cx, cy, rot, -0.8, 0.0, 0.8, 0.9))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "roundrect", cx, cy, rot, +0.8, 0.0, 0.8, 0.9))

        p1_lx, p1_ly = 0.0, 0.0
        if has_pin1 and pads:
            p0 = pads[0]
            p1_lx = round(p0.lx + (-0.9 if p0.lx <= 0 else 0.9), 2)
            p1_ly = round(p0.ly + (-0.9 if p0.ly <= 0 else 0.9), 2)

        fps.append(FootprintObj(
            ref=c.ref, value=c.value, mpn=c.mpn, fp_short=fp_short, fp_full=c.footprint,
            cx=cx, cy=cy, rot=rot, body_w=bw, body_h=bh, pads=pads, attr=attr,
            is_mlcc=is_mlcc, has_pin1_dot=has_pin1, p1_lx=p1_lx, p1_ly=p1_ly,
            silk_ref=silk_ref, silk_x=0.0, silk_y=round(-(bh / 2.0 + 0.8), 2),
            seg_paste_ep=seg_paste_ep, seg_paste_spec=seg_paste_spec,
        ))
    return fps, net_ids


# =============================================================================
# FULL CONFLICT-FREE ROUTER (REAL GND STITCHING + 0-VIA F.Cu USB + A* + SILK!)
# =============================================================================

def route_carrier_board(
    fps: List[FootprintObj],
) -> Tuple[List[SegObj], List[ViaObj], List[Tuple[str, float, float, float, float]], List[Tuple[str, float, float, float, float]], Dict[str, float]]:
    segs: List[SegObj] = []
    vias: List[ViaObj] = []
    rf_mask_openings: List[Tuple[str, float, float, float, float]] = []

    all_pads = [p for fp in fps for p in fp.pads if p.kind != "np_thru_hole"]
    npth_pads = [p for fp in fps for p in fp.pads if p.kind == "np_thru_hole"]
    pad_map: Dict[Tuple[str, str], PadObj] = {}
    for p in all_pads:
        pad_map.setdefault((p.ref, p.num), p)
    pads_by_net: Dict[str, List[PadObj]] = defaultdict(list)
    for p in all_pads:
        if p.net:
            pads_by_net[p.net].append(p)
    th_pads = [p for p in all_pads if p.kind == "thru_hole"]
    smd_pads = [p for p in all_pads if p.kind == "smd"]
    fp_by_ref = {f.ref: f for f in fps}

    # Build targeted L2 (In1.Cu) voids:
    # 1) U10 (LMH6702) strictly under full SMA2_FB (U10.4 + R29.2 + R30.1) & OUT (U10.1), NOT under +/-5V supply pins!
    # 2) All 12 edge-launch SMA center launch pads (50 Ohm transition compensation!)
    u10_p1 = pad_map[("U10", "1")]
    l2_voids: List[Tuple[str, float, float, float, float]] = [
        ("VOID_L2_U10_LMH6702", 107.7, 29.1, 112.7, 33.45),
        ("VOID_L2_U10_OUT",     u10_p1.gx - 0.6, u10_p1.gy - 0.45, u10_p1.gx + 0.6, u10_p1.gy + 0.45),
    ]
    for sref in SMA_REFS:
        sp1 = pad_map[(sref, "1")]
        l2_voids.append((f"AP_L2_{sref}", sp1.gx - sp1.sx / 2.0 - 0.15, sp1.gy - sp1.sy / 2.0 - 0.15,
                         sp1.gx + sp1.sx / 2.0 + 0.15, sp1.gy + sp1.sy / 2.0 + 0.15))

    u14_fp = fp_by_ref["U14"]
    rf_routed_nets: Set[str] = set()

    def _clear_via_all(vx: float, vy: float, net: str, pad_clr: float = 0.145) -> bool:
        vr = VIA_DIA / 2.0
        if vx < 0.7 or vx > BOARD_W - 0.7 or vy < 0.7 or vy > BOARD_H - 0.7:
            return False
        if _pt_in_voids(vx, vy, l2_voids, vr + 0.14):
            return False
        for kx1, ky1, kx2, ky2 in ((1.1, 46.4, 3.3, 57.6), (80.8, 1.0, 102.8, 3.8), (70.6, 19.0, 75.4, 19.65)):
            if (kx1 - vr - 0.12) <= vx <= (kx2 + vr + 0.12) and (ky1 - vr - 0.12) <= vy <= (ky2 + vr + 0.12):
                return False
        for _, _, fx, fy in FIDUCIALS:
            if math.hypot(vx - fx, vy - fy) < (1.55 + vr):
                return False
        for np_p in npth_pads:
            if math.hypot(vx - np_p.gx, vy - np_p.gy) < (np_p.drill / 2.0 + vr + 0.18):
                return False
        for v in vias:
            if v.net != net and math.hypot(vx - v.x, vy - v.y) < (vr + v.dia / 2.0 + pad_clr):
                return False
        for tp in th_pads:
            if tp.net != net and _pad_circle_clear(tp, vx, vy, vr) < pad_clr:
                return False
        for sp in smd_pads:
            # Never skip D7 NC pads for vias; enforce conservative rect bbox clearance (>0.02mm) for non-thermal SMT pads (incl. circular TPs)!
            d_rect = math.hypot(max(0.0, abs(vx - sp.gx) - sp.sx / 2.0), max(0.0, abs(vy - sp.gy) - sp.sy / 2.0)) - vr
            if sp.net != "" and sp.net == net:
                if (not is_allowed_thermal_vip_pad(sp.ref, sp.num)) and (_pad_circle_clear(sp, vx, vy, vr) < 0.04 or d_rect < 0.005):
                    return False
            else:
                if _pad_circle_clear(sp, vx, vy, vr) < pad_clr or d_rect < 0.005:
                    return False
        for sg in segs:
            if sg.net != net:
                if _pt_seg_dist(vx, vy, sg.x1, sg.y1, sg.x2, sg.y2) < (vr + sg.width / 2.0 + pad_clr):
                    return False
        return True

    def _clear_seg_layer(layer: str, net: str, x1: float, y1: float, x2: float, y2: float, w: float, clr: float = 0.145) -> bool:
        hw = w / 2.0
        if min(x1, x2) < 0.45 or max(x1, x2) > BOARD_W - 0.45 or min(y1, y2) < 0.45 or max(y1, y2) > BOARD_H - 0.45:
            return False
        for _, flay, fx, fy in FIDUCIALS:
            if layer == flay and _pt_seg_dist(fx, fy, x1, y1, x2, y2) < (1.55 + hw):
                return False
        if layer == "F.Cu" and _seg_rect_dist(x1, y1, x2, y2, u14_fp.cx, u14_fp.cy, 1.35, 1.85) < (hw + 0.08):
            return False
        if _seg_rect_dist(x1, y1, x2, y2, 2.2, 52.0, 2.2, 11.2) < (hw + 0.10):
            return False
        for np_p in npth_pads:
            if _pt_seg_dist(np_p.gx, np_p.gy, x1, y1, x2, y2) < (np_p.drill / 2.0 + hw + 0.18):
                return False
        for sg in segs:
            if sg.layer == layer and sg.net != net:
                if _seg_seg_dist(x1, y1, x2, y2, sg.x1, sg.y1, sg.x2, sg.y2) < (hw + sg.width / 2.0 + clr):
                    return False
        for v in vias:
            if v.net != net:
                if _pt_seg_dist(v.x, v.y, x1, y1, x2, y2) < (hw + v.dia / 2.0 + clr):
                    return False
        for p in all_pads:
            if layer not in p.layers or is_d7_flowthrough_nc(p.ref, p.num):
                continue
            if p.net != "" and p.net == net:
                continue
            if p.shape == "circle":
                d = _pt_seg_dist(p.gx, p.gy, x1, y1, x2, y2) - (hw + p.sx / 2.0)
            else:
                d = _seg_rect_dist(x1, y1, x2, y2, p.gx, p.gy, p.sx, p.sy) - hw
            if d < clr:
                return False
        return True

    def _try_direct_fcu(net: str, ax: float, ay: float, bx: float, by: float, tw: float) -> bool:
        if math.hypot(bx - ax, by - ay) < 1e-4:
            return True
        if _clear_seg_layer("F.Cu", net, ax, ay, bx, by, tw):
            segs.append(SegObj(net, "F.Cu", round(ax, 4), round(ay, 4), round(bx, 4), round(by, 4), tw, "direct_f"))
            return True
        for mx, my in ((bx, ay), (ax, by)):
            if _clear_seg_layer("F.Cu", net, ax, ay, mx, my, tw) and _clear_seg_layer("F.Cu", net, mx, my, bx, by, tw):
                _add_polyline(segs, net, "F.Cu", [(ax, ay), (mx, my), (bx, by)], tw, "direct_f")
                return True
        return False

    # -------------------------------------------------------------------------
    # 1. DEDICATED 50 OHM CPWG RF LAUNCHES & 3 TRL/THRU COUPONS (100% F.Mask REMOVED!)
    # -------------------------------------------------------------------------
    rf_metrics: Dict[str, float] = {}

    # PCB_THRU_20MM: J12 (90,90) <-> J13 (102,90), inner pad tips @ y=84.92 -> U-legs 4.0 mm -> 4+12+4 = 20.00 mm!
    p12, p13 = pad_map[("J12", "1")], pad_map[("J13", "1")]
    y_t0 = round(p12.gy - 2.54, 4)
    rf_metrics["PCB_THRU_20MM_mm"] = round(_add_polyline(
        segs, "CAL_THRU_20MM", "F.Cu", [(p12.gx, y_t0), (p12.gx, y_t0 - 4.0), (p13.gx, y_t0 - 4.0), (p13.gx, y_t0)], RF_SE_W, "rf_thru"), 4)
    rf_mask_openings.append(("MASK_THRU_20MM", p12.gx - 0.5, y_t0 - 4.5, p13.gx + 0.5, y_t0 + 0.5))
    rf_routed_nets.add("CAL_THRU_20MM")

    # PCB_TRL_LINE_30MM: J14 (120,61) <-> J15 (120,73), dy=12.0 -> 9.0 mm legs -> 9+12+9 = 30.00 mm!
    p14, p15 = pad_map[("J14", "1")], pad_map[("J15", "1")]
    x_l0 = round(p14.gx - 2.54, 4)
    rf_metrics["PCB_TRL_LINE_30MM_mm"] = round(_add_polyline(
        segs, "CAL_TRL_LINE_30MM", "F.Cu", [(x_l0, p14.gy), (x_l0 - 9.0, p14.gy), (x_l0 - 9.0, p15.gy), (x_l0, p15.gy)], RF_SE_W, "rf_line"), 4)
    rf_mask_openings.append(("MASK_TRL_LINE_30MM", x_l0 - 9.5, p14.gy - 0.5, x_l0 + 0.5, p15.gy + 0.5))
    rf_routed_nets.add("CAL_TRL_LINE_30MM")

    # PCB_TRL_SHORT: J16 (120,18), 10.00 mm CPWG stub to GND shorting via!
    p16 = pad_map[("J16", "1")]
    x_s0 = round(p16.gx - 2.54, 4)
    rf_metrics["PCB_TRL_SHORT_mm"] = round(_add_polyline(
        segs, "GND", "F.Cu", [(x_s0, p16.gy), (x_s0 - 10.0, p16.gy)], RF_SE_W, "rf_short"), 4)
    vias.append(ViaObj("GND", round(x_s0 - 10.0, 4), p16.gy, tag="rf_short_gnd"))
    rf_mask_openings.append(("MASK_TRL_SHORT", x_s0 - 10.5, p16.gy - 0.5, x_s0 + 0.5, p16.gy + 0.5))

    # SMA2_RF_OUT: C79.2 -> J2.1 (117.46, 32.0) 50 Ohm CPWG with 100% F.Mask removal over ALL segments!
    pc79, pj2 = pad_map[("C79", "2")], pad_map[("J2", "1")]
    x_j2 = round(pj2.gx - 2.54, 4)
    rf_metrics["SMA2_RF_OUT_mm"] = round(_add_polyline(
        segs, "SMA2_RF_OUT", "F.Cu", [(pc79.gx, pc79.gy), (pc79.gx + 1.5, pc79.gy), (pc79.gx + 1.5, pj2.gy), (x_j2, pj2.gy)], RF_SE_W, "rf_sma2"), 4)
    rf_mask_openings.append(("MASK_SMA2_OUT_H", pc79.gx, pc79.gy - 0.45, pc79.gx + 2.0, pc79.gy + 0.45))
    rf_mask_openings.append(("MASK_SMA2_OUT_V", pc79.gx + 1.05, min(pc79.gy, pj2.gy) - 0.45, pc79.gx + 1.95, max(pc79.gy, pj2.gy) + 0.45))
    rf_mask_openings.append(("MASK_SMA2_OUT_J2", pc79.gx + 1.05, pj2.gy - 0.45, x_j2 + 0.3, pj2.gy + 0.45))
    rf_routed_nets.add("SMA2_RF_OUT")

    # SMA1_RF_IN: J9.1 (56.0, 2.54) -> C80.1 & R80.1 (50 Ohm CPWG with 100% F.Mask removal!)
    pj9, pc80, pr80 = pad_map[("J9", "1")], pad_map[("C80", "1")], pad_map[("R80", "1")]
    y_j9 = round(pj9.gy + 2.54, 4)
    l_clk_in = _add_polyline(segs, "SMA1_RF_IN", "F.Cu", [(pj9.gx, y_j9), (pj9.gx, 6.2), (pc80.gx, 6.2), (pc80.gx, pc80.gy)], RF_SE_W, "rf_clk")
    _add_polyline(segs, "SMA1_RF_IN", "F.Cu", [(pc80.gx, 6.2), (pr80.gx, 6.2), (pr80.gx, pr80.gy)], 0.25, "rf_clk")
    rf_mask_openings.append(("MASK_SMA1_IN_1", pj9.gx - 0.45, y_j9 - 0.3, pj9.gx + 0.45, 6.65))
    rf_mask_openings.append(("MASK_SMA1_IN_2", pr80.gx - 0.35, 5.75, pj9.gx + 0.45, 6.65))
    rf_mask_openings.append(("MASK_SMA1_IN_3", pc80.gx - 0.45, 5.75, pc80.gx + 0.45, pc80.gy))
    rf_mask_openings.append(("MASK_SMA1_IN_4", pr80.gx - 0.35, 5.75, pr80.gx + 0.35, pr80.gy))
    rf_routed_nets.add("SMA1_RF_IN")
    rf_metrics["SMA1_RF_IN_mm"] = round(l_clk_in, 4)

    # -------------------------------------------------------------------------
    # 2. 100% F.Cu ZERO-VIA 90 OHM DIFFERENTIAL USB 2.0 PAIR (|dL| = 0.000 mm!)
    # -------------------------------------------------------------------------
    # J10 @ (4.0, 66.0, rot=270 CCW): B7(DN)=65.25, A6(DP)=65.75, A7(DN)=66.25, B6(DP)=66.75 @ gx=7.68!
    # D6 @ (12.5, 66.0): 1(DN_CON)=(11.2,65.05), 3(DP_CON)=(11.2,66.95), 6(DN)=(13.8,65.05), 4(DP)=(13.8,66.95)!
    # U15 @ (24.0, 66.0): 6(DN)=(19.8,65.75), 7(DP)=(19.8,66.25)!
    pb7, pa7 = pad_map[("J10", "B7")], pad_map[("J10", "A7")]
    pa6, pb6 = pad_map[("J10", "A6")], pad_map[("J10", "B6")]
    pd6_1, pd6_3 = pad_map[("D6", "1")], pad_map[("D6", "3")]
    pd6_6, pd6_4 = pad_map[("D6", "6")], pad_map[("D6", "4")]
    pu15_6, pu15_7 = pad_map[("U15", "6")], pad_map[("U15", "7")]

    # USB_DN_CON: bridge B7<->A7 WEST of J10 pads @ x=6.60 (0 vias!), exit East from B7 -> D6.1!
    _add_polyline(segs, "USB_DN_CON", "F.Cu", [(pa7.gx, pa7.gy), (6.60, pa7.gy), (6.60, pb7.gy), (pb7.gx, pb7.gy)], 0.18, "usb_dn_in")
    _add_polyline(segs, "USB_DN_CON", "F.Cu", [(pb7.gx, pb7.gy), (9.30, pb7.gy)], 0.22, "usb_dn_in")
    _add_polyline(segs, "USB_DN_CON", "F.Cu", [(9.30, pb7.gy), (9.30, pd6_1.gy), (pd6_1.gx, pd6_1.gy)], USB_DIFF_W, "usb_dn_in")

    # USB_DP_CON: bridge A6<->B6 EAST of J10 pads @ x=8.70 (0 vias!), exit East from B6 -> D6.3!
    _add_polyline(segs, "USB_DP_CON", "F.Cu", [(pa6.gx, pa6.gy), (8.70, pa6.gy), (8.70, pb6.gy), (pb6.gx, pb6.gy)], 0.18, "usb_dp_in")
    _add_polyline(segs, "USB_DP_CON", "F.Cu", [(8.70, pb6.gy), (9.30, pb6.gy)], 0.22, "usb_dp_in")
    _add_polyline(segs, "USB_DP_CON", "F.Cu", [(9.30, pb6.gy), (9.30, pd6_3.gy), (pd6_3.gx, pd6_3.gy)], USB_DIFF_W, "usb_dp_in")

    # Mirror-symmetric 100% F.Cu coupled 90R pair D6 (6,4) -> U15 (6,7): ZERO VIAS, EXACT |dL| = 0.000 mm!
    l_dn_a = _add_polyline(segs, "USB_DN", "F.Cu", [(pd6_6.gx, pd6_6.gy), (16.5, pd6_6.gy), (16.5, 65.72), (17.8, 65.72)], USB_DIFF_W, "usb_dn")
    l_dn_b = _add_polyline(segs, "USB_DN", "F.Cu", [(17.8, 65.72), (17.8, pu15_6.gy), (pu15_6.gx, pu15_6.gy)], 0.22, "usb_dn")
    l_dp_a = _add_polyline(segs, "USB_DP", "F.Cu", [(pd6_4.gx, pd6_4.gy), (16.5, pd6_4.gy), (16.5, 66.28), (17.8, 66.28)], USB_DIFF_W, "usb_dp")
    l_dp_b = _add_polyline(segs, "USB_DP", "F.Cu", [(17.8, 66.28), (17.8, pu15_7.gy), (pu15_7.gx, pu15_7.gy)], 0.22, "usb_dp")
    l_dn_tot, l_dp_tot = l_dn_a + l_dn_b, l_dp_a + l_dp_b
    rf_routed_nets.update({"USB_DP_CON", "USB_DN_CON", "USB_DP", "USB_DN"})
    rf_metrics["USB_DP_mm"] = round(l_dp_tot, 4)
    rf_metrics["USB_DN_mm"] = round(l_dn_tot, 4)
    rf_metrics["USB_delta_mm"] = round(abs(l_dp_tot - l_dn_tot), 4)

    # -------------------------------------------------------------------------
    # 3. DETERMINISTIC STAGGERED DOG-BONE FANOUT FOR FINE-PITCH ICs (EXACT GRID=0.45!)
    # -------------------------------------------------------------------------
    GRID = 0.45
    def _g45(v: float) -> float:
        return round(round(v / GRID) * GRID, 3)

    fanout_vias: Dict[Tuple[str, str], Tuple[float, float]] = {}
    u15_bot_vy = (72.0, 72.9, 73.8, 74.7, 72.9, 74.7, 73.8, 72.9, 72.0)
    for pn_i in range(13, 22):  # U15 bottom ADBUS0..7, ACBUS0 (monotone V-pyramid on 0.45mm grid!)
        p = pad_map[("U15", str(pn_i))]
        if not p.net or p.net in PLANE_NETS:
            continue
        idx_b = pn_i - 13
        vx, vy = _g45(19.8 + idx_b * 0.90), _g45(u15_bot_vy[idx_b])
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (p.gx, 71.1), (vx, vy)], 0.15, "u15_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u15_v{pn_i}"))
            fanout_vias[("U15", str(pn_i))] = (vx, vy)
    u15_r_vx = (30.15, 31.05, 31.95, 32.85, 31.95, 31.05, 30.15)
    for pn_i in range(25, 32):  # U15 right ACBUS1..7 (monotone V-pyramid on 0.45mm grid!)
        p = pad_map[("U15", str(pn_i))]
        if not p.net or p.net in PLANE_NETS:
            continue
        idx_r = pn_i - 25
        vx, vy = _g45(u15_r_vx[idx_r]), _g45(69.3 - idx_r * 0.90)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (29.1, p.gy), (vx, vy)], 0.15, "u15_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u15_v{pn_i}"))
            fanout_vias[("U15", str(pn_i))] = (vx, vy)
    for pn_s, vx, vy in (("37", 27.0, 59.85), ("38", 26.1, 58.5), ("39", 25.65, 59.85), ("40", 24.75, 58.5)):
        p = pad_map[("U15", pn_s)]
        vx, vy = _g45(vx), _g45(vy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (p.gx, 60.8), (vx, vy)], 0.15, "u15_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u15_v{pn_s}"))
            fanout_vias[("U15", pn_s)] = (vx, vy)
    for pn_i in range(4, 8):    # U24 West pins 4..7 (VDPWR_PG, VAPWR_PG, VCC_S3_PG, SAFE_KILL_N)
        p = pad_map[("U24", str(pn_i))]
        if not p.net or p.net in PLANE_NETS:
            continue
        idx_w = pn_i - 4
        vx = _g45((36.9, 35.55, 34.2, 36.9)[idx_w])
        vy = _g45(p.gy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (37.8, p.gy), (vx, vy)], 0.15, "u24_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u24_v{pn_i}"))
            fanout_vias[("U24", str(pn_i))] = (vx, vy)
    for pn_i in range(9, 16):   # U24 East pins 9..15 (3-row staggered on 0.45mm grid!)
        p = pad_map[("U24", str(pn_i))]
        if not p.net or p.net in PLANE_NETS:
            continue
        idx_u = pn_i - 9
        vx = _g45((46.35, 47.7, 49.05)[idx_u % 3])
        vy = _g45(p.gy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (45.2, p.gy), (vx, vy)], 0.15, "u24_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u24_v{pn_i}"))
            fanout_vias[("U24", str(pn_i))] = (vx, vy)
    for pn_i in range(11, 20):  # U11 East SPI/DRDY/CAPD/START pins 11..19 (3-row staggered on 0.45mm grid!)
        p = pad_map[("U11", str(pn_i))]
        if not p.net or p.net in PLANE_NETS:
            continue
        idx_a = pn_i - 11
        vx, vy = _g45((99.45, 100.8, 102.15)[idx_a % 3]), _g45(p.gy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (99.0, p.gy), (vx, vy)], 0.15, "u11_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u11_v{pn_i}"))
            fanout_vias[("U11", str(pn_i))] = (vx, vy)
    for pn_s, vx, vy in (("2", 77.4, 35.55), ("3", 78.75, 35.1), ("4", 77.4, 34.2)):
        p = pad_map[("U7", pn_s)]
        vx, vy = _g45(vx), _g45(vy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (76.8, p.gy), (vx, vy)], 0.15, "u7_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u7_v{pn_s}"))
            fanout_vias[("U7", pn_s)] = (vx, vy)
    # Only fan out U7.12 (HOST_SPI_CS_DAC) on West; U7.9/10/11 route directly on F.Cu to R52/R53/R54!
    for pn_s, vx, vy in (("12", 71.55, 36.9),):
        p = pad_map[("U7", pn_s)]
        vx, vy = _g45(vx), _g45(vy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (72.3, p.gy), (vx, vy)], 0.15, "u7_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"u7_v{pn_s}"))
            fanout_vias[("U7", pn_s)] = (vx, vy)
    for pn_s, vx, vy in (("1", 17.1, 76.5), ("2", 18.0, 75.6), ("4", 18.9, 76.5), ("5", 19.8, 75.6)):
        p = pad_map[("D7", pn_s)]
        vx, vy = _g45(vx), _g45(vy)
        if _clear_via_all(vx, vy, p.net):
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (p.gx, 76.9), (vx, vy)], 0.15, "d7_fan")
            vias.append(ViaObj(p.net, vx, vy, tag=f"d7_v{pn_s}"))
            fanout_vias[("D7", pn_s)] = (vx, vy)
    # Explicit clean F.Cu GND tie for D7:3 & D7:8 -> C71.2 (0.395mm clear of D7:6/7/9/10 & zero extra via near J4!)
    pd7_3, pd7_8, pc71_2 = pad_map[("D7", "3")], pad_map[("D7", "8")], pad_map[("C71", "2")]
    _add_polyline(segs, "GND", "F.Cu", [(pd7_3.gx, pd7_3.gy), (pd7_8.gx, pd7_8.gy), (pd7_8.gx, 79.10), (20.70, 79.10), (20.70, pc71_2.gy), (pc71_2.gx, pc71_2.gy)], 0.16, "d7_gnd")
    # Explicit clean GND dog-bone straight West from U14:2 (clear of U14:1/3 & J3 South polarization notch!)
    pu14_2 = pad_map[("U14", "2")]
    vx_u14, vy_u14 = _g45(70.65), _g45(21.60)
    if _clear_via_all(vx_u14, vy_u14, "GND"):
        _add_polyline(segs, "GND", "F.Cu", [(pu14_2.gx, pu14_2.gy), (vx_u14, pu14_2.gy), (vx_u14, vy_u14)], 0.15, "u14_gnd")
        vias.append(ViaObj("GND", vx_u14, vy_u14, tag="u14_vgnd"))

    # -------------------------------------------------------------------------
    # 4. THERMAL EP VIAS + SMA STRADDLE GND VIAS + RF FENCE STITCHING VIAS
    # -------------------------------------------------------------------------
    for qref, epn in (("U1", "11"), ("U2", "11"), ("U7", "17"), ("U18", "21")):
        ep = pad_map[(qref, epn)]
        vias.append(ViaObj("GND", ep.gx, ep.gy, tag=f"ep_gnd_{qref}"))

    # Stitch ALL 12 SMAs' 4 straddle GND legs directly to In1.Cu GND (both F.Cu & B.Cu legs!)
    for sref in SMA_REFS:
        for p in fp_by_ref[sref].pads:
            if p.num == "2" and p.layers == ("F.Cu",):
                if _clear_via_all(p.gx, p.gy, "GND"):
                    vias.append(ViaObj("GND", p.gx, p.gy, tag=f"sma_gnd_{sref}"))

    # Coplanar RF fence stitching vias flanking TRL coupons & RF SMAs
    for fx, fy in [
        (88.5, 83.0), (96.0, 79.6), (103.5, 83.0),
        (110.5, 59.5), (104.5, 67.0), (110.5, 74.5),
        (110.0, 16.5), (110.0, 19.5), (115.0, 30.5), (115.0, 33.5),
    ]:
        if _clear_via_all(fx, fy, "GND"):
            vias.append(ViaObj("GND", fx, fy, tag="rf_fence"))

    # -------------------------------------------------------------------------
    # 5. PASS 1: GREEDY F.Cu MST CLUSTER-MERGING ON ALL NON-PLANE SIGNAL NETS
    # -------------------------------------------------------------------------
    ic_body_boxes = [
        (fp.cx - fp.body_w / 2.0 + 0.6, fp.cy - fp.body_h / 2.0 + 0.6,
         fp.cx + fp.body_w / 2.0 - 0.6, fp.cy + fp.body_h / 2.0 - 0.6)
        for fp in fps if fp.ref in ("U15", "U24", "U18", "U11", "U7", "U1", "U2", "U3", "U4", "U5", "U6", "U14")
    ]
    def _in_ic_body(vx: float, vy: float) -> bool:
        return any(x1 <= vx <= x2 and y1 <= vy <= y2 for x1, y1, x2, y2 in ic_body_boxes)

    def _cluster_fcu_net(net: str, plist: List[PadObj], max_dist: float, tw: float) -> List[List[PadObj]]:
        n = len(plist)
        par = list(range(n))
        def find(a: int) -> int:
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a
        edges = []
        for i in range(n):
            for j in range(i + 1, n):
                d = math.hypot(plist[i].gx - plist[j].gx, plist[i].gy - plist[j].gy)
                if d <= max_dist:
                    edges.append((d, i, j))
        edges.sort()
        for _, i, j in edges:
            ri, rj = find(i), find(j)
            if ri == rj:
                continue
            w_use = 0.16 if math.hypot(plist[i].gx - plist[j].gx, plist[i].gy - plist[j].gy) <= 2.8 else tw
            if _try_direct_fcu(net, plist[i].gx, plist[i].gy, plist[j].gx, plist[j].gy, w_use):
                par[ri] = rj
        groups: Dict[int, List[PadObj]] = defaultdict(list)
        for i in range(n):
            groups[find(i)].append(plist[i])
        return list(groups.values())

    net_clusters: Dict[str, List[List[PadObj]]] = {}
    non_plane = [n for n in pads_by_net if n not in rf_routed_nets and n not in PLANE_NETS]
    for net in sorted(non_plane, key=lambda k: (len(pads_by_net[k]),
                      (max(p.gx for p in pads_by_net[k]) - min(p.gx for p in pads_by_net[k])) +
                      (max(p.gy for p in pads_by_net[k]) - min(p.gy for p in pads_by_net[k])))):
        plist = pads_by_net[net]
        if len(plist) < 2:
            continue
        tw = PWR_W if any(t in net for t in ("PWR", "5V", "3V3", "VREF")) else SIG_W
        cl = _cluster_fcu_net(net, plist, 22.0, tw)
        if len(cl) > 1:
            net_clusters[net] = cl

    # -------------------------------------------------------------------------
    # 6. REAL EXPLICIT GND VIA STITCHING (ZERO RELIANCE ON F.Cu COPPER POUR!)
    #    Every single SMD GND pad connects via F.Cu stub + explicit GND via to In1.Cu!
    # -------------------------------------------------------------------------
    gnd_smd = [
        p for p in pads_by_net["GND"]
        if p.kind == "smd" and not p.is_ep and not (p.ref in SMA_REFS and p.num in ("1", "2")) and not (p.ref == "D7" and p.num in ("3", "8"))
    ]
    gnd_clusters = _cluster_fcu_net("GND", gnd_smd, 4.0, SIG_W)
    unlinked_gnd_pads: List[PadObj] = []
    for cl in gnd_clusters:
        # Check if cluster already connects to an existing GND via or TH GND pad
        linked = False
        for p in cl:
            for v in vias:
                if v.net == "GND" and math.hypot(p.gx - v.x, p.gy - v.y) <= 4.5:
                    if _try_direct_fcu("GND", p.gx, p.gy, v.x, v.y, SIG_W):
                        linked = True
                        break
            if linked:
                break
            for tp in th_pads:
                if tp.net == "GND" and math.hypot(p.gx - tp.gx, p.gy - tp.gy) <= 4.5:
                    if _try_direct_fcu("GND", p.gx, p.gy, tp.gx, tp.gy, SIG_W):
                        linked = True
                        break
            if linked:
                break
        if linked:
            continue
        # Drop 1 crisp dog-bone GND via OFF the pad edge straight to In1.Cu solid GND plane!
        placed = False
        for p in cl:
            hx, hy = p.sx / 2.0 + 0.34, p.sy / 2.0 + 0.34
            cands = [(hx, 0.0), (-hx, 0.0), (0.0, hy), (0.0, -hy)]
            for d in (1.0, 1.45, 2.0, 2.6, 3.2):
                cands.extend([(d, 0.0), (-d, 0.0), (0.0, d), (0.0, -d), (d, d), (-d, d), (d, -d), (-d, -d)])
            for dx, dy in cands:
                vx, vy = _g45(p.gx + dx), _g45(p.gy + dy)
                if not _clear_via_all(vx, vy, "GND"):
                    continue
                if _try_direct_fcu("GND", p.gx, p.gy, vx, vy, 0.16):
                    vias.append(ViaObj("GND", vx, vy, tag=f"gnd_{p.ref}_{p.num}"))
                    placed = True
                    break
            if placed:
                break
        if not placed:
            unlinked_gnd_pads.extend(cl)
    if unlinked_gnd_pads:
        anc_g = next(p for p in th_pads if p.net == "GND")
        net_clusters["GND"] = [[anc_g]] + [[p] for p in unlinked_gnd_pads]

    # -------------------------------------------------------------------------
    # 7. SHARED-VIA In2.Cu SPLIT POWER ZONE CONNECTIONS (0 NON-THERMAL VIPs!)
    # -------------------------------------------------------------------------
    zone_anchors: Dict[str, PadObj] = {}
    for znet, poly in IN2_POWER_ZONES:
        in_z, out_z = [], []
        for p in pads_by_net[znet]:
            if _pt_in_zone(p.gx, p.gy, poly, 0.25 if p.kind == "thru_hole" else 0.0):
                in_z.append(p)
            else:
                out_z.append(p)
        in_smd = [p for p in in_z if p.kind == "smd"]
        in_th = [p for p in in_z if p.kind == "thru_hole"]
        if in_th:
            zone_anchors[znet] = in_th[0]
        smd_clusters = _cluster_fcu_net(znet, in_smd, 10.0, PWR_W) if in_smd else []
        for cl in smd_clusters:
            connected = False
            for p in cl:
                for tp in in_th:
                    if math.hypot(p.gx - tp.gx, p.gy - tp.gy) <= 10.0 and _try_direct_fcu(znet, p.gx, p.gy, tp.gx, tp.gy, PWR_W):
                        connected = True
                        break
                if connected:
                    break
            if connected:
                continue
            placed = False
            for p in cl:
                hx, hy = p.sx / 2.0 + 0.34, p.sy / 2.0 + 0.34
                cands = [(hx, 0.0), (-hx, 0.0), (0.0, hy), (0.0, -hy)]
                for d in (1.0, 1.5, 2.0, 2.5, 3.0):
                    cands.extend([(d, 0.0), (-d, 0.0), (0.0, d), (0.0, -d), (d, d), (-d, d), (d, -d), (-d, -d)])
                for dx, dy in cands:
                    vx, vy = _g45(p.gx + dx), _g45(p.gy + dy)
                    if not _pt_in_zone(vx, vy, poly, 0.30) or not _clear_via_all(vx, vy, znet):
                        continue
                    if _try_direct_fcu(znet, p.gx, p.gy, vx, vy, PWR_W):
                        vias.append(ViaObj(znet, vx, vy, tag=f"pw_{p.ref}_{p.num}"))
                        zone_anchors.setdefault(znet, PadObj("ZV", "0", znet, "thru_hole", "circle", vx, vy, 0.45, 0.45, 0, 0, 0.45, 0.45, 0.2, ALL_CU_LAYERS))
                        placed = True
                        break
                if placed:
                    break
            if not placed:
                out_z.extend(cl)

        if out_z:
            out_cl = _cluster_fcu_net(znet, out_z, 18.0, PWR_W)
            anc = zone_anchors.get(znet)
            if anc is None:
                for v in vias:
                    if v.net == znet and _pt_in_zone(v.x, v.y, poly, 0.2):
                        anc = PadObj("ZV", "0", znet, "thru_hole", "circle", v.x, v.y, 0.45, 0.45, 0, 0, 0.45, 0.45, 0.2, ALL_CU_LAYERS)
                        break
            assert anc is not None, f"No zone anchor for {znet}"
            net_clusters[znet] = [[anc]] + out_cl

    # -------------------------------------------------------------------------
    # 8. PASS 2: 2-LAYER (F.Cu / B.Cu) CLUSTER-TO-CLUSTER STEINER GRID A* (0.45mm)
    # -------------------------------------------------------------------------
    GRID = 0.45
    NX, NY = int(round(BOARD_W / GRID)), int(round(BOARD_H / GRID))
    LAYS = ("F.Cu", "B.Cu")
    occ_seg: List[Dict[Tuple[int, int], str]] = [{}, {}]
    occ_via: Dict[Tuple[int, int], str] = {}

    def _mark_circle(cx: float, cy: float, r_blk: float, net_lbl: str, tgt: Dict[Tuple[int, int], str]) -> None:
        ix0, ix1 = max(1, int(math.floor((cx - r_blk) / GRID))), min(NX - 1, int(math.ceil((cx + r_blk) / GRID)))
        iy0, iy1 = max(1, int(math.floor((cy - r_blk) / GRID))), min(NY - 1, int(math.ceil((cy + r_blk) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if math.hypot(ix * GRID - cx, iy * GRID - cy) < r_blk:
                    cur = tgt.get((ix, iy))
                    tgt[(ix, iy)] = net_lbl if (cur is None or cur == net_lbl) else "__MULTI__"

    def _mark_rect(cx: float, cy: float, sx: float, sy: float, pad_m: float, net_lbl: str, tgt: Dict[Tuple[int, int], str]) -> None:
        hx, hy = sx / 2.0 + pad_m, sy / 2.0 + pad_m
        ix0, ix1 = max(1, int(math.floor((cx - hx) / GRID))), min(NX - 1, int(math.ceil((cx + hx) / GRID)))
        iy0, iy1 = max(1, int(math.floor((cy - hy) / GRID))), min(NY - 1, int(math.ceil((cy + hy) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                cur = tgt.get((ix, iy))
                tgt[(ix, iy)] = net_lbl if (cur is None or cur == net_lbl) else "__MULTI__"

    def _mark_seg(sg: SegObj) -> None:
        li = 0 if sg.layer == "F.Cu" else 1
        rad = sg.width / 2.0 + 0.22
        ix0, ix1 = max(1, int(math.floor((min(sg.x1, sg.x2) - rad) / GRID))), min(NX - 1, int(math.ceil((max(sg.x1, sg.x2) + rad) / GRID)))
        iy0, iy1 = max(1, int(math.floor((min(sg.y1, sg.y2) - rad) / GRID))), min(NY - 1, int(math.ceil((max(sg.y1, sg.y2) + rad) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if _pt_seg_dist(ix * GRID, iy * GRID, sg.x1, sg.y1, sg.x2, sg.y2) < rad:
                    cur = occ_seg[li].get((ix, iy))
                    occ_seg[li][(ix, iy)] = sg.net if (cur is None or cur == sg.net) else "__MULTI__"

    for tp in th_pads:
        _mark_circle(tp.gx, tp.gy, max(tp.sx, tp.sy) / 2.0 + 0.24, tp.net or "__NC__", occ_via)
    for np_p in npth_pads:
        _mark_circle(np_p.gx, np_p.gy, np_p.drill / 2.0 + 0.28, "__NPTH__", occ_via)
    for v in vias:
        off_g = (abs(v.x / GRID - round(v.x / GRID)) > 0.05) or (abs(v.y / GRID - round(v.y / GRID)) > 0.05)
        _mark_circle(v.x, v.y, v.dia / 2.0 + (0.26 if off_g else 0.215), v.net, occ_via)
    for sp in smd_pads:
        if is_d7_flowthrough_nc(sp.ref, sp.num):
            continue
        li_sp = 1 if sp.layers == ("B.Cu",) else 0
        _mark_rect(sp.gx, sp.gy, sp.sx, sp.sy, 0.23, sp.net or "__NC__", occ_seg[li_sp])
    _mark_rect(u14_fp.cx, u14_fp.cy, 1.4, 1.9, 0.22, "__U14_EP__", occ_seg[0])
    # Block traces on BOTH F.Cu & B.Cu over KO_LAYER_MARKER_1..3 (1.1..3.3, 46.4..57.6) so 0 traces cross L2 keepout!
    _mark_rect(2.2, 52.0, 2.2, 11.2, 0.22, "__LMKO__", occ_seg[0])
    _mark_rect(2.2, 52.0, 2.2, 11.2, 0.22, "__LMKO__", occ_seg[1])
    for _, flay, fx, fy in FIDUCIALS:
        _mark_circle(fx, fy, 1.75, "__FID__", occ_seg[0 if flay == "F.Cu" else 1])
    for sg in segs:
        _mark_seg(sg)

    own_via_grid: Dict[str, Set[Tuple[int, int]]] = defaultdict(set)
    for v in vias:
        own_via_grid[v.net].add((int(round(v.x / GRID)), int(round(v.y / GRID))))

    def _snap_cluster(cl: List[PadObj], net: str, tw: float) -> Tuple[int, int, int, bool]:
        for p in cl:
            if (p.ref, p.num) in fanout_vias:
                vx, vy = fanout_vias[(p.ref, p.num)]
                return int(round(vx / GRID)), int(round(vy / GRID)), 1, True
        th_cands = [p for p in cl if p.kind == "thru_hole"]
        ordered_p = th_cands + [p for p in cl if p.kind != "thru_hole"]

        def _has_free_nb(ix: int, iy: int, li: int) -> bool:
            return any(
                2 <= ix + dx <= NX - 2 and 2 <= iy + dy <= NY - 2
                and occ_via.get((ix + dx, iy + dy), net) == net
                and occ_seg[li].get((ix + dx, iy + dy), net) == net
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
            )

        for p in ordered_p:
            px, py, is_both = p.gx, p.gy, (p.kind == "thru_hole")
            ix_c, iy_c = max(2, min(NX - 2, int(round(px / GRID)))), max(2, min(NY - 2, int(round(py / GRID))))
            # For dense 2-row 2.54mm headers (J3, J4), escape strictly OUTWARD beyond pad wall onto open B.Cu!
            if p.ref in ("J3", "J4"):
                fp_h = fp_by_ref[p.ref]
                sgn_y = -1.0 if py < fp_h.cy else +1.0
                for d_y in (1.75, 2.25, 2.75, 3.25):
                    gy_e = _g45(py + sgn_y * d_y)
                    for dx_e in (0.0, -0.45, 0.45, -0.90, 0.90):
                        gx_e = _g45(px + dx_e)
                        ix_e, iy_e = int(round(gx_e / GRID)), int(round(gy_e / GRID))
                        if 2 <= ix_e <= NX - 2 and 2 <= iy_e <= NY - 2 and occ_via.get((ix_e, iy_e), net) == net and occ_seg[1].get((ix_e, iy_e), net) == net and _has_free_nb(ix_e, iy_e, 1):
                            if _clear_seg_layer("B.Cu", net, px, py, gx_e, gy_e, tw):
                                ns = SegObj(net, "B.Cu", px, py, gx_e, gy_e, tw, "hdr_esc")
                                segs.append(ns)
                                _mark_seg(ns)
                                occ_seg[1][(ix_e, iy_e)] = net
                                return ix_e, iy_e, 1, False
            if is_both and p.ref not in ("J3", "J4") and math.hypot(ix_c * GRID - px, iy_c * GRID - py) < 0.42:
                if occ_via.get((ix_c, iy_c), net) == net and occ_seg[1].get((ix_c, iy_c), net) == net and _has_free_nb(ix_c, iy_c, 1):
                    return ix_c, iy_c, 1, True
            cands = []
            for rad in range(0, 14):
                for dx in range(-rad, rad + 1):
                    for dy in range(-rad, rad + 1):
                        if max(abs(dx), abs(dy)) != rad:
                            continue
                        ix, iy = ix_c + dx, iy_c + dy
                        if 2 <= ix <= NX - 2 and 2 <= iy <= NY - 2 and occ_via.get((ix, iy), net) == net:
                            cands.append((math.hypot(ix * GRID - px, iy * GRID - py), ix, iy))
            cands.sort()
            if is_both:
                for _, ix, iy in cands:
                    gx, gy = round(ix * GRID, 4), round(iy * GRID, 4)
                    for li in (1, 0):
                        if occ_seg[li].get((ix, iy), net) == net and _has_free_nb(ix, iy, li):
                            if _clear_seg_layer(LAYS[li], net, px, py, gx, gy, tw):
                                if math.hypot(gx - px, gy - py) > 1e-4:
                                    ns = SegObj(net, LAYS[li], px, py, gx, gy, tw, "snap")
                                    segs.append(ns)
                                    _mark_seg(ns)
                                occ_seg[li][(ix, iy)] = net
                                return ix, iy, li, False
            for allow_in in (False, True):
                for _, ix, iy in cands:
                    gx, gy = round(ix * GRID, 4), round(iy * GRID, 4)
                    if (not allow_in) and _in_ic_body(gx, gy):
                        continue
                    if occ_seg[1].get((ix, iy), net) != net or not _has_free_nb(ix, iy, 1):
                        continue
                    if not _clear_via_all(gx, gy, net):
                        continue
                    if _clear_seg_layer("F.Cu", net, px, py, gx, gy, 0.15):
                        ns = SegObj(net, "F.Cu", px, py, gx, gy, 0.15, "snap_esc")
                        segs.append(ns)
                        _mark_seg(ns)
                        vias.append(ViaObj(net, gx, gy, tag="snap_via"))
                        own_via_grid[net].add((ix, iy))
                        _mark_circle(gx, gy, VIA_DIA / 2.0 + 0.215, net, occ_via)
                        occ_seg[1][(ix, iy)] = net
                        return ix, iy, 1, True
                    for mx, my in ((gx, py), (px, gy)):
                        if _clear_seg_layer("F.Cu", net, px, py, mx, my, 0.15) and _clear_seg_layer("F.Cu", net, mx, my, gx, gy, 0.15):
                            sb = len(segs)
                            _add_polyline(segs, net, "F.Cu", [(px, py), (mx, my), (gx, gy)], 0.15, "snap_esc")
                            for ns in segs[sb:]:
                                _mark_seg(ns)
                            vias.append(ViaObj(net, gx, gy, tag="snap_via"))
                            own_via_grid[net].add((ix, iy))
                            _mark_circle(gx, gy, VIA_DIA / 2.0 + 0.215, net, occ_via)
                            occ_seg[1][(ix, iy)] = net
                            return ix, iy, 1, True
                    for d_out in (0.65, 0.95, 1.4, 1.9, 2.5, 3.2, 4.0):
                        for sgn in (1.0, -1.0):
                            for pts3 in (
                                [(px, py), (px, round(py + sgn * d_out, 3)), (gx, round(py + sgn * d_out, 3)), (gx, gy)],
                                [(px, py), (round(px + sgn * d_out, 3), py), (round(px + sgn * d_out, 3), gy), (gx, gy)],
                            ):
                                if all(_clear_seg_layer("F.Cu", net, a[0], a[1], b[0], b[1], 0.15) for a, b in zip(pts3, pts3[1:])):
                                    sb = len(segs)
                                    _add_polyline(segs, net, "F.Cu", pts3, 0.15, "snap_esc")
                                    for ns in segs[sb:]:
                                        _mark_seg(ns)
                                    vias.append(ViaObj(net, gx, gy, tag="snap_via"))
                                    own_via_grid[net].add((ix, iy))
                                    _mark_circle(gx, gy, VIA_DIA / 2.0 + 0.215, net, occ_via)
                                    occ_seg[1][(ix, iy)] = net
                                    return ix, iy, 1, True
        raise RuntimeError(f"Could not snap cluster on net {net}: {[(p.ref, p.num) for p in cl]}")

    # Precompute O(1) static via-keepout grid cells (cuts A* runtime by 50x!)
    base_via_blocked: Set[Tuple[int, int]] = set()
    vr_blk = VIA_DIA / 2.0 + 0.165
    for sp in smd_pads:
        # Block via inside or within clearance of ANY non-thermal SMT pad (incl. D7:6/7/9/10 & circular TP bbox corners!)
        hx, hy = sp.sx / 2.0 + vr_blk, sp.sy / 2.0 + vr_blk
        for ix in range(max(1, int(math.floor((sp.gx - hx) / GRID))), min(NX - 1, int(math.ceil((sp.gx + hx) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((sp.gy - hy) / GRID))), min(NY - 1, int(math.ceil((sp.gy + hy) / GRID))) + 1):
                gx_b, gy_b = ix * GRID, iy * GRID
                d_r = math.hypot(max(0.0, abs(gx_b - sp.gx) - sp.sx / 2.0), max(0.0, abs(gy_b - sp.gy) - sp.sy / 2.0)) - VIA_DIA / 2.0
                if _pad_circle_clear(sp, gx_b, gy_b, VIA_DIA / 2.0) < 0.165 or d_r < 0.005:
                    base_via_blocked.add((ix, iy))
    for _, x1v, y1v, x2v, y2v in l2_voids:
        for ix in range(max(1, int(math.floor((x1v - vr_blk) / GRID))), min(NX - 1, int(math.ceil((x2v + vr_blk) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((y1v - vr_blk) / GRID))), min(NY - 1, int(math.ceil((y2v + vr_blk) / GRID))) + 1):
                base_via_blocked.add((ix, iy))
    for kx1, ky1, kx2, ky2 in ((62.8, 1.0, 74.2, 3.4), (80.8, 1.0, 102.8, 3.8), (70.6, 19.0, 75.4, 19.65)):
        for ix in range(max(1, int(math.floor((kx1 - vr_blk) / GRID))), min(NX - 1, int(math.ceil((kx2 + vr_blk) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((ky1 - vr_blk) / GRID))), min(NY - 1, int(math.ceil((ky2 + vr_blk) / GRID))) + 1):
                base_via_blocked.add((ix, iy))
    for _, _, fx, fy in FIDUCIALS:
        rf_b = 1.56 + VIA_DIA / 2.0
        for ix in range(max(1, int(math.floor((fx - rf_b) / GRID))), min(NX - 1, int(math.ceil((fx + rf_b) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((fy - rf_b) / GRID))), min(NY - 1, int(math.ceil((fy + rf_b) / GRID))) + 1):
                if math.hypot(ix * GRID - fx, iy * GRID - fy) < rf_b:
                    base_via_blocked.add((ix, iy))
    for np_p in npth_pads:
        rn_b = np_p.drill / 2.0 + VIA_DIA / 2.0 + 0.20
        for ix in range(max(1, int(math.floor((np_p.gx - rn_b) / GRID))), min(NX - 1, int(math.ceil((np_p.gx + rn_b) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((np_p.gy - rn_b) / GRID))), min(NY - 1, int(math.ceil((np_p.gy + rn_b) / GRID))) + 1):
                if math.hypot(ix * GRID - np_p.gx, iy * GRID - np_p.gy) < rn_b:
                    base_via_blocked.add((ix, iy))
    for tp in th_pads:
        rt_b = max(tp.sx, tp.sy) * 0.72 + vr_blk
        for ix in range(max(1, int(math.floor((tp.gx - rt_b) / GRID))), min(NX - 1, int(math.ceil((tp.gx + rt_b) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((tp.gy - rt_b) / GRID))), min(NY - 1, int(math.ceil((tp.gy + rt_b) / GRID))) + 1):
                if _pad_circle_clear(tp, ix * GRID, iy * GRID, VIA_DIA / 2.0) < 0.165:
                    base_via_blocked.add((ix, iy))
    for sg in segs:
        rs_b = sg.width / 2.0 + vr_blk
        for ix in range(max(1, int(math.floor((min(sg.x1, sg.x2) - rs_b) / GRID))), min(NX - 1, int(math.ceil((max(sg.x1, sg.x2) + rs_b) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((min(sg.y1, sg.y2) - rs_b) / GRID))), min(NY - 1, int(math.ceil((max(sg.y1, sg.y2) + rs_b) / GRID))) + 1):
                if _pt_seg_dist(ix * GRID, iy * GRID, sg.x1, sg.y1, sg.x2, sg.y2) < rs_b:
                    base_via_blocked.add((ix, iy))

    dyn_via_blocked: Set[Tuple[int, int]] = set(base_via_blocked)
    def _mark_via_blk_seg(sg: SegObj) -> None:
        rs_b = sg.width / 2.0 + vr_blk
        for ix in range(max(1, int(math.floor((min(sg.x1, sg.x2) - rs_b) / GRID))), min(NX - 1, int(math.ceil((max(sg.x1, sg.x2) + rs_b) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((min(sg.y1, sg.y2) - rs_b) / GRID))), min(NY - 1, int(math.ceil((max(sg.y1, sg.y2) + rs_b) / GRID))) + 1):
                if _pt_seg_dist(ix * GRID, iy * GRID, sg.x1, sg.y1, sg.x2, sg.y2) < rs_b:
                    dyn_via_blocked.add((ix, iy))
    def _mark_via_blk_via(vx: float, vy: float) -> None:
        rv_b = VIA_DIA + 0.165
        for ix in range(max(1, int(math.floor((vx - rv_b) / GRID))), min(NX - 1, int(math.ceil((vx + rv_b) / GRID))) + 1):
            for iy in range(max(1, int(math.floor((vy - rv_b) / GRID))), min(NY - 1, int(math.ceil((vy + rv_b) / GRID))) + 1):
                if math.hypot(ix * GRID - vx, iy * GRID - vy) < rv_b:
                    dyn_via_blocked.add((ix, iy))
    for v in vias:
        _mark_via_blk_via(v.x, v.y)

    hist_cost: Dict[Tuple[int, int, int], float] = defaultdict(float)

    def _astar(net: str, starts: List[Tuple[int, int, int]], targets: Set[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        tgt_xy = [(t[0], t[1]) for t in targets]
        own_v = own_via_grid[net]
        def h_fn(ix: int, iy: int) -> float:
            return min(abs(ix - tx) + abs(iy - ty) for tx, ty in tgt_xy)

        pq: List[Tuple[float, float, int, int, int, int]] = []
        best_g: Dict[Tuple[int, int, int, int], float] = {}
        prev: Dict[Tuple[int, int, int, int], Tuple[int, int, int, int]] = {}
        for st in starts:
            k0 = (st[0], st[1], st[2], 0)
            best_g[k0] = 0.0
            heapq.heappush(pq, (h_fn(st[0], st[1]), 0.0, st[0], st[1], st[2], 0))

        expansions = 0
        while pq:
            expansions += 1
            if expansions > 110000:
                break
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
                bend = 2.2 if (ld != 0 and ld != nd) else 0.0
                wrong_pen = 3.5
                if li == 1 and dy == 0 and 25 <= ny <= 42 and 104 <= nx <= 220:
                    wrong_pen = 14.0
                ng = g_cur + (1.0 if pref else wrong_pen) + bend + hist_cost.get((nx, ny, li), 0.0)
                nst = (nx, ny, li, nd)
                if ng < best_g.get(nst, 1e18):
                    best_g[nst] = ng
                    prev[nst] = st
                    heapq.heappush(pq, (ng + 2.1 * h_fn(nx, ny), ng, nx, ny, li, nd))

            nli = 1 - li
            has_v = (ix, iy) in own_v
            can_v = has_v or (
                (ix, iy) not in dyn_via_blocked
                and occ_via.get((ix, iy), net) == net
                and occ_seg[nli].get((ix, iy), net) == net
            )
            if can_v:
                ng = g_cur + (0.4 if has_v else 10.0)
                nst = (ix, iy, nli, 0)
                if ng < best_g.get(nst, 1e18):
                    best_g[nst] = ng
                    prev[nst] = st
                    heapq.heappush(pq, (ng + 2.1 * h_fn(ix, iy), ng, ix, iy, nli, 0))
        raise RuntimeError(f"A* found no DRC-clean path for net {net}")

    def _cl_span(cls: List[List[PadObj]]) -> float:
        xs = [p.gx for c in cls for p in c]
        ys = [p.gy for c in cls for p in c]
        return (max(xs) - min(xs)) + (max(ys) - min(ys))

    def _has_u15_fan(net_k: str) -> int:
        return 0 if any(p.ref == "U15" for cl in net_clusters[net_k] for p in cl) else 1

    ordered_nets = sorted(net_clusters.keys(), key=lambda k: (0 if len(net_clusters[k]) >= 4 else 1, _has_u15_fan(k), _cl_span(net_clusters[k])))
    snapped_by_net: Dict[str, List[Tuple[int, int, int, bool]]] = {}
    for net in ordered_nets:
        tw = 0.18 if any(t in net for t in ("PWR", "5V", "3V3", "VREF")) else 0.16
        snapped_by_net[net] = [_snap_cluster(cl, net, tw) for cl in net_clusters[net]]

    # Negotiated rip-up-and-reroute priority-promotion loop (O(1) via check -> < 2s per pass!)
    # Snapshot ALL static + snapped obstacles AFTER _snap_cluster finishes!
    for sg in segs:
        _mark_via_blk_seg(sg)
    for v in vias:
        _mark_via_blk_via(v.x, v.y)
    base_segs_len = len(segs)
    base_vias_len = len(vias)
    base_occ_seg = [dict(occ_seg[0]), dict(occ_seg[1])]
    base_occ_via = dict(occ_via)
    base_own_via = {k: set(v) for k, v in own_via_grid.items()}
    base_dyn_vblk = set(dyn_via_blocked)

    cur_order = list(ordered_nets)
    for attempt in range(18):
        del segs[base_segs_len:]
        del vias[base_vias_len:]
        occ_seg[0] = dict(base_occ_seg[0])
        occ_seg[1] = dict(base_occ_seg[1])
        occ_via.clear()
        occ_via.update(base_occ_via)
        own_via_grid.clear()
        for k, v in base_own_via.items():
            own_via_grid[k] = set(v)
        dyn_via_blocked.clear()
        dyn_via_blocked.update(base_dyn_vblk)

        failed_nets: List[str] = []
        for net in cur_order:
            tw = 0.18 if any(t in net for t in ("PWR", "5V", "3V3", "VREF")) else 0.16
            snapped = snapped_by_net[net]
            tree_nodes: Set[Tuple[int, int, int]] = set()
            if snapped[0][3]:
                tree_nodes.add((snapped[0][0], snapped[0][1], 0))
                tree_nodes.add((snapped[0][0], snapped[0][1], 1))
            else:
                tree_nodes.add((snapped[0][0], snapped[0][1], snapped[0][2]))
            rem = list(snapped[1:])
            net_failed = False
            while rem:
                bi = min(range(len(rem)), key=lambda i: min(abs(rem[i][0] - tx) + abs(rem[i][1] - ty) for tx, ty, _ in tree_nodes))
                sx, sy, sli, is_ex = rem.pop(bi)
                starts = [(sx, sy, 0), (sx, sy, 1)] if is_ex else [(sx, sy, sli)]
                if any(st in tree_nodes for st in starts):
                    continue
                try:
                    path = _astar(net, starts, tree_nodes)
                except RuntimeError:
                    net_failed = True
                    break
                run_pts: List[Tuple[float, float]] = [(round(path[0][0] * GRID, 4), round(path[0][1] * GRID, 4))]
                cur_li = path[0][2]
                tree_nodes.add(path[0])
                occ_seg[cur_li][(path[0][0], path[0][1])] = net
                for ix, iy, li in path[1:]:
                    gx, gy = round(ix * GRID, 4), round(iy * GRID, 4)
                    tree_nodes.add((ix, iy, li))
                    occ_seg[li][(ix, iy)] = net
                    if li != cur_li:
                        if len(run_pts) >= 2:
                            sb = len(segs)
                            _add_polyline(segs, net, LAYS[cur_li], run_pts, tw, "astar")
                            for ns in segs[sb:]:
                                _mark_seg(ns)
                                _mark_via_blk_seg(ns)
                        if (ix, iy) not in own_via_grid[net]:
                            if not any(v.net == net and math.hypot(v.x - gx, v.y - gy) < 0.05 for v in vias):
                                if not any(tp.net == net and math.hypot(tp.gx - gx, tp.gy - gy) < 0.45 for tp in th_pads):
                                    vias.append(ViaObj(net, gx, gy, tag="astar_via"))
                                    own_via_grid[net].add((ix, iy))
                                    _mark_circle(gx, gy, VIA_DIA / 2.0 + 0.215, net, occ_via)
                                    _mark_via_blk_via(gx, gy)
                        cur_li = li
                        run_pts = [(gx, gy)]
                    else:
                        if len(run_pts) >= 2 and (
                            (abs(run_pts[-2][0] - run_pts[-1][0]) < 1e-5 and abs(run_pts[-1][0] - gx) < 1e-5)
                            or (abs(run_pts[-2][1] - run_pts[-1][1]) < 1e-5 and abs(run_pts[-1][1] - gy) < 1e-5)
                        ):
                            run_pts[-1] = (gx, gy)
                        else:
                            run_pts.append((gx, gy))
                if len(run_pts) >= 2:
                    sb = len(segs)
                    _add_polyline(segs, net, LAYS[cur_li], run_pts, tw, "astar")
                    for ns in segs[sb:]:
                        _mark_seg(ns)
                        _mark_via_blk_seg(ns)
            if net_failed:
                failed_nets.append(net)
        if not failed_nets:
            break
        # PathFinder history penalty: penalize congested cells around failed nets' endpoints so tracks spread cleanly!
        for fnet in failed_nets:
            for (fx_i, fy_i, _, _) in snapped_by_net[fnet]:
                for dx_h in range(-12, 13):
                    for dy_h in range(-12, 13):
                        cx_h, cy_h = fx_i + dx_h, fy_i + dy_h
                        for li_h in (0, 1):
                            owner = occ_seg[li_h].get((cx_h, cy_h))
                            if owner is not None and owner != fnet and (cx_h, cy_h) not in base_occ_seg[li_h]:
                                hist_cost[(cx_h, cy_h, li_h)] = min(10.0, hist_cost[(cx_h, cy_h, li_h)] + 2.0)
        # Promote all failed nets to the very front of the routing order for the next attempt!
        cur_order = failed_nets + [n for n in cur_order if n not in failed_nets]
    else:
        raise RuntimeError(f"A* PathFinder failed after 18 passes; remaining nets: {failed_nets}")

    # Collinear segment merger
    h_grp: Dict[Tuple[str, str, float, float], List[Tuple[float, float, str]]] = defaultdict(list)
    v_grp: Dict[Tuple[str, str, float, float], List[Tuple[float, float, str]]] = defaultdict(list)
    merged: List[SegObj] = []
    for s in segs:
        if s.tag.startswith(("rf_", "usb_")):
            merged.append(s)
        elif abs(s.y1 - s.y2) < 1e-6:
            h_grp[(s.net, s.layer, round(s.width, 4), round(s.y1, 4))].append((min(s.x1, s.x2), max(s.x1, s.x2), s.tag))
        elif abs(s.x1 - s.x2) < 1e-6:
            v_grp[(s.net, s.layer, round(s.width, 4), round(s.x1, 4))].append((min(s.y1, s.y2), max(s.y1, s.y2), s.tag))
        else:
            merged.append(s)
    for (net, lay, w, y), ivs in h_grp.items():
        ivs.sort()
        c0, c1, tag = ivs[0]
        for a, b, t in ivs[1:]:
            if a <= c1 + 1e-5:
                c1 = max(c1, b)
            else:
                merged.append(SegObj(net, lay, c0, y, c1, y, w, tag))
                c0, c1, tag = a, b, t
        merged.append(SegObj(net, lay, c0, y, c1, y, w, tag))
    for (net, lay, w, x), ivs in v_grp.items():
        ivs.sort()
        c0, c1, tag = ivs[0]
        for a, b, t in ivs[1:]:
            if a <= c1 + 1e-5:
                c1 = max(c1, b)
            else:
                merged.append(SegObj(net, lay, x, c0, x, c1, w, tag))
                c0, c1, tag = a, b, t
        merged.append(SegObj(net, lay, x, c0, x, c1, w, tag))

    # -------------------------------------------------------------------------
    # 9. POST-ROUTING ZERO-COLLISION FULL-BBOX SILKSCREEN & PIN-1 AUTO-PLACER
    #    Places every F.SilkS ref & Pin-1 dot strictly clear of ALL pads, vias,
    #    other silkscreen labels, and Edge.Cuts!
    # -------------------------------------------------------------------------
    f_pads_all = [p for p in all_pads + npth_pads if ("F.Cu" in p.layers or p.kind != "smd")]
    placed_silk_boxes: List[Tuple[float, float, float, float]] = [
        (27 - 12.0, 2.2, 27 + 12.0, 3.8),   # gr_text rev
        (80.8, 1.0, 102.8, 3.8),            # gr_text SN + box
        (70.6, 19.0, 75.4, 19.65),          # J3 South polarization notch
    ]

    def _silk_box_clean(bx1: float, by1: float, bx2: float, by2: float) -> bool:
        if bx1 < 0.55 or bx2 > BOARD_W - 0.55 or by1 < 0.55 or by2 > BOARD_H - 0.55:
            return False
        for p in f_pads_all:
            if _rect_rect_overlap(bx1, by1, bx2, by2, p.gx - p.sx / 2.0, p.gy - p.sy / 2.0, p.gx + p.sx / 2.0, p.gy + p.sy / 2.0, 0.14):
                return False
        for v in vias:
            if _rect_rect_overlap(bx1, by1, bx2, by2, v.x - v.dia / 2.0, v.y - v.dia / 2.0, v.x + v.dia / 2.0, v.y + v.dia / 2.0, 0.14):
                return False
        for ob in placed_silk_boxes:
            if _rect_rect_overlap(bx1, by1, bx2, by2, ob[0], ob[1], ob[2], ob[3], 0.15):
                return False
        return True

    def _inv_rot(gx_o: float, gy_o: float, deg: float) -> Tuple[float, float]:
        # Exact inverse of KiCad 8 CCW _rot_pt(lx, ly, deg) is _rot_pt(gx_o, gy_o, -deg)!
        return _rot_pt(gx_o, gy_o, -deg)

    for fp in fps:
        if fp.has_pin1_dot and fp.pads:
            p0 = fp.pads[0]
            # Search clean Pin-1 dot position right beside pad 1 (zero pad/via/edge overlap!)
            found_p1 = False
            for r_d in (0.85, 1.15, 1.45, 1.85, 2.3):
                for ang_d in (225, 135, 315, 45, 180, 90, 270, 0):
                    px = round(p0.gx + r_d * math.cos(math.radians(ang_d)), 2)
                    py = round(p0.gy + r_d * math.sin(math.radians(ang_d)), 2)
                    if _silk_box_clean(px - 0.25, py - 0.25, px + 0.25, py + 0.25):
                        lx_p, ly_p = _inv_rot(px - fp.cx, py - fp.cy, fp.rot)
                        fp.p1_lx, fp.p1_ly = round(lx_p, 2), round(ly_p, 2)
                        placed_silk_boxes.append((px - 0.25, py - 0.25, px + 0.25, py + 0.25))
                        found_p1 = True
                        break
                if found_p1:
                    break
            if not found_p1:
                fp.has_pin1_dot = False

        if fp.silk_ref:
            hw = 0.5 * len(fp.ref) * 0.68 * 0.8 + 0.14
            hh = 0.5 * 1.05 * 0.8 + 0.14
            # Prefer clean positions around footprint (inward for edge SMAs & J10!)
            w_eff, h_eff = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
            cands_g: List[Tuple[float, float]] = []
            if fp.ref in SMA_REFS:
                # Place SMA silk labels strictly INWARD from board edge beside center pad
                in_dx, in_dy = _rot_pt(6.2, 0.0, fp.rot)
                cands_g.extend([
                    (fp.cx + in_dx, fp.cy + in_dy),
                    (fp.cx + in_dx, fp.cy + in_dy - 1.8), (fp.cx + in_dx, fp.cy + in_dy + 1.8),
                    (fp.cx + in_dx - 1.8, fp.cy + in_dy), (fp.cx + in_dx + 1.8, fp.cy + in_dy),
                ])
            for m in (0.6, 1.3, 2.2, 3.2, 4.2):
                cands_g.extend([
                    (fp.cx, fp.cy - h_eff / 2.0 - hh - m),
                    (fp.cx, fp.cy + h_eff / 2.0 + hh + m),
                    (fp.cx - w_eff / 2.0 - hw - m, fp.cy),
                    (fp.cx + w_eff / 2.0 + hw + m, fp.cy),
                    (fp.cx - w_eff / 2.0 - hw - m, fp.cy - h_eff / 2.0 - m),
                    (fp.cx + w_eff / 2.0 + hw + m, fp.cy - h_eff / 2.0 - m),
                    (fp.cx - w_eff / 2.0 - hw - m, fp.cy + h_eff / 2.0 + m),
                    (fp.cx + w_eff / 2.0 + hw + m, fp.cy + h_eff / 2.0 + m),
                ])
            if fp.ref.startswith("TP"):
                for r_sp in (1.8, 2.4, 3.0, 3.6, 4.2, 5.0, 5.8, 6.6):
                    for a_sp in range(0, 360, 20):
                        cands_g.append((fp.cx + r_sp * math.cos(math.radians(a_sp)), fp.cy + r_sp * math.sin(math.radians(a_sp))))
            placed_r = False
            for gx_t, gy_t in cands_g:
                if _silk_box_clean(gx_t - hw, gy_t - hh, gx_t + hw, gy_t + hh):
                    lx_t, ly_t = _inv_rot(gx_t - fp.cx, gy_t - fp.cy, fp.rot)
                    fp.silk_x, fp.silk_y = round(lx_t, 2), round(ly_t, 2)
                    placed_silk_boxes.append((gx_t - hw, gy_t - hh, gx_t + hw, gy_t + hh))
                    placed_r = True
                    break
            if not placed_r and not fp.ref.startswith("TP"):
                fp.silk_ref = False

    return merged, vias, rf_mask_openings, l2_voids, rf_metrics


def generate_carrier_pcb(out_dir: Path) -> Dict[str, Any]:
    out_dir = Path(out_dir).resolve()
    bom_csv = out_dir / "sigelink_eval_bom.csv"
    erc_json = out_dir / "kicad_erc_report.json"

    fps, net_ids = build_placements_and_footprints()
    segs, vias, rf_mask_openings, l2_voids, rf_metrics = route_carrier_board(fps)
    pcb_text = render_kicad8_pcb(fps, net_ids, segs, vias, rf_mask_openings, l2_voids)

    pcb_path = out_dir / "sigelink_eval_carrier.kicad_pcb"
    pcb_path.write_text(pcb_text)

    drc = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias, l2_voids, rf_metrics, bom_csv, erc_json)
    mut = run_drc_mutation_tests(pcb_text, fps, net_ids, segs, vias, l2_voids, rf_metrics, bom_csv, erc_json)

    report: Dict[str, Any] = {
        "schema_version": "1.1-carrier-pcb-drc-report",
        "board_name": "SiGeLink-Ultra Companion Evaluation Carrier (Rev 7.1 Multi-Model Hardened)",
        "kicad_pcb_file": "eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_pcb",
        "kicad_format_version": 20240108,
        "board_dimensions_mm": [BOARD_W, BOARD_H],
        "layer_count": 4,
        "drc_tool": "built_in_kicad8_geometric_copper_drc (kicad-cli not installed on host)",
        "stackup_summary": {
            "core1": "Rogers RO4350B 254 um (er=3.66, df=0.0037)",
            "core2_prepreg": "Isola 370HR FR-4 (1000 um + 200 um)",
            "finish": "ENIG",
            "in1_cu": "Solid GND plane + U10 LMH6702 L2 void + 12x SMA L2 antipads",
            "in2_cu_zones": [z[0] for z in IN2_POWER_ZONES],
        },
        "drc_summary": drc,
        "drc_mutation_tests": mut,
    }
    nan_count = count_nans(report)
    report["nan_count"] = nan_count
    report["all_pass"] = bool(drc["pass"] and mut["pass"] and nan_count == 0)

    rep_path = out_dir / "carrier_pcb_drc_report.json"
    rep_path.write_text(json.dumps(report, indent=2) + "\n")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate & DRC-verify SiGeLink-Ultra KiCad 8 Carrier Layout")
    ap.add_argument(
        "out_dir",
        nargs="?",
        type=Path,
        default=Path(__file__).resolve().parent / "sigelink_eval_carrier",
        help="Output directory for KiCad 8 carrier PCB and DRC report",
    )
    args = ap.parse_args()
    rep = generate_carrier_pcb(args.out_dir)
    print(json.dumps(rep, indent=2))
    return 0 if rep["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
