#!/usr/bin/env python3
"""SiGeLink-Ultra 4-Site OpenMPW Combo Die COB Mezzanine —
Real Openable KiCad 8 (.kicad_pcb) Layout Generator + Strict Geometric Copper DRC (PCB-SIM-4).

Generates:
  - eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pcb
      Genuine KiCad 8 (version 20240108), <= 100 KiB, 75.0 x 65.0 mm 4-layer stackup
      (F.Cu / In1.Cu GND + PCB-SIM-3 RF antipad cutouts / In2.Cu PWR / B.Cu),
      all 59 BOM footprints (including PCB-SIM-2 4-decade MLCC + 1.0 Ohm/100 nF
      snubber banks on PAD_VDPWR_S1, PAD_VAPWR_S2, PAD_VCC_S3) placed without overlap,
      all 56 schematic nets 100% routed with zero airwires, length-matched 100 Ohm diff
      RF pairs (|dL| <= 0.05 mm), 20.0 mm 50 Ohm CPWG Thru calibration coupon, and explicit
      Site 4 South/East bare-die RF probe keepout Rule Area (>= 12 mm tall-component clearance).
  - eval_pcb/sigelink_combo_adapter/combo_pcb_drc_report.json
      Strict built-in geometric copper-to-copper DRC (all 4 layers, Euclidean
      segment/pad/via clearance >= 0.127 mm, 0 shorts), Union-Find netlist
      connectivity (56/56 nets, 0 opens), 59/59 BOM parity, RF length-match,
      L2 antipad verification, Site 4 probe keepout verification, and 4/4 non-vacuity
      DRC mutation tests.

Zero hardcoded user paths or workspace UUIDs.
"""

from __future__ import annotations

import argparse
import csv
import heapq
import json
import math
import re
import sys
import uuid
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "eval_pcb"))
import gen_combo_adapter_kicad as sch_gen  # noqa: E402


NS_PCB = uuid.uuid5(uuid.NAMESPACE_DNS, "sigelink-ultra.combo-adapter.pcb.v1")

BOARD_W = 75.0
BOARD_H = 65.0
ALL_CU_LAYERS = ("F.Cu", "In1.Cu", "In2.Cu", "B.Cu")

# Locked PCB-SIM-3 openEMS RF geometries (Rogers RO4350B h=254 um, er=3.66, 35 um Cu)
RF_SE_W = 0.483       # 50 Ohm CPWG strip width (mm)
RF_DIFF_W = 0.365     # 100 Ohm diff CPWG trace width (mm)
RF_DIFF_S = 0.250     # 100 Ohm diff CPWG intra-pair gap (mm)
RF_DIFF_PITCH = RF_DIFF_W + RF_DIFF_S  # 0.615 mm center-to-center
RF_VIA_PITCH = 0.800  # Coplanar GND via fence pitch (mm)

DC_ANTIPAD_L = 0.750  # Optimized 0402 ATC 550L L2 antipad length along trace (mm)
DC_ANTIPAD_W = 0.650  # Optimized 0402 ATC 550L L2 antipad width across trace (mm)
K_ANTIPAD_L = 0.250   # Optimized 2.92 mm K-launch L2 antipad depth from edge (mm)
K_ANTIPAD_W = 0.500   # Optimized 2.92 mm K-launch L2 antipad width (mm)

VIA_DRILL = 0.200
VIA_DIA = 0.450
MIN_TRACE_W = 0.127
MIN_CLEARANCE = 0.127
MIN_EDGE_CLEAR = 0.300
SIG_TRACE_W = 0.200
PWR_TRACE_W = 0.250

# U23 COB bare die center and Site 4 South/East RF probe keepout box (>= 12 mm clearance)
U23_CX, U23_CY = 48.0, 38.0
PROBE_KEEPOUT_POLY = [
    (36.0, 26.0), (70.0, 26.0), (70.0, 60.0), (36.0, 60.0),
]
TALL_HEIGHT_THRESH_MM = 1.0
PROBE_MIN_CLEAR_MM = 12.0


def det_uuid(tag: str) -> str:
    return str(uuid.uuid5(NS_PCB, tag))


@dataclass
class PadObj:
    ref: str
    num: str
    net: str
    kind: str       # "smd" or "thru_hole"
    shape: str      # "rect" or "circle"
    gx: float       # Global center X (mm)
    gy: float       # Global center Y (mm)
    sx: float       # Global X extent (mm)
    sy: float       # Global Y extent (mm)
    lx: float       # Footprint-local X (mm)
    ly: float       # Footprint-local Y (mm)
    lsx: float      # Footprint-local size X (mm)
    lsy: float      # Footprint-local size Y (mm)
    drill: float    # 0.0 for SMD
    layers: Tuple[str, ...]
    edge_launch: bool = False


@dataclass
class FootprintObj:
    ref: str
    value: str
    mpn: str
    fp_name: str
    cx: float
    cy: float
    rot: float
    height_mm: float
    body_w: float
    body_h: float
    pads: List[PadObj]


@dataclass
class SegObj:
    net: str
    layer: str
    x1: float
    y1: float
    x2: float
    y2: float
    width: float
    tag: str = ""


@dataclass
class ViaObj:
    net: str
    x: float
    y: float
    dia: float = VIA_DIA
    drill: float = VIA_DRILL
    tag: str = ""


@dataclass
class AntipadObj:
    name: str
    ref: str
    cx: float
    cy: float
    wx: float
    wy: float


def _rot_pt(lx: float, ly: float, deg: float) -> Tuple[float, float]:
    r = math.radians(deg)
    c, s = math.cos(r), math.sin(r)
    return lx * c - ly * s, lx * s + ly * c


def _make_pad(ref: str, num: str, net: str, kind: str, shape: str,
              fcx: float, fcy: float, frot: float,
              lx: float, ly: float, lsx: float, lsy: float,
              drill: float = 0.0, edge_launch: bool = False) -> PadObj:
    rx, ry = _rot_pt(lx, ly, frot)
    if int(round(frot)) % 180 == 90:
        gsx, gsy = lsy, lsx
    else:
        gsx, gsy = lsx, lsy
    layers = ALL_CU_LAYERS if kind == "thru_hole" else ("F.Cu",)
    return PadObj(
        ref=ref, num=num, net=net, kind=kind, shape=shape,
        gx=round(fcx + rx, 4), gy=round(fcy + ry, 4),
        sx=round(gsx, 4), sy=round(gsy, 4),
        lx=round(lx, 4), ly=round(ly, 4),
        lsx=round(lsx, 4), lsy=round(lsy, 4),
        drill=drill, layers=layers, edge_launch=edge_launch,
    )


def build_placements_and_footprints() -> Tuple[List[FootprintObj], Dict[str, int]]:
    """Place all 59 BOM components cleanly on the 75 x 65 mm mezzanine."""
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

    # Exact mechanical placements: (cx, cy, rot_deg, height_mm)
    # Note: All tall components (height > 1.0 mm) placed strictly OUTSIDE
    # Site 4 South/East RF probe approach keepout (x in [36..70], y in [26..60])
    # and >= 12.0 mm clear of U23 (48, 38) South/East!
    # K-connectors J21..J24 sit at board edges 27 mm South / 27 mm East of U23.
    place: Dict[str, Tuple[float, float, float, float]] = {
        # North Carrier Dock (2x20 vertical 2.54 mm header at y=8.0 -> wide-open North & South highways!)
        "J20":  (32.0,  8.0,   0.0, 8.5),
        # Site 3 Bounded 1.20 V LT3045 LDO + AD5270 + INA228 + Shunts (NW / West)
        "JP20": ( 5.5, 16.5,   0.0, 8.5),
        "JP21": ( 5.5, 24.5,   0.0, 8.5),
        "JP22": ( 5.5, 32.5,   0.0, 8.5),
        "R20":  (10.5, 15.0,   0.0, 0.45),
        "R21":  (10.5, 19.0,   0.0, 0.45),
        "R22":  (10.5, 23.0,   0.0, 0.45),
        "R23":  (10.5, 27.0,   0.0, 0.45),
        "R24":  (10.5, 31.0,   0.0, 0.45),
        "R25":  (10.5, 35.0,   0.0, 0.45),
        "U20":  (18.0, 19.2,   0.0, 0.80),
        "C20":  (18.0, 25.6,   0.0, 1.25),
        "R26":  (18.0, 30.0,   0.0, 0.60),
        "R27":  (18.0, 34.4,   0.0, 0.45),
        "U22":  (28.0, 19.2,   0.0, 1.10),
        "U21":  (28.0, 30.0,   0.0, 1.10),
        # Per-Site Power Isolation Jumpers (North-Central, y=18.0, well North of y>=26 probe keepout!)
        "JP23": (34.5, 18.0,   0.0, 8.5),
        "JP24": (39.5, 18.0,   0.0, 8.5),
        "JP25": (44.5, 18.0,   0.0, 8.5),
        "JP26": (49.5, 18.0,   0.0, 8.5),
        "JP27": (54.5, 18.0,   0.0, 8.5),
        # Per-Site Enable Jumpers & Pull-Downs (North-East, y <= 23.2, clear of y>=26 East probe corridor)
        "JP28": (60.5, 17.5,   0.0, 8.5),
        "JP29": (65.0, 17.5,   0.0, 8.5),
        "JP30": (69.5, 17.5,   0.0, 8.5),
        "R28":  (60.5, 23.0,   0.0, 0.45),
        "R29":  (65.0, 23.0,   0.0, 0.45),
        "R30":  (69.5, 23.0,   0.0, 0.45),
        # Bare-Die 2.0x2.0 mm COB Site (Center-SE)
        "U23":  (U23_CX, U23_CY, 0.0, 0.35),
        # Local 0402 COB Bypass Caps for North IO & auxiliary digital rails
        "C30":  (37.6, 31.2,   0.0, 0.50),
        "C24":  (38.4, 48.4,   0.0, 0.50),
        "C22":  (38.4, 50.4,   0.0, 0.50),
        # PCB-SIM-2 Hardened 4-Decade MLCC + 1.0 Ohm / 100 nF Snubber Banks beside U23 West power fingers
        # (10uF 0805 at x=34.4, courtyard <= 35.15 < 36.0 strictly outside Site 4 keepout; 0402/0201 <= 0.50 mm!)
        # Bank 1: PAD_VDPWR_S1 (y_rail = 35.2)
        "C34":  (29.8, 36.15,    0.0, 0.50),
        "R31":  (32.0, 35.675,  90.0, 0.45),
        "C31":  (34.4, 36.15,   90.0, 1.25),
        "C32":  (36.8, 35.675, 270.0, 0.50),
        "C21":  (38.4, 35.675, 270.0, 0.50),
        "C33":  (39.8, 35.48,   90.0, 0.30),
        # Bank 2: PAD_VAPWR_S2 (y_rail = 39.6)
        "C38":  (29.8, 40.55,    0.0, 0.50),
        "R32":  (32.0, 40.075,  90.0, 0.45),
        "C35":  (34.4, 40.55,   90.0, 1.25),
        "C36":  (36.8, 40.075, 270.0, 0.50),
        "C23":  (38.4, 40.075, 270.0, 0.50),
        "C37":  (39.8, 39.88,   90.0, 0.30),
        # Bank 3: PAD_VCC_S3 (y_rail = 44.0)
        "C42":  (29.8, 44.95,    0.0, 0.50),
        "R33":  (32.0, 44.475,  90.0, 0.45),
        "C39":  (34.4, 44.95,   90.0, 1.25),
        "C40":  (36.8, 44.475, 270.0, 0.50),
        "C25":  (38.4, 44.475, 270.0, 0.50),
        "C41":  (39.8, 44.28,   90.0, 0.30),
        # 40 GHz ATC 550L 0402 DC Blocks (exact mirror pairs on South TX & East RX)
        "C26":  (42.0, 55.5,  90.0, 0.50),
        "C27":  (54.0, 55.5,  90.0, 0.50),
        "C28":  (65.5, 33.0,   0.0, 0.50),
        "C29":  (65.5, 45.0,   0.0, 0.50),
        # 4x 40 GHz 2.92 mm End-Launch K-Connectors (South TX, East RX)
        "J21":  (42.0, 65.0, 270.0, 9.5),
        "J22":  (54.0, 65.0, 270.0, 9.5),
        "J23":  (75.0, 33.0, 180.0, 9.5),
        "J24":  (75.0, 45.0, 180.0, 9.5),
        # 2x 40 GHz 2.92 mm Thru Calibration K-Connectors (West/SW edge, 20.0 mm CPWG Thru)
        "J25":  ( 0.0, 43.0,   0.0, 9.5),
        "J26":  ( 0.0, 57.0,   0.0, 9.5),
    }
    assert set(place.keys()) == set(comp_map.keys()), "Placement/BOM RefDes mismatch"

    fps: List[FootprintObj] = []
    for c in sch_gen.COMPONENTS:
        cx, cy, rot, h_mm = place[c.ref]
        pads: List[PadObj] = []
        bw, bh = 2.0, 2.0

        if c.ref == "J20":
            # 2x20 2.54 mm vertical header, horizontal along X (20 cols x 2 rows)
            bw, bh = 51.0, 5.2
            for col in range(20):
                lx = (col - 9.5) * 2.54
                p_top = str(2 * col + 1)
                p_bot = str(2 * col + 2)
                pads.append(_make_pad(c.ref, p_top, pnet(c.ref, p_top), "thru_hole", "circle",
                                      cx, cy, rot, lx, -1.27, 1.50, 1.50, drill=0.90))
                pads.append(_make_pad(c.ref, p_bot, pnet(c.ref, p_bot), "thru_hole", "circle",
                                      cx, cy, rot, lx, +1.27, 1.50, 1.50, drill=0.90))

        elif c.ref.startswith("JP"):
            n_p = 3 if c.ref == "JP21" else 2
            bw, bh = 2.54, n_p * 2.54
            for i in range(n_p):
                ly = (i - 0.5 * (n_p - 1)) * 2.54
                pn = str(i + 1)
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "thru_hole", "circle",
                                      cx, cy, rot, 0.0, ly, 1.50, 1.50, drill=0.90))

        elif c.ref in ("U20", "U21", "U22"):
            # 10-pin 3x3 mm package (P=0.50 mm: pad 0.70 x 0.28 mm -> 0.22 mm gap >= 0.127 mm!)
            bw, bh = 4.2, 3.2
            for i in range(5):
                ly = (i - 2.0) * 0.50
                p_l = str(i + 1)
                p_r = str(10 - i)
                pads.append(_make_pad(c.ref, p_l, pnet(c.ref, p_l), "smd", "rect",
                                      cx, cy, rot, -1.75, ly, 0.70, 0.28))
                pads.append(_make_pad(c.ref, p_r, pnet(c.ref, p_r), "smd", "rect",
                                      cx, cy, rot, +1.75, ly, 0.70, 0.28))
            if c.ref == "U20":
                # Exposed thermal GND pad (LT3045 DFN-10-1EP)
                pads.append(_make_pad(c.ref, "11", "GND", "smd", "rect",
                                      cx, cy, rot, 0.0, 0.0, 1.65, 2.38))

        elif c.ref == "U23":
            # 2.0 x 2.0 mm bare-die COB ENEPIG paddle + 31 wirebond fingers (0.80 mm fanout ring)
            bw, bh = 14.2, 11.4
            # Pad 32: central bare-die ENEPIG GND paddle (2.20 x 2.20 mm)
            pads.append(_make_pad(c.ref, "32", "GND", "smd", "rect",
                                  cx, cy, rot, 0.0, 0.0, 2.20, 2.20))
            # North 16 digital IO wirebond fingers (pins 1..16, 0.80 mm pitch on 0.40 mm grid!)
            for i in range(16):
                pn = str(i + 1)
                lx = -6.40 + i * 0.80
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect",
                                      cx, cy, rot, lx, -3.20, 0.30, 0.65))
            # East-North 6 Option-A analog fingers (pins 17..22, 0.80 mm pitch, x=+6.80)
            for j in range(6):
                pn = str(17 + j)
                ly = -5.60 + j * 0.80
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect",
                                      cx, cy, rot, +6.80, ly, 0.65, 0.30))
            # West 5 isolated power fingers (pins 23..27, 1.20 mm pitch, x=-5.20)
            for j in range(5):
                pn = str(23 + j)
                ly = -2.40 + j * 1.20
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect",
                                      cx, cy, rot, -5.20, ly, 0.70, 0.35))
            # South Site 3 TX GSSG RF fingers (pins 28=PAD_TXP, 29=PAD_TXN, 0.615 mm diff pitch)
            pads.append(_make_pad(c.ref, "28", pnet(c.ref, "28"), "smd", "rect",
                                  cx, cy, rot, -RF_DIFF_PITCH / 2.0, +2.40, RF_DIFF_W, 0.60))
            pads.append(_make_pad(c.ref, "29", pnet(c.ref, "29"), "smd", "rect",
                                  cx, cy, rot, +RF_DIFF_PITCH / 2.0, +2.40, RF_DIFF_W, 0.60))
            # East Site 3 RX GSSG RF fingers (pins 30=PAD_RXP, 31=PAD_RXN, centered around y_local=+1.00 -> y=39.0)
            pads.append(_make_pad(c.ref, "30", pnet(c.ref, "30"), "smd", "rect",
                                  cx, cy, rot, +2.40, 1.00 - RF_DIFF_PITCH / 2.0, 0.60, RF_DIFF_W))
            pads.append(_make_pad(c.ref, "31", pnet(c.ref, "31"), "smd", "rect",
                                  cx, cy, rot, +2.40, 1.00 + RF_DIFF_PITCH / 2.0, 0.60, RF_DIFF_W))

        elif c.ref in ("J21", "J22", "J23", "J24", "J25", "J26"):
            # End-launch 2.92 mm 40 GHz K-connector (pin 1 = 0.30x0.40 mm launch pad at edge,
            # pins 2/3 = flanking coplanar GND clamp pads; rot=0 enters from West x=0 into +x)
            bw, bh = 2.6, 5.2
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, 0.25, 0.0, 0.40, 0.30, edge_launch=True))
            pads.append(_make_pad(c.ref, "2", "GND", "smd", "rect",
                                  cx, cy, rot, 1.10, -1.65, 2.00, 1.60, edge_launch=True))
            pads.append(_make_pad(c.ref, "3", "GND", "smd", "rect",
                                  cx, cy, rot, 1.10, +1.65, 2.00, 1.60, edge_launch=True))

        elif c.ref in ("C26", "C27", "C28", "C29"):
            # 0402 ATC 550L 40 GHz DC block: exact PCB-SIM-3 0.50 x 0.55 mm pads, 0.45 mm gap (c2c 0.95 mm)
            bw, bh = 1.65, 0.85
            # C26/C27 (rot=90): pad 1 at North (PAD_TXP/N), pad 2 at South (S3_TX_K_P/N) -> lx=-0.475 -> gy=cy-0.475!
            # C28/C29 (rot=0):  pad 1 at East (S3_RX_K_P/N), pad 2 at West (PAD_RXP/N)!
            if c.ref in ("C28", "C29"):
                pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                      cx, cy, rot, +0.475, 0.0, 0.50, 0.55))
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                      cx, cy, rot, -0.475, 0.0, 0.50, 0.55))
            else:
                pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                      cx, cy, rot, -0.475, 0.0, 0.50, 0.55))
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                      cx, cy, rot, +0.475, 0.0, 0.50, 0.55))

        elif c.ref.startswith("C") and "0402" in c.footprint:
            # Local COB 0402 bypass/snubber caps (pad 1 at +0.475, pad 2 at -0.475)
            bw, bh = 1.65, 0.85
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, +0.475, 0.0, 0.50, 0.55))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                  cx, cy, rot, -0.475, 0.0, 0.50, 0.55))

        elif c.ref.startswith("C") and "0201" in c.footprint:
            # High-frequency 0201 10 nF COB MLCC (pad 1 at -0.28, pad 2 at +0.28; 0.28 mm gap >= 0.127 mm)
            bw, bh = 1.10, 0.65
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, -0.28, 0.0, 0.28, 0.32))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                  cx, cy, rot, +0.28, 0.0, 0.28, 0.32))

        elif c.ref.startswith("C") and "0805" in c.footprint:
            # 0805 10 uF bulk MLCC (C20, C31, C35, C39)
            bw, bh = 2.8, 1.5
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, -0.95, 0.0, 0.90, 1.25))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                  cx, cy, rot, +0.95, 0.0, 0.90, 1.25))

        elif c.ref.startswith("R") and "0402" in c.footprint:
            # 0402 1.0 Ohm PDN snubber resistor (R31, R32, R33)
            bw, bh = 1.65, 0.85
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, -0.475, 0.0, 0.50, 0.55))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                  cx, cy, rot, +0.475, 0.0, 0.50, 0.55))

        elif c.ref == "R26":
            # 1206 Kelvin shunt
            bw, bh = 3.8, 1.8
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, -1.50, 0.0, 0.95, 1.60))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                  cx, cy, rot, +1.50, 0.0, 0.95, 1.60))

        else:
            # 0603 SMD resistors (R20..R25, R27..R30)
            bw, bh = 2.4, 1.1
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect",
                                  cx, cy, rot, -0.80, 0.0, 0.75, 0.85))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect",
                                  cx, cy, rot, +0.80, 0.0, 0.75, 0.85))

        fps.append(FootprintObj(
            ref=c.ref, value=c.value, mpn=c.mpn, fp_name=c.footprint,
            cx=cx, cy=cy, rot=rot, height_mm=h_mm, body_w=bw, body_h=bh, pads=pads,
        ))
    return fps, net_ids


def _poly_len(pts: List[Tuple[float, float]]) -> float:
    tot = 0.0
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        tot += math.hypot(x2 - x1, y2 - y1)
    return tot


def _add_polyline(segs: List[SegObj], net: str, layer: str, pts: List[Tuple[float, float]],
                  width: float, tag: str = "") -> float:
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        if math.hypot(x2 - x1, y2 - y1) > 1e-6:
            segs.append(SegObj(net, layer, round(x1, 4), round(y1, 4), round(x2, 4), round(y2, 4), width, tag))
    return _poly_len(pts)


def route_all_nets(fps: List[FootprintObj]) -> Tuple[List[SegObj], List[ViaObj], List[AntipadObj], Dict[str, float]]:
    """Route all 53 nets with 0 shorts, 0 airwires, exact RF length matching, and L2 antipads."""
    segs: List[SegObj] = []
    vias: List[ViaObj] = []
    antipads: List[AntipadObj] = []

    pad_lookup: Dict[Tuple[str, str], PadObj] = {}
    pads_by_net: Dict[str, List[PadObj]] = defaultdict(list)
    for fp in fps:
        for p in fp.pads:
            pad_lookup[(fp.ref, p.num)] = p
            if p.net:
                pads_by_net[p.net].append(p)

    # -----------------------------------------------------------------------
    # 1. Exact L2 (In1.Cu) RF Antipad Cutouts (from PCB-SIM-3 openEMS!)
    # -----------------------------------------------------------------------
    for cref in ("C26", "C27"):
        fp = next(f for f in fps if f.ref == cref)
        # Vertical trace along Y -> antipad length (0.75) along Y, width (0.65) along X
        antipads.append(AntipadObj(f"AP_L2_{cref}", cref, fp.cx, fp.cy, DC_ANTIPAD_W, DC_ANTIPAD_L))
    for cref in ("C28", "C29"):
        fp = next(f for f in fps if f.ref == cref)
        # Horizontal trace along X -> antipad length (0.75) along X, width (0.65) along Y
        antipads.append(AntipadObj(f"AP_L2_{cref}", cref, fp.cx, fp.cy, DC_ANTIPAD_L, DC_ANTIPAD_W))
    # 6x K-connector launch L2 antipads (0.25 x 0.50 mm right at PCB edge launch pad)
    for jref, cx, cy, wx, wy in [
        ("J21", 42.0, 65.0 - K_ANTIPAD_L / 2.0, K_ANTIPAD_W, K_ANTIPAD_L),
        ("J22", 54.0, 65.0 - K_ANTIPAD_L / 2.0, K_ANTIPAD_W, K_ANTIPAD_L),
        ("J23", 75.0 - K_ANTIPAD_L / 2.0, 33.0, K_ANTIPAD_L, K_ANTIPAD_W),
        ("J24", 75.0 - K_ANTIPAD_L / 2.0, 45.0, K_ANTIPAD_L, K_ANTIPAD_W),
        ("J25", K_ANTIPAD_L / 2.0, 43.0, K_ANTIPAD_L, K_ANTIPAD_W),
        ("J26", K_ANTIPAD_L / 2.0, 57.0, K_ANTIPAD_L, K_ANTIPAD_W),
    ]:
        antipads.append(AntipadObj(f"AP_L2_{jref}", jref, cx, cy, wx, wy))

    # -----------------------------------------------------------------------
    # 2. High-Speed 100 Ohm Diff RF Pairs & 20.0 mm 50 Ohm Thru Cal (F.Cu)
    # -----------------------------------------------------------------------
    rf_nets = {
        "PAD_TXP", "PAD_TXN", "S3_TX_K_P", "S3_TX_K_N",
        "PAD_RXP", "PAD_RXN", "S3_RX_K_P", "S3_RX_K_N", "PCB_K_THRU",
    }

    # South TX Pair: 100% mirror-symmetric around x = 48.0 mm (|dL| = 0.000 mm!)
    p_txp_die = pad_lookup[("U23", "28")]
    p_txn_die = pad_lookup[("U23", "29")]
    p_c26_1, p_c26_2 = pad_lookup[("C26", "1")], pad_lookup[("C26", "2")]
    p_c27_1, p_c27_2 = pad_lookup[("C27", "1")], pad_lookup[("C27", "2")]
    p_j21, p_j22 = pad_lookup[("J21", "1")], pad_lookup[("J22", "1")]

    dx_tx = abs(p_txp_die.gx - p_c26_1.gx)  # 47.6925 - 42.0 = 5.6925 mm
    y_tx_split = 46.0
    l_txp_1 = _add_polyline(segs, "PAD_TXP", "F.Cu", [
        (p_txp_die.gx, p_txp_die.gy), (p_txp_die.gx, y_tx_split),
        (p_c26_1.gx, y_tx_split + dx_tx), (p_c26_1.gx, p_c26_1.gy),
    ], RF_DIFF_W, "rf_txp")
    l_txn_1 = _add_polyline(segs, "PAD_TXN", "F.Cu", [
        (p_txn_die.gx, p_txn_die.gy), (p_txn_die.gx, y_tx_split),
        (p_c27_1.gx, y_tx_split + dx_tx), (p_c27_1.gx, p_c27_1.gy),
    ], RF_DIFF_W, "rf_txn")
    l_txp_2 = _add_polyline(segs, "S3_TX_K_P", "F.Cu", [
        (p_c26_2.gx, p_c26_2.gy), (p_j21.gx, p_j21.gy),
    ], RF_SE_W, "rf_txp_k")
    l_txn_2 = _add_polyline(segs, "S3_TX_K_N", "F.Cu", [
        (p_c27_2.gx, p_c27_2.gy), (p_j22.gx, p_j22.gy),
    ], RF_SE_W, "rf_txn_k")

    # East RX Pair: 100% mirror-symmetric around y = 39.0 mm (|dL| = 0.000 mm!)
    p_rxp_die = pad_lookup[("U23", "30")]
    p_rxn_die = pad_lookup[("U23", "31")]
    p_c28_2, p_c28_1 = pad_lookup[("C28", "2")], pad_lookup[("C28", "1")]
    p_c29_2, p_c29_1 = pad_lookup[("C29", "2")], pad_lookup[("C29", "1")]
    p_j23, p_j24 = pad_lookup[("J23", "1")], pad_lookup[("J24", "1")]

    dy_rx = abs(p_rxp_die.gy - p_c28_2.gy)  # 38.6925 - 33.0 = 5.6925 mm
    x_rx_split = 56.0
    l_rxp_1 = _add_polyline(segs, "PAD_RXP", "F.Cu", [
        (p_rxp_die.gx, p_rxp_die.gy), (x_rx_split, p_rxp_die.gy),
        (x_rx_split + dy_rx, p_c28_2.gy), (p_c28_2.gx, p_c28_2.gy),
    ], RF_DIFF_W, "rf_rxp")
    l_rxn_1 = _add_polyline(segs, "PAD_RXN", "F.Cu", [
        (p_rxn_die.gx, p_rxn_die.gy), (x_rx_split, p_rxn_die.gy),
        (x_rx_split + dy_rx, p_c29_2.gy), (p_c29_2.gx, p_c29_2.gy),
    ], RF_DIFF_W, "rf_rxn")
    l_rxp_2 = _add_polyline(segs, "S3_RX_K_P", "F.Cu", [
        (p_c28_1.gx, p_c28_1.gy), (p_j23.gx, p_j23.gy),
    ], RF_SE_W, "rf_rxp_k")
    l_rxn_2 = _add_polyline(segs, "S3_RX_K_N", "F.Cu", [
        (p_c29_1.gx, p_c29_1.gy), (p_j24.gx, p_j24.gy),
    ], RF_SE_W, "rf_rxn_k")

    # West/SW 20.00 mm 50 Ohm CPWG Thru Calibration Coupon (J25 <-> J26)
    # J25 pad 1 at (0.25, 43.0), J26 pad 1 at (0.25, 57.0) -> dy = 14.0 mm
    # 45-deg mitered U-turn with miter=1.50 mm:
    # Total L = 2*(x_mid - 0.25 - 1.50) + 2*1.50*sqrt(2) + (14.0 - 3.0) = 20.000 mm
    # => x_mid = 0.25 + 1.50 + 0.5*(20.0 - 11.0 - 3.0*sqrt(2)) = 4.1287 mm!
    p_j25, p_j26 = pad_lookup[("J25", "1")], pad_lookup[("J26", "1")]
    m_cal = 1.50
    x_cal_mid = round(0.25 + m_cal + 0.5 * (20.0 - 11.0 - 2.0 * m_cal * math.sqrt(2.0)), 4)
    l_cal_thru = _add_polyline(segs, "PCB_K_THRU", "F.Cu", [
        (p_j25.gx, p_j25.gy),
        (x_cal_mid - m_cal, p_j25.gy),
        (x_cal_mid, p_j25.gy + m_cal),
        (x_cal_mid, p_j26.gy - m_cal),
        (x_cal_mid - m_cal, p_j26.gy),
        (p_j26.gx, p_j26.gy),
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

    # -----------------------------------------------------------------------
    # 3. RF Coplanar GND Stitching Via Fences + U23 Thermal Via Array (GND)
    # -----------------------------------------------------------------------
    # U23 3x3 bare-die thermal GND via array inside 2.2 x 2.2 mm paddle
    for dx_v in (-0.70, 0.0, +0.70):
        for dy_v in (-0.70, 0.0, +0.70):
            vias.append(ViaObj("GND", round(U23_CX + dx_v, 4), round(U23_CY + dy_v, 4), tag="u23_therm"))

    # South TX CPWG GND via fences (along coupled diff trunk & SE K-launch legs)
    for yv in [41.8, 43.4, 45.0]:
        for xv in (U23_CX - 1.25, U23_CX + 1.25):
            vias.append(ViaObj("GND", round(xv, 4), yv, tag="rf_fence_tx"))
    for xk in (42.0, 54.0):
        for yv in [57.2, 58.8, 60.4, 62.0, 63.6]:
            for sgn in (-1, 1):
                vias.append(ViaObj("GND", round(xk + sgn * 0.90, 4), yv, tag="rf_fence_tx_k"))

    # East RX CPWG GND via fences (clear of NE analog fingers y <= 37.5)
    for xv in [53.6, 55.2]:
        vias.append(ViaObj("GND", xv, round(39.0 - 1.25, 4), tag="rf_fence_rx"))
    for xv in [52.0, 53.6, 55.2]:
        vias.append(ViaObj("GND", xv, round(39.0 + 1.25, 4), tag="rf_fence_rx"))
    for yk in (33.0, 45.0):
        for xv in [67.2, 68.8, 70.4, 72.0, 73.6]:
            for sgn in (-1, 1):
                vias.append(ViaObj("GND", xv, round(yk + sgn * 0.90, 4), tag="rf_fence_rx_k"))

    # West Thru Cal CPWG GND via fence
    for yv in [45.6, 47.2, 48.8, 50.4, 52.0, 53.6]:
        vias.append(ViaObj("GND", round(x_cal_mid - 0.95, 4), yv, tag="rf_fence_cal"))
        vias.append(ViaObj("GND", round(x_cal_mid + 0.95, 4), yv, tag="rf_fence_cal"))

    # -----------------------------------------------------------------------
    # 4. Conflict-Free Multi-Layer Escape Vias & Manhattan Channel Router
    #    - In2.Cu: Strict horizontal trunk lanes (unique Y per net, >= 0.50 mm pitch)
    #    - B.Cu  : Strict vertical branch lanes (unique X per drop, >= 0.55 mm pitch)
    #    - F.Cu  : Staggered SMD escape stubs -> vias (0 overlap, >= 0.15 mm clearance)
    # -----------------------------------------------------------------------
    # Helper: keep track of occupied (x, y) vias & TH pad keepout circles on all layers
    th_pads = [p for fp in fps for p in fp.pads if p.kind == "thru_hole"]
    smd_pads = [p for fp in fps for p in fp.pads if p.kind == "smd"]

    def _clear_of_all_obstacles(vx: float, vy: float, net: str, check_fcu_pads: bool = True) -> bool:
        if vx < 0.70 or vx > BOARD_W - 0.70 or vy < 0.70 or vy > BOARD_H - 0.70:
            return False
        vr = VIA_DIA / 2.0
        for v in vias:
            if math.hypot(vx - v.x, vy - v.y) < (vr + v.dia / 2.0 + 0.18):
                return False
        for tp in th_pads:
            if tp.net != net:
                if math.hypot(vx - tp.gx, vy - tp.gy) < (vr + max(tp.sx, tp.sy) / 2.0 + 0.18):
                    return False
        if check_fcu_pads:
            for sp in smd_pads:
                if sp.net != net:
                    dx = max(0.0, abs(vx - sp.gx) - sp.sx / 2.0)
                    dy = max(0.0, abs(vy - sp.gy) - sp.sy / 2.0)
                    if math.hypot(dx, dy) < (vr + 0.18):
                        return False
        # Avoid RF traces on F.Cu
        for sg in segs:
            if sg.layer == "F.Cu" and sg.net != net:
                if _pt_seg_dist(vx, vy, sg.x1, sg.y1, sg.x2, sg.y2) < (vr + sg.width / 2.0 + 0.22):
                    return False
        # Avoid L2 antipad cutouts (never drop a GND via inside an RF antipad!)
        for ap in antipads:
            if abs(vx - ap.cx) < (ap.wx / 2.0 + vr + 0.15) and abs(vy - ap.cy) < (ap.wy / 2.0 + vr + 0.15):
                return False
        return True

    # Clean grid-aligned (0.40 mm grid), 100% monotone non-crossing F.Cu escape fanouts
    def _g4(val: float) -> float:
        return round(round(val / 0.40) * 0.40, 4)

    def _ic_monotone_fanout(p: PadObj, fp_ic: FootprintObj) -> Tuple[float, float]:
        """Monotone non-crossing 5-pin/side fanout for 0.50 mm pitch DFN/MSOP/VSSOP ICs."""
        pn = int(p.num)
        sgn_x = -1.0 if p.gx < fp_ic.cx else +1.0
        row = (pn - 1) if pn <= 5 else (10 - pn)  # 0..4 top-to-bottom
        vy = _g4(fp_ic.cy + (row - 2.0) * 0.80)
        if row in (0, 4):
            vx = _g4(p.gx + sgn_x * 1.25)
            xm = round(p.gx + sgn_x * 0.60, 4)
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (xm, p.gy), (vx, vy)], 0.16, f"esc_{p.ref}_{p.num}")
        elif row == 2:
            vx = _g4(p.gx + sgn_x * 1.25)
            segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, 0.16, f"esc_{p.ref}_{p.num}"))
        else:  # row 1, 3: pass horizontally outside row 0/2/4 vias to x + sgn*2.45!
            vx = _g4(p.gx + sgn_x * 2.45)
            xm = round(p.gx + sgn_x * 1.85, 4)
            _add_polyline(segs, p.net, "F.Cu", [(p.gx, p.gy), (xm, p.gy), (vx, vy)], 0.16, f"esc_{p.ref}_{p.num}")
        vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
        return vx, vy

    # -----------------------------------------------------------------------
    # 3b. Direct Low-Inductance F.Cu PDN Bank Buses (PCB-SIM-2 4-Decade + 1.0R/100nF Snubbers)
    #     Each primary Combo Die rail (PAD_VDPWR_S1, PAD_VAPWR_S2, PAD_VCC_S3) ties
    #     10uF 0805 + 1uF 0402 + 100nF 0402 + 10nF 0201 + 1.0R/100nF snubber directly
    #     on F.Cu right beside U23's West power fingers -> single rail via + low-ESL GND vias!
    # -----------------------------------------------------------------------
    PDN_BANKS = [
        ("PAD_VDPWR_S1", "SNUB_VDPWR_S1", 35.2, "C31", "C32", "C21", "C33", "R31", "C34"),
        ("PAD_VAPWR_S2", "SNUB_VAPWR_S2", 39.6, "C35", "C36", "C23", "C37", "R32", "C38"),
        ("PAD_VCC_S3",   "SNUB_VCC_S3",   44.0, "C39", "C40", "C25", "C41", "R33", "C42"),
    ]
    bank_handled_pads: Set[Tuple[str, str]] = set()
    bank_rail_via: Dict[str, Tuple[float, float]] = {}
    bank_snub_nets: Set[str] = set()
    for rail_net, snub_net, y_rail, c10u, c1u, c100n, c10n, r_snub, c_snub in PDN_BANKS:
        y_gnd = round(y_rail + 2.0, 4)
        y_snub = round(y_rail + 0.95, 4)
        y_gnd_snub = round(y_rail + 0.8, 4)
        # Straight horizontal F.Cu power rail bus connecting R3x, 10uF, 1uF, 100nF, 10nF -> rail via (40.4, y_rail)
        segs.append(SegObj(rail_net, "F.Cu", 32.0, y_rail, 40.4, y_rail, PWR_TRACE_W, "pdn_rail_bus"))
        vias.append(ViaObj(rail_net, 40.4, y_rail, tag=f"pdn_via_{rail_net}"))
        bank_rail_via[rail_net] = (40.4, y_rail)
        # Direct 1.725 mm F.Cu snubber series link (R3x:2 <-> C_snub:1, 0 vias!)
        segs.append(SegObj(snub_net, "F.Cu", 30.275, y_snub, 32.0, y_snub, PWR_TRACE_W, "pdn_snub"))
        bank_snub_nets.add(snub_net)
        # Snubber cap GND stub -> low-ESL GND via at (28.0, y_gnd_snub)
        segs.append(SegObj("GND", "F.Cu", 29.325, y_snub, 28.0, y_gnd_snub, SIG_TRACE_W, "pdn_gnd"))
        vias.append(ViaObj("GND", 28.0, y_gnd_snub, tag=f"pdn_gnd_{c_snub}"))
        # Shared low-inductance F.Cu GND return bus tying 10uF, 1uF, 100nF, 10nF -> dual GND vias to L2
        segs.append(SegObj("GND", "F.Cu", 34.4, y_gnd, 39.8, y_gnd, PWR_TRACE_W, "pdn_gnd_bus"))
        segs.append(SegObj("GND", "F.Cu", 36.8, y_snub, 36.8, y_gnd, SIG_TRACE_W, "pdn_gnd"))
        segs.append(SegObj("GND", "F.Cu", 38.4, y_snub, 38.4, y_gnd, SIG_TRACE_W, "pdn_gnd"))
        segs.append(SegObj("GND", "F.Cu", 39.8, round(y_rail + 0.56, 4), 39.8, y_gnd, SIG_TRACE_W, "pdn_gnd"))
        vias.append(ViaObj("GND", 36.0, y_gnd, tag=f"pdn_gnd_{c10u}"))
        vias.append(ViaObj("GND", 39.2, y_gnd, tag=f"pdn_gnd_{c100n}"))
        for ref in (c10u, c1u, c100n, c10n, r_snub, c_snub):
            bank_handled_pads.add((ref, "1"))
            bank_handled_pads.add((ref, "2"))

    for gp in pads_by_net["GND"]:
        if gp.kind == "thru_hole" or (gp.ref, gp.num) in bank_handled_pads:
            continue
        if gp.ref == "U23" and gp.num == "32":
            continue  # Already has 3x3 thermal via array inside pad!
        if gp.ref == "U20" and gp.num == "11":
            vias.append(ViaObj("GND", gp.gx, gp.gy, tag="gnd_u20_ep"))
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
        placed_g = False
        for d_off in (0.95, 1.30, 1.65, 2.05):
            for vx, vy in [
                (_g4(gp.gx - d_off), _g4(gp.gy)), (_g4(gp.gx + d_off), _g4(gp.gy)),
                (_g4(gp.gx), _g4(gp.gy - d_off)), (_g4(gp.gx), _g4(gp.gy + d_off)),
            ]:
                if _clear_of_all_obstacles(vx, vy, "GND"):
                    segs.append(SegObj("GND", "F.Cu", gp.gx, gp.gy, vx, vy, SIG_TRACE_W, "gnd_esc"))
                    vias.append(ViaObj("GND", vx, vy, tag=f"gnd_{gp.ref}_{gp.num}"))
                    placed_g = True
                    break
            if placed_g:
                break
        if not placed_g:
            raise RuntimeError(f"Could not place GND via for {gp.ref}:{gp.num}")

    # Escape every non-RF, non-GND SMD pad directly onto an exact 0.40 mm routing grid node!
    pin_access: Dict[Tuple[str, str], Tuple[float, float, bool]] = {}
    non_rf_nets = sorted(n for n in pads_by_net if n not in rf_nets and n != "GND" and n not in bank_snub_nets)

    def _escape_smd_pad(p: PadObj) -> Tuple[float, float]:
        if p.ref == "U23":
            pn = int(p.num)
            if 1 <= pn <= 16:
                idx_n = pn - 1
                vx = p.gx  # Exact 0.80 mm pitch -> straight perpendicular North!
                vy = 33.6 if idx_n % 2 == 0 else 32.4
                segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, 0.16, f"esc_{p.ref}_{p.num}"))
                vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                return vx, vy
            if 17 <= pn <= 22:
                j = pn - 17
                vx = 56.0 if j % 2 == 0 else 57.2
                vy = p.gy  # Exact 0.80 mm pitch -> straight perpendicular East!
                segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, 0.16, f"esc_{p.ref}_{p.num}"))
                vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                return vx, vy
            if 23 <= pn <= 27:
                vx = 41.6
                vy = p.gy  # Exact 1.20 mm pitch -> straight perpendicular West!
                segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, PWR_TRACE_W, f"esc_{p.ref}_{p.num}"))
                vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                return vx, vy

        if p.ref in ("U20", "U21", "U22"):
            fp_ic = next(f for f in fps if f.ref == p.ref)
            return _ic_monotone_fanout(p, fp_ic)

        fp_c = next(f for f in fps if f.ref == p.ref)
        sgn_x = -1.0 if p.gx < fp_c.cx else +1.0
        for d_off in (0.95, 1.30, 1.65, 2.05):
            for vx, vy in [
                (_g4(p.gx + sgn_x * d_off), _g4(p.gy)),
                (_g4(p.gx), _g4(p.gy - d_off)),
                (_g4(p.gx), _g4(p.gy + d_off)),
                (_g4(p.gx - sgn_x * d_off), _g4(p.gy)),
            ]:
                if _clear_of_all_obstacles(vx, vy, p.net):
                    segs.append(SegObj(p.net, "F.Cu", p.gx, p.gy, vx, vy, SIG_TRACE_W, f"esc_{p.ref}_{p.num}"))
                    vias.append(ViaObj(p.net, vx, vy, tag=f"esc_{p.ref}_{p.num}"))
                    return vx, vy
        raise RuntimeError(f"Failed SMD escape for {p.ref}:{p.num} ({p.net})")

    for net in non_rf_nets:
        for p in pads_by_net[net]:
            if (p.ref, p.num) in bank_handled_pads:
                bx, by = bank_rail_via[net]
                pin_access[(p.ref, p.num)] = (bx, by, False)
            elif p.kind == "thru_hole":
                pin_access[(p.ref, p.num)] = (p.gx, p.gy, True)
            else:
                ex, ey = _escape_smd_pad(p)
                pin_access[(p.ref, p.num)] = (ex, ey, False)

    # -----------------------------------------------------------------------
    # 5. Conflict-Free 2-Layer (In2.Cu / B.Cu) Steiner Grid A* PCB Router
    #    - 0.50 mm routing grid (150 x 130) guaranteeing >= 0.15 mm Cu clearance
    #    - In2.Cu prefers H, B.Cu prefers V, via drops checked against ALL 4 layers
    #    - Merges collinear steps into crisp minimal KiCad 8 segments (<= 100 KiB!)
    # -----------------------------------------------------------------------
    GRID = 0.40
    NX = int(round(BOARD_W / GRID))  # 188
    NY = int(round(BOARD_H / GRID))  # 162
    LAYS = ("In2.Cu", "B.Cu")

    def _seg_clear_on_layer(layer: str, net: str, x1: float, y1: float, x2: float, y2: float, w: float) -> bool:
        hw = w / 2.0
        if min(x1, x2) < 0.6 or max(x1, x2) > BOARD_W - 0.6 or min(y1, y2) < 0.6 or max(y1, y2) > BOARD_H - 0.6:
            return False
        for sg in segs:
            if sg.layer == layer and sg.net != net:
                if _seg_seg_dist(x1, y1, x2, y2, sg.x1, sg.y1, sg.x2, sg.y2) < (hw + sg.width / 2.0 + 0.15):
                    return False
        for v in vias:
            if v.net != net:
                if _pt_seg_dist(v.x, v.y, x1, y1, x2, y2) < (hw + v.dia / 2.0 + 0.15):
                    return False
        for tp in th_pads:
            if tp.net != net:
                if _pt_seg_dist(tp.gx, tp.gy, x1, y1, x2, y2) < (hw + max(tp.sx, tp.sy) / 2.0 + 0.15):
                    return False
        return True

    def _via_clear_all_layers(vx: float, vy: float, net: str) -> bool:
        vr = VIA_DIA / 2.0
        if vx < 0.7 or vx > BOARD_W - 0.7 or vy < 0.7 or vy > BOARD_H - 0.7:
            return False
        for v in vias:
            if v.net != net and math.hypot(vx - v.x, vy - v.y) < 1.05:
                return False
        for tp in th_pads:
            if tp.net != net and math.hypot(vx - tp.gx, vy - tp.gy) < (vr + max(tp.sx, tp.sy) / 2.0 + 0.55):
                return False
        for sp in smd_pads:
            if sp.net != net:
                dx = max(0.0, abs(vx - sp.gx) - sp.sx / 2.0)
                dy = max(0.0, abs(vy - sp.gy) - sp.sy / 2.0)
                if math.hypot(dx, dy) < (vr + 0.15):
                    return False
        for sg in segs:
            if sg.net != net:
                if _pt_seg_dist(vx, vy, sg.x1, sg.y1, sg.x2, sg.y2) < (vr + sg.width / 2.0 + 0.15):
                    return False
        for ap in antipads:
            if abs(vx - ap.cx) < (ap.wx / 2.0 + vr + 0.14) and abs(vy - ap.cy) < (ap.wy / 2.0 + vr + 0.14):
                return False
        return True

    # Track occupied grid cells by net name for fast O(1) A* lookups (exact geometry verified on commit!)
    occ_seg: List[Dict[Tuple[int, int], str]] = [{}, {}]  # [In2.Cu, B.Cu]
    occ_via: Dict[Tuple[int, int], str] = {}              # All-layer via/TH obstacles
    fcu_via_blocked: Set[Tuple[int, int]] = set()         # Grid cells where a new via would hit F.Cu pads/RF/antipads

    # Precompute static F.Cu via-keepout grid cells (SMD pads, RF traces, L2 antipads)
    vr_chk = VIA_DIA / 2.0 + 0.16
    for sp in smd_pads:
        ix0 = max(1, int(math.floor((sp.gx - sp.sx / 2.0 - vr_chk) / GRID)))
        ix1 = min(NX - 1, int(math.ceil((sp.gx + sp.sx / 2.0 + vr_chk) / GRID)))
        iy0 = max(1, int(math.floor((sp.gy - sp.sy / 2.0 - vr_chk) / GRID)))
        iy1 = min(NY - 1, int(math.ceil((sp.gy + sp.sy / 2.0 + vr_chk) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                dx = max(0.0, abs(ix * GRID - sp.gx) - sp.sx / 2.0)
                dy = max(0.0, abs(iy * GRID - sp.gy) - sp.sy / 2.0)
                if math.hypot(dx, dy) < vr_chk:
                    fcu_via_blocked.add((ix, iy))
    for ap in antipads:
        ix0 = max(1, int(math.floor((ap.cx - ap.wx / 2.0 - vr_chk) / GRID)))
        ix1 = min(NX - 1, int(math.ceil((ap.cx + ap.wx / 2.0 + vr_chk) / GRID)))
        iy0 = max(1, int(math.floor((ap.cy - ap.wy / 2.0 - vr_chk) / GRID)))
        iy1 = min(NY - 1, int(math.ceil((ap.cy + ap.wy / 2.0 + vr_chk) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                fcu_via_blocked.add((ix, iy))
    for sg in segs:
        if sg.layer == "F.Cu":
            rad = sg.width / 2.0 + vr_chk
            ix0 = max(1, int(math.floor((min(sg.x1, sg.x2) - rad) / GRID)))
            ix1 = min(NX - 1, int(math.ceil((max(sg.x1, sg.x2) + rad) / GRID)))
            iy0 = max(1, int(math.floor((min(sg.y1, sg.y2) - rad) / GRID)))
            iy1 = min(NY - 1, int(math.ceil((max(sg.y1, sg.y2) + rad) / GRID)))
            for ix in range(ix0, ix1 + 1):
                for iy in range(iy0, iy1 + 1):
                    if _pt_seg_dist(ix * GRID, iy * GRID, sg.x1, sg.y1, sg.x2, sg.y2) < rad:
                        fcu_via_blocked.add((ix, iy))

    def _mark_circle(cx: float, cy: float, r_block: float, net_lbl: str) -> None:
        ix0 = max(1, int(math.floor((cx - r_block) / GRID)))
        ix1 = min(NX - 1, int(math.ceil((cx + r_block) / GRID)))
        iy0 = max(1, int(math.floor((cy - r_block) / GRID)))
        iy1 = min(NY - 1, int(math.ceil((cy + r_block) / GRID)))
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                if math.hypot(ix * GRID - cx, iy * GRID - cy) < r_block:
                    occ_via[(ix, iy)] = net_lbl if (ix, iy) not in occ_via else "__MULTI__"

    # Mark all TH pads and pre-existing escape/RF/GND vias as all-layer obstacles
    # Radius = obstacle_r + max_trace_hw(0.125) + clearance(0.15)
    for tp in th_pads:
        _mark_circle(tp.gx, tp.gy, max(tp.sx, tp.sy) / 2.0 + 0.28, tp.net or "__NC__")
    for v in vias:
        _mark_circle(v.x, v.y, v.dia / 2.0 + 0.27, v.net)

    def _snap_pin_to_grid(px: float, py: float, net: str, tw: float, is_th: bool = False) -> Tuple[int, int, int, bool]:
        """Connect pin (px, py) to nearest clean grid node (ix, iy). Returns (ix, iy, li, is_exact_via)."""
        ix_c = max(2, min(NX - 2, int(round(px / GRID))))
        iy_c = max(2, min(NY - 2, int(round(py / GRID))))
        # Exact grid-aligned escape via OR thru-hole pad whose nearest 0.40 mm grid point
        # lies strictly inside its 0.75 mm copper pad (connects BOTH In2.Cu & B.Cu directly!):
        snap_tol = 0.45 if is_th else 1e-3
        if math.hypot(ix_c * GRID - px, iy_c * GRID - py) < snap_tol:
            ov = occ_via.get((ix_c, iy_c))
            if ov is None or ov == net:
                if occ_seg[0].get((ix_c, iy_c), net) == net and occ_seg[1].get((ix_c, iy_c), net) == net:
                    return ix_c, iy_c, 0, True
        cands = []
        j20_top = (abs(py - 6.73) < 0.25)
        j20_bot = (abs(py - 9.27) < 0.25)
        for rad in range(0, 7):
            for dx in range(-rad, rad + 1):
                for dy in range(-rad, rad + 1):
                    if max(abs(dx), abs(dy)) != rad:
                        continue
                    ix, iy = ix_c + dx, iy_c + dy
                    if ix < 2 or ix > NX - 2 or iy < 2 or iy > NY - 2:
                        continue
                    ov = occ_via.get((ix, iy))
                    if ov is not None and ov != net:
                        continue
                    dist = math.hypot(ix * GRID - px, iy * GRID - py)
                    bias = 0.0
                    if j20_top and (iy * GRID > py + 0.1):
                        bias = 5.0
                    elif j20_bot and (iy * GRID < py - 0.1):
                        bias = 5.0
                    cands.append((dist + bias, ix, iy))
        cands.sort()
        for _, ix, iy in cands:
            gx, gy = round(ix * GRID, 4), round(iy * GRID, 4)
            lay_order = (1, 0) if (j20_top or j20_bot) else (0, 1)
            for li in lay_order:
                lay = LAYS[li]
                os_v = occ_seg[li].get((ix, iy))
                if os_v is not None and os_v != net:
                    continue
                if _seg_clear_on_layer(lay, net, px, py, gx, gy, tw):
                    if math.hypot(gx - px, gy - py) > 1e-4:
                        segs.append(SegObj(net, lay, px, py, gx, gy, tw, "pin_snap"))
                    occ_seg[li][(ix, iy)] = net
                    return ix, iy, li, False
        raise RuntimeError(f"Could not snap pin ({px},{py}) of net {net} onto routing grid")

    # Pre-index own vias/TH pads on grid for O(1) A* lookup + per-net via-clearance cache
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

        # State includes last move direction d_id (0=start, 1=H, 2=V) to penalize staircase bends!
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
                    ov = occ_via.get((nx, ny))
                    if ov is not None and ov != net:
                        continue
                    os_v = occ_seg[li].get((nx, ny))
                    if os_v is not None and os_v != net:
                        continue
                pref = (dy == 0) if li == 0 else (dx == 0)
                bend = 3.5 if (ld != 0 and ld != nd) else 0.0
                # Strong Manhattan HV discipline: B.Cu (li=1) never walls off J20 horizontally!
                wrong_pen = 5.0
                if li == 1 and dy == 0 and 12 <= ny <= 27 and 14 <= nx <= 148:
                    wrong_pen = 18.0
                step_c = (1.0 if pref else wrong_pen) + bend
                ng = g_cur + step_c
                nst = (nx, ny, li, nd)
                if ng < best_g.get(nst, 1e18):
                    best_g[nst] = ng
                    prev[nst] = st
                    heapq.heappush(pq, (ng + 1.25 * h_fn(nx, ny), ng, nx, ny, li, nd))

            # Layer switch via (In2.Cu <-> B.Cu) at current (ix, iy):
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
                ng = g_cur + (0.5 if has_own_via else 22.0)
                nst = (ix, iy, nli, 0)
                if ng < best_g.get(nst, 1e18):
                    best_g[nst] = ng
                    prev[nst] = st
                    heapq.heappush(pq, (ng + 1.25 * h_fn(ix, iy), ng, ix, iy, nli, 0))

        raise RuntimeError(f"A* router found no DRC-clean path for net {net}")

    def _net_span(n: str) -> float:
        pts = list(dict.fromkeys(pin_access[(p.ref, p.num)] for p in pads_by_net[n]))
        return (max(t[0] for t in pts) - min(t[0] for t in pts)) + (max(t[1] for t in pts) - min(t[1] for t in pts))

    for net in sorted(non_rf_nets, key=_net_span):
        pts = list(dict.fromkeys(pin_access[(p.ref, p.num)] for p in pads_by_net[net]))
        if len(pts) < 2:
            continue
        is_pwr = any(k in net for k in ("PWR", "VCC", "VDD", "+5V", "+3V"))
        tw = PWR_TRACE_W if is_pwr else SIG_TRACE_W

        snapped = [_snap_pin_to_grid(px, py, net, tw, is_th) for px, py, is_th in pts]
        tree_nodes: Set[Tuple[int, int, int]] = set()
        if snapped[0][3]:
            tree_nodes.add((snapped[0][0], snapped[0][1], 0))
            tree_nodes.add((snapped[0][0], snapped[0][1], 1))
        else:
            tree_nodes.add((snapped[0][0], snapped[0][1], snapped[0][2]))
        remaining = list(snapped[1:])

        while remaining:
            best_i = min(
                range(len(remaining)),
                key=lambda idx: min(abs(remaining[idx][0] - tx) + abs(remaining[idx][1] - ty) for tx, ty, _ in tree_nodes),
            )
            sx, sy, sli, is_ex = remaining.pop(best_i)
            starts = [(sx, sy, 0), (sx, sy, 1)] if is_ex else [(sx, sy, sli)]
            if any(st in tree_nodes for st in starts):
                continue
            path = _astar_connect(net, starts, tree_nodes, tw)

            # Commit path: merge collinear same-layer grid segments & drop layer-change vias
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
                    # Flush current layer polyline
                    if len(run_pts) >= 2:
                        _add_polyline(segs, net, LAYS[cur_li], run_pts, tw, "astar")
                    # Place stitch via if not already present at (gx, gy)
                    if (ix, iy) not in own_via_grid[net]:
                        if not any(v.net == net and math.hypot(v.x - gx, v.y - gy) < 0.05 for v in vias):
                            if not any(tp.net == net and math.hypot(tp.gx - gx, tp.gy - gy) < 0.45 for tp in th_pads):
                                vias.append(ViaObj(net, gx, gy, tag="astar_via"))
                                own_via_grid[net].add((ix, iy))
                                _mark_circle(gx, gy, VIA_DIA / 2.0 + 0.30, net)
                    cur_li = li
                    run_pts = [(gx, gy)]
                else:
                    # Merge collinear intermediate points!
                    if len(run_pts) >= 2:
                        x0, y0 = run_pts[-2]
                        x1, y1 = run_pts[-1]
                        if (abs(x0 - x1) < 1e-5 and abs(x1 - gx) < 1e-5) or (abs(y0 - y1) < 1e-5 and abs(y1 - gy) < 1e-5):
                            run_pts[-1] = (gx, gy)
                        else:
                            run_pts.append((gx, gy))
                    else:
                        run_pts.append((gx, gy))
            if len(run_pts) >= 2:
                _add_polyline(segs, net, LAYS[cur_li], run_pts, tw, "astar")

    # Post-pass: merge collinear touching/overlapping same-net same-layer same-width H/V segments
    def _merge_collinear_segs(raw_segs: List[SegObj]) -> List[SegObj]:
        h_grp: Dict[Tuple[str, str, float, float], List[Tuple[float, float, str]]] = defaultdict(list)
        v_grp: Dict[Tuple[str, str, float, float], List[Tuple[float, float, str]]] = defaultdict(list)
        kept: List[SegObj] = []
        for s in raw_segs:
            if s.tag.startswith("rf_"):
                kept.append(s)
            elif abs(s.y1 - s.y2) < 1e-6:
                h_grp[(s.net, s.layer, round(s.width, 4), round(s.y1, 4))].append((min(s.x1, s.x2), max(s.x1, s.x2), s.tag))
            elif abs(s.x1 - s.x2) < 1e-6:
                v_grp[(s.net, s.layer, round(s.width, 4), round(s.x1, 4))].append((min(s.y1, s.y2), max(s.y1, s.y2), s.tag))
            else:
                kept.append(s)
        for (net, lay, w, y), ivs in h_grp.items():
            ivs.sort()
            c0, c1, tag = ivs[0]
            for a, b, t in ivs[1:]:
                if a <= c1 + 1e-5:
                    c1 = max(c1, b)
                else:
                    kept.append(SegObj(net, lay, c0, y, c1, y, w, tag))
                    c0, c1, tag = a, b, t
            kept.append(SegObj(net, lay, c0, y, c1, y, w, tag))
        for (net, lay, w, x), ivs in v_grp.items():
            ivs.sort()
            c0, c1, tag = ivs[0]
            for a, b, t in ivs[1:]:
                if a <= c1 + 1e-5:
                    c1 = max(c1, b)
                else:
                    kept.append(SegObj(net, lay, x, c0, x, c1, w, tag))
                    c0, c1, tag = a, b, t
            kept.append(SegObj(net, lay, x, c0, x, c1, w, tag))
        return kept

    segs = _merge_collinear_segs(segs)
    return segs, vias, antipads, rf_lengths


# ---------------------------------------------------------------------------
# Exact 2D Euclidean Geometry Helpers for Strict Copper DRC
# ---------------------------------------------------------------------------
def _pt_seg_dist(px: float, py: float, x1: float, y1: float, x2: float, y2: float) -> float:
    dx, dy = x2 - x1, y2 - y1
    l2 = dx * dx + dy * dy
    if l2 <= 1e-12:
        return math.hypot(px - x1, py - y1)
    t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / l2))
    return math.hypot(px - (x1 + t * dx), py - (y1 + t * dy))


def _ccw(ax: float, ay: float, bx: float, by: float, cx: float, cy: float) -> float:
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)


def _segs_intersect(x1: float, y1: float, x2: float, y2: float,
                    x3: float, y3: float, x4: float, y4: float) -> bool:
    if max(x1, x2) < min(x3, x4) - 1e-9 or max(x3, x4) < min(x1, x2) - 1e-9:
        return False
    if max(y1, y2) < min(y3, y4) - 1e-9 or max(y3, y4) < min(y1, y2) - 1e-9:
        return False
    d1 = _ccw(x3, y3, x4, y4, x1, y1)
    d2 = _ccw(x3, y3, x4, y4, x2, y2)
    d3 = _ccw(x1, y1, x2, y2, x3, y3)
    d4 = _ccw(x1, y1, x2, y2, x4, y4)
    if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)):
        return True
    for d, (px, py, ax, ay, bx, by) in [
        (d1, (x1, y1, x3, y3, x4, y4)),
        (d2, (x2, y2, x3, y3, x4, y4)),
        (d3, (x3, y3, x1, y1, x2, y2)),
        (d4, (x4, y4, x1, y1, x2, y2)),
    ]:
        if abs(d) <= 1e-12 and (min(ax, bx) - 1e-9 <= px <= max(ax, bx) + 1e-9) and (min(ay, by) - 1e-9 <= py <= max(ay, by) + 1e-9):
            return True
    return False


def _seg_seg_dist(x1: float, y1: float, x2: float, y2: float,
                  x3: float, y3: float, x4: float, y4: float) -> float:
    if _segs_intersect(x1, y1, x2, y2, x3, y3, x4, y4):
        return 0.0
    return min(
        _pt_seg_dist(x1, y1, x3, y3, x4, y4),
        _pt_seg_dist(x2, y2, x3, y3, x4, y4),
        _pt_seg_dist(x3, y3, x1, y1, x2, y2),
        _pt_seg_dist(x4, y4, x1, y1, x2, y2),
    )


def _seg_rect_dist(x1: float, y1: float, x2: float, y2: float,
                   cx: float, cy: float, sx: float, sy: float) -> float:
    rx1, rx2 = cx - sx / 2.0, cx + sx / 2.0
    ry1, ry2 = cy - sy / 2.0, cy + sy / 2.0
    # Check endpoints inside rect
    for px, py in ((x1, y1), (x2, y2)):
        if rx1 <= px <= rx2 and ry1 <= py <= ry2:
            return 0.0
    edges = [
        (rx1, ry1, rx2, ry1), (rx2, ry1, rx2, ry2),
        (rx2, ry2, rx1, ry2), (rx1, ry2, rx1, ry1),
    ]
    return min(_seg_seg_dist(x1, y1, x2, y2, ex1, ey1, ex2, ey2) for ex1, ey1, ex2, ey2 in edges)


def _pad_pad_clear(p1: PadObj, p2: PadObj) -> float:
    if p1.shape == "circle" and p2.shape == "circle":
        return math.hypot(p1.gx - p2.gx, p1.gy - p2.gy) - (p1.sx + p2.sx) / 2.0
    if p1.shape == "circle":
        dx = max(0.0, abs(p1.gx - p2.gx) - p2.sx / 2.0)
        dy = max(0.0, abs(p1.gy - p2.gy) - p2.sy / 2.0)
        return math.hypot(dx, dy) - p1.sx / 2.0
    if p2.shape == "circle":
        dx = max(0.0, abs(p2.gx - p1.gx) - p1.sx / 2.0)
        dy = max(0.0, abs(p2.gy - p1.gy) - p1.sy / 2.0)
        return math.hypot(dx, dy) - p2.sx / 2.0
    dx = max(0.0, abs(p1.gx - p2.gx) - (p1.sx + p2.sx) / 2.0)
    dy = max(0.0, abs(p1.gy - p2.gy) - (p1.sy + p2.sy) / 2.0)
    return math.hypot(dx, dy)


def _pad_circle_clear(p: PadObj, cx: float, cy: float, r: float) -> float:
    if p.shape == "circle":
        return math.hypot(p.gx - cx, p.gy - cy) - (p.sx / 2.0 + r)
    dx = max(0.0, abs(cx - p.gx) - p.sx / 2.0)
    dy = max(0.0, abs(cy - p.gy) - p.sy / 2.0)
    return math.hypot(dx, dy) - r


# ---------------------------------------------------------------------------
# KiCad 8 (.kicad_pcb version 20240108) S-Expression Writer (<= 100 KiB!)
# ---------------------------------------------------------------------------
def _fm(v: float) -> str:
    """Compact exact decimal representation for <= 100 KiB KiCad 8 S-expressions."""
    s = f"{v:.3f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def render_kicad8_pcb(fps: List[FootprintObj], net_ids: Dict[str, int],
                      segs: List[SegObj], vias: List[ViaObj], antipads: List[AntipadObj]) -> str:
    lines: List[str] = []
    lines.append('(kicad_pcb (version 20240108) (generator "gen_combo_pcb_layout.py") (generator_version "8.0")')
    lines.append('(general (thickness 1.6) (legacy_teardrops no))')
    lines.append('(paper "A4")')
    lines.append('(title_block (title "SiGeLink-Ultra 4-Site 2.0x2.0mm OpenMPW Combo Die COB Mezzanine") (rev "1.0"))')
    lines.append('(layers (0 "F.Cu" signal) (1 "In1.Cu" power) (2 "In2.Cu" power) (31 "B.Cu" signal) '
                 '(36 "B.SilkS" user) (37 "F.SilkS" user) (38 "B.Mask" user) (39 "F.Mask" user) '
                 '(44 "Edge.Cuts" user) (46 "B.CrtYd" user) (47 "F.CrtYd" user) (48 "B.Fab" user) (49 "F.Fab" user))')
    lines.append('(setup (stackup '
                 '(layer "F.Cu" (type "copper") (thickness 0.035)) '
                 '(layer "dielectric 1" (type "core") (thickness 0.254) (material "Rogers RO4350B") (epsilon_r 3.66) (loss_tangent 0.0037)) '
                 '(layer "In1.Cu" (type "copper") (thickness 0.035)) '
                 '(layer "dielectric 2" (type "core") (thickness 1) (material "Isola 370HR FR-4") (epsilon_r 4) (loss_tangent 0.016)) '
                 '(layer "In2.Cu" (type "copper") (thickness 0.035)) '
                 '(layer "dielectric 3" (type "prepreg") (thickness 0.2) (material "Isola 370HR FR-4") (epsilon_r 4) (loss_tangent 0.016)) '
                 '(layer "B.Cu" (type "copper") (thickness 0.035)) (copper_finish "ENEPIG")) '
                 '(pad_to_mask_clearance 0.05) (allow_soldermask_bridges_in_footprints no))')

    for nname, nid in sorted(net_ids.items(), key=lambda kv: kv[1]):
        lines.append(f'(net {nid} "{nname}")')

    lines.append(
        f'(gr_rect (start 0 0) (end {_fm(BOARD_W)} {_fm(BOARD_H)}) '
        f'(stroke (width 0.15) (type solid)) (fill none) (layer "Edge.Cuts") (uuid "{det_uuid("edge:rect")}"))'
    )
    lines.append(
        f'(gr_text "SiGeLink-Ultra 4-Site COB Mezzanine | RO4350B 254um" (at 37.5 62.5 0) '
        f'(layer "F.SilkS") (uuid "{det_uuid("silk:title")}") (effects (font (size 1.2 1.2) (thickness 0.18))))'
    )
    lines.append(
        f'(gr_text "SITE 4 RF PROBE KEEPOUT (>=12mm SE)" (at 54 27.6 0) '
        f'(layer "F.SilkS") (uuid "{det_uuid("silk:probe")}") (effects (font (size 0.9 0.9) (thickness 0.15))))'
    )

    for fp in fps:
        rot_s = f" {fp.rot:.0f}" if int(round(fp.rot)) % 360 != 0 else ""
        lines.append(
            f'(footprint "{fp.fp_name}"(layer F.Cu)(uuid "{det_uuid(f"fp:{fp.ref}")}")'
            f'(at {_fm(fp.cx)} {_fm(fp.cy)}{rot_s})'
        )
        y_lbl = round(fp.body_h / 2.0 + 0.8, 1)
        lines.append(
            f'(property "Reference" "{fp.ref}"(at 0 {_fm(-y_lbl)})(layer F.SilkS)(effects(font(size 1 1))))'
        )
        lines.append(
            f'(property "Value" "{fp.value}"(at 0 {_fm(y_lbl)})(layer F.Fab)(effects(font(size 1 1))))'
        )
        lines.append(
            f'(fp_rect(start {_fm(-fp.body_w/2)} {_fm(-fp.body_h/2)})(end {_fm(fp.body_w/2)} {_fm(fp.body_h/2)})'
            f'(stroke(width 0.1))(layer F.CrtYd))'
        )
        for p in fp.pads:
            nid = net_ids[p.net]
            ly_str = '*.Cu *.Mask' if p.kind == "thru_hole" else 'F.Cu F.Mask'
            dr_str = f'(drill {_fm(p.drill)})' if p.drill > 0 else ''
            lines.append(
                f'(pad "{p.num}" {p.kind} {p.shape}(at {_fm(p.lx)} {_fm(p.ly)})'
                f'(size {_fm(p.lsx)} {_fm(p.lsy)}){dr_str}(layers {ly_str})(net {nid} "{p.net}"))'
            )
        lines.append(')')

    for sg in segs:
        nid = net_ids[sg.net]
        lines.append(
            f'(segment(start {_fm(sg.x1)} {_fm(sg.y1)})(end {_fm(sg.x2)} {_fm(sg.y2)})'
            f'(width {_fm(sg.width)})(layer "{sg.layer}")(net {nid}))'
        )

    for v in vias:
        nid = net_ids[v.net]
        lines.append(
            f'(via(at {_fm(v.x)} {_fm(v.y)})(size {_fm(v.dia)})(drill {_fm(v.drill)})'
            f'(layers F.Cu B.Cu)(net {nid}))'
        )

    gnd_id = net_ids["GND"]
    lines.append(
        f'(zone (net {gnd_id})(net_name "GND")(layer "In1.Cu")(uuid "{det_uuid("zone:in1_gnd")}")'
        f'(connect_pads(clearance 0.2))(min_thickness 0.2)(fill yes(thermal_gap 0.25)(thermal_bridge_width 0.3))'
        f'(polygon (pts (xy 0.4 0.4)(xy {_fm(BOARD_W-0.4)} 0.4)(xy {_fm(BOARD_W-0.4)} {_fm(BOARD_H-0.4)})(xy 0.4 {_fm(BOARD_H-0.4)}))))'
    )

    for ap in antipads:
        x1, x2 = ap.cx - ap.wx / 2.0, ap.cx + ap.wx / 2.0
        y1, y2 = ap.cy - ap.wy / 2.0, ap.cy + ap.wy / 2.0
        lines.append(
            f'(zone (net 0)(net_name "")(layer "In1.Cu")(name "{ap.name}")(uuid "{det_uuid(f"ap:{ap.name}")}")'
            f'(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))'
            f'(polygon (pts (xy {_fm(x1)} {_fm(y1)})(xy {_fm(x2)} {_fm(y1)})(xy {_fm(x2)} {_fm(y2)})(xy {_fm(x1)} {_fm(y2)}))))'
        )

    kp_pts = "".join(f"(xy {_fm(x)} {_fm(y)})" for x, y in PROBE_KEEPOUT_POLY)
    lines.append(
        f'(zone (net 0)(net_name "")(layer "F.Cu")(name "SITE4_RF_PROBE_KEEPOUT_SE_12MM")'
        f'(uuid "{det_uuid("zone:site4_probe_keepout")}")'
        f'(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour allowed)(footprints not_allowed))'
        f'(polygon (pts {kp_pts})))'
    )

    lines.append(')')
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Strict Built-In Geometric Copper DRC + Netlist Parity Verifier
# ---------------------------------------------------------------------------
def run_strict_pcb_drc(
    pcb_text: str,
    fps: List[FootprintObj],
    net_ids: Dict[str, int],
    segs: List[SegObj],
    vias: List[ViaObj],
    antipads: List[AntipadObj],
    rf_lengths: Dict[str, float],
    bom_csv: Path,
    erc_json: Path,
) -> Dict:
    """Comprehensive geometric copper-to-copper DRC & schematic/BOM parity verifier."""
    # 1. KiCad 8 S-expression balance, version, UUID uniqueness, file size <= 100 KiB
    size_bytes = len(pcb_text.encode("utf-8"))
    depth, in_str, esc = 0, False, False
    for ch in pcb_text:
        if esc:
            esc = False
            continue
        if ch == "\\" and in_str:
            esc = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if not in_str:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth < 0:
                break
    sexpr_balanced = (depth == 0 and not in_str)
    has_kicad8_ver = "(kicad_pcb (version 20240108)" in pcb_text
    uuids = re.findall(r'\(uuid "([^"]+)"\)', pcb_text)
    dup_uuids = len(uuids) - len(set(uuids))

    # 2. Exact BOM (44/44) & ERC Netlist (53/53) Parity
    with open(bom_csv, "r", newline="") as fp_b:
        bom_refs = [row["RefDes"] for row in csv.DictReader(fp_b)]
    erc_rep = json.loads(erc_json.read_text())
    erc_expected_nets = int(erc_rep["strict_netlist_erc"]["total_nets"])
    pcb_refs = [f.ref for f in fps]
    missing_bom = sorted(set(bom_refs) - set(pcb_refs))
    extra_bom = sorted(set(pcb_refs) - set(bom_refs))
    pcb_named_nets = sorted(n for n in net_ids if n != "")
    sch_named_nets = sorted({p[1] for c in sch_gen.COMPONENTS for p in c.pins})
    missing_nets = sorted(set(sch_named_nets) - set(pcb_named_nets))
    extra_nets = sorted(set(pcb_named_nets) - set(sch_named_nets))

    # 3. Exact 2D Geometric Copper-to-Copper Clearance Check (>= 0.127 mm on ALL 4 layers!)
    min_clr = 1e9
    clr_violations: List[str] = []
    min_trace_w = min((s.width for s in segs), default=0.0)
    under_width = [s for s in segs if s.width < MIN_TRACE_W - 1e-6]

    segs_by_layer: Dict[str, List[SegObj]] = defaultdict(list)
    for s in segs:
        segs_by_layer[s.layer].append(s)
    all_pads = [p for fp in fps for p in fp.pads]
    pads_by_layer: Dict[str, List[PadObj]] = defaultdict(list)
    for p in all_pads:
        for lay in p.layers:
            pads_by_layer[lay].append(p)

    # 3a. Segment-to-Segment on same layer (different nets)
    for lay, ls in segs_by_layer.items():
        n = len(ls)
        bbs = [(min(s.x1, s.x2), max(s.x1, s.x2), min(s.y1, s.y2), max(s.y1, s.y2)) for s in ls]
        for i in range(n):
            si = ls[i]
            x1i, x2i, y1i, y2i = bbs[i]
            for j in range(i + 1, n):
                sj = ls[j]
                if si.net == sj.net:
                    continue
                x1j, x2j, y1j, y2j = bbs[j]
                pad_m = (si.width + sj.width) / 2.0 + min(min_clr, 1.0)
                if x2i + pad_m < x1j or x2j + pad_m < x1i or y2i + pad_m < y1j or y2j + pad_m < y1i:
                    continue
                d = _seg_seg_dist(si.x1, si.y1, si.x2, si.y2, sj.x1, sj.y1, sj.x2, sj.y2) - (si.width + sj.width) / 2.0
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"seg-seg {lay} {si.net}/{sj.net} clr={d:.4f}mm")

    # 3b. Segment-to-Pad on same layer (different nets)
    for lay, ls in segs_by_layer.items():
        lp = pads_by_layer[lay]
        for s in ls:
            sx1, sx2 = min(s.x1, s.x2), max(s.x1, s.x2)
            sy1, sy2 = min(s.y1, s.y2), max(s.y1, s.y2)
            for p in lp:
                if p.net == s.net or p.net == "":
                    continue
                pad_m = s.width / 2.0 + max(p.sx, p.sy) / 2.0 + min(min_clr, 1.0)
                if p.gx + pad_m < sx1 or p.gx - pad_m > sx2 or p.gy + pad_m < sy1 or p.gy - pad_m > sy2:
                    continue
                if p.shape == "circle":
                    d = _pt_seg_dist(p.gx, p.gy, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + p.sx / 2.0)
                else:
                    d = _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) - s.width / 2.0
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"seg-pad {lay} {s.net}/{p.ref}:{p.num}({p.net}) clr={d:.4f}mm")

    # 3c. Segment-to-Via (vias punch through all 4 layers)
    for s in segs:
        for v in vias:
            if v.net == s.net:
                continue
            d = _pt_seg_dist(v.x, v.y, s.x1, s.y1, s.x2, s.y2) - (s.width / 2.0 + v.dia / 2.0)
            if d < min_clr:
                min_clr = d
            if d < MIN_CLEARANCE - 1e-4:
                clr_violations.append(f"seg-via {s.layer} {s.net}/{v.net}@{v.x:.2f},{v.y:.2f} clr={d:.4f}mm")

    # 3d. Pad-to-Pad on same layer (different nets, skip unconnected spare J20 pins net=="")
    for lay, lp in pads_by_layer.items():
        n = len(lp)
        for i in range(n):
            pi = lp[i]
            if pi.net == "":
                continue
            for j in range(i + 1, n):
                pj = lp[j]
                if pj.net == "" or pi.net == pj.net:
                    continue
                d = _pad_pad_clear(pi, pj)
                if d < min_clr:
                    min_clr = d
                if d < MIN_CLEARANCE - 1e-4:
                    clr_violations.append(f"pad-pad {lay} {pi.ref}:{pi.num}/{pj.ref}:{pj.num} clr={d:.4f}mm")

    # 3e. Pad-to-Via & Via-to-Via
    for p in all_pads:
        if p.net == "":
            continue
        for v in vias:
            if v.net == p.net:
                continue
            d = _pad_circle_clear(p, v.x, v.y, v.dia / 2.0)
            if d < min_clr:
                min_clr = d
            if d < MIN_CLEARANCE - 1e-4:
                clr_violations.append(f"pad-via {p.ref}:{p.num}({p.net})/{v.net} clr={d:.4f}mm")
    for i in range(len(vias)):
        for j in range(i + 1, len(vias)):
            if vias[i].net == vias[j].net:
                continue
            d = math.hypot(vias[i].x - vias[j].x, vias[i].y - vias[j].y) - (vias[i].dia + vias[j].dia) / 2.0
            if d < min_clr:
                min_clr = d
            if d < MIN_CLEARANCE - 1e-4:
                clr_violations.append(f"via-via {vias[i].net}/{vias[j].net} clr={d:.4f}mm")

    # 4. Via drill/annular ring & Board-edge clearance (>= 0.30 mm, excluding edge-launch K pads)
    min_via_drill = min((v.drill for v in vias), default=0.0)
    min_annular = min(((v.dia - v.drill) / 2.0 for v in vias), default=0.0)
    min_edge_clr = 1e9
    edge_violations: List[str] = []
    for p in all_pads:
        if p.edge_launch:
            continue
        ec = min(p.gx - p.sx / 2.0, BOARD_W - (p.gx + p.sx / 2.0),
                 p.gy - p.sy / 2.0, BOARD_H - (p.gy + p.sy / 2.0))
        min_edge_clr = min(min_edge_clr, ec)
        if ec < MIN_EDGE_CLEAR - 1e-4:
            edge_violations.append(f"pad {p.ref}:{p.num} edge={ec:.3f}mm")
    for v in vias:
        ec = min(v.x - v.dia / 2.0, BOARD_W - (v.x + v.dia / 2.0),
                 v.y - v.dia / 2.0, BOARD_H - (v.y + v.dia / 2.0))
        min_edge_clr = min(min_edge_clr, ec)
        if ec < MIN_EDGE_CLEAR - 1e-4:
            edge_violations.append(f"via {v.net}@{v.x:.2f},{v.y:.2f} edge={ec:.3f}mm")

    # 5. Courtyard non-overlap across all 44 footprints
    fp_overlaps: List[str] = []
    for i in range(len(fps)):
        fi = fps[i]
        wi, hi = (fi.body_h, fi.body_w) if int(round(fi.rot)) % 180 == 90 else (fi.body_w, fi.body_h)
        for j in range(i + 1, len(fps)):
            fj = fps[j]
            wj, hj = (fj.body_h, fj.body_w) if int(round(fj.rot)) % 180 == 90 else (fj.body_w, fj.body_h)
            if abs(fi.cx - fj.cx) < (wi + wj) / 2.0 - 0.05 and abs(fi.cy - fj.cy) < (hi + hj) / 2.0 - 0.05:
                fp_overlaps.append(f"{fi.ref}/{fj.ref}")

    # 6. Exact Union-Find Copper Connectivity Check across all 53 nets (0 open nets / 0 airwires!)
    open_nets: List[str] = []
    for net in pcb_named_nets:
        npads = [p for p in all_pads if p.net == net]
        if len(npads) < 2:
            open_nets.append(f"{net}:lt2_pads")
            continue
        nsegs = [s for s in segs if s.net == net]
        nvias = [v for v in vias if v.net == net]
        # Build nodes: pads (0..P-1), segs (P..P+S-1), vias (P+S..P+S+V-1), plus optional In1.Cu GND plane node!
        P, S, V = len(npads), len(nsegs), len(nvias)
        has_gnd_plane = (net == "GND")
        tot_nodes = P + S + V + (1 if has_gnd_plane else 0)
        parent = list(range(tot_nodes))

        def find(a: int) -> int:
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        tol = 0.05
        # Pad <-> Seg
        for pi_idx, p in enumerate(npads):
            for si_idx, s in enumerate(nsegs):
                if s.layer in p.layers:
                    if _seg_rect_dist(s.x1, s.y1, s.x2, s.y2, p.gx, p.gy, p.sx, p.sy) <= s.width / 2.0 + tol:
                        union(pi_idx, P + si_idx)
            # Pad <-> Via
            for vi_idx, v in enumerate(nvias):
                if _pad_circle_clear(p, v.x, v.y, v.dia / 2.0) <= tol:
                    union(pi_idx, P + S + vi_idx)
            # TH pad or In1.Cu GND plane
            if has_gnd_plane and "In1.Cu" in p.layers:
                union(pi_idx, P + S + V)
        # Seg <-> Seg (same layer)
        for i in range(S):
            si = nsegs[i]
            for j in range(i + 1, S):
                sj = nsegs[j]
                if si.layer == sj.layer:
                    if _seg_seg_dist(si.x1, si.y1, si.x2, si.y2, sj.x1, sj.y1, sj.x2, sj.y2) <= (si.width + sj.width) / 2.0 + tol:
                        union(P + i, P + j)
            # Seg <-> Via
            for vi_idx, v in enumerate(nvias):
                if _pt_seg_dist(v.x, v.y, si.x1, si.y1, si.x2, si.y2) <= (si.width / 2.0 + v.dia / 2.0 + tol):
                    union(P + i, P + S + vi_idx)
        # Via <-> In1.Cu GND plane (outside antipads)
        if has_gnd_plane:
            for vi_idx, v in enumerate(nvias):
                in_ap = any(abs(v.x - ap.cx) < ap.wx / 2.0 and abs(v.y - ap.cy) < ap.wy / 2.0 for ap in antipads)
                if not in_ap:
                    union(P + S + vi_idx, P + S + V)
        roots = {find(i) for i in range(P)}
        if len(roots) > 1:
            open_nets.append(f"{net}({len(roots)}_islands)")

    # 7. Site 4 Bare-Die RF Probe Approach Keepout Verification (>= 12 mm SE tall-component clearance!)
    kp_x1, kp_y1 = PROBE_KEEPOUT_POLY[0]
    kp_x2, kp_y2 = PROBE_KEEPOUT_POLY[2]
    probe_intrusions: List[str] = []
    min_tall_se_clear = 1e9
    for fp in fps:
        if fp.height_mm <= TALL_HEIGHT_THRESH_MM:
            continue
        w, h = (fp.body_h, fp.body_w) if int(round(fp.rot)) % 180 == 90 else (fp.body_w, fp.body_h)
        fx1, fx2 = fp.cx - w / 2.0, fp.cx + w / 2.0
        fy1, fy2 = fp.cy - h / 2.0, fp.cy + h / 2.0
        # Check intrusion into explicit Site 4 keepout Rule Area [36..70] x [26..60]
        if fx2 > kp_x1 and fx1 < kp_x2 and fy2 > kp_y1 and fy1 < kp_y2:
            probe_intrusions.append(f"{fp.ref}(h={fp.height_mm}mm)@({fp.cx},{fp.cy})")
        # Compute distance from U23 bare-die edge (48+/-1, 38+/-1) to tall component on South/East side
        if fp.cx >= U23_CX - 10.0 and fp.cy >= U23_CY - 10.0:
            dx = max(0.0, max(fx1 - (U23_CX + 1.0), (U23_CX - 1.0) - fx2))
            dy = max(0.0, max(fy1 - (U23_CY + 1.0), (U23_CY - 1.0) - fy2))
            dist = math.hypot(dx, dy)
            min_tall_se_clear = min(min_tall_se_clear, dist)
            if dist < PROBE_MIN_CLEAR_MM:
                probe_intrusions.append(f"{fp.ref}_dist={dist:.2f}mm<12mm")

    # 8. L2 Antipad Cutout & RF Differential Length-Match Checks
    dc_antipads = [a for a in antipads if a.ref in ("C26", "C27", "C28", "C29")]
    k_antipads = [a for a in antipads if a.ref in ("J21", "J22", "J23", "J24", "J25", "J26")]
    antipads_ok = (len(dc_antipads) == 4 and len(k_antipads) == 6)
    rf_match_ok = (
        rf_lengths["TX_delta_mm"] <= 0.05
        and rf_lengths["RX_delta_mm"] <= 0.05
        and abs(rf_lengths["CAL_THRU_mm"] - 20.0) <= 0.10
    )

    checks = {
        "kicad8_sexpr_balanced_and_version_ok": bool(sexpr_balanced and has_kicad8_ver),
        "file_size_le_100kib": bool(size_bytes <= 102400),
        "zero_duplicate_uuids": bool(dup_uuids == 0),
        "bom_59_of_59_parity": bool(len(fps) == len(bom_refs) == 59 and not missing_bom and not extra_bom),
        "netlist_56_of_56_parity": bool(len(pcb_named_nets) == erc_expected_nets == 56 and not missing_nets and not extra_nets),
        "copper_100pct_connected_zero_opens": bool(len(open_nets) == 0),
        "copper_clearance_ge_0p127mm_zero_shorts": bool(len(clr_violations) == 0 and min_clr >= MIN_CLEARANCE - 1e-4),
        "min_trace_width_ge_0p127mm": bool(len(under_width) == 0 and min_trace_w >= MIN_TRACE_W - 1e-6),
        "via_drill_0p20_annular_0p125mm": bool(min_via_drill >= 0.20 - 1e-6 and min_annular >= 0.125 - 1e-6),
        "board_edge_clearance_ge_0p30mm": bool(len(edge_violations) == 0 and min_edge_clr >= MIN_EDGE_CLEAR - 1e-4),
        "zero_footprint_courtyard_overlaps": bool(len(fp_overlaps) == 0),
        "rf_diff_length_match_le_0p05mm": bool(rf_match_ok),
        "l2_antipads_verified_4dc_6k": bool(antipads_ok),
        "site4_probe_keepout_ge_12mm_zero_intrusions": bool(len(probe_intrusions) == 0 and min_tall_se_clear >= PROBE_MIN_CLEAR_MM),
    }

    return {
        "pcb_file_bytes": size_bytes,
        "sexpr_balanced": sexpr_balanced,
        "duplicate_uuids": dup_uuids,
        "footprint_count": len(fps),
        "bom_expected_count": len(bom_refs),
        "net_count": len(pcb_named_nets),
        "erc_expected_net_count": erc_expected_nets,
        "segment_count": len(segs),
        "via_count": len(vias),
        "l2_antipad_count": len(antipads),
        "min_copper_clearance_mm": round(min_clr, 4),
        "clearance_violations_count": len(clr_violations),
        "clearance_violations_sample": clr_violations[:10],
        "min_trace_width_mm": round(min_trace_w, 4),
        "min_via_drill_mm": round(min_via_drill, 4),
        "min_via_annular_ring_mm": round(min_annular, 4),
        "min_board_edge_clearance_mm": round(min_edge_clr, 4),
        "courtyard_overlaps": fp_overlaps,
        "open_nets_count": len(open_nets),
        "open_nets": open_nets[:10],
        "rf_lengths_mm": rf_lengths,
        "site4_probe_keepout_box_mm": [kp_x1, kp_y1, kp_x2, kp_y2],
        "min_tall_component_se_clearance_mm": round(min_tall_se_clear, 3),
        "probe_keepout_intrusions": probe_intrusions,
        "checks": checks,
        "pass": bool(all(checks.values())),
    }


def run_drc_mutation_tests(pcb_text, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json) -> Dict:
    """4/4 non-vacuity mutation tests proving our geometric copper DRC catches real layout defects."""
    # M1: Inject a same-layer copper short on F.Cu between two different nets
    segs_m1 = list(segs) + [SegObj("PAD_TXN", "F.Cu", 42.0, 58.0, 42.0, 62.0, 0.20, "mut_short")]
    r1 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs_m1, vias, antipads, rf_lengths, bom_csv, erc_json)

    # M2: Inject an under-width trace (< 0.127 mm)
    segs_m2 = list(segs) + [SegObj("GND", "B.Cu", 2.0, 2.0, 3.0, 2.0, 0.080, "mut_thin")]
    r2 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs_m2, vias, antipads, rf_lengths, bom_csv, erc_json)

    # M3: Inject RF differential length skew (|dL| = 0.25 mm > 0.05 mm)
    rf_m3 = dict(rf_lengths, TX_delta_mm=0.25)
    r3 = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias, antipads, rf_m3, bom_csv, erc_json)

    # M4: Inject a tall jumper intruding into the Site 4 South/East RF probe keepout
    bad_fp = FootprintObj("JP_BAD", "MUT", "MUT", "MUT", 56.0, 44.0, 0.0, 8.5, 2.5, 5.0, [])
    r4 = run_strict_pcb_drc(pcb_text, list(fps) + [bad_fp], net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json)

    muts = {
        "m1_copper_short_caught": (not r1["checks"]["copper_clearance_ge_0p127mm_zero_shorts"]),
        "m2_under_width_trace_caught": (not r2["checks"]["min_trace_width_ge_0p127mm"]),
        "m3_rf_length_skew_caught": (not r3["checks"]["rf_diff_length_match_le_0p05mm"]),
        "m4_probe_keepout_intrusion_caught": (not r4["checks"]["site4_probe_keepout_ge_12mm_zero_intrusions"]),
    }
    muts["pass"] = bool(all(muts.values()))
    return muts


def _count_nans(obj) -> int:
    if isinstance(obj, dict):
        return sum(_count_nans(v) for v in obj.values())
    if isinstance(obj, list):
        return sum(_count_nans(v) for v in obj)
    if isinstance(obj, float) and not math.isfinite(obj):
        return 1
    return 0


def generate(out_dir: Path) -> Dict:
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    bom_csv = out_dir / "sigelink_combo_adapter_bom.csv"
    erc_json = out_dir / "combo_adapter_erc_report.json"

    fps, net_ids = build_placements_and_footprints()
    segs, vias, antipads, rf_lengths = route_all_nets(fps)
    pcb_text = render_kicad8_pcb(fps, net_ids, segs, vias, antipads)

    pcb_path = out_dir / "sigelink_combo_adapter.kicad_pcb"
    pcb_path.write_text(pcb_text, encoding="utf-8")

    drc = run_strict_pcb_drc(pcb_text, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json)
    muts = run_drc_mutation_tests(pcb_text, fps, net_ids, segs, vias, antipads, rf_lengths, bom_csv, erc_json)

    report = {
        "schema_version": "1.0-combo-pcb-drc-report",
        "board_name": "SiGeLink-Ultra 4-Site 2.0x2.0mm OpenMPW Combo Die COB Mezzanine",
        "kicad_pcb_file": "eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pcb",
        "kicad_format_version": 20240108,
        "board_dimensions_mm": [BOARD_W, BOARD_H],
        "layer_count": 4,
        "drc_tool": "built_in_kicad8_geometric_copper_drc (kicad-cli not installed on host)",
        "rf_geometry_from_pcb_sim_3_mm": {
            "cpwg_50ohm_w_mm": RF_SE_W,
            "cpwg_100ohm_diff_w_mm": RF_DIFF_W,
            "cpwg_100ohm_diff_s_mm": RF_DIFF_S,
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
    if len(rep_txt.encode()) > 102400:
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
        f"[PCB-SIM-4] Generated sigelink_combo_adapter.kicad_pcb ({d['pcb_file_bytes']:,} B) | "
        f"fp={d['footprint_count']}/{d['bom_expected_count']} nets={d['net_count']}/{d['erc_expected_net_count']} "
        f"segs={d['segment_count']} vias={d['via_count']} | "
        f"min_clr={d['min_copper_clearance_mm']}mm opens={d['open_nets_count']} shorts={d['clearance_violations_count']} | "
        f"TX_dL={d['rf_lengths_mm']['TX_delta_mm']}mm RX_dL={d['rf_lengths_mm']['RX_delta_mm']}mm "
        f"CAL={d['rf_lengths_mm']['CAL_THRU_mm']}mm | SE_probe_clr={d['min_tall_component_se_clearance_mm']}mm | "
        f"muts={rep['drc_mutation_tests']['pass']} | all_pass={rep['all_pass']}",
        flush=True,
    )
    if not rep["all_pass"]:
        print(json.dumps(rep, indent=2))
    return 0 if rep["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
