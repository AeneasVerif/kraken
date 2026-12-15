#!/usr/bin/env python3
"""TT27a Companion Eval PCB (Rev 1.1) — Placements, Exact Manufacturer-PDF Footprints, Silkscreen Placer, and KiCad 8 S-Expression Emitter."""
from __future__ import annotations

import argparse
import heapq
import json
import math
import re
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "eval_pcb"))
import gen_tt27a_eval_kicad as sch_gen  # noqa: E402

OUT_DIR = ROOT / "eval_pcb" / "tt27a_eval_carrier"
MAX_FILE_BYTES = 100 * 1024  # 102,400 B

BOARD_W = 100.0
BOARD_H = 70.0
ALL_CU = ("F.Cu", "In1.Cu", "In2.Cu", "B.Cu")

RF_SE_W = 0.483
RF_DIFF_W = 0.365
RF_DIFF_S = 0.250
SIG_W = 0.200
PWR_W = 0.250
MIN_W = 0.127
MIN_CLR = 0.127
MIN_EDGE_CLR = 0.300
VIA_DIA = 0.450
VIA_DRILL = 0.200

MOUNTING_HOLES = [
    ("MH1", 5.0, 5.0),
    ("MH2", 95.0, 5.0),
    ("MH3", 5.0, 65.0),
    ("MH4", 95.0, 65.0),
]
MH_DRILL = 3.2
MH_KEEPOUT_R = 3.25  # Ø6.5 mm screw-head keepout on ALL 4 layers

FIDUCIALS = [
    ("FID1", "F.Cu", 10.5, 10.0),
    ("FID2", "F.Cu", 89.5, 11.5),
    ("FID3", "F.Cu", 12.0, 59.5),
    ("FID4", "B.Cu", 10.5, 58.0),
    ("FID5", "B.Cu", 88.0, 59.5),
    ("FID6", "B.Cu", 89.5, 10.0),
]

# L3 (In2.Cu) split power planes — 4 strictly disjoint single-supply rectilinear polygons (>= 1.0 mm apart)
L3_POWER_ZONES: Dict[str, Tuple[List[Tuple[float, float, float, float]], List[Tuple[float, float]]]] = {
    "V5P": (
        [(2.0, 2.0, 34.0, 31.0)],
        [(2.0, 2.0), (34.0, 2.0), (34.0, 31.0), (2.0, 31.0)],
    ),
    "V3V3": (
        [(2.0, 32.0, 34.0, 40.0), (34.0, 32.0, 35.0, 34.0), (35.0, 2.0, 98.0, 34.0)],
        [(2.0, 32.0), (35.0, 32.0), (35.0, 2.0), (98.0, 2.0), (98.0, 34.0), (34.0, 34.0), (34.0, 40.0), (2.0, 40.0)],
    ),
    "VDPWR": (
        [(35.0, 35.0, 84.5, 52.5)],
        [(35.0, 35.0), (84.5, 35.0), (84.5, 52.5), (35.0, 52.5)],
    ),
    "V5A": (
        [(2.0, 41.0, 34.0, 68.0), (34.0, 53.5, 98.0, 68.0), (85.5, 41.0, 98.0, 53.5)],
        [(2.0, 41.0), (34.0, 41.0), (34.0, 53.5), (85.5, 53.5), (85.5, 41.0), (98.0, 41.0), (98.0, 68.0), (2.0, 68.0)],
    ),
}
PLANE_NETS = {"GND"} | set(L3_POWER_ZONES.keys())


def _f(v: float) -> str:
    s = f"{v:.2f}".rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def _f3(v: float) -> str:
    s = f"{v:.3f}".rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def _rot_pt_kicad(lx: float, ly: float, deg: float) -> Tuple[float, float]:
    """Exact KiCad 8 CCW rotation in Y-down PCB coordinates:
    X' = X*cos(a) + Y*sin(a), Y' = -X*sin(a) + Y*cos(a).
    """
    r = math.radians(deg)
    c, s = math.cos(r), math.sin(r)
    return lx * c + ly * s, -lx * s + ly * c


@dataclass
class PadObj:
    ref: str
    num: str
    net: str
    kind: str
    shape: str
    gx: float
    gy: float
    sx: float
    sy: float
    lx: float
    ly: float
    lsx: float
    lsy: float
    drill: float
    drill_y: float
    layers: Tuple[str, ...]
    has_paste: bool = True
    is_thermal_pad: bool = False
    paste_ratio: float = 1.0
    edge_launch: bool = False
    paste_only: bool = False
    abs_rot: float = 0.0


@dataclass
class FootprintObj:
    ref: str
    value: str
    mpn: str
    fp_name: str
    cx: float
    cy: float
    rot: float
    layer: str
    body_w: float
    body_h: float
    pads: List[PadObj]
    is_mlcc_large: bool = False
    is_mechanical: bool = False
    silk_ref_xy: Tuple[float, float] = (0.0, 0.0)
    silk_hide: bool = False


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
    solid_thermal: bool = False


@dataclass
class KeepoutObj:
    name: str
    layers: Tuple[str, ...]
    cx: float
    cy: float
    wx: float
    wy: float


def _make_pad(
    ref: str, num: str, net: str, kind: str, shape: str,
    fcx: float, fcy: float, frot: float,
    lx: float, ly: float, lsx: float, lsy: float,
    drill: float = 0.0, drill_y: float = 0.0, has_paste: bool = True,
    is_thermal_pad: bool = False, paste_ratio: Optional[float] = None,
    edge_launch: bool = False, layer: str = "F.Cu", paste_only: bool = False,
) -> PadObj:
    rx, ry = _rot_pt_kicad(lx, ly, frot)
    gsx, gsy = (lsy, lsx) if int(round(frot)) % 180 == 90 else (lsx, lsy)
    if paste_only:
        cu_layers: Tuple[str, ...] = ()
    elif kind == "thru_hole":
        cu_layers = ALL_CU
    elif kind == "np_thru_hole":
        cu_layers = ()
    else:
        cu_layers = (layer,)
    # Universal L-PST-03 rule: every non-thermal SMT pad with area >= 1.50 mm^2 gets -8% paste reduction!
    if paste_ratio is None:
        paste_ratio = 0.92 if (kind == "smd" and has_paste and not is_thermal_pad and not paste_only and (lsx * lsy) >= 1.50) else 1.0
    return PadObj(
        ref=ref, num=num, net=net, kind=kind, shape=shape,
        gx=round(fcx + rx, 3), gy=round(fcy + ry, 3),
        sx=round(gsx, 3), sy=round(gsy, 3),
        lx=round(lx, 3), ly=round(ly, 3),
        lsx=round(lsx, 3), lsy=round(lsy, 3),
        drill=drill, drill_y=drill_y, layers=cu_layers, has_paste=has_paste,
        is_thermal_pad=is_thermal_pad, paste_ratio=paste_ratio, edge_launch=edge_launch,
        paste_only=paste_only, abs_rot=(frot % 360.0),
    )


def _point_in_zone(x: float, y: float, z: Tuple[List[Tuple[float, float, float, float]], List[Tuple[float, float]]]) -> bool:
    for _, mx, my in MOUNTING_HOLES:
        if math.hypot(x - mx, y - my) <= MH_KEEPOUT_R + 0.35:
            return False
    return any(r[0] + 0.3 <= x <= r[2] - 0.3 and r[1] + 0.3 <= y <= r[3] - 0.3 for r in z[0])


def build_placements_and_footprints() -> Tuple[List[FootprintObj], Dict[str, int]]:
    comp_map = {c.ref: c for c in sch_gen.COMPONENTS}
    pin_net_map: Dict[Tuple[str, str], str] = {}
    all_nets: Set[str] = set()
    for c in sch_gen.COMPONENTS:
        for pnum, net in c.pins:
            if not net.startswith("NC_"):
                pin_net_map[(c.ref, pnum)] = net
                all_nets.add(net)

    # Assign smallest net IDs (1..9) to highest pad-count nets for compact KiCad 8 output
    net_freq: Dict[str, int] = defaultdict(int)
    for n in pin_net_map.values():
        net_freq[n] += 1
    net_ids = {"": 0, "GND": 1}
    for idx, n in enumerate(sorted(all_nets - {"GND"}, key=lambda k: (-net_freq[k], k)), start=2):
        net_ids[n] = idx

    def pnet(ref: str, pnum: str) -> str:
        return pin_net_map.get((ref, pnum), "")

    # Exact KiCad 8 CCW Y-down floorplan (100 x 70 mm):
    # - J2, J3 (South edge y=70, inward -y): rot=90.0 (CCW!)
    # - J6 (North edge y=0, inward +y): rot=270.0 (CCW!)
    # - J4, J5 (East edge x=100, inward -x): rot=180.0
    # - U6 (OPA2320): rot=270.0 -> pins 1..4 NORTH (VREF), pins 5..8 SOUTH (5=UA4 SW facing J8.26!)
    # - T1 (TC1-1T+ AT224-1A): rot=0.0 -> 6=VIN/4=GND SOUTH facing J2, 1=BAL_P/2=VCM04/3=BAL_N NORTH facing R23/R24!
    place: Dict[str, Tuple[float, float, float]] = {
        # --- West: USB-C +5V Inlet Protection, +3.30V TPS7A2033, Damped +5V_ANA, Outward LEDs/Kill ---
        "J1":   ( 3.55, 20.0,   0.0),  # USB4125-GF-A (front shield legs 2.60mm from West edge x=0 per usb4125_p1!)
        "RN3":  (10.5,  20.0,  90.0),  # 2x5.10k USB-C CC1/CC2 Rd pair
        "F1":   (17.5,  14.5,   0.0),  # 1812 PTC
        "D1":   (17.5,  21.0,   0.0),  # SMBJ5.0A TVS
        "Q1":   (25.0,  14.5,   0.0),  # DMP2035U reverse-pol PMOS
        "D2":   (25.0,  20.0,   0.0),  # 5.1V Zener
        "R3":   (25.0,  24.5,   0.0),  # 100k Q1 gate PD
        "C1":   (16.5,  29.0,   0.0),  # 47uF polarized polymer electrolytic bulk cap
        "U2":   (24.5,  33.0,   0.0),  # TPS7A2033PDBVR +3.30V LDO
        "C3":   (31.0,  35.0,  90.0),  # 0805 +3.30V output cap (parallel to West edge)
        "FB1":  (16.5,  42.5,   0.0),  # V5P -> V5A ferrite
        "R6":   (22.0,  42.5,   0.0),  # 1.0R damping
        "C4":   (28.0,  42.5,  90.0),  # 0805 V5A bulk (parallel to West edge)
        # Outward West-Edge Momentary Kill Switch & VDPWR_PG Status LED
        "SW1":  ( 4.5,  29.5,   0.0),
        "D8":   ( 4.5,  37.5,  90.0),
        "R4":   ( 9.5,  37.5,   0.0),  # 1.00k D8 LED resistor
        "Q2":   (15.0,  37.5,   0.0),  # 2N7002 PG LED buffer
        "TP1":  (69.5,  51.5,   0.0),  # 3-pad 0-paste analog scope strip (1=VDPWR, 2=GND 2.54mm spring!, 3=UA2 VREF!)

        # --- North: Keyed Host MPSSE J7 (rot=180: standard F.Cu chirality +6.45mm^2, notch North, Pin 1 NE, even pins South facing ESD!), Clocks ---
        "J7":   (47.5,  10.5, 180.0),  # Keyed 2x8 Host MPSSE header (rot=180 -> exact standard F.Cu chirality, even pins South!)
        "U10":  (39.5,  17.5, 180.0),  # USBLC6-4SC6 GPIO ESD zero-crossover below J7.11/12/15
        "U13":  (47.5,  17.5, 180.0),  # USBLC6-4SC6 I2C/KILL_N/H_VEN ESD zero-crossover below J7.8..10/14
        "U9":   (55.5,  17.5, 180.0),  # USBLC6-4SC6 SPI ESD zero-crossover below J7.3..6 (short straight SPI to J8!)
        "D5":   (41.2,   5.8,   0.0),  # TPD1E10B06 30kV ESD directly north of J7.13 VD_PG (directly above U3!)
        "RN2":  (43.5,  24.0,   0.0),  # 4x10k boot-strap array aligned to J7 rot=180
        "RN1":  (54.5,  24.0,   0.0),  # 4x33R SPI damping array zero-crossover below U9 -> J8!
        "RN5":  (61.5,  23.0,  90.0),  # 2x4.70k I2C SCL/SDA PUs
        "U11":  (56.5,  28.5,   0.0),  # SN74LVC1G08 AND gate
        "C23":  (62.0,  28.5,   0.0),  # U8/U11 bypass
        # Quiet Quartz XO closer to J7/U3/J8.5 (cuts VD_PG & D_CLK length by 16mm!)
        "Y1":   (67.5,  15.5,   0.0),  # 83.333MHz Quartz XO (OE=VD_PG!)
        "C22":  (67.5,  10.5,   0.0),  # Y1 bypass
        "RN8":  (72.0,  23.5,   0.0),  # 2x33R clock damping pair (UI3 & D_CLK)
        # AC-Coupled + V3V3/2 Biased External Clock (J6 rot=270 CCW -> inward SOUTH!)
        "J6":   (79.5,   0.0, 270.0),  # SMA_EXT_CLK (North edge Y=0, inward SOUTH!)
        "R28":  (79.5,   9.0,   0.0),  # 49.9R RF generator term
        "C25":  (79.5,  13.0,  90.0),  # 100nF AC-coupling cap (EC_S -> EC_AC)
        "RN9":  (75.0,  16.5,   0.0),  # 2x10.0k V3V3/2 Schmitt DC bias
        "U8":   (79.5,  19.5,   0.0),  # SN74LVC1G17 Schmitt squarer
        "U12":  (83.5,  30.5,   0.0),  # TMP117 inline east of U4/C8 & close to J8 (cuts I2C/KILL_N ~20mm w/ open W fanout!)
        "C24":  (83.5,  25.5,   0.0),  # TMP117 bypass
        "RN7":  (67.5,  41.2,   0.0),  # 2x100k mode_8b/mode_1x straps right above J8.14/15!

        # --- Center: Bounded 1.200V VDPWR (TPS7A94 + INA228 + 4-Decade PDN) & Official 2x14 DUT Dock J8 ---
        "U3":   (41.5,  38.0,   0.0),  # TPS7A9401DSCR (exact DSC0010J +-1.40mm, 2x2 segmented paste!)
        "C5":   (32.5,  29.0,  90.0),  # 10uF IN (inside V5P, parallel to West edge)
        "C6":   (43.5,  44.5,   0.0),  # 4.7uF NR/SS
        "C7":   (46.5,  32.5,   0.0),  # 10uF OUT BEFORE R13/R14 shunts!
        "R7":   (33.5,  44.5,   0.0),  # 365k FB_PG top (rising PG <= 0.992V < 1.080V SS!)
        "RN6":  (36.0,  38.5,  90.0),  # 2x100k FB_PG bot & EN_UV PD
        "RN11": (47.5,  28.5,   0.0),  # 2x10.0k VD_PG & KILL_N open-drain pull-ups (inside V3V3, beside U3/U11/U13!)
        "JP1":  (51.5,  35.0,   0.0),  # JP_VDPWR_SAFE SPDT (8.00k / 7.20k)
        "R11":  (56.5,  33.0,   0.0),  # 8.00k POR
        "R12":  (56.5,  37.0,   0.0),  # 7.20k SS
        "R13":  (55.0,  41.0,   0.0),  # 100mOhm Kelvin shunt AFTER C7!
        "JP2":  (60.5,  38.0, 180.0),  # JP_SLEEP (rot=180: Pin 1 VD_SW SOUTH directly facing R13.2!)
        "R14":  (64.5,  37.5,   0.0),  # 10.0k sleep shunt
        "U4":   (68.5,  31.5, 180.0),  # INA228AIDGSR (exact DGS0010A +-2.20mm; VBUS on VD_LDO!)
        "C8":   (74.5,  31.5,   0.0),  # INA228 VS bypass
        "J8":   (68.0,  46.0,   0.0),  # Official 2x14 TT27a DUT Dock
        # 4-decade MLCC + 1.0R/100nF snubber right beside J8 Pin 1 (C10..C13 rot=270 CCW: Pin 1 VDPWR NORTH, Pin 2 GND SOUTH!)
        "C9":   (48.0,  51.5,   0.0),  # 10uF 0805
        "C10":  (52.0,  51.5, 270.0),  # 1uF 0402
        "C11":  (55.0,  51.5, 270.0),  # 100nF 0402
        "C12":  (57.5,  51.5, 270.0),  # 10nF 0201 C0G
        "R16":  (60.5,  51.5,   0.0),  # 1.0R snubber
        "C13":  (63.5,  51.5, 270.0),  # 100nF snubber

        # --- South-Center Quiet Reference (REF6225 + R46 20mR ESR + VCM04) ---
        "U5":   (46.5,  60.0,   0.0),  # REF6225IDGKR (EN=VD_PG, Pin 3 SS open!)
        "C14":  (38.5,  57.5,   0.0),  # 10uF 0805 FILT (parallel to South edge)
        "C15":  (38.5,  62.5,   0.0),  # 47uF 10V KEMET T520B conductive polymer (40mR ESR, parallel to South edge)
        "R17":  (53.5,  56.5,   0.0),  # 16.0k VREF top
        "R18":  (58.5,  56.5,   0.0),  # 9.00k VREF bot
        "C16":  (63.5,  56.5,   0.0),  # 1uF VREF LPF
        "R21":  (53.5,  61.5,   0.0),  # 21.0k VCM top
        "R22":  (58.5,  61.5,   0.0),  # 4.02k VCM bot
        "C19":  (63.5,  61.5,   0.0),  # 1uF VCM bypass right beside T1.2!

        # --- South Quiet 50 Ohm RF Balun Diff AFE (J2 -> TC1-1T+ -> Symmetric R23/R24 -> C20 -> 100% Coupled UA0/UA1!) ---
        "J2":   (74.3,  70.0,  90.0),  # SMA_VIN (South edge Y=70, rot=90 CCW -> inward NORTH!)
        "T1":   (75.6,  61.5,   0.0),  # Mini-Circuits TC1-1T+ AT224-1A (6=VIN/4=GND S, 1=BAL_P/2=CT/3=BAL_N N!)
        "R45":  (75.6,  57.5,   0.0),  # 49.9R secondary load across BAL_P/BAL_N
        "R23":  (74.6,  54.2,  90.0),  # 24.9R AAF (+) (rot=90 CCW -> Pin 1 BAL_P SOUTH, Pin 2 UA0 NORTH!)
        "R24":  (76.6,  54.2,  90.0),  # 24.9R AAF (-) (rot=90 CCW -> Pin 1 BAL_N SOUTH, Pin 2 UA1 NORTH!)
        "C20":  (75.6,  51.4,   0.0),  # 100pF C0G diff AAF straight across UA0/UA1!
        "D3":   (79.8,  52.2,   0.0),  # BAT54SDW Schottky clamping UA0/UA1 to [GND, UA2=0.900V]

        # --- East / SE: Dual OPA2320 U6 (rot=270 CCW: ChA VREF N, ChB ATEST S!; shifted +0.8mm E for wide UA4 guard corridor!), D4, RN10, RC Hook ---
        "U6":   (89.3,  47.0, 270.0),  # Dual OPA2320AIDGKR (rot=270 CCW: 1..4 NORTH, 5=UA4 SOUTH-WEST!)
        "R19":  (90.3,  41.5,   0.0),  # 10.0R VREF isolation (unconditional stability w/ Ro=90R!)
        "R20":  (94.3,  41.5,   0.0),  # 100k VREF DC Kelvin FB
        "C17":  (94.3,  44.5,   0.0),  # 10nF C0G VREF HF FB
        "C18":  (90.3,  37.0,  90.0),  # 10uF 0805 VREF reservoir (parallel to nearest East edge!)
        "C21":  (94.3,  52.0,   0.0),  # U6 +5V_ANA bypass
        "R26":  (94.1,  47.5,   0.0),  # 49.9R back-term -> SMA_ATEST (clear of J5 courtyard!)
        "J5":   (100.0, 47.5, 180.0),  # SMA_ATEST (East edge X=100, rot=180 -> inward WEST!)
        "D4":   (85.5,  56.5,   0.0),  # BAT54SDW Schottky clamping UA3 & UA5 to [GND, UA2=0.900V]
        "RN10": (90.0,  59.0,  90.0),  # 2x100R fault limiters (rot=90 CCW: 1/2 WEST facing D4/J3, 3/4 EAST facing J4!)
        "J3":   (84.5,  70.0,  90.0),  # SMA_RC_IN (South edge Y=70, rot=90 CCW -> inward NORTH!)
        "R25":  (89.0,  64.0,   0.0),  # 49.9R term (clear of MH4 @ 95,65!)
        "J4":   (100.0, 57.5, 180.0),  # SMA_RC_OUT (East edge X=100, >=10mm S of J5, clear of MH4!)
    }

    assert set(place.keys()) == set(comp_map.keys()), f"Mismatch: {set(place)^set(comp_map)}"

    fps: List[FootprintObj] = []
    for c in sch_gen.COMPONENTS:
        cx, cy, rot = place[c.ref]
        pads: List[PadObj] = []
        bw, bh = 2.0, 1.3
        is_mlcc_lg = False

        if c.ref == "J1":
            # Exact GCT USB4125-GF-A land pattern (usb4125.pdf p.1): 6 non-uniform SMD + 4 oblong PTH shield legs!
            bw, bh = 7.4, 9.8
            for pn, ly, psy in (("B12", -2.75, 0.80), ("B9", -1.52, 0.76), ("A5", -0.50, 0.70),
                                ("B5", +0.50, 0.70), ("A9", +1.52, 0.76), ("A12", +2.75, 0.80)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, 2.85, ly, 1.20, psy, edge_launch=True))
            for pn, lx, ly in (("S1", -0.95, -4.32), ("S2", -0.95, +4.32), ("S3", +2.85, -4.32), ("S4", +2.85, +4.32)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "thru_hole", "oval", cx, cy, rot, lx, ly, 1.70, 1.10, drill=1.20, drill_y=0.60, has_paste=False, edge_launch=True))
        elif c.lib_id == "Connector:Conn_Coaxial":
            # Exact Cinch/Johnson 142-0701-851 edge-launch straddle SMA: F.Cu launch + F.Cu/B.Cu twin straddle GND legs!
            bw, bh = 8.4, 8.4
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, 1.15, 0.0, 2.30, 0.85, has_paste=False, edge_launch=True))
            for ly_g in (-2.54, +2.54):
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, 1.90, ly_g, 3.80, 1.80, has_paste=False, edge_launch=True, layer="F.Cu"))
                pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, 1.90, ly_g, 3.80, 1.80, has_paste=False, edge_launch=True, layer="B.Cu"))
        elif c.ref == "T1":
            # Exact Mini-Circuits TC1-1T+ AT224-1A 5-pin Top-View land pattern (verified visually from TC1-1T+.pdf p.2:
            # Left drawing with "PICK & PLACE SURFACE AREA" arrow is TOP VIEW -> CW numbering: 1=TL, 2=TM, 3=TR, 4=BR, 6=BL!)
            bw, bh = 4.2, 5.2
            for pn, lx, ly in (("1", -1.27, -1.59), ("2", 0.0, -1.59), ("3", +1.27, -1.59),
                               ("6", -1.27, +1.59), ("4", +1.27, +1.59)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, lx, ly, 0.76, 1.65))
        elif c.ref == "J7":
            # Exact standard KiCad / MIL-DTL-83503 F.Cu 2x8 chirality (notch South: odd 1,3..15 South +1.27, even 2,4..16 North -1.27;
            # (P2-P1) x (P3-P1) = +6.45 mm^2 > 0 in Y-down PCB coords!)
            bw, bh = 20.6, 5.2
            for col in range(8):
                lx = (col - 3.5) * 2.54
                for row_i, pn in enumerate((str(2 * col + 1), str(2 * col + 2))):
                    pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "thru_hole", "circle", cx, cy, rot, lx, (0.5 - row_i) * 2.54, 1.40, 1.40, drill=0.90, has_paste=False))
        elif c.ref == "J8":
            # Exact standard KiCad F.Cu 2x14 chirality (odd 1,3..27 South +1.27, even 2,4..28 North -1.27; (P2-P1) x (P3-P1) = +6.45 mm^2 > 0!)
            bw, bh = 35.8, 5.2
            for col in range(14):
                lx = (col - 6.5) * 2.54
                for row_i, pn in enumerate((str(2 * col + 1), str(2 * col + 2))):
                    pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "thru_hole", "circle", cx, cy, rot, lx, (0.5 - row_i) * 2.54, 1.40, 1.40, drill=0.90, has_paste=False))
        elif c.ref.startswith("JP") or c.ref == "J9":
            n_p = len(c.pins)
            bw, bh = 2.6, n_p * 2.54 + 0.3
            for i in range(n_p):
                ly = (i - 0.5 * (n_p - 1)) * 2.54
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "thru_hole", "circle", cx, cy, rot, 0.0, ly, 1.40, 1.40, drill=0.90, has_paste=False))
        elif c.lib_id == "Device:R_Pack02":
            bw, bh, pitch, pw, ph, py = 2.0, 2.0, 0.80, 0.42, 0.58, 0.72
            for i in range(2):
                lx = (i - 0.5) * pitch
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, lx, -py, pw, ph))
                pads.append(_make_pad(c.ref, str(4 - i), pnet(c.ref, str(4 - i)), "smd", "rect", cx, cy, rot, lx, +py, pw, ph))
        elif c.lib_id == "Device:R_Pack04":
            bw, bh, pitch, pw, ph, py = 3.6, 2.0, 0.80, 0.40, 0.58, 0.72
            for i in range(4):
                lx = (i - 1.5) * pitch
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, lx, -py, pw, ph))
                pads.append(_make_pad(c.ref, str(8 - i), pnet(c.ref, str(8 - i)), "smd", "rect", cx, cy, rot, lx, +py, pw, ph))
        elif c.lib_id == "Connector:TestPoint":
            bw, bh = 1.8, 1.8
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "circle", cx, cy, rot, 0.0, 0.0, 1.20, 1.20, has_paste=False))
        elif c.ref == "C1":
            bw, bh = 6.6, 6.6
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -2.5, 0.0, 2.2, 1.6))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +2.5, 0.0, 2.2, 1.6))
        elif c.ref == "C15":
            # Exact KEMET B-Case (EIA 3528-21) polarized polymer cap: 3.5x2.8mm body, pads at +-1.55mm, 1.10x2.20mm (area 2.42mm^2 -> -8% paste)
            bw, bh = 4.2, 3.0
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -1.55, 0.0, 1.10, 2.20))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +1.55, 0.0, 1.10, 2.20))
        elif c.ref == "TP1":
            # 3-pad 0-paste SMD analog scope probe strip (2.54mm pitch: 1=VDPWR, 2=GND proximity spring, 3=UA2 VREF)
            bw, bh = 7.0, 1.8
            for idx_tp, pn in enumerate(("1", "2", "3")):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "circle", cx, cy, rot, (idx_tp - 1.0) * 2.54, 0.0, 1.20, 1.20, has_paste=False))
        elif c.ref == "F1":
            bw, bh = 4.8, 3.4
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -2.0, 0.0, 1.4, 3.0))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +2.0, 0.0, 1.4, 3.0))
        elif c.ref == "D1":
            bw, bh = 5.2, 3.8
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -2.1, 0.0, 1.6, 2.2))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +2.1, 0.0, 1.6, 2.2))
        elif c.ref == "D2":
            bw, bh = 3.8, 1.8
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -1.6, 0.0, 0.9, 1.2))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +1.6, 0.0, 0.9, 1.2))
        elif c.ref == "SW1":
            bw, bh = 4.6, 3.6
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -2.0, 0.0, 1.0, 1.2))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +2.0, 0.0, 1.0, 1.2))
        elif c.ref == "Y1":
            bw, bh = 3.0, 2.5
            for pn, lx, ly in (("1", -0.85, 0.65), ("2", 0.85, 0.65), ("3", 0.85, -0.65), ("4", -0.85, -0.65)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, lx, ly, 0.85, 0.70))
        elif c.lib_id in ("Device:Q_PMOS_GSD", "Device:Q_NMOS_GSD"):
            bw, bh = 3.0, 2.5
            for pn, lx, ly in (("1", -0.95, 1.0), ("2", 0.95, 1.0), ("3", 0.0, -1.0)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, lx, ly, 0.75, 0.85))
        elif c.lib_id == "Device:D_BAT54SDW":
            # Exact SOT-363 (bat54sdw.pdf DS30152 p.1): 1=A1(bot-L),2=C1(bot-M),3=AC2(bot-R),4=A2(top-R),5=C2(top-M),6=AC1(top-L)
            bw, bh = 2.4, 2.4
            for pn, lx, ly in (("1", -0.65, 0.95), ("2", 0.0, 0.95), ("3", +0.65, 0.95),
                               ("4", +0.65, -0.95), ("5", 0.0, -0.95), ("6", -0.65, -0.95)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, lx, ly, 0.38, 0.65))
        elif c.lib_id in ("TT27A:TPS7A2033PDBVR", "TT27A:SN74LVC1G08DBVR", "TT27A:SN74LVC1G17DBVR"):
            bw, bh = 3.3, 2.9
            for pn, lx, ly in (("1", -1.25, -0.95), ("2", -1.25, 0.0), ("3", -1.25, 0.95), ("4", 1.25, 0.95), ("5", 1.25, -0.95)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, lx, ly, 0.80, 0.50))
        elif c.lib_id == "TT27A:USBLC6_4SC6":
            # Exact SOT-23-6 (usblc6_4.pdf Fig 1): 1=IO1,2=GND,3=IO2 left; 4=IO3,5=VBUS,6=IO4 right
            bw, bh = 3.3, 2.9
            for pn, lx, ly in (("1", -1.25, -0.95), ("2", -1.25, 0.0), ("3", -1.25, 0.95),
                               ("4", 1.25, 0.95), ("5", 1.25, 0.0), ("6", 1.25, -0.95)):
                pads.append(_make_pad(c.ref, pn, pnet(c.ref, pn), "smd", "rect", cx, cy, rot, lx, ly, 0.80, 0.50))
        elif c.lib_id == "TT27A:TMP117AIDRVR":
            bw, bh = 2.6, 2.4
            for i in range(3):
                ly = (i - 1.0) * 0.65
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, -0.95, ly, 0.60, 0.32))
                pads.append(_make_pad(c.ref, str(6 - i), pnet(c.ref, str(6 - i)), "smd", "rect", cx, cy, rot, +0.95, ly, 0.60, 0.32))
        elif c.lib_id in ("TT27A:REF6225IDGKR", "TT27A:OPA2320AIDGKR"):
            bw, bh = 4.6, 3.2
            for i in range(4):
                ly = (i - 1.5) * 0.65
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, -2.0, ly, 0.80, 0.35))
                pads.append(_make_pad(c.ref, str(8 - i), pnet(c.ref, str(8 - i)), "smd", "rect", cx, cy, rot, +2.0, ly, 0.80, 0.35))
        elif c.lib_id == "TT27A:TPS7A9401DSCR":
            # Exact TI DSC0010J WSON-10-1EP land pattern (tps7a94.pdf p.56): +-1.40mm, 0.60x0.24mm, EPAD 1.65x2.40mm w/ 2x2 segmented paste!
            bw, bh = 3.6, 3.4
            for i in range(5):
                ly = (i - 2.0) * 0.50
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, -1.40, ly, 0.60, 0.24))
                pads.append(_make_pad(c.ref, str(10 - i), pnet(c.ref, str(10 - i)), "smd", "rect", cx, cy, rot, +1.40, ly, 0.60, 0.24))
            pads.append(_make_pad(c.ref, "11", pnet(c.ref, "11"), "smd", "rect", cx, cy, rot, 0.0, 0.0, 1.65, 2.40, has_paste=False, is_thermal_pad=True, paste_ratio=0.58))
            for px_s in (-0.42, +0.42):
                for py_s in (-0.60, +0.60):
                    pads.append(_make_pad(c.ref, "", "", "smd", "rect", cx, cy, rot, px_s, py_s, 0.60, 0.95, has_paste=True, paste_only=True))
        elif c.lib_id == "TT27A:INA228AIDGSR":
            # Exact TI DGS0010A VSSOP-10 land pattern (ina228.pdf p.46): +-2.20mm, 1.45x0.30mm!
            bw, bh = 5.8, 3.4
            for i in range(5):
                ly = (i - 2.0) * 0.50
                pads.append(_make_pad(c.ref, str(i + 1), pnet(c.ref, str(i + 1)), "smd", "rect", cx, cy, rot, -2.20, ly, 1.45, 0.30))
                pads.append(_make_pad(c.ref, str(10 - i), pnet(c.ref, str(10 - i)), "smd", "rect", cx, cy, rot, +2.20, ly, 1.45, 0.30))
        else:
            fp = c.footprint
            if "0201" in fp: pitch, pw, ph, bw, bh = 0.28, 0.24, 0.32, 0.9, 0.6
            elif "0402" in fp: pitch, pw, ph, bw, bh = 0.48, 0.48, 0.56, 1.5, 0.9
            elif "0805" in fp: pitch, pw, ph, bw, bh = 0.95, 0.90, 1.25, 2.8, 1.6; is_mlcc_lg = (c.lib_id == "Device:C")
            elif "1206" in fp: pitch, pw, ph, bw, bh = 1.45, 1.00, 1.65, 3.8, 2.0; is_mlcc_lg = (c.lib_id == "Device:C")
            elif "1210" in fp: pitch, pw, ph, bw, bh = 1.45, 1.00, 2.40, 3.8, 2.8; is_mlcc_lg = (c.lib_id == "Device:C")
            else: pitch, pw, ph, bw, bh = 0.78, 0.72, 0.90, 2.3, 1.2
            pads.append(_make_pad(c.ref, "1", pnet(c.ref, "1"), "smd", "rect", cx, cy, rot, -pitch, 0.0, pw, ph))
            pads.append(_make_pad(c.ref, "2", pnet(c.ref, "2"), "smd", "rect", cx, cy, rot, +pitch, 0.0, pw, ph))

        if int(round(rot)) % 180 == 90:
            bw, bh = bh, bw
        fps.append(FootprintObj(
            ref=c.ref, value=c.value, mpn=c.mpn, fp_name=c.footprint,
            cx=cx, cy=cy, rot=rot, layer="F.Cu", body_w=round(bw, 2), body_h=round(bh, 2),
            pads=pads, is_mlcc_large=is_mlcc_lg, silk_ref_xy=(0.0, round(-bh / 2.0 - 0.8, 1)),
        ))

    for mref, mx, my in MOUNTING_HOLES:
        mpad = _make_pad(mref, "1", "", "np_thru_hole", "circle", mx, my, 0.0, 0.0, 0.0, MH_DRILL, MH_DRILL, drill=MH_DRILL, has_paste=False)
        fps.append(FootprintObj(mref, "M3", "MECH", "M3", mx, my, 0.0, "F.Cu", 6.5, 6.5, [mpad], is_mechanical=True, silk_hide=True))

    for fref, flay, fx, fy in FIDUCIALS:
        fpad = _make_pad(fref, "1", "", "smd", "circle", fx, fy, 0.0, 0.0, 0.0, 1.0, 1.0, has_paste=False, layer=flay)
        fps.append(FootprintObj(fref, "FID", "FID", "F0", fx, fy, 0.0, flay, 2.0, 2.0, [fpad], is_mechanical=True, silk_hide=True))

    return fps, net_ids


def _seg_to_seg_dist(ax1: float, ay1: float, ax2: float, ay2: float,
                     bx1: float, by1: float, bx2: float, by2: float) -> float:
    def orient(px, py, qx, qy, rx, ry): return (qy - py) * (rx - qx) - (qx - px) * (ry - qy)
    def on_seg(px, py, qx, qy, rx, ry): return min(px, rx) - 1e-9 <= qx <= max(px, rx) + 1e-9 and min(py, ry) - 1e-9 <= qy <= max(py, ry) + 1e-9
    o1, o2 = orient(ax1, ay1, ax2, ay2, bx1, by1), orient(ax1, ay1, ax2, ay2, bx2, by2)
    o3, o4 = orient(bx1, by1, bx2, by2, ax1, ay1), orient(bx1, by1, bx2, by2, ax2, ay2)
    if (o1 * o2 < 0) and (o3 * o4 < 0): return 0.0
    if abs(o1) < 1e-9 and on_seg(ax1, ay1, bx1, by1, ax2, ay2): return 0.0
    if abs(o2) < 1e-9 and on_seg(ax1, ay1, bx2, by2, ax2, ay2): return 0.0
    if abs(o3) < 1e-9 and on_seg(bx1, by1, ax1, ay1, bx2, by2): return 0.0
    if abs(o4) < 1e-9 and on_seg(bx1, by1, ax2, ay2, bx2, by2): return 0.0
    def pt_seg(px, py, x1, y1, x2, y2):
        dx, dy = x2 - x1, y2 - y1
        l2 = dx * dx + dy * dy
        if l2 < 1e-12: return math.hypot(px - x1, py - y1)
        t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / l2))
        return math.hypot(px - (x1 + t * dx), py - (y1 + t * dy))
    return min(pt_seg(ax1, ay1, bx1, by1, bx2, by2), pt_seg(ax2, ay2, bx1, by1, bx2, by2),
               pt_seg(bx1, by1, ax1, ay1, ax2, ay2), pt_seg(bx2, by2, ax1, ay1, ax2, ay2))


def _seg_rect_dist_mod(x1: float, y1: float, x2: float, y2: float, cx: float, cy: float, hx: float, hy: float) -> float:
    rx0, rx1, ry0, ry1 = cx - hx, cx + hx, cy - hy, cy + hy
    d = min(math.hypot(max(rx0 - x1, 0.0, x1 - rx1), max(ry0 - y1, 0.0, y1 - ry1)),
            math.hypot(max(rx0 - x2, 0.0, x2 - rx1), max(ry0 - y2, 0.0, y2 - ry1)))
    if d == 0.0: return 0.0
    for bx1, by1, bx2, by2 in ((rx0, ry0, rx1, ry0), (rx1, ry0, rx1, ry1), (rx1, ry1, rx0, ry1), (rx0, ry1, rx0, ry0)):
        d = min(d, _seg_to_seg_dist(x1, y1, x2, y2, bx1, by1, bx2, by2))
        if d == 0.0: return 0.0
    return d



def place_collision_free_silkscreen(fps: List[FootprintObj], vias: List[ViaObj]) -> None:
    """Place every visible F.SilkS Reference label cleanly away from ALL pads, drills, vias,
    board edges, and other silkscreen text; hide on F.Fab in ultra-dense zones per L-SLK-02/03."""
    all_pads = [p for f in fps for p in f.pads if not p.paste_only]
    placed_boxes: List[Tuple[float, float, float, float]] = [
        ( 9.5, 2.8, 39.5, 4.6),    # Top title
        (8.0, 64.0, 34.0, 68.5),   # S/N box
        (50.0, 66.5, 70.0, 69.0),  # Stackup legend
        (13.4, 26.6, 14.6, 27.8),  # C1 "+" marker
        (35.1, 61.9, 36.3, 63.1),  # C15 "+" marker
        (57.7,  8.6, 58.9,  9.8),  # J7 Pin-1 marker (rot=180 -> NE at 58.3, 9.2!)
        (50.9, 48.5, 52.1, 49.7),  # J8 Pin-1 marker
    ]

    def _box_clear(x0: float, y0: float, x1: float, y1: float) -> bool:
        if x0 < 1.0 or x1 > BOARD_W - 1.0 or y0 < 1.0 or y1 > BOARD_H - 1.0:
            return False
        for bx0, by0, bx1, by1 in placed_boxes:
            if x0 < bx1 and x1 > bx0 and y0 < by1 and y1 > by0:
                return False
        for _, mx, my in MOUNTING_HOLES:
            cx_c, cy_c = max(x0, min(mx, x1)), max(y0, min(my, y1))
            if math.hypot(cx_c - mx, cy_c - my) < MH_KEEPOUT_R:
                return False
        for p in all_pads:
            if "F.Cu" not in p.layers and p.kind != "np_thru_hole":
                continue
            if x0 < p.gx + p.sx / 2.0 + 0.15 and x1 > p.gx - p.sx / 2.0 - 0.15 and y0 < p.gy + p.sy / 2.0 + 0.15 and y1 > p.gy - p.sy / 2.0 - 0.15:
                return False
        for v in vias:
            if x0 < v.x + v.dia / 2.0 + 0.15 and x1 > v.x - v.dia / 2.0 - 0.15 and y0 < v.y + v.dia / 2.0 + 0.15 and y1 > v.y - v.dia / 2.0 - 0.15:
                return False
        return True

    # Ensure key test points & connectors get first pick of silkscreen slots
    def _s_prio(f: FootprintObj) -> int:
        if f.ref.startswith("TP"): return 0
        if f.ref.startswith(("J", "U", "T", "Y", "SW")): return 1
        return 2

    for fp in sorted(fps, key=_s_prio):
        # Per L-SLK-03 & L-SLK-07: keep visible F.SilkS Reference on all major ICs, connectors, jumpers,
        # balun, XO, switch, LEDs, polarized C1, and all test points; hide tiny 0201-0805 passives on F.Fab!
        is_key_silk = fp.ref in ("C1", "C15", "F1", "D1", "D8", "SW1", "T1", "Y1") or fp.ref.startswith(("J", "U", "TP"))
        if fp.is_mechanical or fp.silk_hide or not is_key_silk:
            fp.silk_hide = True
            continue
        tw = max(1.4, len(fp.ref) * 0.65)
        th = 0.85
        # Test candidate offsets in global (board) coordinates, then convert back to local footprint coords!
        hw, hh = fp.body_w / 2.0, fp.body_h / 2.0
        g_cands = [
            (0.0, -(hh + 0.9)), (0.0, +(hh + 0.9)),
            (-(hw + tw / 2.0 + 0.4), 0.0), (+(hw + tw / 2.0 + 0.4), 0.0),
            (0.0, -(hh + 1.8)), (0.0, +(hh + 1.8)),
            (-(hw + tw / 2.0 + 0.4), -hh), (+(hw + tw / 2.0 + 0.4), -hh),
            (-(hw + tw / 2.0 + 0.4), +hh), (+(hw + tw / 2.0 + 0.4), +hh),
            (0.0, -(hh + 2.8)), (0.0, +(hh + 2.8)),
        ]
        # For edge-launch SMAs, prefer strictly inward offsets
        if fp.cy == BOARD_H: g_cands = [(0.0, -5.2), (-3.8, -5.2), (+3.8, -5.2)]
        elif fp.cy == 0.0: g_cands = [(0.0, +5.2), (-3.8, +5.2), (+3.8, +5.2)]
        elif fp.cx == BOARD_W: g_cands = [(-5.4, 0.0), (-5.4, -3.5), (-5.4, +3.5)]
        placed = False
        for gdx, gdy in g_cands:
            gx, gy = fp.cx + gdx, fp.cy + gdy
            if _box_clear(gx - tw / 2.0, gy - th / 2.0, gx + tw / 2.0, gy + th / 2.0):
                # Convert global delta (gdx, gdy) to local footprint coordinates (inverse KiCad CCW = CW by -rot!)
                lx, ly = _rot_pt_kicad(gdx, gdy, -fp.rot)
                fp.silk_ref_xy = (round(lx, 1), round(ly, 1))
                fp.silk_hide = False
                placed_boxes.append((gx - tw / 2.0, gy - th / 2.0, gx + tw / 2.0, gy + th / 2.0))
                placed = True
                break
        if not placed:
            # Per L-SLK-03: remove/hide Reference silkscreen in ultra-dense areas rather than overlapping a pad/via!
            fp.silk_hide = True


def emit_kicad_pcb(fps: List[FootprintObj], net_ids: Dict[str, int],
                   segs: List[SegObj], vias: List[ViaObj], keepouts: List[KeepoutObj]) -> str:
    lines: List[str] = [
        '(kicad_pcb(version 20240108)(generator "tt27a_eval_pcb")(generator_version "8.0")',
        '(general(thickness 1.6)(legacy_teardrops no))',
        '(paper "A4")',
        '(layers(0 "F.Cu" signal)(1 "In1.Cu" power)(2 "In2.Cu" power)(31 "B.Cu" signal)(36 "B.SilkS" user)(37 "F.SilkS" user)(38 "B.Mask" user)(39 "F.Mask" user)(34 "B.Paste" user)(35 "F.Paste" user)(44 "Edge.Cuts" user)(46 "B.CrtYd" user)(47 "F.CrtYd" user)(48 "B.Fab" user)(49 "F.Fab" user)(41 "Cmts.User" user))',
        # Strictly valid KiCad 8 (setup ...) — NO illegal (teardrops) inside setup!
        '(setup(stackup(layer "F.Cu"(type "copper")(thickness 0.035))(layer "dielectric 1"(type "core")(thickness 0.254)(material "Rogers RO4350B")(epsilon_r 3.66)(loss_tangent 0.0037))(layer "In1.Cu"(type "copper")(thickness 0.035))(layer "dielectric 2"(type "core")(thickness 1)(material "Isola 370HR FR-4")(epsilon_r 4)(loss_tangent 0.016))(layer "In2.Cu"(type "copper")(thickness 0.035))(layer "dielectric 3"(type "prepreg")(thickness 0.2)(material "Isola 370HR FR-4")(epsilon_r 4)(loss_tangent 0.016))(layer "B.Cu"(type "copper")(thickness 0.035))(copper_finish "ENIG"))(pad_to_mask_clearance 0.05)(allow_soldermask_bridges_in_footprints no))',
    ]
    n_toks = [f'(net {nid} "{n}")' for n, nid in sorted(net_ids.items(), key=lambda kv: kv[1])]
    for i in range(0, len(n_toks), 32):
        lines.append("".join(n_toks[i:i + 32]))

    lines.append(f'(gr_rect(start 0 0)(end {_f(BOARD_W)} {_f(BOARD_H)})(stroke(width 0.1)(type solid))(layer Edge.Cuts))')
    lines.append('(gr_text "TT27A FAST ADC EVAL Rev1.1 2026-12-15"(at 24.5 3.6)(layer F.SilkS)(effects(font(size 1 1)(thickness 0.15))))')
    lines.append('(gr_text "S/N:"(at 10 66)(layer F.SilkS)(effects(font(size 1 1)(thickness 0.15))))')
    lines.append('(gr_rect(start 13.5 64.4)(end 33 67.6)(stroke(width 0.15)(type solid))(layer F.SilkS))')
    lines.append('(gr_text "L1-F.Cu L2-GND L3-PWR L4-B.Cu"(at 59 67.8)(layer F.SilkS)(effects(font(size 0.8 0.8)(thickness 0.15))))')
    lines.append('(gr_text "TT27A-EVAL Rev1.1 BOT"(at 50 67.5)(layer B.SilkS)(effects(font(size 1 1)(thickness 0.15))(justify mirror)))')
    lines.append('(gr_text "FAB:4L RO4350B/370HR ENIG 50R/100R w/ mask;edge Cu J2-J6;T1 cut;50um NSMD;L1-L4"(at 50 73)(layer Cmts.User)(effects(font(size 1 1)(thickness 0.15))))')
    # L1..L4 copper layer markers placed inside dedicated KP_L23_MARK keepout window (never floating inside pours!)
    for idx_l, (lname, lx) in enumerate((("F.Cu", 36.5), ("In1.Cu", 39.5), ("In2.Cu", 42.5), ("B.Cu", 45.5)), 1):
        mir = "(justify mirror)" if lname == "B.Cu" else ""
        lines.append(f'(gr_text "L{idx_l}"(at {_f(lx)} 67.5)(layer {lname})(effects(font(size 1 1)(thickness 0.15)){mir}))')

    fp_short_map = {
        "R_0603_1608Metric": "R", "R_0402_1005Metric": "r", "R_1206_3216Metric": "R2",
        "C_0805_2012Metric": "c", "C_0402_1005Metric": "C", "C_0603_1608Metric": "C6",
        "C_0201_0603Metric": "C2", "CP_EIA-3528-21_Kemet-B": "CB", "L_0603_1608Metric": "L",
        "LED_0603_1608Metric": "D", "TestPoint_Pad_D1.2mm": "T", "TestPoint_3Pads_Pitch2.54mm_D1.2mm": "T3",
        "PinSocket_2x14_P2.54mm_Vertical": "S8", "PinHeader_2x08_P2.54mm_Vertical_Shrouded": "H6",
        "PinHeader_1x04_P2.54mm_Vertical": "H4", "PinHeader_1x03_P2.54mm_Vertical": "H3",
        "PinHeader_1x02_P2.54mm_Vertical": "H2", "SMA_Amphenol_142-0701-851_EdgeMount": "S",
        "Transformer_MiniCircuits_AT224": "T1", "WSON-10-1EP_3x3mm_P0.5mm_EP1.65x2.4mm": "W1",
        "VSSOP-10_3x3mm_P0.5mm": "V1", "VSSOP-8_3x3mm_P0.65mm": "V8", "WSON-6_2x2mm_P0.65mm": "W6",
        "SOT-363_SC-70-6": "S6", "SOT-23-5": "S5", "SOT-23-6": "E6", "SOT-23": "S3",
        "R_Array_Convex_4x0603": "N4", "R_Array_Convex_2x0603": "N2", "USB_C_Receptacle_GCT_USB4125-GF-A": "UC",
        "Oscillator_SMD_SeikoEpson_SG210-4Pin_2.5x2.0mm": "XO", "Fuse_1812_4532Metric": "F1",
    }
    for fp in fps:
        sfp = fp_short_map.get(fp.fp_name.split(":")[-1], fp.fp_name.split(":")[-1][:2])
        slay = "B.SilkS" if fp.layer == "B.Cu" else "F.SilkS"
        mir = "(justify mirror)" if slay == "B.SilkS" else ""
        rot_s = f" {_f(fp.rot)}" if abs(fp.rot) > 1e-3 else ""
        sx, sy = fp.silk_ref_xy
        sval = fp.value.split()[0].replace("uF", "u").replace("nF", "n").replace("pF", "p")[:3]
        if fp.silk_hide:
            ref_prop = f'(property "Reference" "{fp.ref}"(at 0 0)(layer F.Fab)(hide yes))'
        else:
            ref_prop = f'(property "Reference" "{fp.ref}"(at {_f(sx)} {_f(sy)})(layer {slay})(effects(font(size 1 1)(thickness 0.15)){mir}))'
        parts = [
            f'(footprint "{sfp}"(layer {fp.layer})(at {_f(fp.cx)} {_f(fp.cy)}{rot_s})',
            ref_prop,
            f'(property "Value" "{sval}"(at 0 0)(layer F.Fab)(hide yes))',
        ]
        if fp.ref == "C1":
            parts.append('(fp_text user "+"(at -2.5 -1.8)(layer F.SilkS)(effects(font(size 1 1)(thickness 0.15))))')
        elif fp.ref == "C15":
            parts.append('(fp_text user "+"(at -2.8 0)(layer F.SilkS)(effects(font(size 1 1)(thickness 0.15))))')
        elif fp.ref == "J7":
            parts.append('(fp_text user "1"(at -10.8 1.3)(layer F.SilkS)(effects(font(size 1 1)(thickness 0.15))))')
        elif fp.ref == "J8":
            parts.append('(fp_text user "1"(at -16.5 3.1)(layer F.SilkS)(effects(font(size 1 1)(thickness 0.15))))')
        for p in fp.pads:
            nid = net_ids.get(p.net, 0)
            net_s = f'(net {nid} "{p.net}")' if p.net else ""
            # Explicit absolute pad angle required by KiCad 8 whenever footprint is rotated!
            p_ang = f" {_f(p.abs_rot)}" if (abs(p.abs_rot) > 1e-3 and p.shape != "circle") else ""
            if p.paste_only:
                parts.append(f'(pad "" smd {p.shape}(at {_f(p.lx)} {_f(p.ly)}{p_ang})(size {_f(p.lsx)} {_f(p.lsy)})(layers F.Paste))')
            elif p.kind == "np_thru_hole":
                parts.append(f'(pad "" np_thru_hole circle(at {_f(p.lx)} {_f(p.ly)})(size {_f(p.lsx)} {_f(p.lsy)})(drill {_f(p.drill)})(layers *.Cu *.Mask))')
            elif p.kind == "thru_hole":
                dr_s = f'(drill oval {_f(p.drill)} {_f(p.drill_y)})' if p.drill_y > 0 else f'(drill {_f(p.drill)})'
                parts.append(f'(pad "{p.num}" thru_hole {p.shape}(at {_f(p.lx)} {_f(p.ly)}{p_ang})(size {_f(p.lsx)} {_f(p.lsy)}){dr_s}(layers *.Cu *.Mask){net_s})')
            else:
                lp = "B" if "B.Cu" in p.layers else "F"
                lays = f'{lp}.Cu {lp}.Paste {lp}.Mask' if p.has_paste else f'{lp}.Cu {lp}.Mask'
                ex = "(zone_connect 2)" if p.is_thermal_pad else (
                    "(solder_paste_margin_ratio -0.08)" if p.paste_ratio < 0.99 else (
                        "(solder_mask_margin 0.5)" if (fp.is_mechanical and fp.ref.startswith("FID")) else ""))
                parts.append(f'(pad "{p.num}" smd {p.shape}(at {_f(p.lx)} {_f(p.ly)}{p_ang})(size {_f(p.lsx)} {_f(p.lsy)})(layers {lays}){net_s}{ex})')
        parts.append(')')
        lines.append("".join(parts))

    s_toks = [f'(segment(start {_f(s.x1)} {_f(s.y1)})(end {_f(s.x2)} {_f(s.y2)})(width {_f3(s.width)})(layer {s.layer})(net {net_ids[s.net]}))' for s in segs]
    for i in range(0, len(s_toks), 64):
        lines.append("".join(s_toks[i:i + 64]))
    v_toks = [f'(via(at {_f(v.x)} {_f(v.y)})(size {_f(v.dia)})(drill {_f(v.drill)})(layers F.Cu B.Cu)(net {net_ids[v.net]}))' for v in vias]
    for i in range(0, len(v_toks), 64):
        lines.append("".join(v_toks[i:i + 64]))

    # Omit 'yes' on unfilled (fill ...) zones so KiCad 8 cleanly rebuilds fills on 'B'!
    lines.append(f'(zone(net 1)(net_name "GND")(layer In1.Cu)(connect_pads(clearance 0.2))(min_thickness 0.2)(fill(thermal_gap 0.25)(thermal_bridge_width 0.3))(polygon(pts(xy 0.4 0.4)(xy {_f(BOARD_W-0.4)} 0.4)(xy {_f(BOARD_W-0.4)} {_f(BOARD_H-0.4)})(xy 0.4 {_f(BOARD_H-0.4)}))))')
    for kp in keepouts:
        x0, y0, x1, y1 = kp.cx - kp.wx / 2.0, kp.cy - kp.wy / 2.0, kp.cx + kp.wx / 2.0, kp.cy + kp.wy / 2.0
        l_str = f'(layer {kp.layers[0]})' if len(kp.layers) == 1 else f'(layers {" ".join(kp.layers)})'
        lines.append(f'(zone(net 0)(net_name "")' + l_str + f'(name "{kp.name}")(keepout(tracks allowed)(vias allowed)(pads allowed)(copperpour not_allowed)(footprints allowed))(polygon(pts(xy {_f(x0)} {_f(y0)})(xy {_f(x1)} {_f(y0)})(xy {_f(x1)} {_f(y1)})(xy {_f(x0)} {_f(y1)}))))')
    for pname, (_, poly_pts) in L3_POWER_ZONES.items():
        pts_s = "".join(f"(xy {_f(px)} {_f(py)})" for px, py in poly_pts)
        lines.append(f'(zone(net {net_ids[pname]})(net_name "{pname}")(layer In2.Cu)(connect_pads(clearance 0.25))(min_thickness 0.25)(fill(thermal_gap 0.25)(thermal_bridge_width 0.35))(polygon(pts{pts_s})))')

    lines.append(')')
    return "\n".join(lines) + "\n"
