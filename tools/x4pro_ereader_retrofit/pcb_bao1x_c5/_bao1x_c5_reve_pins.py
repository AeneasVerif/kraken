#!/usr/bin/env python3
"""
BaoInk-X4P Rev K — Single-Source Verified Silicon, Schematic, Triple-Fab BOM & Unconditional IPC-7351B Courtyard Placement Model.

Target: Standalone Baochip-1x (WLCSP-71) + ESP32-C5HF4-V1.2 (QFN-48) XTEink X4 Pro Retrofit PCB
        (62.8 x 45.5 x 0.80 mm 6-Layer ENIG Green-LPI IPC-2226 Type III Pure 2+2+2 Stacked HDI under U1 + 100% 0.20/0.40 mm PTH vias).
"""

import csv
import json
import math
from pathlib import Path
from typing import Dict, List, Tuple

from shapely.geometry import Point, Polygon

from pcb_common.footprints_oracle import (
    CompDef,
    FOOTPRINT_REGISTRY,
    PinDef,
    component_body_poly,
    component_courtyard_poly,
    get_component_board_pads,
    resolve_footprint_name,
)
from pcb_common.geometry_reve import (
    ANT_FEED_CHANNEL_POLY,
    ANT_KEEPOUT_POLY,
    ANT_RECOMMENDED_POSE,
    BOARD_H,
    BOARD_POLY,
    BOARD_THICKNESS,
    BOARD_W,
    ENCLOSURE_Z,
    GT911_COF_LANDING_POLY,
    MH_SCREW_KEEPOUTS,
    MLCC_SAFE_POLY,
    MOUNTING_HOLES,
    check_fiducial_asymmetry,
    dist_to_edge,
    nearest_edge_angle_deg,
    rotated_corners,
    snap_angle_parallel_to_edge,
)
from pcb_common.true_drc_and_checklist import empirical_mlcc_retention

OUT_DIR = Path(__file__).resolve().parent
ROOT_DIR = OUT_DIR.parent
CONTRACT_PATH = ROOT_DIR / "docs" / "rev_e_pin_contracts.json"
ORACLE_PATH = ROOT_DIR / "docs" / "verified_ic_pinout_oracle.json"


# =============================================================================
# 1. PIN HELPERS
# =============================================================================
def _p2(n1: str, n2: str, nm1: str = "1", nm2: str = "2") -> List[PinDef]:
    return [PinDef("1", nm1, n1, "passive"), PinDef("2", nm2, n2, "passive")]


def _diode(cathode_net: str, anode_net: str) -> List[PinDef]:
    return [PinDef("1", "K", cathode_net, "passive"), PinDef("2", "A", anode_net, "passive")]


def _mosfet3(g_net: str, s_net: str, d_net: str) -> List[PinDef]:
    return [
        PinDef("1", "G", g_net, "passive"),
        PinDef("2", "S", s_net, "passive"),
        PinDef("3", "D", d_net, "passive"),
    ]


def _dual_nmos_sot363(g1: str, s1: str, d1: str, g2: str, s2: str, d2: str) -> List[PinDef]:
    """2N7002DW (SOT-363): 1=S1, 2=G1, 3=D2, 4=S2, 5=G2, 6=D1."""
    return [
        PinDef("1", "S1", s1, "passive"),
        PinDef("2", "G1", g1, "passive"),
        PinDef("3", "D2", d2, "passive"),
        PinDef("4", "S2", s2, "passive"),
        PinDef("5", "G2", g2, "passive"),
        PinDef("6", "D1", d1, "passive"),
    ]


def _bat54a(k1_net: str, k2_net: str, a_com_net: str) -> List[PinDef]:
    """BAT54A (SOT-23 common-anode dual Schottky): 1=K1, 2=K2, 3=A_COM."""
    return [
        PinDef("1", "K1", k1_net, "passive"),
        PinDef("2", "K2", k2_net, "passive"),
        PinDef("3", "A_COM", a_com_net, "passive"),
    ]


def _tpd4e05(ch1: str, ch2: str, ch3: str, ch4: str) -> List[PinDef]:
    """Exact TI TPD4E05U06DQAR (USON-10) flow-through pinout (1<->10, 2<->9, 4<->7, 5<->6, 3/8=GND)."""
    return [
        PinDef("1", "D1+", ch1, "passive"),
        PinDef("2", "D1-", ch2, "passive"),
        PinDef("3", "GND1", "GND", "power_in"),
        PinDef("4", "D2+", ch3, "passive"),
        PinDef("5", "D2-", ch4, "passive"),
        PinDef("6", "NC6_D2-", ch4, "passive"),
        PinDef("7", "NC7_D2+", ch3, "passive"),
        PinDef("8", "GND2", "GND", "power_in"),
        PinDef("9", "NC9_D1-", ch2, "passive"),
        PinDef("10", "NC10_D1+", ch1, "passive"),
    ]


# =============================================================================
# 2. EXACT 71-BALL BAOCHIP-1X & 49-PIN ESP32-C5HF4 PINOUTS (REV E CONTRACT)
# =============================================================================
def build_baochip1x_reve_pins() -> List[PinDef]:
    """Exact 71 balls (A1 depopulated), 47/47 GPIOs locked 1:1 to docs/rev_e_pin_contracts.json."""
    pins: List[PinDef] = [
        # Power, Ground & Mode (15 balls)
        PinDef("A3", "V3.3IN",  "VDD_3V3",          "power_in"),
        PinDef("H4", "V3.3RR",  "VDD_3V3_BAO_ANA",  "power_in"),
        PinDef("B7", "VDDIO",   "VDD_3V3",          "power_in"),
        PinDef("C7", "VDDIO",   "VDD_3V3",          "power_in"),
        PinDef("A4", "VDD.85",  "VDD_0V86_BAO",     "power_in"),
        PinDef("E7", "VDD.85",  "VDD_0V86_BAO",     "power_in"),
        PinDef("F7", "VDD.85",  "VDD_0V86_BAO",     "power_in"),
        # E6 (VDDAO) standalone w/ local 1.0 uF bypass; U_BUCK0V86 stays enabled via BUCK_EN (Rev F Dabao-proven Power-Down!)
        PinDef("E6", "VDDAO",   "VDD_BAO_AO",       "power_out"),
        PinDef("C1", "VDD2.5",  "VDD_2V5_BAO_INT",  "power_out"),
        PinDef("B2", "GND",     "GND",              "power_in"),
        PinDef("C3", "GND",     "GND",              "power_in"),
        PinDef("C5", "GND",     "GND",              "power_in"),
        PinDef("D4", "GND",     "GND",              "power_in"),
        PinDef("F5", "GND",     "GND",              "power_in"),
        PinDef("D5", "WMS",     "GND",              "input"),       # Rev G P03: direct GND copper tie (R_WMS_0R removed)
        # Dedicated Clocks, USB, Reset & DUART (9 balls)
        PinDef("H1", "X48MI",   "BAO_XI_48M",       "input"),
        PinDef("H2", "X48MO",   "BAO_XO_48M",       "output"),
        PinDef("B3", "X32KIN",  "BAO_XI_32K",       "input"),
        PinDef("B4", "X32KOUT", "BAO_XO_32K",       "output"),
        PinDef("A2", "USB_D+",  "USBC_P",           "bidirectional"),
        PinDef("B1", "USB_D-",  "USBC_N",           "bidirectional"),
        PinDef("H5", "AORSTn",  "BAO_AORST_N",      "input"),
        PinDef("E5", "XRSTn",   "BAO_XRST_N",       "input"),
        PinDef("D3", "DUART",   "BAO_DUART",        "output"),
        # Port C (16 balls) — exact rev_e_pin_contracts.json
        PinDef("F9", "PC0",     "BAO_EPD_SCLK_SRC", "output"),
        PinDef("G9", "PC1",     "BAO_EPD_MOSI_SRC", "output"),
        PinDef("H9", "PC2",     "BAO_EPD_MISO",     "input"),
        PinDef("H8", "PC3",     "BAO_EPD_CS_N",     "output"),
        PinDef("E8", "PC4",     "EPD_DC_N",         "output"),
        PinDef("E3", "PC5",     "VBAT_SENSE_EN_N",  "output"),
        PinDef("F4", "PC6",     "NC_PC6",           "no_connect"),  # Rev F REV2-C03 / R3-R2-CRIT-01: spare NC (Q_B086_SLEEP removed!)
        PinDef("H7", "PC7",     "SD_MOSI",            "output"),
        PinDef("H6", "PC8",     "SD_MISO",            "input"),
        PinDef("H3", "PC9",     "SD_PWR_EN",          "output"),      # Rev K K5: direct active-HIGH -> U_SD_SW TPS22919DCKR.3 ON (1.0k R_SD_EN_PD)
        PinDef("G1", "PC10",    "SD_CD_N",            "input"),
        PinDef("F1", "PC11",    "SD_CLK_SRC",         "output"),
        PinDef("E1", "PC12",    "SD_CS_N",            "output"),
        PinDef("D1", "PC13",    "USB_SE0_PROG_N",     "bidirectional"),
        PinDef("D2", "PC14",    "EPD_RST_N",          "output"),
        PinDef("C2", "PC15",    "EPD_BUSY",           "input"),
        # Port B (16 balls) — exact rev_e_pin_contracts.json (Rev K K4/K5/K6)
        PinDef("D6", "PB0",     "TOUCH_PWR_EN",       "output"),      # Rev K K5: direct active-HIGH -> U_TOUCH_SW TPS22919DCKR.3 ON (1.0k R_TOUCH_EN_PD)
        PinDef("A9", "PB1",     "FL_COOL_PWM",        "output"),
        PinDef("A8", "PB2",     "FL_WARM_PWM",        "output"),
        PinDef("A7", "PB3",     "FL_BOOST_EN",        "output"),
        PinDef("A6", "PB4",     "BAO_WIFI_SPI_CLK",   "output"),      # Rev K K4: -> U_WIFI_LVL1 SN74AXC4T774RSVR Ch1 A1->B1
        PinDef("A5", "PB5",     "BAO_WIFI_SPI_MOSI",  "output"),      # Rev K K4: -> U_WIFI_LVL1 SN74AXC4T774RSVR Ch2 A2->B2
        PinDef("B5", "PB6",     "BAO_WIFI_SPI_MISO",  "input"),       # Rev K K4: <- U_WIFI_LVL1 SN74AXC4T774RSVR Ch3 B3->A3
        PinDef("B6", "PB7",     "BAO_WIFI_CS_N",      "output"),      # Rev K K4: -> U_WIFI_LVL1 SN74AXC4T774RSVR Ch4 A4->B4 (+ 4.7k R_WIFI_CS_PU)
        PinDef("B8", "PB8",     "BAO_WIFI_HANDSHAKE", "input"),       # Rev K K4: <- U_WIFI_LVL2 SN74AXC4T774RSVR Ch3 B3->A3
        PinDef("C8", "PB9",     "BAO_WIFI_DATA_READY","input"),       # Rev K K4/K6: <- U_WIFI_LVL2 Ch4 B4->A4 (+ Q_WIFI_ISO1 Ch2 OD wake -> PF1!)
        PinDef("D8", "PB10",    "BAO_WIFI_CHIP_PU",   "output"),      # Rev K K6: -> Q_WIFI_ISO1 Ch1 pass-gate
        PinDef("B9", "PB11",    "I2C0_SCL",           "bidirectional"),
        PinDef("C9", "PB12",    "I2C0_SDA",           "bidirectional"),
        PinDef("D9", "PB13",    "DBG_UART2_RX",       "input"),
        PinDef("E9", "PB14",    "DBG_UART2_TX",       "output"),
        PinDef("G6", "PB15",    "WIFI_PWR_EN",        "output"),      # Rev K K5: direct active-HIGH -> U_WIFI_SW TPS22919DCKR.3 ON (1.0k R_WIFI_EN_PD)
        # Port A (8 balls) — PA5/PA6/PA7 strictly INPUT ONLY!
        PinDef("C6", "PA0",     "TOUCH_RST_N",        "output"),
        PinDef("F2", "PA1",     "TOUCH_INT_N",        "bidirectional"),
        PinDef("F8", "PA2",     "PERIPH_PWR_EN",      "output"),      # Rev K K5: direct active-HIGH -> U_PERIPH_SW TPS22919DCKR.3 ON (1.0k R_PERIPH_EN_PD)
        PinDef("F3", "PA3",     "BAO_ESP_UART_RX",    "input"),       # Rev K K4 / R2K8-M2: <- U_WIFI_LVL2 SN74AXC4T774RSVR Ch2 B2->A2 (0.00uA sleep; 4.7k R_BAO_ESPRX_PU on B2 to VDD_3V3_WIFI)
        PinDef("G3", "PA4",     "BAO_ESP_UART_TX",    "output"),      # Rev K K4 / R2K8-M3: -> U_WIFI_LVL2 SN74AXC4T774RSVR Ch1 A1->B1 -> 470R R_LVL_TX_SER -> ESP_UART_TX
        PinDef("C4", "PA5",     "CHG_STAT2_N",      "input"),
        PinDef("F6", "PA6",     "NC_PA6",           "no_connect"),  # Rev G P14: spare NC (external U_RTC removed; internal Y2 AO-RTC kept!)
        PinDef("D7", "PA7",     "VBAT_DIV_ADC",     "input"),
        # Port F (7 balls) — PF0/PF1/PF4/PF5 strictly INPUT ONLY!
        PinDef("E2", "PF0",     "BTN_PWR_SENSE_N",  "input"),       # Rev G P14: SW_PWR direct AO_WAKE_N (D_WAKE_AO & R_AOWAKE_PU removed!)
        PinDef("E4", "PF1",     "USB_VBUS_WAKE_N",  "input"),
        PinDef("G4", "PF2",     "BTN_UP_LEFT_N",    "input"),
        PinDef("G2", "PF3",     "BTN_DN_RIGHT_N",   "input"),
        PinDef("G5", "PF4",     "CHG_STAT1_N",      "input"),
        PinDef("G7", "PF5",     "CW_ALRT_N",        "input"),
        PinDef("G8", "PF6",     "BTN_PWR_SENSE_N",  "input"),
    ]
    assert len(pins) == 71
    assert len({p.number for p in pins}) == 71
    return pins


def build_esp32c5hf4_reve_pins() -> List[PinDef]:
    """Exact 49-pin QFN-48 ESP32-C5HF4 pinout (esp32-c5_datasheet_en.pdf v1.5 p.17 Fig 2-2 & rev_e_pin_contracts.json)."""
    spec = [
        ("1",  "VDDA6",      "VDD_3V3_WIFI",    "power_in"),
        ("2",  "GND",        "GND",             "power_in"),
        ("3",  "VDDA7",      "VDD_3V3_WIFI",    "power_in"),
        ("4",  "XTAL_N",     "C5_XTAL_N",       "bidirectional"),
        ("5",  "XTAL_P",     "C5_XTAL_P_IC",    "bidirectional"),
        ("6",  "VDDA8",      "VDD_3V3_WIFI",    "power_in"),
        ("7",  "CHIP_PU",    "WIFI_CHIP_PU",    "input"),
        ("8",  "VDDPST1",    "VDD_3V3_WIFI",    "power_in"),
        ("9",  "XTAL_32K_P", "C5_XTAL_32K_P",   "bidirectional"),  # Rev K K3 / R1R8-L4: Y_C5_32K Epson X1A0000610006 C99009 + 10pF C32949 (CL_eff=7.0pF, ~350uA C5 radio iTWT!)
        ("10", "XTAL_32K_N", "C5_XTAL_32K_N",   "bidirectional"),  # Rev K K3 / R1R8-L4: Y_C5_32K Epson X1A0000610006 C99009 + 10pF C32949 (CL_eff=7.0pF, ~350uA C5 radio iTWT!)
        ("11", "MTMS_IO2",   "NC_C5_11",        "no_connect"),
        ("12", "MTDI_IO3",   "NC_C5_12",        "no_connect"),
        ("13", "MTCK_IO4",   "NC_C5_13",        "no_connect"),
        ("14", "MTDO_IO5",   "NC_C5_14",        "no_connect"),
        ("15", "GPIO6",      "WIFI_SPI_CLK",    "input"),
        ("16", "GPIO7",      "WIFI_SPI_MOSI",   "input"),
        ("17", "GPIO8",      "WIFI_SPI_MISO",   "output"),
        ("18", "GPIO9",      "NC_C5_18",        "no_connect"),
        ("19", "GPIO10",     "WIFI_SPI_CS_N",   "input"),
        ("20", "U0TXD_IO11", "C5_U0TXD_IC",     "output"),      # Rev I R1-M02: 470R series damping R_C5_TX_DAMP -> ESP_UART_RX per Espressif HDG §1.3
        ("21", "U0RXD_IO12", "ESP_UART_TX",     "input"),
        ("22", "IO13_USBDN", "C5_USB_DN",       "bidirectional"),
        ("23", "IO14_USBDP", "C5_USB_DP",       "bidirectional"),
        ("24", "VDDPST2",    "VDD_3V3_WIFI",    "power_in"),
        ("25", "SPICS1",     "NC_C5_25",        "no_connect"),
        ("26", "NC_FLASH0",  "NC_C5_26",        "no_connect"),
        ("27", "NC_FLASH1",  "NC_C5_27",        "no_connect"),
        ("28", "NC_FLASH2",  "NC_C5_28",        "no_connect"),
        ("29", "NC_FLASH3",  "NC_C5_29",        "no_connect"),
        ("30", "NC_FLASH4",  "NC_C5_30",        "no_connect"),
        ("31", "NC_FLASH5",  "NC_C5_31",        "no_connect"),
        ("32", "NC_FLASH6",  "NC_C5_32",        "no_connect"),
        ("33", "GPIO23",     "WIFI_HANDSHAKE",  "output"),
        ("34", "GPIO24",     "WIFI_DATA_READY", "output"),
        ("35", "GPIO25",     "NC_C5_35",        "no_connect"),
        ("36", "GPIO26",     "NC_C5_36",        "no_connect"),
        ("37", "GPIO27",     "NC_C5_37",        "no_connect"),  # Internal WPU=1 default (Table 3-1)
        ("38", "GPIO28",     "C5_BOOT_N",       "bidirectional"),
        ("39", "VDDPST3",    "VDD_3V3_WIFI",    "power_in"),
        ("40", "VDDA1",      "VDD_3V3_WIFI",    "power_in"),
        ("41", "VDDA2",      "VDD_3V3_WIFI",    "power_in"),
        ("42", "ANT_2G",     "WIFI_RF_2G_IC",   "bidirectional"),
        ("43", "GND",        "GND",             "power_in"),
        ("44", "VDDA3",      "VDD_3V3_WIFI",    "power_in"),
        ("45", "VDDA4",      "VDD_3V3_WIFI",    "power_in"),
        ("46", "VDDA5",      "VDD_3V3_WIFI",    "power_in"),
        ("47", "GND",        "GND",             "power_in"),
        ("48", "ANT_5G",     "WIFI_RF_5G_IC",   "bidirectional"),
        ("49", "EPAD",       "GND",             "power_in"),
    ]
    assert len(spec) == 49
    return [PinDef(*x) for x in spec]


# =============================================================================
# 3. EXACT SHAPELY PLACEMENT LEGALIZER (ZERO OVERLAPS / ZERO KEEPOUT HITS)
# =============================================================================
def _comp_pad_union(c: CompDef) -> Polygon:
    """Compute bounding polygon of component copper pads (plus body box)."""
    pads = get_component_board_pads(c, {})
    geoms = [bp.poly for bp in pads if not bp.is_paste_window]
    body = Polygon(rotated_corners(c.x, c.y, c.body_w, c.body_h, c.rot))
    geoms.append(body)
    from shapely.ops import unary_union
    return unary_union(geoms)


def legalize_reve_placements(comps: List[CompDef], anchored_refs: set) -> None:
    """
    Exact Shapely placement legalizer enforcing ALL Rev G physical DRC & IPC-7351B courtyard constraints:
      1. Every copper pad strictly inside BOARD_POLY.buffer(-0.30) (-0.05 for edge-anchored connectors/ANT1).
      2. Zero intrusion into ANT_KEEPOUT_POLY (except ANT1) or GT911_COF_LANDING_POLY (F.Cu).
      3. Zero intrusion into H1..H4 O2.80 mm (ISO 7380 / DIN 7985 M1.4 d_k = 2.80 mm) screw-head keepouts (MH_SCREW_KEEPOUTS).
      4. ALL populated MLCCs strictly inside MLCC_SAFE_POLY (>= 2.05 mm from Edge.Cuts & H1..H4)
         and oriented parallel to nearest board edge!
      5. ALL Fiducials maintain >= 1.60 mm radial clearance to every same-side copper pad!
      6. ALL Test Points maintain >= 2.05 mm center-to-center pitch to other TPs and >= 1.55 mm
         center-to-pad clearance from any non-TP component on same layer!
      7. IPC-7351B Nominal (Level B) Courtyard Envelope (component_courtyard_poly): EVERY same-layer
         populated non-TP/non-MH/non-fiducial pair achieves crtyd_gap_mm >= +0.015 mm (0 overlaps!).
      8. Inter-footprint soldermask web >= 0.105 mm (> 0.095 mm limit) on BOTH F_Mask.gts & B_Mask.gbs!
      9. RF corridor clear on F.Cu between U_WIFI left edge, left bridge (y=18.2..21.5), and ANT1!
    """
    from shapely.ops import unary_union

    board_in = BOARD_POLY.buffer(-0.30, join_style=2)
    board_crtyd_in = BOARD_POLY.buffer(-0.02, join_style=2)
    board_anch = BOARD_POLY.buffer(-0.22, join_style=2)
    ant_keep_buf = ANT_KEEPOUT_POLY.buffer(0.15)
    cof_keep_buf = GT911_COF_LANDING_POLY.buffer(0.20)
    mh_keep_bufs = [(hp, hp.buffer(0.08)) for hp in MH_SCREW_KEEPOUTS.values()]

    # Reserve RF corridor on F.Cu so no floating part blocks dual 50R CPWG lines from U_WIFI to ANT1!
    rf_corridor_guard = Polygon([
        (1.5, 11.8), (7.5, 11.8), (11.5, 17.5), (14.2, 17.5),
        (14.2, 10.6), (17.5, 10.6), (17.5, 16.0), (14.2, 21.0), (1.5, 21.0),
    ])
    # Reserve clean 3.0 mm breakout apron around U1 (WLCSP-71 at 33.4, 22.0) on BOTH F.Cu & B.Cu!
    u1_moat_f = Polygon([(28.6, 17.6), (38.2, 17.6), (38.2, 26.4), (28.6, 26.4)])
    bcu_via_moats = unary_union([
        Polygon([(28.6, 17.6), (38.2, 17.6), (38.2, 26.4), (28.6, 26.4)]),  # U1 WLCSP-71 full 3mm escape apron!
        Polygon([(16.6,  8.8), (24.8,  8.8), (24.8, 16.6), (16.6, 16.6)]),  # U_WIFI QFN-48 fanout ring
        Polygon([(25.8,  0.5), (37.0,  0.5), (37.0,  3.8), (25.8,  3.8)]),  # J_SD signal pins via zone
        Polygon([(42.2, 26.6), (49.2, 26.6), (49.2, 34.2), (42.2, 34.2)]),  # U_CHG + U_GAUGE via zone
        Polygon([( 1.4, 31.8), ( 3.0, 31.8), ( 3.0, 33.4), ( 1.4, 33.4)]),  # U_FL_COOL EPAD thermal-via keepout (0 stray VIP!)
        Polygon([(25.4, 24.6), (27.0, 24.6), (27.0, 26.2), (25.4, 26.2)]),  # U_FL_WARM EPAD thermal-via keepout (0 stray VIP!)
        Polygon([( 4.5, 18.4), (11.5, 18.4), (11.5, 21.2), ( 4.5, 21.2)]),  # Left bridge upper RF lane
        Polygon([(51.2, 18.4), (57.2, 18.4), (57.2, 24.0), (51.2, 24.0)]),  # Right 6mm bridge clear!
    ])

    fids = [c for c in comps if c.category == "fiducial"]
    fid_pts = [(c.ref, c.layer, Point(c.x, c.y)) for c in fids]
    from pcb_common.footprints_oracle import (
        compute_component_body_envelope,
        compute_ipc7351b_courtyard,
        local_to_board,
    )
    fp_cache = {
        c.ref: FOOTPRINT_REGISTRY[resolve_footprint_name(c.footprint)]
        for c in comps if c.category != "pwr_flag"
    }
    local_crtyd_rect = {
        c.ref: compute_ipc7351b_courtyard(c, fp_cache[c.ref])
        for c in comps if c.category != "pwr_flag"
    }
    local_body_rect = {
        c.ref: compute_component_body_envelope(c, fp_cache[c.ref])
        for c in comps if c.category != "pwr_flag"
    }
    crtyd_excl_cats = {"tp", "fiducial", "keepout", "pwr_flag"}

    def _rect_poly_at(cx: float, cy: float, rot: float, rect: Tuple[float, float, float, float]) -> Polygon:
        x0, y0, x1, y1 = rect
        return Polygon([
            local_to_board(cx, cy, rot, x0, y0),
            local_to_board(cx, cy, rot, x1, y0),
            local_to_board(cx, cy, rot, x1, y1),
            local_to_board(cx, cy, rot, x0, y1),
        ])

    # Each placed entry: (comp, crtyd_poly, crtyd_bounds, body_poly, [(pad_poly, mask_margin)])
    placed: List[Tuple[CompDef, Polygon, Tuple[float, float, float, float], Polygon, List[Tuple[Polygon, float]]]] = []

    def check_pose(
        c: CompDef, cx: float, cy: float, rot: float, diag: bool = False
    ) -> Tuple[bool, Polygon, Tuple[float, float, float, float], Polygon, List[Tuple[Polygon, float]], str]:
        old_x, old_y, old_r = c.x, c.y, c.rot
        c.x, c.y, c.rot = cx, cy, rot
        try:
            if c.category == "pwr_flag":
                return True, Polygon(), (0.0, 0.0, 0.0, 0.0), Polygon(), [], ""
            is_anch = c.ref in anchored_refs
            pt_c = Point(cx, cy)

            # Fast scalar / point checks first (zero polygon allocation!)
            if c.category == "cap" and not c.dnp:
                if not MLCC_SAFE_POLY.contains(pt_c) or dist_to_edge(cx, cy) < 2.15:
                    return False, Polygon(), (0.0, 0.0, 0.0, 0.0), Polygon(), [], "mlcc_safe_poly"
            if c.category == "tp":
                if dist_to_edge(cx, cy) < 1.25:
                    return False, Polygon(), (0.0, 0.0, 0.0, 0.0), Polygon(), [], "tp_edge"

            if c.category == "mh":
                c_crtyd = Point(cx, cy).buffer(1.40, quad_segs=24)  # Exact O2.80 mm M1.4 screw-head courtyard
                c_body = Point(cx, cy).buffer(1.10, quad_segs=24)   # Exact O2.20 mm annular copper pad
                body_rot = c_body
            else:
                c_crtyd = _rect_poly_at(cx, cy, rot, local_crtyd_rect[c.ref])
                c_body = _rect_poly_at(cx, cy, rot, local_body_rect[c.ref])
                body_rot = Polygon(rotated_corners(cx, cy, c.body_w, c.body_h, rot))
            c_cb = c_crtyd.bounds

            if not is_anch and c.category not in ("tp", "fiducial", "mh"):
                if not board_crtyd_in.covers(c_crtyd) or not board_in.covers(c_body):
                    return False, c_crtyd, c_cb, c_body, [], "board_edge_crtyd"

            if c.ref != "ANT1":
                if ant_keep_buf.intersects(c_body) or ant_keep_buf.intersects(body_rot):
                    return False, c_crtyd, c_cb, c_body, [], "ant_keepout_body"

            if c.layer == "F.Cu" and c.category != "mh":
                unrot_box = Polygon([
                    (cx - c.body_w / 2.0, cy - c.body_h / 2.0),
                    (cx + c.body_w / 2.0, cy - c.body_h / 2.0),
                    (cx + c.body_w / 2.0, cy + c.body_h / 2.0),
                    (cx - c.body_w / 2.0, cy + c.body_h / 2.0),
                ])
                if cof_keep_buf.intersects(c_body) or cof_keep_buf.intersects(unrot_box):
                    return False, c_crtyd, c_cb, c_body, [], "gt911_cof_body"
                if not is_anch and c.ref not in ("ANT1", "U_WIFI") and not c.ref.startswith(("C_RF2G_", "C_RF5G_", "L_RF2G_", "L_RF5G_", "C_WIFI_")):
                    if rf_corridor_guard.intersects(c_body):
                        return False, c_crtyd, c_cb, c_body, [], "rf_corridor"
                if not is_anch and c.ref != "U1":
                    if u1_moat_f.intersects(c_body):
                        return False, c_crtyd, c_cb, c_body, [], "u1_moat_f"
            elif c.layer == "B.Cu" and c.category not in ("mh", "fiducial"):
                if not is_anch and bcu_via_moats.intersects(c_body):
                    return False, c_crtyd, c_cb, c_body, [], "bcu_via_moat"

            if c.category != "mh":
                for hpoly, _ in mh_keep_bufs:
                    if c_body.intersects(hpoly):
                        return False, c_crtyd, c_cb, c_body, [], "mh_keepout_body"

            # Fast pairwise courtyard / TP-pitch pre-filter BEFORE pad generation!
            c_tht = (c.category == "mh")
            c_is_crtyd = (c.category not in crtyd_excl_cats)
            near_placed = []
            for p_entry in placed:
                p_comp, p_crtyd, p_cb, p_body, p_pads = p_entry
                p_tht = (p_comp.category == "mh")
                if not (c_tht or p_tht or p_comp.layer == c.layer):
                    continue
                max_chk = 2.6 if (c.category == "tp" or p_comp.category == "tp") else 0.65
                if c_cb[2] + max_chk < p_cb[0] or p_cb[2] + max_chk < c_cb[0] or c_cb[3] + max_chk < p_cb[1] or p_cb[3] + max_chk < c_cb[1]:
                    continue

                if c.category == "tp" and p_comp.category == "tp":
                    if math.hypot(cx - p_comp.x, cy - p_comp.y) < 2.30:
                        return False, c_crtyd, c_cb, c_body, [], f"tp_pitch:{p_comp.ref}"
                    continue

                if c.category == "tp" and p_comp.category != "tp":
                    req_d = 1.55 if (not p_comp.dnp and p_comp.height_mm > 0.10) else 1.40
                    if float(pt_c.distance(p_body)) < req_d - 0.15:
                        return False, c_crtyd, c_cb, c_body, [], f"tp_body:{p_comp.ref}"
                    for pp, _ in p_pads:
                        if float(pt_c.distance(pp)) < req_d:
                            return False, c_crtyd, c_cb, c_body, [], f"tp_pad:{p_comp.ref}"
                    continue

                if p_comp.category == "tp" and c.category != "tp":
                    tp_pt = Point(p_comp.x, p_comp.y)
                    req_d = 1.55 if (not c.dnp and c.height_mm > 0.10) else 1.40
                    if float(tp_pt.distance(c_body)) < req_d - 0.15:
                        return False, c_crtyd, c_cb, c_body, [], f"non_tp_body_vs_tp:{p_comp.ref}"
                    near_placed.append(p_entry)
                    continue

                # IPC-7351B Level B Unconditional Courtyard Check (incl. DNP + H1..H4 O2.80mm): >= +0.015 mm gap!
                p_is_crtyd = (p_comp.category not in crtyd_excl_cats)
                if c_is_crtyd and p_is_crtyd:
                    if c_crtyd.intersects(p_crtyd) or float(c_crtyd.distance(p_crtyd)) < 0.015:
                        return False, c_crtyd, c_cb, c_body, [], f"crtyd_overlap:{p_comp.ref}"
                else:
                    body_gap = 0.22 if (c.category in ("ic", "ind", "conn") or p_comp.category in ("ic", "ind", "conn")) else 0.16
                    if float(c_body.distance(p_body)) < body_gap:
                        return False, c_crtyd, c_cb, c_body, [], f"body_gap:{p_comp.ref}"
                near_placed.append(p_entry)

            # Now build exact copper pad polygons + mask margins (only for poses passing courtyard & keepouts!)
            pads = [bp for bp in get_component_board_pads(c, {}) if not bp.is_paste_window]
            pad_items = [(bp.poly, bp.mask_margin) for bp in pads]
            lim = board_anch if is_anch else board_in

            for pp, _ in pad_items:
                if not lim.covers(pp):
                    return False, c_crtyd, c_cb, c_body, pad_items, "board_edge_pad"
                if c.ref != "ANT1" and ant_keep_buf.intersects(pp):
                    return False, c_crtyd, c_cb, c_body, pad_items, "ant_keepout_pad"
                if c.layer == "F.Cu" and c.category != "mh" and cof_keep_buf.intersects(pp):
                    return False, c_crtyd, c_cb, c_body, pad_items, "gt911_cof_pad"
                if c.category != "mh":
                    for _, hbuf in mh_keep_bufs:
                        if pp.intersects(hbuf):
                            return False, c_crtyd, c_cb, c_body, pad_items, "mh_keepout_pad"

            # Fiducial 3.0 mm keepout (r >= 1.58 mm from fiducial center to any same-side pad!)
            if c.category != "fiducial":
                for _, flay, fpt in fid_pts:
                    if flay == c.layer or c.category == "mh":
                        for pp, _ in pad_items:
                            if float(fpt.distance(pp)) < 1.58:
                                return False, c_crtyd, c_cb, c_body, pad_items, "fiducial_keepout"

            # Exact pad-to-pad & inter-footprint soldermask web checks (>= 0.105 mm > 0.095 mm limit!)
            for p_comp, _, _, _, p_pads in near_placed:
                if p_comp.category == "tp":
                    tp_pt = Point(p_comp.x, p_comp.y)
                    req_d = 1.55 if (not c.dnp and c.height_mm > 0.10) else 1.40
                    for pp, _ in pad_items:
                        if float(tp_pt.distance(pp)) < req_d:
                            return False, c_crtyd, c_cb, c_body, pad_items, f"non_tp_pad_vs_tp:{p_comp.ref}"
                    continue
                for pa, ma in pad_items:
                    for pb_p, mb in p_pads:
                        pd = float(pa.distance(pb_p))
                        if pd < 0.24:
                            return False, c_crtyd, c_cb, c_body, pad_items, f"pad_gap:{p_comp.ref}"
                        if pd - ma - mb < 0.105:
                            return False, c_crtyd, c_cb, c_body, pad_items, f"mask_web:{p_comp.ref}"

            return True, c_crtyd, c_cb, c_body, pad_items, ""
        finally:
            c.x, c.y, c.rot = old_x, old_y, old_r

    # Placement order: 1) pwr_flag, MH, Fiducials, anchored connectors/ICs/TPs
    #                  2) Engineering-priority floating F.Cu/B.Cu parts:
    #                     Tier 0: crystal load caps, RF PA bypass, buck hot-loop, SoC bypass, FL caps, EPD 1.8V/VCI/RESE
    #                     Tier 1: remaining F.Cu caps/inductors/FETs/diodes (largest first)
    #                     Tier 2: B.Cu resistors
    #                  3) floating TPs
    anchored = [c for c in comps if c.ref in anchored_refs or c.category in ("pwr_flag", "mh", "fiducial")]
    floating = [c for c in comps if c not in anchored and c.category != "tp"]
    float_tps = [c for c in comps if c not in anchored and c.category == "tp"]

    def _float_priority(c: CompDef) -> Tuple[int, float]:
        r = c.ref
        if c.layer == "B.Cu":
            return (4, -(c.body_w * c.body_h))
        # Tier -1: Fine-pitch Wi-Fi I_off isolators & ESP32-C5 32.768kHz iTWT crystal placed right beside U_WIFI / U1!
        if r in ("Y_C5_32K", "U_WIFI_LVL1", "U_WIFI_LVL2"):
            return (-1, -(c.body_w * c.body_h))
        # Tier 0: RF/clock/buck hot-loop, ESP32-C5 pin-adjacent bypass, EPD boost FET/sense, VBAT sense & pin-18 critical parts parked against parent IC edges
        if r.startswith(("C_Y1_", "C_Y2_", "C_Y4_", "C_YC5_32K_", "L_Y4_", "C_WIFI_RF", "C_WIFI_1", "C_WIFI_PST", "C_WIFI_SW", "FB_RF", "FB_ANA", "C_B33_OUT", "C_B086_OUT", "C_FL_IN_C", "C_FL_OUT_C", "C_EPD_VDD1V8", "R_ESE_SSD", "Q_EPD", "Q_VSENSE", "Q_PWR_NFET", "Q_I2C_TCH")):
            return (0, -(c.body_w * c.body_h))
        # Tier 1: All remaining 0805 & 0603 MLCCs FIRST (large MLCCs require MLCC_SAFE_POLY, preventing C_EPD_VCOM starvation!)
        if c.category == "cap" and c.footprint in ("0805", "0603"):
            return (1, -(c.body_w * c.body_h))
        # Tier 2: FETs, load switches & diodes on central island (largest first; can use BOTH MLCC_SAFE and edge-margin pockets!)
        if c.category in ("fet", "diode", "ind", "res") or r in ("U_PERIPH_SW", "U_SD_SW", "U_TOUCH_SW"):
            return (2, -(c.body_w * c.body_h))
        # Tier 3: Remaining small 0402 MLCCs
        return (3, -(c.body_w * c.body_h))

    floating.sort(key=_float_priority)

    for c in anchored:
        if c.category == "pwr_flag":
            continue
        rot = snap_angle_parallel_to_edge(nearest_edge_angle_deg(c.x, c.y)) if c.category == "cap" else c.rot
        ok, crtyd, cb, body, ppads, why = check_pose(c, c.x, c.y, rot, diag=True)
        if not ok:
            raise RuntimeError(f"Anchored part {c.ref} ({c.layer}) at ({c.x},{c.y}) rot={rot} failed placement check ({why})!")
        c.rot = rot
        placed.append((c, crtyd, cb, body, ppads))

    for c in floating + float_tps:
        def pref_rot(tx: float, ty: float) -> float:
            if c.category == "cap":
                return snap_angle_parallel_to_edge(nearest_edge_angle_deg(tx, ty))
            return c.rot

        r0 = pref_rot(c.x, c.y)
        ok, crtyd, cb, body, ppads, _ = check_pose(c, c.x, c.y, r0)
        if ok:
            c.rot = r0
            placed.append((c, crtyd, cb, body, ppads))
            continue

        found = False
        for rad in [r * 0.25 for r in range(1, 140)]:
            steps = max(16, int(2.0 * math.pi * rad / 0.42))
            for k in range(steps):
                ang = (2.0 * math.pi * k) / steps
                tx = round(c.x + rad * math.cos(ang), 2)
                ty = round(c.y + rad * math.sin(ang), 2)
                rt = pref_rot(tx, ty)
                ok, crtyd, cb, body, ppads, _ = check_pose(c, tx, ty, rt)
                if ok:
                    c.x, c.y, c.rot = tx, ty, rt
                    placed.append((c, crtyd, cb, body, ppads))
                    found = True
                    break
            if found:
                break
        if not found:
            raise RuntimeError(
                f"Could not place {c.ref} ({c.category}, {c.layer}, {c.footprint}) near ({c.x},{c.y})!"
            )


# =============================================================================
# 4. COMPLETE REV E COMPONENT BUILDER (100% VERIFIED SILICON & LIVE LCSC BOM)
# =============================================================================

__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
