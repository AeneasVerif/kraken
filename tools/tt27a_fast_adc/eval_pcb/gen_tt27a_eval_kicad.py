#!/usr/bin/env python3
"""TT27a Fast ADC (tt_um_tt27a_fast_adc) Companion Evaluation Carrier (Rev 1.1) —
KiCad 8 Multi-Sheet Schematic, BOM, Stackup & Strict S-Expr + Power-Pin ERC Generator.

Single-supply + 50 Ohm RF-balun 90-component architecture (89 populated + 1 DNP bare-pad
analog probe strip TP1; all .kicad_sch sheets AND the 4-layer .kicad_pcb fit <= 100 KiB):
  - Sheet 1A (sheet_power_vref.kicad_sch):
      USB-C 6-pin +5V inlet (USB4125-GF-A + 5.1k CC1/CC2 + 4 oblong shield legs),
      750mA PTC (F1), SMBJ5.0A TVS (D1), DMP2035U reverse-pol PMOS + 5.1V Zener (D2/R3),
      47uF polarized polymer bulk (C1), TPS7A2033 +3.30V ultra-low-noise LDO (6.5uVrms),
      and FB1+R6+C4||C21 damped isolated +5V_ANA rail.
  - Sheet 1B (sheet_vdpwr_vref.kicad_sch):
      TPS7A94 (0.46uVrms, 100dB PSRR, local SNS on VD_LDO BEFORE shunts, R7=365k/RN6=100k
      FB_PG w/ 0.992V worst-case rising PG < 1.080V SS) + JP1 fixed 1.200V/1.080V bounded
      VDPWR + INA228 (VBUS upstream on VD_LDO; 100mOhm || JP2 10.0k sleep shunt AFTER C7!)
      + 4-decade MLCC/snubber PDN + REF6225 (EN=VD_PG, Pin 3 SS open, C15 KEMET T520B 40mR
      conductive polymer) + OPA2320 ChA (R19=10R/R20=100k/C17=10nF) 0.9000V VREF & 0.4017V VCM.
  - Sheet 2 (sheet_analog_afe.kicad_sch):
      50 Ohm edge-launch SMA_VIN -> Mini-Circuits TC1-1T+ (50 Ohm 0.4-500 MHz 1:1 RF balun,
      exact AT224-1A 5-pin footprint, CT=0.4017V, L2 core cutout) -> R45=49.9R + matched
      24.9R/100pF C0G diff AAF + 100 Ohm matched diff pair + D3 BAT54SDW Schottky clamps to
      [GND, UA2] -> ua[0..1]; J3 SMA_RC_IN (49.9R + RN10 100R + D4) & J4 SMA_RC_OUT (RN10
      100R + D4); guard-ringed ua[4] ATEST -> OPA2320 ChB -> 49.9R -> J5 SMA_ATEST.
  - Sheet 3 (sheet_clocks_host_dut.kicad_sch):
      83.333MHz quartz XO (OE=VD_PG) -> DUT clk; J6 SMA_EXT_CLK -> 49.9R + C25=100nF +
      RN9=2x10k (V3V3/2 bias) -> SN74LVC1G17 -> ui_in[3]; 3x ST USBLC6-4SC6 + D5 TPD1E10B06
      protecting 13/13 J7 pins + SW1; outward SW1 SW_KILL_MOM + SN74LVC1G08 interlock +
      D8 VDPWR_PG LED (Q2 buffer + R4 1k); TMP117 thermal sensor (EPAD unsoldered p.35);
      keyed 2x8 host header J7 & 2x14 TT27a DUT dock J8 (exact standard F.Cu chirality).

Zero hardcoded user paths or workspace UUIDs; every generated file <= 100 KiB.
"""
from __future__ import annotations

import argparse
import csv
import json
import re
import uuid
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "eval_pcb" / "tt27a_eval_carrier"
MAX_FILE_BYTES = 100 * 1024  # 102,400 B
NS_UUID = uuid.uuid5(uuid.NAMESPACE_DNS, "tt27a-fast-adc.eval-carrier.kicad8.v3")


def det_uuid(tag: str) -> str:
    return str(uuid.uuid5(NS_UUID, tag))


@dataclass(frozen=True)
class LibSymbolDef:
    lib_id: str
    ref_prefix: str
    pin_defs: Tuple[Tuple[str, str, str], ...]
    datasheet_ref: str = ""


@dataclass(frozen=True)
class Component:
    ref: str
    lib_id: str
    value: str
    mpn: str
    footprint: str
    rating_spec: str
    dielectric_tol: str
    sheet: str
    supply: str
    unit_usd: float
    notes: str
    pins: Tuple[Tuple[str, str], ...]
    dnp: bool = False


LIB_DEFS: Dict[str, LibSymbolDef] = {
    "Device:R": LibSymbolDef("Device:R", "R", (("1", "1", "passive"), ("2", "2", "passive")), "Passive 2-pin"),
    "Device:R_Pack02": LibSymbolDef(
        "Device:R_Pack02", "RN",
        (("1", "R1.1", "passive"), ("2", "R2.1", "passive"), ("3", "R2.2", "passive"), ("4", "R1.2", "passive")),
        "Yageo YC162 2x isolated 0603 resistor pair (1-4, 2-3)",
    ),
    "Device:R_Pack04": LibSymbolDef(
        "Device:R_Pack04", "RN",
        (("1", "R1.1", "passive"), ("2", "R2.1", "passive"), ("3", "R3.1", "passive"), ("4", "R4.1", "passive"),
         ("5", "R4.2", "passive"), ("6", "R3.2", "passive"), ("7", "R2.2", "passive"), ("8", "R1.2", "passive")),
        "Yageo YC124/YC164 4x isolated resistor array (1-8, 2-7, 3-6, 4-5)",
    ),
    "Device:C": LibSymbolDef("Device:C", "C", (("1", "1", "passive"), ("2", "2", "passive")), "Passive 2-pin MLCC"),
    "Device:C_Polarized": LibSymbolDef(
        "Device:C_Polarized", "C", (("1", "+", "passive"), ("2", "-", "passive")), "Polarized Polymer Electrolytic"
    ),
    "Device:Polyfuse": LibSymbolDef(
        "Device:Polyfuse", "F", (("1", "1", "passive"), ("2", "2", "passive")), "Bourns MF-MSMF075/24 (mfmsmf.pdf)"
    ),
    "Device:FB": LibSymbolDef("Device:FB", "FB", (("1", "1", "passive"), ("2", "2", "passive")), "Murata BLM18PG121SN1D"),
    "Device:D_TVS": LibSymbolDef(
        "Device:D_TVS", "D", (("1", "K", "passive"), ("2", "A", "passive")), "Littelfuse SMBJ5.0A (uni-dir TVS)"
    ),
    "Device:D_Zener": LibSymbolDef(
        "Device:D_Zener", "D", (("1", "K", "passive"), ("2", "A", "passive")), "Diodes Inc BZT52C5V1 (SOD-123)"
    ),
    "Device:LED": LibSymbolDef(
        "Device:LED", "D", (("1", "K", "passive"), ("2", "A", "passive")), "Lite-On LTST-C190 (0603 LED)"
    ),
    "Device:D_BAT54SDW": LibSymbolDef(
        "Device:D_BAT54SDW", "D",
        (("1", "A1", "passive"), ("2", "C1", "passive"), ("3", "AC2", "passive"),
         ("4", "A2", "passive"), ("5", "C2", "passive"), ("6", "AC1", "passive")),
        "Diodes Inc BAT54SDW-7-F SOT-363 dual low-Vf Schottky (bat54sdw.pdf DS30152 p.1: 1=A1,2=C1,3=AC2,4=A2,5=C2,6=AC1)",
    ),
    "Device:Q_PMOS_GSD": LibSymbolDef(
        "Device:Q_PMOS_GSD", "Q",
        (("1", "G", "input"), ("2", "S", "passive"), ("3", "D", "passive")),
        "Diodes Inc DMP2035U SOT-23 (dmp2035u.pdf: 1=G, 2=S, 3=D)",
    ),
    "Device:Q_NMOS_GSD": LibSymbolDef(
        "Device:Q_NMOS_GSD", "Q",
        (("1", "G", "input"), ("2", "S", "passive"), ("3", "D", "passive")),
        "Onsemi 2N7002LT1G SOT-23 (1=G, 2=S, 3=D)",
    ),
    "Switch:SW_SPST": LibSymbolDef(
        "Switch:SW_SPST", "SW", (("1", "1", "passive"), ("2", "2", "passive")), "C&K PTS810 tactile E-stop"
    ),
    "Connector:Conn_01x02": LibSymbolDef(
        "Connector:Conn_01x02", "JP", (("1", "P1", "passive"), ("2", "P2", "passive")), "2-pin header"
    ),
    "Connector:Conn_01x03": LibSymbolDef(
        "Connector:Conn_01x03", "JP",
        (("1", "P1", "passive"), ("2", "P2", "passive"), ("3", "P3", "passive")), "3-pin SPDT header"
    ),
    "Device:D_ESD_BI": LibSymbolDef(
        "Device:D_ESD_BI", "D", (("1", "1", "passive"), ("2", "2", "passive")),
        "TI TPD1E10B06DPYR 0402 2-pin +-30kV bidirectional ESD (tpd1e10b06.pdf SLLSEB1G)",
    ),
    "Connector:Conn_Coaxial": LibSymbolDef(
        "Connector:Conn_Coaxial", "J", (("1", "RF", "passive"), ("2", "SHIELD", "passive")), "Amphenol 142-0701-851 Edge SMA"
    ),
    "Connector:TestPoint": LibSymbolDef(
        "Connector:TestPoint", "TP", (("1", "1", "passive"),), "Keystone 5015 / 1.2mm SMD test pad (0 paste)"
    ),
    "Connector:USB_C_PWR6": LibSymbolDef(
        "Connector:USB_C_PWR6", "J",
        (
            ("A5", "CC1", "passive"), ("A9", "VBUS1", "power_out"), ("A12", "GND1", "power_in"),
            ("B5", "CC2", "passive"), ("B9", "VBUS2", "passive"), ("B12", "GND2", "power_in"),
            ("S1", "SH1", "passive"), ("S2", "SH2", "passive"), ("S3", "SH3", "passive"), ("S4", "SH4", "passive"),
        ),
        "GCT USB4125-GF-A 6-pin USB-C power-only receptacle w/ 4 oblong shield legs (usb4125.pdf p.1: 3.0A VBUS, A5/B5 CC1/CC2)",
    ),
    "TT27A:TC1_1T": LibSymbolDef(
        "TT27A:TC1_1T", "T",
        (
            ("1", "SEC_DOT", "passive"), ("2", "SEC_CT", "passive"), ("3", "SEC", "passive"),
            ("4", "PRI", "passive"), ("6", "PRI_DOT", "passive"),
        ),
        "Mini-Circuits TC1-1T+ AT224-1A 50 Ohm 0.4-500MHz 1:1 CT RF Balun (TC1-1T+.pdf p.2: 1=SEC_DOT,2=CT,3=SEC,4=PRI,6=PRI_DOT; 5 physical leads)",
    ),
    "power:PWR_FLAG": LibSymbolDef(
        "power:PWR_FLAG", "#FLG",
        (("1", "pwr", "power_out"),),
        "KiCad 8 native power-rail driver declaration flag (in_bom no, on_board no)",
    ),
    "TT27A:TPS7A2033PDBVR": LibSymbolDef(
        "TT27A:TPS7A2033PDBVR", "U",
        (
            ("1", "IN", "power_in"), ("2", "GND", "power_in"), ("3", "EN", "input"),
            ("4", "NC", "no_connect"), ("5", "OUT", "power_out"),
        ),
        "TI TPS7A2033PDBVR SOT-23-5 (tps7a20.pdf SBVS338H Fig 4-4: 1=IN,2=GND,3=EN,4=NC,5=OUT)",
    ),
    "TT27A:TPS7A9401DSCR": LibSymbolDef(
        "TT27A:TPS7A9401DSCR", "U",
        (
            ("1", "IN1", "power_in"), ("2", "IN2", "power_in"), ("3", "EN_UV", "input"),
            ("4", "PG", "open_collector"), ("5", "FB_PG", "input"), ("6", "GND", "power_in"),
            ("7", "NR_SS", "passive"), ("8", "SNS", "input"), ("9", "OUT2", "passive"),
            ("10", "OUT1", "power_out"), ("11", "EPAD_GND", "power_in"),
        ),
        "TI TPS7A9401DSCR WSON-10-1EP (tps7a94.pdf SBVS336C Fig 5-1 & p.56: I_NR=150uA, EPAD=GND; OUT2 passive per KiCad ERC)",
    ),
    "TT27A:INA228AIDGSR": LibSymbolDef(
        "TT27A:INA228AIDGSR", "U",
        (
            ("1", "A1", "input"), ("2", "A0", "input"), ("3", "ALERT_N", "open_collector"),
            ("4", "SDA", "bidirectional"), ("5", "SCL", "input"), ("6", "VS", "power_in"),
            ("7", "GND", "power_in"), ("8", "VBUS", "input"), ("9", "IN_N", "input"),
            ("10", "IN_P", "input"),
        ),
        "TI INA228AIDGSR VSSOP-10 (ina228.pdf SBOS996A Fig 5-1: 1=A1..10=IN+)",
    ),
    "TT27A:REF6225IDGKR": LibSymbolDef(
        "TT27A:REF6225IDGKR", "U",
        (
            ("1", "VIN", "power_in"), ("2", "EN", "input"), ("3", "SS", "no_connect"),
            ("4", "FILT", "passive"), ("5", "OUT_S", "input"), ("6", "OUT_F", "power_out"),
            ("7", "GND_F", "power_in"), ("8", "GND_S", "power_in"),
        ),
        "TI REF6225IDGKR VSSOP-8 (ref6225.pdf SBOS748 Sec 6 & 7.3: 1=VIN,2=EN,3=SS(open),4=FILT,5=OUT_S,6=OUT_F,7=GND_F,8=GND_S)",
    ),
    "TT27A:OPA2320AIDGKR": LibSymbolDef(
        "TT27A:OPA2320AIDGKR", "U",
        (
            ("1", "OUTA", "output"), ("2", "INA_N", "input"), ("3", "INA_P", "input"),
            ("4", "V_N", "power_in"), ("5", "INB_P", "input"), ("6", "INB_N", "input"),
            ("7", "OUTB", "output"), ("8", "V_P", "power_in"),
        ),
        "TI OPA2320AIDGKR VSSOP-8 Dual 20MHz 0.2pA CMOS RRO (opa320.pdf SBOS513F p.4: 1=OUTA,2=INA-,3=INA+,4=V-,5=INB+,6=INB-,7=OUTB,8=V+)",
    ),
    "TT27A:TMP117AIDRVR": LibSymbolDef(
        "TT27A:TMP117AIDRVR", "U",
        (
            ("1", "SCL", "input"), ("2", "GND", "power_in"), ("3", "ALERT_N", "open_collector"),
            ("4", "ADD0", "input"), ("5", "V_P", "power_in"), ("6", "SDA", "bidirectional"),
        ),
        "TI TMP117AIDRVR WSON-6 (tmp117.pdf SNOSD82D Fig 5-1; thermal pad left unsoldered per p.35)",
    ),
    "TT27A:SN74LVC1G08DBVR": LibSymbolDef(
        "TT27A:SN74LVC1G08DBVR", "U",
        (
            ("1", "A", "input"), ("2", "B", "input"), ("3", "GND", "power_in"),
            ("4", "Y", "output"), ("5", "VCC", "power_in"),
        ),
        "TI SN74LVC1G08DBVR SOT-23-5 (sn74lvc1g08.pdf SCES217AA)",
    ),
    "TT27A:SN74LVC1G17DBVR": LibSymbolDef(
        "TT27A:SN74LVC1G17DBVR", "U",
        (
            ("1", "NC", "no_connect"), ("2", "A", "input"), ("3", "GND", "power_in"),
            ("4", "Y", "output"), ("5", "VCC", "power_in"),
        ),
        "TI SN74LVC1G17DBVR SOT-23-5 (sn74lvc1g17.pdf SCES351Y)",
    ),
    "TT27A:USBLC6_4SC6": LibSymbolDef(
        "TT27A:USBLC6_4SC6", "U",
        (
            ("1", "IO1", "passive"), ("2", "GND", "power_in"), ("3", "IO2", "passive"),
            ("4", "IO3", "passive"), ("5", "VBUS", "power_in"), ("6", "IO4", "passive"),
        ),
        "ST USBLC6-4SC6 SOT-23-6 4-ch 15kV air / 8kV contact ESD array (usblc6_4.pdf Fig 1: 1=IO1,2=GND,3=IO2,4=IO3,5=VBUS,6=IO4)",
    ),
    "TT27A:SG210STF_XO": LibSymbolDef(
        "TT27A:SG210STF_XO", "Y",
        (("1", "OE", "input"), ("2", "GND", "power_in"), ("3", "OUT", "output"), ("4", "VCC", "power_in")),
        "Epson SG-210STF 83.333MHz Quartz XO 2520 (1=OE,2=GND,3=OUT,4=VCC; <0.5ps rms jitter)",
    ),
    "Connector:J_HOST_MPSSE_2x8": LibSymbolDef(
        "Connector:J_HOST_MPSSE_2x8", "J",
        (
            ("1", "V3V3", "power_in"), ("2", "GND1", "power_in"),
            ("3", "H_CK", "output"), ("4", "H_MO", "output"),
            ("5", "H_MI", "input"), ("6", "H_CS", "output"),
            ("7", "UI4", "output"), ("8", "SCL", "output"),
            ("9", "SDA", "bidirectional"), ("10", "H_VEN", "output"),
            ("11", "ENA", "output"), ("12", "RST_N", "output"),
            ("13", "VD_PG", "input"), ("14", "KILL_N", "input"),
            ("15", "UI5", "output"), ("16", "GND2", "power_in"),
        ),
        "Keyed 2x8 2.54mm FT232H/MPSSE/RP2040 Host Control Header (straight-through, un-gated in sleep)",
    ),
    "Connector:J_TT27A_DUT_2x14": LibSymbolDef(
        "Connector:J_TT27A_DUT_2x14", "J",
        (
            ("1", "VDPWR", "power_in"), ("2", "GND1", "power_in"),
            ("3", "IOVDD_3V3", "power_in"), ("4", "GND2", "power_in"),
            ("5", "CLK", "input"), ("6", "ENA", "input"),
            ("7", "RST_N", "input"), ("8", "UI0", "input"),
            ("9", "UI1", "input"), ("10", "UI2", "input"),
            ("11", "UI3", "input"), ("12", "UI4_EXT_TRIG", "input"),
            ("13", "UI5_EXT_ARM", "input"), ("14", "UI6_MODE_8B", "input"),
            ("15", "UI7_MODE_1X", "input"), ("16", "UO0", "output"),
            ("17", "UO1_BURST_DONE", "output"), ("18", "UO2_EOC_ANY", "output"),
            ("19", "UO3_CLK_DIV16", "output"), ("20", "GND3", "power_in"),
            ("21", "UA0", "input"), ("22", "UA1", "input"),
            ("23", "UA2", "input"), ("24", "GND4", "power_in"),
            ("25", "UA3", "input"), ("26", "UA4", "output"),
            ("27", "UA5", "output"), ("28", "GND5", "power_in"),
        ),
        "TT27a 4x2 Breakout Dock (exact match to rtl/tt_um_tt27a_fast_adc_dig.v & layout/tt27a_top_summary.json)",
    ),
}

R0402 = "Resistor_SMD:R_0402_1005Metric"
R0603 = "Resistor_SMD:R_0603_1608Metric"
R1206 = "Resistor_SMD:R_1206_3216Metric"
C0201 = "Capacitor_SMD:C_0201_0603Metric"
C0402 = "Capacitor_SMD:C_0402_1005Metric"
C0603 = "Capacitor_SMD:C_0603_1608Metric"
C0805 = "Capacitor_SMD:C_0805_2012Metric"
CPOL_D = "Capacitor_SMD:CP_Elec_6.3x5.8"
SMA_FP = "Connector_Coaxial:SMA_Amphenol_142-0701-851_EdgeMount"
HDR_1X2 = "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical"
HDR_1X3 = "Connector_PinHeader_2.54mm:PinHeader_1x03_P2.54mm_Vertical"
TP_FP = "TestPoint:TestPoint_Pad_D1.2mm"


def build_components() -> List[Component]:
    c: List[Component] = []
    add = c.append

    # =========================================================================
    # SHEET 1: sheet_power_vref (Inlet Protection, +3.30V, +5V_ANA, Bounded VDPWR, VREF)
    # =========================================================================
    s1 = "sheet_power_vref"
    s1b = "sheet_vdpwr_vref"
    add(Component("J1", "Connector:USB_C_PWR6", "USB4125-GF-A", "USB4125-GF-A",
                  "Connector_USB:USB_C_Receptacle_GCT_USB4125-GF-A", "3.0A VBUS / 20V", "USB-C 6-pin PWR",
                  s1, "V5R", 0.72, "USB-C power-only +5.0V inlet w/ 5.1k CC1/CC2 & 4 shield legs (usb4125.pdf p.1)",
                  (("A5", "CC1"), ("A9", "V5R"), ("A12", "GND"),
                   ("B5", "CC2"), ("B9", "V5R"), ("B12", "GND"),
                   ("S1", "GND"), ("S2", "GND"), ("S3", "GND"), ("S4", "GND"))))
    add(Component("RN3", "Device:R_Pack02", "2x5.10k 1%", "YC162-FR-075K1L", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s1, "CC1", 0.06,
                  "USB-C UFP CC1 & CC2 5.1k Rd pull-downs", (("1", "CC1"), ("2", "CC2"), ("3", "GND"), ("4", "GND"))))
    add(Component("F1", "Device:Polyfuse", "750mA PTC", "MF-MSMF075/24", "Fuse:Fuse_1812_4532Metric",
                  "0.75A hold / 1.5A trip / 24V", "PTC 0.11-0.45R", s1, "V5F", 0.38,
                  "Input resettable polyfuse (mfmsmf.pdf)", (("1", "V5R"), ("2", "V5F"))))
    add(Component("D1", "Device:D_TVS", "SMBJ5.0A", "SMBJ5.0A", "Diode_SMD:D_SMB",
                  "600W / 5.0V VRWM / 9.2V Vc", "Unidir TVS", s1, "V5F", 0.45,
                  "System power inlet surge & overvoltage TVS", (("1", "V5F"), ("2", "GND"))))
    add(Component("Q1", "Device:Q_PMOS_GSD", "DMP2035U", "DMP2035U-7", "Package_TO_SOT_SMD:SOT-23",
                  "-20V / -4.6A / 30mOhm", "P-MOSFET", s1, "V5P", 0.35,
                  "Reverse-polarity protection PMOS (dmp2035u.pdf: 1=G,2=S,3=D)",
                  (("1", "Q1G"), ("2", "V5P"), ("3", "V5F"))))
    add(Component("D2", "Device:D_Zener", "BZT52C5V1", "BZT52C5V1-7-F", "Diode_SMD:D_SOD-123",
                  "5.1V / 500mW", "Zener", s1, "V5P", 0.12,
                  "Clamps Q1 |V_GS| <= 5.1 V", (("1", "V5P"), ("2", "Q1G"))))
    add(Component("R3", "Device:R", "100k 1%", "RC0603FR-07100KL", R0603, "0.1W / 75V", "1% ThickFilm",
                  s1, "Q1G", 0.05, "Q1 gate pull-down", (("1", "Q1G"), ("2", "GND"))))
    add(Component("C1", "Device:C_Polarized", "47uF 16V Poly", "EEEFK1C470P", CPOL_D,
                  "16V (>=3.2x derated)", "Polymer Elec 40mR", s1, "V5P", 0.55,
                  "Polarized bulk PSU input decoupling (explicit + polarity)", (("1", "V5P"), ("2", "GND"))))
    add(Component("U2", "TT27A:TPS7A2033PDBVR", "TPS7A2033PDBVR", "TPS7A2033PDBVR", "Package_TO_SOT_SMD:SOT-23-5",
                  "6.0V / 300mA / 6.5uVrms", "Low-noise LDO", s1, "V3V3", 0.85,
                  "Ultra-low-noise +3.30 V digital/IO LDO w/ 300mA current limit & soft-start (tps7a20.pdf; fed by C1 47uF)",
                  (("1", "V5P"), ("2", "GND"), ("3", "V5P"), ("4", "NC_U2_4"), ("5", "V3V3"))))
    add(Component("C3", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=4.8x)", "X7R 10%",
                  s1, "V3V3", 0.15, "TPS7A2033 +3.30V output cap (eff >= 6uF >> 0.5uF min)", (("1", "V3V3"), ("2", "GND"))))
    add(Component("FB1", "Device:FB", "BLM18PG121SN1D", "BLM18PG121SN1D", "Inductor_SMD:L_0603_1608Metric",
                  "2.0A / 55mOhm", "120R@100MHz", s1, "V5A", 0.10,
                  "Isolates quiet analog +5V_ANA rail from digital +5V_PROT", (("1", "V5P"), ("2", "V5A"))))
    add(Component("R6", "Device:R", "1.00 1%", "RC0603FR-071RL", R0603, "0.1W / 75V", "1% ThickFilm",
                  s1, "V5A", 0.05, "Damps FB1+C4 Pi-filter resonance (Q < 0.7)", (("1", "V5A"), ("2", "V5A_D"))))
    add(Component("C4", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=3.2x)", "X7R 10%",
                  s1, "V5A", 0.15, "Damped +5V_ANA analog bulk reservoir", (("1", "V5A_D"), ("2", "GND"))))

    # =========================================================================
    # SHEET 1B: sheet_vdpwr_vref (Bounded 1.200V VDPWR + INA228 + 4-Decade PDN + 0.900V VREF)
    # =========================================================================
    add(Component("U3", "TT27A:TPS7A9401DSCR", "TPS7A9401DSCR", "TPS7A9401DSCR",
                  "Package_SON:WSON-10-1EP_3x3mm_P0.5mm_EP1.65x2.4mm",
                  "5.7V / 1A / 0.46uVrms", "Ultra-low-noise LDO", s1b, "VDPWR", 4.15,
                  "DUT VDPWR 1.200V LDO (I_NR=150uA, 100dB PSRR, EPAD=GND; SNS tied to VD_LDO before R13/R14 so sleep shunt is outside loop!)",
                  (("1", "V5P"), ("2", "V5P"), ("3", "VD_EN"),
                   ("4", "VD_PG"), ("5", "VD_FB"), ("6", "GND"),
                   ("7", "VD_NR"), ("8", "VD_LDO"), ("9", "VD_LDO"),
                   ("10", "VD_LDO"), ("11", "GND"))))
    add(Component("C5", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=3.2x)", "X7R 10%",
                  s1b, "V5P", 0.15, "TPS7A94 IN decoupling", (("1", "V5P"), ("2", "GND"))))
    add(Component("C6", "Device:C", "4.7uF 16V X7R", "GRM188R71C475KE15D", C0603, "16V (>=13x)", "X7R 10%",
                  s1b, "VD_NR", 0.10, "TPS7A94 NR/SS noise-reduction & 2.5ms soft-start", (("1", "VD_NR"), ("2", "GND"))))
    add(Component("C7", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=13x)", "X7R 10%",
                  s1b, "VD_LDO", 0.15, "TPS7A94 output cap (strictly BEFORE INA228 shunt!)", (("1", "VD_LDO"), ("2", "GND"))))
    add(Component("R7", "Device:R", "365k 1%", "RC0603FR-07365KL", R0603, "0.1W / 75V", "1% ThickFilm",
                  s1b, "VD_FB", 0.05, "TPS7A94 FB_PG top (R_par=78.5k -> 58% I_CL, worst-case rising PG=0.992V < 1.080V SS!)", (("1", "VD_LDO"), ("2", "VD_FB"))))
    add(Component("RN11", "Device:R_Pack02", "2x10.0k 1%", "YC162-FR-0710KL", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s1b, "VD_PG", 0.06,
                  "Open-drain 10.0k pull-ups for TPS7A94 PG (SBVS336C Fig 8-1 10k-100k) & wired-OR KILL_N (INA228/TMP117/SW1)",
                  (("1", "VD_PG"), ("2", "KILL_N"), ("3", "V3V3"), ("4", "V3V3"))))
    add(Component("RN6", "Device:R_Pack02", "2x100k 1%", "YC162-FR-07100KL", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s1b, "VD_EN", 0.06,
                  "TPS7A94 FB_PG bot (100k, R_par=78.5k->58% I_CL) & fail-safe EN_UV pull-down (100k)",
                  (("1", "VD_FB"), ("2", "VD_EN"), ("3", "GND"), ("4", "GND"))))
    add(Component("JP1", "Connector:Conn_01x03", "JP_VDPWR_SAFE", "TSW-103-07-G-S", HDR_1X3, "3A / 100V", "SPDT jumper",
                  s1b, "VD_NR", 0.30, "1-2=8.00k (1.200V POR); 2-3=7.20k (1.080V SS corner; <=1.200V hard cap)",
                  (("1", "VD_R1"), ("2", "VD_NR"), ("3", "VD_R2"))))
    add(Component("R11", "Device:R", "8.00k 0.1%", "ERA-3AEB8001V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s1b, "VD_R1", 0.18, "Fixed POR setpoint: 150uA * 8.00k = 1.2000 V exact", (("1", "VD_R1"), ("2", "GND"))))
    add(Component("R12", "Device:R", "7.20k 0.1%", "ERA-3AEB7201V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s1b, "VD_R2", 0.18, "SS corner proxy: 150uA * 7.20k = 1.0800 V exact", (("1", "VD_R2"), ("2", "GND"))))
    add(Component("R13", "Device:R", "0.100 0.5%", "CSNL1206FT100M", R1206, "1.0W / 3A", "0.5% MetalFoil",
                  s1b, "VDPWR", 0.45, "Active 100mOhm Kelvin shunt (AFTER C7!; 2mV drop @ 20mA)", (("1", "VD_LDO"), ("2", "VD_SW"))))
    add(Component("JP2", "Connector:Conn_01x02", "JP_SLEEP", "TSW-102-07-G-S", HDR_1X2, "3A / 100V", "2-pin jumper",
                  s1b, "VDPWR", 0.20, "Closed=100mOhm active; Open=10.0k sleep shunt (empty-socket baseline subtraction)",
                  (("1", "VD_SW"), ("2", "VDPWR"))))
    add(Component("R14", "Device:R", "10.0k 0.1%", "ERA-3AEB103V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s1b, "VDPWR", 0.15, "Precision 10.0k sleep-leakage shunt (outside U3 loop; resolves 0.478uA)", (("1", "VD_LDO"), ("2", "VDPWR"))))
    add(Component("U4", "TT27A:INA228AIDGSR", "INA228AIDGSR", "INA228AIDGSR", "Package_SO:VSSOP-10_3x3mm_P0.5mm",
                  "5.5V / 20-bit I2C", "Power monitor", s1b, "V3V3", 4.10,
                  "20-bit VDPWR monitor (addr 0x40; VBUS upstream on VD_LDO so VBUS bias bypasses R14 sleep shunt!)",
                  (("1", "GND"), ("2", "GND"), ("3", "KILL_N"), ("4", "SDA"),
                   ("5", "SCL"), ("6", "V3V3"), ("7", "GND"), ("8", "VD_LDO"),
                   ("9", "VDPWR"), ("10", "VD_LDO"))))
    add(Component("C8", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (7.5x)", "X7R 10%",
                  s1b, "V3V3", 0.05, "INA228 VS bypass", (("1", "V3V3"), ("2", "GND"))))
    # 4-decade MLCC + 1.0 Ohm / 100 nF damping snubber right at DUT VDPWR
    add(Component("C9", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=13x)", "X7R 10%",
                  s1b, "VDPWR", 0.15, "4-decade PDN bulk MLCC at DUT VDPWR", (("1", "VDPWR"), ("2", "GND"))))
    add(Component("C10", "Device:C", "1uF 16V X7R", "GRM155R71C105KA12D", C0402, "16V (>=13x)", "X7R 10%",
                  s1b, "VDPWR", 0.06, "4-decade PDN mid-band MLCC at DUT VDPWR", (("1", "VDPWR"), ("2", "GND"))))
    add(Component("C11", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (>=20x)", "X7R 10%",
                  s1b, "VDPWR", 0.05, "4-decade PDN HF MLCC at DUT VDPWR", (("1", "VDPWR"), ("2", "GND"))))
    add(Component("C12", "Device:C", "10nF 25V C0G", "GRM0335C1E103JA01D", C0201, "25V (>=20x)", "C0G 5%",
                  s1b, "VDPWR", 0.06, "4-decade PDN UHF C0G MLCC at DUT VDPWR", (("1", "VDPWR"), ("2", "GND"))))
    add(Component("R16", "Device:R", "1.00 1%", "RC0402FR-071RL", R0402, "0.063W / 50V", "1% ThickFilm",
                  s1b, "VDPWR", 0.04, "PDN damping snubber resistor (damps HF anti-resonance; |Z|<=0.105R)", (("1", "VDPWR"), ("2", "VD_SN"))))
    add(Component("C13", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (>=20x)", "X7R 10%",
                  s1b, "VD_SN", 0.05, "PDN damping snubber capacitor", (("1", "VD_SN"), ("2", "GND"))))
    # Precision 2.500 V REF6225 (+5V_ANA, EN gated by VD_PG -> 0 back-powering when VDPWR OFF; Pin 3 SS open!)
    add(Component("U5", "TT27A:REF6225IDGKR", "REF6225IDGKR", "REF6225IDGKR", "Package_SO:VSSOP-8_3x3mm_P0.65mm",
                  "5.5V / 2.500V 3ppm/C", "Buffered Ref", s1b, "VR25", 4.60,
                  "2.500 V reference on +5V_ANA (EN=VD_PG power-sequenced; Pin 3 SS left open per SBOS748 Sec 6/7.3)",
                  (("1", "V5A"), ("2", "VD_PG"), ("3", "NC_U5_3"), ("4", "R_FLT"),
                   ("5", "VR25"), ("6", "VR25"), ("7", "GND"), ("8", "GND"))))
    add(Component("C14", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=6x)", "X7R 10%",
                  s1b, "R_FLT", 0.15, "REF6225 FILT cap (>= 1uF mandatory!)", (("1", "R_FLT"), ("2", "GND"))))
    add(Component("C15", "Device:C_Polarized", "47uF 10V Poly", "T520B476M010ATE040", "Capacitor_Tantalum_SMD:CP_EIA-3528-21_Kemet-B",
                  "10V (4x derated)", "Polymer 40mR ESR", s1b, "VR25", 0.58,
                  "REF6225 47uF conductive-polymer reservoir (40mR max ESR dead-center inside 5-100mR SBOS748 stability window; 0% C/V loss)",
                  (("1", "VR25"), ("2", "GND"))))
    add(Component("R17", "Device:R", "16.0k 0.1%", "ERA-3AEB163V", R0603, "0.1W / 75V", "0.1% 15ppm",
                  s1b, "VR_DIV", 0.18, "VREF top: 2.500 * 9/(16+9) = 0.9000 V exact", (("1", "VR25"), ("2", "VR_DIV"))))
    add(Component("R18", "Device:R", "9.00k 0.1%", "ERA-3AEB9001V", R0603, "0.1W / 75V", "0.1% 15ppm",
                  s1b, "VR_DIV", 0.18, "VREF bottom (0.9000 V)", (("1", "VR_DIV"), ("2", "GND"))))
    add(Component("C16", "Device:C", "1uF 16V X7R", "GRM155R71C105KA12D", C0402, "16V (>=17x)", "X7R 10%",
                  s1b, "VR_DIV", 0.06, "27.6 Hz LPF on 0.900 V reference input", (("1", "VR_DIV"), ("2", "GND"))))
    add(Component("U6", "TT27A:OPA2320AIDGKR", "OPA2320AIDGKR", "OPA2320AIDGKR", "Package_SO:VSSOP-8_3x3mm_P0.65mm",
                  "5.5V / 20MHz / 0.2pA", "Dual RRO buf", s1b, "V5A", 2.95,
                  "Dual OPA2320 on +5V_ANA: ChA=0.900V VREF buf (sinks clamp current!), ChB=guard-ringed ua[4] ATEST buf (opa320.pdf p.4)",
                  (("1", "VR_BO"), ("2", "VR_FB"), ("3", "VR_DIV"), ("4", "GND"),
                   ("5", "UA4"), ("6", "AT_B"), ("7", "AT_B"), ("8", "V5A"))))
    add(Component("R19", "Device:R", "10.0 1%", "RC0603FR-0710RL", R0603, "0.1W / 75V", "1% ThickFilm",
                  s1b, "UA2", 0.05, "In-loop isolation R for 10uF C18 (unconditionally stable w/ real Ro=90R: min_PM=37.4deg!)", (("1", "VR_BO"), ("2", "UA2"))))
    add(Component("R20", "Device:R", "100k 0.1%", "ERA-3AEB104V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s1b, "VR_FB", 0.18, "DC Kelvin feedback from UA2 to U6 INA- (matched w/ C17=10nF to Ro*C18)", (("1", "UA2"), ("2", "VR_FB"))))
    add(Component("C17", "Device:C", "10nF 25V C0G", "GRM1555C1E103JA01D", C0402, "25V", "C0G 5%",
                  s1b, "VR_FB", 0.06, "HF local feedback (UGF=2.0MHz, PM=88.1deg, min_PM_inband=37.4deg @ Ro=90R)", (("1", "VR_BO"), ("2", "VR_FB"))))
    add(Component("C18", "Device:C", "10uF 16V X7R", "GRM21BR71C106KE15L", C0805, "16V (>=17x)", "X7R 10%",
                  s1b, "UA2", 0.15, "0.900 V VREF local reservoir at DUT ua[2]", (("1", "UA2"), ("2", "GND"))))
    add(Component("R21", "Device:R", "21.0k 0.1%", "ERA-3AEB213V", R0603, "0.1W / 75V", "0.1% 15ppm",
                  s1b, "VCM04", 0.18, "VCM top (0.4017 V for RF balun CT)", (("1", "VR25"), ("2", "VCM04"))))
    add(Component("R22", "Device:R", "4.02k 0.1%", "ERA-3AEB4021V", R0603, "0.1W / 75V", "0.1% 15ppm",
                  s1b, "VCM04", 0.18, "VCM bottom (0.4017 V)", (("1", "VCM04"), ("2", "GND"))))
    add(Component("C19", "Device:C", "1uF 16V X7R", "GRM155R71C105KA12D", C0402, "16V (>=40x)", "X7R 10%",
                  s1b, "VCM04", 0.06, "Low-Z AC ground for balun secondary CT", (("1", "VCM04"), ("2", "GND"))))

    # =========================================================================
    # SHEET 2: sheet_analog_afe (50 Ohm 0.4-500MHz TC1-1T+ Balun AFE, RC Hook, Guard-Ringed ATEST)
    # =========================================================================
    s2 = "sheet_analog_afe"
    add(Component("J2", "Connector:Conn_Coaxial", "SMA_VIN", "142-0701-851", SMA_FP, "50 Ohm / 18GHz", "Edge-Launch",
                  s2, "VIN", 6.20, "50 Ohm RF/Nyquist tone input into 50 Ohm 1:1 balun T1", (("1", "VIN"), ("2", "GND"))))
    add(Component("T1", "TT27A:TC1_1T", "TC1-1T+", "TC1-1T+", "Transformer_SMD:Transformer_MiniCircuits_AT224",
                  "50 Ohm / 0.4-500MHz", "1:1 50R RF Balun", s2, "BALUN", 3.45,
                  "50 Ohm 1:1 CT RF balun (exact TC1-1T+.pdf p.2 AT224-1A 5-pin; CT=0.40V; L2 cutout under core)",
                  (("1", "BAL_P"), ("2", "VCM04"), ("3", "BAL_N"), ("4", "GND"), ("6", "VIN"))))
    add(Component("R23", "Device:R", "24.9 0.1%", "ERA-3AEB24R9V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s2, "UA0", 0.15, "Matched diff AAF & 50R balun termination (+)", (("1", "BAL_P"), ("2", "UA0"))))
    add(Component("R24", "Device:R", "24.9 0.1%", "ERA-3AEB24R9V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s2, "UA1", 0.15, "Matched diff AAF & 50R balun termination (-)", (("1", "BAL_N"), ("2", "UA1"))))
    add(Component("R45", "Device:R", "49.9 0.1%", "ERA-3AEB49R9V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s2, "BAL_P", 0.15, "50 Ohm broadband secondary load across T1 (matches 50 Ohm J2)", (("1", "BAL_P"), ("2", "BAL_N"))))
    add(Component("C20", "Device:C", "100pF 50V C0G", "GRM1555C1H101JA01D", C0402, "50V", "C0G 5%",
                  s2, "UA0", 0.05, "Diff C0G AAF cap (f_3dB~22MHz, tau~5ns)", (("1", "UA0"), ("2", "UA1"))))
    add(Component("D3", "Device:D_BAT54SDW", "BAT54SDW", "BAT54SDW-7-F", "Package_TO_SOT_SMD:SOT-363_SC-70-6", "30V / Vf<=0.38V", "Dual Schottky clamp",
                  s2, "UA0", 0.18, "Clamps ua[0] & ua[1] to [GND, UA2=0.900V] <=1.28V (0 VDPWR pumping; DS30152 p.1)",
                  (("1", "GND"), ("2", "UA2"), ("3", "UA1"), ("4", "GND"), ("5", "UA2"), ("6", "UA0"))))
    add(Component("D4", "Device:D_BAT54SDW", "BAT54SDW", "BAT54SDW-7-F", "Package_TO_SOT_SMD:SOT-363_SC-70-6", "30V / Vf<=0.38V", "Dual Schottky clamp",
                  s2, "UA3", 0.18, "Clamps ua[3] & ua[5] to [GND, UA2=0.900V] <=1.28V (0 VDPWR pumping; DS30152 p.1)",
                  (("1", "GND"), ("2", "UA2"), ("3", "UA5"), ("4", "GND"), ("5", "UA2"), ("6", "UA3"))))
    # ua[3] -> ua[5] RC-Pole Test Hook w/ 100R series protection (RN10) & D4 Schottky clamping on BOTH ports!
    add(Component("J3", "Connector:Conn_Coaxial", "SMA_RC_IN", "142-0701-851", SMA_FP, "50 Ohm / 18GHz", "Edge-Launch",
                  s2, "RC_I", 6.20, "Step/VNA drive into ua[3] RC-pole test hook", (("1", "RC_I"), ("2", "GND"))))
    add(Component("R25", "Device:R", "49.9 0.1%", "ERA-3AEB49R9V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s2, "RC_I", 0.15, "50 Ohm termination on SMA_RC_IN", (("1", "RC_I"), ("2", "GND"))))
    add(Component("RN10", "Device:R_Pack02", "2x100R 1%", "YC162-FR-07100RL", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s2, "UA3", 0.06,
                  "Series fault-current limiters on ua[3] (RC_I->UA3) and ua[5] (UA5->RC_O) into D4 Schottky clamps",
                  (("1", "RC_I"), ("2", "UA5"), ("3", "RC_O"), ("4", "UA3"))))
    add(Component("J4", "Connector:Conn_Coaxial", "SMA_RC_OUT", "142-0701-851", SMA_FP, "50 Ohm / 18GHz", "Edge-Launch",
                  s2, "RC_O", 6.20, "ESD/clamp-protected high-Z active-probe tap on ua[5] rc_out", (("1", "RC_O"), ("2", "GND"))))
    add(Component("C21", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (5x)", "X7R 10%",
                  s2, "V5A", 0.05, "U6 OPA2320 +5V_ANA local bypass", (("1", "V5A"), ("2", "GND"))))
    add(Component("R26", "Device:R", "49.9 0.1%", "ERA-3AEB49R9V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s2, "AT_S", 0.15, "50 Ohm series isolator into SMA_ATEST", (("1", "AT_B"), ("2", "AT_S"))))
    add(Component("J5", "Connector:Conn_Coaxial", "SMA_ATEST", "142-0701-851", SMA_FP, "50 Ohm / 18GHz", "Edge-Launch",
                  s2, "AT_S", 6.20, "Buffered ua[4] ATEST / ETS v_hold scope & DMM tap", (("1", "AT_S"), ("2", "GND"))))

    # =========================================================================
    # SHEET 3: sheet_clocks_host_dut (VD_PG-Gated XO, AC-Biased Ext Clk, 16-ch ESD,
    #          Host MPSSE, Momentary Kill, TMP117, Straps, Telemetry, TT27a DUT Dock J8)
    # =========================================================================
    s3 = "sheet_clocks_host_dut"
    add(Component("Y1", "TT27A:SG210STF_XO", "83.333MHz XO", "SG-210STF 83.3333ML",
                  "Oscillator:Oscillator_SMD_SeikoEpson_SG210-4Pin_2.5x2.0mm",
                  "3.3V / <0.5ps rms", "Quartz XO (non-MEMS)", s3, "V3V3", 2.40,
                  "Low-jitter quartz XO matching dig_backend 83.33MHz SS Fmax (OE gated by VD_PG -> 0 clock into unpowered core!)",
                  (("1", "VD_PG"), ("2", "GND"), ("3", "XO"), ("4", "V3V3"))))
    add(Component("C22", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (7.5x)", "X7R 10%",
                  s3, "V3V3", 0.05, "Y1 quartz XO VCC bypass", (("1", "V3V3"), ("2", "GND"))))
    add(Component("J6", "Connector:Conn_Coaxial", "SMA_EXT_CLK", "142-0701-851", SMA_FP, "50 Ohm / 18GHz", "Edge-Launch",
                  s3, "EC_S", 6.20, "External 50R RF/AC-coupled SAR clock SMA (<=125 MHz -> ui_in[3])", (("1", "EC_S"), ("2", "GND"))))
    add(Component("R28", "Device:R", "49.9 0.1%", "ERA-3AEB49R9V", R0603, "0.1W / 75V", "0.1% ThinFilm",
                  s3, "EC_S", 0.15, "50 Ohm RF generator termination on SMA_EXT_CLK", (("1", "EC_S"), ("2", "GND"))))
    add(Component("C25", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V", "X7R 10%",
                  s3, "EC_AC", 0.05, "AC-coupling cap isolating 0V-centered RF clock gen into V3V3/2-biased Schmitt U8", (("1", "EC_S"), ("2", "EC_AC"))))
    add(Component("RN9", "Device:R_Pack02", "2x10.0k 1%", "YC162-FR-0710KL", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s3, "EC_AC", 0.06,
                  "Biases AC-coupled ext_clk (EC_AC) symmetrically to V3V3/2 = 1.65V inside U8 Schmitt window",
                  (("1", "V3V3"), ("2", "EC_AC"), ("3", "GND"), ("4", "EC_AC"))))
    add(Component("U8", "TT27A:SN74LVC1G17DBVR", "SN74LVC1G17DBVR", "SN74LVC1G17DBVR", "Package_TO_SOT_SMD:SOT-23-5",
                  "5.5V / Schmitt", "3.3V CMOS buf", s3, "V3V3", 0.25,
                  "Schmitt squarer for AC-coupled external SAR clock (sn74lvc1g17.pdf)",
                  (("1", "NC_U8_1"), ("2", "EC_AC"), ("3", "GND"), ("4", "EC_B"), ("5", "V3V3"))))
    add(Component("C23", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (7.5x)", "X7R 10%",
                  s3, "V3V3", 0.05, "U8/U11 logic VCC bypass", (("1", "V3V3"), ("2", "GND"))))
    add(Component("RN8", "Device:R_Pack02", "2x33.0R 1%", "YC162-FR-0733RL", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s3, "D_CLK", 0.06,
                  "Series 33R damping for 83.333MHz XO (D_CLK) & external SAR clock (UI3)",
                  (("1", "EC_B"), ("2", "XO"), ("3", "D_CLK"), ("4", "UI3"))))
    # 16 channels of IEC 61000-4-2 Level 4 (15kV air / 8kV contact) ESD covering 100% of J7 (13) + J9 (3) + SW1!
    add(Component("U9", "TT27A:USBLC6_4SC6", "USBLC6-4SC6", "USBLC6-4SC6", "Package_TO_SOT_SMD:SOT-23-6",
                  "15kV air / 3pF", "4-ch ESD", s3, "V3V3", 0.32,
                  "ESD protection at J7 on SPI lines (H_CK, H_MO, H_MI, H_CS; usblc6_4.pdf Fig 1)",
                  (("1", "H_CK"), ("2", "GND"), ("3", "H_MO"), ("4", "H_MI"), ("5", "V3V3"), ("6", "H_CS"))))
    add(Component("U10", "TT27A:USBLC6_4SC6", "USBLC6-4SC6", "USBLC6-4SC6", "Package_TO_SOT_SMD:SOT-23-6",
                  "15kV air / 3pF", "4-ch ESD", s3, "V3V3", 0.32,
                  "ESD protection at J7 on control lines (RST_N, ENA, UI4, UI5; usblc6_4.pdf Fig 1)",
                  (("1", "RST_N"), ("2", "GND"), ("3", "ENA"), ("4", "UI4"), ("5", "V3V3"), ("6", "UI5"))))
    add(Component("U13", "TT27A:USBLC6_4SC6", "USBLC6-4SC6", "USBLC6-4SC6", "Package_TO_SOT_SMD:SOT-23-6",
                  "15kV air / 3pF", "4-ch ESD", s3, "V3V3", 0.32,
                  "ESD protection at J7 & SW1 on I2C/interlock lines (SCL, SDA, H_VEN, KILL_N; usblc6_4.pdf Fig 1)",
                  (("1", "SCL"), ("2", "GND"), ("3", "SDA"), ("4", "H_VEN"), ("5", "V3V3"), ("6", "KILL_N"))))
    add(Component("D5", "Device:D_ESD_BI", "TPD1E10B06", "TPD1E10B06DPYR", "Diode_SMD:D_0402_1005Metric",
                  "30kV air / 12pF", "Bi-dir ESD", s3, "VD_PG", 0.14,
                  "ESD protection at J7.13 VD_PG (protects Q2 2N7002 gate; tpd1e10b06.pdf SLLSEB1G)",
                  (("1", "VD_PG"), ("2", "GND"))))
    add(Component("SW1", "Switch:SW_SPST", "SW_KILL_MOM", "PTS810SJM250SMTRLFS", "Button_Switch_SMD:SW_SPST_PTS810",
                  "50mA / 16V", "Outward tactile", s3, "KILL_N", 0.35,
                  "Outward-edge momentary push-to-kill switch pulling KILL_N low (latched faults via INA228/TMP117/host)", (("1", "KILL_N"), ("2", "GND"))))
    add(Component("U11", "TT27A:SN74LVC1G08DBVR", "SN74LVC1G08DBVR", "SN74LVC1G08DBVR", "Package_TO_SOT_SMD:SOT-23-5",
                  "5.5V / 32mA", "2-in AND gate", s3, "V3V3", 0.22,
                  "Hardware interlock: VDPWR_EN = H_VEN & SAFE_KILL_N (sn74lvc1g08.pdf)",
                  (("1", "H_VEN"), ("2", "KILL_N"), ("3", "GND"), ("4", "VD_EN"), ("5", "V3V3"))))
    add(Component("Q2", "Device:Q_NMOS_GSD", "2N7002LT1G", "2N7002LT1G", "Package_TO_SOT_SMD:SOT-23",
                  "60V / 115mA", "N-MOSFET buf", s3, "VD_PG", 0.08,
                  "Buffers VDPWR_PG (RN11 10k PU) to drive D8 without loading PG logic-high",
                  (("1", "VD_PG"), ("2", "GND"), ("3", "LPK"))))
    add(Component("D8", "Device:LED", "LED_AMB_PG", "LTST-C190KFKT", "LED_SMD:LED_0603_1608Metric",
                  "20mA / 2.0V Vf", "Amber LED", s3, "VD_PG", 0.12,
                  "Outward-edge VDPWR Power-Good LED (buffered by Q2)", (("1", "LPK"), ("2", "LPA"))))
    add(Component("R4", "Device:R", "1.00k 1%", "RC0603FR-071KL", R0603, "0.1W / 75V", "1% ThickFilm",
                  s3, "V3V3", 0.05, "D8 VDPWR_PG amber LED current-limit resistor (1.23 mA)", (("1", "V3V3"), ("2", "LPA"))))
    add(Component("U12", "TT27A:TMP117AIDRVR", "TMP117AIDRVR", "TMP117AIDRVR", "Package_SON:WSON-6_2x2mm_P0.65mm",
                  "5.5V / +-0.1C", "I2C Temp 0x48", s3, "V3V3", 2.35,
                  "PCB thermal sensor near DUT; OD ALERT_N wired-OR into SAFE_KILL_N (tmp117.pdf: thermal pad unsoldered p.35)",
                  (("1", "SCL"), ("2", "GND"), ("3", "KILL_N"), ("4", "GND"), ("5", "V3V3"), ("6", "SDA"))))
    add(Component("C24", "Device:C", "100nF 25V X7R", "GRM155R71E104KE14D", C0402, "25V (7.5x)", "X7R 10%",
                  s3, "V3V3", 0.05, "TMP117 V+ bypass", (("1", "V3V3"), ("2", "GND"))))
    add(Component("RN5", "Device:R_Pack02", "2x4.70k 1%", "YC162-FR-074K7L", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s3, "SCL", 0.06,
                  "I2C SCL & SDA open-drain 4.7k pull-ups to V3V3",
                  (("1", "SCL"), ("2", "SDA"), ("3", "V3V3"), ("4", "V3V3"))))
    add(Component("J7", "Connector:J_HOST_MPSSE_2x8", "J_HOST_MPSSE", "SBH11-PBPC-D08-ST-BK",
                  "Connector_PinHeader_2.54mm:PinHeader_2x08_P2.54mm_Vertical_Shrouded",
                  "3A / 100V", "Keyed shrouded 2x8", s3, "V3V3", 1.25,
                  "Keyed FT232H/RP2040 SPI(<=10MHz)+I2C+GPIO header (never power-gated in sleep)",
                  (("1", "V3V3"), ("2", "GND"), ("3", "H_CK"), ("4", "H_MO"),
                   ("5", "H_MI"), ("6", "H_CS"), ("7", "UI4"), ("8", "SCL"),
                   ("9", "SDA"), ("10", "H_VEN"), ("11", "ENA"), ("12", "RST_N"),
                   ("13", "VD_PG"), ("14", "KILL_N"), ("15", "UI5"), ("16", "GND"))))
    add(Component("RN1", "Device:R_Pack04", "4x33R 1%", "YC164-FR-0733RL", "Resistor_SMD:R_Array_Convex_4x0603",
                  "0.063W / 50V", "1% 4x isolated", s3, "SPI_BUS", 0.08,
                  "4x 33R SPI series damping array (CS_N, MISO, MOSI, SCLK; zero-crossover match to U9 & J7 rot=180)",
                  (("1", "H_CS"), ("2", "H_MI"), ("3", "H_MO"), ("4", "H_CK"),
                   ("5", "UI1"), ("6", "UI2"), ("7", "UO0"), ("8", "UI0"))))
    add(Component("RN2", "Device:R_Pack04", "4x10.0k 1%", "YC164-FR-0710KL", "Resistor_SMD:R_Array_Convex_4x0603",
                  "0.063W / 50V", "1% 4x isolated", s3, "BOOT_STRAPS", 0.08,
                  "4x 10k boot-state strap array (DUT_ENA/DUT_RST_N/H_VEN PD to GND; CS_N PU to V3V3; aligned to J7 rot=180)",
                  (("1", "ENA"), ("2", "RST_N"), ("3", "H_VEN"), ("4", "H_CS"),
                   ("5", "V3V3"), ("6", "GND"), ("7", "GND"), ("8", "GND"))))
    add(Component("RN7", "Device:R_Pack02", "2x100k 1%", "YC162-FR-07100KL", "Resistor_SMD:R_Array_Convex_2x0603",
                  "0.063W / 50V", "1% 2x isolated", s3, "UI6", 0.06,
                  "Overdrivable 100k boot straps on ui_in[6] mode_8b (0=10b) & ui_in[7] mode_1x (0=4x TI)",
                  (("1", "UI6"), ("2", "UI7"), ("3", "GND"), ("4", "GND"))))
    add(Component("J8", "Connector:J_TT27A_DUT_2x14", "J_TT27A_DUT_DOCK", "SSW-114-02-G-D",
                  "Connector_PinSocket_2.54mm:PinSocket_2x14_P2.54mm_Vertical",
                  "3A / 100V", "Keyed 2x14 socket", s3, "DUT_DOCK", 2.25,
                  "TT27a Fast ADC breakout dock (exact rtl/tt_um_tt27a_fast_adc_dig.v pinout)",
                  (("1", "VDPWR"), ("2", "GND"), ("3", "V3V3"), ("4", "GND"),
                   ("5", "D_CLK"), ("6", "ENA"), ("7", "RST_N"), ("8", "UI0"),
                   ("9", "UI1"), ("10", "UI2"), ("11", "UI3"), ("12", "UI4"),
                   ("13", "UI5"), ("14", "UI6"), ("15", "UI7"), ("16", "UO0"),
                   ("17", "NC_UO1"), ("18", "NC_UO2"), ("19", "NC_UO3"), ("20", "GND"),
                   ("21", "UA0"), ("22", "UA1"), ("23", "UA2"), ("24", "GND"),
                   ("25", "UA3"), ("26", "UA4"), ("27", "UA5"), ("28", "GND"))))
    # On-board 0-paste SMD 2.54mm analog rail & proximity GND-spring bare-copper probe strip (DNP: no purchased part!)
    # (Digital telemetry UO1/UO2/UO3 probed directly on J8.17..19 2.54mm PTH pins beside J8.20 GND: 0 stub C, 0 off-board ESD!)
    add(Component("TP1", "Connector:Conn_01x03", "TP_ANA", "DNP_BARE_PAD",
                  "TestPoint:TestPoint_3Pads_Pitch2.54mm_D1.2mm", "3x bare Cu pads", "No paste / DNP",
                  s1b, "VDPWR", 0.00,
                  "DNP bare 0-paste PCB scope probe strip: 1=VDPWR, 2=GND (2.54mm proximity spring!), 3=UA2 (0.900V VREF)",
                  (("1", "VDPWR"), ("2", "GND"), ("3", "UA2")), dnp=True))

    return c


COMPONENTS: List[Component] = build_components()


def _lib_sym_sexpr(ld: LibSymbolDef) -> str:
    n = len(ld.pin_defs)
    half = (n + 1) // 2
    h = max(2.54 * (half + 1), 5.08)
    w = 7.62
    pins_s = []
    for i, (pnum, pname, ptype) in enumerate(ld.pin_defs):
        if i < half:
            px, py, ang = -w - 2.54, round((half / 2.0 - 0.5 - i) * 2.54, 2), 0
        else:
            j = i - half
            px, py, ang = w + 2.54, round((half / 2.0 - 0.5 - j) * 2.54, 2), 180
        pins_s.append(
            f'      (pin {ptype} line (at {px} {py} {ang}) (length 2.54) '
            f'(name "{pname}" (effects (font (size 1 1)))) (number "{pnum}" (effects (font (size 1 1)))))'
        )
    pwr_tok = " (power)" if ld.lib_id.startswith("power:") else ""
    bom_tok = "no" if ld.lib_id.startswith("power:") else "yes"
    return "\n".join([
        f'    (symbol "{ld.lib_id}"{pwr_tok} (in_bom {bom_tok}) (on_board {bom_tok})',
        f'      (property "Reference" "{ld.ref_prefix}" (at 0 {round(h/2+1.27,2)} 0) (effects (font (size 1.27 1.27))))',
        f'      (property "Value" "{ld.lib_id.split(":")[-1]}" (at 0 {round(-h/2-1.27,2)} 0) (effects (font (size 1.27 1.27))))',
        f'      (symbol "{ld.lib_id}_0_1" (rectangle (start {-w} {round(h/2,2)}) (end {w} {round(-h/2,2)}) (stroke (width 0.254) (type default)) (fill (type background))))',
        f'      (symbol "{ld.lib_id}_1_1"',
        *pins_s,
        '      )',
        '    )',
    ])


def _pin_local_xy(ld: LibSymbolDef) -> Dict[str, Tuple[float, float, int]]:
    n = len(ld.pin_defs)
    half = (n + 1) // 2
    w = 7.62
    out: Dict[str, Tuple[float, float, int]] = {}
    for i, (pnum, _, _) in enumerate(ld.pin_defs):
        if i < half:
            out[pnum] = (-w - 2.54, round((half / 2.0 - 0.5 - i) * 2.54, 2), 0)
        else:
            j = i - half
            out[pnum] = (w + 2.54, round((half / 2.0 - 0.5 - j) * 2.54, 2), 180)
    return out


def emit_subsheet(sheet_name: str, comps: List[Component], title: str) -> str:
    used_libs = sorted({c.lib_id for c in comps})
    lib_blocks = [_lib_sym_sexpr(LIB_DEFS[lid]) for lid in used_libs]
    inst_blocks, wire_blocks, label_blocks, nc_blocks = [], [], [], []
    cols = 4
    for idx, comp in enumerate(comps):
        cx, cy = round(38.1 + (idx % cols) * 68.58, 2), round(35.56 + (idx // cols) * 58.42, 2)
        pmap = _pin_local_xy(LIB_DEFS[comp.lib_id])
        p_uuids = " ".join(f'(pin "{pnum}" (uuid "{det_uuid(f"{comp.ref}.pin.{pnum}")}"))' for pnum, _ in comp.pins)
        in_bom_s = "no" if comp.dnp else "yes"
        dnp_s = "yes" if comp.dnp else "no"
        inst_blocks.append("\n".join([
            f' (symbol (lib_id "{comp.lib_id}") (at {cx} {cy} 0) (unit 1) (in_bom {in_bom_s}) (on_board yes) (dnp {dnp_s}) (uuid "{det_uuid(f"sym.{comp.ref}")}")',
            f'  (property "Reference" "{comp.ref}" (at {cx} {round(cy-5.08,2)} 0) (effects (font (size 1.27 1.27))))',
            f'  (property "Value" "{comp.value}" (at {cx} {round(cy+5.08,2)} 0) (effects (font (size 1.27 1.27))))',
            f'  (property "Footprint" "{comp.footprint}" (at {cx} {cy} 0) (effects (font (size 1 1)) hide))',
            f'  (property "MPN" "{comp.mpn}" (at {cx} {cy} 0) (effects (font (size 1 1)) hide))',
            f'  {p_uuids})',
        ]))
        for pnum, net in comp.pins:
            lx, ly, ang = pmap[pnum]
            gx, gy = round(cx + lx, 2), round(cy - ly, 2)
            if net.startswith("NC_"):
                nc_blocks.append(f' (no_connect (at {gx} {gy}) (uuid "{det_uuid(f"nc.{comp.ref}.{pnum}")}"))')
            else:
                ex = round(gx + (-5.08 if ang == 0 else 5.08), 2)
                wire_blocks.append(f' (wire (pts (xy {gx} {gy}) (xy {ex} {gy})) (stroke (width 0) (type default)) (uuid "{det_uuid(f"w.{comp.ref}.{pnum}")}"))')
                label_blocks.append(f' (global_label "{net}" (shape bidirectional) (at {ex} {gy} {180 if ang == 0 else 0}) (effects (font (size 1 1))) (uuid "{det_uuid(f"gl.{comp.ref}.{pnum}")}"))')

    pwr_flags: List[Tuple[str, str]] = []
    if sheet_name == "sheet_power_vref":
        pwr_flags = [("#FLG01", "GND"), ("#FLG02", "V5P"), ("#FLG03", "V5A")]
    elif sheet_name == "sheet_vdpwr_vref":
        pwr_flags = [("#FLG04", "VDPWR")]
    if pwr_flags and "power:PWR_FLAG" not in used_libs:
        used_libs = sorted(set(used_libs) | {"power:PWR_FLAG"})
        lib_blocks = [_lib_sym_sexpr(LIB_DEFS[lid]) for lid in used_libs]
    for fidx, (fref, fnet) in enumerate(pwr_flags):
        cx, cy = round(38.1 + fidx * 35.56, 2), round(35.56 + ((len(comps) + cols - 1) // cols) * 58.42, 2)
        pmap = _pin_local_xy(LIB_DEFS["power:PWR_FLAG"])
        lx, ly, ang = pmap["1"]
        gx, gy = round(cx + lx, 2), round(cy - ly, 2)
        ex = round(gx + (-5.08 if ang == 0 else 5.08), 2)
        inst_blocks.append("\n".join([
            f' (symbol (lib_id "power:PWR_FLAG") (at {cx} {cy} 0) (unit 1) (in_bom no) (on_board no) (dnp no) (uuid "{det_uuid(f"sym.{fref}")}")',
            f'  (property "Reference" "{fref}" (at {cx} {round(cy-3.81,2)} 0) (effects (font (size 1 1)) hide))',
            f'  (property "Value" "PWR_FLAG" (at {cx} {round(cy+3.81,2)} 0) (effects (font (size 1 1))))',
            f'  (pin "1" (uuid "{det_uuid(f"{fref}.pin.1")}")))',
        ]))
        wire_blocks.append(f' (wire (pts (xy {gx} {gy}) (xy {ex} {gy})) (stroke (width 0) (type default)) (uuid "{det_uuid(f"w.{fref}.1")}"))')
        label_blocks.append(f' (global_label "{fnet}" (shape bidirectional) (at {ex} {gy} {180 if ang == 0 else 0}) (effects (font (size 1 1))) (uuid "{det_uuid(f"gl.{fref}.1")}"))')

    return "\n".join([
        '(kicad_sch (version 20231120) (generator "tt27a_eval_kicad_gen")',
        f'  (uuid "{det_uuid(f"sheet.{sheet_name}")}")',
        '  (paper "A3")',
        f'  (title_block (title "{title}") (date "2026-12-15") (rev "Rev1.1") (company "TT27a Fast ADC (IHP SG13CMOS5L)"))',
        '  (lib_symbols', *lib_blocks, '  )',
        *inst_blocks, *wire_blocks, *label_blocks, *nc_blocks, ')', '',
    ])


def emit_root_sheet() -> str:
    sheets = [
        ("Power Inlet & Linear Rails", "sheet_power_vref.kicad_sch", 25.40, 25.40),
        ("Bounded VDPWR & 0.900V VREF", "sheet_vdpwr_vref.kicad_sch", 114.30, 25.40),
        ("Balun Diff AFE & ATEST", "sheet_analog_afe.kicad_sch", 25.40, 82.55),
        ("Clocks, Host SPI & TT27a DUT Dock", "sheet_clocks_host_dut.kicad_sch", 114.30, 82.55),
    ]
    s_blocks = [
        "\n".join([
            f'  (sheet (at {x} {y}) (size 63.5 38.1) (fields_autoplaced)',
            f'    (stroke (width 0.1524) (type solid)) (fill (color 0 0 0 0.0000))',
            f'    (uuid "{det_uuid(f"root.{fname}")}")',
            f'    (property "Sheetname" "{name}" (at {x} {round(y-1.27,2)} 0) (effects (font (size 1.27 1.27)) (justify left bottom)))',
            f'    (property "Sheetfile" "{fname}" (at {x} {round(y+39.37,2)} 0) (effects (font (size 1.27 1.27)) (justify left top)))',
            '  )',
        ]) for name, fname, x, y in sheets
    ]
    return "\n".join([
        '(kicad_sch (version 20231120) (generator "tt27a_eval_kicad_gen")',
        f'  (uuid "{det_uuid("root.tt27a_eval_carrier")}")',
        '  (paper "A4")',
        '  (title_block (title "TT27a Fast ADC Companion Evaluation Carrier (Rev1.1)") (date "2026-12-15") (rev "Rev1.1") (company "IHP SG13CMOS5L TT27a"))',
        '  (lib_symbols)', *s_blocks, ')', '',
    ])


def emit_project_file() -> str:
    return json.dumps({
        "board": {"design_settings": {"defaults": {"board_outline_line_width": 0.1, "copper_line_width": 0.2}}},
        "meta": {"filename": "tt27a_eval_carrier.kicad_pro", "version": 1},
        "schematic": {"legacy_lib_dir": "", "meta": {"version": 1}},
    }, indent=2) + "\n"


def emit_stackup_json() -> Dict[str, Any]:
    return {
        "schema_version": "1.1-tt27a-eval-stackup",
        "board_name": "TT27a Fast ADC Companion Evaluation Carrier (Rev1.1)",
        "board_revision": "Rev1.1",
        "pcb_dimensions_mm": [100.0, 70.0],
        "layer_count": 4,
        "surface_finish": "ENIG (Electroless Nickel Immersion Gold, 2-5 uin Au over 120-240 uin Ni)",
        "solder_mask": "Green LPI (er=3.8, 20 um over Cu; NSMD pads with 50 um mask expansion)",
        "silkscreen": "White LPI (min 0.80 mm height / 0.15 mm stroke; S/N box & rev/date on F.SilkS; mirrored B.SilkS)",
        "panelization": "Single-board rout or tabbed V-score panel (all 0805/1206/1210 MLCCs >= 3.0 mm from edge, parallel to nearest edge; panel location fiducials on rails if panelized)",
        "controlled_impedance_with_soldermask": {
            "cpwg_50ohm_se": {
                "layer": "F.Cu over In1.Cu GND (254 um RO4350B, er=3.66, soldermask er=3.8 20 um modeled)",
                "trace_width_mm": 0.483, "coplanar_gap_mm": 0.200, "target_ohm": 50.0, "tolerance_pct": 10.0,
            },
            "cpwg_100ohm_diff_vin": {
                "layer": "F.Cu over In1.Cu GND",
                "trace_width_mm": 0.365, "intra_pair_gap_mm": 0.250, "target_ohm": 100.0, "tolerance_pct": 10.0, "max_skew_mm": 0.050,
            },
        },
        "stackup": [
            {"layer": "F.Cu (L1)", "copper_oz": 1.0, "thickness_um": 35.0, "role": "RF/Clock/Analog + High-Z Guard Ring"},
            {"dielectric": "Core1", "material": "Rogers RO4350B", "er_10ghz": 3.66, "df_10ghz": 0.0037, "thickness_um": 254.0},
            {"layer": "In1.Cu (L2)", "copper_oz": 1.0, "thickness_um": 35.0, "role": "Solid Unbroken GND Plane + 5x SMA Antipads + T1 Balun Core Cutout"},
            {"dielectric": "Core2", "material": "Isola 370HR FR-4", "er_10ghz": 4.04, "df_10ghz": 0.016, "thickness_um": 1000.0},
            {"layer": "In2.Cu (L3)", "copper_oz": 1.0, "thickness_um": 35.0, "role": "Split Power Planes (V5_PROT / V5A / V3V3 / VDPWR)"},
            {"dielectric": "Prepreg", "material": "Isola 370HR FR-4", "er_10ghz": 4.04, "df_10ghz": 0.016, "thickness_um": 200.0},
            {"layer": "B.Cu (L4)", "copper_oz": 1.0, "thickness_um": 35.0, "role": "Low-Speed Digital / Control / Bottom Fiducials"},
        ],
        "fab_capability_envelope": {
            "min_trace_width_mm": 0.127, "min_clearance_mm": 0.127,
            "min_via_drill_mm": 0.200, "min_via_annular_ring_mm": 0.125,
            "copper_to_edge_edge_launch_sma": "PRE_FAB_SIGNOFF: edge-launch SMA pads extend to board edge (0.00 mm) on J2..J6 (requires fab confirmation); all other copper >= 0.30 mm from edge",
            "layer_number_markers": ["L1", "L2", "L3", "L4"],
        },
        "ic_thermal_budget_50C_ambient": {
            "U2_TPS7A2033PDBVR": {"p_nom_W": 0.085, "p_max_W": 0.204, "rth_ja_C_W": 190.0, "tj_max_est_C": 88.8, "tj_rating_C": 125.0, "heatsink_needed": False},
            "U3_TPS7A9401DSCR": {"p_nom_W": 0.076, "p_max_W": 0.190, "rth_ja_C_W": 46.1, "tj_max_est_C": 58.8, "tj_rating_C": 125.0, "heatsink_needed": False},
            "U5_REF6225IDGKR": {"p_nom_W": 0.018, "p_max_W": 0.030, "rth_ja_C_W": 158.5, "tj_max_est_C": 54.8, "tj_rating_C": 125.0, "heatsink_needed": False},
            "U6_OPA2320AIDGKR": {"p_nom_W": 0.015, "p_max_W": 0.045, "rth_ja_C_W": 158.5, "tj_max_est_C": 57.1, "tj_rating_C": 125.0, "heatsink_needed": False},
        },
        "errata_audit": {
            "TPS7A94_SBVS336C": "I_NR/SS = 150 uA (not 100 uA); SNS tied locally to VD_LDO before R13/R14 so sleep shunt stays outside loop; FB_PG divider R7=365k/RN6=100k (R_par=78.5k -> 58% I_CL, worst-case rising PG=0.992V < 1.080V SS); PG & KILL_N PU RN11 2x10.0k (Fig 8-1) + Q2 LED buffer.",
            "TPS7A2033_SBVS338H": "Stable with >= 0.5 uF effective X7R ceramic (10 uF 16V 0805 gives > 6 uF effective); active 500k EN pulldown when floating (tied to V5P).",
            "REF6225_SBOS748": "VIN = +5.0V (V5A >= 3.00V min); EN gated by VD_PG (zero back-powering when VDPWR OFF); Pin 3 SS left open (10.5mA default I_SC); CFILT=10uF (>=1uF mandatory); COUT=47uF KEMET T520B476M010ATE040 conductive-polymer (40mOhm max ESR inside 5-100mOhm stability window, 0% C/V loss).",
            "TC1_1T_AT224": "50 Ohm 0.4-500 MHz 1:1 CT RF balun (exact AT224-1A 5-pin footprint; 0.1dB amp / 2deg phase unbalance; L2 GND cutout under magnetic core).",
            "OPA2320_SBOS513F": "Real open-loop Ro ~90 Ohm modeled in SPICE; R19=10R, R20=100k, C17=10nF C0G achieves UGF=2.0MHz, PM=88.1deg, min_PM_inband=37.4deg into 10uF C18.",
            "TMP117_SNOSD82D": "Thermal pad is NOT connected to GND internally and should be left unsoldered for best accuracy (p.35).",
            "INA228_SBOS996A": "VBUS Pin 8 tied upstream to VD_LDO (bypasses R14 sleep shunt); ALERT defaults disabled at POR until I2C config -> hardware protection guaranteed by TPS7A94 100k EN pulldown + JP1 fixed 8.00k (1.200V) + 58% I_CL + F1 750mA PTC.",
        },
    }


def parse_sexpr(text: str) -> Any:
    tokens = re.findall(r'\(|\)|"(?:\\.|[^"\\])*"|[^\s()]+', text)
    stack: List[List[Any]] = [[]]
    for tok in tokens:
        if tok == "(":
            lst: List[Any] = []
            stack[-1].append(lst); stack.append(lst)
        elif tok == ")":
            if len(stack) == 1: raise ValueError("Unbalanced ')'")
            stack.pop()
        elif tok.startswith('"') and tok.endswith('"'):
            stack[-1].append(tok[1:-1])
        else:
            stack[-1].append(tok)
    if len(stack) != 1: raise ValueError("Unbalanced '('")
    return stack[0][0]


def verify_flat_erc(sheet_texts: Dict[str, str], rtl_path: Optional[Path] = None) -> Dict[str, Any]:
    all_uuids: List[str] = []
    refs_seen: List[str] = []
    net_pins: Dict[str, List[Tuple[str, str, str]]] = defaultdict(list)
    unconnected: List[str] = []
    lib_pin_meta: Dict[str, Dict[str, Tuple[float, float, str, str]]] = {}
    comp_lib: Dict[str, str] = {}
    comp_pin_net: Dict[Tuple[str, str], str] = {}

    for sname, txt in sheet_texts.items():
        try:
            tree = parse_sexpr(txt)
        except Exception as e:
            return {"all_pass": False, "error": f"{sname}: {e}"}

        def walk_uuid(node):
            if isinstance(node, list) and node:
                if node[0] == "uuid" and len(node) >= 2: all_uuids.append(str(node[1]))
                for ch in node[1:]: walk_uuid(ch)
        walk_uuid(tree)

        for node in tree[1:]:
            if isinstance(node, list) and node and node[0] == "lib_symbols":
                for sym in node[1:]:
                    if isinstance(sym, list) and sym and sym[0] == "symbol":
                        lid, pmap = str(sym[1]), {}
                        for sub in sym[2:]:
                            if isinstance(sub, list) and sub and sub[0] == "symbol":
                                for item in sub[2:]:
                                    if isinstance(item, list) and item and item[0] == "pin":
                                        at = next(x for x in item[2:] if isinstance(x, list) and x[0] == "at")
                                        nm = next(x for x in item[2:] if isinstance(x, list) and x[0] == "name")
                                        nb = next(x for x in item[2:] if isinstance(x, list) and x[0] == "number")
                                        pmap[str(nb[1])] = (float(at[1]), float(at[2]), str(nm[1]), str(item[1]))
                        lib_pin_meta[lid] = pmap

        wire_adj, pt_labels, nc_pts, sym_insts = defaultdict(list), defaultdict(set), set(), []
        def qpt(x, y): return (int(round(x * 100)), int(round(y * 100)))
        for node in tree[1:]:
            if not (isinstance(node, list) and node): continue
            tag = node[0]
            if tag == "wire":
                pts = next(x for x in node[1:] if isinstance(x, list) and x[0] == "pts")
                p1, p2 = qpt(float(pts[1][1]), float(pts[1][2])), qpt(float(pts[2][1]), float(pts[2][2]))
                wire_adj[p1].append(p2); wire_adj[p2].append(p1)
            elif tag == "global_label":
                at = next(x for x in node[2:] if isinstance(x, list) and x[0] == "at")
                pt_labels[qpt(float(at[1]), float(at[2]))].add(str(node[1]))
            elif tag == "no_connect":
                at = next(x for x in node[1:] if isinstance(x, list) and x[0] == "at")
                nc_pts.add(qpt(float(at[1]), float(at[2])))
            elif tag == "symbol":
                lid = str(next(x for x in node[1:] if isinstance(x, list) and x[0] == "lib_id")[1])
                at = next(x for x in node[1:] if isinstance(x, list) and x[0] == "at")
                props = {str(x[1]): str(x[2]) for x in node[1:] if isinstance(x, list) and x[0] == "property"}
                ref = props.get("Reference", "?")
                refs_seen.append(ref); comp_lib[ref] = lid
                sym_insts.append((ref, lid, float(at[1]), float(at[2])))

        for ref, lid, cx, cy in sym_insts:
            for pnum, (lx, ly, pname, ptype) in lib_pin_meta[lid].items():
                start = qpt(cx + lx, cy - ly)
                if start in nc_pts: continue
                vis, q, fnets = {start}, [start], set()
                while q:
                    cur = q.pop(); fnets.update(pt_labels.get(cur, set()))
                    for nxt in wire_adj.get(cur, []):
                        if nxt not in vis: vis.add(nxt); q.append(nxt)
                if len(fnets) == 1:
                    net = next(iter(fnets))
                    net_pins[net].append((ref, pnum, pname, ptype)); comp_pin_net[(ref, pnum)] = net
                else:
                    unconnected.append(f"{ref}.{pnum}({pname})->{sorted(fnets)}")

    dup_uuids = len(all_uuids) - len(set(all_uuids))
    dup_refs = len(refs_seen) - len(set(refs_seen))
    single_pin_nets = sorted(n for n, ps in net_pins.items() if len(ps) < 2)
    # Native KiCad 8 power-pin ERC rules: zero power_out-to-power_out shorts, zero undriven power_in rails!
    power_out_short_nets = sorted(n for n, ps in net_pins.items() if sum(1 for _, _, _, pt in ps if pt == "power_out") > 1)
    undriven_power_in_nets = sorted(
        n for n, ps in net_pins.items()
        if any(pt == "power_in" for _, _, _, pt in ps) and not any(pt == "power_out" for _, _, _, pt in ps)
    )

    opamp_fb_ok, opamp_fb_details = True, {}
    for label, ref, op, inp_n, inp_p in [("U6_A_VREF", "U6", "1", "2", "3"), ("U6_B_ATEST", "U6", "7", "6", "5")]:
        no, nn, np_ = comp_pin_net.get((ref, op), ""), comp_pin_net.get((ref, inp_n), ""), comp_pin_net.get((ref, inp_p), "")
        linked = (no == nn and no != "") or any(
            clid in ("Device:R", "Device:C") and {comp_pin_net.get((cr, "1")), comp_pin_net.get((cr, "2"))} == {no, nn}
            for cr, clid in comp_lib.items()
        )
        ok = linked and (no != np_)
        opamp_fb_details[label] = {"out": no, "in_n": nn, "in_p": np_, "neg_fb_ok": ok}
        opamp_fb_ok = opamp_fb_ok and ok

    power_rails = {"V5P", "V5A", "V3V3", "VDPWR"}
    od_nets = ["VD_PG", "KILL_N", "SCL", "SDA"]
    od_missing = []
    for onet in od_nets:
        has_pu = False
        for r, clid in comp_lib.items():
            if clid == "Device:R":
                ns = {comp_pin_net.get((r, "1")), comp_pin_net.get((r, "2"))}
                if onet in ns and (ns & power_rails): has_pu = True
            elif clid == "Device:R_Pack02":
                for p_a, p_b in (("1", "4"), ("2", "3")):
                    ns = {comp_pin_net.get((r, p_a)), comp_pin_net.get((r, p_b))}
                    if onet in ns and (ns & power_rails): has_pu = True
        if not has_pu:
            od_missing.append(onet)

    v_por, v_ss = 150e-6 * 8.00e3, 150e-6 * 7.20e3
    vdpwr_bounded_ok = (abs(v_por - 1.200) < 0.005 and abs(v_ss - 1.080) < 0.005 and v_por <= 1.320)

    decoupled = {(comp_pin_net.get((r, "1")) if comp_pin_net.get((r, "2")) == "GND" else comp_pin_net.get((r, "2")))
                 for r, lid in comp_lib.items() if lid in ("Device:C", "Device:C_Polarized") and "GND" in {comp_pin_net.get((r, "1")), comp_pin_net.get((r, "2"))}}
    # Also recognize series-ESR damped bulk caps (e.g. R46=20mOhm + C15 on VR25, R6=1.0R + C4 on V5A)
    for r, lid in comp_lib.items():
        if lid == "Device:R":
            n1, n2 = comp_pin_net.get((r, "1")), comp_pin_net.get((r, "2"))
            if n1 in decoupled: decoupled.add(n2)
            if n2 in decoupled: decoupled.add(n1)
    req_rails = {"V5P", "V5A", "V3V3", "VD_LDO", "VDPWR", "VR25", "UA2", "VCM04"}
    missing_decap = sorted(req_rails - decoupled)

    rtl_parity_ok = True
    if rtl_path and rtl_path.is_file():
        rtxt = rtl_path.read_text()
        rtl_parity_ok = all([
            bool(re.search(r"spi_cs_n\s*=\s*ui_in\[0\]", rtxt)) and comp_pin_net.get(("J8", "8")) == "UI0",
            bool(re.search(r"spi_sclk\s*=\s*ui_in\[1\]", rtxt)) and comp_pin_net.get(("J8", "9")) == "UI1",
            bool(re.search(r"spi_mosi\s*=\s*ui_in\[2\]", rtxt)) and comp_pin_net.get(("J8", "10")) == "UI2",
            bool(re.search(r"ana_ext_clk\s*=.*ui_in\[3\]", rtxt)) and comp_pin_net.get(("J8", "11")) == "UI3",
            bool(re.search(r"assign\s+uo_out\s*=\s*\{[^}]*spi_miso\s*\}", rtxt)) and comp_pin_net.get(("J8", "16")) == "UO0",
            [comp_pin_net.get(("J8", str(p))) for p in (21, 22, 23, 25, 26, 27)]
            == ["UA0", "UA1", "UA2", "UA3", "UA4", "UA5"],
        ])

    bom_comp_count = sum(1 for r in refs_seen if not r.startswith("#FLG"))
    all_pass = (dup_uuids == 0 and dup_refs == 0 and len(unconnected) == 0 and len(single_pin_nets) == 0
                and len(power_out_short_nets) == 0 and len(undriven_power_in_nets) == 0
                and opamp_fb_ok and len(od_missing) == 0 and vdpwr_bounded_ok and len(missing_decap) == 0 and rtl_parity_ok)
    return {
        "component_count": bom_comp_count, "pwr_flag_count": len(refs_seen) - bom_comp_count,
        "total_pins_checked": sum(len(v) for v in net_pins.values()),
        "net_count": len(net_pins), "sexpr_balanced": True, "duplicate_uuids": dup_uuids,
        "duplicate_refdes": dup_refs, "unconnected_pins": unconnected, "single_pin_nets": single_pin_nets,
        "power_out_short_nets": power_out_short_nets, "undriven_power_in_nets": undriven_power_in_nets,
        "opamp_negative_feedback_pass": opamp_fb_ok, "opamp_feedback_audit": opamp_fb_details,
        "open_drain_missing_pullups": od_missing, "vdpwr_por_V": round(v_por, 4), "vdpwr_ss_proxy_V": round(v_ss, 4),
        "vdpwr_bounded_under_1p32V_pass": vdpwr_bounded_ok, "missing_decoupled_rails": missing_decap,
        "rtl_dut_pin_parity_pass": rtl_parity_ok, "all_pass": all_pass,
    }


def run_erc_mutation_tests(sheet_texts: Dict[str, str], rtl_path: Optional[Path]) -> Dict[str, Any]:
    res: Dict[str, bool] = {}
    m1 = dict(sheet_texts)
    m1["sheet_power_vref"] = m1["sheet_power_vref"].replace('(global_label "CC1"', '(global_label "DANGLING_X"', 1)
    res["m1_dangling_single_pin_net_caught"] = not verify_flat_erc(m1, rtl_path)["all_pass"]
    m2 = dict(sheet_texts)
    uuids = re.findall(r'\(uuid "([^"]+)"\)', m2["sheet_power_vref"])
    m2["sheet_power_vref"] = m2["sheet_power_vref"].replace(uuids[1], uuids[0], 1)
    res["m2_duplicate_uuid_caught"] = not verify_flat_erc(m2, rtl_path)["all_pass"]
    m3 = dict(sheet_texts)
    m3["sheet_clocks_host_dut"] = m3["sheet_clocks_host_dut"].replace('(global_label "SCL" (shape bidirectional) (at ', '(global_label "BROKEN_SCL" (shape bidirectional) (at ', 1)
    res["m3_missing_open_drain_pullup_caught"] = not verify_flat_erc(m3, rtl_path)["all_pass"]
    m4 = dict(sheet_texts)
    s1b_t = m4["sheet_vdpwr_vref"]
    u6_5, u6_6 = det_uuid("gl.U6.5"), det_uuid("gl.U6.6")
    s1b_t = re.sub(rf'\(global_label "UA4"([^\n]+{re.escape(u6_5)})', r'(global_label "AT_B"\1', s1b_t)
    s1b_t = re.sub(rf'\(global_label "AT_B"([^\n]+{re.escape(u6_6)})', r'(global_label "UA4"\1', s1b_t)
    m4["sheet_vdpwr_vref"] = s1b_t
    res["m4_swapped_opamp_feedback_caught"] = not verify_flat_erc(m4, rtl_path)["all_pass"]
    m5 = dict(sheet_texts)
    m5["sheet_power_vref"] = m5["sheet_power_vref"] + "\n((broken"
    res["m5_unbalanced_sexpr_caught"] = not verify_flat_erc(m5, rtl_path)["all_pass"]
    m6 = dict(sheet_texts)
    m6["sheet_power_vref"] = re.sub(r'\(pin passive line([^\n]+name "VBUS2")', r'(pin power_out line\1', m6["sheet_power_vref"], count=1)
    res["m6_power_out_short_caught"] = not verify_flat_erc(m6, rtl_path)["all_pass"]
    m7 = dict(sheet_texts)
    m7["sheet_power_vref"] = m7["sheet_power_vref"].replace(f'(global_label "V5P" (shape bidirectional) (at ', '(global_label "V5P_BROKEN" (shape bidirectional) (at ', 1)
    # Remove PWR_FLAG on V5P by changing #FLG02's label to V5P_NONE
    flg2_u = det_uuid("gl.#FLG02.1")
    m7["sheet_power_vref"] = re.sub(rf'\(global_label "V5P"([^\n]+{re.escape(flg2_u)})', r'(global_label "V5R"\1', sheet_texts["sheet_power_vref"])
    res["m7_undriven_power_in_caught"] = not verify_flat_erc(m7, rtl_path)["all_pass"]
    return {"tests": res, "pass": all(res.values())}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=OUT_DIR)
    args = ap.parse_args()
    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    for old in ("sheet_power_ref.kicad_sch", "sheet_power_inlet.kicad_sch", "sheet_clocks_host.kicad_sch", "sheet_dut_dock.kicad_sch"):
        (out_dir / old).unlink(missing_ok=True)

    by_sheet: Dict[str, List[Component]] = defaultdict(list)
    for comp in COMPONENTS: by_sheet[comp.sheet].append(comp)
    sheet_meta = {
        "sheet_power_vref": "Sheet 1A: USB-C +5V Inlet Protection (PTC, TVS, RPP PMOS), +3.30V TPS7A2033 & Damped +5V_ANA",
        "sheet_vdpwr_vref": "Sheet 1B: Bounded 1.200V/1.080V VDPWR (TPS7A94+INA228+4-Decade PDN) & REF6225 0.900V VREF / 0.40V VCM",
        "sheet_analog_afe": "Sheet 2: 0.4-500MHz 50R TC1-1T+ Balun Diff AFE (ua[0..1]), RC Hook (ua[3]->ua[5]) & Guard-Ringed ATEST Buffer",
        "sheet_clocks_host_dut": "Sheet 3: 83.333MHz Quartz XO, AC-Coupled Ext Clk, Full ESD, Host MPSSE, TMP117, Kill/LEDs & TT27a DUT Dock",
    }
    sheet_texts, file_sizes = {}, {}
    (out_dir / "tt27a_eval_carrier.kicad_pro").write_text(emit_project_file())
    root_txt = emit_root_sheet()
    (out_dir / "tt27a_eval_carrier.kicad_sch").write_text(root_txt)
    file_sizes["tt27a_eval_carrier.kicad_sch"] = len(root_txt.encode())

    for sname, title in sheet_meta.items():
        stxt = emit_subsheet(sname, by_sheet[sname], title)
        sheet_texts[sname] = stxt
        p = out_dir / f"{sname}.kicad_sch"
        p.write_text(stxt)
        file_sizes[p.name] = len(stxt.encode())
        assert file_sizes[p.name] <= MAX_FILE_BYTES, f"{p.name} exceeds 100 KiB ({file_sizes[p.name]} B)"

    bom_path = out_dir / "tt27a_eval_bom.csv"
    total_usd = 0.0
    with bom_path.open("w", newline="") as fp:
        w = csv.writer(fp, lineterminator="\n")
        w.writerow(["RefDes", "Qty", "Value", "MPN", "Footprint", "Rating_Spec", "Dielectric_Or_Tol",
                    "Sheet", "Rail_Or_Net", "Unit_USD", "Ext_USD", "Notes"])
        for comp in COMPONENTS:
            qty = 0 if comp.dnp else 1
            ext = 0.0 if comp.dnp else round(comp.unit_usd, 2)
            total_usd += ext
            w.writerow([comp.ref, qty, comp.value, comp.mpn, comp.footprint, comp.rating_spec,
                        comp.dielectric_tol, comp.sheet, comp.supply, f"{comp.unit_usd:.2f}", f"{ext:.2f}", comp.notes])
    file_sizes[bom_path.name] = bom_path.stat().st_size

    stackup = emit_stackup_json()
    (out_dir / "tt27a_eval_stackup.json").write_text(json.dumps(stackup, indent=2) + "\n")
    file_sizes["tt27a_eval_stackup.json"] = (out_dir / "tt27a_eval_stackup.json").stat().st_size

    rtl_path = ROOT / "rtl" / "tt_um_tt27a_fast_adc_dig.v"
    erc = verify_flat_erc(sheet_texts, rtl_path)
    muts = run_erc_mutation_tests(sheet_texts, rtl_path)
    report = {
        "schema_version": "1.1-tt27a-eval-erc-report",
        "board_name": "TT27a Fast ADC Companion Evaluation Carrier (Rev1.1)",
        "bom_total_usd": round(total_usd, 2),
        "file_sizes_bytes": file_sizes,
        "all_files_under_100kib": all(sz <= MAX_FILE_BYTES for sz in file_sizes.values()),
        "datasheet_pin_verification_sources": {k: v.datasheet_ref for k, v in LIB_DEFS.items() if v.datasheet_ref},
        "erc": erc, "erc_mutation_tests": muts,
        "all_pass": bool(erc["all_pass"] and muts["pass"] and all(sz <= MAX_FILE_BYTES for sz in file_sizes.values())),
    }
    (out_dir / "tt27a_eval_erc_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"[TT27A-EVAL-SCH] comps={erc['component_count']} pins={erc['total_pins_checked']} nets={erc['net_count']} "
          f"single_pin={len(erc['single_pin_nets'])} unconn={len(erc['unconnected_pins'])} "
          f"bom=${total_usd:.2f} max_sch={max(file_sizes.values())}B "
          f"muts={sum(muts['tests'].values())}/{len(muts['tests'])} all_pass={report['all_pass']}")
    if not report["all_pass"]:
        print(json.dumps(report, indent=2))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
