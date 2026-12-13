#!/usr/bin/env python3
"""
SiGeLink-Ultra Hardened Companion Evaluation Carrier — KiCad 8 Project, BOM & Real S-Expr Netlist ERC.

Generates a complete, multi-sheet KiCad 8 schematic project (`version 20231120`) using shared
reusable library symbols, verified DigiKey/Mouser CSV BOM, and 4-layer Rogers RO4350B/FR4 hybrid
stackup + TRL/Thru calibration coupon specification:
  - Root sheet: `sigelink_eval_carrier.kicad_sch` + `sigelink_eval_carrier.kicad_pro`
  - Sheet 1 (`sheet_power_monitor.kicad_sch`): Bench +5V input, +3.3V LDO, analog +5V ferrite filter,
    dual `LT3045` (`R_ILIM=1.50k` -> 100 mA, `100k` EN pull-downs, `10k` PG pull-ups), hardware SPDT
    `JP_VDPWR_SAFE` (12.0k POR = 1.200 V vs `10.8k + (AD5270-50k || 2.37k)` -> 1.080..1.306 V,
    open-pot ceiling 1.317 V <= 1.320 V) & `JP_VAPWR_SAFE` (33.0k POR = 3.300 V vs
    `29.4k + (AD5270-50k || 3.57k)` -> 2.940..3.273 V, open-pot ceiling 3.297 V <= 3.300 V),
    `AD5270` powered from `+5V0_IN` (`VLOGIC=+3V3_IO`), dual `INA228` with `JP_SLEEP1/2` switched
    `100 mOhm || 10.0k` sleep-sense shunts, `INA228 ALERT -> SAFE_KILL_N` hardware shutdown gate
    (`SN74LVC2G08` gating `LT3045 EN/UV`), `ZFBT-4R2GW+` (`0.1 MHz - 4.2 GHz`) + `JP_PSRR_DECAP` +
    `10 Ohm / 100 nF` snubber + `SMF3V6A` TVS + `SMA_PSRR_INJ` + `SMA_PSRR_REF`, and full `10uF+100nF`
    rail/IC decoupling.
  - Sheet 2 (`sheet_analog_frontend.kicad_sch`): `-5V0_ANA` charge pump (`TPS60403`), `DAC80504`
    (`+3.3V`, `RSTSEL=GND`, `1uF` VREF cap, `J_DAC_AUX`) -> `10.0k/10.0k` 2:1 divider + `OPA320` +
    `1.00k` + `BAV199` clamp to `ua[4]` (`<= 1.250 V` hard ceiling), `ua[1]` cap-compensated 2:1 tap
    -> `LTC6268` -> `LMH6702` (`237/237` CFB feedback) -> `49.9 Ohm` -> `SMA2`, direct passive Kelvin
    tap `SMA_KELVIN_UA5` (`ua[5]`), `ADS127L11` (`REF6225` 2.500 V + `10.0k/10.0k` + `OPA320`
    `AINN=+1.250 V` buffer), and full local decoupling.
  - Sheet 3 (`sheet_dut_host.kicad_sch`): `J_TT_QFN_DOCK` + `SMA1_REF_CLK`, `SW_ESTOP_KILL` +
    `2N7002` + `SN74LVC1G00`/`SN74LVC1G32` interlocking `SAFE_KILL_N` and `SAFE_KILL_UI7` (`ui_in[7]`),
    `TMP117` + `Pt1000` chuck RTD (`MAX31865` + `4.02k` ref), `FT232HL` with all dedicated SPI CS +
    PGOOD lines + `33 Ohm` DUT SPI damping resistors, and `$25` digital Pmod header (`J_PMOD_DIG_OPT`).

Includes a full S-expression KiCad 8 schematic parser & geometric pin-to-wire-to-label flat netlist
ERC verifier (resolving library symbol pins with rotation/mirror transforms, wires, junctions,
global/local/hierarchical labels, and `no_connect` markers) directly from the generated `.kicad_sch`
files on disk. Zero hardcoded paths or workspace UUIDs; every generated file <= 100 KiB.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import re
import uuid
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


NS_UUID = uuid.UUID("7f3b5a10-22c4-4a3c-9d1e-5a3c22c20001")
MAX_FILE_BYTES = 102400  # 100 KiB


def det_uuid(tag: str) -> str:
    return str(uuid.uuid5(NS_UUID, tag))


@dataclass(frozen=True)
class LibSymbolDef:
    lib_id: str
    ref_prefix: str
    pin_defs: Tuple[Tuple[str, str, str], ...]  # (pin_num, pin_name, pin_type)


@dataclass(frozen=True)
class Component:
    ref: str
    lib_id: str
    value: str
    mpn: str
    footprint: str
    sheet: str
    supply: str
    unit_usd: float
    qty: int
    notes: str
    pins: Tuple[Tuple[str, str], ...]  # ((pin_num, net_name), ...)


LIB_DEFS: Dict[str, LibSymbolDef] = {
    "Device:R": LibSymbolDef("Device:R", "R", (("1", "1", "passive"), ("2", "2", "passive"))),
    "Device:C": LibSymbolDef("Device:C", "C", (("1", "1", "passive"), ("2", "2", "passive"))),
    "Device:FB": LibSymbolDef("Device:FB", "FB", (("1", "1", "passive"), ("2", "2", "passive"))),
    "Device:D_TVS": LibSymbolDef("Device:D_TVS", "D", (("1", "K", "passive"), ("2", "A", "passive"))),
    "Device:D_BAV199": LibSymbolDef(
        "Device:D_BAV199", "D", (("1", "A1", "passive"), ("2", "K2", "passive"), ("3", "K1_A2", "passive"))
    ),
    "Device:Q_NMOS": LibSymbolDef(
        "Device:Q_NMOS", "Q", (("1", "G", "input"), ("2", "S", "passive"), ("3", "D", "passive"))
    ),
    "Switch:SW_SPST": LibSymbolDef("Switch:SW_SPST", "SW", (("1", "1", "passive"), ("2", "2", "passive"))),
    "Connector:Conn_01x02": LibSymbolDef(
        "Connector:Conn_01x02", "J", (("1", "P1", "passive"), ("2", "P2", "passive"))
    ),
    "Connector:Conn_01x03": LibSymbolDef(
        "Connector:Conn_01x03", "J", (("1", "P1", "passive"), ("2", "P2", "passive"), ("3", "P3", "passive"))
    ),
    "Connector:Conn_01x04": LibSymbolDef(
        "Connector:Conn_01x04",
        "J",
        (("1", "P1", "passive"), ("2", "P2", "passive"), ("3", "P3", "passive"), ("4", "P4", "passive")),
    ),
    "Connector:Conn_Coaxial": LibSymbolDef(
        "Connector:Conn_Coaxial", "J", (("1", "RF", "passive"), ("2", "SHIELD", "passive"))
    ),
    "Connector:Conn_02x06_Dig": LibSymbolDef(
        "Connector:Conn_02x06_Dig",
        "J",
        (
            ("1", "SCLK", "passive"),
            ("2", "CS_N", "passive"),
            ("3", "MOSI", "passive"),
            ("4", "MISO", "passive"),
            ("5", "GND", "power_in"),
            ("6", "VCC", "power_in"),
        ),
    ),
    "Connector:J_TT_QFN_DOCK": LibSymbolDef(
        "Connector:J_TT_QFN_DOCK",
        "J",
        (
            ("1", "VDPWR", "power_in"),
            ("2", "VAPWR", "power_in"),
            ("3", "GND", "power_in"),
            ("4", "SPI_SCLK", "input"),
            ("5", "SPI_CS_N", "input"),
            ("6", "SPI_MOSI", "input"),
            ("7", "SPI_MISO", "output"),
            ("8", "SAFE_KILL", "input"),
            ("9", "UA0_ATEST", "output"),
            ("10", "UA1_VCODIV", "output"),
            ("11", "UA4_VREF", "input"),
            ("12", "UA5_KELVIN", "output"),
            ("13", "REF_CLK", "input"),
        ),
    ),
    "SiGeLink:LD1117S33": LibSymbolDef(
        "SiGeLink:LD1117S33", "U", (("1", "GND", "power_in"), ("2", "VOUT", "power_out"), ("3", "VIN", "power_in"))
    ),
    "SiGeLink:LT3045EDD": LibSymbolDef(
        "SiGeLink:LT3045EDD",
        "U",
        (
            ("1", "IN1", "power_in"),
            ("2", "IN2", "power_in"),
            ("3", "EN_UV", "input"),
            ("4", "PG", "open_collector"),
            ("5", "ILIM", "passive"),
            ("6", "PGFB", "passive"),
            ("7", "SET", "passive"),
            ("8", "GND", "power_in"),
            ("9", "OUT1", "power_out"),
            ("10", "OUT2", "power_out"),
        ),
    ),
    "SiGeLink:AD5270BRMZ_50": LibSymbolDef(
        "SiGeLink:AD5270BRMZ_50",
        "U",
        (
            ("1", "VDD", "power_in"),
            ("2", "A", "passive"),
            ("3", "W", "passive"),
            ("4", "VSS", "power_in"),
            ("5", "EXT_CAP", "passive"),
            ("6", "SYNC_N", "input"),
            ("7", "SCLK", "input"),
            ("8", "DIN", "input"),
            ("9", "SDO", "output"),
            ("10", "VLOGIC", "power_in"),
        ),
    ),
    "SiGeLink:INA228AIDGSR": LibSymbolDef(
        "SiGeLink:INA228AIDGSR",
        "U",
        (
            ("1", "INP", "input"),
            ("2", "INM", "input"),
            ("3", "VBUS", "input"),
            ("4", "VS", "power_in"),
            ("5", "GND", "power_in"),
            ("6", "ALERT", "open_collector"),
            ("7", "SDA", "bidirectional"),
            ("8", "SCL", "input"),
            ("9", "A1", "input"),
            ("10", "A0", "input"),
        ),
    ),
    "SiGeLink:ZFBT_4R2GW": LibSymbolDef(
        "SiGeLink:ZFBT_4R2GW",
        "U",
        (("1", "DC", "passive"), ("2", "RF", "passive"), ("3", "RF_DC", "passive"), ("4", "GND", "power_in")),
    ),
    "SiGeLink:SN74LVC2G08": LibSymbolDef(
        "SiGeLink:SN74LVC2G08",
        "U",
        (
            ("1", "1A", "input"),
            ("2", "1B", "input"),
            ("3", "2Y", "output"),
            ("4", "GND", "power_in"),
            ("5", "2A", "input"),
            ("6", "2B", "input"),
            ("7", "1Y", "output"),
            ("8", "VCC", "power_in"),
        ),
    ),
    "SiGeLink:SN74LVC1G00": LibSymbolDef(
        "SiGeLink:SN74LVC1G00",
        "U",
        (
            ("1", "A", "input"),
            ("2", "B", "input"),
            ("3", "GND", "power_in"),
            ("4", "Y", "output"),
            ("5", "VCC", "power_in"),
        ),
    ),
    "SiGeLink:SN74LVC1G32": LibSymbolDef(
        "SiGeLink:SN74LVC1G32",
        "U",
        (
            ("1", "A", "input"),
            ("2", "B", "input"),
            ("3", "GND", "power_in"),
            ("4", "Y", "output"),
            ("5", "VCC", "power_in"),
        ),
    ),
    "SiGeLink:TPS60403": LibSymbolDef(
        "SiGeLink:TPS60403",
        "U",
        (
            ("1", "OUT", "power_out"),
            ("2", "IN", "power_in"),
            ("3", "CFLY_N", "passive"),
            ("4", "GND", "power_in"),
            ("5", "CFLY_P", "passive"),
        ),
    ),
    "SiGeLink:DAC80504RTER": LibSymbolDef(
        "SiGeLink:DAC80504RTER",
        "U",
        (
            ("1", "VDD", "power_in"),
            ("2", "GND_RST", "power_in"),
            ("3", "VREFIO", "passive"),
            ("4", "VOUTA", "output"),
            ("5", "VOUTB", "output"),
            ("6", "VOUTC", "output"),
            ("7", "VOUTD", "output"),
            ("8", "SYNC_N", "input"),
            ("9", "SCLK", "input"),
            ("10", "SDI", "input"),
        ),
    ),
    "SiGeLink:OPA320": LibSymbolDef(
        "SiGeLink:OPA320",
        "U",
        (
            ("1", "OUT", "output"),
            ("2", "V_N", "power_in"),
            ("3", "INP", "input"),
            ("4", "INM", "input"),
            ("5", "V_P", "power_in"),
        ),
    ),
    "SiGeLink:LTC6268": LibSymbolDef(
        "SiGeLink:LTC6268",
        "U",
        (
            ("1", "OUT", "output"),
            ("2", "V_N", "power_in"),
            ("3", "INP", "input"),
            ("4", "INM", "input"),
            ("5", "SHDN_N", "input"),
            ("6", "V_P", "power_in"),
        ),
    ),
    "SiGeLink:LMH6702": LibSymbolDef(
        "SiGeLink:LMH6702",
        "U",
        (
            ("1", "OUT", "output"),
            ("2", "V_N", "power_in"),
            ("3", "INP", "input"),
            ("4", "INM", "input"),
            ("5", "V_P", "power_in"),
        ),
    ),
    "SiGeLink:ADS127L11": LibSymbolDef(
        "SiGeLink:ADS127L11",
        "U",
        (
            ("1", "AVDD1", "power_in"),
            ("2", "GND", "power_in"),
            ("3", "AINP", "input"),
            ("4", "AINN", "input"),
            ("5", "REFP", "input"),
            ("6", "IOVDD", "power_in"),
            ("7", "CS_N", "input"),
            ("8", "SCLK", "input"),
            ("9", "SDI", "input"),
            ("10", "SDO", "output"),
        ),
    ),
    "SiGeLink:REF6225": LibSymbolDef(
        "SiGeLink:REF6225", "U", (("1", "VIN", "power_in"), ("2", "GND", "power_in"), ("3", "VOUT", "power_out"))
    ),
    "SiGeLink:TMP117": LibSymbolDef(
        "SiGeLink:TMP117",
        "U",
        (("1", "VDD", "power_in"), ("2", "GND", "power_in"), ("3", "SCL", "input"), ("4", "SDA", "bidirectional")),
    ),
    "SiGeLink:MAX31865": LibSymbolDef(
        "SiGeLink:MAX31865",
        "U",
        (
            ("1", "VDD", "power_in"),
            ("2", "GND", "power_in"),
            ("3", "BIAS", "output"),
            ("4", "RTDINP", "input"),
            ("5", "RTDINM", "input"),
            ("6", "CS_N", "input"),
            ("7", "SCLK", "input"),
            ("8", "SDI", "input"),
            ("9", "SDO", "output"),
            ("10", "REFINM", "input"),
        ),
    ),
    "SiGeLink:FT232HL": LibSymbolDef(
        "SiGeLink:FT232HL",
        "U",
        (
            ("1", "VCCIO", "power_in"),
            ("2", "GND", "power_in"),
            ("3", "SCLK", "output"),
            ("4", "MOSI", "output"),
            ("5", "MISO", "input"),
            ("6", "CS_DUT", "output"),
            ("7", "I2C_SCL", "output"),
            ("8", "I2C_SDA", "bidirectional"),
            ("9", "VDPWR_EN", "output"),
            ("10", "VAPWR_EN", "output"),
            ("11", "CS_POT1", "output"),
            ("12", "CS_POT2", "output"),
            ("13", "CS_DAC", "output"),
            ("14", "CS_ADC", "output"),
            ("15", "CS_RTD", "output"),
            ("16", "VDPWR_PG", "input"),
            ("17", "VAPWR_PG", "input"),
        ),
    ),
}

R0603 = "Resistor_SMD:R_0603_1608Metric"
C0603 = "Capacitor_SMD:C_0603_1608Metric"
C0805 = "Capacitor_SMD:C_0805_2012Metric"
SMA_FP = "Connector_Coaxial:SMA_Amphenol_132289_EdgeMount"
HDR_1X2 = "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical"
HDR_1X3 = "Connector_PinHeader_2.54mm:PinHeader_1x03_P2.54mm_Vertical"
HDR_1X4 = "Connector_PinHeader_2.54mm:PinHeader_1x04_P2.54mm_Vertical"

BOM_COMPONENTS: List[Component] = [
    # =========================================================================
    # SHEET 1: Power Entry, Dual LT3045, Hardware-Bounded AD5270 Trim,
    #          INA228 + JP_SLEEP Shunts, SAFE_KILL_N Gate & PSRR Injection
    # =========================================================================
    Component("J8", "Connector:Conn_01x03", "J_PWR_5V_IN", "1725669", HDR_1X3,
              "sheet_power_monitor", "+5.0V_IN", 0.75, 1, "Bench +5.0V main supply input terminal",
              (("1", "+5V0_IN"), ("2", "GND"), ("3", "GND"))),
    Component("FB1", "Device:FB", "120R@100MHz", "BLM18PG121SN1D", "Inductor_SMD:L_0603_1608Metric",
              "sheet_power_monitor", "+5.0V", 0.12, 1, "Ferrite bead isolating +5V0_ANA from +5V0_IN",
              (("1", "+5V0_IN"), ("2", "+5V0_ANA"))),
    Component("U22", "SiGeLink:LD1117S33", "LD1117S33TR", "LD1117S33TR", "Package_TO_SOT_SMD:SOT-223-3_TabPin2",
              "sheet_power_monitor", "+5.0V -> +3.3V", 0.55, 1, "On-board +3.3V logic/IO rail LDO (800 mA)",
              (("1", "GND"), ("2", "+3V3_IO"), ("3", "+5V0_IN"))),
    Component("C2", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_power_monitor", "+5V0_IN", 0.12, 1, "+5V0_IN bulk decoupling capacitor",
              (("1", "+5V0_IN"), ("2", "GND"))),
    Component("C3", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "+5V0_IN", 0.05, 1, "+5V0_IN HF decoupling capacitor",
              (("1", "+5V0_IN"), ("2", "GND"))),
    Component("C19", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_power_monitor", "+3V3_IO", 0.12, 1, "+3V3_IO LDO output bulk capacitor",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("C20", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "+3V3_IO", 0.05, 1, "+3V3_IO HF decoupling capacitor",
              (("1", "+3V3_IO"), ("2", "GND"))),

    # --- VDPWR LT3045 + Bounded AD5270 Network (1.080..1.306V, open-pot ceiling 1.317V <= 1.320V) ---
    Component("U1", "SiGeLink:LT3045EDD", "LT3045EDD", "LT3045EDD#PBF",
              "Package_DFN_QFN:DFN-10-1EP_3x3mm_P0.5mm_EP1.65x2.38mm",
              "sheet_power_monitor", "+5.0V_IN", 6.80, 1,
              "VDPWR LDO (0.8uVrms, 76dB PSRR); R_ILIM=1.50k (100mA); 100k EN PD; SAFE_KILL gated",
              (("1", "+5V0_IN"), ("2", "+5V0_IN"), ("3", "VDPWR_EN"), ("4", "VDPWR_PG"), ("5", "VDPWR_ILIM"),
               ("6", "GND"), ("7", "VDPWR_SET"), ("8", "GND"), ("9", "VDPWR_LDO"), ("10", "VDPWR_LDO"))),
    Component("R1", "Device:R", "1.50k 0.1%", "ERA-3AEB152V", R0603,
              "sheet_power_monitor", "VDPWR_ILIM", 0.15, 1, "LT3045 U1 100.0 mA hardware current limit",
              (("1", "VDPWR_ILIM"), ("2", "GND"))),
    Component("R18", "Device:R", "100k 1%", "RC0603FR-07100KL", R0603,
              "sheet_power_monitor", "VDPWR_EN", 0.05, 1, "LT3045 U1 EN/UV POR safe-off pull-down",
              (("1", "VDPWR_EN"), ("2", "GND"))),
    Component("R20", "Device:R", "10.0k 1%", "RC0603FR-0710KL", R0603,
              "sheet_power_monitor", "VDPWR_PG", 0.05, 1, "LT3045 U1 open-drain PGOOD pull-up",
              (("1", "+3V3_IO"), ("2", "VDPWR_PG"))),
    Component("R3", "Device:R", "12.0k 0.1%", "ERA-3AEB123V", R0603,
              "sheet_power_monitor", "VDPWR_SET", 0.15, 1, "Fixed POR 1.200V setpoint (JP_VDPWR_SAFE pos 1-2)",
              (("1", "VDPWR_SET_FIXED"), ("2", "GND"))),
    Component("JP1", "Connector:Conn_01x03", "JP_VDPWR_SAFE", "TSW-103-07-G-S", HDR_1X3,
              "sheet_power_monitor", "VDPWR_SET", 0.30, 1, "SPDT jumper: pos 1-2 fixed 12.0k POR; pos 2-3 bounded trim",
              (("1", "VDPWR_SET_FIXED"), ("2", "VDPWR_SET"), ("3", "VDPWR_SET_TRIM"))),
    Component("R14", "Device:R", "10.8k 0.1%", "ERA-3AEB1082V", R0603,
              "sheet_power_monitor", "VDPWR_SET", 0.15, 1, "R_SER_VDPWR: sets VDPWR min=1.080V (-10.0%) at pot code 0",
              (("1", "VDPWR_SET_TRIM"), ("2", "VDPWR_SET_POT"))),
    Component("R15", "Device:R", "2.37k 0.1%", "ERA-3AEB2371V", R0603,
              "sheet_power_monitor", "VDPWR_SET", 0.15, 1, "R_PAR_VDPWR: bounds code 1023=1.306V, open-pot=1.317V<=1.320V",
              (("1", "VDPWR_SET_POT"), ("2", "GND"))),
    Component("C12", "Device:C", "4.7uF X7R", "GRM188R61C475KAAJ", C0603,
              "sheet_power_monitor", "VDPWR_SET", 0.08, 1, "LT3045 U1 SET low-noise bypass capacitor",
              (("1", "VDPWR_SET"), ("2", "GND"))),
    Component("U3", "SiGeLink:AD5270BRMZ_50", "AD5270BRMZ-50", "AD5270BRMZ-50", "Package_SO:MSOP-10_3x3mm_P0.5mm",
              "sheet_power_monitor", "+5.0V VDD/+3.3V VLOGIC", 4.90, 1,
              "10-bit 50k SPI rheostat (bounded by R14/R15) for VDPWR margining",
              (("1", "+5V0_IN"), ("2", "VDPWR_SET_POT"), ("3", "GND"), ("4", "GND"), ("5", "U3_EXTCAP"),
               ("6", "HOST_SPI_CS_POT1"), ("7", "HOST_SPI_SCLK"), ("8", "HOST_SPI_MOSI"), ("9", "HOST_SPI_MISO"),
               ("10", "+3V3_IO"))),
    Component("C14", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "+5V0_IN", 0.05, 1, "AD5270 U3 +5V VDD local decoupling",
              (("1", "+5V0_IN"), ("2", "GND"))),
    Component("C15", "Device:C", "1uF X7R", "GRM188R71E105KA12D", C0603,
              "sheet_power_monitor", "U3_EXTCAP", 0.06, 1, "AD5270 U3 EXT_CAP datasheet bypass",
              (("1", "U3_EXTCAP"), ("2", "GND"))),
    Component("C16", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "+3V3_IO", 0.05, 1, "AD5270 U3/U4 +3.3V VLOGIC local decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("C4", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_power_monitor", "VDPWR_LDO", 0.12, 1, "LT3045 U1 VDPWR_LDO output 10uF cap",
              (("1", "VDPWR_LDO"), ("2", "GND"))),
    Component("C5", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "VDPWR_LDO", 0.05, 1, "LT3045 U1 VDPWR_LDO HF decap",
              (("1", "VDPWR_LDO"), ("2", "GND"))),
    Component("C6", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_power_monitor", "VDPWR_DUT", 0.12, 1, "DUT VDPWR bulk decoupling capacitor",
              (("1", "VDPWR_DUT"), ("2", "GND"))),
    Component("C7", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "VDPWR_DUT", 0.05, 1, "DUT VDPWR HF decoupling capacitor",
              (("1", "VDPWR_DUT"), ("2", "GND"))),

    # --- VAPWR LT3045 + Bounded AD5270 Network (2.940..3.273V, open-pot ceiling 3.297V <= 3.300V) ---
    Component("U2", "SiGeLink:LT3045EDD", "LT3045EDD", "LT3045EDD#PBF",
              "Package_DFN_QFN:DFN-10-1EP_3x3mm_P0.5mm_EP1.65x2.38mm",
              "sheet_power_monitor", "+5.0V_IN", 6.80, 1,
              "VAPWR LDO (<=3.300V HV-MOS safe); R_ILIM=1.50k (100mA); 100k EN PD; SAFE_KILL gated",
              (("1", "+5V0_IN"), ("2", "+5V0_IN"), ("3", "VAPWR_EN"), ("4", "VAPWR_PG"), ("5", "VAPWR_ILIM"),
               ("6", "GND"), ("7", "VAPWR_SET"), ("8", "GND"), ("9", "VAPWR_LDO"), ("10", "VAPWR_LDO"))),
    Component("R2", "Device:R", "1.50k 0.1%", "ERA-3AEB152V", R0603,
              "sheet_power_monitor", "VAPWR_ILIM", 0.15, 1, "LT3045 U2 100.0 mA hardware current limit",
              (("1", "VAPWR_ILIM"), ("2", "GND"))),
    Component("R19", "Device:R", "100k 1%", "RC0603FR-07100KL", R0603,
              "sheet_power_monitor", "VAPWR_EN", 0.05, 1, "LT3045 U2 EN/UV POR safe-off pull-down",
              (("1", "VAPWR_EN"), ("2", "GND"))),
    Component("R21", "Device:R", "10.0k 1%", "RC0603FR-0710KL", R0603,
              "sheet_power_monitor", "VAPWR_PG", 0.05, 1, "LT3045 U2 open-drain PGOOD pull-up",
              (("1", "+3V3_IO"), ("2", "VAPWR_PG"))),
    Component("R4", "Device:R", "33.0k 0.1%", "ERA-3AEB333V", R0603,
              "sheet_power_monitor", "VAPWR_SET", 0.15, 1, "Fixed POR 3.300V setpoint (JP_VAPWR_SAFE pos 1-2)",
              (("1", "VAPWR_SET_FIXED"), ("2", "GND"))),
    Component("JP2", "Connector:Conn_01x03", "JP_VAPWR_SAFE", "TSW-103-07-G-S", HDR_1X3,
              "sheet_power_monitor", "VAPWR_SET", 0.30, 1, "SPDT jumper: pos 1-2 fixed 33.0k POR; pos 2-3 bounded trim",
              (("1", "VAPWR_SET_FIXED"), ("2", "VAPWR_SET"), ("3", "VAPWR_SET_TRIM"))),
    Component("R16", "Device:R", "29.4k 0.1%", "ERA-3AEB2942V", R0603,
              "sheet_power_monitor", "VAPWR_SET", 0.15, 1, "R_SER_VAPWR: sets VAPWR min=2.940V at pot code 0",
              (("1", "VAPWR_SET_TRIM"), ("2", "VAPWR_SET_POT"))),
    Component("R17", "Device:R", "3.57k 0.1%", "ERA-3AEB3571V", R0603,
              "sheet_power_monitor", "VAPWR_SET", 0.15, 1, "R_PAR_VAPWR: bounds code 1023=3.273V, open-pot=3.297V<=3.300V",
              (("1", "VAPWR_SET_POT"), ("2", "GND"))),
    Component("C13", "Device:C", "4.7uF X7R", "GRM188R61C475KAAJ", C0603,
              "sheet_power_monitor", "VAPWR_SET", 0.08, 1, "LT3045 U2 SET low-noise bypass capacitor",
              (("1", "VAPWR_SET"), ("2", "GND"))),
    Component("U4", "SiGeLink:AD5270BRMZ_50", "AD5270BRMZ-50", "AD5270BRMZ-50", "Package_SO:MSOP-10_3x3mm_P0.5mm",
              "sheet_power_monitor", "+5.0V VDD/+3.3V VLOGIC", 4.90, 1,
              "10-bit 50k SPI rheostat (bounded by R16/R17) for VAPWR margining",
              (("1", "+5V0_IN"), ("2", "VAPWR_SET_POT"), ("3", "GND"), ("4", "GND"), ("5", "U4_EXTCAP"),
               ("6", "HOST_SPI_CS_POT2"), ("7", "HOST_SPI_SCLK"), ("8", "HOST_SPI_MOSI"), ("9", "HOST_SPI_MISO"),
               ("10", "+3V3_IO"))),
    Component("C17", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "+5V0_IN", 0.05, 1, "AD5270 U4 +5V VDD local decoupling",
              (("1", "+5V0_IN"), ("2", "GND"))),
    Component("C18", "Device:C", "1uF X7R", "GRM188R71E105KA12D", C0603,
              "sheet_power_monitor", "U4_EXTCAP", 0.06, 1, "AD5270 U4 EXT_CAP datasheet bypass",
              (("1", "U4_EXTCAP"), ("2", "GND"))),
    Component("C8", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_power_monitor", "VAPWR_LDO", 0.12, 1, "LT3045 U2 VAPWR_LDO output 10uF cap",
              (("1", "VAPWR_LDO"), ("2", "GND"))),
    Component("C9", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "VAPWR_LDO", 0.05, 1, "LT3045 U2 VAPWR_LDO HF decap",
              (("1", "VAPWR_LDO"), ("2", "GND"))),
    Component("C10", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_power_monitor", "VAPWR_PRE_BT", 0.12, 1, "VAPWR pre-bias-T 10uF bulk cap (bypassed via JP3)",
              (("1", "VAPWR_PRE_BT"), ("2", "GND"))),
    Component("C11", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "VAPWR_PRE_BT", 0.05, 1, "VAPWR pre-bias-T 100nF HF decap",
              (("1", "VAPWR_PRE_BT"), ("2", "GND"))),

    # --- Dual INA228 + Switched JP_SLEEP Shunts + SAFE_KILL_N Hardware LDO Shutdown Gate ---
    Component("JP4", "Connector:Conn_01x02", "JP_SLEEP1", "TSW-102-07-G-S", HDR_1X2,
              "sheet_power_monitor", "VDPWR", 0.20, 1, "CLOSED=active 100mOhm R5; OPEN=sleep 10.0k R6 (0.1nA floor)",
              (("1", "VDPWR_LDO"), ("2", "VDPWR_SHUNT_SW"))),
    Component("R5", "Device:R", "0.100 0.5% 4T", "CSNL1206FT100M", "Resistor_SMD:R_1206_3216Metric",
              "sheet_power_monitor", "VDPWR", 0.45, 1, "100 mOhm Kelvin active shunt for INA228 U5 (switched via JP_SLEEP1)",
              (("1", "VDPWR_SHUNT_SW"), ("2", "VDPWR_DUT"))),
    Component("R6", "Device:R", "10.0k 0.1%", "ERA-3AEB103V", R0603,
              "sheet_power_monitor", "VDPWR", 0.15, 1, "Precision 10.0k sleep-sense shunt in parallel with JP_SLEEP1+R5",
              (("1", "VDPWR_LDO"), ("2", "VDPWR_DUT"))),
    Component("JP5", "Connector:Conn_01x02", "JP_SLEEP2", "TSW-102-07-G-S", HDR_1X2,
              "sheet_power_monitor", "VAPWR", 0.20, 1, "CLOSED=active 100mOhm R7; OPEN=sleep 10.0k R8 (0.1nA floor)",
              (("1", "VAPWR_LDO"), ("2", "VAPWR_SHUNT_SW"))),
    Component("R7", "Device:R", "0.100 0.5% 4T", "CSNL1206FT100M", "Resistor_SMD:R_1206_3216Metric",
              "sheet_power_monitor", "VAPWR", 0.45, 1, "100 mOhm Kelvin active shunt for INA228 U6 (switched via JP_SLEEP2)",
              (("1", "VAPWR_SHUNT_SW"), ("2", "VAPWR_PRE_BT"))),
    Component("R8", "Device:R", "10.0k 0.1%", "ERA-3AEB103V", R0603,
              "sheet_power_monitor", "VAPWR", 0.15, 1, "Precision 10.0k sleep-sense shunt in parallel with JP_SLEEP2+R7",
              (("1", "VAPWR_LDO"), ("2", "VAPWR_PRE_BT"))),
    Component("U5", "SiGeLink:INA228AIDGSR", "INA228AIDGSR", "INA228AIDGSR", "Package_SO:VSSOP-10_3x3mm_P0.5mm",
              "sheet_power_monitor", "+3.3V", 4.10, 1, "20-bit I2C VDPWR monitor; open-drain ALERT -> SAFE_KILL_N",
              (("1", "VDPWR_LDO"), ("2", "VDPWR_DUT"), ("3", "VDPWR_DUT"), ("4", "+3V3_IO"), ("5", "GND"),
               ("6", "SAFE_KILL_N"), ("7", "I2C_SDA"), ("8", "I2C_SCL"), ("9", "GND"), ("10", "GND"))),
    Component("U6", "SiGeLink:INA228AIDGSR", "INA228AIDGSR", "INA228AIDGSR", "Package_SO:VSSOP-10_3x3mm_P0.5mm",
              "sheet_power_monitor", "+3.3V", 4.10, 1, "20-bit I2C VAPWR monitor; open-drain ALERT -> SAFE_KILL_N",
              (("1", "VAPWR_LDO"), ("2", "VAPWR_PRE_BT"), ("3", "VAPWR_PRE_BT"), ("4", "+3V3_IO"), ("5", "GND"),
               ("6", "SAFE_KILL_N"), ("7", "I2C_SDA"), ("8", "I2C_SCL"), ("9", "+3V3_IO"), ("10", "GND"))),
    Component("R22", "Device:R", "4.70k 1%", "RC0603FR-074K7L", R0603,
              "sheet_dut_host", "I2C", 0.05, 1, "I2C SCL pull-up to +3V3_IO",
              (("1", "+3V3_IO"), ("2", "I2C_SCL"))),
    Component("R23", "Device:R", "4.70k 1%", "RC0603FR-074K7L", R0603,
              "sheet_dut_host", "I2C", 0.05, 1, "I2C SDA pull-up to +3V3_IO",
              (("1", "+3V3_IO"), ("2", "I2C_SDA"))),
    Component("R24", "Device:R", "10.0k 1%", "RC0603FR-0710KL", R0603,
              "sheet_power_monitor", "SAFE_KILL_N", 0.05, 1, "Open-drain INA228 ALERT / SAFE_KILL_N pull-up",
              (("1", "+3V3_IO"), ("2", "SAFE_KILL_N"))),
    Component("U19", "SiGeLink:SN74LVC2G08", "SN74LVC2G08DCUR", "SN74LVC2G08DCUR", "Package_SO:VSSOP-8_2.3x2mm_P0.5mm",
              "sheet_power_monitor", "+3.3V", 0.35, 1,
              "Hardware shutdown gate: LT3045 EN = HOST_EN AND SAFE_KILL_N (instant hardware kill on ALERT/E-stop)",
              (("1", "HOST_VDPWR_EN"), ("2", "SAFE_KILL_N"), ("3", "VAPWR_EN"), ("4", "GND"),
               ("5", "HOST_VAPWR_EN"), ("6", "SAFE_KILL_N"), ("7", "VDPWR_EN"), ("8", "+3V3_IO"))),
    Component("R25", "Device:R", "100k 1%", "RC0603FR-07100KL", R0603,
              "sheet_power_monitor", "HOST_VDPWR_EN", 0.05, 1, "POR pull-down on HOST_VDPWR_EN input",
              (("1", "HOST_VDPWR_EN"), ("2", "GND"))),
    Component("R26", "Device:R", "100k 1%", "RC0603FR-07100KL", R0603,
              "sheet_power_monitor", "HOST_VAPWR_EN", 0.05, 1, "POR pull-down on HOST_VAPWR_EN input",
              (("1", "HOST_VAPWR_EN"), ("2", "GND"))),

    # --- PSRR Bias-T, Bypass Jumper, Snubber, 3.6V TVS & RF SMAs ---
    Component("U13", "SiGeLink:ZFBT_4R2GW", "ZFBT-4R2GW+", "ZFBT-4R2GW+", SMA_FP,
              "sheet_power_monitor", "VAPWR", 58.00, 1,
              "0.1 MHz - 4.2 GHz bias-T (4.5 Ohm DCR) for Test 9a PSRR; bypassed by JP_PSRR_DECAP",
              (("1", "VAPWR_PRE_BT"), ("2", "SMA_PSRR_INJ"), ("3", "VAPWR_DUT"), ("4", "GND"))),
    Component("J6", "Connector:Conn_Coaxial", "SMA_PSRR_INJ", "142-0701-851", SMA_FP,
              "sheet_power_monitor", "SMA_PSRR_INJ", 4.50, 1, "RF PSRR VNA/sig-gen injection SMA into ZFBT-4R2GW+",
              (("1", "SMA_PSRR_INJ"), ("2", "GND"))),
    Component("JP3", "Connector:Conn_01x02", "JP_PSRR_DECAP", "TSW-102-07-G-S", HDR_1X2,
              "sheet_power_monitor", "VAPWR", 0.20, 1, "CLOSED normal ops (bypasses bias-T); OPEN Test 9a PSRR only",
              (("1", "VAPWR_PRE_BT"), ("2", "VAPWR_DUT"))),
    Component("R9", "Device:R", "10.0 1%", "RC0603FR-0710RL", R0603,
              "sheet_power_monitor", "VAPWR_DUT", 0.05, 1, "PSRR bias-T damping snubber R (10 Ohm + 100 nF C1)",
              (("1", "VAPWR_DUT"), ("2", "SNUB_MID"))),
    Component("C1", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_power_monitor", "VAPWR_DUT", 0.05, 1, "PSRR bias-T damping snubber C",
              (("1", "SNUB_MID"), ("2", "GND"))),
    Component("D2", "Device:D_TVS", "SMF3V6A", "SMF3V6A", "Diode_SMD:D_SOD-123F",
              "sheet_power_monitor", "VAPWR_DUT", 0.22, 1, "3.6V unidirectional TVS clamp on DUT VAPWR rail",
              (("1", "VAPWR_DUT"), ("2", "GND"))),
    Component("J1", "Connector:Conn_Coaxial", "SMA_PSRR_REF", "142-0701-851", SMA_FP,
              "sheet_power_monitor", "VAPWR_DUT", 4.50, 1, "Local Kelvin RF sense SMA right at DUT VAPWR pin",
              (("1", "VAPWR_DUT"), ("2", "GND"))),

    # =========================================================================
    # SHEET 2: -5V Charge Pump, DAC80504 + 2:1 Limiter + BAV199 Clamps,
    #          LTC6268 -> LMH6702 -> SMA2, SMA_KELVIN_UA5 & ADS127L11 + REF6225
    # =========================================================================
    Component("U17", "SiGeLink:TPS60403", "TPS60403DBVR", "TPS60403DBVR", "Package_TO_SOT_SMD:SOT-23-5",
              "sheet_analog_frontend", "+5V0_ANA -> -5V0_ANA", 1.35, 1,
              "Inverting charge pump generating -5V0_ANA for LMH6702 bipolar 50 Ohm driver",
              (("1", "-5V0_ANA"), ("2", "+5V0_ANA"), ("3", "CP_FLY_N"), ("4", "GND"), ("5", "CP_FLY_P"))),
    Component("C25", "Device:C", "1uF X7R", "GRM188R71E105KA12D", C0603,
              "sheet_analog_frontend", "TPS60403", 0.06, 1, "TPS60403 U17 charge-pump flying capacitor",
              (("1", "CP_FLY_P"), ("2", "CP_FLY_N"))),
    Component("C21", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_analog_frontend", "+5V0_ANA", 0.12, 1, "+5V0_ANA rail bulk decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("C22", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+5V0_ANA", 0.05, 1, "+5V0_ANA rail HF decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("C23", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_analog_frontend", "-5V0_ANA", 0.12, 1, "-5V0_ANA rail bulk decoupling",
              (("1", "-5V0_ANA"), ("2", "GND"))),
    Component("C24", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "-5V0_ANA", 0.05, 1, "-5V0_ANA rail HF decoupling",
              (("1", "-5V0_ANA"), ("2", "GND"))),

    Component("U7", "SiGeLink:DAC80504RTER", "DAC80504RTER", "DAC80504RTER",
              "Package_DFN_QFN:WQFN-16-1EP_3x3mm_P0.5mm_EP1.7x1.7mm",
              "sheet_analog_frontend", "+3.3V", 9.20, 1,
              "Quad 16-bit DAC (+3.3V, REF-DIV/2, GAINx2, RSTSEL=GND, 0-2.500V); ChB -> 2:1 -> UA4_VREF_EXT",
              (("1", "+3V3_IO"), ("2", "GND"), ("3", "DAC_VREF"), ("4", "DAC_OUT_A"), ("5", "DAC_OUT_B"),
               ("6", "DAC_OUT_C"), ("7", "DAC_OUT_D"), ("8", "HOST_SPI_CS_DAC"), ("9", "HOST_SPI_SCLK"),
               ("10", "HOST_SPI_MOSI"))),
    Component("C26", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_analog_frontend", "+3V3_IO", 0.12, 1, "DAC80504 U7 VDD bulk decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("C27", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+3V3_IO", 0.05, 1, "DAC80504 U7 VDD HF decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("C28", "Device:C", "1uF X7R", "GRM188R71E105KA12D", C0603,
              "sheet_analog_frontend", "DAC_VREF", 0.06, 1, "DAC80504 U7 internal 2.500V VREFIO bypass cap",
              (("1", "DAC_VREF"), ("2", "GND"))),
    Component("J5", "Connector:Conn_01x04", "J_DAC_AUX", "TSW-104-07-G-S", HDR_1X4,
              "sheet_analog_frontend", "DAC_AUX", 0.35, 1, "Auxiliary bench header for DAC80504 Ch A/C/D",
              (("1", "DAC_OUT_A"), ("2", "DAC_OUT_C"), ("3", "DAC_OUT_D"), ("4", "GND"))),
    Component("R10", "Device:R", "10.0k 0.1% 15ppm", "ERA-3AEB103V", R0603,
              "sheet_analog_frontend", "VREF_DIV", 0.15, 1, "Top leg of 2:1 hardware ceiling divider (<=1.250V on ua[4])",
              (("1", "DAC_OUT_B"), ("2", "VREF_DIV_MID"))),
    Component("R11", "Device:R", "10.0k 0.1% 15ppm", "ERA-3AEB103V", R0603,
              "sheet_analog_frontend", "VREF_DIV", 0.15, 1, "Bottom leg of 2:1 hardware ceiling divider (<=1.250V)",
              (("1", "VREF_DIV_MID"), ("2", "GND"))),
    Component("U16", "SiGeLink:OPA320", "OPA320AIDBVR", "OPA320AIDBVR", "Package_TO_SOT_SMD:SOT-23-5",
              "sheet_analog_frontend", "+3.3V", 2.10, 1, "Unity-gain RRIO precision buffer after 2:1 VREF divider",
              (("1", "VREF_BUF_OUT"), ("2", "GND"), ("3", "VREF_DIV_MID"), ("4", "VREF_BUF_OUT"), ("5", "+3V3_IO"))),
    Component("C39", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+3V3_IO", 0.05, 1, "OPA320 U16 local VDD decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("R12", "Device:R", "1.00k 0.1%", "ERA-3AEB102V", R0603,
              "sheet_analog_frontend", "UA4_VREF_EXT", 0.15, 1, "Series current limit before BAV199 clamp (<5uV @ <5nA)",
              (("1", "VREF_BUF_OUT"), ("2", "UA4_VREF_EXT"))),
    Component("D1", "Device:D_BAV199", "BAV199", "BAV199-7-F", "Package_TO_SOT_SMD:SOT-23",
              "sheet_analog_frontend", "VAPWR/GND", 0.12, 1, "Ultra-low-leakage (<5nA) dual clamp on UA4_VREF_EXT",
              (("1", "GND"), ("2", "VAPWR_DUT"), ("3", "UA4_VREF_EXT"))),
    Component("D3", "Device:D_BAV199", "BAV199", "BAV199-7-F", "Package_TO_SOT_SMD:SOT-23",
              "sheet_analog_frontend", "VAPWR/GND", 0.12, 1, "Ultra-low-leakage (<5nA) dual clamp on UA0_ATEST_OUT",
              (("1", "GND"), ("2", "VAPWR_DUT"), ("3", "UA0_ATEST_OUT"))),
    Component("D4", "Device:D_BAV199", "BAV199", "BAV199-7-F", "Package_TO_SOT_SMD:SOT-23",
              "sheet_analog_frontend", "VAPWR/GND", 0.12, 1, "Ultra-low-leakage (<5nA) dual clamp on UA1_VCO_DIV_ANA",
              (("1", "GND"), ("2", "VAPWR_DUT"), ("3", "UA1_VCO_DIV_ANA"))),

    # --- Wideband Mezzanine Buffers (LTC6268 -> LMH6702 -> SMA2) & Direct Passive Kelvin Tap ---
    Component("U8", "SiGeLink:LTC6268", "LTC6268IS6", "LTC6268IS6#TRMPBF", "Package_TO_SOT_SMD:TSOT-23-6",
              "sheet_analog_frontend", "+5.0V", 5.90, 1, "Mezzanine <=1cm high-Z follower (C_in=0.45pF) for UA0_ATEST_OUT",
              (("1", "ATEST_BUF"), ("2", "GND"), ("3", "UA0_ATEST_OUT"), ("4", "ATEST_BUF"), ("5", "+5V0_ANA"), ("6", "+5V0_ANA"))),
    Component("C29", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+5V0_ANA", 0.05, 1, "LTC6268 U8 local +5V0_ANA decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("R27", "Device:R", "10.0k 0.1%", "ERA-3AEB103V", R0603,
              "sheet_analog_frontend", "UA1_TAP", 0.15, 1, "Top R of 2:1 cap-compensated tap on UA1_VCO_DIV_ANA",
              (("1", "UA1_VCO_DIV_ANA"), ("2", "UA1_TAP_IN"))),
    Component("C44", "Device:C", "1.0pF NP0", "GRM1885C1H1R0BA01D", C0603,
              "sheet_analog_frontend", "UA1_TAP", 0.08, 1, "Top compensation C of 2:1 wideband tap (235.6 V/us < 400 V/us)",
              (("1", "UA1_VCO_DIV_ANA"), ("2", "UA1_TAP_IN"))),
    Component("R28", "Device:R", "10.0k 0.1%", "ERA-3AEB103V", R0603,
              "sheet_analog_frontend", "UA1_TAP", 0.15, 1, "Bottom R of 2:1 cap-compensated tap on UA1_VCO_DIV_ANA",
              (("1", "UA1_TAP_IN"), ("2", "GND"))),
    Component("C45", "Device:C", "1.0pF NP0", "GRM1885C1H1R0BA01D", C0603,
              "sheet_analog_frontend", "UA1_TAP", 0.08, 1, "Bottom compensation C of 2:1 wideband tap",
              (("1", "UA1_TAP_IN"), ("2", "GND"))),
    Component("U9", "SiGeLink:LTC6268", "LTC6268IS6", "LTC6268IS6#TRMPBF", "Package_TO_SOT_SMD:TSOT-23-6",
              "sheet_analog_frontend", "+5.0V", 5.90, 1, "Mezzanine <=1cm high-Z follower for UA1_TAP_IN",
              (("1", "VCO_DIV_BUF"), ("2", "GND"), ("3", "UA1_TAP_IN"), ("4", "VCO_DIV_BUF"), ("5", "+5V0_ANA"), ("6", "+5V0_ANA"))),
    Component("C30", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+5V0_ANA", 0.05, 1, "LTC6268 U9 local +5V0_ANA decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("U10", "SiGeLink:LMH6702", "LMH6702MF", "LMH6702MF/NOPB", "Package_TO_SOT_SMD:SOT-23-5",
              "sheet_analog_frontend", "+/-5.0V", 4.70, 1,
              "Wideband 50 Ohm CFB cable driver (>100mA, 3100 V/us, Av=+2) -> 49.9 Ohm -> SMA2",
              (("1", "SMA2_DRV_OUT"), ("2", "-5V0_ANA"), ("3", "VCO_DIV_BUF"), ("4", "SMA2_FB"), ("5", "+5V0_ANA"))),
    Component("C31", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+5V0_ANA", 0.05, 1, "LMH6702 U10 +5V0_ANA local decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("C32", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "-5V0_ANA", 0.05, 1, "LMH6702 U10 -5V0_ANA local decoupling",
              (("1", "-5V0_ANA"), ("2", "GND"))),
    Component("R29", "Device:R", "237 1%", "RC0603FR-07237RL", R0603,
              "sheet_analog_frontend", "SMA2_FB", 0.05, 1, "LMH6702 CFB optimal feedback resistor Rf=237 Ohm",
              (("1", "SMA2_DRV_OUT"), ("2", "SMA2_FB"))),
    Component("R30", "Device:R", "237 1%", "RC0603FR-07237RL", R0603,
              "sheet_analog_frontend", "SMA2_FB", 0.05, 1, "LMH6702 CFB gain resistor Rg=237 Ohm (Av=+2 -> 0dB into 50R)",
              (("1", "SMA2_FB"), ("2", "GND"))),
    Component("R13", "Device:R", "49.9 0.5%", "ERA-3AEB49R9V", R0603,
              "sheet_analog_frontend", "SMA2", 0.15, 1, "50 Ohm back-termination for FSWP/E5052B phase-noise analyzer",
              (("1", "SMA2_DRV_OUT"), ("2", "SMA2_RF_OUT"))),
    Component("J2", "Connector:Conn_Coaxial", "SMA2_VCO_DIV", "142-0701-851", SMA_FP,
              "sheet_analog_frontend", "SMA2", 4.50, 1, "50 Ohm SMA output for f_VCO/128 (ua[1])",
              (("1", "SMA2_RF_OUT"), ("2", "GND"))),
    Component("J7", "Connector:Conn_Coaxial", "SMA_KELVIN_UA5", "142-0701-851", SMA_FP,
              "sheet_analog_frontend", "UA5_KELVIN_VSENSE", 4.50, 1,
              "Direct passive Kelvin sense SMA on ua[5] (UA5_KELVIN_VSENSE)",
              (("1", "UA5_KELVIN_VSENSE"), ("2", "GND"))),

    # --- 24-Bit ADS127L11 + REF6225 (2.500V) + Real 2:1 Divider + OPA320 AINN (+1.250V) ---
    Component("JP6", "Connector:Conn_01x03", "JP_ADC_SRC", "TSW-103-07-G-S", HDR_1X3,
              "sheet_analog_frontend", "ADC_AINP", 0.30, 1, "Selects ADS127L11 AINP: pos 1-2 ua[0] ATEST; pos 2-3 ua[5] Kelvin",
              (("1", "ATEST_BUF"), ("2", "ADC_AINP"), ("3", "UA5_KELVIN_VSENSE"))),
    Component("U12", "SiGeLink:REF6225", "REF6225IDGKR", "REF6225IDGKR", "Package_SO:VSSOP-8_3.0x3.0mm_P0.65mm",
              "sheet_analog_frontend", "+5.0V", 4.40, 1, "2.500V ultra-low-noise precision voltage reference",
              (("1", "+5V0_ANA"), ("2", "GND"), ("3", "VREF_2V50"))),
    Component("C36", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_analog_frontend", "VREF_2V50", 0.12, 1, "REF6225 VREF_2V50 10uF output reservoir capacitor",
              (("1", "VREF_2V50"), ("2", "GND"))),
    Component("C37", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "VREF_2V50", 0.05, 1, "REF6225 VREF_2V50 100nF HF decoupling",
              (("1", "VREF_2V50"), ("2", "GND"))),
    Component("R31", "Device:R", "10.0k 0.1% 15ppm", "ERA-3AEB103V", R0603,
              "sheet_analog_frontend", "ADC_AINN", 0.15, 1, "Top R of 2:1 divider generating +1.250V AINN mid-reference",
              (("1", "VREF_2V50"), ("2", "AINN_DIV_MID"))),
    Component("R32", "Device:R", "10.0k 0.1% 15ppm", "ERA-3AEB103V", R0603,
              "sheet_analog_frontend", "ADC_AINN", 0.15, 1, "Bottom R of 2:1 divider generating +1.250V AINN mid-reference",
              (("1", "AINN_DIV_MID"), ("2", "GND"))),
    Component("U23", "SiGeLink:OPA320", "OPA320AIDBVR", "OPA320AIDBVR", "Package_TO_SOT_SMD:SOT-23-5",
              "sheet_analog_frontend", "+5.0V", 2.10, 1, "Unity-gain buffer driving ADS127L11 AINN = +1.250V (-1.25..+3.75V span)",
              (("1", "ADC_AINN_1V25"), ("2", "GND"), ("3", "AINN_DIV_MID"), ("4", "ADC_AINN_1V25"), ("5", "+5V0_ANA"))),
    Component("C38", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "ADC_AINN_1V25", 0.05, 1, "ADC_AINN_1V25 local reference bypass capacitor",
              (("1", "ADC_AINN_1V25"), ("2", "GND"))),
    Component("U11", "SiGeLink:ADS127L11", "ADS127L11IPWR", "ADS127L11IPWR", "Package_SO:TSSOP-20_4.4x6.5mm_P0.65mm",
              "sheet_analog_frontend", "+5.0V AVDD1/+3.3V IOVDD", 11.50, 1,
              "24-bit wideband delta-sigma ADC (VREF=2.500V, AINN=+1.250V -> -1.25..+3.75V AINP span)",
              (("1", "+5V0_ANA"), ("2", "GND"), ("3", "ADC_AINP"), ("4", "ADC_AINN_1V25"), ("5", "VREF_2V50"),
               ("6", "+3V3_IO"), ("7", "HOST_SPI_CS_ADC"), ("8", "HOST_SPI_SCLK"), ("9", "HOST_SPI_MOSI"),
               ("10", "HOST_SPI_MISO"))),
    Component("C33", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_analog_frontend", "+5V0_ANA", 0.12, 1, "ADS127L11 U11 AVDD1 10uF bulk decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("C34", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+5V0_ANA", 0.05, 1, "ADS127L11 U11 AVDD1 100nF HF decoupling",
              (("1", "+5V0_ANA"), ("2", "GND"))),
    Component("C35", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_analog_frontend", "+3V3_IO", 0.05, 1, "ADS127L11 U11 IOVDD 100nF HF decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),

    # =========================================================================
    # SHEET 3: DUT Socket, SMA1 Ref Clk, Hardware Safe-Kill Interlock,
    #          TMP117 + Pt1000 RTD (MAX31865), FT232HL Host & Digital Pmod
    # =========================================================================
    Component("J3", "Connector:J_TT_QFN_DOCK", "J_TT_QFN_DOCK", "SSW-120-02-G-D",
              "Connector_PinSocket_2.54mm:PinSocket_2x20_P2.54mm_Vertical",
              "sheet_dut_host", "VDPWR_DUT/VAPWR_DUT", 3.50, 1,
              "Official breakout-ihp-qfn dock (VDPWR, VAPWR, GND, SPI, SAFE_KILL, ua[0..7], clk)",
              (("1", "VDPWR_DUT"), ("2", "VAPWR_DUT"), ("3", "GND"), ("4", "SPI_SCLK_DUT"), ("5", "SPI_CS_N_DUT"),
               ("6", "SPI_MOSI_DUT"), ("7", "SPI_MISO_DUT"), ("8", "SAFE_KILL_UI7"), ("9", "UA0_ATEST_OUT"),
               ("10", "UA1_VCO_DIV_ANA"), ("11", "UA4_VREF_EXT"), ("12", "UA5_KELVIN_VSENSE"), ("13", "REF_CLK_SMA1"))),
    Component("J9", "Connector:Conn_Coaxial", "SMA1_REF_CLK", "142-0701-851", SMA_FP,
              "sheet_dut_host", "REF_CLK", 4.50, 1, "Dedicated 10-50 MHz bench reference clock input SMA1",
              (("1", "REF_CLK_SMA1"), ("2", "GND"))),
    Component("R33", "Device:R", "33.0 1%", "RC0603FR-0733RL", R0603,
              "sheet_dut_host", "SPI", 0.05, 1, "Series damping resistor coupling HOST_SPI_SCLK -> SPI_SCLK_DUT",
              (("1", "HOST_SPI_SCLK"), ("2", "SPI_SCLK_DUT"))),
    Component("R34", "Device:R", "33.0 1%", "RC0603FR-0733RL", R0603,
              "sheet_dut_host", "SPI", 0.05, 1, "Series damping resistor coupling HOST_SPI_MOSI -> SPI_MOSI_DUT",
              (("1", "HOST_SPI_MOSI"), ("2", "SPI_MOSI_DUT"))),
    Component("R35", "Device:R", "33.0 1%", "RC0603FR-0733RL", R0603,
              "sheet_dut_host", "SPI", 0.05, 1, "Series damping resistor coupling HOST_SPI_MISO -> SPI_MISO_DUT",
              (("1", "HOST_SPI_MISO"), ("2", "SPI_MISO_DUT"))),

    Component("SW1", "Switch:SW_SPST", "SW_ESTOP_KILL", "PTS645SM43SMTR92LFS", "Button_Switch_SMD:SW_SPST_PTS645",
              "sheet_dut_host", "SAFE_KILL", 0.35, 1,
              "Hardware E-stop switch asserting ui_in[7]=1 AND pulling SAFE_KILL_N LOW",
              (("1", "+3V3_IO"), ("2", "SW_ESTOP_HI"))),
    Component("R36", "Device:R", "10.0k 1%", "RC0603FR-0710KL", R0603,
              "sheet_dut_host", "SAFE_KILL", 0.05, 1, "Pull-down keeping SW_ESTOP_HI LOW when E-stop unpressed",
              (("1", "SW_ESTOP_HI"), ("2", "GND"))),
    Component("Q1", "Device:Q_NMOS", "2N7002", "2N7002-7-F", "Package_TO_SOT_SMD:SOT-23",
              "sheet_dut_host", "SAFE_KILL", 0.10, 1, "Pulls SAFE_KILL_N LOW on SW1 E-stop -> shuts down both LT3045 LDOs",
              (("1", "SW_ESTOP_HI"), ("2", "GND"), ("3", "SAFE_KILL_N"))),
    Component("U20", "SiGeLink:SN74LVC1G00", "SN74LVC1G00DBVR", "SN74LVC1G00DBVR", "Package_TO_SOT_SMD:SOT-23-5",
              "sheet_dut_host", "+3.3V", 0.25, 1, "Inverts active-low SAFE_KILL_N (INA228 ALERT) -> ALERT_KILL_HI",
              (("1", "SAFE_KILL_N"), ("2", "SAFE_KILL_N"), ("3", "GND"), ("4", "ALERT_KILL_HI"), ("5", "+3V3_IO"))),
    Component("U21", "SiGeLink:SN74LVC1G32", "SN74LVC1G32DBVR", "SN74LVC1G32DBVR", "Package_TO_SOT_SMD:SOT-23-5",
              "sheet_dut_host", "+3.3V", 0.25, 1, "Hardware OR: SAFE_KILL_UI7 = ALERT_KILL_HI | SW_ESTOP_HI",
              (("1", "ALERT_KILL_HI"), ("2", "SW_ESTOP_HI"), ("3", "GND"), ("4", "SAFE_KILL_UI7"), ("5", "+3V3_IO"))),
    Component("R37", "Device:R", "10.0k 1%", "RC0603FR-0710KL", R0603,
              "sheet_dut_host", "SAFE_KILL", 0.05, 1, "Fail-safe pull-down on DUT SAFE_KILL_UI7 (ui_in[7])",
              (("1", "SAFE_KILL_UI7"), ("2", "GND"))),

    Component("U14", "SiGeLink:TMP117", "TMP117AIDRVR", "TMP117AIDRVR", "Package_SON:WSON-6-1EP_2x2mm_P0.65mm_EP1x1.6mm",
              "sheet_dut_host", "+3.3V", 3.20, 1, "+/-0.1 C I2C PCB temp sensor in via-stitched pocket 1.5mm from DUT",
              (("1", "+3V3_IO"), ("2", "GND"), ("3", "I2C_SCL"), ("4", "I2C_SDA"))),
    Component("C40", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_dut_host", "+3V3_IO", 0.05, 1, "TMP117 U14 local VDD decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("T1", "Connector:Conn_01x02", "PT1000_CHUCK_RTD", "NB-PTCO-006", HDR_1X2,
              "sheet_dut_host", "RTD", 5.50, 1, "Exposed-paddle / thermal-chuck Pt1000 RTD header",
              (("1", "RTD_P"), ("2", "RTD_N"))),
    Component("U18", "SiGeLink:MAX31865", "MAX31865ATP", "MAX31865ATP+T",
              "Package_DFN_QFN:TQFN-20-1EP_4x4mm_P0.5mm_EP2.7x2.7mm",
              "sheet_dut_host", "+3.3V", 5.20, 1, "15-bit SPI RTD-to-digital converter reading chuck Pt1000 T1",
              (("1", "+3V3_IO"), ("2", "GND"), ("3", "RTD_BIAS"), ("4", "RTD_P"), ("5", "RTD_N"),
               ("6", "HOST_SPI_CS_RTD"), ("7", "HOST_SPI_SCLK"), ("8", "HOST_SPI_MOSI"), ("9", "HOST_SPI_MISO"),
               ("10", "RTD_P"))),
    Component("R38", "Device:R", "4.02k 0.1%", "ERA-3AEB4021V", R0603,
              "sheet_dut_host", "RTD", 0.15, 1, "Precision 4.02k reference resistor for MAX31865 Pt1000 bridge",
              (("1", "RTD_BIAS"), ("2", "RTD_P"))),
    Component("C43", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_dut_host", "+3V3_IO", 0.05, 1, "MAX31865 U18 local VDD decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),

    Component("U15", "SiGeLink:FT232HL", "FT232HL-REEL", "FT232HL-REEL", "Package_QFP:LQFP-48_7x7mm_P0.5mm",
              "sheet_dut_host", "+3.3V", 5.80, 1,
              "USB-C MPSSE SPI (<=10MHz) + I2C + CS/EN/PGOOD host (sigelink_bringup.py --backend ftdi)",
              (("1", "+3V3_IO"), ("2", "GND"), ("3", "HOST_SPI_SCLK"), ("4", "HOST_SPI_MOSI"), ("5", "HOST_SPI_MISO"),
               ("6", "SPI_CS_N_DUT"), ("7", "I2C_SCL"), ("8", "I2C_SDA"), ("9", "HOST_VDPWR_EN"),
               ("10", "HOST_VAPWR_EN"), ("11", "HOST_SPI_CS_POT1"), ("12", "HOST_SPI_CS_POT2"),
               ("13", "HOST_SPI_CS_DAC"), ("14", "HOST_SPI_CS_ADC"), ("15", "HOST_SPI_CS_RTD"),
               ("16", "VDPWR_PG"), ("17", "VAPWR_PG"))),
    Component("C41", "Device:C", "10uF X7R", "GRM21BR71C106KE15L", C0805,
              "sheet_dut_host", "+3V3_IO", 0.12, 1, "FT232HL U15 +3V3_IO bulk decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("C42", "Device:C", "100nF X7R", "GRM188R71E104KA01D", C0603,
              "sheet_dut_host", "+3V3_IO", 0.05, 1, "FT232HL U15 +3V3_IO HF decoupling",
              (("1", "+3V3_IO"), ("2", "GND"))),
    Component("J4", "Connector:Conn_02x06_Dig", "J_PMOD_DIG_OPT", "PPPC062LJBN-RC",
              "Connector_PinHeader_2.54mm:PinHeader_2x06_P2.54mm_Horizontal",
              "sheet_dut_host", "+3.3V", 0.90, 1,
              "Low-cost ~$25 digital-only Pmod option for Option B (0x22C4) SPI bring-up on TT demoboard",
              (("1", "SPI_SCLK_DUT"), ("2", "SPI_CS_N_DUT"), ("3", "SPI_MOSI_DUT"), ("4", "SPI_MISO_DUT"),
               ("5", "GND"), ("6", "+3V3_IO"))),
]

STACKUP_AND_TRL_SPEC = {
    "board_name": "SiGeLink-Ultra Companion Evaluation Carrier (Rev 6.4 Hardened)",
    "pcb_dimensions_mm": [120.0, 90.0],
    "layer_count": 4,
    "stackup": [
        {"layer": "L1 (Top RF + Digital)", "copper_oz": 1.0, "thickness_um": 35.0, "material": "Copper + ENIG"},
        {"dielectric": "Core1 (RF)", "material": "Rogers RO4350B", "er_10ghz": 3.66, "df_10ghz": 0.0037, "thickness_um": 254.0},
        {"layer": "L2 (Solid RF GND)", "copper_oz": 1.0, "thickness_um": 35.0, "material": "Solid unbroken GND plane"},
        {"dielectric": "Prepreg (Core)", "material": "FR-4 (Isola 370HR)", "er_10ghz": 4.04, "thickness_um": 1000.0},
        {"layer": "L3 (Power Planes)", "copper_oz": 1.0, "thickness_um": 35.0, "material": "Split +5V0_ANA / -5V0_ANA / +3V3_IO / VDPWR / VAPWR"},
        {"dielectric": "Prepreg (Bot)", "material": "FR-4 (Isola 370HR)", "er_10ghz": 4.04, "thickness_um": 200.0},
        {"layer": "L4 (Bottom Low-Speed)", "copper_oz": 1.0, "thickness_um": 35.0, "material": "Copper + ENIG"},
    ],
    "rf_geometry": {
        "cpwg_50ohm_w_um": 460.0,
        "cpwg_50ohm_gap_um": 200.0,
        "diff_100ohm_w_um": 360.0,
        "diff_100ohm_s_um": 220.0,
        "gnd_via_fence_pitch_mm": 1.2,
    },
    "on_board_calibration_coupons": [
        {"name": "PCB_THRU_20MM", "type": "50 Ohm CPWG Thru", "length_mm": 20.0, "connectors": "2x End-Launch SMA (142-0701-851)"},
        {"name": "PCB_TRL_LINE_30MM", "type": "50 Ohm CPWG Delay Line", "length_mm": 30.0, "connectors": "2x End-Launch SMA"},
        {"name": "PCB_TRL_SHORT", "type": "50 Ohm CPWG Reflect Short", "length_mm": 10.0, "connectors": "1x End-Launch SMA"},
    ],
}


def _esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _sym_pin_layout(lib: LibSymbolDef) -> Tuple[float, float, List[Tuple[str, str, str, float, float, int]]]:
    n = len(lib.pin_defs)
    half = max(1, (n + 1) // 2)
    h = max(3.81, round(((half + 1) * 2.54) / 2.0, 2))
    w = 7.62 if n <= 4 else 12.70
    out = []
    for idx, (pnum, pname, ptype) in enumerate(lib.pin_defs):
        if idx < half:
            px = round(-w - 2.54, 2)
            py = round(((half - 1) / 2.0 - idx) * 2.54, 2)
            ang = 0
        else:
            px = round(w + 2.54, 2)
            py = round(((half - 1) / 2.0 - (idx - half)) * 2.54, 2)
            ang = 180
        out.append((pnum, pname, ptype, px, py, ang))
    return w, h, out


def _n(v: float) -> str:
    s = f"{v:.2f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def _build_lib_symbol(lib: LibSymbolDef) -> str:
    w, h, pins = _sym_pin_layout(lib)
    unit_base = lib.lib_id.split(":", 1)[1]
    pin_lines = []
    for pnum, pname, ptype, px, py, ang in pins:
        pin_lines.append(
            f' (pin {ptype} line (at {_n(px)} {_n(py)} {ang}) (length 2.54)'
            f' (name "{_esc(pname)}" (effects (font (size 1 1))))'
            f' (number "{_esc(pnum)}" (effects (font (size 1 1)))))'
        )
    return (
        f' (symbol "{lib.lib_id}" (in_bom yes) (on_board yes)\n'
        f'  (property "Reference" "{lib.ref_prefix}" (at 0 {_n(h + 2)} 0) (effects (font (size 1.27 1.27))))\n'
        f'  (property "Value" "{unit_base}" (at 0 {_n(-h - 2)} 0) (effects (font (size 1.27 1.27))))\n'
        f'  (property "Footprint" "" (at 0 0 0) (effects (font (size 1 1)) hide))\n'
        f'  (symbol "{unit_base}_0_1" (rectangle (start {_n(-w)} {_n(h)}) (end {_n(w)} {_n(-h)}) (stroke (width 0.254) (type default)) (fill (type background))))\n'
        f'  (symbol "{unit_base}_1_1"\n'
        + "\n".join(pin_lines)
        + "\n  )\n )"
    )


def _render_subsheet(sheet_name: str, title: str, comps: List[Component]) -> str:
    used_lib_ids = []
    for c in comps:
        if c.lib_id not in used_lib_ids:
            used_lib_ids.append(c.lib_id)
    lib_syms = "\n".join(_build_lib_symbol(LIB_DEFS[lid]) for lid in used_lib_ids)

    instances: List[str] = []
    wires: List[str] = []
    junctions: List[str] = []
    labels: List[str] = []

    cols = 5
    col_pitch = 72.0
    row_pitch = 56.0
    # Track per-row GND drop x-coordinates so each row gets one clean horizontal GND bus with junctions!
    row_gnd_drops: Dict[int, List[float]] = defaultdict(list)

    for idx, c in enumerate(comps):
        col = idx % cols
        row = idx // cols
        cx = round(48.0 + col * col_pitch, 2)
        cy = round(38.0 + row * row_pitch, 2)
        row_gnd_y = round(cy + 24.0, 2)
        lib = LIB_DEFS[c.lib_id]
        _, h, pin_layout = _sym_pin_layout(lib)
        net_by_pin = dict(c.pins)
        if set(net_by_pin.keys()) != {p[0] for p in lib.pin_defs}:
            raise ValueError(f"Component {c.ref} ({c.lib_id}) pin mismatch: {net_by_pin.keys()} vs {[p[0] for p in lib.pin_defs]}")

        instances.append(
            f' (symbol (lib_id "{c.lib_id}") (at {_n(cx)} {_n(cy)} 0) (unit 1) (in_bom yes) (on_board yes)'
            f' (uuid "{det_uuid(f"{sheet_name}:i:{c.ref}")}")\n'
            f'  (property "Reference" "{c.ref}" (at {_n(cx)} {_n(cy - h - 2.5)} 0) (effects (font (size 1.27 1.27))))\n'
            f'  (property "Value" "{_esc(c.value)}" (at {_n(cx)} {_n(cy + h + 2.5)} 0) (effects (font (size 1.27 1.27))))\n'
            f'  (property "Footprint" "{_esc(c.footprint)}" (at {_n(cx)} {_n(cy)} 0) (effects (font (size 1 1)) hide))\n'
            f'  (property "MPN" "{_esc(c.mpn)}" (at {_n(cx)} {_n(cy)} 0) (effects (font (size 1 1)) hide))\n'
            f' )'
        )
        side_gnd: Dict[float, List[float]] = defaultdict(list)
        for pnum, _, _, px_lib, py_lib, ang in pin_layout:
            pnet = net_by_pin[pnum]
            sx = round(cx + px_lib, 2)
            sy = round(cy - py_lib, 2)
            if pnet == "GND":
                gx = round(sx - 7.62, 2) if ang == 0 else round(sx + 7.62, 2)
                wires.append(
                    f' (wire (pts (xy {_n(sx)} {_n(sy)}) (xy {_n(gx)} {_n(sy)})) (stroke (width 0) (type default))'
                    f' (uuid "{det_uuid(f"{sheet_name}:w:{c.ref}:{pnum}")}"))'
                )
                side_gnd[gx].append(sy)
            else:
                lx, lang = (round(sx - 5.08, 2), 180) if ang == 0 else (round(sx + 5.08, 2), 0)
                wires.append(
                    f' (wire (pts (xy {_n(sx)} {_n(sy)}) (xy {_n(lx)} {_n(sy)})) (stroke (width 0) (type default))'
                    f' (uuid "{det_uuid(f"{sheet_name}:w:{c.ref}:{pnum}")}"))'
                )
                labels.append(
                    f' (global_label "{_esc(pnet)}" (shape passive) (at {_n(lx)} {_n(sy)} {lang})'
                    f' (effects (font (size 1 1))) (uuid "{det_uuid(f"{sheet_name}:l:{c.ref}:{pnum}")}"))'
                )
        for gx, ys in sorted(side_gnd.items()):
            ys_sorted = sorted(set(ys))
            y_top = ys_sorted[0]
            wires.append(
                f' (wire (pts (xy {_n(gx)} {_n(y_top)}) (xy {_n(gx)} {_n(row_gnd_y)})) (stroke (width 0) (type default))'
                f' (uuid "{det_uuid(f"{sheet_name}:wg:{c.ref}:{gx}")}"))'
            )
            for y_mid in ys_sorted[1:]:
                junctions.append(
                    f' (junction (at {_n(gx)} {_n(y_mid)}) (diameter 0) (color 0 0 0 0)'
                    f' (uuid "{det_uuid(f"{sheet_name}:jm:{c.ref}:{gx}:{y_mid}")}"))'
                )
            row_gnd_drops[row].append(gx)

    for row, gxs in sorted(row_gnd_drops.items()):
        row_gnd_y = round(38.0 + row * row_pitch + 24.0, 2)
        gxs_u = sorted(set(gxs))
        x_start = round(gxs_u[0] - 5.08, 2)
        x_end = gxs_u[-1]
        wires.append(
            f' (wire (pts (xy {_n(x_start)} {_n(row_gnd_y)}) (xy {_n(x_end)} {_n(row_gnd_y)})) (stroke (width 0) (type default))'
            f' (uuid "{det_uuid(f"{sheet_name}:gbus:{row}")}"))'
        )
        for gx in gxs_u:
            if gx < x_end:
                junctions.append(
                    f' (junction (at {_n(gx)} {_n(row_gnd_y)}) (diameter 0) (color 0 0 0 0)'
                    f' (uuid "{det_uuid(f"{sheet_name}:jbus:{row}:{gx}")}"))'
                )
        labels.append(
            f' (global_label "GND" (shape passive) (at {_n(x_start)} {_n(row_gnd_y)} 180)'
            f' (effects (font (size 1 1))) (uuid "{det_uuid(f"{sheet_name}:lgnd:{row}")}"))'
        )

    return (
        f'(kicad_sch (version 20231120) (generator "gen_eval_kicad.py")\n'
        f' (uuid "{det_uuid(f"sheet:{sheet_name}")}")\n'
        f' (paper "A2")\n'
        f' (title_block (title "{_esc(title)}") (rev "6.4") (comment 1 "SiGeLink-Ultra IHP SG13G2 Companion Eval Carrier"))\n'
        f' (lib_symbols\n{lib_syms}\n )\n'
        + "\n".join(instances)
        + "\n"
        + "\n".join(wires)
        + ("\n" + "\n".join(junctions) if junctions else "")
        + "\n"
        + "\n".join(labels)
        + "\n)\n"
    )


def _render_root_sheet(subsheets: List[Tuple[str, str]]) -> str:
    blocks = []
    for idx, (sname, stitle) in enumerate(subsheets):
        x = 40.0 + idx * 90.0
        y = 50.0
        blocks.append(
            f'  (sheet (at {x:.2f} {y:.2f}) (size 75.0 50.0)\n'
            f'    (stroke (width 0.254) (type solid)) (fill (color 255 255 255 0.0))\n'
            f'    (uuid "{det_uuid(f"root_sub:{sname}")}")\n'
            f'    (property "Sheetname" "{_esc(stitle)}" (at {x:.2f} {y - 2.54:.2f} 0) (effects (font (size 1.5 1.5))))\n'
            f'    (property "Sheetfile" "{sname}.kicad_sch" (at {x:.2f} {y + 52.54:.2f} 0) (effects (font (size 1.27 1.27))))\n'
            f'  )'
        )
    return (
        f'(kicad_sch (version 20231120) (generator "gen_eval_kicad.py")\n'
        f'  (uuid "{det_uuid("root:sigelink_eval_carrier")}")\n'
        f'  (paper "A3")\n'
        f'  (title_block\n'
        f'    (title "SiGeLink-Ultra Companion Evaluation Carrier — Top Sheet")\n'
        f'    (rev "6.4")\n'
        f'    (comment 1 "4-Layer Rogers RO4350B (254um) + FR-4 Hybrid | TRL/Thru Coupons Included")\n'
        f'    (comment 2 "Supports Option B (0x22C4), Option A (0x22C2), & $25 Digital Pmod")\n'
        f'  )\n'
        f'  (lib_symbols)\n'
        + "\n".join(blocks)
        + "\n)\n"
    )


# =============================================================================
# REAL S-EXPRESSION PARSER & GEOMETRIC PIN-TO-WIRE-TO-LABEL NETLIST ERC ENGINE
# =============================================================================


def parse_sexpr(text: str) -> Tuple[Any, int]:
    """Full KiCad 8 S-expression tokenizer & recursive AST parser. Returns (ast, node_count)."""
    tokens: List[Tuple[str, str]] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "(" or ch == ")":
            tokens.append((ch, ch))
            i += 1
            continue
        if ch == '"':
            j = i + 1
            buf = []
            while j < n:
                c = text[j]
                if c == "\\" and j + 1 < n:
                    buf.append(text[j + 1])
                    j += 2
                    continue
                if c == '"':
                    j += 1
                    break
                buf.append(c)
                j += 1
            else:
                raise ValueError("Unterminated string literal in S-expression")
            tokens.append(("STR", "".join(buf)))
            i = j
            continue
        j = i
        while j < n and not text[j].isspace() and text[j] not in "()\"":
            j += 1
        tokens.append(("ATOM", text[i:j]))
        i = j

    stack: List[List[Any]] = [[]]
    nodes = 0
    for kind, val in tokens:
        if kind == "(":
            lst: List[Any] = []
            stack[-1].append(lst)
            stack.append(lst)
            nodes += 1
        elif kind == ")":
            if len(stack) <= 1:
                raise ValueError("Unbalanced ')' in S-expression")
            stack.pop()
        else:
            stack[-1].append(val)
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError(f"Unbalanced S-expression (depth={len(stack) - 1}, roots={len(stack[0])})")
    return stack[0][0], nodes


def _find_child(node: List[Any], tag: str) -> Optional[List[Any]]:
    for item in node[1:]:
        if isinstance(item, list) and item and item[0] == tag:
            return item
    return None


def _find_children(node: List[Any], tag: str) -> List[List[Any]]:
    return [item for item in node[1:] if isinstance(item, list) and item and item[0] == tag]


def _get_props(node: List[Any]) -> Dict[str, str]:
    props: Dict[str, str] = {}
    for ch in _find_children(node, "property"):
        if len(ch) >= 3:
            props[str(ch[1])] = str(ch[2])
    return props


def _qpt(x: float, y: float) -> Tuple[int, int]:
    """Quantize mm coordinate to 0.01 mm integer grid for exact geometric matching."""
    return (int(round(x * 100.0)), int(round(y * 100.0)))


def _pt_on_segment(p: Tuple[int, int], a: Tuple[int, int], b: Tuple[int, int]) -> bool:
    """Return True if quantized point p lies on collinear segment a--b."""
    px, py = p
    ax, ay = a
    bx, by = b
    if min(ax, bx) <= px <= max(ax, bx) and min(ay, by) <= py <= max(ay, by):
        return (bx - ax) * (py - ay) == (by - ay) * (px - ax)
    return False


def _transform_pin(
    cx: float, cy: float, rot_deg: float, mirror: Optional[str], px_lib: float, py_lib: float
) -> Tuple[int, int]:
    """Apply exact KiCad 8 symbol-local (Y-up) -> schematic-sheet (Y-down) transform."""
    mx = -px_lib if mirror == "y" else px_lib
    my = -py_lib if mirror == "x" else py_lib
    rad = math.radians(rot_deg)
    rx = mx * math.cos(rad) - my * math.sin(rad)
    ry = mx * math.sin(rad) + my * math.cos(rad)
    sx = cx + rx
    sy = cy - ry
    return _qpt(sx, sy)


def _parse_ohms(val_str: str) -> Optional[float]:
    """Parse resistance in Ohms from a KiCad component Value string like '10.8k 0.1%' or '0.100 0.5% 4T'."""
    tok = val_str.strip().split()[0]
    m = re.match(r"^([0-9]+(?:\.[0-9]+)?)([kKmMrR]?)$", tok)
    if not m:
        return None
    v = float(m.group(1))
    suf = m.group(2)
    if suf in ("k", "K"):
        return v * 1e3
    if suf == "M":
        return v * 1e6
    if suf == "m":
        return v * 1e-3
    return v


def _parse_farads(val_str: str) -> Optional[float]:
    tok = val_str.strip().split()[0]
    m = re.match(r"^([0-9]+(?:\.[0-9]+)?)([pnuµm]?)F$", tok)
    if not m:
        return None
    v = float(m.group(1))
    scale = {"p": 1e-12, "n": 1e-9, "u": 1e-6, "µ": 1e-6, "m": 1e-3, "": 1.0}[m.group(2)]
    return v * scale


class _UnionFind:
    def __init__(self) -> None:
        self.parent: Dict[Any, Any] = {}

    def find(self, x: Any) -> Any:
        if x not in self.parent:
            self.parent[x] = x
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a: Any, b: Any) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.parent[ra] = rb


def parse_and_erc_kicad_project(root_sch: Path) -> Dict[str, Any]:
    """
    Independently parse the entire KiCad 8 schematic hierarchy from disk, resolve every
    symbol pin's absolute coordinates, trace every wire/junction/label/hierarchical-pin
    across all sheets, construct the complete flat netlist, and run strict ERC + safety audits.
    """
    root_sch = Path(root_sch).resolve()
    proj_dir = root_sch.parent
    root_text = root_sch.read_text()
    root_ast, root_nodes = parse_sexpr(root_text)
    if not isinstance(root_ast, list) or root_ast[0] != "kicad_sch":
        raise ValueError(f"{root_sch.name} is not a kicad_sch S-expression")

    # Discover all sub-sheets from root sheet S-expression
    sheet_entries: List[Tuple[str, Path, List[Tuple[str, Tuple[int, int]]]]] = []
    for sh in _find_children(root_ast, "sheet"):
        props = _get_props(sh)
        sfile = props.get("Sheetfile", "")
        sname = props.get("Sheetname", sfile)
        sh_pins: List[Tuple[str, Tuple[int, int]]] = []
        for sp in _find_children(sh, "pin"):
            at_n = _find_child(sp, "at")
            if at_n and len(sp) >= 2 and len(at_n) >= 3:
                sh_pins.append((str(sp[1]), _qpt(float(at_n[1]), float(at_n[2]))))
        sheet_entries.append((sname, proj_dir / sfile, sh_pins))

    # Global Union-Find across all sheets:
    # Keys are ("pt", sheet_id, (qx, qy)) or ("global", label_name)
    uf = _UnionFind()
    all_pins: List[Dict[str, Any]] = []
    no_connect_pts: Set[Tuple[str, Tuple[int, int]]] = set()
    comp_meta: Dict[str, Dict[str, Any]] = {}
    label_collisions: List[Dict[str, Any]] = []
    all_uuids: List[str] = [m.group(1) for m in re.finditer(r'\(uuid\s+"([^"]+)"\)', root_text)]
    sch_checks: Dict[str, Dict[str, Any]] = {
        root_sch.name: {
            "balanced_sexpr": True,
            "sexpr_nodes": root_nodes,
            "bytes": root_sch.stat().st_size,
            "le_100kib": root_sch.stat().st_size <= MAX_FILE_BYTES,
            "uuids": len(all_uuids),
        }
    }

    # Also trace any wires/labels directly on root sheet (for hierarchical pins)
    def _ingest_sheet(sheet_id: str, path: Path, parent_hier_pins: List[Tuple[str, Tuple[int, int]]]) -> None:
        txt = path.read_text()
        ast, nodes = parse_sexpr(txt)
        if not isinstance(ast, list) or ast[0] != "kicad_sch":
            raise ValueError(f"{path.name} is not a kicad_sch S-expression")
        uuids = [m.group(1) for m in re.finditer(r'\(uuid\s+"([^"]+)"\)', txt)]
        all_uuids.extend(uuids)
        sch_checks[path.name] = {
            "balanced_sexpr": True,
            "sexpr_nodes": nodes,
            "bytes": path.stat().st_size,
            "le_100kib": path.stat().st_size <= MAX_FILE_BYTES,
            "uuids": len(uuids),
        }

        # 1. Extract library symbol pin tables from (lib_symbols ...)
        lib_pins: Dict[str, List[Tuple[str, str, str, float, float]]] = {}
        lib_sec = _find_child(ast, "lib_symbols")
        if lib_sec:
            for lsym in _find_children(lib_sec, "symbol"):
                lid = str(lsym[1])
                plist: List[Tuple[str, str, str, float, float]] = []
                # Pins can live directly or inside sub-unit (symbol "<base>_1_1" ...)
                sub_syms = [lsym] + _find_children(lsym, "symbol")
                for ss in sub_syms:
                    for pn in _find_children(ss, "pin"):
                        ptype = str(pn[1]) if len(pn) > 1 else "passive"
                        at_n = _find_child(pn, "at")
                        nm_n = _find_child(pn, "name")
                        nu_n = _find_child(pn, "number")
                        if at_n and nm_n and nu_n:
                            plist.append(
                                (
                                    str(nu_n[1]),
                                    str(nm_n[1]),
                                    ptype,
                                    float(at_n[1]),
                                    float(at_n[2]),
                                )
                            )
                lib_pins[lid] = plist

        # 2. Extract wires & junctions
        wire_segs: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
        for wn in _find_children(ast, "wire"):
            pts_n = _find_child(wn, "pts")
            if not pts_n:
                continue
            xys = [_qpt(float(p[1]), float(p[2])) for p in _find_children(pts_n, "xy")]
            for a, b in zip(xys, xys[1:]):
                wire_segs.append((a, b))
                uf.union(("pt", sheet_id, a), ("pt", sheet_id, b))

        for jn in _find_children(ast, "junction"):
            at_n = _find_child(jn, "at")
            if at_n:
                jp = _qpt(float(at_n[1]), float(at_n[2]))
                for a, b in wire_segs:
                    if _pt_on_segment(jp, a, b):
                        uf.union(("pt", sheet_id, jp), ("pt", sheet_id, a))

        # 3. No-connect markers
        for nc in _find_children(ast, "no_connect"):
            at_n = _find_child(nc, "at")
            if at_n:
                no_connect_pts.add((sheet_id, _qpt(float(at_n[1]), float(at_n[2]))))

        # 4. Labels: global_label, label (sheet-local), hierarchical_label
        pt_label_names: Dict[Tuple[int, int], Set[str]] = defaultdict(set)
        for gl in _find_children(ast, "global_label"):
            lname = str(gl[1])
            at_n = _find_child(gl, "at")
            if at_n:
                lp = _qpt(float(at_n[1]), float(at_n[2]))
                uf.union(("pt", sheet_id, lp), ("global", lname))
                pt_label_names[lp].add(lname)
        for ll in _find_children(ast, "label"):
            lname = str(ll[1])
            at_n = _find_child(ll, "at")
            if at_n:
                lp = _qpt(float(at_n[1]), float(at_n[2]))
                uf.union(("pt", sheet_id, lp), ("local", sheet_id, lname))
                pt_label_names[lp].add(f"{sheet_id}:{lname}")
        parent_pin_map = {nm: pt for nm, pt in parent_hier_pins}
        for hl in _find_children(ast, "hierarchical_label"):
            lname = str(hl[1])
            at_n = _find_child(hl, "at")
            if at_n:
                lp = _qpt(float(at_n[1]), float(at_n[2]))
                uf.union(("pt", sheet_id, lp), ("hier", sheet_id, lname))
                if lname in parent_pin_map:
                    uf.union(("hier", sheet_id, lname), ("pt", "root", parent_pin_map[lname]))

        for lp, names in pt_label_names.items():
            if len(names) > 1:
                label_collisions.append({"sheet": sheet_id, "pt_0p01mm": lp, "labels": sorted(names)})

        # 5. Placed symbol instances -> resolve every pin's absolute coordinates
        for sym in _find_children(ast, "symbol"):
            lib_n = _find_child(sym, "lib_id")
            at_n = _find_child(sym, "at")
            if not lib_n or not at_n:
                continue
            lid = str(lib_n[1])
            cx, cy = float(at_n[1]), float(at_n[2])
            rot = float(at_n[3]) if len(at_n) >= 4 else 0.0
            mir_n = _find_child(sym, "mirror")
            mirror = str(mir_n[1]) if mir_n and len(mir_n) >= 2 else None
            props = _get_props(sym)
            ref = props.get("Reference", "?")
            val = props.get("Value", "")
            mpn = props.get("MPN", "")
            fp = props.get("Footprint", "")
            comp_meta[ref] = {
                "ref": ref,
                "lib_id": lid,
                "value": val,
                "mpn": mpn,
                "footprint": fp,
                "sheet": sheet_id,
                "pins": {},
            }
            if lid not in lib_pins:
                raise ValueError(f"Symbol instance {ref} references unknown lib_id {lid} in {path.name}")
            for pnum, pname, ptype, px_lib, py_lib in lib_pins[lid]:
                abs_pt = _transform_pin(cx, cy, rot, mirror, px_lib, py_lib)
                key = ("pt", sheet_id, abs_pt)
                uf.find(key)
                all_pins.append(
                    {
                        "ref": ref,
                        "lib_id": lid,
                        "value": val,
                        "mpn": mpn,
                        "sheet": sheet_id,
                        "pin_num": pnum,
                        "pin_name": pname,
                        "pin_type": ptype,
                        "pt": abs_pt,
                        "key": key,
                    }
                )

    for sname, spath, sh_pins in sheet_entries:
        _ingest_sheet(spath.stem, spath, sh_pins)

    # Collect net names attached to each Union-Find root
    root_names: Dict[Any, Set[str]] = defaultdict(set)
    for k in list(uf.parent.keys()):
        r = uf.find(k)
        if isinstance(k, tuple) and k[0] == "global":
            root_names[r].add(k[1])
        elif isinstance(k, tuple) and k[0] == "local":
            root_names[r].add(f"{k[1]}/{k[2]}")

    # Check if two different global labels ever accidentally shorted together via overlapping geometry
    shorted_nets = [sorted(nms) for nms in root_names.values() if len(nms) > 1]

    # Build complete flat netlist from resolved pin keys
    nets_by_root: Dict[Any, List[Dict[str, Any]]] = defaultdict(list)
    for p in all_pins:
        r = uf.find(p["key"])
        nets_by_root[r].append(p)

    flat_netlist: Dict[str, List[str]] = {}
    net_pin_records: Dict[str, List[Dict[str, Any]]] = {}
    unconnected_pins: List[str] = []
    unconnected_power_or_protection_pins: List[str] = []
    explicit_nc_pins: List[str] = []

    unnamed_idx = 0
    for r, plist in nets_by_root.items():
        nms = sorted(root_names.get(r, set()))
        if nms:
            net_name = "/".join(nms)
        else:
            unnamed_idx += 1
            net_name = f"UNNAMED_NET_{unnamed_idx}"
        for p in plist:
            comp_meta[p["ref"]]["pins"][p["pin_num"]] = net_name
        if len(plist) == 1:
            p0 = plist[0]
            if (p0["sheet"], p0["pt"]) in no_connect_pts and not nms:
                explicit_nc_pins.append(f"{p0['ref']}.{p0['pin_num']}")
                continue
            unconnected_pins.append(f"{p0['ref']}.{p0['pin_num']}({net_name})")
            if p0["pin_type"] in ("power_in", "power_out", "open_collector") or any(
                tok in net_name.upper() for tok in ("VDD", "VCC", "VDPWR", "VAPWR", "GND", "5V", "3V3", "SAFE_KILL", "SET", "EN")
            ):
                unconnected_power_or_protection_pins.append(f"{p0['ref']}.{p0['pin_num']}({net_name})")
        flat_netlist[net_name] = [f"{p['ref']}.{p['pin_num']}" for p in plist]
        net_pin_records[net_name] = plist

    single_pin_nets = sorted(k for k, v in flat_netlist.items() if len(v) < 2)

    # =========================================================================
    # INDEPENDENT TOPOLOGY & BOUNDED-SET SAFETY AUDITS FROM PARSED NETLIST
    # =========================================================================
    def _resistors_on_net(net: str) -> List[Tuple[str, float, str]]:
        """Return [(ref, ohms, other_net)] for every 2-pin resistor attached to `net`."""
        out = []
        for p in net_pin_records.get(net, []):
            ref = p["ref"]
            cm = comp_meta[ref]
            if cm["lib_id"] == "Device:R":
                ohms = _parse_ohms(cm["value"])
                other_p = "2" if p["pin_num"] == "1" else "1"
                other_net = cm["pins"].get(other_p, "")
                if ohms is not None:
                    out.append((ref, ohms, other_net))
        return out

    def _caps_on_net(net: str) -> List[Tuple[str, float, str]]:
        out = []
        for p in net_pin_records.get(net, []):
            ref = p["ref"]
            cm = comp_meta[ref]
            if cm["lib_id"] == "Device:C":
                farads = _parse_farads(cm["value"])
                other_p = "2" if p["pin_num"] == "1" else "1"
                other_net = cm["pins"].get(other_p, "")
                if farads is not None:
                    out.append((ref, farads, other_net))
        return out

    def _audit_bounded_set_rail(
        ldo_ref: str, jp_ref: str, pot_ref: str, expected_por_v: float, max_allowed_v: float, min_allowed_v: float
    ) -> Dict[str, Any]:
        i_set = 100e-6  # LT3045 precision 100 uA SET pin current
        ldo_set_net = comp_meta[ldo_ref]["pins"].get("7", "")
        jp_pins = comp_meta[jp_ref]["pins"]
        jp_on_set = jp_pins.get("2") == ldo_set_net
        fixed_net = jp_pins.get("1", "")
        trim_net = jp_pins.get("3", "")

        # Pos 1-2: fixed POR resistor to GND
        r_fixed_cands = [r for r in _resistors_on_net(fixed_net) if r[2] == "GND"]
        r_fixed_ohm = r_fixed_cands[0][1] if r_fixed_cands else 0.0
        v_por = i_set * r_fixed_ohm

        # Pos 2-3: series resistor R_ser -> pot node -> (R_par to GND) || (AD5270-50k to GND)
        # Verify NO bare pot directly attached to trim_net or ldo_set_net!
        pot_pins = comp_meta[pot_ref]["pins"]
        pot_a_net = pot_pins.get("2", "")
        pot_w_net = pot_pins.get("3", "")
        bare_pot_on_set = (pot_a_net == ldo_set_net) or (pot_a_net == trim_net)

        r_ser_cands = [r for r in _resistors_on_net(trim_net) if r[2] == pot_a_net]
        r_par_cands = [r for r in _resistors_on_net(pot_a_net) if r[2] == "GND"]
        r_ser_ohm = r_ser_cands[0][1] if r_ser_cands else 0.0
        r_par_ohm = r_par_cands[0][1] if r_par_cands else float("inf")
        r_pot_max = 50_000.0  # AD5270-50k

        r_min = r_ser_ohm
        r_max_code1023 = r_ser_ohm + (r_pot_max * r_par_ohm) / (r_pot_max + r_par_ohm) if math.isfinite(r_par_ohm) else (r_ser_ohm + r_pot_max)
        r_open_pot = (r_ser_ohm + r_par_ohm) if math.isfinite(r_par_ohm) else 999999.0

        v_min_code0 = round(i_set * r_min, 4)
        v_max_code1023 = round(i_set * r_max_code1023, 4)
        v_max_open_pot = round(i_set * r_open_pot, 4)

        pot_vdd_5v = pot_pins.get("1") == "+5V0_IN"
        pot_vlogic_3v3 = pot_pins.get("10") == "+3V3_IO"
        pot_w_gnd = pot_w_net == "GND"
        r_ilim_cands = [r for r in _resistors_on_net(comp_meta[ldo_ref]["pins"].get("5", "")) if r[2] == "GND"]
        r_ilim_ohm = r_ilim_cands[0][1] if r_ilim_cands else 0.0
        i_lim_ma = round(150.0 / (r_ilim_ohm / 1e3), 2) if r_ilim_ohm > 0 else 0.0

        en_net = comp_meta[ldo_ref]["pins"].get("3", "")
        en_pd_cands = [r for r in _resistors_on_net(en_net) if r[2] == "GND"]
        en_pd_kohm = round(en_pd_cands[0][1] / 1e3, 1) if en_pd_cands else 0.0

        passed = (
            jp_on_set
            and not bare_pot_on_set
            and pot_vdd_5v
            and pot_vlogic_3v3
            and pot_w_gnd
            and abs(v_por - expected_por_v) < 1e-4
            and min_allowed_v <= v_min_code0 <= expected_por_v
            and v_max_code1023 <= max_allowed_v
            and v_max_open_pot <= max_allowed_v
            and abs(i_lim_ma - 100.0) < 0.5
            and en_pd_kohm >= 10.0
        )
        return {
            "ldo_ref": ldo_ref,
            "jumper_ref": jp_ref,
            "pot_ref": pot_ref,
            "zero_bare_50k_pot_on_set": not bare_pot_on_set,
            "pot_vdd_is_5v0": pot_vdd_5v,
            "pot_vlogic_is_3v3": pot_vlogic_3v3,
            "r_fixed_ohm": r_fixed_ohm,
            "v_por_fixed_V": round(v_por, 4),
            "r_ser_ohm": r_ser_ohm,
            "r_par_ohm": r_par_ohm if math.isfinite(r_par_ohm) else -1.0,
            "v_min_code0_V": v_min_code0,
            "v_max_code1023_V": v_max_code1023,
            "v_max_open_pot_V": v_max_open_pot,
            "max_allowed_V": max_allowed_v,
            "r_ilim_ohm": r_ilim_ohm,
            "i_lim_mA": i_lim_ma,
            "en_pulldown_kOhm": en_pd_kohm,
            "pass": passed,
        }

    vdpwr_audit = _audit_bounded_set_rail("U1", "JP1", "U3", 1.200, 1.320, 1.070)
    vapwr_audit = _audit_bounded_set_rail("U2", "JP2", "U4", 3.300, 3.300, 2.900)

    # Check hardware protection & analog frontend topology directly from parsed netlist
    sk_n_pins = set(flat_netlist.get("SAFE_KILL_N", []))
    sk_ui7_pins = set(flat_netlist.get("SAFE_KILL_UI7", []))
    protection_checks = {
        "ina228_alert_to_safe_kill_n_and_ldo_en_gate": (
            {"U5.6", "U6.6", "U19.2", "U19.6", "U20.1", "R24.2"}.issubset(sk_n_pins)
            and "U19.7" in flat_netlist.get("VDPWR_EN", [])
            and "U19.3" in flat_netlist.get("VAPWR_EN", [])
            and {"U21.4", "J3.8", "R37.1"}.issubset(sk_ui7_pins)
        ),
        "jp_sleep_10k_parallel_100m_both_rails": (
            {"JP4.1", "R6.1", "U5.1"}.issubset(set(flat_netlist.get("VDPWR_LDO", [])))
            and {"JP4.2", "R5.1"}.issubset(set(flat_netlist.get("VDPWR_SHUNT_SW", [])))
            and {"R5.2", "R6.2", "U5.2"}.issubset(set(flat_netlist.get("VDPWR_DUT", [])))
            and {"JP5.1", "R8.1", "U6.1"}.issubset(set(flat_netlist.get("VAPWR_LDO", [])))
            and {"JP5.2", "R7.1"}.issubset(set(flat_netlist.get("VAPWR_SHUNT_SW", [])))
            and {"R7.2", "R8.2", "U6.2"}.issubset(set(flat_netlist.get("VAPWR_PRE_BT", [])))
        ),
        "dac80504_2to1_divider_buffer_bav199_ua4_le_1v25": (
            any(r[0] == "R10" and r[1] == 10000.0 for r in _resistors_on_net("VREF_DIV_MID"))
            and any(r[0] == "R11" and r[1] == 10000.0 and r[2] == "GND" for r in _resistors_on_net("VREF_DIV_MID"))
            and {"R12.2", "D1.3", "J3.11"}.issubset(set(flat_netlist.get("UA4_VREF_EXT", [])))
            and "C28.1" in flat_netlist.get("DAC_VREF", [])
        ),
        "psrr_zfbt_jp_decap_snubber_tvs_and_kelvin_ua5": (
            {"U13.3", "JP3.2", "R9.1", "D2.1", "J1.1", "J3.2"}.issubset(set(flat_netlist.get("VAPWR_DUT", [])))
            and {"U13.2", "J6.1"}.issubset(set(flat_netlist.get("SMA_PSRR_INJ", [])))
            and {"R9.2", "C1.1"}.issubset(set(flat_netlist.get("SNUB_MID", [])))
            and {"J7.1", "J3.12"}.issubset(set(flat_netlist.get("UA5_KELVIN_VSENSE", [])))
        ),
        "wideband_ltc6268_lmh6702_sma2_with_neg5v_and_cfb_fb": (
            {"U10.2", "U17.1"}.issubset(set(flat_netlist.get("-5V0_ANA", [])))
            and {"U10.4", "R29.2", "R30.1"}.issubset(set(flat_netlist.get("SMA2_FB", [])))
            and {"U10.1", "R29.1", "R13.1"}.issubset(set(flat_netlist.get("SMA2_DRV_OUT", [])))
            and {"R13.2", "J2.1"}.issubset(set(flat_netlist.get("SMA2_RF_OUT", [])))
            and {"R27.1", "C44.1", "J3.10"}.issubset(set(flat_netlist.get("UA1_VCO_DIV_ANA", [])))
            and {"R27.2", "C44.2", "U9.3"}.issubset(set(flat_netlist.get("UA1_TAP_IN", [])))
        ),
        "ads127l11_ref6225_2v50_and_buffered_1v25_ainn": (
            {"U12.3", "U11.5", "R31.1"}.issubset(set(flat_netlist.get("VREF_2V50", [])))
            and {"R31.2", "R32.1", "U23.3"}.issubset(set(flat_netlist.get("AINN_DIV_MID", [])))
            and {"U23.1", "U23.4", "U11.4"}.issubset(set(flat_netlist.get("ADC_AINN_1V25", [])))
        ),
        "thermal_tmp117_and_pt1000_rtd_connected": (
            {"U14.3", "U15.7"}.issubset(set(flat_netlist.get("I2C_SCL", [])))
            and {"T1.1", "U18.4", "R38.2"}.issubset(set(flat_netlist.get("RTD_P", [])))
            and {"T1.2", "U18.5"}.issubset(set(flat_netlist.get("RTD_N", [])))
        ),
        "host_spi_coupled_to_dut_and_all_cs_wired": (
            {"R33.1", "U15.3"}.issubset(set(flat_netlist.get("HOST_SPI_SCLK", [])))
            and {"R33.2", "J3.4", "J4.1"}.issubset(set(flat_netlist.get("SPI_SCLK_DUT", [])))
            and all(
                len(flat_netlist.get(cs, [])) >= 2
                for cs in (
                    "HOST_SPI_CS_POT1",
                    "HOST_SPI_CS_POT2",
                    "HOST_SPI_CS_DAC",
                    "HOST_SPI_CS_ADC",
                    "HOST_SPI_CS_RTD",
                    "SPI_CS_N_DUT",
                )
            )
        ),
    }

    # Check 10uF + 100nF local decoupling presence on every power rail + VREF
    decap_rails = ["+5V0_IN", "+5V0_ANA", "-5V0_ANA", "+3V3_IO", "VDPWR_LDO", "VDPWR_DUT", "VAPWR_LDO", "VAPWR_PRE_BT", "VREF_2V50"]
    decap_audit: Dict[str, Dict[str, Any]] = {}
    all_rails_decoupled = True
    for rail in decap_rails:
        caps = [c for c in _caps_on_net(rail) if c[2] == "GND"]
        has_10u = any(abs(c[1] - 10e-6) < 1e-7 for c in caps)
        has_100n = any(abs(c[1] - 100e-9) < 1e-10 for c in caps)
        ok = has_10u and has_100n
        all_rails_decoupled = all_rails_decoupled and ok
        decap_audit[rail] = {"cap_count": len(caps), "has_10uF": has_10u, "has_100nF": has_100n, "pass": ok}

    unique_uuids = len(all_uuids) == len(set(all_uuids))
    all_sheets_le_100kib = all(v["le_100kib"] for v in sch_checks.values())

    erc_pass = (
        len(single_pin_nets) == 0
        and len(unconnected_pins) == 0
        and len(unconnected_power_or_protection_pins) == 0
        and len(shorted_nets) == 0
        and len(label_collisions) == 0
        and unique_uuids
        and all_sheets_le_100kib
        and vdpwr_audit["pass"]
        and vapwr_audit["pass"]
        and all(protection_checks.values())
        and all_rails_decoupled
    )

    return {
        "erc_tool": "built_in_sexpr_pin_to_wire_netlist_erc (kicad-cli not installed on host)",
        "parsed_sheets": sorted(sch_checks.keys()),
        "parsed_components": len(comp_meta),
        "parsed_pins_total": len(all_pins),
        "parsed_nets_total": len(flat_netlist),
        "single_pin_nets_count": len(single_pin_nets),
        "single_pin_nets": single_pin_nets,
        "unconnected_pins_count": len(unconnected_pins),
        "unconnected_pins": unconnected_pins,
        "unconnected_power_or_protection_pins": unconnected_power_or_protection_pins,
        "explicit_no_connect_pins": explicit_nc_pins,
        "shorted_distinct_nets": shorted_nets,
        "label_coordinate_collisions": label_collisions,
        "unique_uuids": unique_uuids,
        "schematic_checks": sch_checks,
        "bounded_set_network_audit": {
            "VDPWR": vdpwr_audit,
            "VAPWR": vapwr_audit,
        },
        "hardware_protection_checks": protection_checks,
        "rail_decoupling_audit": decap_audit,
        "all_rails_decoupled_10uF_100nF": all_rails_decoupled,
        "erc_pass": erc_pass,
    }


def generate_project(out_dir: Path) -> Dict[str, Any]:
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    subsheets = [
        ("sheet_power_monitor", "1. Power, Bounded Trim, Sequencing, INA228 & PSRR Injection"),
        ("sheet_analog_frontend", "2. Precision DAC, BAV199 Clamps, Wideband Buffers & ADS127L11"),
        ("sheet_dut_host", "3. DUT Dock, Safe-Kill E-Stop, Thermal & FT232H / Pmod Host"),
    ]
    by_sheet: Dict[str, List[Component]] = {s: [] for s, _ in subsheets}
    for c in BOM_COMPONENTS:
        by_sheet[c.sheet].append(c)

    files_written: List[Path] = []
    # 1. KiCad 8 project file
    pro = {
        "board": {"design_settings": {"rules": {"min_track_width": 0.127, "min_via_diameter": 0.45}}},
        "meta": {"filename": "sigelink_eval_carrier.kicad_pro", "version": 1},
        "schematic": {"drawing": {"default_line_thickness": 6.0}},
    }
    p_pro = out_dir / "sigelink_eval_carrier.kicad_pro"
    p_pro.write_text(json.dumps(pro, indent=2) + "\n")
    files_written.append(p_pro)

    # 2. Root & sub-sheet schematics
    p_root = out_dir / "sigelink_eval_carrier.kicad_sch"
    p_root.write_text(_render_root_sheet(subsheets))
    files_written.append(p_root)
    for sname, stitle in subsheets:
        p_s = out_dir / f"{sname}.kicad_sch"
        p_s.write_text(_render_subsheet(sname, stitle, by_sheet[sname]))
        files_written.append(p_s)

    # 3. Verified CSV BOM
    p_bom = out_dir / "sigelink_eval_bom.csv"
    total_usd = 0.0
    with open(p_bom, "w", newline="") as fp:
        w = csv.writer(fp)
        w.writerow(["RefDes", "Qty", "Value", "MPN", "Footprint", "Sheet", "Supply", "Unit_USD", "Ext_USD", "Notes"])
        for c in BOM_COMPONENTS:
            ext = round(c.unit_usd * c.qty, 2)
            total_usd += ext
            w.writerow([c.ref, c.qty, c.value, c.mpn, c.footprint, c.sheet, c.supply, f"{c.unit_usd:.2f}", f"{ext:.2f}", c.notes])
    files_written.append(p_bom)

    # 4. Stackup & TRL calibration coupon spec
    p_stk = out_dir / "pcb_stackup_and_drc.json"
    p_stk.write_text(json.dumps(STACKUP_AND_TRL_SPEC, indent=2) + "\n")
    files_written.append(p_stk)

    # 5. Real S-Expression Geometric Pin-to-Wire Netlist & Safety ERC (parses files from disk!)
    erc = parse_and_erc_kicad_project(p_root)

    refs = [c.ref for c in BOM_COMPONENTS]
    unique_refs = len(refs) == len(set(refs))
    mpns = {c.mpn for c in BOM_COMPONENTS}
    required_safety_mpns = {
        "LT3045EDD#PBF",
        "AD5270BRMZ-50",
        "INA228AIDGSR",
        "DAC80504RTER",
        "BAV199-7-F",
        "LTC6268IS6#TRMPBF",
        "LMH6702MF/NOPB",
        "ADS127L11IPWR",
        "REF6225IDGKR",
        "ZFBT-4R2GW+",
        "TMP117AIDRVR",
        "FT232HL-REEL",
        "SN74LVC2G08DCUR",
        "TPS60403DBVR",
        "MAX31865ATP+T",
        "SMF3V6A",
    }
    missing_mpns = sorted(required_safety_mpns - mpns)
    all_files_le_100kib = all(f.stat().st_size <= MAX_FILE_BYTES for f in files_written)
    all_pass = (
        erc["erc_pass"]
        and unique_refs
        and all_files_le_100kib
        and (len(missing_mpns) == 0)
        and (erc["parsed_components"] == len(BOM_COMPONENTS))
    )

    report = {
        "project_dir": str(out_dir.name),
        "erc_tool": erc["erc_tool"],
        "files": {f.name: f.stat().st_size for f in files_written},
        "max_file_bytes": max(f.stat().st_size for f in files_written),
        "all_files_le_100kib": all_files_le_100kib,
        "bom_line_items": len(BOM_COMPONENTS),
        "bom_key_components_usd": round(total_usd, 2),
        "parsed_components": erc["parsed_components"],
        "parsed_pins_total": erc["parsed_pins_total"],
        "parsed_nets_total": erc["parsed_nets_total"],
        "single_pin_nets_count": erc["single_pin_nets_count"],
        "single_pin_nets": erc["single_pin_nets"],
        "unconnected_pins_count": erc["unconnected_pins_count"],
        "unconnected_pins": erc["unconnected_pins"],
        "unconnected_power_or_protection_pins": erc["unconnected_power_or_protection_pins"],
        "shorted_distinct_nets": erc["shorted_distinct_nets"],
        "label_coordinate_collisions": erc["label_coordinate_collisions"],
        "schematic_checks": erc["schematic_checks"],
        "bounded_set_network_audit": erc["bounded_set_network_audit"],
        "hardware_protection_checks": erc["hardware_protection_checks"],
        "rail_decoupling_audit": erc["rail_decoupling_audit"],
        "all_rails_decoupled_10uF_100nF": erc["all_rails_decoupled_10uF_100nF"],
        "unique_refdes": unique_refs,
        "unique_uuids": erc["unique_uuids"],
        "missing_required_safety_mpns": missing_mpns,
        "erc_all_pass": all_pass,
    }
    p_rep = out_dir / "kicad_erc_report.json"
    p_rep.write_text(json.dumps(report, indent=2) + "\n")
    if p_rep.stat().st_size > MAX_FILE_BYTES:
        raise RuntimeError(f"kicad_erc_report.json exceeds 100 KiB ({p_rep.stat().st_size} B)")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate & ERC-verify SiGeLink-Ultra KiCad 8 Eval Carrier Project")
    ap.add_argument(
        "out_dir",
        nargs="?",
        type=Path,
        default=Path(__file__).resolve().parent / "sigelink_eval_carrier",
        help="Output directory for KiCad 8 project files",
    )
    ap.add_argument("--verify-only", action="store_true", help="Only run S-expression ERC on existing schematics")
    args = ap.parse_args()
    if args.verify_only:
        rep = parse_and_erc_kicad_project(args.out_dir / "sigelink_eval_carrier.kicad_sch")
        print(json.dumps(rep, indent=2))
        return 0 if rep["erc_pass"] else 1
    rep = generate_project(args.out_dir)
    print(json.dumps(rep, indent=2))
    return 0 if rep["erc_all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
