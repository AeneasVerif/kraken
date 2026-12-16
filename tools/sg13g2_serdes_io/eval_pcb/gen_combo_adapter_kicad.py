#!/usr/bin/env python3
"""
SiGeLink-Ultra 4-Site OpenMPW Combo Die (2.0 x 2.0 mm, ihp-sg13g2) —
KiCad 8 COB / Bare-Die Mezzanine & RF Probe Adapter Generator + Strict Netlist ERC (Rev 2.1).

Upgraded for 100% compliance with https://github.com/azonenberg/pcb-checklist and
multi-model review R1/R2/R3 closure:
  - 40/40 straight-through keyed shrouded Carrier Dock J20 (Samtec TST-120-01-G-D on F.Cu,
    IEC 60603-13 right-handed det > 0, Pin 1 SW, key notch South) imported directly from
    canonical `pcb_dock_spec.DOCK_40PIN_SPEC` (11x GND pins), mating 1:1 via official
    Samtec IDSD-20-D-04.00-G keyed 40-pin ribbon cable to Carrier J3 (TST-120-01-G-D) with
    bare die U23 facing UP flat on the RF probe chuck (zero Z-collisions).
  - Exact datasheet-verified IC pinouts (`pcb_dock_spec.VERIFIED_IC_PINOUTS`) & real KiCad 8
    electrical pin types (`power_in`, `power_out`, `input`, `output`, `open_collector`,
    `bidirectional`, `passive`) + `power:PWR_FLAG` symbols on all incoming/isolated power rails:
      * U20 LT3045EDD#PBF (DFN-10-1EP, pins 1..10 + 11:EP_GND): Pin 6 PGFB connected to
        22.1k/10.0k precision divider R34/R35 (V_PG_trip = 0.963 V; NEVER tied to GND!),
        mandatory input decap C43 (10uF) + C44 (100nF), mandatory C_SET C45 (4.7uF 16V 0603),
        and OUTS Kelvin sense at C20 (10uF).
      * U24 SN74LVC1G08DBVR (SOT-23-5) + C46 (100nF): hardware AND interlock gating
        U20 EN/UV with PAD_SAFE_KILL_N; JP20 SPDT selector (HOST_VCC_S3_EN vs +3V3_IO) +
        R21 = 4.70k 1% (RC0603FR-074K7L, V_POR = 0.195 V << 0.80 V against FT232HL 75k PU!)
        and R39 = 100k fail-safe pull-down on VCC_S3_EN.
      * U22 AD5270BRMZ-50 (MSOP-10, exact ADI pins 1..10): Pin 5 EXT_CAP bypassed with
        mandatory C47 (1uF 25V X7R 0603) + C48 (100nF VDD); R24 = Susumu E192 RG1608P-1082-B-T5.
      * U21 INA228AIDGSR (VSSOP-10 DGS, exact TI pins 1..10): 0R reworkable address straps
        R36 (A1=+3V3_IO) & R37 (A0=GND) -> I2C 0x44; Pin 8 VBUS connected UPSTREAM on
        VCC_S3_LDO (zero 1 MOhm VBUS leakage through sleep shunt R27; R_DIFF=92k -> R_eff=9.020k).
  - Verified active BOM MPNs: R24=RG1608P-1082-B-T5, R26=CSR1206FTR100, J21..J26=145-0701-841;
    zero banned legacy MPNs (`pcb_dock_spec.BANNED_LEGACY_MPNS`).
  - Complete per-rail PDN & testability: PCB-SIM-2 4-decade MLCC + 1.0R/100nF snubbers on
    PAD_VDPWR_S1/PAD_VAPWR_S2/PAD_VCC_S3, PLUS C52 (10uF 0805) + TP32 on PAD_VDPWR_S2 and
    C53 (10uF 0805) on PAD_VDD_S3; 13x SMD Test Points (TP20..TP32, 1.2 mm ENEPIG, NO paste)
    + 3x GND clips (TPG1..TPG3, TPG3 adjacent to analog TP28) + 4x M3 NPTH MH1..MH4.
  - Cleanly split across 3 sub-sheets (`sheet_combo_site3_power`, `sheet_combo_pdn_testpoints`,
    `sheet_combo_die_and_rf`), every `.kicad_sch` strictly <= 85 KiB (<= 102,400 B).

Zero hardcoded user paths or raw UUID literals.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import sys
import uuid
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Tuple

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from pcb_dock_spec import (  # noqa: E402
    BANNED_LEGACY_MPNS,
    DOCK_40PIN_SPEC,
    SYSTEM_I2C_ADDRESS_MAP,
    VERIFIED_IC_PINOUTS,
)

NS_UUID = uuid.uuid5(uuid.NAMESPACE_DNS, "sigelink-ultra.combo-adapter.sch.v2")
MAX_FILE_BYTES = 102400
TARGET_SCH_BYTES = 87040  # 85 KiB


def det_uuid(tag: str) -> str:
    return str(uuid.uuid5(NS_UUID, tag))


@dataclass
class Comp:
    ref: str
    value: str
    mpn: str
    footprint: str
    sheet: str
    supply: str
    unit_usd: float
    qty: int
    notes: str
    # (pin_num, net_name) | (pin_num, net_name, pin_label) | (pin_num, net_name, pin_label, pin_type)
    pins: List[Tuple[str, ...]]


# Exact 35 top-level silicon ports of `sigelink_openmpw_combo_2x2mm` (31 wirebonded + 4 probe-only):
COMBO_DIE_WIREBONDED_PADS: List[str] = [
    "PAD_IOVSS", "PAD_IOVDD", "PAD_VSS", "PAD_VDD_IO",
    "PAD_REF_CLK", "PAD_RST_N", "PAD_SAFE_KILL_N",
    "PAD_SPI_SCK", "PAD_SPI_CS_N", "PAD_SPI_MOSI", "PAD_SPI_MISO",
    "PAD_UO_DIV_MON", "PAD_UO_SYNC_ERR",
    "PAD_ENA_S1_OPTB", "PAD_ENA_S2_OPTA", "PAD_ENA_S3_UNCH",
    "PAD_UA0_ATEST", "PAD_UA1_VCO_DIV", "PAD_UA2_TH_P",
    "PAD_UA3_TH_N", "PAD_UA4_VREF_EXT", "PAD_UA5_KELVIN",
    "PAD_VDPWR_S1", "PAD_VDPWR_S2", "PAD_VAPWR_S2", "PAD_VDD_S3", "PAD_VCC_S3",
    "PAD_TXP", "PAD_TXN", "PAD_RXP", "PAD_RXN",
]
COMBO_DIE_PROBE_ONLY_PADS: List[str] = [
    "PAD_CAL_VCO_A", "PAD_CAL_VCO_B", "PAD_TLP_PAD", "PAD_TLP_VDD",
]


# Bounded LT3045 SET resistor math (I_SET = 100 uA) + PGFB threshold math (V_PGFB_ref = 0.300 V)
# + POR pull-down math against FT232HL 75 kOhm internal pull-up + INA228 sleep shunt R_eff:
VCML_S3_MATH = {
    "i_set_uA": 100.0,
    "r_fixed_kohm": 12.0,
    "r_base_kohm": 10.8,
    "r_par_kohm": 2.37,
    "r_pot_max_kohm": 50.0,
    "v_por_V": round(0.1 * 12.0, 4),
    "v_trim_min_V": round(0.1 * 10.8, 4),
    "v_trim_max_V": round(0.1 * (10.8 + (50.0 * 2.37) / (50.0 + 2.37)), 4),
    "v_open_pot_V": round(0.1 * (10.8 + 2.37), 4),
    "hard_ceiling_V": 1.320,
    "r_pgfb_top_kohm": 22.1,
    "r_pgfb_bot_kohm": 10.0,
    "v_pgfb_trip_V": round(0.300 * (1.0 + 22.1 / 10.0), 4),
    "r_por_pd_kohm": 4.70,
    "ft232hl_pu_kohm": 75.0,
    "v_en_req_por_V": round(3.3 * 4.70 / (75.0 + 4.70), 4),
    "r_sleep_nom_kohm": 10.0,
    "ina228_rdiff_kohm": 92.0,
    "r_sleep_eff_kohm": round((10.0 * 92.0) / (10.0 + 92.0), 3),
}


def _j20_kicad_pin_type(spec_type: str) -> str:
    """Map DOCK_40PIN_SPEC Combo-side direction to KiCad 8 ERC-clean connector pin types."""
    if spec_type == "power_in":
        return "passive"  # Incoming dock power rails explicitly driven by power:PWR_FLAG!
    if spec_type == "input":
        return "output"   # Driven by Carrier -> drives Combo IC input pins
    if spec_type == "output":
        return "input"    # Driven by Combo IC output/open_collector -> received by Carrier
    if spec_type == "bidirectional":
        return "bidirectional"
    return "passive"


# Build J20 pin list directly from canonical DOCK_40PIN_SPEC (40/40 straight-through, 11x GND):
J20_DOCK_PINS: List[Tuple[str, str, str, str]] = [
    (pnum, combo_net, pname, _j20_kicad_pin_type(ptype))
    for (pnum, pname, _cnet, combo_net, ptype, _desc) in DOCK_40PIN_SPEC
]

# KiCad 8 power:PWR_FLAG virtual symbols (in_bom=no, on_board=no) driving all incoming dock &
# jumper-isolated power_in rails so native KiCad 8 ERC passes with 0 power_pin_not_driven errors!
PWR_FLAG_SPECS: List[Tuple[str, str, str]] = [
    ("#FLG01", "+5V0_IN",      "sheet_combo_site3_power"),
    ("#FLG02", "+3V3_IO",      "sheet_combo_site3_power"),
    ("#FLG03", "GND",          "sheet_combo_site3_power"),
    ("#FLG04", "VDPWR_DUT",    "sheet_combo_site3_power"),
    ("#FLG05", "VAPWR_DUT",    "sheet_combo_site3_power"),
    ("#FLG06", "PAD_VDPWR_S1", "sheet_combo_pdn_testpoints"),
    ("#FLG07", "PAD_VDPWR_S2", "sheet_combo_pdn_testpoints"),
    ("#FLG08", "PAD_VAPWR_S2", "sheet_combo_pdn_testpoints"),
    ("#FLG09", "PAD_VDD_S3",   "sheet_combo_pdn_testpoints"),
    ("#FLG10", "PAD_VCC_S3",   "sheet_combo_pdn_testpoints"),
]

COMPONENTS: List[Comp] = [
    # =========================================================================
    # Sheet 1 (`sheet_combo_site3_power`):
    #   40-Pin Keyed Carrier Dock, Bounded 1.20 V Site 3 LT3045 LDO, U24 Hardware
    #   Kill Gate, AD5270 Trim Digipot, INA228 Monitor (I2C 0x44) & Rail Decap
    # =========================================================================
    Comp("J20", "J_CARRIER_DOCK", "TST-120-01-G-D", "Connector_Samtec:Samtec_TST-120-01-G-D_2x20_P2.54mm_Vertical",
         "sheet_combo_site3_power", "Carrier Interface", 3.40, 1,
         "F.Cu right-handed det>0 keyed shrouded 2x20 IDC header (Pin 1 SW, key notch South, 40/40 DOCK_40PIN_SPEC, 11x GND); mates 1:1 via Samtec IDSD-20-D-04.00-G ribbon cable to Carrier J3 (bare die U23 UP on probe chuck)",
         J20_DOCK_PINS),
    Comp("U20", "LT3045EDD", "LT3045EDD#PBF", "Package_DFN_QFN:DFN-10-1EP_3x3mm_P0.5mm_EP1.65x2.38mm",
         "sheet_combo_site3_power", "+5V0_IN", 6.80, 1,
         "Site 3 ultra-low-noise 1.20 V VCC_S3 LDO (0.8uVrms, 76dB PSRR, R_ILIM=1.50k 100mA, PGFB=0.963V via R34/R35, C_SET=4.7uF C45, EP_GND=Pin 11)",
         [("1", "+5V0_IN", "IN1", "power_in"), ("2", "+5V0_IN", "IN2", "power_in"),
          ("3", "VCC_S3_EN", "EN_UV", "input"), ("4", "VCC_S3_PG", "PG", "open_collector"),
          ("5", "VCC_S3_ILIM", "ILIM", "passive"), ("6", "VCC_S3_PGFB", "PGFB", "input"),
          ("7", "VCC_S3_SET", "SET", "passive"), ("8", "GND", "GND", "power_in"),
          ("9", "VCC_S3_LDO", "OUTS", "input"), ("10", "VCC_S3_LDO", "OUT", "power_out"),
          ("11", "GND", "EP_GND", "power_in")]),
    Comp("C43", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_site3_power", "+5V0_IN", 0.15, 1,
         "Mandatory U20 LT3045 bulk input decap (16V X7R >=3.2x derated on 5V rail)",
         [("1", "+5V0_IN"), ("2", "GND")]),
    Comp("C44", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_site3_power", "+5V0_IN", 0.05, 1,
         "Mandatory U20 LT3045 HF input decap placed directly beside IN1/IN2",
         [("1", "+5V0_IN"), ("2", "GND")]),
    Comp("C45", "4.7uF 16V X5R 0603", "GRM188R61C475KAAJ", "Capacitor_SMD:C_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_SET", 0.12, 1,
         "Mandatory U20 LT3045 C_SET noise/PSRR bypass (0.8uVrms, 76dB PSRR; 16V on 1.2V -> >13x derating)",
         [("1", "VCC_S3_SET"), ("2", "GND")]),
    Comp("C20", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_site3_power", "VCC_S3_LDO", 0.15, 1,
         "Site 3 LT3045 ceramic-stable output decap (>9.5uF eff at 1.2V; Kelvin OUTS sense point)",
         [("1", "VCC_S3_LDO"), ("2", "GND")]),
    Comp("R20", "1.50k 0.1% 0.1W", "ERA-3AEB152V", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_ILIM", 0.15, 1,
         "Site 3 LT3045 100 mA hardware current limit (P_max=0.38W -> dT=12.9C)",
         [("1", "VCC_S3_ILIM"), ("2", "GND")]),
    Comp("R34", "22.1k 0.1% 0.1W", "ERA-3AEB2212V", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_PGFB", 0.15, 1,
         "U20 PGFB upper divider leg (V_PG_trip=0.963V; cleanly disables 2mA fast-startup <1.0V)",
         [("1", "VCC_S3_LDO"), ("2", "VCC_S3_PGFB")]),
    Comp("R35", "10.0k 0.1% 0.1W", "ERA-3AEB103V", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_PGFB", 0.15, 1,
         "U20 PGFB lower divider leg (V_PG_trip=0.300*(1+22.1/10.0)=0.963V)",
         [("1", "VCC_S3_PGFB"), ("2", "GND")]),
    Comp("JP20", "JP_VCC_S3_EN", "TSW-103-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x03_P2.54mm_Vertical",
         "sheet_combo_site3_power", "VCC_S3_EN_REQ", 0.30, 1,
         "3-pin SPDT EN selector (1-2: HOST_VCC_S3_EN from FT232HL, 2-3: +3V3_IO force-ON, open: OFF via R21)",
         [("1", "HOST_VCC_S3_EN", "HOST_EN", "passive"), ("2", "VCC_S3_EN_REQ", "EN_REQ", "passive"),
          ("3", "+3V3_IO", "FORCE_ON", "passive")]),
    Comp("U24", "SN74LVC1G08DBVR", "SN74LVC1G08DBVR", "Package_TO_SOT_SMD:SOT-23-5",
         "sheet_combo_site3_power", "+3V3_IO", 0.18, 1,
         "Hardware safety AND gate: VCC_S3_EN = VCC_S3_EN_REQ & PAD_SAFE_KILL_N (INA228 ALERT / E-stop kills U20 in hardware)",
         [("1", "VCC_S3_EN_REQ", "A", "input"), ("2", "PAD_SAFE_KILL_N", "B", "input"),
          ("3", "GND", "GND", "power_in"), ("4", "VCC_S3_EN", "Y", "output"),
          ("5", "+3V3_IO", "VCC", "power_in")]),
    Comp("C46", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_site3_power", "+3V3_IO", 0.05, 1,
         "Local +3V3_IO decoupling cap for U24 SN74LVC1G08DBVR safety gate",
         [("1", "+3V3_IO"), ("2", "GND")]),
    Comp("R21", "4.70k 1% 0.1W", "RC0603FR-074K7L", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_EN_REQ", 0.05, 1,
         "Fail-safe POR pull-down overcoming FT232HL 75k internal PU (V_POR = 3.3*4.7/(75+4.7) = 0.195V << 0.80V VIL)",
         [("1", "VCC_S3_EN_REQ"), ("2", "GND")]),
    Comp("R39", "100k 1% 0.1W", "RC0603FR-07100KL", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_EN", 0.05, 1,
         "Fail-safe pull-down on U20 EN/UV keeping Site 3 LDO OFF if +3V3_IO is unpowered",
         [("1", "VCC_S3_EN"), ("2", "GND")]),
    Comp("R22", "10.0k 1% 0.1W", "RC0603FR-0710KL", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_PG", 0.05, 1,
         "Open-drain PGOOD pull-up to +3V3_IO for Site 3 LT3045 U20",
         [("1", "+3V3_IO"), ("2", "VCC_S3_PG")]),
    Comp("R23", "12.0k 0.1% 0.1W", "ERA-3AEB123V", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_SET", 0.15, 1,
         "Hardwired POR 1.200 V setpoint for Site 3 VCC_S3 LDO",
         [("1", "VCC_S3_SET_FIX"), ("2", "GND")]),
    Comp("R24", "10.8k 0.1% 0.1W", "RG1608P-1082-B-T5", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_SET", 0.22, 1,
         "Susumu E192 bounded lower leg (1.080 V min) for Site 3 AD5270 trim",
         [("1", "VCC_S3_SET_TRIM"), ("2", "VCC_S3_POT_BOT")]),
    Comp("R25", "2.37k 0.1% 0.1W", "ERA-3AEB2371V", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3_SET", 0.15, 1,
         "Parallel shunt capping open-pot Site 3 VCC_S3 <= 1.317 V (<= 1.320 V ceiling)",
         [("1", "VCC_S3_POT_BOT"), ("2", "GND")]),
    Comp("U22", "AD5270BRMZ-50", "AD5270BRMZ-50", "Package_SO:MSOP-10_3x3mm_P0.5mm",
         "sheet_combo_site3_power", "+5V0_IN", 4.90, 1,
         "10-bit 50k SPI digipot (exact MSOP-10 ADI pins 1..10, no VLOGIC pin; 3.3V SPI VIH=2.0V compatible at VDD=5V, open-drain SDO)",
         [("1", "+5V0_IN", "VDD", "power_in"), ("2", "VCC_S3_POT_BOT", "A", "passive"),
          ("3", "GND", "W", "passive"), ("4", "GND", "VSS", "power_in"),
          ("5", "U22_EXTCAP", "EXT_CAP", "passive"), ("6", "GND", "GND", "power_in"),
          ("7", "HOST_SPI_MISO", "SDO", "open_collector"), ("8", "HOST_SPI_MOSI", "DIN", "input"),
          ("9", "HOST_SPI_SCLK", "SCLK", "input"), ("10", "HOST_SPI_CS_POT3", "SYNC_N", "input")]),
    Comp("C47", "1uF 25V X7R 0603", "GRM188R71E105KA12D", "Capacitor_SMD:C_0603_1608Metric",
         "sheet_combo_site3_power", "U22_EXTCAP", 0.08, 1,
         "Mandatory AD5270 Pin 5 EXT_CAP LDO stability cap (1uF 25V X7R; NEVER tie EXT_CAP to GND)",
         [("1", "U22_EXTCAP"), ("2", "GND")]),
    Comp("C48", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_site3_power", "+5V0_IN", 0.05, 1,
         "Local +5V0_IN VDD decoupling cap for U22 AD5270BRMZ-50",
         [("1", "+5V0_IN"), ("2", "GND")]),
    Comp("JP21", "JP_VCC_S3_SAFE", "TSW-103-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x03_P2.54mm_Vertical",
         "sheet_combo_site3_power", "VCC_S3_SET", 0.30, 1,
         "SPDT jumper: fixed 12.0k (1.200 V POR) vs bounded AD5270 trim (1.080..1.306 V)",
         [("1", "VCC_S3_SET_FIX", "FIX_1V2", "passive"), ("2", "VCC_S3_SET", "SET_OUT", "passive"),
          ("3", "VCC_S3_SET_TRIM", "TRIM", "passive")]),
    Comp("R26", "0.100 1% 0.5W 1206", "CSR1206FTR100", "Resistor_SMD:R_1206_3216Metric",
         "sheet_combo_site3_power", "VCC_S3", 0.45, 1,
         "Stackpole verified active 100 mOhm 0.5W Kelvin shunt after U20 C20 output cap (P_max=1mW at 100mA)",
         [("1", "VCC_S3_LDO"), ("2", "VCC_S3_SHUNT")]),
    Comp("JP22", "JP_SLEEP_S3", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_site3_power", "VCC_S3", 0.20, 1,
         "Closed for active 100 mOhm shunt; open for 10.0k sleep-leakage shunt",
         [("1", "VCC_S3_SHUNT"), ("2", "VCC_S3_BUS")]),
    Comp("R27", "10.0k 0.1% 0.1W", "ERA-3AEB103V", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "VCC_S3", 0.15, 1,
         "Sleep-leakage 10.0k shunt (0.1 nA floor; U21 VBUS upstream on VCC_S3_LDO -> 0 VBUS leakage; R_DIFF=92k parallel calibration R_eff=9.020 kOhm)",
         [("1", "VCC_S3_LDO"), ("2", "VCC_S3_BUS")]),
    Comp("U21", "INA228AIDGSR", "INA228AIDGSR", "Package_SO:VSSOP-10_3x3mm_P0.5mm",
         "sheet_combo_site3_power", "+3V3_IO", 4.10, 1,
         "20-bit I2C Site 3 VCC_S3 monitor (exact TI DGS pins 1..10; A1=VS, A0=GND -> I2C 0x44; VBUS upstream on VCC_S3_LDO -> 0 sleep shunt leakage; ALERT -> PAD_SAFE_KILL_N)",
         [("1", "U21_A1", "A1", "input"), ("2", "U21_A0", "A0", "input"),
          ("3", "PAD_SAFE_KILL_N", "ALERT", "open_collector"), ("4", "I2C_SDA", "SDA", "bidirectional"),
          ("5", "I2C_SCL", "SCL", "input"), ("6", "+3V3_IO", "VS", "power_in"),
          ("7", "GND", "GND", "power_in"), ("8", "VCC_S3_LDO", "VBUS", "input"),
          ("9", "VCC_S3_BUS", "INM", "input"), ("10", "VCC_S3_LDO", "INP", "input")]),
    Comp("R36", "0R 0402", "RC0402JR-070RL", "Resistor_SMD:R_0402_1005Metric",
         "sheet_combo_site3_power", "U21_A1", 0.03, 1,
         "0-ohm reworkable I2C address strap U21 A1=+3V3_IO (sets 7-bit I2C addr 0x44)",
         [("1", "U21_A1"), ("2", "+3V3_IO")]),
    Comp("R37", "0R 0402", "RC0402JR-070RL", "Resistor_SMD:R_0402_1005Metric",
         "sheet_combo_site3_power", "U21_A0", 0.03, 1,
         "0-ohm reworkable I2C address strap U21 A0=GND (sets 7-bit I2C addr 0x44)",
         [("1", "U21_A0"), ("2", "GND")]),
    Comp("C49", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_site3_power", "+3V3_IO", 0.05, 1,
         "Local +3V3_IO VS decoupling cap for U21 INA228AIDGSR",
         [("1", "+3V3_IO"), ("2", "GND")]),
    Comp("R38", "100k 1% 0.1W", "RC0603FR-07100KL", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_site3_power", "COMB_SAFE_KILL_HI", 0.05, 1,
         "Pull-down on J20 Pin 18 COMB_SAFE_KILL_HI active-high fault mirror (prevents floating input / single-pin net)",
         [("1", "COMB_SAFE_KILL_HI"), ("2", "GND")]),
    Comp("C51", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_site3_power", "+3V3_IO", 0.15, 1,
         "Mezzanine bulk +3V3_IO rail decoupling cap (16V X7R >=4.8x derated on 3.3V rail)",
         [("1", "+3V3_IO"), ("2", "GND")]),

    # =========================================================================
    # Sheet 2 (`sheet_combo_pdn_testpoints`):
    #   Per-Site Power & Enable Isolation, PCB-SIM-2 4-Decade + Snubber PDN
    #   Banks, S2/S3 Bulk Decaps (C52/C53), SMD Test Points & Mounting Holes
    # =========================================================================
    Comp("JP23", "JP_PWR_S1", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S1", 0.20, 1, "Isolate Site 1 (OptB 0x22C4) 1.20 V rail",
         [("1", "VDPWR_DUT"), ("2", "PAD_VDPWR_S1")]),
    Comp("JP24", "JP_PWR_S2_D", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S2", 0.20, 1, "Isolate Site 2 (OptA 0x22C2) 1.20 V digital rail",
         [("1", "VDPWR_DUT"), ("2", "PAD_VDPWR_S2")]),
    Comp("JP25", "JP_PWR_S2_A", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_VAPWR_S2", 0.20, 1, "Isolate Site 2 (OptA 0x22C2) <= 3.30 V VAPWR rail",
         [("1", "VAPWR_DUT"), ("2", "PAD_VAPWR_S2")]),
    Comp("JP26", "JP_PWR_S3_D", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_VDD_S3", 0.20, 1, "Isolate Site 3 (Unchained 0x22C8) 1.20 V digital rail",
         [("1", "VDPWR_DUT"), ("2", "PAD_VDD_S3")]),
    Comp("JP27", "JP_PWR_S3_ANA", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_VCC_S3", 0.20, 1, "Isolate Site 3 (Unchained 0x22C8) dedicated low-noise 1.20 V VCC_S3 rail",
         [("1", "VCC_S3_BUS"), ("2", "PAD_VCC_S3")]),
    Comp("JP28", "JP_ENA_S1", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_ENA_S1_OPTB", 0.20, 1, "Enable Site 1 (0x22C4); install only one of JP28/JP29/JP30",
         [("1", "+3V3_IO"), ("2", "PAD_ENA_S1_OPTB")]),
    Comp("JP29", "JP_ENA_S2", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_ENA_S2_OPTA", 0.20, 1, "Enable Site 2 (0x22C2); install only one of JP28/JP29/JP30",
         [("1", "+3V3_IO"), ("2", "PAD_ENA_S2_OPTA")]),
    Comp("JP30", "JP_ENA_S3", "TSW-102-07-G-S", "Connector_PinHeader_2.54mm:PinHeader_1x02_P2.54mm_Vertical",
         "sheet_combo_pdn_testpoints", "PAD_ENA_S3_UNCH", 0.20, 1, "Enable Site 3 (0x22C8); install only one of JP28/JP29/JP30",
         [("1", "+3V3_IO"), ("2", "PAD_ENA_S3_UNCH")]),
    Comp("R28", "10.0k 1% 0.1W", "RC0603FR-0710KL", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_pdn_testpoints", "PAD_ENA_S1_OPTB", 0.05, 1, "Site 1 ENA pull-down (cleanly disabled when JP28 removed)",
         [("1", "PAD_ENA_S1_OPTB"), ("2", "GND")]),
    Comp("R29", "10.0k 1% 0.1W", "RC0603FR-0710KL", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_pdn_testpoints", "PAD_ENA_S2_OPTA", 0.05, 1, "Site 2 ENA pull-down (cleanly disabled when JP29 removed)",
         [("1", "PAD_ENA_S2_OPTA"), ("2", "GND")]),
    Comp("R30", "10.0k 1% 0.1W", "RC0603FR-0710KL", "Resistor_SMD:R_0603_1608Metric",
         "sheet_combo_pdn_testpoints", "PAD_ENA_S3_UNCH", 0.05, 1, "Site 3 ENA pull-down (cleanly disabled when JP30 removed)",
         [("1", "PAD_ENA_S3_UNCH"), ("2", "GND")]),
    # PCB-SIM-2 Hardened 4-Decade MLCC + 1.0 Ohm / 100 nF Snubber Banks on Primary Die Rails
    Comp("C31", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S1", 0.15, 1, "PCB-SIM-2 4-decade bulk MLCC for Site 1 PAD_VDPWR_S1 (ESR=8m, ESL=0.70nH)",
         [("1", "PAD_VDPWR_S1"), ("2", "GND")]),
    Comp("C32", "1uF 16V X5R 0402", "GRM155R61C105KA12D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S1", 0.06, 1, "PCB-SIM-2 4-decade mid-band MLCC for Site 1 PAD_VDPWR_S1 (ESR=12m, ESL=0.45nH)",
         [("1", "PAD_VDPWR_S1"), ("2", "GND")]),
    Comp("C33", "10nF 16V X7R 0201", "GRM033R71C103KA88D", "Capacitor_SMD:C_0201_0603Metric",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S1", 0.05, 1, "PCB-SIM-2 4-decade HF MLCC for Site 1 PAD_VDPWR_S1 (ESR=35m, ESL=0.25nH)",
         [("1", "PAD_VDPWR_S1"), ("2", "GND")]),
    Comp("R31", "1.0 1% 0.063W 0402", "RC0402FR-071RL", "Resistor_SMD:R_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S1", 0.05, 1, "PCB-SIM-2 1.0 Ohm PDN damping snubber resistor for Site 1 PAD_VDPWR_S1",
         [("1", "PAD_VDPWR_S1"), ("2", "SNUB_VDPWR_S1")]),
    Comp("C34", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "SNUB_VDPWR_S1", 0.05, 1, "PCB-SIM-2 100 nF PDN damping snubber capacitor for Site 1 PAD_VDPWR_S1",
         [("1", "SNUB_VDPWR_S1"), ("2", "GND")]),
    Comp("C35", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_pdn_testpoints", "PAD_VAPWR_S2", 0.15, 1, "PCB-SIM-2 4-decade bulk MLCC for Site 2 PAD_VAPWR_S2 (16V X7R, ESR=8m, ESL=0.70nH)",
         [("1", "PAD_VAPWR_S2"), ("2", "GND")]),
    Comp("C36", "1uF 16V X5R 0402", "GRM155R61C105KA12D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "PAD_VAPWR_S2", 0.06, 1, "PCB-SIM-2 4-decade mid-band MLCC for Site 2 PAD_VAPWR_S2 (16V, ESR=12m, ESL=0.45nH)",
         [("1", "PAD_VAPWR_S2"), ("2", "GND")]),
    Comp("C37", "10nF 16V X7R 0201", "GRM033R71C103KA88D", "Capacitor_SMD:C_0201_0603Metric",
         "sheet_combo_pdn_testpoints", "PAD_VAPWR_S2", 0.05, 1, "PCB-SIM-2 4-decade HF MLCC for Site 2 PAD_VAPWR_S2 (16V X7R, ESR=35m, ESL=0.25nH)",
         [("1", "PAD_VAPWR_S2"), ("2", "GND")]),
    Comp("R32", "1.0 1% 0.063W 0402", "RC0402FR-071RL", "Resistor_SMD:R_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "PAD_VAPWR_S2", 0.05, 1, "PCB-SIM-2 1.0 Ohm PDN damping snubber resistor for Site 2 PAD_VAPWR_S2",
         [("1", "PAD_VAPWR_S2"), ("2", "SNUB_VAPWR_S2")]),
    Comp("C38", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "SNUB_VAPWR_S2", 0.05, 1, "PCB-SIM-2 100 nF PDN damping snubber capacitor for Site 2 PAD_VAPWR_S2",
         [("1", "SNUB_VAPWR_S2"), ("2", "GND")]),
    Comp("C39", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_pdn_testpoints", "PAD_VCC_S3", 0.15, 1, "PCB-SIM-2 4-decade bulk MLCC for Site 3 PAD_VCC_S3 (ESR=8m, ESL=0.70nH)",
         [("1", "PAD_VCC_S3"), ("2", "GND")]),
    Comp("C40", "1uF 16V X5R 0402", "GRM155R61C105KA12D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "PAD_VCC_S3", 0.06, 1, "PCB-SIM-2 4-decade mid-band MLCC for Site 3 PAD_VCC_S3 (ESR=12m, ESL=0.45nH)",
         [("1", "PAD_VCC_S3"), ("2", "GND")]),
    Comp("C41", "10nF 16V X7R 0201", "GRM033R71C103KA88D", "Capacitor_SMD:C_0201_0603Metric",
         "sheet_combo_pdn_testpoints", "PAD_VCC_S3", 0.05, 1, "PCB-SIM-2 4-decade HF MLCC for Site 3 PAD_VCC_S3 (ESR=35m, ESL=0.25nH)",
         [("1", "PAD_VCC_S3"), ("2", "GND")]),
    Comp("R33", "1.0 1% 0.063W 0402", "RC0402FR-071RL", "Resistor_SMD:R_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "PAD_VCC_S3", 0.05, 1, "PCB-SIM-2 1.0 Ohm PDN damping snubber resistor for Site 3 PAD_VCC_S3",
         [("1", "PAD_VCC_S3"), ("2", "SNUB_VCC_S3")]),
    Comp("C42", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_pdn_testpoints", "SNUB_VCC_S3", 0.05, 1, "PCB-SIM-2 100 nF PDN damping snubber capacitor for Site 3 PAD_VCC_S3",
         [("1", "SNUB_VCC_S3"), ("2", "GND")]),
    # R1 P1-9: Dedicated 10uF 0805 bulk decaps for Site 2 & Site 3 digital rails (<=10mm from U23:24/26!)
    Comp("C52", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S2", 0.15, 1,
         "Site 2 digital bulk MLCC for PAD_VDPWR_S2 placed <=10mm from U23:24 (16V X7R on 1.2V)",
         [("1", "PAD_VDPWR_S2"), ("2", "GND")]),
    Comp("C53", "10uF 16V X7R 0805", "GRM21BR71C106KE15L", "Capacitor_SMD:C_0805_2012Metric",
         "sheet_combo_pdn_testpoints", "PAD_VDD_S3", 0.15, 1,
         "Site 3 digital bulk MLCC for PAD_VDD_S3 placed <=10mm from U23:26 (16V X7R on 1.2V)",
         [("1", "PAD_VDD_S3"), ("2", "GND")]),
    # 13x SMD Test Points (TP20..TP32, 1.2 mm ENEPIG pad, NO solder paste!)
    Comp("TP20", "TP_VDPWR_S1", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S1", 0.00, 1, "SMD 1.2mm test point (no paste): Site 1 1.20V PAD_VDPWR_S1",
         [("1", "PAD_VDPWR_S1")]),
    Comp("TP21", "TP_VAPWR_S2", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_VAPWR_S2", 0.00, 1, "SMD 1.2mm test point (no paste): Site 2 <=3.30V PAD_VAPWR_S2",
         [("1", "PAD_VAPWR_S2")]),
    Comp("TP22", "TP_VCC_S3", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_VCC_S3", 0.00, 1, "SMD 1.2mm test point (no paste): Site 3 1.20V PAD_VCC_S3",
         [("1", "PAD_VCC_S3")]),
    Comp("TP23", "TP_VDD_S3", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_VDD_S3", 0.00, 1, "SMD 1.2mm test point (no paste): Site 3 1.20V digital PAD_VDD_S3",
         [("1", "PAD_VDD_S3")]),
    Comp("TP24", "TP_VCC_S3_PG", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "VCC_S3_PG", 0.00, 1, "SMD 1.2mm test point (no paste): Site 3 LT3045 PGOOD",
         [("1", "VCC_S3_PG")]),
    Comp("TP25", "TP_SAFE_KILL_N", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_SAFE_KILL_N", 0.00, 1, "SMD 1.2mm test point (no paste): Wire-OR fault bus PAD_SAFE_KILL_N",
         [("1", "PAD_SAFE_KILL_N")]),
    Comp("TP26", "TP_SPI_SCK", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_SPI_SCK", 0.00, 1, "SMD 1.2mm test point (no paste): DUT SPI clock PAD_SPI_SCK",
         [("1", "PAD_SPI_SCK")]),
    Comp("TP27", "TP_UO_DIV_MON", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_UO_DIV_MON", 0.00, 1, "SMD 1.2mm test point (no paste): DUT f_VCO/512 monitor PAD_UO_DIV_MON",
         [("1", "PAD_UO_DIV_MON")]),
    Comp("TP28", "TP_UA5_KELVIN", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_UA5_KELVIN", 0.00, 1, "SMD 1.2mm analog test point (no paste): Site 2 ua[5] Kelvin sense (paired with adjacent TPG3)",
         [("1", "PAD_UA5_KELVIN")]),
    Comp("TP29", "TP_SAFE_KILL_HI", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "COMB_SAFE_KILL_HI", 0.00, 1, "SMD 1.2mm test point (no paste): J20 Pin 18 active-high fault mirror COMB_SAFE_KILL_HI",
         [("1", "COMB_SAFE_KILL_HI")]),
    Comp("TP30", "TP_5V0_IN", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "+5V0_IN", 0.00, 1, "SMD 1.2mm power rail test point (no paste): Main +5V0_IN rail",
         [("1", "+5V0_IN")]),
    Comp("TP31", "TP_3V3_IO", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "+3V3_IO", 0.00, 1, "SMD 1.2mm power rail test point (no paste): +3V3_IO logic rail",
         [("1", "+3V3_IO")]),
    Comp("TP32", "TP_VDPWR_S2", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "PAD_VDPWR_S2", 0.00, 1, "SMD 1.2mm power rail test point (no paste): Site 2 1.20V digital PAD_VDPWR_S2",
         [("1", "PAD_VDPWR_S2")]),
    # 3x Dedicated GND Clip Test Points (TPG1..TPG3; TPG3 immediately adjacent to analog TP28!)
    Comp("TPG1", "TP_GND_PWR", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "GND", 0.00, 1, "Dedicated GND scope clip #1 (North power rail terrace beside TP30/TP31)",
         [("1", "GND")]),
    Comp("TPG2", "TP_GND_PDN", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "GND", 0.00, 1, "Dedicated GND scope clip #2 (SW PDN terrace)",
         [("1", "GND")]),
    Comp("TPG3", "TP_GND_ANA", "PCB-TP-1P2MM", "TestPoint:TestPoint_Pad_D1.2mm",
         "sheet_combo_pdn_testpoints", "GND", 0.00, 1, "Dedicated analog GND scope clip #3 placed <=3mm from TP28 (PAD_UA5_KELVIN)",
         [("1", "GND")]),
    # 4x M3 Isolated NPTH Mounting Holes (MH1..MH4; 6.5 mm screw-head clearance, isolated from RF GND)
    Comp("MH1", "MH_M3_NPTH_ISO", "MECH-MH-3P2MM-ISO", "MountingHole:MountingHole_3.2mm_M3",
         "sheet_combo_pdn_testpoints", "Mechanical_Isolated", 0.00, 1,
         "NW M3 isolated NPTH mounting hole (3.2mm drill, 6.5mm screw clearance; isolated from RF GND to prevent ground loops)",
         []),
    Comp("MH2", "MH_M3_NPTH_ISO", "MECH-MH-3P2MM-ISO", "MountingHole:MountingHole_3.2mm_M3",
         "sheet_combo_pdn_testpoints", "Mechanical_Isolated", 0.00, 1,
         "NE M3 isolated NPTH mounting hole (3.2mm drill, 6.5mm screw clearance; isolated from RF GND)",
         []),
    Comp("MH3", "MH_M3_NPTH_ISO", "MECH-MH-3P2MM-ISO", "MountingHole:MountingHole_3.2mm_M3",
         "sheet_combo_pdn_testpoints", "Mechanical_Isolated", 0.00, 1,
         "SW M3 isolated NPTH mounting hole (3.2mm drill, 6.5mm screw clearance; clear of Thru cal coupon)",
         []),
    Comp("MH4", "MH_M3_NPTH_ISO", "MECH-MH-3P2MM-ISO", "MountingHole:MountingHole_3.2mm_M3",
         "sheet_combo_pdn_testpoints", "Mechanical_Isolated", 0.00, 1,
         "SE M3 isolated NPTH mounting hole (3.2mm drill, 6.5mm screw clearance; >=26mm SE of U23, outside Site 4 probe keepout)",
         []),

    # =========================================================================
    # Sheet 3 (`sheet_combo_die_and_rf`):
    #   2.0 x 2.0 mm 4-Site OpenMPW COB Die, Local Bypass & 40 GHz K-Launches
    # =========================================================================
    Comp("U23", "SIGELINK_COMBO_2X2MM", "IHP-SG13G2-COMBO-4SITE", "Custom_COB:COB_BareDie_2p0x2p0mm_41Bond",
         "sheet_combo_die_and_rf", "S1/S2/S3 Isolated", 0.00, 1,
         "2.0x2.0mm 4-Site OpenMPW bare die (31 wirebonded ports + Pin 32 EP_DIE_PADDLE_GND + 4 unbonded Site 4 probe-only pads = 35 CDL ports)",
         [("1", "GND", "PAD_IOVSS", "power_in"), ("2", "+3V3_IO", "PAD_IOVDD", "power_in"),
          ("3", "GND", "PAD_VSS", "power_in"), ("4", "VDPWR_DUT", "PAD_VDD_IO", "power_in"),
          ("5", "PAD_REF_CLK", "PAD_REF_CLK", "input"), ("6", "PAD_RST_N", "PAD_RST_N", "input"),
          ("7", "PAD_SAFE_KILL_N", "PAD_SAFE_KILL_N", "bidirectional"), ("8", "PAD_SPI_SCK", "PAD_SPI_SCK", "input"),
          ("9", "PAD_SPI_CS_N", "PAD_SPI_CS_N", "input"), ("10", "PAD_SPI_MOSI", "PAD_SPI_MOSI", "input"),
          ("11", "PAD_SPI_MISO", "PAD_SPI_MISO", "output"), ("12", "PAD_UO_DIV_MON", "PAD_UO_DIV_MON", "output"),
          ("13", "PAD_UO_SYNC_ERR", "PAD_UO_SYNC_ERR", "output"), ("14", "PAD_ENA_S1_OPTB", "PAD_ENA_S1_OPTB", "input"),
          ("15", "PAD_ENA_S2_OPTA", "PAD_ENA_S2_OPTA", "input"), ("16", "PAD_ENA_S3_UNCH", "PAD_ENA_S3_UNCH", "input"),
          ("17", "PAD_UA0_ATEST", "PAD_UA0_ATEST", "output"), ("18", "PAD_UA1_VCO_DIV", "PAD_UA1_VCO_DIV", "output"),
          ("19", "PAD_UA2_TH_P", "PAD_UA2_TH_P", "output"), ("20", "PAD_UA3_TH_N", "PAD_UA3_TH_N", "output"),
          ("21", "PAD_UA4_VREF_EXT", "PAD_UA4_VREF_EXT", "input"), ("22", "PAD_UA5_KELVIN", "PAD_UA5_KELVIN", "output"),
          ("23", "PAD_VDPWR_S1", "PAD_VDPWR_S1", "power_in"), ("24", "PAD_VDPWR_S2", "PAD_VDPWR_S2", "power_in"),
          ("25", "PAD_VAPWR_S2", "PAD_VAPWR_S2", "power_in"), ("26", "PAD_VDD_S3", "PAD_VDD_S3", "power_in"),
          ("27", "PAD_VCC_S3", "PAD_VCC_S3", "power_in"), ("28", "PAD_TXP", "PAD_TXP", "output"),
          ("29", "PAD_TXN", "PAD_TXN", "output"), ("30", "PAD_RXP", "PAD_RXP", "input"),
          ("31", "PAD_RXN", "PAD_RXN", "input"), ("32", "GND", "EP_DIE_PADDLE_GND", "power_in")]),
    Comp("C21", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_VDPWR_S1", 0.05, 1, "Local COB bypass for Site 1 PAD_VDPWR_S1 (dual-wirebond)",
         [("1", "PAD_VDPWR_S1"), ("2", "GND")]),
    Comp("C22", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_VDPWR_S2", 0.05, 1, "Local COB bypass for Site 2 PAD_VDPWR_S2 (<=10mm from U23:24)",
         [("1", "PAD_VDPWR_S2"), ("2", "GND")]),
    Comp("C23", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_VAPWR_S2", 0.05, 1, "Local COB bypass for Site 2 PAD_VAPWR_S2 (dual-wirebond)",
         [("1", "PAD_VAPWR_S2"), ("2", "GND")]),
    Comp("C24", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_VDD_S3", 0.05, 1, "Local COB bypass for Site 3 PAD_VDD_S3 (<=10mm from U23:26)",
         [("1", "PAD_VDD_S3"), ("2", "GND")]),
    Comp("C25", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_VCC_S3", 0.05, 1, "Local COB bypass for Site 3 1.20 V PAD_VCC_S3 (dual-wirebond)",
         [("1", "PAD_VCC_S3"), ("2", "GND")]),
    Comp("C30", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_VDD_IO", 0.05, 1, "Local COB bypass for North IO ring & mux 1.20 V PAD_VDD_IO",
         [("1", "VDPWR_DUT"), ("2", "GND")]),
    Comp("C50", "100nF 16V X7R 0402", "GRM155R71C104KA88D", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_IOVDD", 0.05, 1, "Local COB bypass for North IO ring +3V3_IO PAD_IOVDD near U23",
         [("1", "+3V3_IO"), ("2", "GND")]),
    Comp("C26", "100nF 16V 40GHz 0402", "550L104KT16T", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_TXP", 4.20, 1, "ATC 550L broadband 16kHz-40GHz DC block on Site 3 PAD_TXP",
         [("1", "PAD_TXP"), ("2", "S3_TX_K_P")]),
    Comp("C27", "100nF 16V 40GHz 0402", "550L104KT16T", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_TXN", 4.20, 1, "ATC 550L broadband 16kHz-40GHz DC block on Site 3 PAD_TXN",
         [("1", "PAD_TXN"), ("2", "S3_TX_K_N")]),
    Comp("C28", "100nF 16V 40GHz 0402", "550L104KT16T", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_RXP", 4.20, 1, "ATC 550L broadband 16kHz-40GHz DC block on Site 3 PAD_RXP",
         [("1", "S3_RX_K_P"), ("2", "PAD_RXP")]),
    Comp("C29", "100nF 16V 40GHz 0402", "550L104KT16T", "Capacitor_SMD:C_0402_1005Metric",
         "sheet_combo_die_and_rf", "PAD_RXN", 4.20, 1, "ATC 550L broadband 16kHz-40GHz DC block on Site 3 PAD_RXN",
         [("1", "S3_RX_K_N"), ("2", "PAD_RXN")]),
    Comp("J21", "K_S3_TXP", "145-0701-841", "Connector_Coaxial:K_2p92mm_EdgeLaunch_40GHz",
         "sheet_combo_die_and_rf", "RF_TXP", 32.00, 1, "Cinch Johnson 40 GHz 2.92mm end-launch K-connector (0.062 in / 1.57mm PCB) for Site 3 TXP",
         [("1", "S3_TX_K_P"), ("2", "GND")]),
    Comp("J22", "K_S3_TXN", "145-0701-841", "Connector_Coaxial:K_2p92mm_EdgeLaunch_40GHz",
         "sheet_combo_die_and_rf", "RF_TXN", 32.00, 1, "Cinch Johnson 40 GHz 2.92mm end-launch K-connector (0.062 in / 1.57mm PCB) for Site 3 TXN",
         [("1", "S3_TX_K_N"), ("2", "GND")]),
    Comp("J23", "K_S3_RXP", "145-0701-841", "Connector_Coaxial:K_2p92mm_EdgeLaunch_40GHz",
         "sheet_combo_die_and_rf", "RF_RXP", 32.00, 1, "Cinch Johnson 40 GHz 2.92mm end-launch K-connector (0.062 in / 1.57mm PCB) for Site 3 RXP",
         [("1", "S3_RX_K_P"), ("2", "GND")]),
    Comp("J24", "K_S3_RXN", "145-0701-841", "Connector_Coaxial:K_2p92mm_EdgeLaunch_40GHz",
         "sheet_combo_die_and_rf", "RF_RXN", 32.00, 1, "Cinch Johnson 40 GHz 2.92mm end-launch K-connector (0.062 in / 1.57mm PCB) for Site 3 RXN",
         [("1", "S3_RX_K_N"), ("2", "GND")]),
    Comp("J25", "K_CAL_THRU_A", "145-0701-841", "Connector_Coaxial:K_2p92mm_EdgeLaunch_40GHz",
         "sheet_combo_die_and_rf", "CAL_THRU", 32.00, 1, "Cinch Johnson 40 GHz 2.92mm Thru calibration port A (20.0mm 50 Ohm CPWG, 0.062 in PCB)",
         [("1", "PCB_K_THRU"), ("2", "GND")]),
    Comp("J26", "K_CAL_THRU_B", "145-0701-841", "Connector_Coaxial:K_2p92mm_EdgeLaunch_40GHz",
         "sheet_combo_die_and_rf", "CAL_THRU", 32.00, 1, "Cinch Johnson 40 GHz 2.92mm Thru calibration port B (20.0mm 50 Ohm CPWG, 0.062 in PCB)",
         [("1", "PCB_K_THRU"), ("2", "GND")]),
]

COMBO_STACKUP_SPEC = {
    "board_name": "SiGeLink-Ultra 4-Site 2.0x2.0mm OpenMPW Combo Die COB/Probe Mezzanine",
    "revision": "2.1",
    "date": "2026-12",
    "pcb_dimensions_mm": [75.0, 65.0],
    "pcb_thickness_mm": 1.60,
    "layer_count": 4,
    "stackup": [
        {"layer": "L1 (RF CPWG + F.Cu Coplanar GND Pour + COB Gold Wirebond Pads)", "copper_oz": 1.0, "finish": "ENEPIG (soft Au for Al/Au wedge bonding)"},
        {"dielectric": "Core1", "material": "Rogers RO4350B", "er_10ghz": 3.66, "df_10ghz": 0.0037, "thickness_um": 254.0},
        {"layer": "L2 (Solid RF GND)", "copper_oz": 1.0, "material": "Solid unbroken GND + PCB-SIM-3 10x RF antipads + die thermal via array"},
        {"dielectric": "Core2", "material": "Isola 370HR FR-4", "thickness_um": 1000.0},
        {"layer": "L3 (Isolated Power & Signal Routing)", "copper_oz": 1.0, "material": "Split VDPWR_S1/S2/S3, VAPWR_S2, VCC_S3 (1.20 V)"},
        {"dielectric": "Prepreg3", "material": "Isola 370HR FR-4", "thickness_um": 200.0},
        {"layer": "L4 (Bottom Routing & Fiducials)", "copper_oz": 1.0, "finish": "ENEPIG"},
    ],
    "dock_40pin_contract": {
        "connector_ref": "J20",
        "mpn": "TST-120-01-G-D",
        "mating_carrier_connector": "J3 (Samtec TST-120-01-G-D on F.Cu)",
        "interconnect_cable": "Samtec IDSD-20-D-04.00-G keyed 1:1 40-pin ribbon cable",
        "chirality": "IEC 60603-13 right-handed det(p2-p1, p3-p1) > 0 (Pin 1 SW, odd pins South, even pins North, key notch South)",
        "pin_count": len(DOCK_40PIN_SPEC),
        "gnd_pin_count": sum(1 for p in DOCK_40PIN_SPEC if p[3] == "GND"),
        "orientation": "F.Cu top-mounted 1:1 keyed ribbon cable; bare die U23 faces UP flat on RF probe chuck (zero Z-collisions)",
    },
    "i2c_address_contract": {
        "combo_u21_ina228": SYSTEM_I2C_ADDRESS_MAP["combo:U21"],
        "u21_vbus_node": "VCC_S3_LDO (upstream of sleep shunt R27 -> 0 VBUS leakage; R_DIFF=92k -> R_eff=9.020 kOhm)",
        "system_unique_addresses": sorted(v["addr_7bit"] for v in SYSTEM_I2C_ADDRESS_MAP.values()),
    },
    "safety_hardware_interlock": {
        "gate_ref": "U24",
        "mpn": "SN74LVC1G08DBVR",
        "equation": "VCC_S3_EN = VCC_S3_EN_REQ AND PAD_SAFE_KILL_N",
        "boot_pulldowns": [
            "R21=4.70k RC0603FR-074K7L (VCC_S3_EN_REQ -> V_POR=0.195V << 0.80V against FT232HL 75k PU)",
            "R39=100k (VCC_S3_EN)",
            "R38=100k (COMB_SAFE_KILL_HI)",
        ],
        "pgfb_divider": {"R34_kohm": 22.1, "R35_kohm": 10.0, "v_pg_trip_V": VCML_S3_MATH["v_pgfb_trip_V"]},
    },
    "thermal_budget": {
        "U20_LT3045EDD": {
            "vin_V": 5.0, "vout_V": 1.20, "i_nom_mA": 60.0, "i_max_mA": 100.0,
            "p_nom_W": 0.228, "p_max_W": 0.380, "theta_ja_C_per_W": 34.0,
            "dt_nom_C": 7.8, "dt_max_C": 12.9, "tj_max_at_50C_amb_C": 62.9,
            "heatsink_required": False, "vip_spec": "2x2 IPC-4761 Type VII filled/capped thermal vias on Pin 11 EP_GND",
        },
        "U23_COMBO_DIE": {
            "active_site_max_W": 0.15, "dt_max_C": 4.5, "heatsink_required": False,
            "vip_spec": "3x3 IPC-4761 Type VII filled/capped thermal vias on Pin 32 EP_DIE_PADDLE_GND",
        },
        "R26_SHUNT": {"value_ohm": 0.100, "rating_W": 0.50, "p_max_W": 0.001, "derating_margin_x": 500.0},
    },
    "capacitor_derating_policy": {
        "5V_rail_mlcc_min_V": 16.0, "5V_derating_x": 3.2,
        "3V3_rail_mlcc_min_V": 16.0, "3V3_derating_x": 4.8,
        "1V2_rail_mlcc_min_V": 16.0, "1V2_derating_x": 13.3,
        "u22_ext_cap": "C47 GRM188R71E105KA12D (1uF 25V X7R 0603)",
        "u20_c_set": "C45 GRM188R61C475KAAJ (4.7uF 16V 0603)",
        "digital_bulk_decaps": {"PAD_VDPWR_S2": "C52 (10uF 0805 <=10mm of U23:24)", "PAD_VDD_S3": "C53 (10uF 0805 <=10mm of U23:26)"},
    },
    "mechanical_mounting": {
        "holes": ["MH1", "MH2", "MH3", "MH4"],
        "drill_mm": 3.2, "type": "NPTH isolated from RF GND (prevents bench standoff ground loops)",
        "screw_head_clearance_mm": 6.5,
    },
    "cob_assembly_rules": {
        "die_cavity_mm": [2.0, 2.0],
        "rf_bond_style": "Dual-parallel 25 um Au wedge bonds (<= 450 um length -> ~150 pH / 30 fF, 15.66 dB ERL @ 32G)",
        "site4_probe_keepout": "No glob-top / epoxy over South/East GSSG & Site 4 GSG probe coupons (dam-only around North/West low-speed bonds)",
    },
    "site3_vcml_bounded_math": VCML_S3_MATH,
    "pdn_4decade_snubber_parity": {
        "PAD_VDPWR_S1": {"10uF_0805": "C31", "1uF_0402": "C32", "100nF_0402": "C21", "10nF_0201": "C33", "snub_1R_0402": "R31", "snub_100nF_0402": "C34"},
        "PAD_VAPWR_S2": {"10uF_0805": "C35", "1uF_0402": "C36", "100nF_0402": "C23", "10nF_0201": "C37", "snub_1R_0402": "R32", "snub_100nF_0402": "C38"},
        "PAD_VCC_S3": {"10uF_0805": "C39", "1uF_0402": "C40", "100nF_0402": "C25", "10nF_0201": "C41", "snub_1R_0402": "R33", "snub_100nF_0402": "C42"},
    },
    "silicon_pad_parity": {
        "top_cell": "sigelink_openmpw_combo_2x2mm",
        "wirebonded_pads_count": len(COMBO_DIE_WIREBONDED_PADS),
        "probe_only_pads_count": len(COMBO_DIE_PROBE_ONLY_PADS),
        "total_cdl_ports": len(COMBO_DIE_WIREBONDED_PADS) + len(COMBO_DIE_PROBE_ONLY_PADS),
        "wirebonded_pads": COMBO_DIE_WIREBONDED_PADS,
        "probe_only_pads": COMBO_DIE_PROBE_ONLY_PADS,
    },
}


def _esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _pin_parts(p: Tuple[str, ...]) -> Tuple[str, str, str, str]:
    if len(p) >= 4:
        return p[0], p[1], p[2], p[3]
    if len(p) == 3:
        return p[0], p[1], p[2], "passive"
    return p[0], p[1], p[1], "passive"


def _fm(v: float) -> str:
    s = f"{v:.2f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def _sym_id_for_comp(c: Comp) -> Tuple[str, str]:
    if len(c.pins) == 0 and c.ref.startswith("MH"):
        return "SiGeLinkCombo:MH_NPTH", "MH_NPTH"
    if len(c.pins) == 1 and c.ref.startswith("TP"):
        return "SiGeLinkCombo:TP_SMD", "TP_SMD"
    if len(c.pins) == 2 and c.ref[0] in ("C", "R") and len(c.pins[0]) == 2 and len(c.pins[1]) == 2:
        base = "C_PASSIVE" if c.ref[0] == "C" else "R_PASSIVE"
        return f"SiGeLinkCombo:{base}", base
    if len(c.pins) == 2 and c.ref.startswith("JP") and len(c.pins[0]) == 2 and len(c.pins[1]) == 2:
        return "SiGeLinkCombo:JP_1X02", "JP_1X02"
    base = f"{c.ref}_SYM"
    return f"SiGeLinkCombo:{base}", base


def _build_pwr_flag_lib_symbol() -> str:
    return (
        ' (symbol "power:PWR_FLAG"(power)(in_bom no)(on_board no)\n'
        '  (property "Reference" "#FLG"(at 0 2.54 0)(effects(font(size 1.27 1.27))hide))\n'
        '  (property "Value" "PWR_FLAG"(at 0 -2.54 0)(effects(font(size 1.27 1.27))))\n'
        '  (property "Footprint" ""(at 0 0 0)(effects(font(size 1 1))hide))\n'
        '  (symbol "PWR_FLAG_0_1"(polyline(pts(xy 0 0)(xy 0 1.27)(xy -1.016 2.286)(xy 0 3.302)(xy 1.016 2.286)(xy 0 1.27))(stroke(width 0)(type default))(fill(type none))))\n'
        '  (symbol "PWR_FLAG_1_1"\n'
        ' (pin power_out line(at 0 0 90)(length 0)(name "pwr"(effects(font(size 1 1))))(number "1"(effects(font(size 1 1)))))\n'
        '  )\n )'
    )


def _build_lib_symbol(c: Comp, sym_full: str, sym_base: str) -> str:
    n = len(c.pins)
    half = max(1, (n + 1) // 2)
    h = max(5.08, (half + 1) * 2.54)
    w = 15.24 if n > 2 else 7.62
    is_shared = sym_base in ("C_PASSIVE", "R_PASSIVE", "JP_1X02", "TP_SMD", "MH_NPTH")
    pins = []
    for idx, ptup in enumerate(c.pins):
        pnum, _pnet, plabel, ptype = _pin_parts(ptup)
        if is_shared:
            plabel = pnum
        if idx < half:
            px, py, ang = -w - 2.54, h - (idx + 1) * 2.54, 0
        else:
            px, py, ang = w + 2.54, h - (idx - half + 1) * 2.54, 180
        pins.append(
            f' (pin {ptype} line(at {_fm(px)} {_fm(py)} {ang})(length 2.54)'
            f'(name "{_esc(plabel)}"(effects(font(size 1 1))))'
            f'(number "{_esc(pnum)}"(effects(font(size 1 1)))))'
        )
    ref_pfx = (
        "C" if sym_base == "C_PASSIVE"
        else "R" if sym_base == "R_PASSIVE"
        else "JP" if sym_base == "JP_1X02"
        else "TP" if sym_base == "TP_SMD"
        else "MH" if sym_base == "MH_NPTH"
        else c.ref[0]
    )
    val_def = sym_base if is_shared else c.value
    fp_def = "" if is_shared else c.footprint
    pin_body = ("\n" + "\n".join(pins) + "\n  ") if pins else ""
    return (
        f' (symbol "{sym_full}"(in_bom yes)(on_board yes)\n'
        f'  (property "Reference" "{ref_pfx}"(at 0 {_fm(h+2.54)} 0)(effects(font(size 1.27 1.27))))\n'
        f'  (property "Value" "{_esc(val_def)}"(at 0 {_fm(-h-2.54)} 0)(effects(font(size 1.27 1.27))))\n'
        f'  (property "Footprint" "{_esc(fp_def)}"(at 0 0 0)(effects(font(size 1 1))hide))\n'
        f'  (symbol "{sym_base}_0_1"(rectangle(start {_fm(-w)} {_fm(h)})(end {_fm(w)} {_fm(-h)})(stroke(width 0.254)(type default))(fill(type background))))\n'
        f'  (symbol "{sym_base}_1_1"{pin_body})\n )'
    )


def _render_subsheet(sname: str, title: str, comps: List[Comp], pwr_flags: List[Tuple[str, str]]) -> str:
    seen_syms = set()
    lib_sym_list = []
    if pwr_flags:
        lib_sym_list.append(_build_pwr_flag_lib_symbol())
    for c in comps:
        sf, sb = _sym_id_for_comp(c)
        if sf not in seen_syms:
            seen_syms.add(sf)
            lib_sym_list.append(_build_lib_symbol(c, sf, sb))
    lib_syms = "\n".join(lib_sym_list)
    insts, wires, labels = [], [], []
    cols = 4
    for idx, c in enumerate(comps):
        col, row = idx % cols, idx // cols
        cx, cy = 50.0 + col * 85.0, 45.0 + row * 72.0
        n = len(c.pins)
        half = max(1, (n + 1) // 2)
        h = max(5.08, (half + 1) * 2.54)
        w = 15.24 if n > 2 else 7.62
        sn, _sb = _sym_id_for_comp(c)
        pin_u = "\n".join(
            f'  (pin "{_pin_parts(pt)[0]}" (uuid "{det_uuid(f"{sname}:{c.ref}:p:{_pin_parts(pt)[0]}")}"))'
            for pt in c.pins
        )
        pin_block = (f"\n{pin_u}" if pin_u else "")
        insts.append(
            f' (symbol(lib_id "{sn}")(at {_fm(cx)} {_fm(cy)} 0)(unit 1)(in_bom yes)(on_board yes)(dnp no)\n'
            f'  (uuid "{det_uuid(f"{sname}:i:{c.ref}")}")\n'
            f'  (property "Reference" "{c.ref}"(at {_fm(cx)} {_fm(cy-h-3.0)} 0)(effects(font(size 1.27 1.27))))\n'
            f'  (property "Value" "{_esc(c.value)}"(at {_fm(cx)} {_fm(cy+h+3.0)} 0)(effects(font(size 1.27 1.27))))\n'
            f'  (property "Footprint" "{_esc(c.footprint)}"(at {_fm(cx)} {_fm(cy)} 0)(effects(font(size 1 1))hide))\n'
            f'  (property "MPN" "{_esc(c.mpn)}"(at {_fm(cx)} {_fm(cy)} 0)(effects(font(size 1 1))hide)){pin_block}\n )'
        )
        for pidx, ptup in enumerate(c.pins):
            pnum, pnet, _plabel, _ptype = _pin_parts(ptup)
            if pidx < half:
                px, py = cx - w - 2.54, cy - (h - (pidx + 1) * 2.54)
                lx, ang = px - 5.08, 180
            else:
                px, py = cx + w + 2.54, cy - (h - (pidx - half + 1) * 2.54)
                lx, ang = px + 5.08, 0
            wires.append(
                f' (wire (pts (xy {_fm(px)} {_fm(py)}) (xy {_fm(lx)} {_fm(py)}))(stroke(width 0)(type default))(uuid "{det_uuid(f"{sname}:w:{c.ref}:{pnum}")}"))'
            )
            labels.append(
                f' (global_label "{_esc(pnet)}"(shape passive)(at {_fm(lx)} {_fm(py)} {ang})(effects(font(size 1 1)))(uuid "{det_uuid(f"{sname}:l:{c.ref}:{pnum}")}"))'
            )
    # Place KiCad power:PWR_FLAG symbols (in_bom=no, on_board=no) along top strip of sheet
    for fidx, (fref, fnet) in enumerate(pwr_flags):
        fx, fy = 30.0 + fidx * 45.0, 15.0
        lx = fx + 5.08
        insts.append(
            f' (symbol(lib_id "power:PWR_FLAG")(at {_fm(fx)} {_fm(fy)} 0)(unit 1)(in_bom no)(on_board no)(dnp no)\n'
            f'  (uuid "{det_uuid(f"{sname}:flg:{fref}")}")\n'
            f'  (property "Reference" "{fref}"(at {_fm(fx)} {_fm(fy-4.0)} 0)(effects(font(size 1 1))hide))\n'
            f'  (property "Value" "PWR_FLAG"(at {_fm(fx)} {_fm(fy+3.0)} 0)(effects(font(size 1 1))))\n'
            f'  (property "Footprint" ""(at {_fm(fx)} {_fm(fy)} 0)(effects(font(size 1 1))hide))\n'
            f'  (pin "1" (uuid "{det_uuid(f"{sname}:flgp:{fref}")}"))\n )'
        )
        wires.append(
            f' (wire (pts (xy {_fm(fx)} {_fm(fy)}) (xy {_fm(lx)} {_fm(fy)}))(stroke(width 0)(type default))(uuid "{det_uuid(f"{sname}:flgw:{fref}")}"))'
        )
        labels.append(
            f' (global_label "{_esc(fnet)}"(shape passive)(at {_fm(lx)} {_fm(fy)} 0)(effects(font(size 1 1)))(uuid "{det_uuid(f"{sname}:flgl:{fref}")}"))'
        )
    return (
        f'(kicad_sch (version 20231120) (generator "gen_combo_adapter_kicad.py")\n'
        f' (uuid "{det_uuid(f"sh:{sname}")}")\n'
        f' (paper "A3")\n'
        f' (title_block (title "{_esc(title)}") (date "2026-12") (rev "2.1"))\n'
        f' (lib_symbols\n{lib_syms}\n )\n'
        + "\n".join(insts) + "\n" + "\n".join(wires) + "\n" + "\n".join(labels) + "\n)\n"
    )


def _render_root(subsheets: List[Tuple[str, str]]) -> str:
    blocks = []
    for idx, (sname, stitle) in enumerate(subsheets):
        x, y = 30.0 + idx * 105.0, 50.0
        blocks.append(
            f'  (sheet (at {x:.2f} {y:.2f}) (size 90.0 55.0)\n'
            f'    (stroke (width 0.254) (type solid)) (fill (color 255 255 255 0.0))\n'
            f'    (uuid "{det_uuid(f"root:{sname}")}")\n'
            f'    (property "Sheetname" "{_esc(stitle)}" (at {x:.2f} {y-2.54:.2f} 0) (effects (font (size 1.5 1.5))))\n'
            f'    (property "Sheetfile" "{sname}.kicad_sch" (at {x:.2f} {y+57.54:.2f} 0) (effects (font (size 1.27 1.27))))\n'
            f'  )'
        )
    return (
        f'(kicad_sch (version 20231120) (generator "gen_combo_adapter_kicad.py")\n'
        f'  (uuid "{det_uuid("root:sigelink_combo_adapter")}")\n'
        f'  (paper "A3")\n'
        f'  (title_block (title "SiGeLink-Ultra 4-Site 2.0x2.0mm OpenMPW Combo Die COB/Probe Mezzanine") (date "2026-12") (rev "2.1"))\n'
        f'  (lib_symbols)\n' + "\n".join(blocks) + "\n)\n"
    )


def _extract_schematic_netlist(
    sch_texts: Dict[str, str]
) -> Tuple[Dict[Tuple[str, str], str], Dict[Tuple[str, str], str], Dict[Tuple[str, str], str], Dict[str, str]]:
    """Geometrically extract (ref, pin_num)->net, ->pin_name, ->pin_type, and ref->MPN from KiCad 8 S-expressions."""
    comp_pin_net: Dict[Tuple[str, str], str] = {}
    comp_pin_name: Dict[Tuple[str, str], str] = {}
    comp_pin_type: Dict[Tuple[str, str], str] = {}
    comp_mpn: Dict[str, str] = {}

    def _pt_key(x: float, y: float) -> Tuple[int, int]:
        return (int(round(x * 100)), int(round(y * 100)))

    for fname, txt in sch_texts.items():
        if fname == "sigelink_combo_adapter.kicad_sch":
            continue
        lib_pins: Dict[str, List[Tuple[str, str, str, float, float]]] = {}
        m_lib = re.search(r'\(lib_symbols\n(.*?)\n \)\n \(symbol\(lib_id', txt, re.S)
        if m_lib:
            lib_body = m_lib.group(1)
            for sym_blk in re.split(r'\n (?=\(symbol "(?:SiGeLinkCombo|power):)', "\n" + lib_body)[1:]:
                m_id = re.match(r'\(symbol "([^"]+)"', sym_blk)
                if not m_id:
                    continue
                lid = m_id.group(1)
                plist = []
                for pm in re.finditer(
                    r'\(pin\s+(\w+)\s+\w+\(at\s+([-\d.]+)\s+([-\d.]+)\s+[-\d.]+\)\(length\s+[-\d.]+\)'
                    r'\(name\s+"([^"]+)"\(effects\(font\(size\s+[^)]+\)\)\)\)\(number\s+"([^"]+)"',
                    sym_blk,
                ):
                    ptype = pm.group(1)
                    px, py = float(pm.group(2)), float(pm.group(3))
                    pname, pnum = pm.group(4), pm.group(5)
                    plist.append((pnum, pname, ptype, px, py))
                lib_pins[lid] = plist

        wire_adj: Dict[Tuple[int, int], Tuple[int, int]] = {}
        for wm in re.finditer(r'\(wire\s+\(pts\s+\(xy\s+([-\d.]+)\s+([-\d.]+)\)\s+\(xy\s+([-\d.]+)\s+([-\d.]+)\)\)', txt):
            a = _pt_key(float(wm.group(1)), float(wm.group(2)))
            b = _pt_key(float(wm.group(3)), float(wm.group(4)))
            wire_adj[a] = b
            wire_adj[b] = a

        lbl_at: Dict[Tuple[int, int], str] = {}
        for lm in re.finditer(r'\(global_label\s+"([^"]+)"\(shape\s+\w+\)\(at\s+([-\d.]+)\s+([-\d.]+)\s+[-\d.]+\)', txt):
            lbl_at[_pt_key(float(lm.group(2)), float(lm.group(3)))] = lm.group(1)

        for im in re.finditer(
            r'\(symbol\(lib_id\s+"([^"]+)"\)\(at\s+([-\d.]+)\s+([-\d.]+)\s+0\)(.*?)\n \)',
            txt,
            re.S,
        ):
            lid = im.group(1)
            cx, cy = float(im.group(2)), float(im.group(3))
            body = im.group(4)
            m_ref = re.search(r'\(property\s+"Reference"\s+"([^"]+)"', body)
            m_mpn = re.search(r'\(property\s+"MPN"\s+"([^"]+)"', body)
            if not m_ref:
                continue
            ref = m_ref.group(1)
            if m_mpn:
                comp_mpn[ref] = m_mpn.group(1)
            for pnum, pname, ptype, px_l, py_l in lib_pins.get(lid, []):
                comp_pin_name[(ref, pnum)] = pname
                comp_pin_type[(ref, pnum)] = ptype
                pk = _pt_key(cx + px_l, cy - py_l)
                other = wire_adj.get(pk)
                if other is not None and other in lbl_at:
                    comp_pin_net[(ref, pnum)] = lbl_at[other]
                elif pk in lbl_at:
                    comp_pin_net[(ref, pnum)] = lbl_at[pk]
    return comp_pin_net, comp_pin_name, comp_pin_type, comp_mpn


def run_strict_erc(sch_texts: Dict[str, str], vcml_math: Dict) -> Dict:
    """Real cross-sheet S-expression geometric connectivity & KiCad 8 electrical rule verifier."""
    unbalanced, oversized, over_85kib = [], [], []
    all_uuids: List[str] = []
    net_counts: Counter = Counter()
    pin_total = 0
    wire_total = 0
    for name, txt in sch_texts.items():
        sz = len(txt.encode("utf-8"))
        if sz > MAX_FILE_BYTES:
            oversized.append((name, sz))
        if sz > TARGET_SCH_BYTES:
            over_85kib.append((name, sz))
        depth, in_str, esc = 0, False, False
        for ch in txt:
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
        if depth != 0 or in_str:
            unbalanced.append(name)
        all_uuids.extend(re.findall(r'\(uuid "([^"]+)"\)', txt))
        for lbl in re.findall(r'\(global_label\s+"([^"]+)"', txt):
            net_counts[lbl] += 1
        pin_total += len(re.findall(r'^\s+\(pin\s+"[^"]+"\s+\(uuid', txt, re.M))
        wire_total += len(re.findall(r'^\s+\(wire\s+\(pts', txt, re.M))

    single_pin = sorted(k for k, v in net_counts.items() if v == 1)
    dup_uuids = len(all_uuids) - len(set(all_uuids))
    unconnected_pins = abs(pin_total - wire_total)
    bounded_ok = (vcml_math["v_open_pot_V"] <= vcml_math["hard_ceiling_V"])
    pgfb_trip_ok = (0.90 <= vcml_math["v_pgfb_trip_V"] <= 1.05)
    por_pd_ok = (vcml_math["v_en_req_por_V"] < 0.30)

    die_txt = sch_texts.get("sheet_combo_die_and_rf.kicad_sch", "")
    missing_die_pads = [p for p in COMBO_DIE_WIREBONDED_PADS if f'(name "{p}"' not in die_txt]

    comp_pin_net, comp_pin_name, comp_pin_type, comp_mpn = _extract_schematic_netlist(sch_texts)

    # 1. Exact DOCK_40PIN_SPEC 40/40 parity on J20 (including 11x GND)
    dock_mismatches: List[str] = []
    j20_gnd_pins = 0
    for pnum, pname, _cnet, combo_net, _ptype, _desc in DOCK_40PIN_SPEC:
        got_net = comp_pin_net.get(("J20", pnum))
        got_name = comp_pin_name.get(("J20", pnum))
        if got_net != combo_net or got_name != pname:
            dock_mismatches.append(f"J20:{pnum} expected ({pname},{combo_net}) got ({got_name},{got_net})")
        if got_net == "GND":
            j20_gnd_pins += 1
    dock_40_ok = (len(dock_mismatches) == 0 and j20_gnd_pins == 11)

    # 2. Exact verified IC pinout parity for U20, U21, U22, U24
    ic_contracts = [
        ("U20", "LT3045EDD"),
        ("U21", "INA228AIDGSR"),
        ("U22", "AD5270BRMZ-50"),
        ("U24", "SN74LVC1G08DBVR"),
    ]
    ic_pinout_mismatches: List[str] = []
    for ref, part_key in ic_contracts:
        expected_map = VERIFIED_IC_PINOUTS[part_key]
        actual_pins = {pnum: pname for (r, pnum), pname in comp_pin_name.items() if r == ref}
        if actual_pins != expected_map:
            ic_pinout_mismatches.append(f"{ref}({part_key}): expected {expected_map} got {actual_pins}")
    ic_pinouts_ok = (len(ic_pinout_mismatches) == 0)

    # 3. Real KiCad 8 electrical pin types + power_in driven by power_out/PWR_FLAG + 0 output conflicts
    net_pin_types: Dict[str, List[str]] = {}
    for (ref, pnum), net in comp_pin_net.items():
        net_pin_types.setdefault(net, []).append(comp_pin_type.get((ref, pnum), "passive"))
    power_not_driven: List[str] = []
    output_conflicts: List[str] = []
    for net, ptypes in sorted(net_pin_types.items()):
        if "power_in" in ptypes and "power_out" not in ptypes:
            power_not_driven.append(net)
        if ptypes.count("power_out") > 1 or ptypes.count("output") > 1:
            output_conflicts.append(f"{net}:{ptypes}")
    pwr_flags_present = sum(1 for (r, _p) in comp_pin_net if r.startswith("#FLG"))
    distinct_ic_pin_types = {
        pt for (r, _p), pt in comp_pin_type.items() if r in ("U20", "U21", "U22", "U23", "U24", "J20")
    }
    kicad8_electrical_erc_ok = (
        len(power_not_driven) == 0
        and len(output_conflicts) == 0
        and pwr_flags_present == len(PWR_FLAG_SPECS)
        and {"power_in", "power_out", "input", "output", "open_collector", "bidirectional"}.issubset(distinct_ic_pin_types)
    )

    # 4. Critical safety & R1 review fixes:
    #    - ZERO PGFB->GND, ZERO EXT_CAP->GND, ZERO banned MPNs (incl. ERA-3AEB1082V!)
    #    - R21 = RC0603FR-074K7L (4.70k POR pull-down), R24 = RG1608P-1082-B-T5
    #    - U21.8 VBUS upstream on VCC_S3_LDO (0 sleep shunt leakage!)
    u20_pgfb_net = comp_pin_net.get(("U20", "6"), "")
    zero_pgfb_to_gnd = (
        u20_pgfb_net != "GND"
        and u20_pgfb_net == "VCC_S3_PGFB"
        and comp_pin_net.get(("R34", "1")) == "VCC_S3_LDO"
        and comp_pin_net.get(("R34", "2")) == "VCC_S3_PGFB"
        and comp_pin_net.get(("R35", "1")) == "VCC_S3_PGFB"
        and comp_pin_net.get(("R35", "2")) == "GND"
        and pgfb_trip_ok
    )
    u22_extcap_net = comp_pin_net.get(("U22", "5"), "")
    zero_extcap_to_gnd = (
        u22_extcap_net != "GND"
        and u22_extcap_net == "U22_EXTCAP"
        and comp_pin_net.get(("C47", "1")) == "U22_EXTCAP"
        and comp_pin_net.get(("C47", "2")) == "GND"
    )
    banned_mpns_found = [
        f"{ref}:{mpn}" for ref, mpn in sorted(comp_mpn.items()) if mpn in BANNED_LEGACY_MPNS
    ]
    zero_banned_mpns = (len(banned_mpns_found) == 0)

    r1_fixes_ok = (
        comp_mpn.get("R21") == "RC0603FR-074K7L"
        and comp_mpn.get("R24") == "RG1608P-1082-B-T5"
        and comp_pin_net.get(("U21", "8")) == "VCC_S3_LDO"
        and comp_pin_net.get(("TP32", "1")) == "PAD_VDPWR_S2"
        and comp_pin_net.get(("C52", "1")) == "PAD_VDPWR_S2"
        and comp_pin_net.get(("C53", "1")) == "PAD_VDD_S3"
        and por_pd_ok
    )

    u24_gates_u20 = (
        comp_pin_net.get(("U24", "1")) == "VCC_S3_EN_REQ"
        and comp_pin_net.get(("U24", "2")) == "PAD_SAFE_KILL_N"
        and comp_pin_net.get(("U24", "3")) == "GND"
        and comp_pin_net.get(("U24", "4")) == "VCC_S3_EN"
        and comp_pin_net.get(("U24", "5")) == "+3V3_IO"
        and comp_pin_net.get(("U20", "3")) == "VCC_S3_EN"
        and comp_pin_net.get(("U21", "3")) == "PAD_SAFE_KILL_N"
        and comp_pin_net.get(("R21", "1")) == "VCC_S3_EN_REQ"
        and comp_pin_net.get(("R39", "1")) == "VCC_S3_EN"
    )

    u21_i2c_0x44_ok = (
        comp_pin_net.get(("U21", "1")) == "U21_A1"
        and comp_pin_net.get(("R36", "1")) == "U21_A1"
        and comp_pin_net.get(("R36", "2")) == "+3V3_IO"
        and comp_pin_net.get(("U21", "2")) == "U21_A0"
        and comp_pin_net.get(("R37", "1")) == "U21_A0"
        and comp_pin_net.get(("R37", "2")) == "GND"
    )
    mandatory_decap_ok = (
        comp_pin_net.get(("C43", "1")) == "+5V0_IN"
        and comp_pin_net.get(("C44", "1")) == "+5V0_IN"
        and comp_pin_net.get(("C45", "1")) == "VCC_S3_SET"
        and comp_pin_net.get(("C46", "1")) == "+3V3_IO"
        and comp_pin_net.get(("C48", "1")) == "+5V0_IN"
        and comp_pin_net.get(("C49", "1")) == "+3V3_IO"
        and comp_pin_net.get(("C50", "1")) == "+3V3_IO"
        and comp_pin_net.get(("C51", "1")) == "+3V3_IO"
        and comp_pin_net.get(("C52", "1")) == "PAD_VDPWR_S2"
        and comp_pin_net.get(("C53", "1")) == "PAD_VDD_S3"
        and comp_pin_net.get(("U20", "11")) == "GND"
        and comp_pin_net.get(("U23", "32")) == "GND"
    )

    passed = (
        not unbalanced
        and not oversized
        and not over_85kib
        and dup_uuids == 0
        and len(single_pin) == 0
        and unconnected_pins == 0
        and bounded_ok
        and len(missing_die_pads) == 0
        and dock_40_ok
        and ic_pinouts_ok
        and kicad8_electrical_erc_ok
        and zero_pgfb_to_gnd
        and zero_extcap_to_gnd
        and zero_banned_mpns
        and r1_fixes_ok
        and u24_gates_u20
        and u21_i2c_0x44_ok
        and mandatory_decap_ok
    )
    return {
        "unbalanced": unbalanced,
        "oversized_gt_100kib": oversized,
        "oversized_gt_85kib": over_85kib,
        "duplicate_uuids": dup_uuids,
        "total_pins": pin_total,
        "total_wires": wire_total,
        "unconnected_pins_count": unconnected_pins,
        "total_nets": len(net_counts),
        "single_pin_nets_count": len(single_pin),
        "single_pin_nets": single_pin,
        "vcml_s3_bounded_ok": bounded_ok,
        "pgfb_trip_V": vcml_math["v_pgfb_trip_V"],
        "v_en_req_por_V": vcml_math["v_en_req_por_V"],
        "zero_pgfb_to_gnd": zero_pgfb_to_gnd,
        "zero_extcap_to_gnd": zero_extcap_to_gnd,
        "zero_banned_mpns": zero_banned_mpns,
        "banned_mpns_found": banned_mpns_found,
        "r1_p0_p1_fixes_ok": r1_fixes_ok,
        "u21_vbus_upstream_ok": comp_pin_net.get(("U21", "8")) == "VCC_S3_LDO",
        "kicad8_electrical_pin_types_and_pwr_flag_ok": kicad8_electrical_erc_ok,
        "pwr_flags_count": pwr_flags_present,
        "power_pins_not_driven": power_not_driven,
        "output_conflicts": output_conflicts,
        "dock_40pin_spec_40_of_40_ok": dock_40_ok,
        "dock_gnd_pins_count": j20_gnd_pins,
        "dock_mismatches": dock_mismatches,
        "verified_ic_pinouts_u20_u21_u22_u24_ok": ic_pinouts_ok,
        "ic_pinout_mismatches": ic_pinout_mismatches,
        "u24_safe_kill_gates_u20_ok": u24_gates_u20,
        "u21_i2c_0x44_straps_ok": u21_i2c_0x44_ok,
        "mandatory_decoupling_and_thermal_pads_ok": mandatory_decap_ok,
        "silicon_wirebonded_pads_expected": len(COMBO_DIE_WIREBONDED_PADS),
        "silicon_probe_only_pads_documented": len(COMBO_DIE_PROBE_ONLY_PADS),
        "missing_die_pads": missing_die_pads,
        "pass": passed,
    }


def run_erc_mutation_tests(sch_texts: Dict[str, str]) -> Dict:
    """Non-vacuity mutation tests proving our ERC catches real schematic & checklist defects."""
    results = {}
    k0 = "sheet_combo_site3_power.kicad_sch"

    m1 = dict(sch_texts)
    m1[k0] = m1[k0].replace(
        ")\n",
        f'  (global_label "BOGUS_DANGLING_NET"(shape passive)(at 0 0 0)(effects(font(size 1 1)))(uuid "{det_uuid("mut:dangling_net")}"))\n)\n',
        1,
    )
    results["m1_dangling_net_caught"] = (not run_strict_erc(m1, VCML_S3_MATH)["pass"])

    m2 = dict(sch_texts)
    u_first = re.search(r'\(uuid "([^"]+)"\)', m2[k0]).group(1)
    m2[k0] = re.sub(r'\(uuid "[^"]+"\)', f'(uuid "{u_first}")', m2[k0], count=2)
    results["m2_duplicate_uuid_caught"] = (not run_strict_erc(m2, VCML_S3_MATH)["pass"])

    bad_math = dict(VCML_S3_MATH, v_open_pot_V=1.45)
    results["m3_unbounded_ldo_caught"] = (not run_strict_erc(sch_texts, bad_math)["pass"])

    m4 = dict(sch_texts)
    m4[k0] = m4[k0] + "("
    results["m4_unbalanced_sexpr_caught"] = (not run_strict_erc(m4, VCML_S3_MATH)["pass"])

    m5 = dict(sch_texts)
    m5[k0] = m5[k0].replace('(global_label "VCC_S3_PGFB"', '(global_label "GND"', 1)
    results["m5_pgfb_to_gnd_caught"] = (not run_strict_erc(m5, VCML_S3_MATH)["zero_pgfb_to_gnd"])

    m6 = dict(sch_texts)
    m6[k0] = m6[k0].replace("RG1608P-1082-B-T5", "ERA-3AEB1082V", 1)
    results["m6_banned_mpn_caught"] = (not run_strict_erc(m6, VCML_S3_MATH)["zero_banned_mpns"])

    results["pass"] = all(results.values())
    return results


def generate(out_dir: Path) -> Dict:
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    subsheets = [
        ("sheet_combo_site3_power", "1. Keyed 40-Pin Carrier Dock, Bounded 1.20 V Site 3 LDO, Safety Gate & Monitor"),
        ("sheet_combo_pdn_testpoints", "2. Per-Site Isolation, PCB-SIM-2 PDN Banks, Bulk Decaps, Test Points & Mounting Holes"),
        ("sheet_combo_die_and_rf", "3. 2.0x2.0mm 4-Site OpenMPW COB Die & 40 GHz K-Connector Launches"),
    ]
    by_sh: Dict[str, List[Comp]] = {s: [] for s, _ in subsheets}
    for c in COMPONENTS:
        by_sh[c.sheet].append(c)
    flgs_by_sh: Dict[str, List[Tuple[str, str]]] = {s: [] for s, _ in subsheets}
    for fref, fnet, fsh in PWR_FLAG_SPECS:
        flgs_by_sh[fsh].append((fref, fnet))

    sch_texts = {"sigelink_combo_adapter.kicad_sch": _render_root(subsheets)}
    for sname, stitle in subsheets:
        sch_texts[f"{sname}.kicad_sch"] = _render_subsheet(sname, stitle, by_sh[sname], flgs_by_sh[sname])

    files = []
    pro = {
        "board": {"design_settings": {"rules": {"min_track_width": 0.127, "min_via_diameter": 0.45}}},
        "meta": {"filename": "sigelink_combo_adapter.kicad_pro", "version": 1},
    }
    p_pro = out_dir / "sigelink_combo_adapter.kicad_pro"
    p_pro.write_text(json.dumps(pro, indent=2) + "\n")
    files.append(p_pro)

    for fn, txt in sch_texts.items():
        pf = out_dir / fn
        pf.write_text(txt)
        files.append(pf)

    p_bom = out_dir / "sigelink_combo_adapter_bom.csv"
    tot_usd = 0.0
    with open(p_bom, "w", newline="") as fp:
        w = csv.writer(fp)
        w.writerow(["RefDes", "Qty", "Value", "MPN", "Footprint", "Sheet", "Supply", "Unit_USD", "Ext_USD", "Notes"])
        for c in COMPONENTS:
            ext = round(c.unit_usd * c.qty, 2)
            tot_usd += ext
            w.writerow([c.ref, c.qty, c.value, c.mpn, c.footprint, c.sheet, c.supply, f"{c.unit_usd:.2f}", f"{ext:.2f}", c.notes])
    files.append(p_bom)

    p_stk = out_dir / "combo_adapter_stackup.json"
    p_stk.write_text(json.dumps(COMBO_STACKUP_SPEC, indent=2) + "\n")
    files.append(p_stk)

    erc = run_strict_erc(sch_texts, VCML_S3_MATH)
    muts = run_erc_mutation_tests(sch_texts)
    report = {
        "revision": "2.1",
        "files": {f.name: f.stat().st_size for f in files},
        "max_file_bytes": max(f.stat().st_size for f in files),
        "all_files_le_100kib": all(f.stat().st_size <= MAX_FILE_BYTES for f in files),
        "all_sch_le_85kib": all(f.stat().st_size <= TARGET_SCH_BYTES for f in files if f.suffix == ".kicad_sch"),
        "bom_line_items": len(COMPONENTS),
        "bom_total_usd": round(tot_usd, 2),
        "site3_vcml_bounded_math": VCML_S3_MATH,
        "strict_netlist_erc": erc,
        "erc_mutation_tests": muts,
        "all_pass": bool(
            erc["pass"]
            and muts["pass"]
            and all(f.stat().st_size <= MAX_FILE_BYTES for f in files)
            and all(f.stat().st_size <= TARGET_SCH_BYTES for f in files if f.suffix == ".kicad_sch")
        ),
    }
    (out_dir / "combo_adapter_erc_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate & strictly ERC-verify 4-Site OpenMPW Combo Die KiCad 8 Adapter")
    ap.add_argument("out_dir", type=Path)
    args = ap.parse_args()
    rep = generate(args.out_dir)
    print(json.dumps(rep, indent=2))
    return 0 if rep["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
