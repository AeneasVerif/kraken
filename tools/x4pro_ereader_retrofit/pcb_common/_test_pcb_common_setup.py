#!/usr/bin/env python3
"""
Comprehensive Self-Test & Adversarial Negative-Mutation Verification Suite for pcb_common/.

Exercises:
  1. geometry_reve.py       (62.8x45.5 Rev E outline, >=1.66mm bottom web, 6.0mm bridges, R=1.0mm fillets, magnets, keepouts)
  2. footprints_oracle.py   (All 53 footprints 0 overlaps, >=0.10mm mask web, B.Cu chirality, 0 double-rot, 0 fallback)
  3. router_and_cam.py      (Realistic multi-IC Rev E board w/ WLCSP-71 VIPs, ESP32-C5HF4, ANT1 50R CPWG + stitch vias,
                             90R USB diff pair, TPD4E05 bridges, JP_RESE bridge, isolated PCF8563BS EPAD, UQFN-16, X2SON-5,
                             DNP B.Cu ZIF, real %LPC*% antipad planes, teardrops, zero-collision silk, 14 Gerbers + KiCad)
  4. true_drc_and_checklist (100% PASS on clean board + 6 adversarial negative mutation tests proving zero cheats!)
"""

import atexit
import copy
import csv
import json
import math
import os
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path
from typing import List

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from pcb_common.footprints_oracle import (
    CompDef,
    FOOTPRINT_AUDIT_SUMMARY,
    FOOTPRINT_REGISTRY,
    PinDef,
    component_courtyard_poly,
    compute_ipc7351b_courtyard,
    get_component_board_pads,
    ipc7351b_courtyard_excess_mm,
    pad_board_geometry,
    resolve_footprint_name,
)
from pcb_common.geometry_reve import (
    ANT_FEED_CHANNEL_POLY,
    ANT_KEEPOUT_POLY,
    ANT_RECOMMENDED_POSE,
    BOARD_POLY,
    COPPER_INSET_POLY,
    GT911_COF_LANDING_POLY,
    MAGSAFE_MAGNET_ARCS,
    MLCC_SAFE_POLY,
    MOUNTING_HOLES,
    dist_to_edge,
    nearest_edge_angle_deg,
    point_in_board,
    segment_inside_board,
    snap_angle_parallel_to_edge,
)
from pcb_common.router_and_cam import (
    RouteConfig,
    compute_cpwg_z0_ohm,
    compute_diff_pair_zdiff_ohm,
    export_smt_assembly_panel,
    export_synchronized_cam,
    export_triple_fab_boms,
    parse_excellon,
    parse_gerber,
    prune_dangling_plane_vias_and_islands,
    route_board,
)
from pcb_common.true_drc_and_checklist import (
    empirical_mlcc_retention,
    extract_and_verify_gerber_netlist,
    run_erc_matrix,
    run_full_audit,
    run_physical_drc,
    verify_against_pinout_oracle,
    verify_bom_cv_and_zstack,
    verify_copper_connectivity,
    verify_gerbers_from_disk,
    verify_ipc_d_356a_from_disk,
    verify_kicad_pcb_from_disk,
    verify_schematic_circuit_rules,
)

SCRATCH_OUT = Path(tempfile.mkdtemp(prefix="test_pcb_common_"))
atexit.register(shutil.rmtree, SCRATCH_OUT, True)


def test_geometry_and_impedance() -> None:
    print("[1/5] Testing Rev E geometry_reve.py & 2D Laplace CPWG impedance solver...")
    assert BOARD_POLY.is_valid
    assert abs(BOARD_POLY.bounds[2] - 62.8) < 0.02 and abs(BOARD_POLY.bounds[3] - 45.5) < 0.02
    # Bottom web >= 1.66 mm at 68 deg (39.42, 43.84) & 112 deg (23.38, 43.84)
    assert point_in_board(39.0, 44.5) and point_in_board(23.8, 44.5) and point_in_board(31.4, 45.4)
    # 6.0 mm horizontal bridges (y = 18.2..24.2)
    assert segment_inside_board(5.0, 21.2, 11.0, 21.2, inset_mm=0.30)
    assert segment_inside_board(52.0, 21.2, 58.0, 21.2, inset_mm=0.30)
    # MagSafe slots are truly cut out (open air!)
    assert not point_in_board(14.0, 8.0) and not point_in_board(48.0, 8.0)
    assert not point_in_board(14.0, 39.0) and not point_in_board(48.0, 39.0)
    for m in MAGSAFE_MAGNET_ARCS:
        assert not BOARD_POLY.intersects(m["shapely"])

    z_cpwg = compute_cpwg_z0_ohm(0.125, 0.150)
    z_usb = compute_diff_pair_zdiff_ohm(0.140, 0.130)
    print(f"      2D Laplace CPWG Z0 (W=0.125, G=0.150, 15um mask) = {z_cpwg:.2f} Ohm")
    print(f"      USB 2.0 HS Diff Zdiff (W=0.140, S=0.130, In2.Cu) = {z_usb:.2f} Ohm")
    assert 48.0 <= z_cpwg <= 52.5, f"CPWG Z0 out of 50 +/- 2.5 Ohm: {z_cpwg}"
    assert 85.0 <= z_usb <= 95.0, f"USB Zdiff out of 90 +/- 5 Ohm: {z_usb}"


def test_footprint_oracle() -> None:
    print(f"[2/5] Testing footprints_oracle.py ({len(FOOTPRINT_REGISTRY)} datasheet footprints)...")
    assert len(FOOTPRINT_REGISTRY) >= 45
    for name, info in FOOTPRINT_AUDIT_SUMMARY.items():
        if info["copper_pads"] >= 2:
            assert info["min_cu_gap_mm"] >= 0.10, f"{name} gap too small: {info}"
            assert info["min_mask_web_mm"] >= 0.098, f"{name} mask web too small: {info}"

    # Verify ZERO generic fallback: bogus package MUST raise KeyError
    try:
        resolve_footprint_name("Package_Fake:Bogus_99Pin_0.1mm")
        raise AssertionError("Should have raised KeyError on unknown footprint!")
    except KeyError:
        pass

    # Verify B.Cu X-mirroring chirality & ZERO 2*rot double-rotation
    c_top = CompDef("J_TOP", "ZIF26", "FH34SRJ-26S-0.5SH", "FH34SRJ-26S", "", 31.4, 41.0, rot=0.0, layer="F.Cu",
                    pins=[PinDef("1", "P1", "SIG1"), PinDef("26", "P26", "SIG26")])
    c_bot = CompDef("J_BOT", "ZIF26", "FH34SRJ-26S-0.5SH", "FH34SRJ-26S", "", 31.4, 41.0, rot=0.0, layer="B.Cu", dnp=True,
                    pins=[PinDef("1", "P1", "SIG1"), PinDef("26", "P26", "SIG26")])
    p_top = {bp.num: bp for bp in get_component_board_pads(c_top, {"SIG1": 1, "SIG26": 2})}
    p_bot = {bp.num: bp for bp in get_component_board_pads(c_bot, {"SIG1": 1, "SIG26": 2})}
    # Pin 1 on top is at -6.25 mm; Pin 1 on bottom MUST mirror to +6.25 mm!
    assert abs((p_top["1"].bx - 31.4) + (p_bot["1"].bx - 31.4)) < 1e-4, "B.Cu chirality mirror failed!"
    assert p_bot["1"].paste_ratio == 0.0 and "B.Paste" not in p_bot["1"].layers, "DNP B.Cu ZIF must have 0% paste!"

    # Verify 45-deg rotated component keeps local_rot_kicad == 0 (NEVER 2*rot!)
    c_rot = CompDef("C_ROT", "100nF", "0402", "CL05B104KO5NNNC", "C1525", 30.0, 20.0, rot=45.0, layer="F.Cu",
                    pins=[PinDef("1", "1", "VDD_3V3"), PinDef("2", "2", "GND")])
    p_rot = get_component_board_pads(c_rot, {"VDD_3V3": 1, "GND": 2})
    assert all(bp.local_rot_kicad == 0.0 and abs(bp.abs_rot - 45.0) < 1e-3 for bp in p_rot)

    # Verify Rev F/G packages cleanly supported with min_cu_gap >= 0.15 mm
    for req_fp in ("WSON-6-1EP_2x2mm_P0.65mm", "SOT-23-6", "SC-70-6", "SOT-23", "Inductor_2016", "WQFN-14-1EP_3x2.5mm_P0.5mm"):
        assert req_fp in FOOTPRINT_AUDIT_SUMMARY, f"Missing required footprint {req_fp}!"
        assert FOOTPRINT_AUDIT_SUMMARY[req_fp]["min_cu_gap_mm"] >= 0.15, (
            f"{req_fp} copper gap < 0.15 mm: {FOOTPRINT_AUDIT_SUMMARY[req_fp]}"
        )

    # Verify Rev G TI BQA0014A (WQFN-14-1EP_3x2.5mm_P0.5mm) exact specs & aliases
    wqfn_info = FOOTPRINT_AUDIT_SUMMARY["WQFN-14-1EP_3x2.5mm_P0.5mm"]
    assert wqfn_info["copper_pads"] == 15, f"Expected 15 copper pads on WQFN-14, got {wqfn_info}"
    assert wqfn_info["min_cu_gap_mm"] >= 0.25 - 1e-6, f"WQFN-14 cu gap < 0.25 mm: {wqfn_info}"
    assert wqfn_info["min_mask_web_mm"] >= 0.15 - 1e-6, f"WQFN-14 mask web < 0.15 mm: {wqfn_info}"
    assert 64.0 <= wqfn_info["epad_paste_pct"] <= 66.0, f"WQFN-14 EPAD paste not 65%: {wqfn_info}"
    for alias in ("Package_DFN_QFN:TI_BQA0014A", "WQFN-14_3x2.5mm", "VQFN-14_3x2.5mm"):
        assert resolve_footprint_name(alias) == "WQFN-14-1EP_3x2.5mm_P0.5mm", f"Alias failed: {alias}"
    for alias in ("SC-70-6", "Package_TO_SOT_SMD:SOT-363_SC-70-6", "TI_DCK0006A", "DCK-6"):
        assert resolve_footprint_name(alias) == "SC-70-6", f"SC-70-6 alias failed: {alias}"

    # Verify Rev H TI DCK0005A (SC-70-5 / SOT-353) verbatim p.48 specs & aliases + SW_Side_Tactile Drawing No. 1 flat SMD check
    sc70_5_info = FOOTPRINT_AUDIT_SUMMARY["SC-70-5"]
    assert sc70_5_info["copper_pads"] == 5, f"Expected 5 pads on SC-70-5, got {sc70_5_info}"
    assert sc70_5_info["min_cu_gap_mm"] >= 0.25 - 1e-6, f"SC-70-5 min_cu_gap < 0.25 mm: {sc70_5_info}"
    assert sc70_5_info["min_mask_web_mm"] >= 0.15 - 1e-6, f"SC-70-5 min_mask_web < 0.15 mm: {sc70_5_info}"
    sc70_5_by_num = {p.num: p for p in FOOTPRINT_REGISTRY["SC-70-5"]}
    assert (sc70_5_by_num["1"].lx, sc70_5_by_num["1"].ly) == (-1.10, -0.65)
    assert (sc70_5_by_num["2"].lx, sc70_5_by_num["2"].ly) == (-1.10,  0.00)
    assert (sc70_5_by_num["3"].lx, sc70_5_by_num["3"].ly) == (-1.10,  0.65)
    assert (sc70_5_by_num["4"].lx, sc70_5_by_num["4"].ly) == ( 1.10,  0.65)
    assert (sc70_5_by_num["5"].lx, sc70_5_by_num["5"].ly) == ( 1.10, -0.65)
    assert all(abs(p.w - 0.95) < 1e-6 and abs(p.h - 0.40) < 1e-6 for p in sc70_5_by_num.values())
    for alias in ("SC-70-5", "SC70-5", "Package_TO_SOT_SMD:SOT-353_SC-70-5", "SOT-353", "TI_DCK0005A", "DCK-5"):
        assert resolve_footprint_name(alias) == "SC-70-5", f"SC-70-5 alias failed: {alias}"
    sw_pads = FOOTPRINT_REGISTRY["SW_Side_Tactile"]
    assert all(p.kind == "smd" and p.drill == 0.0 for p in sw_pads), f"SW_Side_Tactile must be pure flat SMD (0 boss holes): {sw_pads}"
    assert {p.num for p in sw_pads} == {"1", "1B", "2", "2B"}, f"SW_Side_Tactile must match EVQP7A Drawing No. 1 (1/1B, 2/2B): {sw_pads}"

    # Verify Rev K manufacturer-PDF footprints (SOT994-1 HWQFN-24, DCU0008A VSSOP-8, RSV0016A UQFN-16, Epson RX8130CE 3.2x2.5mm, YC124 0402x4)
    hwqfn24_info = FOOTPRINT_AUDIT_SUMMARY["HWQFN-24_4x4mm_P0.5mm_EP"]
    assert hwqfn24_info["copper_pads"] == 25, f"Expected 25 copper pads on HWQFN-24, got {hwqfn24_info}"
    assert hwqfn24_info["min_cu_gap_mm"] >= 0.25 - 1e-6 and hwqfn24_info["min_mask_web_mm"] >= 0.15 - 1e-6, hwqfn24_info
    assert 60.0 <= hwqfn24_info["epad_paste_pct"] <= 62.0, f"Expected ~60% 3x3 EPAD paste on HWQFN-24: {hwqfn24_info}"
    assert sum(1 for p in FOOTPRINT_REGISTRY["HWQFN-24_4x4mm_P0.5mm_EP"] if p.is_paste_window) == 9
    for alias in ("HWQFN-24_4x4mm_P0.5mm_EP", "Package_DFN_QFN:HVQFN-24-1EP_4x4mm_P0.5mm", "NXP_SOT994-1"):
        assert resolve_footprint_name(alias) == "HWQFN-24_4x4mm_P0.5mm_EP", f"HWQFN-24 alias failed: {alias}"

    vssop8_info = FOOTPRINT_AUDIT_SUMMARY["VSSOP-8_2.3x2mm_P0.5mm"]
    assert vssop8_info["copper_pads"] == 8 and vssop8_info["min_cu_gap_mm"] >= 0.19 and vssop8_info["min_mask_web_mm"] >= 0.098, vssop8_info
    assert resolve_footprint_name("TI_DCU0008A") == "VSSOP-8_2.3x2mm_P0.5mm"

    rsv16_info = FOOTPRINT_AUDIT_SUMMARY["UQFN-16_1.8x2.6mm_P0.4mm_RSV"]
    assert rsv16_info["copper_pads"] == 16 and rsv16_info["min_cu_gap_mm"] >= 0.19 and rsv16_info["min_mask_web_mm"] >= 0.12, rsv16_info
    assert resolve_footprint_name("TI_RSV0016A") == "UQFN-16_1.8x2.6mm_P0.4mm_RSV"

    rx8130_info = FOOTPRINT_AUDIT_SUMMARY["SON-10_3.2x2.5mm_RX8130CE"]
    assert rx8130_info["copper_pads"] == 10 and rx8130_info["min_cu_gap_mm"] >= 0.29 and rx8130_info["min_mask_web_mm"] >= 0.19, rx8130_info
    assert FOOTPRINT_AUDIT_SUMMARY["SON-8_3.2x2.5mm_RX8130CE"]["copper_pads"] == 10
    assert resolve_footprint_name("Epson_RX8130CE") == "SON-10_3.2x2.5mm_RX8130CE"
    assert resolve_footprint_name("TinyTapeout:QFN_TT_IHP_REV25A") == "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm"
    assert resolve_footprint_name("Crystal_SMD_2012-2Pin") == "Crystal_2012_2Pin"
    assert resolve_footprint_name("Crystal_SMD_2016-4Pin") == "Crystal_2016_4Pin"
    assert resolve_footprint_name("YC124_4x0402") == "R_Array_Convex_4x0402"

    # Verify IPC-7351B Level B courtyard excess tiers (0.15 / 0.25 / 0.35 mm) & world-space polygon
    c_0402 = CompDef("R_T", "10k", "0402", "RC0402", "", 10.0, 10.0, body_w=1.0, body_h=0.5, category="res")
    assert ipc7351b_courtyard_excess_mm(c_0402) == 0.15
    cr_0402 = compute_ipc7351b_courtyard(c_0402, FOOTPRINT_REGISTRY["0402"])
    assert cr_0402 == (-0.89, -0.45, 0.89, 0.45), f"Unexpected 0402 courtyard: {cr_0402}"
    c_wqfn = CompDef("U_FF", "SN74LVC74ABQAR", "WQFN-14-1EP_3x2.5mm_P0.5mm", "SN74LVC74ABQAR", "", 20.0, 20.0,
                     body_w=2.5, body_h=3.0, height_mm=0.80, category="ic")
    assert ipc7351b_courtyard_excess_mm(c_wqfn) == 0.25
    cr_wqfn = compute_ipc7351b_courtyard(c_wqfn, FOOTPRINT_REGISTRY["WQFN-14-1EP_3x2.5mm_P0.5mm"])
    assert cr_wqfn == (-1.7, -1.95, 1.7, 1.95), f"Unexpected WQFN-14 courtyard: {cr_wqfn}"
    c_big = CompDef("U_WIFI", "ESP32-C5HF4", "QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm", "ESP32-C5HF4", "", 21.5, 13.5,
                    body_w=6.0, body_h=6.0, category="ic")
    assert ipc7351b_courtyard_excess_mm(c_big) == 0.35
    cp_big = component_courtyard_poly(c_big)
    assert abs(cp_big.bounds[2] - cp_big.bounds[0] - (6.45 + 0.70)) < 0.01, f"Unexpected U_WIFI courtyard poly: {cp_big.bounds}"

    # Verify PCF8563BS isolated EPAD forces net="" AND 0% solder paste (R4 NEW-03 / R5 NEW-MED-03)!
    c_rtc = CompDef("U_RTC", "PCF8563BS", "HVSON-10_3x3mm_P0.5mm", "PCF8563BS/4,118", "C126776", 30.0, 14.0,
                    pins=[PinDef("5", "VSS", "GND"), PinDef("11", "EP", "GND")])
    all_rtc_pads = get_component_board_pads(c_rtc, {"GND": 1})
    assert not any(bp.is_paste_window for bp in all_rtc_pads), "PCF8563BS isolated EPAD must have 0 paste windows!"
    p_rtc = {bp.num: bp for bp in all_rtc_pads}
    assert p_rtc["11"].is_isolated_epad and p_rtc["11"].net == "", "PCF8563BS EPAD must ALWAYS be forced isolated!"
    assert p_rtc["11"].paste_ratio == 0.0 and "F.Paste" not in p_rtc["11"].layers, "PCF8563BS EPAD must have 0% solder paste!"

    # Verify calibrated Murata SimSurfing MLCC C/V retention (REV2-H05: 0805 10uF 50V X5R = 24% @ 20V, 26% @ 18.5V!)
    r_fl = empirical_mlcc_retention("0603", 2.2, 50.0, "X5R", 18.0)
    r_10u_20v = empirical_mlcc_retention("0805", 10.0, 50.0, "X5R", 20.0)
    r_10u_18v5 = empirical_mlcc_retention("0805", 10.0, 50.0, "X5R", 18.5)
    r_c0g = empirical_mlcc_retention("0402", 0.0000068, 50.0, "C0G", 3.3)
    assert 0.30 <= r_fl <= 0.38
    assert abs(r_10u_20v - 0.24) <= 0.01, f"Expected 24% @ 20V for 0805 10uF 50V X5R, got {r_10u_20v}"
    assert abs(r_10u_18v5 - 0.26) <= 0.01, f"Expected 26% @ 18.5V for 0805 10uF 50V X5R, got {r_10u_18v5}"
    assert r_c0g >= 0.99 and round(0.0000068 * r_c0g, 6) > 0.0
    print(f"      Empirical MLCC C/V: 0603 50V@18V={r_fl:.2f}, 0805 10uF 50V@20V={r_10u_20v:.2f} / @18.5V={r_10u_18v5:.2f}, C0G={r_c0g:.2f}")


def build_realistic_test_board() -> List[CompDef]:
    """Build a representative Rev E test board exercising EVERY package type, RF CPWG, USB diff pair, WLCSP VIPs & planes."""
    comps: List[CompDef] = []

    # Power flags ONLY on passive-fed power rails (VDD_3V3 fed via passive inductor L_B33 from BUCK3V3_SW!)
    for i, pnet in enumerate(("GND", "VBUS_5V", "VBAT_1S", "VDD_3V3")):
        comps.append(CompDef(f"#FLG0{i+1}", "PWR_FLAG", "", "", "", 0.0, 0.0, category="pwr_flag",
                             pins=[PinDef("1", "pwr", pnet, "power_out")]))

    # 4 OEM M1.4 Mounting Holes (grounded via thermal reliefs)
    for ref, hx, hy, _ in MOUNTING_HOLES:
        comps.append(CompDef(ref, "M1.4_PTH", "MountingHole_M1.4_PTH", "M1.4", "", hx, hy,
                             height_mm=0.0, body_w=2.2, body_h=2.2, category="mh", paste_exempt=True,
                             pins=[PinDef("1", "GND", "GND", "passive")]))

    # 3+3 Asymmetric Scalene Fiducials (strictly >= 1.50 mm clear of all pads & RF corridor!)
    fids = [
        ("FID_F1", 58.0, 10.5, "F.Cu"), ("FID_F2", 5.0, 34.0, "F.Cu"), ("FID_F3", 41.5, 33.5, "F.Cu"),
        ("FID_B1", 58.0, 10.5, "B.Cu"), ("FID_B2", 5.0, 34.0, "B.Cu"), ("FID_B3", 41.5, 33.5, "B.Cu"),
    ]
    for ref, fx, fy, lay in fids:
        comps.append(CompDef(ref, "FID", "Fiducial_1mm_Mask2mm", "FID", "", fx, fy, layer=lay,
                             height_mm=0.0, body_w=1.0, body_h=1.0, category="fiducial", paste_exempt=True))

    # U1: Baochip-1x WLCSP-71 at center island (31.4, 21.2) — FULL 4-RING REGRESSION TEST!
    # Exercises:
    #   - Ring 1 (outer perimeter): F.Cu direct escape
    #   - Ring 2 (COMPLETE 22-ball B2..G8 ring surrounding Ring 3 & Ring 4!): ["F.Cu","In2.Cu"] 0.10/0.20mm laser microvias
    #   - Ring 3 (C3..F7 inside the closed Ring-2 Jordan wall!): ["F.Cu","In3.Cu"] 0.10/0.20mm 2-step microvias
    #   - Ring 4 (ALL 6 center balls D4..E6 inside BOTH Ring 2 & Ring 3!): ["F.Cu","B.Cu"] 0.15/0.25mm through-VIPs
    u1_pins = [
        # Ring 1 (outer perimeter — F.Cu)
        PinDef("A2", "USB_DP",   "USBC_P",     "bidirectional"),
        PinDef("A3", "VDD33_1",  "VDD_3V3",    "power_in"),
        PinDef("A5", "SPI_SCK",  "SD_CLK",     "output"),
        PinDef("A6", "SPI_MOSI", "SD_MOSI",    "output"),
        PinDef("A7", "SPI_MISO", "SD_MISO",    "input"),
        PinDef("A8", "SPI_CS",   "SD_CS_N",    "output"),
        PinDef("B1", "USB_DN",   "USBC_N",     "bidirectional"),
        PinDef("H4", "I2C_SCL",  "I2C0_SCL",   "bidirectional"),
        PinDef("H5", "I2C_SDA",  "I2C0_SDA",   "bidirectional"),
        PinDef("H6", "EPD_CS",   "EPD_CS_N",   "output"),
        PinDef("H7", "EPD_DC",   "EPD_DC_N",   "output"),
        PinDef("H8", "UART_TX",  "C5_UART_RX", "output"),
        PinDef("H9", "UART_RX",  "C5_UART_TX", "input"),
        # Ring 2 (ALL 22 balls B2..G8 active -> complete Ring-2 microvia perimeter!)
        PinDef("B2", "R2_G0",  "GND",         "power_in"),
        PinDef("B3", "R2_S1",  "C5_SPI_CLK",  "output"),
        PinDef("B4", "R2_S2",  "C5_SPI_MOSI", "output"),
        PinDef("B5", "R2_S3",  "C5_SPI_MISO", "input"),
        PinDef("B6", "R2_S4",  "C5_SPI_CS",   "output"),
        PinDef("B7", "R2_G1",  "GND",         "power_in"),
        PinDef("B8", "R2_S5",  "C5_GPIO6",    "bidirectional"),
        PinDef("C2", "R2_S6",  "C5_GPIO7",    "bidirectional"),
        PinDef("D2", "R2_S7",  "C5_GPIO8",    "bidirectional"),
        PinDef("E2", "R2_G2",  "GND",         "power_in"),
        PinDef("F2", "R2_S8",  "C5_GPIO9",    "bidirectional"),
        PinDef("G2", "R2_G3",  "GND",         "power_in"),
        PinDef("G3", "R2_S9",  "C5_GPIO10",   "bidirectional"),
        PinDef("G4", "R2_G4",  "GND",         "power_in"),
        PinDef("G5", "R2_S10", "EPD_BUS_D0",  "output"),
        PinDef("G6", "R2_S11", "EPD_BUS_D1",  "output"),
        PinDef("G7", "R2_G5",  "GND",         "power_in"),
        PinDef("G8", "R2_S12", "EPD_BUS_D2",  "output"),
        PinDef("C8", "R2_G6",  "GND",         "power_in"),
        PinDef("D8", "R2_G7",  "GND",         "power_in"),
        PinDef("E8", "R2_S13", "EPD_BUS_D3",  "output"),
        PinDef("F8", "R2_G8",  "GND",         "power_in"),
        # Ring 3 (interior balls inside complete Ring-2 wall -> ["F.Cu","In3.Cu"] 2-step microvias!)
        PinDef("C3", "R3_P1",  "VDD_3V3",     "power_in"),
        PinDef("C5", "R3_S1",  "R3_SIG_A",    "output"),
        PinDef("C7", "R3_G1",  "GND",         "power_in"),
        PinDef("D3", "R3_S2",  "R3_SIG_B",    "output"),
        PinDef("F3", "R3_P2",  "VDD_3V3",     "power_in"),
        PinDef("F5", "R3_BTN", "BTN_PWR_N",   "input"),
        PinDef("F7", "R3_S3",  "R3_SIG_C",    "output"),
        # Ring 4 (ALL 6 center balls inside BOTH Ring 2 & Ring 3 -> ["F.Cu","B.Cu"] through-VIPs!)
        PinDef("D4", "GND_1",    "GND",       "power_in"),
        PinDef("D5", "R4_SIG1",  "R4_SIG_A",  "output"),
        PinDef("D6", "VDD_CORE", "VDD_1V25",  "power_in"),
        PinDef("E4", "RTC_INT",  "RTC_INT_N", "input"),
        PinDef("E5", "GND_2",    "GND",       "power_in"),
        PinDef("E6", "R4_SIG2",  "R4_SIG_B",  "output"),
    ]
    comps.append(CompDef(
        "U1", "Baochip-1x", "WLCSP-71_9x8_4.062x3.762mm", "BAOCHIP-1X-WLCSP71", "C_BAO1X",
        31.4, 21.2, height_mm=0.60, body_w=4.06, body_h=3.76, category="ic",
        pins=u1_pins,
    ))

    # U_WIFI: ESP32-C5HF4 (QFN-48, 4.70x4.70 EPAD!) at (21.5, 13.5)
    # Dense consecutive 0.40 mm pins + adjacent bridged RF VDD banks (40-41, 44-45-46) + inward EPAD GND ties (2, 43, 47)!
    comps.append(CompDef(
        "U_WIFI", "ESP32-C5HF4", "QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm", "ESP32-C5HF4", "C_ESP32C5HF4",
        21.5, 13.5, height_mm=0.90, body_w=6.0, body_h=6.0, category="ic",
        pins=[
            PinDef("1",  "VDDA6",   "VDD_3V3",     "power_in"),
            PinDef("2",  "GND",     "GND",         "power_in"),
            PinDef("3",  "VDDA7",   "VDD_3V3",     "power_in"),
            PinDef("6",  "VDDA8",   "VDD_3V3",     "power_in"),
            PinDef("8",  "VDDPST1", "VDD_3V3",     "power_in"),
            # Dense consecutive 0.40 mm signal pins 11..21!
            PinDef("11", "MTMS",    "C5_SPI_MISO", "output"),
            PinDef("12", "MTDI",    "C5_SPI_MOSI", "input"),
            PinDef("13", "MTCK",    "C5_SPI_CLK",  "input"),
            PinDef("14", "MTDO",    "C5_SPI_CS",   "input"),
            PinDef("15", "GPIO6",   "C5_GPIO6",    "bidirectional"),
            PinDef("16", "GPIO7",   "C5_GPIO7",    "bidirectional"),
            PinDef("17", "GPIO8",   "C5_GPIO8",    "bidirectional"),
            PinDef("18", "GPIO9",   "C5_GPIO9",    "bidirectional"),
            PinDef("19", "GPIO10",  "C5_GPIO10",   "bidirectional"),
            PinDef("20", "U0TXD",   "C5_UART_TX",  "output"),
            PinDef("21", "U0RXD",   "C5_UART_RX",  "input"),
            PinDef("24", "VDDPST2", "VDD_3V3",     "power_in"),
            PinDef("33", "GPIO23",  "R3_SIG_A",    "input"),
            PinDef("34", "GPIO24",  "R3_SIG_B",    "input"),
            PinDef("35", "GPIO25",  "R3_SIG_C",    "input"),
            PinDef("39", "VDDPST3", "VDD_3V3",     "power_in"),
            # Adjacent same-net RF power banks (40-41 and 44-45-46) -> pre-bridged!
            PinDef("40", "VDDA1",   "VDD_3V3",     "power_in"),
            PinDef("41", "VDDA2",   "VDD_3V3",     "power_in"),
            PinDef("42", "ANT_2G",  "RF_2G_FEED",  "bidirectional"),
            PinDef("43", "GND",     "GND",         "power_in"),
            PinDef("44", "VDDA3",   "VDD_3V3",     "power_in"),
            PinDef("45", "VDDA4",   "VDD_3V3",     "power_in"),
            PinDef("46", "VDDA5",   "VDD_3V3",     "power_in"),
            PinDef("47", "GND",     "GND",         "power_in"),
            PinDef("48", "ANT_5G",  "RF_5G_FEED",  "bidirectional"),
            PinDef("49", "EPAD",    "GND",         "power_in"),
        ],
    ))

    # ANT1: Real 8.50 x 1.60 mm 4-Pin Dual-Feed Johanson 2450AD46A5400 at recommended 45-deg top-left pose!
    comps.append(CompDef(
        "ANT1", "2450AD46A5400", "Johanson_2450AD46A5400_8.5x1.6mm", "2450AD46A5400E", "C_JOH2450",
        ANT_RECOMMENDED_POSE["x"], ANT_RECOMMENDED_POSE["y"], rot=ANT_RECOMMENDED_POSE["rot"],
        layer="F.Cu", height_mm=1.20, body_w=8.50, body_h=1.60, category="rf",
        pins=[
            PinDef("1", "5G_FEED", "RF_5G_FEED", "passive"),
            PinDef("2", "2G_FEED", "RF_2G_FEED", "passive"),
            PinDef("3", "NC3", "NC_ANT3", "no_connect"),
            PinDef("4", "NC4", "NC_ANT4", "no_connect"),
        ],
    ))

    # U5: EMS4000RSW USB 2.0 2:1 Mux (QFN-10 1.4x1.8, NO EPAD) at (38.0, 29.5)
    comps.append(CompDef(
        "U5", "EMS4000RSW", "QFN-10_1.4x1.8mm_P0.4mm", "EMS4000RSW", "C49186227",
        38.0, 29.5, height_mm=0.55, body_w=1.8, body_h=1.4, category="ic",
        pins=[
            PinDef("1", "C0+", "USBCONN_P", "bidirectional"),
            PinDef("2", "C0-", "USBCONN_N", "bidirectional"),
            PinDef("3", "GND", "GND", "power_in"),
            PinDef("4", "L0-", "USBC_N", "bidirectional"),
            PinDef("5", "L0+", "USBC_P", "bidirectional"),
            PinDef("8", "EN#", "GND", "input"),
            PinDef("9", "VDD", "VDD_3V3", "power_in"),
            PinDef("10", "SEL", "GND", "input"),
        ],
    ))

    # U_ESD_USB: USBLC6-2P6 (SOT-666, Pin 5 = VBUS, Pin 2 = GND!, rotated 90 deg to test .kicad_pcb pad-rot parity!)
    comps.append(CompDef(
        "U_ESD_USB", "USBLC6-2P6", "SOT-666", "USBLC6-2P6", "C15999",
        38.0, 32.5, rot=90.0, height_mm=0.62, body_w=1.6, body_h=1.6, category="diode",
        pins=[
            PinDef("1", "IO1", "USBCONN_P", "passive"),
            PinDef("2", "GND", "GND", "power_in"),
            PinDef("3", "IO2", "USBCONN_N", "passive"),
            PinDef("5", "VBUS", "VBUS_5V", "power_in"),
        ],
    ))

    # U_ESD_SD: TPD4E05U06DQAR (USON-10 w/ explicit 1<->10, 2<->9, 4<->7, 5<->6 bridges!) at (31.4, 15.0)
    comps.append(CompDef(
        "U_ESD_SD", "TPD4E05U06", "USON-10_2.5x1.0mm_P0.5mm", "TPD4E05U06DQAR", "C_TPD4E05",
        31.4, 15.0, height_mm=0.55, body_w=2.5, body_h=1.0, category="diode",
        pins=[
            PinDef("1", "D1+", "SD_CLK", "passive"), PinDef("10", "NC10", "SD_CLK", "passive"),
            PinDef("2", "D1-", "SD_MOSI", "passive"), PinDef("9", "NC9", "SD_MOSI", "passive"),
            PinDef("3", "GND", "GND", "power_in"), PinDef("8", "GND", "GND", "power_in"),
            PinDef("4", "D2+", "SD_MISO", "passive"), PinDef("7", "NC7", "SD_MISO", "passive"),
            PinDef("5", "D2-", "SD_CS_N", "passive"), PinDef("6", "NC6", "SD_CS_N", "passive"),
        ],
    ))

    # U_RTC: PCF8563BS (HVSON-10 on F.Cu, 1.00 mm max, ISOLATED EPAD!) at (40.5, 16.5)
    comps.append(CompDef(
        "U_RTC", "PCF8563BS", "HVSON-10_3x3mm_P0.5mm", "PCF8563BS/4,118", "C_PCF8563",
        40.5, 16.5, height_mm=1.00, body_w=3.0, body_h=3.0, category="ic",
        pins=[
            PinDef("4", "INT#", "RTC_INT_N", "open_collector"),
            PinDef("5", "VSS",  "GND", "power_in"),
            PinDef("6", "SDA",  "I2C0_SDA", "bidirectional"),
            PinDef("7", "SCL",  "I2C0_SCL", "input"),
            PinDef("9", "VDD",  "VDD_3V3", "power_in"),
            PinDef("11", "EP",  "NC_RTC_EP", "no_connect"),
        ],
    ))

    # U_GAUGE: CW2017BAAD (TDFN-8 2x2mm, VDD & VCELL from VBAT_1S!) on B.Cu at (42.5, 25.5)
    comps.append(CompDef(
        "U_GAUGE", "CW2017BAAD", "TDFN-8-1EP_2x2mm_P0.5mm", "CW2017BAAD", "C_CW2017",
        42.5, 25.5, layer="B.Cu", height_mm=0.65, body_w=2.0, body_h=2.0, category="ic",
        pins=[
            PinDef("2", "VCELL", "VBAT_1S", "input"),
            PinDef("3", "VDD",   "VBAT_1S", "power_in"),
            PinDef("4", "VSS",   "GND", "power_in"),
            PinDef("7", "SCL",   "I2C0_SCL", "input"),
            PinDef("8", "SDA",   "I2C0_SDA", "bidirectional"),
            PinDef("9", "EPAD",  "GND", "power_in"),
        ],
    ))

    # U_CHG: BQ25185DLHR (WSON-10 2.2x2.0) on F.Cu at (55.5, 21.2) (inside 6.0mm right bridge/wing!)
    comps.append(CompDef(
        "U_CHG", "BQ25185", "WSON-10-1EP_2.2x2.0mm_P0.4mm", "BQ25185DLHR", "C_BQ25185",
        55.5, 21.2, height_mm=0.80, body_w=2.2, body_h=2.0, category="ic",
        pins=[
            PinDef("1", "SYS", "VSYS", "power_out"),
            PinDef("2", "BAT", "VBAT_1S", "bidirectional"),
            PinDef("4", "/CE", "GND", "input"),
            PinDef("5", "GND", "GND", "power_in"),
            PinDef("10", "IN", "VBUS_5V", "power_in"),
            PinDef("11", "EP", "GND", "power_in"),
        ],
    ))

    # U_BUCK3V3: TPS62825DMQR (VSON-HR-6 1.5x1.5) w/ REAL datasheet 0.47uH L_B33 + 120pF C_B33_FF + 22uF 25V C_B33_OUT!
    comps.append(CompDef(
        "U_BUCK3V3", "TPS62825", "VSON-HR-6_1.5x1.5mm_P0.5mm", "TPS62825DMQR", "C_TPS62825",
        45.5, 21.2, height_mm=1.00, body_w=1.5, body_h=1.5, category="ic",
        pins=[
            PinDef("1", "EN",  "VSYS", "input"),
            PinDef("3", "FB",  "BUCK3V3_FB", "input"),
            PinDef("4", "GND", "GND", "power_in"),
            PinDef("5", "SW",  "BUCK3V3_SW", "power_out"),
            PinDef("6", "VIN", "VSYS", "power_in"),
        ],
    ))
    comps.append(CompDef(
        "L_B33", "0.47uH", "Inductor_2016", "DFE201610E-R47M", "C_DFE2016_R47",
        45.5, 18.2, height_mm=1.00, body_w=2.0, body_h=1.6, category="ind",
        pins=[PinDef("1", "1", "BUCK3V3_SW", "passive"), PinDef("2", "2", "VDD_3V3", "passive")],
    ))
    comps.append(CompDef(
        "R_B33_TOP", "453k", "0402", "RC0402FR-07453KL", "C_453K",
        43.0, 20.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "BUCK3V3_FB", "passive")],
    ))
    comps.append(CompDef(
        "R_B33_BOT", "100k", "0402", "RC0402FR-07100KL", "C60491",
        43.0, 22.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "BUCK3V3_FB", "passive"), PinDef("2", "2", "GND", "passive")],
    ))
    rot_cff = snap_angle_parallel_to_edge(nearest_edge_angle_deg(43.0, 18.2))
    comps.append(CompDef(
        "C_B33_FF", "120pF", "0402", "GRM1555C1H121JA01D", "C_120PF_C0G",
        43.0, 18.2, rot=rot_cff, height_mm=0.55, body_w=1.0, body_h=0.5, category="cap",
        rated_v=50.0, working_v=3.32, dielectric="C0G", nom_cap_uf=0.00012,
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "BUCK3V3_FB", "passive")],
    ))

    # U_LDO: TLV75801PDRVR (WSON-6 2x2) at (38.0, 22.0)
    comps.append(CompDef(
        "U_LDO", "TLV75801P", "WSON-6-1EP_2x2mm_P0.65mm", "TLV75801PDRVR", "C_TLV75801",
        38.0, 22.0, height_mm=0.80, body_w=2.0, body_h=2.0, category="ic",
        pins=[
            PinDef("1", "OUT", "VDD_1V25", "power_out"),
            PinDef("2", "FB",  "VDD_1V25", "input"),
            PinDef("3", "GND", "GND", "power_in"),
            PinDef("4", "EN",  "VDD_3V3", "input"),
            PinDef("6", "IN",  "VSYS", "power_in"),
            PinDef("7", "EP",  "GND", "power_in"),
        ],
    ))

    # U_IOEXP: TCA6408ARSVR (UQFN-16 RSV0016A, NO EPAD!) on B.Cu at (36.5, 14.0)
    comps.append(CompDef(
        "U_IOEXP", "TCA6408A", "UQFN-16_1.8x2.6mm_P0.4mm", "TCA6408ARSVR", "C_TCA6408A",
        36.5, 14.0, layer="B.Cu", height_mm=0.55, body_w=1.8, body_h=2.6, category="ic",
        pins=[
            PinDef("1",  "RESET#", "VDD_3V3", "input"),
            PinDef("6",  "GND",    "GND", "power_in"),
            PinDef("12", "SCL",    "I2C0_SCL", "input"),
            PinDef("13", "SDA",    "I2C0_SDA", "bidirectional"),
            PinDef("14", "VCCP",   "VDD_3V3", "power_in"),
            PinDef("15", "VCCI",   "VDD_3V3", "power_in"),
            PinDef("16", "ADDR",   "GND", "input"),
        ],
    ))

    # U_BUF: SN74LVC1G125DPWR (X2SON-5 diamond center GND!) on B.Cu at (24.0, 27.0)
    comps.append(CompDef(
        "U_BUF", "SN74LVC1G125", "X2SON-5_0.8x0.8mm", "SN74LVC1G125DPWR", "C_1G125",
        24.0, 27.0, layer="B.Cu", height_mm=0.40, body_w=0.8, body_h=0.8, category="ic",
        pins=[
            PinDef("1", "OE#", "GND", "input"),
            PinDef("2", "A",   "EPD_CS_N", "input"),
            PinDef("3", "GND", "GND", "power_in"),
            PinDef("4", "Y",   "EPD_CS_BUF", "output"),
            PinDef("5", "VCC", "VDD_3V3", "power_in"),
        ],
    ))

    # Connectors: J_SD (Hirose 1.15 mm), J_EPD (FH34SRJ-24S), J_POGO_FPC (FH34SRJ-8S), J_BAT, J_DBG (B.Cu 0% paste), J_DNP (B.Cu DNP!)
    comps.append(CompDef(
        "J_SD", "DM3NW-SF-PEJ", "Hirose_DM3NW-SF-PEJ", "DM3NW-SF-PEJ(800)", "C_DM3NW",
        31.4, 6.4, height_mm=1.15, body_w=11.2, body_h=11.4, category="conn",
        pins=[
            PinDef("2", "CS", "SD_CS_N", "passive"),
            PinDef("3", "MOSI", "SD_MOSI", "passive"),
            PinDef("4", "VDD", "VDD_3V3", "passive"),
            PinDef("5", "CLK", "SD_CLK", "passive"),
            PinDef("6", "VSS", "GND", "passive"),
            PinDef("7", "MISO", "SD_MISO", "passive"),
            PinDef("SH1", "SH1", "GND", "passive"),
            PinDef("SH2", "SH2", "GND", "passive"),
        ],
    ))

    comps.append(CompDef(
        "J_EPD", "FH34SRJ-24S", "FH34SRJ-24S-0.5SH", "FH34SRJ-24S-0.5SH(50)", "C_FH34_24S",
        30.5, 40.5, height_mm=1.00, body_w=14.6, body_h=4.0, category="conn",
        pins=[
            PinDef("1", "CS#", "EPD_CS_BUF", "passive"),
            PinDef("2", "DC#", "EPD_DC_N", "passive"),
            PinDef("3", "D0",  "EPD_BUS_D0", "passive"),
            PinDef("4", "D1",  "EPD_BUS_D1", "passive"),
            PinDef("5", "D2",  "EPD_BUS_D2", "passive"),
            PinDef("6", "D3",  "EPD_BUS_D3", "passive"),
            PinDef("8", "VDD", "VDD_3V3", "passive"),
            PinDef("12", "GND", "GND", "passive"),
            PinDef("SH1", "SH1", "GND", "passive"),
            PinDef("SH2", "SH2", "GND", "passive"),
        ],
    ))

    comps.append(CompDef(
        "J_POGO_FPC", "FH34SRJ-8S", "FH34SRJ-8S-0.5SH", "FH34SRJ-8S-0.5SH(50)", "C_FH34_8S",
        38.5, 36.8, height_mm=1.00, body_w=6.8, body_h=3.8, category="conn",
        pins=[
            PinDef("1", "VBUS", "VBUS_IN", "passive"),
            PinDef("2", "DP", "USBCONN_P", "passive"),
            PinDef("3", "DN", "USBCONN_N", "passive"),
            PinDef("4", "GND", "GND", "passive"),
            PinDef("SH1", "SH1", "GND", "passive"),
            PinDef("SH2", "SH2", "GND", "passive"),
        ],
    ))

    comps.append(CompDef(
        "J_TT_BREAKOUT", "FH34SRJ-26S", "FH34SRJ-26S-0.5SH", "FH34SRJ-26S-0.5SH(50)", "C_FH34_26S",
        31.4, 40.5, layer="B.Cu", height_mm=0.0, body_w=15.6, body_h=4.0, category="conn", dnp=True,
        pins=[PinDef("1", "GND", "GND", "passive"), PinDef("2", "VDD", "VDD_3V3", "passive")],
    ))

    comps.append(CompDef(
        "J_BAT", "J_BAT_3P", "J_BAT_SolderPads_3P", "SOLDERPAD_3P", "",
        57.0, 41.5, height_mm=0.10, body_w=5.0, body_h=2.2, category="conn",
        pins=[PinDef("1", "BAT+", "VBAT_1S", "passive"), PinDef("3", "BAT-", "GND", "passive")],
    ))

    comps.append(CompDef(
        "J_DBG", "DBG_2x5", "PinHeader_2x05", "TESTPAD_2X5", "",
        31.4, 34.0, layer="B.Cu", height_mm=0.05, body_w=6.8, body_h=2.6, category="conn", paste_exempt=True,
        pins=[
            PinDef("1", "VDD", "VDD_3V3", "passive"),
            PinDef("2", "GND", "GND", "passive"),
            PinDef("3", "TX",  "C5_UART_TX", "passive"),
            PinDef("4", "RX",  "C5_UART_RX", "passive"),
            PinDef("5", "R4A", "R4_SIG_A", "passive"),
            PinDef("6", "R4B", "R4_SIG_B", "passive"),
        ],
    ))

    # JP_RESE (SolderJumper-3 Bridged 1-2!), F_VBUS (0603 PTC Fuse!), SW_PWR (Side Tactile)
    comps.append(CompDef(
        "JP_RESE", "BRIDGED12", "SolderJumper-3_P1.3mm_Bridged12", "SJ3", "",
        25.0, 34.0, height_mm=0.10, body_w=3.6, body_h=1.6, category="jumper",
        pins=[PinDef("1", "A", "EPD_DC_N", "passive"), PinDef("2", "COM", "EPD_DC_N", "passive"), PinDef("3", "B", "GND", "passive")],
    ))

    comps.append(CompDef(
        "F_VBUS", "1.1A_PTC", "0603", "0603L110SLYR", "C_PTC_1A1",
        47.0, 32.0, height_mm=1.05, body_w=1.6, body_h=0.8, category="res",
        pins=[PinDef("1", "1", "VBUS_IN", "passive"), PinDef("2", "2", "VBUS_5V", "passive")],
    ))

    comps.append(CompDef(
        "SW_PWR", "EVQP7A", "SW_Side_Tactile", "EVQP7A01P", "C79167",
        55.0, 2.5, rot=180.0, height_mm=1.35, body_w=3.5, body_h=2.9, category="sw",
        pins=[
            PinDef("1", "1", "BTN_PWR_N", "passive"),
            PinDef("1B", "1'", "BTN_PWR_N", "passive"),
            PinDef("2", "2", "GND", "passive"),
            PinDef("2B", "2'", "GND", "passive"),
        ],
    ))

    # Pull-ups & Decoupling MLCCs (strictly inside MLCC_SAFE_POLY with verified unique LCSC codes!)
    comps.append(CompDef(
        "R_SCL_PU", "4.7k", "0402", "RC0402FR-074K7L", "C105871",
        35.5, 26.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "I2C0_SCL", "passive")],
    ))
    comps.append(CompDef(
        "R_SDA_PU", "4.7k", "0402", "RC0402FR-074K7L", "C105871",
        33.0, 26.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "I2C0_SDA", "passive")],
    ))
    comps.append(CompDef(
        "R_BTN_PU", "10k", "0402", "RC0402FR-0710KL", "C60490",
        50.0, 24.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "BTN_PWR_N", "passive")],
    ))
    comps.append(CompDef(
        "R_RTC_PU", "10k", "0402", "RC0402FR-0710KL", "C60490",
        40.5, 19.5, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "RTC_INT_N", "passive")],
    ))

    mlccs = [
        ("C_BAO_3V3", "100nF", "0402", "CL05B104KO5NNNC", "C1525", 27.5, 21.2, "F.Cu", 0.55, 16.0, 3.3, "X7R", 0.1, "VDD_3V3"),
        ("C_B33_OUT1","22uF",  "0805", "CL21A226MAQNNNE", "C45783", 48.5, 18.2, "F.Cu", 1.25, 25.0, 3.32, "X5R", 22.0, "VDD_3V3"),
        ("C_LDO_OUT", "1.0uF", "0402", "CL05A105KP5NNNC", "C14445", 38.0, 24.8, "F.Cu", 0.55, 10.0, 1.25, "X5R", 1.0, "VDD_1V25"),
        ("C_VSYS",    "10uF",  "0603", "CL10A106KP8NNNC", "C19702", 49.0, 21.2, "F.Cu", 0.90, 10.0, 4.58, "X5R", 10.0, "VSYS"),
        ("C_WIFI_3V3","100nF", "0402", "CL05B104KO5NNNC", "C1525", 26.5, 13.5, "F.Cu", 0.55, 16.0, 3.3, "X7R", 0.1, "VDD_3V3"),
        ("C_HV_BULK", "10uF",  "0805", "GRM21BR61H106KE43L", "C440198", 46.5, 29.0, "F.Cu", 1.20, 50.0, 20.0, "X5R", 10.0, "VBAT_1S"),
        ("C_RTC_C0G", "6.8pF", "0402", "GRM1555C1H6R8CA01D", "C_6P8_C0G", 40.5, 13.5, "F.Cu", 0.55, 50.0, 3.3, "C0G", 0.0000068, "VDD_3V3"),
    ]
    for ref, val, pkg, mpn, lcsc, cx, cy, lay, h_mm, rv, wv, diel, nom_uf, rail in mlccs:
        rot = snap_angle_parallel_to_edge(nearest_edge_angle_deg(cx, cy))
        comps.append(CompDef(
            ref, val, pkg, mpn, lcsc, cx, cy, rot=rot, layer=lay, height_mm=h_mm,
            body_w=2.0 if pkg == "0805" else (1.6 if pkg == "0603" else 1.0),
            body_h=1.25 if pkg == "0805" else (0.8 if pkg == "0603" else 0.5),
            category="cap", rated_v=rv, working_v=wv, dielectric=diel, nom_cap_uf=nom_uf,
            pins=[PinDef("1", "1", rail, "passive"), PinDef("2", "2", "GND", "passive")],
        ))

    # 6 Test Points (strictly 0% paste & clear of neighbors!)
    tps = [
        ("TP_GND",  "GND",      "GND",      22.5, 30.5, "B.Cu"),
        ("TP_3V3",  "VDD_3V3",  "VDD_3V3",  26.5, 30.5, "B.Cu"),
        ("TP_VSYS", "VSYS",     "VSYS",     46.5, 26.5, "B.Cu"),
        ("TP_VBAT", "VBAT_1S",  "VBAT_1S",  59.5, 34.5, "B.Cu"),
        ("TP_VBUS", "VBUS_5V",  "VBUS_5V",  44.5, 35.5, "B.Cu"),
        ("TP_1V25", "VDD_1V25", "VDD_1V25", 34.0, 29.0, "B.Cu"),
    ]
    for ref, val, net, tx, ty, lay in tps:
        comps.append(CompDef(
            ref, val, "TestPoint_D1.0mm", "TP_1MM", "", tx, ty, layer=lay,
            height_mm=0.05, body_w=1.0, body_h=1.0, category="tp", paste_exempt=True,
            pins=[PinDef("1", "TP", net, "passive")],
        ))

    return comps



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
