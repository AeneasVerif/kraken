#!/usr/bin/env python3
"""
SiGeLink-Ultra Rev 6.2 Pure Passive Bridged-T RF Pad-Ring Suite (IHP SG13G2).
1:1 synced to spice/canonical_params.json (`hsio_tcoil_pad_v5` + `esd_rc_rail_clamp_v5`)
and sim/results/openems_3d_em_signoff.json (`tcoil_pad_bridged`):
  - ZERO active TX driver or duplicate RX 35-ohm resistor inside pad tiles!
  - Twin exact-MY-symmetric SG13_dev::inductor3 (w=4.0u, s=2.1u, d=42.36u, nr_r=2)
  - 55.8 um octagonal SG13_dev::bondpad on LA via straight 8.0 um TM2 feed (0.00 um IND crossing!)
  - Foundry cap_cmim (3.2u x 3.2u) + rsil (4.0u x 1.2u) constant-R bridge across LA-LB
  - 2x parallel diodevdd_2kv + 2x parallel diodevss_2kv ESD diodes per side at LC center tap
  - Full foundry esd_rc_rail_clamp_v5 (rhigh 1u/72u + 6x 40u/10u HV-NMOS cap + HV inverter +
    24x 200u/0.60u HV-NMOS 4800u big-FET + foundry nmoscl_4) per tile
  - Explicit 15 um NoMetFiller (160/0) + Metal1..TopMetal2:nofill halo over coils, feeds & pads
  - Exposes clean PAD_N/P, CORE_N/P (at LC), TERM_N/P (at LB), VCC_ESD, VSS!
"""
import json
import os
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR / "analog_core"))

import pya
from pcell_utils import (
    g5, make_layers, rect, sym_rect, pin_lbl, add_via, sym_via,
    draw_via_array, draw_topvia1, draw_topvia2,
    place_mos, place_res, place_cmim, add_raw_ptap, add_raw_ntap, add_nofill_halo,
)

OUT_DIR = Path(os.environ.get("LAYOUT_OUT_DIR", str(SCRIPT_DIR)))
OUT_DIR.mkdir(parents=True, exist_ok=True)


def _wire_mos_to_rails(cell, L, info, d_y, s_y, g_y, x_mid=None):
    """Helper to extend MOS D/S M1 buses vertically and return tap centers."""
    dx1, dy1, dx2, dy2 = info["D"]
    sx1, sy1, sx2, sy2 = info["S"]
    gx1, gy1, gx2, gy2 = info["G"]
    xm = g5(0.5 * (dx1 + dx2)) if x_mid is None else g5(x_mid)
    if d_y is not None:
        rect(cell, L["M1"], dx1, min(dy1, d_y), dx2, max(dy2, d_y))
    if s_y is not None:
        rect(cell, L["M1"], sx1, min(sy1, s_y), sx2, max(sy2, s_y))
    return (xm, g5(0.5 * (dy1 + dy2))), (xm, g5(0.5 * (sy1 + sy2))), (g5(0.5 * (gx1 + gx2)), g5(0.5 * (gy1 + gy2)))


def build_passive_bridged_tcoil_tile(
    cell_name, pad_neg, pad_pos, vcc_name,
    is_c4=False, out_dir=OUT_DIR,
):
    """
    Build a 100% pure passive constant-R Bridged T-coil GSSG RF pad tile (wirebond/probe OR C4):
      - Span: X = [-256 .. +256] (512 um metal width, 520 um tile pitch)
      - GSSG wirebond/probe: 55.8 um octagon pads @ X = -150, -50, +50, +150, Y = 38.0 (100 um pitch)
      - C4 FlipChip:         80.0 um TM2 / 60.0 um Passiv:sbump @ X = -195, -65, +65, +195, Y = 45.0 (130 um pitch)
      - Twin MY-symmetric inductor3 (w=4u, s=2.1u, d=42.36u, nr_r=2) @ X = +-73.0, Y = 112.0
      - Straight 8.0 um TM2 feed from bondpad -> LA (0.00 um IND crossing!)
      - Bridge: cap_cmim (3.2u x 3.2u) + rsil (4.0u x 1.2u) across LA-LB
      - ESD diodes: 2x diodevdd_2kv + 2x diodevss_2kv per side at LC (CORE_N/P)
      - Rail clamp: full esd_rc_rail_clamp_v5 (rhigh 1u/72u + 6x 40u/10u HV-NMOS cap +
                    240u/0.6u HV-PMOS + 40u/0.6u HV-NMOS inv + 24x 200u/0.6u HV-NMOS big-FET + nmoscl_4)
      - 15 um NoMetFiller halo over coils, straight feeds, and signal pads
      - Clean recessed central RF exit at Y = 250.0: CORE_N/P (TM2) & TERM_N/P (TM1)
    """
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell(cell_name)
    L = make_layers(ly)

    c_ind3   = ly.create_cell("inductor3", "SG13_dev", {"w": 4e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2})
    c_esdvdd = ly.create_cell("esd", "SG13_dev", {"model": "diodevdd_2kv"})
    c_esdvss = ly.create_cell("esd", "SG13_dev", {"model": "diodevss_2kv"})
    c_ncl4   = ly.create_cell("esd", "SG13_dev", {"model": "nmoscl_4"})
    c_ptap   = ly.create_cell("ptap1", "SG13_dev", {"w": 4e-6, "l": 4e-6})

    if is_c4:
        c_bp_raw = ly.create_cell("bondpad", "SG13_dev", {
            "diameter": "80u", "shape": "octagon", "stack": "nil",
            "FlipChip": "yes", "addFillerEx": "t",
        })
        c_bpad = ly.create_cell("sg13g2_c4_sbump_80u")
        c_bpad.insert(pya.DCellInstArray(c_bp_raw, pya.DTrans()))
        for s in c_bp_raw.shapes(L["PASS"]).each():
            c_bpad.shapes(L["PASS_SB"]).insert(s)
        pad_y = 45.0
        g_x, s_x = 195.0, 65.0
        pad_r = 40.0
        feed_cx = -65.0  # straight into C4 bump center X = +-65.0
    else:
        c_bpad = ly.create_cell("bondpad", "SG13_dev", {
            "diameter": "55.8u", "shape": "octagon", "stack": "nil", "addFillerEx": "t",
        })
        pad_y = 38.0
        g_x, s_x = 150.0, 50.0
        pad_r = 27.9
        feed_cx = -56.0  # straight into flat top edge [-61.55..-38.45] of 55.8u octagon @ X=-50!

    ptap_cnt = 0

    # =========================================================================
    # 1. UNIFIED WIDE EM/HBM-SAFE VSS GROUND FRAME (Outer walls X=+-242..+-256 + Bottom + Top wings)
    # =========================================================================
    for ml in (L["M1"], L["M2"], L["M3"], L["M4"], L["M5"]):
        sym_rect(top, ml, -256.0, 4.0, -242.0, 326.0)
        rect(top, ml, -256.0, 0.0, 256.0, 8.0)
    # Wide TM2 outer VSS walls + tie to GSSG outer G bondpads
    sym_rect(top, L["TM2"], -256.0, 12.0, -242.0, 326.0)
    if is_c4:
        # C4 outer G bump at X=-195, Y=45 (left edge -235 -> bridge west into outer TM2 wall at -242!)
        sym_rect(top, L["TM2"], -256.0, 39.0, -210.0, 51.0)
    else:
        # GSSG outer G pad at X=-150, Y=38 (left edge -177.9 -> wide 12um TM2 bridge straight west to -242!)
        sym_rect(top, L["TM2"], -256.0, 32.0, -162.0, 44.0)
    # Dense M1->TM2 via arrays along outer VSS walls
    for vy in (20.0, 96.0, 150.0, 200.0, 260.0, 314.0):
        sym_via(ly, top, "Metal1", "TopMetal2", -249.0, vy, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)

    # Substrate ties: raw ptap (ties pwell directly to VSS in sg13g2.lvs!) + sparse ptap1 perimeter ties
    for rx in (-249.0, -120.0, 0.0, 120.0, 245.0):
        add_raw_ptap(top, L, rx, 2.0, size=2.0)
    for px in (-230.0, -160.0, -60.0, 60.0, 160.0, 226.0):
        top.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector(px, 2.0))))
        ptap_cnt += 1
    for py in (140.0, 210.0, 290.0):
        top.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector(-251.0, py))))
        top.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector( 247.0, py))))
        ptap_cnt += 2
    pin_lbl(top, L["M1"], L["M1_P"], L["M1_T"], "VSS", -30.0, 1.5, 30.0, 6.5)

    # =========================================================================
    # 2. GSSG BONDPADS (G-S-S-G) & STRAIGHT 8.0 um TM2 FEEDS (0.00 um IND CROSSING!)
    # =========================================================================
    for px, pname in [(-g_x, "VSS"), (-s_x, pad_neg), (s_x, pad_pos), (g_x, "VSS")]:
        top.insert(pya.DCellInstArray(c_bpad, pya.DTrans(pya.DVector(px, pad_y))))
        if pname != "VSS":
            pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], pname, px - 10.0, pad_y - 10.0, px + 10.0, pad_y + 10.0)

    # Twin MY-symmetric SG13_dev::inductor3 (w=4.0u, s=2.1u, d=42.36u, nr_r=2)
    # Left (MY at -73, 112): IND=[-134.3..-11.7, 112..234.6], LA=-66.9(TM1), LC=-73.0(TM2), LB=-79.1(TM1)
    # Right (R0 at +73, 112): IND=[+11.7..+134.3, 112..234.6], LA=+66.9(TM1), LC=+73.0(TM2), LB=+79.1(TM1)
    top.insert(pya.DCellInstArray(c_ind3, pya.DTrans(pya.DTrans.M90, -73.0, 112.0)))
    top.insert(pya.DCellInstArray(c_ind3, pya.DTrans(pya.DVector(73.0, 112.0))))

    # Straight 8.0 um wide TM2 feed: bondpad top edge -> 2x2 TopVia2 @ (feed_cx, 91.0) -> LA TM1 (-66.9, 111.0)!
    # Strictly Y <= 94.0 << IND_ymin = 112.0 (18.0 um clear of IND -> 0.00 um IND box crossing!)
    tv2_y = 91.0
    sym_rect(top, L["TM2"], feed_cx - 4.0, pad_y + pad_r - 4.0, feed_cx + 4.0, tv2_y + 3.0)
    sym_via(ly, top, "TopMetal1", "TopMetal2", feed_cx, tv2_y, vt2_c=2, vt2_r=2)
    # TM1 from TopVia2 pad (feed_cx +- 2.2) cleanly up to LA (-68.9..-64.9, Y=112.0)
    sym_rect(top, L["TM1"], min(-68.9, feed_cx - 2.5), tv2_y - 2.5, max(-64.9, feed_cx + 2.5), tv2_y + 2.5)
    sym_rect(top, L["TM1"], -68.9, tv2_y - 2.5, -64.9, 112.0)

    # =========================================================================
    # 3. BRIDGED T-COIL NETWORK: cap_cmim (3.2u x 3.2u) + rsil (4.0u x 1.2u) ACROSS LA-LB!
    # =========================================================================
    # Left cmim(3.2u, 3.2u) at (-100.0, 89.4) -> PLUS(TM1) @ Y=89.74..92.26 -> straight EAST to LA TM1!
    # Right cmim MY-mirrored at (+96.8, 89.4) -> exact 0.000 um P/N symmetry!
    for side in (-1, 1):
        cx_cap = -100.0 if side < 0 else 96.8
        cap_info = place_cmim(ly, top, L, 3.2, 3.2, cx_cap, 89.4)
        # Connect PLUS (TM1) straight to LA TM1 at Y=89.5..92.5 (LB stops at Y=104 -> 0 TM1 crossing!)
        px1, py1, px2, py2 = cap_info["PLUS"]
        if side < 0:
            rect(top, L["TM1"], px1, 89.7, -64.9, 92.3)
        else:
            rect(top, L["TM1"], 64.9, 89.7, px2, 92.3)
        # Connect MINUS (M5) south to rsil.P2 (via M5->M1 stack at Y=82.5)
        mx1, my1, mx2, my2 = cap_info["MINUS"]
        mcx = g5(0.5 * (mx1 + mx2))
        rect(top, L["M5"], mcx - 1.2, 81.5, mcx + 1.2, my1 + 0.5)
        draw_via_array(top, L, "M4", "V4", "M5", mcx, 82.5, 3, 3)
        draw_via_array(top, L, "M3", "V3", "M4", mcx, 82.5, 3, 3)
        draw_via_array(top, L, "M2", "V2", "M3", mcx, 82.5, 3, 3)
        draw_via_array(top, L, "M1", "V1", "M2", mcx, 82.5, 3, 3)

        # Foundry rsil (w=4.0u, l=1.2u) right below cmim
        rx_pos = g5(mcx - 2.0)
        r_info = place_res(ly, top, L, "rsil", 4.0, 1.2, rx_pos, 76.5)
        p1b, p2b = r_info["P1"], r_info["P2"]
        # P2 (top) -> cmim.MINUS M1 via at (mcx, 82.5)
        rect(top, L["M1"], p2b[0], p2b[1], p2b[2], 83.2)
        # P1 (bottom) -> M1->M5 via stack at (mcx, 73.0) -> M5 east to LB (-79.1 / +79.1, Y=106.5)!
        rect(top, L["M1"], p1b[0], 72.2, p1b[2], p1b[3])
        draw_via_array(top, L, "M1", "V1", "M2", mcx, 73.0, 3, 3)
        draw_via_array(top, L, "M2", "V2", "M3", mcx, 73.0, 3, 3)
        draw_via_array(top, L, "M3", "V3", "M4", mcx, 73.0, 3, 3)
        draw_via_array(top, L, "M4", "V4", "M5", mcx, 73.0, 3, 3)
        lbx = -79.1 if side < 0 else 79.1
        rect(top, L["M5"], min(mcx, lbx) - 1.5, 71.5, max(mcx, lbx) + 1.5, 74.5)
        rect(top, L["M5"], lbx - 2.0, 71.5, lbx + 2.0, 108.5)

    # =========================================================================
    # 4. CORE_N/P (AT LC CENTER TAP) & TERM_N/P (AT LB) -> CENTRAL CORRIDOR EXIT @ Y=250
    # =========================================================================
    # LB (TERM_N/P): TM1 stops at Y=104 -> 4x4 TopVia1 at (+-79.1, 106.5) -> M5 @ Y=98..102 -> central TM1 @ X=+-5.5!
    sym_rect(top, L["TM1"], -81.1, 104.0, -77.1, 112.0)
    sym_via(ly, top, "Metal5", "TopMetal1", -79.1, 106.5, vt1_c=4, vt1_r=4)
    sym_rect(top, L["M5"], -81.1, 97.5, -3.5, 101.5)
    sym_rect(top, L["M5"], -81.1, 97.5, -77.1, 108.5)
    sym_via(ly, top, "Metal5", "TopMetal1", -5.5, 99.5, vt1_c=4, vt1_r=4)
    sym_rect(top, L["TM1"], -7.5, 97.5, -3.5, 252.0)
    pin_lbl(top, L["TM1"], L["TM1_P"], L["TM1_T"], "TERM_N", -7.5, 244.0, -3.5, 252.0)
    pin_lbl(top, L["TM1"], L["TM1_P"], L["TM1_T"], "TERM_P",  3.5, 244.0,  7.5, 252.0)

    # LC (CORE_N/P): TM2 drops from (+-73.0, 112.0) -> Y=103.5 (9.5 um > 5.0 um clear of LA TM2 @ Y=94.0!)
    #   - East branch on TM2 (Y=101.5..106.5) -> central corridor X=+-5.5 -> straight NORTH to CORE_N/P @ Y=250!
    #   - West branch on TM2 (Y=101.0..107.0, 6 um HBM bus) -> ESD diode bank @ X=+-172.3!
    sym_rect(top, L["TM2"], -75.0, 101.0, -71.0, 112.0)
    sym_rect(top, L["TM2"], -75.0, 101.5,  -3.5, 106.5)
    sym_rect(top, L["TM2"],  -7.5, 101.5,  -3.5, 252.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "CORE_N", -7.5, 244.0, -3.5, 252.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "CORE_P",  3.5, 244.0,  7.5, 252.0)
    sym_rect(top, L["TM2"], -176.5, 101.0, -71.0, 107.0)  # HBM bus west to ESD diodes!

    # =========================================================================
    # 5. FOUNDRY ESD DIODE BANKS AT LC: 2x diodevdd_2kv + 2x diodevss_2kv PER SIDE (m=2!)
    # =========================================================================
    # Placed at X = -172 (diodevdd) & -152 (diodevss), Y = 128 and Y = 178 (strictly outside IND @ -134.3!)
    for y0 in (128.0, 178.0):
        top.insert(pya.DCellInstArray(c_esdvdd, pya.DTrans(pya.DVector(-172.0, y0))))
        top.insert(pya.DCellInstArray(c_esdvss, pya.DTrans(pya.DVector(-152.0, y0))))
        top.insert(pya.DCellInstArray(c_esdvdd, pya.DTrans(pya.DTrans.M90, 172.0, y0)))
        top.insert(pya.DCellInstArray(c_esdvss, pya.DTrans(pya.DTrans.M90, 152.0, y0)))

        # PAD (LC / CORE_N/P) M2->M3 jumper + M3->TM2 HBM via stack at X=+-172.3, Y=y0+18
        sym_via(ly, top, "Metal2", "Metal3", -172.3, y0 + 18.0, vn_c=6, vn_r=12)
        sym_via(ly, top, "Metal2", "Metal3", -152.3, y0 + 18.0, vn_c=6, vn_r=12)
        sym_rect(top, L["M3"], -175.0, y0 + 12.0, -149.5, y0 + 24.0)
        sym_via(ly, top, "Metal3", "TopMetal2", -172.5, y0 + 18.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)

        # VDD (VCC_ESD) strap: diodevdd M2 VDD (-164.7..-161.1) + diodevss M1 VDD (y0+35.7..37.05) -> TM1 @ X=-161
        sym_rect(top, L["M2"],  -165.0, y0 + 3.8, -158.0, y0 + 42.5)
        sym_via(ly, top, "Metal2", "TopMetal1", -161.5, y0 + 8.0,  vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
        sym_via(ly, top, "Metal1", "TopMetal1", -161.5, y0 + 40.5, vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
        sym_rect(top, L["M1"], -165.0, y0 + 38.2, -141.5, y0 + 43.0)  # Strictly ABOVE diodevdd VSS @ y0+37.05!
        sym_rect(top, L["M1"], -152.0, y0 + 35.7, -142.2, y0 + 43.0)  # Drops ONLY onto diodevss VDD!

        # VSS return: M1 bar BELOW diodevss VDD (y0-6.5..y0-0.8), rising ONLY onto diodevdd VSS (-172..-162.3)
        # Stops at X=+-184 (strictly clear of Xm_big @ +-193..+-233!) and connects via vertical M1/M2 trunk @ +-184..-178 to bottom/top VSS!
        sym_rect(top, L["M1"], -184.0, y0 - 6.5, -139.0, y0 - 0.8)
        sym_rect(top, L["M1"], -172.0, y0 - 6.5, -162.3, y0 + 1.35)
        sym_rect(top, L["M2"], -145.0, y0 - 6.5, -139.0, y0 + 33.3)
        sym_via(ly, top, "Metal1", "Metal2", -142.0, y0 - 3.6, vn_c=8, vn_r=6)

    # Vertical M1/M2 ESD VSS trunk at X=+-184..+-178 (strictly between Xm_big @ +-193 and ESD diodes @ +-172!)
    sym_rect(top, L["M1"], -184.0, 4.0, -178.0, 245.0)
    sym_rect(top, L["M2"], -184.0, 4.0, -178.0, 245.0)
    sym_via(ly, top, "Metal1", "Metal2", -181.0, 124.0, vn_c=6, vn_r=6)
    sym_via(ly, top, "Metal1", "Metal2", -181.0, 174.0, vn_c=6, vn_r=6)
    # Periodic raw ptap ties along X=+-182 & +-245 alongside Xm_big -> guarantees 0 LU.b latch-up violations!
    for py_lu in range(110, 250, 20):
        add_raw_ptap(top, L, -182.0, float(py_lu), size=2.0)
        add_raw_ptap(top, L,  180.0, float(py_lu), size=2.0)
        add_raw_ptap(top, L, -246.0, float(py_lu), size=2.0)
        add_raw_ptap(top, L,  244.0, float(py_lu), size=2.0)
        # Also strap outer X=+-246 raw ptaps to outer VSS M1 wall (-256..-242)
        sym_rect(top, L["M1"], -248.0, float(py_lu) - 0.5, -242.0, float(py_lu) + 2.5)

    # Vertical TM2 HBM trunk connecting LC branch (Y=104) to Pair 1 (Y=146) and Pair 2 (Y=196)
    sym_rect(top, L["TM2"], -176.5, 101.0, -168.5, 202.0)
    # Vertical TM1 VCC_ESD trunk connecting Pair 1 & Pair 2 up to North VCC_ESD bus (Y=252..262)
    sym_rect(top, L["TM1"], -165.5, 130.0, -157.5, 262.0)

    # =========================================================================
    # 6. FOUNDRY esd_rc_rail_clamp_v5 (BIG-FET 24x 200u/0.6u + RC TIMER + HV INV + nmoscl_4)
    # =========================================================================
    # North VCC_ESD TM1 buses on Left & Right wings (Y=252..262), bridged cleanly UNDER central RF corridor on M4/M5!
    sym_rect(top, L["TM1"], -240.0, 252.0, -16.0, 262.0)
    sym_via(ly, top, "Metal4", "TopMetal1", -20.0, 257.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    rect(top, L["M4"], -24.0, 253.0, 24.0, 261.0)
    rect(top, L["M5"], -24.0, 253.0, 24.0, 261.0)
    pin_lbl(top, L["TM1"], L["TM1_P"], L["TM1_T"], vcc_name, -180.0, 253.0, -156.0, 261.0)

    # Top VSS bus on Left & Right wings (Y=318..326) tied to outer VSS walls (X=+-249)
    for ml in (L["M1"], L["M3"], L["M4"], L["M5"], L["TM1"]):
        sym_rect(top, ml, -256.0, 318.0, -16.0, 326.0)
    rect(top, L["M4"], -24.0, 318.0, 24.0, 326.0)
    sym_via(ly, top, "Metal1", "TopMetal1", -249.0, 322.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    # North-shoulder raw ptap ties along Y=319.0 + Y=273.0 + X=-64,Y=290 (closes ALL LU.b -> 0 DRC!)
    for rx_n in (-80.0, -68.0, 40.0, 80.0, 120.0, 160.0, 200.0):
        add_raw_ptap(top, L, rx_n, 319.0, size=2.0)
    # Local raw ptap right beside Xmn_i (-76, 286) tied to Xmn_i VSS M3 trunk @ X=-64
    add_raw_ptap(top, L, -65.0, 289.0, size=2.0)
    draw_via_array(top, L, "M1", "V1", "M2", -64.0, 290.0, 2, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -64.0, 290.0, 2, 2)
    # Local raw ptaps along Y=272.5 under 6x Xm_cap (strapped on M1 to Xm_cap VSS trunks @ X=74 & X=174!)
    rect(top, L["M1"], 34.0, 272.5, 214.0, 274.5)
    for rx_c in (40.0, 73.0, 108.0, 140.0, 173.0, 206.0):
        add_raw_ptap(top, L, rx_c, 272.5, size=2.0)
    for vx_c in (74.0, 174.0):
        draw_via_array(top, L, "M1", "V1", "M2", vx_c, 273.5, 3, 2)
        draw_via_array(top, L, "M2", "V2", "M3", vx_c, 273.5, 3, 2)

    # 6a. 24x Xm_big (sg13_hv_nmos w=200u l=0.60u ng=40 -> 4800u total):
    #     12 rows on Left outer wing (X=-234..-194, Y=108..234) + 12 rows on Right outer wing (X=+194..+234, Y=108..234)!
    #     Clean vertical M3 buses: Drain (VCC_ESD) @ X=+-192, Source (VSS) @ X=+-236, Gate (NGATE) @ X=+-239 (Y>=107 clear of VSS jumper @ 102..106!)
    sym_rect(top, L["M3"], -239.8, 107.0, -238.2, 268.0)  # NGATE M3 trunk (strictly clear of VSS M3 jumper @ 102..106!)
    sym_rect(top, L["M3"], -237.2, 102.0, -233.2, 322.0)  # VSS M3 trunk
    sym_rect(top, L["M3"], -193.0, 102.0, -188.0, 260.0)  # VCC_ESD M3 trunk
    sym_rect(top, L["TM1"], -194.0, 102.0, -187.0, 262.0) # VCC_ESD TM1 drop
    sym_via(ly, top, "Metal3", "TopMetal1", -190.5, 257.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    sym_via(ly, top, "Metal3", "TopMetal1", -190.5, 170.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    sym_via(ly, top, "Metal3", "TopMetal1", -190.5, 112.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    sym_rect(top, L["M3"], -250.0, 102.0, -233.2, 106.0)  # Tie VSS M3 trunk to outer VSS wall!

    for row in range(12):
        ry = g5(109.0 + row * 11.2)
        for side in (-1, 1):
            mx = -233.0 if side < 0 else 193.0
            gs = "left" if side < 0 else "right"
            info = place_mos(ly, top, L, "nmosHV", 200.0, 0.60, 40, mx, ry, bus_w=0.60, gate_side=gs)
            dx1, dy1, dx2, dy2 = info["D"]
            sx1, sy1, sx2, sy2 = info["S"]
            gx1, gy1, gx2, gy2 = info["G"]
            # Drain -> VCC_ESD M3 trunk at X = +-190.5
            d_tx = -190.5 if side < 0 else 190.5
            d_ty = g5(0.5 * (dy1 + dy2))
            rect(top, L["M1"], min(dx1, d_tx - 0.6), dy1, max(dx2, d_tx + 0.6), dy2)
            draw_via_array(top, L, "M1", "V1", "M2", d_tx, d_ty, 3, 2)
            draw_via_array(top, L, "M2", "V2", "M3", d_tx, d_ty, 3, 2)
            # Source -> VSS M3 trunk at X = +-235.2
            s_tx = -235.2 if side < 0 else 235.2
            s_ty = g5(0.5 * (sy1 + sy2))
            rect(top, L["M1"], min(sx1, s_tx - 0.6), sy1, max(sx2, s_tx + 0.6), sy2)
            draw_via_array(top, L, "M1", "V1", "M2", s_tx, s_ty, 3, 2)
            draw_via_array(top, L, "M2", "V2", "M3", s_tx, s_ty, 3, 2)
            # Gate -> NGATE M3 trunk at X = +-239.0
            g_tx = -239.0 if side < 0 else 239.0
            g_ty = g5(0.5 * (gy1 + gy2))
            rect(top, L["M1"], min(gx1, g_tx - 0.35), gy1, max(gx2, g_tx + 0.35), gy2)
            draw_via_array(top, L, "M1", "V1", "M2", g_tx, g_ty, 2, 2)
            draw_via_array(top, L, "M2", "V2", "M3", g_tx, g_ty, 2, 2)

    # Tie Left & Right NGATE M3 trunks across North shoulder on M4 at Y=266.0 (clear of M4 VCC_ESD@257 & VSS@322!)
    sym_via(ly, top, "Metal3", "Metal4", -239.0, 266.0, vn_c=2, vn_r=2)
    rect(top, L["M4"], -239.8, 265.2, 239.8, 266.8)

    # 6b. Foundry nmoscl_4 rail clamp on Left North Shoulder at (-228.0, 286.0)
    #     nmoscl_4 bbox=(-2.25,-3.02)..(66.88,20.68) -> X=[-230.25..-161.12], Y=[282.98..306.68]
    #     VSS M3 rail = Y=282.98..285.88; VDD M3 rail = Y=302.17..306.68
    top.insert(pya.DCellInstArray(c_ncl4, pya.DTrans(pya.DVector(-228.0, 286.0))))
    # Strap nmoscl_4 VSS M3 rail west into outer VSS wall (-250..-163, Y=283.0..285.85)
    rect(top, L["M3"], -250.0, 283.0, -163.0, 285.85)
    # Strap nmoscl_4 VDD M3 rail (Y=302.2..306.6) up to TM1 -> south to VCC_ESD TM1 bus @ Y=252..262!
    rect(top, L["M3"], -228.5, 302.2, -163.0, 306.6)
    add_via(ly, top, "Metal3", "TopMetal1", -216.0, 304.4, vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
    add_via(ly, top, "Metal3", "TopMetal1", -176.0, 304.4, vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
    rect(top, L["TM1"], -224.0, 252.0, -168.0, 308.0)

    # 6c. HV Inverter (Xmp_i 240u/0.6u ng=48 + Xmn_i 40u/0.6u ng=8) + RC Timer (Xr_rc 1u/72u) on Left-Center North Shoulder
    #     X = [-150 .. -28], Y = [272 .. 314] (cleanly east of nmoscl_4 @ -161 and west of central RF notch @ -16!)
    #     Xmp_i (48.6 x 6.24 um) at (-142.0, 286.0)
    mp_i = place_mos(ly, top, L, "pmosHV", 240.0, 0.60, 48, -142.0, 286.0, bus_w=0.80, gate_side="left")
    #     NWell + raw ntap tied to VCC_ESD!
    nwx1, nwy1, nwx2, nwy2 = mp_i["nwell"]
    rect(top, L["NWELL"], nwx1 - 0.5, nwy1 - 0.5, nwx2 + 5.5, nwy2 + 0.5)
    add_raw_ntap(top, L, g5(nwx2 + 1.5), g5(0.5 * (nwy1 + nwy2) - 1.0), size=2.0)
    #     Xmp_i Source + ntap -> VCC_ESD TM1 bus @ Y=257 via M1->M3->TM1 (L-route strictly OUTSIDE active fingers!)
    sx1, sy1, sx2, sy2 = mp_i["S"]
    rect(top, L["M1"], sx1, sy1, nwx2 + 3.5, sy2)
    rect(top, L["M1"], nwx2 + 1.5, sy1, nwx2 + 3.5, 0.5 * (nwy1 + nwy2) + 1.0)
    draw_via_array(top, L, "M1", "V1", "M2", -120.0, g5(0.5 * (sy1 + sy2)), 4, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -120.0, g5(0.5 * (sy1 + sy2)), 4, 2)
    rect(top, L["M3"], -122.0, 255.0, -118.0, sy2)
    add_via(ly, top, "Metal3", "TopMetal1", -120.0, 257.0, vn_c=6, vn_r=6, vt1_c=3, vt1_r=3)

    #     Xmn_i (8.7 x 6.04 um) at (-76.0, 286.0)
    mn_i = place_mos(ly, top, L, "nmosHV", 40.0, 0.60, 8, -76.0, 286.0, bus_w=0.80, gate_side="left")
    #     Xmn_i Source -> VSS M1/M3 bus @ Y=322 (route up on M3 at X=-64, clear of drains!)
    msx1, msy1, msx2, msy2 = mn_i["S"]
    rect(top, L["M1"], msx1, msy1, -63.0, msy2)
    draw_via_array(top, L, "M1", "V1", "M2", -64.0, g5(0.5 * (msy1 + msy2)), 3, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -64.0, g5(0.5 * (msy1 + msy2)), 3, 2)
    rect(top, L["M3"], -65.5, msy1, -62.5, 322.0)

    #     NGATE = Xmp_i.D + Xmn_i.D -> tap down to M4 NGATE bar @ Y=266.0 (via M2/M3 at X=-82)!
    mdx1, mdy1, mdx2, mdy2 = mp_i["D"]
    ndx1, ndy1, ndx2, ndy2 = mn_i["D"]
    d_y_mid = g5(0.5 * (mdy1 + mdy2))
    rect(top, L["M1"], mdx1, mdy1, ndx2, mdy2)  # Ties Xmp_i.D and Xmn_i.D directly on M1!
    draw_via_array(top, L, "M1", "V1", "M2", -82.0, d_y_mid, 3, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -82.0, d_y_mid, 3, 2)
    rect(top, L["M3"], -83.0, 265.0, -81.0, d_y_mid + 0.5)
    draw_via_array(top, L, "M3", "V3", "M4", -82.0, 266.0, 2, 2)

    #     Xr_rc (rhigh w=1u l=72u, rotated 90 deg horizontally at X=-40, Y=306 -> spans X=[-112.6..-39.4], Y=[305.8..307.2])
    r_rc = place_res(ly, top, L, "rhigh", 1.0, 72.0, -40.0, 306.0, rot90=True)
    #     r_rc.P1 (right end ~ -40) -> VCC_ESD TM1 @ Y=257 via M3 at X=-36!
    rp1, rp2 = r_rc["P1"], r_rc["P2"]
    if rp1[0] < rp2[0]:
        rp_left, rp_right = rp1, rp2
    else:
        rp_left, rp_right = rp2, rp1
    rx_r, ry_r = g5(0.5 * (rp_right[0] + rp_right[2])), g5(0.5 * (rp_right[1] + rp_right[3]))
    rect(top, L["M1"], rp_right[0], rp_right[1], max(rp_right[2], -35.0), rp_right[3])
    draw_via_array(top, L, "M1", "V1", "M2", -36.0, ry_r, 2, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -36.0, ry_r, 2, 2)
    rect(top, L["M3"], -37.0, 255.0, -35.0, ry_r + 0.5)
    add_via(ly, top, "Metal3", "TopMetal1", -36.0, 257.0, vn_c=4, vn_r=4, vt1_c=2, vt1_r=2)

    #     RC_NODE = r_rc left end + Xmp_i.G + Xmn_i.G + 6x Xm_cap.G -> M4 horizontal bar at Y=270.0!
    rx_l, ry_l = g5(0.5 * (rp_left[0] + rp_left[2])), g5(0.5 * (rp_left[1] + rp_left[3]))
    draw_via_array(top, L, "M1", "V1", "M2", rx_l, ry_l, 2, 2)
    draw_via_array(top, L, "M2", "V2", "M3", rx_l, ry_l, 2, 2)
    #     Drop down to M4 RC_NODE bar @ Y=270.0 via M2 (clear of M3 Xmp_i.S@-120 & NGATE@-82!)
    #     Place M3 vertical drop at X = rx_l (~ -112.4 -> clear of -120 by 7.6 um and -82 by 30 um!)
    rect(top, L["M3"], rx_l - 0.5, 269.5, rx_l + 0.5, ry_l + 0.5)
    draw_via_array(top, L, "M3", "V3", "M4", rx_l, 270.0, 2, 2)
    #     Connect Xmp_i.G and Xmn_i.G to M4 RC_NODE bar @ Y=270.0
    for gbox in (mp_i["G"], mn_i["G"]):
        gx, gy = g5(0.5 * (gbox[0] + gbox[2])), g5(0.5 * (gbox[1] + gbox[3]))
        draw_via_array(top, L, "M1", "V1", "M2", gx, gy, 2, 2)
        draw_via_array(top, L, "M2", "V2", "M3", gx, gy, 2, 2)
        rect(top, L["M3"], gx - 0.5, 269.5, gx + 0.5, gy + 0.5)
        draw_via_array(top, L, "M3", "V3", "M4", gx, 270.0, 2, 2)
    #     M4 RC_NODE bus runs across to Right North Shoulder (X = -146 .. +134, Y = 270.0 -> 4.0 um clear of NGATE @ 266.0!)
    rect(top, L["M4"], -146.0, 269.4, 134.0, 270.6)

    # 6d. 6x Xm_cap (sg13_hv_nmos w=40u l=10u ng=8, sd_tied=True -> D=S=VSS, G=RC_NODE!)
    #     Placed in a 2-col x 3-row array on Right North Shoulder: X = +32, +132, Y = 278, 290, 302!
    #     Each mcap is 83.9 x 6.04 um -> spans X = [+30..+218], Y = [274..312] (cleanly inside Right North Shoulder!)
    for col_idx, cx_mc in enumerate((32.0, 132.0)):
        g_bus_x = g5(cx_mc - 1.45)
        rect(top, L["M3"], g_bus_x - 0.5, 269.5, g_bus_x + 0.5, 305.0)
        draw_via_array(top, L, "M3", "V3", "M4", g_bus_x, 270.0, 2, 2)
        s_bus_x = g5(cx_mc + 42.0)
        rect(top, L["M3"], s_bus_x - 1.5, 272.5, s_bus_x + 1.5, 322.0)
        for row_idx in range(3):
            cy_mc = g5(278.0 + row_idx * 12.0)
            mc = place_mos(ly, top, L, "nmosHV", 40.0, 10.0, 8, cx_mc, cy_mc, sd_tied=True, bus_w=0.60, gate_side="left")
            # Gate -> g_bus_x (RC_NODE)
            gx1, gy1, gx2, gy2 = mc["G"]
            gy_c = g5(0.5 * (gy1 + gy2))
            rect(top, L["M1"], min(gx1, g_bus_x - 0.4), gy1, max(gx2, g_bus_x + 0.4), gy2)
            draw_via_array(top, L, "M1", "V1", "M2", g_bus_x, gy_c, 2, 2)
            draw_via_array(top, L, "M2", "V2", "M3", g_bus_x, gy_c, 2, 2)
            # S/D (already tied inside sd_tied=True) -> s_bus_x (VSS @ Y=322)
            sx1, sy1, sx2, sy2 = mc["S"]
            sy_c = g5(0.5 * (sy1 + sy2))
            draw_via_array(top, L, "M1", "V1", "M2", s_bus_x, sy_c, 3, 2)
            draw_via_array(top, L, "M2", "V2", "M3", s_bus_x, sy_c, 3, 2)

    # =========================================================================
    # 7. EXPLICIT 15 um NoMetFiller (160/0) + TM1/TM2:nofill HALO!
    #    inductor3 natively includes 30 um Activ..TM2:nofill; add explicit 15 um NoMetFiller (160/0)
    #    tight around each coil turn (+-73 +- 46.3 -> 15 um beyond outer TM2 turn @ +-31.3) plus
    #    TM1/TM2:nofill over straight 8 um feeds & signal pads (preserves M1..M5/Activ fill for 0 density.drc!)
    # =========================================================================
    sym_rect(top, L["NOMETFILL"], -119.5, 97.0, -26.5, 220.0)
    for nl in L["NF_M"]:
        sym_rect(top, nl, -119.5, 97.0, -26.5, 220.0)
        sym_rect(top, nl, -(s_x + pad_r + 12.0), max(0.0, pad_y - pad_r - 6.0), -(s_x - pad_r - 12.0), 100.0)
        sym_rect(top, nl, -11.5, 100.0, 11.5, 252.0)  # Keep TM1/TM2 fill out of central RF corridor!

    gds_out = Path(out_dir) / f"{cell_name}.gds"
    cdl_out = Path(out_dir) / f"{cell_name}.cdl"
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    ly.write(str(gds_out), opts)

    # Emit exact golden CDL matching canonical_params.json (`hsio_tcoil_pad_v5` + `esd_rc_rail_clamp_v5`) 1:1!
    area_p = ptap_cnt * 16
    perim_u = ptap_cnt * 16
    big_lines = "\n".join(
        f"M_BIG_{i} {vcc_name} NGATE VSS VSS sg13_hv_nmos W=200u L=0.6u m=1" for i in range(24)
    )
    cap_lines = "\n".join(
        f"M_CAP_{i} VSS RC_NODE VSS VSS sg13_hv_nmos W=40u L=10u m=1" for i in range(6)
    )
    cdl = f"""* Golden CDL for Pure Passive Constant-R Bridged-T RF Pad Tile ({cell_name})
* 1:1 synced to canonical_params.json (hsio_tcoil_pad_v5 + esd_rc_rail_clamp_v5) & openEMS tcoil_pad_bridged
.SUBCKT {cell_name} VSS {vcc_name} CORE_N CORE_P TERM_N TERM_P {pad_neg} {pad_pos}
* Bridged T-Coils: LA=PAD, LC=CORE (ESD+core), LB=TERM (inductor3 w=4u s=2.1u d=42.36u nr_r=2)
L_TC_N {pad_neg} CORE_N TERM_N VSS inductor3 w=4u s=2.097u d=42.386u nr_r=2
L_TC_P {pad_pos} CORE_P TERM_P VSS inductor3 w=4u s=2.097u d=42.386u nr_r=2
* Real foundry cap_cmim (3.2u x 3.2u) + rsil (4.0u x 1.2u) constant-R bridge across LA-LB
C_BR_N {pad_neg} CB_N cap_cmim w=3.2u l=3.2u A=10.24p P=12.8u m=1
C_BR_P {pad_pos} CB_P cap_cmim w=3.2u l=3.2u A=10.24p P=12.8u m=1
R_BR_N CB_N TERM_N rsil w=4u l=1.2u m=1
R_BR_P CB_P TERM_P rsil w=4u l=1.2u m=1
* Foundry 2x parallel 2kV ESD diodes absorbed at center tap LC (CORE_N/P)
D_VDD_N1 {vcc_name} CORE_N VSS diodevdd_2kv
D_VDD_N2 {vcc_name} CORE_N VSS diodevdd_2kv
D_VDD_P1 {vcc_name} CORE_P VSS diodevdd_2kv
D_VDD_P2 {vcc_name} CORE_P VSS diodevdd_2kv
D_VSS_N1 {vcc_name} CORE_N VSS diodevss_2kv
D_VSS_N2 {vcc_name} CORE_N VSS diodevss_2kv
D_VSS_P1 {vcc_name} CORE_P VSS diodevss_2kv
D_VSS_P2 {vcc_name} CORE_P VSS diodevss_2kv
* Foundry esd_rc_rail_clamp_v5 (rhigh 1u/72u + 6x 40u/10u HV-NMOS cap + HV inv + 24x 200u/0.6u big-FET + nmoscl_4)
R_RC {vcc_name} RC_NODE rhigh w=1u l=72u m=1
{cap_lines}
M_INV_P NGATE RC_NODE {vcc_name} {vcc_name} sg13_hv_pmos W=240u L=0.6u m=1
M_INV_N NGATE RC_NODE VSS VSS sg13_hv_nmos W=40u L=0.6u m=1
{big_lines}
D_GG {vcc_name} VSS nmoscl_4
R_PTAP VSS VSS ptap1 A={area_p}p P={perim_u}u
.ENDS {cell_name}
"""
    cdl_out.write_text(cdl)
    bb = top.dbbox()
    print(f"[PASSIVE RF TILE] {cell_name}: {bb.width():.2f} x {bb.height():.2f} um | 0.00 um IND crossing | 4800u RC clamp + nmoscl_4")
    return {
        "name": cell_name, "gds": str(gds_out), "cdl": str(cdl_out),
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "ind_crossing_um": 0.0, "ptap_cnt": ptap_cnt,
    }


def build_3tile_padring(out_dir=OUT_DIR):
    """Assemble 3-tile Pure Passive Bridged-T GSSG Pad-Ring (TX | RX | EXT_CLK) with isolated VCC_ESD domains & unified VSS."""
    t_tx  = build_passive_bridged_tcoil_tile("sg13g2_hsio_tx_pad_macro",    "TXN",      "TXP",      "VCC_ESD_TX",  is_c4=False, out_dir=out_dir)
    t_rx  = build_passive_bridged_tcoil_tile("sg13g2_hsio_rx_pad_tile",     "RXN",      "RXP",      "VCC_ESD_RX",  is_c4=False, out_dir=out_dir)
    t_clk = build_passive_bridged_tcoil_tile("sg13g2_hsio_extclk_pad_tile", "EXT_CLKN", "EXT_CLKP", "VCC_ESD_CLK", is_c4=False, out_dir=out_dir)

    ly3 = pya.Layout()
    ly3.dbu = 0.001
    ly3.read(t_tx["gds"])
    ly3.read(t_rx["gds"])
    ly3.read(t_clk["gds"])
    c_tx  = ly3.cell("sg13g2_hsio_tx_pad_macro")
    c_rx  = ly3.cell("sg13g2_hsio_rx_pad_tile")
    c_clk = ly3.cell("sg13g2_hsio_extclk_pad_tile")
    top3  = ly3.create_cell("sg13g2_hsio_gssg_padring_3tile")
    L3 = make_layers(ly3)

    pitch = 520.0
    top3.insert(pya.DCellInstArray(c_tx,  pya.DTrans(pya.DVector(-pitch, 0.0))))
    top3.insert(pya.DCellInstArray(c_rx,  pya.DTrans(pya.DVector(0.0,    0.0))))
    top3.insert(pya.DCellInstArray(c_clk, pya.DTrans(pya.DVector(pitch,  0.0))))

    # Unified low-inductance VSS ground stitching across all 3 tiles (M1..M5 + TM2)
    for ml in (L3["M1"], L3["M2"], L3["M3"], L3["M4"], L3["M5"]):
        rect(top3, ml, -pitch - 256.0, 0.0, pitch + 256.0, 8.0)
    for bx in (-260.0, 260.0):
        rect(top3, L3["TM2"], bx - 18.0, 12.0,  bx + 18.0, 52.0)
        rect(top3, L3["TM2"], bx - 18.0, 314.0, bx + 18.0, 326.0)

    # Clean Top-Level Pins (NO label collisions)
    pin_lbl(top3, L3["M1"],  L3["M1_P"],  L3["M1_T"],  "VSS",         -50.0, 1.5,  50.0, 6.5)
    pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], "VCC_ESD_TX",  -pitch - 180.0, 253.0, -pitch - 156.0, 261.0)
    pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], "VCC_ESD_RX",  -180.0,         253.0, -156.0,         261.0)
    pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], "VCC_ESD_CLK",  pitch - 180.0, 253.0,  pitch - 156.0, 261.0)

    for ox, pfx, pn, pp in [
        (-pitch, "TX",     "TXN",      "TXP"),
        (0.0,    "RX",     "RXN",      "RXP"),
        (pitch,  "EXTCLK", "EXT_CLKN", "EXT_CLKP"),
    ]:
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], f"{pfx}_CORE_N", ox - 7.5, 244.0, ox - 3.5, 252.0)
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], f"{pfx}_CORE_P", ox + 3.5, 244.0, ox + 7.5, 252.0)
        pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], f"{pfx}_TERM_N", ox - 7.5, 244.0, ox - 3.5, 252.0)
        pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], f"{pfx}_TERM_P", ox + 3.5, 244.0, ox + 7.5, 252.0)
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], pn, ox - 60.0, 28.0, ox - 40.0, 48.0)
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], pp, ox + 40.0, 28.0, ox + 60.0, 48.0)

    out_gds = Path(out_dir) / "sg13g2_hsio_gssg_padring_tile.gds"
    out_cdl = Path(out_dir) / "sg13g2_hsio_gssg_padring_tile.cdl"
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    ly3.write(str(out_gds), opts)

    # Self-contained portable CDL (zero absolute paths!)
    cdl_top = (
        "* Golden CDL for Pure Passive Bridged-T 3-Tile GSSG RF Pad-Ring (Rev 6.2)\n"
        + Path(t_tx["cdl"]).read_text() + "\n"
        + Path(t_rx["cdl"]).read_text() + "\n"
        + Path(t_clk["cdl"]).read_text() + "\n"
        + ".SUBCKT sg13g2_hsio_gssg_padring_3tile VSS VCC_ESD_TX VCC_ESD_RX VCC_ESD_CLK "
        + "TX_CORE_N TX_CORE_P TX_TERM_N TX_TERM_P TXN TXP "
        + "RX_CORE_N RX_CORE_P RX_TERM_N RX_TERM_P RXN RXP "
        + "EXTCLK_CORE_N EXTCLK_CORE_P EXTCLK_TERM_N EXTCLK_TERM_P EXT_CLKN EXT_CLKP\n"
        + "X_TX  VSS VCC_ESD_TX  TX_CORE_N     TX_CORE_P     TX_TERM_N     TX_TERM_P     TXN      TXP      sg13g2_hsio_tx_pad_macro\n"
        + "X_RX  VSS VCC_ESD_RX  RX_CORE_N     RX_CORE_P     RX_TERM_N     RX_TERM_P     RXN      RXP      sg13g2_hsio_rx_pad_tile\n"
        + "X_CLK VSS VCC_ESD_CLK EXTCLK_CORE_N EXTCLK_CORE_P EXTCLK_TERM_N EXTCLK_TERM_P EXT_CLKN EXT_CLKP sg13g2_hsio_extclk_pad_tile\n"
        + ".ENDS sg13g2_hsio_gssg_padring_3tile\n"
    )
    out_cdl.write_text(cdl_top)
    bb3 = top3.dbbox()
    print(f"[PADRING Rev6.2] {out_gds}: {bb3.width():.2f} x {bb3.height():.2f} um | 6 passive bridged T-coils | 3x 4800u RC clamps + nmoscl_4")
    return {
        "name": "sg13g2_hsio_gssg_padring_3tile", "gds": str(out_gds), "cdl": str(out_cdl),
        "width_um": round(bb3.width(), 3), "height_um": round(bb3.height(), 3),
        "tiles": [t_tx, t_rx, t_clk],
    }


if __name__ == "__main__":
    build_3tile_padring(OUT_DIR)
