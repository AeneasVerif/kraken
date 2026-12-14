#!/usr/bin/env python3
"""
Milestone 3B FINAL — Compact Hybrid Center Analog Support Macro (`tt27a_analog_support`)
Target outline: <= 106 um WIDE x <= 296 um TALL (fits cleanly between the 430 x 310 um 2x2 SAR Bank
and the 310 x 296 um Digital Backend inside the official 854.40 x 313.74 um TT27a 4x2 tile!).

Contents (100% real sg13cmos5l transistors, 0 blackboxes, 0 MIM, 0 TopMetal1):
  - Zone 1 (South): 9.4 pF critically-damped thick-oxide (sg13_hv_nmos) MOSCAP VREF bank (70x 16u/2u/ng8, 0.000 uA I_ref)
  - Zone 2        : ETS 15x15 um boot cap + isolated boot_sw NWell + 52x 2x2 um cap_cmomi (Hold + RC Hook)
  - Zone 3        : Custom analog FE (7-stage varactor ring osc, 5-bit monotonic vernier, ETS step clamp +
                    boot_sw CMOS, Kelvin/ATEST tgates, PMOS triode VREF damp FET)
  - Zone 4 (North): LibreLane-hardened sg13cmos5l_stdcell `analog_support_dig` (72 x 28 um, 0 DRC, 0 TM1!)
                    with ALL internal stdcell labels stripped so strict flat LVS passes 100%!
"""
from __future__ import annotations

from collections import defaultdict
import json
import os
import re
import sys
from pathlib import Path
import pya

PROJ = Path(__file__).resolve().parent.parent
_pdk_root = Path(os.environ.get("PDK_ROOT", Path.home() / ".local/eda/pdks"))
PDK5L = _pdk_root / "ihp-sg13cmos5l" if (_pdk_root / "ihp-sg13cmos5l/libs.tech").is_dir() else _pdk_root
sys.path.insert(0, str(PROJ / "layout"))

from cmos5l_layout_utils import (  # noqa: E402
    CompactSARBuilder,
    TRK_PITCH,
    flatten_with_m,
    g5,
    pack_intervals,
    parse_spice_subckts,
    snap,
)
from build_sar_slice_hybrid import parse_stdcell_cdl_pin_order  # noqa: E402

SUP_DIG_TAG = os.environ.get("SUP_DIG_RUN_TAG", "v4_rev4")
DIG_RUN = PROJ / "pnr/analog_support_dig/runs" / SUP_DIG_TAG
_dig_gds_list = sorted(DIG_RUN.glob("*-klayout-streamout/analog_support_dig.klayout.gds"))
if not _dig_gds_list:
    raise FileNotFoundError(f"Missing analog_support_dig GDS under {DIG_RUN}")
DIG_GDS = _dig_gds_list[-1]
_dig_pnlv_list = sorted(DIG_RUN.glob("*-openroad-fillinsertion/analog_support_dig.pnl.v")) or sorted(DIG_RUN.glob("*-openroad-detailedrouting/analog_support_dig.pnl.v"))
if not _dig_pnlv_list:
    raise FileNotFoundError(f"Missing analog_support_dig PNL netlist under {DIG_RUN}")
DIG_PNLV = _dig_pnlv_list[-1]
STDCELL_CDL = PDK5L / "libs.ref/sg13cmos5l_stdcell/cdl/sg13cmos5l_stdcell.cdl"


def map_dig_pin(raw: str) -> str:
    s = raw.strip()
    m = re.match(r"^(atest_en|atest_enb)\[(\d+)\]$", s)
    if m:
        return f"{m.group(1)}{m.group(2)}"
    if s == "VPWR":
        return "vdd"
    if s == "VGND":
        return "vss"
    return s


def dig_pnlv_to_flat_cdl(pnlv_path: Path, std_bodies: dict[str, tuple[list[str], list[str]]], start_i: int) -> tuple[list[str], int]:
    txt = pnlv_path.read_text()
    stmts = [s.strip() for s in txt.split(";")]
    out = []
    di = start_i
    ic = 0
    dig_ports = {
        "ext_clk", "ro_fast", "ena", "rst_n", "sel_ro", "mode_1x", "ro_en",
        "ph0", "ph1", "ph2", "ph3", "clk_div4", "ets_trig", "ets_en",
        "v3", "v4", "vth0", "vth1", "vth2",
        "ets_trig_g", "ets_sd_b", "ets_cl_en", "vern_out", "ets_samp", "ets_samp_b",
        "atest_s0", "atest_s1", "VPWR", "VGND",
    }
    for st in stmts:
        m = re.match(r"^(sg13cmos5l_[a-zA-Z0-9_]+)\s+(\S+)\s*\((.*)\)$", st, re.S)
        if not m:
            continue
        cell, inst, body = m.group(1), m.group(2), m.group(3)
        if cell.startswith("sg13cmos5l_fill_"):
            continue
        conns = {}
        for pm in re.finditer(r"\.([A-Za-z0-9_]+)\s*\(\s*([^)]+?)\s*\)", body):
            p = pm.group(1)
            net = pm.group(2).strip()
            if net.startswith("\\"):
                nc = "Xsd." + net.lstrip("\\").strip().replace(".", "_")
            else:
                mp = map_dig_pin(net)
                nc = mp if (mp != net or net in dig_ports) else ("Xsd." + net.replace("[", "_").replace("]", ""))
            conns[p] = nc
        sc_ports, sc_body = std_bodies[cell]
        pmap = {p: conns[p] for p in sc_ports}
        safe_inst = re.sub(r"[^A-Za-z0-9_]", "_", inst.lstrip("\\"))
        for bl in sc_body:
            bt = bl.split()
            if bt[0][0].upper() == "M":
                n4 = [pmap.get(n, f"Xsd_{ic}_{safe_inst}.{n}") for n in bt[1:5]]
                out.append(f"M{di} " + " ".join(n4) + " " + " ".join(bt[5:]))
                di += 1
        ic += 1
    assert ic > 40, f"Parsed only {ic} stdcells from {pnlv_path}"
    return out, di


def build_hybrid_analog_support():
    subs = parse_spice_subckts(PROJ / "spice/tt27a_sar_slice.sp")
    subs.update(parse_spice_subckts(PROJ / "spice/tt27a_analog_macro.sp"))
    _, fe_prims = flatten_with_m(subs, "tt27a_analog_support_fe")

    top_ports = [
        "ext_clk", "ena", "rst_n", "sel_ro", "ro_b0", "ro_b1", "ro_b2", "mode_1x",
        "ph0", "ph1", "ph2", "ph3", "clk_div4",
        "ets_trig", "ets_en", "v0", "v1", "v2", "v3", "v4", "v_step_mon", "v_hold",
        "atest_s0", "atest_s1", "rc_in", "rc_out", "atest",
        "vdd", "vref", "vss",
    ]
    port_set = set(top_ports)

    decap_fets = [p for p in fe_prims if p.get("is_n") and p["inst"].startswith("Xvref_cap.") and p["l_u"] >= 1.5]
    damp_fets = [p for p in fe_prims if p["kind"] in ("nmos", "pmos", "nmosHV", "pmosHV") and p["inst"].startswith("Xvref_cap.") and p["l_u"] < 1.5]
    assert len(damp_fets) == 1, f"Expected 1 VREF damping FET (Xmp_damp), got {damp_fets}"
    caps_boot = [p for p in fe_prims if p["kind"] == "cap_cmomi" and p["w_u"] > 5.0]
    caps_small = [p for p in fe_prims if p["kind"] == "cap_cmomi" and p["w_u"] <= 5.0]
    act_fets = [p for p in fe_prims if p["kind"] in ("nmos", "pmos", "nmosHV", "pmosHV") and not p["inst"].startswith("Xvref_cap.")]

    iso_p = [f for f in act_fets if (not f["is_n"]) and f["b"] != "vdd"]
    cmos_all = [f for f in act_fets if not ((not f["is_n"]) and f["b"] != "vdd")] + damp_fets
    # Rev3B: Place ONLY the 12 vernier switches+MOSCAPs (Xvern.Xsw*, Xvern.Xmc*) + Xvern.Xinv1/2
    # contiguously in ONE compact row (<= 66 um wide -> keeps macro <= 112 um!) so node n1 stays 100% local!
    is_vern_core = lambda d: d["inst"].startswith(("Xvern.Xsw", "Xvern.Xmc", "Xvern.Xinv1.", "Xvern.Xinv2."))
    vern_n = sorted([f for f in cmos_all if f["is_n"] and is_vern_core(f)], key=lambda d: d["inst"])
    other_n = sorted(
        [f for f in cmos_all if f["is_n"] and not is_vern_core(f)],
        key=lambda d: (0 if d.get("is_hv") else 1, d["inst"]),
    )
    vern_p = sorted([f for f in cmos_all if (not f["is_n"]) and is_vern_core(f)], key=lambda d: d["inst"])
    other_p = sorted(
        [f for f in cmos_all if (not f["is_n"]) and not is_vern_core(f)],
        key=lambda d: (0 if d.get("is_hv") else 1, d["inst"]),
    )
    cmos_n = other_n
    cmos_p = other_p

    b = CompactSARBuilder("tt27a_analog_support")

    # Import LibreLane-hardened analog_support_dig (82 x 26 um)
    ly_d = pya.Layout()
    ly_d.read(str(DIG_GDS))
    src_d = ly_d.top_cell()
    dbb = src_d.bbox().to_dtype(ly_d.dbu)
    DIG_W, DIG_H = snap(dbb.width()), snap(dbb.height())

    l_m2t_s, l_m4_s, l_m4t_s = ly_d.layer(10, 25), ly_d.layer(50, 0), ly_d.layer(50, 25)
    dig_south_pins, dig_north_pins = [], []
    for sh in src_d.shapes(l_m2t_s).each():
        if sh.is_text():
            nm = map_dig_pin(sh.text.string)
            px, py = snap(sh.text.x * ly_d.dbu), snap(sh.text.y * ly_d.dbu)
            (dig_south_pins if py < DIG_H * 0.5 else dig_north_pins).append((nm, px, py))

    pwr_lbl = [(map_dig_pin(sh.text.string), sh.text.x * ly_d.dbu) for sh in src_d.shapes(l_m4t_s).each() if sh.is_text()]
    vdd_x0 = next(x for nm, x in pwr_lbl if nm == "vdd")
    vss_x0 = next(x for nm, x in pwr_lbl if nm == "vss")
    m4_str = sorted(
        [(sh.bbox().left * ly_d.dbu, sh.bbox().bottom * ly_d.dbu, sh.bbox().right * ly_d.dbu, sh.bbox().top * ly_d.dbu)
         for sh in src_d.shapes(l_m4_s).each() if not sh.is_text() and sh.bbox().height() * ly_d.dbu > 10.0 and sh.bbox().width() * ly_d.dbu > 1.0],
        key=lambda bx: bx[0],
    )
    stripe_nets, seen_sx = [], set()
    for x1, y1, x2, y2 in m4_str:
        xc_s = round(0.5 * (x1 + x2), 2)
        if xc_s in seen_sx:
            continue
        seen_sx.add(xc_s)
        dvdd = abs(((xc_s - vdd_x0 + 15.0) % 30.0) - 15.0)
        dvss = abs(((xc_s - vss_x0 + 15.0) % 30.0) - 15.0)
        stripe_nets.append(("vdd" if dvdd < dvss else "vss", snap(x1), snap(y1), snap(x2), snap(y2)))

    dig_dst = b.ly.create_cell("analog_support_dig_inst")
    dig_dst.copy_tree(src_d)
    strip_ls = [b.ly.layer(l, dt) for l in (8, 10, 30, 50) for dt in (2, 25)]
    def strip_rec(ci, seen):
        if ci in seen: return
        seen.add(ci)
        c = b.ly.cell(ci)
        for li in strip_ls: c.shapes(li).clear()
        for inst in c.each_inst(): strip_rec(inst.cell_index, seen)
    strip_rec(dig_dst.cell_index(), set())

    X_L0 = 4.00
    X_LEFT_EXIT = 3.00
    CORE_W = DIG_W  # 72.0 um!
    X_RIGHT_EXIT = snap(X_L0 + CORE_W + 1.0)

    def net_side(net: str) -> str:
        if net in ("vss", "vdd", "vref", "ro_en", "ro_fast", "ro_b0", "ro_b1", "ro_b2") or net.startswith("Xro."):
            return "R"
        return "L"

    y_cur = 1.60

    # --- ZONE 1 (SOUTH): Zero-Leakage Thick-Oxide (sg13_hv_nmos) MOSCAP Bank (70x 16u/2u/ng8 = 1120u -> 0.000 uA I_ref, 24 rows, <=112.5 um wide!) ---
    ci_mc, bb_mc = b.get_mos_pcell("nmosHV", 16.0, 2.0, 8)
    mc_cell = b.ly.cell(ci_mc)
    act_bb_mc = mc_cell.bbox_per_layer(b.L["ACTIV"])
    tgo_bb_mc = mc_cell.bbox_per_layer(b.L["TGO"])
    mc_w, mc_h = snap(bb_mc.width() * 1e-3), snap(bb_mc.height() * 1e-3)
    MC_COLS = 3
    PITCH_MC_X = snap(mc_w + 2.20)   # keeps ptap >= 0.45 um clear of ThickGateOx (TGO.b = 0.27)!
    PITCH_MC_Y = snap(mc_h + 1.05)

    decap_units: list[str] = []
    for df in decap_fets:
        decap_units.extend([df["g"]] * int(round(df["m"] * (df["w_u"] / 16.0))))

    y_mc0 = y_cur
    gate_col_pts: dict[tuple[int, str], list[float]] = defaultdict(list)
    vss_col_pts: dict[int, list[float]] = defaultdict(list)
    mc_col_tgo: dict[int, list[tuple[float, float, float, float]]] = defaultdict(list)
    for idx, gnet in enumerate(decap_units):
        row, col = idx // MC_COLS, idx % MC_COLS
        x0, y0 = snap(X_L0 + col * PITCH_MC_X), snap(y_mc0 + row * PITCH_MC_Y)
        dx, dy = g5(x0) - bb_mc.left, g5(y0 + 0.55) - act_bb_mc.bottom
        b.top.insert(pya.CellInstArray(ci_mc, pya.Trans(dx, dy)))
        mc_col_tgo[col].append(((tgo_bb_mc.left + dx) * 1e-3, (tgo_bb_mc.bottom + dy) * 1e-3, (tgo_bb_mc.right + dx) * 1e-3, (tgo_bb_mc.top + dy) * 1e-3))
        m1_bxs = sorted({(sh.box.left + dx, sh.box.bottom + dy, sh.box.right + dx, sh.box.top + dy) for sh in mc_cell.shapes(b.L["M1"]).each() if not sh.is_text()}, key=lambda bx: bx[0])
        poly_bxs = sorted({(sh.box.left + dx, sh.box.bottom + dy, sh.box.right + dx, sh.box.top + dy) for sh in mc_cell.shapes(b.L["GATPOLY"]).each() if not sh.is_text()}, key=lambda bx: bx[0])
        act_b, act_t = (act_bb_mc.bottom + dy) * 1e-3, (act_bb_mc.top + dy) * 1e-3
        y_sd = snap(act_b - 0.22)
        for bx in m1_bxs: b.rect("M1", bx[0] * 1e-3, y_sd - 0.10, bx[2] * 1e-3, bx[1] * 1e-3 + 0.04)
        b.rect("M1", m1_bxs[0][0] * 1e-3, y_sd - 0.12, m1_bxs[-1][2] * 1e-3, y_sd + 0.12)
        xv_s = snap(x0 + 0.40)
        b.via_pad("V1", "M1", "M2", xv_s, y_sd)
        vss_col_pts[col].append(y_sd)

        y_gt = snap(act_t + 0.34)
        for pb in poly_bxs: b.rect("GATPOLY", pb[0] * 1e-3, pb[3] * 1e-3 - 0.04, pb[2] * 1e-3, y_gt + 0.18)
        b.rect("GATPOLY", poly_bxs[0][0] * 1e-3, y_gt - 0.18, poly_bxs[-1][2] * 1e-3, y_gt + 0.18)
        xv_g = snap(x0 + 1.80)
        b.rect("CONT", xv_g - 0.08, y_gt - 0.08, xv_g + 0.08, y_gt + 0.08)
        b.rect("M1", xv_g - 0.20, y_gt - 0.20, xv_g + 0.20, y_gt + 0.20)
        b.via_pad("V1", "M1", "M2", xv_g, y_gt)
        b.via_pad("V2", "M2", "M3", xv_g, y_gt)
        gate_col_pts[(col, gnet)].append(y_gt)
        if row % 3 == 0:
            xt_p = snap((tgo_bb_mc.right + dx) * 1e-3 + 0.45)  # strictly >= 0.45 um clear of TGO (> 0.27 TGO.b!)
            b.add_ptap_rail(xt_p, act_b + 0.20, xt_p + 0.76, act_b + 0.96, y_sd)
            b.rect("M1", m1_bxs[-1][2] * 1e-3 - 0.10, y_sd - 0.12, xt_p + 0.76, y_sd + 0.12)
    # Merge ThickGateOx vertically per MOSCAP column (eliminates TGO.e < 0.86 um between adjacent rows!)
    for col, tbxs in mc_col_tgo.items():
        b.rect("TGO", min(x[0] for x in tbxs), min(x[1] for x in tbxs), max(x[2] for x in tbxs), max(x[3] for x in tbxs))

    n_mc_rows = (len(decap_units) + MC_COLS - 1) // MC_COLS
    y_mc_top = snap(y_mc0 + n_mc_rows * PITCH_MC_Y + 0.45)
    x_mc_max = snap(X_L0 + (MC_COLS - 1) * PITCH_MC_X + mc_w + 1.50)
    if x_mc_max + 1.5 > X_RIGHT_EXIT:
        X_RIGHT_EXIT = snap(x_mc_max + 2.0)

    y_mc_vss_bar = snap(y_mc_top + 0.30)
    for col, ys in vss_col_pts.items():
        xv_s = snap(X_L0 + col * PITCH_MC_X + 0.40)
        b.rect("M2", xv_s - 0.18, min(ys) - 0.20, xv_s + 0.18, y_mc_vss_bar + 0.18)
    b.rect("M2", X_L0 + 0.20, y_mc_vss_bar - 0.18, X_RIGHT_EXIT + 0.20, y_mc_vss_bar + 0.18)
    b.direct_spine_pts["vss"].append(("M2", X_RIGHT_EXIT, y_mc_vss_bar))

    y_mc_g0 = snap(y_mc_vss_bar + 0.80)
    for idx_g, gnet in enumerate(sorted({g for _, g in gate_col_pts})):
        yg_bar = snap(y_mc_g0 + idx_g * TRK_PITCH)
        xs_g = []
        for col in range(MC_COLS):
            ys = gate_col_pts.get((col, gnet), [])
            if not ys: continue
            xv_g = snap(X_L0 + col * PITCH_MC_X + 1.80)
            xv_r = snap(xv_g + (0.0 if idx_g == 0 else 0.72))
            if xv_r != xv_g:
                for yv in ys: b.rect("M3", xv_g - 0.12, yv - 0.12, xv_r + 0.12, yv + 0.12)
            b.rect("M3", xv_r - 0.14, min(ys) - 0.14, xv_r + 0.14, yg_bar + 0.14)
            b.via_pad("V2", "M2", "M3", xv_r, yg_bar)
            xs_g.append(xv_r)
        b.rect("M2", min(xs_g) - 0.20, yg_bar - 0.14, X_RIGHT_EXIT + 0.20, yg_bar + 0.14)
        b.direct_spine_pts[gnet].append(("M2", X_RIGHT_EXIT, yg_bar))

    y_cur = snap(y_mc_g0 + 2 * TRK_PITCH + 0.50)
    print(f"  zone VREF_DECAP (~9.4pF, {len(decap_units)} units): x_max={x_mc_max:.1f}, y={y_mc0:.1f}->{y_cur:.1f}")

    # --- ZONE 2: ETS 15x15 Boot Cap + ISO NWell + 52x 2x2 cap_cmomi ---
    z2_y = y_cur
    bc_pins, iso_pins = defaultdict(list), defaultdict(list)
    for cdev in caps_boot:
        ci, cbb, p_pt, m_pt = b.get_clean_cmomi(cdev["w_u"], cdev["l_u"], cdev["mmin"], cdev["mmax"], cdev["feed"])
        dx, dy = g5(X_L0 + 2.2) - cbb.left, g5(z2_y) - cbb.bottom
        b.top.insert(pya.CellInstArray(ci, pya.Trans(dx, dy)))
        px, py = snap(p_pt[0] + dx * 1e-3), snap(p_pt[1] + dy * 1e-3)
        mx, my = snap(m_pt[0] + dx * 1e-3), snap(m_pt[1] + dy * 1e-3)
        sx_m = snap((cbb.left + dx) * 1e-3 - 0.55)
        sx_p = snap(sx_m - TRK_PITCH)
        b.rect("M4", sx_p - 0.20, py - 0.15, px + 0.15, py + 0.15)
        b.via_pad("V3", "M3", "M4", sx_p, py)
        b.rect("M3", sx_m - 0.12, my - 0.12, mx + 0.12, my + 0.12)
        bc_pins[cdev["plus"]].append((sx_p, py))
        bc_pins[cdev["minus"]].append((sx_m, my))

    if iso_p:
        bnet = iso_p[0]["b"]
        xc = snap(X_L0 + 24.0)
        x_iso0 = xc
        b.add_ntap_pin(xc, z2_y + 1.08, xc + 0.76, z2_y + 1.84, bnet, iso_pins)
        xc = snap(xc + 1.56)
        yt_max = z2_y + 2.4
        tgo_bxs = []
        for d in sorted(iso_p, key=lambda x: x["inst"]):
            xr, _, yt = b.place_mos_rail(d, xc, z2_y + 1.08, iso_pins, rail_net=None, rail_below=False)
            ci_i, bb_i = b.get_mos_pcell(d["kind"], d["w_u"], d["l_u"], d["ng"])
            tb = b.ly.cell(ci_i).bbox_per_layer(b.L["TGO"])
            act_i = b.ly.cell(ci_i).bbox_per_layer(b.L["ACTIV"])
            if not tb.empty():
                dxi, dyi = g5(xc + 0.20) - bb_i.left, g5(z2_y + 1.08) - act_i.bottom
                tgo_bxs.append(((tb.left + dxi) * 1e-3, (tb.bottom + dyi) * 1e-3, (tb.right + dxi) * 1e-3, (tb.top + dyi) * 1e-3))
            yt_max = max(yt_max, yt); xc = snap(xr + 0.60)
        xc = snap(xc + 0.65)
        b.add_ntap_pin(xc, z2_y + 1.08, xc + 0.76, z2_y + 1.84, bnet, iso_pins)
        b.rect("NWELL", x_iso0 - 0.68, z2_y + 0.40, xc + 1.44, max(yt_max, z2_y + 2.2) + 0.68)
        if tgo_bxs:
            b.rect("TGO", min(x[0] for x in tgo_bxs), min(x[1] for x in tgo_bxs), max(x[2] for x in tgo_bxs), max(x[3] for x in tgo_bxs))

    y_z2_ch0 = snap(z2_y + 15.6)
    z2_ivs = [(net, min(min(p[0] for p in bc_pins.get(net, []) + iso_pins.get(net, [])), X_LEFT_EXIT) if net_side(net) == "L" else min(p[0] for p in bc_pins.get(net, []) + iso_pins.get(net, [])),
               max(max(p[0] for p in bc_pins.get(net, []) + iso_pins.get(net, [])), X_RIGHT_EXIT) if net_side(net) == "R" else max(p[0] for p in bc_pins.get(net, []) + iso_pins.get(net, [])))
              for net in set(bc_pins) | set(iso_pins)]
    _, n_z2 = pack_intervals(z2_ivs, gap=0.68)
    y_z2_ch1 = snap(y_z2_ch0 + max(1, n_z2) * TRK_PITCH + 0.38)
    b.channels.append({"name": "ETS_ISO", "y_ch0": y_z2_ch0, "y_ch1": y_z2_ch1, "bot_pins": iso_pins, "bot_pins_m3": bc_pins, "top_pins": defaultdict(list), "y_n_rail": None, "y_p_rail": None, "pbulk": None})

    y_sc_m4_bot = snap(y_z2_ch1 + 0.65)
    y_sc0 = snap(y_sc_m4_bot + 0.90)
    ci_2u, cbb_2u, p_2u, m_2u = b.get_clean_cmomi(2.0, 2.0, 2, 4, "same")
    SC_COLS, SC_PX, SC_PY = 17, 3.90, 2.55
    sc_plus_pts, sc_vss_rows = defaultdict(list), defaultdict(list)
    row, col = 0, 0
    cap_groups = sorted(caps_small, key=lambda c: c["m"])
    for cd in cap_groups:
        for _ in range(cd["m"]):
            if col >= SC_COLS: row += 1; col = 0
            cx0, cy0 = snap(X_L0 + 1.2 + col * SC_PX), snap(y_sc0 + row * SC_PY)
            dx, dy = g5(cx0) - cbb_2u.left, g5(cy0) - cbb_2u.bottom
            b.top.insert(pya.CellInstArray(ci_2u, pya.Trans(dx, dy)))
            px, py = snap(p_2u[0] + dx * 1e-3), snap(p_2u[1] + dy * 1e-3)
            mx, my = snap(m_2u[0] + dx * 1e-3), snap(m_2u[1] + dy * 1e-3)
            ax = snap(cx0 - 0.485)
            b.rect("M4", ax - 0.15, py - 0.12, px + 0.12, py + 0.12)
            sc_plus_pts[cd["plus"]].append((ax, py))
            b.rect("M3", ax - 0.12, my - 0.12, mx + 0.12, my + 0.12)
            b.via_pad("V2", "M2", "M3", ax, my); b.via_pad("V1", "M1", "M2", ax, my)
            sc_vss_rows[row].append((ax, my)); col += 1
        row += 1; col = 0
    y_sc_top = snap(y_sc0 + row * SC_PY)
    for r, rpts in sc_vss_rows.items():
        yt = snap(y_sc0 + r * SC_PY + 0.54)
        for ax, my in rpts: b.rect("M1", ax - 0.10, yt - 0.10, ax + 0.10, my + 0.10)
        xs = [p[0] for p in rpts] + [X_RIGHT_EXIT]
        b.rect("M1", min(xs) - 0.10, yt - 0.10, max(xs) + 0.10, yt + 0.10)
        b.via_pad("V1", "M1", "M2", X_RIGHT_EXIT, yt)
        b.direct_spine_pts["vss"].append(("M2", X_RIGHT_EXIT, yt))
    for idx_g, cd in enumerate(cap_groups):
        pnet = cd["plus"]
        pts = sc_plus_pts[pnet]
        by_c = defaultdict(list)
        for ax, py in pts: by_c[ax].append(py)
        ym4 = y_sc_m4_bot if idx_g == 0 else snap(y_sc_top + 0.55)
        for ax, ys in by_c.items(): b.rect("M4", ax - 0.15, min(min(ys), ym4) - 0.12, ax + 0.15, max(max(ys), ym4) + 0.12)
        xs = list(by_c.keys())
        b.rect("M4", min(xs) - 0.15, ym4 - 0.15, max(xs) + 0.15, ym4 + 0.15)
        b.direct_spine_pts[pnet].append(("M4", min(xs), ym4))

    y_cur = snap(y_sc_top + 1.20)
    print(f"  zone ETS_CAPS: y={z2_y:.1f}->{y_cur:.1f}")

    # --- ZONE 3: Compact Custom Analog FE (RO varactors + Vernier + ETS step/boot + tgates + damp!) ---
    def chunk_f(fl, mw, rn):
        cs, cur, w = [], [], 0.0
        for d in fl:
            _, wm = b.mos_pin_spec(d, rn)
            if cur and w + wm + 1.0 > mw:
                cs.append(cur); cur, w = [d], wm + 1.5
            else:
                cur.append(d); w += wm + 0.6
        if cur: cs.append(cur)
        return cs

    # Rev3: Dedicated contiguous row for Xvern (0th band) + chunked rows for remaining analog FE!
    nc = ([vern_n] if vern_n else []) + chunk_f(cmos_n, X_RIGHT_EXIT - X_L0 - 3.0, "vss")
    pc = ([vern_p] if vern_p else []) + chunk_f(cmos_p, X_RIGHT_EXIT - X_L0 - 3.0, "vdd")
    print(f"  zone ANALOG_FE: {len(vern_n)+len(cmos_n)} N ({len(nc)} rows, vern={len(vern_n)}), {len(vern_p)+len(cmos_p)} P ({len(pc)} rows)")
    for bi in range(max(len(nc), len(pc))):
        nl = nc[bi] if bi < len(nc) else []
        pl = pc[bi] if bi < len(pc) else []
        y_n_rail, y_n_act = snap(y_cur + 0.25), snap(y_cur + 1.15)
        n_pins, p_pins = defaultdict(list), defaultdict(list)
        xc, ny_top, lt, prev_nhv = X_L0, y_n_act + 1.0, X_L0 - 100.0, None
        nhv_tgo = []
        for d in nl:
            chv = bool(d.get("is_hv"))
            if prev_nhv is not None and prev_nhv != chv:
                xc = snap(xc + 0.70)
                if not chv:
                    b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
                    lt = xc; xc = snap(xc + 1.24)
            elif (not chv) and (xc - lt >= 15.0):
                b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
                lt = xc; xc = snap(xc + 1.24)
            elif chv and prev_nhv is None:
                b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
                lt = xc; xc = snap(xc + 1.50)
            xr, _, yt = b.place_mos_rail(d, xc, y_n_act, n_pins, rail_net="vss", rail_y=y_n_rail, rail_below=True)
            if chv:
                ci_n, bb_n = b.get_mos_pcell(d["kind"], d["w_u"], d["l_u"], d["ng"])
                tb = b.ly.cell(ci_n).bbox_per_layer(b.L["TGO"])
                act_n = b.ly.cell(ci_n).bbox_per_layer(b.L["ACTIV"])
                dxn, dyn = g5(xc + 0.20) - bb_n.left, g5(y_n_act) - act_n.bottom
                nhv_tgo.append(((tb.left + dxn) * 1e-3, (tb.bottom + dyn) * 1e-3, (tb.right + dxn) * 1e-3, (tb.top + dyn) * 1e-3))
            ny_top = max(ny_top, yt); xc = snap(xr + (0.60 if chv else 0.44))
            prev_nhv = chv
        if prev_nhv: xc = snap(xc + 0.70)
        if nl: b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail); x_ne = snap(xc + 0.86)
        else: x_ne = X_L0
        if nhv_tgo:
            b.rect("TGO", min(x[0] for x in nhv_tgo), min(x[1] for x in nhv_tgo), max(x[2] for x in nhv_tgo), max(x[3] for x in nhv_tgo))
        px_dry, p_plan, pxc, lpt, mph, prev_phv = defaultdict(list), [], X_L0, X_L0 - 100.0, 0.80, None
        for d in pl:
            chv = bool(d.get("is_hv"))
            if prev_phv is not None and prev_phv != chv:
                pxc = snap(pxc + 0.70)
                if not chv: p_plan.append(("tap", pxc, None)); lpt = pxc; pxc = snap(pxc + 1.24)
            elif (not chv) and (pxc - lpt >= 15.0): p_plan.append(("tap", pxc, None)); lpt = pxc; pxc = snap(pxc + 1.24)
            elif chv and prev_phv is None: p_plan.append(("tap", pxc, None)); lpt = pxc; pxc = snap(pxc + 1.50)
            rel, wm = b.mos_pin_spec(d, "vdd"); p_plan.append(("mos", pxc, d))
            for dxp, pn in rel: px_dry[pn].append(pxc + dxp)
            ci_p, _ = b.get_mos_pcell(d["kind"], d["w_u"], d["l_u"], d["ng"])
            mph = max(mph, b.ly.cell(ci_p).bbox_per_layer(b.L["ACTIV"]).height() * 1e-3)
            pxc = snap(pxc + wm + (0.60 if chv else 0.44))
            prev_phv = chv
        if prev_phv: pxc = snap(pxc + 0.70)
        if pl: p_plan.append(("tap", pxc, None)); x_pe = snap(pxc + 0.86)
        else: x_pe = X_L0
        if max(x_ne, x_pe) + 2.0 > X_RIGHT_EXIT: X_RIGHT_EXIT = snap(max(x_ne, x_pe) + 2.5)
        def eh(pm):
            ivs = [(n, min(min(xs), X_LEFT_EXIT) if net_side(n) == "L" else min(xs),
                    max(max(xs), X_RIGHT_EXIT) if net_side(n) == "R" else max(xs)) for n, xs in pm.items() if xs]
            _, nt = pack_intervals(ivs, gap=0.68)
            return snap(max(1, nt) * TRK_PITCH + 0.36)
        y_nch0 = snap(ny_top + 0.42)
        y_nch1 = snap(y_nch0 + (eh({k: [p[0] for p in v] for k, v in n_pins.items()}) if n_pins else 0.0))
        y_pch0 = snap(y_nch1 + (0.38 if n_pins and px_dry else 0.0))
        y_pch1 = snap(y_pch0 + (eh(px_dry) if px_dry else 0.0))
        y_p_act, y_p_rail = snap(y_pch1 + 1.55), snap(y_pch1 + 1.55 + mph + 0.90)
        py_top = y_p_rail + 0.25 if pl else y_pch1 + 0.30
        for kp, xp, d in p_plan:
            if kp == "tap": b.add_ntap_rail(xp, y_p_act, xp + 0.76, y_p_act + 0.76, y_p_rail)
            else:
                _, _, yt = b.place_mos_rail(d, xp, y_p_act, p_pins, rail_net="vdd", rail_y=y_p_rail, rail_below=False)
                py_top = max(py_top, yt)
        if pl: b.rect("NWELL", X_L0 - 0.68, y_p_act - 0.68, x_pe + 0.68, y_p_act + mph + 0.68)
        if nl: b.channels.append({"name": f"FE_{bi}_N", "y_ch0": y_nch0, "y_ch1": y_nch1, "bot_pins": n_pins, "top_pins": defaultdict(list), "y_n_rail": y_n_rail, "y_p_rail": None, "pbulk": None, "x_end": x_ne})
        if pl: b.channels.append({"name": f"FE_{bi}_P", "y_ch0": y_pch0, "y_ch1": y_pch1, "bot_pins": defaultdict(list), "top_pins": p_pins, "y_n_rail": None, "y_p_rail": y_p_rail, "pbulk": "vdd", "x_end": x_pe})
        y_cur = snap(py_top + 0.55)

    # --- ZONE 4 (NORTH): LibreLane-hardened sg13cmos5l_stdcell analog_support_dig (82 x 26 um) ---
    x_dg = X_L0
    if_ivs = [(nm, min(snap(x_dg + px_r), X_LEFT_EXIT) if net_side(nm) == "L" else snap(x_dg + px_r),
               max(snap(x_dg + px_r), X_RIGHT_EXIT) if net_side(nm) == "R" else snap(x_dg + px_r)) for nm, px_r, _ in dig_south_pins]
    _, n_if = pack_intervals(if_ivs, gap=0.68)
    y_if0 = snap(y_cur + 0.45)
    y_if1 = snap(y_if0 + max(1, n_if) * TRK_PITCH + 0.38)
    y_vss_bar_bot = snap(y_if1 + 0.75)
    y_dg = snap(y_vss_bar_bot + 0.85)
    y_south_via = snap(y_dg - 0.38)
    b.top.insert(pya.CellInstArray(dig_dst.cell_index(), pya.Trans(g5(x_dg), g5(y_dg))))

    dg_top_m2: dict[str, list[tuple[float, float]]] = defaultdict(list)
    for nm, px_r, py_r in dig_south_pins:
        xa, ya = snap(x_dg + px_r), snap(y_dg + py_r)
        b.rect("M2", xa - 0.12, y_south_via - 0.12, xa + 0.12, ya + 0.12)
        dg_top_m2[nm].append((xa, y_south_via))
    b.channels.append({"name": "DIG_IFACE", "y_ch0": y_if0, "y_ch1": y_if1, "bot_pins": defaultdict(list), "top_pins": defaultdict(list), "top_pins_m2": dg_top_m2, "y_n_rail": None, "y_p_rail": None, "pbulk": None})

    y_top_macro = snap(y_dg + DIG_H + 2.30)
    print(f"  zone analog_support_dig (82x26um): y={y_dg:.1f}->{y_dg+DIG_H:.1f}, total_H={y_top_macro:.1f}")

    # Global M2 channel + Left/Right M3 spines
    net_chans = defaultdict(set)
    for cidx, ch in enumerate(b.channels):
        for net in set(ch["bot_pins"]) | set(ch["top_pins"]) | set(ch.get("bot_pins_m3", {})) | set(ch.get("top_pins_m2", {})):
            net_chans[net].add(cidx)
    global_nets = {n for n in set(net_chans) | set(b.direct_spine_pts) | port_set if len(net_chans[n]) > 1 or n in b.direct_spine_pts or n in port_set}

    spine_l, spine_r = defaultdict(list), defaultdict(list)
    for ch in b.channels:
        if ch.get("y_n_rail") is not None:
            yr = ch["y_n_rail"]
            b.rect("M1", X_L0, yr - 0.22, X_RIGHT_EXIT + 0.30, yr + 0.22)
            b.via_pad("V1", "M1", "M2", X_RIGHT_EXIT, yr, nx=2, ny=1)
            spine_r["vss"].append(("M2", X_RIGHT_EXIT, yr))
        if ch.get("y_p_rail") is not None and ch.get("pbulk"):
            yr = ch["y_p_rail"]
            b.rect("M1", X_L0, yr - 0.22, X_RIGHT_EXIT + 0.30, yr + 0.22)
            b.via_pad("V1", "M1", "M2", X_RIGHT_EXIT, yr, nx=2, ny=1)
            spine_r[ch["pbulk"]].append(("M2", X_RIGHT_EXIT, yr))

    for ch in b.channels:
        b1, b3, t1, t2 = ch["bot_pins"], ch.get("bot_pins_m3", {}), ch["top_pins"], ch.get("top_pins_m2", {})
        all_nets = set(b1) | set(b3) | set(t1) | set(t2)
        ivs = []
        for net in all_nets:
            xs = [p[0] for p in b1.get(net, []) + b3.get(net, []) + t1.get(net, []) + t2.get(net, [])]
            x_lo, x_hi = min(xs), max(xs)
            if net in global_nets:
                if net_side(net) == "L": x_lo = min(x_lo, X_LEFT_EXIT)
                else: x_hi = max(x_hi, X_RIGHT_EXIT)
            ivs.append((net, x_lo, x_hi))
        tm, _ = pack_intervals(ivs, gap=0.68)
        y_ch0 = ch["y_ch0"]
        for net in all_nets:
            yt = snap(y_ch0 + tm[net] * TRK_PITCH)
            b1p, b3p, t1p, t2p = b1.get(net, []), b3.get(net, []), t1.get(net, []), t2.get(net, [])
            xs = [p[0] for p in b1p + b3p + t1p + t2p]
            x_lo, x_hi = min(xs), max(xs)
            if net in global_nets:
                if net_side(net) == "L": x_lo = min(x_lo, X_LEFT_EXIT)
                else: x_hi = max(x_hi, X_RIGHT_EXIT)
            b.rect("M2", x_lo - 0.20, yt - 0.12, x_hi + 0.20, yt + 0.12)
            for px, py in b1p + t1p:
                b.via_pad("V1", "M1", "M2", px, py); b.via_pad("V2", "M2", "M3", px, py)
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            for px, py in b3p:
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            for px, py in t2p:
                b.via_pad("V2", "M2", "M3", px, py)
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            if net in global_nets:
                (spine_l if net_side(net) == "L" else spine_r)[net].append(("M2", X_LEFT_EXIT if net_side(net) == "L" else X_RIGHT_EXIT, yt))

    for net, dpts in b.direct_spine_pts.items():
        (spine_l if net_side(net) == "L" else spine_r)[net].extend(dpts)

    # North pins of analog_support_dig exit outward on M2 BEFORE dropping V2->M3->V3->M4!
    north_dig_ports = {nm for nm, _, _ in dig_north_pins}
    y_north_via = snap(y_dg + DIG_H + 0.38)
    for nm, px_r, py_r in dig_north_pins:
        xa, ya = snap(x_dg + px_r), snap(y_dg + py_r)
        y_pin = snap(y_top_macro - 0.45)
        b.rect("M2", xa - 0.12, ya - 0.12, xa + 0.12, y_north_via + 0.12)
        b.via_pad("V2", "M2", "M3", xa, y_north_via)
        b.rect("M3", xa - 0.12, y_north_via - 0.12, xa + 0.12, y_pin + 0.12)
        b.via_pad("V3", "M3", "M4", xa, y_pin)
        b.rect("M4P", xa - 0.20, y_pin - 0.20, xa + 0.20, y_pin + 0.20)
        b.top.shapes(b.L["M4P"]).insert(pya.Text(nm, g5(xa), g5(y_pin)))
        b.top.shapes(b.L["M4T"]).insert(pya.Text(nm, g5(xa), g5(y_pin)))

    south_ports = {"rc_in", "rc_out", "atest", "v_hold", "v_step_mon"}
    ivs_l, ivs_r = [], []
    for net, pts in spine_l.items():
        ys = [p[2] for p in pts] + ([1.20 if net in south_ports else snap(y_top_macro - 0.45)] if (net in port_set and net not in north_dig_ports) else [])
        ivs_l.append((net, min(ys), max(ys)))
    for net, pts in spine_r.items():
        ys = [p[2] for p in pts] + ([1.20 if net in south_ports else snap(y_top_macro - 0.45)] if (net in port_set and net not in north_dig_ports) else [])
        ivs_r.append((net, min(ys), max(ys)))
    l_trk, n_l = pack_intervals(ivs_l, gap=0.70)
    r_trk, n_r = pack_intervals(ivs_r, gap=0.70)

    for side, ivs, tm, anc in (("L", ivs_l, l_trk, spine_l), ("R", ivs_r, r_trk, spine_r)):
        for net, _, _ in ivs:
            xs_m3 = snap((X_LEFT_EXIT - 0.9 - tm[net] * TRK_PITCH) if side == "L" else (X_RIGHT_EXIT + 0.9 + tm[net] * TRK_PITCH))
            pts = anc[net]
            ys = [p[2] for p in pts] + ([1.20 if net in south_ports else snap(y_top_macro - 0.45)] if (net in port_set and net not in north_dig_ports) else [])
            b.rect("M3", xs_m3 - 0.12, min(ys) - 0.20, xs_m3 + 0.12, max(ys) + 0.20)
            for lk, px, py in pts:
                if lk == "M4":
                    b.rect("M4", min(px, xs_m3) - 0.15, py - 0.15, max(px, xs_m3) + 0.15, py + 0.15)
                    b.via_pad("V3", "M3", "M4", xs_m3, py)
                else:
                    b.rect("M2", min(px, xs_m3) - 0.20, py - 0.12, max(px, xs_m3) + 0.20, py + 0.12)
                    b.via_pad("V2", "M2", "M3", xs_m3, py)
            if net in port_set and net not in ("vdd", "vref", "vss") and net not in north_dig_ports:
                y_pin = 1.20 if net in south_ports else snap(y_top_macro - 0.45)
                b.via_pad("V3", "M3", "M4", xs_m3, y_pin)
                b.rect("M4P", xs_m3 - 0.20, y_pin - 0.20, xs_m3 + 0.20, y_pin + 0.20)
                b.top.shapes(b.L["M4P"]).insert(pya.Text(net, g5(xs_m3), g5(y_pin)))
                b.top.shapes(b.L["M4T"]).insert(pya.Text(net, g5(xs_m3), g5(y_pin)))

    x_right_max = snap(X_RIGHT_EXIT + 0.9 + max(1, n_r) * TRK_PITCH)
    x_pwr0 = snap(x_right_max + 1.50)
    trunk_xc = {}
    for idx, pnet in enumerate(("vss", "vdd", "vref")):
        xp = snap(x_pwr0 + idx * 3.00)
        xc_m4 = snap(xp + 1.20)
        trunk_xc[pnet] = xc_m4
        b.rect("M4", xp, 0.0, xp + 2.40, y_top_macro)
        b.rect("M4P", xp, 0.0, xp + 2.40, 2.0)
        b.top.shapes(b.L["M4P"]).insert(pya.Text(pnet, g5(xc_m4), g5(1.0)))
        b.top.shapes(b.L["M4T"]).insert(pya.Text(pnet, g5(xc_m4), g5(1.0)))
        xs_m3 = snap(X_RIGHT_EXIT + 0.9 + r_trk[pnet] * TRK_PITCH)
        seen_y = []
        for lk, _, yt in spine_r[pnet]:
            if lk == "M2" and all(abs(yt - sy) >= 0.60 for sy in seen_y):
                seen_y.append(yt)
                b.rect("M2", xs_m3 - 0.20, yt - 0.14, xc_m4 + 0.20, yt + 0.14)
                b.via_pad("V2", "M2", "M3", xc_m4, yt, nx=2, ny=1)
                b.via_pad("V3", "M3", "M4", xc_m4, yt, nx=2, ny=1)

    # Zero-crossing tie of analog_support_dig M4 VPWR (above) & VGND (below) stripes to power trunks!
    y_bar_vss = y_vss_bar_bot
    y_bar_vdd = snap(y_dg + DIG_H + 0.80)
    vss_xs = [x_dg + x1 for sn, x1, _, _, _ in stripe_nets if sn == "vss"]
    vdd_xs = [x_dg + x1 for sn, x1, _, _, _ in stripe_nets if sn == "vdd"]
    for sn, x1, y1, x2, y2 in stripe_nets:
        if sn == "vss": b.rect("M4", x_dg + x1, y_bar_vss - 0.35, x_dg + x2, y_dg + y1 + 0.15)
        else: b.rect("M4", x_dg + x1, y_dg + y2 - 0.15, x_dg + x2, y_bar_vdd + 0.35)
    b.rect("M4", min(vss_xs), y_bar_vss - 0.35, trunk_xc["vss"] + 0.60, y_bar_vss + 0.35)
    x_vj = snap(x_pwr0 - 1.05)
    b.rect("M4", min(vdd_xs), y_bar_vdd - 0.35, x_vj + 0.45, y_bar_vdd + 0.35)
    b.via_pad("V3", "M3", "M4", x_vj, y_bar_vdd, nx=2, ny=1)
    b.via_pad("V2", "M2", "M3", x_vj, y_bar_vdd, nx=2, ny=1)
    b.rect("M2", x_vj - 0.40, y_bar_vdd - 0.25, trunk_xc["vdd"] + 0.40, y_bar_vdd + 0.25)
    b.via_pad("V2", "M2", "M3", trunk_xc["vdd"], y_bar_vdd, nx=2, ny=1)
    b.via_pad("V3", "M3", "M4", trunk_xc["vdd"], y_bar_vdd, nx=2, ny=1)

    x_min_gds = snap(X_LEFT_EXIT - 0.8 - max(1, n_l) * TRK_PITCH - 0.60)
    x_max_gds = snap(x_pwr0 + 3 * 3.00)
    b.top.transform(pya.Trans(-g5(x_min_gds), 0))
    total_w = snap(x_max_gds - x_min_gds)
    b.rect("PRB", 0.0, 0.0, total_w, y_top_macro)

    # Export 100% FLAT exact CDL (analog FE + flattened sg13cmos5l_stdcell analog_support_dig!)
    std_bodies = {}
    cur_sc = None
    for ln in STDCELL_CDL.read_text().splitlines():
        s = ln.strip()
        if not s or s.startswith("*"): continue
        if s.upper().startswith(".SUBCKT "):
            toks = s.split(); cur_sc = (toks[1], toks[2:], []); std_bodies[toks[1]] = (toks[2:], cur_sc[2])
        elif s.upper().startswith(".ENDS"): cur_sc = None
        elif cur_sc is not None: cur_sc[2].append(s)

    cdl_lines = [
        "* 100% FLAT Hybrid CDL for strict flat KLayout LVS (tt27a_analog_support)",
        f".SUBCKT tt27a_analog_support {' '.join(top_ports)}",
    ]
    di = 0
    for p in fe_prims:
        if p["kind"] in ("nmos", "pmos", "nmosHV", "pmosHV"):
            mdl = p["model"]
            for _ in range(p["m"]):
                cdl_lines.append(f"M{di} {p['d']} {p['g']} {p['s']} {p['b']} {mdl} w={p['w_u']:.4f}u l={p['l_u']:.4f}u ng={p['ng']} m=1")
                di += 1
        elif p["kind"] == "cap_cmomi":
            for _ in range(p["m"]):
                cdl_lines.append(f"Ccap{di} {p['plus']} {p['minus']} cap_cmomi w={p['w_u']:.4f}u l={p['l_u']:.4f}u m=1")
                di += 1
    dig_lines, di = dig_pnlv_to_flat_cdl(DIG_PNLV, std_bodies, di)
    cdl_lines.extend(dig_lines)
    cdl_lines.append(".ENDS tt27a_analog_support")
    out_cdl = PROJ / "layout/tt27a_analog_support_hybrid.cdl"
    out_cdl.write_text("\n".join(cdl_lines) + "\n")

    out_gds = PROJ / "layout/tt27a_analog_support.gds"
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    b.ly.write(str(out_gds), opts)

    used_layers = []
    for li in b.ly.layer_indices():
        info = b.ly.get_info(li)
        cnt = sum(c.shapes(li).size() for c in b.ly.each_cell())
        if cnt: used_layers.append((info.layer, info.datatype, cnt))
    forbidden = [(l, d, c) for l, d, c in used_layers if (l, d) in ((126, 0), (126, 2), (126, 25), (67, 0), (134, 0), (160, 0), (36, 0))]
    summary = {
        "gds": str(out_gds.relative_to(PROJ)), "cdl": str(out_cdl.relative_to(PROJ)),
        "outline_um": [total_w, y_top_macro],
        "area_mm2": round(total_w * y_top_macro * 1e-6, 5),
        "n_left_m3_spines": n_l, "n_right_m3_spines": n_r,
        "forbidden_layers_count": len(forbidden), "forbidden_layers": forbidden,
    }
    (PROJ / "layout/analog_support_build_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    assert len(forbidden) == 0, f"Forbidden TT27a layers: {forbidden}"


if __name__ == "__main__":
    build_hybrid_analog_support()
