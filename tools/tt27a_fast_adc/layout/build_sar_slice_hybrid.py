#!/usr/bin/env python3
"""
Milestone 2 FINAL — Compact Hybrid Full-Transistor SAR Slice (`sar_async_slice_1v2`)
Target outline: <= 204 um WIDE x <= 144 um TALL (~0.028 mm^2) so 4x slices fit in a
2x2 array (~410 x 290 um) inside the official 854.40 x 313.74 um TT27a 4x2 tile!

Architecture (100% real sg13cmos5l transistors, 0 blackboxes, 0 TopMetal1, 0 forbidden layers):
  - Zone 1 (South): 2x 15x15 um boot caps + 2x isolated boot_sw vtop NWell islands (~20 um)
  - Zone 2        : Merged BOOT_CMOS + COMP (Miyahara double-tail comparator + samp buffers, ~24 um)
  - Zone 3        : 210-cap M2-M4 cap_cmomi Split-CDAC (20 cols x 6 rows/half -> ~19 um tall!)
  - Zone 4        : 40x matched-gate VREF DACDRV_PN (cdac_drv_big + cdac_drv -> ~30 um tall!)
  - Zone 5 (North): LibreLane-hardened sg13cmos5l_stdcell `sar_logic_slice` (160 x 32 um, 0 DRC, 0 TM1!)
                    stitched cleanly onto DACDRV_PN & COMP, internal sub-macro labels stripped!
  - Exports exact combined CDL (`sar_async_slice_1v2_hybrid.cdl`) referencing `sg13cmos5l_stdcell.cdl`
    for strict flat KLayout LVS (`-rd top_lvl_pins=true`).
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
    flatten_subckt,
    g5,
    pack_intervals,
    parse_spice_subckts,
    snap,
)

SAR_LOGIC_TAG = os.environ.get("SAR_LOGIC_RUN_TAG", "v6_rev4")
LOGIC_RUN = PROJ / "pnr/sar_logic_slice/runs" / SAR_LOGIC_TAG
_log_gds_list = sorted(LOGIC_RUN.glob("*-klayout-streamout/sar_logic_slice.klayout.gds"))
if not _log_gds_list:
    raise FileNotFoundError(f"Missing sar_logic_slice GDS under {LOGIC_RUN}")
LOGIC_GDS = _log_gds_list[-1]
_log_pnlv_list = sorted(LOGIC_RUN.glob("*-openroad-fillinsertion/sar_logic_slice.pnl.v")) or sorted(LOGIC_RUN.glob("*-openroad-detailedrouting/sar_logic_slice.pnl.v"))
if not _log_pnlv_list:
    raise FileNotFoundError(f"Missing sar_logic_slice PNL netlist under {LOGIC_RUN}")
LOGIC_PNLV = _log_pnlv_list[-1]
STDCELL_CDL = PDK5L / "libs.ref/sg13cmos5l_stdcell/cdl/sg13cmos5l_stdcell.cdl"


def map_logic_pin_name(raw: str) -> str:
    """Map sar_logic_slice Verilog port name to sar_async_slice_1v2 internal/top net name."""
    s = raw.strip()
    m = re.match(r"^(pch|nch|d)\[(\d+)\]$", s)
    if m:
        return f"{m.group(1)}{m.group(2)}"
    m = re.match(r"^(pcl|ncl)_(msb|lsb)\[(\d+)\]$", s)
    if m:
        return f"{m.group(1)}{m.group(3)}"
    if s == "VPWR":
        return "vdd"
    if s == "VGND":
        return "vss"
    return s


def parse_stdcell_cdl_pin_order(cdl_path: Path) -> dict[str, list[str]]:
    order = {}
    for ln in cdl_path.read_text().splitlines():
        s = ln.strip()
        if s.upper().startswith(".SUBCKT "):
            toks = s.split()
            order[toks[1]] = toks[2:]
    return order


def pnlv_to_cdl_insts(pnlv_path: Path, pin_orders: dict[str, list[str]]) -> list[str]:
    """Mechanically convert post-PnR PG Verilog netlist of sar_logic_slice into exact CDL X-calls."""
    txt = pnlv_path.read_text()
    # Join multi-line module statements separated by ';'
    stmts = [s.strip() for s in txt.split(";")]
    out = []
    idx = 0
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
            # Map top-level ports to sar_async_slice_1v2 net names; prefix internal nets with Xlog.
            if net.startswith("\\"):
                net_clean = "Xlog." + net.lstrip("\\").strip().replace(".", "_")
            else:
                mapped = map_logic_pin_name(net)
                if mapped != net or net in ("comp_clk", "eoc", "mode_8b", "outn", "outp", "rdy", "samp_b", "VPWR", "VGND"):
                    net_clean = mapped
                else:
                    net_clean = "Xlog." + net.replace("[", "_").replace("]", "")
            conns[p] = net_clean
        pins = pin_orders[cell]
        ordered_nets = [conns[p] for p in pins]
        safe_inst = re.sub(r"[^A-Za-z0-9_]", "_", inst.lstrip("\\"))
        out.append(f"Xlog_{idx}_{safe_inst} {' '.join(ordered_nets)} {cell}")
        idx += 1
    assert idx > 200, f"Parsed only {idx} stdcells from {pnlv_path}"
    return out


def build_hybrid_sar_slice():
    subs = parse_spice_subckts(PROJ / "spice/tt27a_sar_slice.sp")
    ports, all_prims = flatten_subckt(subs, "sar_async_slice_1v2")

    # Separate custom analog front-end primitives from logic moved into sar_logic_slice
    logic_prefixes = ("Xb", "Xinv_rdyb.", "Xnand_m8.", "Xinv_e0.", "Xnand_eoc.", "Xinv_eocb.", "Xnand_cc.", "Xinv_cc.")
    fe_prims = [p for p in all_prims if not p["inst"].startswith(logic_prefixes)]

    caps_boot = [p for p in fe_prims if p["kind"] == "cap_cmomi" and p["w_u"] > 5.0]
    caps_cdac_p = [p for p in fe_prims if p["kind"] == "cap_cmomi" and p["inst"].startswith("Xdacp.")]
    caps_cdac_n = [p for p in fe_prims if p["kind"] == "cap_cmomi" and p["inst"].startswith("Xdacn.")]
    fets = [p for p in fe_prims if p["kind"] in ("nmos", "pmos", "nmosHV", "pmosHV")]

    def classify_fet(d: dict) -> str:
        inst, bulk = d["inst"], d["b"]
        if (not d["is_n"]) and bulk not in ("vdd", "vref"):
            return f"ISO_{bulk}"
        if inst.startswith("Xswp."):
            return "BOOT_P_HV" if d["is_hv"] else "BOOT_P_LV"
        if inst.startswith("Xswn."):
            return "BOOT_N_HV" if d["is_hv"] else "BOOT_N_LV"
        if inst.startswith(("Xinv_s1.", "Xinv_s2.")):
            return "SAMP_BUF"
        if inst.startswith("Xdacp."):
            return "DACDRV_P"
        if inst.startswith("Xdacn."):
            return "DACDRV_N"
        if inst.startswith("Xcmp."):
            return "COMP"
        raise ValueError(f"Unclassified FE FET: {inst}")

    grouped_n: dict[str, list[dict]] = defaultdict(list)
    grouped_p: dict[str, list[dict]] = defaultdict(list)
    for f in fets:
        key = classify_fet(f)
        (grouped_n if f["is_n"] else grouped_p)[key].append(f)
    for k in list(grouped_n) + list(grouped_p):
        grouped_n[k].sort(key=lambda d: d["inst"])
        grouped_p[k].sort(key=lambda d: d["inst"])
    # Rev3: Place Xcmp.Xminp cleanly LEFT of Xcmp.Xminn so direct vtop_p/vtop_n M3->M4 risers never cross!
    def comp_p_sort(d: dict):
        nm = d["inst"]
        if nm == "Xcmp.Xminp":
            return (0, nm)
        if nm == "Xcmp.Xminn":
            return (2, nm)
        return (1, nm)
    grouped_p["COMP"].sort(key=comp_p_sort)

    b = CompactSARBuilder("sar_async_slice_1v2")
    port_set = set(ports)
    # Import sar_logic_slice GDS (160 x 32 um) cleanly into our layout
    ly_log = pya.Layout()
    ly_log.read(str(LOGIC_GDS))
    src_log_top = ly_log.top_cell()
    log_bb = src_log_top.bbox().to_dtype(ly_log.dbu)
    LOG_W = snap(log_bb.width())
    LOG_H = snap(log_bb.height())

    # Extract exact South, North, and VPWR/VGND stripe coordinates from sar_logic_slice BEFORE stripping labels!
    l_m2t_src = ly_log.layer(10, 25)
    l_m4_src = ly_log.layer(50, 0)
    l_m4t_src = ly_log.layer(50, 25)
    log_south_pins: list[tuple[str, float, float]] = []
    log_north_pins: list[tuple[str, float, float]] = []
    for sh in src_log_top.shapes(l_m2t_src).each():
        if sh.is_text():
            nm = map_logic_pin_name(sh.text.string)
            px, py = snap(sh.text.x * ly_log.dbu), snap(sh.text.y * ly_log.dbu)
            if py < LOG_H * 0.5:
                log_south_pins.append((nm, px, py))
            else:
                log_north_pins.append((nm, px, py))

    # Find exact vertical Metal4 power stripes (VPWR -> vdd, VGND -> vss) inside sar_logic_slice!
    pwr_labels = []
    for sh in src_log_top.shapes(l_m4t_src).each():
        if sh.is_text():
            pwr_labels.append((map_logic_pin_name(sh.text.string), sh.text.x * ly_log.dbu, sh.text.y * ly_log.dbu))
    m4_stripes = sorted(
        [(sh.bbox().left * ly_log.dbu, sh.bbox().bottom * ly_log.dbu, sh.bbox().right * ly_log.dbu, sh.bbox().top * ly_log.dbu)
         for sh in src_log_top.shapes(l_m4_src).each() if not sh.is_text() and sh.bbox().height() * ly_log.dbu > 10.0 and sh.bbox().width() * ly_log.dbu > 1.0],
        key=lambda bx: bx[0],
    )
    # Match each vertical M4 stripe by wrapped modular distance to VPWR (vdd) vs VGND (vss) labels!
    vdd_x0 = next(x for nm, x, _ in pwr_labels if nm == "vdd")
    vss_x0 = next(x for nm, x, _ in pwr_labels if nm == "vss")
    stripe_nets: list[tuple[str, float, float, float, float]] = []
    seen_sx = set()
    for x1, y1, x2, y2 in m4_stripes:
        xc_s = round(0.5 * (x1 + x2), 2)
        if xc_s in seen_sx:
            continue
        seen_sx.add(xc_s)
        d_vdd = abs(((xc_s - vdd_x0 + 22.0) % 44.0) - 22.0)
        d_vss = abs(((xc_s - vss_x0 + 22.0) % 44.0) - 22.0)
        sn = "vdd" if d_vdd < d_vss else "vss"
        stripe_nets.append((sn, snap(x1), snap(y1), snap(x2), snap(y2)))
    print(f"  sar_logic_slice M4 PDN stripes: {[(s, x1, x2) for s, x1, _, x2, _ in stripe_nets]}")

    # Copy sar_logic_slice hierarchy into b.ly (strip ALL internal pin/text labels across ALL child cells so
    # strict flat LVS NEVER promotes stdcell A/B/X/Y/VDD/VSS labels as rogue top-level ports!)
    log_dst = b.ly.create_cell("sar_logic_slice_inst")
    log_dst.copy_tree(src_log_top)
    strip_layers = [b.ly.layer(l, dt) for l in (8, 10, 30, 50) for dt in (2, 25)]
    def strip_recursive(ci: int, seen: set[int]):
        if ci in seen:
            return
        seen.add(ci)
        c = b.ly.cell(ci)
        for li in strip_layers:
            c.shapes(li).clear()
        for inst in c.each_inst():
            strip_recursive(inst.cell_index, seen)
    strip_recursive(log_dst.cell_index(), set())

    X_LEFT_EXIT = 3.80
    X_L0 = 5.0
    X_RIGHT_EXIT = snap(X_L0 + LOG_W + 2.0)  # 167.0 um!

    # Nets that go DIRECTLY between DACDRV_PN and sar_logic_slice South (ZERO Left/Right spine needed!)
    dac_to_logic_nets = {
        nm for nm, _, _ in log_south_pins
        if nm.startswith(("pch", "pcl", "nch", "ncl"))
    }

    def net_side(net: str) -> str:
        # Keep ALL Miyahara comparator internal nets (lat_p/n, fp/fn, mid_p/n) SYMMETRICALLY on Right (short <20um wires!)
        if net in ("vss", "vdd", "vref", "samp", "mode_8b", "eoc", "vin_n", "vtop_n", "outp", "outn", "rdy", "samp_b", "samp_d", "comp_clk"):
            return "R"
        if net.startswith("Xcmp."):
            return "R"
        if net in ("vin_p", "vtop_p") or net.startswith(("Xdacp.", "pch", "pcl", "Xswp.")):
            return "L"
        if net.startswith(("Xdacn.", "nch", "ncl", "Xswn.")):
            return "R"
        return "R"

    # Precompute inter-zone global nets
    zone_nets: dict[str, set[str]] = defaultdict(set)
    for k in grouped_p:
        if k.startswith("ISO_"):
            for d in grouped_p[k]:
                for tn in (d["d"], d["g"], d["s"], d["b"]):
                    zone_nets[tn].add("ISO")
    boot_comp_n = (
        grouped_n["BOOT_P_HV"] + grouped_n["BOOT_P_LV"] + grouped_n["SAMP_BUF"]
        + grouped_n["COMP"] + grouped_n["BOOT_N_LV"] + grouped_n["BOOT_N_HV"]
    )
    boot_comp_p = (
        grouped_p["BOOT_P_HV"] + grouped_p["BOOT_P_LV"] + grouped_p["SAMP_BUF"]
        + grouped_p["COMP"] + grouped_p["BOOT_N_LV"] + grouped_p["BOOT_N_HV"]
    )
    for d in boot_comp_n + boot_comp_p:
        for tn in (d["d"], d["g"], d["s"], d["b"]):
            zone_nets[tn].add("BOOT_COMP")
    for d in grouped_n["DACDRV_P"] + grouped_p["DACDRV_P"] + grouped_n["DACDRV_N"] + grouped_p["DACDRV_N"]:
        for tn in (d["d"], d["g"], d["s"], d["b"]):
            zone_nets[tn].add("DACDRV")
    for cd in caps_boot + caps_cdac_p + caps_cdac_n:
        # Exclude internal CDAC bridge nodes (Xdacp.vlsb / Xdacn.vlsb) so they stay 100% LOCAL inside CDAC (zero spine!)
        if not cd["plus"].endswith(".vlsb"):
            zone_nets[cd["plus"]].add("CAPS")
        if not cd["minus"].endswith(".vlsb"):
            zone_nets[cd["minus"]].add("CAPS")
    for nm, _, _ in log_south_pins + log_north_pins:
        zone_nets[nm].add("LOGIC")
    # Rev3: Keep vtop_p/vtop_n 100% OFF Left/Right M3 spines (routed via direct vertical M3->M4 risers!)
    direct_vtop_nets = {"vtop_p", "vtop_n"}
    global_nets_pre = {
        n for n, zs in zone_nets.items()
        if (len(zs) > 1 or n in port_set) and n not in direct_vtop_nets
    }
    bc_local_bridge_nets: set[str] = set()
    vtop_gate_pins: dict[str, tuple[float, float]] = {}

    # Helpers for split-channel rail band (BOOT_COMP, HV+LV TGO-aware!) and matched-gate band (DACDRV_PN)
    def place_split_band(bname: str, pbulk: str, n_list: list[dict], p_list: list[dict], x_start: float, y_start: float) -> float:
        nonlocal X_RIGHT_EXIT
        y_n_rail = snap(y_start + 0.25)
        y_n_act = snap(y_n_rail + 0.92)
        n_pins: dict[str, list[tuple[float, float]]] = defaultdict(list)
        p_pins: dict[str, list[tuple[float, float]]] = defaultdict(list)
        xc = snap(x_start)
        ny_top = y_n_act + 1.0
        last_tap = xc - 100.0
        prev_hv = None
        hv_n_boxes: list[tuple[float, float, float, float]] = []
        for d in n_list:
            cur_hv = bool(d.get("is_hv"))
            if prev_hv is not None and prev_hv != cur_hv:
                # Transition HV <-> LV: place substrate tap cleanly outside TGO (>= 0.65 um from TGO!)
                xc = snap(xc + 0.70)
                if not cur_hv:
                    b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
                    last_tap = xc
                    xc = snap(xc + 1.24)
            elif (not cur_hv) and (xc - last_tap >= 15.0):
                b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
                last_tap = xc
                xc = snap(xc + 1.24)
            elif cur_hv and prev_hv is None:
                b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
                last_tap = xc
                xc = snap(xc + 1.50)
            xr, _, yt = b.place_mos_rail(d, xc, y_n_act, n_pins, rail_net="vss", rail_y=y_n_rail, rail_below=True)
            if cur_hv:
                ci_n, _ = b.get_mos_pcell(d["kind"], d["w_u"], d["l_u"], d["ng"])
                tb = b.ly.cell(ci_n).bbox_per_layer(b.L["TGO"])
                act_bb = b.ly.cell(ci_n).bbox_per_layer(b.L["ACTIV"])
                bb = b.ly.cell(ci_n).bbox()
                dx_n = g5(xc + 0.20) - bb.left
                dy_n = g5(y_n_act) - act_bb.bottom
                hv_n_boxes.append(((tb.left + dx_n) * 1e-3, (tb.bottom + dy_n) * 1e-3, (tb.right + dx_n) * 1e-3, (tb.top + dy_n) * 1e-3))
            ny_top = max(ny_top, yt)
            xc = snap(xr + (0.60 if cur_hv else 0.44))
            prev_hv = cur_hv
        if prev_hv:
            xc = snap(xc + 0.70)
        b.add_ptap_rail(xc, y_n_act, xc + 0.76, y_n_act + 0.76, y_n_rail)
        x_n_end = snap(xc + 0.86)
        # Merge TGO boxes within each contiguous HV NMOS cluster (eliminates TGO.e < 0.86 um between adjacent HV FETs!)
        if hv_n_boxes:
            clusters = [[hv_n_boxes[0]]]
            for bx in hv_n_boxes[1:]:
                if bx[0] - clusters[-1][-1][2] < 2.0:
                    clusters[-1].append(bx)
                else:
                    clusters.append([bx])
            for cl in clusters:
                b.rect("TGO", min(x[0] for x in cl), min(x[1] for x in cl), max(x[2] for x in cl), max(x[3] for x in cl))
        b.rect("M1", X_L0, y_n_rail - 0.15, max(X_RIGHT_EXIT - 1.5, x_n_end), y_n_rail + 0.15)

        px_dry: dict[str, list[float]] = defaultdict(list)
        p_plan = []
        pxc = snap(x_start)
        last_ptap = pxc - 100.0
        max_p_act_h = 0.80
        prev_phv = None
        for d in p_list:
            cur_hv = bool(d.get("is_hv"))
            if prev_phv is not None and prev_phv != cur_hv:
                pxc = snap(pxc + 0.70)
                if not cur_hv:
                    p_plan.append(("tap", pxc, None))
                    last_ptap = pxc
                    pxc = snap(pxc + 1.24)
            elif (not cur_hv) and (pxc - last_ptap >= 15.0):
                p_plan.append(("tap", pxc, None))
                last_ptap = pxc
                pxc = snap(pxc + 1.24)
            elif cur_hv and prev_phv is None:
                p_plan.append(("tap", pxc, None))
                last_ptap = pxc
                pxc = snap(pxc + 1.50)
            rel, w_mos = b.mos_pin_spec(d, rail_net=pbulk)
            p_plan.append(("mos", pxc, d))
            for dx_p, pnet in rel:
                px_dry[pnet].append(pxc + dx_p)
            ci_p, _ = b.get_mos_pcell(d["kind"], d["w_u"], d["l_u"], d["ng"])
            max_p_act_h = max(max_p_act_h, b.ly.cell(ci_p).bbox_per_layer(b.L["ACTIV"]).height() * 1e-3)
            pxc = snap(pxc + w_mos + (0.60 if cur_hv else 0.44))
            prev_phv = cur_hv
        if prev_phv:
            pxc = snap(pxc + 0.70)
        p_plan.append(("tap", pxc, None))
        x_p_end = snap(pxc + 0.86)
        x_end_max = max(x_n_end, x_p_end)
        if x_end_max + 2.0 > X_RIGHT_EXIT:
            X_RIGHT_EXIT = snap(x_end_max + 2.5)

        # Rev3: Nets shared ONLY between BOOT_COMP_N and BOOT_COMP_P (incl. vtop_p/vtop_n, Xcmp.fp/fn/lat_p/lat_n)
        # use short LOCAL vertical M3 bridges inside BOOT_COMP instead of 160 um trips to Left/Right M3 spines!
        shared_np = set(n_pins) & set(px_dry)
        local_np = {n for n in shared_np if n not in global_nets_pre}
        bc_local_bridge_nets.update(local_np)

        # Assign collision-free X columns for every local N<->P vertical M3 bridge (strictly >= 0.72 um from all pins!)
        all_occ_x = [p[0] for pts in n_pins.values() for p in pts] + [x for xs in px_dry.values() for x in xs]
        bridge_x_map: dict[str, float] = {}
        for net in sorted(local_np):
            xs_net = [p[0] for p in n_pins[net]] + px_dry[net]
            x_pref = snap(sum(xs_net) / len(xs_net))
            chosen = None
            for step in range(0, 260):
                for sign in ((0,) if step == 0 else (1, -1)):
                    cand = snap(x_pref + sign * step * 0.20)
                    if cand < X_L0 + 0.8 or cand > x_end_max - 0.8:
                        continue
                    if all(abs(cand - ox) >= 0.72 for ox in all_occ_x):
                        chosen = cand
                        break
                if chosen is not None:
                    break
            assert chosen is not None, f"Could not find local M3 bridge column for {net}"
            bridge_x_map[net] = chosen
            all_occ_x.append(chosen)

        exit_here = global_nets_pre

        def est_h(pm):
            ivs = []
            for net, xs in pm.items():
                if not xs:
                    continue
                xs_eff = list(xs) + ([bridge_x_map[net]] if net in bridge_x_map else [])
                lo, hi = min(xs_eff), max(xs_eff)
                if net in exit_here:
                    lo = min(lo, X_LEFT_EXIT) if net_side(net) == "L" else lo
                    hi = max(hi, X_RIGHT_EXIT) if net_side(net) == "R" else hi
                ivs.append((net, lo, hi))
            _, nt = pack_intervals(ivs, gap=0.68)
            return snap(max(1, nt) * TRK_PITCH + 0.42)

        y_nch0 = snap(ny_top + 0.50)
        y_nch1 = snap(y_nch0 + est_h({k: [p[0] for p in v] for k, v in n_pins.items()}))
        y_pch0 = snap(y_nch1 + 0.45)
        y_pch1 = snap(y_pch0 + est_h(px_dry))

        y_p_act = snap(y_pch1 + 1.56)
        y_p_rail = snap(y_p_act + max_p_act_h + 0.92)
        py_top = y_p_rail + 0.25
        for kind_p, xp, d in p_plan:
            if kind_p == "tap":
                b.add_ntap_rail(xp, y_p_act, xp + 0.76, y_p_act + 0.76, y_p_rail)
            else:
                _, _, yt = b.place_mos_rail(d, xp, y_p_act, p_pins, rail_net=pbulk, rail_y=y_p_rail, rail_below=False)
                py_top = max(py_top, yt)
        # NW.c1 = 0.62 um enclosure for HV PMOS -> use 0.68 um NWell margin cleanly!
        b.rect("NWELL", x_start - 0.68, y_p_act - 0.68, x_p_end + 0.68, y_p_act + max_p_act_h + 0.68)
        b.rect("M1", X_L0, y_p_rail - 0.15, max(X_RIGHT_EXIT - 1.5, x_p_end), y_p_rail + 0.15)
        # Record exact Xcmp.Xminp / Xcmp.Xminn gate pins for direct zero-spine M3->M4 risers to CDAC!
        for vn in ("vtop_p", "vtop_n"):
            if vn in p_pins and p_pins[vn]:
                vtop_gate_pins[vn] = p_pins[vn][0]
        b.channels.append({
            "name": f"{bname}_N", "y_ch0": y_nch0, "y_ch1": y_nch1,
            "bot_pins": n_pins, "top_pins": defaultdict(list),
            "y_n_rail": y_n_rail, "y_p_rail": None, "pbulk": None, "x_end": x_n_end,
            "local_bridge_x": bridge_x_map,
        })
        b.channels.append({
            "name": f"{bname}_P", "y_ch0": y_pch0, "y_ch1": y_pch1,
            "bot_pins": defaultdict(list), "top_pins": p_pins,
            "y_n_rail": None, "y_p_rail": y_p_rail, "pbulk": pbulk, "x_end": x_p_end,
            "local_bridge_x": bridge_x_map,
        })
        print(f"  zone {bname}: x_end={x_end_max:.1f}, local_bridges={len(bridge_x_map)}, vtop_pins={vtop_gate_pins}, y={y_start:.1f}->{py_top+0.68:.1f}")
        return snap(py_top + 0.68)

    def place_dacdrv_band(bname: str, pbulk: str, n_list: list[dict], p_list: list[dict], x_start: float, y_start: float) -> tuple[float, float, dict]:
        """
        Matched-gate VREF DACDRV_PN directly below sar_logic_slice:
          - Drivers ordered Left->Right to match sar_logic_slice South pin order (pch11..0, nch11..0)!
          - Drain nets (b11h..b0) route in lower M2 channel (ONLY ~20 tracks -> 14 um!) to CDAC below.
          - Gate nets (pch/pcl/nch/ncl) route straight UP on M3 (over M1 VREF rail!) directly into
            LOGIC_IFACE channel right above -> ZERO spines, -28 um total height!
        """
        nonlocal X_RIGHT_EXIT
        by_n = {d["inst"].rsplit(".", 1)[0]: d for d in n_list}
        by_p = {d["inst"].rsplit(".", 1)[0]: d for d in p_list}

        def drv_sort_key(gp: str):
            # P side (Xdacp) first 11..0 (h before l), then N side (Xdacn) 11..0 (h before l)
            side_i = 0 if gp.startswith("Xdacp.") else 1
            m = re.search(r"Xd(\d+)([hl]?)$", gp)
            bit_i = -int(m.group(1)) if m else 0
            hl_i = 0 if (m and m.group(2) != "l") else 1
            return (side_i, bit_i, hl_i)

        g_order = sorted(by_n.keys(), key=drv_sort_key)
        plan = []
        xc = snap(x_start)
        last_tap = xc - 100.0
        max_p_act_h = 0.80
        drain_xs: dict[str, list[float]] = defaultdict(list)
        for gp in g_order:
            if xc - last_tap >= 15.0:
                plan.append(("tap", xc))
                last_tap = xc
                xc = snap(xc + 1.24)
            nd, pd = by_n[gp], by_p[gp]
            _, wn = b.mos_pin_spec(nd, rail_net="vss")
            _, wp = b.mos_pin_spec(pd, rail_net=pbulk)
            w_col = max(wn, wp)
            plan.append(("inv", xc, nd, pd))
            drain_xs[nd["d"]].append(xc + 0.32 + TRK_PITCH)
            ci_p, _ = b.get_mos_pcell(pd["kind"], pd["w_u"], pd["l_u"], pd["ng"])
            max_p_act_h = max(max_p_act_h, b.ly.cell(ci_p).bbox_per_layer(b.L["ACTIV"]).height() * 1e-3)
            xc = snap(xc + w_col + 0.44)
        plan.append(("tap", xc))
        x_end_max = snap(xc + 0.86)
        if x_end_max + 2.0 > X_RIGHT_EXIT:
            X_RIGHT_EXIT = snap(x_end_max + 2.5)

        y_n_rail = snap(y_start + 0.25)
        y_n_act = snap(y_n_rail + 0.82)
        n_drain_pins: dict[str, list[tuple[float, float]]] = defaultdict(list)
        p_drain_pins: dict[str, list[tuple[float, float]]] = defaultdict(list)
        n_gate_pts: dict[str, list[tuple[float, float]]] = defaultdict(list)
        p_gate_pts: dict[str, list[tuple[float, float]]] = defaultdict(list)
        ny_top = y_n_act + 1.0
        for item in plan:
            if item[0] == "tap":
                b.add_ptap_rail(item[1], y_n_act, item[1] + 0.76, y_n_act + 0.76, y_n_rail)
            else:
                _, x1, nd, _ = item
                tmp: dict[str, list[tuple[float, float]]] = defaultdict(list)
                _, _, yt = b.place_mos_rail(nd, x1, y_n_act, tmp, rail_net="vss", rail_y=y_n_rail, rail_below=True)
                ny_top = max(ny_top, yt)
                n_drain_pins[nd["d"]].extend(tmp[nd["d"]])
                n_gate_pts[nd["g"]].extend(tmp[nd["g"]])
        b.rect("M1", X_L0, y_n_rail - 0.15, max(X_RIGHT_EXIT - 1.5, x_end_max), y_n_rail + 0.15)

        # Lower channel carries ONLY b11h..b0 drains (~20 tracks instead of 44 -> saves 16 um!)
        est_ivs = []
        for net, xs in drain_xs.items():
            lo, hi = min(xs), max(xs)
            lo = min(lo, X_LEFT_EXIT) if net_side(net) == "L" else lo
            hi = max(hi, X_RIGHT_EXIT) if net_side(net) == "R" else hi
            est_ivs.append((net, lo, hi))
        _, n_trks = pack_intervals(est_ivs, gap=0.68)
        y_ch0 = snap(ny_top + 0.50)
        y_ch1 = snap(y_ch0 + max(1, n_trks) * TRK_PITCH + 0.44)

        y_p_act = snap(y_ch1 + 1.48)
        y_p_rail = snap(y_p_act + max_p_act_h + 0.82)
        py_top = y_p_rail + 0.25
        for item in plan:
            if item[0] == "tap":
                b.add_ntap_rail(item[1], y_p_act, item[1] + 0.76, y_p_act + 0.76, y_p_rail)
            else:
                _, x1, _, pd = item
                tmp: dict[str, list[tuple[float, float]]] = defaultdict(list)
                _, _, yt = b.place_mos_rail(pd, x1, y_p_act, tmp, rail_net=pbulk, rail_y=y_p_rail, rail_below=False)
                py_top = max(py_top, yt)
                p_drain_pins[pd["d"]].extend(tmp[pd["d"]])
                p_gate_pts[pd["g"]].extend(tmp[pd["g"]])
        b.rect("NWELL", x_start - 0.35, y_p_act - 0.35, x_end_max + 0.25, y_p_act + max_p_act_h + 0.35)
        b.rect("M1", X_L0, y_p_rail - 0.15, max(X_RIGHT_EXIT - 1.5, x_end_max), y_p_rail + 0.15)

        # Tie NMOS gate directly UP on M3 to PMOS gate AND continue UP to y_gate_exit above y_p_rail!
        # (Zero collision: gate column x_g is 0.66 um from drain column x_d, and M3 passes cleanly over M1 y_p_rail!)
        y_gate_exit = snap(py_top + 0.50)
        gate_m3_exits: dict[str, list[tuple[float, float]]] = defaultdict(list)
        for gnet, npts in n_gate_pts.items():
            ppts = p_gate_pts[gnet]
            assert len(npts) == 1 and len(ppts) == 1
            gx, ygn = npts[0]
            _, ygp = ppts[0]
            b.via_pad("V1", "M1", "M2", gx, ygn)
            b.via_pad("V2", "M2", "M3", gx, ygn)
            b.via_pad("V1", "M1", "M2", gx, ygp)
            b.via_pad("V2", "M2", "M3", gx, ygp)
            b.rect("M3", gx - 0.12, ygn - 0.12, gx + 0.12, y_gate_exit + 0.12)
            gate_m3_exits[gnet].append((gx, y_gate_exit))

        b.channels.append({
            "name": bname, "y_ch0": y_ch0, "y_ch1": y_ch1,
            "bot_pins": n_drain_pins, "top_pins": p_drain_pins,
            "y_n_rail": y_n_rail, "y_p_rail": y_p_rail, "pbulk": pbulk, "x_end": x_end_max,
        })
        print(f"  zone {bname}: x_end={x_end_max:.1f}, n_trks={n_trks}, y={y_start:.1f}->{y_gate_exit:.1f}")
        return snap(y_gate_exit + 0.50), x_end_max, gate_m3_exits

    y_cur = 2.10

    # --- ZONE 1: MY-Symmetric Boot Caps + HV ISO NWells (P on Left, N Mirrored on Right -> 4x shorter vg_p/n!) ---
    boot_cap_y = y_cur
    bc_pins: dict[str, list[tuple[float, float]]] = defaultdict(list)
    # Sort so Xswp (P) is placed LEFT (X=7.5) and Xswn (N) is placed RIGHT (X=148.0)!
    for cdev in sorted(caps_boot, key=lambda d: 0 if d["inst"].startswith("Xswp.") else 1):
        is_p = cdev["inst"].startswith("Xswp.")
        ci, cbb, p_pt, m_pt = b.get_clean_cmomi(cdev["w_u"], cdev["l_u"], cdev["mmin"], cdev["mmax"], cdev["feed"])
        cx_p = 7.5 if is_p else 148.0
        dx = g5(cx_p) - cbb.left
        dy = g5(boot_cap_y) - cbb.bottom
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

    # Place ISO_Xswp.vtop on LEFT (X=28.0) and ISO_Xswn.vtop on RIGHT (X=102.0) with merged TGO & 0.68 um NW.c1!
    iso_keys = sorted((k for k in grouped_p if k.startswith("ISO_")), key=lambda k: 0 if "Xswp" in k else 1)
    iso_pins: dict[str, list[tuple[float, float]]] = defaultdict(list)
    for ik in iso_keys:
        is_p = "Xswp" in ik
        bnet = ik.replace("ISO_", "")
        xc = 28.0 if is_p else 102.0
        x_start_iso = xc
        b.add_ntap_pin(xc, boot_cap_y + 1.08, xc + 0.76, boot_cap_y + 1.84, bnet, iso_pins)
        xc = snap(xc + 1.56)
        yt_max = boot_cap_y + 2.4
        tgo_boxes = []
        for d in grouped_p[ik]:
            xr, _, yt = b.place_mos_rail(d, xc, boot_cap_y + 1.08, iso_pins, rail_net=None, rail_below=False)
            ci_i, _ = b.get_mos_pcell(d["kind"], d["w_u"], d["l_u"], d["ng"])
            tb = b.ly.cell(ci_i).bbox_per_layer(b.L["TGO"])
            act_bb = b.ly.cell(ci_i).bbox_per_layer(b.L["ACTIV"])
            bb = b.ly.cell(ci_i).bbox()
            dx_i = g5(xc + 0.20) - bb.left
            dy_i = g5(boot_cap_y + 1.08) - act_bb.bottom
            if not tb.empty():
                tgo_boxes.append(((tb.left + dx_i) * 1e-3, (tb.bottom + dy_i) * 1e-3, (tb.right + dx_i) * 1e-3, (tb.top + dy_i) * 1e-3))
            yt_max = max(yt_max, yt)
            xc = snap(xr + 0.60)
        xc = snap(xc + 0.65)
        b.add_ntap_pin(xc, boot_cap_y + 1.08, xc + 0.76, boot_cap_y + 1.84, bnet, iso_pins)
        # NW.c1 = 0.62 um enclosure for HV PMOS!
        b.rect("NWELL", x_start_iso - 0.68, boot_cap_y + 0.40, xc + 1.44, max(yt_max, boot_cap_y + 2.2) + 0.68)
        if tgo_boxes:
            b.rect("TGO", min(x[0] for x in tgo_boxes), min(x[1] for x in tgo_boxes), max(x[2] for x in tgo_boxes), max(x[3] for x in tgo_boxes))

    y_z1_ch0 = snap(boot_cap_y + 15.2)
    z1_ivs = []
    for net in set(bc_pins) | set(iso_pins):
        xs = [p[0] for p in bc_pins.get(net, []) + iso_pins.get(net, [])]
        lo, hi = min(xs), max(xs)
        if net in global_nets_pre:
            lo = min(lo, X_LEFT_EXIT) if net_side(net) == "L" else lo
            hi = max(hi, X_RIGHT_EXIT) if net_side(net) == "R" else hi
        z1_ivs.append((net, lo, hi))
    _, n_z1 = pack_intervals(z1_ivs, gap=0.68)
    y_z1_ch1 = snap(y_z1_ch0 + max(1, n_z1) * TRK_PITCH + 0.36)
    b.channels.append({
        "name": "BOOT_ISO", "y_ch0": y_z1_ch0, "y_ch1": y_z1_ch1,
        "bot_pins": iso_pins, "bot_pins_m3": bc_pins, "top_pins": defaultdict(list),
        "y_n_rail": None, "y_p_rail": None, "pbulk": None,
    })
    y_cur = snap(y_z1_ch1 + 0.55)  # Clean separation above ISO NWell/TGO
    print(f"  zone BOOT_ISO: y=2.6->{y_cur:.1f}")

    # --- ZONE 2: Centered MY-Symmetric BOOT_P (Left) | Miyahara COMP (Center) | BOOT_N (Right)! ---
    y_cur = place_split_band("BOOT_COMP", "vdd", boot_comp_n, boot_comp_p, snap(X_L0 + 8.5), y_cur)

    # --- ZONE 3: Ultra-Compact 20-Col x 6-Row 210-cap Split-CDAC (4 nets/row zero-crossing M1!) ---
    y_m4_bot = snap(y_cur + 0.45)
    y_dac0 = snap(y_m4_bot + 1.85)
    PITCH_X, PITCH_Y, N_COLS = 3.90, 2.54, 20
    cdac_m1_tracks: dict[str, list[tuple[float, float]]] = defaultdict(list)
    cdac_m4_plus: dict[str, list[tuple[float, float]]] = defaultdict(list)

    def place_cdac_half(cdevs: list[dict], x_origin: float, mirror: bool = False) -> float:
        ci, cbb, p_pt, m_pt = b.get_clean_cmomi(2.0, 2.0, 2, 4, "same")
        col_plus: dict[tuple[int, str], list[float]] = defaultdict(list)
        row, col = 0, 0
        row_nets: set[str] = set()
        for cd in cdevs:
            if cd["minus"] not in row_nets and len(row_nets) >= 4:
                row += 1
                col = 0
                row_nets = set()
            for _ in range(cd["m"]):
                if col >= N_COLS:
                    row += 1
                    col = 0
                    row_nets = set()
                row_nets.add(cd["minus"])
                col_eff = (N_COLS - 1 - col) if mirror else col
                cx0 = snap(x_origin + col_eff * PITCH_X)
                cy0 = snap(y_dac0 + row * PITCH_Y)
                dx = g5(cx0) - cbb.left
                dy = g5(cy0) - cbb.bottom
                b.top.insert(pya.CellInstArray(ci, pya.Trans(dx, dy)))
                px, py = snap(p_pt[0] + dx * 1e-3), snap(p_pt[1] + dy * 1e-3)
                mx, my = snap(m_pt[0] + dx * 1e-3), snap(m_pt[1] + dy * 1e-3)
                ax = snap(cx0 - 0.485)
                b.rect("M4", ax - 0.15, py - 0.12, px + 0.12, py + 0.12)
                col_plus[(col_eff, cd["plus"])].append(py)
                b.rect("M3", ax - 0.12, my - 0.12, mx + 0.12, my + 0.12)
                b.via_pad("V2", "M2", "M3", ax, my)
                b.via_pad("V1", "M1", "M2", ax, my)
                cdac_m1_tracks[cd["minus"]].append((ax, my))
                col += 1
        for (col_i, net), ys in col_plus.items():
            ax = snap(x_origin + col_i * PITCH_X - 0.485)
            if len(ys) > 1:
                b.rect("M4", ax - 0.15, min(ys) - 0.12, ax + 0.15, max(ys) + 0.12)
            cdac_m4_plus[net].append((ax, min(ys) if "vtop" in net else max(ys)))
        return snap(y_dac0 + (row + 1) * PITCH_Y)

    yp_t = place_cdac_half(caps_cdac_p, x_origin=5.5, mirror=False)
    yn_t = place_cdac_half(caps_cdac_n, x_origin=86.5, mirror=True)
    y_dac_top = max(yp_t, yn_t)

    # Group all CDAC M1 segments by (row, side) and sort nearest-to-exit FIRST so slots (0.54, 1.66, 0.14, 2.06)
    # have MATHEMATICALLY ZERO M1 crossings!
    by_row_side: dict[tuple[int, str], list[tuple[str, list[tuple[float, float]]]]] = defaultdict(list)
    for mnet, pts in cdac_m1_tracks.items():
        side = "L" if pts[0][0] < 84.0 else "R"
        by_r: dict[int, list[tuple[float, float]]] = defaultdict(list)
        for ax, my in pts:
            by_r[int(round((my - y_dac0 - 1.10) / PITCH_Y))].append((ax, my))
        for r, rpts in by_r.items():
            by_row_side[(r, side)].append((mnet, rpts))

    X_CDAC_L = X_LEFT_EXIT
    X_CDAC_R = snap(86.5 + N_COLS * PITCH_X + 0.8)  # 165.3 um
    vlsb_cb_m3_pts: dict[str, list[tuple[float, float]]] = defaultdict(list)
    slot_y = (0.54, 1.66, 0.14, 2.06)
    for (r, side), items in sorted(by_row_side.items()):
        # Sort nearest-to-exit first: smallest min(x) for L, largest max(x) for R!
        if side == "L":
            items.sort(key=lambda it: min(p[0] for p in it[1]))
        else:
            items.sort(key=lambda it: -max(p[0] for p in it[1]))
        assert len(items) <= 4
        for sidx, (mnet, rpts) in enumerate(items):
            yt = snap(y_dac0 + r * PITCH_Y + slot_y[sidx])
            x_exit = X_CDAC_L if side == "L" else X_CDAC_R
            for ax, my in rpts:
                b.rect("M1", ax - 0.10, min(my, yt) - 0.10, ax + 0.10, max(my, yt) + 0.10)
            xs = [p[0] for p in rpts] + [x_exit]
            b.rect("M1", min(xs) - 0.10, yt - 0.10, max(xs) + 0.10, yt + 0.10)
            if mnet == "vss" and side == "L":
                x_pt = snap(x_exit - (1.80 if sidx >= 2 else 1.10))
                b.add_ptap_rail(x_pt, yt - 0.38, x_pt + 0.76, yt + 0.38, yt)
                b.rect("M1", x_pt + 0.60, yt - 0.10, x_exit + 0.10, yt + 0.10)
            elif mnet.endswith(".vlsb"):
                # Keep Cb.MINUS -> vlsb M4 bus 100% LOCAL to CDAC (short ~8 um M3 riser, ZERO spine -> ~6 fF & 0 fF P/N mismatch!)
                x_v = snap(x_exit + (-0.66 if side == "L" else 0.66) * (sidx // 2))
                b.rect("M1", min(x_exit, x_v) - 0.10, yt - 0.10, max(x_exit, x_v) + 0.10, yt + 0.10)
                b.via_pad("V1", "M1", "M2", x_v, yt)
                b.via_pad("V2", "M2", "M3", x_v, yt)
                vlsb_cb_m3_pts[mnet].append((x_v, yt))
            else:
                x_v = snap(x_exit + (-0.66 if side == "L" else 0.66) * (sidx // 2))
                b.rect("M1", min(x_exit, x_v) - 0.10, yt - 0.10, max(x_exit, x_v) + 0.10, yt + 0.10)
                b.via_pad("V1", "M1", "M2", x_v, yt)
                b.direct_spine_pts[mnet].append(("M2", x_v, yt))

    vtop_nets = sorted((n for n in cdac_m4_plus if "vtop" in n), key=lambda n: 0 if "_p" in n else 1)
    vlsb_nets = sorted((n for n in cdac_m4_plus if "vtop" not in n), key=lambda n: 0 if "dacn" in n.lower() else 1)
    # Rev3: Place vtop_p (left) and vtop_n (right) on IDENTICAL Y=y_m4_bot with ZERO Left/Right M3 spines!
    # Connect directly UP on M3 from Xcmp.Xminp/Xminn gate pins (just ~4 um below y_m4_bot!) -> V3 -> M4!
    # Also route vtop_p/vtop_n M4 strictly disjoint in X (using y_m4_bot and y_m4_bot+0.72 only if X intervals overlap).
    vtp_gx, vtp_gy = vtop_gate_pins["vtop_p"]
    vtn_gx, vtn_gy = vtop_gate_pins["vtop_n"]
    xs_p_all = [p[0] for p in cdac_m4_plus["vtop_p"]] + [vtp_gx]
    xs_n_all = [p[0] for p in cdac_m4_plus["vtop_n"]] + [vtn_gx]
    disjoint_vtop = (max(xs_p_all) + 0.60 < min(xs_n_all))
    for pnet in vtop_nets:
        pts = cdac_m4_plus[pnet]
        gx, gy = vtop_gate_pins[pnet]
        ym4 = y_m4_bot if (disjoint_vtop or pnet == "vtop_p") else snap(y_m4_bot + 0.72)
        xs = [p[0] for p in pts] + [gx]
        for ax, py in pts:
            b.rect("M4", ax - 0.15, ym4 - 0.15, ax + 0.15, py + 0.12)
        b.rect("M4", min(xs) - 0.15, ym4 - 0.15, max(xs) + 0.15, ym4 + 0.15)
        # Direct short vertical M3 riser from Xcmp input PMOS gate straight UP over M1 VDD rail to V3 -> M4!
        b.rect("M3", gx - 0.12, gy - 0.12, gx + 0.12, ym4 + 0.12)
        b.via_pad("V3", "M3", "M4", gx, ym4)
    print(f"  Rev3 direct vtop risers: disjoint_M4={disjoint_vtop}, vtop_p@x={vtp_gx:.2f} (max={max(xs_p_all):.2f}), vtop_n@x={vtn_gx:.2f} (min={min(xs_n_all):.2f})")

    y_m4_top = snap(y_dac_top + 0.65)
    # Place vlsb_p (left) and vlsb_n (right) at IDENTICAL Y=y_m4_top (disjoint in X -> exact P/N symmetry!)
    for pnet in vlsb_nets:
        pts = cdac_m4_plus[pnet]
        ym4 = y_m4_top
        xs = [p[0] for p in pts]
        for ax, py in pts:
            b.rect("M4", ax - 0.15, py - 0.12, ax + 0.15, ym4 + 0.15)
        for xv, yv in vlsb_cb_m3_pts.get(pnet, []):
            b.rect("M3", xv - 0.12, min(yv, ym4) - 0.12, xv + 0.12, max(yv, ym4) + 0.12)
            b.via_pad("V3", "M3", "M4", xv, ym4)
            xs.append(xv)
        b.rect("M4", min(xs) - 0.15, ym4 - 0.15, max(xs) + 0.15, ym4 + 0.15)

    y_cur = snap(y_m4_top + TRK_PITCH + 0.65)  # saves 1 track height too!
    print(f"  zone CDAC: y={y_dac0:.1f}->{y_cur:.1f}")

    # --- ZONE 4: Matched-Gate VREF DACDRV_PN (directly below sar_logic_slice!) ---
    y_cur, _, dac_gate_m3 = place_dacdrv_band(
        "DACDRV_PN", "vref",
        grouped_n["DACDRV_P"] + grouped_n["DACDRV_N"],
        grouped_p["DACDRV_P"] + grouped_p["DACDRV_N"],
        X_L0, y_cur,
    )
    y_cur = snap(y_cur + 0.20)  # LOGIC_IFACE sits between VREF NWell and sar_logic_slice (>10 um NW.b1!)

    # --- ZONE 5 (NORTH): LibreLane-hardened sg13cmos5l_stdcell sar_logic_slice (160 x 32 um) ---
    # CRITICAL LVS FIX: Extend South M2 pins OUTWARD to y_sl - 0.35 (OUTSIDE sar_logic_slice!)
    # BEFORE dropping V2->M3 so V2/M3 NEVER touches internal M3 routing inside sar_logic_slice!
    x_sl = X_L0
    bot_gate_xs = [(pts[0][0], net) for net, pts in dac_gate_m3.items()]
    log_top_m2: dict[str, list[tuple[float, float]]] = defaultdict(list)
    log_jog_m2: list[tuple[float, float, float]] = []
    iface_ivs = []
    for nm, px_rel, py_rel in log_south_pins:
        xa = snap(x_sl + px_rel)
        xsafe = xa
        for shift in (0.0, 0.56, -0.56, 1.12, -1.12):
            xt = snap(xa + shift)
            if all(nnet == nm or abs(xt - xn) >= 0.54 for xn, nnet in bot_gate_xs):
                xsafe = xt
                break
        log_jog_m2.append((xa, xsafe, py_rel))
        xs_pair = [xsafe] + [p[0] for p in dac_gate_m3.get(nm, [])]
        lo, hi = min(xs_pair), max(xs_pair)
        if nm not in dac_to_logic_nets:
            lo = min(lo, X_LEFT_EXIT) if net_side(nm) == "L" else lo
            hi = max(hi, X_RIGHT_EXIT) if net_side(nm) == "R" else hi
        iface_ivs.append((nm, lo, hi))
        log_top_m2[nm].append((xsafe, py_rel))
    _, n_if = pack_intervals(iface_ivs, gap=0.68)
    y_if0 = snap(y_cur + 0.35)
    y_if1 = snap(y_if0 + max(1, n_if) * TRK_PITCH + 0.30)
    y_vss_bar_bot = snap(y_if1 + 0.60)
    y_sl = snap(y_vss_bar_bot + 0.70)
    y_south_via = snap(y_sl - 0.36)  # strictly OUTSIDE sar_logic_slice (0.36 um below South edge!)

    b.top.insert(pya.CellInstArray(log_dst.cell_index(), pya.Trans(g5(x_sl), g5(y_sl))))

    # Extend every South pin straight DOWN on M2 from y_sl+py_rel to y_south_via (and jog on M2 at y_south_via!)
    for xa, xsafe, py_rel in log_jog_m2:
        ya = snap(y_sl + py_rel)
        b.rect("M2", xa - 0.12, y_south_via - 0.12, xa + 0.12, ya + 0.12)
        if xsafe != xa:
            b.rect("M2", min(xa, xsafe) - 0.12, y_south_via - 0.12, max(xa, xsafe) + 0.12, y_south_via + 0.12)
    log_top_m2_abs: dict[str, list[tuple[float, float]]] = {
        nm: [(x, y_south_via) for (x, _) in pts]
        for nm, pts in log_top_m2.items()
    }
    b.channels.append({
        "name": "LOGIC_IFACE", "y_ch0": y_if0, "y_ch1": y_if1,
        "bot_pins": defaultdict(list), "bot_pins_m3": dac_gate_m3,
        "top_pins": defaultdict(list), "top_pins_m2": log_top_m2_abs,
        "y_n_rail": None, "y_p_rail": None, "pbulk": None,
    })

    y_top_slice = snap(y_sl + LOG_H + 2.15)
    print(f"  zone LOGIC_IFACE (n_if={n_if}): y={y_if0:.1f}->{y_if1:.1f}; sar_logic_slice: y={y_sl:.1f}->{y_sl+LOG_H:.1f}, total_H={y_top_slice:.1f}")

    # ========================================================================
    # GLOBAL M2 CHANNEL + LEFT/RIGHT M3 SPINE ROUTER + M4 POWER TRUNKS
    # ========================================================================
    net_chans: dict[str, set[int]] = defaultdict(set)
    for cidx, ch in enumerate(b.channels):
        for net in set(ch["bot_pins"]) | set(ch["top_pins"]) | set(ch.get("bot_pins_m3", {})) | set(ch.get("top_pins_m2", {})):
            net_chans[net].add(cidx)
    global_nets = {
        net for net in set(net_chans) | set(b.direct_spine_pts) | port_set
        if (len(net_chans[net]) > 1 or net in b.direct_spine_pts or net in port_set)
        and net not in bc_local_bridge_nets
    }
    bc_bridge_yt: dict[str, list[tuple[float, float]]] = defaultdict(list)

    spine_anchors_l: dict[str, list[tuple[str, float, float]]] = defaultdict(list)
    spine_anchors_r: dict[str, list[tuple[str, float, float]]] = defaultdict(list)

    # Strengthen power rail connection (double vias nx=2 + thicker 0.56 um M1 rails -> < 20 Ohm!)
    for ch in b.channels:
        if ch.get("y_n_rail") is not None:
            yr = ch["y_n_rail"]
            b.rect("M1", X_L0, yr - 0.24, X_RIGHT_EXIT + 0.30, yr + 0.24)
            b.via_pad("V1", "M1", "M2", X_RIGHT_EXIT, yr, nx=2, ny=1)
            spine_anchors_r["vss"].append(("M2", X_RIGHT_EXIT, yr))
        if ch.get("y_p_rail") is not None and ch.get("pbulk"):
            yr = ch["y_p_rail"]
            pnet = ch["pbulk"]
            b.rect("M1", X_L0, yr - 0.24, X_RIGHT_EXIT + 0.30, yr + 0.24)
            b.via_pad("V1", "M1", "M2", X_RIGHT_EXIT, yr, nx=2, ny=1)
            spine_anchors_r[pnet].append(("M2", X_RIGHT_EXIT, yr))

    for ch in b.channels:
        bot_m1 = ch["bot_pins"]
        bot_m3 = ch.get("bot_pins_m3", {})
        top_m1 = ch["top_pins"]
        top_m2 = ch.get("top_pins_m2", {})
        lbx = ch.get("local_bridge_x", {})
        all_nets = set(bot_m1) | set(bot_m3) | set(top_m1) | set(top_m2)
        ivs = []
        for net in all_nets:
            xs = [p[0] for p in bot_m1.get(net, []) + bot_m3.get(net, []) + top_m1.get(net, []) + top_m2.get(net, [])]
            if net in lbx:
                xs.append(lbx[net])
            x_lo, x_hi = min(xs), max(xs)
            if net in global_nets:
                if net_side(net) == "L":
                    x_lo = min(x_lo, X_LEFT_EXIT)
                else:
                    x_hi = max(x_hi, X_RIGHT_EXIT)
            ivs.append((net, x_lo, x_hi))
        trk_map, _ = pack_intervals(ivs, gap=0.68)
        y_ch0 = ch["y_ch0"]
        for net in all_nets:
            yt = snap(y_ch0 + trk_map[net] * TRK_PITCH)
            b1_pts = bot_m1.get(net, [])
            b3_pts = bot_m3.get(net, [])
            t1_pts = top_m1.get(net, [])
            t2_pts = top_m2.get(net, [])
            xs = [p[0] for p in b1_pts + b3_pts + t1_pts + t2_pts]
            if net in lbx:
                xs.append(lbx[net])
            x_lo, x_hi = min(xs), max(xs)
            if net in global_nets:
                if net_side(net) == "L":
                    x_lo = min(x_lo, X_LEFT_EXIT)
                else:
                    x_hi = max(x_hi, X_RIGHT_EXIT)
            b.rect("M2", x_lo - 0.20, yt - 0.12, x_hi + 0.20, yt + 0.12)
            if net in lbx:
                bc_bridge_yt[net].append((lbx[net], yt))
            for px, py in b1_pts:
                b.via_pad("V1", "M1", "M2", px, py)
                b.via_pad("V2", "M2", "M3", px, py)
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            for px, py in b3_pts:
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            for px, py in t1_pts:
                b.via_pad("V1", "M1", "M2", px, py)
                b.via_pad("V2", "M2", "M3", px, py)
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            for px, py in t2_pts:
                # sar_logic_slice South pin is ALREADY on M2 -> drop via V2 to M3 down to yt!
                b.via_pad("V2", "M2", "M3", px, py)
                b.rect("M3", px - 0.12, min(py, yt) - 0.12, px + 0.12, max(py, yt) + 0.12)
                b.via_pad("V2", "M2", "M3", px, yt)
            if net in global_nets:
                if net_side(net) == "L":
                    spine_anchors_l[net].append(("M2", X_LEFT_EXIT, yt))
                else:
                    spine_anchors_r[net].append(("M2", X_RIGHT_EXIT, yt))

    # Emit short local vertical M3 bridges connecting BOOT_COMP_N <-> BOOT_COMP_P directly (zero spine!)
    for net, pts in bc_bridge_yt.items():
        if len(pts) == 2:
            x0, y0 = pts[0]
            x1, y1 = pts[1]
            assert abs(x0 - x1) < 1e-6
            b.via_pad("V2", "M2", "M3", x0, y0)
            b.via_pad("V2", "M2", "M3", x0, y1)
            b.rect("M3", x0 - 0.12, min(y0, y1) - 0.12, x0 + 0.12, max(y0, y1) + 0.12)

    for net, dpts in b.direct_spine_pts.items():
        if net_side(net) == "L":
            spine_anchors_l[net].extend(dpts)
        else:
            spine_anchors_r[net].extend(dpts)

    # North pins of sar_logic_slice (d11..d0, eoc, mode_8b):
    # CRITICAL LVS FIX: Extend M2 UPWARD out of sar_logic_slice to y_north_via = y_sl + LOG_H + 0.35
    # BEFORE dropping V2->M3->V3->M4 at y_pin = y_top_slice - 0.45 so V2/M3 NEVER touches internal M3!
    north_logic_ports = {nm for nm, _, _ in log_north_pins}
    y_north_via = snap(y_sl + LOG_H + 0.38)
    for nm, px_rel, py_rel in log_north_pins:
        xa = snap(x_sl + px_rel)
        ya = snap(y_sl + py_rel)
        y_pin = snap(y_top_slice - 0.45)
        b.rect("M2", xa - 0.12, ya - 0.12, xa + 0.12, y_north_via + 0.12)
        b.via_pad("V2", "M2", "M3", xa, y_north_via)
        b.rect("M3", xa - 0.12, y_north_via - 0.12, xa + 0.12, y_pin + 0.12)
        b.via_pad("V3", "M3", "M4", xa, y_pin)
        b.rect("M4P", xa - 0.20, y_pin - 0.20, xa + 0.20, y_pin + 0.20)
        b.top.shapes(b.L["M4P"]).insert(pya.Text(nm, g5(xa), g5(y_pin)))
        b.top.shapes(b.L["M4T"]).insert(pya.Text(nm, g5(xa), g5(y_pin)))

    # Pack LEFT and RIGHT vertical M3 spines
    ivs_l, ivs_r = [], []
    for net, pts in spine_anchors_l.items():
        ys = [p[2] for p in pts]
        if net in port_set and net not in north_logic_ports:
            ys.append(1.20 if net in ("vin_p", "vin_n") else snap(y_top_slice - 0.50))
        ivs_l.append((net, min(ys), max(ys)))
    for net, pts in spine_anchors_r.items():
        ys = [p[2] for p in pts]
        if net in port_set and net not in north_logic_ports:
            ys.append(1.20 if net in ("vin_p", "vin_n") else snap(y_top_slice - 0.50))
        ivs_r.append((net, min(ys), max(ys)))

    l_trk_map, n_l_trks = pack_intervals(ivs_l, gap=0.70)
    r_trk_map, n_r_trks = pack_intervals(ivs_r, gap=0.70)

    def emit_spines(side: str, ivs: list, trk_map: dict, anchors: dict):
        for net, _, _ in ivs:
            xs_m3 = snap((X_LEFT_EXIT - 1.60 - trk_map[net] * TRK_PITCH) if side == "L" else (X_RIGHT_EXIT + 1.60 + trk_map[net] * TRK_PITCH))
            pts = anchors[net]
            ys = [p[2] for p in pts]
            if net in port_set and net not in north_logic_ports:
                ys.append(1.20 if net in ("vin_p", "vin_n") else snap(y_top_slice - 0.50))
            b.rect("M3", xs_m3 - 0.12, min(ys) - 0.20, xs_m3 + 0.12, max(ys) + 0.20)
            for lk, px, py in pts:
                if lk == "M4":
                    b.rect("M4", min(px, xs_m3) - 0.15, py - 0.15, max(px, xs_m3) + 0.15, py + 0.15)
                    b.via_pad("V3", "M3", "M4", xs_m3, py)
                else:
                    b.rect("M2", min(px, xs_m3) - 0.20, py - 0.12, max(px, xs_m3) + 0.20, py + 0.12)
                    b.via_pad("V2", "M2", "M3", xs_m3, py)
            if net in port_set and net not in ("vdd", "vref", "vss") and net not in north_logic_ports:
                y_pin = 1.20 if net in ("vin_p", "vin_n") else snap(y_top_slice - 0.50)
                b.via_pad("V3", "M3", "M4", xs_m3, y_pin)
                b.rect("M4P", xs_m3 - 0.20, y_pin - 0.20, xs_m3 + 0.20, y_pin + 0.20)
                b.top.shapes(b.L["M4P"]).insert(pya.Text(net, g5(xs_m3), g5(y_pin)))
                b.top.shapes(b.L["M4T"]).insert(pya.Text(net, g5(xs_m3), g5(y_pin)))

    emit_spines("L", ivs_l, l_trk_map, spine_anchors_l)
    emit_spines("R", ivs_r, r_trk_map, spine_anchors_r)

    # 2.40 um vertical M4 power trunks (vss, vdd, vref) + connect sar_logic_slice M4 stripes cleanly on M4 above y_sl+LOG_H!
    x_right_max = snap(X_RIGHT_EXIT + 1.60 + max(1, n_r_trks) * TRK_PITCH)
    x_pwr0 = snap(x_right_max + 1.60)
    trunk_xc = {}
    for idx, pnet in enumerate(("vss", "vdd", "vref")):
        xp = snap(x_pwr0 + idx * 3.00)
        xc_m4 = snap(xp + 1.20)
        trunk_xc[pnet] = xc_m4
        b.rect("M4", xp, 0.0, xp + 2.40, y_top_slice)
        b.rect("M4P", xp, 0.0, xp + 2.40, 2.0)
        b.top.shapes(b.L["M4P"]).insert(pya.Text(pnet, g5(xc_m4), g5(1.0)))
        b.top.shapes(b.L["M4T"]).insert(pya.Text(pnet, g5(xc_m4), g5(1.0)))
        xs_m3 = snap(X_RIGHT_EXIT + 1.60 + r_trk_map[pnet] * TRK_PITCH)
        seen_y = []
        for lk, _, yt in spine_anchors_r[pnet]:
            if lk == "M2" and all(abs(yt - sy) >= 0.60 for sy in seen_y):
                seen_y.append(yt)
                b.rect("M2", xs_m3 - 0.20, yt - 0.14, xc_m4 + 0.20, yt + 0.14)
                b.via_pad("V2", "M2", "M3", xc_m4, yt, nx=2, ny=1)
                b.via_pad("V3", "M3", "M4", xc_m4, yt, nx=2, ny=1)

    # Tie sar_logic_slice vertical M4 VGND (vss) stripes BELOW y_sl (zero crossing!) and VPWR (vdd) stripes ABOVE y_sl+LOG_H!
    y_bar_vss = y_vss_bar_bot
    y_bar_vdd = snap(y_sl + LOG_H + 0.80)
    vss_xs = [x_sl + x1 for sn, x1, _, _, _ in stripe_nets if sn == "vss"]
    vdd_xs = [x_sl + x1 for sn, x1, _, _, _ in stripe_nets if sn == "vdd"]
    for sn, x1, y1, x2, y2 in stripe_nets:
        if sn == "vss":
            b.rect("M4", x_sl + x1, y_bar_vss - 0.35, x_sl + x2, y_sl + y1 + 0.15)
        else:
            b.rect("M4", x_sl + x1, y_sl + y2 - 0.15, x_sl + x2, y_bar_vdd + 0.35)
    # vss tie-bar (below sar_logic_slice) runs straight right on M4 to vss trunk (leftmost trunk -> zero M4 crossings!)
    b.rect("M4", min(vss_xs), y_bar_vss - 0.35, trunk_xc["vss"] + 0.60, y_bar_vss + 0.35)
    # vdd tie-bar (above sar_logic_slice) jumps cleanly under vss trunk via wide 2x2 M2 bridge (low R!)
    x_vdd_jump = snap(x_pwr0 - 1.05)
    b.rect("M4", min(vdd_xs), y_bar_vdd - 0.35, x_vdd_jump + 0.45, y_bar_vdd + 0.35)
    b.via_pad("V3", "M3", "M4", x_vdd_jump, y_bar_vdd, nx=2, ny=1)
    b.via_pad("V2", "M2", "M3", x_vdd_jump, y_bar_vdd, nx=2, ny=1)
    b.rect("M2", x_vdd_jump - 0.40, y_bar_vdd - 0.25, trunk_xc["vdd"] + 0.40, y_bar_vdd + 0.25)
    b.via_pad("V2", "M2", "M3", trunk_xc["vdd"], y_bar_vdd, nx=2, ny=1)
    b.via_pad("V3", "M3", "M4", trunk_xc["vdd"], y_bar_vdd, nx=2, ny=1)

    x_min_gds = snap(X_LEFT_EXIT - 1.60 - max(1, n_l_trks) * TRK_PITCH - 1.20)
    x_max_gds = snap(x_pwr0 + 3 * 3.00)
    b.top.transform(pya.Trans(-g5(x_min_gds), 0))
    total_w = snap(x_max_gds - x_min_gds)
    b.rect("PRB", 0.0, 0.0, total_w, y_top_slice)

    # Export 100% FLAT exact CDL (analog FE + flattened sg13cmos5l_stdcell FETs -> strict flat LVS!)
    pin_orders = parse_stdcell_cdl_pin_order(STDCELL_CDL)
    log_cdl_insts = pnlv_to_cdl_insts(LOGIC_PNLV, pin_orders)
    # Parse stdcell bodies for exact flat expansion
    std_bodies: dict[str, tuple[list[str], list[str]]] = {}
    cur_sc = None
    for ln in STDCELL_CDL.read_text().splitlines():
        s = ln.strip()
        if not s or s.startswith("*"):
            continue
        if s.upper().startswith(".SUBCKT "):
            toks = s.split()
            cur_sc = (toks[1], toks[2:], [])
            std_bodies[toks[1]] = (toks[2:], cur_sc[2])
        elif s.upper().startswith(".ENDS"):
            cur_sc = None
        elif cur_sc is not None:
            cur_sc[2].append(s)

    cdl_lines = [
        "* 100% FLAT Hybrid CDL for strict flat KLayout LVS (analog FE + flattened sg13cmos5l_stdcell)",
        f".SUBCKT sar_async_slice_1v2 {' '.join(ports)}",
    ]
    dev_i = 0
    for p in fe_prims:
        if p["kind"] in ("nmos", "pmos", "nmosHV", "pmosHV"):
            mdl = p["model"]
            cdl_lines.append(f"M{dev_i} {p['d']} {p['g']} {p['s']} {p['b']} {mdl} w={p['w_u']:.4f}u l={p['l_u']:.4f}u ng={p['ng']} m=1")
            dev_i += 1
        elif p["kind"] == "cap_cmomi":
            for _ in range(p["m"]):
                cdl_lines.append(f"Ccap{dev_i} {p['plus']} {p['minus']} cap_cmomi w={p['w_u']:.4f}u l={p['l_u']:.4f}u m=1")
                dev_i += 1
    for xln in log_cdl_insts:
        toks = xln.split()
        inst, cell, nets = toks[0], toks[-1], toks[1:-1]
        sc_ports, sc_body = std_bodies[cell]
        pmap = dict(zip(sc_ports, nets))
        for bl in sc_body:
            bt = bl.split()
            if bt[0][0].upper() == "M":
                n4 = [pmap.get(n, f"{inst}.{n}") for n in bt[1:5]]
                cdl_lines.append(f"M{dev_i} " + " ".join(n4) + " " + " ".join(bt[5:]))
                dev_i += 1
    cdl_lines.append(".ENDS sar_async_slice_1v2")
    out_cdl = PROJ / "layout/sar_async_slice_1v2_hybrid.cdl"
    out_cdl.write_text("\n".join(cdl_lines) + "\n")

    out_gds = PROJ / "layout/sar_async_slice_1v2.gds"
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    b.ly.write(str(out_gds), opts)

    used_layers = []
    for li in b.ly.layer_indices():
        info = b.ly.get_info(li)
        cnt = sum(c.shapes(li).size() for c in b.ly.each_cell())
        if cnt:
            used_layers.append((info.layer, info.datatype, cnt))
    forbidden = [(l, d, c) for l, d, c in used_layers if (l, d) in ((126, 0), (126, 2), (126, 25), (67, 0), (134, 0), (160, 0), (36, 0))]
    summary = {
        "gds": str(out_gds.relative_to(PROJ)),
        "cdl": str(out_cdl.relative_to(PROJ)),
        "outline_um": [total_w, y_top_slice],
        "area_mm2": round(total_w * y_top_slice * 1e-6, 5),
        "n_fe_fets": len(fets),
        "n_logic_stdcells": len(log_cdl_insts),
        "n_left_m3_spines": n_l_trks,
        "n_right_m3_spines": n_r_trks,
        "forbidden_layers_count": len(forbidden),
        "forbidden_layers": forbidden,
    }
    (PROJ / "layout/sar_slice_build_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    assert len(forbidden) == 0, f"Forbidden TT27a layers: {forbidden}"


if __name__ == "__main__":
    build_hybrid_sar_slice()
