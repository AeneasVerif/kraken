#!/usr/bin/env python3
"""
Top-Level Physical Connectivity & Zero-Short/Zero-Open Verifier for `tt_um_tt27a_fast_adc.gds`
Uses KLayout's real `LayoutToNetlist` over Metal2/Via2/Metal3/Via3/Metal4 (plus M1/V1 inside sub-macros)
to mathematically prove:
  - 43/43 official TT27a North digital pins -> exact dig_backend ports (0 opens, 0 shorts)
  -  6/6  official TT27a South analog pins ua[0..5] -> analog_support + ALL 4 SAR slices (0 opens, 0 shorts)
  - VDPWR -> all 5 M4 stripes + dig_backend VPWR + SRAM VDD! & VDDARRAY! + analog_support vdd + sar_slice_0..3 vdd
  - VGND  -> all 5 M4 stripes + dig_backend VGND + SRAM VSS! + analog_support vss + sar_slice_0..3 vss
  - 18/18 dig_backend <-> analog_support control/RO/vernier nets (0 opens, 0 shorts)
  -  4/4  analog_support ph0..3 -> sar_slice_0..3.samp clock nets (0 opens, 0 shorts)
  - 53/53 dig_backend <-> sar_slice_0..3 (mode_8b to all 4 slices, eoc0..3, s0..3_d[11:0]) (0 opens, 0 shorts)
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
TT_TPL_DIR = Path(os.environ.get("TT_TPL_DIR", str(PROJ / "pnr/tt_templates")))
TEMPLATE_DEF = TT_TPL_DIR / "ihp_tt_block_4x2_pgvdd.def"
SRAM_LEF = PDK5L / "libs.ref/sg13cmos5l_sram/lef/RM_IHPSG13_1P_256x16_c2_bm_bist.lef"

TOP_GDS = PROJ / "layout/tt_um_tt27a_fast_adc.gds"
_dig_tag = os.environ.get("DIG_RUN_TAG", "v15_rev4")
_dig_run = PROJ / "pnr/dig_backend/runs" / _dig_tag
_dig_gds_list = sorted(_dig_run.glob("*-klayout-streamout/tt_um_tt27a_fast_adc_dig.klayout.gds"))
if not _dig_gds_list:
    raise FileNotFoundError(f"Missing digital backend GDS under {_dig_run}")
DIG_GDS = _dig_gds_list[-1]
SUP_GDS = PROJ / "layout/tt27a_analog_support.gds"
SLICE_GDS = PROJ / "layout/sar_async_slice_1v2.gds"

sys.path.insert(0, str(PROJ / "layout"))
from build_tt27a_top import (  # noqa: E402
    g5, snap, parse_template_def_pins, read_top_labels,
    inspect_dig_pdn_and_sram, parse_sram_power_rects,
)


def main():
    assert TOP_GDS.is_file(), f"Missing {TOP_GDS}"
    ly = pya.Layout()
    ly.read(str(TOP_GDS))
    top = ly.top_cell()

    # Extract exact placed macro coordinates directly from tt_um_tt27a_fast_adc.gds (zero hardcoded offsets!)
    dig_ly = pya.Layout(); dig_ly.read(str(DIG_GDS))
    DIG_W = snap(dig_ly.top_cell().bbox().to_dtype(dig_ly.dbu).width())
    X_DIG, Y_DIG = 0.00, 10.00
    X_SUP, Y_SUP = None, None
    slc_pts = []
    for inst in top.each_inst():
        cn = inst.cell.name
        tr = inst.trans
        if cn.startswith("dig__"):
            Y_DIG = snap(tr.disp.y * ly.dbu)
            X_DIG = snap(tr.disp.x * ly.dbu - DIG_W)
        elif cn.startswith("sup__"):
            X_SUP, Y_SUP = snap(tr.disp.x * ly.dbu), snap(tr.disp.y * ly.dbu)
        elif cn.startswith("slc__"):
            slc_pts.append((snap(tr.disp.x * ly.dbu), snap(tr.disp.y * ly.dbu)))
    assert X_SUP is not None and len(slc_pts) == 4, f"Missing instances: sup={X_SUP}, slc={slc_pts}"
    # Sort slices to match build_tt27a_top: bottom-left (0), bottom-right (1), top-left (2), top-right (3)
    SLICE_POS = sorted(slc_pts, key=lambda p: (round(p[1], 0), round(p[0], 0)))
    t_dig_my = pya.Trans(2, True, g5(X_DIG + DIG_W), g5(Y_DIG))

    tpl_pins = parse_template_def_pins(TEMPLATE_DEF)
    dig_labels = read_top_labels(DIG_GDS)
    sup_labels = read_top_labels(SUP_GDS)
    slc_labels = read_top_labels(SLICE_GDS)
    dig_pdn, sram_tr_local = inspect_dig_pdn_and_sram(DIG_GDS)
    sram_pwr_rects = parse_sram_power_rects(SRAM_LEF)
    t_sram_top = t_dig_my * sram_tr_local

    # Build expected physical net -> list of (layer_num, x_um, y_um, desc) terminal probe points!
    expected: dict[str, list[tuple[int, float, float, str]]] = defaultdict(list)

    # 1. 43 North digital pins
    for pname, _, x1, y1, x2, y2 in tpl_pins:
        expected[pname].append((50, snap(0.5 * (x1 + x2)), snap(0.5 * (y1 + y2)), f"top:{pname}"))
        l_d, px_d, py_d = dig_labels[pname][0]
        expected[pname].append((l_d, snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d), f"dig:{pname}"))

    # 2. 6 South analog pins ua[0..5]
    ua_names = ["vin_p", "vin_n", "vref", "rc_in", "atest", "rc_out"]
    for i, anet in enumerate(ua_names):
        xc = snap(189.54 - 24.48 * i + 1.50)
        expected[f"ua[{i}]_{anet}"].append((50, xc, 0.50, f"top:ua[{i}]"))
        if anet in ("vin_p", "vin_n", "vref"):
            if anet == "vref":
                l_s, px_s, py_s = sup_labels["vref"][0]
                expected[f"ua[{i}]_{anet}"].append((l_s, snap(X_SUP + px_s), snap(Y_SUP + py_s), "sup:vref"))
            for sidx, (sx, sy) in enumerate(SLICE_POS):
                l_sl, px_sl, py_sl = slc_labels[anet][0]
                expected[f"ua[{i}]_{anet}"].append((l_sl, snap(sx + px_sl), snap(sy + py_sl), f"slc{sidx}:{anet}"))
        else:
            l_s, px_s, py_s = sup_labels[anet][0]
            expected[f"ua[{i}]_{anet}"].append((l_s, snap(X_SUP + px_s), snap(Y_SUP + py_s), f"sup:{anet}"))

    # 3. VDPWR & VGND (all 5 stripes + dig + SRAM VDD!/VDDARRAY!/VSS! + analog_support + all 4 SAR slices)
    for pnet, s_key, sl_key in [("VDPWR", "vdd", "vdd"), ("VGND", "vss", "vss")]:
        expected[pnet].append((50, snap(X_SUP + sup_labels[s_key][0][1]), snap(Y_SUP + 10.0), f"sup:{s_key}"))
        for sidx, (sx, sy) in enumerate(SLICE_POS):
            expected[pnet].append((50, snap(sx + slc_labels[sl_key][0][1]), snap(sy + 10.0), f"slc{sidx}:{sl_key}"))
    # Dig VPWR/VGND stripes
    for pnet, x1_d, x2_d in dig_pdn:
        xc_t = snap(X_DIG + DIG_W - 0.5 * (x1_d + x2_d))
        expected[pnet].append((50, xc_t, snap(Y_DIG + 50.0), f"dig_pdn:{pnet}@{xc_t:.1f}"))
    # SRAM VDD!, VDDARRAY!, VSS! probe points (sample 3 columns each: West, Center, East)
    for spn, pnet in [("VDD!", "VDPWR"), ("VDDARRAY!", "VDPWR"), ("VSS!", "VGND")]:
        boxes = sorted(
            [pya.Box(g5(r[0]), g5(r[1]), g5(r[2]), g5(r[3])).transformed(t_sram_top) for r in sram_pwr_rects[spn]],
            key=lambda b: b.left,
        )
        for bi in (0, len(boxes) // 2, len(boxes) - 1):
            b = boxes[bi]
            expected[pnet].append((50, snap(b.center().x * 1e-3), snap(b.center().y * 1e-3), f"sram:{spn}#{bi}"))

    # 4. 18 dig_backend <-> analog_support control/RO/vernier nets
    dig_to_sup = [
        ("ana_vernier[4]", "v4"), ("ana_vernier[3]", "v3"), ("ana_vernier[2]", "v2"),
        ("ana_vernier[1]", "v1"), ("ana_vernier[0]", "v0"), ("ana_ext_clk", "ext_clk"),
        ("ana_ena", "ena"), ("ana_rst_n", "rst_n"), ("ana_sel_ro", "sel_ro"),
        ("ana_mode_1x", "mode_1x"), ("ana_clk_div4", "clk_div4"), ("ana_ets_trig", "ets_trig"),
        ("ana_ets_en", "ets_en"), ("ana_atest_sel[0]", "atest_s0"), ("ana_atest_sel[1]", "atest_s1"),
        ("ana_ro_trim[1]", "ro_b1"), ("ana_ro_trim[2]", "ro_b2"), ("ana_ro_trim[0]", "ro_b0"),
    ]
    for dname, sname in dig_to_sup:
        l_d, px_d, py_d = dig_labels[dname][0]
        l_s, px_s, py_s = sup_labels[sname][0]
        expected[f"im:{dname}"].append((l_d, snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d), f"dig:{dname}"))
        expected[f"im:{dname}"].append((l_s, snap(X_SUP + px_s), snap(Y_SUP + py_s), f"sup:{sname}"))

    # 5. 4 analog_support ph0..3 -> sar_slice_0..3.samp
    for sidx, (sx, sy) in enumerate(SLICE_POS):
        l_s, px_s, py_s = sup_labels[f"ph{sidx}"][0]
        l_sl, px_sl, py_sl = slc_labels["samp"][0]
        expected[f"im:ph{sidx}"].append((l_s, snap(X_SUP + px_s), snap(Y_SUP + py_s), f"sup:ph{sidx}"))
        expected[f"im:ph{sidx}"].append((l_sl, snap(sx + px_sl), snap(sy + py_sl), f"slc{sidx}:samp"))

    # 6. 53 dig_backend <-> sar_slice_0..3 (mode_8b broadcast to all 4, eoc0..3, s0..3_d[11:0])
    l_d, px_d, py_d = dig_labels["ana_mode_8b"][0]
    expected["im:ana_mode_8b"].append((l_d, snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d), "dig:ana_mode_8b"))
    for sidx, (sx, sy) in enumerate(SLICE_POS):
        l_sl, px_sl, py_sl = slc_labels["mode_8b"][0]
        expected["im:ana_mode_8b"].append((l_sl, snap(sx + px_sl), snap(sy + py_sl), f"slc{sidx}:mode_8b"))
        l_d, px_d, py_d = dig_labels[f"s_eoc[{sidx}]"][0]
        l_sl, px_sl, py_sl = slc_labels["eoc"][0]
        expected[f"im:s_eoc[{sidx}]"].append((l_d, snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d), f"dig:s_eoc[{sidx}]"))
        expected[f"im:s_eoc[{sidx}]"].append((l_sl, snap(sx + px_sl), snap(sy + py_sl), f"slc{sidx}:eoc"))
        for k in range(12):
            l_d, px_d, py_d = dig_labels[f"s{sidx}_d[{k}]"][0]
            l_sl, px_sl, py_sl = slc_labels[f"d{k}"][0]
            expected[f"im:s{sidx}_d[{k}]"].append((l_d, snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d), f"dig:s{sidx}_d[{k}]"))
            expected[f"im:s{sidx}_d[{k}]"].append((l_sl, snap(sx + px_sl), snap(sy + py_sl), f"slc{sidx}:d{k}"))

    # Run KLayout LayoutToNetlist on the full M1..M4 + V1..V3 stack using DeepShapeStore + self-connect!
    print(f"Flattening in-memory copy and running KLayout LayoutToNetlist across full {TOP_GDS.name} ({len(expected)} expected nets)...")
    top.flatten(-1, True)
    dss = pya.DeepShapeStore()
    l2n = pya.LayoutToNetlist(dss)
    rm1 = pya.Region(top.begin_shapes_rec(ly.find_layer(8, 0)), dss)
    rv1 = pya.Region(top.begin_shapes_rec(ly.find_layer(19, 0)), dss)
    rm2 = pya.Region(top.begin_shapes_rec(ly.find_layer(10, 0)), dss)
    rv2 = pya.Region(top.begin_shapes_rec(ly.find_layer(29, 0)), dss)
    rm3 = pya.Region(top.begin_shapes_rec(ly.find_layer(30, 0)), dss)
    rv3 = pya.Region(top.begin_shapes_rec(ly.find_layer(49, 0)), dss)
    rm4 = pya.Region(top.begin_shapes_rec(ly.find_layer(50, 0)), dss)
    for r, n in [(rm1, "M1"), (rv1, "V1"), (rm2, "M2"), (rv2, "V2"), (rm3, "M3"), (rv3, "V3"), (rm4, "M4")]:
        l2n.register(r, n)
    l2n.connect(rm1); l2n.connect(rm2); l2n.connect(rm3); l2n.connect(rm4)
    l2n.connect(rm1, rv1); l2n.connect(rv1, rm2)
    l2n.connect(rm2, rv2); l2n.connect(rv2, rm3)
    l2n.connect(rm3, rv3); l2n.connect(rv3, rm4)
    l2n.extract_netlist()

    layer_map = {8: rm1, 10: rm2, 30: rm3, 50: rm4}
    opens = []
    missing_probes = []
    net_id_to_expected: dict[int, list[str]] = defaultdict(list)

    for net_name, probes in sorted(expected.items()):
        cids = {}
        for lnum, x_u, y_u, desc in probes:
            nobj = l2n.probe_net(layer_map[lnum], pya.DPoint(x_u, y_u))
            if nobj is None:
                missing_probes.append((net_name, desc, lnum, x_u, y_u))
            else:
                cids[desc] = nobj.cluster_id
        unique_ids = set(cids.values())
        if len(unique_ids) != 1 or len(cids) != len(probes):
            opens.append({"net": net_name, "clusters": cids})
        for cid in unique_ids:
            net_id_to_expected[cid].append(net_name)

    shorts = [{"cluster_id": cid, "shorted_nets": nlist} for cid, nlist in net_id_to_expected.items() if len(nlist) > 1]
    res = {
        "gds": str(TOP_GDS.relative_to(PROJ)),
        "total_expected_nets": len(expected),
        "total_probe_points": sum(len(v) for v in expected.values()),
        "n_missing": len(missing_probes),
        "n_opens": len(opens),
        "n_shorts": len(shorts),
        "missing_probes": len(missing_probes),
        "opens_count": len(opens),
        "shorts_count": len(shorts),
        "connectivity_pass": (len(missing_probes) == 0 and len(opens) == 0 and len(shorts) == 0),
        "missing_sample": missing_probes[:10],
        "opens_sample": opens[:10],
        "shorts_sample": shorts[:10],
    }
    (PROJ / "layout/tt27a_top_connectivity.json").write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    assert res["connectivity_pass"], f"Top-level connectivity FAILED: opens={len(opens)}, shorts={len(shorts)}, missing={len(missing_probes)}"
    print("TOP-LEVEL PHYSICAL CONNECTIVITY: 100% PASSED (0 OPENS, 0 SHORTS)!")


if __name__ == "__main__":
    main()
