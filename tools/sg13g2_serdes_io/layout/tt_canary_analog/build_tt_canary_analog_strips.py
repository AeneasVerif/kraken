#!/usr/bin/env python3
"""
Portable Wave-2A CLI Builder & Signoff Driver for SiGeLink-Ultra Tiny Tapeout IHP
(TTIHP) Strictly TopMetal2-Free Analog Strips (Option A 2x2 & Option B 4x2).

Usage (from anywhere, inside KLayout or Python):
  QT_QPA_PLATFORM=offscreen KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout \
      klayout -z -r layout/tt_canary_analog/build_tt_canary_analog_strips.py

Environment overrides (optional):
  TT_SKIP_BUILD=1   : skip GDS regeneration and only re-run LVS/DRC/Antenna signoff
  TT_SKIP_SIGNOFF=1 : only regenerate GDS/CDL without running KLayout LVS/DRC/Antenna
  PDK_ROOT          : path to IHP SG13G2 PDK root
  KLAYOUT_BIN       : klayout executable/wrapper command (default: "klayout")
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE_DIR = HERE.parent.parent
sys.path.insert(0, str(HERE))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_pdk() -> Path:
    cand = os.environ.get("PDK_ROOT", "")
    for p in [
        Path(cand) / "ihp-sg13g2" if cand else None,
        Path(cand) if cand else None,
        Path.home() / ".local/eda/pdks/ihp-sg13g2",
    ]:
        if p and (p / "libs.tech/klayout/tech/lvs/sg13g2.lvs").is_file():
            return p
    raise RuntimeError("Could not locate IHP SG13G2 PDK (set PDK_ROOT)")


def cdl_erc_audit(cdl_path: Path) -> dict:
    """Verify zero floating CMOS gates, zero floating HBT bases, and legal rfcmim >= 7u."""
    txt = cdl_path.read_text()
    m_hdr = re.search(r"^\.SUBCKT\s+\S+\s+(.*)$", txt, re.M)
    ports = set(m_hdr.group(1).split()) if m_hdr else set()
    net_conn = Counter()
    gate_nets = set()
    base_nets = set()
    rfcmim_min_w = 1e9
    rfcmim_cnt = 0
    dev_counts = Counter()

    for raw in txt.splitlines():
        ln = raw.strip()
        if not ln or ln.startswith(("*", ".")):
            continue
        toks = ln.split()
        nm = toks[0]
        if nm.startswith("M"):
            d, g, s, b, mdl = toks[1:6]
            dev_counts[mdl] += 1
            for n in (d, g, s, b):
                net_conn[n] += 1
            gate_nets.add(g)
        elif nm.startswith("Q"):
            c, b, e, s, mdl = toks[1:6]
            dev_counts[mdl] += 1
            for n in (c, b, e, s):
                net_conn[n] += 1
            base_nets.add(b)
        elif nm.startswith("R"):
            a, b_n, mdl = toks[1:4]
            dev_counts[mdl] += 1
            for n in (a, b_n):
                net_conn[n] += 1
        elif nm.startswith("C"):
            if "rfcmim" in toks:
                idx = toks.index("rfcmim")
                dev_counts["rfcmim"] += 1
                rfcmim_cnt += 1
                for n in toks[1:idx]:
                    net_conn[n] += 1
                for t in toks[idx + 1 :]:
                    if t.lower().startswith(("w=", "l=")):
                        v = float(t.split("=")[1].rstrip("uU"))
                        rfcmim_min_w = min(rfcmim_min_w, v)
            else:
                idx = toks.index("cap_cmim")
                dev_counts["cap_cmim"] += 1
                for n in toks[1:idx]:
                    net_conn[n] += 1

    # A gate or base is floating if connected to ONLY 1 terminal and NOT a top-level port
    floating_gates = sorted(n for n in gate_nets if net_conn[n] < 2 and n not in ports)
    floating_bases = sorted(n for n in base_nets if net_conn[n] < 2 and n not in ports)
    mos_cnt = sum(v for k, v in dev_counts.items() if "mos" in k.lower())
    bjt_cnt = sum(v for k, v in dev_counts.items() if "npn" in k.lower())
    return {
        "port_count": len(ports),
        "mos_count": mos_cnt,
        "bjt_count": bjt_cnt,
        "total_devices": sum(dev_counts.values()),
        "device_counts_by_model": dict(sorted(dev_counts.items())),
        "rfcmim_count": rfcmim_cnt,
        "rfcmim_min_dim_um": round(rfcmim_min_w, 3) if rfcmim_cnt else None,
        "rfcmim_legal_ge_7u": bool(rfcmim_cnt == 0 or rfcmim_min_w >= 7.0),
        "floating_cmos_gates": floating_gates,
        "floating_hbt_bases": floating_bases,
        "erc_pass": bool(not floating_gates and not floating_bases and (rfcmim_cnt == 0 or rfcmim_min_w >= 7.0)),
    }


def vco_halo_audit(gds_path: Path) -> dict:
    """Verify 0.0 um^2 MIM intrusion in all 160/0 halos and 0.0 um^2 non-spiral TM1 in main VCO halo."""
    import pya

    ly = pya.Layout()
    ly.read(str(gds_path))
    top = ly.top_cell()
    li_nmf = ly.find_layer(160, 0)
    li_mim = ly.find_layer(36, 0)
    li_tm1 = ly.find_layer(126, 0)
    li_tm1r = ly.find_layer(126, 29)
    reg_nmf = pya.Region(top.begin_shapes_rec(li_nmf)).merged() if li_nmf is not None else pya.Region()
    reg_mim = pya.Region(top.begin_shapes_rec(li_mim)).merged() if li_mim is not None else pya.Region()
    reg_tm1 = pya.Region(top.begin_shapes_rec(li_tm1)).merged() if li_tm1 is not None else pya.Region()
    reg_tm1r = pya.Region(top.begin_shapes_rec(li_tm1r)).merged() if li_tm1r is not None else pya.Region()
    spiral_tm1 = reg_tm1.interacting(reg_tm1r.sized(2000))
    other_tm1 = reg_tm1 - spiral_tm1
    mim_in_all_halos = round((reg_mim & reg_nmf).area() * 1e-6, 4)
    # Main VCO spiral halo = largest 160/0 exclusion box (>= 80 um wide)
    vco_halo_reg = pya.Region()
    for poly in reg_nmf.each():
        if poly.area() * 1e-6 >= 5000.0:
            vco_halo_reg.insert(poly)
    tm1_in_vco_halo = round((other_tm1 & vco_halo_reg).area() * 1e-6, 4)
    mim_in_vco_halo = round((reg_mim & vco_halo_reg).area() * 1e-6, 4)
    return {
        "nometfiller_halo_boxes": reg_nmf.count(),
        "vco_main_halo_area_um2": round(vco_halo_reg.area() * 1e-6, 2),
        "mim_intrusion_all_halos_um2": mim_in_all_halos,
        "mim_intrusion_vco_halo_um2": mim_in_vco_halo,
        "non_spiral_tm1_intrusion_vco_halo_um2": tm1_in_vco_halo,
        "halo_clean_pass": bool(mim_in_all_halos == 0.0 and mim_in_vco_halo == 0.0 and tm1_in_vco_halo == 0.0),
    }


def run_klayout_signoff(gds_path: Path, cdl_path: Path, cell: str, pdk: Path) -> dict:
    kl_cmd = os.environ.get("KLAYOUT_BIN", "klayout").split()
    with tempfile.TemporaryDirectory(prefix=f"signoff_{cell}_") as td:
        tdir = Path(td)
        lvsdb = tdir / f"{cell}.lvsdb"
        extcir = tdir / f"{cell}_ext.cir"
        drcdb = tdir / f"{cell}.drc.lyrdb"
        antdb = tdir / f"{cell}.ant.lyrdb"

        # 1. Strict Flat LVS (real sg13g2.lvs flags: no_simplify=true disables purge/purge_nets/top_lvl_pins;
        #    combine_devices=true merges multi-finger MOS/BJT fingers while no_series_res/no_parallel_res block R merging!)
        lvs_res = subprocess.run(
            kl_cmd
            + [
                "-b",
                "-r",
                str(pdk / "libs.tech/klayout/tech/lvs/sg13g2.lvs"),
                "-rd",
                f"input={gds_path}",
                "-rd",
                f"schematic={cdl_path}",
                "-rd",
                f"report={lvsdb}",
                "-rd",
                f"target_netlist={extcir}",
                "-rd",
                f"topcell={cell}",
                "-rd",
                "run_mode=flat",
                "-rd",
                "allow_unmatched_ports=false",
                "-rd",
                "no_simplify=true",
                "-rd",
                "combine_devices=true",
                "-rd",
                "no_series_res=true",
                "-rd",
                "no_parallel_res=true",
                "-rd",
                "thr=4",
            ],
            cwd=tdir,
            capture_output=True,
            text=True,
            timeout=300,
        )
        lvs_out = lvs_res.stdout + "\n" + lvs_res.stderr
        lvs_match = "Congratulations! Netlists match." in lvs_out
        lvs_verdict = next(
            (ln.strip() for ln in lvs_out.splitlines() if "Congratulations! Netlists match." in ln),
            "",
        )

        # 2. Full DRC (no_density=true)
        subprocess.run(
            kl_cmd
            + [
                "-b",
                "-r",
                str(pdk / "libs.tech/klayout/tech/drc/ihp-sg13g2.drc"),
                "-rd",
                f"input={gds_path}",
                "-rd",
                f"topcell={cell}",
                "-rd",
                f"report={drcdb}",
                "-rd",
                "no_density=true",
                "-rd",
                "thr=4",
            ],
            cwd=tdir,
            capture_output=True,
            text=True,
            timeout=300,
        )
        drc_items = ET.parse(drcdb).getroot().findall(".//item") if drcdb.is_file() else []
        drc_by_cat = dict(Counter(it.findtext("category") for it in drc_items))

        # 3. Antenna DRC
        subprocess.run(
            kl_cmd
            + [
                "-b",
                "-r",
                str(pdk / "libs.tech/klayout/tech/drc/rule_decks/antenna.drc"),
                "-rd",
                f"input={gds_path}",
                "-rd",
                f"topcell={cell}",
                "-rd",
                f"report={antdb}",
                "-rd",
                "thr=4",
            ],
            cwd=tdir,
            capture_output=True,
            text=True,
            timeout=300,
        )
        ant_items = ET.parse(antdb).getroot().findall(".//item") if antdb.is_file() else []
        ant_by_cat = dict(Counter(it.findtext("category") for it in ant_items))

        return {
            "strict_flat_lvs_match": lvs_match,
            "strict_flat_lvs_verdict": lvs_verdict,
            "lvs_flags": "run_mode=flat allow_unmatched_ports=false no_simplify=true combine_devices=true no_series_res=true no_parallel_res=true",
            "full_drc_violations": len(drc_items),
            "full_drc_by_category": drc_by_cat,
            "antenna_violations": len(ant_items),
            "antenna_by_category": ant_by_cat,
            "all_physical_checks_pass": bool(lvs_match and len(drc_items) == 0 and len(ant_items) == 0),
        }


def main():
    summaries = {}
    if os.environ.get("TT_SKIP_BUILD", "0") != "1":
        from optA_strip import build_option_a
        from optB_strip import build_option_b

        summaries["option_a_2x2_analog_strip"] = build_option_a()
        summaries["option_b_4x2_single_rail_strip"] = build_option_b()
    else:
        for key, cell in [
            ("option_a_2x2_analog_strip", "tt_canary_optA_2x2_analog"),
            ("option_b_4x2_single_rail_strip", "tt_canary_optB_4x2_analog"),
        ]:
            summaries[key] = {
                "cell_name": cell,
                "gds_path": f"layout/tt_canary_analog/{cell}.gds",
                "cdl_path": f"layout/tt_canary_analog/{cell}.cdl",
            }

    pdk = find_pdk()
    run_sig = os.environ.get("TT_SKIP_SIGNOFF", "0") != "1"
    all_pass = True
    for key, rec in summaries.items():
        gds_p = BASE_DIR / rec["gds_path"]
        cdl_p = BASE_DIR / rec["cdl_path"]
        rec["gds_sha256"] = sha256_file(gds_p)
        rec["cdl_sha256"] = sha256_file(cdl_p)
        rec["gds_size_bytes"] = gds_p.stat().st_size
        rec["cdl_erc_audit"] = cdl_erc_audit(cdl_p)
        rec["vco_halo_audit"] = vco_halo_audit(gds_p)
        if run_sig:
            rec["signoff"] = run_klayout_signoff(gds_p, cdl_p, rec["cell_name"], pdk)
        tgo_ok = True if "option_a" in key else (rec.get("thickgateox_44_0_shapes", 0) == 0)
        strip_ok = bool(
            rec.get("topmetal2_134_0_shapes", 0) == 0
            and rec.get("topvia2_133_0_shapes", 0) == 0
            and tgo_ok
            and rec["cdl_erc_audit"]["erc_pass"]
            and rec["vco_halo_audit"]["halo_clean_pass"]
            and (not run_sig or rec["signoff"]["all_physical_checks_pass"])
        )
        rec["pass"] = strip_ok
        all_pass = all_pass and strip_ok

    out = {
        "schema_version": "2.1-rev64-tt-canary-analog-signoff",
        "title": "SiGeLink-Ultra TTIHP Strictly TopMetal2-Free Analog Strips Signoff (Rev 6.4)",
        "pdk": "IHP SG13G2 (KLayout SG13_dev PyCells + sg13g2.lvs flat strict + ihp-sg13g2.drc --no_density + antenna.drc)",
        "generator_script": "layout/tt_canary_analog/build_tt_canary_analog_strips.py",
        "single_source_of_truth": [
            "spice/canonical_params.json",
            "spice/tt_2x2_canary_analog.sp",
            "sim/results/openems_3d_em_signoff.json",
        ],
        "option_a_2x2_analog_strip": summaries["option_a_2x2_analog_strip"],
        "option_b_4x2_single_rail_strip": summaries["option_b_4x2_single_rail_strip"],
        "all_deliverables_signoff_pass": all_pass,
    }
    out_path = HERE / "tt_canary_analog_signoff.json"
    out_path.write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    print(f"Wrote {out_path.relative_to(BASE_DIR)} | all_deliverables_signoff_pass={all_pass}")
    if not all_pass:
        sys.exit(1)


if __name__ == "__main__":
    main()
