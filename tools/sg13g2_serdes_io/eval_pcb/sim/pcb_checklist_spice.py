#!/usr/bin/env python3
"""Companion ngspice-47 verification tests (PCB-SIM-1.7 through PCB-SIM-1.11)
for SiGeLink-Ultra Eval Carrier (Rev 7.1) and Combo Adapter (Rev 2.1) after
azonenberg/pcb-checklist and R1/R2/R3 P0/P1 closure.

Imported by eval_pcb/sim/verify_pcb_power_afe_pdn.py so both modules remain
compact (<= 96 KiB) with zero hardcoded home paths or UUIDs.
"""

from __future__ import annotations

import csv
import json
import math
from pathlib import Path
from typing import Any, Callable, Dict, List

import numpy as np


def verify_bom_parity_impl(carrier_dir: Path, combo_dir: Path) -> Dict[str, Any]:
    """Verify exact Rev 7.1 (255 items) / Rev 2.1 (97 items) BOM & ERC parity."""
    def load_bom(p: Path) -> Dict[str, Dict[str, str]]:
        rows: Dict[str, Dict[str, str]] = {}
        with p.open("r", newline="") as fp:
            for r in csv.DictReader(fp):
                rows[r["RefDes"].strip()] = r
        return rows

    carrier_bom = load_bom(carrier_dir / "sigelink_eval_bom.csv")
    combo_bom = load_bom(combo_dir / "sigelink_combo_adapter_bom.csv")
    carrier_erc = json.loads((carrier_dir / "kicad_erc_report.json").read_text())
    combo_erc = json.loads((combo_dir / "combo_adapter_erc_report.json").read_text())

    expected_carrier = {
        "U1": "LT3045EDD", "U2": "LT3045EDD", "U3": "AD5270BRMZ-50", "U4": "AD5270BRMZ-50",
        "U22": "LDL1117S33R", "Q2": "AO3401A", "D5": "SMBJ5.0A",
        "R1": "1.50k", "R2": "1.50k", "R3": "12.0k", "R4": "33.0k",
        "R14": "10.8k", "R15": "2.37k", "R16": "29.4k", "R17": "3.57k",
        "R18": "100k", "R19": "100k", "R24": "10.0k", "R39": "100k", "C82": "100nF",
        "R25": "4.70k", "R26": "4.70k", "R62": "4.70k", "R22": "2.20k", "R23": "2.20k",
        "R42": "22.1k", "R43": "10.0k", "R44": "78.7k", "R45": "10.0k",
        "R5": "0.100", "R6": "10.0k", "R7": "0.100", "R8": "10.0k",
        "U5": "INA228", "U6": "INA228", "U19": "SN74LVC2G08",
        "U20": "SN74LVC1G00", "U21": "SN74LVC1G32", "U25": "SN74LVC1G125", "U26": "SN74LVC1G17",
        "J17": "SMA_BT_DC_OUT", "J18": "SMA_BT_RFDC_IN", "R9": "10.0", "C1": "100nF", "D2": "SMF3.3A",
        "U7": "DAC80504", "R10": "10.0k", "R11": "10.0k", "U16": "OPA320",
        "R12": "1.00k", "D1": "BAV199",
        "R27": "10.0k", "R28": "10.0k", "C44": "1.0pF", "C45": "1.0pF",
        "U9": "LTC6268", "U10": "LMH6702", "R29": "237", "R30": "237", "R13": "49.9", "C79": "100nF",
        "U11": "ADS127L11", "U12": "REF6225", "R55": "0.050", "C36": "22uF",
        "R59": "100", "C57": "1.0nF", "R72": "100", "C38": "1.0nF", "R31": "10.0k", "R32": "10.0k", "U23": "OPA320",
    }
    expected_carrier_mpn = {
        "F1": "MF-MSMF110/16-2", "Q2": "AO3401A", "D5": "SMBJ5.0A",
        "D2": "SMF3.3A", "U22": "LDL1117S33R", "J3": "TST-120-01-G-D",
        "R5": "CSR1206FTR100", "R7": "CSR1206FTR100", "R14": "RG1608P-1082-B-T5",
        "Y1": "ABM3B-12.000MHZ-B2-T", "C36": "GRM31CR71C226KE15L",
        "J17": "142-0701-851", "J18": "142-0701-851",
        "U25": "SN74LVC1G125", "U26": "SN74LVC1G17",
    }
    expected_combo = {
        "U20": "LT3045EDD", "U22": "AD5270BRMZ-50", "U21": "INA228", "U24": "SN74LVC1G08",
        "R20": "1.50k", "R21": "4.70k", "R23": "12.0k", "R24": "10.8k", "R25": "2.37k",
        "R26": "0.100", "R27": "10.0k", "R34": "22.1k", "R35": "10.0k", "R39": "100k",
        "C20": "10uF", "C21": "100nF", "C22": "100nF", "C23": "100nF", "C24": "100nF", "C25": "100nF",
        "C52": "10uF", "C53": "10uF", "TP32": "TP_VDPWR_S2",
        "C31": "10uF", "C32": "1uF", "C33": "10nF", "R31": "1.0", "C34": "100nF",
        "C35": "10uF", "C36": "1uF", "C37": "10nF", "R32": "1.0", "C38": "100nF",
        "C39": "10uF", "C40": "1uF", "C41": "10nF", "R33": "1.0", "C42": "100nF",
    }
    expected_combo_mpn = {
        "J20": "TST-120-01-G-D", "R24": "RG1608P-1082-B-T5",
        "R26": "CSR1206FTR100", "U24": "SN74LVC1G08",
        "J21": "145-0701-841", "J22": "145-0701-841", "J23": "145-0701-841",
        "J24": "145-0701-841", "J25": "145-0701-841", "J26": "145-0701-841",
    }
    banned_mpns = (
        "CSNL1206FT100M", "145-0701-852", "SMF3V6A", "LD1117S33TR",
        "ERA-3AEB1082V", "ABM8G-12.000MHZ-4Y-T",
    )
    expected_combo_pdn_fp = {
        "C31": ("C_0805", "PAD_VDPWR_S1"), "C32": ("C_0402", "PAD_VDPWR_S1"),
        "C21": ("C_0402", "PAD_VDPWR_S1"), "C33": ("C_0201", "PAD_VDPWR_S1"),
        "R31": ("R_0402", "PAD_VDPWR_S1"), "C34": ("C_0402", "SNUB_VDPWR_S1"),
        "C35": ("C_0805", "PAD_VAPWR_S2"), "C36": ("C_0402", "PAD_VAPWR_S2"),
        "C23": ("C_0402", "PAD_VAPWR_S2"), "C37": ("C_0201", "PAD_VAPWR_S2"),
        "R32": ("R_0402", "PAD_VAPWR_S2"), "C38": ("C_0402", "SNUB_VAPWR_S2"),
        "C39": ("C_0805", "PAD_VCC_S3"),   "C40": ("C_0402", "PAD_VCC_S3"),
        "C25": ("C_0402", "PAD_VCC_S3"),   "C41": ("C_0201", "PAD_VCC_S3"),
        "R33": ("R_0402", "PAD_VCC_S3"),   "C42": ("C_0402", "SNUB_VCC_S3"),
    }

    mismatches: List[str] = []
    if "U13" in carrier_bom:
        mismatches.append("carrier:U13 must be off-board coaxial via J17/J18 (not SMD BOM item)")
    for ref, tok in expected_carrier.items():
        if ref not in carrier_bom or tok not in carrier_bom[ref]["Value"]:
            mismatches.append(f"carrier:{ref} expected '{tok}' got '{carrier_bom.get(ref, {}).get('Value')}'")
    for ref, tok in expected_carrier_mpn.items():
        if ref not in carrier_bom or tok not in carrier_bom[ref]["MPN"]:
            mismatches.append(f"carrier_mpn:{ref} expected '{tok}' got '{carrier_bom.get(ref, {}).get('MPN')}'")
    for ref, tok in expected_combo.items():
        if ref not in combo_bom or tok not in combo_bom[ref]["Value"]:
            mismatches.append(f"combo:{ref} expected '{tok}' got '{combo_bom.get(ref, {}).get('Value')}'")
    for ref, tok in expected_combo_mpn.items():
        if ref not in combo_bom or tok not in combo_bom[ref]["MPN"]:
            mismatches.append(f"combo_mpn:{ref} expected '{tok}' got '{combo_bom.get(ref, {}).get('MPN')}'")
    for ref, (fp_tok, sup_tok) in expected_combo_pdn_fp.items():
        row = combo_bom.get(ref, {})
        if fp_tok not in row.get("Footprint", "") or sup_tok != row.get("Supply", "").strip():
            mismatches.append(f"combo_pdn:{ref} expected ({fp_tok},{sup_tok}) got ({row.get('Footprint')},{row.get('Supply')})")

    banned_found: List[str] = []
    for bname, bom_map in (("carrier", carrier_bom), ("combo", combo_bom)):
        for ref, row in bom_map.items():
            hay = f"{row.get('Value', '')} {row.get('MPN', '')}"
            for bad in banned_mpns:
                if bad in hay:
                    banned_found.append(f"{bname}:{ref}:{bad}")

    passed = (
        len(mismatches) == 0 and len(banned_found) == 0
        and len(carrier_bom) == 255 and len(combo_bom) == 97
        and bool(carrier_erc.get("erc_all_pass")) and bool(combo_erc.get("all_pass"))
    )
    return {
        "carrier_bom_items": len(carrier_bom),
        "combo_bom_items": len(combo_bom),
        "checked_carrier_refs": len(expected_carrier),
        "checked_carrier_mpns": len(expected_carrier_mpn),
        "checked_combo_refs": len(expected_combo),
        "checked_combo_mpns": len(expected_combo_mpn),
        "combo_pdn_4decade_snubber_refs_verified": len(expected_combo_pdn_fp),
        "banned_mpns_checked": list(banned_mpns),
        "banned_mpns_found": banned_found,
        "mismatches": mismatches,
        "carrier_erc_all_pass": bool(carrier_erc.get("erc_all_pass")),
        "combo_erc_all_pass": bool(combo_erc.get("all_pass")),
        "pass": passed,
    }


# =============================================================================
# PCB-SIM-1.7: LT3045 PGFB Divider & Fast-Startup Release (U1, U2, U20)
# =============================================================================
def sim_lt3045_pgfb_fast_startup(
    work_dir: Path,
    ngspice_bin: str,
    run_ngspice: Callable,
    read_wrdata: Callable,
    downsample_xy: Callable,
) -> Dict[str, Any]:
    """Verify LT3045 PGFB dividers (22.1k/10.0k on 1.20 V U1/U20, 78.7k/10.0k on
    3.30 V U2) cleanly disable the 2 mA fast-startup current and assert PG HIGH,
    and contrast against the destructive PGFB=GND short defect.
    """
    wr_path = work_dir / "sim1_7_pgfb_wave.dat"
    subckt = """
.model Q_PG_OD NMOS(VTO=0.8 KP=0.05 RD=25 RS=25)
.subckt LT3045_PGFB in_p en_p set_p out_p pgfb_p pg_p gnd_p
B_en en_on 0 V = 0.5 * (1 + tanh((v(en_p, gnd_p) - 1.24) / 0.02))
B_fs_en fs_on 0 V = 0.5 * (1 - tanh((v(pgfb_p, gnd_p) - 0.300) / 0.0025))
B_hrm hrm 0 V = 0.5 * (1 + tanh((v(in_p, gnd_p) - 0.28 - v(set_p, gnd_p)) / 0.06))
B_iset in_p set_p I = v(en_on) * v(hrm) * (100u + 2.0m * v(fs_on))
B_pass in_p out_p I = v(en_on) * (0.100 * 0.5 * (1 + tanh(250.0 * (min(v(set_p, gnd_p), v(in_p, gnd_p) - 0.25) - v(out_p, gnd_p)))))
R_out_bleed out_p gnd_p 100k
B_pg_drv pg_g 0 V = 3.3 * (1 - v(en_on) * (1 - v(fs_on)))
M_pg pg_p pg_g gnd_p gnd_p Q_PG_OD
.ends
"""
    netlist = f"""* PCB-SIM-1.7 LT3045 PGFB Divider & Fast-Startup Release (U1, U2, U20 vs PGFB=GND Fault)
.options method=trap reltol=1e-3 abstol=1e-10 vntol=1e-5
{subckt}
Vin vin 0 5.0
V3v3 v3v3 0 3.3
Ven en 0 PULSE(0 3.3 0.2m 2u 2u 1000m 1200m)

* (1) U1 / U20 1.20 V Nominal Rail: R42/R43 (R34/R35) = 22.1k / 10.0k (V_PG_trip = 0.963 V)
Xu1 vin en set_1v2 out_1v2 pgfb_1v2 pg_1v2 0 LT3045_PGFB
Rset_1v2 set_1v2 0 12.0k
Cset_1v2 set_1v2 0 4.7u
Cout_1v2 out_1v2 0 10u
Rld_1v2 out_1v2 0 24.0
R42 out_1v2 pgfb_1v2 22.1k
R43 pgfb_1v2 0 10.0k
R20 v3v3 pg_1v2 10.0k
Cpg_1v2 pg_1v2 0 20p

* (2) U2 3.30 V Nominal Rail: R44/R45 = 78.7k / 10.0k (V_PG_trip = 2.661 V)
Xu2 vin en set_3v3 out_3v3 pgfb_3v3 pg_3v3 0 LT3045_PGFB
Rset_3v3 set_3v3 0 33.0k
Cset_3v3 set_3v3 0 4.7u
Cout_3v3 out_3v3 0 10u
Rld_3v3 out_3v3 0 68.75
R44 out_3v3 pgfb_3v3 78.7k
R45 pgfb_3v3 0 10.0k
R21 v3v3 pg_3v3 10.0k
Cpg_3v3 pg_3v3 0 20p

* (3) Defective PGFB=GND Case on 1.20 V Rail (light load & 24 Ohm active load)
Xu_bad vin en set_bad out_bad 0 pg_bad 0 LT3045_PGFB
Rset_bad set_bad 0 12.0k
Cset_bad set_bad 0 4.7u
Cout_bad out_bad 0 10u
Rld_bad out_bad 0 1.2k
R20_bad v3v3 pg_bad 10.0k
Xu_bad_ld vin en set_bad_ld out_bad_ld 0 pg_bad_ld 0 LT3045_PGFB
Rset_bad_ld set_bad_ld 0 12.0k
Cset_bad_ld set_bad_ld 0 4.7u
Cout_bad_ld out_bad_ld 0 10u
Rld_bad_ld out_bad_ld 0 24.0
R20_bad_ld v3v3 pg_bad_ld 10.0k

.ic v(set_1v2)=0 v(out_1v2)=0 v(set_3v3)=0 v(out_3v3)=0 v(set_bad)=0 v(out_bad)=0 v(set_bad_ld)=0 v(out_bad_ld)=0
.control
tran 20u 900m uic
meas tran t_pg_1v2 when v(pg_1v2)=1.65 rise=1 td=0.2m
meas tran v_trip_1v2 find v(out_1v2) at=t_pg_1v2
meas tran v_ss_1v2 find v(out_1v2) at=880m
meas tran v_pk_1v2 max v(out_1v2) from=0.2m to=880m
meas tran v_pgfb_ss_1v2 find v(pgfb_1v2) at=880m
meas tran v_pg_ss_1v2 find v(pg_1v2) at=880m
meas tran t_pg_3v3 when v(pg_3v3)=1.65 rise=1 td=0.2m
meas tran v_trip_3v3 find v(out_3v3) at=t_pg_3v3
meas tran v_ss_3v3 find v(out_3v3) at=880m
meas tran v_pk_3v3 max v(out_3v3) from=0.2m to=880m
meas tran v_pgfb_ss_3v3 find v(pgfb_3v3) at=880m
meas tran v_pg_ss_3v3 find v(pg_3v3) at=880m
meas tran v_bad_pk max v(out_bad) from=0.2m to=880m
meas tran v_bad_ss find v(out_bad) at=880m
meas tran v_bad_ld_pk max v(out_bad_ld) from=0.2m to=880m
meas tran v_pg_bad_ss find v(pg_bad) at=880m
let t_rel_1v2_ms = (t_pg_1v2 - 0.2m) * 1e3
let t_rel_3v3_ms = (t_pg_3v3 - 0.2m) * 1e3
let ov_1v2_mv = max(0, (v_pk_1v2 - v_ss_1v2) * 1e3)
let ov_3v3_mv = max(0, (v_pk_3v3 - v_ss_3v3) * 1e3)
echo "RES_T_REL_1V2_MS" $&t_rel_1v2_ms
echo "RES_V_TRIP_1V2_V" $&v_trip_1v2
echo "RES_V_SS_1V2_V" $&v_ss_1v2
echo "RES_OV_1V2_MV" $&ov_1v2_mv
echo "RES_V_PGFB_1V2_MV" $&v_pgfb_ss_1v2
echo "RES_V_PG_1V2_V" $&v_pg_ss_1v2
echo "RES_T_REL_3V3_MS" $&t_rel_3v3_ms
echo "RES_V_TRIP_3V3_V" $&v_trip_3v3
echo "RES_V_SS_3V3_V" $&v_ss_3v3
echo "RES_OV_3V3_MV" $&ov_3v3_mv
echo "RES_V_PGFB_3V3_MV" $&v_pgfb_ss_3v3
echo "RES_V_PG_3V3_V" $&v_pg_ss_3v3
echo "RES_V_BAD_PK_V" $&v_bad_pk
echo "RES_V_BAD_SS_V" $&v_bad_ss
echo "RES_V_BAD_LD_PK_V" $&v_bad_ld_pk
echo "RES_V_PG_BAD_V" $&v_pg_bad_ss
wrdata {wr_path.name} v(out_1v2) v(pg_1v2) v(out_3v3) v(pg_3v3) v(out_bad)
quit
.endc
.end
"""
    res, _ = run_ngspice(work_dir, ngspice_bin, "sim1_7_pgfb_tran", netlist)

    trim_pts = [
        ("v1v2_min_1p080", 1.080, 22.1e3, 10.0e3),
        ("v1v2_nom_1p200", 1.200, 22.1e3, 10.0e3),
        ("v1v2_max_1p306", 1.3063, 22.1e3, 10.0e3),
        ("v3v3_min_2p940", 2.940, 78.7e3, 10.0e3),
        ("v3v3_max_3p273", 3.2732, 78.7e3, 10.0e3),
        ("v3v3_por_3p300", 3.300, 78.7e3, 10.0e3),
    ]
    dc_lines, dc_echoes = [], []
    for tag, vout, rtop, rbot in trim_pts:
        dc_lines.append(
            f"V_{tag} vo_{tag} 0 {vout}\nRt_{tag} vo_{tag} fb_{tag} {rtop:.6g}\nRb_{tag} fb_{tag} 0 {rbot:.6g}\n"
            f"B_fs_{tag} fsg_{tag} 0 V = 3.3 * (0.5 * (1 - tanh((v(fb_{tag}) - 0.300) / 0.0025)))\n"
            f"Rpu_{tag} v3v3 pg_{tag} 10.0k\nMpg_{tag} pg_{tag} fsg_{tag} 0 0 Q_PG_OD"
        )
        dc_echoes.append(
            f'let fb_{tag} = v(fb_{tag}) * 1e3\nlet pg_{tag} = v(pg_{tag})\n'
            f'echo "RES_FB_{tag}_MV" $&fb_{tag}\necho "RES_PG_{tag}_V" $&pg_{tag}'
        )
    net_dc = f"""* PCB-SIM-1.7B Full Trim-Range PGFB Headroom & PG Logic Verification
.model Q_PG_OD NMOS(VTO=0.8 KP=0.05 RD=25 RS=25)
V3v3 v3v3 0 3.3
{chr(10).join(dc_lines)}
.control
op
{chr(10).join(dc_echoes)}
quit
.endc
.end
"""
    res_dc, _ = run_ngspice(work_dir, ngspice_bin, "sim1_7_pgfb_dc", net_dc)

    arr = read_wrdata(wr_path)
    wave = downsample_xy(
        arr[:, 0] * 1e3,
        {"v_1v2_V": arr[:, 1], "pg_1v2_V": arr[:, 3], "v_3v3_V": arr[:, 5], "pg_3v3_V": arr[:, 7], "v_pgfb_gnd_defect_V": arr[:, 9]},
        55, dense_windows=[(0.15, 4.5)],
    )
    wave["time_ms"] = wave.pop("x")

    trim_summary: Dict[str, Any] = {}
    all_trim_ok = True
    for tag, vout, _, _ in trim_pts:
        fb_mv, pg_v = res_dc[f"RES_FB_{tag}_MV"], res_dc[f"RES_PG_{tag}_V"]
        all_trim_ok = all_trim_ok and (fb_mv > 325.0 and pg_v > 3.20)
        trim_summary[tag] = {"v_out_V": vout, "v_pgfb_mV": round(fb_mv, 2), "margin_above_300mV_mV": round(fb_mv - 300.0, 2), "v_pg_V": round(pg_v, 4)}

    passed = (
        abs(res["RES_V_TRIP_1V2_V"] - 0.963) < 0.025 and abs(res["RES_V_SS_1V2_V"] - 1.200) < 0.010
        and res["RES_OV_1V2_MV"] < 15.0 and res["RES_V_PG_1V2_V"] > 3.20
        and abs(res["RES_V_TRIP_3V3_V"] - 2.661) < 0.050 and abs(res["RES_V_SS_3V3_V"] - 3.300) < 0.015
        and res["RES_OV_3V3_MV"] < 20.0 and res["RES_V_PG_3V3_V"] > 3.20
        and res["RES_V_BAD_PK_V"] > 4.20 and res["RES_V_PG_BAD_V"] < 0.20 and all_trim_ok
    )
    return {
        "rails_1v2_u1_u20": {
            "divider_ohm": {"R_top": 22100.0, "R_bot": 10000.0},
            "v_pg_trip_calc_V": 0.963, "v_pg_trip_sim_V": round(res["RES_V_TRIP_1V2_V"], 4),
            "fast_startup_release_ms": round(res["RES_T_REL_1V2_MS"], 3), "v_settled_V": round(res["RES_V_SS_1V2_V"], 4),
            "overshoot_mV": round(res["RES_OV_1V2_MV"], 3), "v_pgfb_settled_mV": round(res["RES_V_PGFB_1V2_MV"] * 1e3, 2),
            "v_pg_settled_V": round(res["RES_V_PG_1V2_V"], 4),
        },
        "rail_3v3_u2": {
            "divider_ohm": {"R_top": 78700.0, "R_bot": 10000.0},
            "v_pg_trip_calc_V": 2.661, "v_pg_trip_sim_V": round(res["RES_V_TRIP_3V3_V"], 4),
            "fast_startup_release_ms": round(res["RES_T_REL_3V3_MS"], 3), "v_settled_V": round(res["RES_V_SS_3V3_V"], 4),
            "overshoot_mV": round(res["RES_OV_3V3_MV"], 3), "v_pgfb_settled_mV": round(res["RES_V_PGFB_3V3_MV"] * 1e3, 2),
            "v_pg_settled_V": round(res["RES_V_PG_3V3_V"], 4),
        },
        "defective_pgfb_gnd_contrast_1v2": {
            "v_out_runaway_light_load_V": round(res["RES_V_BAD_PK_V"], 4),
            "v_out_runaway_24ohm_ilim_V": round(res["RES_V_BAD_LD_PK_V"], 4),
            "v_out_settled_V": round(res["RES_V_BAD_SS_V"], 4),
            "v_pg_stuck_low_V": round(res["RES_V_PG_BAD_V"], 4),
            "destructive_ov_confirmed": bool(res["RES_V_BAD_PK_V"] > 4.20),
        },
        "full_trim_range_pgfb": trim_summary,
        "waveform": wave,
        "pass": passed,
    }


# =============================================================================
# PCB-SIM-1.8: System Inlet Protection (F1 PTC + Q2 AO3401A R39/C82 Soft-Start + D5 SMBJ5.0A)
# =============================================================================
def sim_inlet_protection(
    work_dir: Path,
    ngspice_bin: str,
    run_ngspice: Callable,
    read_wrdata: Callable,
    downsample_xy: Callable,
) -> Dict[str, Any]:
    """Verify Rev 7.1 carrier +5V0_RAW inlet chain:
      - Forward +5.0 V @ 500 mA: V_drop < 80 mV, +5V0_IN >= 4.92 V
      - Reverse -5.0 V insertion: V(+5V0_IN) <= 5 mV, reverse current < 10 uA
      - R1 P1-6 Soft-Start (R39=100k + C82=100nF G-S -> tau=10 ms): bounded hot-plug inrush
      - +12 V / 10 us surge: SMBJ5.0A clamps safely below LT3045 (20 V) / LDL1117 (18 V) AMR
    """
    wr_surge = work_dir / "sim1_8_surge.dat"
    models = """
.model PMOS_AO3401A PMOS(LEVEL=1 VTO=-0.95 KP=16.5 W=1 L=1 RD=0.015 RS=0.015 IS=1e-12)
.model D_BODY_AO3401 D(IS=2e-11 N=1.15 RS=0.08 BV=30 IBV=100u CJO=120p)
.model D_SMBJ5V0A D(IS=5e-9 N=1.35 RS=0.06 BV=6.70 IBV=10m CJO=3000p)
"""
    net_dc = f"""* PCB-SIM-1.8A System Inlet Forward (+5V @ 500mA) & Reverse (-5V) with R39=100k / C82=100nF
{models}
Vraw_f raw_f 0 5.0
Vf_mon raw_f raw_fm 0
Rf1_f raw_fm fused_f 0.090
Mq2_f fused_f gate_f in_f in_f PMOS_AO3401A
Dbd_f fused_f in_f D_BODY_AO3401
R39_f gate_f 0 100k
C82_f gate_f in_f 100n
Vd5_f_m in_f d5_fk 0
Dd5_f 0 d5_fk D_SMBJ5V0A
Ild_f in_f 0 0.500

Vraw_r raw_r 0 -5.0
Vr_mon raw_r raw_rm 0
Rf1_r raw_rm fused_r 0.090
Mq2_r fused_r gate_r in_r in_r PMOS_AO3401A
Dbd_r fused_r in_r D_BODY_AO3401
R39_r gate_r 0 100k
C82_r gate_r in_r 100n
Dd5_r 0 in_r D_SMBJ5V0A
Rld_r in_r 0 10.0k

.control
op
let v_in_fwd = v(in_f)
let v_drop_mv = (v(raw_f) - v(in_f)) * 1e3
let r_q2_mohm = (v(fused_f) - v(in_f)) / 0.500 * 1e3
let v_gs_fwd = v(gate_f) - v(in_f)
let i_tvs_fwd_ua = abs(i(Vd5_f_m)) * 1e6
let v_in_rev_mv = abs(v(in_r)) * 1e3
let i_rev_ua = abs(i(Vr_mon)) * 1e6
echo "RES_V_IN_FWD_V" $&v_in_fwd
echo "RES_V_DROP_MV" $&v_drop_mv
echo "RES_R_Q2_MOHM" $&r_q2_mohm
echo "RES_V_GS_FWD_V" $&v_gs_fwd
echo "RES_I_TVS_FWD_UA" $&i_tvs_fwd_ua
echo "RES_V_IN_REV_MV" $&v_in_rev_mv
echo "RES_I_REV_UA" $&i_rev_ua
quit
.endc
.end
"""
    res_dc, _ = run_ngspice(work_dir, ngspice_bin, "sim1_8a_inlet_dc", net_dc)

    # Part B: Hot-plug soft-start inrush audit (R1 P1-6: R39=100k + C82=100nF vs hard turn-on C82=0)
    # Models USB-C / bench hot-plug (50 us edge, 0.35 Ohm cable + 0.09 Ohm PTC into 50 uF board bulk cap)
    net_ss = f"""* PCB-SIM-1.8B Q2 AO3401A Soft-Start Inrush (R39=100k + C82=100nF vs No C82)
.options method=trap reltol=1e-3 abstol=1e-10 vntol=1e-5
{models}
Vplug src 0 PULSE(0 5.0 0.2m 50u 50u 60m 80m)

* Rev 7.1 Soft-Start path: R39=100k + C82=100nF G-S (tau = 10 ms)
Rcab_ss src r1_ss 0.35
Vf1_ss r1_ss r2_ss 0
Rf1_ss r2_ss fused_ss 0.090
Mq2_ss fused_ss g_ss in_ss in_ss PMOS_AO3401A
Dbd_ss fused_ss in_ss D_BODY_AO3401
R39_ss g_ss 0 100k
C82_ss g_ss in_ss 100n
Cbulk_ss in_ss cb_ss 50u
Rc_ss cb_ss 0 25m
Rld_ss in_ss 0 20.0

* Hard turn-on reference (R39=10k, C82=0)
Rcab_hd src r1_hd 0.35
Vf1_hd r1_hd r2_hd 0
Rf1_hd r2_hd fused_hd 0.090
Mq2_hd fused_hd g_hd in_hd in_hd PMOS_AO3401A
Dbd_hd fused_hd in_hd D_BODY_AO3401
R39_hd g_hd 0 10.0k
Cbulk_hd in_hd cb_hd 50u
Rc_hd cb_hd 0 25m
Rld_hd in_hd 0 20.0

.ic v(in_ss)=0 v(g_ss)=0 v(in_hd)=0 v(g_hd)=0
.control
tran 10u 40m uic
let i_ss = i(Vf1_ss)
let i_hd = i(Vf1_hd)
let vgs_ss = v(g_ss) - v(in_ss)
meas tran i_ss_pk max i_ss from=0.1m to=40m
meas tran i_hd_pk max i_hd from=0.1m to=40m
meas tran t_vgs_th when vgs_ss=-2.5 fall=1 td=0.2m
meas tran v_ss_end find v(in_ss) at=39m
meas tran vgs_end find vgs_ss at=39m
let t_gate_ramp_ms = (t_vgs_th - 0.2m) * 1e3
echo "RES_INRUSH_SS_PK_A" $&i_ss_pk
echo "RES_INRUSH_HD_PK_A" $&i_hd_pk
echo "RES_GATE_RAMP_MS" $&t_gate_ramp_ms
echo "RES_V_SS_END_V" $&v_ss_end
echo "RES_VGS_SS_END_V" $&vgs_end
quit
.endc
.end
"""
    res_ss, _ = run_ngspice(work_dir, ngspice_bin, "sim1_8b_softstart", net_ss)

    # Part C: +12 V / 10 us surge clamp with SMBJ5.0A D5
    net_surge = f"""* PCB-SIM-1.8C System Inlet +12 V / 10 us Transient Surge (With vs Without SMBJ5.0A D5)
.options method=trap reltol=1e-3 abstol=1e-10 vntol=1e-5
{models}
Vsurge src 0 PULSE(5.0 12.0 5u 200n 500n 10u 50u)

Rsrc_p src sp_1 0.25
Lcab_p sp_1 raw_p 100n
Rf1_p raw_p fused_p 0.090
Mq2_p fused_p gate_p in_p in_p PMOS_AO3401A
Dbd_p fused_p in_p D_BODY_AO3401
R39_p gate_p 0 100k
C82_p gate_p in_p 100n
Vtvs_m in_p tvs_k 0
Dd5_p 0 tvs_k D_SMBJ5V0A
Cc2_p in_p c2_e 10u
Rc2_p c2_e 0 8m
Cc3_p in_p c3_e 100n
Rc3_p c3_e 0 18m
Rld_p in_p 0 10.0

Rsrc_u src su_1 0.25
Lcab_u su_1 raw_u 100n
Rf1_u raw_u fused_u 0.090
Mq2_u fused_u gate_u in_u in_u PMOS_AO3401A
Dbd_u fused_u in_u D_BODY_AO3401
R39_u gate_u 0 100k
C82_u gate_u in_u 100n
Cc2_u in_u c2u_e 10u
Rc2_u c2u_e 0 8m
Cc3_u in_u c3u_e 100n
Rc3_u c3u_e 0 18m
Rld_u in_u 0 10.0

.ic v(in_p)=4.93 v(gate_p)=0 v(in_u)=4.93 v(gate_u)=0
.control
tran 20n 30u uic
let i_tvs_a = i(Vtvs_m)
meas tran v_clamp_pk max v(in_p) from=4u to=30u
meas tran v_unprot_pk max v(in_u) from=4u to=30u
meas tran i_tvs_pk max i_tvs_a from=4u to=30u
meas tran v_post_ss find v(in_p) at=29u
echo "RES_V_CLAMP_PK_V" $&v_clamp_pk
echo "RES_V_UNPROT_PK_V" $&v_unprot_pk
echo "RES_I_TVS_PK_A" $&i_tvs_pk
echo "RES_V_POST_SS_V" $&v_post_ss
wrdata {wr_surge.name} v(src) v(in_p) v(in_u) i_tvs_a
quit
.endc
.end
"""
    res_s, _ = run_ngspice(work_dir, ngspice_bin, "sim1_8c_inlet_surge", net_surge)
    arr_s = read_wrdata(wr_surge)
    wave = downsample_xy(
        arr_s[:, 0] * 1e6,
        {"v_source_V": arr_s[:, 1], "v_5v0_in_clamped_V": arr_s[:, 3], "v_5v0_in_no_tvs_V": arr_s[:, 5], "i_smbj5v0a_A": arr_s[:, 7]},
        55, dense_windows=[(4.5, 16.5)],
    )
    wave["time_us"] = wave.pop("x")

    lt3045_amr_V, ldl1117_amr_V = 20.0, 18.0
    passed = (
        res_dc["RES_V_DROP_MV"] < 80.0 and res_dc["RES_V_IN_FWD_V"] >= 4.92
        and res_dc["RES_V_IN_REV_MV"] <= 5.0 and res_dc["RES_I_REV_UA"] < 10.0
        and res_ss["RES_INRUSH_SS_PK_A"] < 6.0
        and res_ss["RES_INRUSH_SS_PK_A"] <= res_ss["RES_INRUSH_HD_PK_A"]
        and res_ss["RES_GATE_RAMP_MS"] >= 3.0
        and res_ss["RES_V_SS_END_V"] >= 4.80
        and res_s["RES_V_CLAMP_PK_V"] < 9.50
        and res_s["RES_V_CLAMP_PK_V"] < ldl1117_amr_V
        and res_s["RES_V_UNPROT_PK_V"] > 10.5
        and abs(res_s["RES_V_POST_SS_V"] - 4.93) < 0.12
    )
    return {
        "components": {
            "F1_ptc": "MF-MSMF110/16-2 (1.1A hold, 90 mOhm cold typ)",
            "Q2_pmos": "AO3401A (45 mOhm @ Vgs=-4.9V, R39=100k + C82=100nF soft-start)",
            "D5_tvs": "SMBJ5.0A (VRWM=5.0V, VBR=6.7V, 600W SMB)",
        },
        "forward_5V_500mA": {
            "v_in_5v0_V": round(res_dc["RES_V_IN_FWD_V"], 5),
            "total_v_drop_mV": round(res_dc["RES_V_DROP_MV"], 2),
            "q2_rdson_eff_mOhm": round(res_dc["RES_R_Q2_MOHM"], 2),
            "q2_vgs_V": round(res_dc["RES_V_GS_FWD_V"], 4),
            "d5_standoff_leakage_uA": round(res_dc["RES_I_TVS_FWD_UA"], 4),
        },
        "reverse_minus5V_insertion": {
            "abs_v_5v0_in_mV": round(res_dc["RES_V_IN_REV_MV"], 6),
            "reverse_current_uA": round(res_dc["RES_I_REV_UA"], 6),
        },
        "soft_start_inrush_r39_c82": {
            "R39_kOhm": 100.0, "C82_nF": 100.0, "tau_ms": 10.0,
            "hotplug_peak_inrush_softstart_A": round(res_ss["RES_INRUSH_SS_PK_A"], 3),
            "hotplug_peak_inrush_no_c82_A": round(res_ss["RES_INRUSH_HD_PK_A"], 3),
            "gate_vgs_to_minus2p5V_ms": round(res_ss["RES_GATE_RAMP_MS"], 2),
            "settled_v_in_V": round(res_ss["RES_V_SS_END_V"], 4),
            "settled_vgs_V": round(res_ss["RES_VGS_SS_END_V"], 4),
        },
        "surge_12V_10us_transient": {
            "clamped_peak_V": round(res_s["RES_V_CLAMP_PK_V"], 3),
            "unprotected_peak_V": round(res_s["RES_V_UNPROT_PK_V"], 3),
            "tvs_peak_current_A": round(res_s["RES_I_TVS_PK_A"], 3),
            "post_surge_settled_V": round(res_s["RES_V_POST_SS_V"], 4),
            "ldl1117s33r_amr_V": ldl1117_amr_V,
            "lt3045_amr_V": lt3045_amr_V,
            "headroom_below_ldl1117_amr_V": round(ldl1117_amr_V - res_s["RES_V_CLAMP_PK_V"], 3),
        },
        "waveform": wave,
        "pass": passed,
    }


# =============================================================================
# PCB-SIM-1.9: REF6225 (22uF+50mR), U23 OPA320 (R72=100R/C38=1nF) & ADS127L11 AAF
# =============================================================================
def sim_ref6225_and_ads127l11_aaf(
    work_dir: Path,
    ngspice_bin: str,
    run_ngspice: Callable,
    read_wrdata: Callable,
    downsample_xy: Callable,
) -> Dict[str, Any]:
    """Verify Rev 7.1 precision ADC front-end:
      1. ADS127L11 AINP anti-alias filter R59=100 Ohm / C57=1.0 nF C0G (fc=1.59 MHz, 24b <0.5 LSB in <2 us)
      2. U23 OPA320 AINN buffer stability with R72=100 Ohm + C38=1.0 nF C0G (0 dB peaking, <1% OS)
         contrasted against old defective direct 100 nF capacitive load (>10 dB peaking / oscillation!)
      3. REF6225 U12 C36=22 uF 1206 (~18 uF derated @ 2.5 V, ESR=8 mOhm) + C37=100 nF BOTH behind
         R55=50 mOhm (total ESR=58 mOhm strictly inside [20, 100] mOhm) vs bare 8 mOhm MLCC.
    """
    wr_ac = work_dir / "sim1_9_aaf_ac.dat"
    opa320_subckt = """
* OPA320 macro (GBW=20 MHz, Aol=1e5, Ro_ol=80 Ohm, f_p2=45 MHz -> reproduces exact capacitive load peaking!)
.subckt OPA320_AC inp inm out
G_gm 0 n_dom inp inm 1e-3
R_dom n_dom 0 100Meg
C_dom n_dom 0 7.958p
E_p2 n_p2i 0 n_dom 0 1.0
R_p2 n_p2i n_p2 35.37
C_p2 n_p2 0 100p
E_buf n_bo 0 n_p2 0 1.0
R_ol n_bo out 80.0
.ends
"""
    net_ac = f"""* PCB-SIM-1.9A ADS127L11 AAF, U23 OPA320 R72/C38 Stability & REF6225 22uF+50mR ESR Stability
{opa320_subckt}
* (1) ADS127L11 AINP Anti-Alias Filter (R59=100 Ohm, C57=1.0 nF C0G)
V_aaf aaf_in 0 AC 1
R59 aaf_in aaf_out 100.0
C57 aaf_out 0 1.0n
R_adc_in aaf_out 0 100Meg

* (2) U23 OPA320 AINN Stability: Rev 7.1 (R72=100R + C38=1.0nF) vs Old Direct 100nF Defect
V_u23 u23_in 0 AC 1
Xu23_ok u23_in u23_ok_o u23_ok_o OPA320_AC
R72_ok u23_ok_o ainn_ok 100.0
C38_ok ainn_ok 0 1.0n

Xu23_bad u23_in u23_bad_o u23_bad_o OPA320_AC
C38_bad u23_bad_o 0 100n

* (3) REF6225 Output Stability: C36=22uF (~18uF derated @ 2.5V, ESR=8m) + C37=100nF BOTH behind R55=50mOhm
R_ref_dc_ok 0 n_r1_ok 2m
L_ref_ok n_r1_ok vref_ok 80n
R_ref_ol_ok n_r1_ok vref_ok 0.40
R55_ok vref_ok vref_mid 50m
Lc36_ok vref_mid c36_l 0.90n
Rc36_ok c36_l c36_r 8m
C36_ok c36_r 0 18u
Lc37_ok vref_mid c37_l 0.40n
Rc37_ok c37_l c37_r 18m
C37_ok c37_r 0 100n
I_z_ok 0 vref_ok AC 1

* Bare MLCC defect (R55=0 mOhm -> ESR=8 mOhm < 20 mOhm)
R_ref_dc_bad 0 n_r1_bad 2m
L_ref_bad n_r1_bad vref_bad 80n
R_ref_ol_bad n_r1_bad vref_bad 0.40
Lc36_bad vref_bad c36b_l 0.90n
Rc36_bad c36b_l c36b_r 8m
C36_bad c36b_r 0 18u
Lc37_bad vref_bad c37b_l 0.40n
Rc37_bad c37b_l c37b_r 18m
C37_bad c37b_r 0 100n
I_z_bad 0 vref_bad AC 1

.control
ac dec 60 1k 100Meg
let aaf_db = db(v(aaf_out))
let u23_ok_db = db(v(ainn_ok))
let u23_bad_db = db(v(u23_bad_o))
let zref_ok = mag(v(vref_ok))
let zref_bad = mag(v(vref_bad))
meas ac aaf_fc when aaf_db=-3.0103 fall=1
meas ac aaf_12p8m find aaf_db at=12.8Meg
meas ac aaf_25p6m find aaf_db at=25.6Meg
meas ac u23_ok_pk max u23_ok_db from=1k to=100Meg
meas ac u23_bad_pk max u23_bad_db from=1k to=100Meg
meas ac zref_ok_pk max zref_ok from=1k to=10Meg
meas ac zref_bad_pk max zref_bad from=1k to=10Meg
echo "RES_AAF_FC_HZ" $&aaf_fc
echo "RES_AAF_12P8M_DB" $&aaf_12p8m
echo "RES_AAF_25P6M_DB" $&aaf_25p6m
echo "RES_U23_OK_PEAK_DB" $&u23_ok_pk
echo "RES_U23_BAD_PEAK_DB" $&u23_bad_pk
echo "RES_ZREF_OK_PK_OHM" $&zref_ok_pk
echo "RES_ZREF_BAD_PK_OHM" $&zref_bad_pk
wrdata {wr_ac.name} aaf_db zref_ok zref_bad
quit
.endc
.end
"""
    res_ac, _ = run_ngspice(work_dir, ngspice_bin, "sim1_9a_aaf_ac", net_ac)

    net_tr = f"""* PCB-SIM-1.9B ADS127L11 24-bit <0.5 LSB Settling & U23 OPA320 Step Overshoot Comparison
.options method=gear reltol=1e-9 abstol=1e-14 vntol=1e-11
{opa320_subckt}
Vstep vin 0 PULSE(0 2.500 100n 1n 1n 5u 10u)
R59 vin vout 100.0
C57 vout 0 1.0n

* Small-signal 100 mV step on U23 OPA320 (Rev 7.1 R72/C38 vs Old Direct 100 nF)
Vu23_s u23_s 0 PULSE(1.20 1.30 100n 10n 10n 4u 10u)
Xu23_tok u23_s u23_tok_o u23_tok_o OPA320_AC
R72_t u23_tok_o ainn_tok 100.0
C38_t ainn_tok 0 1.0n

Xu23_tbd u23_s u23_tbd_o u23_tbd_o OPA320_AC
C38_tbd u23_tbd_o 0 100n
.control
tran 2n 2.5u 0 2n
let err_v = abs(2.500 - v(vout))
meas tran t_settle when err_v=7.45058e-8 fall=1 td=150n
meas tran err_at_2us find err_v at=2.1u
meas tran u23_ok_max max v(ainn_tok) from=100n to=2.5u
meas tran u23_bd_max max v(u23_tbd_o) from=100n to=2.5u
let settle_us = (t_settle - 100n) * 1e6
let err_2us_lsb = err_at_2us / (2.500 / 16777216.0)
let u23_ok_os_pct = max(0, (u23_ok_max - 1.30) / 0.10 * 100.0)
let u23_bd_os_pct = max(0, (u23_bd_max - 1.30) / 0.10 * 100.0)
echo "RES_SETTLE_24B_US" $&settle_us
echo "RES_ERR_2US_LSB" $&err_2us_lsb
echo "RES_U23_OK_OS_PCT" $&u23_ok_os_pct
echo "RES_U23_BD_OS_PCT" $&u23_bd_os_pct
quit
.endc
.end
"""
    res_tr, _ = run_ngspice(work_dir, ngspice_bin, "sim1_9b_aaf_step", net_tr)

    net_kick = """* PCB-SIM-1.9C REF6225 5 mA Kickback (22uF/~18uF + 100nF behind R55=50mR vs Bare 8mR)
.options method=trap reltol=1e-5 abstol=1e-12 vntol=1e-8
Vref_s vref_src 0 2.500
R_dc_ok vref_src n1_ok 2m
L_ok n1_ok vr_ok 80n
R_ol_ok n1_ok vr_ok 0.40
R55_t vr_ok vm_ok 50m
Lc36_t vm_ok c36_tl 0.90n
Rc36_t c36_tl c36_tr 8m
C36_t c36_tr 0 18u
C37_t vm_ok 0 100n
Ikick_ok vr_ok 0 PULSE(0 5m 1u 50n 50n 30u 60u)

R_dc_bd vref_src n1_bd 2m
L_bd n1_bd vr_bd 80n
R_ol_bd n1_bd vr_bd 0.40
Lc36_b vr_bd c36_bl 0.90n
Rc36_b c36_bl c36_br 8m
C36_b c36_br 0 18u
C37_b vr_bd 0 100n
Ikick_bd vr_bd 0 PULSE(0 5m 1u 50n 50n 30u 60u)
.control
tran 20n 30u
meas tran vr_ok_min min v(vr_ok) from=0.9u to=29u
meas tran vr_ok_max max v(vr_ok) from=1.0u to=29u
meas tran vr_ok_rmin min v(vr_ok) from=8u to=29u
meas tran vr_ok_rmax max v(vr_ok) from=8u to=29u
meas tran vr_bd_min min v(vr_bd) from=0.9u to=29u
meas tran vr_bd_max max v(vr_bd) from=1.0u to=29u
meas tran vr_bd_rmin min v(vr_bd) from=8u to=29u
meas tran vr_bd_rmax max v(vr_bd) from=8u to=29u
let vr_ok_pp_mv = (vr_ok_max - vr_ok_min) * 1e3
let vr_bd_pp_mv = (vr_bd_max - vr_bd_min) * 1e3
let vr_ok_ring_mv = (vr_ok_rmax - vr_ok_rmin) * 1e3
let vr_bd_ring_mv = (vr_bd_rmax - vr_bd_rmin) * 1e3
echo "RES_VREF_OK_KICK_PP_MV" $&vr_ok_pp_mv
echo "RES_VREF_BD_KICK_PP_MV" $&vr_bd_pp_mv
echo "RES_VREF_OK_RING_MV" $&vr_ok_ring_mv
echo "RES_VREF_BD_RING_MV" $&vr_bd_ring_mv
quit
.endc
.end
"""
    res_rk, _ = run_ngspice(work_dir, ngspice_bin, "sim1_9c_ref_kick", net_kick)
    res_tr.update(res_rk)

    arr_ac = read_wrdata(wr_ac)
    ac_curve = downsample_xy(
        arr_ac[:, 0],
        {"aaf_dB": arr_ac[:, 1], "z_ref6225_58mOhm_ohm": arr_ac[:, 3], "z_ref6225_bare8m_ohm": arr_ac[:, 5]},
        55,
    )
    ac_curve["freq_hz"] = ac_curve.pop("x")

    fc_MHz = res_ac["RES_AAF_FC_HZ"] / 1e6
    r55_mOhm, c36_esr_mOhm = 50.0, 8.0
    total_esr_mOhm = r55_mOhm + c36_esr_mOhm
    esr_in_band = 20.0 <= total_esr_mOhm <= 100.0

    passed = (
        abs(fc_MHz - 1.5915) < 0.03
        and res_ac["RES_AAF_12P8M_DB"] < -17.0 and res_ac["RES_AAF_25P6M_DB"] < -23.0
        and res_tr["RES_SETTLE_24B_US"] < 2.0 and res_tr["RES_ERR_2US_LSB"] < 0.15
        and res_ac["RES_U23_OK_PEAK_DB"] < 0.5 and res_ac["RES_U23_BAD_PEAK_DB"] > 8.0
        and res_tr["RES_U23_OK_OS_PCT"] < 2.0 and res_tr["RES_U23_BD_OS_PCT"] > 25.0
        and esr_in_band
        and res_ac["RES_ZREF_OK_PK_OHM"] < 0.55 * res_ac["RES_ZREF_BAD_PK_OHM"]
        and res_tr["RES_VREF_OK_RING_MV"] < 0.45 * res_tr["RES_VREF_BD_RING_MV"]
    )
    return {
        "ads127l11_anti_alias_filter": {
            "R59_ohm": 100.0, "C57_nF": 1.0, "tau_ns": 100.0,
            "fc_minus3dB_MHz": round(fc_MHz, 4),
            "atten_at_12p8MHz_mod_dB": round(res_ac["RES_AAF_12P8M_DB"], 2),
            "atten_at_25p6MHz_clk_dB": round(res_ac["RES_AAF_25P6M_DB"], 2),
            "step_2p5V_settle_to_0p5lsb_24bit_us": round(res_tr["RES_SETTLE_24B_US"], 4),
            "residual_error_at_2p0us_lsb24": round(res_tr["RES_ERR_2US_LSB"], 5),
        },
        "u23_opa320_ainn_stability": {
            "R72_ohm": 100.0, "C38_nF": 1.0,
            "ac_peaking_r72_c38_dB": round(res_ac["RES_U23_OK_PEAK_DB"], 3),
            "ac_peaking_old_direct_100nF_dB": round(res_ac["RES_U23_BAD_PEAK_DB"], 2),
            "step_overshoot_r72_c38_pct": round(res_tr["RES_U23_OK_OS_PCT"], 2),
            "step_overshoot_old_direct_100nF_pct": round(res_tr["RES_U23_BD_OS_PCT"], 2),
        },
        "ref6225_output_cap_esr_stability": {
            "C36_nominal_uF": 22.0, "C36_derated_2p5V_uF": 18.0, "C37_behind_R55_nF": 100.0,
            "C36_mlcc_esr_mOhm": c36_esr_mOhm, "R55_series_esr_mOhm": r55_mOhm,
            "total_esr_mOhm": total_esr_mOhm, "ti_spec_esr_band_mOhm": [20.0, 100.0],
            "total_esr_in_spec_band": esr_in_band,
            "zout_peak_58mOhm_ohm": round(res_ac["RES_ZREF_OK_PK_OHM"], 4),
            "zout_peak_bare_8mOhm_ohm": round(res_ac["RES_ZREF_BAD_PK_OHM"], 4),
            "damping_improvement_dB": round(
                20.0 * math.log10(res_ac["RES_ZREF_BAD_PK_OHM"] / max(res_ac["RES_ZREF_OK_PK_OHM"], 1e-6)), 2
            ),
            "kickback_5mA_pp_58mOhm_mV": round(res_tr["RES_VREF_OK_KICK_PP_MV"], 3),
            "kickback_5mA_pp_bare8m_mV": round(res_tr["RES_VREF_BD_KICK_PP_MV"], 3),
            "post_8us_ringing_58mOhm_mV": round(res_tr["RES_VREF_OK_RING_MV"], 4),
            "post_8us_ringing_bare8m_mV": round(res_tr["RES_VREF_BD_RING_MV"], 4),
        },
        "ac_curves": ac_curve,
        "pass": passed,
    }


# =============================================================================
# PCB-SIM-1.10: Combo Site 3 U24 (SN74LVC1G08) Kill Gate + 4.7k POR Pull-Down
# =============================================================================
def sim_combo_site3_u24_kill_gate(
    work_dir: Path,
    ngspice_bin: str,
    run_ngspice: Callable,
    read_wrdata: Callable,
    downsample_xy: Callable,
) -> Dict[str, Any]:
    """Verify Combo Adapter Rev 2.1 Site 3 hardware shutdown path + R21=4.70k POR pull-down
    against FT232HL 75 kOhm TriSt-PU (R1 P0-2 & P1-10 timing separation).
    """
    wr_path = work_dir / "sim1_10_s3_kill.dat"
    netlist = f"""* PCB-SIM-1.10 Combo Site 3 U21 ALERT -> PAD_SAFE_KILL_N -> U24 SN74LVC1G08 -> U20 LT3045 + R21=4.7k POR
.options method=trap reltol=1e-3 abstol=1e-10 vntol=1e-5
.model Q_OD NMOS(VTO=0.8 KP=0.05 RD=20 RS=20)

V5v0 v5v0 0 5.0
V3v3 v3v3 0 3.3
V_req s3_en_req 0 3.3
R21 s3_en_req 0 4.70k

R24_pu v3v3 safe_kill_n 10.0k
C_skn safe_kill_n 0 25p

B_u24 u24_i 0 V = 3.3 * (0.5*(1+tanh((v(s3_en_req)-1.65)/0.1))) * (0.5*(1+tanh((v(safe_kill_n)-1.65)/0.1)))
R_u24 u24_i vcc_s3_en 150
C_u24 vcc_s3_en 0 20p
R39 vcc_s3_en 0 100k

Vset_s3 s3_set 0 1.200
B_u20 v5v0 s3_ldo I = (0.5*(1+tanh((v(vcc_s3_en)-1.24)/0.04))) * (0.100 * 0.5*(1+tanh(350.0*(v(s3_set)-v(s3_ldo)) + 0.2)))
C20 s3_ldo c20_e 10u
Rc20 c20_e 0 8m

R26 s3_ldo pad_vcc_s3 0.100
R27 s3_ldo pad_vcc_s3 10.0k

C39 pad_vcc_s3 c39_e 10u
Rc39 c39_e 0 8m
C40 pad_vcc_s3 c40_e 1u
Rc40 c40_e 0 12m
C25 pad_vcc_s3 c25_e 100n
Rc25 c25_e 0 18m
R33 pad_vcc_s3 r33_m 1.0
C42 r33_m 0 100n

R_s3_nom pad_vcc_s3 0 20.0
V_flt flt_c 0 PULSE(0 3.3 20u 50n 50n 900u 2000u)
S_flt pad_vcc_s3 flt_n flt_c 0 SW_S3
R_flt flt_n 0 20.0
.model SW_S3 SW(VT=1.65 VH=0.05 RON=0.05 ROFF=10Meg)

B_cmp cmp_r 0 V = 3.3 * (0.5*(1+tanh(((v(s3_ldo)-v(pad_vcc_s3)) - 8.5e-3)/0.2e-3)))
R_cmp cmp_r cmp_f 4.5k
C_cmp cmp_f 0 100p
B_lat lat_i 0 V = 3.3 * (0.5*(1+tanh((max(v(cmp_f), v(al_g)) - 1.65)/0.08)))
R_lat lat_i al_g 500
C_lat al_g 0 20p
M_u21 safe_kill_n al_g 0 0 Q_OD

* R1 P0-2 POR check: FT232HL 75k TriSt-PU to +3.3V vs Rev 2.1 R21=4.70k PD (standalone worst-case) vs old 100k PD
R_ft_pu v3v3 req_por_4k7 75.0k
R21_4k7 req_por_4k7 0 4.70k
B_u24_4k7 u24_4k7i 0 V = 3.3 * (0.5*(1+tanh((v(req_por_4k7)-1.65)/0.1)))
R_u24_4k7 u24_4k7i en_por_4k7 150
R39_4k7 en_por_4k7 0 100k

R_ft_old v3v3 req_por_100k 75.0k
R21_100k req_por_100k 0 100k
B_u24_old u24_oldi 0 V = 3.3 * (0.5*(1+tanh((v(req_por_100k)-1.65)/0.1)))
R_u24_old u24_oldi en_por_100k 150
R39_old en_por_100k 0 100k

.nodeset v(s3_ldo)=1.200 v(pad_vcc_s3)=1.194 v(r33_m)=1.194 v(safe_kill_n)=3.3 v(vcc_s3_en)=3.3 v(cmp_f)=0 v(al_g)=0
.control
tran 50n 800u
let i_r26_ma = (v(s3_ldo) - v(pad_vcc_s3)) / 0.100 * 1e3
meas tran v_s3_nom find v(pad_vcc_s3) at=15u
meas tran v_s3_max max v(pad_vcc_s3) from=19u to=790u
meas tran i_r26_pk max i_r26_ma from=19u to=40u
meas tran t_skn_mid when v(safe_kill_n)=1.65 fall=1 td=19u
meas tran t_skn_fall when v(safe_kill_n)=0.8 fall=1 td=19u
meas tran t_en_mid when v(vcc_s3_en)=1.65 fall=1 td=19u
meas tran t_en_fall when v(vcc_s3_en)=1.24 fall=1 td=19u
meas tran t_s3_10pct when v(pad_vcc_s3)=0.12 fall=1 td=20u
meas tran v_s3_end find v(pad_vcc_s3) at=790u
meas tran v_req_4k7 find v(req_por_4k7) at=15u
meas tran v_en_4k7 find v(en_por_4k7) at=15u
meas tran v_req_100k find v(req_por_100k) at=15u
meas tran v_en_100k find v(en_por_100k) at=15u
let prop_skn_us = (t_skn_fall - 20u) * 1e6
let prop_en_us = (t_en_fall - 20u) * 1e6
let u24_delay_ns = (t_en_mid - t_skn_mid) * 1e9
let disch_us = (t_s3_10pct - t_en_fall) * 1e6
let ov_mv = max(0, (v_s3_max - v_s3_nom) * 1e3)
echo "RES_V_S3_NOM_V" $&v_s3_nom
echo "RES_V_S3_OV_MV" $&ov_mv
echo "RES_I_R26_PK_MA" $&i_r26_pk
echo "RES_PROP_SKN_US" $&prop_skn_us
echo "RES_PROP_EN_US" $&prop_en_us
echo "RES_U24_GATE_NS" $&u24_delay_ns
echo "RES_DISCH_10PCT_US" $&disch_us
echo "RES_V_S3_END_V" $&v_s3_end
echo "RES_POR_REQ_4K7_V" $&v_req_4k7
echo "RES_POR_EN_4K7_V" $&v_en_4k7
echo "RES_POR_REQ_100K_V" $&v_req_100k
echo "RES_POR_EN_100K_V" $&v_en_100k
wrdata {wr_path.name} v(pad_vcc_s3) v(safe_kill_n) v(vcc_s3_en) i_r26_ma
quit
.endc
.end
"""
    res, _ = run_ngspice(work_dir, ngspice_bin, "sim1_10_s3_kill", netlist)
    arr = read_wrdata(wr_path)
    wave = downsample_xy(
        arr[:, 0] * 1e6,
        {"pad_vcc_s3_V": arr[:, 1], "pad_safe_kill_n_V": arr[:, 3], "vcc_s3_en_V": arr[:, 5], "i_r26_mA": arr[:, 7]},
        65, dense_windows=[(19.0, 26.0)],
    )
    wave["time_us"] = wave.pop("x")

    passed = (
        res["RES_PROP_EN_US"] < 5.0 and res["RES_V_S3_OV_MV"] <= 1.0
        and res["RES_I_R26_PK_MA"] <= 105.0 and res["RES_V_S3_END_V"] < 0.05
        and res["RES_POR_REQ_4K7_V"] < 0.25 and res["RES_POR_EN_4K7_V"] < 0.01
        and res["RES_POR_REQ_100K_V"] > 1.80 and res["RES_POR_EN_100K_V"] > 2.50
    )
    return {
        "gate_ic": "U24 SN74LVC1G08DBVR (VCC_S3_EN = VCC_S3_EN_REQ & PAD_SAFE_KILL_N)",
        "monitor_ic": "U21 INA228AIDGSR (I2C 0x44, R26=100 mOhm CSR1206FTR100, VBUS upstream)",
        "ldo_ic": "U20 LT3045EDD (1.200 V, R20=1.50k -> 100 mA ILIM)",
        "vcc_s3_nom_V": round(res["RES_V_S3_NOM_V"], 5),
        "peak_shunt_current_clamped_mA": round(res["RES_I_R26_PK_MA"], 2),
        "ina228_adc_conversion_min_us": 50.0,
        "ina228_adc_conversion_default_us": 1052.0,
        "prop_fault_to_pad_safe_kill_n_low_us": round(res["RES_PROP_SKN_US"], 4),
        "prop_fault_to_vcc_s3_en_low_us": round(res["RES_PROP_EN_US"], 4),
        "u24_gate_propagation_ns": round(res["RES_U24_GATE_NS"], 2),
        "vcc_s3_overshoot_mV": round(res["RES_V_S3_OV_MV"], 4),
        "vcc_s3_discharge_to_10pct_us": round(res["RES_DISCH_10PCT_US"], 2),
        "vcc_s3_final_at_790us_V": round(res["RES_V_S3_END_V"], 5),
        "por_ft232hl_75k_pu_vs_4k7_pd_req_V": round(res["RES_POR_REQ_4K7_V"], 4),
        "por_ft232hl_75k_pu_vs_4k7_pd_en_V": round(res["RES_POR_EN_4K7_V"], 6),
        "por_contrast_old_100k_pd_req_V": round(res["RES_POR_REQ_100K_V"], 4),
        "por_contrast_old_100k_pd_en_V": round(res["RES_POR_EN_100K_V"], 4),
        "waveform": wave,
        "pass": passed,
    }


# =============================================================================
# PCB-SIM-1.11: U25 (SN74LVC1G125) MISO Isolator & U26 (SN74LVC1G17) SMA1 Schmitt
# =============================================================================
def sim_miso_isolator_and_clk_schmitt(
    work_dir: Path,
    ngspice_bin: str,
    run_ngspice: Callable,
    read_wrdata: Callable,
    downsample_xy: Callable,
) -> Dict[str, Any]:
    """Verify Rev 7.1 R3 P0-1 & R1 P1-5 fixes in live ngspice-47:
      1. U25 (SN74LVC1G125, OE_N=SPI_CS_N_DUT): isolates non-tristate ASIC MISO (driving 0V)
         when CS_N=1 so AD5270 readback on HOST_SPI_MISO (R46=4.70k PU) stays 3.30 V with 0 mA contention
         (contrasting old direct 33 Ohm path stuck at ~57 mV!). Also verifies normal CS_N=0 readback.
      2. U26 (SN74LVC1G17) SMA1_REF_CLK conditioning (R80=49.9R, C80=100nF, R81/R82=10k/10k, D8 BAV199):
         converts +/-1 V bipolar 25 MHz sine to clean 0-3.3 V square wave with 0 uA substrate injection
         (contrasting direct unconditioned +/-1 V bipolar sine injecting >5 mA into substrate clamp!).
    """
    # Part A: U25 SN74LVC1G125 MISO tri-state isolation
    net_miso = """* PCB-SIM-1.11A U25 SN74LVC1G125 MISO Tri-State Isolation (R3 P0-1)
.model SW_OE SW(VT=1.65 VH=0.05 RON=15.0 ROFF=100Meg)
V3v3 v3v3 0 3.30

* Case 1: ASIC deselected (CS_N=3.3V -> U25 Hi-Z), ASIC uo_out[1] drives 0V (50R), AD5270 SDO HIGH (R46=4.70k PU)
Vcs_hi cs_hi 0 3.30
Vasic_0 asic_0 0 0.0
Rasic_0 asic_0 m_dut_1 50.0
* U25 active-low OE_N: switch conducts when v(0, cs_hi) > -1.65? Invert via ctrl_1 = 3.3 - cs_hi
B_oe1 oe1 0 V = 3.3 - v(cs_hi)
S_u25_1 m_dut_1 u25_y1 oe1 0 SW_OE
R35_1 u25_y1 host_miso_iso 33.0
R46_1 v3v3 host_miso_iso 4.70k
Vmon_iso host_miso_iso hm_iso_d 0
Rload_iso hm_iso_d 0 10Meg

* Case 2: Old defect contrast (direct R35=33R without U25, ASIC driving 0V via 50R while AD5270 SDO HIGH)
Rasic_old asic_0 m_old 50.0
Vmon_old m_old m_old_r 0
R35_old m_old_r host_miso_old 33.0
R46_old v3v3 host_miso_old 4.70k

* Case 3: ASIC selected (CS_N=0.0V -> U25 enabled), ASIC drives 0V and 3.3V cleanly
Vcs_lo cs_lo 0 0.0
B_oe_lo oe_lo 0 V = 3.3 - v(cs_lo)
Rasic_sel0 asic_0 m_sel0 50.0
S_u25_s0 m_sel0 y_sel0 oe_lo 0 SW_OE
R35_s0 y_sel0 host_miso_sel0 33.0
R46_s0 v3v3 host_miso_sel0 4.70k

Vasic_3v3 asic_3v3 0 3.30
Rasic_sel1 asic_3v3 m_sel1 50.0
S_u25_s1 m_sel1 y_sel1 oe_lo 0 SW_OE
R35_s1 y_sel1 host_miso_sel1 33.0
R46_s1 v3v3 host_miso_sel1 4.70k

.control
op
let v_iso = v(host_miso_iso)
let i_cont_ua = abs((v(v3v3) - v(host_miso_iso)) / 4700.0) * 1e6
let v_old_mv = v(host_miso_old) * 1e3
let i_old_ma = abs(i(Vmon_old)) * 1e3
let v_sel0 = v(host_miso_sel0)
let v_sel1 = v(host_miso_sel1)
echo "RES_MISO_ISO_HI_V" $&v_iso
echo "RES_MISO_CONT_UA" $&i_cont_ua
echo "RES_MISO_OLD_STUCK_MV" $&v_old_mv
echo "RES_MISO_OLD_CONT_MA" $&i_old_ma
echo "RES_MISO_SEL_LO_V" $&v_sel0
echo "RES_MISO_SEL_HI_V" $&v_sel1
quit
.endc
.end
"""
    res_miso, _ = run_ngspice(work_dir, ngspice_bin, "sim1_11a_miso", net_miso)

    # Part B: U26 SN74LVC1G17 SMA1_REF_CLK 25 MHz +/-1 V bipolar sine -> clean 0-3.3 V square wave
    wr_clk = work_dir / "sim1_11b_clk.dat"
    net_clk = f"""* PCB-SIM-1.11B U26 SN74LVC1G17 SMA1_REF_CLK Conditioning (+/-1V 25MHz Sine -> 0-3.3V Square)
.options method=trap reltol=1e-4 abstol=1e-11 vntol=1e-6
.model D_BAV199_DC D(IS=5e-9 N=1.85 RS=1.2 BV=85 IBV=1u CJO=0)
.model D_SUB D(IS=1e-12 N=1.05 RS=1.0)
V3v3 v3v3 0 3.30

* Lab 50 Ohm generator producing +/-1.0 V (2.0 Vpp) 25 MHz bipolar sine into 50 Ohm load (V_open = +/-2.0 V)
Vgen gen_open 0 SIN(0 2.0 25Meg)
Rgen gen_open sma1_in 50.0
R80 sma1_in 0 49.9
C80 sma1_in clk_bias 100n
R81 v3v3 clk_bias 10.0k
R82 clk_bias 0 10.0k
* D8 BAV199 dual clamp: separate junction CJO=1.5p from pure conduction diode to measure true substrate injection!
C_d8_lo clk_bias 0 1.5p
C_d8_hi clk_bias v3v3 1.5p
Vsub_m 0 d8_gnd 0
D8_lo d8_gnd clk_bias D_BAV199_DC
D8_hi clk_bias v3v3 D_BAV199_DC

* U26 SN74LVC1G17 Schmitt trigger (VT+ ~ 2.0 V, VT- ~ 1.2 V, 0.8 V hysteresis, ~1.5 ns edges)
* Hysteretic positive-feedback Schmitt macro: V_eff = v(clk_bias) + 0.40 * (v(clk_out)/1.65 - 1) vs 1.65 V
B_sch sch_i 0 V = 3.30 * 0.5 * (1 + tanh(((v(clk_bias) + 0.40 * (v(clk_out) / 1.65 - 1.0)) - 1.65) / 0.035))
R_sch sch_i clk_out 35.0
C_sch clk_out 0 15p

* Unconditioned direct bipolar contrast (direct +/-1V into ASIC GND ESD substrate diode!)
Rgen_raw gen_open raw_pin 50.0
Rterm_raw raw_pin 0 49.9
Vraw_sub 0 raw_gnd 0
D_raw_sub raw_gnd raw_pin D_SUB

.control
tran 0.1n 240n
let i_d8_sub_ua = abs(i(Vsub_m)) * 1e6
let i_raw_sub_ma = abs(i(Vraw_sub)) * 1e3
meas tran vbias_min min v(clk_bias) from=120n to=240n
meas tran vbias_max max v(clk_bias) from=120n to=240n
meas tran vout_min min v(clk_out) from=120n to=240n
meas tran vout_max max v(clk_out) from=120n to=240n
meas tran t_r1 when v(clk_out)=0.33 rise=1 td=120n
meas tran t_r2 when v(clk_out)=2.97 rise=1 td=120n
meas tran t_rise_50 when v(clk_out)=1.65 rise=1 td=120n
meas tran t_fall_50 when v(clk_out)=1.65 fall=1 td=t_rise_50
meas tran i_d8_pk max i_d8_sub_ua from=120n to=240n
meas tran i_raw_pk max i_raw_sub_ma from=120n to=240n
let tr_ns = (t_r2 - t_r1) * 1e9
let duty_pct = (t_fall_50 - t_rise_50) / 40.0n * 100.0
echo "RES_CLK_BIAS_MIN_V" $&vbias_min
echo "RES_CLK_BIAS_MAX_V" $&vbias_max
echo "RES_CLK_OUT_MIN_V" $&vout_min
echo "RES_CLK_OUT_MAX_V" $&vout_max
echo "RES_CLK_TR_NS" $&tr_ns
echo "RES_CLK_DUTY_PCT" $&duty_pct
echo "RES_CLK_SUB_INJ_UA" $&i_d8_pk
echo "RES_CLK_RAW_INJ_MA" $&i_raw_pk
wrdata {wr_clk.name} v(sma1_in) v(clk_bias) v(clk_out)
quit
.endc
.end
"""
    res_clk, _ = run_ngspice(work_dir, ngspice_bin, "sim1_11b_clk", net_clk)
    arr_c = read_wrdata(wr_clk)
    mc = arr_c[:, 0] >= 160e-9
    wave_c = downsample_xy(
        (arr_c[mc, 0] - 160e-9) * 1e9,
        {"sma1_bipolar_V": arr_c[mc, 1], "clk_ac_bias_V": arr_c[mc, 3], "ref_clk_sma1_V": arr_c[mc, 5]},
        55,
    )
    wave_c["time_ns"] = wave_c.pop("x")

    miso_ok = (
        res_miso["RES_MISO_ISO_HI_V"] >= 3.25
        and res_miso["RES_MISO_CONT_UA"] < 1.0
        and res_miso["RES_MISO_OLD_STUCK_MV"] < 100.0
        and res_miso["RES_MISO_SEL_LO_V"] < 0.15
        and res_miso["RES_MISO_SEL_HI_V"] >= 3.25
    )
    clk_ok = (
        res_clk["RES_CLK_BIAS_MIN_V"] >= 0.50 and res_clk["RES_CLK_BIAS_MAX_V"] <= 2.80
        and res_clk["RES_CLK_OUT_MIN_V"] <= 0.05 and res_clk["RES_CLK_OUT_MAX_V"] >= 3.25
        and res_clk["RES_CLK_TR_NS"] < 3.0
        and 44.0 <= res_clk["RES_CLK_DUTY_PCT"] <= 56.0
        and res_clk["RES_CLK_SUB_INJ_UA"] < 1.0
        and res_clk["RES_CLK_RAW_INJ_MA"] > 2.0
    )
    return {
        "u25_miso_tristate_isolator": {
            "ic": "U25 SN74LVC1G125DBVR (OE_N=SPI_CS_N_DUT, R35=33R, R46=4.70k PU)",
            "cs_hi_asic_0V_host_miso_V": round(res_miso["RES_MISO_ISO_HI_V"], 5),
            "cs_hi_contention_uA": round(res_miso["RES_MISO_CONT_UA"], 4),
            "old_direct_no_u25_stuck_low_mV": round(res_miso["RES_MISO_OLD_STUCK_MV"], 2),
            "old_direct_no_u25_contention_mA": round(res_miso["RES_MISO_OLD_CONT_MA"], 3),
            "cs_lo_asic_0V_host_miso_V": round(res_miso["RES_MISO_SEL_LO_V"], 5),
            "cs_lo_asic_3v3_host_miso_V": round(res_miso["RES_MISO_SEL_HI_V"], 5),
        },
        "u26_sma1_ref_clk_schmitt": {
            "chain": "J9 SMA1 -> R80=49.9R -> C80=100nF -> R81/R82=10k/10k + D8 BAV199 -> U26 SN74LVC1G17",
            "input_bipolar_sine_MHz": 25.0,
            "input_bipolar_Vpk": 1.0,
            "clk_ac_bias_min_V": round(res_clk["RES_CLK_BIAS_MIN_V"], 4),
            "clk_ac_bias_max_V": round(res_clk["RES_CLK_BIAS_MAX_V"], 4),
            "ref_clk_out_min_V": round(res_clk["RES_CLK_OUT_MIN_V"], 4),
            "ref_clk_out_max_V": round(res_clk["RES_CLK_OUT_MAX_V"], 4),
            "ref_clk_rise_10_90_ns": round(res_clk["RES_CLK_TR_NS"], 3),
            "ref_clk_duty_pct": round(res_clk["RES_CLK_DUTY_PCT"], 2),
            "substrate_diode_injection_uA": round(res_clk["RES_CLK_SUB_INJ_UA"], 4),
            "unconditioned_bipolar_contrast_mA": round(res_clk["RES_CLK_RAW_INJ_MA"], 2),
            "waveform": wave_c,
        },
        "pass": bool(miso_ok and clk_ok),
    }
