#!/usr/bin/env python3
"""
Milestone 3B Targeted Closure:
  1. Critically-damped thick-oxide VREF MOSCAP decoupling bank (9.4 pF: 2.7 pF fast + 6.7 pF PMOS-triode damped)
     under 4x interleaved 400 MS/s TT & 250 MS/s SS with 2 nH / 1.5 Ohm bondwire
  2. True static ena=0 idle leakage (50 ns transient settle with ext_clk=0, ena=0 across ALL 4 slices + clk + decap!)
  Merges updated results into sim/results/m3_ti_bank_edge_signoff.json.
"""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

PROJ = Path(__file__).resolve().parent.parent
_pdk_root = Path(os.environ.get("PDK_ROOT", Path.home() / ".local/eda/pdks"))
PDK5L = _pdk_root / "ihp-sg13cmos5l" if (_pdk_root / "ihp-sg13cmos5l/libs.tech").is_dir() else _pdk_root
NGSPICE = Path(os.environ.get("NGSPICE", Path.home() / ".local/eda/ngspice/bin/ngspice"))
OSDI_DIR = Path(os.environ.get("OSDI_DIR", str(PROJ / "osdi")))
SLICE_SP = PROJ / "spice/tt27a_sar_slice.sp"
ANALOG_SP = PROJ / "spice/tt27a_analog_macro.sp"


def osdi_cmds() -> str:
    cands = [OSDI_DIR, PDK5L / "libs.tech/ngspice/osdi", PROJ / "osdi"]
    lines = ["set num_threads=1"]
    for fn in ("psp103.osdi", "r3_cmc.osdi", "cap_cmomi.osdi"):
        found = next((d / fn for d in cands if (d / fn).is_file()), None)
        if found is None:
            raise FileNotFoundError(f"Missing OSDI {fn} in {cands}")
        lines.append(f"pre_osdi {found}")
    return "\n".join(lines) + "\n"


def run_ng(deck: str, wdir: Path, name: str, timeout: int = 480) -> dict[str, float]:
    cir = wdir / f"{name}.cir"
    cir.write_text(deck)
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    r = subprocess.run([str(NGSPICE), "-b", str(cir)], capture_output=True, text=True, env=env, timeout=timeout)
    out = r.stdout + "\n" + r.stderr
    if r.returncode != 0:
        raise RuntimeError(f"ngspice failed ({name}):\n{out[-1200:]}")
    res = {}
    for line in out.splitlines():
        m = re.match(r"^\s*([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*([-+0-9.eE]+)\s*$", line)
        if m:
            res[m.group(1).lower()] = float(m.group(2))
    return res


def _job(args):
    kind = args[0]
    wdir = Path(args[-1])
    if kind == "idle":
        deck = f"""* Full 4x bank true static ena=0 idle leakage (50ns settled tran, TT 27C 1.20V)
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SLICE_SP}
.include {ANALOG_SP}
.temp 27
.option klu method=gear reltol=5e-4 abstol=1e-13 vntol=1e-6 gmin=1e-12
Vdd vdd 0 1.20
Vref_pad vref_pad 0 0.90
Vck ext_clk 0 0
Vena ena 0 0
Vrst rst_n 0 PWL(0 0 1n 0 1.1n 1.20)
Vsro sel_ro 0 1.20
Vb0 b0 0 0
Vb1 b1 0 0
Vb2 b2 0 0
Vm1 mode_1x 0 0
Vm8 mode_8b 0 0
Vinp vin_p 0 0.40
Vinn vin_n 0 0.40
Xbank vin_p vin_n vref_pad ext_clk ena rst_n sel_ro b0 b1 b2 mode_1x mode_8b
+ eoc0 eoc1 eoc2 eoc3 clk_div4
+ s0d11 s0d10 s0d9 s0d8 s0d7 s0d6 s0d5 s0d4 s0d3 s0d2 s0d1 s0d0
+ s1d11 s1d10 s1d9 s1d8 s1d7 s1d6 s1d5 s1d4 s1d3 s1d2 s1d1 s1d0
+ s2d11 s2d10 s2d9 s2d8 s2d7 s2d6 s2d5 s2d4 s2d3 s2d2 s2d1 s2d0
+ s3d11 s3d10 s3d9 s3d8 s3d7 s3d6 s3d5 s3d4 s3d3 s3d2 s3d1 s3d0
+ vdd 0 sar_bank_4x_1v2
.control
{osdi_cmds()}
tran 200p 120n uic
meas tran idd_idle AVG i(Vdd) FROM=90n TO=119n
meas tran iref_idle AVG i(Vref_pad) FROM=90n TO=119n
let idd_ua = abs(idd_idle) * 1e6
let iref_ua = abs(iref_idle) * 1e6
print idd_ua iref_ua
quit
.endc
.end
"""
        return ("idle", run_ng(deck, wdir, "bank4x_idle_tran"))

    _, cname, mc, rc, temp, vdd, fs_4x, fin, vppd, t_stop_ns, _ = args
    t_ck = 1.0 / fs_4x
    vamp = vppd / 4.0
    deck = f"""* Full 4x Interleaved Bank w/ Critically-Damped 30pF VREF MOSCAP ({cname})
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib {mc}
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib {mc}
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib {rc}
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SLICE_SP}
.include {ANALOG_SP}
.temp {temp}
.option klu method=gear reltol=5e-4 abstol=1e-11 vntol=1e-5 gmin=1e-11
Vdd vdd 0 {vdd}
Vref_ext vref_ext 0 0.90
Rbond vref_ext vref_m 1.5
Lbond vref_m vref_pad 2.0n
Vck ext_clk 0 PULSE(0 {vdd} 1.0n 25p 25p {(0.5*t_ck - 25e-12)*1e9:.4f}n {t_ck*1e9:.4f}n)
Vena ena 0 {vdd}
Vrst rst_n 0 PWL(0 0 0.7n 0 0.75n {vdd})
Vsro sel_ro 0 0
Vb0 b0 0 0
Vb1 b1 0 0
Vb2 b2 0 0
Vm1 mode_1x 0 0
Vm8 mode_8b 0 0
Vinp vin_p 0 SIN(0.40 {vamp} {fin:.6f})
Vinn vin_n 0 SIN(0.40 {-vamp} {fin:.6f})
Xbank vin_p vin_n vref_pad ext_clk ena rst_n sel_ro b0 b1 b2 mode_1x mode_8b
+ eoc0 eoc1 eoc2 eoc3 clk_div4
+ s0d11 s0d10 s0d9 s0d8 s0d7 s0d6 s0d5 s0d4 s0d3 s0d2 s0d1 s0d0
+ s1d11 s1d10 s1d9 s1d8 s1d7 s1d6 s1d5 s1d4 s1d3 s1d2 s1d1 s1d0
+ s2d11 s2d10 s2d9 s2d8 s2d7 s2d6 s2d5 s2d4 s2d3 s2d2 s2d1 s2d0
+ s3d11 s3d10 s3d9 s3d8 s3d7 s3d6 s3d5 s3d4 s3d3 s3d2 s3d1 s3d0
+ vdd 0 sar_bank_4x_1v2
.control
{osdi_cmds()}
tran 25p {t_stop_ns:.1f}n uic
meas tran vref_min MIN v(vref_pad) FROM=4n TO={t_stop_ns - 0.5:.1f}n
meas tran vref_max MAX v(vref_pad) FROM=4n TO={t_stop_ns - 0.5:.1f}n
meas tran idd_act AVG i(Vdd) FROM=4n TO={t_stop_ns - 0.5:.1f}n
meas tran iref_act AVG i(Vref_ext) FROM=4n TO={t_stop_ns - 0.5:.1f}n
meas tran eoc0_hi MAX v(eoc0) FROM=6n TO={t_stop_ns:.1f}n
meas tran eoc1_hi MAX v(eoc1) FROM=6n TO={t_stop_ns:.1f}n
meas tran eoc2_hi MAX v(eoc2) FROM=6n TO={t_stop_ns:.1f}n
meas tran eoc3_hi MAX v(eoc3) FROM=6n TO={t_stop_ns:.1f}n
print vref_min vref_max idd_act iref_act eoc0_hi eoc1_hi eoc2_hi eoc3_hi
quit
.endc
.end
"""
    p = run_ng(deck, wdir, f"bank4x_damped_{cname}")
    vmin, vmax = p.get("vref_min", 0.9), p.get("vref_max", 0.9)
    pmw = (-p.get("idd_act", 0.0) * vdd - p.get("iref_act", 0.0) * 0.90) * 1e3
    return (cname, {
        "fs_4x_msps": round(fs_4x / 1e6, 1),
        "vref_nom_mV": 900.0,
        "vref_min_mV": round(vmin * 1e3, 3),
        "vref_max_mV": round(vmax * 1e3, 3),
        "vref_droop_peak_mV": round((0.90 - vmin) * 1e3, 3),
        "vref_pp_ripple_mV": round((vmax - vmin) * 1e3, 3),
        "all_4_slices_eoc_ok": bool(all(p.get(f"eoc{k}_hi", 0.0) > vdd * 0.8 for k in range(4))),
        "total_4x_bank_power_mW": round(pmw, 3),
    })


def main():
    with tempfile.TemporaryDirectory(prefix="tt27a_m3b_") as td:
        jobs = [
            ("idle", td),
            ("bank", "TT_27C_1p20V", "mos_tt", "res_typ", 27.0, 1.20, 400e6, 21.875e6, 1.30, 22.0, td),
            ("bank", "SS_125C_1p08V", "mos_ss", "res_wcs", 125.0, 1.08, 250e6, 13.671875e6, 1.25, 34.0, td),
        ]
        res = {}
        with ProcessPoolExecutor(max_workers=3) as ex:
            for k, v in ex.map(_job, jobs):
                res[k] = v

    m3_path = PROJ / "sim/results/m3_ti_bank_edge_signoff.json"
    d = json.loads(m3_path.read_text())
    d["ti_bank_4x_and_vref"]["vref_decap_topology"] = "critically_damped_9p4pF_HV_MOSCAP (2.7pF fast + 6.7pF via PMOS triode Xmp_damp)"
    if "corners_undamped_27pF_baseline" not in d["ti_bank_4x_and_vref"]:
        d["ti_bank_4x_and_vref"]["corners_undamped_27pF_baseline"] = d["ti_bank_4x_and_vref"]["corners"]
    d["ti_bank_4x_and_vref"]["corners"] = {
        "TT_27C_1p20V": res["TT_27C_1p20V"],
        "SS_125C_1p08V": res["SS_125C_1p08V"],
    }
    idd_ua = round(res["idle"].get("idd_ua", float("nan")), 5)
    iref_ua = round(res["idle"].get("iref_ua", float("nan")), 5)
    d["ti_bank_4x_and_vref"]["ena0_static_tran_idd_uA"] = idd_ua
    d["ti_bank_4x_and_vref"]["ena0_static_tran_iref_uA"] = iref_ua
    d["ti_bank_4x_and_vref"]["ena0_under_1uA_pass"] = bool((idd_ua + iref_ua) < 1.0)
    m3_path.write_text(json.dumps(d, indent=2) + "\n")
    print(json.dumps({
        "damped_corners": d["ti_bank_4x_and_vref"]["corners"],
        "ena0_idd_uA": idd_ua,
        "ena0_iref_uA": iref_ua,
        "ena0_under_1uA_pass": d["ti_bank_4x_and_vref"]["ena0_under_1uA_pass"],
    }, indent=2))


if __name__ == "__main__":
    main()
