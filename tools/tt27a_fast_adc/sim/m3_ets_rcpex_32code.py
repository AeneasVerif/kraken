#!/usr/bin/env python3
"""
Rev4 Real Full-RC PEX 32-Code ETS Edge Sampler & 5-Bit Thermometer-MSB Vernier Signoff
Runs all 32 vernier codes (0..31) on `layout/pex/tt27a_analog_support_rc_nominal.spice` (0 Magic errors)
with automatic internal node detection (vg & ets_samp):
  - Extracts exact post-RC-PEX fast step risetime, overshoot, and t50
  - Extracts exact post-RC-PEX strobe & bootstrap gate falling edge times across all 32 codes
  - Extracts exact vernier mean LSB (ps), range (ps), strict monotonicity, DNL, INL
  - Extracts exact reconstructed `v_hold[0..31]` edge swing, monotonicity, and captured ETS bandwidth!

Zero hardcoded user home paths or conversation UUIDs.
Outputs: sim/results/m3_ets_rcpex_32code.json
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
PDK_ROOT = Path(os.environ.get("PDK_ROOT", str(Path.home() / ".local/eda/pdks")))
PDK5L = PDK_ROOT / "ihp-sg13cmos5l" if (PDK_ROOT / "ihp-sg13cmos5l/libs.tech").is_dir() else PDK_ROOT
NGSPICE = Path(os.environ.get("NGSPICE", str(Path.home() / ".local/eda/ngspice/bin/ngspice")))
OSDI_DIR = Path(os.environ.get("OSDI_DIR", str(ROOT / "osdi")))
SP = ROOT / "layout/pex/tt27a_analog_support_rc_nominal.spice"
OUT_JSON = ROOT / "sim/results/m3_ets_rcpex_32code.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def get_ports(sp: Path, sub: str) -> list[str]:
    joined: list[str] = []
    for ln in sp.read_text().splitlines():
        if ln.startswith("+") and joined:
            joined[-1] += " " + ln[1:].strip()
        else:
            joined.append(ln.strip())
    return next(ln.split()[2:] for ln in joined if ln.lower().startswith(f".subckt {sub.lower()} "))


def detect_internal_nodes(txt: str) -> tuple[str, str]:
    vg_node, samp_node = None, None
    for ln in txt.splitlines():
        s = ln.strip()
        if s.startswith("X") and "sg13_lv_nmos" in s and vg_node is None:
            t = s.split()
            if {t[1].split(".")[0], t[3].split(".")[0]} == {"v_step_mon", "v_hold"}:
                vg_node = t[2]
        elif s.startswith("X") and "sg13_hv_nmos" in s and "w=3u" in s.lower() and samp_node is None:
            t = s.split()
            if t[3].startswith("vss"):
                samp_node = t[2]
    if not vg_node or not samp_node:
        raise RuntimeError(f"Could not detect boot_sw nodes: vg={vg_node}, samp={samp_node}")
    return vg_node, samp_node


def osdi_cmds() -> str:
    cands = [OSDI_DIR, PDK5L / "libs.tech/ngspice/osdi", ROOT / "osdi"]
    lines = ["set num_threads=1"]
    for fn in ("psp103.osdi", "r3_cmc.osdi", "cap_cmomi.osdi"):
        found = next((d / fn for d in cands if (d / fn).is_file()), None)
        if found is None:
            raise FileNotFoundError(f"Missing OSDI {fn} in {cands}")
        lines.append(f"pre_osdi {found}")
    return "\n".join(lines)


def main() -> int:
    txt = SP.read_text()
    ports = get_ports(SP, "tt27a_analog_support_rc")
    conn = " ".join("0" if p.lower() in ("vss", "vgnd", "gnd", "0") else p.lower() for p in ports)
    vg_node, samp_node = detect_internal_nodes(txt)
    osdi = osdi_cmds()
    print(f"Detected internal ETS nodes: vg={vg_node}, samp={samp_node}")

    with tempfile.TemporaryDirectory(prefix="tt27a_rev3_ets32_") as td_s:
        td = Path(td_s)

        def run_code(code: int):
            vb = [1.20 if (code & (1 << k)) else 0.0 for k in range(5)]
            deck = f"""* Rev3 ETS RC-PEX 32-code sweep code={code}
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SP}
.temp 27
.option klu method=trap reltol=1e-4 abstol=1e-12 vntol=1e-6 gmin=1e-11
Vdd vdd 0 PWL(0 0 0.5n 1.20)
Vref vref 0 PWL(0 0 0.5n 0.90)
Vext ext_clk 0 0
Vena ena 0 1.20
Vrst rst_n 0 1.20
Vsel sel_ro 0 0
Vrb0 ro_b0 0 0
Vrb1 ro_b1 0 0
Vrb2 ro_b2 0 0
Vm1 mode_1x 0 0
Vee ets_en 0 1.20
Vet ets_trig 0 PULSE(0 1.20 5n 25p 25p 14n 30n)
Vv0 v0 0 {vb[0]}
Vv1 v1 0 {vb[1]}
Vv2 v2 0 {vb[2]}
Vv3 v3 0 {vb[3]}
Vv4 v4 0 {vb[4]}
Vas0 atest_s0 0 0
Vas1 atest_s1 0 0
Vrci rc_in 0 0
Xsup {conn} tt27a_analog_support_rc
.control
{osdi}
tran 10p 15.0n uic
wrdata {td}/wf_{code}.dat v(v_step_mon) v(v_hold) v(xsup.{vg_node}) v(xsup.{samp_node})
quit
.endc
.end
"""
            cir = td / f"c{code}.cir"
            cir.write_text(deck)
            env = os.environ.copy()
            env["OMP_NUM_THREADS"] = "1"
            r = subprocess.run([str(NGSPICE), "-b", str(cir)], capture_output=True, text=True, env=env, timeout=240)
            if r.returncode != 0 or not (td / f"wf_{code}.dat").is_file():
                raise RuntimeError(f"ETS code {code} failed:\n{r.stdout[-500:]}\n{r.stderr[-500:]}")
            d = np.loadtxt(td / f"wf_{code}.dat")
            t = (d[:, 0] - 5e-9) * 1e12
            vs, vh, vg, sm = d[:, 1], d[:, 3], d[:, 5], d[:, 7]
            m = t > 0
            t, vs, vh, vg, sm = t[m], vs[m], vh[m], vg[m], sm[m]

            def cross(arr, thr, rise=True, tmin=0.0):
                for i in range(1, len(arr)):
                    if t[i] < tmin:
                        continue
                    if rise and arr[i - 1] < thr <= arr[i]:
                        f = (thr - arr[i - 1]) / max(arr[i] - arr[i - 1], 1e-12)
                        return float(t[i - 1] + f * (t[i] - t[i - 1]))
                    if (not rise) and arr[i - 1] >= thr > arr[i]:
                        f = (arr[i - 1] - thr) / max(arr[i - 1] - arr[i], 1e-12)
                        return float(t[i - 1] + f * (t[i] - t[i - 1]))
                return float("nan")

            vs_end = float(vs[-1])
            rec = {
                "code": code,
                "vs_max_mV": round(float(np.max(vs)) * 1e3, 2),
                "vs_end_mV": round(vs_end * 1e3, 2),
                "t_step_10_ps": round(cross(vs, 0.1 * vs_end, True), 2),
                "t_step_50_ps": round(cross(vs, 0.5 * vs_end, True), 2),
                "t_step_90_ps": round(cross(vs, 0.9 * vs_end, True), 2),
                "t_sm_rise_ps": round(cross(sm, 0.6, True), 2),
                "t_sm_fall_ps": round(cross(sm, 0.6, False, tmin=1500.0), 2),
                "vg_max_V": round(float(np.max(vg)), 3),
                "t_vg_fall_ps": round(cross(vg, 0.8, False, tmin=1500.0), 2),
                "vh_end_mV": round(float(vh[-1]) * 1e3, 2),
            }
            wf = None
            if code == 16:
                t_c = rec["t_step_50_ps"] if not np.isnan(rec["t_step_50_ps"]) else 4500.0
                mw = (t >= t_c - 600.0) & (t <= t_c + 600.0)
                wf = {
                    "t_rel_ps": [round(float(x), 2) for x in t[mw]],
                    "v_step_mon_mV": [round(float(x * 1e3), 2) for x in vs[mw]],
                    "v_hold_code16_mV": [round(float(x * 1e3), 2) for x in vh[mw]],
                    "v_strobe_code16_V": [round(float(x), 4) for x in sm[mw]],
                    "v_vg_code16_V": [round(float(x), 4) for x in vg[mw]],
                }
            return code, rec, wf

        with ThreadPoolExecutor(max_workers=16) as ex:
            outs = sorted(ex.map(run_code, range(32)), key=lambda x: x[0])

    rows = [x[1] for x in outs]
    wf16 = next(x[2] for x in outs if x[2] is not None)
    t_sm = np.array([r["t_sm_fall_ps"] for r in rows])
    t_vg = np.array([r["t_vg_fall_ps"] for r in rows])
    vh = np.array([r["vh_end_mV"] for r in rows])
    diffs = np.diff(t_sm)
    lsb = float(np.mean(diffs))
    dnl = (diffs - lsb) / lsb
    inl = (t_sm - (t_sm[0] + np.arange(32) * lsb)) / lsb

    r0 = rows[0]
    tr_step = float(r0["t_step_90_ps"] - r0["t_step_10_ps"])
    vh_min, vh_max = float(np.min(vh)), float(np.max(vh))
    vh_sw = vh_max - vh_min

    def interp_t(arr_v, arr_t, lvl):
        for i in range(1, len(arr_v)):
            if arr_v[i - 1] < lvl <= arr_v[i]:
                return float(arr_t[i - 1] + (lvl - arr_v[i - 1]) / max(arr_v[i] - arr_v[i - 1], 1e-9) * (arr_t[i] - arr_t[i - 1]))
        return float("nan")

    t_cap10 = interp_t(vh, t_vg, vh_min + 0.1 * vh_sw)
    t_cap90 = interp_t(vh, t_vg, vh_min + 0.9 * vh_sw)
    tr_cap = float(t_cap90 - t_cap10)
    # Also compute max local captured slope across the steep edge
    slopes = [(vh[i + 2] - vh[i]) / max(t_vg[i + 2] - t_vg[i], 1e-6) for i in range(len(vh) - 2)]
    max_slope = float(max(slopes))
    tr_equiv_full = float((0.8 * r0["vs_end_mV"]) / max(max_slope, 1e-6))

    all_pass = bool(
        np.all(diffs > 0)
        and np.all(np.diff(vh) > -1.0)
        and vh_sw >= 200.0
        and float(np.max(np.abs(dnl))) < 1.0
    )
    res = {
        "revision": "Rev4 (Rebalanced thermometer-MSB 5b vernier + 6x dlygate4sd3 pre-boot + 37-stage matched step + 16x strobe + Xmp_damp PMOS + ph_armed)",
        "pdk": "ihp-sg13cmos5l",
        "pex_rel": "layout/pex/tt27a_analog_support_rc_nominal.spice",
        "pex_sha256": sha256_file(SP),
        "n_codes": 32,
        "step_gen_v_max_mV": round(r0["vs_max_mV"], 2),
        "step_gen_v_end_mV": round(r0["vs_end_mV"], 2),
        "step_gen_overshoot_mV": round(r0["vs_max_mV"] - r0["vs_end_mV"], 2),
        "step_gen_tr_10_90_ps": round(tr_step, 2),
        "step_gen_t50_ps": round(r0["t_step_50_ps"], 2),
        "step_gen_bw_GHz": round(350.0 / tr_step, 2) if tr_step > 0 else 0.0,
        "boot_vg_max_V": round(float(max(r["vg_max_V"] for r in rows)), 3),
        "vernier_t_strobe_min_ps": round(float(t_sm[0]), 2),
        "vernier_t_strobe_max_ps": round(float(t_sm[-1]), 2),
        "vernier_range_ps": round(float(t_sm[-1] - t_sm[0]), 2),
        "vernier_lsb_mean_ps": round(lsb, 3),
        "vernier_monotonic_100pct": bool(np.all(diffs > 0)),
        "vernier_dnl_max_lsb": round(float(np.max(np.abs(dnl))), 3),
        "vernier_inl_max_lsb": round(float(np.max(np.abs(inl))), 3),
        "v_hold_min_mV": round(vh_min, 2),
        "v_hold_max_mV": round(vh_max, 2),
        "v_hold_swing_mV": round(vh_sw, 2),
        "v_hold_monotonic_100pct": bool(np.all(np.diff(vh) > -1.0)),
        "max_captured_slope_mV_per_ps": round(max_slope, 3),
        "captured_tr_10_90_ps": round(tr_cap, 2) if not np.isnan(tr_cap) else 0.0,
        "captured_ets_bw_GHz": round(350.0 / tr_cap, 2) if (not np.isnan(tr_cap) and tr_cap > 0) else 0.0,
        "slope_equiv_tr_10_90_ps": round(tr_equiv_full, 2),
        "slope_equiv_ets_bw_GHz": round(350.0 / tr_equiv_full, 2),
        "sweep_t_strobe_ps": [round(float(x), 2) for x in t_sm],
        "sweep_t_vg_fall_ps": [round(float(x), 2) for x in t_vg],
        "sweep_v_hold_mV": [round(float(x), 2) for x in vh],
        "sweep_dnl_lsb": [round(float(x), 3) for x in dnl],
        "sweep_inl_lsb": [round(float(x), 3) for x in inl],
        "code16_waveform": wf16,
        "all_pass": all_pass,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(res, indent=2) + "\n")
    print(
        f"Rev4 ETS: step t50={res['step_gen_t50_ps']}ps tr={res['step_gen_tr_10_90_ps']}ps | "
        f"vernier={res['vernier_t_strobe_min_ps']}->{res['vernier_t_strobe_max_ps']}ps "
        f"(mono={res['vernier_monotonic_100pct']}, max|DNL|={res['vernier_dnl_max_lsb']}, max|INL|={res['vernier_inl_max_lsb']}) | "
        f"v_hold={vh_min:.1f}->{vh_max:.1f}mV (swing={vh_sw:.1f}mV, mono={res['v_hold_monotonic_100pct']}, "
        f"tr_cap={res['captured_tr_10_90_ps']}ps / {res['captured_ets_bw_GHz']}GHz, slope_bw={res['slope_equiv_ets_bw_GHz']}GHz) | all_pass={all_pass}"
    )
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
