#!/usr/bin/env python3
"""
Rev4 Post-RC-PEX On-Die Fast-Signal Characterization of `sar_async_slice_1v2_rc_nominal.spice`
Part A: Exact post-RC-PEX track-mode differential -3 dB analog bandwidth on CDAC top plates
        (10 MHz -> 4.0 GHz transient sinusoidal envelope while bootstrapped switch is ON).
Part B: Exact post-RC-PEX high-fin sub-sampling 32-pt coherent FFTs at fs = 28 MS/s (1.00 Vppd, Vcm=0.40 V,
        method=trap reltol=1e-4, klu) across fin = [62.125, 146.125, 286.125, 510.125] MHz
        (all coherently aliasing to bin 7, combined with verified 6.125 MHz baseline!).
Saves to sim/results/m2_rcpex_highfin_signoff.json.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import math
import os
import re
import subprocess
import tempfile
from pathlib import Path
import numpy as np

PROJ = Path(__file__).resolve().parent.parent
_pdk_root = Path(os.environ.get("PDK_ROOT", Path.home() / ".local/eda/pdks"))
PDK5L = _pdk_root / "ihp-sg13cmos5l" if (_pdk_root / "ihp-sg13cmos5l/libs.tech").is_dir() else _pdk_root
NGSPICE = Path(os.environ.get("NGSPICE", Path.home() / ".local/eda/ngspice/bin/ngspice"))
OSDI_DIR = Path(os.environ.get("OSDI_DIR", str(PROJ / "osdi")))
SP_NOM = PROJ / "layout/pex/sar_async_slice_1v2_rc_nominal.spice"


def osdi_cmds() -> str:
    cands = [OSDI_DIR, PDK5L / "libs.tech/ngspice/osdi", PROJ / "osdi"]
    lines = ["set num_threads=1"]
    for fn in ("psp103.osdi", "r3_cmc.osdi", "cap_cmomi.osdi"):
        found = next((d / fn for d in cands if (d / fn).is_file()), None)
        if found is None:
            raise FileNotFoundError(f"Missing OSDI {fn} in {cands}")
        lines.append(f"pre_osdi {found}")
    return "\n".join(lines)

def detect_top_plates(sp: Path) -> tuple[str, str]:
    from collections import defaultdict
    cnt = defaultdict(int)
    for ln in sp.read_text().splitlines():
        if "cap_cmomi" in ln and ln.strip().startswith("X"):
            cnt[ln.split()[2]] += 1
    tops = [k for k, c in sorted(cnt.items(), key=lambda kv: -kv[1]) if c >= 60]
    if len(tops) < 2:
        raise RuntimeError(f"Could not detect 2 CDAC top plates in {sp}: {tops}")
    return tops[0], tops[1]


def get_ports(sp: Path, sub: str) -> list[str]:
    joined = []
    for ln in sp.read_text().splitlines():
        if ln.startswith("+") and joined:
            joined[-1] += " " + ln[1:].strip()
        else:
            joined.append(ln.strip())
    return next(ln.split()[2:] for ln in joined if ln.lower().startswith(f".subckt {sub.lower()} "))


def parse_prints(text: str) -> dict[str, float]:
    return {
        m.group(1).lower(): float(m.group(2))
        for ln in text.splitlines()
        if (m := re.match(r"^\s*([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*([-+0-9.eE]+)\s*$", ln))
    }


def run_sp(deck: str, td: Path, name: str, timeout: int = 600) -> str:
    cir = td / f"{name}.cir"
    cir.write_text(deck)
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    r = subprocess.run([str(NGSPICE), "-b", str(cir)], capture_output=True, text=True, env=env, timeout=timeout)
    out = r.stdout + "\n" + r.stderr
    if r.returncode != 0 or "aborted" in out.lower():
        raise RuntimeError(f"ngspice failed ({name}):\n{out[-600:]}")
    return out


def compute_fft_metrics(y: np.ndarray, m_bin: int) -> dict[str, float]:
    n_pts = len(y)
    y0 = y - np.mean(y)
    spec = np.abs(np.fft.rfft(y0)) ** 2
    sig = float(spec[m_bin])
    nd = float(np.sum(spec[1:]) - sig)
    sndr = 10.0 * math.log10(sig / max(nd, 1e-30))
    sp = spec[1:].copy()
    sp[m_bin - 1] = 0.0
    sfdr = 10.0 * math.log10(sig / max(float(np.max(sp)), 1e-30))
    hd2_b = (2 * m_bin) % n_pts
    hd2_b = n_pts - hd2_b if hd2_b > n_pts // 2 else hd2_b
    hd3_b = (3 * m_bin) % n_pts
    hd3_b = n_pts - hd3_b if hd3_b > n_pts // 2 else hd3_b
    hd2 = 10.0 * math.log10(max(float(spec[hd2_b]), 1e-30) / max(sig, 1e-30))
    hd3 = 10.0 * math.log10(max(float(spec[hd3_b]), 1e-30) / max(sig, 1e-30))
    return {
        "sndr_dB": round(sndr, 2),
        "sfdr_dB": round(sfdr, 2),
        "hd2_dBc": round(hd2, 2),
        "hd3_dBc": round(hd3, 2),
        "enob_bits": round((sndr - 1.76) / 6.02, 2),
        "fund_amp_mV": round(float(2.0 * math.sqrt(sig) / n_pts), 2),
    }


def main():
    top_n, top_p = detect_top_plates(SP_NOM)
    ports = get_ports(SP_NOM, "sar_slice_rc_nominal")
    conn_str = " ".join("0" if p.lower() in ("vss", "vgnd", "gnd", "0") else p.lower() for p in ports)
    m1 = json.loads((PROJ / "sim/results/m1_sar_slice_signoff.json").read_text())
    w_nom = np.array([m1["cdac_split_12b_se"]["weights_mV"][f"b{k}"] for k in range(11, -1, -1)])
    osdi = osdi_cmds()

    with tempfile.TemporaryDirectory(prefix="tt27a_highfin_") as td_s:
        td = Path(td_s)

        # Part A: Track-mode differential -3 dB analog bandwidth directly on CDAC top plates (25 MHz -> 4 GHz)
        print("1. Measuring Rev4 RC-PEX Track-and-Hold -3 dB Analog Bandwidth (25 MHz -> 4 GHz)...")
        bw_freqs_mhz = [25, 50, 100, 250, 500, 1000, 1500, 2000, 3000, 4000]

        def bw_job(fmhz):
            fin = fmhz * 1e6
            t_per_sig = 1.0 / fin
            # Hold samp=0 for 3.5 ns (precharge C_boot), then samp=1.20 V for track window covering >= 1.2 cycles!
            t_on = 3.5e-9
            t_settle = 2.0e-9
            t_win = max(2.0e-9, 1.15 * t_per_sig)
            t_m1 = t_on + t_settle
            t_m2 = t_m1 + t_win
            t_stop = t_m2 + 0.1e-9
            tstep = min(40e-12, t_per_sig / 24.0)
            vamp = 0.20  # 0.80 Vppd differential
            deck = f"""* Rev2B RC-PEX Track-Mode BW @ {fmhz} MHz
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SP_NOM}
.temp 27
.option klu method=trap reltol=1e-4 abstol=1e-12 vntol=1e-6 gmin=1e-11
Vdd vdd 0 PWL(0 0 0.5n 1.20)
Vref vref 0 0.90
Vmode mode_8b 0 0
Vsamp samp 0 PWL(0 0 {t_on*1e9:.3f}n 0 {(t_on+25e-12)*1e9:.3f}n 1.20)
Vinp vin_p 0 SIN(0.40 {vamp} {fin:.3f})
Vinn vin_n 0 SIN(0.40 {-vamp} {fin:.3f})
Xsar {conn_str} sar_slice_rc_nominal
.control
{osdi}
tran {tstep*1e12:.3f}p {t_stop*1e9:.3f}n uic
let vdiff_top = v(xsar.{top_p}) - v(xsar.{top_n})
let vdiff_in  = v(vin_p) - v(vin_n)
meas tran top_pp PP vdiff_top FROM={t_m1*1e9:.3f}n TO={t_m2*1e9:.3f}n
meas tran in_pp  PP vdiff_in  FROM={t_m1*1e9:.3f}n TO={t_m2*1e9:.3f}n
print top_pp in_pp
quit
.endc
.end
"""
            p = parse_prints(run_sp(deck, td, f"bw_{fmhz}", timeout=240))
            gain = p["top_pp"] / max(p["in_pp"], 1e-12)
            return {"fin_MHz": fmhz, "in_pp_mV": round(p["in_pp"] * 1e3, 2), "top_pp_mV": round(p["top_pp"] * 1e3, 2), "gain_dB": round(20.0 * math.log10(max(gain, 1e-12)), 2)}

        with ThreadPoolExecutor(max_workers=10) as ex:
            bw_curve = list(ex.map(bw_job, bw_freqs_mhz))
        g0 = bw_curve[0]["gain_dB"]
        for pt in bw_curve:
            pt["rel_gain_dB"] = round(pt["gain_dB"] - g0, 2)
        # Interpolate -3 dB frequency
        f_3db = None
        for i in range(len(bw_curve) - 1):
            if bw_curve[i]["rel_gain_dB"] >= -3.0 >= bw_curve[i + 1]["rel_gain_dB"]:
                f1, g1 = bw_curve[i]["fin_MHz"], bw_curve[i]["rel_gain_dB"]
                f2, g2 = bw_curve[i + 1]["fin_MHz"], bw_curve[i + 1]["rel_gain_dB"]
                f_3db = round(f1 + (f2 - f1) * (-3.0 - g1) / (g2 - g1), 1)
                break
        print(f"  Track-Mode -3 dB BW = {f_3db} MHz")
        for pt in bw_curve:
            print(f"    fin={pt['fin_MHz']:4d} MHz : rel_gain={pt['rel_gain_dB']:+6.2f} dB (top_pp={pt['top_pp_mV']:.1f} mV)")

        # Part B: High-fin Real Full-RC PEX Sub-Sampling 32-pt Coherent FFTs @ fs = 28 MS/s (1.00 Vppd, Vcm=0.40 V)
        print("\n2. Running High-fin Real Full-RC PEX Sub-Sampling 32-pt FFTs (62.1, 146.1, 286.1, 510.1 MHz @ 28 MS/s)...")
        fs_hz = 28e6
        t_per = 1.0 / fs_hz
        t_samp = 0.125 * t_per
        n_pts, m_bin = 32, 7
        vppd, vcm = 1.00, 0.40
        vamp = vppd / 4.0
        # All alias coherently to bin 7 (6.125 MHz): fin = k*28 + 6.125 MHz!
        hi_fins_mhz = [62.125, 146.125, 286.125, 510.125]

        def fft_pt(args):
            fmhz, k_pt = args
            fin = fmhz * 1e6
            t_pre = 4.0e-9
            phi_deg = (360.0 * fin * (k_pt - 1) * t_per) % 360.0
            t_stop = t_pre + 2.0 * t_per + 0.1e-9
            t_meas = (t_pre + 2.0 * t_per - 0.1e-9) * 1e9
            tstep_ps = min(30.0, (1e12 / fin) / 16.0)
            deck = f"""* Rev2B High-fin Sub-Sampling FFT {fmhz}M pt{k_pt}
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SP_NOM}
.temp 27
.option klu method=trap reltol=1e-4 abstol=1e-12 vntol=1e-6 gmin=1e-11
Vdd vdd 0 PWL(0 0 0.5n 1.20)
Vref vref 0 0.90
Vmode mode_8b 0 0
Vsamp samp 0 PULSE(0 1.20 {t_pre*1e9:.3f}n 25p 25p {t_samp*1e9:.4f}n {t_per*1e9:.4f}n)
Vinp vin_p 0 SIN({vcm} {vamp} {fin:.6f} 0 0 {phi_deg:.6f})
Vinn vin_n 0 SIN({vcm} {-vamp} {fin:.6f} 0 0 {phi_deg:.6f})
Xsar {conn_str} sar_slice_rc_nominal
.control
{osdi}
tran {tstep_ps:.2f}p {t_stop*1e9:.3f}n uic
meas tran eoc_s FIND v(eoc) AT={t_meas:.3f}n
meas tran b11 FIND v(d11) AT={t_meas:.3f}n
meas tran b10 FIND v(d10) AT={t_meas:.3f}n
meas tran b9  FIND v(d9)  AT={t_meas:.3f}n
meas tran b8  FIND v(d8)  AT={t_meas:.3f}n
meas tran b7  FIND v(d7)  AT={t_meas:.3f}n
meas tran b6  FIND v(d6)  AT={t_meas:.3f}n
meas tran b5  FIND v(d5)  AT={t_meas:.3f}n
meas tran b4  FIND v(d4)  AT={t_meas:.3f}n
meas tran b3  FIND v(d3)  AT={t_meas:.3f}n
meas tran b2  FIND v(d2)  AT={t_meas:.3f}n
meas tran b1  FIND v(d1)  AT={t_meas:.3f}n
meas tran b0  FIND v(d0)  AT={t_meas:.3f}n
print eoc_s b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0
quit
.endc
.end
"""
            p = parse_prints(run_sp(deck, td, f"hf_{int(fmhz)}_{k_pt}", timeout=600))
            bits = np.array([1.0 if p.get(f"b{11 - i}", 0.0) > 0.6 else -1.0 for i in range(12)])
            return (fmhz, k_pt, bits, int(p.get("eoc_s", 0.0) > 0.6))

        jobs = [(fm, k) for fm in hi_fins_mhz for k in range(n_pts)]
        pmap: dict[float, dict[int, tuple[np.ndarray, int]]] = {}
        with ThreadPoolExecutor(max_workers=24) as ex:
            for fm, k, bits, eok in ex.map(fft_pt, jobs):
                pmap.setdefault(fm, {})[k] = (bits, eok)

    # Combine with verified 6.125 MHz baseline from m2_slice_rcpex_signoff.json!
    m2 = json.loads((PROJ / "sim/results/m2_slice_rcpex_signoff.json").read_text())
    base6 = m2["rcpex_fft_32pt_1p00Vppd"]["rcpex_10b_TT_1p00Vppd"]
    sub_res = [{
        "fin_MHz": 6.125,
        "fs_msps": 28.0,
        "vppd_V": 1.0,
        "eoc_complete": base6["eoc_complete"],
        "raw_w_nom": base6["raw_w_nom"],
    }]
    for fm in hi_fins_mhz:
        bmat = np.vstack([pmap[fm][k][0] for k in range(n_pts)])
        eoc_tot = sum(pmap[fm][k][1] for k in range(n_pts))
        m_raw = compute_fft_metrics(bmat @ w_nom, m_bin)
        sub_res.append({
            "fin_MHz": fm,
            "fs_msps": 28.0,
            "vppd_V": 1.0,
            "eoc_complete": f"{eoc_tot}/{n_pts}",
            "raw_w_nom": m_raw,
            "raw_bits_b11_to_b0": ["".join("1" if b > 0 else "0" for b in row) for row in bmat],
        })
        print(f"  fin={fm:7.3f} MHz (EOC {eoc_tot}/32): SNDR={m_raw['sndr_dB']:5.2f} dB, SFDR={m_raw['sfdr_dB']:5.2f} dB, HD2={m_raw['hd2_dBc']:6.2f}, HD3={m_raw['hd3_dBc']:6.2f}, ENOB={m_raw['enob_bits']:.2f} b")

    out = {
        "pdk": "ihp-sg13cmos5l",
        "pex_rel": "layout/pex/sar_async_slice_1v2_rc_nominal.spice",
        "track_mode_bw": {
            "f_3db_MHz": f_3db,
            "f_3db_GHz": round(f_3db / 1e3, 3) if f_3db else None,
            "curve": bw_curve,
        },
        "subsampling_fft_32pt_TT_10b_1p00Vppd": sub_res,
    }
    (PROJ / "sim/results/m2_rcpex_highfin_signoff.json").write_text(json.dumps(out, indent=2) + "\n")
    print("\nSaved sim/results/m2_rcpex_highfin_signoff.json")


if __name__ == "__main__":
    main()
