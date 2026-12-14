#!/usr/bin/env python3
"""
Milestone 1A: Transistor-level characterization & all-device SOA audit of
boot_sw_1v2, comp_dt_1v2, and cdac_split_13b_se on IHP SG13CMOS5L (ngspice-47).
"""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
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
SPICE_LIB = PROJ / "spice/tt27a_sar_slice.sp"

CORNERS = {
    "TT_27C_1p20V": ("mos_tt", "res_typ", 27.0, 1.20),
    "SS_125C_1p08V": ("mos_ss", "res_wcs", 125.0, 1.08),
    "FF_m40C_1p32V": ("mos_ff", "res_bcs", -40.0, 1.32),
}


def run_ngspice(deck: str, workdir: Path, name: str, timeout: int = 120) -> str:
    cir = workdir / f"{name}.cir"
    cir.write_text(deck)
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    r = subprocess.run([str(NGSPICE), "-b", str(cir)], capture_output=True, text=True, env=env, timeout=timeout)
    out = r.stdout + "\n" + r.stderr
    if r.returncode != 0:
        raise RuntimeError(f"ngspice failed ({name}):\n{out[-1200:]}")
    return out


def pdk_header(mos_corner: str, res_corner: str, temp: float) -> str:
    return f"""
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib {mos_corner}
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib {mos_corner}
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib {res_corner}
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SPICE_LIB}
.temp {temp}
"""


def osdi_cmds() -> str:
    cands = [OSDI_DIR, PDK5L / "libs.tech/ngspice/osdi", PROJ / "osdi"]
    lines = ["set num_threads=1"]
    for fn in ("psp103.osdi", "r3_cmc.osdi", "cap_cmomi.osdi"):
        found = next((d / fn for d in cands if (d / fn).is_file()), None)
        if found is None:
            raise FileNotFoundError(f"Missing OSDI {fn} in {cands}")
        lines.append(f"pre_osdi {found}")
    return "\n".join(lines) + "\n"


def parse_prints(text: str) -> dict[str, float]:
    res = {}
    for line in text.splitlines():
        m = re.match(r"^\s*([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*([-+0-9.eE]+)\s*$", line)
        if m:
            res[m.group(1).lower()] = float(m.group(2))
    return res


def test_boot_sw(wdir: Path) -> dict:
    """Characterize boot_sw_1v2: all-device SOA across PVT + Ron flatness + sampled FFT THD/SFDR."""
    results = {"corners": {}, "fft_250msps": {}}
    # 1. All-device SOA audit across PVT for Vin = 0.15 V .. 1.05 V (0.90 Vpp/side = 1.80 Vppd!)
    # Check EVERY internal node of boot_sw_1v2:
    # Transistors inside xsw:
    #   xmn_bot(vbot, clkb, 0, 0), xmp_chg(vtop, vg, vdd, vtop), xmp_init(vtop, vdd, vdd, vtop)
    #   xmn_vin(vbot, vg, vin, 0), xmp_top(vg, vmid_p, vtop, vtop), xmp_p1(vmid_p, clk, vtop, vtop)
    #   xmn_p2(vmid_p, vdd, vmid_n, 0), xmn_p3(vmid_n, clk, vbot, 0)
    #   xmn_cas(vg, vdd, vg_mid, 0), xmn_dis(vg_mid, clkb, 0, 0)
    #   xmn_sw(vin, vg, vout, 0), xmn_dum(vout, clkb, vout, 0)
    for cname, (mc, rc, temp, vdd) in CORNERS.items():
        worst_soa = {}
        # Sweep nominal operating input range: 0.075 V .. 0.725 V (Vcm=0.40 V, 1.30 Vppd diff!)
        for vin_val in (0.075, 0.40, 0.725):
            deck = f"""* boot_sw SOA + settling check ({cname}, vin={vin_val})
{pdk_header(mc, rc, temp)}
.option method=trap reltol=1e-4 abstol=1e-12 vntol=1e-6 gmin=1e-12
Vdd vdd 0 {vdd}
Vclk clk 0 PULSE(0 {vdd} 1.0n 40p 40p 1.5n 4.0n)
Vclkb clkb 0 PULSE({vdd} 0 1.0n 40p 40p 1.5n 4.0n)
Vin vin 0 {vin_val}
Xsw vin vout clk clkb vdd 0 boot_sw_1v2
Cload vout 0 432f
.ic v(vout)={vdd*0.5}
.control
{osdi_cmds()}
tran 2p 9.0n uic
* Measure steady-state on 2nd pulse (t=5.0n..9.0n)
wrdata {wdir}/boot_{cname}_{vin_val}.dat v(xsw.vg) v(xsw.vtop) v(xsw.vbot) v(xsw.vmid_p) v(xsw.vmid_n) v(xsw.vg_mid) v(vin) v(vout) v(clk) v(clkb)
quit
.endc
.end
"""
            run_ngspice(deck, wdir, f"boot_{cname}_{vin_val}")
            raw = np.loadtxt(wdir / f"boot_{cname}_{vin_val}.dat")
            t = raw[:, 0]
            mask = t >= 4.0e-9
            vg = raw[mask, 1]
            vtop = raw[mask, 3]
            vbot = raw[mask, 5]
            vmidp = raw[mask, 7]
            vmidn = raw[mask, 9]
            vgmid = raw[mask, 11]
            vin = raw[mask, 13]
            vout = raw[mask, 15]
            clk = raw[mask, 17]
            clkb = raw[mask, 19]
            vdd_arr = np.full_like(vg, vdd)
            vss_arr = np.zeros_like(vg)

            devs = {
                "xmn_bot": (vbot, clkb, vss_arr, vss_arr),
                "xmp_chg": (vtop, vg, vdd_arr, vtop),
                "xmp_init": (vtop, vdd_arr, vdd_arr, vtop),
                "xmn_vin": (vbot, vg, vin, vss_arr),
                "xmp_top": (vg, vmidp, vtop, vtop),
                "xmp_p1": (vmidp, clk, vtop, vtop),
                "xmn_p2": (vmidp, vdd_arr, vmidn, vss_arr),
                "xmn_p3": (vmidn, clk, vbot, vss_arr),
                "xmp_cas_pre": (vgmid, clkb, vdd_arr, vdd_arr),
                "xmn_cas": (vg, vdd_arr, vgmid, vss_arr),
                "xmn_dis": (vgmid, clkb, vss_arr, vss_arr),
                "xmn_sw": (vin, vg, vout, vss_arr),
                "xmn_dum": (vout, clkb, vout, vss_arr),
            }
            dev_max = {}
            for dname, (d, g, s, b) in devs.items():
                vgs = float(np.max(np.abs(g - s)))
                vgd = float(np.max(np.abs(g - d)))
                vds = float(np.max(np.abs(d - s)))
                vgb = float(np.max(np.abs(g - b)))
                dev_max[dname] = {
                    "max_vgs": round(vgs, 4),
                    "max_vgd": round(vgd, 4),
                    "max_vds": round(vds, 4),
                    "max_vgb": round(vgb, 4),
                }
            # Track end vg and vout error at t=6.45n (before hold edge at 6.5n)
            idx_trk = np.argmin(np.abs(t[mask] - 6.45e-9))
            idx_hld = np.argmin(np.abs(t[mask] - 7.50e-9))
            worst_soa[f"vin_{vin_val}"] = {
                "vg_track_V": round(float(vg[idx_trk]), 4),
                "vgs_sw_track_V": round(float(vg[idx_trk] - vin[idx_trk]), 4),
                "vout_track_err_mV": round(float((vout[idx_trk] - vin[idx_trk]) * 1e3), 4),
                "pedestal_hold_mV": round(float((vout[idx_hld] - vin[idx_trk]) * 1e3), 4),
                "max_vgs_all_V": round(max(v["max_vgs"] for v in dev_max.values()), 4),
                "max_vgd_all_V": round(max(v["max_vgd"] for v in dev_max.values()), 4),
                "max_vds_all_V": round(max(v["max_vds"] for v in dev_max.values()), 4),
                "max_vgb_all_V": round(max(v["max_vgb"] for v in dev_max.values()), 4),
                "worst_vgs_dev": max(dev_max, key=lambda k: dev_max[k]["max_vgs"]),
                "worst_vds_dev": max(dev_max, key=lambda k: dev_max[k]["max_vds"]),
                "worst_vgb_dev": max(dev_max, key=lambda k: dev_max[k]["max_vgb"]),
                "devices": dev_max,
            }
        results["corners"][cname] = worst_soa

    # 2. Differential sampled-and-held FFT linearity @ 250 MS/s, fin = 11/64 * 250 MHz = 42.96875 MHz
    #    (coherent 64-point FFT, Vcm=0.55V, Vpp_se=0.80V -> 1.60 Vppd!)
    fs = 250e6
    n_pts = 64
    m_bin = 11
    fin = m_bin * fs / n_pts
    t_stop = (n_pts + 4) / fs
    deck_fft = f"""* Differential boot_sw_1v2 250 MS/s coherent 64-pt FFT (fin={fin/1e6:.4f} MHz, 1.60 Vppd)
{pdk_header('mos_tt', 'res_typ', 27.0)}
.option method=trap reltol=1e-4 abstol=1e-12 vntol=1e-6 gmin=1e-12
Vdd vdd 0 1.20
Vclk clk 0 PULSE(0 1.20 0.2n 40p 40p 1.2n 4.0n)
Vclkb clkb 0 PULSE(1.20 0 0.2n 40p 40p 1.2n 4.0n)
Vinp inp 0 SIN(0.40 0.325 {fin:.6f})
Vinn inn 0 SIN(0.40 -0.325 {fin:.6f})
Xswp inp outp clk clkb vdd 0 boot_sw_1v2
Xswn inn outn clk clkb vdd 0 boot_sw_1v2
Cp outp 0 432f
Cn outn 0 432f
.control
{osdi_cmds()}
tran 5p {t_stop*1e9:.3f}n uic
wrdata {wdir}/boot_fft.dat v(outp) v(outn)
quit
.endc
.end
"""
    run_ngspice(deck_fft, wdir, "boot_fft", timeout=180)
    raw = np.loadtxt(wdir / "boot_fft.dat")
    t = raw[:, 0]
    vd = raw[:, 1] - raw[:, 3]
    # Sample held voltage in middle of each hold phase (t = (k + 2)*4ns + 2.8ns)
    samps = []
    for k in range(n_pts):
        ts = (k + 2) * (1.0 / fs) + 2.8e-9
        samps.append(float(np.interp(ts, t, vd)))
    samps = np.array(samps)
    samps -= np.mean(samps)
    spec = np.abs(np.fft.rfft(samps)) ** 2
    sig_p = spec[m_bin]
    noise_dist_p = np.sum(spec[1:]) - sig_p
    sndr_db = 10.0 * np.log10(sig_p / max(noise_dist_p, 1e-30))
    spur_bins = np.copy(spec[1:])
    spur_bins[m_bin - 1] = 0.0
    sfdr_db = 10.0 * np.log10(sig_p / max(np.max(spur_bins), 1e-30))
    hd3_bin = (3 * m_bin) % n_pts
    if hd3_bin > n_pts // 2:
        hd3_bin = n_pts - hd3_bin
    hd3_db = 10.0 * np.log10(max(spec[hd3_bin], 1e-30) / sig_p)
    results["fft_250msps"] = {
        "fin_MHz": round(fin / 1e6, 4),
        "vppd_V": 1.30,
        "sndr_dB": round(float(sndr_db), 2),
        "sfdr_dB": round(float(sfdr_db), 2),
        "hd3_dBc": round(float(hd3_db), 2),
        "enob_bits": round(float((sndr_db - 1.76) / 6.02), 2),
    }
    return results


def _mc_comp_trial(args):
    mc_lib, vdd, temp, seed, wdir_str = args
    wdir = Path(wdir_str)
    vcm = 0.40
    deck_mc = f"""* comp_dt_1v2 MC offset ({mc_lib}, seed={seed})
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib {mc_lib}
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib {mc_lib}
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SPICE_LIB}
.param mm_en=1
.temp {temp}
.option seed={seed} method=gear reltol=2e-3 abstol=1e-11 vntol=1e-5 gmin=1e-11
Vdd vdd 0 {vdd}
Vclk clk 0 PULSE(0 {vdd} 0.6n 20p 20p 0.5n 1.2n)
* Linear ramp diff -36mV -> +36mV over 60 cycles (72 ns -> 1.2 mV/cycle)
B_inp inp 0 V = {vcm} + 0.5*(-0.036 + 0.072*(time/72e-9))
B_inn inn 0 V = {vcm} - 0.5*(-0.036 + 0.072*(time/72e-9))
Xcmp inp inn clk outp outn rdy vdd 0 comp_dt_1v2
.control
{osdi_cmds()}
tran 20p 72n uic
meas tran t_flip WHEN v(outp)={vdd*0.5} RISE=1 TD=0.5n
let vos_mv = -36.0 + 72.0*(t_flip/72e-9)
print vos_mv
quit
.endc
.end
"""
    out = run_ngspice(deck_mc, wdir, f"mc_{mc_lib}_{seed}")
    p = parse_prints(out)
    return p.get("vos_mv", None)


def test_comparator(wdir: Path) -> dict:
    """Characterize comp_dt_1v2: PVT decision speed @ 1 mV, reset time, kickback onto 432 fF, and N=105 MC offset."""
    results = {"corners": {}, "mc_offset": {}}
    for cname, (mc, rc, temp, vdd) in CORNERS.items():
        vcm = 0.40
        deck = f"""* comp_dt_1v2 PVT speed & kickback ({cname})
{pdk_header(mc, rc, temp)}
.option method=trap reltol=1e-4 abstol=1e-12 vntol=1e-6 gmin=1e-12
Vdd vdd 0 {vdd}
Vclk clk 0 PULSE(0 {vdd} 0.8n 20p 20p 1.2n 3.0n)
* Drive via 432 fF hold caps initialized with 1 mV differential input
Cp inp 0 432f
Cn inn 0 432f
.ic v(inp)={vcm + 0.0005} v(inn)={vcm - 0.0005} v(xcmp.lat_p)={vdd} v(xcmp.lat_n)={vdd} v(xcmp.fn)=0 v(xcmp.fp)=0
Xcmp inp inn clk outp outn rdy vdd 0 comp_dt_1v2
.control
{osdi_cmds()}
tran 2p 3.2n uic
meas tran t_eval TRIG v(clk) VAL={vdd*0.5} RISE=1 TD=0.5n TARG v(rdy) VAL={vdd*0.5} RISE=1 TD=0.5n
meas tran t_rst  TRIG v(clk) VAL={vdd*0.5} FALL=1 TD=0.5n TARG v(rdy) VAL={vdd*0.5} FALL=1 TD=0.5n
meas tran voutp_hi FIND v(outp) AT=1.8n
meas tran voutn_lo FIND v(outn) AT=1.8n
let vdiff_in = v(inp) - v(inn)
let vcm_in = 0.5*(v(inp) + v(inn))
meas tran kb_diff_max MAX vdiff_in FROM=0.75n TO=1.8n
meas tran kb_diff_min MIN vdiff_in FROM=0.75n TO=1.8n
meas tran kb_cm_min   MIN vcm_in   FROM=0.75n TO=1.8n
print t_eval t_rst voutp_hi voutn_lo kb_diff_max kb_diff_min kb_cm_min
quit
.endc
.end
"""
        out = run_ngspice(deck, wdir, f"comp_{cname}")
        p = parse_prints(out)
        results["corners"][cname] = {
            "t_eval_1mV_ps": round(p.get("t_eval", float("nan")) * 1e12, 2),
            "t_rst_ps": round(p.get("t_rst", float("nan")) * 1e12, 2),
            "decision_correct": bool(p.get("voutp_hi", 0) > vdd * 0.8 and p.get("voutn_lo", 1) < vdd * 0.2),
            "kb_diff_pp_mV": round((p.get("kb_diff_max", 0) - p.get("kb_diff_min", 0)) * 1e3, 3),
            "kb_cm_drop_mV": round((vcm - p.get("kb_cm_min", vcm)) * 1e3, 3),
        }

    # N=105 MC comparator offset across mos_tt_mismatch, mos_ss_mismatch, mos_ff_mismatch (35 each in parallel)
    for mc_lib, vdd, temp in [
        ("mos_tt_mismatch", 1.20, 27.0),
        ("mos_ss_mismatch", 1.08, 125.0),
        ("mos_ff_mismatch", 1.32, -40.0),
    ]:
        jobs = [(mc_lib, vdd, temp, seed, str(wdir)) for seed in range(1001, 1036)]
        with ProcessPoolExecutor(max_workers=12) as ex:
            vals = [v for v in ex.map(_mc_comp_trial, jobs) if v is not None]
        arr = np.array(vals, dtype=float)
        results["mc_offset"][mc_lib] = {
            "n_trials": int(len(arr)),
            "mean_mV": round(float(np.mean(arr)), 3) if len(arr) else None,
            "sigma_mV": round(float(np.std(arr, ddof=1)), 3) if len(arr) > 1 else None,
            "max_abs_mV": round(float(np.max(np.abs(arr))), 3) if len(arr) else None,
        }
    return results


def test_cdac_weights(wdir: Path) -> dict:
    """Measure exact differential step weights of every bit b11..b0 in cdac_split_12b_se with real cap_cmomi."""
    bits = ["11", "10", "9", "8", "7", "6", "5", "4", "3", "2", "1", "0"]
    src_lines = []
    for idx, b in enumerate(bits):
        t_sw = (idx + 1) * 1.0  # ns
        if b in ("5", "0"):
            src_lines.append(f"V_pch{b} pch{b} 0 PULSE(0 1.2 {t_sw:.1f}n 30p 30p 50n 100n)")
            src_lines.append(f"V_nch{b} nch{b} 0 0")
        else:
            src_lines.append(f"V_pch{b} pch{b} 0 PULSE(0 1.2 {t_sw:.1f}n 30p 30p 50n 100n)")
            src_lines.append(f"V_pcl{b} pcl{b} 0 1.2")
            src_lines.append(f"V_nch{b} nch{b} 0 0")
            src_lines.append(f"V_ncl{b} ncl{b} 0 PULSE(1.2 0 {t_sw:.1f}n 30p 30p 50n 100n)")
    srcs = "\n".join(src_lines)
    deck = f"""* Exact differential CDAC bit weights & Vcm shift (real cap_cmomi cdac_split_12b_se)
{pdk_header('mos_tt', 'res_typ', 27.0)}
.option method=trap reltol=1e-5 abstol=1e-13 vntol=1e-7 gmin=1e-12
Vref vref 0 0.90
{srcs}
Xdacp vtop_p pch11 pcl11 pch10 pcl10 pch9 pcl9 pch8 pcl8 pch7 pcl7 pch6 pcl6 pch5
+     pch4 pcl4 pch3 pcl3 pch2 pcl2 pch1 pcl1 pch0 vref 0 cdac_split_12b_se
Xdacn vtop_n nch11 ncl11 nch10 ncl10 nch9 ncl9 nch8 ncl8 nch7 ncl7 nch6 ncl6 nch5
+     nch4 ncl4 nch3 ncl3 nch2 ncl2 nch1 ncl1 nch0 vref 0 cdac_split_12b_se
* Hold initial top-plate voltage via ideal sample switch for t < 0.5 ns
Sswp vtop_p vcm0 ph_s 0 sw_id
Sswn vtop_n vcm0 ph_s 0 sw_id
Vcm0 vcm0 0 0.40
Vphs ph_s 0 PULSE(1.2 0 0.5n 10p 10p 50n 100n)
.model sw_id sw(vt=0.6 vh=0.05 ron=10 roff=1e12)
.control
{osdi_cmds()}
tran 5p 14.0n uic
wrdata {wdir}/cdac_w.dat v(vtop_p) v(vtop_n)
quit
.endc
.end
"""
    run_ngspice(deck, wdir, "cdac_weights")
    raw = np.loadtxt(wdir / "cdac_w.dat")
    t = raw[:, 0]
    vp = raw[:, 1]
    vn = raw[:, 3]
    vd = vn - vp  # positive step on each bit toggle
    vcm = 0.5 * (vp + vn)
    t_prev = 0.85e-9
    vd_prev = float(np.interp(t_prev, t, vd))
    vcm_0 = float(np.interp(t_prev, t, vcm))
    weights_mV = {}
    for idx, b in enumerate(bits):
        ts = ((idx + 1) + 0.85) * 1e-9
        vd_cur = float(np.interp(ts, t, vd))
        weights_mV[f"b{b}"] = round((vd_cur - vd_prev) * 1e3, 4)
        vd_prev = vd_cur
    vcm_drift_mV = round(float(np.max(np.abs(vcm[t >= 0.85e-9] - vcm_0)) * 1e3), 3)
    w_list = [weights_mV[f"b{b}"] for b in bits]
    fs_mV = sum(w_list) * 2.0  # bipolar ±sum
    lsb_mV = weights_mV["b0"] * 2.0
    eff_bits = math.log2(fs_mV / max(lsb_mV, 1e-9))
    msb_only_bits = math.log2(fs_mV / max(weights_mV["b2"] * 2.0, 1e-9))
    return {
        "weights_mV": weights_mV,
        "full_scale_diff_mV": round(fs_mV, 2),
        "lsb_2b0_mV": round(lsb_mV, 4),
        "raw_resolution_10b_mode_bits": round(eff_bits, 2),
        "raw_resolution_8b_mode_bits": round(msb_only_bits, 2),
        "max_vcm_shift_mV": vcm_drift_mV,
        "redundancy_check_b8_over_sum_b7_b0": round(weights_mV["b8"] / sum(w_list[4:]), 3),
        "redundancy_check_b4_over_b5": round(weights_mV["b4"] / weights_mV["b5"], 3),
    }


def main():
    with tempfile.TemporaryDirectory(prefix="tt27a_m1a_") as td:
        wdir = Path(td)
        res = {
            "boot_sw_1v2": test_boot_sw(wdir),
            "comp_dt_1v2": test_comparator(wdir),
            "cdac_split_12b_se": test_cdac_weights(wdir),
        }
    out_path = PROJ / "sim/results/m1a_block_char.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps({
        "boot_fft": res["boot_sw_1v2"]["fft_250msps"],
        "boot_soa_summary": {
            c: {
                k: {kk: vv for kk, vv in v.items() if kk != "devices"}
                for k, v in cv.items()
            }
            for c, cv in res["boot_sw_1v2"]["corners"].items()
        },
        "comp_corners": res["comp_dt_1v2"]["corners"],
        "comp_mc": res["comp_dt_1v2"]["mc_offset"],
        "cdac": res["cdac_split_12b_se"],
    }, indent=2))


if __name__ == "__main__":
    main()
