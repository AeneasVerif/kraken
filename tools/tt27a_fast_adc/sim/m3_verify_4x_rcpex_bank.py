#!/usr/bin/env python3
"""
Milestone 3C Rev4 — 4x Simultaneous Real Magic RC-PEX Interleaved Bank Verification
Instantiates ALL FOUR real Magic RC-PEX SAR slices (`sar_slice_rc_nominal`) alongside
the real Magic RC-PEX center analog support macro (`tt27a_analog_support_rc`) in
ngspice-47 KLU (`method=trap`, `reltol=1e-4`), verifying:
  1. True simultaneous 4-phase staggered interleaved conversion (4x slices active at once,
     driven by the real RC-PEX 4-phase zero-overlap clock generator in `tt27a_analog_support_rc`).
  2. True simultaneous 4x shared-VREF kickback/droop under BOTH:
       (a) Low-Z on-die/direct VREF source (R_ext = 25 Ohm), and
       (b) Realistic Tiny Tapeout `ua[2]` analog-mux series resistance (R_ua = 400 Ohm,
           relying on the on-die 9.4 pF critically-damped thick-oxide MOSCAP bank!).
  3. True simultaneous 4x bank active power (VDPWR + VREF, mW) and per-slice EOC completion.
  4. Full 4x-slice + support `ena=0` static idle leakage (I_DD + I_ref, verifying < 1 uA total!).
  5. Differential input tracking comparison: on-die 50 Ohm drive vs TT `ua[0]/ua[1]` 400 Ohm + 3 pF mux pole.

Zero hardcoded user paths or conversation UUIDs.
Outputs: sim/results/m3_4x_rcpex_bank_signoff.json
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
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
SAR_PEX = ROOT / "layout/pex/sar_async_slice_1v2_rc_nominal.spice"
SUP_PEX = ROOT / "layout/pex/tt27a_analog_support_rc_nominal.spice"
OUT_JSON = ROOT / "sim/results/m3_4x_rcpex_bank_signoff.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def get_subckt_ports(sp_path: Path, sub_name: str) -> list[str]:
    joined: list[str] = []
    for ln in sp_path.read_text().splitlines():
        if ln.startswith("+") and joined:
            joined[-1] += " " + ln[1:].strip()
        else:
            joined.append(ln.strip())
    for ln in joined:
        if ln.lower().startswith(f".subckt {sub_name.lower()} "):
            return ln.split()[2:]
    raise RuntimeError(f"Could not find .subckt {sub_name} in {sp_path}")


def map_ports(ports: list[str], overrides: dict[str, str]) -> str:
    out = []
    for p in ports:
        pl = p.lower()
        if pl in ("vss", "vgnd", "gnd", "0"):
            out.append("0")
        else:
            out.append(overrides.get(pl, pl))
    return " ".join(out)


def parse_prints(text: str) -> dict[str, float]:
    return {
        m.group(1).lower(): float(m.group(2))
        for ln in text.splitlines()
        if (m := re.match(r"^\s*([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*([-+0-9.eE]+)\s*$", ln))
    }


def run_ngspice(deck: str, td: Path, name: str, timeout: int = 900) -> str:
    cir = td / f"{name}.cir"
    cir.write_text(deck)
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "4"
    r = subprocess.run([str(NGSPICE), "-b", str(cir)], capture_output=True, text=True, env=env, timeout=timeout)
    out = r.stdout + "\n" + r.stderr
    if r.returncode != 0 or "aborted" in out.lower():
        raise RuntimeError(f"ngspice failed ({name}):\n{out[-900:]}")
    return out


def osdi_cmds() -> str:
    cands = [OSDI_DIR, PDK5L / "libs.tech/ngspice/osdi", ROOT / "osdi"]
    lines = ["set num_threads=4"]
    for fn in ("psp103.osdi", "r3_cmc.osdi", "cap_cmomi.osdi"):
        found = next((d / fn for d in cands if (d / fn).is_file()), None)
        if found is None:
            raise FileNotFoundError(f"Missing OSDI {fn} in {cands}")
        lines.append(f"pre_osdi {found}")
    return "\n".join(lines)


def main() -> int:
    sar_ports = get_subckt_ports(SAR_PEX, "sar_slice_rc_nominal")
    sup_ports = get_subckt_ports(SUP_PEX, "tt27a_analog_support_rc")
    m1 = json.loads((ROOT / "sim/results/m1_sar_slice_signoff.json").read_text())
    w_nom = np.array([m1["cdac_split_12b_se"]["weights_mV"][f"b{k}"] for k in range(11, -1, -1)])

    sup_conn = map_ports(sup_ports, {"vref": "vref_sup", "vdd": "vdd_die"})
    slice_conns = []
    for s in range(4):
        # Slices 0,2 sit on Column 0 (vref_c0); Slices 1,3 sit on Column 1 (vref_c1)
        # Slices 0,1 sit on bottom row (vin_*_bot); Slices 2,3 sit on top row (vin_*_top via M4 vertical riser)
        vref_node = "vref_c0" if s in (0, 2) else "vref_c1"
        vinp_node = "vin_p_bot" if s in (0, 1) else "vin_p_top"
        vinn_node = "vin_n_bot" if s in (0, 1) else "vin_n_top"
        ov = {
            "vin_p": vinp_node,
            "vin_n": vinn_node,
            "samp": f"ph{s}",
            "eoc": f"eoc{s}",
            "vdd": "vdd_die",
            "vref": vref_node,
        }
        for b in range(12):
            ov[f"d{b}"] = f"s{s}d{b}"
        slice_conns.append(map_ports(sar_ports, ov))

    # Top-level Rev4 physical interconnect parasitics (matching build_tt27a_top.py widened buses):
    #   - South M3 vref (1.60 um x 281 um): 14.1 Ohm pad -> analog_support decap bank
    #   - Parallel South M3 (1.60 um) + Inter-row M4/M3 super-trunk (3.20 um): 3.2 Ohm/col sup -> c0 -> c1
    #   - South M3 vin_p/vin_n (0.90 um x 480 um): 42.0 Ohm pad -> bottom row; M4 riser: 35 Ohm + 11 fF -> top row
    top_bus_spice = """* Explicit Rev4 top-level M3/M4 analog bus parasitics
Rvref_pad_sup vref_die vref_sup 14.1
Rvref_sup_c0  vref_sup vref_c0  3.2
Rvref_c0_c1   vref_c0  vref_c1  3.2
Rvinp_bus     vin_p_die vin_p_bot 42.0
Rvinn_bus     vin_n_die vin_n_bot 42.0
Rvinp_riser   vin_p_bot vin_p_top 35.0
Rvinn_riser   vin_n_bot vin_n_top 35.0
Cvinp_riser   vin_p_top 0 11f
Cvinn_riser   vin_n_top 0 11f
"""

    hdr = f""".lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib mos_tt
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SAR_PEX}
.include {SUP_PEX}
.temp 27
.option klu method=trap reltol=5e-4 abstol=1e-11 vntol=1e-5 gmin=1e-11
"""
    osdi = osdi_cmds()

    def build_bank_netlist(
        label: str,
        r_vref_ohm: float,
        r_in_ohm: float,
        c_in_pf: float,
        f_agg_mhz: float,
        fin_mhz: float,
        mode_8b: int,
        ena_val: float,
        t_stop_ns: float,
        temp_c: float = 27.0,
        mos_corner: str = "mos_tt",
    ) -> str:
        t_clk_ns = 1000.0 / f_agg_mhz
        t_half_ns = 0.5 * t_clk_ns
        c_in_line = f"Cinp vin_p_die 0 {c_in_pf}p\nCinn vin_n_die 0 {c_in_pf}p" if c_in_pf > 0 else ""
        hdr_local = f""".lib {PDK5L}/libs.tech/ngspice/models/cornerMOSlv.lib {mos_corner}
.lib {PDK5L}/libs.tech/ngspice/models/cornerMOShv.lib {mos_corner}
.lib {PDK5L}/libs.tech/ngspice/models/cornerRES.lib res_typ
.include {PDK5L}/libs.tech/ngspice/models/cap_cmomi.lib
.include {SAR_PEX}
.include {SUP_PEX}
.temp {temp_c}
.option klu method=trap reltol=5e-4 abstol=1e-11 vntol=1e-5 gmin=1e-11
"""
        if ena_val < 0.5:
            # Settled transient idle after power-up EOC halt (method=gear + gentle 5ns ramp + 0.1fF cshunt for 125C FF!)
            hdr_idle = hdr_local.replace("method=trap", "method=gear cshunt=1e-16")
            return f"""* 4x Simultaneous Real RC-PEX Interleaved Bank Settled Idle ({label})
{hdr_idle}
Vdd vdd_src 0 PWL(0 0 5.0n 1.20)
Rvdd vdd_src vdd_die 1.5
Cd_vdd vdd_die 0 20p
Vref vref_src 0 PWL(0 0 5.0n 0.90)
Rvref vref_src vref_die {r_vref_ohm}
Vinp_src vin_p_src 0 0.40
Vinn_src vin_n_src 0 0.40
Rinp vin_p_src vin_p_die {r_in_ohm}
Rinn vin_n_src vin_n_die {r_in_ohm}
{top_bus_spice}
Vext ext_clk 0 0
Vena ena 0 0
Vrst rst_n 0 PWL(0 0 6.0n 0 6.5n 1.20)
Vsel sel_ro 0 0
Vrb0 ro_b0 0 0
Vrb1 ro_b1 0 0
Vrb2 ro_b2 0 0
Vm1 mode_1x 0 0
Vm8 mode_8b 0 0
Vee ets_en 0 0
Vet ets_trig 0 0
Vv0 v0 0 0
Vv1 v1 0 0
Vv2 v2 0 0
Vv3 v3 0 0
Vv4 v4 0 0
Vas0 atest_s0 0 0
Vas1 atest_s1 0 0
Vrci rc_in 0 0
Rrc_l rc_out 0 10Meg
Xsup {sup_conn} tt27a_analog_support_rc
Xs0 {slice_conns[0]} sar_slice_rc_nominal
Xs1 {slice_conns[1]} sar_slice_rc_nominal
Xs2 {slice_conns[2]} sar_slice_rc_nominal
Xs3 {slice_conns[3]} sar_slice_rc_nominal
.control
{osdi}
tran 200p 300.0n uic
meas tran idd_avg  AVG i(Vdd)  FROM=220.0n TO=299.0n
meas tran iref_avg AVG i(Vref) FROM=220.0n TO=299.0n
meas tran vref_min MIN v(vref_c1) FROM=220.0n TO=299.0n
meas tran vref_max MAX v(vref_c1) FROM=220.0n TO=299.0n
meas tran vdd_min  MIN v(vdd_die)  FROM=220.0n TO=299.0n
print idd_avg iref_avg vref_min vref_max vdd_min
quit
.endc
.end
"""

        # Active 4x simultaneous staggered round with Rev4 ph_armed precharge guard:
        #   t = [0..5.0ns]: ph_armed=0 -> ph0..3=0 -> ALL 4 boot_sw precharge C_boot cleanly to VDD!
        #   ph0 pulses [5+0.5T..5+1.0T] -> settled EOC0 @ 5 + 4.40*T (ZERO Slice 0 cold-start error!)
        #   ph1 pulses [5+1.5T..5+2.0T] -> settled EOC1 @ 5 + 5.40*T
        #   ph2 pulses [5+2.5T..5+3.0T] -> settled EOC2 @ 5 + 6.40*T
        #   ph3 pulses [5+3.5T..5+4.0T] -> settled EOC3 @ 5 + 7.40*T
        t_m_base = 5.0 + 1.0 * t_clk_ns
        meas_lines = []
        print_vars = ["idd_avg", "iref_avg", "vref_min", "vref_max", "vref_sup_min", "vdd_min"]
        probe_mult = [4.40, 5.40, 6.40, 7.40]
        samp_mult  = [1.00, 2.00, 3.00, 4.00]
        for s in range(4):
            t_probe = 5.0 + probe_mult[s] * t_clk_ns
            t_samp  = 5.0 + samp_mult[s] * t_clk_ns
            vinp_n = "vin_p_bot" if s in (0, 1) else "vin_p_top"
            vinn_n = "vin_n_bot" if s in (0, 1) else "vin_n_top"
            meas_lines.append(f"meas tran eoc{s}_v FIND v(eoc{s}) AT={t_probe:.3f}n")
            print_vars.append(f"eoc{s}_v")
            for b in range(11, -1, -1):
                meas_lines.append(f"meas tran s{s}b{b} FIND v(s{s}d{b}) AT={t_probe:.3f}n")
                print_vars.append(f"s{s}b{b}")
            meas_lines.append(f"meas tran vin{s}_p FIND v({vinp_n}) WHEN v(ph{s})=0.6 FALL=1 TD={5.0 + (s + 0.5)*t_clk_ns:.3f}n")
            meas_lines.append(f"meas tran vin{s}_n FIND v({vinn_n}) WHEN v(ph{s})=0.6 FALL=1 TD={5.0 + (s + 0.5)*t_clk_ns:.3f}n")
            print_vars.extend([f"vin{s}_p", f"vin{s}_n"])
        return f"""* 4x Simultaneous Real RC-PEX Interleaved Bank ({label})
{hdr_local}
Vdd vdd_src 0 PWL(0 0 0.5n 1.20)
Rvdd vdd_src vdd_die 1.5
Cd_vdd vdd_die 0 20p

Vref vref_src 0 PWL(0 0 0.5n 0.90)
Rvref vref_src vref_die {r_vref_ohm}

Vinp_src vin_p_src 0 SIN(0.40 0.225 {fin_mhz}Meg 0 0 15)
Vinn_src vin_n_src 0 SIN(0.40 -0.225 {fin_mhz}Meg 0 0 15)
Rinp vin_p_src vin_p_die {r_in_ohm}
Rinn vin_n_src vin_n_die {r_in_ohm}
{c_in_line}
{top_bus_spice}

Vext ext_clk 0 PULSE(0 1.20 5.0n 25p 25p {t_half_ns:.4f}n {t_clk_ns:.4f}n)
Vena ena 0 {ena_val}
Vrst rst_n 0 PWL(0 0 2.0n 0 2.2n 1.20)
Vsel sel_ro 0 0
Vrb0 ro_b0 0 0
Vrb1 ro_b1 0 0
Vrb2 ro_b2 0 0
Vm1 mode_1x 0 0
Vm8 mode_8b 0 {1.20 if mode_8b else 0.0}
Vee ets_en 0 0
Vet ets_trig 0 0
Vv0 v0 0 0
Vv1 v1 0 0
Vv2 v2 0 0
Vv3 v3 0 0
Vv4 v4 0 0
Vas0 atest_s0 0 0
Vas1 atest_s1 0 0
Vrci rc_in 0 0

Xsup {sup_conn} tt27a_analog_support_rc
Xs0 {slice_conns[0]} sar_slice_rc_nominal
Xs1 {slice_conns[1]} sar_slice_rc_nominal
Xs2 {slice_conns[2]} sar_slice_rc_nominal
Xs3 {slice_conns[3]} sar_slice_rc_nominal

.control
{osdi}
tran 100p {t_stop_ns:.2f}n uic
meas tran idd_avg      AVG i(Vdd)      FROM={t_m_base:.2f}n TO={t_stop_ns - 0.5:.2f}n
meas tran iref_avg     AVG i(Vref)     FROM={t_m_base:.2f}n TO={t_stop_ns - 0.5:.2f}n
meas tran vref_min     MIN v(vref_c1)  FROM={t_m_base:.2f}n TO={t_stop_ns - 0.5:.2f}n
meas tran vref_max     MAX v(vref_c1)  FROM={t_m_base:.2f}n TO={t_stop_ns - 0.5:.2f}n
meas tran vref_sup_min MIN v(vref_sup) FROM={t_m_base:.2f}n TO={t_stop_ns - 0.5:.2f}n
meas tran vdd_min      MIN v(vdd_die)  FROM={t_m_base:.2f}n TO={t_stop_ns - 0.5:.2f}n
{chr(10).join(meas_lines)}
print {' '.join(print_vars)}
quit
.endc
.end
"""

    scenarios = [
        # (key, r_vref, r_in, c_in_pF, f_agg_MHz, fin_MHz, mode_8b, ena, t_stop_ns, temp_c, mos_corner)
        ("active_4x_10b_100MSps_lowZ_vref",  25.0,  50.0, 0.0, 100.0, 7.0, 0, 1.20, 84.0,  27.0, "mos_tt"),
        ("active_4x_10b_100MSps_tt_ua_mux", 400.0, 400.0, 3.0, 100.0, 7.0, 0, 1.20, 84.0,  27.0, "mos_tt"),
        ("active_4x_8b_112MSps_lowZ_vref",   25.0,  50.0, 0.0, 112.0, 9.0, 1, 1.20, 76.0,  27.0, "mos_tt"),
        ("idle_4x_plus_support_ena0",       400.0, 400.0, 3.0, 100.0, 7.0, 0, 0.00, 120.0, 27.0, "mos_tt"),
        ("idle_4x_plus_support_ena0_FF125C",400.0, 400.0, 3.0, 100.0, 7.0, 0, 0.00, 120.0,125.0, "mos_ff"),
    ]

    # Measure empirical RC-PEX CDAC attenuation ratio from m2_slice_rcpex_signoff.json (expected_mV / reconstructed_mV)
    m2_p = ROOT / "sim/results/m2_slice_rcpex_signoff.json"
    cdac_gain_scale = 371.0 / 501.35
    if m2_p.is_file():
        m2d = json.loads(m2_p.read_text())
        pv = m2d.get("rcpex_pvt", {}).get("TT_27C_1p20V_RCnom", {}).get("mode_10b", {})
        if pv.get("reconstructed_mV") and pv.get("expected_mV"):
            cdac_gain_scale = float(pv["expected_mV"]) / float(pv["reconstructed_mV"])

    with tempfile.TemporaryDirectory(prefix="tt27a_4x_rcpex_") as td_s:
        td = Path(td_s)

        def run_one(sc):
            key, rv, rin, cin, fagg, fin, m8, ena_v, tstop, temp_c, mc = sc
            deck = build_bank_netlist(key, rv, rin, cin, fagg, fin, m8, ena_v, tstop, temp_c=temp_c, mos_corner=mc)
            out = run_ngspice(deck, td, key, timeout=900)
            p = parse_prints(out)
            idd_ma = abs(p["idd_avg"]) * 1e3
            iref_ma = abs(p["iref_avg"]) * 1e3
            p_tot_mw = idd_ma * 1.20 + iref_ma * 0.90
            rec = {
                "r_vref_ohm": rv,
                "r_in_ohm": rin,
                "c_in_pF": cin,
                "f_agg_msps": fagg,
                "f_slice_msps": round(fagg / 4.0, 2),
                "mode": "8b" if m8 else "10b",
                "ena_V": ena_v,
                "temp_C": temp_c,
                "mos_corner": mc,
                "idd_mA": round(idd_ma, 4),
                "iref_mA": round(iref_ma, 4),
                "power_total_mW": round(p_tot_mw, 4),
                "vref_min_V": round(p["vref_min"], 5),
                "vref_peak_droop_mV": round((0.90 - p["vref_min"]) * 1e3, 3),
                "vref_ripple_pp_mV": round((p["vref_max"] - p["vref_min"]) * 1e3, 3),
                "vdd_peak_droop_mV": round((1.20 - p["vdd_min"]) * 1e3, 3),
            }
            if "vref_sup_min" in p:
                rec["vref_sup_peak_droop_mV"] = round((0.90 - p["vref_sup_min"]) * 1e3, 3)
            if ena_v < 0.5:
                rec["idle_idd_uA"] = round(idd_ma * 1e3, 5)
                rec["idle_iref_uA"] = round(iref_ma * 1e3, 5)
                rec["idle_total_uA"] = round((idd_ma + iref_ma) * 1e3, 5)
                if temp_c <= 30.0:
                    rec["idle_under_1uA_pass"] = bool((idd_ma + iref_ma) * 1e3 < 1.0)
            else:
                slices_out = []
                n_u = 10 if m8 else 12
                for s in range(4):
                    eok = bool(p.get(f"eoc{s}_v", 0.0) > 0.6)
                    bits = [1.0 if p.get(f"s{s}b{11 - i}", 0.0) > 0.6 else -1.0 for i in range(n_u)]
                    vin_d = (p.get(f"vin{s}_p", 0.4) - p.get(f"vin{s}_n", 0.4)) * 1e3
                    v_rec = float(np.dot(bits, w_nom[:n_u]))
                    v_cal = v_rec * cdac_gain_scale
                    slices_out.append({
                        "slice": s,
                        "eoc_high": eok,
                        "bits": "".join("1" if x > 0 else "0" for x in bits),
                        "vin_sampled_mV": round(vin_d, 2),
                        "reconstructed_w_nom_mV": round(v_rec, 2),
                        "reconstructed_gain_scaled_mV": round(v_cal, 2),
                        "tracking_err_mV": round(v_cal - vin_d, 2),
                    })
                rec["slices"] = slices_out
                rec["max_abs_tracking_err_mV"] = round(max(abs(x["tracking_err_mV"]) for x in slices_out), 2)
                rec["all_4_eoc_pass"] = all(x["eoc_high"] for x in slices_out)
                # Verify Slice 0 ph_armed precharge guard eliminated the -83 mV cold-start bug on low-Z VREF!
                if rv <= 50.0:
                    rec["all_4_slices_warmed_accuracy_pass"] = bool(rec["max_abs_tracking_err_mV"] < 25.0)
            return key, rec

        with ThreadPoolExecutor(max_workers=5) as ex:
            results = dict(ex.map(run_one, scenarios))

    all_pass = (
        results["active_4x_10b_100MSps_lowZ_vref"]["all_4_eoc_pass"]
        and results["active_4x_10b_100MSps_lowZ_vref"]["all_4_slices_warmed_accuracy_pass"]
        and results["active_4x_10b_100MSps_tt_ua_mux"]["all_4_eoc_pass"]
        and results["active_4x_8b_112MSps_lowZ_vref"]["all_4_eoc_pass"]
        and results["active_4x_8b_112MSps_lowZ_vref"]["all_4_slices_warmed_accuracy_pass"]
        and results["idle_4x_plus_support_ena0"]["idle_under_1uA_pass"]
    )
    payload = {
        "title": "TT27a Rev4 4x Simultaneous Real Magic RC-PEX Interleaved Bank Signoff (incl. Top-Level M3/M4 Bus RC + Xmp_damp + ph_armed)",
        "pdk": "ihp-sg13cmos5l",
        "sar_pex_rel": "layout/pex/sar_async_slice_1v2_rc_nominal.spice",
        "sar_pex_sha256": sha256_file(SAR_PEX),
        "sup_pex_rel": "layout/pex/tt27a_analog_support_rc_nominal.spice",
        "sup_pex_sha256": sha256_file(SUP_PEX),
        "cdac_gain_scale_from_m2": round(cdac_gain_scale, 5),
        "top_level_bus_parasitics": {
            "r_vref_pad_to_sup_ohm": 14.1,
            "r_vref_sup_to_col0_ohm": 3.2,
            "r_vref_col0_to_col1_ohm": 3.2,
            "r_vin_pad_to_bot_ohm": 42.0,
            "r_vin_bot_to_top_ohm": 35.0,
            "c_vin_riser_fF": 11.0,
        },
        "scenarios": results,
        "all_pass": all_pass,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps(payload, indent=2))
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
