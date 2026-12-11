from pathlib import Path
#!/usr/bin/env python3
"""Verify Reviewer 1/5 P0-9 (2kV HBM +-1.33A TLP on RX base w/ 25ohm+B-C HBT CDM clamps+nmoscl_4)
and P1-2/P1-3 (power-gated /1../16 CML divider chain for 1000BASE-X 1.25G + idle power savings)."""
import os, subprocess, json
import numpy as np

NGSPICE = os.path.expanduser("~/.local/eda/ngspice/bin/ngspice")
PDK_ROOT = os.path.expanduser("~/.local/eda/pdks/ihp-sg13g2")
PDK = f"{PDK_ROOT}/libs.tech/ngspice/models"
OSDI = f"{PDK_ROOT}/libs.tech/ngspice/osdi"
OSDI_LOAD = f"pre_osdi {OSDI}/psp103.osdi\npre_osdi {OSDI}/psp103_nqs.osdi\npre_osdi {OSDI}/r3_cmc.osdi\n"
BASE = str(Path(__file__).resolve().parent.parent)
LIB = f"{BASE}/spice/sg13g2_serdes_v5_ultra.sp"
OUT_JSON = f"{BASE}/sim/gauntlet_results/rev53_esd_div16_closure.json"

HDR = f"""* SiGeLink-Ultra Rev 5.3 ESD TLP & Div16 Verification
.lib {PDK}/cornerHBT.lib hbt_typ
.lib {PDK}/cornerMOSlv.lib mos_tt
.lib {PDK}/cornerMOShv.lib mos_tt
.lib {PDK}/cornerRES.lib res_typ
.lib {PDK}/cornerCAP.lib cap_typ
.lib {PDK}/cornerDIO.lib dio_tt
.include {LIB}
"""

def run_sp(name, deck):
    fn = f"/tmp/{name}.cir"
    with open(fn, "w") as f:
        f.write(deck)
    r = subprocess.run([NGSPICE, "-b", fn], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        raise RuntimeError(f"ngspice failed on {name}:\n{r.stderr[-1000:]}\n{r.stdout[-1000:]}")
    return r.stdout

results = {}

# 1. Power-Gated /1../16 CML Divider: 10.0 GHz -> 0.625 GHz (/16) + Power Gating Check!
div_deck = HDR + """
.temp 27
Vvcc vcc_cml 0 2.40
Vio  vcc_io  0 2.00
Xbias vcc_io 0 vbias_n vcas_io bias_gen_v5
Vcp vco_p 0 SIN(2.15 0.20 10e9 0 0 0)
Vcn vco_n 0 SIN(2.15 0.20 10e9 0 0 180)
Vep ext_p 0 2.15
Ven ext_n 0 2.15

Xdiv16 vcc_cml 0 vbias_n vco_p vco_n ext_p ext_n 0 1.2 0 1.2 0 1.2 1.2 0 1.2 1.2 1.2 1.2 o16p o16n cml_div_1_2_4_8_16_v5
Vvcc_b vcc_b 0 2.40
Xdiv1  vcc_b 0 vbias_n vco_p vco_n ext_p ext_n 0 1.2 0 1.2 0 1.2 0 1.2 0 0 0 0 o1p o1n cml_div_1_2_4_8_16_v5

.tran 2p 6.0n uic
.control
""" + OSDI_LOAD + """run
set wr_vecnames
wrdata /tmp/div16_out.dat v(o16p) v(o16n) v(o1p) v(o1n) i(Vvcc) i(Vvcc_b)
quit
.endc
.end
"""
run_sp("test_div16", div_deck)
d = np.loadtxt("/tmp/div16_out.dat", skiprows=1)
t = d[:, 0]
mask = t >= 1.5e-9
vo16 = d[mask, 1] - d[mask, 3]
vo1  = d[mask, 5] - d[mask, 7]
i16  = -np.mean(d[mask, 9]) * 1e3
i1   = -np.mean(d[mask, 11]) * 1e3
tm = t[mask]
def meas_freq(tt, sig):
    zc = []
    for k in range(len(sig) - 1):
        if sig[k] <= 0 and sig[k+1] > 0:
            zc.append(tt[k] + (tt[k+1]-tt[k]) * (-sig[k]) / (sig[k+1]-sig[k]))
    if len(zc) < 2: return 0.0
    return (len(zc)-1) / (zc[-1] - zc[0]) / 1e9

f16 = meas_freq(tm, vo16)
f1  = meas_freq(tm, vo1)
p16_mw = i16 * 2.40
p1_mw  = i1 * 2.40
saved_mw = p16_mw - p1_mw
results["div16_power_gating"] = {
    "f_in_ghz": 10.0,
    "f_div16_ghz": round(float(f16), 4),
    "swing_div16_mVppd": round(float((vo16.max() - vo16.min()) * 1e3), 1),
    "f_div1_ghz": round(float(f1), 4),
    "swing_div1_mVppd": round(float((vo1.max() - vo1.min()) * 1e3), 1),
    "p_all_on_mW": round(float(p16_mw), 2),
    "p_div1_gated_mW": round(float(p1_mw), 2),
    "power_saved_mW": round(float(saved_mw), 2),
    "pass": bool(abs(f16 - 0.625) < 0.02 and abs(f1 - 10.0) < 0.1 and saved_mw > 45.0)
}
print("[DIV16]", results["div16_power_gating"])

# 2. Quasistatic TLP Sweeps (0 -> +1.33A and 0 -> -1.33A = +-2 kV HBM!) on Unpowered RX Pad!
results["esd_2kv_hbm_tlp"] = {}
for tag, stop_i, step_i in [("pos_2kV_HBM_p1p33A", 1.33, 0.05), ("neg_2kV_HBM_m1p33A", -1.33, -0.05)]:
    tlp_deck = HDR + f"""
.temp 27
.options gmin=1e-10 abstol=1e-9 reltol=1e-3
.model Dclamp_tlp D(Is=1e-12 N=1 Rs=1.0)
Vhold_cl vcl_ref 0 3.3
Dcl_pos vcc_cml vcl_ref Dclamp_tlp
Dcl_neg 0 vcc_cml Dclamp_tlp
Rbleed vcc_cml 0 10k
Vio vcc_io 0 0
Vbn vbias_n 0 0
Vcas vcas_io 0 0

Itlp 0 pkg_p DC 0
Rref pkg_n 0 100k
Xpadp vcc_cml 0 rx_corep rx_termp pkg_p hsio_tcoil_pad_v5
Xpadn vcc_cml 0 rx_coren rx_termn pkg_n hsio_tcoil_pad_v5
Xrx   vcc_io vcc_cml 0 vbias_n vcas_io rx_corep rx_coren rx_termp rx_termn linp linn outp outn rx_ctle_ch_v5

.dc Itlp 0 {stop_i} {step_i}
.control
""" + OSDI_LOAD + f"""run
set wr_vecnames
wrdata /tmp/esd_{tag}.dat v(pkg_p) v(vcc_cml) v(Xrx.rx_bp) v(Xrx.em1) v(Xrx.vcc_s1) v(rx_corep)
quit
.endc
.end
"""
    run_sp(f"test_{tag}", tlp_deck)
    de = np.loadtxt(f"/tmp/esd_{tag}.dat", skiprows=1)
    k = -1
    vpkg, vrail, vbp, vem1, vs1, vcore = de[k, 1], de[k, 3], de[k, 5], de[k, 7], de[k, 9], de[k, 11]
    vbe = vbp - vem1
    i_sec_mA = abs(vcore - vbp) / 35.0 * 1e3
    results["esd_2kv_hbm_tlp"][tag] = {
        "I_tlp_A": round(float(de[k, 0]), 2),
        "v_pkg_V": round(float(vpkg), 2),
        "v_rail_V": round(float(vrail), 2),
        "v_rx_bp_V": round(float(vbp), 3),
        "v_em1_V": round(float(vem1), 3),
        "v_be_V": round(float(vbe), 3),
        "i_35ohm_sec_mA": round(float(i_sec_mA), 1),
        "pass": bool(vbe > -1.00 if stop_i < 0 else (vbp - vrail < 2.20))
    }
print("[ESD_TLP]", json.dumps(results["esd_2kv_hbm_tlp"], indent=2))

# 3. AC BW Check on rx_ctle_ch_v5 with the new B-C HBT secondary CDM clamps!
ac_deck = HDR + """
.temp 27
Vvcc vcc_cml 0 2.40
Vio  vcc_io  0 2.00
Xbias vcc_io 0 vbias_n vcas_io bias_gen_v5
Vin_p src_p 0 DC 1.36 AC 0.5
Vin_n src_n 0 DC 1.36 AC -0.5
Rs_p src_p pkg_p 50
Rs_n src_n pkg_n 50
Xpadp vcc_cml 0 rx_corep rx_termp pkg_p hsio_tcoil_pad_v5
Xpadn vcc_cml 0 rx_coren rx_termn pkg_n hsio_tcoil_pad_v5
Xrx   vcc_io vcc_cml 0 vbias_n vcas_io rx_corep rx_coren rx_termp rx_termn linp linn outp outn rx_ctle_ch_v5
.ac dec 30 100Meg 50G
.control
""" + OSDI_LOAD + """run
set wr_vecnames
wrdata /tmp/rx_cdm_ac.dat vdb(outp,outn) vdb(linp,linn)
quit
.endc
.end
"""
run_sp("test_rx_cdm_ac", ac_deck)
da = np.loadtxt("/tmp/rx_cdm_ac.dat", skiprows=1)
f_ghz = da[:, 0] / 1e9
g_out = da[:, 1]
g_dc = float(g_out[0])
g_16 = float(np.interp(16.0, f_ghz, g_out))
g_28 = float(np.interp(28.0, f_ghz, g_out))
results["rx_ctle_with_cdm_diodes"] = {
    "dc_gain_dB": round(g_dc, 2),
    "gain_16GHz_dB": round(g_16, 2),
    "gain_28GHz_dB": round(g_28, 2),
    "peaking_16GHz_dB": round(g_16 - g_dc, 2),
    "pass": bool(g_16 > g_dc + 3.5 and g_28 > g_dc + 3.0)
}
print("[RX_AC]", results["rx_ctle_with_cdm_diodes"])

# 4. 32.0 Gb/s SR End-to-End Regression w/ new 35-ohm + Nx=8/6 B-C HBT ESD Clamps!
def gen_prbs7(n):
    s, out = 0x7F, []
    for _ in range(n):
        b = ((s >> 6) ^ (s >> 5)) & 1
        out.append(b)
        s = ((s << 1) | b) & 0x7F
    return out
def eo_pwl(bits, ui, vhi, vlo, tw):
    tr = ui * 0.20; hp = ui * 2.0
    ev, od = bits[0::2], bits[1::2]
    def mk(arr, off, inv):
        vcm = 0.5 * (vhi + vlo)
        pts = [f"0 {vcm:.4f}"]
        prev = vcm
        for i, b in enumerate(arr):
            v = (vlo if b else vhi) if inv else (vhi if b else vlo)
            t0 = tw + off + i * hp
            pts.append(f"{t0:.4e} {prev}"); pts.append(f"{t0+tr:.4e} {v}"); prev = v
        return " ".join(pts)
    return mk(ev, 0.0, False), mk(ev, 0.0, True), mk(od, ui, False), mk(od, ui, True)

ui = 1.0 / 32e9
bits = [0,1,0,1,0,1,0,1,0,1] + gen_prbs7(84)
tw = 160e-12; tstop = tw + (len(bits) + 2) * ui + 120e-12
e0p,e0n,o0p,o0n = eo_pwl(bits, ui, 2.38, 2.08, tw)
em1p,em1n,om1p,om1n = eo_pwl(bits[1:]+[0], ui, 2.38, 2.08, tw)
ep1p,ep1n,op1p,op1n = eo_pwl([0]+bits[:-1], ui, 2.38, 2.08, tw)
sr_deck = HDR + f""".include {BASE}/spice/diff_channels.sp
.temp 27
Vvcc vcc_cml 0 2.40
Vio  vcc_io  0 2.00
Xbias vcc_io 0 vbias_n vcas_io bias_gen_v5
Vclkp clkp 0 SIN(2.24 0.25 16e9 {tw:.6e} 0 0)
Vclkn clkn 0 SIN(2.24 0.25 16e9 {tw:.6e} 0 180)
Xef_ck vcc_cml 0 vbias_n clkp clkn clkp_ef clkn_ef cml_ef_v5
Ve0p e0p 0 PWL({e0p})
Ve0n e0n 0 PWL({e0n})
Vo0p o0p 0 PWL({o0p})
Vo0n o0n 0 PWL({o0n})
Vem1p em1p 0 PWL({em1p})
Vem1n em1n 0 PWL({em1n})
Vom1p om1p 0 PWL({om1p})
Vom1n om1n 0 PWL({om1n})
Vep1p ep1p 0 PWL({ep1p})
Vep1n ep1n 0 PWL({ep1n})
Vop1p op1p 0 PWL({op1p})
Vop1n op1n 0 PWL({op1n})
Xtx vcc_cml 0 vbias_n em1p em1n om1p om1n e0p e0n o0p o0n ep1p ep1n op1p op1n clkp_ef clkn_ef tx_dp tx_dn tx_tp tx_tn tx_pmux_ffe_v5 w_pre=8u w_main=110u w_post=24u
Xptp vcc_cml 0 tx_dp tx_tp pkg_txp hsio_tcoil_pad_v5
Xptn vcc_cml 0 tx_dn tx_tn pkg_txn hsio_tcoil_pad_v5
Xch pkg_txp pkg_txn ch_rxp ch_rxn 0 ch_sr_12db
Cac_p ch_rxp pkg_rxp 100n
Cac_n ch_rxn pkg_rxn 100n
Xprp vcc_cml 0 rx_cp rx_tp pkg_rxp hsio_tcoil_pad_v5
Xprn vcc_cml 0 rx_cn rx_tn pkg_rxn hsio_tcoil_pad_v5
Xrx vcc_io vcc_cml 0 vbias_n vcas_io rx_cp rx_cn rx_tp rx_tn linp linn outp outn rx_ctle_ch_v5
.tran {ui/24.0:.4e} {tstop:.4e}
.control
""" + OSDI_LOAD + """run
set wr_vecnames
wrdata /tmp/sr32_esd_reg.dat v(outp) v(outn)
quit
.endc
.end
"""
run_sp("test_sr32_esd", sr_deck)
ds = np.loadtxt("/tmp/sr32_esd_reg.dat", skiprows=1)
ts, vs = ds[:, 0], (ds[:, 1] - ds[:, 3]) * 1e3
# Best sample phase over 72 payload bits (search 0..800 ps across both polarities!)
best_eh, best_ew, best_err, best_off, best_pol = -1e9, 0.0, 999, 0.0, 1
pay = np.array(bits[16:88])
for pol in (+1, -1):
    for off_ps in np.linspace(0.0, 800.0, 1601):
        t_samp = tw + (16 + np.arange(len(pay))) * ui + off_ps * 1e-12
        vals = pol * np.interp(t_samp, ts, vs)
        eh = float(np.min(vals[pay == 1]) - np.max(vals[pay == 0]))
        err = int(np.sum(vals[pay == 1] <= 0) + np.sum(vals[pay == 0] >= 0))
        if eh > best_eh:
            best_eh, best_err, best_off, best_pol = eh, err, off_ps, pol
ew_cnt = 0
for d_ps in np.linspace(-ui*5e11, ui*5e11, 101):
    t_samp = tw + (16 + np.arange(len(pay))) * ui + (best_off + d_ps) * 1e-12
    vals = best_pol * np.interp(t_samp, ts, vs)
    if np.min(vals[pay == 1]) - np.max(vals[pay == 0]) > 0:
        ew_cnt += 1
ew_ui = ew_cnt / 101.0
results["sr32_esd_regression"] = {
    "eye_height_mV": round(best_eh, 1),
    "eye_width_UI": round(ew_ui, 3),
    "bit_errors_of_72": best_err,
    "pass": bool(best_eh >= 350.0 and ew_ui >= 0.55 and best_err == 0)
}
print("[SR32_ESD_REG]", results["sr32_esd_regression"])

with open(OUT_JSON, "w") as f:
    json.dump(results, f, indent=2)
print("Saved", OUT_JSON)
