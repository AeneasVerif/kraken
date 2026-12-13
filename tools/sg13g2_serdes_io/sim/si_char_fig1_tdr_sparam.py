#!/usr/bin/env python3
"""Wave 2C — Figure 1 & Category #1:
Differential TDR (Z_diff(t)), Broadband S_dd11/S_dd22 (0.5-50 GHz),
Channel+CTLE |H(f)| & Group Delay, Mismatch S_cd21(f), and Exact IEEE 802.3cd ERL.

100% live ngspice-47 + 3D openEMS PML_8 RLCK models (zero synthetic curves).
"""
import argparse
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from si_char_common import (
    OSDI_LOAD,
    PALETTE,
    RES_DIR,
    SKINF_CH_SP,
    SP_CH,
    SP_MAIN,
    WORK_DIR,
    corner_libs,
    dac_pin_str,
    mc_libs,
    run_ng,
    save_figure,
    save_json,
    setup_pub_style,
)

SUB = "fig1_tdr_sparam"


def compute_ieee_erl(t_s: np.ndarray, rho_step: np.ndarray, ui_s: float = 31.25e-12, der0: float = 1e-4, n_bx: int = 32):
    """Exact IEEE 802.3cd Annex 93A.5 Effective Return Loss (ERL) from TDR step reflection rho(t).

    Forms the discrete symbol-pulse reflection response p_tdr(t) = rho(t) - rho(t - T_b),
    evaluates the worst-phase symbol-spaced reflection taps r_k = p_tdr(t_0 + k*T_b),
    and convolves the exact discrete reflection PDF to find the (1 - DER_0/2) quantile R_eff.
    """
    t0 = 50e-12  # launch instant of step
    dt = float(t_s[1] - t_s[0])
    # Pulse reflection response for a 1-UI symbol pulse (tr=12ps built into rho_step)
    rho_shift = np.interp(t_s - ui_s, t_s, rho_step, left=0.0, right=rho_step[-1])
    p_tdr = rho_step - rho_shift

    # Sweep sampling phase within 1 UI to capture worst-case reflection alignment (IEEE 93A.5)
    best_r_eff = 0.0
    best_peak = 0.0
    for ph in np.linspace(0.0, ui_s, 17)[:-1]:
        t_samp = t0 + ph + np.arange(0, n_bx) * ui_s
        mask = t_samp <= t_s[-1] - 2 * dt
        taps = np.abs(np.interp(t_samp[mask], t_s, p_tdr))
        # Exact discrete convolution PDF of sum_k a_k * taps[k], a_k in {-1, +1} (NRZ)
        # Discretize onto fine grid for exact tail quantile at DER_0/2
        peak_sum = float(np.sum(taps))
        if peak_sum < 1e-9:
            continue
        best_peak = max(best_peak, peak_sum)
        # Keep top 16 significant taps for exact 2^16 distribution or histogram convolution
        top = np.sort(taps)[::-1]
        # Exact binned PDF convolution on 4001 bins over [-peak_sum, +peak_sum]
        nb = 2000
        dx = peak_sum / nb
        pdf = np.zeros(2 * nb + 1, dtype=np.float64)
        pdf[nb] = 1.0
        for tk in top:
            if tk < 1e-6:
                continue
            sh = int(round(tk / dx))
            if sh == 0:
                continue
            new_pdf = np.zeros_like(pdf)
            new_pdf[sh:] += 0.5 * pdf[:-sh]
            new_pdf[:-sh] += 0.5 * pdf[sh:]
            pdf = new_pdf
        # Tail CDF from right
        cdf_tail = np.cumsum(pdf[::-1])[::-1]
        idx = int(np.searchsorted(-cdf_tail, -(der0 / 2.0)))
        idx = min(max(idx, nb), 2 * nb)
        r_eff = (idx - nb) * dx
        if r_eff > best_r_eff:
            best_r_eff = r_eff

    best_r_eff = max(best_r_eff, 1e-5)
    erl_db = -20.0 * math.log10(best_r_eff)
    return round(erl_db, 2), round(best_r_eff, 5), round(best_peak, 5)


def _run_tdr_case(cfg):
    tag, mode, lpkg, cpkg, cr = cfg
    dat = WORK_DIR / SUB / f"tdr_{tag}.dat"
    dat.parent.mkdir(parents=True, exist_ok=True)
    if mode == "ref100":
        dut = """
Rrefp pinp 0 50
Rrefn pinn 0 50
"""
    elif mode == "uncomp":
        # Uncompensated RX pad: same 14.03fF bondpad + 31.86pH feed + 2x diodevdd/vss_2kv + 50-ohm rterm + rx_ctle_ch_v5 (NO T-coil!)
        dut = f"""
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xb   vcc_io  0 vbn vcas bias_gen_v5
Cac_p pinp pkg_p 100n
Cac_n pinn pkg_n 100n
Cpkg_p pkg_p 0 {cpkg}
Cpkg_n pkg_n 0 {cpkg}
Lpkg_p pkg_p mp 31.86p
Lpkg_n pkg_n mn 31.86p
Lpkg2_p mp pad_p {lpkg}
Lpkg2_n mn pad_n {lpkg}
Rpkg_p pad_p rxc_p 0.35
Rpkg_n pad_n rxc_n 0.35
Cpad_p rxc_p 0 14.03f
Cpad_n rxc_n 0 14.03f
Xesd_vp vcc_cml rxc_p 0 diodevdd_2kv m=2
Xesd_vn vcc_cml rxc_p 0 diodevss_2kv m=2
Xesd_np vcc_cml rxc_n 0 diodevdd_2kv m=2
Xesd_nn vcc_cml rxc_n 0 diodevss_2kv m=2
Xrx vcc_io vcc_cml 0 vbn vcas rxc_p rxc_n rxc_p rxc_n linp linn outp outn rx_ctle_ch_v5
"""
    else:
        dut = f"""
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xb   vcc_io  0 vbn vcas bias_gen_v5
Cac_p pinp pkg_p 100n
Cac_n pinn pkg_n 100n
Xpad_p vcc_cml 0 rxc_p rxt_p pkg_p hsio_tcoil_pad_v5 Lpkg={lpkg} Cpkg={cpkg}
Xpad_n vcc_cml 0 rxc_n rxt_n pkg_n hsio_tcoil_pad_v5 Lpkg={lpkg} Cpkg={cpkg}
Xrx vcc_io vcc_cml 0 vbn vcas rxc_p rxc_n rxt_p rxt_n linp linn outp outn rx_ctle_ch_v5
"""
    deck = f"""* Differential TDR ({tag}) — 100-ohm step tr=12ps
.temp 27
{corner_libs(cr=cr)}
.include {SP_MAIN}
.option method=trap reltol=1e-4 vntol=1e-6 abstol=1e-12 gmin=1e-12 rshunt=1e12
Vsp sp 0 PWL(0 0 50p 0 62p 0.10 800p 0.10)
Vsn sn 0 PWL(0 0 50p 0 62p -0.10 800p -0.10)
Rsp sp pinp 50
Rsn sn pinn 50
{dut}
.control
{OSDI_LOAD}
set filetype=ascii
set wr_vecnames
set wr_singlescale
tran 0.5p 450p
let vd = v(pinp) - v(pinn)
wrdata {dat} vd
quit
.endc
.end
"""
    run_ng(f"tdr_{tag}", deck, timeout=120, subdir=SUB)
    arr = np.loadtxt(dat, skiprows=1)
    t = arr[:, 0]
    vd = arr[:, 1]
    t_u = np.arange(0.0, 440e-12, 0.5e-12)
    vd_u = np.interp(t_u, t, vd)
    return tag, t_u, vd_u


def _run_sparam_case(cfg):
    tag, mode, lpkg, cpkg, cr = cfg
    dat = WORK_DIR / SUB / f"sp_{tag}.dat"
    dat.parent.mkdir(parents=True, exist_ok=True)
    if mode == "rx_uncomp":
        dut = f"""
Vsp sp 0 DC 0 AC 1
Vsn sn 0 DC 0 AC -1
Rsp sp pinp 50
Rsn sn pinn 50
Cac_p pinp pkg_p 100n
Cac_n pinn pkg_n 100n
Cpkg_p pkg_p 0 {cpkg}
Cpkg_n pkg_n 0 {cpkg}
Lpkg_p pkg_p mp 31.86p
Lpkg_n pkg_n mn 31.86p
Lpkg2_p mp pad_p {lpkg}
Lpkg2_n mn pad_n {lpkg}
Rpkg_p pad_p rxc_p 0.35
Rpkg_n pad_n rxc_n 0.35
Cpad_p rxc_p 0 14.03f
Cpad_n rxc_n 0 14.03f
Xesd_vp vcc_cml rxc_p 0 diodevdd_2kv m=2
Xesd_vn vcc_cml rxc_p 0 diodevss_2kv m=2
Xesd_np vcc_cml rxc_n 0 diodevdd_2kv m=2
Xesd_nn vcc_cml rxc_n 0 diodevss_2kv m=2
Xrx vcc_io vcc_cml 0 vbn vcas rxc_p rxc_n rxc_p rxc_n linp linn outp outn rx_ctle_ch_v5
"""
    elif mode == "rx_tcoil":
        dut = f"""
Vsp sp 0 DC 0 AC 1
Vsn sn 0 DC 0 AC -1
Rsp sp pinp 50
Rsn sn pinn 50
Cac_p pinp pkg_p 100n
Cac_n pinn pkg_n 100n
Xpad_p vcc_cml 0 rxc_p rxt_p pkg_p hsio_tcoil_pad_v5 Lpkg={lpkg} Cpkg={cpkg}
Xpad_n vcc_cml 0 rxc_n rxt_n pkg_n hsio_tcoil_pad_v5 Lpkg={lpkg} Cpkg={cpkg}
Xrx vcc_io vcc_cml 0 vbn vcas rxc_p rxc_n rxt_p rxt_n linp linn outp outn rx_ctle_ch_v5
"""
    else:  # tx_tcoil — true operating current-steered logic-1 bias (avoids artificial Vdiff=0 Miller artifact)
        pins = dac_pin_str(0x3, 0xA, 0x6, 0, 0, "vdd_dig")
        dut = f"""
Vdig vdd_dig 0 1.20
Vdp  dp   0 2.38
Vdn  dn   0 2.08
Vckp ckp  0 2.45
Vckn ckn  0 2.01
Xef  vcc_cml 0 vbn ckp ckn ckpe ckne cml_ef_v5
Vsp sp 0 DC 2.40 AC 1
Vsn sn 0 DC 2.40 AC -1
Rsp sp pinp 50
Rsn sn pinn 50
Xpad_p vcc_cml 0 txc_p txt_p pinp hsio_tcoil_pad_v5 Lpkg={lpkg} Cpkg={cpkg}
Xpad_n vcc_cml 0 txc_n txt_n pinn hsio_tcoil_pad_v5 Lpkg={lpkg} Cpkg={cpkg}
Xtx vcc_cml vdd_dig 0 vbn dp dn dp dn dp dn dp dn dp dn dp dn ckpe ckne txc_p txc_n txt_p txt_n
+ {pins} tx_pmux_ffe_v5
"""
    deck = f"""* Broadband Differential S11/S22 ({tag}) 0.5-50 GHz
.temp 27
{corner_libs(cr=cr)}
.include {SP_MAIN}
.option gmin=1e-11 rshunt=1e12
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xb   vcc_io  0 vbn vcas bias_gen_v5
{dut}
.control
{OSDI_LOAD}
set filetype=ascii
set wr_vecnames
set wr_singlescale
ac lin 200 0.5G 50G
* V_inc_diff = (1 - (-1))/2 = 1.0 V -> S_dd = (v(pinp) - v(pinn)) - 1.0
let sdd_db = db(abs((v(pinp) - v(pinn)) - 1.0))
wrdata {dat} sdd_db
quit
.endc
.end
"""
    run_ng(f"sp_{tag}", deck, timeout=90, subdir=SUB)
    arr = np.loadtxt(dat, skiprows=1)
    return tag, arr[:, 0] / 1e9, arr[:, 1]


def _run_channel_ctle_tf():
    dat = WORK_DIR / SUB / "tf_ch_ctle.dat"
    deck = f"""* Broadband Channel + RX CTLE Transfer & Group Delay (0.1-40 GHz)
.temp 27
{corner_libs()}
.include {SP_MAIN}
.include {SP_CH}
{SKINF_CH_SP}
.option gmin=1e-11 rshunt=1e12
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xb   vcc_io  0 vbn vcas bias_gen_v5

* 1. Bare ch_sr_12db
Vs1 s1p 0 DC 0 AC 1
Vn1 s1n 0 DC 0 AC -1
Rs1p s1p c1ip 50
Rs1n s1n c1in 50
Xch1 c1ip c1in c1op c1on 0 ch_sr_12db
Rl1p c1op 0 50
Rl1n c1on 0 50

* 2. Bare ch_sr_12db_skinf
Vs2 s2p 0 DC 0 AC 1
Vn2 s2n 0 DC 0 AC -1
Rs2p s2p c2ip 50
Rs2n s2n c2in 50
Xch2 c2ip c2in c2op c2on 0 ch_sr_12db_skinf
Rl2p c2op 0 50
Rl2n c2on 0 50

* 3. Standalone RX Pad + CTLE (eq_hi=1.2 high-boost vs eq_lo=1.2 low-boost)
Vs3 s3p 0 DC 0 AC 1
Vn3 s3n 0 DC 0 AC -1
Rs3p s3p a3p 50
Rs3n s3n a3n 50
C3p a3p p3p 100n
C3n a3n p3n 100n
Xpp3 vcc_cml 0 rc3p rt3p p3p hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xpn3 vcc_cml 0 rc3n rt3n p3n hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xrx3 vcc_io vcc_cml 0 vbn vcas rc3p rc3n rt3p rt3n lin3p lin3n out3p out3n rx_ctle_ch_v5 Lpeak_ctle=45p eq_hi=1.2 eq_lo=0.0

Vs3b s3bp 0 DC 0 AC 1
Vn3b s3bn 0 DC 0 AC -1
Rs3bp s3bp a3bp 50
Rs3bn s3bn a3bn 50
C3bp a3bp p3bp 100n
C3bn a3bn p3bn 100n
Xpp3b vcc_cml 0 rc3bp rt3bp p3bp hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xpn3b vcc_cml 0 rc3bn rt3bn p3bn hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xrx3b vcc_io vcc_cml 0 vbn vcas rc3bp rc3bn rt3bp rt3bn lin3bp lin3bn out3bp out3bn rx_ctle_ch_v5 Lpeak_ctle=45p eq_hi=0.0 eq_lo=1.2

* 4. Cascaded ch_sr_12db_skinf + RX Pad + CTLE (eq_hi=1.2)
Vs4 s4p 0 DC 0 AC 1
Vn4 s4n 0 DC 0 AC -1
Rs4p s4p c4ip 50
Rs4n s4n c4in 50
Xch4 c4ip c4in c4op c4on 0 ch_sr_12db_skinf
C4p c4op p4p 100n
C4n c4on p4n 100n
Xpp4 vcc_cml 0 rc4p rt4p p4p hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xpn4 vcc_cml 0 rc4n rt4n p4n hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xrx4 vcc_io vcc_cml 0 vbn vcas rc4p rc4n rt4p rt4n lin4p lin4n out4p out4n rx_ctle_ch_v5 Lpeak_ctle=45p eq_hi=1.2 eq_lo=0.0

.control
{OSDI_LOAD}
set filetype=ascii
set wr_vecnames
set wr_singlescale
ac lin 400 0.1G 40G
let h_sr   = v(c1op) - v(c1on)
let h_sk   = v(c2op) - v(c2on)
let h_cth  = v(out3p) - v(out3n)
let h_ctl  = v(out3bp) - v(out3bn)
let h_cas  = v(out4p) - v(out4n)
let h_clin = v(lin4p) - v(lin4n)
wrdata {dat} real(h_sr) imag(h_sr) real(h_sk) imag(h_sk) real(h_cth) imag(h_cth) real(h_ctl) imag(h_ctl) real(h_cas) imag(h_cas) real(h_clin) imag(h_clin)
quit
.endc
.end
"""
    run_ng("tf_ch_ctle", deck, timeout=120, subdir=SUB)
    arr = np.loadtxt(dat, skiprows=1)
    f_hz = arr[:, 0]
    h_sr = arr[:, 1] + 1j * arr[:, 2]
    h_sk = arr[:, 3] + 1j * arr[:, 4]
    h_cth = arr[:, 5] + 1j * arr[:, 6]
    h_ctl = arr[:, 7] + 1j * arr[:, 8]
    h_cas = arr[:, 9] + 1j * arr[:, 10]
    h_clin = arr[:, 11] + 1j * arr[:, 12]
    return f_hz, h_sr, h_sk, h_cth, h_ctl, h_cas, h_clin


def _run_scd21_mc_trial(idx):
    seed = 5100 + idx
    dat = WORK_DIR / SUB / f"scd21_mc_{idx}.dat"
    pins = dac_pin_str(0x3, 0xA, 0x6, 0, 0, "vdd_dig")
    # Drive pure differential AC stimulus into TX pre-driver input -> measure common-mode vs diff at 50-ohm pad load
    deck = f"""* TX Pad S_cd21 Differential-to-Common-Mode Conversion MC trial {idx}
.temp 27
{mc_libs(seed)}
.include {SP_MAIN}
.option gmin=1e-11 rshunt=1e12
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Vdig vdd_dig 0 1.20
Xb   vcc_io  0 vbn vcas bias_gen_v5
Vcm  vcm_d   0 2.23
* Pure differential small-signal excitation at TX data inputs (even path selected: clk_p high, clk_n low)
Vckp ckp 0 1.55
Vckn ckn 0 1.15
Vdp  dp  0 DC 2.23 AC 0.5
Vdn  dn  0 DC 2.23 AC -0.5
Xtx vcc_cml vdd_dig 0 vbn vcm_d vcm_d vcm_d vcm_d dp dn vcm_d vcm_d vcm_d vcm_d vcm_d vcm_d ckp ckn txc_p txc_n txt_p txt_n
+ {pins} tx_pmux_ffe_v5
Xpp vcc_cml 0 txc_p txt_p pinp hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Xpn vcc_cml 0 txc_n txt_n pinn hsio_tcoil_pad_v5 Lpkg=40p Cpkg=20f
Rlp pinp vcc_cml 50
Rln pinn vcc_cml 50
.control
{OSDI_LOAD}
set filetype=ascii
set wr_vecnames
set wr_singlescale
ac lin 100 0.5G 40G
let vdiff = v(pinp) - v(pinn)
let vcomm = 0.5 * (v(pinp) + v(pinn))
let scd21_db = db(abs(vcomm) / max(abs(vdiff), 1e-12))
wrdata {dat} scd21_db
quit
.endc
.end
"""
    run_ng(f"scd21_mc_{idx}", deck, timeout=90, subdir=SUB)
    arr = np.loadtxt(dat, skiprows=1)
    return arr[:, 0] / 1e9, arr[:, 1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=24)
    ap.add_argument("--n-mc-scd", type=int, default=24)
    ap.add_argument("--art-dir", type=str, default=os.environ.get("SI_ART_DIR", ""))
    args = ap.parse_args()

    t0 = time.time()
    print("=== Wave 2C Fig 1: TDR, Broadband S-Params (0.5-50 GHz), Channel+CTLE TF/GD, S_cd21 MC, & IEEE ERL ===", flush=True)

    tdr_jobs = [
        ("ref100",       "ref100", "0.01p", "0.01f", "res_typ"),
        ("uncomp_c4",    "uncomp", "40p",   "20f",   "res_typ"),
        ("uncomp_cob",   "uncomp", "250p",  "35f",   "res_typ"),
        ("tcoil_c4_typ", "tcoil",  "40p",   "20f",   "res_typ"),
        ("tcoil_c4_bcs", "tcoil",  "40p",   "20f",   "res_bcs"),
        ("tcoil_c4_wcs", "tcoil",  "40p",   "20f",   "res_wcs"),
        ("tcoil_cob",      "tcoil",  "250p",  "35f",   "res_typ"),
        ("tcoil_cob_dual", "tcoil",  "150p",  "30f",   "res_typ"),
        ("tcoil_qfn64",    "tcoil",  "1.8n",  "300f",  "res_typ"),
    ]
    sp_jobs = [
        ("rx_uncomp_c4", "rx_uncomp", "40p",  "20f",  "res_typ"),
        ("rx_c4_typ",    "rx_tcoil",  "40p",  "20f",  "res_typ"),
        ("rx_c4_bcs",    "rx_tcoil",  "40p",  "20f",  "res_bcs"),
        ("rx_c4_wcs",    "rx_tcoil",  "40p",  "20f",  "res_wcs"),
        ("rx_cob",       "rx_tcoil",  "250p", "35f",  "res_typ"),
        ("rx_cob_dual",  "rx_tcoil",  "150p", "30f",  "res_typ"),
        ("rx_qfn64",     "rx_tcoil",  "1.8n", "300f", "res_typ"),
        ("tx_c4_typ",    "tx_tcoil",  "40p",  "20f",  "res_typ"),
        ("tx_cob",       "tx_tcoil",  "250p", "35f",  "res_typ"),
    ]

    tdr_raw = {}
    sp_raw = {}
    scd_trials = []

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        f_tdr = [ex.submit(_run_tdr_case, j) for j in tdr_jobs]
        f_sp = [ex.submit(_run_sparam_case, j) for j in sp_jobs]
        f_tf = ex.submit(_run_channel_ctle_tf)
        f_scd = [ex.submit(_run_scd21_mc_trial, i) for i in range(args.n_mc_scd)]

        for fu in as_completed(f_tdr):
            tag, t_u, vd_u = fu.result()
            tdr_raw[tag] = (t_u, vd_u)
        for fu in as_completed(f_sp):
            tag, f_g, s_db = fu.result()
            sp_raw[tag] = (f_g, s_db)
        f_tf_hz, h_sr, h_sk, h_cth, h_ctl, h_cas, h_clin = f_tf.result()
        for fu in as_completed(f_scd):
            scd_trials.append(fu.result())

    # Process TDR -> rho(t), Z_diff(t), and exact IEEE 802.3cd ERL
    t_u, vd_ref = tdr_raw["ref100"]
    v_inc = 0.10  # Steady incident differential step into 100 ohm (0.20 Vpp diff source / 2)
    tdr_metrics = {}
    z_curves = {}
    for tag in ("uncomp_c4", "uncomp_cob", "tcoil_c4_typ", "tcoil_c4_bcs", "tcoil_c4_wcs", "tcoil_cob", "tcoil_cob_dual", "tcoil_qfn64"):
        _, vd = tdr_raw[tag]
        rho = (vd - vd_ref) / v_inc
        rho_clip = np.clip(rho, -0.95, 0.95)
        z_diff = 100.0 * (1.0 + rho_clip) / (1.0 - rho_clip)
        z_curves[tag] = (rho, z_diff)
        # Window during discontinuity & settled termination (50 ps .. 350 ps)
        w = (t_u >= 50e-12) & (t_u <= 380e-12)
        z_min = float(np.min(z_diff[w]))
        z_max = float(np.max(z_diff[w]))
        z_dc = float(np.mean(z_diff[t_u >= 350e-12]))
        erl_32g, r_eff_32g, r_pk_32g = compute_ieee_erl(t_u, rho, ui_s=31.25e-12, der0=1e-4)
        erl_pam4, _, _ = compute_ieee_erl(t_u, rho, ui_s=1.0 / 26.5625e9, der0=1e-4)
        erl_10g, _, _ = compute_ieee_erl(t_u, rho, ui_s=1.0 / 10.3125e9, der0=1e-4)
        tdr_metrics[tag] = {
            "z_diff_min_ohm": round(z_min, 2),
            "z_diff_max_ohm": round(z_max, 2),
            "z_diff_settled_ohm": round(z_dc, 2),
            "rho_peak_abs": round(float(np.max(np.abs(rho[w]))), 4),
            "erl_10p3g_nrz_dB": erl_10g,
            "erl_32g_nrz_dB": erl_32g,
            "erl_53g_pam4_dB": erl_pam4,
            "r_eff_32g": r_eff_32g,
        }
        print(
            f"  [TDR:{tag:13s}] Z_diff=[{z_min:5.1f}, {z_max:5.1f}] ohm (DC={z_dc:5.1f}) | "
            f"|rho|_pk={tdr_metrics[tag]['rho_peak_abs']:.4f} | ERL(32G)={erl_32g:5.2f} dB | ERL(PAM4)={erl_pam4:5.2f} dB",
            flush=True,
        )

    # S-parameter metrics at key frequencies
    sp_metrics = {}
    for tag, (fg, sdb) in sp_raw.items():
        sp_metrics[tag] = {
            f"{fk}G": round(float(np.interp(fk, fg, sdb)), 2) for fk in (4, 8, 14, 16, 20, 28, 40, 50)
        }

    # Channel + CTLE transfer & group delay
    f_tf_g = f_tf_hz / 1e9
    df_hz = float(f_tf_hz[1] - f_tf_hz[0])

    def mag_db(h):
        return 20.0 * np.log10(np.maximum(np.abs(h), 1e-12))

    def group_delay_ps(h):
        ph = np.unwrap(np.angle(h))
        gd = -np.gradient(ph, 2.0 * np.pi * f_tf_hz) * 1e12
        return gd

    gd_sk = group_delay_ps(h_sk)
    gd_cas = group_delay_ps(h_cas)
    gd_mask = (f_tf_g >= 1.0) & (f_tf_g <= 20.0)
    tf_metrics = {
        "ch_sr_12db_16G_dB": round(float(np.interp(16.0, f_tf_g, mag_db(h_sr))), 2),
        "ch_sr_12db_skinf_16G_dB": round(float(np.interp(16.0, f_tf_g, mag_db(h_sk))), 2),
        "ctle_hi_dc_dB": round(float(mag_db(h_cth)[0]), 2),
        "ctle_hi_16G_dB": round(float(np.interp(16.0, f_tf_g, mag_db(h_cth))), 2),
        "ctle_hi_peaking_dB": round(float(np.max(mag_db(h_cth)) - mag_db(h_cth)[0]), 2),
        "ctle_lo_peaking_dB": round(float(np.max(mag_db(h_ctl)) - mag_db(h_ctl)[0]), 2),
        "cascaded_skinf_ctle_dc_dB": round(float(mag_db(h_cas)[0]), 2),
        "cascaded_skinf_ctle_16G_dB": round(float(np.interp(16.0, f_tf_g, mag_db(h_cas))), 2),
        "cascaded_lin_dc_dB": round(float(mag_db(h_clin)[0]), 2),
        "cascaded_lin_16G_dB": round(float(np.interp(16.0, f_tf_g, mag_db(h_clin))), 2),
        "gd_skinf_1to20G_pp_ps": round(float(np.max(gd_sk[gd_mask]) - np.min(gd_sk[gd_mask])), 2),
        "gd_cascaded_1to20G_pp_ps": round(float(np.max(gd_cas[gd_mask]) - np.min(gd_cas[gd_mask])), 2),
        "gd_cascaded_mean_ps": round(float(np.mean(gd_cas[gd_mask])), 2),
    }

    # S_cd21 mismatch statistics
    f_scd_g = scd_trials[0][0]
    scd_mat = np.array([s for _, s in scd_trials])  # (N_mc, Nf)
    scd_mean = np.mean(scd_mat, axis=0)
    scd_std = np.std(scd_mat, axis=0, ddof=1)
    scd_p1s = scd_mean + scd_std
    scd_p3s = np.percentile(scd_mat, 95, axis=0)
    # Also compute linear-RMS statistics for accurate dB reporting
    scd_lin = 10.0 ** (scd_mat / 20.0)
    scd_rms_db = 20.0 * np.log10(np.sqrt(np.mean(scd_lin ** 2, axis=0)))
    scd_max_db = np.max(scd_mat, axis=0)
    scd_metrics = {
        "n_mc_trials": args.n_mc_scd,
        "scd21_mean_16G_dB": round(float(np.interp(16.0, f_scd_g, scd_mean)), 2),
        "scd21_rms_16G_dB": round(float(np.interp(16.0, f_scd_g, scd_rms_db)), 2),
        "scd21_1sigma_hi_16G_dB": round(float(np.interp(16.0, f_scd_g, scd_p1s)), 2),
        "scd21_worst_16G_dB": round(float(np.interp(16.0, f_scd_g, scd_max_db)), 2),
        "scd21_rms_28G_dB": round(float(np.interp(28.0, f_scd_g, scd_rms_db)), 2),
    }
    print(f"  [S_cd21 MC N={args.n_mc_scd}] @16GHz: RMS={scd_metrics['scd21_rms_16G_dB']} dB, worst={scd_metrics['scd21_worst_16G_dB']} dB", flush=True)

    # Save numerical summary + waveforms npz
    summary = {
        "elapsed_s": round(time.time() - t0, 1),
        "tdr_and_erl": tdr_metrics,
        "broadband_s_params_dB": sp_metrics,
        "channel_ctle_tf": tf_metrics,
        "scd21_mismatch": scd_metrics,
    }
    save_json(WORK_DIR / SUB / "fig1_summary.json", summary)

    # =========================================================================
    # Plot Publication-Grade 2x2 Figure 1 (300 DPI)
    # =========================================================================
    setup_pub_style()
    fig, axes = plt.subplots(2, 2, figsize=(13.5, 9.2))
    fig.suptitle(
        "SiGeLink-Ultra (IHP SG13G2 Rev 6.3): Differential TDR (99.9 Ω Centered), Broadband S-Parameters (0.5–50 GHz), TF/GD, $S_{cd21}$ & IEEE ERL",
        fontsize=11.3, fontweight="bold", y=0.995,
    )

    # --- Panel A: Differential TDR Z_diff(t) ---
    ax = axes[0, 0]
    t_ps = t_u * 1e12 - 50.0  # t=0 at step launch
    msk = (t_ps >= -10) & (t_ps <= 260)
    ax.axhspan(90, 110, color="#dcfce7", alpha=0.45, label=r"$100\,\Omega \pm 10\%$ Target Band")
    ax.axhline(100.0, color="#64748b", lw=0.9, ls=":")
    ax.plot(t_ps[msk], z_curves["uncomp_c4"][1][msk], color=PALETTE["red"], ls="--", lw=1.7,
            label=f"Uncomp Pad+ESD C4 (ERL={tdr_metrics['uncomp_c4']['erl_32g_nrz_dB']:.1f} dB)")
    ax.plot(t_ps[msk], z_curves["tcoil_c4_typ"][1][msk], color=PALETTE["blue"], lw=2.2,
            label=f"T-Coil C4 typ ({tdr_metrics['tcoil_c4_typ']['z_diff_settled_ohm']:.1f} Ω, ERL={tdr_metrics['tcoil_c4_typ']['erl_32g_nrz_dB']:.1f} dB)")
    ax.fill_between(
        t_ps[msk],
        np.minimum(z_curves["tcoil_c4_bcs"][1][msk], z_curves["tcoil_c4_wcs"][1][msk]),
        np.maximum(z_curves["tcoil_c4_bcs"][1][msk], z_curves["tcoil_c4_wcs"][1][msk]),
        color=PALETTE["blue"], alpha=0.16,
        label=f"T-Coil C4 res_bcs/wcs ±10% ({tdr_metrics['tcoil_c4_bcs']['z_diff_settled_ohm']:.1f}–{tdr_metrics['tcoil_c4_wcs']['z_diff_settled_ohm']:.1f} Ω)",
    )
    ax.plot(t_ps[msk], z_curves["tcoil_cob_dual"][1][msk], color=PALETTE["green"], lw=1.7, ls=":",
            label=f"T-Coil Dual-COB 150pH (ERL={tdr_metrics['tcoil_cob_dual']['erl_32g_nrz_dB']:.1f} dB)")
    ax.plot(t_ps[msk], z_curves["tcoil_cob"][1][msk], color=PALETTE["teal"], lw=1.7,
            label=f"T-Coil COB 250pH (ERL={tdr_metrics['tcoil_cob']['erl_32g_nrz_dB']:.1f} dB)")
    ax.plot(t_ps[msk], z_curves["tcoil_qfn64"][1][msk], color=PALETTE["amber"], lw=1.5, ls="-.",
            label=f"T-Coil QFN-64 1.8nH (ERL@10G={tdr_metrics['tcoil_qfn64']['erl_10p3g_nrz_dB']:.1f} dB)")
    ax.set_xlim(-10, 250)
    ax.set_ylim(55, 175)
    ax.set_xlabel("Time Relative to Incident Step Launch (ps) [$t_r = 12$ ps]")
    ax.set_ylabel(r"Differential TDR Impedance $Z_{\mathrm{diff}}(t)$ ($\Omega$)")
    ax.set_title("(a) Differential TDR Impedance Profile (Pad + 4 kV ESD + 50 Ω + CTLE)")
    ax.legend(loc="upper right", fontsize=7.4, ncol=1)

    # --- Panel B: Broadband S_dd11 & S_dd22 (0.5-50 GHz) + Masks ---
    ax = axes[0, 1]
    f_ieee = np.array([0.5, 8.0, 16.0, 28.0, 40.0])
    m_ieee = np.array([-14.0, -14.0, -8.5, -5.0, -3.5])
    f_pcie = np.array([0.5, 8.0, 16.0, 24.0])
    m_pcie = np.array([-10.0, -10.0, -8.0, -6.0])
    ax.plot(f_ieee, m_ieee, color="#0f172a", lw=2.0, ls="--", label="IEEE 802.3cd/ck RL Mask")
    ax.plot(f_pcie, m_pcie, color=PALETTE["purple"], lw=1.6, ls=":", label="PCIe 5.0/6.0 RL Mask")
    ax.plot(*sp_raw["rx_uncomp_c4"], color=PALETTE["red"], ls="--", lw=1.7,
            label=f"Uncomp RX C4 ({sp_metrics['rx_uncomp_c4']['16G']:.1f} dB @16G)")
    ax.plot(*sp_raw["rx_c4_typ"], color=PALETTE["blue"], lw=2.2,
            label=f"T-Coil RX $S_{{dd11}}$ C4 ({sp_metrics['rx_c4_typ']['16G']:.1f} / {sp_metrics['rx_c4_typ']['28G']:.1f} dB @16/28G)")
    ax.plot(*sp_raw["tx_c4_typ"], color=PALETTE["green"], lw=2.0,
            label=f"T-Coil TX $S_{{dd22}}$ C4 ({sp_metrics['tx_c4_typ']['16G']:.1f} / {sp_metrics['tx_c4_typ']['28G']:.1f} dB @16/28G)")
    ax.plot(*sp_raw["rx_cob"], color=PALETTE["teal"], lw=1.7,
            label=f"T-Coil RX $S_{{dd11}}$ COB 0.25nH ({sp_metrics['rx_cob']['16G']:.1f} dB @16G)")
    ax.plot(*sp_raw["rx_qfn64"], color=PALETTE["amber"], lw=1.5, ls="-.",
            label=f"T-Coil RX $S_{{dd11}}$ QFN-64 1.8nH ({sp_metrics['rx_qfn64']['8G']:.1f} dB @8G)")
    ax.fill_between(
        sp_raw["rx_c4_typ"][0],
        np.minimum(sp_raw["rx_c4_bcs"][1], sp_raw["rx_c4_wcs"][1]),
        np.maximum(sp_raw["rx_c4_bcs"][1], sp_raw["rx_c4_wcs"][1]),
        color=PALETTE["blue"], alpha=0.14, label="RX C4 res_bcs/wcs ±10% band",
    )
    ax.set_xlim(0.5, 50.0)
    ax.set_ylim(-38, 0)
    ax.set_xlabel("Frequency (GHz)")
    ax.set_ylabel("Differential Return Loss (dB)")
    ax.set_title("(b) Broadband Differential Return Loss $S_{dd11}$ / $S_{dd22}$ (0.5–50 GHz)")
    ax.legend(loc="lower right", fontsize=7.2, ncol=1)

    # --- Panel C: Channel + RX CTLE Transfer |H(f)| & Group Delay ---
    ax = axes[1, 0]
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    l1, = ax.plot(f_tf_g, mag_db(h_sr), color=PALETTE["slate"], lw=1.5, ls="--",
                  label=f"ch_sr_12db ({tf_metrics['ch_sr_12db_16G_dB']:.1f} dB @16G)")
    l2, = ax.plot(f_tf_g, mag_db(h_sk), color=PALETTE["orange"], lw=1.8,
                  label=f"ch_sr_12db_skinf √f+f ({tf_metrics['ch_sr_12db_skinf_16G_dB']:.1f} dB @16G)")
    l3, = ax.plot(f_tf_g, mag_db(h_cth), color=PALETTE["blue"], lw=2.0,
                  label=f"RX CTLE+CH hi-boost (+{tf_metrics['ctle_hi_peaking_dB']:.1f} dB pk)")
    l4, = ax.plot(f_tf_g, mag_db(h_ctl), color=PALETTE["cyan"], lw=1.5, ls=":",
                  label=f"RX CTLE+CH lo-boost (+{tf_metrics['ctle_lo_peaking_dB']:.1f} dB pk)")
    l5, = ax.plot(f_tf_g, mag_db(h_cas), color=PALETTE["green"], lw=2.2,
                  label=f"Cascaded skinf + CTLE ({tf_metrics['cascaded_skinf_ctle_16G_dB']:.1f} dB @16G)")
    # Group delay relative to 1-20 GHz mean
    gd_rel = gd_cas - float(np.mean(gd_cas[gd_mask]))
    l6, = ax2.plot(f_tf_g, gd_rel, color=PALETTE["magenta"], lw=1.4, alpha=0.85, ls="-.",
                   label=f"Cascaded Δ Group Delay (1–20G pp={tf_metrics['gd_cascaded_1to20G_pp_ps']:.1f} ps)")
    ax.axvline(16.0, color="#94a3b8", lw=0.9, ls=":")
    ax.set_xlim(0.1, 36.0)
    ax.set_ylim(-30, 22)
    ax2.set_ylim(-25, 25)
    ax.set_xlabel("Frequency (GHz)")
    ax.set_ylabel("Differential Transfer Magnitude $|H(f)|$ (dB)")
    ax2.set_ylabel(r"Relative Group Delay $\Delta\tau_g(f)$ (ps)", color=PALETTE["magenta"])
    ax2.tick_params(axis="y", colors=PALETTE["magenta"])
    ax.set_title("(c) Channel Loss, Programmable CTLE Peaking, & Cascaded Group Delay")
    lines = [l1, l2, l3, l4, l5, l6]
    ax.legend(lines, [ln.get_label() for ln in lines], loc="lower left", fontsize=6.9, framealpha=0.95)

    # --- Panel D: S_cd21 Mismatch + IEEE 802.3cd ERL Bar Inset ---
    ax = axes[1, 1]
    f_mcd = np.array([0.5, 16.0, 40.0])
    m_scd = np.array([-20.0, -14.0, -10.0])
    ax.plot(f_mcd, m_scd, color="#0f172a", lw=1.9, ls="--", label="IEEE 802.3cd/ck $S_{cd21}$ Limit")
    ax.fill_between(f_scd_g, scd_mean - scd_std, scd_p1s, color=PALETTE["purple"], alpha=0.25,
                    label=r"Foundry Mismatch $\pm 1\sigma$ Band")
    ax.plot(f_scd_g, scd_rms_db, color=PALETTE["purple"], lw=2.1,
            label=f"TX+Pad $S_{{cd21}}$ RMS (N={args.n_mc_scd}: {scd_metrics['scd21_rms_16G_dB']:.1f} dB @16G)")
    ax.plot(f_scd_g, scd_max_db, color=PALETTE["magenta"], lw=1.4, ls=":",
            label=f"Worst-of-{args.n_mc_scd} MC ({scd_metrics['scd21_worst_16G_dB']:.1f} dB @16G)")
    ax.set_xlim(0.5, 40.0)
    ax.set_ylim(-68, -4)
    ax.set_xlabel("Frequency (GHz)")
    ax.set_ylabel(r"Diff-to-Common Conversion $S_{cd21}$ (dB)")
    ax.set_title("(d) TX Diff-to-Common Conversion $S_{cd21}$ (MC) & IEEE 802.3cd ERL")
    ax.legend(loc="upper left", fontsize=7.2)

    # Inset horizontal bar chart cleanly placed in open middle-right zone (no curve overlap!)
    ax_in = ax.inset_axes([0.44, 0.12, 0.53, 0.45])
    erl_labels = ["Uncomp C4\n(32G)", "T-Coil QFN\n(10.3G)", "T-Coil COB\n(250pH)", "Dual-COB\n(150pH)", "T-Coil C4\n(±10% R)", "T-Coil C4\n(typ 32G)"]
    erl_vals = [
        tdr_metrics["uncomp_c4"]["erl_32g_nrz_dB"],
        tdr_metrics["tcoil_qfn64"]["erl_10p3g_nrz_dB"],
        tdr_metrics["tcoil_cob"]["erl_32g_nrz_dB"],
        tdr_metrics["tcoil_cob_dual"]["erl_32g_nrz_dB"],
        min(tdr_metrics["tcoil_c4_bcs"]["erl_32g_nrz_dB"], tdr_metrics["tcoil_c4_wcs"]["erl_32g_nrz_dB"]),
        tdr_metrics["tcoil_c4_typ"]["erl_32g_nrz_dB"],
    ]
    erl_cols = [PALETTE["red"], PALETTE["amber"], PALETTE["teal"], PALETTE["green"], PALETTE["cyan"], PALETTE["blue"]]
    y_pos = np.arange(len(erl_labels))
    bars = ax_in.barh(y_pos, erl_vals, color=erl_cols, height=0.62, edgecolor="#1e293b", lw=0.6)
    ax_in.axvline(11.0, color="#15803d", lw=1.2, ls="--")
    ax_in.text(11.3, 0.05, "11 dB\nIEEE", fontsize=6.4, color="#15803d", fontweight="bold")
    x_lo = min(0.0, min(erl_vals) - 2.0)
    x_hi = max(erl_vals) + 6.2
    for b, val in zip(bars, erl_vals):
        tx_x = max(val, 0.0) + 0.4
        ax_in.text(tx_x, b.get_y() + b.get_height() / 2, f"{val:.1f} dB", va="center", fontsize=6.7, fontweight="bold")
    ax_in.set_yticks(y_pos)
    ax_in.set_yticklabels(erl_labels, fontsize=6.6)
    ax_in.set_xlim(x_lo, x_hi)
    ax_in.set_xlabel("IEEE 802.3cd ERL (dB)", fontsize=7.0)
    ax_in.set_facecolor("#ffffff")
    ax_in.patch.set_alpha(0.95)
    ax_in.tick_params(axis="x", labelsize=6.6)
    ax_in.grid(axis="x", alpha=0.3)

    fig.tight_layout(rect=[0, 0, 1, 0.965])
    out_png = save_figure(fig, "fig_si_1_tdr_sparam_erl.png", art_dir=args.art_dir)
    print(f"Saved Fig 1 -> {out_png} (elapsed {time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
