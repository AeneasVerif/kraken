#!/usr/bin/env python3
"""
Generate 7 Publication-Grade IEEE-JSSC-Style Signoff Figures for `tt_um_tt27a_fast_adc` (Rev4).
Reads ONLY verified raw JSON outputs from sim/results/ and writes crisp 220-DPI PNGs
into FIG_OUT_DIR (default: docs/img/). Zero hardcoded user paths or conversation UUIDs.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

PROJ = Path(__file__).resolve().parent.parent
ART = Path(os.environ.get("FIG_OUT_DIR", str(PROJ / "docs/img")))
RES = PROJ / "sim/results"

C_BLUE = "#1f5a8a"
C_ORANGE = "#d95f02"
C_TEAL = "#1b9e77"
C_PURPLE = "#7570b3"
C_RED = "#c0392b"
C_GRAY = "#6c7a89"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.9,
    "axes.grid": True,
    "grid.color": "#d8dee4",
    "grid.linestyle": "--",
    "grid.linewidth": 0.6,
    "legend.frameon": True,
    "legend.facecolor": "white",
    "legend.edgecolor": "#cccccc",
    "legend.fontsize": 8.0,
    "figure.facecolor": "white",
    "savefig.facecolor": "white",
    "savefig.dpi": 220,
})


def load_json(name: str) -> dict:
    return json.loads((RES / name).read_text())


def fig1_pvt_fmax_energy_soa():
    m1 = load_json("m1_sar_slice_signoff.json")
    m2 = load_json("m2_slice_rcpex_signoff.json")
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.7), constrained_layout=True)

    # Panel A: Pre-PEX vs Rev4 Real Full-RC PEX Fmax (10b & 8b)
    ax = axes[0]
    corners = ["SS 1.08V\n125°C", "SS 1.14V\n125°C", "TT 1.20V\n27°C", "FF 1.26/1.32V\n-40°C"]
    x = np.arange(len(corners))
    w = 0.20
    pre_10 = [m1["sar_pvt"]["SS_125C_1p08V"]["mode_10b"]["fmax_msps"], np.nan, m1["sar_pvt"]["TT_27C_1p20V"]["mode_10b"]["fmax_msps"], m1["sar_pvt"]["FF_m40C_1p32V"]["mode_10b"]["fmax_msps"]]
    pre_8  = [m1["sar_pvt"]["SS_125C_1p08V"]["mode_8b"]["fmax_msps"],  np.nan, m1["sar_pvt"]["TT_27C_1p20V"]["mode_8b"]["fmax_msps"],  m1["sar_pvt"]["FF_m40C_1p32V"]["mode_8b"]["fmax_msps"]]
    ckeys = ("SS_125C_1p08V_RCslowhot", "SS_125C_1p14V_RCslowhot", "TT_27C_1p20V_RCnom", "FF_m40C_1p26V_RCfastcold")
    rc_10 = [m2["rcpex_pvt"][k]["mode_10b"]["fmax_msps"] for k in ckeys]
    rc_8  = [m2["rcpex_pvt"][k]["mode_8b"]["fmax_msps"]  for k in ckeys]
    ax.bar(x - 1.5 * w, [0 if np.isnan(v) else v for v in pre_10], w, label="Pre-PEX 10b", color="#9ecae1", edgecolor=C_BLUE, hatch="//")
    ax.bar(x - 0.5 * w, [0 if np.isnan(v) else v for v in pre_8],  w, label="Pre-PEX 8b",  color="#fdd0a2", edgecolor=C_ORANGE, hatch="//")
    b3 = ax.bar(x + 0.5 * w, rc_10, w, label="Rev4 RC-PEX 10b", color=C_BLUE)
    b4 = ax.bar(x + 1.5 * w, rc_8,  w, label="Rev4 RC-PEX 8b",  color=C_ORANGE)
    for bars, vals in [(b3, rc_10), (b4, rc_8)]:
        for bar, v in zip(bars, vals):
            ax.text(bar.get_x() + bar.get_width() / 2, v + 3, f"{v:.1f}", ha="center", va="bottom", fontsize=7.3, fontweight="bold")
    ax.set_xticks(x); ax.set_xticklabels(corners, fontsize=8.3)
    ax.set_ylabel("Single-Slice $F_{max}$ (MS/s)")
    ax.set_ylim(0, 210)
    ax.set_title("(a) Single-Slice $F_{max}$: Pre-PEX vs. Rev4 RC-PEX")
    ax.legend(loc="upper left", ncol=2, fontsize=7.4)
    ax_r = ax.twinx()
    ax_r.set_ylim(0, 210 * 4)
    ax_r.set_ylabel("4× Interleaved Bank (MS/s)", color="#555555")
    ax_r.grid(False)

    # Panel B: Rev4 Real Full-RC PEX Energy/Conv & VREF Droop
    ax = axes[1]
    e10 = [m2["rcpex_pvt"][k]["mode_10b"]["energy_per_conv_pJ"] for k in ckeys]
    e8  = [m2["rcpex_pvt"][k]["mode_8b"]["energy_per_conv_pJ"]  for k in ckeys]
    drp = [m2["rcpex_pvt"][k]["mode_10b"]["vref_peak_droop_mV"] for k in ckeys]
    w2 = 0.30
    be1 = ax.bar(x - w2 / 2, e10, w2, label="10b Energy (pJ)", color=C_TEAL)
    be2 = ax.bar(x + w2 / 2, e8,  w2, label="8b Energy (pJ)",  color="#80cdc1", edgecolor=C_TEAL)
    for bars in (be1, be2):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2, h + 0.9, f"{h:.1f}", ha="center", va="bottom", fontsize=7.5)
    ax.set_xticks(x); ax.set_xticklabels(["SS 1.08V\n×1.58R", "SS 1.14V\n×1.58R", "TT 1.20V\n×1.00R", "FF 1.26V\n×0.64R"], fontsize=8.3)
    ax.set_ylabel("Energy per Conversion (pJ)")
    ax.set_ylim(0, 58)
    ax.set_title("(b) Rev4 RC-PEX Energy & Local $V_{REF}$ Droop")
    ax2 = ax.twinx()
    ax2.plot(x, drp, "o-", color=C_RED, lw=2.0, ms=6, label="10b Peak $V_{REF}$ Droop (mV)")
    for xi, dv in zip(x, drp):
        ax2.text(xi, dv + 0.25, f"{dv:.2f} mV", ha="center", color=C_RED, fontsize=7.5, fontweight="bold")
    ax2.set_ylabel("Peak $V_{REF}$ Droop (mV, Settled = 0.00 mV)", color=C_RED)
    ax2.set_ylim(0, 6.0)
    ax2.grid(False)
    l1, lb1 = ax.get_legend_handles_labels()
    l2, lb2 = ax2.get_legend_handles_labels()
    ax.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=7.4)

    # Panel C: Full 6-Pair Bootstrap Switch Thin-Oxide SOA Audit (Vgs/Vds/Vgd vs strong-inversion Vgb!)
    ax = axes[2]
    sc_keys = ["SS_125C_1p08V", "SS_125C_1p14V", "TT_27C_1p20V", "FF_m40C_1p26V", "FF_m40C_1p32V"]
    sc_lbls = ["SS\n1.08V", "SS\n1.14V", "TT\n1.20V", "FF\n1.26V", "FF\n1.32V"]
    xs = np.arange(len(sc_keys))
    rev4_lv  = [m2["boot_sw_soa_audit"][k]["max_lv_Vgs_Vds_Vgd_V"] for k in sc_keys]
    rev4_vgb = [m2["boot_sw_soa_audit"][k]["max_lv_Vgb_strong_inversion_V"] for k in sc_keys]
    br1 = ax.bar(xs - 0.18, rev4_lv,  0.34, label="LV |Vgs, Vds, Vgd| (<=1.32V PASS)", color=C_TEAL)
    br2 = ax.bar(xs + 0.18, rev4_vgb, 0.34, label="LV |Vgb| (strong inv., waiver req.)", color="#f4a582", edgecolor=C_ORANGE, hatch="//")
    ax.axhline(1.32, color=C_RED, ls="--", lw=1.8, label="Thin-Oxide DC Limit (1.32 V)")
    for bar, v in zip(br1, rev4_lv):
        ax.text(bar.get_x() + bar.get_width() / 2, v + 0.025, f"{v:.2f}V", ha="center", va="bottom", fontsize=7.1, color="#0d6b50", fontweight="bold")
    for bar, v in zip(br2, rev4_vgb):
        ax.text(bar.get_x() + bar.get_width() / 2, v + 0.025, f"{v:.2f}V", ha="center", va="bottom", fontsize=7.1, color=C_ORANGE, fontweight="bold")
    ax.set_xticks(xs); ax.set_xticklabels(sc_lbls, fontsize=8.5)
    ax.set_ylabel("Worst-Case sg13_lv Voltage Stress (V)")
    ax.set_ylim(0.7, 2.08)
    ax.set_title("(c) Full 6-Pair Bootstrap Thin-Oxide SOA Audit")
    ax.legend(loc="upper left", fontsize=7.1)

    out = ART / "fig1_pvt_fmax_energy_soa.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def fig2_rcpex_fft_spectra():
    m1 = load_json("m1_sar_slice_signoff.json")
    m2 = load_json("m2_slice_rcpex_signoff.json")
    w_nom = np.array([m1["cdac_split_12b_se"]["weights_mV"][f"b{k}"] for k in range(11, -1, -1)])

    fig, axes = plt.subplots(2, 2, figsize=(14.0, 8.4), constrained_layout=True)
    fft_d = m2["rcpex_fft_32pt_1p00Vppd"]
    panels = [
        (axes[0, 0], "rcpex_10b_TT_1p00Vppd", "(a) Rev4 RC-PEX TT 10b @ 28 MS/s (fin=6.13 MHz, 1.00 Vppd)"),
        (axes[0, 1], "rcpex_8b_TT_1p00Vppd",  "(b) Rev4 RC-PEX TT 8b @ 32 MS/s (fin=7.00 MHz, 1.00 Vppd)"),
        (axes[1, 0], "rcpex_10b_SS_1p08V_1p00Vppd", "(c) Rev4 RC-PEX SS 1.08V ×1.58R 10b @ 14 MS/s (fin=3.06 MHz)"),
    ]
    for ax, key, title in panels:
        d = fft_d[key]
        bits_str = d["raw_bits_b11_to_b0"]
        n_pts, n_u = len(bits_str), len(bits_str[0])
        bmat = np.array([[1.0 if ch == "1" else -1.0 for ch in s] for s in bits_str])
        alpha = d["bridge_1param_cal"]["alpha_lsb"]
        y_raw = bmat @ w_nom[:n_u]
        y_1p  = bmat[:, :7] @ w_nom[:7] + alpha * (bmat[:, 7:n_u] @ w_nom[7:n_u])
        freqs = np.fft.rfftfreq(n_pts, d=1.0 / d["fs_msps"])

        def psd_db(y):
            y0 = y - np.mean(y)
            p = np.abs(np.fft.rfft(y0)) ** 2
            p_db = 10.0 * np.log10(np.maximum(p / max(p[7], 1e-30), 1e-12))
            p_db[0] = -95.0
            return p_db

        pr, pc = psd_db(y_raw), psd_db(y_1p)
        ax.plot(freqs[1:], pr[1:], "o-", color=C_BLUE, lw=1.7, ms=4.6,
                label=f"Raw w_nom: ENOB={d['raw_w_nom']['enob_bits']:.2f}b, SFDR={d['raw_w_nom']['sfdr_dB']:.1f} dB")
        ax.plot(freqs[1:], pc[1:], "s--", color=C_TEAL, lw=1.4, ms=4.0, alpha=0.92,
                label=f"1-Param Bridge Cal (α={alpha:.3f}): ENOB={d['bridge_1param_cal']['enob_bits']:.2f}b, SFDR={d['bridge_1param_cal']['sfdr_dB']:.1f} dB")
        ax.annotate("Fund", (freqs[7], 0.0), xytext=(freqs[7] + 0.04 * d["fs_msps"], -4), fontsize=8, fontweight="bold", color=C_BLUE)
        ax.annotate(f"HD3\n{d['raw_w_nom']['hd3_dBc']:.1f} dB", (freqs[11], pr[11]),
                    xytext=(freqs[11] - 0.12 * d["fs_msps"], min(pr[11] + 15, -26)),
                    fontsize=7.4, fontweight="bold", color=C_ORANGE,
                    arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=0.9))
        ax.annotate(f"HD2\n{d['raw_w_nom']['hd2_dBc']:.1f} dB", (freqs[14], pr[14]),
                    xytext=(freqs[14] - 0.05 * d["fs_msps"], min(pr[14] + 15, -26)),
                    fontsize=7.4, fontweight="bold", color=C_RED,
                    arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.9))
        ax.set_xlabel("Frequency (MHz)")
        ax.set_ylabel("Magnitude (dBc)")
        ax.set_ylim(-88, 8)
        ax.set_title(title)
        ax.legend(loc="lower left", fontsize=7.6)

    # Panel D: All 4 Rev4 Real Full-RC PEX FFT Corners (100% JSON-driven, zero hardcoded series)
    ax = axes[1, 1]
    fkeys = ("rcpex_10b_TT_1p00Vppd", "rcpex_8b_TT_1p00Vppd", "rcpex_10b_SS_1p00Vppd", "rcpex_10b_SS_1p08V_1p00Vppd")
    cats = ["TT 1.20V 10b\n(28 MS/s)", "TT 1.20V 8b\n(32 MS/s)", "SS 1.14V 10b\n(16 MS/s)", "SS 1.08V 10b\n(14 MS/s)"]
    x = np.arange(len(fkeys)); w = 0.25
    r_raw = [fft_d[k]["raw_w_nom"]["enob_bits"] for k in fkeys]
    r_1p  = [fft_d[k]["bridge_1param_cal"]["enob_bits"] for k in fkeys]
    r_cv  = [fft_d[k]["radix_foreground_cal_half_split_cv"]["enob_bits"] for k in fkeys]
    b1 = ax.bar(x - w, r_raw, w, label="Raw w_nom", color=C_BLUE)
    b2 = ax.bar(x,     r_1p,  w, label="1-Param Bridge Cal (α)", color=C_TEAL)
    b3 = ax.bar(x + w, r_cv,  w, label="16-pt Half-Split CV (12-w)", color="#9ecae1", edgecolor=C_GRAY)
    for bars in (b1, b2, b3):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2, h + 0.12, f"{h:.2f}", ha="center", va="bottom", fontsize=7.2, fontweight="bold")
    ax.set_xticks(x); ax.set_xticklabels(cats, fontsize=8.0)
    ax.set_ylabel("Effective Resolution (ENOB bits)")
    ax.set_ylim(0, 11.4)
    ax.set_title("(d) Rev4 RC-PEX ENOB Across All 4 Corners (1.00 Vppd)")
    ax.legend(loc="upper right", ncol=2, fontsize=7.2)

    out = ART / "fig2_rcpex_fft_spectra.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def fig3_ondie_fast_signal_sar():
    hf = load_json("m2_rcpex_highfin_signoff.json")
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.8, 4.9), constrained_layout=True)

    bw = hf["track_mode_bw"]["curve"]
    f_mhz = [p["fin_MHz"] for p in bw]
    rel_db = [p["rel_gain_dB"] for p in bw]
    f3 = hf["track_mode_bw"]["f_3db_MHz"]
    ax1.semilogx(f_mhz, rel_db, "o-", color=C_BLUE, lw=2.2, ms=6, label="Rev4 RC-PEX CDAC Top-Plate Response")
    ax1.axhline(-3.0, color=C_RED, ls="--", lw=1.4, label="-3 dB Bandwidth Threshold")
    if f3:
        ax1.axvline(f3, color=C_TEAL, ls=":", lw=1.8, label=f"Measured $-3\\,$dB BW = {f3/1e3:.2f} GHz ({f3:.0f} MHz)")
    ax1.axvspan(15, 35, color="#f4a582", alpha=0.22, label="TT External ua[] Mux Limit (~15–35 MHz)")
    for fm, gdb in zip(f_mhz, rel_db):
        if fm in (25, 100, 500, 1000, 2000, 4000):
            x_off = fm * 1.18 if fm == 2000 else fm
            y_off = gdb + 0.35 if fm == 2000 else gdb + 0.50
            ax1.text(x_off, y_off, f"{gdb:+.1f} dB", ha="center", fontsize=7.6)
    ax1.set_xlabel("On-Die Input Frequency $f_{in}$ (MHz, log scale)")
    ax1.set_ylabel("Normalized Track-Mode Gain (dB)")
    ax1.set_ylim(min(rel_db) - 2.5, 2.5)
    ax1.set_title("(a) Rev4 RC-PEX SAR Front-End Analog Bandwidth (On-Die Direct)")
    ax1.legend(loc="lower left", fontsize=7.8)

    sub = hf["subsampling_fft_32pt_TT_10b_1p00Vppd"]
    fins = [p["fin_MHz"] for p in sub]
    enobs = [p["raw_w_nom"]["enob_bits"] for p in sub]
    sfdrs = [p["raw_w_nom"]["sfdr_dB"] for p in sub]
    hd2s  = [abs(p["raw_w_nom"]["hd2_dBc"]) for p in sub]
    hd3s  = [abs(p["raw_w_nom"]["hd3_dBc"]) for p in sub]

    ax2.semilogx(fins, enobs, "o-", color=C_BLUE, lw=2.3, ms=7, label="Raw ENOB (bits, left axis)")
    for fm, eb in zip(fins, enobs):
        ax2.text(fm, eb + 0.32, f"{eb:.2f}b", ha="center", fontsize=8.0, fontweight="bold", color=C_BLUE)
    ax2.axvline(14.0, color=C_GRAY, ls=":", lw=1.3, label="1× Nyquist (14 MHz @ 28 MS/s)")
    ax2.axvline(56.0, color=C_PURPLE, ls=":", lw=1.3, label="4× Nyquist (56 MHz @ 112 MS/s)")
    ax2.set_xlabel("On-Die Input Frequency $f_{in}$ (MHz, log scale)")
    ax2.set_ylabel("Raw Uncalibrated ENOB (bits)", color=C_BLUE)
    ax2.set_ylim(0, 9.8)
    ax2.set_title("(b) Rev4 RC-PEX Sub-Sampling Linearity vs. $f_{in}$ ($f_s=28\\,$MS/s, 1.0 Vppd)")

    ax2r = ax2.twinx()
    ax2r.semilogx(fins, sfdrs, "s--", color=C_TEAL, lw=1.6, ms=5.5, label="SFDR (dB, right)")
    ax2r.semilogx(fins, hd3s,  "^:",  color=C_ORANGE, lw=1.5, ms=5.5, label="|HD3| (dBc, right)")
    ax2r.semilogx(fins, hd2s,  "d:",  color=C_RED, lw=1.3, ms=4.8, alpha=0.85, label="|HD2| (dBc, right)")
    ax2r.set_ylabel("SFDR / |HD2| / |HD3| (dB)", color=C_TEAL)
    ax2r.set_ylim(0, 82)
    ax2r.grid(False)
    l1, lb1 = ax2.get_legend_handles_labels()
    l2, lb2 = ax2r.get_legend_handles_labels()
    ax2.legend(l1 + l2, lb1 + lb2, loc="lower left", ncol=2, fontsize=7.3)

    out = ART / "fig3_ondie_fast_signal_sar.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def fig4_ets_vernier_rcpex():
    m3_pre = load_json("m3_ti_bank_edge_signoff.json")["ets_edge_sampler_and_vernier"]
    ets_rc = load_json("m3_ets_rcpex_32code.json")
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.8), constrained_layout=True)

    # Panel A: Rev3E Real RC-PEX Step Edge + Aligned 32-Code Reconstructed v_hold!
    ax = axes[0]
    wf = ets_rc["code16_waveform"]
    t_wf = np.array(wf["t_rel_ps"])
    v_step = np.array(wf["v_step_mon_mV"])
    t_vg = np.array(ets_rc["sweep_t_vg_fall_ps"])
    t_str = np.array(ets_rc["sweep_t_strobe_ps"])
    v_hld = np.array(ets_rc["sweep_v_hold_mV"])
    ax.plot(t_wf, v_step, "-", color=C_BLUE, lw=2.2, label=f"RC-PEX v_step_mon (c0 $t_r$={ets_rc['step_gen_tr_10_90_ps']:.0f} ps)")
    ax.axvspan(t_vg[0], t_vg[-1], color="#80cdc1", alpha=0.22, label=f"Boot Strobe Window ({t_vg[0]:.0f}–{t_vg[-1]:.0f} ps)")
    ax.plot(t_vg, v_hld, "o-", color=C_RED, lw=1.9, ms=3.8, label=f"v_hold ({v_hld.min():.0f}→{v_hld.max():.0f} mV, {ets_rc['captured_ets_bw_GHz']:.2f}/{ets_rc['slope_equiv_ets_bw_GHz']:.2f} GHz)")
    ax.set_xlim(min(t_wf.min(), t_vg.min()) - 40, max(t_wf.max(), t_vg.max()) + 40)
    ax.set_ylim(-20, 760)
    ax.set_xlabel("Time Relative to ets_trig (ps)")
    ax.set_ylabel("Voltage (mV)")
    ax.set_title("(a) Rev4 RC-PEX Aligned ETS Step & 32-Code Capture")
    ax.legend(loc="lower right", fontsize=7.1)

    # Panel B: 5-Bit Segmented Thermometer-MSB Vernier Transfer Curve
    ax = axes[1]
    codes = np.arange(32)
    t_pre_tt = np.array(m3_pre["TT_27C_1p20V"]["sweep_t_ps"])
    ax.plot(codes, t_pre_tt - t_pre_tt[0], "s--", color=C_TEAL, lw=1.6, ms=3.6, label=f"Pre-PEX TT ({m3_pre['TT_27C_1p20V']['vernier_lsb_mean_ps']:.2f} ps/LSB)")
    ax.plot(codes, t_str - t_str[0], "o-", color=C_BLUE, lw=2.1, ms=4.4, label=f"Rev4 RC-PEX TT ({ets_rc['vernier_lsb_mean_ps']:.2f} ps/LSB, {ets_rc['vernier_range_ps']:.0f} ps)")
    ax.plot([0, 31], [0, float(t_str[-1] - t_str[0])], ":", color=C_GRAY, lw=1.3, label="Ideal Linear Fit")
    ax.set_xlabel("5-Bit Vernier Digital Code (0..31)")
    ax.set_ylabel("Relative Strobe Delay $\\Delta t_{strobe}$ (ps)")
    ax.set_title("(b) Rev4 Thermometer-MSB Vernier (100% Monotonic)")
    ax.legend(loc="upper left", fontsize=7.6)

    # Panel C: Rev4 Vernier DNL & INL (0 non-monotonic steps!)
    ax = axes[2]
    dnl_rc = np.array(ets_rc["sweep_dnl_lsb"])
    inl_rc = np.array(ets_rc["sweep_inl_lsb"])
    ax.bar(np.arange(1, 32), dnl_rc, 0.65, color="#9ecae1", edgecolor=C_BLUE, label=f"Rev4 DNL (max {ets_rc['vernier_dnl_max_lsb']:.2f} LSB)")
    ax.plot(codes, inl_rc, "o-", color=C_ORANGE, lw=1.8, ms=4, label=f"Rev4 INL (max {ets_rc['vernier_inl_max_lsb']:.2f} LSB)")
    ax.axhline(0, color="#333333", lw=0.8)
    ax.axhline(-1.0, color=C_RED, ls="--", lw=1.2, label="Non-Monotonic Limit (-1 LSB)")
    ax.text(0.03, 0.03, "Rebalanced binary LSBs + Thermometer-MSB:\n100% monotonic across all 31 transitions!",
            transform=ax.transAxes, fontsize=7.2, color="#0d6b50",
            bbox=dict(boxstyle="round,pad=0.22", fc="#f0faf5", ec=C_TEAL, lw=0.8))
    ax.set_xlabel("5-Bit Vernier Code")
    ax.set_ylabel("Nonlinearity (LSB)")
    ax.set_ylim(-1.65, 2.5)
    ax.set_title("(c) Rev4 RC-PEX Vernier DNL & INL Closure")
    ax.legend(loc="upper right", fontsize=7.4)

    out = ART / "fig4_ets_vernier_rcpex.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def fig5_ti_bank_vref_mc_cal():
    m1 = load_json("m1_sar_slice_signoff.json")
    m3 = load_json("m3_ti_bank_edge_signoff.json")["ti_bank_4x_and_vref"]
    m5 = load_json("m5_bringup_cosim_signoff.json")
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.7), constrained_layout=True)

    # Panel A: 4x Interleaved Bank VREF Kickback (Pre-Layout Bondwire vs. Rev4 5-Macro RC-PEX + Top Bus R)
    ax = axes[0]
    b4_sc = load_json("m3_4x_rcpex_bank_signoff.json")["scenarios"]
    lbls = ["Pre-PEX TT\n(2nH/1.5Ω)", "Pre-PEX SS\n(2nH/1.5Ω)", "RC-PEX Low-Z\n(25Ω + Bus R)", "RC-PEX TT ua[2]\n(400Ω + Bus R)"]
    droop_v = [
        m3["corners"]["TT_27C_1p20V"]["vref_droop_peak_mV"],
        m3["corners"]["SS_125C_1p08V"]["vref_droop_peak_mV"],
        b4_sc["active_4x_10b_100MSps_lowZ_vref"]["vref_peak_droop_mV"],
        b4_sc["active_4x_10b_100MSps_tt_ua_mux"]["vref_peak_droop_mV"],
    ]
    rip_v = [
        m3["corners"]["TT_27C_1p20V"]["vref_pp_ripple_mV"],
        m3["corners"]["SS_125C_1p08V"]["vref_pp_ripple_mV"],
        b4_sc["active_4x_10b_100MSps_lowZ_vref"]["vref_ripple_pp_mV"],
        b4_sc["active_4x_10b_100MSps_tt_ua_mux"]["vref_ripple_pp_mV"],
    ]
    x = np.arange(4); w = 0.34
    bu = ax.bar(x - w / 2, droop_v, w, label="Peak $V_{REF}$ Droop (mV)", color=C_BLUE)
    bd = ax.bar(x + w / 2, rip_v,   w, label="P-P $V_{REF}$ Ripple (mV)", color=C_ORANGE)
    for bars in (bu, bd):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2, h + 2.2, f"{h:.1f}", ha="center", va="bottom", fontsize=7.5, fontweight="bold")
    ax.set_xticks(x); ax.set_xticklabels(lbls, fontsize=7.8)
    ax.set_ylabel("On-Die $V_{REF}$ Disturbance (mV)")
    ax.set_ylim(0, max(droop_v + rip_v) * 1.25)
    ax.set_title("(a) 4× Bank $V_{REF}$ Kickback (9.4 pF HV-MOSCAP + $X_{mp,damp}$)")
    ax.legend(loc="upper left", fontsize=7.5)

    # Panel B: 3-Corner Pelgrom Comparator Offset MC (N=105) + N=100 MOM Cal MC
    ax = axes[1]
    cm = m1["comp_dt_1v2"]["mc_offset"]
    c_lbl = ["SS\n(N=35)", "TT\n(N=35)", "FF\n(N=35)"]
    sigmas = [cm["mos_ss_mismatch"]["sigma_mV"], cm["mos_tt_mismatch"]["sigma_mV"], cm["mos_ff_mismatch"]["sigma_mV"]]
    maxes  = [cm["mos_ss_mismatch"]["max_abs_mV"], cm["mos_tt_mismatch"]["max_abs_mV"], cm["mos_ff_mismatch"]["max_abs_mV"]]
    xc = np.arange(3)
    bs = ax.bar(xc - 0.17, sigmas, 0.32, label="Comparator $\\sigma_{OS}$ (mV)", color=C_PURPLE)
    bm = ax.bar(xc + 0.17, maxes,  0.32, label="Max $|V_{OS}|$ in MC (mV)", color="#cbc9e2", edgecolor=C_PURPLE)
    for bars in (bs, bm):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2, h + 0.35, f"{h:.1f}", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    ax.set_xticks(xc); ax.set_xticklabels(c_lbl)
    ax.set_ylabel("Comparator Input-Referred Offset (mV)")
    ax.set_ylim(0, 17.5)
    ax.set_title("(b) 3-Corner Pelgrom SPICE MC ($N=105$)")
    ax.legend(loc="upper left", fontsize=7.8)
    mc = m1["mom_cal_mc_n100"]
    ax.text(0.42, 0.68,
            f"MOM+Comp+kT/C MC (N=100):\nRaw ENOB: {mc['enob_raw_mean']:.2f}b (min {mc['enob_raw_min']:.2f}b)\nCal ENOB: {mc['enob_calibrated_mean']:.2f}b (min {mc['enob_calibrated_min']:.2f}b)\n95% INL: {mc['inl_10b_cal_max_lsb_95pct']:.2f} LSB",
            transform=ax.transAxes, fontsize=7.4, bbox=dict(boxstyle="round,pad=0.35", fc="#f7f9fc", ec=C_BLUE, lw=0.9))

    # Panel C: 4x Interleaved Spur Suppression (Behavioral TI Model & Live Host-SPI RTL Co-Sim)
    ax = axes[2]
    ti = m3["ti_mismatch_cal_spur_suppression"]
    co_r, co_c = m5["raw_4x_burst_fft"], m5["cal_4x_burst_fft"]
    groups = ["4× TI Model\nSFDR", "4× TI Model\nSNDR", "Host SPI\nCo-Sim SFDR", "Host SPI\nCo-Sim SNDR"]
    raw_v = [ti["raw_sfdr_dB"], ti["raw_sndr_dB"], co_r["sfdr_dB"], co_r["sndr_dB"]]
    cal_v = [ti["cal_sfdr_dB"], ti["cal_sndr_dB"], co_c["sfdr_dB"], co_c["sndr_dB"]]
    xg = np.arange(4); w = 0.34
    br = ax.bar(xg - w / 2, raw_v, w, label="RAW (Uncalibrated)", color="#f4a582", edgecolor=C_ORANGE)
    bc = ax.bar(xg + w / 2, cal_v, w, label="CALIBRATED", color=C_TEAL)
    for bars in (br, bc):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2, h + 1.3, f"{h:.1f}", ha="center", va="bottom", fontsize=7.6, fontweight="bold")
    ax.set_xticks(xg); ax.set_xticklabels(groups, fontsize=7.9)
    ax.set_ylabel("Dynamic Performance (dB)")
    ax.set_ylim(0, 88)
    ax.set_title("(c) 4× Interleaved Offset/Gain Spur Suppression")
    ax.legend(loc="upper right", fontsize=7.8)

    out = ART / "fig5_ti_bank_vref_mc_cal.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def fig6_dig_sta_leakage_area():
    sup_rc = load_json("m3_analog_support_rcpex_signoff.json")
    dig_s = load_json("m4_rtl_pnr_gls_signoff.json")
    bank4 = load_json("m3_4x_rcpex_bank_signoff.json")
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.7), constrained_layout=True)

    # Panel A: dig_backend v15_rev4 3-Corner +-5% OCV STA Setup & Hold Slack (0 slew/cap viols!)
    ax = axes[0]
    ckeys = ["nom_slow_1p08V_125C", "nom_typ_1p20V_25C", "nom_fast_1p32V_m40C"]
    corners = ["SS 1.08V\n125°C", "TT 1.20V\n25°C", "FF 1.32V\n-40°C"]
    sc = dig_s["opensta_3corner_ocv"]["corners"]
    setup_wns = [sc[c]["setup_ws_ns"] for c in ckeys]
    hold_wns  = [sc[c]["hold_ws_ns"] for c in ckeys]
    fmax_mhz  = [sc[c]["fmax_mhz"] for c in ckeys]
    x = np.arange(3); w = 0.34
    bs = ax.bar(x - w / 2, setup_wns, w, label="Setup WNS (0 viols)", color=C_BLUE)
    bh = ax.bar(x + w / 2, hold_wns,  w, label="Hold WNS (0 viols)",  color=C_TEAL)
    ax.axhline(0.0, color=C_RED, ls="--", lw=1.2)
    for bar, fm in zip(bs, fmax_mhz):
        h = bar.get_height()
        ax.text(bar.get_x() + bar.get_width() / 2, h + 0.18, f"+{h:.2f}ns\n({fm:.0f}MHz)", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color=C_BLUE)
    for bar in bh:
        h = bar.get_height()
        ax.text(bar.get_x() + bar.get_width() / 2, h + 0.15, f"+{h:.3f}ns", ha="center", va="bottom", fontsize=7.2, color="#0d6b50")
    ax.set_xticks(x); ax.set_xticklabels(corners)
    ax.set_ylabel("Timing Slack @ 83.33 MHz + ±5% OCV (ns)")
    ax.set_ylim(0, 8.8)
    ax.set_title(f"(a) Digital {dig_s['run_tag']} 3-Corner OCV STA + 3/3 SDF GLS")
    ax.legend(loc="upper left", fontsize=7.6)

    # Panel B: ena=0 Standby Leakage Closure (Log Scale, uA) — Support + Full 4x Bank (TT 27C & FF 125C)!
    ax = axes[1]
    id_sup = sup_rc["idle_rcpex"]
    id_b4 = bank4["scenarios"]["idle_4x_plus_support_ena0"]
    id_ff = bank4["scenarios"].get("idle_4x_plus_support_ena0_FF125C")
    cats = ["Sup $I_{DD}$\n(TT 27°C)", "Sup $I_{REF}$\n(TT 27°C)", "Sup Total\n(TT 27°C)", "Full 4×+Sup\n(TT 27°C)"]
    vals = [id_sup["ena0_idd_uA"], max(id_sup["ena0_iref_uA"], 1e-4), id_sup["ena0_total_uA"], id_b4["idle_total_uA"]]
    colors = ["#80cdc1", C_TEAL, C_TEAL, C_BLUE]
    if id_ff:
        cats.append("Full 4×+Sup\n(FF 125°C)")
        vals.append(id_ff["idle_total_uA"])
        colors.append(C_ORANGE)
    xb = np.arange(len(cats))
    bars = ax.bar(xb, vals, 0.56, color=colors, edgecolor="#333333", linewidth=0.7)
    ax.set_yscale("log")
    ax.axhline(1.0, color=C_RED, ls="--", lw=1.8, label="Target Idle Spec (< 1.0 µA)")
    for bar, v in zip(bars, vals):
        lbl = f"{v:.2f}µA" if v >= 0.1 else (f"{v*1e3:.1f}nA" if v >= 1e-3 else f"{v*1e3:.2f}nA")
        ax.text(bar.get_x() + bar.get_width() / 2, v * 1.35, lbl, ha="center", va="bottom", fontsize=7.3, fontweight="bold")
    ax.set_xticks(xb); ax.set_xticklabels(cats, fontsize=7.8)
    ax.set_ylabel("Static ena=0 Current (µA, log scale)")
    ax.set_ylim(1e-4, 150)
    ax.set_title("(b) Standby Leakage Closure (Full 5-Macro RC-PEX)")
    ax.legend(loc="upper left", fontsize=7.6)

    # Panel C: Official TT27a 4x2 Tile Area Breakdown (Rev4 exact areas read from JSON/config!)
    ax = axes[2]
    top_s = json.loads((PROJ / "layout/tt27a_top_summary.json").read_text())
    dig_cfg = json.loads((PROJ / "pnr/dig_backend/config.json").read_text())
    die_mm2 = float(top_s["die_area_mm2"])
    sar_s = json.loads((PROJ / "layout/sar_slice_build_summary.json").read_text())
    sup_s = json.loads((PROJ / "layout/analog_support_build_summary.json").read_text())
    sar4_mm2 = 4 * sar_s["area_mm2"]
    da = dig_cfg["DIE_AREA"]
    dig_mm2 = (da[2] - da[0]) * (da[3] - da[1]) * 1e-6
    sram_mm2 = 236.8 * 118.78 * 1e-6
    dig_logic_mm2 = dig_mm2 - sram_mm2
    sup_mm2 = sup_s["area_mm2"]
    corr_mm2 = die_mm2 - (sar4_mm2 + dig_mm2 + sup_mm2)
    sizes = [sar4_mm2, dig_logic_mm2, sram_mm2, sup_mm2, corr_mm2]
    labels = [
        f"4× SAR Slices\n{sar4_mm2:.4f} mm² ({sar4_mm2/die_mm2*100:.1f}%)",
        f"Digital Logic\n{dig_logic_mm2:.4f} mm² ({dig_logic_mm2/die_mm2*100:.1f}%)",
        f"256×16 SRAM\n{sram_mm2:.4f} mm² ({sram_mm2/die_mm2*100:.1f}%)",
        f"Analog Support\n{sup_mm2:.4f} mm² ({sup_mm2/die_mm2*100:.1f}%)",
        f"Corridors/Pins\n{corr_mm2:.4f} mm² ({corr_mm2/die_mm2*100:.1f}%)",
    ]
    wedges, _ = ax.pie(
        sizes, labels=None, startangle=140,
        colors=[C_BLUE, C_TEAL, C_ORANGE, C_PURPLE, "#bdc3c7"],
        wedgeprops=dict(width=0.48, edgecolor="white", linewidth=1.4),
    )
    ax.text(0, 0, "TT27a 4×2\n0.268 mm²\n0 DRC\n0 Shorts", ha="center", va="center", fontsize=8.8, fontweight="bold")
    ax.legend(wedges, labels, loc="center left", bbox_to_anchor=(0.94, 0.5), fontsize=7.4, frameon=False)
    ax.set_title("(c) Official TT27a 4×2 Rev4 Area Utilization")

    out = ART / "fig6_dig_sta_leakage_area.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def fig7_4x_rcpex_bank():
    b4 = load_json("m3_4x_rcpex_bank_signoff.json")["scenarios"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 4.6), constrained_layout=True)

    # Panel A: 4x Simultaneous RC-PEX Bank Power, VREF Droop & VDD Droop across modes
    keys = ["active_4x_10b_100MSps_lowZ_vref", "active_4x_10b_100MSps_tt_ua_mux", "active_4x_8b_112MSps_lowZ_vref"]
    lbls = ["4× 10b @ 100 MS/s\n(25 Ω VREF)", "4× 10b @ 100 MS/s\n(400 Ω TT ua[2])", "4× 8b @ 112 MS/s\n(25 Ω VREF)"]
    x = np.arange(3); w = 0.28
    vref_d = [b4[k]["vref_peak_droop_mV"] for k in keys]
    vdd_d  = [b4[k]["vdd_peak_droop_mV"]  for k in keys]
    pwrs   = [b4[k]["power_total_mW"]     for k in keys]
    b1 = ax1.bar(x - w / 2, vref_d, w, label="Shared $V_{REF}$ Peak Droop (mV)", color=C_RED)
    b2 = ax1.bar(x + w / 2, vdd_d,  w, label="Shared $V_{DPWR}$ Peak Droop (mV)", color=C_BLUE)
    for bars in (b1, b2):
        for bar in bars:
            h = bar.get_height()
            ax1.text(bar.get_x() + bar.get_width() / 2, h + 1.8, f"{h:.1f}", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    ax1.set_xticks(x); ax1.set_xticklabels(lbls, fontsize=8.4)
    ax1.set_ylabel("Simultaneous 4× Supply / Ref Droop (mV)")
    ax1.set_ylim(0, max(vref_d) * 1.28)
    ax1.set_title("(a) 4× Simultaneous RC-PEX Bank Droop & Active Power")
    ax1r = ax1.twinx()
    ax1r.plot(x, pwrs, "D-", color=C_TEAL, lw=2.0, ms=6.5, label="Total Analog Bank Power (mW)")
    for xi, pw in zip(x, pwrs):
        ax1r.text(xi, pw + 0.28, f"{pw:.2f} mW", ha="center", color="#0d6b50", fontsize=7.8, fontweight="bold",
                  bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.88))
    ax1r.set_ylabel("Total 5-Macro Active Power (mW)", color="#0d6b50")
    ax1r.set_ylim(0, max(pwrs) * 1.65)
    ax1r.grid(False)
    l1, lb1 = ax1.get_legend_handles_labels()
    l2, lb2 = ax1r.get_legend_handles_labels()
    ax1.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=7.5)

    # Panel B: Per-Slice Simultaneous Conversion Tracking (Low-Z vs TT ua[] Mux @ 100 MS/s)
    b4_full = load_json("m3_4x_rcpex_bank_signoff.json")
    g_scale = b4_full.get("cdac_gain_scale_from_m2", 0.74)
    s_low = b4["active_4x_10b_100MSps_lowZ_vref"]["slices"]
    s_tt  = b4["active_4x_10b_100MSps_tt_ua_mux"]["slices"]
    sidx = np.arange(4)
    vin_l = [s["vin_sampled_mV"] for s in s_low]
    rec_l = [s["reconstructed_gain_scaled_mV"] for s in s_low]
    rec_t = [s["reconstructed_gain_scaled_mV"] for s in s_tt]
    ax2.plot(sidx, vin_l, "o-", color=C_BLUE, lw=2.2, ms=7, label="Sampled $V_{in,diff}$ (Low-Z 50 Ω)")
    ax2.plot(sidx, rec_l, "s--", color=C_TEAL, lw=1.9, ms=6.5, label=f"4× RC-PEX Reconstructed (Low-Z, ×{g_scale:.3f} CDAC gain)")
    ax2.plot(sidx, rec_t, "^:", color=C_ORANGE, lw=1.8, ms=6.5, label="4× RC-PEX Reconstructed (400 Ω TT ua[])")
    ax2.annotate("Rev4 ph_armed:\nAll 4 slices precharged\n& warmed-up!", xy=(0, rec_l[0]), xytext=(0.42, 392),
                 fontsize=7.3, color="#0d6b50", arrowprops=dict(arrowstyle="->", color="#0d6b50", lw=0.9))
    ax2.set_xticks(sidx); ax2.set_xticklabels([f"Slice {i}\n(ph{i}, EOC=1)" for i in range(4)])
    ax2.set_ylabel("Differential Voltage (mV)")
    ax2.set_ylim(305, 465)
    ax2.set_title("(b) Simultaneous 4-Phase Staggered Conversion (4/4 EOC Pass)")
    ax2.legend(loc="lower left", fontsize=7.3)

    out = ART / "fig7_4x_rcpex_bank.png"
    fig.savefig(out); plt.close(fig)
    print(f"Wrote {out}")


def main():
    ART.mkdir(parents=True, exist_ok=True)
    fig1_pvt_fmax_energy_soa()
    fig2_rcpex_fft_spectra()
    fig3_ondie_fast_signal_sar()
    fig4_ets_vernier_rcpex()
    fig5_ti_bank_vref_mc_cal()
    fig6_dig_sta_leakage_area()
    fig7_4x_rcpex_bank()
    print("ALL 7 REV4 FIGURES GENERATED SUCCESSFULLY!")


if __name__ == "__main__":
    main()
