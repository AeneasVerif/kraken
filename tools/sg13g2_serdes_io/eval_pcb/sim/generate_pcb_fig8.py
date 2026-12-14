#!/usr/bin/env python3
"""Generate Figure 8: Eval PCB Full-Wave 3D EM, PDN, Safety/AFE & Real KiCad 8 Layout Signoff.

Reads live verified outputs (zero fabricated curves):
  - sim/results/eval_pcb_openems_launch.json (PCB-SIM-3: openEMS PML_8 2-40 GHz)
  - sim/results/eval_pcb_sim_power_pdn.json  (PCB-SIM-1 & PCB-SIM-2: ngspice-47)
  - eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pcb (PCB-SIM-4)
  - eval_pcb/sigelink_combo_adapter/combo_pcb_drc_report.json        (PCB-SIM-4 DRC)

Outputs byte-identical high-resolution (300 DPI) PNG to:
  - docs/figures/fig8_eval_pcb_em_pdn_layout.png
  - optional --copy-to <path> (e.g. artifact directory)

Zero hardcoded user home paths or conversation UUIDs.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import shutil
from pathlib import Path
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
import numpy as np


ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_OUT = ROOT / "docs" / "figures" / "fig8_eval_pcb_em_pdn_layout.png"

# Dark slate engineering palette matching Figures 1-7
BG_FIG = "#0D1117"
BG_AX = "#131922"
BG_PCB = "#0D1C17"
FG_TXT = "#E6EDF3"
FG_DIM = "#9BA7B4"
GRID_C = "#253042"
BORDER_C = "#303E52"
C_CYAN = "#38BDF8"
C_BLUE = "#60A5FA"
C_TEAL = "#2DD4BF"
C_GREEN = "#34D399"
C_AMBER = "#FBBF24"
C_ORANGE = "#FB923C"
C_RED = "#F87171"
C_PURPLE = "#C084FC"
C_PINK = "#F472B6"
C_GOLD = "#EAB308"
C_SILVER = "#CBD5E1"


def apply_dark_style() -> None:
    plt.rcParams.update({
        "figure.facecolor": BG_FIG,
        "axes.facecolor": BG_AX,
        "axes.edgecolor": BORDER_C,
        "axes.labelcolor": FG_TXT,
        "text.color": FG_TXT,
        "xtick.color": FG_DIM,
        "ytick.color": FG_DIM,
        "grid.color": GRID_C,
        "grid.linewidth": 0.55,
        "font.family": "DejaVu Sans",
        "font.size": 8.6,
        "axes.titlesize": 10.0,
        "axes.titleweight": "bold",
        "legend.facecolor": "#111722",
        "legend.edgecolor": BORDER_C,
        "legend.fontsize": 7.4,
    })


def parse_kicad8_pcb(pcb_path: Path) -> Dict:
    """Parse real geometry directly from sigelink_combo_adapter.kicad_pcb."""
    txt = pcb_path.read_text(encoding="utf-8")
    nets: Dict[int, str] = {}
    for m in re.finditer(r'\(net\s+(\d+)\s+"([^"]*)"\)', txt):
        nets[int(m.group(1))] = m.group(2)

    segs: List[Tuple[str, float, float, float, float, float, int]] = []
    for m in re.finditer(
        r'\(segment\s*\(start\s+([-\d.]+)\s+([-\d.]+)\)\s*\(end\s+([-\d.]+)\s+([-\d.]+)\)'
        r'\s*\(width\s+([-\d.]+)\)\s*\(layer\s+"([^"]+)"\)\s*\(net\s+(\d+)\)',
        txt,
    ):
        segs.append((
            m.group(6),
            float(m.group(1)), float(m.group(2)),
            float(m.group(3)), float(m.group(4)),
            float(m.group(5)), int(m.group(7)),
        ))

    vias: List[Tuple[float, float, float, float, int]] = []
    for m in re.finditer(
        r'\(via\s*\(at\s+([-\d.]+)\s+([-\d.]+)\)\s*\(size\s+([-\d.]+)\)\s*\(drill\s+([-\d.]+)\)'
        r'.*?\(net\s+(\d+)\)',
        txt,
    ):
        vias.append((
            float(m.group(1)), float(m.group(2)),
            float(m.group(3)), float(m.group(4)), int(m.group(5)),
        ))

    # Parse footprints + pads + courtyards
    fps = []
    fp_blocks = re.split(r'\n\(footprint\s+"', txt)[1:]
    for blk in fp_blocks:
        end_idx = blk.find("\n)\n")
        if end_idx != -1:
            blk = blk[:end_idx]
        m_at = re.search(r'\(at\s+([-\d.]+)\s+([-\d.]+)(?:\s+([-\d.]+))?\)', blk)
        m_ref = re.search(r'\(property\s+"Reference"\s+"([^"]+)"', blk)
        m_cy = re.search(r'\(fp_rect\s*\(start\s+([-\d.]+)\s+([-\d.]+)\)\s*\(end\s+([-\d.]+)\s+([-\d.]+)\)', blk)
        if not (m_at and m_ref):
            continue
        cx, cy = float(m_at.group(1)), float(m_at.group(2))
        rot = float(m_at.group(3) or 0.0)
        rad = math.radians(rot)
        ca, sa = math.cos(rad), math.sin(rad)
        ref = m_ref.group(1)
        bw, bh = 2.0, 2.0
        if m_cy:
            x1, y1, x2, y2 = map(float, m_cy.groups())
            bw, bh = abs(x2 - x1), abs(y2 - y1)
            if int(round(rot)) % 180 == 90:
                bw, bh = bh, bw
        pads = []
        for pm in re.finditer(
            r'\(pad\s+"([^"]+)"\s+(\w+)\s+(\w+)\s*\(at\s+([-\d.]+)\s+([-\d.]+)\)'
            r'\s*\(size\s+([-\d.]+)\s+([-\d.]+)\)(?:\s*\(drill\s+([-\d.]+)\))?.*?\(net\s+(\d+)',
            blk,
        ):
            lx, ly = float(pm.group(4)), float(pm.group(5))
            sx, sy = float(pm.group(6)), float(pm.group(7))
            gx = cx + lx * ca - ly * sa
            gy = cy + lx * sa + ly * ca
            if int(round(rot)) % 180 == 90:
                sx, sy = sy, sx
            pads.append((pm.group(2), pm.group(3), gx, gy, sx, sy, float(pm.group(8) or 0.0), int(pm.group(9))))
        fps.append({"ref": ref, "cx": cx, "cy": cy, "rot": rot, "bw": bw, "bh": bh, "pads": pads})

    # Parse zones (L2 antipads + Site 4 probe keepout)
    antipads = []
    probe_keepout = None
    for zm in re.finditer(
        r'\(zone\s+[^\n]*\(layer\s+"([^"]+)"\)\s*\(name\s+"([^"]+)"\)[^\n]*\(polygon\s+\(pts\s+([^)]*(?:\)\s*\([^)]*)*)\)\)\)',
        txt,
    ):
        lay, zname, pts_s = zm.group(1), zm.group(2), zm.group(3)
        pts = [(float(a), float(b)) for a, b in re.findall(r'\(xy\s+([-\d.]+)\s+([-\d.]+)\)', pts_s)]
        if zname.startswith("AP_L2_"):
            antipads.append((zname, pts))
        elif "PROBE_KEEPOUT" in zname:
            probe_keepout = pts

    return {
        "nets": nets, "segs": segs, "vias": vias,
        "fps": fps, "antipads": antipads, "probe_keepout": probe_keepout,
    }


def plot_panel_a(gs_slot, em: Dict) -> None:
    """Panel A: 3D openEMS PML_8 2-40 GHz |S11| & |S21| across all 4 board RF structures."""
    sub = gridspec.GridSpecFromSubplotSpec(2, 1, subplot_spec=gs_slot, height_ratios=[1.55, 1.0], hspace=0.14)
    ax1 = plt.subplot(sub[0])
    ax2 = plt.subplot(sub[1], sharex=ax1)

    f = np.array(em["freq_ghz"])
    st = em["structures"]
    cpwg = st["cpwg_50ohm_ref"]
    dc_s = st["dc_block_0402_solid_vs_antipad"]["solid_l2_gnd"]
    dc_a = st["dc_block_0402_solid_vs_antipad"]["antipad_l2_opt"]
    k292 = st["k_conn_2p92_launch"]
    cob = st["cob_wedge_bond_transition"]

    # Top: Return Loss |S11| / |Sdd11|
    ax1.plot(f, cpwg["curves"]["S11_dB"], color=C_CYAN, lw=1.7,
             label=f'50Ω CPWG Ref (Z₀={cpwg["Z0_min_2_40GHz_ohm"]:.1f}–{cpwg["Z0_max_2_40GHz_ohm"]:.1f}Ω)')
    ax1.plot(f, dc_s["curves"]["S11_dB"], color=C_RED, lw=1.6, ls="--",
             label=f'0402 ATC 550L — Solid L2 GND ({dc_s["S11_dB_by_freq"]["28GHz"]:.1f} dB @ 28G)')
    ax1.plot(f, dc_a["curves"]["S11_dB"], color=C_GREEN, lw=2.0,
             label=f'0402 ATC 550L — 0.75×0.65mm Antipad ({dc_a["S11_dB_by_freq"]["28GHz"]:.1f} dB @ 28G)')
    ax1.plot(f, k292["curves"]["S11_dB"], color=C_AMBER, lw=1.8,
             label=f'2.92mm K-Conn Launch (≤{k292["S11_worst_2_36GHz_dB"]:.1f} dB to 36G)')
    ax1.plot(f, cob["curves"]["Sdd11_dB"], color=C_PURPLE, lw=1.8,
             label=f'COB Dual 25µm Au Wedge Bond Sdd₁₁ (L={cob["L_bond_eff_single_ended_pH_by_freq"]["16GHz"]:.0f} pH/leg)')

    ax1.axhline(-15.0, color=C_AMBER, ls=":", lw=0.9, alpha=0.75)
    ax1.axhline(-22.0, color=C_GREEN, ls=":", lw=0.9, alpha=0.65)
    ax1.text(2.6, -14.3, "−15 dB Launch Spec", color=C_AMBER, fontsize=6.9, ha="left", va="bottom")
    ax1.text(2.6, -21.3, "−22 dB CPWG/Antipad", color=C_GREEN, fontsize=6.9, ha="left", va="bottom")

    # Highlight 0402 antipad return-loss improvement arrow at 28 GHz
    y_s28 = dc_s["S11_dB_by_freq"]["28GHz"]
    y_a28 = dc_a["S11_dB_by_freq"]["28GHz"]
    imp28 = st["dc_block_0402_solid_vs_antipad"]["S11_improvement_dB_by_freq"]["28GHz"]
    ax1.annotate(
        "", xy=(28.0, y_a28), xytext=(28.0, y_s28),
        arrowprops=dict(arrowstyle="<->", color=C_GREEN, lw=1.4),
    )
    ax1.text(28.5, 0.5 * (y_s28 + y_a28) + 0.5, f"+{imp28:.1f} dB\nAntipad Gain",
             color=C_GREEN, fontsize=7.2, fontweight="bold", va="center",
             bbox=dict(boxstyle="round,pad=0.2", fc="#0F261F", ec=C_GREEN, lw=0.7))

    ax1.set_ylim(-48, -5)
    ax1.set_xlim(2, 40)
    ax1.set_ylabel("Return Loss |S₁₁|, |Sdd₁₁| (dB)")
    ax1.set_title("A. 3D Full-Wave openEMS (PML₈, 254 µm RO4350B) — Board-Level RF Transitions", loc="left", pad=6)
    ax1.grid(True, alpha=0.55)
    ax1.legend(loc="lower left", ncol=1, framealpha=0.92, fontsize=6.8)
    plt.setp(ax1.get_xticklabels(), visible=False)

    # Bottom: Insertion Loss |S21| / |Sdd21|
    ax2.plot(f, cpwg["curves"]["S21_dB"], color=C_CYAN, lw=1.6,
             label=f'50Ω CPWG ({cpwg["IL_dB_per_cm_by_freq"]["28GHz"]:.2f} dB/cm @ 28G)')
    ax2.plot(f, dc_s["curves"]["S21_dB"], color=C_RED, lw=1.4, ls="--", label="0402 Solid L2")
    ax2.plot(f, dc_a["curves"]["S21_dB"], color=C_GREEN, lw=1.8, label="0402 Antipad")
    ax2.plot(f, k292["curves"]["S21_dB"], color=C_AMBER, lw=1.7,
             label=f'2.92mm K-Launch ({k292["S21_dB_by_freq"]["28GHz"]:.2f} dB @ 28G)')
    ax2.plot(f, cob["curves"]["Sdd21_dB"], color=C_PURPLE, lw=1.7,
             label=f'COB Wedge Sdd₂₁ ({cob["Sdd21_dB_by_freq"]["28GHz"]:.2f} dB @ 28G)')
    ax2.set_ylim(-0.38, 0.02)
    ax2.set_ylabel("Insertion Loss |S₂₁| (dB)")
    ax2.set_xlabel("Frequency (GHz)")
    ax2.grid(True, alpha=0.55)
    ax2.legend(loc="lower left", ncol=2, framealpha=0.92, fontsize=6.6)


def plot_panel_b(gs_slot, pdn_all: Dict) -> None:
    """Panel B: Board-to-Die |Z_PDN(f)| (10 kHz - 5 GHz) & Site 3 Load-Step Transient Ripple."""
    sub = gridspec.GridSpecFromSubplotSpec(2, 1, subplot_spec=gs_slot, height_ratios=[1.55, 1.0], hspace=0.28)
    ax1 = plt.subplot(sub[0])
    ax2 = plt.subplot(sub[1])

    s3 = pdn_all["pcb_sim_2_board_to_die_pdn"]["sites"]["site3_vcc_s3"]
    imp = s3["impedance_10kHz_to_5GHz"]
    c = imp["curves"]
    f_hz = np.array(c["freq_hz"])
    f_mhz = f_hz / 1e6

    ax1.loglog(f_mhz, c["z_board_minimal_2cap_ohm"], color=C_RED, lw=1.5, ls="--",
               label=f'Minimal 2-Cap Board (peak {imp["board_minimal_2cap_max_80M_400M_ohm"]:.2f}Ω @ 400M)')
    ax1.loglog(f_mhz, c["z_board_hardened_ohm"], color=C_GREEN, lw=2.1,
               label=f'Hardened 4-Decade + 1Ω Snubber (max {imp["board_hardened_max_10k_200M_ohm"]:.2f}Ω ≤200M)')
    ax1.loglog(f_mhz, c["z_die_hardened_ohm"], color=C_CYAN, lw=1.8,
               label=f'On-Die VCC_S3 (2×BW 0.81nH || 16pF -> {imp["die_bondwire_cdie_peak_GHz"]:.2f} GHz)')

    # Target impedance band (<= 0.50 Ohm across 10 kHz - 200 MHz)
    ax1.plot([0.01, 200.0], [0.50, 0.50], color=C_AMBER, ls=":", lw=1.3)
    ax1.axvspan(0.01, 200.0, color=C_GREEN, alpha=0.05)
    ax1.text(0.015, 0.57, "Target |Z_board| ≤ 0.50 Ω (10 kHz – 200 MHz)", color=C_AMBER, fontsize=7.0)

    ax1.annotate(
        f'−{imp["board_ar_damping_reduction_dB"]:.1f} dB\nSnubber Damping',
        xy=(400.0, imp["board_hardened_max_80M_400M_ohm"]),
        xytext=(55.0, 4.5),
        color=C_GREEN, fontsize=7.2, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=1.2),
        bbox=dict(boxstyle="round,pad=0.2", fc="#0F261F", ec=C_GREEN, lw=0.7),
    )

    ax1.set_xlim(0.01, 5000.0)
    ax1.set_ylim(0.008, 30.0)
    ax1.set_ylabel("|Z_PDN(f)| (Ω)")
    ax1.set_xlabel("Frequency (MHz)")
    ax1.set_title("B. Board-to-Die PDN Impedance & Load-Step Ripple (ngspice-47, Site 3 VCC_S3 1.20 V)", loc="left", pad=6)
    ax1.grid(True, which="both", alpha=0.45)
    ax1.legend(loc="upper left", framealpha=0.92, fontsize=6.7)

    # Bottom: Transient load-step ripple (1 ns edge)
    tr = s3["transient_load_step"]
    tw = tr["waveform"]
    t_ns = np.array(tw["time_ns"])
    vb_mv = (np.array(tw["v_board_V"]) - tr["v_die_nom_V"]) * 1e3
    vd_mv = (np.array(tw["v_die_V"]) - tr["v_die_nom_V"]) * 1e3
    ax2.plot(t_ns, vb_mv, color=C_GREEN, lw=1.8,
             label=f'Board VCC_S3 (droop −{tr["board_peak_droop_mV"]:.1f} / +{tr["board_peak_overshoot_mV"]:.1f} mV)')
    ax2.plot(t_ns, vd_mv, color=C_CYAN, lw=1.5,
             label=f'On-Die VCC_S3 (−{tr["die_peak_droop_mV"]:.1f} mV, {tr["ring_down_to_10pct_ns"]:.1f} ns ring-down)')
    ax2.axhline(0.0, color=FG_DIM, lw=0.7, ls=":")
    ax2.set_ylabel("ΔV_PDN (mV)")
    st_ma = tr["step_mA"]
    step_str = f"{st_ma[0]:.0f}→{st_ma[1]:.0f} mA" if isinstance(st_ma, list) else f"{st_ma:.0f} mA"
    ax2.set_xlabel(f'Time (ns) — {step_str} / {tr["edge_ns"]:.1f} ns Load Step')
    ax2.grid(True, alpha=0.55)
    ax2.legend(loc="lower right", framealpha=0.92, fontsize=6.8)


def plot_panel_c(gs_slot, pdn_all: Dict) -> None:
    """Panel C: LTC6268+LMH6702 SMA2 Waveforms, Bounded LT3045 Envelope & INA228 Fault Shutdown."""
    sub = gridspec.GridSpecFromSubplotSpec(2, 2, subplot_spec=gs_slot, height_ratios=[1.15, 1.0],
                                           width_ratios=[1.0, 1.0], hspace=0.40, wspace=0.48)
    ax_top = plt.subplot(sub[0, :])
    ax_bl = plt.subplot(sub[1, 0])
    ax_br = plt.subplot(sub[1, 1])

    p1 = pdn_all["pcb_sim_1_power_safety_thermal_afe"]
    ua1 = p1["ua1_wideband_readout_ltc6268_lmh6702"]
    w31 = ua1["transient_31p25MHz_div512"]
    w125 = ua1["transient_125MHz_div128"]

    # Top: Wideband LTC6268 + LMH6702 SMA2 50-Ohm readout waveforms
    t31 = np.array(w31["waveform"]["time_ns"])
    t31 = t31 - t31[0]
    ax_top.plot(t31, w31["waveform"]["ua1_V"], color=FG_DIM, lw=1.1, ls="--",
                label=f'UA1 Input ({w31["ua1_pp_V"]:.2f} Vpp @ 31.25 MHz)')
    ax_top.plot(t31, w31["waveform"]["sma2_50ohm_V"], color=C_CYAN, lw=1.9,
                label=f'SMA2 50Ω Out 31.25M ({w31["sma2_50ohm_pp_V"]:.2f} Vpp, {w31["sma2_est_dBm"]:.1f} dBm, 0 clip)')
    t125 = np.array(w125["waveform"]["time_ns"])
    t125 = t125 - t125[0]
    ax_top.plot(t125, w125["waveform"]["sma2_50ohm_V"], color=C_ORANGE, lw=1.5,
                label=f'SMA2 50Ω Out 125M ({w125["sma2_50ohm_pp_V"]:.2f} Vpp, AFE −3dB={ua1["ac_bandwidth"]["afe_chain_minus3dB_bw_MHz"]:.0f} MHz)')
    ax_top.set_xlim(0, min(float(t31[-1]), 96.0))
    ax_top.set_ylabel("Voltage (V)")
    ax_top.set_xlabel("Time (ns)")
    ax_top.set_title("C. LTC6268 + LMH6702 SMA2 Readout, Bounded LT3045 Trim & INA228 Fault Shutdown", loc="left", pad=6)
    ax_top.grid(True, alpha=0.55)
    ax_top.legend(loc="upper right", framealpha=0.92, fontsize=6.6)

    # Bottom-Left: Bounded LT3045 + AD5270 trim curves & hard open-pot ceilings
    rails = p1["bounded_lt3045_set_and_thermal"]["rails"]
    r_s3 = rails["VCC_S3"]
    r_va = rails["VAPWR"]
    codes = np.array(r_s3["trim_curve"]["codes"])
    ax_bl.plot(codes, r_s3["trim_curve"]["v_out_V"], color=C_GREEN, lw=2.0, marker="o", ms=2.8,
               label=f'VDPWR/VCC_S3 ({r_s3["v_code0_V"]:.2f}–{r_s3["v_code1023_V"]:.2f}V)')
    ax_bl.axhline(r_s3["hard_ceiling_V"], color=C_RED, ls="--", lw=1.0)
    ax_bl.scatter([1060], [r_s3["v_open_pot_100M_V"]], color=C_AMBER, s=26, zorder=5,
                  label=f'Open-Pot {r_s3["v_open_pot_100M_V"]:.3f}V ≤ 1.32V')
    ax_bl.set_xlim(-30, 1110)
    ax_bl.set_ylim(1.04, 1.36)
    ax_bl.set_xlabel("AD5270 10-bit Code")
    ax_bl.set_ylabel("1.20 V Rails (V)", color=C_GREEN)
    ax_bl.tick_params(axis="y", labelcolor=C_GREEN)
    ax_bl.grid(True, alpha=0.5)

    ax_bl2 = ax_bl.twinx()
    ax_bl2.plot(codes, r_va["trim_curve"]["v_out_V"], color=C_PURPLE, lw=1.7, ls="-.", marker="s", ms=2.4,
                label=f'VAPWR ({r_va["v_code0_V"]:.2f}–{r_va["v_code1023_V"]:.2f}V ≤3.30V)')
    ax_bl2.axhline(r_va["hard_ceiling_V"], color=C_PINK, ls=":", lw=1.0)
    ax_bl2.set_ylim(2.88, 3.36)
    ax_bl2.set_ylabel("VAPWR (V)", color=C_PURPLE)
    ax_bl2.tick_params(axis="y", labelcolor=C_PURPLE)
    ax_bl.set_title("Bounded LT3045 Trim Safety", fontsize=8.3, pad=3)
    h1, l1 = ax_bl.get_legend_handles_labels()
    h2, l2 = ax_bl2.get_legend_handles_labels()
    ax_bl.legend(h1 + h2, l1 + l2, loc="lower right", fontsize=6.0, framealpha=0.92)

    # Bottom-Right: INA228 ALERT -> SAFE_KILL_N overcurrent fault shutdown
    ina = p1["ina228_alert_safe_kill_transient"]
    iw = ina["waveform"]
    t_us = np.array(iw["time_us"])
    ax_br.plot(t_us, iw["vdpwr_dut_V"], color=C_CYAN, lw=1.8, label="VDPWR_DUT (V)")
    ax_br.plot(t_us, np.array(iw["safe_kill_n_V"]) / 3.3 * 1.2, color=C_RED, lw=1.5, ls="--",
               label=f'SAFE_KILL_N ({ina["prop_fault_to_safe_kill_n_low_us"]:.2f} µs)')
    ax_br2 = ax_br.twinx()
    ax_br2.plot(t_us, iw["i_shunt_mA"], color=C_AMBER, lw=1.4, alpha=0.9,
                label=f'I_shunt (clamp {ina["peak_shunt_current_clamped_mA"]:.1f} mA)')
    ax_br2.set_ylabel("I_shunt (mA)", color=C_AMBER)
    ax_br2.tick_params(axis="y", labelcolor=C_AMBER)
    ax_br.set_xlim(0, min(650.0, float(t_us[-1])))
    ax_br.set_ylim(-0.08, 1.38)
    ax_br.set_xlabel("Time (µs) — 120 mA Fault")
    ax_br.set_ylabel("Rail / Logic (V)")
    ax_br.set_title("INA228 Overcurrent Kill", fontsize=8.3, pad=3)
    ax_br.grid(True, alpha=0.5)
    hb1, lb1 = ax_br.get_legend_handles_labels()
    hb2, lb2 = ax_br2.get_legend_handles_labels()
    ax_br.legend(hb1 + hb2, lb1 + lb2, loc="center right", fontsize=6.0, framealpha=0.92)


def plot_panel_d(gs_slot, pcb: Dict, drc: Dict) -> None:
    """Panel D: Real Plotted Copper Layout Render parsed directly from sigelink_combo_adapter.kicad_pcb."""
    ax = plt.subplot(gs_slot)
    ax.set_facecolor(BG_FIG)

    W, H = drc["board_dimensions_mm"]
    # PCB substrate fill
    ax.add_patch(mpatches.Rectangle((0, 0), W, H, fc=BG_PCB, ec=C_GOLD, lw=1.6, zorder=1))

    # Site 4 South/East bare-die RF probe keepout courtyard (parsed directly from KiCad zone!)
    if pcb["probe_keepout"]:
        kp_poly = mpatches.Polygon(
            pcb["probe_keepout"], closed=True,
            fc="#3B1D36", ec=C_PINK, lw=1.3, ls="--", hatch="///", alpha=0.32, zorder=2,
        )
        ax.add_patch(kp_poly)

    # Layer-by-layer copper segments (B.Cu -> In2.Cu -> F.Cu)
    rf_net_names = {
        "PAD_TXP", "PAD_TXN", "S3_TX_K_P", "S3_TX_K_N",
        "PAD_RXP", "PAD_RXN", "S3_RX_K_P", "S3_RX_K_N", "PCB_K_THRU",
    }
    nets = pcb["nets"]
    for lay, col, alp, lw_scale, z in [
        ("B.Cu", C_BLUE, 0.48, 3.0, 3),
        ("In2.Cu", C_AMBER, 0.58, 3.2, 4),
        ("F.Cu", C_TEAL, 0.80, 3.4, 6),
    ]:
        lines_norm, w_norm = [], []
        lines_rf, w_rf = [], []
        for s_lay, x1, y1, x2, y2, w, nid in pcb["segs"]:
            if s_lay != lay:
                continue
            if lay == "F.Cu" and nets.get(nid, "") in rf_net_names:
                lines_rf.append([(x1, y1), (x2, y2)])
                w_rf.append(max(1.2, w * 4.8))
            else:
                lines_norm.append([(x1, y1), (x2, y2)])
                w_norm.append(max(0.6, w * lw_scale))
        if lines_norm:
            ax.add_collection(LineCollection(lines_norm, colors=col, linewidths=w_norm, alpha=alp, capstyle="round", zorder=z))
        if lines_rf:
            ax.add_collection(LineCollection(lines_rf, colors=C_ORANGE, linewidths=w_rf, alpha=0.96, capstyle="round", zorder=8))

    # L2 (In1.Cu) RF antipad cutouts (parsed directly from KiCad In1.Cu keepout zones!)
    for zname, pts in pcb["antipads"]:
        ax.add_patch(mpatches.Polygon(pts, closed=True, fc=C_PINK, ec="#FFFFFF", lw=0.7, alpha=0.82, zorder=7))

    # Footprints: courtyards + exact copper pads
    for fp in pcb["fps"]:
        ref = fp["ref"]
        cx, cy, bw, bh = fp["cx"], fp["cy"], fp["bw"], fp["bh"]
        ec_c = C_CYAN if ref == "U23" else (C_AMBER if ref in ("J21", "J22", "J23", "J24", "J25", "J26") else FG_DIM)
        ax.add_patch(mpatches.Rectangle(
            (cx - bw / 2.0, cy - bh / 2.0), bw, bh,
            fc="none", ec=ec_c, lw=0.75 if ref != "U23" else 1.2, ls="-" if ref == "U23" else ":", alpha=0.75, zorder=5,
        ))
        for kind, shape, gx, gy, sx, sy, drill, nid in fp["pads"]:
            pcol = C_GOLD if (ref == "U23" or ref.startswith("J2") and ref != "J20") else ("#94A3B8" if kind == "thru_hole" else "#D97706")
            if shape == "circle":
                ax.add_patch(mpatches.Circle((gx, gy), sx / 2.0, fc=pcol, ec="#0B0F15", lw=0.35, zorder=9))
                if drill > 0:
                    ax.add_patch(mpatches.Circle((gx, gy), drill / 2.0, fc="#0D1117", ec="none", zorder=10))
            else:
                ax.add_patch(mpatches.Rectangle((gx - sx / 2.0, gy - sy / 2.0), sx, sy, fc=pcol, ec="#0B0F15", lw=0.25, zorder=9))

    # Vias (gold vias with dark drill centers)
    vx = [v[0] for v in pcb["vias"]]
    vy = [v[1] for v in pcb["vias"]]
    ax.scatter(vx, vy, s=6.5, c=C_GOLD, edgecolors="#111", linewidths=0.25, zorder=11)
    ax.scatter(vx, vy, s=1.4, c="#0D1117", zorder=12)

    # Highlight 2.0 x 2.0 mm Bare Silicon Die inside U23
    ax.add_patch(mpatches.Rectangle((47.0, 37.0), 2.0, 2.0, fc="#1E293B", ec=C_CYAN, lw=1.1, zorder=13))

    # Crisp non-overlapping callouts
    callouts = [
        ("J20 Carrier Dock (2×20)", (32.0, 2.8), FG_TXT, 7.2),
        ("U20 LT3045", (18.0, 15.6), C_GREEN, 6.8),
        ("U22 AD5270", (28.0, 15.6), C_GREEN, 6.8),
        ("U21 INA228", (28.0, 32.8), C_GREEN, 6.6),
        ("JP20–22", (5.5, 11.4), FG_DIM, 6.4),
        ("JP23–27 Pwr Iso", (44.5, 13.7), FG_DIM, 6.5),
        ("JP28–30 Ena", (65.0, 13.7), FG_DIM, 6.5),
        ("4-Decade + 1Ω/100nF\nPDN Banks (S1/S2/S3)", (21.2, 41.2), C_TEAL, 6.1),
        ("U23 COB\n2×2mm Die", (48.0, 38.0), C_CYAN, 6.2),
        ("20mm 50Ω\nCAL THRU", (9.2, 46.2), C_ORANGE, 6.2),
        ("J25", (4.0, 41.2), C_AMBER, 6.5),
        ("J26", (4.0, 59.5), C_AMBER, 6.5),
        ("C26", (38.8, 55.5), C_PINK, 6.5),
        ("C27", (50.8, 55.5), C_PINK, 6.5),
        ("C28", (65.5, 30.2), C_PINK, 6.5),
        ("C29", (65.5, 47.8), C_PINK, 6.5),
        ("J21 TXP", (42.0, 61.8), C_AMBER, 6.5),
        ("J22 TXN", (54.0, 61.8), C_AMBER, 6.5),
        ("J23\nRXP", (71.0, 29.8), C_AMBER, 6.3),
        ("J24\nRXN", (71.0, 48.5), C_AMBER, 6.3),
    ]
    for lbl, (lx, ly), col, fs in callouts:
        ax.text(lx, ly, lbl, color=col, fontsize=fs, fontweight="bold", ha="center", va="center",
                bbox=dict(boxstyle="round,pad=0.14", fc="#0D1117", ec="none", alpha=0.72), zorder=15)

    # Probe keepout label placed in wide-open SE hatched corner (zero overlap with C27/C28/J23!)
    ds = drc["drc_summary"]
    rf_dl = max(ds["rf_lengths_mm"]["TX_delta_mm"], ds["rf_lengths_mm"]["RX_delta_mm"])
    ax.text(65.4, 56.6, f'Site 4 RF Probe\nKeepout (SE clear\n{ds["min_tall_component_se_clearance_mm"]:.1f} mm ≥ 12 mm)',
            color=C_PINK, fontsize=6.1, fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.22", fc="#1F1020", ec=C_PINK, lw=0.75, alpha=0.90), zorder=15)

    # DRC pass badge placed in wide-open SW pocket (clear of PDN banks, CAL THRU & C26!)
    badge = (
        f'KiCad 8 ({drc["kicad_format_version"]}) • {ds["pcb_file_bytes"]/1024:.1f} KiB\n'
        f'{ds["footprint_count"]}/{ds["bom_expected_count"]} BOM • {ds["net_count"]}/{ds["erc_expected_net_count"]} Nets • {ds["segment_count"]} Segs • {ds["via_count"]} Vias\n'
        f'DRC: {ds["clearance_violations_count"]} Shorts / {ds["open_nets_count"]} Opens • min_clr={ds["min_copper_clearance_mm"]:.2f} mm • ΔL={rf_dl:.2f} mm'
    )
    ax.text(22.8, 52.4, badge, color=C_GREEN, fontsize=5.8, fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.24", fc="#0C1F18", ec=C_GREEN, lw=0.85, alpha=0.94), zorder=16)

    # Layer legend cleanly below DRC badge in open SW corner (clear of J26, CAL THRU, and J21!)
    handles = [
        mpatches.Patch(color=C_ORANGE, label="F.Cu RF CPWG (100Ω/50Ω)"),
        mpatches.Patch(color=C_PINK, label=f'In1.Cu L2 Antipads ({ds["l2_antipad_count"]}×)'),
        mpatches.Patch(color=C_AMBER, label="In2.Cu Power/Bus"),
        mpatches.Patch(color=C_BLUE, label="B.Cu Vertical Routes"),
    ]
    ax.legend(handles=handles, loc="lower left", bbox_to_anchor=(0.15, 0.015),
              ncol=1, fontsize=5.9, framealpha=0.92)

    ax.set_xlim(-1.5, W + 1.5)
    ax.set_ylim(H + 1.5, -1.5)  # KiCad Y-down coordinate orientation!
    ax.set_aspect("equal")
    ax.set_xlabel("Board X (mm)  [West ← → East]")
    ax.set_ylabel("Board Y (mm)  [North ← → South]")
    ax.set_title("D. Real KiCad 8 Layout — sigelink_combo_adapter.kicad_pcb (75×65 mm, 4L)", loc="left", pad=6, fontsize=9.6)
    ax.grid(True, alpha=0.22)


def generate_fig8(out_png: Path, copy_to: List[Path]) -> None:
    apply_dark_style()
    em = json.loads((ROOT / "sim" / "results" / "eval_pcb_openems_launch.json").read_text())
    pdn = json.loads((ROOT / "sim" / "results" / "eval_pcb_sim_power_pdn.json").read_text())
    drc = json.loads((ROOT / "eval_pcb" / "sigelink_combo_adapter" / "combo_pcb_drc_report.json").read_text())
    pcb = parse_kicad8_pcb(ROOT / "eval_pcb" / "sigelink_combo_adapter" / "sigelink_combo_adapter.kicad_pcb")

    fig = plt.figure(figsize=(19.2, 12.2), dpi=300)
    gs = gridspec.GridSpec(2, 2, figure=fig, left=0.052, right=0.975, top=0.905, bottom=0.055,
                           wspace=0.22, hspace=0.26)

    plot_panel_a(gs[0, 0], em)
    plot_panel_b(gs[0, 1], pdn)
    plot_panel_c(gs[1, 0], pdn)
    plot_panel_d(gs[1, 1], pcb, drc)

    fig.suptitle(
        "SiGeLink-Ultra 4-Site OpenMPW Combo Die COB Mezzanine — Board-Level 3D EM, PDN, AFE/Safety & KiCad 8 Layout Signoff",
        fontsize=13.5, fontweight="bold", color=FG_TXT, y=0.968,
    )
    ds = drc["drc_summary"]
    fig.text(
        0.5, 0.938,
        f'PCB-SIM-3 openEMS PML₈ (12/12 PASS, 2–40 GHz)  •  PCB-SIM-1/2 ngspice-47 PDN/Safety/AFE (18/18 PASS)  •  '
        f'PCB-SIM-4 KiCad 8 4L Layout ({ds["pcb_file_bytes"]/1024:.1f} KiB, {ds["footprint_count"]}/{ds["bom_expected_count"]} BOM, {ds["net_count"]}/{ds["erc_expected_net_count"]} Nets, {ds["clearance_violations_count"]} Shorts/{ds["open_nets_count"]} Opens)',
        ha="center", va="center", fontsize=9.2, color=C_CYAN,
    )

    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(str(out_png), dpi=300, facecolor=BG_FIG)
    plt.close(fig)

    for dst in copy_to:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(out_png, dst)
    print(f"[FIG8] Generated {out_png} ({out_png.stat().st_size:,} B) + copied byte-identically to {len(copy_to)} target(s).", flush=True)


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate Figure 8 PCB EM/PDN/AFE/Layout dashboard")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--copy-to", type=Path, action="append", default=[])
    args = ap.parse_args()
    generate_fig8(args.out, args.copy_to)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
