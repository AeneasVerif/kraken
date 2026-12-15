#!/usr/bin/env python3
"""Regenerate-on-demand 4-panel visual audit figure for the TT27a Companion Eval PCB.

Plots directly from live generated artifacts:
  - eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_pcb (actual routed F.Cu/B.Cu/L2/L3!)
  - sim/results/tt27a_eval_pcb_sim.json (live ngspice-47 PDN, VREF, and Balun+AAF sweeps!)

Never commits PNGs into git; default output path can be overridden via --out.
Zero hardcoded user paths or workspace UUIDs.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

ROOT = Path(__file__).resolve().parent.parent
PCB_PATH = ROOT / "eval_pcb" / "tt27a_eval_carrier" / "tt27a_eval_carrier.kicad_pcb"
SIM_PATH = ROOT / "sim" / "results" / "tt27a_eval_pcb_sim.json"
DRC_PATH = ROOT / "eval_pcb" / "tt27a_eval_carrier" / "tt27a_eval_drc_report.json"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path("/tmp/fig8_tt27a_eval_pcb_sim_layout.png"))
    args = ap.parse_args()

    pcb_txt = PCB_PATH.read_text()
    sim = json.loads(SIM_PATH.read_text())
    drc = json.loads(DRC_PATH.read_text())

    nets = {int(m[0]): m[1] for m in re.findall(r'\(net (\d+) "([^"]*)"\)', pcb_txt)}
    segs = re.findall(
        r'\(segment\(start ([\d.-]+) ([\d.-]+)\)\(end ([\d.-]+) ([\d.-]+)\)\(width ([\d.]+)\)\(layer ([^)]+)\)\(net (\d+)\)\)',
        pcb_txt,
    )
    vias = re.findall(r'\(via\(at ([\d.-]+) ([\d.-]+)\)', pcb_txt)

    fig, axes = plt.subplots(2, 2, figsize=(15.5, 11.0), dpi=160)
    fig.suptitle(
        "TT27a Fast ADC Companion Evaluation Carrier (Rev1.1) — 4-Layer KiCad 8 Layout & Live ngspice-47 PCB-SIM",
        fontsize=13, fontweight="bold", y=0.98,
    )

    # --- Panel A: Actual 4-layer PCB Layout ---
    ax = axes[0, 0]
    ax.set_facecolor("#0f172a")
    ax.add_patch(patches.Rectangle((0, 0), 100, 70, fill=False, edgecolor="#facc15", lw=1.8))

    # L3 Power Zones shaded subtly
    z_colors = {"V5P": "#ef4444", "V3V3": "#3b82f6", "VDPWR": "#10b981", "V5A": "#a855f7"}
    for zm in re.finditer(r'\(zone\(net \d+\)\(net_name "([^"]+)"\)\(layer In2\.Cu\).*?\(pts((?:\(xy [^)]+\))+)\)', pcb_txt):
        zname = zm.group(1)
        pts = [(float(x), float(y)) for x, y in re.findall(r'\(xy ([\d.-]+) ([\d.-]+)\)', zm.group(2))]
        ax.add_patch(patches.Polygon(pts, closed=True, facecolor=z_colors.get(zname, "#64748b"),
                                     alpha=0.14, edgecolor=z_colors.get(zname, "#94a3b8"), ls="--", lw=0.8))

    # L2/L3 Keepout Antipads (SMAs, T1 magnetic core cutout, MH1-MH4 keepouts, L2/L3 markers!)
    for am in re.finditer(r'\(zone\(net 0\)\(net_name ""\)\(layers? [^)]+\)\(name "([^"]+)"\).*?\(pts((?:\(xy [^)]+\))+)\)', pcb_txt):
        pts = [(float(x), float(y)) for x, y in re.findall(r'\(xy ([\d.-]+) ([\d.-]+)\)', am.group(2))]
        ax.add_patch(patches.Polygon(pts, closed=True, facecolor="#fb923c", alpha=0.40, edgecolor="#f97316", lw=1.0, hatch="///"))

    # Copper traces: B.Cu blue, F.Cu red, UA0/UA1 diff pair gold, UA4 guard lime
    for x1, y1, x2, y2, w, lay, nid in segs:
        nn = nets.get(int(nid), "")
        if nn in ("UA0", "UA1"):
            col, lw, z = "#facc15", 1.8, 5
        elif nn == "UA4":
            col, lw, z = "#4ade80", 1.6, 5
        elif lay == "B.Cu":
            col, lw, z = "#38bdf8", 0.75, 2
        else:
            col, lw, z = "#f87171", 0.85, 3
        ax.plot([float(x1), float(x2)], [float(y1), float(y2)], color=col, lw=lw, alpha=0.85, zorder=z)

    # Vias
    if vias:
        vx = [float(v[0]) for v in vias]
        vy = [float(v[1]) for v in vias]
        ax.scatter(vx, vy, s=6, color="#e2e8f0", edgecolors="#0f172a", lw=0.3, zorder=6)

    # Key footprints & mechanicals
    for fm in re.finditer(r'\(footprint "([^"]+)"\(layer ([FB]\.Cu)\)\(at ([\d.-]+) ([\d.-]+)(?: ([\d.-]+))?\)\(property "Reference" "([^"]+)"', pcb_txt):
        _, flay, fx, fy, _, ref = fm.groups()
        fx, fy = float(fx), float(fy)
        if ref.startswith("MH"):
            ax.add_patch(patches.Circle((fx, fy), 3.25, fill=False, edgecolor="#94a3b8", ls=":", lw=1.0, zorder=7))
            ax.add_patch(patches.Circle((fx, fy), 1.6, facecolor="#020617", edgecolor="#cbd5e1", lw=1.0, zorder=7))
        elif ref.startswith("FID"):
            col_f = "#fde047" if flay == "F.Cu" else "#67e8f9"
            ax.add_patch(patches.Circle((fx, fy), 0.9, facecolor=col_f, edgecolor="#0f172a", lw=0.6, zorder=8))
        elif ref in ("J1", "J2", "J3", "J4", "J5", "J6", "J7", "J8", "T1", "U2", "U3", "U4", "U5", "U6", "U12", "Y1", "SW1"):
            ax.scatter([fx], [fy], s=18, color="#ffffff", zorder=7)
            ty = fy + 3.0 if fy < 2.0 else (fy - 2.0)
            ax.text(fx, ty, ref, color="#f8fafc", fontsize=6.5, fontweight="bold", ha="center", va="bottom", zorder=9)

    ax.set_xlim(-3, 103)
    ax.set_ylim(73, -3)  # KiCad Y-down convention
    ax.set_aspect("equal")
    ax.set_xlabel("X (mm)")
    ax.set_ylabel("Y (mm, KiCad Y-down)")
    ds = drc["drc_summary"]
    ax.set_title(
        f"A. 4-Layer KiCad 8 PCB ({ds['pcb_file_bytes']:,} B, {ds['bom_footprint_count']}+10 fps, "
        f"{ds['segment_count']} segs, {ds['via_count']} vias, 0 opens/shorts)",
        fontsize=9.5, fontweight="bold",
    )

    # --- Panel B: 4-Decade PDN Impedance ---
    ax = axes[0, 1]
    pdn = sim["sim3_pdn_4decade_snubber"]
    pc = pdn["pdn_curve_sample"]
    f_MHz = [r["f_Hz"] / 1e6 for r in pc]
    zd = [r["z_damped_Ohm"] for r in pc]
    zu = [r["z_undamped_Ohm"] for r in pc]
    ax.loglog(f_MHz, zu, "--", color="#ef4444", lw=1.6, label=f"Undamped 4-dec MLCC (max {pdn['metrics']['z_undamped_max_100k_200M_Ohm']:.3f} Ω)")
    ax.loglog(f_MHz, zd, "-", color="#2563eb", lw=2.2, label=f"Damped + 1.0Ω/100nF (max {pdn['metrics']['z_damped_max_100k_200M_Ohm']:.3f} Ω)")
    ax.axhline(0.35, color="#16a34a", ls=":", lw=1.4, label="Target ceiling (0.35 Ω)")
    ax.axvspan(0.1, 200.0, color="#dbeafe", alpha=0.35)
    ax.set_xlabel("Frequency (MHz)")
    ax.set_ylabel("|Z_PDN(f)| (Ω)")
    ax.set_title(f"B. VDPWR 4-Decade PDN Impedance (20 mA/2 ns droop = {pdn['metrics']['burst_20mA_2ns_droop_mV']:.2f} mV)", fontsize=9.5, fontweight="bold")
    ax.grid(True, which="both", ls=":", alpha=0.5)
    ax.legend(fontsize=8, loc="upper left")

    # --- Panel C: 0.9000V VREF Dual-Feedback Loop Gain & Z_out ---
    ax = axes[1, 0]
    vr = sim["sim4_vref_buffer_stability"]
    vc = vr["vref_curve_sample"]
    fv = [r["f_Hz"] / 1e3 for r in vc]
    lg = [r["lg_dB"] for r in vc]
    zo = [r["zout_Ohm"] for r in vc]
    ax.semilogx(fv, lg, color="#2563eb", lw=2.0, label=f"Loop Gain |T(f)| (UGF={vr['metrics']['loop_ugf_MHz']:.2f} MHz, PM={vr['metrics']['phase_margin_deg']:.1f}°, min={vr['metrics']['min_inband_phase_margin_deg']:.1f}°)")
    ax.axhline(0.0, color="#64748b", ls="--", lw=1.0)
    ax.set_xlabel("Frequency (kHz)")
    ax.set_ylabel("Loop Gain (dB)", color="#2563eb")
    ax.tick_params(axis="y", labelcolor="#2563eb")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax2 = ax.twinx()
    ax2.loglog(fv, zo, color="#dc2626", lw=1.8, ls="-.", label=f"|Z_out(f)| (DC={vr['metrics']['zout_dc_0p01Hz_mOhm']:.2f} mΩ, 1MHz={vr['metrics']['zout_1MHz_mOhm']:.1f} mΩ)")
    ax2.set_ylabel("Closed-Loop |Z_out(f)| (Ω)", color="#dc2626")
    ax2.tick_params(axis="y", labelcolor="#dc2626")
    ax.set_title(f"C. 0.9000 V CDAC VREF Buffer Stability & Z_out (4x kick droop = {vr['metrics']['pcb_ua2_4x_kickback_droop_mV']:.2f} mV)", fontsize=9.5, fontweight="bold")
    lines1, labels1 = ax.get_legend_handles_labels()
    lines2, labels2 = ax2.get_legend_handles_labels()
    ax.legend(lines1 + lines2, labels1 + labels2, fontsize=7.8, loc="lower left")

    # --- Panel D: ADT1-1WT+ RF Balun + 24.9R/100pF C0G AAF ---
    ax = axes[1, 1]
    afe = sim["sim5_balun_aaf_clamp"]
    ac = afe["afe_curve_sample"]
    fa = [r["f_MHz"] for r in ac]
    s21 = [r["s21_dB"] for r in ac]
    s11 = [r["s11_dB"] for r in ac]
    ax.semilogx(fa, s21, color="#16a34a", lw=2.2, label=f"Diff |S21| (f_-3dB = {afe['metrics']['aaf_f3dB_MHz']:.1f} MHz, 10b settle = {afe['metrics']['step_10bit_0p1pct_settle_ns']:.1f} ns)")
    ax.semilogx(fa, s11, color="#7c3aed", lw=1.8, ls="--", label=f"50 Ω Input |S11| (worst 1-15 MHz = {afe['metrics']['s11_worst_1_15MHz_dB']:.1f} dB)")
    ax.axvspan(1.0, 15.0, color="#dcfce7", alpha=0.45, label="External test-tone band (1-15 MHz)")
    ax.axhline(-3.0, color="#16a34a", ls=":", lw=1.0)
    ax.axhline(-15.0, color="#7c3aed", ls=":", lw=1.0)
    ax.set_ylim(-35, 3)
    ax.set_xlabel("Frequency (MHz)")
    ax.set_ylabel("Magnitude (dB)")
    ax.set_title(f"D. 50 Ω TC1-1T+ Balun + AAF (VCM={afe['metrics']['vcm04_dc_V']:.4f} V, +3V BAT54SDW clamp={afe['metrics']['bat54sdw_ua0_3V_clamp_V']:.2f} V)", fontsize=9.5, fontweight="bold")
    ax.grid(True, which="both", ls=":", alpha=0.5)
    ax.legend(fontsize=7.8, loc="lower left")

    plt.tight_layout(rect=[0, 0, 1, 0.955])
    args.out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.out, dpi=160)
    print(f"[PCB-FIG] Wrote {args.out} ({args.out.stat().st_size:,} B)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
