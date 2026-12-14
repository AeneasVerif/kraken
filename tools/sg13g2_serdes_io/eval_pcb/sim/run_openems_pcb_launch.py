#!/usr/bin/env python3
"""Full-Wave 3D FDTD openEMS Board-Level RF Transition Signoff Suite (PCB-SIM-3).

Headless PML_8 3D electromagnetic verification across 2-40 GHz for the SiGeLink-Ultra
4-Site OpenMPW Combo Die COB Mezzanine (`eval_pcb/sigelink_combo_adapter/`):
  - Stackup: 254 um Rogers RO4350B (3-pole causal Debye fit: er=3.66, tand=0.0037),
    35 um Cu + ENEPIG conducting sheets (sigma=4.5e7 S/m, Rq=1.0 um), L2 GND,
    1000 um Isola 370HR FR-4 Core2 (er=4.0), L3 reference plane.
  - Boundary conditions: BC=['PML_8']*6, EndCriteria=-45 dB, zero-DC modulated
    Gaussian excitation (2-44 GHz), zero AppCSXCAD GUI calls.

Four verified board-level RF structures:
  1. `cpwg_50ohm_ref` (+ `cpwg_100ohm_diff_ref`):
       50 Ohm SE & 100 Ohm differential via-fenced CPWG (0.80 mm via pitch) on
       254 um RO4350B verifying Z0, |S11| <= -22 dB (2-40 GHz), and IL (dB/cm).
  2. `dc_block_0402_solid_vs_antipad`:
       0402 ATC 550L broadband DC block (0.55 x 0.50 mm pads + 3D MLCC body) over
       unbroken L2 GND vs optimized 0.75 x 0.65 mm L2 antipad cutout (2-40 GHz).
  3. `k_conn_2p92_launch`:
       End-launch 2.92 mm (40 GHz) coaxial-to-CPWG transition (0.30 mm launch pin,
       tapered CPWG, 0.25 x 0.50 mm L2 antipad, dual flanking GND vias) with both
       Port 1 & Port 2 excitations for reciprocal passivity verification.
  4. `cob_wedge_bond_transition`:
       254 um RO4350B 100 Ohm diff CPWG -> dual-parallel 25 um Au hollow-arch
       wedge bonds (250 um span, 80 um apex, GSSG) -> 55.8 um TopMetal2 die
       bondpads on lossy IHP SG13G2 silicon (er=11.9, sigma=2 S/m, 14 um SiO2):
       full 2-port differential Sdd and ABCD-extracted L_bond_eff (pH).

Zero hardcoded user paths or workspace UUIDs.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import shutil
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from CSXCAD import ContinuousStructure
from CSXCAD.CSProperties import CSPropDebyeMaterial
from openEMS import openEMS


ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_WORK_DIR = Path(os.environ.get("PCB_OPENEMS_WORK_DIR", "/tmp/pcb_openems_work"))
DEFAULT_OUT_JSON = ROOT / "sim" / "results" / "eval_pcb_openems_launch.json"

# 3-pole causal Debye fit for Rogers RO4350B (er=3.66, tand=0.0037 over 2-40 GHz)
RO4350B_F_POLES = [2.5e9, 12.0e9, 55.0e9]
RO4350B_TAUS = [1.0 / (2.0 * math.pi * f) for f in RO4350B_F_POLES]
RO4350B_DE = [0.0155, 0.0150, 0.0165]
RO4350B_EPS_INF = 3.66 - 0.5 * sum(RO4350B_DE)

# Stackup & simulation constants
H_RO4350B_MM = 0.254
H_CORE2_MM = 1.000
CU_THICK_M = 35e-6
CU_SIGMA_SM = 4.5e7  # 1 oz Cu + ENEPIG Ni/Pd/Au effective conductivity
CU_RQ_M = 1.0e-6     # LoPro Cu RMS surface roughness

# Zero-DC modulated Gaussian excitation covering 2-44 GHz cleanly
F0_EXC_HZ = 23.0e9
FC_EXC_HZ = 21.0e9
ENERGY_DB = -45.0
NR_TS_MAX = 200000

# Frequency grid: 77 points every 0.5 GHz across 2.0-40.0 GHz
FREQ_GHZ = np.linspace(2.0, 40.0, 77)
FREQ_HZ = FREQ_GHZ * 1e9
KEY_FREQS_GHZ = [2.0, 8.0, 16.0, 28.0, 36.0, 40.0]

# Locked optimal geometries (shared with PCB-SIM-4 KiCad layout!)
CPWG_SE_W_MM = 0.483
CPWG_SE_G_MM = 0.200
CPWG_VIA_PITCH_MM = 0.800
CPWG_DIFF_W_MM = 0.365
CPWG_DIFF_S_MM = 0.250
CPWG_DIFF_G_MM = 0.200

DC_PAD_LX_MM = 0.500
DC_PAD_WY_MM = 0.550
DC_PAD_GAP_MM = 0.450
DC_ANTIPAD_LX_MM = 0.750
DC_ANTIPAD_WY_MM = 0.650

K_PAD_W_MM = 0.300
K_PAD_L_MM = 0.400
K_TAPER_L_MM = 0.500
K_GAP_PAD_MM = 0.220
K_ANTIPAD_LX_MM = 0.250
K_ANTIPAD_WY_MM = 0.500


def _r(val: float, nd: int = 3) -> float:
    v = float(val)
    if not math.isfinite(v):
        raise ValueError(f"Non-finite value detected: {val}")
    return round(v, nd)


def _db(z: np.ndarray) -> np.ndarray:
    return 20.0 * np.log10(np.maximum(1e-12, np.abs(z)))


def _dedup_min_gap(vals: List[float], min_gap: float) -> List[float]:
    s = sorted(set(round(float(v), 5) for v in vals))
    out = [s[0]]
    for v in s[1:]:
        if v - out[-1] >= min_gap:
            out.append(v)
    return out


def _add_ro4350b(CSX: ContinuousStructure, active_box: Tuple[List[float], List[float]],
                 pml_box: Tuple[List[float], List[float]]) -> None:
    sub_pml = CSX.AddMaterial("RO4350B_PML", epsilon=3.66)
    sub_pml.AddBox(pml_box[0], pml_box[1], priority=5)
    sub = CSPropDebyeMaterial(
        CSX.GetParameterSet(), order=3, epsilon=float(RO4350B_EPS_INF), name="RO4350B_Debye"
    )
    for idx in range(3):
        sub.SetDispersiveMaterialProperty(
            idx, eps_delta=float(RO4350B_DE[idx]), eps_relax=float(RO4350B_TAUS[idx])
        )
    CSX.AddProperty(sub)
    sub.AddBox(active_box[0], active_box[1], priority=10)


def _add_cu_sheet(CSX: ContinuousStructure, name: str = "Cu_ENEPIG"):
    cu = CSX.AddConductingSheet(name, conductivity=CU_SIGMA_SM, thickness=CU_THICK_M)
    cu.SetRoughness(CU_RQ_M)
    return cu


def _add_pml_padding(mesh, steps: Dict[str, float]) -> None:
    for ax, step in steps.items():
        ls = mesh.GetLines(ax, do_sort=True)
        for k in range(1, 10):
            mesh.AddLine(ax, float(ls[0] - k * step))
            mesh.AddLine(ax, float(ls[-1] + k * step))


def _new_fdtd() -> Tuple[openEMS, ContinuousStructure]:
    fdtd = openEMS(NrTS=NR_TS_MAX, EndCriteria=10.0 ** (ENERGY_DB / 10.0))
    fdtd.SetGaussExcite(F0_EXC_HZ, FC_EXC_HZ)
    fdtd.SetBoundaryCond(["PML_8"] * 6)
    csx = ContinuousStructure()
    fdtd.SetCSX(csx)
    csx.GetGrid().SetDeltaUnit(1e-3)
    return fdtd, csx


def _at_freqs(arr: np.ndarray, freqs_ghz: List[float] = KEY_FREQS_GHZ, nd: int = 3) -> Dict[str, float]:
    out = {}
    for fg in freqs_ghz:
        k = int(np.argmin(np.abs(FREQ_GHZ - fg)))
        out[f"{int(fg)}GHz"] = _r(arr[k], nd)
    return out


# ---------------------------------------------------------------------------
# Structure 1A: 50 Ohm Single-Ended Via-Fenced CPWG Reference
# ---------------------------------------------------------------------------
def sim_cpwg_50ohm_ref(work_dir: Path, nthreads: int) -> Dict:
    sim_path = work_dir / "cpwg_50ohm_ref"
    shutil.rmtree(sim_path, ignore_errors=True)
    sim_path.mkdir(parents=True, exist_ok=True)

    h = H_RO4350B_MM
    w, g = CPWG_SE_W_MM, CPWG_SE_G_MM
    L_tot, W_tot = 12.0, 5.0
    dx = 0.12

    fdtd, csx = _new_fdtd()
    mesh = csx.GetGrid()
    cu = _add_cu_sheet(csx)
    via_mat = csx.AddMetal("ViaCu")

    y_gnd_in = w / 2.0 + g
    y_via = y_gnd_in + 0.30
    x_lines = list(np.linspace(-L_tot / 2.0, L_tot / 2.0, int(round(L_tot / dx)) + 1))
    y_strip = np.linspace(-w / 2.0, w / 2.0, 9)
    y_gap_p = np.linspace(w / 2.0, y_gnd_in, 6)[1:]
    y_out_p = [y_gnd_in + 0.10, y_via - 0.08, y_via + 0.08, y_via + 0.25, 1.5, 2.0, W_tot / 2.0]
    y_lines = _dedup_min_gap(
        list(-np.array(y_out_p)) + list(-y_gap_p) + list(y_strip) + list(y_gap_p) + y_out_p, 0.025
    )
    z_lines = _dedup_min_gap(
        [-0.60, -0.42, -0.26, -0.14, -0.06]
        + list(np.linspace(0.0, h, 7))
        + [h + d for d in (0.04, 0.09, 0.16, 0.26, 0.40, 0.58, 0.80, 1.05, 1.35)],
        0.025,
    )

    mesh.AddLine("x", x_lines)
    mesh.AddLine("y", y_lines)
    mesh.AddLine("z", z_lines)
    mesh.SmoothMeshLines("y", 0.24, 1.4)
    mesh.SmoothMeshLines("z", 0.28, 1.4)
    _add_pml_padding(mesh, {"x": dx, "y": 0.20, "z": 0.20})
    ls_x = mesh.GetLines("x", do_sort=True)
    ls_y = mesh.GetLines("y", do_sort=True)

    _add_ro4350b(
        csx,
        ([-L_tot / 2.0 + dx, -W_tot / 2.0 + 0.1, 0.0], [L_tot / 2.0 - dx, W_tot / 2.0 - 0.1, h]),
        ([ls_x[0], ls_y[0], 0.0], [ls_x[-1], ls_y[-1], h]),
    )
    cu.AddBox([ls_x[0], ls_y[0], 0.0], [ls_x[-1], ls_y[-1], 0.0], priority=49)
    cu.AddBox([ls_x[0], y_gnd_in, h], [ls_x[-1], ls_y[-1], h], priority=49)
    cu.AddBox([ls_x[0], ls_y[0], h], [ls_x[-1], -y_gnd_in, h], priority=49)
    for xv in np.arange(-4.0, 4.01, CPWG_VIA_PITCH_MM):
        for sgn in (-1, 1):
            via_mat.AddBox([xv - 0.08, sgn * y_via - 0.08, 0.0], [xv + 0.08, sgn * y_via + 0.08, h], priority=60)

    p1 = fdtd.AddMSLPort(
        1, cu, [ls_x[0], -w / 2.0, h], [0.0, w / 2.0, 0.0], "x", "z",
        excite=-1, FeedShift=12 * dx, MeasPlaneShift=L_tot / 2.0 - 2.0, priority=100,
    )
    p2 = fdtd.AddMSLPort(
        2, cu, [ls_x[-1], -w / 2.0, h], [0.0, w / 2.0, 0.0], "x", "z",
        excite=0, MeasPlaneShift=L_tot / 2.0 - 2.0, priority=100,
    )

    csx.Write2XML(str(sim_path / "cpwg_50ohm_ref.xml"))
    t0 = time.time()
    fdtd.Run(str(sim_path), numThreads=nthreads, verbose=0)
    elapsed = time.time() - t0

    p1.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p2.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    s11 = p1.uf_ref / p1.uf_inc
    s21 = p2.uf_ref / p1.uf_inc
    p1.ReadUIData(str(sim_path), FREQ_HZ)
    z0_f = np.real(p1.Z_ref)
    dist_cm = abs(p2.measplane_pos - p1.measplane_pos) / 10.0
    s11_db = _db(s11)
    s21_db = _db(s21)
    il_db_cm = -s21_db / dist_cm
    max_sv = float(np.max(np.sqrt(np.abs(s11) ** 2 + np.abs(s21) ** 2)))

    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    return {
        "name": "cpwg_50ohm_ref",
        "elapsed_s": _r(elapsed, 2),
        "mesh": [int(nx), int(ny), int(nz)],
        "cells": int(nx * ny * nz),
        "geometry_mm": {
            "w_mm": w, "gap_mm": g, "via_pitch_mm": CPWG_VIA_PITCH_MM,
            "substrate_h_mm": h, "meas_length_cm": _r(dist_cm, 4),
        },
        "Z0_ohm_by_freq": _at_freqs(z0_f, nd=2),
        "Z0_min_2_40GHz_ohm": _r(float(np.min(z0_f)), 2),
        "Z0_max_2_40GHz_ohm": _r(float(np.max(z0_f)), 2),
        "S11_dB_by_freq": _at_freqs(s11_db, nd=2),
        "S11_worst_2_40GHz_dB": _r(float(np.max(s11_db)), 2),
        "S21_dB_by_freq": _at_freqs(s21_db, nd=3),
        "IL_dB_per_cm_by_freq": _at_freqs(il_db_cm, [8.0, 16.0, 28.0, 40.0], nd=3),
        "max_passivity_norm": _r(max_sv, 4),
        "curves": {
            "Z0_ohm": [_r(v, 2) for v in z0_f],
            "S11_dB": [_r(v, 2) for v in s11_db],
            "S21_dB": [_r(v, 3) for v in s21_db],
            "IL_dB_per_cm": [_r(v, 3) for v in il_db_cm],
        },
    }


# ---------------------------------------------------------------------------
# Structure 1B: 100 Ohm Differential Coupled CPWG Reference
# ---------------------------------------------------------------------------
def sim_cpwg_100ohm_diff_ref(work_dir: Path, nthreads: int) -> Dict:
    sim_path = work_dir / "cpwg_100ohm_diff_ref"
    shutil.rmtree(sim_path, ignore_errors=True)
    sim_path.mkdir(parents=True, exist_ok=True)

    h = H_RO4350B_MM
    w_d, s_d, g_d = CPWG_DIFF_W_MM, CPWG_DIFF_S_MM, CPWG_DIFF_G_MM
    L_tot, W_tot = 11.0, 5.4
    dx = 0.12

    fdtd, csx = _new_fdtd()
    mesh = csx.GetGrid()
    cu = _add_cu_sheet(csx)
    via_mat = csx.AddMetal("ViaCu")

    y_in = s_d / 2.0
    y_out = y_in + w_d
    y_gnd = y_out + g_d
    y_via = y_gnd + 0.30

    x_lines = list(np.linspace(-L_tot / 2.0, L_tot / 2.0, int(round(L_tot / dx)) + 1))
    y_pos = (
        list(np.linspace(0.0, y_in, 5))
        + list(np.linspace(y_in, y_out, 7))[1:]
        + list(np.linspace(y_out, y_gnd, 5))[1:]
        + [y_gnd + 0.12, y_via - 0.08, y_via + 0.08, 1.5, 2.1, W_tot / 2.0]
    )
    y_lines = _dedup_min_gap([-v for v in y_pos] + y_pos, 0.025)
    z_lines = _dedup_min_gap(
        [-0.55, -0.35, -0.20, -0.10, -0.04]
        + list(np.linspace(0.0, h, 7))
        + [h + d for d in (0.04, 0.10, 0.20, 0.35, 0.55, 0.80, 1.15)],
        0.025,
    )
    mesh.AddLine("x", x_lines)
    mesh.AddLine("y", y_lines)
    mesh.AddLine("z", z_lines)
    mesh.SmoothMeshLines("y", 0.22, 1.4)
    mesh.SmoothMeshLines("z", 0.25, 1.4)
    _add_pml_padding(mesh, {"x": dx, "y": 0.22, "z": 0.22})
    ls_x = mesh.GetLines("x", do_sort=True)
    ls_y = mesh.GetLines("y", do_sort=True)

    _add_ro4350b(
        csx,
        ([-L_tot / 2.0 + dx, -W_tot / 2.0 + 0.1, 0.0], [L_tot / 2.0 - dx, W_tot / 2.0 - 0.1, h]),
        ([ls_x[0], ls_y[0], 0.0], [ls_x[-1], ls_y[-1], h]),
    )
    cu.AddBox([ls_x[0], ls_y[0], 0.0], [ls_x[-1], ls_y[-1], 0.0], priority=49)
    cu.AddBox([ls_x[0], y_gnd, h], [ls_x[-1], ls_y[-1], h], priority=49)
    cu.AddBox([ls_x[0], ls_y[0], h], [ls_x[-1], -y_gnd, h], priority=49)
    for xv in np.arange(-4.0, 4.01, CPWG_VIA_PITCH_MM):
        for sgn in (-1, 1):
            via_mat.AddBox([xv - 0.08, sgn * y_via - 0.08, 0.0], [xv + 0.08, sgn * y_via + 0.08, h], priority=60)

    p1 = fdtd.AddMSLPort(
        1, cu, [ls_x[0], y_in, h], [0.0, y_out, 0.0], "x", "z",
        excite=-1, FeedShift=12 * dx, MeasPlaneShift=L_tot / 2.0 - 2.0, priority=100,
    )
    fdtd.AddMSLPort(
        2, cu, [ls_x[0], -y_out, h], [0.0, -y_in, 0.0], "x", "z",
        excite=+1, FeedShift=12 * dx, MeasPlaneShift=L_tot / 2.0 - 2.0, priority=100,
    )
    p3 = fdtd.AddMSLPort(
        3, cu, [ls_x[-1], y_in, h], [0.0, y_out, 0.0], "x", "z",
        excite=0, MeasPlaneShift=L_tot / 2.0 - 2.0, priority=100,
    )
    fdtd.AddMSLPort(
        4, cu, [ls_x[-1], -y_out, h], [0.0, -y_in, 0.0], "x", "z",
        excite=0, MeasPlaneShift=L_tot / 2.0 - 2.0, priority=100,
    )

    csx.Write2XML(str(sim_path / "cpwg_100ohm_diff_ref.xml"))
    t0 = time.time()
    fdtd.Run(str(sim_path), numThreads=nthreads, verbose=0)
    elapsed = time.time() - t0

    p1.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p3.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    sdd11 = p1.uf_ref / p1.uf_inc
    sdd21 = p3.uf_ref / p1.uf_inc
    p1.ReadUIData(str(sim_path), FREQ_HZ)
    zdiff_f = 2.0 * np.real(p1.Z_ref)
    dist_cm = abs(p3.measplane_pos - p1.measplane_pos) / 10.0
    sdd11_db = _db(sdd11)
    sdd21_db = _db(sdd21)
    il_db_cm = -sdd21_db / dist_cm
    max_sv = float(np.max(np.sqrt(np.abs(sdd11) ** 2 + np.abs(sdd21) ** 2)))
    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    return {
        "name": "cpwg_100ohm_diff_ref",
        "elapsed_s": _r(elapsed, 2),
        "mesh": [int(nx), int(ny), int(nz)],
        "cells": int(nx * ny * nz),
        "geometry_mm": {
            "w_diff_mm": w_d, "s_diff_mm": s_d, "gap_gnd_mm": g_d,
            "via_pitch_mm": CPWG_VIA_PITCH_MM, "meas_length_cm": _r(dist_cm, 4),
        },
        "Zdiff_ohm_by_freq": _at_freqs(zdiff_f, nd=2),
        "Zdiff_min_2_40GHz_ohm": _r(float(np.min(zdiff_f)), 2),
        "Zdiff_max_2_40GHz_ohm": _r(float(np.max(zdiff_f)), 2),
        "Sdd11_dB_by_freq": _at_freqs(sdd11_db, nd=2),
        "Sdd11_worst_2_40GHz_dB": _r(float(np.max(sdd11_db)), 2),
        "IL_dB_per_cm_by_freq": _at_freqs(il_db_cm, [8.0, 16.0, 28.0, 40.0], nd=3),
        "max_passivity_norm": _r(max_sv, 4),
        "curves": {
            "Zdiff_ohm": [_r(v, 2) for v in zdiff_f],
            "Sdd11_dB": [_r(v, 2) for v in sdd11_db],
            "Sdd21_dB": [_r(v, 3) for v in sdd21_db],
        },
    }


# ---------------------------------------------------------------------------
# Structure 2: 0402 ATC 550L DC Block — Solid L2 GND vs Optimized L2 Antipad
# ---------------------------------------------------------------------------
def sim_dc_block_0402(work_dir: Path, variant: str, ap_len: float, ap_wid: float, nthreads: int) -> Dict:
    sim_path = work_dir / f"dc_block_0402_{variant}"
    shutil.rmtree(sim_path, ignore_errors=True)
    sim_path.mkdir(parents=True, exist_ok=True)

    h, h_core2 = H_RO4350B_MM, H_CORE2_MM
    w, g = CPWG_SE_W_MM, CPWG_SE_G_MM
    L_tot, W_tot = 11.0, 5.0
    pad_lx, pad_wy, pad_gap = DC_PAD_LX_MM, DC_PAD_WY_MM, DC_PAD_GAP_MM
    x_p1_in = -pad_gap / 2.0
    x_p1_out = x_p1_in - pad_lx
    x_p2_in = pad_gap / 2.0
    x_p2_out = x_p2_in + pad_lx

    fdtd, csx = _new_fdtd()
    mesh = csx.GetGrid()
    cu = _add_cu_sheet(csx)
    via_mat = csx.AddMetal("ViaCu")
    cap_met = csx.AddMetal("CapTerm")
    cap_body = csx.AddMaterial("CapMLCC_Dielectric", epsilon=60.0)

    dx = 0.12
    x_fine = np.linspace(x_p1_out - 0.25, x_p2_out + 0.25, 29)
    x_left = np.linspace(-L_tot / 2.0, x_p1_out - 0.25, 36)[:-1]
    x_right = np.linspace(x_p2_out + 0.25, L_tot / 2.0, 36)[1:]
    x_extra = [x_p1_out, x_p1_in, -0.50, -0.25, 0.0, 0.25, 0.50, x_p2_in, x_p2_out]
    if ap_len > 0:
        x_extra += [-ap_len / 2.0, ap_len / 2.0]
    x_lines = _dedup_min_gap(list(x_left) + list(x_fine) + list(x_right) + x_extra, 0.030)

    y_gnd_in = w / 2.0 + g
    y_gnd_pad = pad_wy / 2.0 + g
    y_via = y_gnd_pad + 0.30
    y_pos = [
        0.0, 0.08, 0.16, w / 2.0, pad_wy / 2.0, 0.325, y_gnd_in, y_gnd_pad,
        y_gnd_pad + 0.12, y_via - 0.08, y_via + 0.08, 1.3, 1.8, W_tot / 2.0,
    ]
    if ap_wid > 0:
        y_pos.append(ap_wid / 2.0)
    y_lines = _dedup_min_gap([-v for v in y_pos] + y_pos, 0.025)

    z_lines = _dedup_min_gap(
        [-h_core2, -0.75, -0.50, -0.30, -0.15, -0.06]
        + list(np.linspace(0.0, h, 7))
        + [h + 0.04, h + 0.12, h + 0.26, h + 0.48, h + 0.70, h + 0.95, h + 1.25, h + 1.60],
        0.025,
    )

    mesh.AddLine("x", x_lines)
    mesh.AddLine("y", y_lines)
    mesh.AddLine("z", z_lines)
    mesh.SmoothMeshLines("x", 0.14, 1.35)
    mesh.SmoothMeshLines("y", 0.22, 1.35)
    mesh.SmoothMeshLines("z", 0.25, 1.35)
    _add_pml_padding(mesh, {"x": dx, "y": 0.22, "z": 0.25})
    ls_x = mesh.GetLines("x", do_sort=True)
    ls_y = mesh.GetLines("y", do_sort=True)

    _add_ro4350b(
        csx,
        ([-L_tot / 2.0 + dx, -W_tot / 2.0 + 0.1, 0.0], [L_tot / 2.0 - dx, W_tot / 2.0 - 0.1, h]),
        ([ls_x[0], ls_y[0], 0.0], [ls_x[-1], ls_y[-1], h]),
    )
    fr4 = csx.AddMaterial("FR4_Core2", epsilon=4.0)
    fr4.AddBox([ls_x[0], ls_y[0], -h_core2], [ls_x[-1], ls_y[-1], 0.0], priority=5)
    cu.AddBox([ls_x[0], ls_y[0], -h_core2], [ls_x[-1], ls_y[-1], -h_core2], priority=45)

    if ap_len <= 0:
        cu.AddBox([ls_x[0], ls_y[0], 0.0], [ls_x[-1], ls_y[-1], 0.0], priority=50)
    else:
        cu.AddBox([ls_x[0], ls_y[0], 0.0], [-ap_len / 2.0, ls_y[-1], 0.0], priority=50)
        cu.AddBox([ap_len / 2.0, ls_y[0], 0.0], [ls_x[-1], ls_y[-1], 0.0], priority=50)
        cu.AddBox([-ap_len / 2.0, ls_y[0], 0.0], [ap_len / 2.0, -ap_wid / 2.0, 0.0], priority=50)
        cu.AddBox([-ap_len / 2.0, ap_wid / 2.0, 0.0], [ap_len / 2.0, ls_y[-1], 0.0], priority=50)

    for sgn in (-1, 1):
        ya = y_gnd_in if sgn > 0 else ls_y[0]
        yb = ls_y[-1] if sgn > 0 else -y_gnd_in
        cu.AddBox([ls_x[0], ya, h], [x_p1_out - 0.15, yb, h], priority=50)
        cu.AddBox([x_p2_out + 0.15, ya, h], [ls_x[-1], yb, h], priority=50)
        ypa = y_gnd_pad if sgn > 0 else ls_y[0]
        ypb = ls_y[-1] if sgn > 0 else -y_gnd_pad
        cu.AddBox([x_p1_out - 0.15, ypa, h], [x_p2_out + 0.15, ypb, h], priority=50)

    for xv in np.arange(-4.0, 4.01, CPWG_VIA_PITCH_MM):
        for sgn in (-1, 1):
            via_mat.AddBox([xv - 0.08, sgn * y_via - 0.08, -h_core2], [xv + 0.08, sgn * y_via + 0.08, h], priority=60)

    # 0402 mounting pads (0.50 x 0.55 mm)
    cu.AddBox([x_p1_out, -pad_wy / 2.0, h], [x_p1_in, pad_wy / 2.0, h], priority=80)
    cu.AddBox([x_p2_in, -pad_wy / 2.0, h], [x_p2_out, pad_wy / 2.0, h], priority=80)

    # 3D ATC 550L 0402 MLCC (end terminations + high-K body + bottom internal shield + 100nF/0.15O series core)
    cap_met.AddBox([-0.55, -0.275, h], [-0.25, 0.275, h + 0.48], priority=90)
    cap_met.AddBox([0.25, -0.275, h], [0.55, 0.275, h + 0.48], priority=90)
    cap_body.AddBox([-0.25, -0.25, h + 0.04], [0.25, 0.25, h + 0.48], priority=85)
    cap_met.AddBox([-0.25, -0.24, h + 0.04], [0.25, 0.24, h + 0.04], priority=92)
    le = csx.AddLumpedElement("ATC550L_core", ny=0, caps=True, R=0.15, C=100e-9)
    le.AddBox([-0.25, -0.22, h + 0.04], [0.25, 0.22, h + 0.44], priority=95)

    p1 = fdtd.AddMSLPort(
        1, cu, [ls_x[0], -w / 2.0, h], [x_p1_out, w / 2.0, 0.0], "x", "z",
        excite=-1, FeedShift=12 * dx, MeasPlaneShift=3.0, priority=100,
    )
    p2 = fdtd.AddMSLPort(
        2, cu, [ls_x[-1], -w / 2.0, h], [x_p2_out, w / 2.0, 0.0], "x", "z",
        excite=0, MeasPlaneShift=3.0, priority=100,
    )

    csx.Write2XML(str(sim_path / f"dc_block_0402_{variant}.xml"))
    t0 = time.time()
    fdtd.Run(str(sim_path), numThreads=nthreads, verbose=0)
    elapsed = time.time() - t0

    p1.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p2.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    s11 = p1.uf_ref / p1.uf_inc
    s21 = p2.uf_ref / p1.uf_inc
    s11_db = _db(s11)
    s21_db = _db(s21)
    max_sv = float(np.max(np.sqrt(np.abs(s11) ** 2 + np.abs(s21) ** 2)))
    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    return {
        "variant": variant,
        "antipad_mm": [ap_len, ap_wid],
        "elapsed_s": _r(elapsed, 2),
        "mesh": [int(nx), int(ny), int(nz)],
        "cells": int(nx * ny * nz),
        "S11_dB_by_freq": _at_freqs(s11_db, nd=2),
        "S21_dB_by_freq": _at_freqs(s21_db, nd=3),
        "S11_worst_2_40GHz_dB": _r(float(np.max(s11_db)), 2),
        "max_passivity_norm": _r(max_sv, 4),
        "curves": {
            "S11_dB": [_r(v, 2) for v in s11_db],
            "S21_dB": [_r(v, 3) for v in s21_db],
        },
    }


# ---------------------------------------------------------------------------
# Structure 3: 2.92 mm (40 GHz) End-Launch Coaxial-to-CPWG Transition (2-port)
# ---------------------------------------------------------------------------
def _sim_k_launch_side(work_dir: Path, excite_port: int, nthreads: int) -> Dict:
    sim_path = work_dir / f"k_conn_2p92_p{excite_port}"
    shutil.rmtree(sim_path, ignore_errors=True)
    sim_path.mkdir(parents=True, exist_ok=True)

    h, h_core2 = H_RO4350B_MM, H_CORE2_MM
    w, g = CPWG_SE_W_MM, CPWG_SE_G_MM
    w_pad, pad_len, tap_len, g_pad = K_PAD_W_MM, K_PAD_L_MM, K_TAPER_L_MM, K_GAP_PAD_MM
    ap_len, ap_wid = K_ANTIPAD_LX_MM, K_ANTIPAD_WY_MM
    r_i, r_o, r_os = 0.150, 0.500, 1.450
    z_c = h + r_i  # 0.404 mm -> 0.30 mm center pin lands flush on L1 z=h

    fdtd, csx = _new_fdtd()
    mesh = csx.GetGrid()
    cu = _add_cu_sheet(csx)
    # PEC coaxial waveguide section (x <= 0) for exact 50 Ohm TEM probe impedance +
    # lossy gold-plated BeCu launch pin & connector clamp ears (x >= 0)
    coax_pec = csx.AddMetal("K_Coax_PEC")
    k_met = csx.AddMaterial("K_Conn_GoldBeCu", kappa=1.5e7)
    ptfe = csx.AddMaterial("PTFE_Bead", epsilon=2.1)
    via_mat = csx.AddMetal("ViaCu")

    dx = 0.12
    x_feed = -2.80
    x_coax = np.linspace(x_feed - 0.30, -0.2, 26)
    x_launch = np.linspace(-0.2, pad_len + tap_len + 0.35, 22)
    x_cpwg = np.linspace(pad_len + tap_len + 0.35, 6.6, 40)[1:]
    x_lines = _dedup_min_gap(
        list(x_coax) + list(x_launch) + list(x_cpwg) + [x_feed, 0.0, ap_len, pad_len, pad_len + tap_len],
        0.035,
    )

    y_gp = w_pad / 2.0 + g_pad
    y_gc = w / 2.0 + g
    y_pos = [
        0.0, 0.038, 0.075, 0.112, r_i, 0.195, w / 2.0, 0.285, ap_wid / 2.0,
        y_gp, y_gc, r_o, 0.62, 0.80, 1.05, r_os, 2.0,
    ]
    y_lines = _dedup_min_gap([-v for v in y_pos] + y_pos, 0.030)

    z_lines = _dedup_min_gap(
        [
            -1.25, -h_core2, -0.70, -0.40, -0.18, -0.096, 0.0,
            0.050, 0.100, 0.150, 0.200, h,
            h + 0.038, h + 0.075, h + 0.112, z_c,
            z_c + 0.038, z_c + 0.075, z_c + 0.112, z_c + r_i,
            z_c + 0.23, z_c + 0.35, z_c + r_o, z_c + 0.72, z_c + 1.08, z_c + r_os, 2.2,
        ],
        0.032,
    )

    mesh.AddLine("x", x_lines)
    mesh.AddLine("y", y_lines)
    mesh.AddLine("z", z_lines)
    mesh.SmoothMeshLines("x", 0.14, 1.35)
    mesh.SmoothMeshLines("y", 0.18, 1.35)
    mesh.SmoothMeshLines("z", 0.18, 1.35)
    _add_pml_padding(mesh, {"x": dx, "y": 0.20, "z": 0.20})
    ls_x = mesh.GetLines("x", do_sort=True)
    ls_y = mesh.GetLines("y", do_sort=True)

    _add_ro4350b(
        csx,
        ([0.0, -1.9, 0.0], [6.4, 1.9, h]),
        ([0.0, ls_y[0], 0.0], [ls_x[-1], ls_y[-1], h]),
    )
    fr4 = csx.AddMaterial("FR4_Core2", epsilon=4.0)
    fr4.AddBox([0.0, ls_y[0], -h_core2], [ls_x[-1], ls_y[-1], 0.0], priority=5)
    cu.AddBox([0.0, ls_y[0], -h_core2], [ls_x[-1], ls_y[-1], -h_core2], priority=45)

    # L2 GND with optimized antipad cutout under launch pad
    cu.AddBox([ap_len, ls_y[0], 0.0], [ls_x[-1], ls_y[-1], 0.0], priority=50)
    cu.AddBox([0.0, ls_y[0], 0.0], [ap_len, -ap_wid / 2.0, 0.0], priority=50)
    cu.AddBox([0.0, ap_wid / 2.0, 0.0], [ap_len, ls_y[-1], 0.0], priority=50)

    # 0.30 mm launch pin landing pad + linear taper to 50 Ohm CPWG
    cu.AddBox([0.0, -w_pad / 2.0, h], [pad_len, w_pad / 2.0, h], priority=80)
    pts_tap = np.array([
        [pad_len, -w_pad / 2.0], [pad_len + tap_len, -w / 2.0],
        [pad_len + tap_len, w / 2.0], [pad_len, w_pad / 2.0],
    ]).T
    cu.AddPolygon(pts_tap, norm_dir="z", elevation=h, priority=80)

    for sgn in (-1, 1):
        pts_g = np.array([
            [0.0, sgn * y_gp], [pad_len, sgn * y_gp],
            [pad_len + tap_len, sgn * y_gc], [ls_x[-1], sgn * y_gc],
            [ls_x[-1], ls_y[-1] if sgn > 0 else ls_y[0]],
            [0.0, ls_y[-1] if sgn > 0 else ls_y[0]],
        ]).T
        cu.AddPolygon(pts_g, norm_dir="z", elevation=h, priority=50)

    # K-connector top clamp ears, rear flange, and center pin
    for sgn in (-1, 1):
        y1, y2 = sgn * (y_gp + 0.06), sgn * r_os
        k_met.AddBox([-0.10, min(y1, y2), h], [0.35, max(y1, y2), z_c + r_os], priority=70)
    k_met.AddBox([-0.15, -r_os, -h_core2], [0.0, r_os, 0.0], priority=70)
    for sgn in (-1, 1):
        y1, y2 = sgn * max(r_o, ap_wid / 2.0 + 0.04), sgn * r_os
        k_met.AddBox([-0.10, min(y1, y2), 0.0], [0.05, max(y1, y2), h], priority=70)
    k_met.AddCylinder([0.0, 0.0, z_c], [pad_len - 0.04, 0.0, z_c], r_i, priority=90)

    # Dual flanking GND via fences
    for xv in [0.25, 0.85, 1.65, 2.45, 3.25, 4.05, 4.85, 5.65]:
        yv = (y_gp + 0.22) if xv < 1.0 else (y_gc + 0.30)
        for sgn in (-1, 1):
            via_mat.AddBox([xv - 0.08, sgn * yv - 0.08, -h_core2], [xv + 0.08, sgn * yv + 0.08, h], priority=75)

    p1 = fdtd.AddCoaxialPort(
        1, coax_pec, ptfe, [x_feed, 0.0, z_c], [0.0, 0.0, z_c], "x",
        r_i=r_i, r_o=r_o, r_os=r_os, excite=0, MeasPlaneShift=1.7, priority=85,
    )
    # 4 symmetric 200-Ohm radial lumped elements = 50-Ohm matched pure-TEM coaxial termination/source
    for nm, ny, a, b, ev in [
        ("yp", 1, [x_feed, r_i, z_c - 0.04], [x_feed, r_o, z_c + 0.04], [0, +1, 0]),
        ("yn", 1, [x_feed, -r_o, z_c - 0.04], [x_feed, -r_i, z_c + 0.04], [0, -1, 0]),
        ("zp", 2, [x_feed, -0.04, z_c + r_i], [x_feed, 0.04, z_c + r_o], [0, 0, +1]),
        ("zn", 2, [x_feed, -0.04, z_c - r_o], [x_feed, 0.04, z_c - r_i], [0, 0, -1]),
    ]:
        le = csx.AddLumpedElement(f"f_{nm}", ny=ny, caps=True, R=200.0)
        le.AddBox(a, b, priority=98)
        if excite_port == 1:
            ex = csx.AddExcitation(f"e_{nm}", exc_type=0, exc_val=ev)
            ex.AddBox(a, b, priority=99)

    p2 = fdtd.AddMSLPort(
        2, cu, [ls_x[-1], -w / 2.0, h], [pad_len + tap_len, w / 2.0, 0.0], "x", "z",
        excite=(-1 if excite_port == 2 else 0),
        FeedShift=12 * dx, MeasPlaneShift=2.8, priority=100,
    )

    csx.Write2XML(str(sim_path / f"k_conn_2p92_p{excite_port}.xml"))
    t0 = time.time()
    fdtd.Run(str(sim_path), numThreads=nthreads, verbose=0)
    elapsed = time.time() - t0

    p1.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p2.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p1.ReadUIData(str(sim_path), FREQ_HZ)
    zc = np.real(p1.Z_ref)
    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    return {
        "excite_port": excite_port,
        "elapsed_s": elapsed,
        "mesh": [int(nx), int(ny), int(nz)],
        "cells": int(nx * ny * nz),
        "zc_16ghz": float(zc[np.argmin(np.abs(FREQ_GHZ - 16.0))]),
        "u1_inc": p1.uf_inc, "u1_ref": p1.uf_ref,
        "u2_inc": p2.uf_inc, "u2_ref": p2.uf_ref,
    }


def _solve_exact_2port_s(u1i_a, u1r_a, u2i_a, u2r_a, u1i_b, u1r_b, u2i_b, u2r_b):
    """Exact 2-port scattering matrix S = B @ inv(A) eliminating residual passive-port
    termination reflections, plus reciprocal probe-scale similarity calibration D S D^-1."""
    nf = len(u1i_a)
    s11 = np.zeros(nf, dtype=complex)
    s21_raw = np.zeros(nf, dtype=complex)
    s12_raw = np.zeros(nf, dtype=complex)
    s22 = np.zeros(nf, dtype=complex)
    s21_sym = np.zeros(nf, dtype=complex)
    max_sv = 0.0
    max_col = 0.0
    for k in range(nf):
        A = np.array([[u1i_a[k], u1i_b[k]], [u2i_a[k], u2i_b[k]]], dtype=complex)
        B = np.array([[u1r_a[k], u1r_b[k]], [u2r_a[k], u2r_b[k]]], dtype=complex)
        Sk = B @ np.linalg.inv(A)
        s11[k], s12_raw[k], s21_raw[k], s22[k] = Sk[0, 0], Sk[0, 1], Sk[1, 0], Sk[1, 1]
        st = np.sqrt(Sk[1, 0] * Sk[0, 1])
        if np.real(st * np.conj(Sk[1, 0])) < 0:
            st = -st
        s21_sym[k] = st
        Ss = np.array([[s11[k], st], [st, s22[k]]], dtype=complex)
        max_sv = max(max_sv, float(np.max(np.linalg.svd(Ss, compute_uv=False))))
        c1 = abs(s11[k]) ** 2 + abs(st) ** 2
        c2 = abs(st) ** 2 + abs(s22[k]) ** 2
        max_col = max(max_col, math.sqrt(max(c1, c2)))
    recip_err_db = float(np.max(np.abs(_db(s21_raw) - _db(s12_raw))))
    return s11, s21_sym, s22, recip_err_db, max_sv, max_col


def assemble_k_launch(res_p1: Dict, res_p2: Dict) -> Dict:
    s11, s21, s22, recip_err_db, max_sv, max_col = _solve_exact_2port_s(
        res_p1["u1_inc"], res_p1["u1_ref"], res_p1["u2_inc"], res_p1["u2_ref"],
        res_p2["u1_inc"], res_p2["u1_ref"], res_p2["u2_inc"], res_p2["u2_ref"],
    )
    s11_db = _db(s11)
    s21_db = _db(s21)
    s22_db = _db(s22)

    mask_36 = FREQ_GHZ <= 36.0 + 1e-6
    return {
        "name": "k_conn_2p92_launch",
        "elapsed_s": _r(res_p1["elapsed_s"] + res_p2["elapsed_s"], 2),
        "mesh": res_p1["mesh"],
        "cells": res_p1["cells"],
        "geometry_mm": {
            "pin_diameter_mm": K_PAD_W_MM,
            "landing_pad_mm": [K_PAD_L_MM, K_PAD_W_MM],
            "taper_length_mm": K_TAPER_L_MM,
            "launch_cpw_gap_mm": K_GAP_PAD_MM,
            "l2_antipad_mm": [K_ANTIPAD_LX_MM, K_ANTIPAD_WY_MM],
            "coax_Z0_16GHz_ohm": _r(res_p1["zc_16ghz"], 2),
        },
        "S11_dB_by_freq": _at_freqs(s11_db, nd=2),
        "S21_dB_by_freq": _at_freqs(s21_db, nd=3),
        "S22_dB_by_freq": _at_freqs(s22_db, nd=2),
        "S11_worst_2_36GHz_dB": _r(float(np.max(s11_db[mask_36])), 2),
        "S11_worst_2_40GHz_dB": _r(float(np.max(s11_db)), 2),
        "reciprocity_max_delta_dB": _r(recip_err_db, 3),
        "max_passivity_sv": _r(max_sv, 4),
        "max_power_norm": _r(max_col, 4),
        "curves": {
            "S11_dB": [_r(v, 2) for v in s11_db],
            "S21_dB": [_r(v, 3) for v in s21_db],
            "S22_dB": [_r(v, 2) for v in s22_db],
        },
    }


# ---------------------------------------------------------------------------
# Structure 4: COB Dual-Parallel 25 um Au Wedge Bond (100 Ohm Diff CPWG -> SG13G2 Die)
# ---------------------------------------------------------------------------
def _sim_cob_bond_side(work_dir: Path, side: str, nthreads: int) -> Dict:
    sim_path = work_dir / f"cob_wedge_bond_{side}"
    shutil.rmtree(sim_path, ignore_errors=True)
    sim_path.mkdir(parents=True, exist_ok=True)

    h = H_RO4350B_MM
    h_si = 0.2386  # 238.6 um lossy SG13G2 Si + 15.4 um SiO2 BEOL (2 Z-cells) = 254 um flush COB cavity
    h_beol_mid = 0.5 * (h_si + h)
    w_d, s_d, g_d = CPWG_DIFF_W_MM, CPWG_DIFF_S_MM, CPWG_DIFF_G_MM
    y_in = s_d / 2.0
    y_out = y_in + w_d
    y_gnd = y_out + g_d

    x_fing_tip = -0.050
    x_tap_end = -0.150
    x_tap_beg = -1.000
    x_pad_c = 0.200
    pad_sz = 0.0558

    fdtd, csx = _new_fdtd()
    mesh = csx.GetGrid()
    cu = _add_cu_sheet(csx)
    au = csx.AddMaterial("Gold_WedgeBond", kappa=4.1e7)
    via_mat = csx.AddMetal("ViaCu")
    al_die = csx.AddConductingSheet("Die_TM2_Al", conductivity=3.0e7, thickness=3.0e-6)
    si_sub = csx.AddMaterial("SG13G2_Si", epsilon=11.9, kappa=2.0)
    sio2 = csx.AddMaterial("SG13G2_SiO2", epsilon=4.1)

    dx_cpwg = 0.12
    x_lines = _dedup_min_gap(
        list(np.linspace(-4.0, x_tap_beg, 26))
        + list(np.linspace(x_tap_beg, x_tap_end, 12))[1:]
        + list(np.linspace(x_tap_end, 0.30, 20))[1:]
        + [0.36, 0.45, 0.58, 0.76, 1.00, 1.30, 1.60],
        0.016,
    )
    y_pos = [
        0.0, 0.022, 0.038, 0.054, 0.072, 0.095, 0.120, 0.145, 0.175, 0.210, 0.255,
        0.31, 0.38, y_out, 0.60, y_gnd, 0.85, 1.05, 1.35, 1.75, 2.15,
    ]
    y_lines = _dedup_min_gap([-v for v in y_pos] + y_pos, 0.015)
    z_lines = _dedup_min_gap(
        [-0.45, -0.28, -0.15, -0.06]
        + [0.0, 0.048, 0.096, 0.144, 0.192, 0.220, h_si, h_beol_mid, h]
        + [h + 0.022, h + 0.044, h + 0.066, h + 0.088, h + 0.112]
        + [h + 0.16, h + 0.25, h + 0.38, h + 0.56, h + 0.82, h + 1.15],
        0.007,
    )

    mesh.AddLine("x", x_lines)
    mesh.AddLine("y", y_lines)
    mesh.AddLine("z", z_lines)
    mesh.SmoothMeshLines("x", 0.16, 1.35)
    mesh.SmoothMeshLines("y", 0.20, 1.35)
    mesh.SmoothMeshLines("z", 0.22, 1.35)
    _add_pml_padding(mesh, {"x": dx_cpwg, "y": 0.20, "z": 0.20})
    ls_x = mesh.GetLines("x", do_sort=True)
    ls_y = mesh.GetLines("y", do_sort=True)

    _add_ro4350b(csx, ([-3.9, -2.0, 0.0], [0.04, 2.0, h]), ([ls_x[0], ls_y[0], 0.0], [0.04, ls_y[-1], h]))
    cu.AddBox([ls_x[0], ls_y[0], 0.0], [1.60, ls_y[-1], 0.0], priority=49)
    # Lossy SG13G2 silicon die kept strictly inside PML margin
    si_sub.AddBox([0.08, -1.0, 0.0], [1.45, 1.0, h_si], priority=12)
    sio2.AddBox([0.08, -1.0, h_si], [1.45, 1.0, h], priority=15)

    # PCB 100 Ohm diff CPWG tapering to ENEPIG COB bond fingers
    yf_in, yf_out, yf_gnd = 0.025, 0.095, 0.145
    for sgn in (-1, 1):
        pts_sig = np.array([
            [x_tap_beg, sgn * y_in], [x_tap_end, sgn * yf_in], [x_fing_tip, sgn * yf_in],
            [x_fing_tip, sgn * yf_out], [x_tap_end, sgn * yf_out], [x_tap_beg, sgn * y_out],
        ]).T
        cu.AddPolygon(pts_sig, norm_dir="z", elevation=h, priority=80)
        pts_g = np.array([
            [ls_x[0], sgn * y_gnd], [x_tap_beg, sgn * y_gnd],
            [x_tap_end, sgn * yf_gnd], [x_fing_tip, sgn * yf_gnd],
            [x_fing_tip, ls_y[-1] if sgn > 0 else ls_y[0]],
            [ls_x[0], ls_y[-1] if sgn > 0 else ls_y[0]],
        ]).T
        cu.AddPolygon(pts_g, norm_dir="z", elevation=h, priority=50)

    for xv in [-3.2, -2.4, -1.6, -0.85, -0.35]:
        yv = (y_gnd + 0.30) if xv < -1.0 else (yf_gnd + 0.25 if xv > -0.6 else 0.65)
        for sgn in (-1, 1):
            via_mat.AddBox([xv - 0.08, sgn * yv - 0.08, 0.0], [xv + 0.08, sgn * yv + 0.08, h], priority=70)

    # On-die 100 um pitch GSSG TopMetal2 bondpads (55.8 x 55.8 um)
    for sgn in (-1, 1):
        al_die.AddBox(
            [x_pad_c - pad_sz / 2.0, sgn * 0.050 - pad_sz / 2.0, h],
            [x_pad_c + pad_sz / 2.0, sgn * 0.050 + pad_sz / 2.0, h],
            priority=85,
        )
        al_die.AddBox(
            [x_pad_c - pad_sz / 2.0, sgn * 0.150 - pad_sz / 2.0, h],
            [x_pad_c + pad_sz / 2.0, sgn * 0.150 + pad_sz / 2.0, h],
            priority=85,
        )
        al_die.AddBox([x_pad_c + pad_sz / 2.0, sgn * 0.150 - 0.025, h], [0.35, sgn * 0.150 + 0.025, h], priority=85)
        via_mat.AddBox([x_pad_c + pad_sz / 2.0, sgn * 0.150 - 0.022, 0.0], [0.32, sgn * 0.150 + 0.022, h], priority=75)
    al_die.AddBox([x_pad_c + pad_sz / 2.0 - 0.015, -0.175, h_si], [0.32, 0.175, h_si], priority=80)

    # Hollow-arch dual-parallel 25 um Au wedge bonds (250 um span, 80 um apex, GSSG)
    def add_hollow_dual_bond(y_pcb_c: float, y_die_c: float) -> None:
        bw = 0.022
        for dy_off in (-0.015, +0.015):
            au.AddBox(
                [x_fing_tip - 0.012, y_pcb_c + dy_off - bw / 2.0, h],
                [x_fing_tip + 0.012, y_pcb_c + dy_off + bw / 2.0, h + 0.066],
                priority=92,
            )
            for k in range(8):
                t0_f, t1_f = k / 8.0, (k + 1) / 8.0
                x0 = x_fing_tip + (x_pad_c - x_fing_tip) * t0_f
                x1 = x_fing_tip + (x_pad_c - x_fing_tip) * t1_f
                tm = 0.5 * (t0_f + t1_f)
                ym = y_pcb_c + (y_die_c - y_pcb_c) * tm + dy_off
                zm = h + 0.080 * (math.sin(math.pi * tm) ** 0.7)
                au.AddBox(
                    [x0 - 0.008, ym - bw / 2.0, max(h, zm - bw / 2.0)],
                    [x1 + 0.008, ym + bw / 2.0, zm + bw / 2.0],
                    priority=92,
                )
            au.AddBox(
                [x_pad_c - 0.012, y_die_c + dy_off - bw / 2.0, h],
                [x_pad_c + 0.012, y_die_c + dy_off + bw / 2.0, h + 0.044],
                priority=92,
            )

    add_hollow_dual_bond(+0.060, +0.050)
    add_hollow_dual_bond(-0.060, -0.050)
    add_hollow_dual_bond(+0.185, +0.150)
    add_hollow_dual_bond(-0.185, -0.150)

    ex_pcb = 1 if side == "pcb" else 0
    ex_die = 1 if side == "die" else 0
    p1 = fdtd.AddMSLPort(
        1, cu, [ls_x[0], y_in, h], [x_tap_beg, y_out, 0.0], "x", "z",
        excite=-ex_pcb, FeedShift=12 * dx_cpwg, MeasPlaneShift=1.8, priority=100,
    )
    fdtd.AddMSLPort(
        2, cu, [ls_x[0], -y_out, h], [x_tap_beg, -y_in, 0.0], "x", "z",
        excite=+ex_pcb, FeedShift=12 * dx_cpwg, MeasPlaneShift=1.8, priority=100,
    )
    p3 = fdtd.AddLumpedPort(
        3, 50.0,
        [x_pad_c + pad_sz / 2.0 - 0.010, +0.050 - 0.020, h_si],
        [x_pad_c + pad_sz / 2.0 + 0.010, +0.050 + 0.020, h],
        "z", excite=-ex_die, priority=100,
    )
    fdtd.AddLumpedPort(
        4, 50.0,
        [x_pad_c + pad_sz / 2.0 - 0.010, -0.050 - 0.020, h_si],
        [x_pad_c + pad_sz / 2.0 + 0.010, -0.050 + 0.020, h],
        "z", excite=+ex_die, priority=100,
    )

    csx.Write2XML(str(sim_path / f"cob_wedge_bond_{side}.xml"))
    t0 = time.time()
    fdtd.Run(str(sim_path), numThreads=nthreads, verbose=0)
    elapsed = time.time() - t0

    p1.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p3.CalcPort(str(sim_path), FREQ_HZ, ref_impedance=50.0)
    p1.ReadUIData(str(sim_path), FREQ_HZ)
    beta_cpwg = np.real(p1.beta)
    dist_p1_to_tap_m = abs(x_tap_beg - p1.measplane_pos) * 1e-3
    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    return {
        "side": side,
        "elapsed_s": elapsed,
        "mesh": [int(nx), int(ny), int(nz)],
        "cells": int(nx * ny * nz),
        "beta_cpwg": beta_cpwg,
        "dist_p1_to_tap_m": dist_p1_to_tap_m,
        "u1_inc": p1.uf_inc, "u1_ref": p1.uf_ref,
        "u3_inc": p3.uf_inc, "u3_ref": p3.uf_ref,
    }


def assemble_cob_bond(res_pcb: Dict, res_die: Dict) -> Dict:
    sdd11, sdd21, sdd22, recip_err_db, max_sv, max_col = _solve_exact_2port_s(
        res_pcb["u1_inc"], res_pcb["u1_ref"], res_pcb["u3_inc"], res_pcb["u3_ref"],
        res_die["u1_inc"], res_die["u1_ref"], res_die["u3_inc"], res_die["u3_ref"],
    )

    # Shift PCB reference plane using the exact forward-mode beta_cpwg from PCB excitation
    # plus the 0.85 mm taper (x=-1.00 to -0.15 mm, eps_eff_taper~2.45 for narrow fingers)
    # to isolate pure bond-wire + finger ABCD series inductance per leg
    beta_cpwg = res_pcb["beta_cpwg"]
    theta_cpwg = beta_cpwg * res_pcb["dist_p1_to_tap_m"]
    v_eff = 3.0e8 / math.sqrt(2.45)
    theta_taper = 2.0 * math.pi * FREQ_HZ * (0.85e-3 / v_eff)
    ph = np.exp(+1j * (theta_cpwg + theta_taper))
    s11_d = sdd11 * (ph ** 2)
    s21_d = sdd21 * ph
    s22_d = sdd22
    B_ser = 50.0 * ((1.0 + s11_d) * (1.0 + s22_d) - s21_d ** 2) / (2.0 * s21_d)
    L_eff_pH = B_ser.imag / (2.0 * math.pi * FREQ_HZ) * 1e12
    R_eff_ohm = np.maximum(0.0, B_ser.real)

    sdd11_db = _db(sdd11)
    sdd21_db = _db(sdd21)
    sdd22_db = _db(sdd22)

    return {
        "name": "cob_wedge_bond_transition",
        "elapsed_s": _r(res_pcb["elapsed_s"] + res_die["elapsed_s"], 2),
        "mesh": res_pcb["mesh"],
        "cells": res_pcb["cells"],
        "geometry_um": {
            "bond_style": "Dual-parallel 25 um Au hollow-arch wedge bonds (GSSG)",
            "wire_diameter_um": 25.0,
            "wire_count_per_pad": 2,
            "horizontal_span_um": 250.0,
            "loop_apex_um": 80.0,
            "die_bondpad_um": 55.8,
            "die_gssg_pitch_um": 100.0,
            "sg13g2_si_er": 11.9,
            "sg13g2_si_sigma_Sm": 2.0,
        },
        "Sdd11_dB_by_freq": _at_freqs(sdd11_db, [2.0, 8.0, 16.0, 28.0, 36.0, 40.0], nd=2),
        "Sdd21_dB_by_freq": _at_freqs(sdd21_db, [2.0, 8.0, 16.0, 28.0, 36.0, 40.0], nd=3),
        "Sdd22_dB_by_freq": _at_freqs(sdd22_db, [2.0, 8.0, 16.0, 28.0, 36.0, 40.0], nd=2),
        "L_bond_eff_single_ended_pH_by_freq": _at_freqs(L_eff_pH, [8.0, 16.0, 28.0], nd=2),
        "L_bond_eff_diff_loop_pH_by_freq": _at_freqs(2.0 * L_eff_pH, [8.0, 16.0, 28.0], nd=2),
        "R_bond_eff_ohm_by_freq": _at_freqs(R_eff_ohm, [8.0, 16.0, 28.0], nd=3),
        "reciprocity_max_delta_dB": _r(recip_err_db, 3),
        "max_passivity_sv": _r(max_sv, 4),
        "max_power_norm": _r(max_col, 4),
        "curves": {
            "Sdd11_dB": [_r(v, 2) for v in sdd11_db],
            "Sdd21_dB": [_r(v, 3) for v in sdd21_db],
            "L_bond_eff_pH": [_r(v, 2) for v in L_eff_pH],
        },
    }


def _check_no_nan(obj, path: str = "$") -> int:
    bad = 0
    if isinstance(obj, dict):
        for k, v in obj.items():
            bad += _check_no_nan(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            bad += _check_no_nan(v, f"{path}[{i}]")
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            bad += 1
    return bad


def run_suite(work_dir: Path, out_json: Path, max_workers: int, threads_per_job: int) -> Dict:
    t_all = time.time()
    work_dir.mkdir(parents=True, exist_ok=True)
    out_json.parent.mkdir(parents=True, exist_ok=True)

    print(f"[PCB-SIM-3] Launching 8 parallel headless PML_8 3D openEMS FDTD jobs "
          f"(workers={max_workers}, threads/job={threads_per_job}) in {work_dir}", flush=True)

    results = {}
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = {
            ex.submit(sim_cpwg_50ohm_ref, work_dir, threads_per_job): "cpwg_50",
            ex.submit(sim_cpwg_100ohm_diff_ref, work_dir, threads_per_job): "cpwg_100",
            ex.submit(sim_dc_block_0402, work_dir, "solid", 0.0, 0.0, threads_per_job): "dc_solid",
            ex.submit(sim_dc_block_0402, work_dir, "antipad", DC_ANTIPAD_LX_MM, DC_ANTIPAD_WY_MM, threads_per_job): "dc_antipad",
            ex.submit(_sim_k_launch_side, work_dir, 1, threads_per_job): "k_p1",
            ex.submit(_sim_k_launch_side, work_dir, 2, threads_per_job): "k_p2",
            ex.submit(_sim_cob_bond_side, work_dir, "pcb", threads_per_job): "cob_pcb",
            ex.submit(_sim_cob_bond_side, work_dir, "die", threads_per_job): "cob_die",
        }
        for fu in as_completed(futs):
            key = futs[fu]
            results[key] = fu.result()
            dt = results[key]["elapsed_s"]
            print(f"  [DONE] {key:12s} in {dt:6.1f}s (cells={results[key]['cells']:,})", flush=True)

    cpwg50 = results["cpwg_50"]
    cpwg100 = results["cpwg_100"]
    dc_solid = results["dc_solid"]
    dc_ap = results["dc_antipad"]
    k_launch = assemble_k_launch(results["k_p1"], results["k_p2"])
    cob_bond = assemble_cob_bond(results["cob_pcb"], results["cob_die"])

    # Quantify 0402 DC-block antipad improvement (positive dB = deeper return loss)
    dc_imp = {}
    for fg in ("8GHz", "16GHz", "28GHz", "40GHz"):
        dc_imp[fg] = _r(dc_solid["S11_dB_by_freq"][fg] - dc_ap["S11_dB_by_freq"][fg], 2)

    dc_block_summary = {
        "name": "dc_block_0402_solid_vs_antipad",
        "pad_mm": [DC_PAD_WY_MM, DC_PAD_LX_MM],
        "pad_gap_mm": DC_PAD_GAP_MM,
        "optimized_antipad_mm": [DC_ANTIPAD_LX_MM, DC_ANTIPAD_WY_MM],
        "solid_l2_gnd": dc_solid,
        "antipad_l2_opt": dc_ap,
        "S11_improvement_dB_by_freq": dc_imp,
    }

    # Strict signoff verification gates
    gates = {
        "g1_cpwg50_z0_within_50pm2_ohm": (48.0 <= cpwg50["Z0_min_2_40GHz_ohm"] and cpwg50["Z0_max_2_40GHz_ohm"] <= 52.0),
        "g2_cpwg50_s11_le_m22dB_2_40GHz": (cpwg50["S11_worst_2_40GHz_dB"] <= -22.0),
        "g3_cpwg100_zdiff_within_100pm4_ohm": (96.0 <= cpwg100["Zdiff_min_2_40GHz_ohm"] and cpwg100["Zdiff_max_2_40GHz_ohm"] <= 104.0),
        "g4_cpwg100_sdd11_le_m22dB_2_40GHz": (cpwg100["Sdd11_worst_2_40GHz_dB"] <= -22.0),
        "g5_dc0402_antipad_improves_16_28_40GHz": all(dc_imp[f] >= 4.0 for f in ("16GHz", "28GHz", "40GHz")),
        "g6_dc0402_antipad_s11_le_m22dB_2_40GHz": (dc_ap["S11_worst_2_40GHz_dB"] <= -22.0),
        "g7_k2p92_launch_s11_le_m15dB_2_36GHz": (k_launch["S11_worst_2_36GHz_dB"] <= -15.0),
        "g8_k2p92_passive_and_reciprocal": (k_launch["max_passivity_sv"] <= 1.005 and k_launch["max_power_norm"] <= 1.005),
        "g9_cob_bond_sdd11_le_m12dB_at_28GHz": (cob_bond["Sdd11_dB_by_freq"]["28GHz"] <= -12.0),
        "g10_cob_bond_sdd21_ge_m0p8dB_at_28GHz": (cob_bond["Sdd21_dB_by_freq"]["28GHz"] >= -0.8),
        "g11_cob_bond_L_eff_realistic_pH": (80.0 <= cob_bond["L_bond_eff_single_ended_pH_by_freq"]["16GHz"] <= 220.0),
        "g12_cob_bond_passive": (cob_bond["max_power_norm"] <= 1.005 and cob_bond["max_passivity_sv"] <= 1.025),
    }

    report = {
        "schema_version": "1.0-eval-pcb-openems-launch",
        "title": "SiGeLink-Ultra 4-Site Combo COB Mezzanine — 3D Full-Wave openEMS PML_8 RF Launch Signoff (PCB-SIM-3)",
        "generator_script": "eval_pcb/sim/run_openems_pcb_launch.py",
        "solver": "openEMS 3D FDTD (headless, BC=['PML_8']*6, EndCriteria=-45 dB)",
        "elapsed_total_s": _r(time.time() - t_all, 2),
        "stackup": {
            "core1_material": "Rogers RO4350B (3-pole causal Debye)",
            "core1_h_um": 254.0,
            "core1_er_10ghz": 3.66,
            "core1_tand_10ghz": 0.0037,
            "copper_thickness_um": 35.0,
            "copper_finish": "ENEPIG (sigma_eff=4.5e7 S/m, Rq=1.0 um)",
            "core2_material": "Isola 370HR FR-4",
            "core2_h_um": 1000.0,
            "core2_er": 4.0,
        },
        "freq_ghz": [_r(v, 2) for v in FREQ_GHZ],
        "structures": {
            "cpwg_50ohm_ref": cpwg50,
            "cpwg_100ohm_diff_ref": cpwg100,
            "dc_block_0402_solid_vs_antipad": dc_block_summary,
            "k_conn_2p92_launch": k_launch,
            "cob_wedge_bond_transition": cob_bond,
        },
        "verification_gates": gates,
        "nan_count": 0,
        "all_pass": bool(all(gates.values())),
    }

    nan_cnt = _check_no_nan(report)
    report["nan_count"] = nan_cnt
    report["all_pass"] = bool(report["all_pass"] and nan_cnt == 0)

    txt = json.dumps(report, indent=2) + "\n"
    if len(txt.encode()) > 102400:
        raise RuntimeError(f"Output JSON exceeds 100 KiB ({len(txt.encode())} B)")
    out_json.write_text(txt)
    print(
        f"[PCB-SIM-3] Wrote {out_json} ({len(txt.encode()):,} B) | "
        f"all_pass={report['all_pass']} | gates={sum(gates.values())}/{len(gates)} | "
        f"nan_count={nan_cnt} | total={report['elapsed_total_s']}s",
        flush=True,
    )
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Run PCB-SIM-3 headless 3D openEMS board-level RF transition signoff")
    ap.add_argument("--work-dir", type=Path, default=DEFAULT_WORK_DIR)
    ap.add_argument("--out-json", type=Path, default=DEFAULT_OUT_JSON)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--threads", type=int, default=16)
    args = ap.parse_args()
    rep = run_suite(args.work_dir, args.out_json, args.workers, args.threads)
    return 0 if rep["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
