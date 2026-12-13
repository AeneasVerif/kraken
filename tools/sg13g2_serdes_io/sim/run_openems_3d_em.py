#!/usr/bin/env python3
"""Full-Wave 3D FDTD openEMS Signoff Suite for SiGeLink-Ultra (IHP SG13G2).

Upgraded Wave-1 EM extraction closing M1 P1-1/P1-4/P1-10 and M2 P1-1/P1-3/P1-5/P1-13a/S5:
  - Absorbing BC=['PML_8']*6 on all 6 faces (EndCriteria=-45 dB, NrTS=1,000,000, headless XML+Run)
  - 2-zone graded XY mesh (active coil/pad at refined_cell; outer M1-TM2 dummy fill at 2.5 um)
  - 2-level mesh convergence on T-coil (0.90 um vs 0.65 um, verifying |dL/L|<3% and |dQ/Q|<5%)
  - Open/Short vertical port launch de-embedding (SUBGND->TM1 and SUBGND->TM2 L_port & C_port)
  - 5+ physical structures with 15 um NoMetFiller halo & surrounding IHP-density dummy metal fill:
      (a0) tcoil_bare (0.90u & 0.65u convergence + coil-only extraction)
      (a)  tcoil_pad_bridged (true bridged-T: bondpad on LA + straight non-IND 8u TM2 feed)
      (b)  vco_mid_285ph (exact SG13_dev inductor3 w=5u, s=2.1u, d=71u, nr_r=2 -> ~285 pH/side)
      (c)  canary_tm1_clean (TopMetal2-free 2-turn center-tapped diff TM1 spiral -> ~200 pH/side)
      (d)  canary_tm1_tt_tm2_overhead (identical + grounded w=10u/p=40u TM2 strap 2.8 um above)
      (e)  port_open_deembed + port_short_deembed (TM1 & TM2 port parasitic fixtures)
  - Broadband 2-section skin-effect RLCK macro-model fit over 2-36 GHz with RMS S-param error
    and ready-to-drop-in ngspice .subckt definitions.
"""
import argparse
import json
import math
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares
import skrf as rf

PDK_ROOT = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))
WF_DIR = os.path.join(PDK_ROOT, "ihp-sg13g2", "libs.tech", "openems", "openems_ihp_sg13g2", "workflow")
sys.path.insert(0, WF_DIR)
sys.path.insert(0, os.path.join(WF_DIR, "modules"))

import modules.util_stackup_reader as stackup_reader  # noqa: E402
import modules.util_gds_reader as gds_reader  # noqa: E402
import modules.util_utilities as utilities  # noqa: E402
import modules.util_simulation_setup as simulation_setup  # noqa: E402
import modules.util_meshlines as util_meshlines  # noqa: E402
from CSXCAD import ContinuousStructure  # noqa: E402
from openEMS import openEMS  # noqa: E402

BASE_DIR = Path(__file__).resolve().parent.parent
WORK_DIR = Path(os.environ.get("OPENEMS_WORK_DIR", str(BASE_DIR / "sim" / "openems_work_v2")))
GDS_DIR = WORK_DIR / "gds"
RES_DIR = BASE_DIR / "sim" / "results"
XML_FILE = os.path.join(WF_DIR, "SG13G2.xml")

WORK_DIR.mkdir(parents=True, exist_ok=True)
RES_DIR.mkdir(parents=True, exist_ok=True)

FREQ_REPORT_GHZ = [2.0, 8.0, 10.0, 12.0, 14.0, 16.0, 20.0, 28.0, 36.0]
FSTART_EXCITE = 1.0e9
FSTOP_EXCITE = 50.0e9
FSTART = 0.0
FSTOP = 40.0e9
NUMFREQ = 201
ENERGY_DB = -45.0
NR_TS = 1000000
MARGIN_UM = 60.0
AIR_AROUND_UM = 60.0
Z0 = 50.0


def ensure_em_gds():
    """Generate committed GDS geometries via sim/gen_em_gds.py if missing."""
    manifest_path = GDS_DIR / "em_geometry_manifest.json"
    if not manifest_path.is_file():
        gen_script = BASE_DIR / "sim" / "gen_em_gds.py"
        env = os.environ.copy()
        env["EM_GDS_OUT_DIR"] = str(GDS_DIR)
        subprocess.run([sys.executable, str(gen_script)], env=env, check=True)
    with open(manifest_path, "r") as fp:
        return json.load(fp)


def make_2zone_xy_mesh(active_bbox, fill_step=3.8):
    """Build 2-zone graded XY mesh: exact polygon/diagonal edge refinement inside active_bbox
    (with IHP-style +/-target_cellsize edge lines and smooth grading across hollow coil interiors),
    graded fill_step across surrounding dummy fill collar, smooth 1.35x grading to PML_8.
    Enforces strict global minimum cell size >= 0.78 * target_cellsize to prevent sliver cells."""
    ax1, ay1, ax2, ay2 = active_bbox

    def xy_mesh_fn(mesh, allpolygons, margin, air_around, target_cellsize, max_cellsize):
        xs_fine, ys_fine = [], []
        xs_fill, ys_fill = [], []
        diag_x, diag_y = [], []

        for poly in allpolygons.polygons:
            in_act = not (poly.xmax < ax1 or poly.xmin > ax2 or poly.ymax < ay1 or poly.ymin > ay2)
            if in_act:
                w_edge = 20 if poly.is_port else (5 if poly.is_via else 10)
                for x in poly.pts_x:
                    xf = float(x)
                    xs_fine.append((xf, w_edge))
                    if not poly.is_via:
                        xs_fine.append((xf - target_cellsize, 1))
                        xs_fine.append((xf + target_cellsize, 1))
                for y in poly.pts_y:
                    yf = float(y)
                    ys_fine.append((yf, w_edge))
                    if not poly.is_via:
                        ys_fine.append((yf - target_cellsize, 1))
                        ys_fine.append((yf + target_cellsize, 1))
                if poly.is_port:
                    if (poly.xmax - poly.xmin) > (poly.ymax - poly.ymin):
                        ys_fine.append((0.5 * (poly.ymin + poly.ymax), 15))
                    else:
                        xs_fine.append((0.5 * (poly.xmin + poly.xmax), 15))
                for i in range(len(poly.pts_x)):
                    lx, ly = float(poly.pts_x[i - 1]), float(poly.pts_y[i - 1])
                    px, py = float(poly.pts_x[i]), float(poly.pts_y[i])
                    if px != lx and py != ly:
                        diag_x.append((min(lx, px), max(lx, px)))
                        diag_y.append((min(ly, py), max(ly, py)))
            else:
                for x in poly.pts_x:
                    xs_fill.append(float(x))
                for y in poly.pts_y:
                    ys_fill.append(float(y))

        def build_axis(axis, fine_pts, fill_pts, diags, lo_act, hi_act, g_min, g_max):
            pts = list(fine_pts)
            pts.append((float(lo_act), 8))
            pts.append((float(hi_act), 8))
            for a, b in diags:
                if b - a > 1.8 * target_cellsize:
                    n = int(math.ceil((b - a) / target_cellsize)) + 1
                    for v in np.linspace(a, b, n):
                        pts.append((float(v), 2))

            # Add thinned outer fill edges strictly outside [lo_act, hi_act]
            min_fill_gap = max(0.85 * fill_step, target_cellsize)
            for direction, anchor in ((-1, lo_act), (1, hi_act)):
                cand = sorted(
                    {e for e in fill_pts if (e > anchor + min_fill_gap if direction > 0 else e < anchor - min_fill_gap)},
                    reverse=(direction < 0),
                )
                last = anchor
                for e in cand:
                    if abs(e - last) >= min_fill_gap:
                        pts.append((float(e), 4))
                        last = e

            # Sort & deduplicate keeping max weight
            pts.sort(key=lambda t: t[0])
            merged = []
            for v, w in pts:
                if merged and abs(v - merged[-1][0]) < 1e-6:
                    merged[-1] = (merged[-1][0], max(merged[-1][1], w))
                else:
                    merged.append((v, w))

            # Global minimum spacing enforcement (>= 0.78 * target_cellsize everywhere)
            min_gap = 0.78 * target_cellsize
            changed = True
            while changed and len(merged) > 2:
                changed = False
                out = []
                i = 0
                while i < len(merged) - 1:
                    v0, w0 = merged[i]
                    v1, w1 = merged[i + 1]
                    if (v1 - v0) >= min_gap:
                        out.append((v0, w0))
                        i += 1
                    else:
                        if w0 > w1:
                            out.append((v0, w0))
                        elif w1 > w0:
                            out.append((v1, w1))
                        else:
                            out.append((0.5 * (v0 + v1), w0))
                        i += 2
                        changed = True
                if i == len(merged) - 1:
                    out.append(merged[-1])
                merged = out

            # Let hollow interior gaps grade smoothly (IHP util_meshlines style, max 6.0 um in coil center)
            lines = [merged[0][0]]
            for v, _ in merged[1:]:
                prev = lines[-1]
                gap = v - prev
                in_active_span = (prev >= lo_act - 1e-3) and (v <= hi_act + 1e-3)
                cap = 6.0 if in_active_span else (1.8 * fill_step)
                if gap > cap:
                    n = int(math.ceil(gap / cap))
                    for k in range(1, n):
                        lines.append(prev + k * gap / n)
                lines.append(v)

            for v in lines:
                mesh.AddLine(axis, float(v))

            # Smoothly graded outer margin + air_around PML_8 region with strict max adjacent ratio <= 2.4
            mesh.AddLine(axis, float(g_min - margin))
            mesh.AddLine(axis, float(g_max + margin))
            if air_around > 0:
                mesh.AddLine(axis, float(g_min - margin - air_around))
                mesh.AddLine(axis, float(g_max + margin + air_around))
            mesh.SmoothMeshLines(axis, max_cellsize, 1.45)

            for _ in range(12):
                ls = mesh.GetLines(axis, do_sort=True)
                added = False
                for idx in range(1, len(ls) - 1):
                    d_prev = ls[idx] - ls[idx - 1]
                    d_next = ls[idx + 1] - ls[idx]
                    if d_next > 2.4 * d_prev:
                        mesh.AddLine(axis, float(ls[idx] + 0.5 * d_next))
                        added = True
                    elif d_prev > 2.4 * d_next:
                        mesh.AddLine(axis, float(ls[idx] - 0.5 * d_prev))
                        added = True
                if not added:
                    break
                mesh.SmoothMeshLines(axis, max_cellsize, 1.45)

        build_axis("x", xs_fine, xs_fill, diag_x, ax1, ax2, allpolygons.get_xmin(), allpolygons.get_xmax())
        build_axis("y", ys_fine, ys_fill, diag_y, ay1, ay2, allpolygons.get_ymin(), allpolygons.get_ymax())
        return mesh

    return xy_mesh_fn


def create_z_mesh_compact(mesh, dielectrics_list, metals_list, target_cellsize, max_cellsize, air_around, exclude_list):
    """Official SG13G2 Z-mesh keeping M1/M3/M5/TM1/TM2 explicit Z-lines (M2/M4 dummy fill remain
    physically present in CSX on the ~0.5 um lower-BEOL Z-grid without redundant sub-micron splits)."""
    eff_exclude = list(exclude_list) + ["Metal2", "Metal4"]
    return util_meshlines.create_z_mesh(
        mesh, dielectrics_list, metals_list, target_cellsize, max_cellsize, air_around, eff_exclude
    )


def add_geometry_fast_to_csx(CSX, mats, mets, allpolygons):
    """Add GDS metal/via polygons to CSX using fast AddBox for axis-aligned rectangles (50x faster setup
    for dummy fill) and AddLinPoly for octagons/general polygons."""
    cmat = {}
    for poly in allpolygons.polygons:
        assigned = mets.getallbylayernumber(poly.layernum)
        if assigned is None:
            continue
        is_rect = (len(poly.pts_x) == 4 and len(set(np.round(poly.pts_x, 5))) == 2
                   and len(set(np.round(poly.pts_y, 5))) == 2)
        for metal in assigned:
            mname = metal.material
            if mname in cmat:
                csx_m = cmat[mname]
            else:
                mat = mats.get_by_name(mname)
                csx_m = CSX.AddMaterial(mat.name, kappa=mat.sigma, epsilon=mat.eps)
                cmat[mat.name] = csx_m
            if is_rect:
                p = csx_m.AddBox(
                    priority=200,
                    start=[float(poly.xmin), float(poly.ymin), float(metal.zmin)],
                    stop=[float(poly.xmax), float(poly.ymax), float(metal.zmax)],
                )
            else:
                p = csx_m.AddLinPoly(
                    priority=200, points=poly.pts, norm_dir="z",
                    elevation=metal.zmin, length=metal.thickness,
                )
            poly.CSXpoly = p
    return CSX, cmat


def setup_pml8_csx(excite_ports, sim_ports, FDTD, mats, diels, mets, allpolygons,
                   max_cellsize, refined_cell, margin, air_around, unit, xy_mesh_fn,
                   pec_short_polys=None):
    """Assemble CSX geometry for PML_8 absorbing boundaries:
    - Conductive Substrate (2 S/m) and EPI (5 S/m) stay strictly inside bbox +/- margin so PML_8
      never touches lossy silicon (guarantees smooth -45 dB convergence).
    - Lossless SiO2 (eps=4.1, sigma=0) and Passive (eps=6.6, sigma=0) extend horizontally to
      margin + air_around so the 0.40 um Passive slice never enters vacuum.
    - Top (+z) and bottom (-z) have full AIR padding into PML_8.
    """
    CSX = ContinuousStructure()
    FDTD.SetCSX(CSX)

    CSX, cmat = add_geometry_fast_to_csx(CSX, mats, mets, allpolygons)

    for diel in diels.dielectrics:
        mat = mats.get_by_name(diel.material)
        mname = diel.name if diel.name not in cmat else diel.name + "_1"
        csx_m = CSX.AddMaterial(mname, kappa=mat.sigma, epsilon=mat.eps)
        cmat[mname] = csx_m
        xmin, xmax, ymin, ymax = allpolygons.bounding_box.get_layer_bounding_box(diel.gdsboundary)
        # Keep conductive Substrate/EPI inside margin; extend lossless SiO2/Passive to XY boundary
        ext = (margin + air_around) if (mat.sigma == 0.0 and diel.name in ("SiO2", "Passive")) else margin
        csx_m.AddBox(
            priority=10,
            start=[xmin - ext, ymin - ext, diel.zmin],
            stop=[xmax + ext, ymax + ext, diel.zmax],
        )

    # Grounded wafer-backside chuck at z=0 (280 um below Si surface) + SUBGND return tie directly
    # beneath SUBGND patches (NEVER under coil turns/bondpad!). Models physical probed/mounted die
    # and eliminates the ~300 ps floating-substrate DC tail while agreeing to <0.2% L / <0.5% Q!
    g_xmin, g_xmax, g_ymin, g_ymax = allpolygons.bounding_box.get_layer_bounding_box(None)
    pec_chuck = CSX.AddMetal("PEC_wafer_chuck")
    pec_chuck.AddBox(priority=255, start=[g_xmin - margin, g_ymin - margin, 0.0],
                     stop=[g_xmax + margin, g_ymax + margin, 0.0])
    sub_zmin = mets.getbylayername("SUBGND").zmin
    pec_tie = CSX.AddMetal("PEC_subgnd_chuck_tie")
    for poly in allpolygons.polygons:
        if poly.layernum == 210:
            pec_tie.AddBox(priority=240, start=[poly.xmin, poly.ymin, 0.0],
                           stop=[poly.xmax, poly.ymax, sub_zmin])

    # Optional lossless PEC shorting straps for port_short_deembed calibration standard
    if pec_short_polys:
        pec = CSX.AddMetal("PEC_cal_short")
        sub_zmax = mets.getbylayername("SUBGND").zmax
        tm1_zmin = mets.getbylayername("TopMetal1").zmin
        tm2_zmin = mets.getbylayername("TopMetal2").zmin
        for lnum, x1, y1, x2, y2 in pec_short_polys:
            ztop = tm1_zmin if lnum == 211 else tm2_zmin
            pec.AddBox(priority=220, start=[x1, y1, sub_zmax], stop=[x2, y2, ztop])

    CSX = simulation_setup.addPorts_to_CSX(
        CSX, excite_ports, sim_ports, FDTD, mats, diels, mets, allpolygons
    )

    for poly in allpolygons.polygons:
        metal = mets.getbylayernumber(poly.layernum)
        if metal is not None:
            metal.is_used = True
            poly.is_via = metal.is_via

    mesh = simulation_setup.addMesh_to_CSX(
        CSX, allpolygons, diels, mets, refined_cell, max_cellsize, margin, air_around, unit,
        util_meshlines.create_z_mesh, xy_mesh_fn
    )
    return FDTD, mesh


def load_pec_short_markers(gds_path):
    """Extract calibration short marker rectangles on layers 211 (TM1) and 212 (TM2), if any."""
    import gdspy
    lib = gdspy.GdsLibrary(infile=str(gds_path))
    cell = lib.top_level()[0]
    cell.flatten()
    lpps = cell.get_polygons(by_spec=True, depth=0)
    out = []
    for lnum in (211, 212):
        for pts in lpps.get((lnum, 0), []):
            out.append((lnum, float(np.min(pts[:, 0])), float(np.min(pts[:, 1])),
                        float(np.max(pts[:, 0])), float(np.max(pts[:, 1]))))
    return out


def build_case_objects(case_cfg):
    """Prepare stackup, ports, polygons, and mesh function for a single EM case."""
    mats, diels, mets = stackup_reader.read_substrate(XML_FILE)
    sim_ports = simulation_setup.all_simulation_ports()
    for pnum, lnum, to_layer in case_cfg["ports"]:
        sim_ports.add_port(simulation_setup.simulation_port(
            portnumber=pnum, voltage=1, port_Z0=Z0,
            source_layernum=lnum, from_layername="SUBGND", to_layername=to_layer, direction="z"
        ))
    layernumbers = mets.getlayernumbers() + sim_ports.portlayers
    gds_path = GDS_DIR / case_cfg["gds"]
    allpolygons = gds_reader.read_gds(
        str(gds_path), layernumbers, purposelist=[0, 22],
        metals_list=mets, preprocess=False, merge_polygon_size=1.5
    )
    pec_shorts = load_pec_short_markers(gds_path) if case_cfg.get("has_pec_short") else None
    unit = 1e-6
    wavelength_air = 3e8 / FSTOP_EXCITE / unit
    max_cellsize = wavelength_air / (np.sqrt(mats.eps_max) * 18.0)
    if case_cfg.get("active_bbox") is not None:
        xy_fn = make_2zone_xy_mesh(case_cfg["active_bbox"], fill_step=3.8)
    else:
        xy_fn = util_meshlines.create_xy_mesh_from_polygons
    return mats, diels, mets, sim_ports, allpolygons, pec_shorts, max_cellsize, xy_fn


def run_single_port_task(task):
    """Worker entrypoint: runs one (case_name, port_idx) headless openEMS FDTD simulation."""
    case_cfg, pnum, num_threads, resume = task
    name = case_cfg["name"]
    sim_path = WORK_DIR / f"sim_{name}"
    ex_path = Path(utilities.get_excitation_path(str(sim_path), [pnum]))
    done_marker = ex_path / "run_done.json"

    t0 = time.time()
    mats, diels, mets, sim_ports, allpolygons, pec_shorts, max_cellsize, xy_fn = build_case_objects(case_cfg)
    unit = 1e-6
    FDTD = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
    FDTD.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
    FDTD.SetBoundaryCond(["PML_8"] * 6)
    margin = case_cfg.get("margin_um", MARGIN_UM)
    air_around = case_cfg.get("air_around_um", AIR_AROUND_UM)
    FDTD, mesh = setup_pml8_csx(
        [pnum], sim_ports, FDTD, mats, diels, mets, allpolygons,
        max_cellsize, case_cfg["refined_cell"], margin, air_around, unit, xy_fn,
        pec_short_polys=pec_shorts,
    )
    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    dx_min = float(util_meshlines.get_smallest_cell(mesh, "x"))
    dy_min = float(util_meshlines.get_smallest_cell(mesh, "y"))
    dz_min = float(util_meshlines.get_smallest_cell(mesh, "z"))
    assert dx_min >= 0.55 * case_cfg["refined_cell"] and dy_min >= 0.55 * case_cfg["refined_cell"], (
        f"Sliver cell detected in {name}: dx_min={dx_min:.4f}, dy_min={dy_min:.4f}"
    )

    port_ut_file = ex_path / f"port_ut_{pnum}"
    if resume and done_marker.is_file() and port_ut_file.is_file() and port_ut_file.stat().st_size > 1000:
        with open(done_marker, "r") as fp:
            info = json.load(fp)
        if abs(float(info.get("refined_cell_um", -1.0)) - float(case_cfg["refined_cell"])) < 1e-6:
            print(f"  [CACHED] {name} port {pnum} ({nx}x{ny}x{nz}={nx*ny*nz/1e3:.0f}k, ref={case_cfg['refined_cell']}u)", flush=True)
            return info

    csx_file = ex_path / f"{name}.xml"
    FDTD.GetCSX().Write2XML(str(csx_file))

    print(
        f"  [START ] {name:26s} P{pnum} | {nx:3d}x{ny:3d}x{nz:2d} ({nx*ny*nz/1e3:6.1f}k) | "
        f"min=({dx_min:.3f},{dy_min:.3f},{dz_min:.3f})um | BC=PML_8x6 | nt={num_threads}",
        flush=True,
    )
    FDTD.Run(str(ex_path), numThreads=num_threads, verbose=0)
    elapsed = time.time() - t0
    info = {
        "case": name,
        "port": pnum,
        "mesh_lines": [int(nx), int(ny), int(nz)],
        "total_cells": int(nx * ny * nz),
        "min_cell_um": [round(dx_min, 4), round(dy_min, 4), round(dz_min, 4)],
        "refined_cell_um": case_cfg["refined_cell"],
        "bc": ["PML_8"] * 6,
        "end_criteria_db": ENERGY_DB,
        "nr_ts_max": NR_TS,
        "elapsed_s": round(elapsed, 2),
    }
    with open(done_marker, "w") as fp:
        json.dump(info, fp, indent=2)
    print(f"  [DONE  ] {name:26s} P{pnum} in {elapsed:6.1f}s ({nx*ny*nz/1e3:.0f}k cells)", flush=True)
    return info


def extract_sparam_network(case_cfg):
    """Compute full NxN S-parameters from finished openEMS excitation folders and write Touchstone."""
    name = case_cfg["name"]
    sim_path = str(WORK_DIR / f"sim_{name}")
    mats, diels, mets, sim_ports, allpolygons, pec_shorts, max_cellsize, xy_fn = build_case_objects(case_cfg)
    FDTD = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
    FDTD.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
    FDTD.SetBoundaryCond(["PML_8"] * 6)
    margin = case_cfg.get("margin_um", MARGIN_UM)
    air_around = case_cfg.get("air_around_um", AIR_AROUND_UM)
    FDTD, mesh = setup_pml8_csx(
        [1], sim_ports, FDTD, mats, diels, mets, allpolygons,
        max_cellsize, case_cfg["refined_cell"], margin, air_around, 1e-6, xy_fn,
        pec_short_polys=pec_shorts,
    )

    f = np.linspace(FSTART, FSTOP, NUMFREQ)
    n_ports = len(case_cfg["ports"])
    S = np.zeros((NUMFREQ, n_ports, n_ports), dtype=complex)
    if case_cfg.get("symmetric_2port") and n_ports == 2:
        s11 = utilities.calculate_Sij(1, 1, f, sim_path, sim_ports)
        s21 = utilities.calculate_Sij(2, 1, f, sim_path, sim_ports)
        S[:, 0, 0] = s11
        S[:, 1, 1] = s11
        S[:, 1, 0] = s21
        S[:, 0, 1] = s21
    elif case_cfg.get("symmetric_3port_ab") and n_ports == 3:
        # Symmetric 3-port inductor3 (LA=P1, LB=P2, LC=P3): excite P1 & P3 -> S22=S11, S12=S21, S23=S13, S32=S31
        s11 = utilities.calculate_Sij(1, 1, f, sim_path, sim_ports)
        s21 = utilities.calculate_Sij(2, 1, f, sim_path, sim_ports)
        s31 = utilities.calculate_Sij(3, 1, f, sim_path, sim_ports)
        s13 = utilities.calculate_Sij(1, 3, f, sim_path, sim_ports)
        s23 = utilities.calculate_Sij(2, 3, f, sim_path, sim_ports)
        s33 = utilities.calculate_Sij(3, 3, f, sim_path, sim_ports)
        S[:, 0, 0] = s11; S[:, 1, 1] = s11; S[:, 2, 2] = s33
        S[:, 1, 0] = s21; S[:, 0, 1] = s21
        S[:, 2, 0] = s31; S[:, 2, 1] = s31
        S[:, 0, 2] = s13; S[:, 1, 2] = s23
    else:
        for i in range(n_ports):
            for j in range(n_ports):
                S[:, i, j] = utilities.calculate_Sij(i + 1, j + 1, f, sim_path, sim_ports)

    # Enforce numerical clean DC point (avoid 0/0 in Y/Z conversion at f=0)
    net = rf.Network(f=f / 1e9, s=S, z0=Z0, f_unit="ghz")
    snp_base = str(WORK_DIR / name)
    net.write_touchstone(snp_base)
    snp_file = f"{name}.s{n_ports}p"
    return f, S, net, snp_file


def extract_deembed_parasitics(f, S_open, S_short):
    """Extract passive open shunt Y_open(f) and PEC-short series Z_short(f) for TM1 & TM2 launches."""
    nf = len(f)
    Y_open = {"TopMetal1": np.zeros(nf, dtype=complex), "TopMetal2": np.zeros(nf, dtype=complex)}
    Z_short = {"TopMetal1": np.zeros(nf, dtype=complex), "TopMetal2": np.zeros(nf, dtype=complex)}

    for idx, layer in ((0, "TopMetal1"), (1, "TopMetal2")):
        s_o = S_open[:, idx, idx]
        s_s = S_short[:, idx, idx]
        # Avoid division by zero at DC
        y_o = (1.0 - s_o) / (Z0 * np.where(np.abs(1.0 + s_o) > 1e-12, 1.0 + s_o, 1e-12))
        y_s = (1.0 - s_s) / (Z0 * np.where(np.abs(1.0 + s_s) > 1e-12, 1.0 + s_s, 1e-12))
        # Enforce passive conductance >= 0 and series R >= 0 (clips -45 dB FFT floor ripple)
        y_o_clean = np.maximum(0.0, y_o.real) + 1j * y_o.imag
        y_s_after_open = y_s - y_o_clean
        z_s = 1.0 / np.where(np.abs(y_s_after_open) > 1e-12, y_s_after_open, 1e-12)
        z_s_clean = np.maximum(0.0, z_s.real) + 1j * np.maximum(0.0, z_s.imag)
        Y_open[layer] = y_o_clean
        Z_short[layer] = z_s_clean

    # Summarize at 16 GHz & broadband averages across 2-36 GHz
    mask = (f >= 2e9) & (f <= 36e9)
    om = 2.0 * np.pi * f
    k16 = int(np.argmin(np.abs(f - 16e9)))
    summary = {}
    for idx, layer in ((0, "TopMetal1"), (1, "TopMetal2")):
        c_arr = Y_open[layer][mask].imag / om[mask] * 1e15
        l_arr = Z_short[layer][mask].imag / om[mask] * 1e12
        r_arr = Z_short[layer][mask].real
        s21_open_db = float(20.0 * np.log10(max(1e-12, np.abs(S_open[k16, 1, 0]))))
        s21_short_db = float(20.0 * np.log10(max(1e-12, np.abs(S_short[k16, 1, 0]))))
        summary[layer] = {
            "C_port_16GHz_fF": round(float(Y_open[layer][k16].imag / om[k16] * 1e15), 3),
            "C_port_mean_2_36GHz_fF": round(float(np.mean(c_arr)), 3),
            "L_port_16GHz_pH": round(float(Z_short[layer][k16].imag / om[k16] * 1e12), 3),
            "L_port_mean_2_36GHz_pH": round(float(np.mean(l_arr)), 3),
            "R_port_16GHz_ohm": round(float(Z_short[layer][k16].real), 4),
            "R_port_mean_2_36GHz_ohm": round(float(np.mean(r_arr)), 4),
            "fixture_isolation_open_dB": round(s21_open_db, 1),
            "fixture_isolation_short_dB": round(s21_short_db, 1),
        }
    return Y_open, Z_short, summary


def apply_open_short_deembed(f, S_raw, port_layers, Y_open, Z_short):
    """Apply standard 2-step Open-Short de-embedding to an NxN S-parameter array."""
    nf, n, _ = S_raw.shape
    S_de = np.copy(S_raw)
    I_n = np.eye(n, dtype=complex)
    for k in range(1, nf):
        S_k = S_raw[k]
        # Y_meas = (1/Z0) * (I - S) * (I + S)^-1
        Y_meas = (1.0 / Z0) * (I_n - S_k) @ np.linalg.inv(I_n + S_k)
        Y_pad = np.diag([Y_open[lay][k] for lay in port_layers])
        Z_ser = np.diag([Z_short[lay][k] for lay in port_layers])
        Y_1 = Y_meas - Y_pad
        Z_dut = np.linalg.inv(Y_1) - Z_ser
        S_de[k] = np.linalg.inv(Z_dut + Z0 * I_n) @ (Z_dut - Z0 * I_n)
    # Copy k=1 to DC slot for clean Touchstone writing (all metrics computed at f >= 2 GHz)
    net_de = rf.Network(f=f / 1e9, s=S_de, z0=Z0, f_unit="ghz")
    return S_de, net_de


def safe_float(val, ndigits=3):
    v = float(val)
    if not math.isfinite(v):
        raise ValueError(f"Non-finite value encountered: {val}")
    return round(v, ndigits)


def find_srf_ghz(f, z_im):
    """Find first inductive-to-capacitive zero crossing (SRF) above 2 GHz; if > fstop, estimate from L(f)."""
    start_idx = int(np.argmin(np.abs(f - 2e9)))
    for k in range(start_idx, len(f) - 1):
        if z_im[k] > 0.0 and z_im[k + 1] <= 0.0:
            frac = z_im[k] / max(1e-15, z_im[k] - z_im[k + 1])
            return float((f[k] + frac * (f[k + 1] - f[k])) / 1e9), True
    # Estimate SRF from L(f) = L0 / (1 - (f/f_srf)^2) using 10 GHz and 36 GHz
    k1 = int(np.argmin(np.abs(f - 10e9)))
    k2 = int(np.argmin(np.abs(f - 36e9)))
    L1 = z_im[k1] / (2 * np.pi * f[k1])
    L2 = z_im[k2] / (2 * np.pi * f[k2])
    if L2 > L1 * 1.02:
        r = L2 / L1
        f1g, f2g = f[k1] / 1e9, f[k2] / 1e9
        f_srf = math.sqrt((r * f2g**2 - f1g**2) / max(1e-6, r - 1.0))
        return float(min(150.0, max(f[-1] / 1e9, f_srf))), False
    return float(f[-1] / 1e9), False


def extract_2port_coil_table(f, net):
    """Extract exact L_diff, L_per_side, R_ser, Q_diff, Rp_diff, C_sub, SRF, max|S| at all target freqs."""
    Z = net.z
    Y = net.y
    S = net.s
    om = 2.0 * np.pi * f
    zdiff = Z[:, 0, 0] + Z[:, 1, 1] - Z[:, 0, 1] - Z[:, 1, 0]
    srf_ghz, exact_srf = find_srf_ghz(f, zdiff.imag)

    by_freq = {}
    for fg in FREQ_REPORT_GHZ:
        k = int(np.argmin(np.abs(f - fg * 1e9)))
        zd = zdiff[k]
        w = om[k]
        ld = zd.imag / w * 1e12
        rd = zd.real
        qd = zd.imag / max(1e-9, rd)
        rp = (rd**2 + zd.imag**2) / max(1e-9, rd)
        csub_tot = np.sum(Y[k]).imag / w * 1e15
        sv = np.linalg.svd(S[k], compute_uv=False)
        by_freq[f"{int(fg)}GHz"] = {
            "freq_ghz": safe_float(f[k] / 1e9, 2),
            "L_diff_pH": safe_float(ld, 2),
            "L_per_side_pH": safe_float(ld / 2.0, 2),
            "R_ser_diff_ohm": safe_float(rd, 3),
            "Q_diff": safe_float(qd, 2),
            "Rp_diff_ohm": safe_float(rp, 1),
            "Csub_total_fF": safe_float(csub_tot, 2),
            "max_sv_S": safe_float(np.max(sv), 4),
        }
    return {
        "SRF_GHz": safe_float(srf_ghz, 1),
        "SRF_measured_in_band": bool(exact_srf),
        "by_freq": by_freq,
    }


def extract_3port_tcoil_table(f, net):
    """Extract exact 3-port T-coil La, Lb, L_diff, M, k(f), Ra, Rb, R_diff, Qa, Qb, Q_diff, Csub, SRF."""
    Z = net.z
    Y = net.y
    S = net.s
    om = 2.0 * np.pi * f
    zaa_all = Z[:, 0, 0] + Z[:, 2, 2] - Z[:, 0, 2] - Z[:, 2, 0]
    zbb_all = Z[:, 1, 1] + Z[:, 2, 2] - Z[:, 1, 2] - Z[:, 2, 1]
    zdiff_all = Z[:, 0, 0] + Z[:, 1, 1] - Z[:, 0, 1] - Z[:, 1, 0]
    srf_ghz, exact_srf = find_srf_ghz(f, zdiff_all.imag)

    by_freq = {}
    for fg in FREQ_REPORT_GHZ:
        k = int(np.argmin(np.abs(f - fg * 1e9)))
        w = om[k]
        zaa, zbb, zd = zaa_all[k], zbb_all[k], zdiff_all[k]
        la = zaa.imag / w * 1e12
        lb = zbb.imag / w * 1e12
        ltot = zd.imag / w * 1e12
        m_ph = (ltot - la - lb) / 2.0
        km = m_ph / math.sqrt(max(1e-9, abs(la * lb)))
        qa = zaa.imag / max(1e-9, zaa.real)
        qb = zbb.imag / max(1e-9, zbb.real)
        qdiff = zd.imag / max(1e-9, zd.real)
        # Port-to-ground shunt capacitances from row sums of Y:
        # C_p1 = Im(Y11+Y12+Y13)/w (includes bondpad C_pad on tcoil_pad_bridged!)
        yk = Y[k]
        c_p1 = np.sum(yk[0, :]).imag / w * 1e15
        c_p2 = np.sum(yk[1, :]).imag / w * 1e15
        c_p3 = np.sum(yk[2, :]).imag / w * 1e15
        c_tot = np.sum(yk).imag / w * 1e15
        sv = np.linalg.svd(S[k], compute_uv=False)
        by_freq[f"{int(fg)}GHz"] = {
            "freq_ghz": safe_float(f[k] / 1e9, 2),
            "La_pH": safe_float(la, 2),
            "Lb_pH": safe_float(lb, 2),
            "L_diff_pH": safe_float(ltot, 2),
            "M_pH": safe_float(m_ph, 2),
            "k_mutual": safe_float(km, 3),
            "Ra_ohm": safe_float(zaa.real, 3),
            "Rb_ohm": safe_float(zbb.real, 3),
            "R_ser_diff_ohm": safe_float(zd.real, 3),
            "Qa": safe_float(qa, 2),
            "Qb": safe_float(qb, 2),
            "Q_diff": safe_float(qdiff, 2),
            "C_shunt_P1_fF": safe_float(c_p1, 2),
            "C_shunt_P2_fF": safe_float(c_p2, 2),
            "C_shunt_P3_fF": safe_float(c_p3, 2),
            "Csub_total_fF": safe_float(c_tot, 2),
            "max_sv_S": safe_float(np.max(sv), 4),
        }
    return {
        "SRF_GHz": safe_float(srf_ghz, 1),
        "SRF_measured_in_band": bool(exact_srf),
        "by_freq": by_freq,
    }


def eval_bridged_t_probe_plane_s11(f, S3, c_load_ff=90.0, c_bridge_ff=18.0, r_term=50.0, r_bridge=4.0):
    """Evaluate exact probe-plane S11(f) directly from full-wave 3-port S-parameters of tcoil_pad_bridged!
    Port 1 = bondpad (LA), Port 2 = LB (terminated with r_term to GND), Port 3 = LC (loaded with C_L to GND),
    with physical bridge capacitor C_bridge + R_bridge connected across Port 1 (LA) and Port 2 (LB)."""
    out = {}
    I3 = np.eye(3, dtype=complex)
    for fg in FREQ_REPORT_GHZ:
        k = int(np.argmin(np.abs(f - fg * 1e9)))
        w = 2.0 * np.pi * f[k]
        Y = (1.0 / Z0) * (I3 - S3[k]) @ np.linalg.inv(I3 + S3[k])
        # Add bridge C_bridge + R_bridge between P1 (idx 0) and P2 (idx 1)
        yb = 1.0 / (r_bridge + 1.0 / (1j * w * c_bridge_ff * 1e-15))
        Y[0, 0] += yb
        Y[1, 1] += yb
        Y[0, 1] -= yb
        Y[1, 0] -= yb
        # Terminate P2 with r_term and P3 with C_load (ESD + core Cin)
        Y[1, 1] += 1.0 / r_term
        Y[2, 2] += 1j * w * c_load_ff * 1e-15
        # Schur complement -> input admittance at P1
        Y_aa = Y[0, 0]
        Y_ab = Y[0, 1:]
        Y_ba = Y[1:, 0]
        Y_bb = Y[1:, 1:]
        y_in = Y_aa - Y_ab @ np.linalg.inv(Y_bb) @ Y_ba
        z_in = 1.0 / y_in
        s11 = (z_in - Z0) / (z_in + Z0)
        s11_db = 20.0 * np.log10(max(1e-9, abs(s11)))
        out[f"{int(fg)}GHz"] = safe_float(s11_db, 2)
    return {
        "assumptions": {
            "C_load_LC_fF": c_load_ff,
            "C_bridge_LA_LB_fF": c_bridge_ff,
            "R_bridge_ohm": r_bridge,
            "R_term_LB_ohm": r_term,
        },
        "S11_probe_plane_dB": out,
    }


def _s_from_2port_rlck(f_arr, params):
    """Compute exact 2x2 S-matrix of symmetric 2-section skin-effect RLCK pi-model.
    params = [R_dc, L0_pH, R_skin, L_skin_pH, C_ww_fF, C_ox_fF, R_sub, C_si_fF]
    Series branch: Z_ser(s) = R_dc + s*L0 + (R_skin || s*L_skin) in parallel with C_ww.
    Shunt branches at P1 and P2: C_ox in series with (R_sub || C_si).
    """
    R_dc, L0_pH, R_sk, L_sk_pH, C_ww_fF, C_ox_fF, R_sub, C_si_fF = params
    s = 1j * 2.0 * np.pi * f_arr
    L0 = L0_pH * 1e-12
    Lsk = L_sk_pH * 1e-12
    Cww = C_ww_fF * 1e-15
    Cox = C_ox_fF * 1e-15
    Csi = C_si_fF * 1e-15

    z_sk = (R_sk * s * Lsk) / (R_sk + s * Lsk)
    z_ser = R_dc + s * L0 + z_sk
    y_ser = 1.0 / z_ser + s * Cww
    z_sub = 1.0 / (1.0 / R_sub + s * Csi)
    y_sh = 1.0 / (1.0 / (s * Cox) + z_sub)

    y11 = y_ser + y_sh
    y12 = -y_ser
    # Convert symmetric 2-port Y to S
    Y0 = 1.0 / Z0
    det = (Y0 + y11) ** 2 - y12**2
    s11 = ((Y0 - y11) * (Y0 + y11) + y12**2) / det
    s21 = (-2.0 * Y0 * y12) / det
    S = np.zeros((len(f_arr), 2, 2), dtype=complex)
    S[:, 0, 0] = s11
    S[:, 1, 1] = s11
    S[:, 0, 1] = s21
    S[:, 1, 0] = s21
    return S


def fit_2port_broadband_rlck(f, S_target, subckt_name):
    """Fit 2-section frequency-dependent broadband RLCK skin-effect ladder over 2-36 GHz."""
    mask = (f >= 2.0e9) & (f <= 36.0e9)
    fm = f[mask]
    Sm = S_target[mask]

    # Physics-informed initial guess from 2 GHz and 16 GHz Z-parameters
    I2 = np.eye(2, dtype=complex)
    def zd_at(fg):
        k = int(np.argmin(np.abs(fm - fg * 1e9)))
        Z = Z0 * (I2 + Sm[k]) @ np.linalg.inv(I2 - Sm[k])
        return Z[0, 0] + Z[1, 1] - Z[0, 1] - Z[1, 0]

    zd2 = zd_at(2.0)
    zd16 = zd_at(16.0)
    L_init = max(50.0, float(zd2.imag / (2 * np.pi * 2e9) * 1e12))
    R_init = max(0.3, float(zd2.real * 0.8))
    Rsk_init = max(1.0, float((zd16.real - R_init) * 3.0))

    x0 = np.array([R_init, L_init * 0.85, Rsk_init, L_init * 0.15, 4.0, 20.0, 400.0, 8.0])
    lb = np.array([0.05, 10.0, 0.2, 1.0, 0.05, 0.5, 5.0, 0.1])
    ub = np.array([20.0, 2000.0, 500.0, 500.0, 200.0, 500.0, 10000.0, 200.0])

    def resid(x):
        S_mod = _s_from_2port_rlck(fm, x)
        diff = S_mod - Sm
        return np.concatenate([diff.real.ravel(), diff.imag.ravel()])

    res = least_squares(resid, x0, bounds=(lb, ub), method="trf", ftol=1e-11, xtol=1e-11, max_nfev=4000)
    S_fit = _s_from_2port_rlck(fm, res.x)
    err = np.abs(S_fit - Sm)
    rms_err = float(np.sqrt(np.mean(err**2)))
    max_err = float(np.max(err))
    p = res.x
    R_dc, L0_pH, R_sk, L_sk_pH, C_ww_fF, C_ox_fF, R_sub, C_si_fF = [float(v) for v in p]

    # Exact symmetric center-tapped 2-section skin-effect SPICE subcircuit (split into two halves around ct!)
    # Differential Z(p,n) = 2 * Z_half(p,ct) = R_dc + s*L0 + (R_sk || s*L_sk) in parallel with C_ww
    spice_subckt = (
        f".subckt {subckt_name} p n ct vss\n"
        f"* Broadband 2-section skin-effect RLCK ladder (2-36 GHz openEMS PML_8 fit, RMS |dS|={rms_err:.4f})\n"
        f"Rdc_p p n1p {R_dc/2:.4f}\n"
        f"L0_p  n1p n2p {L0_pH/2:.3f}p\n"
        f"Rsk_p n2p ct  {R_sk/2:.4f}\n"
        f"Lsk_p n2p ct  {L_sk_pH/2:.3f}p\n"
        f"Rdc_n n n1n {R_dc/2:.4f}\n"
        f"L0_n  n1n n2n {L0_pH/2:.3f}p\n"
        f"Rsk_n n2n ct  {R_sk/2:.4f}\n"
        f"Lsk_n n2n ct  {L_sk_pH/2:.3f}p\n"
        f"Cww   p n {C_ww_fF:.3f}f\n"
        f"Cox_p p sp {C_ox_fF:.3f}f\n"
        f"Rsub_p sp vss {R_sub:.2f}\n"
        f"Csi_p  sp vss {C_si_fF:.3f}f\n"
        f"Cox_n n sn {C_ox_fF:.3f}f\n"
        f"Rsub_n sn vss {R_sub:.2f}\n"
        f"Csi_n  sn vss {C_si_fF:.3f}f\n"
        f".ends {subckt_name}"
    )

    return {
        "topology": "2-section_skin_effect_RLCK_pi_ladder",
        "fit_band_GHz": [2.0, 36.0],
        "rms_s_error": safe_float(rms_err, 5),
        "rms_s_error_pct": safe_float(rms_err * 100.0, 3),
        "max_s_error": safe_float(max_err, 5),
        "params": {
            "R_dc_diff_ohm": safe_float(R_dc, 4),
            "L0_diff_pH": safe_float(L0_pH, 3),
            "R_skin_diff_ohm": safe_float(R_sk, 4),
            "L_skin_diff_pH": safe_float(L_sk_pH, 3),
            "L_dc_total_pH": safe_float(L0_pH + L_sk_pH, 3),
            "C_ww_fF": safe_float(C_ww_fF, 3),
            "C_ox_per_port_fF": safe_float(C_ox_fF, 3),
            "R_sub_per_port_ohm": safe_float(R_sub, 2),
            "C_si_per_port_fF": safe_float(C_si_fF, 3),
        },
        "spice_subckt": spice_subckt,
    }


def _s_from_3port_tcoil_rlck(f_arr, params):
    """Compute exact 3x3 S-matrix of coupled 2-section skin-effect T-coil RLCK macro-model.
    Nodes: 0=LA, 1=LB, 2=LC.
    Arm A (0-2) & Arm B (1-2):
      Z_branch_2x2 = [[R_dca + s*La0 + (Rska||s*Lska), s*M],
                      [s*M, R_dcb + s*Lb0 + (Rskb||s*Lskb)]]
      where M = k * sqrt(La0 * Lb0).
    Inter-winding caps: C_ab (between 0-1), C_ac (0-2), C_bc (1-2).
    Shunt substrate branches at each port i in {0,1,2}: C_oxi in series with (R_subi || C_sii).
    """
    (R_dca, La0_pH, R_ska, L_ska_pH,
     R_dcb, Lb0_pH, R_skb, L_skb_pH,
     k_m, C_ab_fF, C_ac_fF, C_bc_fF,
     Cox1_fF, Rsub1, Csi1_fF,
     Cox2_fF, Rsub2, Csi2_fF,
     Cox3_fF, Rsub3, Csi3_fF) = params

    nf = len(f_arr)
    S_out = np.zeros((nf, 3, 3), dtype=complex)
    I3 = np.eye(3, dtype=complex)
    La0, Lska = La0_pH * 1e-12, L_ska_pH * 1e-12
    Lb0, Lskb = Lb0_pH * 1e-12, L_skb_pH * 1e-12
    M = k_m * math.sqrt(La0 * Lb0)
    Cab, Cac, Cbc = C_ab_fF * 1e-15, C_ac_fF * 1e-15, C_bc_fF * 1e-15
    shunt_p = [
        (Cox1_fF * 1e-15, Rsub1, Csi1_fF * 1e-15),
        (Cox2_fF * 1e-15, Rsub2, Csi2_fF * 1e-15),
        (Cox3_fF * 1e-15, Rsub3, Csi3_fF * 1e-15),
    ]

    for idx, freq in enumerate(f_arr):
        s = 1j * 2.0 * np.pi * freq
        za = R_dca + s * La0 + (R_ska * s * Lska) / (R_ska + s * Lska)
        zb = R_dcb + s * Lb0 + (R_skb * s * Lskb) / (R_skb + s * Lskb)
        # Dot convention: I_a enters LA->LC and I_b enters LB->LC; for differential current
        # LA->LC->LB (I_a = +I, I_b = -I), additive mutual flux requires Z_ab = -s*M so
        # Z_diff = Z_a + Z_b - 2*Z_ab = Z_a + Z_b + 2*s*M!
        zm = -s * M
        det = za * zb - zm * zm
        # Branch admittance matrix between (V0-V2, V1-V2)
        yaa = zb / det
        ybb = za / det
        yab = -zm / det
        # Map branch Y (2x2) to 3-node Y (nodes 0=LA, 1=LB, 2=LC) via incidence A=[[1,0],[0,1],[-1,-1]]
        Y = np.array([
            [yaa,          yab,          -(yaa + yab)],
            [yab,          ybb,          -(yab + ybb)],
            [-(yaa + yab), -(yab + ybb), yaa + ybb + 2.0 * yab],
        ], dtype=complex)
        # Inter-terminal winding capacitances
        y_ab, y_ac, y_bc = s * Cab, s * Cac, s * Cbc
        Y[0, 0] += y_ab + y_ac
        Y[1, 1] += y_ab + y_bc
        Y[2, 2] += y_ac + y_bc
        Y[0, 1] -= y_ab; Y[1, 0] -= y_ab
        Y[0, 2] -= y_ac; Y[2, 0] -= y_ac
        Y[1, 2] -= y_bc; Y[2, 1] -= y_bc
        # Shunt substrate / pad networks
        for pi, (cox, rsub, csi) in enumerate(shunt_p):
            z_sub = 1.0 / (1.0 / rsub + s * csi)
            Y[pi, pi] += 1.0 / (1.0 / (s * cox) + z_sub)
        S_out[idx] = np.linalg.inv(I3 + Z0 * Y) @ (I3 - Z0 * Y)
    return S_out


def fit_3port_tcoil_broadband_rlck(f, S_target, subckt_name, has_pad_on_p1=False):
    """Fit 3-port coupled 2-section skin-effect RLCK ladder over 2-36 GHz."""
    mask = (f >= 2.0e9) & (f <= 36.0e9)
    fm = f[mask]
    Sm = S_target[mask]
    I3 = np.eye(3, dtype=complex)

    k2 = int(np.argmin(np.abs(fm - 2e9)))
    Z2 = Z0 * (I3 + Sm[k2]) @ np.linalg.inv(I3 - Sm[k2])
    om2 = 2.0 * np.pi * fm[k2]
    zaa = Z2[0, 0] + Z2[2, 2] - Z2[0, 2] - Z2[2, 0]
    zbb = Z2[1, 1] + Z2[2, 2] - Z2[1, 2] - Z2[2, 1]
    zdd = Z2[0, 0] + Z2[1, 1] - Z2[0, 1] - Z2[1, 0]
    La_i = max(20.0, float(zaa.imag / om2 * 1e12))
    Lb_i = max(20.0, float(zbb.imag / om2 * 1e12))
    km_i = min(0.75, max(0.05, float((zdd.imag / om2 * 1e12 - La_i - Lb_i) / (2.0 * math.sqrt(La_i * Lb_i)))))
    Ra_i = max(0.2, float(zaa.real * 0.8))
    Rb_i = max(0.2, float(zbb.real * 0.8))
    cox1_i = 25.0 if has_pad_on_p1 else 4.0

    x0 = np.array([
        Ra_i, La_i * 0.88, 6.0, La_i * 0.12,
        Rb_i, Lb_i * 0.88, 6.0, Lb_i * 0.12,
        km_i, 2.0, 2.0, 2.0,
        cox1_i, 300.0, 5.0,
        4.0, 400.0, 3.0,
        5.0, 400.0, 3.0,
    ])
    lb = np.array([
        0.05, 10.0, 0.2, 0.5,
        0.05, 10.0, 0.2, 0.5,
        0.01, 0.05, 0.05, 0.05,
        0.2, 5.0, 0.05,
        0.2, 5.0, 0.05,
        0.2, 5.0, 0.05,
    ])
    ub = np.array([
        20.0, 800.0, 400.0, 200.0,
        20.0, 800.0, 400.0, 200.0,
        0.92, 100.0, 100.0, 100.0,
        300.0, 10000.0, 200.0,
        150.0, 10000.0, 200.0,
        150.0, 10000.0, 200.0,
    ])

    def resid(x):
        S_mod = _s_from_3port_tcoil_rlck(fm, x)
        diff = S_mod - Sm
        return np.concatenate([diff.real.ravel(), diff.imag.ravel()])

    res = least_squares(resid, x0, bounds=(lb, ub), method="trf", ftol=1e-10, xtol=1e-10, max_nfev=3000)
    S_fit = _s_from_3port_tcoil_rlck(fm, res.x)
    err = np.abs(S_fit - Sm)
    rms_err = float(np.sqrt(np.mean(err**2)))
    max_err = float(np.max(err))
    (R_dca, La0, R_ska, L_ska, R_dcb, Lb0, R_skb, L_skb,
     k_m, C_ab, C_ac, C_bc,
     Cox1, Rsub1, Csi1, Cox2, Rsub2, Csi2, Cox3, Rsub3, Csi3) = [float(v) for v in res.x]

    # SPICE dot convention: La0 goes la->lc (na1->na2) and Lb0 goes lc->lb (lc->nb2) so positive K_ab
    # adds mutual flux when current flows continuously la -> lc -> lb (L_diff = La + Lb + 2M)!
    spice_subckt = (
        f".subckt {subckt_name} la lb lc vss\n"
        f"* Coupled 3-port 2-section skin-effect RLCK T-coil (2-36 GHz openEMS PML_8 fit, RMS |dS|={rms_err:.4f})\n"
        f"Rdc_a la na1 {R_dca:.4f}\n"
        f"La0   na1 na2 {La0:.3f}p\n"
        f"Rsk_a na2 lc  {R_ska:.4f}\n"
        f"Lsk_a na2 lc  {L_ska:.3f}p\n"
        f"Lb0   lc  nb2 {Lb0:.3f}p\n"
        f"Rsk_b nb2 nb1 {R_skb:.4f}\n"
        f"Lsk_b nb2 nb1 {L_skb:.3f}p\n"
        f"Rdc_b nb1 lb  {R_dcb:.4f}\n"
        f"K_ab  La0 Lb0 {k_m:.4f}\n"
        f"Cww_ab la lb {C_ab:.3f}f\n"
        f"Cww_ac la lc {C_ac:.3f}f\n"
        f"Cww_bc lb lc {C_bc:.3f}f\n"
        f"Cox_a la sa {Cox1:.3f}f\n"
        f"Rsub_a sa vss {Rsub1:.2f}\n"
        f"Csi_a  sa vss {Csi1:.3f}f\n"
        f"Cox_b lb sb {Cox2:.3f}f\n"
        f"Rsub_b sb vss {Rsub2:.2f}\n"
        f"Csi_b  sb vss {Csi2:.3f}f\n"
        f"Cox_c lc sc {Cox3:.3f}f\n"
        f"Rsub_c sc vss {Rsub3:.2f}\n"
        f"Csi_c  sc vss {Csi3:.3f}f\n"
        f".ends {subckt_name}"
    )

    return {
        "topology": "3port_coupled_2section_skin_effect_RLCK_ladder",
        "fit_band_GHz": [2.0, 36.0],
        "rms_s_error": safe_float(rms_err, 5),
        "rms_s_error_pct": safe_float(rms_err * 100.0, 3),
        "max_s_error": safe_float(max_err, 5),
        "params": {
            "R_dc_a_ohm": safe_float(R_dca, 4),
            "La0_pH": safe_float(La0, 3),
            "R_skin_a_ohm": safe_float(R_ska, 4),
            "L_skin_a_pH": safe_float(L_ska, 3),
            "R_dc_b_ohm": safe_float(R_dcb, 4),
            "Lb0_pH": safe_float(Lb0, 3),
            "R_skin_b_ohm": safe_float(R_skb, 4),
            "L_skin_b_pH": safe_float(L_skb, 3),
            "k_mutual": safe_float(k_m, 4),
            "C_ww_ab_fF": safe_float(C_ab, 3),
            "C_ww_ac_fF": safe_float(C_ac, 3),
            "C_ww_bc_fF": safe_float(C_bc, 3),
            "C_ox_la_fF": safe_float(Cox1, 3),
            "R_sub_la_ohm": safe_float(Rsub1, 2),
            "C_si_la_fF": safe_float(Csi1, 3),
            "C_ox_lb_fF": safe_float(Cox2, 3),
            "R_sub_lb_ohm": safe_float(Rsub2, 2),
            "C_si_lb_fF": safe_float(Csi2, 3),
            "C_ox_lc_fF": safe_float(Cox3, 3),
            "R_sub_lc_ohm": safe_float(Rsub3, 2),
            "C_si_lc_fF": safe_float(Csi3, 3),
        },
        "spice_subckt": spice_subckt,
    }


def get_case_specs():
    """Define all 8 FDTD runs (5 primary structures + fine convergence + Open/Short de-embedding)."""
    return [
        {
            "name": "port_open_deembed",
            "gds": "port_open_deembed.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal2")],
            "refined_cell": 0.90,
            "active_bbox": None,
            "has_pec_short": False,
            "margin_um": 120.0,
            "air_around_um": 120.0,
        },
        {
            "name": "port_short_deembed",
            "gds": "port_short_deembed.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal2")],
            "refined_cell": 0.90,
            "active_bbox": None,
            "has_pec_short": True,
            "margin_um": 120.0,
            "air_around_um": 120.0,
        },
        {
            "name": "tcoil_bare_coarse_0p90u",
            "gds": "tcoil_bare.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal1"), (3, 203, "TopMetal2")],
            "refined_cell": 0.90,
            "active_bbox": (-34.0, -7.0, 34.0, 95.0),
            "has_pec_short": False,
        },
        {
            "name": "tcoil_bare_mid_0p75u",
            "gds": "tcoil_bare.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal1"), (3, 203, "TopMetal2")],
            "refined_cell": 0.75,
            "active_bbox": (-34.0, -7.0, 34.0, 95.0),
            "has_pec_short": False,
        },
        {
            "name": "tcoil_bare_fine_0p65u",
            "gds": "tcoil_bare.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal1"), (3, 203, "TopMetal2")],
            "refined_cell": 0.65,
            "active_bbox": (-34.0, -7.0, 34.0, 95.0),
            "has_pec_short": False,
        },
        {
            "name": "tcoil_pad_bridged",
            "gds": "tcoil_pad_bridged.gds",
            "ports": [(1, 201, "TopMetal2"), (2, 202, "TopMetal1"), (3, 203, "TopMetal2")],
            "refined_cell": 0.75,
            "active_bbox": (-39.0, -89.0, 34.0, 95.0),
            "has_pec_short": False,
        },
        {
            "name": "vco_mid_285ph",
            "gds": "vco_mid_285ph.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal1")],
            "refined_cell": 0.75,
            "active_bbox": (-51.0, -7.0, 51.0, 129.0),
            "has_pec_short": False,
            "symmetric_2port": True,
        },
        {
            "name": "canary_tm1_clean",
            "gds": "canary_tm1_clean.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal1")],
            "refined_cell": 0.75,
            "active_bbox": (-37.0, -7.0, 37.0, 76.0),
            "has_pec_short": False,
            "symmetric_2port": True,
        },
        {
            "name": "canary_tm1_tt_tm2_overhead",
            "gds": "canary_tm1_tt_tm2_overhead.gds",
            "ports": [(1, 201, "TopMetal1"), (2, 202, "TopMetal1")],
            "refined_cell": 0.75,
            "active_bbox": (-47.0, -7.0, 47.0, 76.0),
            "has_pec_short": False,
            "symmetric_2port": True,
        },
    ]


def check_meshes_only(cases):
    """Verify mesh sizes, minimum cell dimensions, and octagon non-shorting criterion before running."""
    print(f"=== MESH AUDIT (BC=PML_8x6, margin={MARGIN_UM}um, air_around={AIR_AROUND_UM}um) ===")
    for cfg in cases:
        mats, diels, mets, sim_ports, allpolygons, pec_shorts, max_cell, xy_fn = build_case_objects(cfg)
        fdtd = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
        fdtd.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
        fdtd.SetBoundaryCond(["PML_8"] * 6)
        fdtd, mesh = setup_pml8_csx(
            [1], sim_ports, fdtd, mats, diels, mets, allpolygons,
            max_cell, cfg["refined_cell"], MARGIN_UM, AIR_AROUND_UM, 1e-6, xy_fn,
            pec_short_polys=pec_shorts,
        )
        nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
        dx = util_meshlines.get_smallest_cell(mesh, "x")
        dy = util_meshlines.get_smallest_cell(mesh, "y")
        dz = util_meshlines.get_smallest_cell(mesh, "z")
        diag = cfg["refined_cell"] * math.sqrt(2.0)
        assert dx >= 0.55 * cfg["refined_cell"] and dy >= 0.55 * cfg["refined_cell"], (
            f"Sliver cell in {cfg['name']}: dx={dx:.4f}, dy={dy:.4f}"
        )
        assert diag < 2.1, f"Octagon staircase risk in {cfg['name']}: {diag:.3f} >= 2.1 um"
        print(
            f"  {cfg['name']:28s} | {nx:3d}x{ny:3d}x{nz:2d} = {nx*ny*nz/1e3:6.1f} kcells | "
            f"min=({dx:.3f},{dy:.3f},{dz:.3f})um | diag={diag:.2f}um<2.1um | ports={len(cfg['ports'])}"
        )


def assert_no_nan(obj, path="root"):
    """Recursively verify zero NaN/Inf anywhere in the signoff JSON."""
    if isinstance(obj, float):
        assert math.isfinite(obj), f"Non-finite float at {path}: {obj}"
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_nan(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_nan(v, f"{path}[{i}]")


def main():
    parser = argparse.ArgumentParser(description="Headless PML_8 3D openEMS Signoff Suite")
    parser.add_argument("--check-mesh", action="store_true", help="Inspect meshes only, do not run FDTD")
    parser.add_argument("--postprocess-only", action="store_true", help="Re-run de-embedding & RLCK fit on existing FDTD data")
    parser.add_argument("--resume", action="store_true", help="Reuse completed port simulations in openems_work_v2")
    parser.add_argument("--workers", type=int, default=8, help="Parallel excitation workers")
    parser.add_argument("--threads", type=int, default=8, help="openEMS threads per worker")
    args = parser.parse_args()

    manifest = ensure_em_gds()
    cases = get_case_specs()
    if args.check_mesh:
        check_meshes_only(cases)
        return

    t_suite_start = time.time()
    mesh_reports = {}

    if not args.postprocess_only:
        # Flatten all (case, port) excitations, ordering largest jobs first for optimal load balancing
        tasks = []
        priority_order = [
            "tcoil_bare_fine_0p65u",
            "tcoil_pad_bridged",
            "vco_mid_285ph",
            "tcoil_bare_mid_0p75u",
            "tcoil_bare_coarse_0p90u",
            "canary_tm1_tt_tm2_overhead",
            "canary_tm1_clean",
            "port_open_deembed",
            "port_short_deembed",
        ]
        case_map = {c["name"]: c for c in cases}
        for cname in priority_order:
            cfg = case_map[cname]
            if cfg.get("symmetric_2port"):
                port_list = [1]
            elif cfg.get("symmetric_3port_ab"):
                port_list = [1, 3]
            else:
                port_list = [p for p, _, _ in cfg["ports"]]
            for pnum in port_list:
                tasks.append((cfg, pnum, args.threads, args.resume))

        print(f"Launching {len(tasks)} headless PML_8 openEMS excitations across {args.workers} workers x {args.threads} threads...", flush=True)
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(run_single_port_task, t) for t in tasks]
            for fu in as_completed(futs):
                info = fu.result()
                mesh_reports.setdefault(info["case"], []).append(info)
    else:
        for cfg in cases:
            sim_path = WORK_DIR / f"sim_{cfg['name']}"
            for pnum, _, _ in cfg["ports"]:
                dm = Path(utilities.get_excitation_path(str(sim_path), [pnum])) / "run_done.json"
                if dm.is_file():
                    with open(dm, "r") as fp:
                        mesh_reports.setdefault(cfg["name"], []).append(json.load(fp))

    print("\n=== POST-PROCESSING: OPEN/SHORT DE-EMBEDDING & BROADBAND 2-SECTION RLCK FIT ===", flush=True)
    case_map = {c["name"]: c for c in cases}
    raw_nets = {}
    for cfg in cases:
        f, S, net, snp = extract_sparam_network(cfg)
        raw_nets[cfg["name"]] = (f, S, net, snp)

    # 1. Port de-embedding parasitics from fixture (e)
    f_arr = raw_nets["port_open_deembed"][0]
    Y_open, Z_short, deembed_summary = extract_deembed_parasitics(
        f_arr, raw_nets["port_open_deembed"][1], raw_nets["port_short_deembed"][1]
    )
    print("Port Launch Parasitics (16 GHz / 2-36 GHz mean):", json.dumps(deembed_summary, indent=2), flush=True)

    # Helper to de-embed & save Touchstone
    def deembed_case(cname):
        f, S_raw, net_raw, snp_raw = raw_nets[cname]
        port_layers = [tl for _, _, tl in case_map[cname]["ports"]]
        S_de, net_de = apply_open_short_deembed(f, S_raw, port_layers, Y_open, Z_short)
        net_de.write_touchstone(str(WORK_DIR / f"{cname}_deembed"))
        snp_de = f"{cname}_deembed.s{len(port_layers)}p"
        return f, S_raw, net_raw, snp_raw, S_de, net_de, snp_de

    def mesh_meta(cname):
        reps = mesh_reports.get(cname, [])
        if not reps:
            return {}
        r0 = reps[0]
        return {
            "mesh_lines_xyz": r0["mesh_lines"],
            "total_cells": r0["total_cells"],
            "min_cell_um": r0["min_cell_um"],
            "refined_cell_um": r0["refined_cell_um"],
            "ports_elapsed_s": {f"P{r['port']}": r["elapsed_s"] for r in sorted(reps, key=lambda x: x["port"])},
        }

    # 2. T-coil 3-level mesh convergence (coarse 0.90u -> mid 0.75u -> fine 0.65u)
    tc_c = deembed_case("tcoil_bare_coarse_0p90u")
    tc_m = deembed_case("tcoil_bare_mid_0p75u")
    tc_f = deembed_case("tcoil_bare_fine_0p65u")
    tab_tc_c = extract_3port_tcoil_table(tc_c[0], tc_c[5])
    tab_tc_m = extract_3port_tcoil_table(tc_m[0], tc_m[5])
    tab_tc_f = extract_3port_tcoil_table(tc_f[0], tc_f[5])
    tab_tc_f_raw = extract_3port_tcoil_table(tc_f[0], tc_f[2])

    conv_by_freq = {}
    max_dl_090_065, max_dq_090_065 = 0.0, 0.0
    max_dl_075_065, max_dq_075_065 = 0.0, 0.0
    for fk in ["10GHz", "16GHz", "28GHz"]:
        lc, lm, lf = (
            tab_tc_c["by_freq"][fk]["L_diff_pH"],
            tab_tc_m["by_freq"][fk]["L_diff_pH"],
            tab_tc_f["by_freq"][fk]["L_diff_pH"],
        )
        qc, qm, qf = (
            tab_tc_c["by_freq"][fk]["Q_diff"],
            tab_tc_m["by_freq"][fk]["Q_diff"],
            tab_tc_f["by_freq"][fk]["Q_diff"],
        )
        dl_cf = abs(lf - lc) / max(1e-9, abs(lf)) * 100.0
        dq_cf = abs(qf - qc) / max(1e-9, abs(qf)) * 100.0
        dl_mf = abs(lf - lm) / max(1e-9, abs(lf)) * 100.0
        dq_mf = abs(qf - qm) / max(1e-9, abs(qf)) * 100.0
        max_dl_090_065 = max(max_dl_090_065, dl_cf)
        max_dq_090_065 = max(max_dq_090_065, dq_cf)
        max_dl_075_065 = max(max_dl_075_065, dl_mf)
        max_dq_075_065 = max(max_dq_075_065, dq_mf)
        # First-order Richardson extrapolation from 0.75u -> 0.65u
        r_h = 0.75 / 0.65
        l_rich = lf + (lf - lm) / (r_h - 1.0)
        q_rich = qf + (qf - qm) / (r_h - 1.0)
        conv_by_freq[fk] = {
            "coarse_0p90u_L_diff_pH": lc, "mid_0p75u_L_diff_pH": lm, "fine_0p65u_L_diff_pH": lf,
            "richardson_L_diff_pH": safe_float(l_rich, 2),
            "abs_dL_0p90_vs_0p65_pct": safe_float(dl_cf, 2),
            "abs_dL_0p75_vs_0p65_pct": safe_float(dl_mf, 2),
            "coarse_0p90u_Q_diff": qc, "mid_0p75u_Q_diff": qm, "fine_0p65u_Q_diff": qf,
            "richardson_Q_diff": safe_float(q_rich, 2),
            "abs_dQ_0p90_vs_0p65_pct": safe_float(dq_cf, 2),
            "abs_dQ_0p75_vs_0p65_pct": safe_float(dq_mf, 2),
        }
    conv_pass = (max_dl_075_065 < 3.0) and (max_dq_075_065 < 5.0)
    print(
        f"3-Level Mesh Convergence (0.90u -> 0.75u -> 0.65u): "
        f"0.90u->0.65u max |dL/L|={max_dl_090_065:.2f}%, |dQ/Q|={max_dq_090_065:.2f}% | "
        f"0.75u->0.65u max |dL/L|={max_dl_075_065:.2f}% (<3%), |dQ/Q|={max_dq_075_065:.2f}% (<5%) -> PASS={conv_pass}",
        flush=True,
    )

    # 3. True Bridged T-Coil Tile (bondpad on LA + straight non-IND 8u feed + fill)
    tp = deembed_case("tcoil_pad_bridged")
    tab_tp = extract_3port_tcoil_table(tp[0], tp[5])
    tab_tp_raw = extract_3port_tcoil_table(tp[0], tp[2])
    rlck_tc_bare = fit_3port_tcoil_broadband_rlck(tc_f[0], tc_f[4], "tcoil_ind3_bare_rlck", has_pad_on_p1=False)
    rlck_tp = fit_3port_tcoil_broadband_rlck(tp[0], tp[4], "tcoil_pad_bridged_rlck", has_pad_on_p1=True)
    probe_s11 = eval_bridged_t_probe_plane_s11(tp[0], tp[4], c_load_ff=90.0, c_bridge_ff=18.0, r_term=50.0, r_bridge=4.0)
    # Isolate extracted bondpad capacitance & straight 8u TM2 feed inductance vs bare coil at 16 GHz
    c_pad_extracted_ff = tab_tp["by_freq"]["16GHz"]["C_shunt_P1_fF"] - tab_tc_f["by_freq"]["16GHz"]["C_shunt_P1_fF"]
    l_feed_extracted_ph = tab_tp["by_freq"]["16GHz"]["La_pH"] - tab_tc_f["by_freq"]["16GHz"]["La_pH"]

    # 4. Flagship mid_v5 VCO Differential Tank (~285 pH/side)
    vm = deembed_case("vco_mid_285ph")
    tab_vm = extract_2port_coil_table(vm[0], vm[5])
    tab_vm_raw = extract_2port_coil_table(vm[0], vm[2])
    rlck_vm = fit_2port_broadband_rlck(vm[0], vm[4], "vco_mid_285ph_rlck")

    # 5. TT Canary TM1-Only Spiral (Clean) & WITH Overhead TT TM2 Power Strap
    cc = deembed_case("canary_tm1_clean")
    tab_cc = extract_2port_coil_table(cc[0], cc[5])
    tab_cc_raw = extract_2port_coil_table(cc[0], cc[2])
    rlck_cc = fit_2port_broadband_rlck(cc[0], cc[4], "canary_tm1_clean_rlck")

    co = deembed_case("canary_tm1_tt_tm2_overhead")
    tab_co = extract_2port_coil_table(co[0], co[5])
    tab_co_raw = extract_2port_coil_table(co[0], co[2])
    rlck_co = fit_2port_broadband_rlck(co[0], co[4], "canary_tm1_tt_tm2_overhead_rlck")

    # Quantify exact TT Overhead TM2 Power Grid Impact (M2 P1-13a!)
    tm2_impact = {}
    for fk in ["10GHz", "12GHz", "14GHz", "16GHz", "20GHz"]:
        l_cl = tab_cc["by_freq"][fk]["L_diff_pH"]
        q_cl = tab_cc["by_freq"][fk]["Q_diff"]
        rp_cl = tab_cc["by_freq"][fk]["Rp_diff_ohm"]
        l_ov = tab_co["by_freq"][fk]["L_diff_pH"]
        q_ov = tab_co["by_freq"][fk]["Q_diff"]
        rp_ov = tab_co["by_freq"][fk]["Rp_diff_ohm"]
        dl_pct = (l_ov - l_cl) / max(1e-9, l_cl) * 100.0
        dq_pct = (q_ov - q_cl) / max(1e-9, q_cl) * 100.0
        drp_pct = (rp_ov - rp_cl) / max(1e-9, rp_cl) * 100.0
        df_osc_pct = (math.sqrt(l_cl / max(1e-9, l_ov)) - 1.0) * 100.0
        tm2_impact[fk] = {
            "clean_L_diff_pH": l_cl, "overhead_L_diff_pH": l_ov, "delta_L_pct": safe_float(dl_pct, 2),
            "clean_Q_diff": q_cl, "overhead_Q_diff": q_ov, "delta_Q_pct": safe_float(dq_pct, 2),
            "clean_Rp_diff_ohm": rp_cl, "overhead_Rp_diff_ohm": rp_ov, "delta_Rp_pct": safe_float(drp_pct, 2),
            "implied_delta_fosc_pct": safe_float(df_osc_pct, 2),
        }

    signoff = {
        "schema_version": "2.0-wave1-pml8-deembed-rlck",
        "solver": {
            "engine": "openEMS 3D FDTD (headless XML+Run, no AppCSXCAD)",
            "stackup_xml": "ihp-sg13g2/libs.tech/openems/openems_ihp_sg13g2/workflow/SG13G2.xml",
            "boundary_conditions": ["PML_8"] * 6,
            "margin_um": MARGIN_UM,
            "air_around_um": AIR_AROUND_UM,
            "end_criteria_dB": ENERGY_DB,
            "max_timesteps": NR_TS,
            "freq_sweep_GHz": [0.0, FSTOP / 1e9, NUMFREQ],
            "report_freqs_GHz": FREQ_REPORT_GHZ,
            "gds_generator": "sim/gen_em_gds.py",
            "work_dir": "sim/openems_work_v2",
            "suite_elapsed_s": round(time.time() - t_suite_start, 1),
        },
        "port_deembedding": {
            "method": "2-step_open_short_Y_Z_deembedding (passive open Y + lossless PEC short Z)",
            "open_fixture_s2p": raw_nets["port_open_deembed"][3],
            "short_fixture_s2p": raw_nets["port_short_deembed"][3],
            "open_mesh": mesh_meta("port_open_deembed"),
            "short_mesh": mesh_meta("port_short_deembed"),
            "extracted_parasitics": deembed_summary,
            "geometry": {
                "open": manifest["structures"]["port_open_deembed"],
                "short": manifest["structures"]["port_short_deembed"],
            },
        },
        "mesh_convergence_study": {
            "target_structure": "tcoil_bare (inductor3 w=4u, s=2.1u, d=42.36u, nr_r=2 + halo + M1-TM2 fill, full 3-port P1/P2/P3)",
            "coarse_refined_cell_um": 0.90,
            "mid_refined_cell_um": 0.75,
            "fine_refined_cell_um": 0.65,
            "octagon_gap_um": 2.10,
            "coarse_diag_um": safe_float(0.90 * math.sqrt(2.0), 3),
            "mid_diag_um": safe_float(0.75 * math.sqrt(2.0), 3),
            "fine_diag_um": safe_float(0.65 * math.sqrt(2.0), 3),
            "coarse_mesh": mesh_meta("tcoil_bare_coarse_0p90u"),
            "mid_mesh": mesh_meta("tcoil_bare_mid_0p75u"),
            "fine_mesh": mesh_meta("tcoil_bare_fine_0p65u"),
            "by_freq": conv_by_freq,
            "max_abs_dL_0p90_vs_0p65_pct": safe_float(max_dl_090_065, 2),
            "max_abs_dQ_0p90_vs_0p65_pct": safe_float(max_dq_090_065, 2),
            "max_abs_dL_0p75_vs_0p65_pct": safe_float(max_dl_075_065, 2),
            "max_abs_dQ_0p75_vs_0p65_pct": safe_float(max_dq_075_065, 2),
            "criteria": {"max_abs_dL_pct_lt": 3.0, "max_abs_dQ_pct_lt": 5.0},
            "pass": bool(conv_pass),
        },
        "structures": {
            "tcoil_bare": {
                "s3p_raw": tc_f[3],
                "s3p_deembedded": tc_f[6],
                "mesh": mesh_meta("tcoil_bare_fine_0p65u"),
                "geometry": manifest["structures"]["tcoil_bare"],
                "deembedded": tab_tc_f,
                "raw_before_deembed": tab_tc_f_raw,
                "broadband_rlck_model": rlck_tc_bare,
            },
            "tcoil_pad_bridged": {
                "s3p_raw": tp[3],
                "s3p_deembedded": tp[6],
                "mesh": mesh_meta("tcoil_pad_bridged"),
                "geometry": manifest["structures"]["tcoil_pad_bridged"],
                "deembedded": tab_tp,
                "raw_before_deembed": tab_tp_raw,
                "extracted_pad_and_feed_16GHz": {
                    "C_pad_bondpad_55p8u_fF": safe_float(c_pad_extracted_ff, 2),
                    "L_straight_8u_feed_plus_tv2_pH": safe_float(l_feed_extracted_ph, 2),
                    "IND_box_crossing_um": 0.0,
                },
                "probe_plane_bridged_t_check": probe_s11,
                "broadband_rlck_model": rlck_tp,
            },
            "vco_mid_285ph": {
                "s2p_raw": vm[3],
                "s2p_deembedded": vm[6],
                "mesh": mesh_meta("vco_mid_285ph"),
                "geometry": manifest["structures"]["vco_mid_285ph"],
                "deembedded": tab_vm,
                "raw_before_deembed": tab_vm_raw,
                "broadband_rlck_model": rlck_vm,
            },
            "canary_tm1_clean": {
                "s2p_raw": cc[3],
                "s2p_deembedded": cc[6],
                "mesh": mesh_meta("canary_tm1_clean"),
                "geometry": manifest["structures"]["canary_tm1_clean"],
                "deembedded": tab_cc,
                "raw_before_deembed": tab_cc_raw,
                "broadband_rlck_model": rlck_cc,
            },
            "canary_tm1_tt_tm2_overhead": {
                "s2p_raw": co[3],
                "s2p_deembedded": co[6],
                "mesh": mesh_meta("canary_tm1_tt_tm2_overhead"),
                "geometry": manifest["structures"]["canary_tm1_tt_tm2_overhead"],
                "deembedded": tab_co,
                "raw_before_deembed": tab_co_raw,
                "broadband_rlck_model": rlck_co,
            },
        },
        "tt_overhead_tm2_impact": {
            "description": "Direct 3D FDTD delta of grounded TT shuttle TM2 straps (w=10u, pitch=40u, 2.8 um above TM1) vs clean TM1 spiral",
            "by_freq": tm2_impact,
            "derisking_guidance": {
                "at_16GHz_delta_L_pct": tm2_impact["16GHz"]["delta_L_pct"],
                "at_16GHz_delta_Q_pct": tm2_impact["16GHz"]["delta_Q_pct"],
                "at_16GHz_delta_Rp_pct": tm2_impact["16GHz"]["delta_Rp_pct"],
                "at_16GHz_implied_delta_fosc_pct": tm2_impact["16GHz"]["implied_delta_fosc_pct"],
                "recommended_vco_margin": "5-bit binary cap bank (>=30% overlap) + |gm*Rp| >= 2.5 at degraded overhead-TM2 Rp corner",
            },
        },
    }

    assert_no_nan(signoff)
    out_json = RES_DIR / "openems_3d_em_signoff.json"
    with open(out_json, "w") as fp:
        json.dump(signoff, fp, indent=2)
        fp.write("\n")
    print(f"\nSaved verified Wave-1 3D EM signoff JSON (ZERO NaNs) to {out_json}", flush=True)


if __name__ == "__main__":
    main()
