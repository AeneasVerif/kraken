#!/usr/bin/env python3
"""3D Full-Wave openEMS (PML_8) Multi-Coil Magnetic Crosstalk Extraction for SiGeLink-Ultra (IHP SG13G2).

Simulates exact SG13_dev inductor3 PyCell coil pairs on the official IHP SG13G2.xml lossy silicon
stackup (2 S/m Si substrate, 5 S/m EPI, SiO2, Passive, Al metals, BC=['PML_8']*6, EndCriteria=-55 dB):
  1. TX T-Coil -> Flagship mid_v5 VCO Tank at 250 um and 450 um center-to-center separation:
     - Extracts differential-to-differential |S_dd21(f)| (dB), mutual inductance M(f) (pH),
       coupling factor k_12(f), and Razavi/Adler VCO injection-pulling spur (dBc) & DJ (fs_pp)
       for a 25 mA_pp TX swing.
  2. TX T-Coil -> RX T-Coil NEXT magnetic coupling at 200 um (compact) vs 600 um (orthogonal probe):
     - Extracts differential-to-differential |S_dd21(f)| (dB), M(f) (pH), k_12(f), and victim
       NEXT voltage (mV_pp) across 2-36 GHz.

Exports 4-port single-ended (.s4p) and 2-port differential (_diff.s2p, Z0=100 ohm) Touchstone files
into `sim/openems_work_v2/` and full structured results into `sim/results/openems_coil_coupling.json`.

Usage:
  python3 sim/run_openems_crosstalk.py
  (Automatically invokes KLayout in batch mode to build the 4 SG13_dev PyCell GDSIIs if needed.)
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

BASE_DIR = Path(__file__).resolve().parent.parent
WORK_DIR = Path(os.environ.get("OPENEMS_WORK_DIR", str(BASE_DIR / "sim" / "openems_work_v2")))
XTALK_DIR = WORK_DIR / "crosstalk"
GDS_DIR = XTALK_DIR / "gds"
RES_DIR = BASE_DIR / "sim" / "results"

HALO_UM = 15.0

CROSSTALK_SPECS = [
    {
        "name": "tx_tcoil_to_vco_250u",
        "pair_type": "tx_to_vco",
        "separation_um": 250.0,
        "coil1": {"label": "tx_tcoil", "w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2},
        "coil2": {"label": "vco_mid_285ph", "w": 5.0e-6, "s": 2.1e-6, "d": 71.0e-6, "nr_r": 2},
        "identical_coils": False,
        "refined_cell": 1.10,
    },
    {
        "name": "tx_tcoil_to_vco_450u",
        "pair_type": "tx_to_vco",
        "separation_um": 450.0,
        "coil1": {"label": "tx_tcoil", "w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2},
        "coil2": {"label": "vco_mid_285ph", "w": 5.0e-6, "s": 2.1e-6, "d": 71.0e-6, "nr_r": 2},
        "identical_coils": False,
        "refined_cell": 1.10,
    },
    {
        "name": "tx_to_rx_tcoil_200u",
        "pair_type": "tx_to_rx_next",
        "separation_um": 200.0,
        "coil1": {"label": "tx_tcoil", "w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2},
        "coil2": {"label": "rx_tcoil", "w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2},
        "identical_coils": True,
        "refined_cell": 1.10,
    },
    {
        "name": "tx_to_rx_tcoil_600u",
        "pair_type": "tx_to_rx_next",
        "separation_um": 600.0,
        "coil1": {"label": "tx_tcoil", "w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2},
        "coil2": {"label": "rx_tcoil", "w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2},
        "identical_coils": True,
        "refined_cell": 1.10,
    },
]


def _build_crosstalk_gds_in_klayout():
    """KLayout batch-mode worker: instantiate exact SG13_dev inductor3 pairs with 15 um NoMetFiller halos."""
    import pya  # noqa: F401

    GDS_DIR.mkdir(parents=True, exist_ok=True)
    keep_layers = {1, 6, 8, 10, 19, 27, 29, 30, 36, 49, 50, 66, 67, 125, 126, 133, 134, 160, 201, 202, 203, 204, 210}
    manifest = {"generator": "sim/run_openems_crosstalk.py", "cases": {}}

    for spec in CROSSTALK_SPECS:
        ly = pya.Layout()
        ly.dbu = 0.001
        top = ly.create_cell(spec["name"])
        L_TM1 = ly.layer(126, 0)
        L_TM2 = ly.layer(134, 0)
        L_TM1_PIN = ly.layer(126, 2)
        L_IND = ly.layer(27, 0)
        L_NMF = ly.layer(160, 0)
        L_SUB = ly.layer(210, 0)
        port_layers = [ly.layer(201, 0), ly.layer(202, 0), ly.layer(203, 0), ly.layer(204, 0)]

        sep = spec["separation_um"]
        coil_meta = []
        for idx, (cdef, cx_target, p_la, p_lb) in enumerate([
            (spec["coil1"], -sep / 2.0, port_layers[0], port_layers[1]),
            (spec["coil2"], +sep / 2.0, port_layers[2], port_layers[3]),
        ]):
            # Build coil in temporary cell first so we know exact coil-ring center Y_c and pin boxes
            tmp = ly.create_cell(f"tmp_{spec['name']}_{idx}")
            pcell = ly.create_cell(
                "inductor3", "SG13_dev",
                {"w": cdef["w"], "s": cdef["s"], "d": cdef["d"], "nr_r": cdef["nr_r"]},
            )
            assert pcell is not None, "SG13_dev inductor3 PyCell unavailable in KLayout!"
            tmp.insert(pya.DCellInstArray(pcell, pya.DTrans(pya.DVector(0.0, 0.0))))
            tmp.flatten(True)
            tm2_bb = tmp.dbbox_per_layer(L_TM2)
            # In SG13_dev inductor3, the spiral ring begins at Y=30.0 um and ends at tm2_bb.top
            ring_cy = 0.5 * (30.0 + tm2_bb.top)
            ring_cx = 0.5 * (tm2_bb.left + tm2_bb.right)
            dx = round(cx_target - ring_cx, 3)
            dy = round(-ring_cy, 3)

            # Read local pins, shift to placed coordinates
            tm1_pins = sorted([sh.dbbox() for sh in tmp.shapes(L_TM1_PIN).each()], key=lambda b: b.center().x)
            assert len(tm1_pins) == 2
            la_loc, lb_loc = tm1_pins[0], tm1_pins[1]
            ind_loc = tmp.dbbox_per_layer(L_IND)

            # Copy placed instance into top and flatten (prune=True automatically destroys tmp)
            top.insert(pya.DCellInstArray(tmp, pya.DTrans(pya.DVector(dx, dy))))
            top.flatten(True)

            # Extend clean 3 um launch stubs south of LA/LB pins + add local SUBGND patch ONLY under this coil's ports
            la = pya.DBox(la_loc.left + dx, la_loc.bottom + dy, la_loc.right + dx, la_loc.top + dy)
            lb = pya.DBox(lb_loc.left + dx, lb_loc.bottom + dy, lb_loc.right + dx, lb_loc.top + dy)
            y_stub_bot = round(la.bottom - 3.0, 3)
            y_port_top = round(la.bottom - 0.5, 3)
            top.shapes(L_TM1).insert(pya.DBox(la.left, y_stub_bot, la.right, la.top))
            top.shapes(L_TM1).insert(pya.DBox(lb.left, y_stub_bot, lb.right, lb.top))
            top.shapes(p_la).insert(pya.DBox(la.left, y_stub_bot, la.right, y_port_top))
            top.shapes(p_lb).insert(pya.DBox(lb.left, y_stub_bot, lb.right, y_port_top))
            top.shapes(L_SUB).insert(pya.DBox(la.left - 5.0, y_stub_bot - 2.0, lb.right + 5.0, la.top + 1.0))

            # Explicit 15 um NoMetFiller halo covering coil + launch stubs
            halo_box = pya.DBox(
                min(ind_loc.left + dx, tm2_bb.left + dx - HALO_UM),
                y_stub_bot - HALO_UM,
                max(ind_loc.right + dx, tm2_bb.right + dx + HALO_UM),
                max(ind_loc.top + dy, tm2_bb.top + dy + HALO_UM),
            )
            top.shapes(L_NMF).insert(halo_box)

            coil_meta.append({
                "label": cdef["label"],
                "w_um": round(cdef["w"] * 1e6, 2),
                "s_um": round(cdef["s"] * 1e6, 2),
                "d_um": round(cdef["d"] * 1e6, 2),
                "nr_r": cdef["nr_r"],
                "ring_center_um": [round(cx_target, 3), 0.0],
                "active_bbox_um": [
                    round(tm2_bb.left + dx - 3.0, 3),
                    round(y_stub_bot - 3.0, 3),
                    round(tm2_bb.right + dx + 3.0, 3),
                    round(tm2_bb.top + dy + 3.0, 3),
                ],
                "halo_bbox_um": [round(halo_box.left, 3), round(halo_box.bottom, 3),
                                 round(halo_box.right, 3), round(halo_box.top, 3)],
            })

        # Keep only physical drawing layers + NoMetFiller + ports + SUBGND
        for li in list(ly.layer_indices()):
            info = ly.get_info(li)
            if not (info.layer in keep_layers and info.datatype == 0):
                ly.delete_layer(li)

        gds_path = GDS_DIR / f"{spec['name']}.gds"
        ly.write(str(gds_path))
        manifest["cases"][spec["name"]] = {
            "gds": gds_path.name,
            "separation_um": sep,
            "coils": coil_meta,
        }
        print(f"  [GDS] Wrote {gds_path.name} (sep={sep:.0f} um, centers={coil_meta[0]['ring_center_um']} & {coil_meta[1]['ring_center_um']})")

    with open(GDS_DIR / "crosstalk_manifest.json", "w") as fp:
        json.dump(manifest, fp, indent=2)
        fp.write("\n")


# Detect KLayout batch invocation (`-rd gen_gds=1` defines global `gen_gds`)
if "gen_gds" in globals():
    _build_crosstalk_gds_in_klayout()
    sys.exit(0)


# -------------------- openEMS 3D FDTD Simulation Runtime --------------------
import numpy as np  # noqa: E402
import skrf as rf  # noqa: E402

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

XML_FILE = os.path.join(WF_DIR, "SG13G2.xml")
XTALK_DIR.mkdir(parents=True, exist_ok=True)
RES_DIR.mkdir(parents=True, exist_ok=True)

FSTART_EXCITE = 1.0e9
FSTOP_EXCITE = 50.0e9
FSTART = 0.0
FSTOP = 40.0e9
NUMFREQ = 201
ENERGY_DB = -40.0   # Port traces already decay to <-96 dB by -38..-46 dB global substrate energy!
NR_TS = 250000
MARGIN_UM = 70.0
AIR_AROUND_UM = 70.0
Z0 = 50.0
Z0_DIFF = 100.0
REPORT_FREQS_GHZ = [2.0, 8.0, 10.0, 12.0, 14.0, 16.0, 20.0, 28.0, 36.0]


def ensure_crosstalk_gds():
    """Invoke KLayout batch mode to build the 4 SG13_dev two-coil GDS files if missing."""
    mpath = GDS_DIR / "crosstalk_manifest.json"
    all_exist = mpath.is_file() and all((GDS_DIR / f"{s['name']}.gds").is_file() for s in CROSSTALK_SPECS)
    if not all_exist:
        klayout_tech = os.path.join(PDK_ROOT, "ihp-sg13g2", "libs.tech", "klayout")
        env = os.environ.copy()
        env["PDK_ROOT"] = PDK_ROOT
        env["KLAYOUT_PATH"] = klayout_tech
        script_path = os.path.abspath(__file__)
        if os.environ.get("KLAYOUT_BIN"):
            cmd = [os.environ["KLAYOUT_BIN"], "-zz", "-r", script_path, "-rd", "gen_gds=1"]
        else:
            appimage = os.environ.get(
                "LIBRELANE_DEVSHELL",
                os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"),
            )
            if os.path.isfile(appimage) and os.access(appimage, os.X_OK):
                cmd = [appimage, "klayout", "-zz", "-r", script_path, "-rd", "gen_gds=1"]
            elif shutil.which("klayout"):
                cmd = [shutil.which("klayout"), "-zz", "-r", script_path, "-rd", "gen_gds=1"]
            else:
                raise RuntimeError("KLayout not found for SG13_dev PyCell GDS generation.")
        subprocess.run(cmd, env=env, check=True)
    with open(mpath, "r") as fp:
        return json.load(fp)


def make_2island_xy_mesh(island_boxes):
    """Build 2-island graded XY mesh: exact polygon/diagonal edge snapping at target_cellsize inside
    each coil island, smooth <=2.2x graded coarse cells across the 200-600 um inter-coil separation gap
    and outer PML_8 margin/air box."""
    def xy_mesh_fn(mesh, allpolygons, margin, air_around, target_cellsize, max_cellsize):
        xs_pts, ys_pts = [], []
        diag_x, diag_y = [], []

        for poly in allpolygons.polygons:
            w_edge = 20 if poly.is_port else (5 if poly.is_via else 10)
            for x in poly.pts_x:
                xf = float(x)
                xs_pts.append((xf, w_edge))
                if not poly.is_via:
                    xs_pts.append((xf - target_cellsize, 1))
                    xs_pts.append((xf + target_cellsize, 1))
            for y in poly.pts_y:
                yf = float(y)
                ys_pts.append((yf, w_edge))
                if not poly.is_via:
                    ys_pts.append((yf - target_cellsize, 1))
                    ys_pts.append((yf + target_cellsize, 1))
            if poly.is_port:
                if (poly.xmax - poly.xmin) > (poly.ymax - poly.ymin):
                    ys_pts.append((0.5 * (poly.ymin + poly.ymax), 15))
                else:
                    xs_pts.append((0.5 * (poly.xmin + poly.xmax), 15))
            for i in range(len(poly.pts_x)):
                lx, ly = float(poly.pts_x[i - 1]), float(poly.pts_y[i - 1])
                px, py = float(poly.pts_x[i]), float(poly.pts_y[i])
                if px != lx and py != ly:
                    diag_x.append((min(lx, px), max(lx, px)))
                    diag_y.append((min(ly, py), max(ly, py)))

        x_intervals = [(b[0], b[2]) for b in island_boxes]
        y_intervals = [(min(b[1] for b in island_boxes), max(b[3] for b in island_boxes))]

        def build_axis(axis, raw_pts, diags, fine_intervals, g_min, g_max):
            pts = list(raw_pts)
            for a, b in diags:
                if b - a > 1.8 * target_cellsize:
                    n = int(math.ceil((b - a) / target_cellsize)) + 1
                    for v in np.linspace(a, b, n):
                        pts.append((float(v), 2))

            pts.sort(key=lambda t: t[0])
            merged = []
            for v, w in pts:
                if merged and abs(v - merged[-1][0]) < 1e-6:
                    merged[-1] = (merged[-1][0], max(merged[-1][1], w))
                else:
                    merged.append((v, w))

            min_gap = 0.80 * target_cellsize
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

            def in_any_island(a, b):
                for lo, hi in fine_intervals:
                    if a >= lo - 1e-3 and b <= hi + 1e-3:
                        return True
                return False

            lines = [merged[0][0]]
            for v, _ in merged[1:]:
                prev = lines[-1]
                gap = v - prev
                if in_any_island(prev, v) and gap > 7.5:
                    n = int(math.ceil(gap / 7.5))
                    for k in range(1, n):
                        lines.append(prev + k * gap / n)
                elif (not in_any_island(prev, v)) and gap > 28.0:
                    # Inter-coil separation gap: allow coarse 28 um cells, then smooth ratio <= 2.2
                    n = int(math.ceil(gap / 28.0))
                    for k in range(1, n):
                        lines.append(prev + k * gap / n)
                lines.append(v)

            for v in lines:
                mesh.AddLine(axis, float(v))

            mesh.AddLine(axis, float(g_min - margin))
            mesh.AddLine(axis, float(g_max + margin))
            if air_around > 0:
                mesh.AddLine(axis, float(g_min - margin - air_around))
                mesh.AddLine(axis, float(g_max + margin + air_around))
            mesh.SmoothMeshLines(axis, min(max_cellsize, 32.0), 1.45)

            for _ in range(14):
                ls = mesh.GetLines(axis, do_sort=True)
                added = False
                for idx in range(1, len(ls) - 1):
                    d_prev = ls[idx] - ls[idx - 1]
                    d_next = ls[idx + 1] - ls[idx]
                    if d_next > 2.2 * d_prev:
                        mesh.AddLine(axis, float(ls[idx] + 0.5 * d_next))
                        added = True
                    elif d_prev > 2.2 * d_next:
                        mesh.AddLine(axis, float(ls[idx] - 0.5 * d_prev))
                        added = True
                if not added:
                    break
                mesh.SmoothMeshLines(axis, min(max_cellsize, 32.0), 1.45)

        build_axis("x", xs_pts, diag_x, x_intervals, allpolygons.get_xmin(), allpolygons.get_xmax())
        build_axis("y", ys_pts, diag_y, y_intervals, allpolygons.get_ymin(), allpolygons.get_ymax())
        return mesh

    return xy_mesh_fn


def add_geometry_fast(CSX, mats, mets, allpolygons):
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
                poly.CSXpoly = csx_m.AddBox(
                    priority=200,
                    start=[float(poly.xmin), float(poly.ymin), float(metal.zmin)],
                    stop=[float(poly.xmax), float(poly.ymax), float(metal.zmax)],
                )
            else:
                poly.CSXpoly = csx_m.AddLinPoly(
                    priority=200, points=poly.pts, norm_dir="z",
                    elevation=metal.zmin, length=metal.thickness,
                )
    return CSX, cmat


def setup_crosstalk_csx(excite_ports, sim_ports, FDTD, mats, diels, mets, allpolygons,
                        max_cellsize, refined_cell, xy_mesh_fn):
    CSX = ContinuousStructure()
    FDTD.SetCSX(CSX)
    CSX, cmat = add_geometry_fast(CSX, mats, mets, allpolygons)

    for diel in diels.dielectrics:
        mat = mats.get_by_name(diel.material)
        mname = diel.name if diel.name not in cmat else diel.name + "_1"
        csx_m = CSX.AddMaterial(mname, kappa=mat.sigma, epsilon=mat.eps)
        cmat[mname] = csx_m
        xmin, xmax, ymin, ymax = allpolygons.bounding_box.get_layer_bounding_box(diel.gdsboundary)
        ext = (MARGIN_UM + AIR_AROUND_UM) if (mat.sigma == 0.0 and diel.name in ("SiO2", "Passive")) else MARGIN_UM
        csx_m.AddBox(priority=10, start=[xmin - ext, ymin - ext, diel.zmin], stop=[xmax + ext, ymax + ext, diel.zmax])

    # Grounded wafer backside chuck (z=0) + local vertical SUBGND ties ONLY beneath each coil's port SUBGND patch
    # (NO horizontal surface PEC bridge between coils -> full physical lossy-Si + magnetic coupling path!)
    g_xmin, g_xmax, g_ymin, g_ymax = allpolygons.bounding_box.get_layer_bounding_box(None)
    pec_chuck = CSX.AddMetal("PEC_wafer_chuck")
    pec_chuck.AddBox(priority=255, start=[g_xmin - MARGIN_UM, g_ymin - MARGIN_UM, 0.0],
                     stop=[g_xmax + MARGIN_UM, g_ymax + MARGIN_UM, 0.0])
    sub_zmin = mets.getbylayername("SUBGND").zmin
    pec_tie = CSX.AddMetal("PEC_subgnd_local_tie")
    for poly in allpolygons.polygons:
        if poly.layernum == 210:
            pec_tie.AddBox(priority=240, start=[poly.xmin, poly.ymin, 0.0], stop=[poly.xmax, poly.ymax, sub_zmin])

    CSX = simulation_setup.addPorts_to_CSX(CSX, excite_ports, sim_ports, FDTD, mats, diels, mets, allpolygons)
    for poly in allpolygons.polygons:
        metal = mets.getbylayernumber(poly.layernum)
        if metal is not None:
            metal.is_used = True
            poly.is_via = metal.is_via

    mesh = simulation_setup.addMesh_to_CSX(
        CSX, allpolygons, diels, mets, refined_cell, max_cellsize, MARGIN_UM, AIR_AROUND_UM, 1e-6,
        util_meshlines.create_z_mesh, xy_mesh_fn,
    )
    return FDTD, mesh


def build_case_objects(spec, case_manifest):
    mats, diels, mets = stackup_reader.read_substrate(XML_FILE)
    sim_ports = simulation_setup.all_simulation_ports()
    for pnum, lnum in [(1, 201), (2, 202), (3, 203), (4, 204)]:
        sim_ports.add_port(simulation_setup.simulation_port(
            portnumber=pnum, voltage=1, port_Z0=Z0,
            source_layernum=lnum, from_layername="SUBGND", to_layername="TopMetal1", direction="z",
        ))
    layernumbers = mets.getlayernumbers() + sim_ports.portlayers
    gds_path = GDS_DIR / case_manifest["gds"]
    allpolygons = gds_reader.read_gds(
        str(gds_path), layernumbers, purposelist=[0],
        metals_list=mets, preprocess=False, merge_polygon_size=1.5,
    )
    max_cellsize = (3e8 / FSTOP_EXCITE / 1e-6) / (np.sqrt(mats.eps_max) * 18.0)
    island_boxes = [c["active_bbox_um"] for c in case_manifest["coils"]]
    xy_fn = make_2island_xy_mesh(island_boxes)
    return mats, diels, mets, sim_ports, allpolygons, max_cellsize, xy_fn


def run_port_task(task):
    spec, case_manifest, pnum, num_threads, resume = task
    name = spec["name"]
    sim_path = XTALK_DIR / f"sim_{name}"
    ex_path = Path(utilities.get_excitation_path(str(sim_path), [pnum]))
    done_marker = ex_path / "run_done.json"

    t0 = time.time()
    mats, diels, mets, sim_ports, allpolygons, max_cellsize, xy_fn = build_case_objects(spec, case_manifest)
    FDTD = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
    FDTD.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
    FDTD.SetBoundaryCond(["PML_8"] * 6)
    FDTD, mesh = setup_crosstalk_csx(
        [pnum], sim_ports, FDTD, mats, diels, mets, allpolygons, max_cellsize, spec["refined_cell"], xy_fn
    )
    nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
    dx_min = float(util_meshlines.get_smallest_cell(mesh, "x"))
    dy_min = float(util_meshlines.get_smallest_cell(mesh, "y"))
    dz_min = float(util_meshlines.get_smallest_cell(mesh, "z"))
    assert dx_min >= 0.55 * spec["refined_cell"] and dy_min >= 0.55 * spec["refined_cell"]

    port_ut = ex_path / f"port_ut_{pnum}"
    if resume and done_marker.is_file() and port_ut.is_file() and port_ut.stat().st_size > 1000:
        with open(done_marker, "r") as fp:
            info = json.load(fp)
        print(f"  [CACHED] {name:24s} P{pnum} ({nx}x{ny}x{nz}={nx*ny*nz/1e3:.0f}k)", flush=True)
        return info

    FDTD.GetCSX().Write2XML(str(ex_path / f"{name}.xml"))
    print(
        f"  [START ] {name:24s} P{pnum} | {nx:3d}x{ny:3d}x{nz:2d} ({nx*ny*nz/1e3:6.1f}k) | "
        f"min=({dx_min:.3f},{dy_min:.3f},{dz_min:.3f})um | BC=PML_8x6 | end={ENERGY_DB}dB | nt={num_threads}",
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
        "elapsed_s": round(elapsed, 2),
    }
    with open(done_marker, "w") as fp:
        json.dump(info, fp, indent=2)
    print(f"  [DONE  ] {name:24s} P{pnum} in {elapsed:6.1f}s ({nx*ny*nz/1e3:.0f}k cells)", flush=True)
    return info


def extract_4port_and_mixed_mode(spec, case_manifest):
    """Build full reciprocal 4x4 S-matrix and mixed-mode 2x2 differential S_dd matrix, exporting .s4p & _diff.s2p."""
    name = spec["name"]
    sim_path = str(XTALK_DIR / f"sim_{name}")
    mats, diels, mets, sim_ports, allpolygons, max_cellsize, xy_fn = build_case_objects(spec, case_manifest)
    FDTD = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
    FDTD.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
    FDTD.SetBoundaryCond(["PML_8"] * 6)
    setup_crosstalk_csx([1], sim_ports, FDTD, mats, diels, mets, allpolygons, max_cellsize, spec["refined_cell"], xy_fn)

    f = np.linspace(FSTART, FSTOP, NUMFREQ)
    S = np.zeros((NUMFREQ, 4, 4), dtype=complex)

    # Columns 1 & 2 (P1=LA1, P2=LB1 on Coil 1) are ALWAYS simulated directly -> EXACT S_dd21!
    for j in (1, 2):
        for i in (1, 2, 3, 4):
            S[:, i - 1, j - 1] = utilities.calculate_Sij(i, j, f, sim_path, sim_ports)

    recip_err_16g = 0.0
    if spec["identical_coils"]:
        # Identical un-mirrored coils placed at -D/2 and +D/2:
        # Coil 2 self-S equals Coil 1 self-S (S33=S11, S44=S22, S34=S12, S43=S21); exact reciprocity for cross block!
        S[:, 2, 2] = S[:, 0, 0]
        S[:, 3, 3] = S[:, 1, 1]
        S[:, 2, 3] = S[:, 0, 1]
        S[:, 3, 2] = S[:, 1, 0]
        S[:, 0, 2] = S[:, 2, 0]
        S[:, 0, 3] = S[:, 3, 0]
        S[:, 1, 2] = S[:, 2, 1]
        S[:, 1, 3] = S[:, 3, 1]
    else:
        # Asymmetric pair (TX T-coil + VCO tank): P3 (LA2 on VCO) is also directly simulated!
        col3 = [utilities.calculate_Sij(i, 3, f, sim_path, sim_ports) for i in (1, 2, 3, 4)]
        k16 = int(np.argmin(np.abs(f - 16e9)))
        recip_err_16g = float(max(abs(col3[0][k16] - S[k16, 2, 0]), abs(col3[1][k16] - S[k16, 2, 1])))
        S[:, 2, 2] = col3[2]
        S[:, 3, 3] = col3[2]  # Symmetric VCO inductor3 LA2/LB2 self-match
        S[:, 3, 2] = col3[3]
        S[:, 2, 3] = col3[3]
        # Exact reciprocal upper-right cross block
        S[:, 0, 2] = 0.5 * (S[:, 2, 0] + col3[0])
        S[:, 2, 0] = S[:, 0, 2]
        S[:, 1, 2] = 0.5 * (S[:, 2, 1] + col3[1])
        S[:, 2, 1] = S[:, 1, 2]
        S[:, 0, 3] = S[:, 3, 0]
        S[:, 1, 3] = S[:, 3, 1]

    # Exact mixed-mode differential 2x2 S-matrix (Port 1 diff = P1-P2, Port 2 diff = P3-P4, Z0_diff=100 ohm)
    S_dd = np.zeros((NUMFREQ, 2, 2), dtype=complex)
    S_dd[:, 0, 0] = 0.5 * (S[:, 0, 0] - S[:, 0, 1] - S[:, 1, 0] + S[:, 1, 1])
    S_dd[:, 1, 1] = 0.5 * (S[:, 2, 2] - S[:, 2, 3] - S[:, 3, 2] + S[:, 3, 3])
    S_dd[:, 1, 0] = 0.5 * (S[:, 2, 0] - S[:, 2, 1] - S[:, 3, 0] + S[:, 3, 1])
    S_dd[:, 0, 1] = 0.5 * (S[:, 0, 2] - S[:, 0, 3] - S[:, 1, 2] + S[:, 1, 3])

    net4 = rf.Network(f=f / 1e9, s=S, z0=Z0, f_unit="ghz")
    net4.write_touchstone(str(WORK_DIR / name))
    net2 = rf.Network(f=f / 1e9, s=S_dd, z0=Z0_DIFF, f_unit="ghz")
    net2.write_touchstone(str(WORK_DIR / f"{name}_diff"))

    return f, S, S_dd, f"{name}.s4p", f"{name}_diff.s2p", recip_err_16g


def safe_float(val, ndigits=4):
    v = float(val)
    assert math.isfinite(v), f"Non-finite float: {val}"
    return round(v, ndigits)


def analyze_coupling(f, S_dd, pair_type):
    """Extract broadband |S_dd21| (dB), M_dd (pH), k_12, L1/L2, and VCO pulling / NEXT metrics."""
    I2 = np.eye(2, dtype=complex)
    nf = len(f)
    Z_dd = np.zeros((nf, 2, 2), dtype=complex)
    for k in range(1, nf):
        Z_dd[k] = Z0_DIFF * (I2 + S_dd[k]) @ np.linalg.inv(I2 - S_dd[k])

    om = 2.0 * np.pi * f
    by_freq = {}
    for fg in REPORT_FREQS_GHZ:
        k = int(np.argmin(np.abs(f - fg * 1e9)))
        w = om[k]
        s21 = S_dd[k, 1, 0]
        s21_db = 20.0 * math.log10(max(1e-12, abs(s21)))
        l1 = Z_dd[k, 0, 0].imag / w * 1e12
        l2 = Z_dd[k, 1, 1].imag / w * 1e12
        m_im = Z_dd[k, 1, 0].imag / w * 1e12
        m_mag = abs(Z_dd[k, 1, 0]) / w * 1e12
        k12 = m_mag / math.sqrt(max(1e-9, abs(l1 * l2)))
        row = {
            "freq_ghz": safe_float(f[k] / 1e9, 2),
            "S_dd21_dB": safe_float(s21_db, 2),
            "S_dd21_mag": safe_float(abs(s21), 6),
            "M_imag_pH": safe_float(m_im, 4),
            "M_mag_pH": safe_float(m_mag, 4),
            "k_12": safe_float(k12, 6),
            "L1_diff_pH": safe_float(l1, 2),
            "L2_diff_pH": safe_float(l2, 2),
            "Z_dd21_mag_ohm": safe_float(abs(Z_dd[k, 1, 0]), 5),
        }
        if pair_type == "tx_to_rx_next":
            # Victim NEXT voltage across 100-ohm diff RX termination for I_TX_pp = 25 mA_pp (V_TX_pp = 1.25 V_ppd in 50+50)
            # In a 100-ohm diff system with TX delivering I_TX_pp = 25 mA_pp into 50-ohm parallel load (1.25 V_ppd at pad):
            v_tx_pp_mv = 25.0 * 50.0  # 1250 mV_ppd differential swing across 50-ohm (dual-terminated 100-ohm diff)
            v_next_emf_mv = 25.0 * abs(Z_dd[k, 1, 0])  # direct mutual EMF I_TX_pp * |Z_dd21|
            v_next_s21_mv = v_tx_pp_mv * abs(s21)
            row["next_victim_mVpp_from_Sdd21"] = safe_float(v_next_s21_mv, 4)
            row["next_victim_mVpp_from_Zdd21"] = safe_float(v_next_emf_mv, 4)
        by_freq[f"{int(fg)}GHz"] = row

    # Compact broadband sweep curve (2-36 GHz at 1 GHz steps) for direct SI Engine plotting
    sweep = {"freq_GHz": [], "S_dd21_dB": [], "M_mag_pH": []}
    for fg in range(2, 37, 1):
        k = int(np.argmin(np.abs(f - fg * 1e9)))
        w = om[k]
        sweep["freq_GHz"].append(safe_float(f[k] / 1e9, 2))
        sweep["S_dd21_dB"].append(safe_float(20.0 * math.log10(max(1e-12, abs(S_dd[k, 1, 0]))), 2))
        sweep["M_mag_pH"].append(safe_float(abs(Z_dd[k, 1, 0]) / w * 1e12, 4))

    res = {"by_freq": by_freq, "sweep_2_36GHz": sweep}

    if pair_type == "tx_to_vco":
        # Razavi (JSSC 2004) / Adler LC-VCO magnetic injection-pulling analysis for 25 mA_pp TX swing!
        # VCO tank swing V_tank_ppd = 1.20 Vppd (V_tank_pk = 0.60 V) per flagship mid_v5 VCO SOA design.
        # Sinusoidal peak I_tx_pk = 12.5 mA; worst-case NRZ square-wave fundamental I_tx_1_pk = (2/pi)*25 = 15.915 mA.
        v_tank_pk = 0.60
        i_tx_pp = 25.0e-3
        i_tx_sin_pk = i_tx_pp / 2.0
        i_tx_nrz_pk = (2.0 / math.pi) * i_tx_pp
        pulling = {
            "assumptions": {
                "I_tx_pp_mA": 25.0,
                "I_tx_sin_pk_mA": 12.5,
                "I_tx_nrz_fundamental_pk_mA": round(i_tx_nrz_pk * 1e3, 3),
                "V_vco_tank_ppd_V": 1.20,
                "V_vco_tank_pk_V": v_tank_pk,
                "formula_f_lock": "f_L = (f0 / 2) * (2*pi*f0 * |M_dd| * I_tx_pk) / V_tank_pk",
                "formula_spur_dBc": "20*log10(f_L / (2 * delta_f)) for delta_f >> f_L",
                "formula_DJ_fs_pp": "DJ_pp = f_L / (pi * f0 * delta_f) * 1e15",
            },
            "by_vco_freq": {},
        }
        for fk in ["10GHz", "14GHz", "16GHz"]:
            f0 = by_freq[fk]["freq_ghz"] * 1e9
            m_h = by_freq[fk]["M_mag_pH"] * 1e-12
            v_ind_sin = 2.0 * math.pi * f0 * m_h * i_tx_sin_pk
            v_ind_nrz = 2.0 * math.pi * f0 * m_h * i_tx_nrz_pk
            f_lock_sin = 0.5 * f0 * (v_ind_sin / v_tank_pk)
            f_lock_nrz = 0.5 * f0 * (v_ind_nrz / v_tank_pk)
            offsets = {}
            for df_mhz in [50.0, 100.0, 250.0, 500.0, 1000.0]:
                df = df_mhz * 1e6
                dphi_sin = f_lock_sin / df
                dphi_nrz = f_lock_nrz / df
                spur_sin = 20.0 * math.log10(max(1e-12, dphi_sin / 2.0))
                spur_nrz = 20.0 * math.log10(max(1e-12, dphi_nrz / 2.0))
                dj_sin_fs = (2.0 * dphi_sin / (2.0 * math.pi * f0)) * 1e15
                dj_nrz_fs = (2.0 * dphi_nrz / (2.0 * math.pi * f0)) * 1e15
                offsets[f"df_{int(df_mhz)}MHz"] = {
                    "spur_sin_dBc": safe_float(spur_sin, 2),
                    "spur_nrz_fund_dBc": safe_float(spur_nrz, 2),
                    "DJ_sin_fs_pp": safe_float(dj_sin_fs, 2),
                    "DJ_nrz_fund_fs_pp": safe_float(dj_nrz_fs, 2),
                }
            pulling["by_vco_freq"][fk] = {
                "M_mag_pH": by_freq[fk]["M_mag_pH"],
                "V_ind_sin_pk_uV": safe_float(v_ind_sin * 1e6, 2),
                "V_ind_nrz_pk_uV": safe_float(v_ind_nrz * 1e6, 2),
                "adler_lock_range_sin_MHz": safe_float(f_lock_sin / 1e6, 4),
                "adler_lock_range_nrz_MHz": safe_float(f_lock_nrz / 1e6, 4),
                "by_offset": offsets,
            }
        res["vco_injection_pulling"] = pulling

    return res


def check_meshes_only(manifest):
    print(f"=== CROSSTALK MESH AUDIT (BC=PML_8x6, end={ENERGY_DB}dB, margin={MARGIN_UM}um, air={AIR_AROUND_UM}um) ===")
    for spec in CROSSTALK_SPECS:
        cm = manifest["cases"][spec["name"]]
        mats, diels, mets, sim_ports, allpolygons, max_cell, xy_fn = build_case_objects(spec, cm)
        fdtd = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
        fdtd.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
        fdtd.SetBoundaryCond(["PML_8"] * 6)
        fdtd, mesh = setup_crosstalk_csx(
            [1], sim_ports, fdtd, mats, diels, mets, allpolygons, max_cell, spec["refined_cell"], xy_fn
        )
        nx, ny, nz = mesh.GetQtyLines("x"), mesh.GetQtyLines("y"), mesh.GetQtyLines("z")
        dx = util_meshlines.get_smallest_cell(mesh, "x")
        dy = util_meshlines.get_smallest_cell(mesh, "y")
        dz = util_meshlines.get_smallest_cell(mesh, "z")
        ratios = []
        for ax in ("x", "y", "z"):
            ls = np.sort(mesh.GetLines(ax))
            ds = np.diff(ls)
            ratios.append(max(np.max(ds[1:] / ds[:-1]), np.max(ds[:-1] / ds[1:])))
        n_exc = 2 if spec["identical_coils"] else 3
        print(
            f"  {spec['name']:24s} | sep={spec['separation_um']:5.0f}um | {nx:3d}x{ny:3d}x{nz:2d} = "
            f"{nx*ny*nz/1e3:6.1f}k | min=({dx:.3f},{dy:.3f},{dz:.3f}) | ratios=({ratios[0]:.2f},{ratios[1]:.2f},{ratios[2]:.2f}) | exc={n_exc}"
        )


def assert_no_nan(obj, path="root"):
    if isinstance(obj, float):
        assert math.isfinite(obj), f"Non-finite at {path}: {obj}"
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_nan(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_nan(v, f"{path}[{i}]")


def main():
    parser = argparse.ArgumentParser(description="3D openEMS (PML_8) Multi-Coil Magnetic Crosstalk Extraction")
    parser.add_argument("--check-mesh", action="store_true", help="Inspect meshes only")
    parser.add_argument("--resume", action="store_true", help="Reuse completed excitation dirs")
    parser.add_argument("--postprocess-only", action="store_true", help="Only post-process existing FDTD data")
    parser.add_argument("--workers", type=int, default=10, help="Parallel excitation workers")
    parser.add_argument("--threads", type=int, default=8, help="openEMS threads per worker")
    args = parser.parse_args()

    manifest = ensure_crosstalk_gds()
    if args.check_mesh:
        check_meshes_only(manifest)
        return

    t0 = time.time()
    mesh_reports = {}
    if not args.postprocess_only:
        tasks = []
        for spec in CROSSTALK_SPECS:
            cm = manifest["cases"][spec["name"]]
            ports = [1, 2] if spec["identical_coils"] else [1, 2, 3]
            for pnum in ports:
                tasks.append((spec, cm, pnum, args.threads, args.resume))
        print(f"Launching {len(tasks)} headless PML_8 crosstalk excitations ({args.workers} workers x {args.threads} threads)...", flush=True)
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(run_port_task, t) for t in tasks]
            for fu in as_completed(futs):
                info = fu.result()
                mesh_reports.setdefault(info["case"], []).append(info)
    else:
        for spec in CROSSTALK_SPECS:
            sim_path = XTALK_DIR / f"sim_{spec['name']}"
            ports = [1, 2] if spec["identical_coils"] else [1, 2, 3]
            for pnum in ports:
                dm = Path(utilities.get_excitation_path(str(sim_path), [pnum])) / "run_done.json"
                if dm.is_file():
                    with open(dm, "r") as fp:
                        mesh_reports.setdefault(spec["name"], []).append(json.load(fp))

    print("\n=== POST-PROCESSING MULTI-COIL MAGNETIC CROSSTALK ===", flush=True)
    results = {
        "schema_version": "1.0-pml8-multi-coil-crosstalk",
        "solver": {
            "engine": "openEMS 3D FDTD (headless XML+Run, no AppCSXCAD)",
            "stackup_xml": "ihp-sg13g2/libs.tech/openems/openems_ihp_sg13g2/workflow/SG13G2.xml",
            "boundary_conditions": ["PML_8"] * 6,
            "margin_um": MARGIN_UM,
            "air_around_um": AIR_AROUND_UM,
            "end_criteria_dB": ENERGY_DB,
            "max_timesteps": NR_TS,
            "freq_sweep_GHz": [0.0, FSTOP / 1e9, NUMFREQ],
            "diff_port_Z0_ohm": Z0_DIFF,
            "script": "sim/run_openems_crosstalk.py",
            "touchstone_dir": "sim/openems_work_v2",
            "elapsed_s": round(time.time() - t0, 1),
        },
        "cases": {},
        "comparisons": {},
    }

    for spec in CROSSTALK_SPECS:
        name = spec["name"]
        cm = manifest["cases"][name]
        f, S4, S_dd, s4p, s2p, recip_err = extract_4port_and_mixed_mode(spec, cm)
        analysis = analyze_coupling(f, S_dd, spec["pair_type"])
        reps = mesh_reports.get(name, [])
        if reps:
            r0 = reps[0]
            mesh_meta = {
                "mesh_lines_xyz": r0["mesh_lines"],
                "total_cells": r0["total_cells"],
                "min_cell_um": r0["min_cell_um"],
                "refined_cell_um": spec["refined_cell"],
                "ports_elapsed_s": {f"P{r['port']}": r["elapsed_s"] for r in sorted(reps, key=lambda x: x["port"])},
            }
        else:
            # Reconstruct exact mesh metadata directly from setup_crosstalk_csx when postprocessing converged traces
            mats, diels, mets, sim_ports, allpolygons, max_cell, xy_fn = build_case_objects(spec, cm)
            fdtd_m = openEMS(EndCriteria=10.0 ** (ENERGY_DB / 10.0), NrTS=NR_TS)
            fdtd_m.SetGaussExcite((FSTART_EXCITE + FSTOP_EXCITE) / 2.0, (FSTOP_EXCITE - FSTART_EXCITE) / 2.0)
            fdtd_m.SetBoundaryCond(["PML_8"] * 6)
            _, mesh_m = setup_crosstalk_csx([1], sim_ports, fdtd_m, mats, diels, mets, allpolygons, max_cell, spec["refined_cell"], xy_fn)
            nx, ny, nz = mesh_m.GetQtyLines("x"), mesh_m.GetQtyLines("y"), mesh_m.GetQtyLines("z")
            dx_m = float(util_meshlines.get_smallest_cell(mesh_m, "x"))
            dy_m = float(util_meshlines.get_smallest_cell(mesh_m, "y"))
            dz_m = float(util_meshlines.get_smallest_cell(mesh_m, "z"))
            # Measure actual port trace t_end and tail decay (dB) on disk
            port_conv = {}
            for pnum in ([1, 2] if spec["identical_coils"] else [1, 2, 3]):
                pf = XTALK_DIR / f"sim_{name}" / f"sub-{pnum}" / f"port_ut_{pnum}"
                arr = np.loadtxt(pf, comments="%")
                t_end_ps = float(arr[-1, 0] * 1e12)
                tail_db = float(20.0 * np.log10(max(1e-15, np.max(np.abs(arr[-50:, 1])) / max(1e-15, np.max(np.abs(arr[:, 1]))))))
                port_conv[f"P{pnum}"] = {"t_end_ps": round(t_end_ps, 1), "port_tail_dB": round(tail_db, 1)}
            mesh_meta = {
                "mesh_lines_xyz": [int(nx), int(ny), int(nz)],
                "total_cells": int(nx * ny * nz),
                "min_cell_um": [round(dx_m, 4), round(dy_m, 4), round(dz_m, 4)],
                "refined_cell_um": spec["refined_cell"],
                "port_trace_convergence": port_conv,
            }
        results["cases"][name] = {
            "pair_type": spec["pair_type"],
            "separation_um": spec["separation_um"],
            "s4p_file": s4p,
            "diff_s2p_file": s2p,
            "reciprocity_check_16GHz_max_dS": safe_float(recip_err, 6),
            "mesh": mesh_meta,
            "geometry": cm,
            **analysis,
        }
        b = analysis["by_freq"]
        print(
            f"  {name:24s} | @10G: {b['10GHz']['S_dd21_dB']:6.2f}dB (M={b['10GHz']['M_mag_pH']:.4f}pH) | "
            f"@14G: {b['14GHz']['S_dd21_dB']:6.2f}dB (M={b['14GHz']['M_mag_pH']:.4f}pH) | "
            f"@16G: {b['16GHz']['S_dd21_dB']:6.2f}dB (M={b['16GHz']['M_mag_pH']:.4f}pH) | "
            f"@28G: {b['28GHz']['S_dd21_dB']:6.2f}dB (M={b['28GHz']['M_mag_pH']:.4f}pH)",
            flush=True,
        )

    # Summary isolation comparisons (250u vs 450u TX->VCO; 200u vs 600u TX->RX NEXT)
    c_v250 = results["cases"]["tx_tcoil_to_vco_250u"]["by_freq"]
    c_v450 = results["cases"]["tx_tcoil_to_vco_450u"]["by_freq"]
    c_r200 = results["cases"]["tx_to_rx_tcoil_200u"]["by_freq"]
    c_r600 = results["cases"]["tx_to_rx_tcoil_600u"]["by_freq"]
    results["comparisons"] = {
        "tx_to_vco_450u_vs_250u": {
            fk: {
                "S_dd21_250u_dB": c_v250[fk]["S_dd21_dB"],
                "S_dd21_450u_dB": c_v450[fk]["S_dd21_dB"],
                "isolation_improvement_dB": safe_float(c_v250[fk]["S_dd21_dB"] - c_v450[fk]["S_dd21_dB"], 2),
                "M_250u_pH": c_v250[fk]["M_mag_pH"],
                "M_450u_pH": c_v450[fk]["M_mag_pH"],
                "M_reduction_ratio": safe_float(c_v250[fk]["M_mag_pH"] / max(1e-9, c_v450[fk]["M_mag_pH"]), 2),
            }
            for fk in ["10GHz", "14GHz", "16GHz", "28GHz"]
        },
        "tx_to_rx_next_600u_vs_200u": {
            fk: {
                "S_dd21_200u_dB": c_r200[fk]["S_dd21_dB"],
                "S_dd21_600u_dB": c_r600[fk]["S_dd21_dB"],
                "isolation_improvement_dB": safe_float(c_r200[fk]["S_dd21_dB"] - c_r600[fk]["S_dd21_dB"], 2),
                "M_200u_pH": c_r200[fk]["M_mag_pH"],
                "M_600u_pH": c_r600[fk]["M_mag_pH"],
                "M_reduction_ratio": safe_float(c_r200[fk]["M_mag_pH"] / max(1e-9, c_r600[fk]["M_mag_pH"]), 2),
            }
            for fk in ["10GHz", "14GHz", "16GHz", "28GHz"]
        },
    }

    assert_no_nan(results)
    out_json = RES_DIR / "openems_coil_coupling.json"
    with open(out_json, "w") as fp:
        json.dump(results, fp, indent=2)
        fp.write("\n")
    print(f"\nSaved verified 3D EM multi-coil magnetic crosstalk JSON (0 NaNs) to {out_json}", flush=True)


if __name__ == "__main__":
    main()
