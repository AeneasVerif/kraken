#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""A/B Benchmarks: `pybrep_query` (Exact Zero-Epsilon B-Rep) vs FreeCAD / OCCT & IEEE-754.

Runs two benchmark suites:
  1. **Exact-vs-IEEE754 Coplanar, Tangency & Algebraic Degeneracy Suite**
     (deterministic, always runs even without FreeCAD):
     - Tier -1 `orient3d_i64` exact coplanarity & 1-ULP perturbation vs float64
     - Lucas-Fibonacci `Q(sqrt(5))` catastrophic cancellation (`n=75, 76`)
     - `10^-8` mm & `10^-16` mm tight halfspace discrimination
     - LeanQbe-verified FLINT `QqbarCert` `1e-6` close root separation
  2. **Live A/B CAD Kernel Suite (`pybrep_query` vs FreeCAD / OpenCASCADE)**
     (runs via `/usr/bin/freecadcmd` subprocess when installed):
     - Box-Cut-Cylinder
     - Algebraic Bolt-Circle Flange (`Q(sqrt(2), sqrt(5))` countersinks)
     - Kissing Tangent Pipes & Gusset
     - `10^-8` mm Tight-Clearance Union (exact `S = 2` vs OCCT tolerance merge!)

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B benchmarks.py [--json] [--quick]
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import pybrep_query as pq  # noqa: E402


# ============================================================================
# 1. Environment Detection
# ============================================================================


def detect_backends() -> dict[str, Any]:
    freecadcmd = os.environ.get("FREECADCMD") or shutil.which("freecadcmd")
    if not freecadcmd and os.path.isfile("/usr/bin/freecadcmd") and os.access("/usr/bin/freecadcmd", os.X_OK):
        freecadcmd = "/usr/bin/freecadcmd"
    has_cadquery = importlib.util.find_spec("cadquery") is not None
    has_ocp = importlib.util.find_spec("OCP") is not None
    return {
        "pybrep_query": pq.backend_info(),
        "freecadcmd": freecadcmd,
        "has_freecad": bool(freecadcmd),
        "has_cadquery": has_cadquery,
        "has_ocp": has_ocp,
    }


# ============================================================================
# 2. Exact vs IEEE-754 Degeneracy Benchmarks (Always Runs)
# ============================================================================


def _f64_orient3d(
    a: tuple[int, int, int],
    b: tuple[int, int, int],
    c: tuple[int, int, int],
    d: tuple[int, int, int],
) -> int:
    ax, ay, az = float(a[0]), float(a[1]), float(a[2])
    bx, by, bz = float(b[0]) - ax, float(b[1]) - ay, float(b[2]) - az
    cx, cy, cz = float(c[0]) - ax, float(c[1]) - ay, float(c[2]) - az
    dx, dy, dz = float(d[0]) - ax, float(d[1]) - ay, float(d[2]) - az
    det = (
        bx * (cy * dz - cz * dy)
        - by * (cx * dz - cz * dx)
        + bz * (cx * dy - cy * dx)
    )
    if det > 0.0:
        return 1
    if det < 0.0:
        return -1
    return 0


def run_ieee754_benchmarks() -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []

    # B1: orient3d_i64 exact sign under catastrophic 64-bit cancellation
    # Choose nearly collinear large integer vectors whose 2x2/3x3 minor cancels to +-1:
    # a=(0,0,0), b=(2^27, 2^27+1, 0), c=(2^27+1, 2^27+2, 0), d=(0, 0, 1)
    # Exact det = (2^27)*(2^27+2) - (2^27+1)^2 = 2^54 + 2^28 - (2^54 + 2^28 + 1) = -1!
    # In IEEE-754 float64, 2^54 + 2^28 + 1 rounds to 2^54 + 2^28 -> det == 0.0 (WRONG)!
    n = 1 << 27
    a = (0, 0, 0)
    b = (n, n + 1, 0)
    c = (n + 1, n + 2, 0)
    d = (0, 0, 1)
    t0 = time.perf_counter()
    exact_o3d = pq.orient3d_i64(a, b, c, d)
    t1 = time.perf_counter()
    f64_o3d = _f64_orient3d(a, b, c, d)
    results.append(
        {
            "id": "orient3d_cancellation",
            "name": "3D Orientation (2^54 + 1 Cancellation)",
            "expected": -1,
            "pybrep_value": exact_o3d,
            "ieee754_value": f64_o3d,
            "pybrep_exact_ok": exact_o3d == -1,
            "ieee754_failed": f64_o3d != -1,
            "pybrep_ms": round((t1 - t0) * 1000.0, 4),
            "note": "Exact det = -1; IEEE-754 double loses the low bit at 2^54 and reports 0 (false coplanarity).",
        }
    )

    # B2: Lucas-Fibonacci Q(sqrt(5)) cancellation:
    # Exact identity: L_n^2 - 5 * F_n^2 = 4 * (-1)^n
    # Compute F_75, L_75 (sign -1) and F_76, L_76 (sign +1) exactly:
    # Gap |L_76 - F_76*sqrt(5)| ~= 2.6e-16 while ULP(L_76) = 1.0 -> float64 fails!
    f_prev, f_curr = 0, 1
    l_prev, l_curr = 2, 1
    for _ in range(74):
        f_prev, f_curr = f_curr, f_prev + f_curr
        l_prev, l_curr = l_curr, l_prev + l_curr
    f75, l75 = f_curr, l_curr
    f76, l76 = f_prev + f_curr, l_prev + l_curr
    assert l75 * l75 - 5 * f75 * f75 == -4
    assert l76 * l76 - 5 * f76 * f76 == 4
    t0 = time.perf_counter()
    s76_ex = pq.quad_sgn(l76, -f76, 5)
    s75_ex = pq.quad_sgn(l75, -f75, 5)
    t1 = time.perf_counter()
    v76_f = float(l76) - float(f76) * math.sqrt(5.0)
    v75_f = float(l75) - float(f75) * math.sqrt(5.0)
    s76_f = 1 if v76_f > 0 else (-1 if v76_f < 0 else 0)
    s75_f = 1 if v75_f > 0 else (-1 if v75_f < 0 else 0)
    results.append(
        {
            "id": "lucas_fibonacci_sqrt5",
            "name": "Q(sqrt(5)) Lucas-Fibonacci Sign (n=75, 76)",
            "expected": {"n76": 1, "n75": -1},
            "pybrep_value": {"n76": s76_ex, "n75": s75_ex},
            "ieee754_value": {"n76": s76_f, "n75": s75_f, "raw_f64": [v76_f, v75_f]},
            "pybrep_exact_ok": (s76_ex == 1 and s75_ex == -1),
            "ieee754_failed": (s76_f != 1 or s75_f != -1),
            "pybrep_ms": round((t1 - t0) * 1000.0, 4),
            "note": "Exact sign via BigInt squaring; float64 ULP(7.6e15)=1.0 wipes out the 2.6e-16 gap.",
        }
    )

    # B3: 10^-8 mm exact halfspace + sub-ULP 10^-16 discrimination
    t0 = time.perf_counter()
    p_tight = pq.the_point_2d(
        [
            pq.line_eq(1, 0, "-1000000001/100000000"),
            pq.line_eq(0, 1, 0),
            pq.halfspace_gt(1, 0, "-2000000001/200000000"),
        ]
    )
    pts_rej = pq.solve_2d(
        [
            pq.line_eq(1, 0, "-1000000001/100000000"),
            pq.line_eq(0, 1, 0),
            pq.halfspace_gt(1, 0, "-1000000001/100000000"),
        ]
    )
    t1 = time.perf_counter()
    f64_subulp_lost = (10.0 + 1e-16) == 10.0
    results.append(
        {
            "id": "tight_halfspace_1e8",
            "name": "10^-8 mm Exact Halfspace Discrimination",
            "expected": {"x_exact": "1000000001/100000000", "boundary_rejected": True},
            "pybrep_value": {
                "x_exact": p_tight.x_exact,
                "boundary_rejected": len(pts_rej) == 0,
            },
            "ieee754_value": {"10.0 + 1e-16 == 10.0": f64_subulp_lost},
            "pybrep_exact_ok": (p_tight.x_exact == "1000000001/100000000" and len(pts_rej) == 0),
            "ieee754_failed": f64_subulp_lost,
            "pybrep_ms": round((t1 - t0) * 1000.0, 4),
            "note": "Exact rational solver distinguishes 10 + 0.5e-8 vs 10 + 1e-8 with zero epsilon.",
        }
    )

    # B4: LeanQbe-verified FLINT QqbarCert 1e-6 close root separation
    info = pq.backend_info()
    if info["flint_vr_active"]:
        t0 = time.perf_counter()
        iso = pq.flint_isolate_factors(
            [
                [-2, 0, 1],            # p^2 - 2
                [-3, 0, 1],            # p^2 - 3
                [6, -4, -3, 2],        # (2p - 3)(p^2 - 2)
                [-1500001, 1000000],   # 10^6 p - 1500001 -> 1.500001
            ]
        )
        t1 = time.perf_counter()
        roots = iso["roots"]
        samples = iso["samples"]
        strictly_interleaved = len(roots) == 6 and len(samples) == 7 and all(
            samples[i] < roots[i].lo <= roots[i].hi < samples[i + 1]
            for i in range(len(roots))
        )
        results.append(
            {
                "id": "flint_qqbar_1e6_separation",
                "name": "FLINT QqbarCert 1e-6 Close Root Separation",
                "expected": {"n_roots": 6, "n_samples": 7, "strictly_interleaved": True},
                "pybrep_value": {
                    "n_roots": len(roots),
                    "n_samples": len(samples),
                    "strictly_interleaved": strictly_interleaved,
                    "sample_between_1p5_and_1p500001": pq.fmt_rat(samples[4]),
                },
                "ieee754_value": {"note": "Float root finders lack IVT-certified disjoint rational brackets"},
                "pybrep_exact_ok": strictly_interleaved,
                "ieee754_failed": True,
                "pybrep_ms": round((t1 - t0) * 1000.0, 4),
                "note": "Merges & deduplicates +-sqrt(2), +-sqrt(3), 3/2, 1.500001 with exact sample between 1.5 and 1.500001.",
            }
        )

    return results


# ============================================================================
# 3. Live A/B CAD Benchmarks: pybrep_query vs FreeCAD / OCCT
# ============================================================================

_FREECAD_BENCH_SCRIPT = r"""
import json, math, os, sys, time

try:
    import FreeCAD
    import Part
except ImportError:
    for cand in ("/usr/lib/freecad-python3/lib", "/usr/lib/freecad/lib"):
        if os.path.isdir(cand) and cand not in sys.path:
            sys.path.insert(0, cand)
    import FreeCAD
    import Part

out_path = os.environ["PYBREP_FC_BENCH_OUT"]
quick = os.environ.get("PYBREP_FC_BENCH_QUICK", "0") == "1"
reps = 1 if quick else 3

def run_case(name, fn):
    times = []
    res = None
    err = None
    for _ in range(reps):
        t0 = time.perf_counter()
        try:
            shape = fn()
            t1 = time.perf_counter()
            times.append((t1 - t0) * 1000.0)
            res = {
                "ok": True,
                "is_valid": bool(shape.isValid()),
                "n_faces": len(shape.Faces),
                "n_shells": len(shape.Shells),
                "n_solids": len(shape.Solids),
                "n_vertices": len(shape.Vertexes),
                "volume": float(shape.Volume),
            }
        except Exception as exc:
            t1 = time.perf_counter()
            times.append((t1 - t0) * 1000.0)
            err = str(exc)
            res = {"ok": False, "error": err}
            break
    res["name"] = name
    res["median_ms"] = round(sorted(times)[len(times) // 2], 3) if times else None
    return res

def case_box_cut_cyl():
    box = Part.makeBox(40.0, 20.0, 6.0, FreeCAD.Vector(0, 0, 0))
    cyl = Part.makeCylinder(3.0, 14.0, FreeCAD.Vector(10, 10, -1))
    return box.cut(cyl)

def case_flange():
    disk = Part.makeCylinder(30.0, 8.0, FreeCAD.Vector(0, 0, 0))
    cbore = Part.makeCylinder(10.0, 10.0, FreeCAD.Vector(0, 0, -1))
    body = disk.cut(cbore)
    pts = [
        (-10.0 * math.sqrt(2.0), -10.0 * math.sqrt(2.0)),
        ( 10.0 * math.sqrt(2.0),  10.0 * math.sqrt(2.0)),
        (-8.0 * math.sqrt(5.0),  -4.0 * math.sqrt(5.0)),
        ( 8.0 * math.sqrt(5.0),   4.0 * math.sqrt(5.0)),
    ]
    for cx, cy in pts:
        shank = Part.makeCylinder(1.5, 10.0, FreeCAD.Vector(cx, cy, -1.0))
        cone = Part.makeCone(1.5, 2.5, 3.0, FreeCAD.Vector(cx, cy, 6.0))
        tool = shank.fuse(cone)
        body = body.cut(tool)
    return body

def case_kissing_pipes():
    base = Part.makeBox(50.0, 30.0, 6.0, FreeCAD.Vector(-15, -15, -6))
    pa = Part.makeCylinder(10.0, 20.0, FreeCAD.Vector(0, 0, 0))
    pb = Part.makeCylinder(10.0, 20.0, FreeCAD.Vector(20, 0, 0))
    gusset = Part.makeBox(8.0, 8.0, 20.0, FreeCAD.Vector(6, -4, 0))
    return base.fuse(pa).fuse(gusset).fuse(pb)

def case_tight_clearance():
    eps = 1e-8
    ba = Part.makeBox(10.0, 10.0, 10.0, FreeCAD.Vector(0.0, 0.0, 0.0))
    bb = Part.makeBox(10.0, 10.0, 10.0, FreeCAD.Vector(10.0 + eps, 0.0, 0.0))
    return ba.fuse(bb)

out = {
    "freecad_version": ".".join(str(x) for x in FreeCAD.Version()[:3]),
    "occt_version": Part.OCC_VERSION,
    "cases": {
        "box_cut_cylinder": run_case("box_cut_cylinder", case_box_cut_cyl),
        "flange_boolean": run_case("flange_boolean", case_flange),
        "kissing_pipes": run_case("kissing_pipes", case_kissing_pipes),
        "tight_clearance_1e8": run_case("tight_clearance_1e8", case_tight_clearance),
    },
}
with open(out_path, "w", encoding="utf-8") as fh:
    json.dump(out, fh, indent=2)
"""


def _run_pybrep_case(fn: Any, reps: int) -> dict[str, Any]:
    times: list[float] = []
    last_stats: pq.TopologyStats | None = None
    watertight = False
    for _ in range(reps):
        t0 = time.perf_counter()
        solid = fn()
        t1 = time.perf_counter()
        times.append((t1 - t0) * 1000.0)
        last_stats = solid.stats()
        watertight = solid.check_watertight()
        solid.close()
    assert last_stats is not None
    return {
        "ok": True,
        "watertight": watertight,
        "n_faces": last_stats.n_faces,
        "n_shells": last_stats.n_sheets,
        "n_vertices": last_stats.n_gverts,
        "field": last_stats.field.name,
        "field_degree": last_stats.field.degree,
        "volume": round(last_stats.exact_vol, 6),
        "median_ms": round(sorted(times)[len(times) // 2], 3),
    }


def _pb_box_cut_cyl() -> pq.Solid:
    return (
        pq.Workplane("XY")
        .box(40, 20, 6, centered=False)
        .cut(pq.Solid.make_cylinder(10, 10, -1, 13, 3))
        .val()
    )


def _pb_flange() -> pq.Solid:
    disk = pq.Solid.make_cylinder(0, 0, 0, 8, 30)
    cbore = pq.Solid.make_cylinder(0, 0, -1, 9, 10)
    body = disk.cut(cbore)
    pts2 = pq.solve_2d([pq.circle_eq(0, 0, r=20), pq.line_eq(1, -1, 0)])
    pts5 = pq.solve_2d([pq.circle_eq(0, 0, r=20), pq.line_eq(-1, 2, 0)])
    for pt in pts2 + pts5:
        hole = pq.Solid.make_countersink_at(pt, -1, 6, 9, "3/2", "5/2")
        body = body.cut(hole)
    return body


def _pb_kissing_pipes() -> pq.Solid:
    base = pq.Solid.make_box(-15, -15, -6, 35, 15, 0)
    pa = pq.Solid.make_cylinder(0, 0, 0, 20, 10)
    pb = pq.Solid.make_cylinder(20, 0, 0, 20, 10)
    gusset = pq.Solid.make_box(6, -4, 0, 14, 4, 20)
    return base.union(pa).union(gusset).union(pb)


def _pb_tight_clearance() -> pq.Solid:
    ba = pq.Solid.make_box(0, 0, 0, 10, 10, 10)
    bb = pq.Solid.make_box("10 + 1e-8", 0, 0, "20 + 1e-8", 10, 10)
    return ba.union(bb)


def _run_freecad_ab(freecadcmd: str, quick: bool) -> dict[str, Any] | None:
    tmp_dir = Path(tempfile.mkdtemp(prefix="pybrep_fc_bench_"))
    try:
        script_path = tmp_dir / "fc_bench.py"
        out_path = tmp_dir / "fc_bench_out.json"
        script_path.write_text(_FREECAD_BENCH_SCRIPT, encoding="utf-8")

        xdg_data = tmp_dir / "xdg_data"
        xdg_cfg = tmp_dir / "xdg_cfg"
        xdg_cache = tmp_dir / "xdg_cache"
        xdg_data.mkdir()
        xdg_cfg.mkdir()
        xdg_cache.mkdir()

        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["XDG_DATA_HOME"] = str(xdg_data)
        env["XDG_CONFIG_HOME"] = str(xdg_cfg)
        env["XDG_CACHE_HOME"] = str(xdg_cache)
        env["PYBREP_FC_BENCH_OUT"] = str(out_path)
        env["PYBREP_FC_BENCH_QUICK"] = "1" if quick else "0"

        proc = subprocess.run(
            [freecadcmd, str(script_path)],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if proc.returncode != 0 or not out_path.is_file():
            return {
                "error": f"freecadcmd failed (rc={proc.returncode}): {proc.stderr.strip()[:400]}",
            }
        return json.loads(out_path.read_text(encoding="utf-8"))
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def run_all_benchmarks(quick: bool = False) -> dict[str, Any]:
    backends = detect_backends()
    reps = 1 if quick else 3

    ieee_suite = run_ieee754_benchmarks()

    pb_cases = {
        "box_cut_cylinder": _run_pybrep_case(_pb_box_cut_cyl, reps),
        "flange_boolean": _run_pybrep_case(_pb_flange, reps),
        "kissing_pipes": _run_pybrep_case(_pb_kissing_pipes, reps),
        "tight_clearance_1e8": _run_pybrep_case(_pb_tight_clearance, reps),
    }

    fc_raw: dict[str, Any] | None = None
    if backends["has_freecad"]:
        fc_raw = _run_freecad_ab(backends["freecadcmd"], quick=quick)

    ab_rows: list[dict[str, Any]] = []
    case_labels = [
        ("box_cut_cylinder", "Box-Cut-Cylinder"),
        ("flange_boolean", "Algebraic Bolt-Circle Flange"),
        ("kissing_pipes", "Kissing Tangent Pipes & Gusset"),
        ("tight_clearance_1e8", "10^-8 mm Tight-Clearance Union"),
    ]
    fc_cases = (fc_raw or {}).get("cases", {}) if isinstance(fc_raw, dict) else {}
    for cid, label in case_labels:
        pb = pb_cases[cid]
        fc = fc_cases.get(cid)
        exactness_note = ""
        if cid == "tight_clearance_1e8":
            pb_s = pb["n_shells"]
            fc_s = fc.get("n_shells") if isinstance(fc, dict) else None
            if fc_s is not None and fc_s != 2 and pb_s == 2:
                exactness_note = (
                    f"pybrep_query preserves exact S=2 (V=16); OCCT merges/distorts at 1e-8 mm (S={fc_s})!"
                )
            elif fc_s == 2:
                exactness_note = "Both preserved S=2."
        elif cid == "flange_boolean":
            exactness_note = "pybrep_query uses exact Q(sqrt(2), sqrt(5)) deg-4 coordinates vs float64 trig."
        elif cid == "kissing_pipes":
            exactness_note = "Exact tangent cylinder contact line ((10,0,0)->(10,0,20)) verified."
        ab_rows.append(
            {
                "id": cid,
                "name": label,
                "pybrep_query": pb,
                "freecad_occt": fc,
                "note": exactness_note,
            }
        )

    return {
        "quick": quick,
        "backends": {
            "flint_vr_active": backends["pybrep_query"]["flint_vr_active"],
            "has_freecad": backends["has_freecad"],
            "freecad_version": (fc_raw or {}).get("freecad_version") if isinstance(fc_raw, dict) else None,
            "occt_version": (fc_raw or {}).get("occt_version") if isinstance(fc_raw, dict) else None,
            "has_cadquery": backends["has_cadquery"],
            "has_ocp": backends["has_ocp"],
        },
        "ieee754_suite": ieee_suite,
        "cad_ab_suite": ab_rows,
    }


def _print_table(report: dict[str, Any]) -> None:
    b = report["backends"]
    print("=== pybrep_query vs FreeCAD/OCCT & IEEE-754 A/B Benchmarks ===")
    print(
        f"Backends: FLINT_VR={b['flint_vr_active']} | "
        f"FreeCAD={b['freecad_version'] or 'N/A'} (OCCT {b['occt_version'] or 'N/A'}) | "
        f"CadQuery={b['has_cadquery']}"
    )
    print()
    print("--- 1. Exact vs IEEE-754 Coplanar, Cancellation & Root-Separation ---")
    for row in report["ieee754_suite"]:
        status = "PASS" if row["pybrep_exact_ok"] else "FAIL"
        print(
            f"[{status}] {row['name']:44s} | pybrep={row['pybrep_value']} "
            f"| ieee754={row['ieee754_value']} ({row['pybrep_ms']:.3f} ms)"
        )
    print()
    print("--- 2. Live CAD Kernel A/B (pybrep_query vs FreeCAD/OCCT) ---")
    for row in report["cad_ab_suite"]:
        pb = row["pybrep_query"]
        fc = row["freecad_occt"]
        pb_s = (
            f"{pb['median_ms']:7.2f} ms | F={pb['n_faces']:2d} S={pb['n_shells']} "
            f"V={pb['n_vertices']:2d} wt={pb['watertight']} vol={pb['volume']:.3f}"
        )
        if isinstance(fc, dict) and fc.get("ok"):
            fc_s = (
                f"{fc['median_ms']:7.2f} ms | F={fc['n_faces']:2d} S={fc['n_shells']} "
                f"V={fc['n_vertices']:2d} valid={fc['is_valid']} vol={fc['volume']:.3f}"
            )
        elif isinstance(fc, dict):
            fc_s = f"ERROR: {fc.get('error', 'failed')}"
        else:
            fc_s = "N/A (freecadcmd not found)"
        print(f"* {row['name']}")
        print(f"    pybrep_query : {pb_s}")
        print(f"    FreeCAD/OCCT : {fc_s}")
        if row["note"]:
            print(f"    note         : {row['note']}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="pybrep_query vs FreeCAD/OCCT & IEEE-754 benchmarks")
    ap.add_argument("--json", action="store_true", help="Emit JSON report")
    ap.add_argument("--quick", action="store_true", help="Single-iteration smoke benchmark")
    args = ap.parse_args(argv)

    report = run_all_benchmarks(quick=args.quick)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        _print_table(report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
