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
"""Studio v0.3 Mode 3 Backend: Certified `DOF=1` Interactive Drag & Exact KKT Optimization.

Provides:
  * Interactive `DOF=1` mechanism dragging certified on EVERY frame live on silicon via
    kernel-verified SysV x86-64 `SLVS2` / `SLVS1` Krawczyk (`leanqbe_slvs2_check_krawczyk_iv64`):
      1. `crank_slider_trig` — Transcendental crank-slider `(x_s - 4 cos th)^2 + (4 sin th)^2 = 100`
      2. `fourbar_linkage`   — Algebraic 4-bar linkage (`L1=4, L2=8, L3=6`, ground `A=(0,0), D=(10,0)`)
      3. `sliding_bracket`   — Algebraic crank-slider linkage (`L1=5, L2=13`, slider `y2=0`)
  * Exact algebraic KKT parametric bracket optimization (`minimize_exact` / `maximize_exact`,
    every stationary point certified via verified x86-64 `NativeBRepRurNfp`), producing exact
    watertight 3D B-Rep meshes and 1-click ISO-10303-21 AP214 STEP exports.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys
import time
from typing import Any, Sequence

STUDIO_DIR = Path(__file__).resolve().parent
PYTHON_DIR = STUDIO_DIR.parent / "python"


def _load_pq() -> Any:
    pdir = str(PYTHON_DIR.resolve())
    if pdir not in sys.path:
        sys.path.insert(0, pdir)
    import pybrep_query as pq  # type: ignore[import-not-found]

    return pq


def _validate_float_list(raw: Any, n: int, name: str) -> list[float]:
    if not isinstance(raw, list) or len(raw) != n:
        raise ValueError(f"{name} must be a list of {n} finite numbers")
    out: list[float] = []
    for v in raw:
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            raise ValueError(f"{name} contains non-numeric entry")
        fv = float(v)
        if not math.isfinite(fv) or abs(fv) > 1e6:
            raise ValueError(f"{name} entry out of safe numeric range")
        out.append(fv)
    return out


def _crank_slider_geom(pose: Sequence[float]) -> dict[str, Any]:
    th, xs = float(pose[0]), float(pose[1])
    ax, ay = 0.0, 0.0
    bx, by = 4.0 * math.cos(th), 4.0 * math.sin(th)
    cx, cy = xs, 0.0
    return {
        "joints": [
            {"id": "O", "x": ax, "y": ay, "fixed": True, "label": "Crank Pivot"},
            {"id": "B", "x": bx, "y": by, "fixed": False, "label": "Crank Pin"},
            {"id": "S", "x": cx, "y": cy, "fixed": False, "label": "Slider"},
        ],
        "links": [
            {"from": "O", "to": "B", "label": "L1=4"},
            {"from": "B", "to": "S", "label": "L2=10"},
        ],
        "view_box": [-6.0, -7.0, 22.0, 14.0],
        "var_labels": ["theta (rad)", "x_slider (mm)"],
    }


def _fourbar_geom(pose: Sequence[float]) -> dict[str, Any]:
    x1, y1, x2, y2 = (float(v) for v in pose)
    return {
        "joints": [
            {"id": "A", "x": 0.0, "y": 0.0, "fixed": True, "label": "Ground A"},
            {"id": "B", "x": x1, "y": y1, "fixed": False, "label": "Crank B"},
            {"id": "C", "x": x2, "y": y2, "fixed": False, "label": "Rocker C"},
            {"id": "D", "x": 10.0, "y": 0.0, "fixed": True, "label": "Ground D"},
        ],
        "links": [
            {"from": "A", "to": "B", "label": "L1=4"},
            {"from": "B", "to": "C", "label": "L2=8"},
            {"from": "C", "to": "D", "label": "L3=6"},
        ],
        "view_box": [-6.0, -6.0, 24.0, 16.0],
        "var_labels": ["x1", "y1", "x2", "y2"],
    }


def _sliding_bracket_geom(pose: Sequence[float]) -> dict[str, Any]:
    x1, y1, xs = (float(v) for v in pose)
    return {
        "joints": [
            {"id": "O", "x": 0.0, "y": 0.0, "fixed": True, "label": "Pivot O"},
            {"id": "P", "x": x1, "y": y1, "fixed": False, "label": "Pin P"},
            {"id": "S", "x": xs, "y": 0.0, "fixed": False, "label": "Slider Boss S"},
        ],
        "links": [
            {"from": "O", "to": "P", "label": "L1=5"},
            {"from": "P", "to": "S", "label": "L2=13"},
        ],
        "view_box": [-7.0, -8.0, 28.0, 16.0],
        "var_labels": ["x1", "y1", "x_slider"],
    }


def list_drag_mechanisms() -> list[dict[str, Any]]:
    """Return metadata and certified initial poses for all Mode 3 `DOF=1` mechanisms."""
    th0 = 0.6
    xs0 = 4.0 * math.cos(th0) + math.sqrt(100.0 - (4.0 * math.sin(th0)) ** 2)
    fb_init = [2.0, math.sqrt(12.0), 9.654016964860955, 5.990018150618389]
    # Refine exact 4-bar initial pose analytically via circle-circle intersection of B and D
    bx, by = 2.0, math.sqrt(12.0)
    dx, dy = 10.0 - bx, -by
    d2 = dx * dx + dy * dy
    d = math.sqrt(d2)
    a = (64.0 - 36.0 + d2) / (2.0 * d)
    h = math.sqrt(max(0.0, 64.0 - a * a))
    mx, my = bx + a * dx / d, by + a * dy / d
    fb_init = [bx, by, mx - h * dy / d, my + h * dx / d]
    sb_init = [3.0, 4.0, 3.0 + math.sqrt(169.0 - 16.0)]
    return [
        {
            "id": "crank_slider_trig",
            "name": "Transcendental Crank-Slider (SLVS2 x64, DOF=1)",
            "description": (
                "Transcendental equation (x_s - 4 cos th)^2 + (4 sin th)^2 = 100 "
                "certified live on every drag step by kernel-verified x86-64 SLVS2 Krawczyk."
            ),
            "engine": "SLVS2 (verified x86-64)",
            "nvars": 2,
            "m_eqs": 1,
            "dof": 1,
            "init_pose": [th0, xs0],
            "weights": [1.0, 0.0],
            "geometry": _crank_slider_geom([th0, xs0]),
        },
        {
            "id": "fourbar_linkage",
            "name": "Planar 4-Bar Linkage (SLVS2/SLVS1 x64, DOF=1)",
            "description": (
                "Grashof 4-bar linkage (L1=4, L2=8, L3=6 on ground A=(0,0), D=(10,0)) "
                "with live verified x86-64 Krawczyk + Neumann rank/DOF certification."
            ),
            "engine": "SLVS2 (verified x86-64)",
            "nvars": 4,
            "m_eqs": 3,
            "dof": 1,
            "init_pose": fb_init,
            "weights": [1.0, 1.0, 0.0, 0.0],
            "geometry": _fourbar_geom(fb_init),
        },
        {
            "id": "sliding_bracket",
            "name": "Constrained Sliding-Pin Bracket (SLVS2 x64, DOF=1)",
            "description": (
                "Pin P on circle r=5 driving slider boss S at fixed link L2=13 along y=0, "
                "certified live at every pose with fail-closed fold rejection."
            ),
            "engine": "SLVS2 (verified x86-64)",
            "nvars": 3,
            "m_eqs": 2,
            "dof": 1,
            "init_pose": sb_init,
            "weights": [1.0, 1.0, 0.0],
            "geometry": _sliding_bracket_geom(sb_init),
        },
    ]


def step_drag_mechanism(
    mech_id: str,
    current_pose: Any,
    target_pose: Any,
    *,
    weights: Any = None,
    strict: bool = False,
) -> dict[str, Any]:
    """Execute one certified `DOF=1` interactive drag step via verified x86-64 SLVS2."""
    pq = _load_pq()
    t0 = time.perf_counter()

    if mech_id == "crank_slider_trig":
        nvars = 2
        th, xs = pq.dag_var(0), pq.dag_var(1)
        eqs: list[Any] = [(xs - 4 * pq.dag_cos(th)) ** 2 + (4 * pq.dag_sin(th)) ** 2 - 100]
        def_w = [1.0, 0.0]
        geom_fn = _crank_slider_geom
        wire_ver = 2
    elif mech_id == "fourbar_linkage":
        nvars = 4
        x1, y1, x2, y2 = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2), pq.poly_var(3)
        eqs = [
            x1 ** 2 + y1 ** 2 - 16,
            (x2 - x1) ** 2 + (y2 - y1) ** 2 - 64,
            (x2 - 10) ** 2 + y2 ** 2 - 36,
        ]
        def_w = [1.0, 1.0, 0.0, 0.0]
        geom_fn = _fourbar_geom
        wire_ver = 1
    elif mech_id == "sliding_bracket":
        nvars = 3
        x1, y1, xs = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2)
        eqs = [x1 ** 2 + y1 ** 2 - 25, (xs - x1) ** 2 + y1 ** 2 - 169]
        def_w = [1.0, 1.0, 0.0]
        geom_fn = _sliding_bracket_geom
        wire_ver = 1
    else:
        raise KeyError(f"Unknown drag mechanism: {mech_id!r}")

    curr = _validate_float_list(current_pose, nvars, "current_pose")
    targ = _validate_float_list(target_pose, nvars, "target_pose")
    w = def_w if weights is None else _validate_float_list(weights, nvars, "weights")

    try:
        nxt, cert = pq.drag_step(
            nvars, eqs, curr, targ, weights=w, box_rad=1e-6, eps_res=1e-9, kappa_max=0.98, strict=strict
        )
    except pq.KrawczykCertError as exc:
        dt_ms = (time.perf_counter() - t0) * 1000.0
        return {
            "valid": False,
            "certified": False,
            "mechanism_id": mech_id,
            "pose": curr,
            "geometry": geom_fn(curr),
            "status": exc.status,
            "status_name": exc.status_name,
            "dof": 0,
            "max_abs_res": exc.max_abs_res if math.isfinite(exc.max_abs_res) else None,
            "kappa_inf": exc.kappa_inf if math.isfinite(exc.kappa_inf) else None,
            "cert_radius": exc.cert_radius if math.isfinite(exc.cert_radius) else None,
            "wire_version": wire_ver,
            "verified_x64": True,
            "elapsed_ms": round(dt_ms, 3),
            "error": str(exc),
        }

    dt_ms = (time.perf_counter() - t0) * 1000.0
    nxt_list = [float(v) for v in nxt]
    return {
        "valid": bool(cert.certified),
        "certified": bool(cert.certified),
        "mechanism_id": mech_id,
        "pose": nxt_list,
        "geometry": geom_fn(nxt_list),
        "status": int(cert.status),
        "status_name": str(cert.status_name),
        "dof": int(cert.dof),
        "max_abs_res": float(cert.max_abs_res) if math.isfinite(cert.max_abs_res) else None,
        "kappa_inf": float(cert.kappa_inf) if math.isfinite(cert.kappa_inf) else None,
        "cert_radius": float(cert.cert_radius) if math.isfinite(cert.cert_radius) else None,
        "free_idx": list(cert.free_idx),
        "wire_version": wire_ver,
        "verified_x64": True,
        "elapsed_ms": round(dt_ms, 3),
        "error": None if cert.certified else f"Rejected by verified x86-64 SLVS2 ({cert.status_name})",
    }


KKT_PROBLEMS: list[dict[str, Any]] = [
    {
        "id": "opt_bracket_deg2",
        "name": "Bending-Strength Min-Volume Bracket (Q(sqrt(2)), deg 2)",
        "objective": "min 200 - 2*x - r^2",
        "constraints": "6561 - r^4 - 200*x >= 0, 14 <= x <= 30, 2 <= r <= 8",
        "description": (
            "Euler-Bernoulli hollow-boss bending-strength minimum-volume bracket with exact "
            "algebraic optimum (4061/200, 5*sqrt(2)), J* = 10939/100."
        ),
    },
    {
        "id": "opt_bracket_deg4",
        "name": "Keepout-Constrained Mounting Bracket (deg 4)",
        "objective": "min (x - 15)^2 + 2*(r - 7)^2",
        "constraints": "(x - 12)^2 + 49 - (r + 6)^2 >= 0, plate margins >= 2mm, 2 <= r <= 8",
        "description": (
            "Weighted compliance mounting bracket avoiding circular anchor-stud keepout; "
            "exact global optimum lives in an irreducible degree-4 number field."
        ),
    },
    {
        "id": "max_bore_bracket_deg4",
        "name": "Max-Bore Bending-Constrained Bracket (deg 4)",
        "objective": "max r^2",
        "constraints": "10000 - r^4 - 450*x >= 0, 18 <= x <= 32, 2 <= r <= 8",
        "description": (
            "Maximizes bore cross-sectional area subject to hollow-boss bending inertia; "
            "exact algebraic optimum r* = 1900^(1/4) at x* = 18."
        ),
    },
]


def list_kkt_problems() -> list[dict[str, Any]]:
    return [dict(p) for p in KKT_PROBLEMS]


def _solve_and_build_kkt_solid(problem_id: str) -> tuple[Any, Any]:
    pq = _load_pq()
    x, r = pq.poly_var(0), pq.poly_var(1)

    if problem_id == "opt_bracket_deg2":
        opt = pq.minimize_exact(
            2,
            200 - 2 * x - r ** 2,
            eqs=[],
            ineqs_ge=[6561 - r ** 4 - 200 * x, x - 14, 30 - x, r - 2, 8 - r],
            domain_ineqs=[(x, pq.INEQ_GT), (r, pq.INEQ_GT)],
        )
        with pq.AlgPool() as pool:
            x_alg, r_alg = opt.to_alg_scalars(pool)
            owned: list[Any] = []
            try:
                plate = pool.make_box3(0, 0, 0, 44, 30, 6)
                owned.append(plate)
                boss = pool.make_cyl_z(x_alg, 15, 9, 4, 14)
                owned.append(boss)
                bore = pool.make_cyl_z(x_alg, 15, r_alg, -1, 15)
                owned.append(bore)
                u1 = plate.union(boss)
                owned.append(u1)
                solid = u1.cut(bore)
            finally:
                for h in owned:
                    try:
                        h.close()
                    except Exception:
                        pass
        return opt, solid

    if problem_id == "opt_bracket_deg4":
        opt = pq.minimize_exact(
            2,
            (x - 15) ** 2 + 2 * (r - 7) ** 2,
            eqs=[],
            ineqs_ge=[
                (x - 12) ** 2 + 49 - (r + 6) ** 2,
                38 - (x + r + 3),
                (x - r - 3) - 2,
                r - 2,
                8 - r,
            ],
            domain_ineqs=[(x, pq.INEQ_GT), (r, pq.INEQ_GT)],
        )
        with pq.AlgPool() as pool:
            x_alg, r_alg = opt.to_alg_scalars(pool)
            owned = []
            try:
                plate = pool.make_box3(0, 0, 0, 40, 30, 6)
                owned.append(plate)
                pin = pool.make_cyl_z(12, 22, 2, 4, 12)
                owned.append(pin)
                boss = pool.make_cyl_z(x_alg, 15, r_alg + 3, 4, 14)
                owned.append(boss)
                bore = pool.make_cyl_z(x_alg, 15, r_alg, -1, 15)
                owned.append(bore)
                u1 = plate.union(pin)
                owned.append(u1)
                u2 = u1.union(boss)
                owned.append(u2)
                solid = u2.cut(bore)
            finally:
                for h in owned:
                    try:
                        h.close()
                    except Exception:
                        pass
        return opt, solid

    if problem_id == "max_bore_bracket_deg4":
        opt = pq.maximize_exact(
            2,
            r ** 2,
            eqs=[],
            ineqs_ge=[10000 - r ** 4 - 450 * x, x - 18, 32 - x, r - 2, 8 - r],
            domain_ineqs=[(x, pq.INEQ_GT), (r, pq.INEQ_GT)],
        )
        with pq.AlgPool() as pool:
            x_alg, r_alg = opt.to_alg_scalars(pool)
            owned = []
            try:
                plate = pool.make_box3(0, 0, 0, 44, 30, 6)
                owned.append(plate)
                boss = pool.make_cyl_z(x_alg, 15, 10, 4, 14)
                owned.append(boss)
                bore = pool.make_cyl_z(x_alg, 15, r_alg, -1, 15)
                owned.append(bore)
                u1 = plate.union(boss)
                owned.append(u1)
                solid = u1.cut(bore)
            finally:
                for h in owned:
                    try:
                        h.close()
                    except Exception:
                        pass
        return opt, solid

    raise KeyError(f"Unknown KKT optimization problem: {problem_id!r}")


def run_kkt_optimize(problem_id: str, *, segs: int = 16) -> dict[str, Any]:
    """Run exact symbolic KKT optimization, build the optimal 3D B-Rep, and return mesh + proof stats."""
    t0 = time.perf_counter()
    opt, solid = _solve_and_build_kkt_solid(problem_id)
    try:
        st = solid.stats()
        mesh = solid.to_mesh(segs_per_quad=segs)
        minpoly = solid.minpoly_str()
    finally:
        solid.close()
    dt_ms = (time.perf_counter() - t0) * 1000.0
    kkt_d = opt.to_dict()
    fdeg = max(int(opt.optimum.root.field.deg), int(st.field.degree))
    field_badge = "Q" if fdeg == 1 else (
        st.field.name if st.field.name and not st.field.name.startswith("Q(theta)") else f"Q(theta) [deg {fdeg}]"
    )
    meta = {
        "category": "kkt",
        "field_badge": field_badge,
        "field_degree": fdeg,
        "minpoly": minpoly if minpoly != "z" else str(opt.optimum.root.field.minpoly_str),
        "rur_certified": bool(opt.all_rur_certified),
        "d5_splitting": fdeg > 1,
        "extra_invariants": {
            "kkt_sense": opt.sense,
            "kkt_candidates": len(opt.all_candidates),
            "kkt_active_sets": opt.n_active_sets_enumerated,
        },
    }
    return {
        "valid": True,
        "problem_id": problem_id,
        "kkt": kkt_d,
        "all_rur_certified": bool(opt.all_rur_certified),
        "optimum": kkt_d["optimum"],
        "n_candidates": len(opt.all_candidates),
        "elapsed_ms": round(dt_ms, 3),
        "stats": st,
        "mesh_obj": mesh,
        "meta": meta,
    }


def export_kkt_step(problem_id: str) -> tuple[bytes, Any, str]:
    """Export the exact KKT-optimal 3D bracket solid to certified watertight AP214 STEP bytes."""
    opt, solid = _solve_and_build_kkt_solid(problem_id)
    try:
        step_bytes, rep = solid.export_step_bytes()
    finally:
        solid.close()
    tag = f"{problem_id}_deg{opt.optimum.root.field.deg}"
    return bytes(step_bytes), rep, tag
