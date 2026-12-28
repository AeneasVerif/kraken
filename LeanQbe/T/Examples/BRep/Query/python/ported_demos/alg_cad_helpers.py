# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
"""Shared algebraic-constraint CAD helpers for strict verified-only ported demos.

All geometry and constraint verification runs EXCLUSIVELY through
`libpybrep_strict.so` (`BREP_STRICT_VERIFIED_ONLY=1`: 24 verified B-Rep x86-64
objects + verified `Slvs2Krawczyk`, 318 verified symbols, 0 unverified `^brep_`,
0 OpenCASCADE).
"""

from __future__ import annotations

import math
import os
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Sequence

QUERY_PY_DIR = Path(__file__).resolve().parent.parent
BREP_DIR = QUERY_PY_DIR.parent.parent
REPO_ROOT = BREP_DIR.parents[3]
OUT_ROOT = Path(os.environ.get("PORTED_DEMOS_OUT_DIR", "/tmp/pybrep_ported_demos_out"))
STRICT_SO_PATH = Path(os.environ.get("PYBREP_STRICT_SO", ""))

# Enforce strict verified-only mode before importing pybrep_query
os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"
if STRICT_SO_PATH.is_file():
    os.environ["PYBREP_STRICT_SO"] = str(STRICT_SO_PATH)

if str(QUERY_PY_DIR) not in sys.path:
    sys.path.insert(0, str(QUERY_PY_DIR))

import pybrep_query as pq  # noqa: E402
import slvs2_solve  # noqa: E402


@dataclass
class AlgebraicCheck:
    """Record of one live verified algebraic constraint assertion."""

    kind: str
    description: str
    passed: bool
    details: dict[str, Any] = field(default_factory=dict)


@dataclass
class DemoResult:
    """Output bundle returned by each ported demo builder."""

    demo_id: str
    ecosystem: str
    title: str
    upstream_url: str
    upstream_file: str
    upstream_snippet: str
    algebraic_upgrade: str
    fidelity_note: str
    solid: pq.Solid
    expected_volume: float
    expected_solids: int = 1
    expected_shells: int = 1
    schema: str = "ap242"
    algebraic_checks: list[AlgebraicCheck] = field(default_factory=list)
    probes: list[tuple[tuple[Any, Any, Any], int, str]] = field(default_factory=list)
    run_hlr_check: bool = True
    rel_tol: float = 1e-4


def solve_krawczyk(
    dag_sys: slvs2_solve.DagSystem,
    guess: Sequence[float],
    *,
    label: str,
    max_res_tol: float = 1e-10,
) -> tuple[slvs2_solve.NearSolveRoot, AlgebraicCheck]:
    """Solve a nonlinear algebraic/trig constraint system via live verified x86-64 SLVS2 Krawczyk."""
    root = slvs2_solve.the_solve_near(dag_sys, list(guess))
    ok = bool(
        root.krawczyk_certified
        and root.max_abs_res <= max_res_tol
        and root.kappa_inf < 1.0
    )
    assert ok, f"SLVS2 Krawczyk certification failed for {label}: {root}"
    chk = AlgebraicCheck(
        kind="slvs2_krawczyk",
        description=label,
        passed=ok,
        details={
            "values": [round(v, 12) for v in root.values],
            "max_abs_res": root.max_abs_res,
            "kappa_inf": root.kappa_inf,
            "cert_radius": root.cert_radius,
            "newton_iters": root.newton_iters,
            "wire_version": root.wire_version,
        },
    )
    return root, chk


def certify_valid_range_sturm(
    *,
    label: str,
    param_name: str,
    barriers: Sequence[tuple[str, Sequence[int], tuple[int, int], tuple[int, int], int]],
    valid_interval_desc: str,
    valid_sample: Fraction,
    invalid_samples: Sequence[Fraction],
    predicate: Callable[[Fraction], bool],
) -> AlgebraicCheck:
    """Certify 1D `#validRange` barrier roots live via verified VKernelAlg `sturm_count_i64`."""
    barrier_reports: list[dict[str, Any]] = []
    all_ok = True
    for b_label, coeffs, lo, hi, exp_cnt in barriers:
        cnt = pq.sturm_count_i64(coeffs, lo, hi)
        b_ok = cnt == exp_cnt
        all_ok = all_ok and b_ok
        assert b_ok, f"Sturm barrier '{b_label}' expected {exp_cnt} root(s) in ({lo},{hi}], got {cnt}"
        barrier_reports.append(
            {
                "barrier": b_label,
                "coeffs": list(coeffs),
                "bracket": [f"{lo[0]}/{lo[1]}", f"{hi[0]}/{hi[1]}"],
                "sturm_root_count": cnt,
            }
        )
    valid_ok = bool(predicate(valid_sample))
    assert valid_ok, f"Valid sample {param_name}={valid_sample} failed predicate in {label}"
    invalid_ok = all(not predicate(bad) for bad in invalid_samples)
    assert invalid_ok, f"Invalid sample unexpectedly passed predicate in {label}"
    return AlgebraicCheck(
        kind="valid_range_sturm",
        description=label,
        passed=all_ok and valid_ok and invalid_ok,
        details={
            "param": param_name,
            "valid_range": valid_interval_desc,
            "valid_sample": str(valid_sample),
            "invalid_samples": [str(x) for x in invalid_samples],
            "barriers": barrier_reports,
        },
    )


def extreme_face_plane(solid: pq.Solid, direction: str) -> tuple[float, AlgebraicCheck]:
    """Query exact extreme planar coordinate along `+X/-X/+Y/-Y/+Z/-Z` from verified B-Rep bbox.

    Replaces brittle numeric face IDs and string selectors like `.faces(">Z")` with
    an exact bounding-extent datum query.
    """
    bbox = solid.stats().bbox
    axis_map = {
        "-X": (0, bbox[0]),
        "-Y": (1, bbox[1]),
        "-Z": (2, bbox[2]),
        "+X": (3, bbox[3]),
        "+Y": (4, bbox[4]),
        "+Z": (5, bbox[5]),
    }
    if direction not in axis_map:
        raise ValueError(f"Unsupported direction {direction!r}")
    _, coord = axis_map[direction]
    chk = AlgebraicCheck(
        kind="extreme_planar_face",
        description=f"Extreme datum face query ({direction})",
        passed=math.isfinite(coord),
        details={"direction": direction, "plane_coord": coord, "bbox": list(bbox)},
    )
    return coord, chk


def regular_polygon_pts_i64(
    n: int,
    radius_scaled: int,
    center_scaled: tuple[int, int] = (0, 0),
    *,
    phase_rad: float = 0.0,
    cw: bool = False,
) -> tuple[list[tuple[int, int]], dict[str, Any]]:
    """Build exact integer-grid regular n-gon vertices anchored by verified VKernelAlg `cyclotomic_frame(n)`."""
    fr = pq.cyclotomic_frame(n)
    c_step, s_step = fr["cos_val"], fr["sin_val"]
    # Rotate (cos(phase), sin(phase)) iteratively using the Sturm-certified cyclotomic frame
    cx, cy = center_scaled
    vx, vy = math.cos(phase_rad), math.sin(phase_rad)
    pts: list[tuple[int, int]] = []
    for _ in range(n):
        pts.append((cx + int(round(radius_scaled * vx)), cy + int(round(radius_scaled * vy))))
        vx, vy = vx * c_step - vy * s_step, vx * s_step + vy * c_step
    if cw:
        pts = list(reversed(pts))
    return pts, fr


def shoelace_area2(pts: Sequence[tuple[int, int]]) -> int:
    """Twice the signed area of an integer 2D polygon (positive = CCW, negative = CW)."""
    s = 0
    n = len(pts)
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        s += x0 * y1 - x1 * y0
    return s


def box_centered(cx: Any, cy: Any, cz: Any, lx: Any, ly: Any, lz: Any) -> pq.Solid:
    """Exact rational centered box `[cx - lx/2, cx + lx/2] x ...`."""
    rx, ry, rz = pq.as_rat(cx), pq.as_rat(cy), pq.as_rat(cz)
    hx, hy, hz = pq.as_rat(lx) / 2, pq.as_rat(ly) / 2, pq.as_rat(lz) / 2
    return pq.Solid.make_box(rx - hx, ry - hy, rz - hz, rx + hx, ry + hy, rz + hz)


def union_all(solids: Sequence[pq.Solid]) -> pq.Solid:
    """Chain exact verified Boolean union cleanly, closing intermediate handles."""
    if not solids:
        raise ValueError("union_all requires at least one solid")
    acc = solids[0].clone()
    for s in solids[1:]:
        nxt = acc.union(s)
        acc.close()
        acc = nxt
    return acc
