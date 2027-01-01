#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""End-to-end security and functional test suite for LeanQbe CAD Studio.

Runs against an injectable mock backend unconditionally (testing host-binding
restrictions, path-traversal guards, XSS/HTML escaping, headers, caching, and
clean shutdown), and automatically runs full end-to-end verification against
the real C11/FLINT kernel whenever ../python/demos.py is present.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import http.client
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import unittest
from typing import Any
from urllib.parse import quote

STUDIO_DIR = Path(__file__).resolve().parent
PYTHON_DIR = STUDIO_DIR.parent / "python"
if str(STUDIO_DIR) not in sys.path:
    sys.path.insert(0, str(STUDIO_DIR))

import server as studio_server  # noqa: E402


# ---------------------------------------------------------------------------
# Injectable mock backend mirroring the frozen ../python/{pybrep_query,demos}
# ---------------------------------------------------------------------------

class MockParameterInvalidError(ValueError):
    def __init__(self, reason: str, p_exact: str = "") -> None:
        super().__init__(reason)
        self.reason = reason
        self.p_exact = p_exact


@dataclass
class MockFieldInfo:
    kind: str
    degree: int
    label: str
    quad_d: int = 1
    quad_d2: int = 1


@dataclass
class MockTopologyStats:
    vertices: int
    edges: int
    faces: int
    sheets: int
    half_edges: int
    hole_rings: int
    v_minus_e_plus_f: int
    euler_chi: int
    genus: int
    exact_volume: str
    watertight: bool
    cert_ok: bool
    bbox: tuple[float, float, float, float, float, float]
    field: MockFieldInfo


@dataclass
class MockMeshData:
    positions: list[float]
    normals: list[float]
    face_ids: list[int]
    n_tris: int
    bbox: list[float]
    watertight: bool


@dataclass
class MockStepReport:
    ok: bool
    watertight: bool
    size_bytes: int
    ap214_valid: bool
    error: str = ""


def _make_unit_box_mesh(xmin: float, xmax: float, ymax: float = 10.0, zmax: float = 6.0) -> MockMeshData:
    # 12 triangles of an axis-aligned box [xmin, xmax] x [0, ymax] x [0, zmax]
    x0, x1 = xmin, xmax
    y0, y1 = 0.0, ymax
    z0, z1 = 0.0, zmax
    quads = [
        ((x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1), (0.0, 0.0, 1.0), 0),
        ((x0, y0, z0), (x0, y1, z0), (x1, y1, z0), (x1, y0, z0), (0.0, 0.0, -1.0), 1),
        ((x0, y0, z0), (x1, y0, z0), (x1, y0, z1), (x0, y0, z1), (0.0, -1.0, 0.0), 2),
        ((x1, y1, z0), (x0, y1, z0), (x0, y1, z1), (x1, y1, z1), (0.0, 1.0, 0.0), 3),
        ((x1, y0, z0), (x1, y1, z0), (x1, y1, z1), (x1, y0, z1), (1.0, 0.0, 0.0), 4),
        ((x0, y1, z0), (x0, y0, z0), (x0, y0, z1), (x0, y1, z1), (-1.0, 0.0, 0.0), 5),
    ]
    positions: list[float] = []
    normals: list[float] = []
    face_ids: list[int] = []
    for a, b, c, d, n, fid in quads:
        for tri in ((a, b, c), (a, c, d)):
            for v in tri:
                positions.extend(v)
                normals.extend(n)
            face_ids.append(fid)
    return MockMeshData(
        positions=positions,
        normals=normals,
        face_ids=face_ids,
        n_tris=len(face_ids),
        bbox=[x0, y0, z0, x1, y1, z1],
        watertight=True,
    )


class MockSolid:
    def __init__(
        self,
        stats: MockTopologyStats,
        mesh: MockMeshData,
        step_tag: str,
        minpoly_fallback: str = "",
    ) -> None:
        self._stats = stats
        self._mesh = mesh
        self._step_tag = step_tag
        self.minpoly_fallback = minpoly_fallback
        self.closed = False

    def stats(self) -> MockTopologyStats:
        return self._stats

    def to_mesh(self, segs_per_quad: int = 16) -> MockMeshData:
        assert segs_per_quad >= 4
        return self._mesh

    def export_step_bytes(self, *, schema: str = "ap214") -> tuple[bytes, MockStepReport]:
        schema_line = (
            "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }'));\n"
            if schema == "ap242"
            else "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n"
        )
        step_text = (
            "ISO-10303-21;\n"
            "HEADER;\n"
            f"FILE_DESCRIPTION(('LeanQbe Exact B-Rep {self._step_tag}'),'2;1');\n"
            + schema_line
            + "ENDSEC;\n"
            "DATA;\n"
            "#10=ADVANCED_BREP_SHAPE_REPRESENTATION('solid',(#20),#30);\n"
            "ENDSEC;\n"
            "END-ISO-10303-21;\n"
        ).encode("ascii")
        report = MockStepReport(
            ok=True,
            watertight=True,
            size_bytes=len(step_text),
            ap214_valid=True,
            error="",
        )
        return step_text, report

    def close(self) -> None:
        self.closed = True


class MockBackend:
    ParameterInvalidError = MockParameterInvalidError

    def __init__(self) -> None:
        self.build_calls = 0
        self.created_solids: list[MockSolid] = []

    def backend_info(self) -> dict[str, Any]:
        return {
            "brep_core": True,
            "flint_vr_active": True,
            "flint_solve_active": True,
            "nf_primitive_active": True,
            "max_field_deg": 16,
            "lib_path": "<mock>",
        }

    def shell_minpoly_str(self, solid: MockSolid) -> str:
        return getattr(solid, "minpoly_fallback", "")

    def list_models(self) -> list[dict[str, Any]]:
        return [
            {
                "id": "bracket",
                "name": "Parametric Bracket",
                "category": "v0.1",
                "description": "Plate [0,40]x[0,20]x[0,6] with boss and parametric through-bore.",
                "param_name": "p",
                "param_label": "Hole Offset p",
                "param_unit": "mm",
                "param_default": 10.0,
                "param_default_exact": "10",
                "dom_lo": -5.0,
                "dom_hi": 25.0,
                "step": 0.5,
                "presets": [
                    {"label": "Default (10)", "value": 10.0, "exact": "10"},
                    {"label": "Bifurcation (0)", "value": 0.0, "exact": "0"},
                ],
                "field_badge": "Q",
                "lean_ref": "Query/Ref/Demos.lean:bracketParamProg",
            },
            {
                "id": "flange",
                "name": "Bolt Flange Q(sqrt(2)) & Q(sqrt(5))",
                "category": "v0.1",
                "description": "Circular flange with countersunk bolt circles in Q(sqrt(2)) & Q(sqrt(5)).",
                "param_name": "r",
                "param_label": "Bolt Radius r",
                "param_unit": "mm",
                "param_default": 20.0,
                "param_default_exact": "20",
                "dom_lo": 10.0,
                "dom_hi": 30.0,
                "step": 0.5,
                "presets": [{"label": "Nominal (20)", "value": 20.0, "exact": "20"}],
                "field_badge": "Q(sqrt(2)) & Q(sqrt(5))",
                "lean_ref": "Query/Ref/Demos.lean:flangeDemo",
            },
            {
                "id": "kissing_pipes",
                "name": "Kissing Pipes",
                "category": "v0.1",
                "description": "Externally tangent vertical pipes sharing exact theTouchLine.",
                "param_name": "h",
                "param_label": "Pipe Height h",
                "param_unit": "mm",
                "param_default": 20.0,
                "param_default_exact": "20",
                "dom_lo": 0.0,
                "dom_hi": 30.0,
                "step": 1.0,
                "presets": [{"label": "Nominal (20)", "value": 20.0, "exact": "20"}],
                "field_badge": "Q",
                "lean_ref": "Query/Ref/Demos.lean:kissingPipesDemo",
            },
            {
                "id": "tight_clearance",
                "name": "Tight Clearance (10^-8 mm)",
                "category": "v0.1",
                "description": "Two precision blocks separated by exact 1/100000000 mm without merging.",
                "param_name": "eps",
                "param_label": "Gap eps",
                "param_unit": "mm",
                "param_default": 1e-8,
                "param_default_exact": "1/100000000",
                "dom_lo": -1.0,
                "dom_hi": 5.0,
                "step": 0.1,
                "presets": [
                    {"label": "10^-8 mm", "value": 1e-8, "exact": "1/100000000"},
                    {"label": "Zero gap (0)", "value": 0.0, "exact": "0"},
                ],
                "field_badge": "Q",
                "lean_ref": "Query/Ref/Demos.lean:tightClearanceDemo",
            },
            {
                "id": "irrational_slot",
                "name": "Irrational #validRange Slot",
                "category": "v0.1",
                "description": "Irrational validity range (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5)).",
                "param_name": "p",
                "param_label": "Slot Offset p",
                "param_unit": "mm",
                "param_default": 1.75,
                "param_default_exact": "7/4",
                "dom_lo": -3.0,
                "dom_hi": 3.0,
                "step": 0.05,
                "presets": [{"label": "7/4", "value": 1.75, "exact": "7/4"}],
                "field_badge": "Q(sqrt(2)) & Q(sqrt(5))",
                "lean_ref": "Query/Ref/Demos.lean:irrationalSlot",
            },
            {
                "id": "truss_3radical",
                "name": "3-Radical Truss",
                "category": "v0.2",
                "description": "Degree-8 3-radical truss plate in Q(sqrt(2), sqrt(3), sqrt(5)).",
                "param_name": "p",
                "param_label": "Bore Radius p",
                "param_unit": "mm",
                "param_default": 2.0,
                "param_default_exact": "2",
                "dom_lo": -1.0,
                "dom_hi": 5.0,
                "step": 0.25,
                "presets": [
                    {"label": "Default (2)", "value": 2.0, "exact": "2"},
                    {"label": "Barrier (7/2)", "value": 3.5, "exact": "7/2"},
                ],
                "field_badge": "Q(sqrt(2), sqrt(3), sqrt(5))",
                "lean_ref": "Query/Ref/DemosV02.lean:truss3RadicalDemo",
            },
            {
                "id": "apollonius_pocket",
                "name": "Apollonius 3-Tangent Pocket",
                "category": "v0.2",
                "description": "Exact 3-circle Apollonius external tangency pocket in Q(sqrt(2)).",
                "param_name": "p",
                "param_label": "Pocket Floor Thickness p",
                "param_unit": "mm",
                "param_default": 3.0,
                "param_default_exact": "3",
                "dom_lo": -1.0,
                "dom_hi": 10.0,
                "step": 0.5,
                "presets": [{"label": "Default (3)", "value": 3.0, "exact": "3"}],
                "field_badge": "Q(sqrt(2))",
                "lean_ref": "Query/Ref/DemosV02.lean:apolloniusPocketDemo",
            },
            {
                "id": "pentagon_flange",
                "name": "Exact Regular Pentagon Flange",
                "category": "v0.2",
                "description": "Degree-4 regular pentagon flange in Q(sin(2*pi/5)) with 5 bolt holes.",
                "param_name": "p",
                "param_label": "Bolt-Circle Radius p",
                "param_unit": "mm",
                "param_default": 14.0,
                "param_default_exact": "14",
                "dom_lo": 5.0,
                "dom_hi": 22.0,
                "step": 0.5,
                "presets": [{"label": "Default (14)", "value": 14.0, "exact": "14"}],
                "field_badge": "Q(sin(2*pi/5))",
                "lean_ref": "Query/Ref/DemosV02.lean:pentagonFlangeDemo",
            },
            {
                "id": "tripod_boss",
                "name": "Coupled 3D Tripod Boss",
                "category": "v0.2",
                "description": "Coupled 3-sphere intersection boss in Q(sqrt(2)) with spherical cap.",
                "param_name": "p",
                "param_label": "Spherical Cap Radius p",
                "param_unit": "mm",
                "param_default": 5.0,
                "param_default_exact": "5",
                "dom_lo": 1.0,
                "dom_hi": 9.0,
                "step": 0.25,
                "presets": [{"label": "Default (5)", "value": 5.0, "exact": "5"}],
                "field_badge": "Q(sqrt(2))",
                "lean_ref": "Query/Ref/DemosV02.lean:tripodBossDemo",
            },
        ]

    def get_valid_range(self, model_id: str) -> dict[str, Any]:
        if model_id == "bracket":
            return {
                "model_id": "bracket",
                "domain": [-5.0, 25.0],
                "formatted": "(0, 20)",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": 0.0,
                        "hi": 20.0,
                        "lo_exact": "0",
                        "hi_exact": "20",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(0, 20)",
                    }
                ],
                "bifurcations": [
                    {
                        "value": 0.0,
                        "exact": "0",
                        "lo_bracket": "0",
                        "hi_bracket": "0",
                        "is_rational": True,
                        "is_quad": False,
                        "reason": "Hole center hits left plate edge x = 0",
                        "valid_at_point": False,
                    },
                    {
                        "value": 20.0,
                        "exact": "20",
                        "lo_bracket": "20",
                        "hi_bracket": "20",
                        "is_rational": True,
                        "is_quad": False,
                        "reason": "Hole center hits boss clearance wall x = 20",
                        "valid_at_point": False,
                    },
                ],
                "samples": [
                    {"value": 10.0, "exact": "10", "valid": True},
                    {"value": 0.0, "exact": "0", "valid": False},
                ],
            }
        if model_id == "irrational_slot":
            s2 = math.sqrt(2.0)
            s5 = math.sqrt(5.0)
            return {
                "model_id": "irrational_slot",
                "domain": [-3.0, 3.0],
                "formatted": "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": -s5,
                        "hi": -s2,
                        "lo_exact": "-sqrt(5)",
                        "hi_exact": "-sqrt(2)",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(-sqrt(5), -sqrt(2))",
                    },
                    {
                        "lo": s2,
                        "hi": s5,
                        "lo_exact": "sqrt(2)",
                        "hi_exact": "sqrt(5)",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(sqrt(2), sqrt(5))",
                    },
                ],
                "bifurcations": [
                    {
                        "value": -s5,
                        "exact": "-sqrt(5)",
                        "lo_bracket": "-22361/10000",
                        "hi_bracket": "-22360/10000",
                        "is_rational": False,
                        "is_quad": True,
                        "reason": "p^2 = 5 outer boundary",
                        "valid_at_point": False,
                    },
                    {
                        "value": s2,
                        "exact": "sqrt(2)",
                        "lo_bracket": "14142/10000",
                        "hi_bracket": "14143/10000",
                        "is_rational": False,
                        "is_quad": True,
                        "reason": "p^2 = 2 inner boundary",
                        "valid_at_point": False,
                    },
                ],
                "samples": [
                    {"value": 1.75, "exact": "7/4", "valid": True},
                    {"value": -1.75, "exact": "-7/4", "valid": True},
                ],
            }
        v02_vr_specs: dict[str, tuple[float, float, float, float, str, str, float]] = {
            "truss_3radical": (-1.0, 5.0, 0.0, 3.5, "0", "7/2", 2.0),
            "apollonius_pocket": (-1.0, 10.0, 0.0, 8.0, "0", "8", 3.0),
            "pentagon_flange": (5.0, 22.0, 8.0, 18.0, "8", "18", 14.0),
            "tripod_boss": (1.0, 9.0, 3.0, 7.0, "3", "7", 5.0),
        }
        if model_id in v02_vr_specs:
            dlo, dhi, lo, hi, lo_ex, hi_ex, samp = v02_vr_specs[model_id]
            return {
                "model_id": model_id,
                "domain": [dlo, dhi],
                "formatted": f"({lo_ex}, {hi_ex})",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": lo,
                        "hi": hi,
                        "lo_exact": lo_ex,
                        "hi_exact": hi_ex,
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": f"({lo_ex}, {hi_ex})",
                    }
                ],
                "bifurcations": [
                    {
                        "value": lo,
                        "exact": lo_ex,
                        "lo_bracket": lo_ex,
                        "hi_bracket": lo_ex,
                        "is_rational": True,
                        "is_quad": False,
                        "reason": f"Lower barrier p = {lo_ex}",
                        "valid_at_point": False,
                    },
                    {
                        "value": hi,
                        "exact": hi_ex,
                        "lo_bracket": hi_ex,
                        "hi_bracket": hi_ex,
                        "is_rational": True,
                        "is_quad": False,
                        "reason": f"Upper barrier p = {hi_ex}",
                        "valid_at_point": False,
                    },
                ],
                "samples": [{"value": samp, "exact": str(int(samp)), "valid": True}],
            }
        if model_id in ("flange", "kissing_pipes", "tight_clearance"):
            return {
                "model_id": model_id,
                "domain": [0.0, 30.0],
                "formatted": "(0, 30)",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": 0.0,
                        "hi": 30.0,
                        "lo_exact": "0",
                        "hi_exact": "30",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(0, 30)",
                    }
                ],
                "bifurcations": [],
                "samples": [{"value": 10.0, "exact": "10", "valid": True}],
            }
        raise KeyError(model_id)

    def build_model(self, model_id: str, p: float | str | None = None) -> tuple[MockSolid, dict[str, Any]]:
        self.build_calls += 1
        all_ids = (
            "bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot",
            "truss_3radical", "apollonius_pocket", "pentagon_flange", "tripod_boss",
        )
        if model_id not in all_ids:
            raise KeyError(model_id)

        v02_specs: dict[str, tuple[str, Fraction, Fraction, int, str, str, bool]] = {
            "truss_3radical": (
                "2", Fraction(0), Fraction(7, 2), 8,
                "Q(sqrt(2), sqrt(3), sqrt(5))",
                "z^8 - 40z^6 + 352z^4 - 960z^2 + 576",
                False,
            ),
            "apollonius_pocket": (
                "3", Fraction(0), Fraction(8), 2,
                "Q(sqrt(2))",
                "z^2 - 2",
                False,
            ),
            "pentagon_flange": (
                "14", Fraction(8), Fraction(18), 4,
                "Q(sin(2*pi/5))",
                "16z^4 - 20z^2 + 5",
                False,
            ),
            "tripod_boss": (
                "5", Fraction(3), Fraction(7), 2,
                "Q(sqrt(2))",
                "z^2 - 2",
                True,  # exercises shell_minpoly_str(solid) fallback
            ),
        }
        if model_id in v02_specs:
            default_p, lo_f, hi_f, deg, badge, minpoly, use_fallback = v02_specs[model_id]
            p_str = default_p if p is None else str(p)
            p_frac = Fraction(p_str)
            if model_id == "truss_3radical" and p_frac == Fraction(99, 100):
                # Sentinel testing XSS escaping of untrusted minpoly strings
                minpoly = "z^8 - <script>alert(3)</script> + 576"
            elif not (lo_f < p_frac < hi_f):
                raise MockParameterInvalidError(
                    f"Parameter p={p_str} violates ({lo_f}, {hi_f})", p_exact=p_str
                )
            solid = MockSolid(
                MockTopologyStats(
                    vertices=32, edges=48, faces=18, sheets=1, half_edges=96, hole_rings=4,
                    v_minus_e_plus_f=2, euler_chi=0, genus=1,
                    exact_volume="3200", watertight=True, cert_ok=True,
                    bbox=(0.0, 0.0, 0.0, 40.0, 26.0, 10.0),
                    field=MockFieldInfo(kind="NF_PRIMITIVE", degree=deg, label=f"Q(theta) [deg {deg}]"),
                ),
                _make_unit_box_mesh(0.0, 40.0, 26.0, 10.0),
                f"{model_id}_{p_str}",
                minpoly_fallback=minpoly if use_fallback else "",
            )
            self.created_solids.append(solid)
            meta: dict[str, Any] = {
                "model_id": model_id,
                "category": "v0.2",
                "p_float": float(p_frac),
                "p_exact": p_str,
                "valid": True,
                "reason": "",
                "field_badge": badge,
                "field_degree": deg,
                "rur_certified": True,
                "d5_splitting": True,
                "extra_invariants": {"solver": "flint_solve_system", "rur_deg": deg},
            }
            if not use_fallback:
                meta["minpoly"] = minpoly
            return solid, meta

        if model_id == "bracket":
            p_str = "10" if p is None else str(p)
            p_frac = Fraction(p_str)
            if p_frac == -99:
                raise MockParameterInvalidError("Unsafe <script>alert(2)</script> reason", p_exact=p_str)
            if not (0 < p_frac < 20):
                raise MockParameterInvalidError(
                    f"Parameter p={p_str} violates 0 < p < 20 (fail-closed)",
                    p_exact=p_str,
                )
            solid = MockSolid(
                MockTopologyStats(
                    vertices=24, edges=36, faces=14, sheets=1, half_edges=72, hole_rings=2,
                    v_minus_e_plus_f=2, euler_chi=0, genus=1,
                    exact_volume="4800", watertight=True, cert_ok=True,
                    bbox=(0.0, 0.0, 0.0, 40.0, 20.0, 12.0),
                    field=MockFieldInfo(kind="RAT", degree=1, label="Q"),
                ),
                _make_unit_box_mesh(0.0, 40.0, 20.0, 12.0),
                f"bracket_{p_str}",
            )
            self.created_solids.append(solid)
            return solid, {
                "model_id": "bracket",
                "p_float": float(p_frac),
                "p_exact": p_str,
                "valid": True,
                "reason": "",
                "field_badge": "Q",
                "field_degree": 1,
                "extra_invariants": {"hole_center": f"({p_str}, 10)"},
            }

        if model_id == "tight_clearance":
            p_str = "1/100000000" if p is None else str(p)
            p_frac = Fraction(p_str)
            if p_frac <= 0:
                raise MockParameterInvalidError("Gap must be strictly positive (eps > 0)", p_exact=p_str)
            solid = MockSolid(
                MockTopologyStats(
                    vertices=16, edges=24, faces=12, sheets=2, half_edges=48, hole_rings=0,
                    v_minus_e_plus_f=4, euler_chi=4, genus=0,
                    exact_volume="2000", watertight=True, cert_ok=True,
                    bbox=(0.0, 0.0, 0.0, 20.0 + float(p_frac), 10.0, 10.0),
                    field=MockFieldInfo(kind="RAT", degree=1, label="Q"),
                ),
                _make_unit_box_mesh(0.0, 20.0 + float(p_frac), 10.0, 10.0),
                f"tight_{p_str}",
            )
            self.created_solids.append(solid)
            return solid, {
                "model_id": "tight_clearance",
                "p_float": float(p_frac),
                "p_exact": p_str,
                "valid": True,
                "reason": "",
                "field_badge": "Q",
                "field_degree": 1,
                "extra_invariants": {"exact_gap": p_str, "disjoint_shells": 2},
            }

        p_str = "7/4" if (model_id == "irrational_slot" and p is None) else ("20" if p is None else str(p))
        p_frac = Fraction(p_str)
        if model_id == "irrational_slot":
            p2 = p_frac * p_frac
            if not (2 < p2 < 5):
                raise MockParameterInvalidError(
                    f"p^2 = {p2} outside (2, 5)", p_exact=p_str
                )
        solid = MockSolid(
            MockTopologyStats(
                vertices=16, edges=24, faces=10, sheets=1, half_edges=48, hole_rings=0,
                v_minus_e_plus_f=2, euler_chi=2, genus=0,
                exact_volume="1000", watertight=True, cert_ok=True,
                bbox=(-10.0, -10.0, 0.0, 10.0, 10.0, 10.0),
                field=MockFieldInfo(kind="BIQUAD", degree=4, label="Q(sqrt(2), sqrt(5))", quad_d=2, quad_d2=5),
            ),
            _make_unit_box_mesh(-10.0, 10.0, 10.0, 10.0),
            f"{model_id}_{p_str}",
        )
        self.created_solids.append(solid)
        return solid, {
            "model_id": model_id,
            "p_float": float(p_frac),
            "p_exact": p_str,
            "valid": True,
            "reason": "",
            "field_badge": "Q(sqrt(2)) & Q(sqrt(5))",
            "field_degree": 2,
            "extra_invariants": {},
        }


def _http_get(port: int, raw_target: str, method: str = "GET") -> tuple[int, dict[str, str], bytes]:
    req_timeout = 90 if os.environ.get("PYBREP_ASAN") == "1" else 60
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=req_timeout)
    try:
        conn.request(method, raw_target)
        resp = conn.getresponse()
        body = resp.read()
        headers = {k.lower(): v for k, v in resp.getheaders()}
        return resp.status, headers, body
    finally:
        conn.close()


class StudioMockSecurityAndApiTest(unittest.TestCase):
    """Tests security invariants, static allowlist, caching, and API contract."""

    def setUp(self) -> None:
        self.mock = MockBackend()
        self.srv = studio_server.create_server(
            host="127.0.0.1", port=0, backend=self.mock, quiet=True
        )
        self.thread = threading.Thread(
            target=self.srv.serve_forever,
            kwargs={"poll_interval": 0.05},
            daemon=True,
        )
        self.thread.start()

    def tearDown(self) -> None:
        self.srv.shutdown()
        self.srv.server_close()
        self.thread.join(timeout=2.0)
        self.assertFalse(self.thread.is_alive(), "Server thread leaked after shutdown")

    def test_rejects_non_loopback_hosts(self) -> None:
        for bad_host in ("0.0.0.0", "::", "192.168.1.42", "127.0.0.2", "example.com", ""):
            with self.assertRaises(ValueError, msg=f"Host {bad_host!r} should be rejected"):
                studio_server.create_server(host=bad_host, port=0, backend=self.mock, quiet=True)

        # localhost is accepted and canonicalized to 127.0.0.1
        srv2 = studio_server.create_server(host="localhost", port=0, backend=self.mock, quiet=True)
        try:
            self.assertEqual(srv2.bound_host, "127.0.0.1")
            self.assertGreater(srv2.bound_port, 0)
        finally:
            srv2.server_close()

    def test_bound_ip_is_strictly_loopback(self) -> None:
        self.assertEqual(self.srv.server_address[0], "127.0.0.1")
        self.assertGreater(self.srv.bound_port, 0)

    def test_static_allowlist_and_security_headers(self) -> None:
        expected = [
            ("/", "text/html"),
            ("/style.css", "text/css"),
            ("/renderer3d.js", "application/javascript"),
            ("/app.js", "application/javascript"),
        ]
        for path, ctype_prefix in expected:
            status, headers, body = _http_get(self.srv.bound_port, path)
            self.assertEqual(status, 200, f"GET {path} failed")
            self.assertTrue(headers.get("content-type", "").startswith(ctype_prefix))
            self.assertEqual(headers.get("x-content-type-options"), "nosniff")
            self.assertEqual(headers.get("x-frame-options"), "DENY")
            csp = headers.get("content-security-policy", "")
            self.assertIn("default-src 'self'", csp)
            self.assertGreater(len(body), 100)

        # Verify index.html has zero inline event handlers or inline style attributes
        _, _, html_bytes = _http_get(self.srv.bound_port, "/")
        html_text = html_bytes.decode("utf-8")
        self.assertNotIn("onclick=", html_text)
        self.assertNotIn("style=", html_text)

    def test_path_traversal_and_unlisted_files_blocked(self) -> None:
        probes = [
            "/../server.py",
            "/%2e%2e/server.py",
            "/..%2fREADME.md",
            "/server.py",
            "/test_studio.py",
            "/../README.md",
        ]
        for probe in probes:
            status, _, body = _http_get(self.srv.bound_port, probe)
            self.assertEqual(status, 404, f"Probe {probe} must return 404")
            self.assertNotIn(b"ThreadingHTTPServer", body)
            self.assertNotIn(b"def create_server", body)

    def test_xss_and_html_escaping(self) -> None:
        xss_probes = [
            "/api/mesh?model=<script>alert(1)</script>",
            "/api/mesh?model=" + quote("<script>alert(1)</script>"),
            "/api/mesh?model=bracket&p=<img/src=x>",
            "/api/mesh?model=bracket&p=" + quote("<img/src=x onerror=alert(1)>"),
            "/api/valid_range?model=<script>alert(1)</script>",
            "/api/export.step?model=<script>alert(1)</script>",
            "/<script>alert(1)</script>",
            "/api/mesh?model=bracket&p=-99",  # triggers backend reason containing <script>
        ]
        for probe in xss_probes:
            status, headers, body = _http_get(self.srv.bound_port, probe)
            self.assertNotIn(b"<script>", body.lower(), f"Raw <script> leaked on {probe}")
            self.assertNotIn(b"<img", body.lower(), f"Raw <img leaked on {probe}")
            self.assertEqual(headers.get("x-content-type-options"), "nosniff")
            if probe.startswith("/api/"):
                self.assertEqual(headers.get("cache-control"), "no-store")
                parsed = json.loads(body.decode("utf-8"))
                self.assertIsInstance(parsed, dict)
            else:
                self.assertEqual(status, 404)

    def test_method_not_allowed_and_unhandled_method_security_headers(self) -> None:
        self.assertEqual(studio_server.StudioRequestHandler.timeout, 30.0)

        status, headers, body = _http_get(self.srv.bound_port, "/api/models", method="POST")
        self.assertEqual(status, 405)
        self.assertEqual(headers.get("allow"), "GET")
        self.assertEqual(headers.get("connection"), "close")
        self.assertEqual(headers.get("x-content-type-options"), "nosniff")
        self.assertEqual(headers.get("x-frame-options"), "DENY")
        self.assertIn("error", json.loads(body.decode("utf-8")))

        # Unhandled HTTP method -> 501 via overridden send_error() MUST emit security headers
        st_501, hdr_501, body_501 = _http_get(self.srv.bound_port, "/api/models", method="OPTIONS")
        self.assertEqual(st_501, 501)
        self.assertEqual(hdr_501.get("connection"), "close")
        self.assertEqual(hdr_501.get("x-content-type-options"), "nosniff")
        self.assertEqual(hdr_501.get("x-frame-options"), "DENY")
        self.assertIn("default-src 'self'", hdr_501.get("content-security-policy", ""))
        self.assertIn(b"501", body_501)

        # Verify app.js formats nested extra_invariants cleanly without [object Object]
        app_js = (STUDIO_DIR / "app.js").read_text(encoding="utf-8")
        self.assertIn("function formatExtraValue(", app_js)
        self.assertIn("formatExtraValue(extra[k])", app_js)

    def test_api_health_models_and_valid_range(self) -> None:
        status, headers, body = _http_get(self.srv.bound_port, "/api/health")
        self.assertEqual(status, 200)
        self.assertEqual(headers.get("cache-control"), "no-store")
        health = json.loads(body.decode("utf-8"))
        self.assertEqual(health["status"], "ok")
        self.assertEqual(health["host"], "127.0.0.1")
        self.assertEqual(health["port"], self.srv.bound_port)
        self.assertTrue(health["backend"]["flint_vr_active"])

        status, _, body = _http_get(self.srv.bound_port, "/api/models")
        self.assertEqual(status, 200)
        models_resp = json.loads(body.decode("utf-8"))
        model_ids = {m["id"] for m in models_resp["models"]}
        self.assertTrue(
            {"bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot"}.issubset(
                model_ids
            )
        )

        status, _, body = _http_get(self.srv.bound_port, "/api/valid_range?model=irrational_slot")
        self.assertEqual(status, 200)
        vr = json.loads(body.decode("utf-8"))
        self.assertEqual(vr["model_id"], "irrational_slot")
        self.assertEqual(len(vr["intervals"]), 2)
        self.assertIn("sqrt(2)", vr["formatted"])

    def test_api_mesh_valid_invalid_rational_and_cache(self) -> None:
        # Valid bracket default
        status, _, body = _http_get(self.srv.bound_port, "/api/mesh?model=bracket&p=10&segs=16")
        self.assertEqual(status, 200)
        data = json.loads(body.decode("utf-8"))
        self.assertTrue(data["valid"])
        self.assertEqual(data["p_exact"], "10")
        self.assertGreater(data["mesh"]["n_tris"], 0)
        self.assertEqual(len(data["mesh"]["positions"]), 9 * data["mesh"]["n_tris"])
        self.assertEqual(len(data["mesh"]["normals"]), 9 * data["mesh"]["n_tris"])
        self.assertEqual(len(data["mesh"]["face_ids"]), data["mesh"]["n_tris"])
        self.assertTrue(data["invariants"]["watertight"])
        self.assertTrue(data["invariants"]["cert_ok"])

        # LRU cache hit should not invoke build_model a second time
        calls_before = self.mock.build_calls
        status2, _, body2 = _http_get(self.srv.bound_port, "/api/mesh?model=bracket&p=10&segs=16")
        self.assertEqual(status2, 200)
        self.assertEqual(self.mock.build_calls, calls_before)
        self.assertEqual(json.loads(body2.decode("utf-8"))["p_exact"], "10")

        # Exact rational 1/100000000 preserved cleanly without float rounding
        status, _, body = _http_get(
            self.srv.bound_port, "/api/mesh?model=tight_clearance&p=1/100000000"
        )
        self.assertEqual(status, 200)
        tc = json.loads(body.decode("utf-8"))
        self.assertTrue(tc["valid"])
        self.assertEqual(tc["p_exact"], "1/100000000")
        self.assertEqual(tc["invariants"]["sheets"], 2)

        # Fail-closed bifurcation parameter returns HTTP 200 with valid=False
        status, _, body = _http_get(self.srv.bound_port, "/api/mesh?model=bracket&p=0")
        self.assertEqual(status, 200)
        inv = json.loads(body.decode("utf-8"))
        self.assertFalse(inv["valid"])
        self.assertIn("0 < p < 20", inv["error"])

        # Verify every created solid had solid.close() invoked
        self.assertTrue(all(s.closed for s in self.mock.created_solids))

    def test_api_export_step_valid_and_invalid(self) -> None:
        status, headers, body = _http_get(
            self.srv.bound_port, "/api/export.step?model=tight_clearance&p=1/100000000"
        )
        self.assertEqual(status, 200)
        self.assertEqual(headers.get("content-type"), "application/step")
        self.assertEqual(headers.get("x-watertight-verified"), "true")
        self.assertEqual(headers.get("x-step-schema"), "ap214")
        self.assertIn(headers.get("x-step-verified-x64"), ("true", "false"))
        self.assertIn(headers.get("x-step-export-v2-used"), ("true", "false"))
        cd = headers.get("content-disposition", "")
        self.assertIn("attachment;", cd)
        self.assertIn(".step", cd)
        self.assertIn(b"ISO-10303-21;", body)
        self.assertIn(b"ADVANCED_BREP_SHAPE_REPRESENTATION", body)
        self.assertIn(b"END-ISO-10303-21;", body)

        # AP242 schema + JSON metadata mode
        status, headers242, body242 = _http_get(
            self.srv.bound_port,
            "/api/export.step?model=tight_clearance&p=1/100000000&schema=ap242&format=json",
        )
        self.assertEqual(status, 200)
        meta242 = json.loads(body242.decode("utf-8"))
        self.assertTrue(meta242["ok"])
        self.assertEqual(meta242["schema"], "ap242")
        self.assertIn("step_verified_x64", meta242)
        self.assertIn("step_export_v2_used", meta242)
        self.assertIn("ISO-10303-21;", meta242["step_text"])
        self.assertIn("AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF", meta242["step_text"])

        # Legacy mock without schema= kwarg fails closed with HTTP 422 on schema=ap242
        class _LegacyNoSchemaSolid(MockSolid):
            def export_step_bytes(self) -> tuple[bytes, MockStepReport]:  # type: ignore[override]
                return super().export_step_bytes(schema="ap214")

        orig_build = self.mock.build_model
        def _legacy_build(mid: str, p_val: Any) -> tuple[MockSolid, dict[str, Any]]:
            s, m = orig_build(mid, p_val)
            ls = _LegacyNoSchemaSolid(s._stats, s._mesh, s._step_tag, s.minpoly_fallback)
            s.close()
            self.mock.created_solids.append(ls)
            return ls, m
        self.mock.build_model = _legacy_build  # type: ignore[method-assign]
        try:
            st_leg, _, body_leg = _http_get(
                self.srv.bound_port,
                "/api/export.step?model=tight_clearance&p=1/10000000&schema=ap242",
            )
            self.assertEqual(st_leg, 422)
            self.assertFalse(json.loads(body_leg.decode("utf-8"))["ok"])
        finally:
            self.mock.build_model = orig_build  # type: ignore[method-assign]

        # Unsupported schema fails closed with HTTP 422 JSON
        status, _, bad_sc = _http_get(
            self.srv.bound_port,
            "/api/export.step?model=tight_clearance&p=1/100000000&schema=ap203",
        )
        self.assertEqual(status, 422)
        self.assertFalse(json.loads(bad_sc.decode("utf-8"))["ok"])

        # Invalid parameter fails closed with HTTP 422 JSON
        status, _, body = _http_get(self.srv.bound_port, "/api/export.step?model=bracket&p=20")
        self.assertEqual(status, 422)
        err = json.loads(body.decode("utf-8"))
        self.assertFalse(err["ok"])

        # Unknown model fails closed with HTTP 422 JSON
        status, _, body = _http_get(self.srv.bound_port, "/api/export.step?model=no_such_model")
        self.assertEqual(status, 422)

    def test_pybrep_query_dataclass_schema_compatibility(self) -> None:
        """Verify server handles pybrep_query's n_tverts/exact_vol/watertight_ok/fail_reason."""

        @dataclass(frozen=True)
        class NativeFieldInfo:
            kind: int
            name: str
            degree: int
            quad_d: int
            quad_d2: int

        @dataclass(frozen=True)
        class NativeStats:
            n_faces: int
            n_sheets: int
            n_gverts: int
            n_gcurves: int
            n_tverts: int
            n_tedges: int
            n_hes: int
            n_hole_rings: int
            euler_chi: int
            genus: int
            field: NativeFieldInfo
            exact_vol: float
            bbox: tuple[float, float, float, float, float, float]

        @dataclass(frozen=True)
        class NativeMesh:
            positions: list[float]
            normals: list[float]
            face_ids: list[int]
            n_tris: int
            watertight_ok: bool

        @dataclass(frozen=True)
        class NativeStepReport:
            ok: bool
            n_naked_edges: int
            n_broken_loops: int
            n_collapsed_verts: int
            fail_reason: str

        stats = NativeStats(
            n_faces=14, n_sheets=1, n_gverts=24, n_gcurves=36,
            n_tverts=24, n_tedges=36, n_hes=72, n_hole_rings=2,
            euler_chi=0, genus=1,
            field=NativeFieldInfo(kind=5, name="Q(sqrt(2), sqrt(5))", degree=4, quad_d=2, quad_d2=5),
            exact_vol=4800.0,
            bbox=(0.0, 0.0, 0.0, 40.0, 20.0, 12.0),
        )
        mesh = NativeMesh(
            positions=[0.0] * 9, normals=[0.0, 0.0, 1.0] * 3,
            face_ids=[0], n_tris=1, watertight_ok=True,
        )
        inv = studio_server._format_invariants(stats, mesh, {"extra_invariants": {"ok": True}})
        self.assertEqual(inv["vertices"], 24)
        self.assertEqual(inv["edges"], 36)
        self.assertEqual(inv["faces"], 14)
        self.assertEqual(inv["sheets"], 1)
        self.assertEqual(inv["v_minus_e_plus_f"], 2)
        self.assertEqual(inv["exact_volume"], "4800")
        self.assertTrue(inv["watertight"])
        self.assertTrue(inv["cert_ok"])
        self.assertEqual(inv["field_kind"], "BIQUAD")
        self.assertEqual(inv["field_label"], "Q(sqrt(2), sqrt(5))")
        self.assertEqual(inv["field_degree"], 4)

        m_out = studio_server._format_mesh(mesh, stats)
        self.assertEqual(m_out["bbox"], [0.0, 0.0, 0.0, 40.0, 20.0, 12.0])

        rep = NativeStepReport(
            ok=True, n_naked_edges=0, n_broken_loops=0, n_collapsed_verts=0, fail_reason=""
        )
        self.assertEqual(studio_server._first_present(rep, ("error", "fail_reason"), ""), "")

    def test_v02_flagship_metadata_minpoly_rur_d5_and_xss(self) -> None:
        # 1. Health & models expose Wave-2 capabilities and all 9 models
        status, _, body = _http_get(self.srv.bound_port, "/api/health")
        self.assertEqual(status, 200)
        health = json.loads(body.decode("utf-8"))
        self.assertTrue(health["backend"]["flint_solve_active"])
        self.assertTrue(health["backend"]["nf_primitive_active"])
        self.assertEqual(health["backend"]["max_field_deg"], 16)

        status, _, body = _http_get(self.srv.bound_port, "/api/models")
        self.assertEqual(status, 200)
        models_resp = json.loads(body.decode("utf-8"))
        self.assertEqual(len(models_resp["models"]), 9)
        cats = {m["id"]: m["category"] for m in models_resp["models"]}
        for mid in ("truss_3radical", "apollonius_pocket", "pentagon_flange", "tripod_boss"):
            self.assertEqual(cats[mid], "v0.2")

        # 2. Degree-8 3-radical truss preserves pretty field_badge, minpoly, RUR & D5 badges
        st, _, b = _http_get(self.srv.bound_port, "/api/mesh?model=truss_3radical&p=2")
        self.assertEqual(st, 200)
        truss = json.loads(b.decode("utf-8"))
        self.assertTrue(truss["valid"])
        inv = truss["invariants"]
        self.assertEqual(inv["category"], "v0.2")
        self.assertEqual(inv["field_degree"], 8)
        self.assertEqual(inv["field_badge"], "Q(sqrt(2), sqrt(3), sqrt(5))")
        self.assertEqual(inv["minpoly"], "z^8 - 40z^6 + 352z^4 - 960z^2 + 576")
        self.assertTrue(inv["rur_certified"])
        self.assertTrue(inv["d5_splitting"])

        # 3. Degree-4 pentagon flange metadata
        st, _, b = _http_get(self.srv.bound_port, "/api/mesh?model=pentagon_flange&p=14")
        self.assertEqual(st, 200)
        pent = json.loads(b.decode("utf-8"))
        self.assertTrue(pent["valid"])
        self.assertEqual(pent["invariants"]["field_degree"], 4)
        self.assertEqual(pent["invariants"]["minpoly"], "16z^4 - 20z^2 + 5")
        self.assertTrue(pent["invariants"]["rur_certified"])
        self.assertTrue(pent["invariants"]["d5_splitting"])

        # 4. Tripod boss exercises shell_minpoly_str(solid) fallback when meta omits minpoly
        st, _, b = _http_get(self.srv.bound_port, "/api/mesh?model=tripod_boss&p=5")
        self.assertEqual(st, 200)
        tripod = json.loads(b.decode("utf-8"))
        self.assertTrue(tripod["valid"])
        self.assertEqual(tripod["invariants"]["minpoly"], "z^2 - 2")

        # 5. XSS escaping on untrusted minpoly payload (raw bytes never contain <script>)
        st, _, raw_xss = _http_get(self.srv.bound_port, "/api/mesh?model=truss_3radical&p=99/100")
        self.assertEqual(st, 200)
        self.assertNotIn(b"<script>", raw_xss.lower())
        parsed_xss = json.loads(raw_xss.decode("utf-8"))
        self.assertIn("z^8", parsed_xss["invariants"]["minpoly"])

        # 6. UI Wave-2 elements present with zero unsafe sinks
        html_src = (STUDIO_DIR / "index.html").read_text(encoding="utf-8")
        for dom_id in ("status-flint-solve", "field-minpoly", "badge-rur", "badge-d5"):
            self.assertIn(f'id="{dom_id}"', html_src)


REAL_BACKEND_AVAILABLE = (PYTHON_DIR / "demos.py").is_file() and (
    PYTHON_DIR / "pybrep_query.py"
).is_file()
V02_BACKEND_AVAILABLE = (PYTHON_DIR / "demos_v02.py").is_file()


@unittest.skipUnless(
    REAL_BACKEND_AVAILABLE,
    "../python/demos.py not yet present (skipping real C11 backend e2e test)",
)
class StudioRealBackendEndToEndTest(unittest.TestCase):
    """Full end-to-end tests against the real ../python/{pybrep_query,demos} C11 kernel."""

    def setUp(self) -> None:
        self.srv = studio_server.create_server(
            host="127.0.0.1", port=0, backend=None, quiet=True
        )
        self.thread = threading.Thread(
            target=self.srv.serve_forever,
            kwargs={"poll_interval": 0.05},
            daemon=True,
        )
        self.thread.start()

    def tearDown(self) -> None:
        self.srv.shutdown()
        self.srv.server_close()
        self.thread.join(timeout=2.0)
        self.assertFalse(self.thread.is_alive())

    def test_all_real_models_valid_range_mesh_and_step(self) -> None:
        st_h, _, b_h = _http_get(self.srv.bound_port, "/api/health")
        self.assertEqual(st_h, 200)
        health = json.loads(b_h.decode("utf-8"))
        backend_caps = health["backend"]

        status, _, body = _http_get(self.srv.bound_port, "/api/models")
        self.assertEqual(status, 200)
        models_data = json.loads(body.decode("utf-8"))
        models = models_data["models"]
        self.assertGreaterEqual(len(models), 5)

        v02_expected_degs = {
            "truss_3radical": 8,
            "apollonius_pocket": 2,
            "pentagon_flange": 4,
            "tripod_boss": 2,
        }
        v02_active = V02_BACKEND_AVAILABLE and bool(backend_caps.get("flint_solve_active"))
        if v02_active:
            model_ids = {m["id"] for m in models}
            expected_all = {
                "bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot",
                *v02_expected_degs.keys(),
            }
            self.assertEqual(len(models), 9, f"Expected 9 models (5 v0.1 + 4 v0.2), got {sorted(model_ids)}")
            self.assertTrue(expected_all.issubset(model_ids))

        for model in models:
            mid = model["id"]
            with self.subTest(model=mid):
                # 1. Valid range
                st_vr, _, b_vr = _http_get(
                    self.srv.bound_port, f"/api/valid_range?model={quote(mid)}"
                )
                self.assertEqual(st_vr, 200)
                vr = json.loads(b_vr.decode("utf-8"))
                self.assertEqual(vr["model_id"], mid)
                self.assertIn("intervals", vr)

                # 2. Default mesh + certified invariants
                st_m, _, b_m = _http_get(
                    self.srv.bound_port, f"/api/mesh?model={quote(mid)}&segs=12"
                )
                self.assertEqual(st_m, 200)
                m_resp = json.loads(b_m.decode("utf-8"))
                self.assertTrue(m_resp["valid"], f"Default build failed for {mid}: {m_resp}")
                mesh = m_resp["mesh"]
                inv = m_resp["invariants"]
                self.assertGreater(mesh["n_tris"], 0)
                self.assertEqual(len(mesh["positions"]), 9 * mesh["n_tris"])
                self.assertEqual(len(mesh["normals"]), 9 * mesh["n_tris"])
                self.assertEqual(len(mesh["face_ids"]), mesh["n_tris"])
                self.assertTrue(inv["watertight"], f"{mid} not watertight")
                self.assertTrue(inv["cert_ok"], f"{mid} failed brep_cert_check")

                if mid in v02_expected_degs and v02_active:
                    self.assertEqual(inv["category"], "v0.2")
                    self.assertEqual(inv["field_degree"], v02_expected_degs[mid])
                    self.assertTrue(inv["rur_certified"], f"{mid} missing rur_certified=True")
                    self.assertTrue(bool(inv["minpoly"]), f"{mid} missing minimal polynomial")

                # 3. Watertight STEP AP214 export
                st_s, h_s, b_s = _http_get(
                    self.srv.bound_port, f"/api/export.step?model={quote(mid)}"
                )
                self.assertEqual(st_s, 200)
                self.assertIn("attachment;", h_s.get("content-disposition", ""))
                self.assertIn(b"ISO-10303-21;", b_s)
                self.assertIn(b"ADVANCED_BREP_SHAPE_REPRESENTATION", b_s)
                self.assertIn(b"END-ISO-10303-21;", b_s)

                # 4. Fail-closed check on rational invalid bifurcation (if any)
                for bif in vr.get("bifurcations", []):
                    if not bif.get("valid_at_point", True) and bif.get("is_rational", False):
                        p_bad = str(bif.get("exact", bif.get("value")))
                        st_bad, _, b_bad = _http_get(
                            self.srv.bound_port,
                            f"/api/mesh?model={quote(mid)}&p={quote(p_bad)}",
                        )
                        self.assertEqual(st_bad, 200)
                        bad_resp = json.loads(b_bad.decode("utf-8"))
                        self.assertFalse(
                            bad_resp["valid"],
                            f"Expected fail-closed rejection on {mid} at bifurcation p={p_bad}",
                        )
                        st_step_bad, _, _ = _http_get(
                            self.srv.bound_port,
                            f"/api/export.step?model={quote(mid)}&p={quote(p_bad)}",
                        )
                        self.assertEqual(st_step_bad, 422)
                        break


def _http_post_json(
    port: int,
    path: str,
    payload: Any,
    *,
    content_type: str = "application/json",
    raw_body: bytes | None = None,
    extra_headers: dict[str, str] | None = None,
) -> tuple[int, dict[str, str], bytes]:
    body = raw_body if raw_body is not None else json.dumps(payload).encode("utf-8")
    req_timeout = 90 if os.environ.get("PYBREP_ASAN") == "1" else 60
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=req_timeout)
    try:
        hdrs = {
            "Content-Type": content_type,
            "Content-Length": str(len(body)),
        }
        if extra_headers:
            hdrs.update(extra_headers)
        conn.request("POST", path, body=body, headers=hdrs)
        resp = conn.getresponse()
        data = resp.read()
        headers = {k.lower(): v for k, v in resp.getheaders()}
        return resp.status, headers, data
    finally:
        conn.close()


class StudioV03SecurityAndSandboxTest(unittest.TestCase):
    """Static web hygiene, POST framing guards, XSS escaping, and 25-payload AST sandbox escape suite."""

    def setUp(self) -> None:
        self.mock = MockBackend()
        self.srv = studio_server.create_server(
            host="127.0.0.1", port=0, backend=self.mock, quiet=True
        )
        self.thread = threading.Thread(
            target=self.srv.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True
        )
        self.thread.start()

    def tearDown(self) -> None:
        self.srv.shutdown()
        self.srv.server_close()
        self.thread.join(timeout=2.0)

    def test_v03_static_assets_csp_zero_cdn_zero_unsafe_sinks(self) -> None:
        for route in ("/sketch2d.js", "/studio_v03.js"):
            st, hdr, body = _http_get(self.srv.bound_port, route)
            self.assertEqual(st, 200, f"Expected 200 for {route}")
            self.assertTrue(hdr.get("content-type", "").startswith("application/javascript"))
            self.assertEqual(hdr.get("x-content-type-options"), "nosniff")
            self.assertEqual(hdr.get("x-frame-options"), "DENY")
            self.assertIn("default-src 'self'", hdr.get("content-security-policy", ""))
            self.assertGreater(len(body), 500)

        cdn_re = re.compile(r"https?://", re.IGNORECASE)
        unsafe_sink_re = re.compile(
            r"\b(?:innerHTML|outerHTML|document\.write|insertAdjacentHTML|eval\s*\(|new\s+Function)\b"
        )
        for fname in ("index.html", "style.css", "renderer3d.js", "sketch2d.js", "app.js", "studio_v03.js"):
            src = (STUDIO_DIR / fname).read_text(encoding="utf-8")
            stripped = src.replace("http://www.w3.org/2000/svg", "")
            self.assertIsNone(cdn_re.search(stripped), f"External CDN URL in {fname}")
            if fname.endswith(".js"):
                self.assertIsNone(unsafe_sink_re.search(src), f"Unsafe DOM/eval sink in {fname}")
            if fname == "index.html":
                self.assertNotIn("onclick=", src)
                self.assertNotIn("style=", src)

        # P1-1: Verify Mode 4A sketcher, Mode 3/4 return hook, and SLVS2 badge wiring
        v03_js = (STUDIO_DIR / "studio_v03.js").read_text(encoding="utf-8")
        self.assertIn("LeanQbeSketch2D.create", v03_js)
        self.assertNotIn("Sketch2DController", v03_js)
        app_js = (STUDIO_DIR / "app.js").read_text(encoding="utf-8")
        self.assertIn("_onReturnTo1d2d", app_js)
        self.assertIn("status-slvs2-x64", app_js)

    def test_post_framing_and_method_guards(self) -> None:
        st, hdr, _ = _http_post_json(self.srv.bound_port, "/api/models", {})
        self.assertEqual(st, 405)
        self.assertEqual(hdr.get("allow"), "GET")

        st, hdr, _ = _http_post_json(
            self.srv.bound_port, "/api/author/eval", {"code": ""}, content_type="text/plain"
        )
        self.assertEqual(st, 415)
        self.assertEqual(hdr.get("x-content-type-options"), "nosniff")
        self.assertEqual(hdr.get("connection"), "close")

        big = b'{"code":"' + (b"x" * (65536 + 128)) + b'"}'
        st, hdr_big, _ = _http_post_json(self.srv.bound_port, "/api/author/eval", None, raw_body=big)
        self.assertEqual(st, 413)
        self.assertEqual(hdr_big.get("connection"), "close")

        st, hdr_te, _ = _http_post_json(
            self.srv.bound_port,
            "/api/author/eval",
            {"code": "x = 1"},
            extra_headers={"Transfer-Encoding": "chunked"},
        )
        self.assertEqual(st, 400)
        self.assertEqual(hdr_te.get("connection"), "close")

        st, _, _ = _http_post_json(self.srv.bound_port, "/api/author/sketch", None, raw_body=b"{bad")
        self.assertEqual(st, 400)

    def test_ast_sandbox_25_escape_attacks_and_xss_fail_closed(self) -> None:
        tmp_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "studio_sec"
        tmp_dir.mkdir(parents=True, exist_ok=True)
        sentinel = tmp_dir / "escape_sentinel"
        if sentinel.exists():
            sentinel.unlink()

        escape_payloads = [
            f"import os\nos.system('touch {sentinel}')",
            "from subprocess import Popen\nPopen(['id'])",
            "__import__('os').system('id')",
            "eval('1 + 1')",
            "exec('x = 1')",
            "compile('1', '', 'eval')",
            "open('/etc/passwd').read()",
            "x = ().__class__.__bases__[0].__subclasses__()",
            "x = '{0.__class__}'.format(1)",
            "x = f'{(1).__class__}'",
            "f = lambda: 1",
            "xs = [i for i in range(10)]",
            "def boom():\n    return 1",
            "class Evil:\n    pass",
            "while True:\n    pass",
            "x = 10 ** 1000000",
            "x = 'A' * 100000000",
            "for i in range(1000):\n    x = i",
            "result = box3(0, 0, 0, 10, 10, 10)\nresult.export_step('/tmp/bad.step')",
            "result = box3(0, 0, 0, 10, 10, 10)\nresult._require_ptr()",
            "getattr(box3(0, 0, 0, 10, 10, 10), '__class__')",
            "globals()",
            "__builtins__",
            "try:\n    x = 1\nexcept Exception:\n    pass",
            "del x",
            # P0-3: PolyExpr exponential memory/CPU DoS & self-referential RecursionError
            "x = poly_var(0)\nr = (x + 1) ** 8 ** 8",
            "x = poly_var(0)\np = (x + 1) ** 8\nq = p ** 8",
            "x = poly_var(0)\ny = poly_var(1)\nz = poly_var(2)\nr = (x + y + z + 1) ** 8",
            "a = []\na.append(a)\nb = []\nb.append(b)\nx = (a == b)",
        ]
        self.assertEqual(len(escape_payloads), 29)

        for code in escape_payloads:
            with self.subTest(payload=code[:48]):
                st, hdr, body = _http_post_json(
                    self.srv.bound_port, "/api/author/eval", {"code": code}
                )
                self.assertEqual(st, 400, f"Escape payload must return 400: {code!r} -> {st} {body!r}")
                self.assertEqual(hdr.get("x-content-type-options"), "nosniff")
                parsed = json.loads(body.decode("utf-8"))
                self.assertFalse(parsed["valid"])
                self.assertEqual(parsed.get("error_kind"), "security")
                self.assertTrue(parsed.get("diagnostics"))

        self.assertFalse(sentinel.exists(), "Sandbox escape executed side effect!")

        # XSS probes inside script diagnostics & sketch IDs must never leak raw <script>/<img
        xss_script = 'require(False, "<script>alert(1)</script><img src=x onerror=alert(2)>")'
        st, hdr, raw = _http_post_json(self.srv.bound_port, "/api/author/eval", {"code": xss_script})
        self.assertIn(st, (200, 400))
        self.assertNotIn(b"<script>", raw.lower())
        self.assertNotIn(b"<img", raw.lower())
        self.assertEqual(hdr.get("x-content-type-options"), "nosniff")

        xss_sketch = {
            "sketch": {
                "points": [{"id": "<script>x</script>", "x": "0", "y": "0", "fixed": True}],
                "lines": [], "circles": [], "polygons": [], "constraints": [],
            }
        }
        st2, _, raw2 = _http_post_json(self.srv.bound_port, "/api/author/sketch", xss_sketch)
        self.assertEqual(st2, 400)
        self.assertNotIn(b"<script>", raw2.lower())


@unittest.skipUnless(REAL_BACKEND_AVAILABLE and V02_BACKEND_AVAILABLE, "Real v0.3 backend unavailable")
class StudioV03AllModesAndFreeCADTest(unittest.TestCase):
    """End-to-end tests across all 4 CAD Studio v0.3 modes + FreeCAD 1.1.3 STEP verification."""

    def setUp(self) -> None:
        self.srv = studio_server.create_server(
            host="127.0.0.1", port=0, backend=None, quiet=True
        )
        self.thread = threading.Thread(
            target=self.srv.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True
        )
        self.thread.start()

    def tearDown(self) -> None:
        self.srv.shutdown()
        self.srv.server_close()
        self.thread.join(timeout=2.0)

    def test_health_validmap2d_drag_kkt_sketcher_and_ast_editor_freecad(self) -> None:
        # 1. /api/health confirms Studio v0.3 + all 8 verified x86-64 images (active_mask == 255)
        st, _, body = _http_get(self.srv.bound_port, "/api/health")
        self.assertEqual(st, 200)
        health = json.loads(body.decode("utf-8"))
        self.assertEqual(health["studio_version"], "0.3")
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") != "1":
            self.assertEqual(health["backend"]["verified_x64_active_mask"], 255)
            self.assertTrue(health["backend"]["verified_x64_images"]["step_verify"])
            self.assertTrue(health["backend"]["validmap2d_cert_x64_active"])
            self.assertTrue(health["drag_kkt"]["slvs2_x64"])

        # 2. Mode 2: Live Verified #validMap2D endpoints + 2D mesh + 2D STEP export
        st_l, _, b_l = _http_get(self.srv.bound_port, "/api/valid-map-2d")
        self.assertEqual(st_l, 200)
        models_2d = json.loads(b_l.decode("utf-8"))["models"]
        self.assertGreaterEqual(len(models_2d), 4)
        for m in models_2d:
            st_vm, _, b_vm = _http_get(self.srv.bound_port, f"/api/valid-map-2d?model={quote(m['id'])}")
            self.assertEqual(st_vm, 200)
            vm = json.loads(b_vm.decode("utf-8"))
            self.assertTrue(vm["x64_cert"]["verified"])
            self.assertTrue(vm["x64_cert"]["tamper_tests"]["all_rejected"])

        st_m2, _, b_m2 = _http_get(self.srv.bound_port, "/api/mesh?model=pocket_2d&u=8&v=3&segs=8")
        self.assertEqual(st_m2, 200)
        m2 = json.loads(b_m2.decode("utf-8"))
        self.assertTrue(m2["valid"] and m2["mesh"]["n_tris"] > 0)
        st_s2, hdr_s2, b_s2 = _http_get(self.srv.bound_port, "/api/export.step?model=pocket_2d&u=8&v=3")
        self.assertEqual(st_s2, 200)
        self.assertIn(b"ISO-10303-21;", b_s2)
        if os.environ.get("PYBREP_NO_VERIFIED_X64", "0") != "1":
            self.assertEqual(hdr_s2.get("x-step-verified-x64"), "true")
            self.assertEqual(hdr_s2.get("x-step-export-v2-used"), "true")
            self.assertEqual(hdr_s2.get("x-step-schema"), "ap214")
            st_s2_242, _, b_s2_242 = _http_get(
                self.srv.bound_port,
                "/api/export.step?model=pocket_2d&u=8&v=3&schema=ap242&format=json",
            )
            self.assertEqual(st_s2_242, 200)
            m242 = json.loads(b_s2_242.decode("utf-8"))
            self.assertTrue(m242["ok"] and m242["step_verified_x64"] and m242["step_export_v2_used"])
            self.assertEqual(m242["schema"], "ap242")
            self.assertIn("AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF", m242["step_text"])

        # 3. Mode 3: Certified DOF=1 Drag (SLVS2 live x86-64) + Exact KKT Optimization
        st_dm, _, b_dm = _http_get(self.srv.bound_port, "/api/drag/mechanisms")
        self.assertEqual(st_dm, 200)
        mechs = json.loads(b_dm.decode("utf-8"))["mechanisms"]
        self.assertEqual(len(mechs), 3)
        cs_mech = next(m for m in mechs if m["id"] == "crank_slider_trig")
        targ = [cs_mech["init_pose"][0] + 0.25, cs_mech["init_pose"][1]]
        st_ds, _, b_ds = _http_post_json(
            self.srv.bound_port,
            "/api/drag/step",
            {"mechanism_id": "crank_slider_trig", "current_pose": cs_mech["init_pose"], "target_pose": targ},
        )
        self.assertEqual(st_ds, 200)
        ds = json.loads(b_ds.decode("utf-8"))
        self.assertTrue(ds["certified"] and ds["dof"] == 1 and ds["wire_version"] == 2)

        st_kp, _, b_kp = _http_get(self.srv.bound_port, "/api/kkt/problems")
        self.assertEqual(st_kp, 200)
        self.assertEqual(len(json.loads(b_kp.decode("utf-8"))["problems"]), 3)
        st_ko, _, b_ko = _http_post_json(
            self.srv.bound_port, "/api/kkt/optimize", {"problem_id": "opt_bracket_deg2", "segs": 8}
        )
        self.assertEqual(st_ko, 200)
        ko = json.loads(b_ko.decode("utf-8"))
        self.assertTrue(ko["valid"] and ko["all_rur_certified"])
        self.assertAlmostEqual(ko["optimum"]["obj_approx"], 109.39, places=10)
        # P1-1: /api/kkt/optimize invariants must use _format_invariants keys (no undefined in renderInvariants)
        ko_inv = ko["invariants"]
        for req_key in ("vertices", "edges", "faces", "sheets", "exact_volume", "field_badge", "field_degree", "watertight", "cert_ok", "rur_certified"):
            self.assertIn(req_key, ko_inv, f"Missing formatted invariant key {req_key!r}")
            self.assertIsNotNone(ko_inv[req_key], f"Invariant key {req_key!r} is None")
        self.assertGreater(ko_inv["faces"], 0)
        self.assertEqual(ko_inv["field_degree"], 2)
        st_ks, _, b_ks = _http_post_json(
            self.srv.bound_port, "/api/kkt/export.step", {"problem_id": "opt_bracket_deg2"}
        )
        self.assertEqual(st_ks, 200)
        self.assertIn(b"ISO-10303-21;", b_ks)

        # 4. Mode 4: Interactive 2D Constraint Sketcher + Safe AST-Only Live CAD Editor
        st_tp, _, b_tp = _http_get(self.srv.bound_port, "/api/author/templates")
        self.assertEqual(st_tp, 200)
        tpls = json.loads(b_tp.decode("utf-8"))
        sk0 = tpls["sketches"][0]["sketch"]
        st_sk, _, b_sk = _http_post_json(
            self.srv.bound_port, "/api/author/sketch", {"sketch": sk0, "p": "24", "segs": 8}
        )
        self.assertEqual(st_sk, 200)
        sk_res = json.loads(b_sk.decode("utf-8"))
        self.assertTrue(sk_res["valid"] and sk_res["mesh"]["n_tris"] > 0)
        st_sks, _, b_sks = _http_post_json(
            self.srv.bound_port, "/api/author/sketch/export.step", {"sketch": sk0, "p": "24"}
        )
        self.assertEqual(st_sks, 200)
        self.assertIn(b"ISO-10303-21;", b_sks)

        sc0 = tpls["scripts"][0]["code"]
        st_ev, _, b_ev = _http_post_json(
            self.srv.bound_port, "/api/author/eval", {"code": sc0, "segs": 8}
        )
        self.assertEqual(st_ev, 200)
        ev_res = json.loads(b_ev.decode("utf-8"))
        self.assertTrue(ev_res["valid"] and ev_res["mesh"]["n_tris"] > 0)
        st_evs, _, b_evs = _http_post_json(
            self.srv.bound_port, "/api/author/eval/export.step", {"code": sc0}
        )
        self.assertEqual(st_evs, 200)
        self.assertIn(b"ISO-10303-21;", b_evs)

        # 5. FreeCAD 1.1.3 BRepCheck=OK on exported STEP files (validMap2D, KKT, Sketcher, AST Editor)
        verify_script = STUDIO_DIR.parent / "test" / "verify_step_freecad.py"
        if os.path.isfile("/usr/bin/freecadcmd") and verify_script.is_file():
            out_dir = Path(tempfile.gettempdir()) / "phase4c_query_ux" / "studio_steps"
            out_dir.mkdir(parents=True, exist_ok=True)
            p_vm = out_dir / "studio_pocket_2d.step"
            p_kk = out_dir / "studio_kkt_bracket.step"
            p_sk = out_dir / "studio_sketch2d.step"
            p_sc = out_dir / "studio_ast_script.step"
            p_vm.write_bytes(b_s2)
            p_kk.write_bytes(b_ks)
            p_sk.write_bytes(b_sks)
            p_sc.write_bytes(b_evs)
            manifest = out_dir / "studio_v03_manifest.json"
            manifest.write_text(
                json.dumps(
                    {
                        "cases": [
                            {"name": "studio_pocket_2d", "step": str(p_vm), "min_vol": 1.0, "max_vol": 1e9},
                            {"name": "studio_kkt_bracket", "step": str(p_kk), "min_vol": 1.0, "max_vol": 1e9},
                            {"name": "studio_sketch2d", "step": str(p_sk), "min_vol": 1.0, "max_vol": 1e9},
                            {"name": "studio_ast_script", "step": str(p_sc), "min_vol": 1.0, "max_vol": 1e9},
                        ]
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            env = dict(os.environ)
            env.pop("LD_PRELOAD", None)
            env.pop("ASAN_OPTIONS", None)
            env.pop("UBSAN_OPTIONS", None)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            fc_verifier = out_dir / "verify_step_freecad.py"
            fc_verifier.write_bytes(verify_script.read_bytes())
            proc = subprocess.run(
                ["/usr/bin/freecadcmd", str(fc_verifier), str(manifest)],
                capture_output=True,
                text=True,
                check=False,
                env=env,
            )
            self.assertEqual(proc.returncode, 0, f"FreeCAD STEP check failed:\n{proc.stdout}\n{proc.stderr}")


class TestStrictVerifiedStudio(unittest.TestCase):
    """End-to-end strict `-DBREP_STRICT_VERIFIED_ONLY` CAD Studio tests (zero brep_exact_core.c)."""

    @classmethod
    def setUpClass(cls) -> None:
        if not (
            os.environ.get("VERIFIED_X64_OBJ_DIR", "").strip()
            or os.environ.get("PYBREP_VERIFIED_X64_OBJ_DIR", "").strip()
            or os.environ.get("PYBREP_STRICT_SO", "").strip()
        ):
            raise unittest.SkipTest(
                "Set VERIFIED_X64_OBJ_DIR (or PYBREP_STRICT_SO) to run strict Studio E2E tests"
            )
        cls.srv = studio_server.create_server(
            host="127.0.0.1", port=0, quiet=True, strict_verified_only=True
        )
        cls.thread = threading.Thread(target=cls.srv.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls) -> None:
        if hasattr(cls, "srv") and cls.srv is not None:
            cls.srv.shutdown()
            cls.srv.server_close()
        if hasattr(cls, "thread") and cls.thread is not None:
            cls.thread.join(timeout=5.0)

    def test_strict_health_models_mesh_and_fail_closed_freeform(self) -> None:
        st, _, body = _http_get(self.srv.bound_port, "/api/health")
        self.assertEqual(st, 200)
        health = json.loads(body.decode("utf-8"))
        self.assertTrue(health["strict_verified_only"])
        self.assertTrue(health["backend"]["strict_verified_only"])
        self.assertEqual(health["backend"]["unverified_brep_syms"], 0)
        self.assertEqual(health["backend"]["occt_libs"], 0)
        self.assertGreaterEqual(health["backend"]["verified_total_syms"], 245)

        st_m, _, body_m = _http_get(self.srv.bound_port, "/api/models")
        self.assertEqual(st_m, 200)
        models = json.loads(body_m.decode("utf-8"))["models"]
        ids = {m["id"] for m in models}
        self.assertIn("strict_csg_bracket", ids)
        self.assertIn("strict_filleted_block", ids)
        self.assertIn("strict_steinmetz", ids)
        self.assertIn("strict_sphere_in_box_void", ids)

        for mid in ("strict_csg_bracket", "strict_filleted_block", "strict_chamfered_cube", "strict_steinmetz"):
            st_vr, _, b_vr = _http_get(self.srv.bound_port, f"/api/valid_range?model={mid}")
            self.assertEqual(st_vr, 200)
            self.assertTrue(json.loads(b_vr.decode("utf-8"))["strict_verified_only"])
            st_ms, _, b_ms = _http_get(self.srv.bound_port, f"/api/mesh?model={mid}&segs=8")
            self.assertEqual(st_ms, 200)
            ms = json.loads(b_ms.decode("utf-8"))
            self.assertTrue(ms["valid"], ms)
            self.assertGreater(ms["mesh"]["n_tris"], 0)
            self.assertTrue(ms["invariants"]["watertight"])

        # Unsupported legacy/freeform authoring, drag, & KKT endpoints fail closed with HTTP 422
        # and NEVER load legacy libpybrep_bridge.so!
        for route in ("/api/author/eval", "/api/author/sketch", "/api/drag/step", "/api/kkt/optimize"):
            st_rej, _, b_rej = _http_post_json(self.srv.bound_port, route, {})
            self.assertEqual(st_rej, 422, f"Expected fail-closed 422 for {route}")
            rej = json.loads(b_rej.decode("utf-8"))
            self.assertTrue(rej["strict_verified_only"])
            self.assertIn("STRICT_VERIFIED_ONLY", rej["error"])

        # Confirm in a fresh isolated subprocess (unaffected by earlier non-strict tests in this
        # process) that strict Studio never mutates os.environ and never loads legacy pq._LIB,
        # while serving /api/health, /api/mesh, build_model, and failing closed on /api/drag/step.
        iso_code = (
            "import json, os, sys, threading, urllib.error, urllib.request\n"
            f"sys.path.insert(0, {str(STUDIO_DIR)!r})\n"
            f"sys.path.insert(0, {str(PYTHON_DIR)!r})\n"
            "import pybrep_query as pq\n"
            "import server\n"
            "assert 'BREP_STRICT_VERIFIED_ONLY' not in os.environ\n"
            "assert pq._LIB is None\n"
            "srv = server.create_server(host='127.0.0.1', port=0, quiet=True, strict_verified_only=True)\n"
            "th = threading.Thread(target=srv.serve_forever, daemon=True)\n"
            "th.start()\n"
            "try:\n"
            "    base = f'http://127.0.0.1:{srv.bound_port}'\n"
            "    with urllib.request.urlopen(base + '/api/health') as r:\n"
            "        h = json.loads(r.read().decode('utf-8'))\n"
            "        assert r.status == 200 and h['strict_verified_only'] is True\n"
            "    with urllib.request.urlopen(base + '/api/mesh?model=strict_csg_bracket&segs=6') as r:\n"
            "        m = json.loads(r.read().decode('utf-8'))\n"
            "        assert r.status == 200 and m['valid'] is True and m['mesh']['n_tris'] > 0\n"
            "    sol, _ = srv.backend.build_model('strict_csg_bracket', '10')\n"
            "    sol.close()\n"
            "    req = urllib.request.Request(base + '/api/drag/step', data=b'{}',\n"
            "                                 headers={'Content-Type': 'application/json'}, method='POST')\n"
            "    try:\n"
            "        urllib.request.urlopen(req)\n"
            "        raise AssertionError('Expected HTTP 422 on /api/drag/step')\n"
            "    except urllib.error.HTTPError as e:\n"
            "        assert e.code == 422, f'Expected 422, got {e.code}'\n"
            "    assert 'BREP_STRICT_VERIFIED_ONLY' not in os.environ\n"
            "    assert pq._LIB is None, f'Legacy _LIB loaded: {pq._LIB!r}'\n"
            "finally:\n"
            "    srv.shutdown()\n"
            "    srv.server_close()\n"
            "    th.join(timeout=5.0)\n"
        )
        env_iso = dict(os.environ)
        env_iso["PYTHONDONTWRITEBYTECODE"] = "1"
        env_iso.pop("BREP_STRICT_VERIFIED_ONLY", None)
        p_iso = subprocess.run(
            [sys.executable, "-B", "-c", iso_code],
            capture_output=True,
            text=True,
            check=False,
            env=env_iso,
        )
        self.assertEqual(
            p_iso.returncode,
            0,
            f"Strict subprocess isolation failed:\nSTDOUT:\n{p_iso.stdout}\nSTDERR:\n{p_iso.stderr}",
        )

    def test_strict_step_export_locales_and_freecad(self) -> None:
        verify_script = STUDIO_DIR.parent.parent / "test" / "verify_minkowski_freecad.py"
        if not (os.path.isfile("/usr/bin/freecadcmd") and verify_script.is_file()):
            self.skipTest("freecadcmd or verify_minkowski_freecad.py unavailable")

        with tempfile.TemporaryDirectory(prefix="studio_strict_step_") as td:
            td_p = Path(td)
            cases: list[dict[str, Any]] = []
            # 1. Export via live strict Studio server (current LC_ALL=C)
            specs = [
                ("strict_csg_bracket", "ap214", 40 * 20 * 6 + 10 * 12 * 6 - 6 * 6 * 6, 1, 1),
                ("strict_filleted_block", "ap242", (10 - 2) * (12 * 14 - (4 - math.pi) * 4) + 2 * 8 * 10 + (math.pi / 2) * 4 * (12 + 14 - 8) + (2 / 3) * math.pi * 8, 1, 1),
                ("strict_chamfered_cube", "ap214", 7676.0, 1, 1),
                ("strict_steinmetz", "ap242", (16.0 / 3.0) * 4096.0, 1, 1),
                ("strict_sphere_in_box_void", "ap214", 8000.0 - (4.0 / 3.0) * math.pi * 125.0, 1, 2),
                ("strict_torus_sphere_diff", "ap214", (4.0 / 3.0) * math.pi * 8000.0 - 2.0 * math.pi * (3549.0 * math.asin(12.0 / 13.0) - 1260.0), 1, 1),
            ]
            for mid, schema, exp_vol, exp_sol, exp_shl in specs:
                st, hdrs, raw = _http_get(
                    self.srv.bound_port, f"/api/export.step?model={mid}&schema={schema}"
                )
                self.assertEqual(st, 200, f"{mid} export failed: {raw[:200]!r}")
                self.assertEqual(hdrs.get("x-watertight-verified"), "true")
                self.assertEqual(hdrs.get("x-step-verified-x64"), "true")
                fp = td_p / f"c_{mid}_{schema}.step"
                fp.write_bytes(raw)
                cases.append(
                    {
                        "name": f"c_{mid}",
                        "path": str(fp),
                        "expected_volume": exp_vol,
                        "rel_tol": 1e-4,
                        "expected_solids": exp_sol,
                        "expected_shells": exp_shl,
                    }
                )

            # 2. Subprocess check under LC_ALL=de_DE.utf8 via --strict-verified-only backend
            de_step = td_p / "de_strict_filleted_block.step"
            de_code = (
                "import sys\n"
                f"sys.path.insert(0, {str(STUDIO_DIR)!r})\n"
                "import server\n"
                "be = server.RealStudioBackend(strict_verified_only=True)\n"
                "sol, _ = be.build_model('strict_filleted_block', '2')\n"
                "raw, rep = sol.export_step_bytes(schema='ap242')\n"
                "sol.close()\n"
                "assert rep.ok and rep.step_verified_x64 and b'1,E' not in raw\n"
                f"open({str(de_step)!r}, 'wb').write(raw)\n"
            )
            env_de = dict(os.environ)
            env_de["PYTHONDONTWRITEBYTECODE"] = "1"
            env_de["BREP_STRICT_VERIFIED_ONLY"] = "1"
            env_de["LC_ALL"] = "de_DE.utf8"
            p_de = subprocess.run(
                [sys.executable, "-B", "-c", de_code],
                capture_output=True,
                text=True,
                check=False,
                env=env_de,
            )
            self.assertEqual(p_de.returncode, 0, f"de_DE.utf8 Studio export failed:\n{p_de.stderr}")
            cases.append(
                {
                    "name": "de_strict_filleted_block",
                    "path": str(de_step),
                    "expected_volume": specs[1][2],
                    "rel_tol": 1e-4,
                    "expected_solids": 1,
                    "expected_shells": 1,
                }
            )

            manifest = td_p / "manifest.json"
            manifest.write_text(json.dumps({"cases": cases}, indent=2), encoding="utf-8")
            fc_env = dict(os.environ)
            fc_env["PYTHONDONTWRITEBYTECODE"] = "1"
            fc_env.pop("LD_PRELOAD", None)
            fc_env.pop("ASAN_OPTIONS", None)
            fc_env.pop("UBSAN_OPTIONS", None)
            fc_proc = subprocess.run(
                [sys.executable, "-B", str(verify_script), str(manifest)],
                capture_output=True,
                text=True,
                check=False,
                env=fc_env,
            )
            self.assertEqual(
                fc_proc.returncode,
                0,
                f"FreeCAD 1.1.3 strict Studio STEP check failed:\n{fc_proc.stdout}\n{fc_proc.stderr}",
            )
            self.assertIn(f"{len(cases)}/{len(cases)} STEP models passed", fc_proc.stdout)


def main() -> int:
    if REAL_BACKEND_AVAILABLE and V02_BACKEND_AVAILABLE:
        mode = "REAL v0.3 (../python/{demos,demos_v02,slvs2_solve,owen_decomp,drag_kkt,workplane_mates,validmap2d}.py)"
    elif REAL_BACKEND_AVAILABLE:
        mode = "REAL v0.1 (../python/demos.py detected; demos_v02.py pending)"
    else:
        mode = "MOCK ONLY (../python/demos.py not yet present)"
    print(f"[studio-test] Backend mode: {mode}", flush=True)
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
