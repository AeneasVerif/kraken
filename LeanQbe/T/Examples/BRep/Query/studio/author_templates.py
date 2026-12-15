#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Interactive 2D Constraint Sketcher & Sandboxed Declarative CAD Evaluator.

Provides two strictly fail-closed authoring engines for LeanQbe CAD Studio:
  1. Interactive 2D Constraint Sketcher (`solve_and_build_sketch`,
     `export_sketch_step`): validates 2D sketch JSON (points, lines, circles,
     polygons, exact symbolic constraints, parametric variable `p`), computes
     live structural DOF, lowers exact constraints to a `PolySystem`, solves
     via `flint_solve` (`AlgPool`) or `constraints_solve` (`the_point_2d`) with
     independent proof-carrying RUR certification, extrudes to a watertight 3D
     exact B-Rep mesh, and exports certified AP214 STEP.
  2. Sandboxed Declarative CAD / `pybrep_query` Evaluator (`eval_author_script`,
     `export_script_step`): pure AST-walking whitelist interpreter with ZERO
     `eval`, ZERO `exec`, ZERO `compile`, ZERO `import`, ZERO dunder access,
     strict node/step/exponent/time limits, live `#validRange` extraction via
     FLINT `QqbarCert`, 1- or 2-parameter support, and 1-click AP214 STEP export.
"""

from __future__ import annotations

import ast
import copy
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
import math
from pathlib import Path
import re
import sys
import time
from typing import Any

STUDIO_DIR = Path(__file__).resolve().parent
PYTHON_DIR = STUDIO_DIR.parent / "python"

IDENT_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]{0,31}$")
MAX_JSON_BYTES = 65536
MAX_SCRIPT_CHARS = 16384
MAX_AST_NODES = 1200
MAX_EVAL_STEPS = 2500
MAX_EVAL_SECONDS = 5.0
MAX_LOOP_ITEMS = 32
MAX_COLLECTION_LEN = 64
MAX_INT_LITERAL = 10**18
MAX_RAT_BITS = 128
MAX_POW_EXP = 8
MAX_SOLIDS_CREATED = 64

MAX_SKETCH_POINTS = 32
MAX_SKETCH_LINES = 48
MAX_SKETCH_CIRCLES = 24
MAX_SKETCH_POLYGONS = 12
MAX_SKETCH_CONSTRAINTS = 64


def _load_pq() -> Any:
    pdir = str(PYTHON_DIR.resolve())
    if pdir not in sys.path:
        sys.path.insert(0, pdir)
    import pybrep_query as pq  # type: ignore[import-not-found]

    return pq


def _fmt_frac(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def _check_frac_bounds(f: Fraction, ctx: str = "rational") -> Fraction:
    if f.numerator.bit_length() > MAX_RAT_BITS or f.denominator.bit_length() > MAX_RAT_BITS:
        raise ValueError(f"{ctx} exceeds exact bit-length budget ({MAX_RAT_BITS} bits)")
    return f


def _parse_exact_rat(val: Any, pq: Any) -> Fraction:
    if isinstance(val, bool) or val is None:
        raise ValueError("Expected rational number, not bool/null")
    if isinstance(val, Fraction):
        return _check_frac_bounds(val)
    if isinstance(val, int):
        if abs(val) > MAX_INT_LITERAL:
            raise ValueError("Integer literal exceeds safety bound")
        return Fraction(val, 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError("Non-finite float value")
        return _check_frac_bounds(pq.as_rat(val))
    if isinstance(val, str):
        text = val.strip()
        if not text or len(text) > 96:
            raise ValueError("Invalid rational string length")
        return _check_frac_bounds(pq.as_rat(text))
    raise ValueError(f"Unsupported rational value type: {type(val).__name__}")


# ============================================================================
# 1. Safe Pure-Arithmetic Expression Evaluator (No eval / No exec)
# ============================================================================


def eval_arith_expr(
    raw: Any,
    params: dict[str, Fraction],
    pq: Any,
) -> Fraction:
    """Evaluate a strictly arithmetic rational expression referencing `params`."""
    if isinstance(raw, (int, float, Fraction)) and not isinstance(raw, bool):
        return _parse_exact_rat(raw, pq)
    if not isinstance(raw, str):
        raise ValueError("Expected numeric literal or arithmetic expression string")
    text = raw.strip()
    if not text or len(text) > 128:
        raise ValueError("Expression must be 1..128 characters")
    try:
        tree = ast.parse(text, mode="eval")
    except SyntaxError as exc:
        raise ValueError(f"Invalid arithmetic expression syntax at col {exc.offset or 1}") from exc

    nodes = list(ast.walk(tree))
    if len(nodes) > 64:
        raise ValueError("Arithmetic expression exceeds maximum complexity (64 AST nodes)")

    def _ev(node: ast.AST) -> Fraction:
        if isinstance(node, ast.Expression):
            return _ev(node.body)
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                raise ValueError("Boolean literal not allowed in arithmetic expression")
            if isinstance(node.value, int):
                if abs(node.value) > MAX_INT_LITERAL:
                    raise ValueError("Integer literal exceeds safety bound")
                return Fraction(node.value, 1)
            if isinstance(node.value, float):
                if not math.isfinite(node.value):
                    raise ValueError("Non-finite float literal")
                return _check_frac_bounds(Fraction(Decimal(str(node.value))))
            raise ValueError("Only numeric literals are permitted in arithmetic expressions")
        if isinstance(node, ast.Name):
            if node.id.startswith("_"):
                raise ValueError("Private/dunder identifiers are forbidden")
            if node.id not in params:
                raise ValueError(f"Unknown parameter {node.id!r} in expression")
            return params[node.id]
        if isinstance(node, ast.UnaryOp):
            sub = _ev(node.operand)
            if isinstance(node.op, ast.UAdd):
                return sub
            if isinstance(node.op, ast.USub):
                return -sub
            raise ValueError("Unsupported unary operator in arithmetic expression")
        if isinstance(node, ast.BinOp):
            lhs = _ev(node.left)
            rhs = _ev(node.right)
            if isinstance(node.op, ast.Add):
                return _check_frac_bounds(lhs + rhs)
            if isinstance(node.op, ast.Sub):
                return _check_frac_bounds(lhs - rhs)
            if isinstance(node.op, ast.Mult):
                return _check_frac_bounds(lhs * rhs)
            if isinstance(node.op, ast.Div):
                if rhs == 0:
                    raise ValueError("Division by zero in arithmetic expression")
                return _check_frac_bounds(lhs / rhs)
            raise ValueError("Only +, -, *, / are permitted in sketch arithmetic expressions")
        raise ValueError(f"Disallowed syntax {type(node).__name__} in arithmetic expression")

    return _ev(tree)


# ============================================================================
# 2. Pre-loaded Templates (2D Constrained Sketches & Declarative CAD Scripts)
# ============================================================================


SKETCH_TEMPLATES: list[dict[str, Any]] = [
    {
        "id": "sketch_parametric_bracket",
        "name": "Constrained Parametric Bracket (Q, DOF=0)",
        "description": (
            "Axis-constrained rectangular bracket profile with horizontal, vertical, "
            "perpendicular, distance (parametric width p), and radius-3 through-bore."
        ),
        "sketch": {
            "name": "Constrained Parametric Bracket",
            "param_name": "p",
            "param_value": "24",
            "param_domain": [10, 40],
            "param_step": 1.0,
            "param_unit": "mm",
            "param_barriers": [[-14, 1], [-38, 1]],
            "param_barrier_reasons": [
                "Right wall collides with bore at p = 14",
                "Bracket span limit at p = 38",
            ],
            "points": [
                {"id": "p0", "x": "0", "y": "0", "fixed": True},
                {"id": "p1", "x": "24", "y": "0", "fixed": False},
                {"id": "p2", "x": "24", "y": "16", "fixed": False},
                {"id": "p3", "x": "0", "y": "16", "fixed": False},
                {"id": "pc", "x": "8", "y": "8", "fixed": True},
            ],
            "lines": [
                {"id": "l0", "p1": "p0", "p2": "p1"},
                {"id": "l1", "p1": "p1", "p2": "p2"},
                {"id": "l2", "p1": "p2", "p2": "p3"},
                {"id": "l3", "p1": "p3", "p2": "p0"},
            ],
            "circles": [
                {"id": "c0", "center": "pc", "r": "3", "fixed_r": False, "role": "cut"},
            ],
            "polygons": [
                {"id": "poly0", "vertices": ["p0", "p1", "p2", "p3"], "role": "extrude"},
            ],
            "constraints": [
                {"type": "horizontal", "p1": "p0", "p2": "p1"},
                {"type": "vertical", "p1": "p1", "p2": "p2"},
                {"type": "perpendicular", "line1": "l1", "line2": "l2"},
                {"type": "vertical", "p1": "p3", "p2": "p0"},
                {"type": "distance", "p1": "p0", "p2": "p1", "value": "p"},
                {"type": "distance", "p1": "p1", "p2": "p2", "value": "16"},
                {"type": "radius", "circle": "c0", "value": "3"},
                {"type": "x_gt", "point": "p1", "value": "0"},
                {"type": "y_gt", "point": "p2", "value": "0"},
                {"type": "param_gt", "value": "14"},
                {"type": "param_lt", "value": "38"},
            ],
            "extrude": {"z0": "0", "z1": "6"},
        },
    },
    {
        "id": "sketch_irrational_triangle",
        "name": "Irrational Distance Triangle (Q(sqrt(d)), RUR)",
        "description": (
            "Constrained 2D triangle solved live by FLINT RUR: fixed base p0=(0,0), "
            "p1=(20,0), apex p2 constrained by dist(p0,p2)=p and dist(p1,p2)=18 with y>0."
        ),
        "sketch": {
            "name": "Irrational Distance Triangle",
            "param_name": "p",
            "param_value": "16",
            "param_domain": [0, 42],
            "param_step": 0.5,
            "param_unit": "mm",
            "param_barriers": [[-2, 1], [-38, 1]],
            "param_barrier_reasons": [
                "Triangle inequality collapse p = 2 (20 - 18)",
                "Triangle inequality collapse p = 38 (20 + 18)",
            ],
            "points": [
                {"id": "p0", "x": "0", "y": "0", "fixed": True},
                {"id": "p1", "x": "20", "y": "0", "fixed": True},
                {"id": "p2", "x": "10", "y": "14", "fixed": False},
            ],
            "lines": [
                {"id": "l0", "p1": "p0", "p2": "p1"},
                {"id": "l1", "p1": "p1", "p2": "p2"},
                {"id": "l2", "p1": "p2", "p2": "p0"},
            ],
            "circles": [],
            "polygons": [
                {"id": "poly0", "vertices": ["p0", "p1", "p2"], "role": "extrude"},
            ],
            "constraints": [
                {"type": "distance", "p1": "p0", "p2": "p2", "value": "p"},
                {"type": "distance", "p1": "p1", "p2": "p2", "value": "18"},
                {"type": "y_gt", "point": "p2", "value": "0"},
                {"type": "param_gt", "value": "2"},
                {"type": "param_lt", "value": "38"},
            ],
            "extrude": {"z0": "0", "z1": "8"},
        },
    },
    {
        "id": "sketch_tangent_circle_plate",
        "name": "Tangent Circle Pocket Plate (Apollonius Q(sqrt(2)))",
        "description": (
            "Square mounting plate with 3 fixed anchor circles and an unknown pocket "
            "circle constrained externally tangent to all 3 anchors (FLINT RUR certified)."
        ),
        "sketch": {
            "name": "Apollonius Tangent Pocket Sketch",
            "param_name": "p",
            "param_value": "8",
            "param_domain": [1, 14],
            "param_step": 0.5,
            "param_unit": "mm",
            "param_barriers": [[-2, 1], [-12, 1]],
            "param_barrier_reasons": [
                "Minimum plate thickness p = 2",
                "Maximum plate thickness p = 12",
            ],
            "points": [
                {"id": "b0", "x": "-8", "y": "-8", "fixed": True},
                {"id": "b1", "x": "22", "y": "-8", "fixed": True},
                {"id": "b2", "x": "22", "y": "22", "fixed": True},
                {"id": "b3", "x": "-8", "y": "22", "fixed": True},
                {"id": "a0", "x": "0", "y": "0", "fixed": True},
                {"id": "a1", "x": "12", "y": "0", "fixed": True},
                {"id": "a2", "x": "0", "y": "12", "fixed": True},
                {"id": "pc", "x": "8", "y": "8", "fixed": False},
            ],
            "lines": [
                {"id": "e0", "p1": "b0", "p2": "b1"},
                {"id": "e1", "p1": "b1", "p2": "b2"},
                {"id": "e2", "p1": "b2", "p2": "b3"},
                {"id": "e3", "p1": "b3", "p2": "b0"},
            ],
            "circles": [
                {"id": "c_ref0", "center": "a0", "r": "4", "fixed_r": True, "role": "construction"},
                {"id": "c_ref1", "center": "a1", "r": "2", "fixed_r": True, "role": "construction"},
                {"id": "c_ref2", "center": "a2", "r": "2", "fixed_r": True, "role": "construction"},
                {"id": "c_pocket", "center": "pc", "r": "6.5", "fixed_r": False, "role": "cut"},
            ],
            "polygons": [
                {"id": "plate", "vertices": ["b0", "b1", "b2", "b3"], "role": "extrude"},
            ],
            "constraints": [
                {"type": "tangent", "circle": "c_pocket", "target": "c_ref0", "target_kind": "circle", "mode": "external"},
                {"type": "tangent", "circle": "c_pocket", "target": "c_ref1", "target_kind": "circle", "mode": "external"},
                {"type": "tangent", "circle": "c_pocket", "target": "c_ref2", "target_kind": "circle", "mode": "external"},
                {"type": "r_gt", "circle": "c_pocket", "value": "0"},
                {"type": "param_gt", "value": "2"},
                {"type": "param_lt", "value": "12"},
            ],
            "extrude": {"z0": "0", "z1": "p"},
        },
    },
]


SCRIPT_TEMPLATES: list[dict[str, Any]] = [
    {
        "id": "parametric_bracket",
        "name": "Parametric Bracket",
        "category": "script",
        "description": (
            "CadQuery-style Workplane bracket with exact 2D constraint query "
            "(the_point_2d) and certified FLINT #validRange over p in (0, 20)."
        ),
        "code": """# Parametric Countersink Bracket (exact rational Q + the_point_2d)
p = param("p", default=10, lo=-4, hi=24, step=0.5, unit="mm", label="Hole X-Offset")
barriers([[0, 1], [-20, 1]], [
    "Left plate wall limit (p = 0)",
    "Boss clearance limit (p = 20)",
])
require(p > 0, "Hole center p must be strictly > 0")
require(p < 20, "Hole center p must be strictly < 20 (boss clearance)")

plate = Workplane("XY").box(40, 20, 6, centered=False)
boss = Workplane("XY").workplane(offset=6).center(30, 10).circle(6).extrude(6)

# Solve exact 2D hole center via constraints_solve (x = p, y = 10)
hole_pt = the_point_2d([
    line_eq(1, 0, -p),
    line_eq(0, 1, -10),
])
bore = make_cyl_at(hole_pt, -1, 13, 3)

result = plate.union(boss).cut(bore)
""",
    },
    {
        "id": "constrained_polygon",
        "name": "Constrained Polygon (deg 4)",
        "category": "script",
        "description": (
            "Live FLINT RUR solve of 4c^2 + 2c - 1 = 0, s^2 + c^2 - 1 = 0 in degree-4 "
            "Q(sin(2*pi/5)), extruding a stepped regular pentagon flange with bore."
        ),
        "code": """# Exact Regular Pentagon Flange in Q(sin(2*pi/5)) [degree 4, RUR certified]
p = param("p", default=14, lo=5, hi=22, step=0.5, unit="mm", label="Hub Circumradius")
barriers([[-8, 1], [-18, 1]], [
    "Central bore clearance limit (p = 8)",
    "Outer pentagon wall limit (p = 18)",
])
require(p > 8, "Hub circumradius p must exceed bore clearance (8 mm)")
require(p < 18, "Hub circumradius p must stay inside outer flange (18 mm)")

c_v = poly_var(0)
s_v = poly_var(1)
pent_sys = PolySystem(
    2,
    [4 * (c_v ** 2) + 2 * c_v - 1, (s_v ** 2) + (c_v ** 2) - 1],
    [(c_v, INEQ_GT), (s_v, INEQ_GT)],
)
c, s = the_solve(pent_sys)
c2 = 2 * (c * c) - 1
s2 = 2 * (c * s)

R_out = rat(25)
outer_verts = [
    (R_out, 0),
    (R_out * c, R_out * s),
    (R_out * c2, R_out * s2),
    (R_out * c2, -(R_out * s2)),
    (R_out * c, -(R_out * s)),
]
hub_verts = [
    (p, 0),
    (p * c, p * s),
    (p * c2, p * s2),
    (p * c2, -(p * s2)),
    (p * c, -(p * s)),
]

flange = extrude_poly_z(outer_verts, 0, 8)
hub = extrude_poly_z(hub_verts, 4, 13)
bore = cyl_z(0, 0, 6, -1, 14)

result = flange.union(hub).cut(bore)
""",
    },
    {
        "id": "two_param_pocket",
        "name": "2-Parameter Pocket",
        "category": "script",
        "description": (
            "Two-parameter exact pocketed housing (p = floor thickness, q = pocket half-width) "
            "with bored mounting lugs, central boss, and live dynamic #validRange over p."
        ),
        "code": """# 2-Parameter Constrained Housing Pocket (p = Floor Thickness, q = Pocket Half-Width)
p = param("p", default=3, lo=-1, hi=10, step=0.5, unit="mm", label="Pocket Floor Thickness")
q = param("q", default=8, lo=3, hi=15, step=0.5, unit="mm", label="Pocket Half-Width")
barriers([[0, 1], [-8, 1]], [
    "Pocket breaks through floor (p = 0)",
    "Boss top clearance limit (p = 8)",
])
require(p > 0, "Pocket floor thickness p must be > 0")
require(p < 8, "Pocket floor thickness p must be < boss clearance (8 mm)")
require(q > 3, "Pocket half-width q must strictly clear central r=2 boss (> 3 mm)")
require(q < 14, "Pocket half-width q must leave >= 4 mm outer wall (< 14 mm)")

base = box3(-18, -18, 0, 18, 18, 10)
lug_l = box3(-24, -6, 0, -16, 6, 6).cut(cyl_z(-21, 0, 2, -1, 7))
lug_r = box3(16, -6, 0, 24, 6, 6).cut(cyl_z(21, 0, 2, -1, 7))
pocket = box3(-q, -q, p, q, q, 11)
boss = cyl_z(0, 0, 2, p - 1, 9)

result = base.union(lug_l).union(lug_r).cut(pocket).union(boss)
""",
    },
]


def get_author_templates() -> dict[str, Any]:
    return {
        "sketches": copy.deepcopy(SKETCH_TEMPLATES),
        "scripts": copy.deepcopy(SCRIPT_TEMPLATES),
    }
