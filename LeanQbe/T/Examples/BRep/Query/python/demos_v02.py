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
"""Flagship v0.2 General 0-D Semi-Algebraic Parametric Demos (`DemosV02.lean`).

All four demos match `LeanQbe/T/Examples/BRep/Query/Ref/DemosV02.lean` verbatim
at their canonical default parameters, solving coupled nonlinear polynomial
systems live via `flint_solve_system` (`the_solve` + independent
`flint_solve_check_rur_cert`), constructing exact `BREP_NF_PRIMITIVE`
(`deg <= 16` + D5 splitting) B-Rep solids, and exposing exact `#validRange`
scrubbing metadata shared with CAD Studio:
  1. `truss_3radical`    — `Q(sqrt(2), sqrt(3), sqrt(5))` (deg 8), `p in (0, 7/2)`
  2. `apollonius_pocket` — `Q(sqrt(2))` (deg 2), 3-circle Apollonius, `p in (0, 8)`
  3. `pentagon_flange`   — `Q(sin(2pi/5))` (deg 4), stepped regular 5-gon, `p in (8, 18)`
  4. `tripod_boss`       — `Q(sqrt(2))` (deg 2), 3D 3-sphere intersection, `p in (3, 7)`
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Callable

try:
    from . import pybrep_query as pq
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]


# ============================================================================
# 1. Public v0.2 Model Metadata Registry (Frozen Studio Contract)
# ============================================================================

MODELS_V02: dict[str, dict[str, Any]] = {
    "truss_3radical": {
        "id": "truss_3radical",
        "name": "Degree-8 3-Radical Truss",
        "category": "v0.2",
        "description": (
            "Live the_solve of a^2=2, b^2=3, c^2=5 (a,b,c>0) in degree-8 "
            "Q(sqrt(2), sqrt(3), sqrt(5)): truss plate [0,10(a+b+c)]x[0,8(b+c)]x[0,3c], "
            "raised boss z in [p,(3+p)c], and two exact radical through-slots for p in (0, 7/2)."
        ),
        "param_name": "p",
        "param_label": "Boss Elevation Offset",
        "param_unit": "mm",
        "param_default": 2.0,
        "param_default_exact": "2",
        "dom_lo": -1.0,
        "dom_hi": 5.0,
        "step": 0.25,
        "presets": [
            {"label": "Low Boss (1 mm)", "value": 1.0, "exact": "1"},
            {"label": "Canonical (2 mm)", "value": 2.0, "exact": "2"},
            {"label": "Tall Boss (3 mm)", "value": 3.0, "exact": "3"},
            {"label": "Coplanar Base p=0 (Invalid)", "value": 0.0, "exact": "0"},
            {"label": "Top Limit (7/2)", "value": 3.5, "exact": "7/2"},
        ],
        "field_badge": "Q(sqrt(2), sqrt(3), sqrt(5)) [deg 8]",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/DemosV02.lean:truss3RadicalDemo",
    },
    "apollonius_pocket": {
        "id": "apollonius_pocket",
        "name": "Apollonius 3-Tangent Pocket",
        "category": "v0.2",
        "description": (
            "Live the_solve of 3-circle Apollonius external tangency to (0,0,r=4), "
            "(12,0,r=2), (0,12,r=2) with r>0 in Q(sqrt(2)): plate [-8,22]^2x[0,8], "
            "3 bottom anchor pins, and blind Apollonius pocket z in [p, 9] for p in (0, 8)."
        ),
        "param_name": "p",
        "param_label": "Pocket Floor Thickness",
        "param_unit": "mm",
        "param_default": 3.0,
        "param_default_exact": "3",
        "dom_lo": -1.0,
        "dom_hi": 10.0,
        "step": 0.5,
        "presets": [
            {"label": "Deep Pocket (1 mm floor)", "value": 1.0, "exact": "1"},
            {"label": "Canonical (3 mm floor)", "value": 3.0, "exact": "3"},
            {"label": "Shallow Pocket (6 mm floor)", "value": 6.0, "exact": "6"},
            {"label": "Breakthrough p=0 (Invalid)", "value": 0.0, "exact": "0"},
            {"label": "Zero Depth p=8 (Invalid)", "value": 8.0, "exact": "8"},
        ],
        "field_badge": "Q(sqrt(2)) [deg 2]",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/DemosV02.lean:apolloniusPocketDemo",
    },
    "pentagon_flange": {
        "id": "pentagon_flange",
        "name": "Exact Regular Pentagon Flange",
        "category": "v0.2",
        "description": (
            "Live the_solve of 4c^2+2c-1=0, s^2+c^2-1=0 (c,s>0) in degree-4 "
            "Q(sin(2pi/5)): stepped regular 5-gon flange R=25, z in [0,8] unioned with "
            "concentric 5-gon hub of circumradius p in (8, 18) minus central bore r=6."
        ),
        "param_name": "p",
        "param_label": "Hub Circumradius",
        "param_unit": "mm",
        "param_default": 14.0,
        "param_default_exact": "14",
        "dom_lo": 5.0,
        "dom_hi": 22.0,
        "step": 0.5,
        "presets": [
            {"label": "Compact Hub (10 mm)", "value": 10.0, "exact": "10"},
            {"label": "Canonical (14 mm)", "value": 14.0, "exact": "14"},
            {"label": "Wide Hub (17 mm)", "value": 17.0, "exact": "17"},
            {"label": "Inner Bore Limit (8 mm)", "value": 8.0, "exact": "8"},
            {"label": "Flange Wall Limit (18 mm)", "value": 18.0, "exact": "18"},
        ],
        "field_badge": "Q(sin(2pi/5)) [deg 4]",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/DemosV02.lean:pentagonFlangeDemo",
    },
    "tripod_boss": {
        "id": "tripod_boss",
        "name": "Coupled 3D Tripod Boss",
        "category": "v0.2",
        "description": (
            "Live the_solve of 3D 3-sphere intersection anchored at (0,0,0;L=21), "
            "(20,0,0;L=19), (8,18,0;L=13) with z>0 -> (12, 13, 8*sqrt(2)): base plate, "
            "vertical boss pillar, spherical cap of radius p in (3, 7), and coaxial bore."
        ),
        "param_name": "p",
        "param_label": "Spherical Cap Radius",
        "param_unit": "mm",
        "param_default": 5.0,
        "param_default_exact": "5",
        "dom_lo": 1.0,
        "dom_hi": 9.0,
        "step": 0.5,
        "presets": [
            {"label": "Compact Cap (4 mm)", "value": 4.0, "exact": "4"},
            {"label": "Canonical (5 mm)", "value": 5.0, "exact": "5"},
            {"label": "Large Cap (6 mm)", "value": 6.0, "exact": "6"},
            {"label": "Pillar Tangency p=3 (Invalid)", "value": 3.0, "exact": "3"},
            {"label": "Base Clearance p=7 (Invalid)", "value": 7.0, "exact": "7"},
        ],
        "field_badge": "Q(sqrt(2)) [deg 2]",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/DemosV02.lean:tripodBossDemo",
    },
}


# ============================================================================
# 2. Canonical v0.2 Polynomial Systems & `#validRange` Specifications
# ============================================================================


def truss_3radical_sys() -> pq.PolySystem:
    a, b, c = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2)
    return pq.PolySystem(
        nvars=3,
        eqs=[a**2 - 2, b**2 - 3, c**2 - 5],
        ineqs=[(a, pq.INEQ_GT), (b, pq.INEQ_GT), (c, pq.INEQ_GT)],
    )


def apollonius_sys(*, require_pos_r: bool = True) -> pq.PolySystem:
    x, y, r = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2)
    eqs = [
        pq.tangent_circle_circle_eq(x, y, r, 0, 0, 4),
        pq.tangent_circle_circle_eq(x, y, r, 12, 0, 2),
        pq.tangent_circle_circle_eq(x, y, r, 0, 12, 2),
    ]
    ineqs = [(r, pq.INEQ_GT)] if require_pos_r else []
    return pq.PolySystem(nvars=3, eqs=eqs, ineqs=ineqs)


def pentagon_sys() -> pq.PolySystem:
    c, s = pq.poly_var(0), pq.poly_var(1)
    return pq.PolySystem(
        nvars=2,
        eqs=[4 * (c**2) + 2 * c - 1, s**2 + c**2 - 1],
        ineqs=[(c, pq.INEQ_GT), (s, pq.INEQ_GT)],
    )


def tripod_sys(*, require_pos_z: bool = True) -> pq.PolySystem:
    x, y, z = pq.poly_var(0), pq.poly_var(1), pq.poly_var(2)
    eqs = [
        pq.dist_sq_3d(x, y, z, 0, 0, 0) - 441,
        pq.dist_sq_3d(x, y, z, 20, 0, 0) - 361,
        pq.dist_sq_3d(x, y, z, 8, 18, 0) - 169,
    ]
    ineqs = [(z, pq.INEQ_GT)] if require_pos_z else []
    return pq.PolySystem(nvars=3, eqs=eqs, ineqs=ineqs)


def _pred_truss(p: Fraction) -> bool:
    return Fraction(0) < p < Fraction(7, 2)


def _pred_apollonius(p: Fraction) -> bool:
    return Fraction(0) < p < Fraction(8)


def _pred_pentagon(p: Fraction) -> bool:
    return Fraction(8) < p < Fraction(18)


def _pred_tripod(p: Fraction) -> bool:
    return Fraction(3) < p < Fraction(7)


VALID_RANGE_SPECS_V02: dict[str, dict[str, Any]] = {
    "truss_3radical": {
        "dom_lo": Fraction(-1),
        "dom_hi": Fraction(5),
        "barriers": [[0, 1], [-7, 2]],
        "barrier_reasons": [
            "Boss bottom coplanar with plate base (p = 0)",
            "Boss elevation clearance limit (p = 7/2)",
        ],
        "pred": _pred_truss,
    },
    "apollonius_pocket": {
        "dom_lo": Fraction(-1),
        "dom_hi": Fraction(10),
        "barriers": [[0, 1], [-8, 1]],
        "barrier_reasons": [
            "Pocket breaks through plate bottom (p = 0)",
            "Zero pocket depth at plate top (p = 8)",
        ],
        "pred": _pred_apollonius,
    },
    "pentagon_flange": {
        "dom_lo": Fraction(5),
        "dom_hi": Fraction(22),
        "barriers": [[-8, 1], [-18, 1]],
        "barrier_reasons": [
            "Central bore wall clearance limit (p = 8)",
            "Outer flange step wall limit (p = 18)",
        ],
        "pred": _pred_pentagon,
    },
    "tripod_boss": {
        "dom_lo": Fraction(1),
        "dom_hi": Fraction(9),
        "barriers": [[-3, 1], [-7, 1]],
        "barrier_reasons": [
            "Cap-pillar tangency limit (p = 3 = r_pillar)",
            "Cap-base clearance limit (p = 7)",
        ],
        "pred": _pred_tripod,
    },
}

# Verified rational interior/exterior probes mirroring DemosV02.lean:allDemosV02Probes
DEMOS_V02_PROBES: dict[str, tuple[tuple[int, int, int], tuple[int, int, int]]] = {
    "truss_3radical": ((2, 2, 3), (10, 12, 3)),
    "apollonius_pocket": ((18, 18, 4), (8, 8, 5)),
    "pentagon_flange": ((10, 0, 6), (0, 0, 6)),
    "tripod_boss": ((2, 2, 2), (12, 13, 2)),
}


# ============================================================================
# 3. Flagship v0.2 Exact Parametric Solid Builders
# ============================================================================


def _union_all(solids: list[pq.Solid]) -> pq.Solid:
    acc = solids[0]
    for s in solids[1:]:
        acc = acc.union(s)
    return acc


def _build_truss_3radical(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_truss(p):
        raise pq.ParameterInvalidError(
            "Truss boss elevation offset p must lie strictly in (0, 7/2)", p_exact=p_exact
        )
    with pq.AlgPool() as pool:
        root, (a, b, c) = pool.the_solve(truss_3radical_sys())
        ab = a + b
        bc = b + c
        abc = ab + c
        boss_z_top = (Fraction(3) + p) * c
        slot_z_top = (Fraction(4) + p) * c

        plate = pool.make_box3(0, 0, 0, 10 * abc, 8 * bc, 3 * c)
        boss = pool.make_box3(3 * a, 3 * b, p, 10 * b, 6 * ab, boss_z_top)
        slot1 = pool.make_box3(5 * a, 5 * b, -1, 7 * b, 5 * ab, slot_z_top)
        slot2 = pool.make_box3(6 * bc, 4 * a, -1, 8 * abc, 5 * bc, slot_z_top)
        solid = plate.union(boss).cut(_union_all([slot1, slot2]))

        extra = {
            "solved_radicals": {
                "a_approx": root.approx_vals[0],
                "b_approx": root.approx_vals[1],
                "c_approx": root.approx_vals[2],
            },
            "solve_field_deg": root.field.deg,
            "solve_minpoly": root.field.minpoly_str,
            "rur_certified": root.rur_certified,
            "n_slots": 2,
        }
        return solid, extra


def _build_apollonius_pocket(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_apollonius(p):
        raise pq.ParameterInvalidError(
            "Apollonius pocket floor thickness p must lie strictly in (0, 8)",
            p_exact=p_exact,
        )
    with pq.AlgPool() as pool:
        root, (cx, cy, r) = pool.the_solve(apollonius_sys(require_pos_r=True))
        plate = pq.Solid.make_box(-8, -8, 0, 22, 22, 8)
        pin1 = pq.Solid.make_cylinder(0, 0, -4, 2, Fraction(5, 2))
        pin2 = pq.Solid.make_cylinder(12, 0, -4, 2, 1)
        pin3 = pq.Solid.make_cylinder(0, 12, -4, 2, 1)
        pocket = pool.make_cyl_z(cx, cy, r, p, 9)
        solid = plate.union(_union_all([pin1, pin2, pin3])).cut(pocket)

        extra = {
            "apollonius_circle": {
                "cx_approx": root.approx_vals[0],
                "cy_approx": root.approx_vals[1],
                "r_approx": root.approx_vals[2],
            },
            "solve_field_deg": root.field.deg,
            "solve_minpoly": root.field.minpoly_str,
            "rur_certified": root.rur_certified,
            "n_anchor_pins": 3,
        }
        return solid, extra


def _build_pentagon_flange(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_pentagon(p):
        raise pq.ParameterInvalidError(
            "Pentagon hub circumradius p must lie strictly in (8, 18)",
            p_exact=p_exact,
        )
    with pq.AlgPool() as pool:
        root, (c, s) = pool.the_solve(pentagon_sys())
        c2 = 2 * (c * c) - 1
        s2 = 2 * (c * s)

        def _pent_verts(radius: pq.AlgScalar) -> list[tuple[pq.AlgScalar, pq.AlgScalar]]:
            return [
                (radius, pool.rat(0)),
                (radius * c, radius * s),
                (radius * c2, radius * s2),
                (radius * c2, -(radius * s2)),
                (radius * c, -(radius * s)),
            ]

        prism = pool.make_extrude_poly_z(_pent_verts(pool.rat(25)), 0, 8)
        hub = pool.make_extrude_poly_z(_pent_verts(pool.rat(p)), 4, 13)
        central_bore = pq.Solid.make_cylinder(0, 0, -1, 14, 6)
        solid = prism.union(hub).cut(central_bore)

        extra = {
            "pentagon_trig": {
                "cos_2pi_5_approx": root.approx_vals[0],
                "sin_2pi_5_approx": root.approx_vals[1],
            },
            "solve_field_deg": root.field.deg,
            "solve_minpoly": root.field.minpoly_str,
            "rur_certified": root.rur_certified,
            "hub_circumradius": float(p),
        }
        return solid, extra


def _build_tripod_boss(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_tripod(p):
        raise pq.ParameterInvalidError(
            "Tripod spherical cap radius p must lie strictly in (3, 7)",
            p_exact=p_exact,
        )
    with pq.AlgPool() as pool:
        root, (ax, ay, az) = pool.the_solve(tripod_sys(require_pos_z=True))
        plate = pq.Solid.make_box(-4, -4, 0, 24, 22, 4)
        pillar = pool.make_cyl_z(ax, ay, 3, 2, az)
        cap = pool.make_sphere(ax, ay, az, p)
        bore = pool.make_cyl_z(ax, ay, Fraction(3, 2), -1, az + p + 1)
        solid = plate.union(pillar).union(cap).cut(bore)

        extra = {
            "apex": {
                "x_approx": root.approx_vals[0],
                "y_approx": root.approx_vals[1],
                "z_approx": root.approx_vals[2],
            },
            "solve_field_deg": root.field.deg,
            "solve_minpoly": root.field.minpoly_str,
            "rur_certified": root.rur_certified,
        }
        return solid, extra


BUILDERS_V02: dict[str, Callable[[Fraction], tuple[pq.Solid, dict[str, Any]]]] = {
    "truss_3radical": _build_truss_3radical,
    "apollonius_pocket": _build_apollonius_pocket,
    "pentagon_flange": _build_pentagon_flange,
    "tripod_boss": _build_tripod_boss,
}
