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
"""Parametric B-Rep Query Demo Registry (shared between `pybrep_query` and Studio).

Implements all 4 landed v0.1 `Demos.lean` models plus 1 irrational-barrier
FLINT `#validRange` showcase model (`irrational_slot`):
  1. `bracket`          — Parametric Countersink Bracket (`(0, 20)`)
  2. `flange`           — Algebraic Bolt-Circle Flange (`(25/2, 55/2)`)
  3. `kissing_pipes`    — Kissing Tangent Pipes & Gusset (`(0, 10)`)
  4. `tight_clearance`  — `10^-8` mm Tight-Clearance Blocks (`[-5, 5]`, `p=0` bifurcation)
  5. `irrational_slot`  — Irrational Clearance Bridge (`(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))`)
"""

from __future__ import annotations

import copy
from fractions import Fraction
from typing import Any, Callable

try:
    from . import demos_v02
    from . import pybrep_query as pq
except ImportError:
    import demos_v02  # type: ignore[no-redef]
    import pybrep_query as pq  # type: ignore[no-redef]


# ============================================================================
# 1. Public Model Registry (Frozen Studio Contract)
# ============================================================================

MODELS: dict[str, dict[str, Any]] = {
    "bracket": {
        "id": "bracket",
        "name": "Parametric Countersink Bracket",
        "category": "v0.1",
        "description": (
            "Plate [0,40]x[0,20]x[0,6] with cylindrical boss at (30,10) and "
            "parametric through-bore at (p,10) solved via the_point_2d with "
            "exact #validRange (0, 20)."
        ),
        "param_name": "p",
        "param_label": "Hole X-Offset",
        "param_unit": "mm",
        "param_default": 10.0,
        "param_default_exact": "10",
        "dom_lo": -5.0,
        "dom_hi": 25.0,
        "step": 0.5,
        "presets": [
            {"label": "Center (10 mm)", "value": 10.0, "exact": "10"},
            {"label": "Edge Tangent (3 mm)", "value": 3.0, "exact": "3"},
            {"label": "Near Boss (18 mm)", "value": 18.0, "exact": "18"},
            {"label": "Barrier p=0 (Invalid)", "value": 0.0, "exact": "0"},
            {"label": "Barrier p=20 (Invalid)", "value": 20.0, "exact": "20"},
        ],
        "field_badge": "Q",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/Demos.lean:bracketParamProg",
    },
    "flange": {
        "id": "flange",
        "name": "Algebraic Bolt-Circle Flange",
        "category": "v0.1",
        "description": (
            "Circular flange R=30, H=8 minus central bore r=10 with live "
            "Q(sqrt(2)) and Q(sqrt(5)) bolt patterns placing coaxial countersunk "
            "holes at exact degree-4 biquadratic coordinates for p in (25/2, 55/2)."
        ),
        "param_name": "p",
        "param_label": "Bolt-Circle Radius",
        "param_unit": "mm",
        "param_default": 20.0,
        "param_default_exact": "20",
        "dom_lo": 8.0,
        "dom_hi": 32.0,
        "step": 0.5,
        "presets": [
            {"label": "Nominal (20 mm)", "value": 20.0, "exact": "20"},
            {"label": "Outer Ring (25 mm)", "value": 25.0, "exact": "25"},
            {"label": "Inner Ring (18 mm)", "value": 18.0, "exact": "18"},
            {"label": "Inner Barrier (25/2)", "value": 12.5, "exact": "25/2"},
            {"label": "Outer Barrier (55/2)", "value": 27.5, "exact": "55/2"},
        ],
        "field_badge": "Q(sqrt(2), sqrt(5))",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/Demos.lean:flangeDemo",
    },
    "kissing_pipes": {
        "id": "kissing_pipes",
        "name": "Kissing Tangent Pipes & Gusset",
        "category": "v0.1",
        "description": (
            "Externally tangent pipes at (0,0) & (20,0) (r=10, z in [0,20]) on "
            "base plate [-15,35]x[-15,15]x[-6,0] with live touch_line & touch_face "
            "verification and welded gusset half-width p in (0, 10)."
        ),
        "param_name": "p",
        "param_label": "Gusset Half-Width",
        "param_unit": "mm",
        "param_default": 4.0,
        "param_default_exact": "4",
        "dom_lo": -2.0,
        "dom_hi": 12.0,
        "step": 0.5,
        "presets": [
            {"label": "Nominal (4 mm)", "value": 4.0, "exact": "4"},
            {"label": "Slim Web (2 mm)", "value": 2.0, "exact": "2"},
            {"label": "Wide Gusset (8 mm)", "value": 8.0, "exact": "8"},
            {"label": "Degenerate p=0 (Invalid)", "value": 0.0, "exact": "0"},
            {"label": "Tangent Limit p=10 (Invalid)", "value": 10.0, "exact": "10"},
        ],
        "field_badge": "Q",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/Demos.lean:kissingPipesDemo",
    },
    "tight_clearance": {
        "id": "tight_clearance",
        "name": "10^-8 mm Tight-Clearance Blocks",
        "category": "v0.1",
        "description": (
            "Precision blocks [0,10]^3 and [10+p,20+p]x[0,10]^2 unified with zero "
            "epsilon merging: S=1 merged solid for p<=0 vs S=2 disjoint shells at "
            "p=10^-8 mm (where OCCT merges shells at default 10^-7 mm tolerance)."
        ),
        "param_name": "p",
        "param_label": "Clearance Gap",
        "param_unit": "mm",
        "param_default": 1e-8,
        "param_default_exact": "1/100000000",
        "dom_lo": -5.0,
        "dom_hi": 5.0,
        "step": 0.5,
        "presets": [
            {"label": "1e-8 mm (S=2 Exact)", "value": 1e-8, "exact": "1/100000000"},
            {"label": "0 (flush, S=1)", "value": 0.0, "exact": "0"},
            {"label": "-2 (merged, S=1)", "value": -2.0, "exact": "-2"},
            {"label": "2 (disjoint, S=2)", "value": 2.0, "exact": "2"},
        ],
        "field_badge": "Q",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/Demos.lean:tightClearanceDemo",
    },
    "irrational_slot": {
        "id": "irrational_slot",
        "name": "Irrational Clearance Bridge",
        "category": "v0.1",
        "description": (
            "Offset circular bridge (disk R=33 at (0,20), raised hub r=12 at (0,5)) "
            "with movable through-bore r=3 at (10p,0) whose exact FLINT #validRange "
            "is (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))."
        ),
        "param_name": "p",
        "param_label": "Bore Offset Scale",
        "param_unit": "x10 mm",
        "param_default": 1.75,
        "param_default_exact": "7/4",
        "dom_lo": -3.0,
        "dom_hi": 3.0,
        "step": 0.05,
        "presets": [
            {"label": "Nominal +7/4 (1.75)", "value": 1.75, "exact": "7/4"},
            {"label": "Mirror -7/4 (-1.75)", "value": -1.75, "exact": "-7/4"},
            {"label": "Near +sqrt(2) (3/2)", "value": 1.5, "exact": "3/2"},
            {"label": "Near +sqrt(5) (2)", "value": 2.0, "exact": "2"},
            {"label": "Hub Collision p=0 (Invalid)", "value": 0.0, "exact": "0"},
        ],
        "field_badge": "Q + FLINT Q(sqrt(2), sqrt(5))",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/test/test_constraints_tier2.c:C09",
    },
}


def list_models() -> list[dict[str, Any]]:
    """Return metadata dicts for all registered parametric models."""
    return [copy.deepcopy(m) for m in MODELS.values()]


# ============================================================================
# 2. Exact #validRange Specifications & Bifurcation Extraction
# ============================================================================


def _pred_bracket(p: Fraction) -> bool:
    return Fraction(0) < p < Fraction(20)


def _pred_flange(p: Fraction) -> bool:
    return Fraction(25, 2) < p < Fraction(55, 2)


def _pred_kissing_pipes(p: Fraction) -> bool:
    return Fraction(0) < p < Fraction(10)


def _pred_tight_clearance(p: Fraction) -> bool:
    return Fraction(-5) <= p <= Fraction(5)


def _pred_irrational_slot(p: Fraction) -> bool:
    p2 = p * p
    return Fraction(2) < p2 < Fraction(5)


_VALID_RANGE_SPECS: dict[str, dict[str, Any]] = {
    "bracket": {
        "dom_lo": Fraction(-5),
        "dom_hi": Fraction(25),
        "barriers": [[0, 1], [-20, 1]],
        "barrier_reasons": [
            "Left plate wall limit (p = 0)",
            "Boss clearance limit (p = 20)",
        ],
        "pred": _pred_bracket,
    },
    "flange": {
        "dom_lo": Fraction(8),
        "dom_hi": Fraction(32),
        "barriers": [[-25, 2], [-55, 2]],
        "barrier_reasons": [
            "Central bore collision (p = 25/2 = r_bore + r_cs)",
            "Outer flange wall breach (p = 55/2 = R_disk - r_cs)",
        ],
        "pred": _pred_flange,
    },
    "kissing_pipes": {
        "dom_lo": Fraction(-2),
        "dom_hi": Fraction(12),
        "barriers": [[0, 1], [-10, 1]],
        "barrier_reasons": [
            "Zero-width degenerate gusset (p = 0)",
            "Pipe outer tangent envelope limit (p = 10)",
        ],
        "pred": _pred_kissing_pipes,
    },
    "tight_clearance": {
        "dom_lo": Fraction(-5),
        "dom_hi": Fraction(5),
        "barriers": [[0, 1]],
        "barrier_reasons": [
            "Flush contact topological bifurcation (S=1 merged <-> S=2 disjoint at p = 0)",
        ],
        "pred": _pred_tight_clearance,
    },
    "irrational_slot": {
        "dom_lo": Fraction(-3),
        "dom_hi": Fraction(3),
        "barriers": [[-2, 0, 1], [-5, 0, 1]],
        "barrier_reasons": [
            "Inner hub collision barrier (p^2 = 2, p = +-sqrt(2))",
            "Outer disk wall barrier (p^2 = 5, p = +-sqrt(5))",
        ],
        "pred": _pred_irrational_slot,
    },
}


def _collect_bifurcations_and_samples(
    model_id: str,
    spec: dict[str, Any],
    vr: pq.ValidRangeResult,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    dom_lo: Fraction = spec["dom_lo"]
    dom_hi: Fraction = spec["dom_hi"]
    barriers: list[list[int]] = spec["barriers"]
    reasons: list[str] = spec["barrier_reasons"]
    pred: Callable[[Fraction], bool] = spec["pred"]

    # Map known root descriptors from valid_range_1d interval endpoints (which include
    # exact quadratic Q(sqrt(d)) metadata from constraints_solve.c)
    root_meta_by_bracket: list[tuple[pq.RootBracket, bool]] = []
    seen_keys: set[tuple[str, str, str]] = set()
    for iv in vr.intervals:
        for rt, closed in ((iv.lo_root, iv.lo_closed), (iv.hi_root, iv.hi_closed)):
            if rt.barrier_idx is None:
                continue
            key = (pq.fmt_rat(rt.lo), pq.fmt_rat(rt.hi), rt.exact_str)
            if key not in seen_keys:
                seen_keys.add(key)
                root_meta_by_bracket.append((rt, closed))

    bifurcations: list[dict[str, Any]] = []
    samples: list[dict[str, Any]] = []

    if vr.flint_vr_used and barriers:
        iso = pq.flint_isolate_factors(barriers)
        for fr in iso["roots"]:
            if fr.hi <= dom_lo or fr.lo >= dom_hi:
                continue
            # Match against enriched quadratic metadata if available
            matched: pq.RootBracket | None = None
            matched_closed: bool | None = None
            for rt, cl in root_meta_by_bracket:
                if not (rt.hi < fr.lo or fr.hi < rt.lo):
                    matched = rt
                    matched_closed = cl
                    break

            bidx = 0
            for bit in range(len(barriers)):
                if fr.factor_mask & (1 << bit):
                    bidx = bit
                    break
            reason = reasons[bidx] if bidx < len(reasons) else f"Barrier factor #{bidx}"

            if matched is not None:
                val = matched.approx
                exact = matched.exact_str
                lo_b = pq.fmt_rat(matched.lo)
                hi_b = pq.fmt_rat(matched.hi)
                is_rat = matched.is_rational
                is_q = matched.is_quad
                valid_pt = bool(pred(matched.lo)) if is_rat else bool(matched_closed)
            else:
                is_rat = fr.is_rational
                val = float(fr.lo) if is_rat else fr.approx
                exact = pq.fmt_rat(fr.lo) if is_rat else fr.exact_str
                lo_b = pq.fmt_rat(fr.lo)
                hi_b = pq.fmt_rat(fr.hi)
                is_q = False
                valid_pt = bool(pred(fr.lo)) if is_rat else False

            bifurcations.append(
                {
                    "value": val,
                    "exact": exact,
                    "lo_bracket": lo_b,
                    "hi_bracket": hi_b,
                    "is_rational": is_rat,
                    "is_quad": is_q,
                    "reason": reason,
                    "valid_at_point": valid_pt,
                }
            )

        # Build exact rational sample points strictly inside [dom_lo, dom_hi]
        in_dom_roots = [
            fr for fr in iso["roots"] if fr.lo > dom_lo and fr.hi < dom_hi
        ]
        raw_samples: list[Fraction] = []
        if not in_dom_roots:
            raw_samples.append((dom_lo + dom_hi) / 2)
        else:
            raw_samples.append((dom_lo + in_dom_roots[0].lo) / 2)
            for i in range(len(in_dom_roots) - 1):
                raw_samples.append((in_dom_roots[i].hi + in_dom_roots[i + 1].lo) / 2)
            raw_samples.append((in_dom_roots[-1].hi + dom_hi) / 2)
        for s in raw_samples:
            samples.append(
                {
                    "value": float(s),
                    "exact": pq.fmt_rat(s),
                    "valid": bool(pred(s)),
                }
            )
    else:
        for rt, cl in root_meta_by_bracket:
            bidx = rt.barrier_idx or 0
            reason = reasons[bidx] if bidx < len(reasons) else f"Barrier factor #{bidx}"
            bifurcations.append(
                {
                    "value": rt.approx,
                    "exact": rt.exact_str,
                    "lo_bracket": pq.fmt_rat(rt.lo),
                    "hi_bracket": pq.fmt_rat(rt.hi),
                    "is_rational": rt.is_rational,
                    "is_quad": rt.is_quad,
                    "reason": reason,
                    "valid_at_point": bool(pred(rt.lo)) if rt.is_rational else bool(cl),
                }
            )
        mid = (dom_lo + dom_hi) / 2
        samples.append({"value": float(mid), "exact": pq.fmt_rat(mid), "valid": bool(pred(mid))})

    bifurcations.sort(key=lambda b: b["value"])
    return bifurcations, samples


def get_valid_range(model_id: str) -> dict[str, Any]:
    """Compute exact `#validRange` metadata, intervals, bifurcations, and samples."""
    if model_id not in MODELS:
        raise KeyError(f"Unknown model_id: {model_id!r}")
    spec = _VALID_RANGE_SPECS[model_id]
    vr = pq.valid_range_1d(
        spec["barriers"],
        spec["dom_lo"],
        spec["dom_hi"],
        spec["pred"],
    )
    bifurcations, samples = _collect_bifurcations_and_samples(model_id, spec, vr)
    return {
        "model_id": model_id,
        "domain": [float(spec["dom_lo"]), float(spec["dom_hi"])],
        "formatted": vr.formatted,
        "flint_vr_used": vr.flint_vr_used,
        "intervals": [iv.to_dict() for iv in vr.intervals],
        "bifurcations": bifurcations,
        "samples": samples,
    }


# ============================================================================
# 3. Exact Parametric Model Builders
# ============================================================================


def _build_bracket(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    try:
        hole_pt = pq.the_point_2d(
            [
                pq.line_eq(1, 0, -p),
                pq.line_eq(0, 1, -10),
                pq.halfspace_gt(1, 0, 0),
                pq.halfspace_lt(1, 0, -20),
            ]
        )
    except ValueError as exc:
        raise pq.ParameterInvalidError(
            "Hole center violates exact 2D bracket constraints 0 < p < 20",
            p_exact=p_exact,
        ) from exc

    plate = pq.Solid.make_box(0, 0, 0, 40, 20, 6)
    top_f = plate.top_face((0, 0, 1), require_unique=True)
    if not top_f.valid:
        raise pq.ParameterInvalidError("Bracket plate lacks unique +Z top face", p_exact=p_exact)
    boss = pq.Solid.make_cylinder(30, 10, 6, 12, 6)
    bore = pq.Solid.make_cylinder_at(hole_pt, -1, 13, 3)
    solid = plate.union(boss).cut(bore)
    extra = {
        "hole_center": hole_pt.to_dict(),
        "top_face_z": top_f.z_approx,
        "edge_tangent": bool(p == Fraction(3)),
    }
    return solid, extra


def _build_flange(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_flange(p):
        raise pq.ParameterInvalidError(
            "Bolt-circle radius p must lie strictly in (25/2, 55/2) to clear bore r=10 and outer rim R=30",
            p_exact=p_exact,
        )
    pts2 = pq.solve_2d([pq.circle_eq(0, 0, r=p), pq.line_eq(1, -1, 0)])
    pts5 = pq.solve_2d([pq.circle_eq(0, 0, r=p), pq.line_eq(-1, 2, 0)])
    if len(pts2) != 2 or len(pts5) != 2:
        raise pq.ParameterInvalidError(
            "Algebraic bolt-circle solver did not yield 4 distinct holes",
            p_exact=p_exact,
        )

    disk = pq.Solid.make_cylinder(0, 0, 0, 8, 30)
    cbore = pq.Solid.make_cylinder(0, 0, -1, 9, 10)
    holes = [pq.Solid.make_countersink_at(pt, -1, 6, 9, "3/2", "5/2") for pt in pts2 + pts5]

    def _seq_cut() -> pq.Solid:
        acc = disk.cut(cbore)
        for h in holes:
            acc = acc.cut(h)
        return acc

    def _union_cut() -> pq.Solid:
        tool = cbore
        for h in holes:
            tool = tool.union(h)
        return disk.cut(tool)

    solid: pq.Solid | None = None
    last_err: Exception | None = None
    for builder in (_union_cut, _seq_cut):
        try:
            cand = builder()
            if cand.check_watertight():
                solid = cand
                break
            cand.close()
        except pq.BooleanError as exc:
            last_err = exc

    if solid is None:
        raise pq.ParameterInvalidError(
            f"Fail-closed CSG rejected flange at p={p_exact}: {last_err}",
            p_exact=p_exact,
        )

    extra = {
        "n_bolt_holes": 4,
        "sqrt2_holes": [pt.to_dict() for pt in pts2],
        "sqrt5_holes": [pt.to_dict() for pt in pts5],
    }
    return solid, extra


def _build_kissing_pipes(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_kissing_pipes(p):
        raise pq.ParameterInvalidError(
            "Gusset half-width p must lie strictly in (0, 10)",
            p_exact=p_exact,
        )
    pipe_a = pq.Solid.make_cylinder(0, 0, 0, 20, 10)
    pipe_b = pq.Solid.make_cylinder(20, 0, 0, 20, 10)
    base = pq.Solid.make_box(-15, -15, -6, 35, 15, 0)

    tline = pipe_a.touch_line(pipe_b)
    if not (tline.valid and tline.unique):
        raise pq.ParameterInvalidError(
            "Tangent pipes failed unique touch_line certification",
            p_exact=p_exact,
        )
    tface = pipe_a.touch_face(base)
    if not tface.valid:
        raise pq.ParameterInvalidError(
            "Pipe-base interface failed touch_face certification",
            p_exact=p_exact,
        )

    gusset = pq.Solid.make_box(Fraction(10) - p, -p, 0, Fraction(10) + p, p, 20)
    solid = base.union(pipe_a).union(gusset).union(pipe_b)
    extra = {
        "touch_line": {
            "p0": list(tline.p0),
            "p1": list(tline.p1),
            "unique": tline.unique,
        },
        "touch_face_z": tface.z_approx,
    }
    return solid, extra


def _build_tight_clearance(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    if not _pred_tight_clearance(p):
        raise pq.ParameterInvalidError(
            "Clearance gap p must lie within domain [-5, 5]",
            p_exact=p_exact,
        )
    block_a = pq.Solid.make_box(0, 0, 0, 10, 10, 10)
    block_b = pq.Solid.make_box(Fraction(10) + p, 0, 0, Fraction(20) + p, 10, 10)
    solid = block_a.union(block_b)
    if p > 0:
        regime = "disjoint"
        exp_shells = 2
    elif p == 0:
        regime = "flush_contact"
        exp_shells = 1
    else:
        regime = "merged_overlap"
        exp_shells = 1
    extra = {
        "regime": regime,
        "expected_shells": exp_shells,
        "gap_exact_mm": p_exact,
    }
    return solid, extra


def _build_irrational_slot(p: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    p_exact = pq.fmt_rat(p)
    p2 = p * p
    if p2 <= Fraction(2):
        raise pq.ParameterInvalidError(
            "Bore collides with inner hub r=12 at (0,5): requires p^2 > 2 (|p| > sqrt(2))",
            p_exact=p_exact,
        )
    if p2 >= Fraction(5):
        raise pq.ParameterInvalidError(
            "Bore breaches outer bridge disk R=33 at (0,20): requires p^2 < 5 (|p| < sqrt(5))",
            p_exact=p_exact,
        )
    disk = pq.Solid.make_cylinder(0, 20, 0, 6, 33)
    hub = pq.Solid.make_cylinder(0, 5, 6, 14, 12)
    bore = pq.Solid.make_cylinder(Fraction(10) * p, 0, -1, 7, 3)
    solid = disk.union(hub).cut(bore)
    extra = {
        "bore_center_x": float(Fraction(10) * p),
        "p_squared_exact": pq.fmt_rat(p2),
        "branch": "positive" if p > 0 else "negative",
    }
    return solid, extra


_BUILDERS: dict[str, Callable[[Fraction], tuple[pq.Solid, dict[str, Any]]]] = {
    "bracket": _build_bracket,
    "flange": _build_flange,
    "kissing_pipes": _build_kissing_pipes,
    "tight_clearance": _build_tight_clearance,
    "irrational_slot": _build_irrational_slot,
}

MODELS.update(demos_v02.MODELS_V02)
_VALID_RANGE_SPECS.update(demos_v02.VALID_RANGE_SPECS_V02)
_BUILDERS.update(demos_v02.BUILDERS_V02)


def build_model(
    model_id: str,
    p: float | str | Fraction | None = None,
) -> tuple[pq.Solid, dict[str, Any]]:
    """Build the certified exact `Solid` for `model_id` at parameter `p`.

    Raises:
      * `KeyError` for unknown `model_id`.
      * `ParameterInvalidError` (subclass of `ValueError`) if `p` is invalid or
        fails closed under exact constraint / CSG certification.
    """
    if model_id not in MODELS:
        raise KeyError(f"Unknown model_id: {model_id!r}")
    spec = MODELS[model_id]
    raw_p = spec["param_default_exact"] if p is None else p
    try:
        pr = pq.as_rat(raw_p)
    except (ValueError, TypeError, ZeroDivisionError, OverflowError) as exc:
        raise pq.ParameterInvalidError(f"Could not parse parameter: {exc}", p_exact=str(raw_p)) from exc

    p_exact = pq.fmt_rat(pr)
    try:
        solid, extra = _BUILDERS[model_id](pr)
    except pq.ParameterInvalidError:
        raise
    except (pq.BooleanError, ValueError, OverflowError) as exc:
        raise pq.ParameterInvalidError(str(exc), p_exact=p_exact) from exc

    st = solid.stats()
    category = str(spec.get("category", "v0.1"))
    minpoly_s = pq.shell_minpoly_str(solid)
    is_v02 = category == "v0.2"
    field_badge = str(spec["field_badge"]) if is_v02 else st.field.name
    meta: dict[str, Any] = {
        "model_id": model_id,
        "category": category,
        "p_float": float(pr),
        "p_exact": p_exact,
        "valid": True,
        "reason": "OK",
        "field_badge": field_badge,
        "field_degree": st.field.degree,
        "minpoly": minpoly_s,
        "extra_invariants": extra,
    }
    if is_v02:
        meta["rur_certified"] = bool(extra.get("rur_certified", False))
        meta["d5_splitting"] = True
    return solid, meta
