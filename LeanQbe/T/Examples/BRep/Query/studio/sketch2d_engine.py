#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
"""Interactive 2D Constraint Sketcher exact algebraic lowering & solver engine."""

from __future__ import annotations

from fractions import Fraction
import math
import time
from typing import Any

from author_templates import (
    IDENT_RE,
    MAX_SKETCH_CIRCLES,
    MAX_SKETCH_CONSTRAINTS,
    MAX_SKETCH_LINES,
    MAX_SKETCH_POINTS,
    MAX_SKETCH_POLYGONS,
    _check_frac_bounds,
    _fmt_frac,
    _load_pq,
    _parse_exact_rat,
    eval_arith_expr,
)

# ============================================================================
# 3. Exact 2D Constraint Sketcher Solver & Lowering Engine
# ============================================================================


class _SlotUnionFind:
    """Exact rational linear-equality union-find over scalar coordinate slots."""

    def __init__(self, n_slots: int) -> None:
        self.parent = list(range(n_slots))
        self.const: dict[int, Fraction] = {}

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def bind_const(self, x: int, val: Fraction, label: str) -> None:
        rx = self.find(x)
        if rx in self.const:
            if self.const[rx] != val:
                raise ValueError(
                    f"Inconsistent constraint ({label}): equates {_fmt_frac(self.const[rx])} and {_fmt_frac(val)}"
                )
            return
        self.const[rx] = val

    def union(self, x: int, y: int, label: str) -> None:
        rx, ry = self.find(x), self.find(y)
        if rx == ry:
            return
        cx = self.const.get(rx)
        cy = self.const.get(ry)
        if cx is not None and cy is not None and cx != cy:
            raise ValueError(
                f"Inconsistent constraint ({label}): equates {_fmt_frac(cx)} and {_fmt_frac(cy)}"
            )
        if rx > ry:
            rx, ry = ry, rx
            cx, cy = cy, cx
        self.parent[ry] = rx
        if cx is None and cy is not None:
            self.const[rx] = cy
        self.const.pop(ry, None)


def _validate_ident(raw: Any, kind: str) -> str:
    if not isinstance(raw, str) or not IDENT_RE.match(raw):
        raise ValueError(f"Invalid {kind} identifier (expected [A-Za-z][A-Za-z0-9_]{{0,31}})")
    return raw


def _ensure_ccw_alg_pts(
    pts: list[tuple[Any, Any]],
) -> list[tuple[Any, Any]]:
    """Ensure exact CCW orientation of algebraic polygon vertices using exact `.sgn()`."""
    n = len(pts)
    if n < 3:
        raise ValueError("Polygon extrusion requires at least 3 vertices")
    x0, y0 = pts[0]
    x1, y1 = pts[1]
    area2 = x0 * y1 - x1 * y0
    for i in range(1, n):
        xa, ya = pts[i]
        xb, yb = pts[(i + 1) % n]
        area2 = area2 + (xa * yb - xb * ya)
    sgn = area2.sgn()
    if sgn == 0:
        raise ValueError("Degenerate zero-area extruded polygon")
    return pts if sgn > 0 else list(reversed(pts))


def _validate_sketch_schema(payload: Any) -> dict[str, Any]:
    if not isinstance(payload, dict):
        raise ValueError("Sketch payload must be a JSON object")
    sketch = payload.get("sketch", payload)
    if not isinstance(sketch, dict):
        raise ValueError("Field 'sketch' must be a JSON object")
    return sketch


def _solve_sketch_core(
    sketch: dict[str, Any],
    *,
    param_override: str | float | Fraction | None = None,
    branch_mode: str = "strict",
    build_solid: bool = True,
    pq: Any,
) -> dict[str, Any]:
    """Validate, analyze DOF, solve via FLINT/constraints_solve, and optionally extrude."""
    t0 = time.perf_counter()

    param_name = sketch.get("param_name", "p")
    if param_name is not None:
        param_name = _validate_ident(param_name, "parameter")
    else:
        param_name = "p"

    raw_p = param_override if param_override is not None else sketch.get("param_value", "10")
    p_val = _parse_exact_rat(raw_p, pq)
    params = {param_name: p_val}

    raw_points = sketch.get("points", [])
    raw_lines = sketch.get("lines", [])
    raw_circles = sketch.get("circles", [])
    raw_polygons = sketch.get("polygons", [])
    raw_constraints = sketch.get("constraints", [])

    if not isinstance(raw_points, list) or len(raw_points) > MAX_SKETCH_POINTS:
        raise ValueError(f"points must be a list of at most {MAX_SKETCH_POINTS} items")
    if not isinstance(raw_lines, list) or len(raw_lines) > MAX_SKETCH_LINES:
        raise ValueError(f"lines must be a list of at most {MAX_SKETCH_LINES} items")
    if not isinstance(raw_circles, list) or len(raw_circles) > MAX_SKETCH_CIRCLES:
        raise ValueError(f"circles must be a list of at most {MAX_SKETCH_CIRCLES} items")
    if not isinstance(raw_polygons, list) or len(raw_polygons) > MAX_SKETCH_POLYGONS:
        raise ValueError(f"polygons must be a list of at most {MAX_SKETCH_POLYGONS} items")
    if not isinstance(raw_constraints, list) or len(raw_constraints) > MAX_SKETCH_CONSTRAINTS:
        raise ValueError(f"constraints must be a list of at most {MAX_SKETCH_CONSTRAINTS} items")

    # 1. Validate points & allocate scalar coordinate slots
    pt_map: dict[str, dict[str, Any]] = {}
    pt_order: list[str] = []
    slot_names: list[str] = []
    slot_hints: list[float] = []
    pt_slots: dict[str, tuple[int, int]] = {}
    fixed_slots: list[tuple[int, Fraction, str]] = []
    n_vars_raw = 0

    for item in raw_points:
        if not isinstance(item, dict):
            raise ValueError("Each point must be an object")
        pid = _validate_ident(item.get("id"), "point")
        if pid in pt_map:
            raise ValueError(f"Duplicate point id {pid!r}")
        x_val = eval_arith_expr(item.get("x", "0"), params, pq)
        y_val = eval_arith_expr(item.get("y", "0"), params, pq)
        fixed = bool(item.get("fixed", False))
        fixed_x = fixed or bool(item.get("fixed_x", False))
        fixed_y = fixed or bool(item.get("fixed_y", False))
        sx = len(slot_names)
        slot_names.append(f"{pid}.x")
        slot_hints.append(float(x_val))
        sy = len(slot_names)
        slot_names.append(f"{pid}.y")
        slot_hints.append(float(y_val))
        pt_slots[pid] = (sx, sy)
        if fixed_x:
            fixed_slots.append((sx, x_val, f"fixed {pid}.x"))
        else:
            n_vars_raw += 1
        if fixed_y:
            fixed_slots.append((sy, y_val, f"fixed {pid}.y"))
        else:
            n_vars_raw += 1
        pt_map[pid] = {
            "id": pid,
            "x_init": x_val,
            "y_init": y_val,
            "fixed": fixed,
            "fixed_x": fixed_x,
            "fixed_y": fixed_y,
        }
        pt_order.append(pid)

    # 2. Validate lines
    line_map: dict[str, tuple[str, str]] = {}
    for item in raw_lines:
        if not isinstance(item, dict):
            raise ValueError("Each line must be an object")
        lid = _validate_ident(item.get("id"), "line")
        if lid in line_map:
            raise ValueError(f"Duplicate line id {lid!r}")
        p1 = _validate_ident(item.get("p1"), "line.p1")
        p2 = _validate_ident(item.get("p2"), "line.p2")
        if p1 not in pt_map or p2 not in pt_map:
            raise ValueError(f"Line {lid!r} references unknown point")
        if p1 == p2:
            raise ValueError(f"Line {lid!r} must connect two distinct points")
        line_map[lid] = (p1, p2)

    # 3. Validate circles & allocate radius slots
    circle_map: dict[str, dict[str, Any]] = {}
    circle_order: list[str] = []
    circle_r_slot: dict[str, int] = {}
    for item in raw_circles:
        if not isinstance(item, dict):
            raise ValueError("Each circle must be an object")
        cid = _validate_ident(item.get("id"), "circle")
        if cid in circle_map:
            raise ValueError(f"Duplicate circle id {cid!r}")
        center = _validate_ident(item.get("center"), "circle.center")
        if center not in pt_map:
            raise ValueError(f"Circle {cid!r} references unknown center point {center!r}")
        r_init = eval_arith_expr(item.get("r", "1"), params, pq)
        if r_init <= 0:
            raise ValueError(f"Circle {cid!r} initial radius must be strictly positive")
        fixed_r = bool(item.get("fixed_r", True))
        role = str(item.get("role", "cut"))
        if role not in ("cut", "extrude", "boss", "construction"):
            raise ValueError(f"Circle {cid!r} has unsupported role {role!r}")
        sr = len(slot_names)
        slot_names.append(f"{cid}.r")
        slot_hints.append(float(r_init))
        circle_r_slot[cid] = sr
        if fixed_r:
            fixed_slots.append((sr, r_init, f"fixed {cid}.r"))
        else:
            n_vars_raw += 1
        circle_map[cid] = {
            "id": cid,
            "center": center,
            "r_init": r_init,
            "fixed_r": fixed_r,
            "role": role,
        }
        circle_order.append(cid)

    # 4. Validate polygons
    polygons_norm: list[dict[str, Any]] = []
    for item in raw_polygons:
        if not isinstance(item, dict):
            raise ValueError("Each polygon must be an object")
        poly_id = _validate_ident(item.get("id", f"poly{len(polygons_norm)}"), "polygon")
        verts = item.get("vertices", [])
        if not isinstance(verts, list) or len(verts) < 3 or len(verts) > MAX_SKETCH_POINTS:
            raise ValueError(f"Polygon {poly_id!r} requires 3..{MAX_SKETCH_POINTS} vertex ids")
        v_ids = [_validate_ident(v, "polygon vertex") for v in verts]
        for vid in v_ids:
            if vid not in pt_map:
                raise ValueError(f"Polygon {poly_id!r} references unknown point {vid!r}")
        role = str(item.get("role", "extrude"))
        if role not in ("extrude", "cut", "construction"):
            raise ValueError(f"Polygon {poly_id!r} has unsupported role {role!r}")
        polygons_norm.append({"id": poly_id, "vertices": v_ids, "role": role})

    # 5. Linear elimination pass (union-find) & structural DOF accounting
    uf = _SlotUnionFind(len(slot_names))
    for s_idx, f_val, lbl in fixed_slots:
        uf.bind_const(s_idx, f_val, lbl)

    n_eqs_raw = 0
    n_ineqs_raw = 0
    param_check_err: str | None = None
    deferred_eqs: list[dict[str, Any]] = []
    deferred_ineqs: list[dict[str, Any]] = []

    def _resolve_line_pts(c: dict[str, Any], key_line: str, kp1: str, kp2: str) -> tuple[str, str]:
        if key_line in c and c[key_line] is not None:
            lid = _validate_ident(c[key_line], key_line)
            if lid not in line_map:
                raise ValueError(f"Constraint references unknown line {lid!r}")
            return line_map[lid]
        a = _validate_ident(c.get(kp1), kp1)
        b = _validate_ident(c.get(kp2), kp2)
        if a not in pt_map or b not in pt_map:
            raise ValueError("Constraint references unknown point")
        return a, b

    for c_idx, c in enumerate(raw_constraints):
        if not isinstance(c, dict):
            raise ValueError(f"Constraint #{c_idx} must be an object")
        ctype = str(c.get("type", "")).strip().lower()

        if ctype == "fixed_x":
            pid = _validate_ident(c.get("point"), "fixed_x.point")
            if pid not in pt_map:
                raise ValueError(f"Unknown point {pid!r} in fixed_x")
            val = eval_arith_expr(c.get("value"), params, pq)
            uf.bind_const(pt_slots[pid][0], val, f"fixed_x({pid})")
            n_eqs_raw += 1
        elif ctype == "fixed_y":
            pid = _validate_ident(c.get("point"), "fixed_y.point")
            if pid not in pt_map:
                raise ValueError(f"Unknown point {pid!r} in fixed_y")
            val = eval_arith_expr(c.get("value"), params, pq)
            uf.bind_const(pt_slots[pid][1], val, f"fixed_y({pid})")
            n_eqs_raw += 1
        elif ctype == "coincident":
            p1 = _validate_ident(c.get("p1"), "coincident.p1")
            p2 = _validate_ident(c.get("p2"), "coincident.p2")
            if p1 not in pt_map or p2 not in pt_map:
                raise ValueError("Unknown point in coincident constraint")
            uf.union(pt_slots[p1][0], pt_slots[p2][0], f"coincident({p1},{p2}).x")
            uf.union(pt_slots[p1][1], pt_slots[p2][1], f"coincident({p1},{p2}).y")
            n_eqs_raw += 2
        elif ctype == "horizontal":
            p1, p2 = _resolve_line_pts(c, "line", "p1", "p2")
            uf.union(pt_slots[p1][1], pt_slots[p2][1], f"horizontal({p1},{p2})")
            n_eqs_raw += 1
        elif ctype == "vertical":
            p1, p2 = _resolve_line_pts(c, "line", "p1", "p2")
            uf.union(pt_slots[p1][0], pt_slots[p2][0], f"vertical({p1},{p2})")
            n_eqs_raw += 1
        elif ctype == "radius":
            cid = _validate_ident(c.get("circle"), "radius.circle")
            if cid not in circle_map:
                raise ValueError(f"Unknown circle {cid!r} in radius constraint")
            val = eval_arith_expr(c.get("value"), params, pq)
            if val <= 0:
                param_check_err = f"Circle {cid} radius must be strictly positive (got {_fmt_frac(val)})"
            uf.bind_const(circle_r_slot[cid], val, f"radius({cid})")
            n_eqs_raw += 1
        elif ctype == "distance":
            p1, p2 = _resolve_line_pts(c, "line", "p1", "p2")
            val = eval_arith_expr(c.get("value"), params, pq)
            if val <= 0:
                param_check_err = f"Distance({p1},{p2}) must be strictly positive (got {_fmt_frac(val)})"
            deferred_eqs.append({"type": "distance", "p1": p1, "p2": p2, "d": val})
            n_eqs_raw += 1
        elif ctype == "perpendicular":
            a, b = _resolve_line_pts(c, "line1", "p1", "p2")
            d1, d2 = _resolve_line_pts(c, "line2", "p3", "p4")
            deferred_eqs.append({"type": "perpendicular", "a": a, "b": b, "c": d1, "d": d2})
            n_eqs_raw += 1
        elif ctype == "parallel":
            a, b = _resolve_line_pts(c, "line1", "p1", "p2")
            d1, d2 = _resolve_line_pts(c, "line2", "p3", "p4")
            deferred_eqs.append({"type": "parallel", "a": a, "b": b, "c": d1, "d": d2})
            n_eqs_raw += 1
        elif ctype == "point_on_line":
            pid = _validate_ident(c.get("point"), "point_on_line.point")
            if pid not in pt_map:
                raise ValueError(f"Unknown point {pid!r} in point_on_line")
            a, b = _resolve_line_pts(c, "line", "p1", "p2")
            deferred_eqs.append({"type": "point_on_line", "pt": pid, "a": a, "b": b})
            n_eqs_raw += 1
        elif ctype == "point_on_circle":
            pid = _validate_ident(c.get("point"), "point_on_circle.point")
            cid = _validate_ident(c.get("circle"), "point_on_circle.circle")
            if pid not in pt_map or cid not in circle_map:
                raise ValueError("Unknown point/circle in point_on_circle")
            deferred_eqs.append({"type": "point_on_circle", "pt": pid, "circle": cid})
            n_eqs_raw += 1
        elif ctype == "tangent":
            cid = _validate_ident(c.get("circle"), "tangent.circle")
            if cid not in circle_map:
                raise ValueError(f"Unknown circle {cid!r} in tangent constraint")
            target = _validate_ident(c.get("target"), "tangent.target")
            tkind = str(c.get("target_kind") or "").strip().lower()
            if not tkind:
                tkind = "circle" if target in circle_map else "line"
            if tkind == "circle":
                if target not in circle_map:
                    raise ValueError(f"Unknown target circle {target!r} in tangent constraint")
                mode = str(c.get("mode", "external")).strip().lower()
                if mode not in ("external", "internal"):
                    raise ValueError(f"Invalid tangent mode {mode!r}")
                deferred_eqs.append(
                    {"type": "tangent_cc", "c1": cid, "c2": target, "internal": mode == "internal"}
                )
            elif tkind == "line":
                if target not in line_map:
                    raise ValueError(f"Unknown target line {target!r} in tangent constraint")
                a, b = line_map[target]
                deferred_eqs.append({"type": "tangent_cl", "circle": cid, "a": a, "b": b})
            else:
                raise ValueError(f"Unsupported tangent target_kind {tkind!r}")
            n_eqs_raw += 1
        elif ctype in ("x_gt", "x_lt", "y_gt", "y_lt"):
            pid = _validate_ident(c.get("point"), f"{ctype}.point")
            if pid not in pt_map:
                raise ValueError(f"Unknown point {pid!r} in {ctype}")
            if "other" in c and c["other"] is not None:
                oid = _validate_ident(c["other"], f"{ctype}.other")
                if oid not in pt_map:
                    raise ValueError(f"Unknown other point {oid!r} in {ctype}")
                deferred_ineqs.append({"type": ctype, "point": pid, "other": oid})
            else:
                val = eval_arith_expr(c.get("value", "0"), params, pq)
                deferred_ineqs.append({"type": ctype, "point": pid, "value": val})
            n_ineqs_raw += 1
        elif ctype in ("left_of", "right_of"):
            pid = _validate_ident(c.get("point"), f"{ctype}.point")
            if pid not in pt_map:
                raise ValueError(f"Unknown point {pid!r} in {ctype}")
            a, b = _resolve_line_pts(c, "line", "p1", "p2")
            deferred_ineqs.append({"type": ctype, "a": a, "b": b, "pt": pid})
            n_ineqs_raw += 1
        elif ctype == "r_gt":
            cid = _validate_ident(c.get("circle"), "r_gt.circle")
            if cid not in circle_map:
                raise ValueError(f"Unknown circle {cid!r} in r_gt")
            val = eval_arith_expr(c.get("value", "0"), params, pq)
            deferred_ineqs.append({"type": "r_gt", "circle": cid, "value": val})
            n_ineqs_raw += 1
        elif ctype == "param_gt":
            val = eval_arith_expr(c.get("value"), params, pq)
            if not (p_val > val):
                param_check_err = f"Parameter {param_name} = {_fmt_frac(p_val)} must be strictly > {_fmt_frac(val)}"
            n_ineqs_raw += 1
        elif ctype == "param_lt":
            val = eval_arith_expr(c.get("value"), params, pq)
            if not (p_val < val):
                param_check_err = f"Parameter {param_name} = {_fmt_frac(p_val)} must be strictly < {_fmt_frac(val)}"
            n_ineqs_raw += 1
        else:
            raise ValueError(f"Unsupported sketch constraint type {ctype!r}")

    # Assign active solver variable indices to un-bound union-find representatives
    rep_to_var: dict[int, int] = {}
    var_names: list[str] = []
    var_hints: list[float] = []
    for s_idx in range(len(slot_names)):
        rep = uf.find(s_idx)
        if rep not in uf.const and rep not in rep_to_var:
            rep_to_var[rep] = len(var_names)
            var_names.append(slot_names[rep])
            var_hints.append(slot_hints[rep])

    n_vars_reduced = len(var_names)
    dof_structural = n_vars_raw - n_eqs_raw

    if param_check_err is not None:
        return {
            "valid": False,
            "error": param_check_err,
            "p_exact": _fmt_frac(p_val),
            "p_float": float(p_val),
            "dof": {
                "n_vars_raw": n_vars_raw,
                "n_vars_reduced": n_vars_reduced,
                "n_eqs_raw": n_eqs_raw,
                "n_ineqs": n_ineqs_raw,
                "dof": dof_structural,
                "status": "parameter_invalid",
            },
            "rur_certified": False,
        }

    if n_vars_reduced > pq.FLINT_SOLVE_MAX_VARS:
        return {
            "valid": False,
            "error": (
                f"Sketch has {n_vars_reduced} free reduced variables "
                f"(max {pq.FLINT_SOLVE_MAX_VARS}); fix more coordinates or add linear constraints"
            ),
            "p_exact": _fmt_frac(p_val),
            "p_float": float(p_val),
            "dof": {
                "n_vars_raw": n_vars_raw,
                "n_vars_reduced": n_vars_reduced,
                "n_eqs_raw": n_eqs_raw,
                "n_ineqs": n_ineqs_raw,
                "dof": dof_structural,
                "status": "underconstrained",
            },
            "rur_certified": False,
        }

    def _slot_poly(s_idx: int) -> Any:
        rep = uf.find(s_idx)
        if rep in uf.const:
            return pq.poly_const(uf.const[rep])
        return pq.poly_var(rep_to_var[rep])

    def _pt_poly(pid: str) -> tuple[Any, Any]:
        sx, sy = pt_slots[pid]
        return _slot_poly(sx), _slot_poly(sy)

    # Lower all deferred constraints into exact PolyExpr equations & inequalities
    poly_eqs: list[Any] = []
    poly_ineqs: list[tuple[Any, int]] = []
    const_eq_violated: str | None = None
    const_ineq_violated: str | None = None

    def _push_eq(expr: Any, label: str) -> None:
        nonlocal const_eq_violated
        if not expr.terms:
            return  # Identically 0 = 0 (redundant / satisfied)
        if all(not t.exps for t in expr.terms):
            val = sum((t.coeff for t in expr.terms), Fraction(0))
            if val != 0:
                const_eq_violated = f"Constraint {label} is unsatisfiable (constant residual {_fmt_frac(val)})"
            return
        poly_eqs.append(expr)

    def _push_ineq(expr: Any, kind: int, label: str) -> None:
        nonlocal const_ineq_violated
        if all(not t.exps for t in expr.terms):
            val = sum((t.coeff for t in expr.terms), Fraction(0))
            ok = (val > 0) if kind == pq.INEQ_GT else ((val >= 0) if kind == pq.INEQ_GE else (val != 0))
            if not ok:
                const_ineq_violated = f"Guard {label} violated (constant value {_fmt_frac(val)})"
            return
        poly_ineqs.append((expr, kind))

    for eq in deferred_eqs:
        t = eq["type"]
        if t == "distance":
            x1, y1 = _pt_poly(eq["p1"])
            x2, y2 = _pt_poly(eq["p2"])
            d = eq["d"]
            _push_eq(pq.dist_sq_2d(x1, y1, x2, y2) - pq.poly_const(d * d), f"distance({eq['p1']},{eq['p2']})")
        elif t == "perpendicular":
            xa, ya = _pt_poly(eq["a"])
            xb, yb = _pt_poly(eq["b"])
            xc, yc = _pt_poly(eq["c"])
            xd, yd = _pt_poly(eq["d"])
            dot = (xb - xa) * (xd - xc) + (yb - ya) * (yd - yc)
            _push_eq(dot, "perpendicular")
        elif t == "parallel":
            xa, ya = _pt_poly(eq["a"])
            xb, yb = _pt_poly(eq["b"])
            xc, yc = _pt_poly(eq["c"])
            xd, yd = _pt_poly(eq["d"])
            cross = (xb - xa) * (yd - yc) - (yb - ya) * (xd - xc)
            _push_eq(cross, "parallel")
        elif t == "point_on_line":
            xp, yp = _pt_poly(eq["pt"])
            xa, ya = _pt_poly(eq["a"])
            xb, yb = _pt_poly(eq["b"])
            cross = (xb - xa) * (yp - ya) - (yb - ya) * (xp - xa)
            _push_eq(cross, f"point_on_line({eq['pt']})")
        elif t == "point_on_circle":
            xp, yp = _pt_poly(eq["pt"])
            cid = eq["circle"]
            cx, cy = _pt_poly(circle_map[cid]["center"])
            r = _slot_poly(circle_r_slot[cid])
            _push_eq(pq.dist_sq_2d(xp, yp, cx, cy) - (r * r), f"point_on_circle({eq['pt']},{cid})")
        elif t == "tangent_cc":
            c1, c2 = eq["c1"], eq["c2"]
            x1, y1 = _pt_poly(circle_map[c1]["center"])
            r1 = _slot_poly(circle_r_slot[c1])
            x2, y2 = _pt_poly(circle_map[c2]["center"])
            r2 = _slot_poly(circle_r_slot[c2])
            if eq["internal"]:
                t_poly = pq.poly_sub(pq.dist_sq_2d(x1, y1, x2, y2), pq.poly_sq(pq.poly_sub(r1, r2)))
            else:
                t_poly = pq.tangent_circle_circle_eq(x1, y1, r1, x2, y2, r2)
            _push_eq(t_poly, f"tangent({c1},{c2})")
        elif t == "tangent_cl":
            cid = eq["circle"]
            cx, cy = _pt_poly(circle_map[cid]["center"])
            r = _slot_poly(circle_r_slot[cid])
            xa, ya = _pt_poly(eq["a"])
            xb, yb = _pt_poly(eq["b"])
            dx, dy = xb - xa, yb - ya
            cross = dx * (cy - ya) - dy * (cx - xa)
            _push_eq((cross * cross) - (r * r) * (dx * dx + dy * dy), f"tangent({cid},line)")

    # Implicit positive radius guard for any non-fixed circle radius
    for cid in circle_order:
        sr = circle_r_slot[cid]
        if uf.find(sr) not in uf.const:
            _push_ineq(_slot_poly(sr), pq.INEQ_GT, f"{cid}.r > 0")

    for iq in deferred_ineqs:
        t = iq["type"]
        if t in ("x_gt", "x_lt", "y_gt", "y_lt"):
            px, py = _pt_poly(iq["point"])
            coord = px if t.startswith("x_") else py
            if "other" in iq:
                ox, oy = _pt_poly(iq["other"])
                rhs = ox if t.startswith("x_") else oy
            else:
                rhs = pq.poly_const(iq["value"])
            expr = (coord - rhs) if t.endswith("_gt") else (rhs - coord)
            _push_ineq(expr, pq.INEQ_GT, f"{t}({iq['point']})")
        elif t in ("left_of", "right_of"):
            xa, ya = _pt_poly(iq["a"])
            xb, yb = _pt_poly(iq["b"])
            xp, yp = _pt_poly(iq["pt"])
            orient = (xb - xa) * (yp - ya) - (yb - ya) * (xp - xa)
            expr = orient if t == "left_of" else (-orient)
            _push_ineq(expr, pq.INEQ_GT, f"{t}({iq['pt']})")
        elif t == "r_gt":
            r = _slot_poly(circle_r_slot[iq["circle"]])
            _push_ineq(r - pq.poly_const(iq["value"]), pq.INEQ_GT, f"r_gt({iq['circle']})")

    dof_info: dict[str, Any] = {
        "n_vars_raw": n_vars_raw,
        "n_vars_reduced": n_vars_reduced,
        "n_eqs_raw": n_eqs_raw,
        "n_eqs_reduced": len(poly_eqs),
        "n_ineqs": len(poly_ineqs),
        "dof": dof_structural,
        "reduced_dof": n_vars_reduced - len(poly_eqs),
        "status": "well_constrained",
    }

    if const_eq_violated or const_ineq_violated:
        dof_info["status"] = "inconsistent"
        return {
            "valid": False,
            "error": const_eq_violated or const_ineq_violated,
            "p_exact": _fmt_frac(p_val),
            "p_float": float(p_val),
            "dof": dof_info,
            "rur_certified": False,
        }

    if n_vars_reduced > 0 and len(poly_eqs) < n_vars_reduced:
        rem = n_vars_reduced - len(poly_eqs)
        dof_info["status"] = "underconstrained"
        return {
            "valid": False,
            "error": (
                f"Underconstrained sketch (remaining DOF = +{rem}: "
                f"{n_vars_reduced} free unknowns vs {len(poly_eqs)} equations). "
                "Add distance, tangent, horizontal/vertical, or fixed constraints."
            ),
            "p_exact": _fmt_frac(p_val),
            "p_float": float(p_val),
            "dof": dof_info,
            "rur_certified": False,
        }

    # 6. Solve reduced polynomial system in AlgPool (using FLINT RUR when n_vars_reduced > 0)
    with pq.AlgPool() as pool:
        solver_engine = "exact_rational"
        rur_certified = True
        d5_splitting = False
        field_deg = 1
        field_badge = "Q"
        minpoly_str = "z"
        n_roots = 1
        selected_root_idx = 0
        all_root_previews: list[list[float]] = []

        var_alg_vals: list[Any] = []
        var_approx_vals: list[float] = []
        var_exact_strs: list[str] = []
        constraints_solve_checked = False

        if n_vars_reduced > 0:
            solver_engine = "flint_solve"
            # Optional exact constraints_solve (the_point_2d) cross-check when reduced system
            # is a single free 2D point (x, y) constrained by circles/lines/halfspaces.
            free_pts = [
                pid for pid in pt_order
                if uf.find(pt_slots[pid][0]) not in uf.const and uf.find(pt_slots[pid][1]) not in uf.const
            ]
            if n_vars_reduced == 2 and len(free_pts) == 1:
                fp = free_pts[0]
                c2d_list: list[Any] = []
                can_c2d = True
                for eq in deferred_eqs:
                    if eq["type"] == "distance":
                        p1, p2, dv = eq["p1"], eq["p2"], eq["d"]
                        other = p2 if p1 == fp else (p1 if p2 == fp else None)
                        if other is None:
                            can_c2d = False
                            break
                        ox = uf.const.get(uf.find(pt_slots[other][0]))
                        oy = uf.const.get(uf.find(pt_slots[other][1]))
                        if ox is None or oy is None:
                            can_c2d = False
                            break
                        c2d_list.append(pq.circle_eq(ox, oy, r=dv))
                    elif eq["type"] == "point_on_line" and eq["pt"] == fp:
                        ax = uf.const.get(uf.find(pt_slots[eq["a"]][0]))
                        ay = uf.const.get(uf.find(pt_slots[eq["a"]][1]))
                        bx = uf.const.get(uf.find(pt_slots[eq["b"]][0]))
                        by = uf.const.get(uf.find(pt_slots[eq["b"]][1]))
                        if None in (ax, ay, bx, by):
                            can_c2d = False
                            break
                        # (by - ay)*x + (ax - bx)*y + (bx*ay - ax*by) = 0
                        c2d_list.append(pq.line_eq(by - ay, ax - bx, bx * ay - ax * by))
                    else:
                        can_c2d = False
                        break
                if can_c2d and c2d_list:
                    for iq in deferred_ineqs:
                        it = iq["type"]
                        if it == "y_gt" and iq.get("point") == fp and "value" in iq:
                            c2d_list.append(pq.halfspace_gt(0, 1, -iq["value"]))
                        elif it == "y_lt" and iq.get("point") == fp and "value" in iq:
                            c2d_list.append(pq.halfspace_lt(0, 1, -iq["value"]))
                        elif it == "x_gt" and iq.get("point") == fp and "value" in iq:
                            c2d_list.append(pq.halfspace_gt(1, 0, -iq["value"]))
                        elif it == "x_lt" and iq.get("point") == fp and "value" in iq:
                            c2d_list.append(pq.halfspace_lt(1, 0, -iq["value"]))
                        else:
                            can_c2d = False
                            break
                if can_c2d and len(c2d_list) >= 2:
                    try:
                        _pt_c2d = pq.the_point_2d(c2d_list)
                        constraints_solve_checked = True
                    except Exception:
                        constraints_solve_checked = False
            sys_obj = pq.PolySystem(nvars=n_vars_reduced, eqs=poly_eqs, ineqs=poly_ineqs)
            try:
                res, imported = pool.solve_system(sys_obj)
            except pq.PositiveDimError as exc:
                dof_info["status"] = "underconstrained"
                return {
                    "valid": False,
                    "error": f"Positive-dimensional / underconstrained sketch: {exc}",
                    "p_exact": _fmt_frac(p_val),
                    "p_float": float(p_val),
                    "dof": dof_info,
                    "rur_certified": False,
                }
            except pq.DegreeExceededError as exc:
                dof_info["status"] = "degree_exceeded"
                return {
                    "valid": False,
                    "error": f"Algebraic degree limit exceeded (max deg 16): {exc}",
                    "p_exact": _fmt_frac(p_val),
                    "p_float": float(p_val),
                    "dof": dof_info,
                    "rur_certified": False,
                }
            except Exception as exc:
                dof_info["status"] = "solver_error"
                return {
                    "valid": False,
                    "error": f"Exact algebraic solver error: {exc}",
                    "p_exact": _fmt_frac(p_val),
                    "p_float": float(p_val),
                    "dof": dof_info,
                    "rur_certified": False,
                }

            n_roots = len(res.roots)
            all_root_previews = [list(rt.approx_vals) for rt in res.roots]
            if n_roots == 0:
                dof_info["status"] = "inconsistent"
                return {
                    "valid": False,
                    "error": "No real solution satisfies all sketch constraints and branch guards.",
                    "p_exact": _fmt_frac(p_val),
                    "p_float": float(p_val),
                    "dof": dof_info,
                    "rur_certified": False,
                    "n_roots": 0,
                }
            if n_roots > 1:
                if branch_mode == "nearest":
                    best_idx = 0
                    best_dist = float("inf")
                    for idx_r, rt in enumerate(res.roots):
                        dist2 = sum(
                            (rt.approx_vals[j] - var_hints[j]) ** 2
                            for j in range(n_vars_reduced)
                        )
                        if dist2 < best_dist:
                            best_dist = dist2
                            best_idx = idx_r
                    selected_root_idx = best_idx
                else:
                    dof_info["status"] = "ambiguous"
                    return {
                        "valid": False,
                        "error": (
                            f"Ambiguous sketch: {n_roots} real algebraic solutions exist. "
                            "Add a branch guard (e.g. y > 0, x > 0, left_of, or r > 0) for a unique certified root."
                        ),
                        "p_exact": _fmt_frac(p_val),
                        "p_float": float(p_val),
                        "dof": dof_info,
                        "rur_certified": False,
                        "n_roots": n_roots,
                        "candidate_roots": all_root_previews,
                    }

            chosen_root = res.roots[selected_root_idx]
            var_alg_vals = list(imported[selected_root_idx])
            var_approx_vals = list(chosen_root.approx_vals)
            rur_certified = bool(chosen_root.rur_certified)
            field_deg = int(chosen_root.field.deg)
            minpoly_str = str(chosen_root.field.minpoly_str)
            d5_splitting = field_deg > 1
            field_badge = "Q" if field_deg == 1 else f"Q(theta) [deg {field_deg}]"
            for v_idx in range(n_vars_reduced):
                row = chosen_root.coords[v_idx]
                if field_deg == 1:
                    var_exact_strs.append(_fmt_frac(row[0]))
                else:
                    var_exact_strs.append(f"{var_approx_vals[v_idx]:.6f} (deg {field_deg})")

        if dof_structural < 0:
            dof_info["status"] = "consistent_overconstrained"
        else:
            dof_info["status"] = "well_constrained"

        def _slot_alg(s_idx: int) -> Any:
            rep = uf.find(s_idx)
            if rep in uf.const:
                return pool.rat(uf.const[rep])
            return var_alg_vals[rep_to_var[rep]]

        def _slot_display(s_idx: int) -> tuple[float, str]:
            rep = uf.find(s_idx)
            if rep in uf.const:
                fv = uf.const[rep]
                return float(fv), _fmt_frac(fv)
            vi = rep_to_var[rep]
            return var_approx_vals[vi], var_exact_strs[vi]

        # Collect solved 2D geometry for canvas snapback
        solved_points: dict[str, dict[str, Any]] = {}
        for pid in pt_order:
            sx, sy = pt_slots[pid]
            xf, xs = _slot_display(sx)
            yf, ys = _slot_display(sy)
            solved_points[pid] = {
                "id": pid,
                "x": xf,
                "y": yf,
                "x_exact": xs,
                "y_exact": ys,
                "fixed": pt_map[pid]["fixed"],
            }

        solved_circles: dict[str, dict[str, Any]] = {}
        for cid in circle_order:
            sr = circle_r_slot[cid]
            rf, rs = _slot_display(sr)
            c_pt = solved_points[circle_map[cid]["center"]]
            solved_circles[cid] = {
                "id": cid,
                "center": circle_map[cid]["center"],
                "cx": c_pt["x"],
                "cy": c_pt["y"],
                "r": rf,
                "r_exact": rs,
                "role": circle_map[cid]["role"],
            }

        if not build_solid:
            return {
                "valid": True,
                "p_exact": _fmt_frac(p_val),
                "p_float": float(p_val),
                "dof": dof_info,
                "solver_engine": solver_engine,
                "rur_certified": rur_certified,
                "d5_splitting": d5_splitting,
                "field_degree": field_deg,
                "field_badge": field_badge,
                "minpoly": minpoly_str,
                "n_roots": n_roots,
                "solved_points": solved_points,
                "solved_circles": solved_circles,
                "solve_ms": round((time.perf_counter() - t0) * 1000.0, 2),
            }

        # 7. Extrude 2D solved sketch into watertight 3D exact B-Rep solid
        extrude_cfg = sketch.get("extrude") or {}
        if not isinstance(extrude_cfg, dict):
            raise ValueError("extrude must be an object")
        z0 = eval_arith_expr(extrude_cfg.get("z0", "0"), params, pq)
        z1 = eval_arith_expr(extrude_cfg.get("z1", "8"), params, pq)
        if z1 <= z0:
            raise ValueError(f"Extrusion requires z1 > z0 (got z0={_fmt_frac(z0)}, z1={_fmt_frac(z1)})")

        pos_solids: list[Any] = []
        cut_solids: list[Any] = []
        owned: list[Any] = []
        try:
            for poly_spec in polygons_norm:
                role = poly_spec["role"]
                if role == "construction":
                    continue
                alg_verts = [
                    (_slot_alg(pt_slots[vid][0]), _slot_alg(pt_slots[vid][1]))
                    for vid in poly_spec["vertices"]
                ]
                ccw_verts = _ensure_ccw_alg_pts(alg_verts)
                pz0 = pool.rat(z0 - 1) if role == "cut" else pool.rat(z0)
                pz1 = pool.rat(z1 + 1) if role == "cut" else pool.rat(z1)
                sol = pool.make_extrude_poly_z(ccw_verts, pz0, pz1)
                owned.append(sol)
                if role == "cut":
                    cut_solids.append(sol)
                else:
                    pos_solids.append(sol)

            for cid in circle_order:
                cinfo = circle_map[cid]
                role = cinfo["role"]
                if role == "construction":
                    continue
                cx_a = _slot_alg(pt_slots[cinfo["center"]][0])
                cy_a = _slot_alg(pt_slots[cinfo["center"]][1])
                r_a = _slot_alg(circle_r_slot[cid])
                if r_a.sgn() <= 0:
                    raise ValueError(f"Solved circle {cid} radius must be > 0")
                if role == "cut":
                    sol = pool.make_cyl_z(cx_a, cy_a, r_a, pool.rat(z0 - 1), pool.rat(z1 + 1))
                    owned.append(sol)
                    cut_solids.append(sol)
                else:
                    sol = pool.make_cyl_z(cx_a, cy_a, r_a, pool.rat(z0), pool.rat(z1))
                    owned.append(sol)
                    pos_solids.append(sol)

            if not pos_solids:
                raise ValueError(
                    "Sketch has no extrudable solid profile (add a polygon or extrude circle)"
                )

            acc = pos_solids[0]
            for s in pos_solids[1:]:
                nxt = acc.union(s)
                owned.append(nxt)
                acc = nxt
            for c_sol in cut_solids:
                nxt = acc.cut(c_sol)
                owned.append(nxt)
                acc = nxt

            # Clone final solid out before closing intermediates
            final_solid = acc.clone()
        finally:
            for s in owned:
                try:
                    s.close()
                except Exception:
                    pass

        return {
            "valid": True,
            "solid": final_solid,
            "p_exact": _fmt_frac(p_val),
            "p_float": float(p_val),
            "dof": dof_info,
            "solver_engine": solver_engine,
            "constraints_solve_checked": constraints_solve_checked,
            "rur_certified": rur_certified,
            "d5_splitting": d5_splitting,
            "field_degree": field_deg,
            "field_badge": field_badge,
            "minpoly": minpoly_str,
            "n_roots": n_roots,
            "solved_points": solved_points,
            "solved_circles": solved_circles,
            "build_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        }


def compute_sketch_valid_range(sketch: dict[str, Any], pq: Any) -> dict[str, Any] | None:
    """Compute certified 1D `#validRange` for a parametric 2D sketch when barriers are present."""
    dom = sketch.get("param_domain")
    barriers = sketch.get("param_barriers")
    if not (isinstance(dom, list) and len(dom) == 2):
        return None
    dom_lo = _parse_exact_rat(dom[0], pq)
    dom_hi = _parse_exact_rat(dom[1], pq)
    if dom_lo >= dom_hi:
        return None

    clean_barriers: list[list[int]] = []
    reasons: list[str] = list(sketch.get("param_barrier_reasons") or [])
    if isinstance(barriers, list):
        for b in barriers:
            if isinstance(b, list) and b and all(isinstance(c, int) and not isinstance(c, bool) for c in b):
                clean_barriers.append(list(b))

    # Also auto-extract linear barriers from param_gt / param_lt constraints
    for c in sketch.get("constraints", []):
        if not isinstance(c, dict):
            continue
        ct = str(c.get("type", "")).lower()
        if ct in ("param_gt", "param_lt"):
            try:
                v = _parse_exact_rat(c.get("value"), pq)
                poly = [-v.numerator, v.denominator]
                if poly not in clean_barriers:
                    clean_barriers.append(poly)
                    reasons.append(f"Sketch constraint {ct} {_fmt_frac(v)}")
            except Exception:
                pass

    if not clean_barriers:
        return None

    def _pred(sample_p: Fraction) -> bool:
        try:
            out = _solve_sketch_core(
                sketch,
                param_override=sample_p,
                branch_mode="strict",
                build_solid=False,
                pq=pq,
            )
            return bool(out.get("valid"))
        except Exception:
            return False

    vr = pq.valid_range_1d(clean_barriers, dom_lo, dom_hi, _pred)
    return _format_valid_range_dict("authored_sketch", dom_lo, dom_hi, clean_barriers, reasons, _pred, vr, pq)


def _format_valid_range_dict(
    model_id: str,
    dom_lo: Fraction,
    dom_hi: Fraction,
    barriers: list[list[int]],
    reasons: list[str],
    pred: Any,
    vr: Any,
    pq: Any,
) -> dict[str, Any]:
    intervals_out: list[dict[str, Any]] = [iv.to_dict() for iv in vr.intervals]

    root_meta_by_bracket: list[tuple[Any, bool]] = []
    seen_keys: set[tuple[str, str, str]] = set()
    for iv in vr.intervals:
        for rt, closed in ((iv.lo_root, iv.lo_closed), (iv.hi_root, iv.hi_closed)):
            if getattr(rt, "barrier_idx", None) is None:
                continue
            key = (_fmt_frac(rt.lo), _fmt_frac(rt.hi), rt.exact_str)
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
            matched = None
            matched_closed = None
            for rt, cl in root_meta_by_bracket:
                if not (rt.hi < fr.lo or fr.hi < rt.lo):
                    matched = rt
                    matched_closed = cl
                    break
            f_idx = 0
            for bi in range(len(barriers)):
                if fr.factor_mask & (1 << bi):
                    f_idx = bi
                    break
            reason = reasons[f_idx] if f_idx < len(reasons) else f"Barrier #{f_idx}"
            if matched is not None:
                val = matched.approx
                exact = matched.exact_str
                lo_b = _fmt_frac(matched.lo)
                hi_b = _fmt_frac(matched.hi)
                is_rat = bool(matched.is_rational)
                is_q = bool(matched.is_quad)
                val_at_pt = bool(pred(matched.lo)) if is_rat else bool(matched_closed)
            else:
                is_rat = bool(fr.is_rational)
                val = float(fr.lo) if is_rat else float(fr.approx)
                exact = _fmt_frac(fr.lo) if is_rat else str(fr.exact_str)
                lo_b = _fmt_frac(fr.lo)
                hi_b = _fmt_frac(fr.hi)
                is_q = bool(fr.is_quad)
                val_at_pt = bool(pred(fr.lo)) if is_rat else False
            bifurcations.append(
                {
                    "value": val,
                    "exact": exact,
                    "lo_bracket": lo_b,
                    "hi_bracket": hi_b,
                    "is_rational": is_rat,
                    "is_quad": is_q,
                    "reason": reason,
                    "valid_at_point": val_at_pt,
                }
            )
        in_dom_roots = [fr for fr in iso["roots"] if fr.lo > dom_lo and fr.hi < dom_hi]
        raw_samples: list[Fraction] = []
        if not in_dom_roots:
            raw_samples.append((dom_lo + dom_hi) / 2)
        else:
            raw_samples.append((dom_lo + in_dom_roots[0].lo) / 2)
            for i in range(len(in_dom_roots) - 1):
                raw_samples.append((in_dom_roots[i].hi + in_dom_roots[i + 1].lo) / 2)
            raw_samples.append((in_dom_roots[-1].hi + dom_hi) / 2)
        for sp in raw_samples:
            samples.append({"value": float(sp), "exact": _fmt_frac(sp), "valid": bool(pred(sp))})
    else:
        for iv in vr.intervals:
            mid = (iv.lo + iv.hi) / 2
            samples.append({"value": float(mid), "exact": _fmt_frac(mid), "valid": bool(pred(mid))})

    bifurcations.sort(key=lambda b: b["value"])
    return {
        "model_id": model_id,
        "domain": [float(dom_lo), float(dom_hi)],
        "formatted": str(vr.formatted),
        "flint_vr_used": bool(vr.flint_vr_used),
        "intervals": intervals_out,
        "bifurcations": bifurcations,
        "samples": samples,
    }


def solve_and_build_sketch(
    payload: dict[str, Any],
    *,
    segs: int = 16,
    include_valid_range: bool = True,
) -> dict[str, Any]:
    """Full `/api/author/sketch` handler returning mesh, invariants, DOF, RUR cert, and `#validRange`."""
    pq = _load_pq()
    sketch = _validate_sketch_schema(payload)
    branch_mode = str(payload.get("branch_mode", "strict")).strip().lower()
    if branch_mode not in ("strict", "nearest"):
        raise ValueError("branch_mode must be 'strict' or 'nearest'")
    param_override = payload.get("p")
    res = _solve_sketch_core(
        sketch,
        param_override=param_override,
        branch_mode=branch_mode,
        build_solid=True,
        pq=pq,
    )
    vr = compute_sketch_valid_range(sketch, pq) if include_valid_range else None
    if not res.get("valid"):
        if vr is not None:
            res["valid_range"] = vr
        return res

    solid = res.pop("solid")
    try:
        stats = solid.stats()
        mesh = solid.to_mesh(segs_per_quad=segs)
        solid_mp = solid.minpoly_str()
    finally:
        solid.close()

    minpoly = res.get("minpoly") or solid_mp or ""
    if minpoly == "z" and solid_mp and solid_mp != "z":
        minpoly = solid_mp
    fdeg = max(int(res.get("field_degree", 1)), int(stats.field.degree))
    field_badge = "Q" if fdeg == 1 else f"Q(theta) [deg {fdeg}]"
    res["meta"] = {
        "category": "sketch2d",
        "field_badge": field_badge,
        "field_degree": fdeg,
        "minpoly": minpoly,
        "rur_certified": bool(res.get("rur_certified", False)),
        "d5_splitting": bool(res.get("d5_splitting", fdeg > 1)),
        "extra_invariants": {
            "solver": res.get("solver_engine", "flint_solve"),
            "constraints_solve_checked": bool(res.get("constraints_solve_checked", False)),
            "dof": res["dof"]["dof"],
            "dof_status": res["dof"]["status"],
            "n_roots": res.get("n_roots", 1),
        },
    }
    res["stats"] = stats
    res["mesh_obj"] = mesh
    if vr is not None:
        res["valid_range"] = vr
    return res


def export_sketch_step(payload: dict[str, Any]) -> tuple[bytes, Any, str]:
    """Solve & extrude a 2D sketch and export certified watertight AP214 STEP bytes."""
    pq = _load_pq()
    sketch = _validate_sketch_schema(payload)
    branch_mode = str(payload.get("branch_mode", "strict")).strip().lower()
    if branch_mode not in ("strict", "nearest"):
        raise ValueError("branch_mode must be 'strict' or 'nearest'")
    param_override = payload.get("p")
    res = _solve_sketch_core(
        sketch,
        param_override=param_override,
        branch_mode=branch_mode,
        build_solid=True,
        pq=pq,
    )
    if not res.get("valid"):
        raise pq.ParameterInvalidError(
            str(res.get("error") or "Sketch is invalid"),
            p_exact=str(res.get("p_exact") or ""),
        )
    solid = res.pop("solid")
    try:
        step_bytes, report = solid.export_step_bytes()
    finally:
        solid.close()
    return bytes(step_bytes), report, str(res.get("p_exact") or "default")
