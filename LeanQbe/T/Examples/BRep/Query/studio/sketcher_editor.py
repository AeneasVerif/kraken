#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
"""Safe AST-Only Live CAD Evaluator & Unified Authoring Facade for CAD Studio v0.3.

Pure AST-walking whitelist interpreter with ZERO `eval`, ZERO `exec`, ZERO `compile`,
ZERO `import`, ZERO dunder/attribute-escape access, strict node/step/exponent/time
limits, live `#validRange` extraction, and 1-click AP214 STEP export.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
import math
import time
from typing import Any

from author_templates import (
    IDENT_RE,
    MAX_AST_NODES,
    MAX_COLLECTION_LEN,
    MAX_EVAL_SECONDS,
    MAX_EVAL_STEPS,
    MAX_INT_LITERAL,
    MAX_JSON_BYTES,
    MAX_LOOP_ITEMS,
    MAX_POW_EXP,
    MAX_RAT_BITS,
    MAX_SCRIPT_CHARS,
    MAX_SKETCH_CIRCLES,
    MAX_SKETCH_CONSTRAINTS,
    MAX_SKETCH_LINES,
    MAX_SKETCH_POINTS,
    MAX_SKETCH_POLYGONS,
    MAX_SOLIDS_CREATED,
    SCRIPT_TEMPLATES,
    SKETCH_TEMPLATES,
    _check_frac_bounds,
    _fmt_frac,
    _load_pq,
    _parse_exact_rat,
    eval_arith_expr,
    get_author_templates,
)
from sketch2d_engine import (
    _ensure_ccw_alg_pts,
    _format_valid_range_dict,
    _validate_ident,
    export_sketch_step,
    solve_and_build_sketch,
)


# ============================================================================
# 4. Strictly AST-Validated Declarative CAD / `pybrep_query` Evaluator
# ============================================================================


@dataclass
class AuthorDiagnostic:
    line: int
    col: int
    kind: str
    message: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "line": self.line,
            "col": self.col,
            "kind": self.kind,
            "message": self.message,
        }


class AuthorSecurityError(ValueError):
    """Fail-closed error raised when a script attempts forbidden syntax or escape."""

    def __init__(self, message: str, *, line: int = 1, col: int = 1) -> None:
        super().__init__(message)
        self.line = line
        self.col = col


class AuthorSyntaxError(ValueError):
    def __init__(self, message: str, *, line: int = 1, col: int = 1) -> None:
        super().__init__(message)
        self.line = line
        self.col = col


@dataclass
class ParamDecl:
    name: str
    default: Fraction
    lo: Fraction
    hi: Fraction
    step: float
    unit: str
    label: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "default": float(self.default),
            "default_exact": _fmt_frac(self.default),
            "lo": float(self.lo),
            "hi": float(self.hi),
            "step": self.step,
            "unit": self.unit,
            "label": self.label or self.name,
        }


# Whitelist of AST node classes permitted in declarative CAD scripts.
_ALLOWED_AST_NODES: tuple[type[ast.AST], ...] = (
    ast.Module,
    ast.Assign,
    ast.Expr,
    ast.For,
    ast.If,
    ast.Pass,
    ast.Name,
    ast.Load,
    ast.Store,
    ast.Constant,
    ast.Tuple,
    ast.List,
    ast.UnaryOp,
    ast.UAdd,
    ast.USub,
    ast.Not,
    ast.BinOp,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.Div,
    ast.Pow,
    ast.BoolOp,
    ast.And,
    ast.Or,
    ast.Compare,
    ast.Lt,
    ast.LtE,
    ast.Gt,
    ast.GtE,
    ast.Eq,
    ast.NotEq,
    ast.Subscript,
    ast.Attribute,
    ast.Call,
    ast.keyword,
)

# Forbidden identifier names even before environment lookup (defense in depth).
_FORBIDDEN_NAMES = frozenset(
    {
        "eval",
        "exec",
        "compile",
        "open",
        "__import__",
        "import",
        "getattr",
        "setattr",
        "delattr",
        "hasattr",
        "globals",
        "locals",
        "vars",
        "dir",
        "type",
        "object",
        "super",
        "breakpoint",
        "input",
        "print",
        "memoryview",
        "bytearray",
        "bytes",
        "os",
        "sys",
        "subprocess",
        "shutil",
        "pathlib",
        "ctypes",
        "builtins",
        "__builtins__",
    }
)


MAX_POLY_TERMS = 64
MAX_POLY_DEG = 16


def _poly_total_deg(p: Any) -> int:
    mx = 0
    for mon in p._monoms:
        d = 0
        for _, pw in mon:
            d += int(pw)
        if d > mx:
            mx = d
    return mx


def _check_poly_limits(val: Any, poly_cls: type, *, line: int = 1, col: int = 1) -> None:
    if not isinstance(val, poly_cls):
        return
    monoms = getattr(val, "_monoms", None)
    if monoms is None:
        return
    if len(monoms) > MAX_POLY_TERMS:
        raise AuthorSecurityError(
            f"PolyExpr term count ({len(monoms)}) exceeds sandbox limit ({MAX_POLY_TERMS})",
            line=line,
            col=col,
        )
    deg = _poly_total_deg(val)
    if deg > MAX_POLY_DEG:
        raise AuthorSecurityError(
            f"PolyExpr total degree ({deg}) exceeds sandbox limit ({MAX_POLY_DEG})",
            line=line,
            col=col,
        )
    for coeff in monoms.values():
        if isinstance(coeff, Fraction):
            _check_frac_bounds(coeff)


def _bounded_poly_mul(a: Any, b: Any, poly_cls: type, *, line: int = 1, col: int = 1) -> Any:
    _check_poly_limits(a, poly_cls, line=line, col=col)
    _check_poly_limits(b, poly_cls, line=line, col=col)
    if isinstance(a, poly_cls) and isinstance(b, poly_cls):
        if a._monoms and b._monoms:
            if _poly_total_deg(a) + _poly_total_deg(b) > MAX_POLY_DEG:
                raise AuthorSecurityError(
                    f"PolyExpr product degree exceeds sandbox limit ({MAX_POLY_DEG})",
                    line=line,
                    col=col,
                )
            if len(a._monoms) * len(b._monoms) > MAX_POLY_TERMS * 64:
                raise AuthorSecurityError(
                    "PolyExpr multiplication exceeds sandbox term budget",
                    line=line,
                    col=col,
                )
    res = a * b
    _check_poly_limits(res, poly_cls, line=line, col=col)
    return res


def _bounded_poly_pow(base: Any, pw: int, poly_cls: type, *, line: int = 1, col: int = 1) -> Any:
    _check_poly_limits(base, poly_cls, line=line, col=col)
    if pw == 0:
        return base * 0 + 1
    if pw == 1:
        return base
    if base._monoms and _poly_total_deg(base) * pw > MAX_POLY_DEG:
        raise AuthorSecurityError(
            f"PolyExpr power degree ({_poly_total_deg(base) * pw}) exceeds sandbox limit ({MAX_POLY_DEG})",
            line=line,
            col=col,
        )
    acc: Any = None
    cur = base
    e = pw
    while e > 0:
        if e & 1:
            acc = cur if acc is None else _bounded_poly_mul(acc, cur, poly_cls, line=line, col=col)
        e >>= 1
        if e > 0:
            cur = _bounded_poly_mul(cur, cur, poly_cls, line=line, col=col)
    assert acc is not None
    _check_poly_limits(acc, poly_cls, line=line, col=col)
    return acc


def validate_script_ast(source: str) -> ast.Module:
    """Strictly parse and AST-validate a declarative CAD script (fail-closed)."""
    if not isinstance(source, str):
        raise AuthorSyntaxError("Script source must be a string")
    if len(source) > MAX_SCRIPT_CHARS:
        raise AuthorSecurityError(f"Script exceeds maximum size ({MAX_SCRIPT_CHARS} characters)")
    if "\x00" in source:
        raise AuthorSecurityError("Null byte forbidden in script source")

    try:
        tree = ast.parse(source, filename="<studio_author>", mode="exec")
    except SyntaxError as exc:
        raise AuthorSyntaxError(
            f"Syntax error: {exc.msg}",
            line=int(exc.lineno or 1),
            col=int(exc.offset or 1),
        ) from exc
    except RecursionError as exc:
        raise AuthorSecurityError("Script exceeds maximum nesting/recursion depth") from exc

    node_count = 0
    try:
        nodes_iter = list(ast.walk(tree))
    except RecursionError as exc:
        raise AuthorSecurityError("Script exceeds maximum AST recursion depth") from exc
    for node in nodes_iter:
        node_count += 1
        if node_count > MAX_AST_NODES:
            raise AuthorSecurityError(
                f"Script exceeds AST node budget ({MAX_AST_NODES} nodes)",
                line=getattr(node, "lineno", 1),
                col=getattr(node, "col_offset", 0) + 1,
            )
        if not isinstance(node, _ALLOWED_AST_NODES):
            raise AuthorSecurityError(
                f"Disallowed Python construct {type(node).__name__!r} in declarative CAD sandbox",
                line=getattr(node, "lineno", 1),
                col=getattr(node, "col_offset", 0) + 1,
            )
        if isinstance(node, ast.Name):
            if node.id.startswith("_") or node.id in _FORBIDDEN_NAMES:
                raise AuthorSecurityError(
                    f"Forbidden identifier {node.id!r} in declarative CAD sandbox",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("_"):
                raise AuthorSecurityError(
                    f"Dunder/private attribute access '.{node.attr}' is forbidden",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )
        elif isinstance(node, ast.keyword):
            if node.arg is None or node.arg.startswith("_"):
                raise AuthorSecurityError(
                    "Keyword unpacking (**kwargs) and private keywords are forbidden",
                    line=getattr(node, "lineno", 1),
                    col=getattr(node, "col_offset", 0) + 1,
                )
        elif isinstance(node, ast.Call):
            for arg in node.args:
                if isinstance(arg, ast.Starred):
                    raise AuthorSecurityError(
                        "Starred argument unpacking (*args) is forbidden",
                        line=arg.lineno,
                        col=arg.col_offset + 1,
                    )
        elif isinstance(node, ast.Constant):
            val = node.value
            if val is None or isinstance(val, bool):
                continue
            if isinstance(val, int):
                if abs(val) > MAX_INT_LITERAL:
                    raise AuthorSecurityError(
                        "Integer literal exceeds sandbox bound",
                        line=node.lineno,
                        col=node.col_offset + 1,
                    )
            elif isinstance(val, float):
                if not math.isfinite(val):
                    raise AuthorSecurityError(
                        "Non-finite float literal forbidden",
                        line=node.lineno,
                        col=node.col_offset + 1,
                    )
            elif isinstance(val, str):
                if len(val) > 256:
                    raise AuthorSecurityError(
                        "String literal exceeds 256-character sandbox limit",
                        line=node.lineno,
                        col=node.col_offset + 1,
                    )
            else:
                raise AuthorSecurityError(
                    f"Disallowed constant type {type(val).__name__!r}",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )
        elif isinstance(node, ast.Assign):
            if len(node.targets) != 1:
                raise AuthorSecurityError(
                    "Chained assignment (a = b = ...) is disallowed",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )
            tgt = node.targets[0]
            if isinstance(tgt, ast.Name):
                pass
            elif isinstance(tgt, ast.Tuple) and all(isinstance(e, ast.Name) for e in tgt.elts):
                pass
            else:
                raise AuthorSecurityError(
                    "Assignment target must be a variable name or flat tuple of variable names",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )
        elif isinstance(node, ast.For):
            if node.orelse:
                raise AuthorSecurityError(
                    "for-else clauses are disallowed",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )
            tgt = node.target
            if not (
                isinstance(tgt, ast.Name)
                or (isinstance(tgt, ast.Tuple) and all(isinstance(e, ast.Name) for e in tgt.elts))
            ):
                raise AuthorSecurityError(
                    "for-loop target must be a variable name or tuple of names",
                    line=node.lineno,
                    col=node.col_offset + 1,
                )

    return tree


@dataclass
class _SafeEvalContext:
    pq: Any
    pool: Any
    param_overrides: dict[str, Fraction]
    params_only: bool = False
    deadline: float = 0.0
    steps: int = 0
    param_decls: list[ParamDecl] = field(default_factory=list)
    param_values: dict[str, Fraction] = field(default_factory=dict)
    declared_barriers: list[list[int]] = field(default_factory=list)
    declared_barrier_reasons: list[str] = field(default_factory=list)
    solve_roots: list[Any] = field(default_factory=list)
    owned_solids: list[Any] = field(default_factory=list)
    explicit_output: Any = None
    diagnostics: list[AuthorDiagnostic] = field(default_factory=list)


class _SafeCadRunner:
    """Tree-walking interpreter executing only validated declarative CAD ASTs."""

    def __init__(self, ctx: _SafeEvalContext) -> None:
        self.ctx = ctx
        self.pq = ctx.pq
        self.env: dict[str, Any] = {
            "INEQ_GT": self.pq.INEQ_GT,
            "INEQ_GE": self.pq.INEQ_GE,
            "INEQ_NE": self.pq.INEQ_NE,
        }
        self._allowed_methods: dict[type, frozenset[str]] = {
            self.pq.Workplane: frozenset(
                {
                    "workplane",
                    "center",
                    "pushPoints",
                    "box",
                    "cylinder",
                    "cone",
                    "sphere",
                    "polygon",
                    "rect",
                    "circle",
                    "extrude",
                    "countersink_hole",
                    "union",
                    "cut",
                    "intersect",
                    "translate",
                    "val",
                }
            ),
            self.pq.Solid: frozenset(
                {
                    "union",
                    "cut",
                    "intersect",
                    "translate",
                    "clone",
                    "contains_point",
                    "classify_point",
                }
            ),
            self.pq.AlgScalar: frozenset({"sqrt", "sgn", "to_double"}),
            list: frozenset({"append"}),
        }
        self._builtins: dict[str, Any] = {
            "param": self._fn_param,
            "barriers": self._fn_barriers,
            "require": self._fn_require,
            "fail": self._fn_fail,
            "rat": self._fn_rat,
            "abs": self._fn_abs,
            "min": self._fn_min,
            "max": self._fn_max,
            "sqrt": self._fn_sqrt,
            "range": self._fn_range,
            "Workplane": self._fn_workplane,
            "box3": self._fn_box3,
            "cyl_z": self._fn_cyl_z,
            "cone_z": self._fn_cone_z,
            "sphere": self._fn_sphere,
            "extrude_poly_z": self._fn_extrude_poly_z,
            "make_cyl_at": self._fn_make_cyl_at,
            "make_cone_at": self._fn_make_cone_at,
            "make_countersink_at": self._fn_make_countersink_at,
            "union": self._fn_union,
            "cut": self._fn_cut,
            "diff": self._fn_cut,
            "intersect": self._fn_intersect,
            "union_all": self._fn_union_all,
            "line_eq": self._fn_line_eq,
            "circle_eq": self._fn_circle_eq,
            "left_of": self._fn_left_of,
            "right_of": self._fn_right_of,
            "between": self._fn_between,
            "same_side": self._fn_same_side,
            "halfspace_gt": self._fn_halfspace_gt,
            "halfspace_ge": self._fn_halfspace_ge,
            "halfspace_lt": self._fn_halfspace_lt,
            "halfspace_le": self._fn_halfspace_le,
            "the_point_2d": self._fn_the_point_2d,
            "for_each_point_2d": self._fn_for_each_point_2d,
            "poly_var": self._fn_poly_var,
            "poly_const": self._fn_poly_const,
            "dist_sq_2d": self._fn_dist_sq_2d,
            "dist_sq_3d": self._fn_dist_sq_3d,
            "tangent_circle_circle_eq": self._fn_tangent_cc,
            "PolySystem": self._fn_poly_system,
            "the_solve": self._fn_the_solve,
            "for_each_solve": self._fn_for_each_solve,
            "output": self._fn_output,
        }

    def _tick(self, node: ast.AST) -> None:
        self.ctx.steps += 1
        if self.ctx.steps > MAX_EVAL_STEPS:
            raise AuthorSecurityError(
                f"Execution step budget exceeded ({MAX_EVAL_STEPS} steps)",
                line=getattr(node, "lineno", 1),
                col=getattr(node, "col_offset", 0) + 1,
            )
        if time.perf_counter() > self.ctx.deadline:
            raise AuthorSecurityError(
                f"Evaluation timeout exceeded ({MAX_EVAL_SECONDS:.1f}s)",
                line=getattr(node, "lineno", 1),
                col=getattr(node, "col_offset", 0) + 1,
            )

    def _track_solid(self, obj: Any) -> Any:
        if isinstance(obj, self.pq.Solid):
            if len(self.ctx.owned_solids) >= MAX_SOLIDS_CREATED:
                obj.close()
                raise AuthorSecurityError(
                    f"Maximum solid creation limit exceeded ({MAX_SOLIDS_CREATED})"
                )
            self.ctx.owned_solids.append(obj)
        elif isinstance(obj, self.pq.Workplane) and obj._solid is not None:
            if obj._solid not in self.ctx.owned_solids:
                if len(self.ctx.owned_solids) >= MAX_SOLIDS_CREATED:
                    raise AuthorSecurityError(
                        f"Maximum solid creation limit exceeded ({MAX_SOLIDS_CREATED})"
                    )
                self.ctx.owned_solids.append(obj._solid)
        return obj

    def _has_alg(self, vals: tuple[Any, ...]) -> bool:
        return any(isinstance(v, self.pq.AlgScalar) for v in vals)

    # --- Safe DSL built-in functions ---

    def _fn_param(
        self,
        name: str,
        default: Any = 10,
        lo: Any = 0,
        hi: Any = 20,
        step: Any = 0.5,
        unit: str = "mm",
        label: str = "",
    ) -> Fraction:
        pname = _validate_ident(name, "parameter")
        if len(self.ctx.param_decls) >= 4:
            raise ValueError("At most 4 parameters may be declared")
        d_val = _parse_exact_rat(default, self.pq)
        lo_val = _parse_exact_rat(lo, self.pq)
        hi_val = _parse_exact_rat(hi, self.pq)
        if lo_val >= hi_val:
            raise ValueError(f"param({pname!r}) requires lo < hi")
        step_f = float(_parse_exact_rat(step, self.pq))
        if step_f <= 0:
            step_f = 0.5
        decl = ParamDecl(
            name=pname,
            default=d_val,
            lo=lo_val,
            hi=hi_val,
            step=step_f,
            unit=str(unit)[:16],
            label=str(label or pname)[:48],
        )
        self.ctx.param_decls.append(decl)
        val = self.ctx.param_overrides.get(pname, d_val)
        self.ctx.param_values[pname] = val
        return val

    def _fn_barriers(self, polys: Any, reasons: Any = None) -> None:
        if not isinstance(polys, (list, tuple)) or len(polys) > 16:
            raise ValueError("barriers() expects a list of at most 16 integer polynomials")
        for poly in polys:
            if not isinstance(poly, (list, tuple)) or not poly or len(poly) > 12:
                raise ValueError("Each barrier polynomial must be a non-empty list of <= 12 integers")
            coeffs: list[int] = []
            for c in poly:
                if isinstance(c, Fraction) and c.denominator == 1:
                    c = int(c.numerator)
                if isinstance(c, bool) or not isinstance(c, int):
                    raise ValueError("Barrier polynomial coefficients must be integers")
                coeffs.append(c)
            self.ctx.declared_barriers.append(coeffs)
        if isinstance(reasons, (list, tuple)):
            for r in reasons[:16]:
                self.ctx.declared_barrier_reasons.append(str(r)[:128])

    def _fn_require(self, cond: Any, reason: str = "Parameter constraint violated") -> None:
        if not bool(cond):
            primary_p = next(iter(self.ctx.param_values.values()), Fraction(0))
            raise self.pq.ParameterInvalidError(str(reason)[:200], p_exact=_fmt_frac(primary_p))

    def _fn_fail(self, reason: str = "Parameter rejected fail-closed") -> None:
        primary_p = next(iter(self.ctx.param_values.values()), Fraction(0))
        raise self.pq.ParameterInvalidError(str(reason)[:200], p_exact=_fmt_frac(primary_p))

    def _fn_rat(self, x: Any) -> Fraction:
        return _parse_exact_rat(x, self.pq)

    def _fn_abs(self, x: Any) -> Fraction:
        return abs(_parse_exact_rat(x, self.pq))

    def _fn_min(self, *args: Any) -> Fraction:
        if not args:
            raise ValueError("min() requires at least one argument")
        return min(_parse_exact_rat(a, self.pq) for a in args)

    def _fn_max(self, *args: Any) -> Fraction:
        if not args:
            raise ValueError("max() requires at least one argument")
        return max(_parse_exact_rat(a, self.pq) for a in args)

    def _fn_sqrt(self, x: Any) -> Any:
        if isinstance(x, self.pq.AlgScalar):
            return x.sqrt()
        return self.ctx.pool.rat(_parse_exact_rat(x, self.pq)).sqrt()

    def _fn_range(self, *args: Any) -> list[int]:
        int_args: list[int] = []
        for a in args:
            if isinstance(a, Fraction) and a.denominator == 1:
                a = int(a.numerator)
            if isinstance(a, bool) or not isinstance(a, int):
                raise ValueError("range() arguments must be integers")
            int_args.append(a)
        r = range(*int_args)
        if len(r) > MAX_LOOP_ITEMS:
            raise AuthorSecurityError(f"range() exceeds maximum loop bound ({MAX_LOOP_ITEMS})")
        return list(r)

    def _fn_workplane(self, plane: str = "XY", origin: Any = (0, 0, 0)) -> Any:
        return self.pq.Workplane(plane=str(plane), origin=origin)

    def _fn_box3(self, x0: Any, y0: Any, z0: Any, x1: Any, y1: Any, z1: Any) -> Any:
        vals = (x0, y0, z0, x1, y1, z1)
        if self._has_alg(vals):
            return self._track_solid(self.ctx.pool.make_box3(*vals))
        return self._track_solid(self.pq.Solid.make_box(*vals))

    def _fn_cyl_z(self, cx: Any, cy: Any, r: Any, z0: Any, z1: Any) -> Any:
        vals = (cx, cy, r, z0, z1)
        if self._has_alg(vals):
            return self._track_solid(self.ctx.pool.make_cyl_z(cx, cy, r, z0, z1))
        return self._track_solid(self.pq.Solid.make_cylinder(cx, cy, z0, z1, r))

    def _fn_cone_z(self, cx: Any, cy: Any, r0: Any, r1: Any, z0: Any, z1: Any) -> Any:
        vals = (cx, cy, r0, r1, z0, z1)
        if self._has_alg(vals):
            return self._track_solid(self.ctx.pool.make_cone_z(cx, cy, r0, r1, z0, z1))
        return self._track_solid(self.pq.Solid.make_cone(cx, cy, z0, z1, r0, r1))

    def _fn_sphere(self, cx: Any, cy: Any, cz: Any, r: Any) -> Any:
        vals = (cx, cy, cz, r)
        if self._has_alg(vals):
            return self._track_solid(self.ctx.pool.make_sphere(cx, cy, cz, r))
        return self._track_solid(self.pq.Solid.make_sphere(cx, cy, cz, r))

    def _fn_extrude_poly_z(self, verts: Any, z0: Any, z1: Any) -> Any:
        if not isinstance(verts, (list, tuple)) or len(verts) < 3 or len(verts) > MAX_COLLECTION_LEN:
            raise ValueError("extrude_poly_z requires 3..64 2D vertices")
        uses_alg = isinstance(z0, self.pq.AlgScalar) or isinstance(z1, self.pq.AlgScalar)
        for pt in verts:
            if not isinstance(pt, (list, tuple)) or len(pt) != 2:
                raise ValueError("Each polygon vertex must be a 2-tuple (x, y)")
            if isinstance(pt[0], self.pq.AlgScalar) or isinstance(pt[1], self.pq.AlgScalar):
                uses_alg = True
        if uses_alg:
            alg_pts = [(self.ctx.pool.scalar(p[0]), self.ctx.pool.scalar(p[1])) for p in verts]
            ccw = _ensure_ccw_alg_pts(alg_pts)
            return self._track_solid(self.ctx.pool.make_extrude_poly_z(ccw, z0, z1))
        return self._track_solid(self.pq.Solid.make_extruded_poly(verts, z0, z1))

    def _fn_make_cyl_at(self, pt2: Any, z0: Any, z1: Any, r: Any) -> Any:
        return self._track_solid(self.pq.Solid.make_cylinder_at(pt2, z0, z1, r))

    def _fn_make_cone_at(self, pt2: Any, z0: Any, z1: Any, r0: Any, r1: Any) -> Any:
        return self._track_solid(self.pq.Solid.make_cone_at(pt2, z0, z1, r0, r1))

    def _fn_make_countersink_at(
        self, pt2: Any, z_bot: Any, z_cs_bot: Any, z_top: Any, r_bore: Any, r_top: Any
    ) -> Any:
        return self._track_solid(
            self.pq.Solid.make_countersink_at(pt2, z_bot, z_cs_bot, z_top, r_bore, r_top)
        )

    def _unwrap(self, obj: Any) -> Any:
        if isinstance(obj, self.pq.Solid):
            return obj
        if isinstance(obj, self.pq.Workplane):
            return obj.val()
        raise TypeError(f"Expected Solid or Workplane, got {type(obj).__name__}")

    def _fn_union(self, a: Any, b: Any) -> Any:
        return self._track_solid(self._unwrap(a).union(self._unwrap(b)))

    def _fn_cut(self, a: Any, b: Any) -> Any:
        return self._track_solid(self._unwrap(a).cut(self._unwrap(b)))

    def _fn_intersect(self, a: Any, b: Any) -> Any:
        return self._track_solid(self._unwrap(a).intersect(self._unwrap(b)))

    def _fn_union_all(self, solids: Any) -> Any:
        if not isinstance(solids, (list, tuple)) or not solids:
            raise ValueError("union_all() requires a non-empty list of solids")
        acc = self._unwrap(solids[0])
        for s in solids[1:]:
            acc = self._track_solid(acc.union(self._unwrap(s)))
        return acc

    def _fn_line_eq(self, a: Any, b: Any, c: Any) -> Any:
        return self.pq.line_eq(a, b, c)

    def _fn_circle_eq(self, cx: Any, cy: Any, r2: Any = None, *, r: Any = None) -> Any:
        return self.pq.circle_eq(cx, cy, r2=r2, r=r)

    def _fn_left_of(self, a: Any, b: Any) -> Any:
        return self.pq.left_of(a, b)

    def _fn_right_of(self, a: Any, b: Any) -> Any:
        return self.pq.right_of(a, b)

    def _fn_between(self, a: Any, b: Any) -> Any:
        return self.pq.between(a, b)

    def _fn_same_side(self, a: Any, b: Any, ref: Any) -> Any:
        return self.pq.same_side(a, b, ref)

    def _fn_halfspace_gt(self, a: Any, b: Any, c: Any) -> Any:
        return self.pq.halfspace_gt(a, b, c)

    def _fn_halfspace_ge(self, a: Any, b: Any, c: Any) -> Any:
        return self.pq.halfspace_ge(a, b, c)

    def _fn_halfspace_lt(self, a: Any, b: Any, c: Any) -> Any:
        return self.pq.halfspace_lt(a, b, c)

    def _fn_halfspace_le(self, a: Any, b: Any, c: Any) -> Any:
        return self.pq.halfspace_le(a, b, c)

    def _fn_the_point_2d(self, cs: Any) -> Any:
        return self.pq.the_point_2d(cs)

    def _fn_for_each_point_2d(self, cs: Any) -> Any:
        return self.pq.solve_2d(cs)

    def _fn_poly_var(self, idx: Any) -> Any:
        if isinstance(idx, Fraction) and idx.denominator == 1:
            idx = int(idx.numerator)
        return self.pq.poly_var(idx)

    def _fn_poly_const(self, val: Any) -> Any:
        return self.pq.poly_const(val)

    def _fn_dist_sq_2d(self, x1: Any, y1: Any, x2: Any, y2: Any) -> Any:
        return self.pq.dist_sq_2d(x1, y1, x2, y2)

    def _fn_dist_sq_3d(self, x1: Any, y1: Any, z1: Any, x2: Any, y2: Any, z2: Any) -> Any:
        return self.pq.dist_sq_3d(x1, y1, z1, x2, y2, z2)

    def _fn_tangent_cc(
        self, x1: Any, y1: Any, r1: Any, x2: Any, y2: Any, r2: Any, internal: bool = False
    ) -> Any:
        if internal:
            return self.pq.poly_sub(
                self.pq.dist_sq_2d(x1, y1, x2, y2),
                self.pq.poly_sq(self.pq.poly_sub(r1, r2)),
            )
        return self.pq.tangent_circle_circle_eq(x1, y1, r1, x2, y2, r2)

    def _fn_poly_system(self, nvars: Any, eqs: Any, ineqs: Any = ()) -> Any:
        if isinstance(nvars, Fraction) and nvars.denominator == 1:
            nvars = int(nvars.numerator)
        return self.pq.PolySystem(nvars=nvars, eqs=eqs, ineqs=ineqs)

    def _fn_the_solve(self, sys_obj: Any) -> tuple[Any, ...]:
        root, scalars = self.ctx.pool.the_solve(sys_obj)
        self.ctx.solve_roots.append(root)
        return scalars

    def _fn_for_each_solve(self, sys_obj: Any) -> list[tuple[Any, ...]]:
        pairs = self.ctx.pool.for_each_solve(sys_obj)
        out: list[tuple[Any, ...]] = []
        for rt, sc in pairs:
            self.ctx.solve_roots.append(rt)
            out.append(sc)
        return out

    def _fn_output(self, solid: Any) -> Any:
        self.ctx.explicit_output = self._unwrap(solid)
        return self.ctx.explicit_output

    # --- AST execution ---

    def _assign_target(self, target: ast.AST, value: Any, node: ast.AST) -> None:
        if isinstance(target, ast.Name):
            self.env[target.id] = value
            return
        if isinstance(target, ast.Tuple):
            if not isinstance(value, (tuple, list)) or len(value) != len(target.elts):
                raise ValueError(
                    f"Cannot unpack {len(target.elts)} values from {type(value).__name__}"
                )
            for elt, val in zip(target.elts, value):
                assert isinstance(elt, ast.Name)
                self.env[elt.id] = val
            return
        raise AuthorSecurityError(
            "Unsupported assignment target",
            line=getattr(node, "lineno", 1),
            col=getattr(node, "col_offset", 0) + 1,
        )

    def _expr_is_param_safe(self, node: ast.AST) -> bool:
        """Verify an expression used in `params_only` phase cannot construct solids or call solvers."""
        safe_calls = ("param", "rat", "abs", "min", "max", "barriers", "require", "fail")
        for sub in ast.walk(node):
            if isinstance(sub, ast.Call):
                if not isinstance(sub.func, ast.Name) or sub.func.id not in safe_calls:
                    return False
        return True

    def _is_param_phase_stmt(self, stmt: ast.stmt) -> bool:
        """Used in `params_only` mode to evaluate param/barriers/require/if-guard statements fast."""
        if isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Call):
            if isinstance(stmt.value.func, ast.Name) and stmt.value.func.id in ("param", "rat"):
                return self._expr_is_param_safe(stmt.value)
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            if isinstance(stmt.value.func, ast.Name) and stmt.value.func.id in (
                "param",
                "barriers",
                "require",
                "fail",
            ):
                return self._expr_is_param_safe(stmt.value)
        if isinstance(stmt, ast.If):
            if not self._expr_is_param_safe(stmt.test):
                return False
            return all(
                self._is_param_phase_stmt(s) for s in (*stmt.body, *stmt.orelse)
            )
        return False

    def exec_module(self, mod: ast.Module) -> Any:
        for stmt in mod.body:
            if self.ctx.params_only and not self._is_param_phase_stmt(stmt):
                continue
            self._exec_stmt(stmt)
        if self.ctx.params_only:
            return None
        if self.ctx.explicit_output is not None:
            return self.ctx.explicit_output
        for key in ("result", "part", "solid", "model"):
            if key in self.env:
                return self._unwrap(self.env[key])
        raise ValueError(
            "Script completed without producing a solid: assign `result = ...` or call `output(...)`"
        )

    def _exec_stmt(self, stmt: ast.stmt) -> None:
        self._tick(stmt)
        if isinstance(stmt, ast.Pass):
            return
        if isinstance(stmt, ast.Assign):
            val = self._eval_expr(stmt.value)
            self._assign_target(stmt.targets[0], val, stmt)
            return
        if isinstance(stmt, ast.Expr):
            if isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str):
                return
            self._eval_expr(stmt.value)
            return
        if isinstance(stmt, ast.If):
            cond = self._eval_expr(stmt.test)
            branch = stmt.body if bool(cond) else stmt.orelse
            for s in branch:
                self._exec_stmt(s)
            return
        if isinstance(stmt, ast.For):
            iterable = self._eval_expr(stmt.iter)
            if not isinstance(iterable, (list, tuple)):
                raise ValueError("for-loop iterable must be a bounded list or tuple")
            if len(iterable) > MAX_LOOP_ITEMS:
                raise AuthorSecurityError(
                    f"for-loop exceeds maximum iteration bound ({MAX_LOOP_ITEMS})",
                    line=stmt.lineno,
                    col=stmt.col_offset + 1,
                )
            for item in iterable:
                self._assign_target(stmt.target, item, stmt)
                for s in stmt.body:
                    self._exec_stmt(s)
            return
        raise AuthorSecurityError(
            f"Disallowed statement {type(stmt).__name__!r}",
            line=getattr(stmt, "lineno", 1),
            col=getattr(stmt, "col_offset", 0) + 1,
        )

    def _eval_expr(self, expr: ast.expr) -> Any:
        self._tick(expr)
        if isinstance(expr, ast.Constant):
            val = expr.value
            if isinstance(val, bool) or val is None or isinstance(val, str):
                return val
            if isinstance(val, int):
                return Fraction(val, 1)
            if isinstance(val, float):
                return _check_frac_bounds(Fraction(Decimal(str(val))))
            raise AuthorSecurityError("Disallowed constant", line=expr.lineno, col=expr.col_offset + 1)

        if isinstance(expr, ast.Name):
            if expr.id in self.env:
                return self.env[expr.id]
            raise ValueError(f"Undefined identifier {expr.id!r} (line {expr.lineno})")

        if isinstance(expr, ast.Tuple):
            if len(expr.elts) > MAX_COLLECTION_LEN:
                raise AuthorSecurityError("Tuple exceeds max length", line=expr.lineno, col=expr.col_offset + 1)
            return tuple(self._eval_expr(e) for e in expr.elts)

        if isinstance(expr, ast.List):
            if len(expr.elts) > MAX_COLLECTION_LEN:
                raise AuthorSecurityError("List exceeds max length", line=expr.lineno, col=expr.col_offset + 1)
            return [self._eval_expr(e) for e in expr.elts]

        if isinstance(expr, ast.UnaryOp):
            v = self._eval_expr(expr.operand)
            if isinstance(expr.op, ast.UAdd):
                return +v if isinstance(v, (int, Fraction)) else v
            if isinstance(expr.op, ast.USub):
                return -v
            if isinstance(expr.op, ast.Not):
                return not bool(v)
            raise AuthorSecurityError("Unsupported unary op", line=expr.lineno, col=expr.col_offset + 1)

        if isinstance(expr, ast.BinOp):
            lhs = self._eval_expr(expr.left)
            rhs = self._eval_expr(expr.right)
            poly_cls = self.pq.PolyExpr
            line_no = expr.lineno
            col_no = expr.col_offset + 1
            if isinstance(lhs, (str, list, tuple)) or isinstance(rhs, (str, list, tuple)):
                raise AuthorSecurityError(
                    "Binary arithmetic operators are forbidden on strings/lists/tuples",
                    line=line_no,
                    col=col_no,
                )
            _check_poly_limits(lhs, poly_cls, line=line_no, col=col_no)
            _check_poly_limits(rhs, poly_cls, line=line_no, col=col_no)
            if isinstance(expr.op, ast.Add):
                res = lhs + rhs
            elif isinstance(expr.op, ast.Sub):
                res = lhs - rhs
            elif isinstance(expr.op, ast.Mult):
                if isinstance(lhs, poly_cls) or isinstance(rhs, poly_cls):
                    res = _bounded_poly_mul(lhs, rhs, poly_cls, line=line_no, col=col_no)
                else:
                    res = lhs * rhs
            elif isinstance(expr.op, ast.Div):
                if isinstance(rhs, Fraction) and rhs == 0:
                    raise ValueError("Division by zero")
                res = lhs / rhs
            elif isinstance(expr.op, ast.Pow):
                if isinstance(rhs, Fraction) and rhs.denominator == 1:
                    pw = int(rhs.numerator)
                elif isinstance(rhs, int) and not isinstance(rhs, bool):
                    pw = rhs
                else:
                    raise ValueError("Exponent must be a small non-negative integer")
                if pw < 0 or pw > MAX_POW_EXP:
                    raise AuthorSecurityError(
                        f"Exponent {pw} outside allowed range 0..{MAX_POW_EXP}",
                        line=line_no,
                        col=col_no,
                    )
                if isinstance(lhs, Fraction):
                    if lhs.numerator.bit_length() * pw > MAX_RAT_BITS or lhs.denominator.bit_length() * pw > MAX_RAT_BITS:
                        raise ValueError(
                            f"Power result would exceed exact bit-length budget ({MAX_RAT_BITS} bits)"
                        )
                    res = lhs ** pw
                elif isinstance(lhs, poly_cls):
                    res = _bounded_poly_pow(lhs, pw, poly_cls, line=line_no, col=col_no)
                else:
                    res = lhs ** pw
            else:
                raise AuthorSecurityError("Unsupported binary op", line=line_no, col=col_no)
            if isinstance(res, Fraction):
                _check_frac_bounds(res)
            _check_poly_limits(res, poly_cls, line=line_no, col=col_no)
            return res

        if isinstance(expr, ast.BoolOp):
            if isinstance(expr.op, ast.And):
                val: Any = True
                for sub in expr.values:
                    val = self._eval_expr(sub)
                    if not bool(val):
                        return val
                return val
            if isinstance(expr.op, ast.Or):
                val = False
                for sub in expr.values:
                    val = self._eval_expr(sub)
                    if bool(val):
                        return val
                return val
            raise AuthorSecurityError("Unsupported boolean op", line=expr.lineno, col=expr.col_offset + 1)

        if isinstance(expr, ast.Compare):
            left = self._eval_expr(expr.left)
            for op, comp in zip(expr.ops, expr.comparators):
                right = self._eval_expr(comp)
                if isinstance(op, ast.Lt):
                    ok = left < right
                elif isinstance(op, ast.LtE):
                    ok = left <= right
                elif isinstance(op, ast.Gt):
                    ok = left > right
                elif isinstance(op, ast.GtE):
                    ok = left >= right
                elif isinstance(op, ast.Eq):
                    ok = left == right
                elif isinstance(op, ast.NotEq):
                    ok = left != right
                else:
                    raise AuthorSecurityError("Unsupported comparison", line=expr.lineno, col=expr.col_offset + 1)
                if not ok:
                    return False
                left = right
            return True

        if isinstance(expr, ast.Subscript):
            seq = self._eval_expr(expr.value)
            idx = self._eval_expr(expr.slice)
            if not isinstance(seq, (list, tuple)):
                raise AuthorSecurityError(
                    "Subscript is only allowed on lists and tuples",
                    line=expr.lineno,
                    col=expr.col_offset + 1,
                )
            if isinstance(idx, Fraction) and idx.denominator == 1:
                idx = int(idx.numerator)
            if isinstance(idx, bool) or not isinstance(idx, int):
                raise ValueError("Subscript index must be an integer")
            return seq[idx]

        if isinstance(expr, ast.Call):
            args = [self._eval_expr(a) for a in expr.args]
            kwargs = {kw.arg: self._eval_expr(kw.value) for kw in expr.keywords if kw.arg is not None}

            if isinstance(expr.func, ast.Name):
                fn = self._builtins.get(expr.func.id)
                if fn is None:
                    raise AuthorSecurityError(
                        f"Function {expr.func.id!r} is not in the declarative CAD whitelist",
                        line=expr.lineno,
                        col=expr.col_offset + 1,
                    )
                res = fn(*args, **kwargs)
                _check_poly_limits(res, self.pq.PolyExpr, line=expr.lineno, col=expr.col_offset + 1)
                return self._track_solid(res)

            if isinstance(expr.func, ast.Attribute):
                recv = self._eval_expr(expr.func.value)
                attr = expr.func.attr
                allowed = self._allowed_methods.get(type(recv))
                if allowed is None or attr not in allowed:
                    raise AuthorSecurityError(
                        f"Method '.{attr}' is not allowed on type {type(recv).__name__!r}",
                        line=expr.lineno,
                        col=expr.col_offset + 1,
                    )
                if isinstance(recv, list) and attr == "append" and len(recv) >= MAX_COLLECTION_LEN:
                    raise AuthorSecurityError(
                        f"List exceeds maximum length ({MAX_COLLECTION_LEN})",
                        line=expr.lineno,
                        col=expr.col_offset + 1,
                    )
                method = getattr(recv, attr)
                res = method(*args, **kwargs)
                return self._track_solid(res)

            raise AuthorSecurityError(
                "Indirect or dynamic calls are forbidden in declarative CAD sandbox",
                line=expr.lineno,
                col=expr.col_offset + 1,
            )

        if isinstance(expr, ast.Attribute):
            # Only read-only numeric coordinates on ExactPt2
            recv = self._eval_expr(expr.value)
            if isinstance(recv, self.pq.ExactPt2) and expr.attr in ("dx", "dy", "x0", "y0"):
                return getattr(recv, expr.attr)
            raise AuthorSecurityError(
                f"Attribute access '.{expr.attr}' is forbidden on {type(recv).__name__!r}",
                line=expr.lineno,
                col=expr.col_offset + 1,
            )

        raise AuthorSecurityError(
            f"Disallowed expression {type(expr).__name__!r}",
            line=getattr(expr, "lineno", 1),
            col=getattr(expr, "col_offset", 0) + 1,
        )


def _auto_extract_require_barriers(
    tree: ast.Module,
    primary_param: str,
    other_params: dict[str, Fraction],
) -> tuple[list[list[int]], list[str]]:
    """Extract linear/quadratic univariate integer barrier polynomials in `primary_param` from `require(...)`."""
    barriers: list[list[int]] = []
    reasons: list[str] = []

    def _as_univariate_poly(node: ast.AST) -> list[Fraction] | None:
        """Return little-endian [c0, c1, c2] over Fraction if node is degree <= 2 in primary_param."""
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return None
            if isinstance(node.value, int):
                return [Fraction(node.value, 1)]
            if isinstance(node.value, float) and math.isfinite(node.value):
                return [Fraction(Decimal(str(node.value)))]
            return None
        if isinstance(node, ast.Name):
            if node.id == primary_param:
                return [Fraction(0), Fraction(1)]
            if node.id in other_params:
                return [other_params[node.id]]
            return None
        if isinstance(node, ast.UnaryOp):
            sub = _as_univariate_poly(node.operand)
            if sub is None:
                return None
            if isinstance(node.op, ast.UAdd):
                return sub
            if isinstance(node.op, ast.USub):
                return [-c for c in sub]
            return None
        if isinstance(node, ast.BinOp):
            lp = _as_univariate_poly(node.left)
            rp = _as_univariate_poly(node.right)
            if lp is None or rp is None:
                return None
            if isinstance(node.op, (ast.Add, ast.Sub)):
                n = max(len(lp), len(rp))
                out = [Fraction(0)] * n
                for i in range(len(lp)):
                    out[i] += lp[i]
                for i in range(len(rp)):
                    out[i] += rp[i] if isinstance(node.op, ast.Add) else -rp[i]
                return out
            if isinstance(node.op, ast.Mult):
                if (len(lp) - 1) + (len(rp) - 1) > 2:
                    return None
                out = [Fraction(0)] * (len(lp) + len(rp) - 1)
                for i, a in enumerate(lp):
                    for j, b in enumerate(rp):
                        out[i + j] += a * b
                return out
            if isinstance(node.op, ast.Div) and len(rp) == 1 and rp[0] != 0:
                return [c / rp[0] for c in lp]
        return None

    for stmt in tree.body:
        if (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Call)
            and isinstance(stmt.value.func, ast.Name)
            and stmt.value.func.id == "require"
            and stmt.value.args
        ):
            cond = stmt.value.args[0]
            reason_txt = ""
            if len(stmt.value.args) >= 2 and isinstance(stmt.value.args[1], ast.Constant):
                reason_txt = str(stmt.value.args[1].value)
            if isinstance(cond, ast.Compare) and len(cond.ops) == 1:
                lp = _as_univariate_poly(cond.left)
                rp = _as_univariate_poly(cond.comparators[0])
                if lp is not None and rp is not None:
                    n = max(len(lp), len(rp))
                    diff = [Fraction(0)] * n
                    for i in range(len(lp)):
                        diff[i] += lp[i]
                    for i in range(len(rp)):
                        diff[i] -= rp[i]
                    while len(diff) > 1 and diff[-1] == 0:
                        diff.pop()
                    if len(diff) >= 2:
                        lcm_d = 1
                        for c in diff:
                            lcm_d = math.lcm(lcm_d, c.denominator)
                        int_poly = [int(c * lcm_d) for c in diff]
                        if int_poly[-1] < 0:
                            int_poly = [-v for v in int_poly]
                        g = 0
                        for v in int_poly:
                            g = math.gcd(g, abs(v))
                        if g > 1:
                            int_poly = [v // g for v in int_poly]
                        if int_poly not in barriers:
                            barriers.append(int_poly)
                            reasons.append(reason_txt or f"Constraint barrier on {primary_param}")
    return barriers, reasons


def _eval_script_core(
    source: str,
    param_overrides_raw: dict[str, Any] | None,
    *,
    build_solid: bool = True,
) -> dict[str, Any]:
    pq = _load_pq()
    t0 = time.perf_counter()

    try:
        tree = validate_script_ast(source)
    except AuthorSyntaxError as exc:
        return {
            "valid": False,
            "error": str(exc),
            "error_kind": "syntax",
            "diagnostics": [AuthorDiagnostic(exc.line, exc.col, "syntax", str(exc)).to_dict()],
        }
    except AuthorSecurityError as exc:
        return {
            "valid": False,
            "error": str(exc),
            "error_kind": "security",
            "diagnostics": [AuthorDiagnostic(exc.line, exc.col, "security", str(exc)).to_dict()],
        }

    overrides: dict[str, Fraction] = {}
    if isinstance(param_overrides_raw, dict):
        for k, v in param_overrides_raw.items():
            if v is None or str(v).strip() == "":
                continue
            pname = _validate_ident(k, "parameter")
            overrides[pname] = _parse_exact_rat(v, pq)

    with pq.AlgPool() as pool:
        ctx = _SafeEvalContext(
            pq=pq,
            pool=pool,
            param_overrides=overrides,
            params_only=not build_solid,
            deadline=time.perf_counter() + MAX_EVAL_SECONDS,
        )
        runner = _SafeCadRunner(ctx)
        final_solid: Any = None
        err_out: dict[str, Any] | None = None
        try:
            solid = runner.exec_module(tree)
            if build_solid and solid is not None:
                final_solid = solid.clone()
        except AuthorSecurityError as exc:
            err_out = {
                "valid": False,
                "error": str(exc),
                "error_kind": "security",
                "diagnostics": [AuthorDiagnostic(exc.line, exc.col, "security", str(exc)).to_dict()],
            }
        except RecursionError:
            err_out = {
                "valid": False,
                "error": "Script exceeded sandbox recursion depth limit (cyclic structure or deep nesting)",
                "error_kind": "security",
                "diagnostics": [
                    AuthorDiagnostic(1, 1, "security", "Exceeded sandbox recursion depth limit").to_dict()
                ],
            }
        except pq.ParameterInvalidError as exc:
            err_out = {
                "valid": False,
                "error": exc.reason or str(exc),
                "p_exact": exc.p_exact,
                "error_kind": "parameter_invalid",
                "diagnostics": [AuthorDiagnostic(1, 1, "constraint", exc.reason or str(exc)).to_dict()],
            }
        except (pq.PositiveDimError, pq.DegreeExceededError, pq.BooleanError, ValueError, TypeError, ArithmeticError, IndexError) as exc:
            err_out = {
                "valid": False,
                "error": str(exc),
                "error_kind": "runtime",
                "diagnostics": [AuthorDiagnostic(1, 1, "runtime", str(exc)).to_dict()],
            }
        finally:
            for s in ctx.owned_solids:
                try:
                    s.close()
                except Exception:
                    pass

        params_meta = [d.to_dict() for d in ctx.param_decls]
        active_params = {k: _fmt_frac(v) for k, v in ctx.param_values.items()}
        primary_decl = ctx.param_decls[0] if ctx.param_decls else None
        p_exact = _fmt_frac(ctx.param_values[primary_decl.name]) if primary_decl else ""
        p_float = float(ctx.param_values[primary_decl.name]) if primary_decl else 0.0

        # Compute certified FLINT #validRange over the primary parameter
        valid_range_out: dict[str, Any] | None = None
        if primary_decl is not None:
            barriers = list(ctx.declared_barriers)
            reasons = list(ctx.declared_barrier_reasons)
            other_params = {
                k: v for k, v in ctx.param_values.items() if k != primary_decl.name
            }
            if not barriers:
                barriers, reasons = _auto_extract_require_barriers(
                    tree, primary_decl.name, other_params
                )
            if barriers:
                def _vr_pred(sample_p: Fraction) -> bool:
                    ov = dict(other_params)
                    ov[primary_decl.name] = sample_p
                    p_ctx = _SafeEvalContext(
                        pq=pq,
                        pool=pool,
                        param_overrides=ov,
                        params_only=True,
                        deadline=time.perf_counter() + 1.0,
                    )
                    try:
                        _SafeCadRunner(p_ctx).exec_module(tree)
                        return True
                    except Exception:
                        return False
                    finally:
                        for s in p_ctx.owned_solids:
                            try:
                                s.close()
                            except Exception:
                                pass

                try:
                    vr = pq.valid_range_1d(barriers, primary_decl.lo, primary_decl.hi, _vr_pred)
                    valid_range_out = _format_valid_range_dict(
                        "authored_script",
                        primary_decl.lo,
                        primary_decl.hi,
                        barriers,
                        reasons,
                        _vr_pred,
                        vr,
                        pq,
                    )
                except Exception:
                    valid_range_out = None

        if err_out is not None:
            err_out["params"] = params_meta
            err_out["param_values"] = active_params
            err_out.setdefault("p_exact", p_exact)
            err_out["p_float"] = p_float
            if valid_range_out is not None:
                err_out["valid_range"] = valid_range_out
            return err_out

        rur_certified: bool | None = None
        d5_splitting: bool | None = None
        solve_minpoly = ""
        solve_deg = 1
        if ctx.solve_roots:
            rur_certified = all(bool(rt.rur_certified) for rt in ctx.solve_roots)
            max_rt = max(ctx.solve_roots, key=lambda rt: rt.field.deg)
            solve_deg = int(max_rt.field.deg)
            solve_minpoly = str(max_rt.field.minpoly_str)
            d5_splitting = solve_deg > 1

        return {
            "valid": True,
            "solid": final_solid,
            "params": params_meta,
            "param_values": active_params,
            "p_exact": p_exact,
            "p_float": p_float,
            "valid_range": valid_range_out,
            "rur_certified": rur_certified,
            "d5_splitting": d5_splitting,
            "solve_deg": solve_deg,
            "solve_minpoly": solve_minpoly,
            "diagnostics": [],
            "steps": ctx.steps,
            "build_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        }


def eval_author_script(
    payload: dict[str, Any],
    *,
    segs: int = 16,
) -> dict[str, Any]:
    """Evaluate a declarative CAD script safely and return mesh, invariants, diagnostics, `#validRange`."""
    if not isinstance(payload, dict):
        raise ValueError("Script eval payload must be a JSON object")
    source = payload.get("code", "")
    param_overrides: dict[str, Any] = {}
    if isinstance(payload.get("params"), dict):
        param_overrides.update(payload["params"])
    if "p" in payload and payload["p"] is not None and str(payload["p"]).strip() != "":
        param_overrides["p"] = payload["p"]

    res = _eval_script_core(source, param_overrides, build_solid=True)
    if not res.get("valid"):
        return res

    solid = res.pop("solid")
    try:
        stats = solid.stats()
        mesh = solid.to_mesh(segs_per_quad=segs)
        solid_mp = solid.minpoly_str()
    finally:
        solid.close()

    fdeg = max(int(res.get("solve_deg", 1)), int(stats.field.degree))
    minpoly = res.get("solve_minpoly") or (solid_mp if solid_mp != "z" else "")
    field_badge = "Q" if fdeg == 1 else (
        stats.field.name if stats.field.name and not stats.field.name.startswith("Q(theta)") else f"Q(theta) [deg {fdeg}]"
    )
    res["meta"] = {
        "category": "script",
        "field_badge": field_badge,
        "field_degree": fdeg,
        "minpoly": minpoly,
        "rur_certified": res.get("rur_certified"),
        "d5_splitting": res.get("d5_splitting") if res.get("d5_splitting") is not None else (fdeg > 1),
        "extra_invariants": {
            "sandbox": "ast_whitelist_zero_exec",
            "eval_steps": res.get("steps", 0),
        },
    }
    res["stats"] = stats
    res["mesh_obj"] = mesh
    return res


def export_script_step(payload: dict[str, Any]) -> tuple[bytes, Any, str]:
    """Safely evaluate a declarative CAD script and export certified AP214 STEP bytes."""
    pq = _load_pq()
    if not isinstance(payload, dict):
        raise ValueError("Script export payload must be a JSON object")
    source = payload.get("code", "")
    param_overrides: dict[str, Any] = {}
    if isinstance(payload.get("params"), dict):
        param_overrides.update(payload["params"])
    if "p" in payload and payload["p"] is not None and str(payload["p"]).strip() != "":
        param_overrides["p"] = payload["p"]

    res = _eval_script_core(source, param_overrides, build_solid=True)
    if not res.get("valid"):
        err_kind = res.get("error_kind", "")
        if err_kind == "security":
            raise AuthorSecurityError(str(res.get("error") or "Sandbox violation"))
        raise pq.ParameterInvalidError(
            str(res.get("error") or "Script evaluation rejected"),
            p_exact=str(res.get("p_exact") or ""),
        )
    solid = res.pop("solid")
    try:
        step_bytes, report = solid.export_step_bytes()
    finally:
        solid.close()
    return bytes(step_bytes), report, str(res.get("p_exact") or "default")
