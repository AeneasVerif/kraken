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
"""`pybrep_query` — Exact Zero-Epsilon B-Rep CAD & Algebraic Query Python API.

Provides:
  * Exact rational parsing (`as_rat`) with zero floating-point drift (including
    exact strings like `"10 + 1e-8"` and `"25/2"`).
  * CadQuery-compatible fluent `Workplane` and `Solid` classes backed by
    LeanQbe's exact `Q(sqrt(d))` / biquadratic B-Rep kernel (`brep_exact_core.c`)
    with fail-closed witness verification (`brep_cert_check`), watertight mesh
    export, and ISO-10303-21 STEP AP214 export.
  * Exact 2D algebraic constraint solving (`solve_2d`, `the_point_2d`).
  * Exact 1D `#validRange` critical-value isolation (`valid_range_1d`) and direct
    LeanQbe-verified FLINT `QqbarCert` + `Groebner` entrypoints
    (`flint_isolate_factors`, `flint_buchberger_elim`).
"""

from __future__ import annotations

import ctypes
import math
import os
import re
import tempfile
import threading
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence, Union

try:
    from . import _build
    from . import _strict_backend as _sb
except ImportError:
    import _build  # type: ignore[no-redef]
    import _strict_backend as _sb  # type: ignore[no-redef]

StrictUnsupportedError = _sb.StrictUnsupportedError
is_strict_verified_only = _build.is_strict_verified_only_env
PYBS_FILLET_ROUNDED = _sb.PYBS_FILLET_ROUNDED
PYBS_FILLET_1EDGE = _sb.PYBS_FILLET_1EDGE
PYBS_FILLET_4TOP = _sb.PYBS_FILLET_4TOP
PYBS_PRESET_STEINMETZ = _sb.PYBS_PRESET_STEINMETZ
PYBS_PRESET_SPHERE_IN_BOX_VOID = _sb.PYBS_PRESET_SPHERE_IN_BOX_VOID
PYBS_PRESET_HOLLOW_SPHERE_VOID = _sb.PYBS_PRESET_HOLLOW_SPHERE_VOID
PYBS_PRESET_TORUS_SPHERE_DIFF = _sb.PYBS_PRESET_TORUS_SPHERE_DIFF
PYBS_PRESET_CONE_CYL_INTER = _sb.PYBS_PRESET_CONE_CYL_INTER
PYBS_PRESET_OBLIQUE_ELLIPSE = _sb.PYBS_PRESET_OBLIQUE_ELLIPSE
cyclotomic_frame = _sb.cyclotomic_frame
sturm_count_i64 = _sb.sturm_count_i64
vkssi_project_cyl_pair = _sb.vkssi_project_cyl_pair
vkab_check_pinch_and_escalation = _sb.vkab_check_pinch_and_escalation
reject_freeform = _sb.reject_freeform

NumberLike = Union[int, float, Fraction, Decimal, str]

BREP_OP_UNION = 1
BREP_OP_INTERSECTION = 2
BREP_OP_DIFFERENCE = 3

BQ_C_LINE_EQ = 0
BQ_C_CIRCLE_EQ = 1
BQ_C_LEFT_OF = 2
BQ_C_RIGHT_OF = 3
BQ_C_BETWEEN = 4
BQ_C_SAME_SIDE = 5
BQ_C_HALFSPACE_GT = 6
BQ_C_HALFSPACE_GE = 7
BQ_C_HALFSPACE_LT = 8
BQ_C_HALFSPACE_LE = 9

_I64_MIN = -(1 << 63) + 1
_I64_MAX = (1 << 63) - 1
_U32_MAX = (1 << 32) - 1
_U64_SENTINEL = (1 << 64) - 1

_CAP_BREP_CORE = 1
_CAP_FLINT_VR = 2
_CAP_FLINT_SOLVE = 4
_CAP_NF_PRIMITIVE = 8

_TOKEN_RE = re.compile(
    r"\s*(?:(?P<num>(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)|(?P<op>[+\-*/()])|(?P<bad>\S))"
)


class ParameterInvalidError(ValueError):
    """Fail-closed error raised when a parametric model parameter is invalid."""

    def __init__(self, reason: str, p_exact: str = "") -> None:
        self.reason = str(reason)
        self.p_exact = str(p_exact)
        msg = f"Invalid parameter p={self.p_exact}: {self.reason}" if self.p_exact else self.reason
        super().__init__(msg)


class BooleanError(RuntimeError):
    """Raised when an exact CSG Boolean or its certificate check fails closed."""


# ============================================================================
# 1. Exact Rational Parser (Zero eval, Zero Binary Float Drift)
# ============================================================================


def _parse_rat_expr(expr: str) -> Fraction:
    """Parse an arithmetic rational expression (`+ - * / ()` and decimal/sci
    literals) directly via `Decimal -> Fraction` with zero `eval`."""
    tokens: list[tuple[str, str]] = []
    pos = 0
    for m in _TOKEN_RE.finditer(expr):
        if m.group("bad") is not None:
            raise ValueError(f"Unexpected token {m.group('bad')!r} in rational expression {expr!r}")
        if m.group("num") is not None:
            tokens.append(("NUM", m.group("num")))
        elif m.group("op") is not None:
            tokens.append(("OP", m.group("op")))
        pos = m.end()
    if pos != len(expr) and expr[pos:].strip():
        raise ValueError(f"Could not parse rational expression {expr!r}")
    if not tokens:
        raise ValueError(f"Empty rational expression {expr!r}")

    idx = 0

    def peek() -> tuple[str, str] | None:
        return tokens[idx] if idx < len(tokens) else None

    def consume() -> tuple[str, str]:
        nonlocal idx
        tok = tokens[idx]
        idx += 1
        return tok

    def parse_expr() -> Fraction:
        val = parse_term()
        while True:
            t = peek()
            if t is not None and t[0] == "OP" and t[1] in ("+", "-"):
                op = consume()[1]
                rhs = parse_term()
                val = val + rhs if op == "+" else val - rhs
            else:
                break
        return val

    def parse_term() -> Fraction:
        val = parse_unary()
        while True:
            t = peek()
            if t is not None and t[0] == "OP" and t[1] in ("*", "/"):
                op = consume()[1]
                rhs = parse_unary()
                if op == "/":
                    if rhs == 0:
                        raise ZeroDivisionError(f"Division by zero in {expr!r}")
                    val = val / rhs
                else:
                    val = val * rhs
            else:
                break
        return val

    def parse_unary() -> Fraction:
        t = peek()
        if t is not None and t[0] == "OP" and t[1] in ("+", "-"):
            op = consume()[1]
            sub = parse_unary()
            return -sub if op == "-" else sub
        return parse_primary()

    def parse_primary() -> Fraction:
        t = peek()
        if t is None:
            raise ValueError(f"Unexpected end of expression in {expr!r}")
        if t[0] == "NUM":
            consume()
            try:
                return Fraction(Decimal(t[1]))
            except (InvalidOperation, ValueError) as exc:
                raise ValueError(f"Invalid numeric literal {t[1]!r}") from exc
        if t[0] == "OP" and t[1] == "(":
            consume()
            val = parse_expr()
            closing = peek()
            if closing is None or closing != ("OP", ")"):
                raise ValueError(f"Unclosed '(' in {expr!r}")
            consume()
            return val
        raise ValueError(f"Unexpected token {t[1]!r} in {expr!r}")

    res = parse_expr()
    if idx != len(tokens):
        raise ValueError(f"Trailing token {tokens[idx][1]!r} in {expr!r}")
    return res


def as_rat(val: NumberLike) -> Fraction:
    """Convert `int`, `Fraction`, `Decimal`, exact string, or finite `float`
    to a canonical exact `Fraction`."""
    if isinstance(val, bool):
        raise TypeError("Boolean is not a rational number")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, Decimal):
        if not val.is_finite():
            raise ValueError(f"Non-finite Decimal: {val!r}")
        return Fraction(val)
    if isinstance(val, str):
        return _parse_rat_expr(val.strip())
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float: {val!r}")
        f = Fraction(Decimal(str(val)))
        if abs(f.numerator) >= (1 << 62) or f.denominator >= (1 << 62):
            f = f.limit_denominator(10**12)
        return f
    raise TypeError(f"Unsupported rational value type: {type(val).__name__}")


def rat_to_i64_pair(val: NumberLike) -> tuple[int, int]:
    """Convert `val` to a reduced `(num, den)` pair fitting signed 64-bit ints."""
    f = as_rat(val)
    num, den = f.numerator, f.denominator
    if num < _I64_MIN or num > _I64_MAX or den <= 0 or den > _I64_MAX:
        raise OverflowError(f"Rational {num}/{den} overflows int64_t C ABI")
    return num, den


def fmt_rat(f: Fraction) -> str:
    """Format a `Fraction` concisely (`'20'` or `'25/2'`)."""
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def _fmt_quad_expr(r0: Fraction, r1: Fraction, d: int) -> str:
    if d <= 1 or r1 == 0:
        return fmt_rat(r0)
    sd = f"sqrt({d})"
    if r0 == 0:
        if r1 == 1:
            return sd
        if r1 == -1:
            return f"-{sd}"
        return f"{fmt_rat(r1)}*{sd}"
    sign = " - " if r1 < 0 else " + "
    ar1 = abs(r1)
    term = sd if ar1 == 1 else f"{fmt_rat(ar1)}*{sd}"
    return f"{fmt_rat(r0)}{sign}{term}"


# ============================================================================
# 2. ctypes Struct & Function Bindings (Opaque BrepCtx / BrepShell Pointers)
# ============================================================================


class _PybPt2(ctypes.Structure):
    _fields_ = [
        ("d", ctypes.c_uint64),
        ("x0_num", ctypes.c_int64),
        ("x0_den", ctypes.c_int64),
        ("x1_num", ctypes.c_int64),
        ("x1_den", ctypes.c_int64),
        ("y0_num", ctypes.c_int64),
        ("y0_den", ctypes.c_int64),
        ("y1_num", ctypes.c_int64),
        ("y1_den", ctypes.c_int64),
        ("dx", ctypes.c_double),
        ("dy", ctypes.c_double),
    ]


class _PybConstraint(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int32),
        ("pad", ctypes.c_int32),
        ("num", ctypes.c_int64 * 6),
        ("den", ctypes.c_int64 * 6),
    ]


class _PybShellStats(ctypes.Structure):
    _fields_ = [
        ("n_faces", ctypes.c_uint32),
        ("n_sheets", ctypes.c_uint32),
        ("n_gverts", ctypes.c_uint32),
        ("n_gcurves", ctypes.c_uint32),
        ("n_tverts", ctypes.c_uint32),
        ("n_tedges", ctypes.c_uint32),
        ("n_hes", ctypes.c_uint32),
        ("n_hole_rings", ctypes.c_uint32),
        ("euler_chi", ctypes.c_int32),
        ("genus", ctypes.c_int32),
        ("nf_kind", ctypes.c_uint32),
        ("nf_deg", ctypes.c_uint32),
        ("nf_quad_d", ctypes.c_uint64),
        ("nf_quad_d2", ctypes.c_uint64),
        ("exact_vol", ctypes.c_double),
        ("bbox", ctypes.c_double * 6),
    ]


class _PybMeshBuf(ctypes.Structure):
    _fields_ = [
        ("positions", ctypes.POINTER(ctypes.c_double)),
        ("normals", ctypes.POINTER(ctypes.c_double)),
        ("face_ids", ctypes.POINTER(ctypes.c_uint32)),
        ("n_tris", ctypes.c_uint32),
        ("watertight_ok", ctypes.c_int32),
    ]


class _PybStepOut(ctypes.Structure):
    _fields_ = [
        ("ok", ctypes.c_int32),
        ("pad", ctypes.c_int32),
        ("n_cartesian_points", ctypes.c_uint32),
        ("n_vertex_points", ctypes.c_uint32),
        ("n_edge_curves", ctypes.c_uint32),
        ("n_oriented_edges", ctypes.c_uint32),
        ("n_edge_loops", ctypes.c_uint32),
        ("n_advanced_faces", ctypes.c_uint32),
        ("n_closed_shells", ctypes.c_uint32),
        ("n_degenerate_edges", ctypes.c_uint32),
        ("n_naked_edges", ctypes.c_uint32),
        ("n_broken_loops", ctypes.c_uint32),
        ("n_collapsed_verts", ctypes.c_uint32),
        ("fail_reason", ctypes.c_char * 256),
        ("x64_verified", ctypes.c_uint32),
        ("used_export_v2", ctypes.c_uint32),
        ("pad2", ctypes.c_uint32),
        ("x64_err_code", ctypes.c_uint64),
    ]


class _PybFaceQueryOut(ctypes.Structure):
    _fields_ = [
        ("valid", ctypes.c_int32),
        ("face_id", ctypes.c_uint32),
        ("surf_id", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
        ("origin", ctypes.c_double * 3),
        ("ax_u", ctypes.c_double * 3),
        ("ax_v", ctypes.c_double * 3),
        ("normal", ctypes.c_double * 3),
        ("plane_d", ctypes.c_double),
        ("z_approx", ctypes.c_double),
    ]


class _PybLineQueryOut(ctypes.Structure):
    _fields_ = [
        ("valid", ctypes.c_int32),
        ("unique", ctypes.c_int32),
        ("p0", ctypes.c_double * 3),
        ("p1", ctypes.c_double * 3),
        ("dir", ctypes.c_double * 3),
    ]


class _PybRoot(ctypes.Structure):
    _fields_ = [
        ("lo_num", ctypes.c_int64),
        ("lo_den", ctypes.c_int64),
        ("hi_num", ctypes.c_int64),
        ("hi_den", ctypes.c_int64),
        ("is_rational", ctypes.c_int32),
        ("is_quad", ctypes.c_int32),
        ("quad_d", ctypes.c_uint64),
        ("quad_r0_num", ctypes.c_int64),
        ("quad_r0_den", ctypes.c_int64),
        ("quad_r1_num", ctypes.c_int64),
        ("quad_r1_den", ctypes.c_int64),
        ("barrier_idx", ctypes.c_uint64),
    ]


class _PybInterval(ctypes.Structure):
    _fields_ = [
        ("lo_num", ctypes.c_int64),
        ("lo_den", ctypes.c_int64),
        ("hi_num", ctypes.c_int64),
        ("hi_den", ctypes.c_int64),
        ("lo_closed", ctypes.c_int32),
        ("hi_closed", ctypes.c_int32),
        ("lo_root", _PybRoot),
        ("hi_root", _PybRoot),
    ]


class _PybFlintRat(ctypes.Structure):
    _fields_ = [
        ("num", ctypes.c_int64),
        ("den", ctypes.c_int64),
        ("exact_i64", ctypes.c_int32),
        ("pad", ctypes.c_int32),
        ("approx", ctypes.c_double),
    ]


class _PybFlintRoot(ctypes.Structure):
    _fields_ = [
        ("lo", _PybFlintRat),
        ("hi", _PybFlintRat),
        ("mid_f64", ctypes.c_double),
        ("is_exact_rat", ctypes.c_int32),
        ("pad", ctypes.c_int32),
        ("factor_mask", ctypes.c_uint64),
    ]


class _PybFlintTerm(ctypes.Structure):
    _fields_ = [
        ("coeff", ctypes.c_int64),
        ("exp", ctypes.c_uint32 * 4),
    ]


class _PybFlintGbInfo(ctypes.Structure):
    _fields_ = [
        ("is_unit_ideal", ctypes.c_int32),
        ("probe_in_ideal", ctypes.c_int32),
        ("gb_len", ctypes.c_uint64),
        ("has_uni_poly", ctypes.c_int32),
        ("pad", ctypes.c_int32),
        ("uni_deg", ctypes.c_uint64),
    ]


class _PybVm2dFiber(ctypes.Structure):
    _fields_ = [
        ("u_lo", ctypes.c_uint32),
        ("u_hi", ctypes.c_uint32),
        ("u_sample", ctypes.c_uint32),
        ("proj_nonzero", ctypes.c_uint32),
        ("pad0", ctypes.c_uint32),
        ("pad1", ctypes.c_uint32),
        ("pad2", ctypes.c_uint32),
        ("pad3", ctypes.c_uint32),
    ]


class _PybVm2dCell(ctypes.Structure):
    _fields_ = [
        ("u_lo", ctypes.c_uint32),
        ("u_hi", ctypes.c_uint32),
        ("v_lo", ctypes.c_uint32),
        ("v_hi", ctypes.c_uint32),
        ("u_sample", ctypes.c_uint32),
        ("v_sample", ctypes.c_uint32),
        ("fiber_idx", ctypes.c_uint32),
        ("status", ctypes.c_uint32),
        ("sample_valid", ctypes.c_uint32),
        ("barriers_nonzero", ctypes.c_uint32),
        ("pad0", ctypes.c_uint32),
        ("pad1", ctypes.c_uint32),
    ]


class _PybFb64(ctypes.Structure):
    _fields_ = [
        ("mid_m", ctypes.c_int64),
        ("rad_m", ctypes.c_uint32),
        ("exp", ctypes.c_int32),
    ]


class _PybVerifiedX64Stats(ctypes.Structure):
    _fields_ = [
        ("active_mask", ctypes.c_uint32),
        ("total_distinct_syms", ctypes.c_uint32),
        ("total_calls", ctypes.c_uint64),
        ("pure_gpr_fn_mask", ctypes.c_uint64),
        ("pure_gpr_distinct", ctypes.c_uint32),
        ("pad0", ctypes.c_uint32),
        ("pure_gpr_calls", ctypes.c_uint64),
        ("cs_fn_mask", ctypes.c_uint64),
        ("cs_distinct", ctypes.c_uint32),
        ("pad1", ctypes.c_uint32),
        ("cs_calls", ctypes.c_uint64),
        ("cs_fallbacks", ctypes.c_uint64),
        ("step_fn_mask", ctypes.c_uint64),
        ("step_distinct", ctypes.c_uint32),
        ("pad2", ctypes.c_uint32),
        ("step_calls", ctypes.c_uint64),
        ("vm2d_fn_mask", ctypes.c_uint64),
        ("vm2d_distinct", ctypes.c_uint32),
        ("pad3", ctypes.c_uint32),
        ("vm2d_calls", ctypes.c_uint64),
        ("slvs1_fn_mask", ctypes.c_uint64),
        ("slvs1_distinct", ctypes.c_uint32),
        ("pad4", ctypes.c_uint32),
        ("slvs1_calls", ctypes.c_uint64),
        ("slvs2_fn_mask", ctypes.c_uint64),
        ("slvs2_distinct", ctypes.c_uint32),
        ("pad5", ctypes.c_uint32),
        ("slvs2_calls", ctypes.c_uint64),
        ("stepv_fn_mask", ctypes.c_uint64),
        ("stepv_distinct", ctypes.c_uint32),
        ("pad6", ctypes.c_uint32),
        ("stepv_calls", ctypes.c_uint64),
    ]


_PRED_CB_TYPE = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_int64, ctypes.c_int64)

_LIB_LOCK = threading.Lock()
_LIB: ctypes.CDLL | None = None
_THREAD_LOCAL = threading.local()


def _bind_lib(lib: ctypes.CDLL) -> ctypes.CDLL:
    c_vp = ctypes.c_void_p
    c_i64 = ctypes.c_int64
    c_u64 = ctypes.c_uint64
    c_i32 = ctypes.c_int32
    c_u32 = ctypes.c_uint32
    c_sz = ctypes.c_size_t

    lib.pyb_capabilities.argtypes = []
    lib.pyb_capabilities.restype = c_u32
    lib.pyb_max_field_deg.argtypes = []
    lib.pyb_max_field_deg.restype = c_u32

    lib.pyb_ctx_new.argtypes = []
    lib.pyb_ctx_new.restype = c_vp
    lib.pyb_ctx_free.argtypes = [c_vp]
    lib.pyb_ctx_free.restype = None

    lib.pyb_shell_free.argtypes = [c_vp]
    lib.pyb_shell_free.restype = None
    lib.pyb_shell_clone.argtypes = [c_vp]
    lib.pyb_shell_clone.restype = c_vp

    lib.pyb_make_box_rat.argtypes = [c_i64] * 12
    lib.pyb_make_box_rat.restype = c_vp

    lib.pyb_make_cyl_z_rat.argtypes = [c_i64] * 10
    lib.pyb_make_cyl_z_rat.restype = c_vp

    lib.pyb_make_cyl_z_pt2.argtypes = [ctypes.POINTER(_PybPt2)] + [c_i64] * 6
    lib.pyb_make_cyl_z_pt2.restype = c_vp

    lib.pyb_make_cone_z_rat.argtypes = [c_i64] * 12
    lib.pyb_make_cone_z_rat.restype = c_vp

    lib.pyb_make_cone_z_pt2.argtypes = [ctypes.POINTER(_PybPt2)] + [c_i64] * 8
    lib.pyb_make_cone_z_pt2.restype = c_vp

    lib.pyb_make_countersink_pt2.argtypes = [c_vp, ctypes.POINTER(_PybPt2)] + [c_i64] * 10
    lib.pyb_make_countersink_pt2.restype = c_vp

    lib.pyb_make_sphere_rat.argtypes = [c_i64] * 8
    lib.pyb_make_sphere_rat.restype = c_vp

    lib.pyb_make_extruded_poly_z_rat.argtypes = [
        ctypes.POINTER(c_i64),
        ctypes.POINTER(c_i64),
        ctypes.POINTER(c_i64),
        ctypes.POINTER(c_i64),
        c_u32,
        c_i64,
        c_i64,
        c_i64,
        c_i64,
    ]
    lib.pyb_make_extruded_poly_z_rat.restype = c_vp

    lib.pyb_translate_rat.argtypes = [c_vp] + [c_i64] * 6
    lib.pyb_translate_rat.restype = c_vp

    lib.pyb_boolean_op.argtypes = [
        c_vp,
        c_vp,
        c_vp,
        c_u64,
        ctypes.POINTER(ctypes.c_int),
        ctypes.c_char_p,
        c_sz,
    ]
    lib.pyb_boolean_op.restype = c_vp

    lib.pyb_query_top_face.argtypes = [
        c_vp,
        c_i64,
        c_i64,
        c_i64,
        c_i32,
        ctypes.POINTER(_PybFaceQueryOut),
    ]
    lib.pyb_query_top_face.restype = c_i32

    lib.pyb_query_touch_line.argtypes = [c_vp, c_vp, c_vp, ctypes.POINTER(_PybLineQueryOut)]
    lib.pyb_query_touch_line.restype = c_i32

    lib.pyb_query_touch_face.argtypes = [c_vp, c_vp, c_vp, ctypes.POINTER(_PybFaceQueryOut)]
    lib.pyb_query_touch_face.restype = c_i32

    lib.pyb_point_in_solid_rat.argtypes = [c_vp, c_vp] + [c_i64] * 6
    lib.pyb_point_in_solid_rat.restype = c_i32

    lib.pyb_orient3d_i64.argtypes = [c_i64] * 12
    lib.pyb_orient3d_i64.restype = c_i32

    lib.pyb_quad_sgn_i64.argtypes = [c_i64, c_i64, c_i64, c_i64, c_u64]
    lib.pyb_quad_sgn_i64.restype = c_i32

    lib.pyb_shell_stats.argtypes = [c_vp, ctypes.POINTER(_PybShellStats)]
    lib.pyb_shell_stats.restype = c_i32

    lib.pyb_export_mesh.argtypes = [c_vp, c_vp, c_u32, ctypes.POINTER(_PybMeshBuf)]
    lib.pyb_export_mesh.restype = c_i32
    lib.pyb_free_mesh.argtypes = [ctypes.POINTER(_PybMeshBuf)]
    lib.pyb_free_mesh.restype = None

    lib.pyb_export_step.argtypes = [c_vp, ctypes.c_char_p, ctypes.POINTER(_PybStepOut)]
    lib.pyb_export_step.restype = c_i32
    lib.pyb_export_step_ex.argtypes = [
        c_vp,
        ctypes.c_char_p,
        c_i32,
        ctypes.POINTER(_PybStepOut),
    ]
    lib.pyb_export_step_ex.restype = c_i32
    lib.pyb_verify_step_file_x64.argtypes = [
        ctypes.c_char_p,
        c_i32,
        ctypes.POINTER(_PybStepOut),
    ]
    lib.pyb_verify_step_file_x64.restype = c_i32

    lib.pyb_solve_2d.argtypes = [
        ctypes.POINTER(_PybConstraint),
        c_u32,
        ctypes.POINTER(_PybPt2),
        c_u32,
        ctypes.POINTER(c_u32),
    ]
    lib.pyb_solve_2d.restype = c_i32

    lib.pyb_the_point_2d.argtypes = [
        ctypes.POINTER(_PybConstraint),
        c_u32,
        ctypes.POINTER(_PybPt2),
    ]
    lib.pyb_the_point_2d.restype = c_i32

    lib.pyb_valid_range_1d.argtypes = [
        ctypes.POINTER(c_i64),
        ctypes.POINTER(c_u32),
        ctypes.POINTER(c_u32),
        c_u32,
        c_i64,
        c_i64,
        c_i64,
        c_i64,
        _PRED_CB_TYPE,
        ctypes.POINTER(_PybInterval),
        c_u32,
        ctypes.POINTER(c_u32),
        ctypes.c_char_p,
        c_sz,
    ]
    lib.pyb_valid_range_1d.restype = c_i32

    lib.pyb_flint_isolate_factors_i64.argtypes = [
        ctypes.POINTER(c_i64),
        ctypes.POINTER(c_u32),
        ctypes.POINTER(c_u32),
        c_u32,
        ctypes.POINTER(_PybFlintRoot),
        c_u32,
        ctypes.POINTER(c_u32),
        ctypes.POINTER(_PybFlintRat),
        c_u32,
        ctypes.POINTER(c_u32),
    ]
    lib.pyb_flint_isolate_factors_i64.restype = c_i32

    lib.pyb_flint_buchberger_elim_i64.argtypes = [
        c_u32,
        ctypes.POINTER(_PybFlintTerm),
        ctypes.POINTER(c_u32),
        ctypes.POINTER(c_u32),
        c_u32,
        ctypes.POINTER(_PybFlintTerm),
        c_u32,
        ctypes.POINTER(c_i64),
        c_u32,
        ctypes.POINTER(_PybFlintGbInfo),
    ]
    lib.pyb_flint_buchberger_elim_i64.restype = c_i32

    lib.pyb_verified_x64_active_mask.argtypes = []
    lib.pyb_verified_x64_active_mask.restype = c_u32
    lib.pyb_verified_x64_stats.argtypes = [c_vp, ctypes.POINTER(_PybVerifiedX64Stats)]
    lib.pyb_verified_x64_stats.restype = None
    lib.pyb_verified_x64_stats_reset.argtypes = [c_vp]
    lib.pyb_verified_x64_stats_reset.restype = None

    lib.pyb_export_step_canonical_x64.argtypes = [
        c_vp,
        ctypes.POINTER(ctypes.c_uint8),
        c_sz,
        ctypes.POINTER(c_sz),
    ]
    lib.pyb_export_step_canonical_x64.restype = c_i32

    lib.pyb_check_vm2d_cell_bounds.argtypes = [ctypes.POINTER(_PybVm2dCell)]
    lib.pyb_check_vm2d_cell_bounds.restype = c_u64
    lib.pyb_check_vm2d_fiber_partition.argtypes = [
        ctypes.POINTER(_PybVm2dFiber),
        c_u64,
        c_u64,
        c_u64,
    ]
    lib.pyb_check_vm2d_fiber_partition.restype = c_u64
    lib.pyb_check_vm2d_cover_all.argtypes = [
        ctypes.POINTER(_PybVm2dFiber),
        c_u64,
        ctypes.POINTER(_PybVm2dCell),
        c_u64,
        c_u64,
        c_u64,
    ]
    lib.pyb_check_vm2d_cover_all.restype = c_u64

    lib.pyb_slvs1_expected_bytes.argtypes = [c_u64] * 6
    lib.pyb_slvs1_expected_bytes.restype = c_u64
    lib.pyb_slvs1_scratch_bytes.argtypes = [c_u64] * 4
    lib.pyb_slvs1_scratch_bytes.restype = c_u64
    lib.pyb_slvs1_check_krawczyk_iv64.argtypes = [
        ctypes.POINTER(ctypes.c_uint8),
        c_u64,
        ctypes.POINTER(ctypes.c_uint8),
        c_u64,
        ctypes.POINTER(ctypes.c_uint8),
        c_u64,
    ]
    lib.pyb_slvs1_check_krawczyk_iv64.restype = c_u64

    lib.pyb_slvs2_expected_bytes.argtypes = [c_u64] * 6
    lib.pyb_slvs2_expected_bytes.restype = c_u64
    lib.pyb_slvs2_scratch_bytes.argtypes = [c_u64] * 4
    lib.pyb_slvs2_scratch_bytes.restype = c_u64
    lib.pyb_slvs2_check_krawczyk_iv64.argtypes = [
        ctypes.POINTER(ctypes.c_uint8),
        c_u64,
        ctypes.POINTER(ctypes.c_uint8),
        c_u64,
        ctypes.POINTER(ctypes.c_uint8),
        c_u64,
    ]
    lib.pyb_slvs2_check_krawczyk_iv64.restype = c_u64
    p_fb64 = ctypes.POINTER(_PybFb64)
    lib.pyb_slvs2_ball_sin_cos.argtypes = [p_fb64, p_fb64, p_fb64]
    lib.pyb_slvs2_ball_sin_cos.restype = c_i32
    lib.pyb_slvs2_ball_asin.argtypes = [p_fb64, p_fb64]
    lib.pyb_slvs2_ball_asin.restype = c_i32
    lib.pyb_slvs2_ball_acos.argtypes = [p_fb64, p_fb64]
    lib.pyb_slvs2_ball_acos.restype = c_i32
    return lib


def _get_lib() -> ctypes.CDLL:
    if is_strict_verified_only():
        raise StrictUnsupportedError(
            "BREP_STRICT_VERIFIED_ONLY=1: legacy C11 bridge (libpybrep_bridge.so) is forbidden; "
            "only verified x86-64 libpybrep_strict.so operations are permitted"
        )
    global _LIB
    if _LIB is not None:
        return _LIB
    with _LIB_LOCK:
        if _LIB is None:
            so_path = _build.ensure_bridge_library()
            _LIB = _bind_lib(ctypes.CDLL(str(so_path)))
        return _LIB


class _CtxHandle:
    """Thread-local RAII wrapper that frees `BrepCtx` when its owning thread exits."""

    __slots__ = ("_lib", "ptr")

    def __init__(self, lib: ctypes.CDLL) -> None:
        self._lib = lib
        ptr = lib.pyb_ctx_new()
        if not ptr:
            raise MemoryError("pyb_ctx_new() returned NULL")
        self.ptr: int = int(ptr)

    def close(self) -> None:
        ptr = self.ptr
        if ptr:
            self.ptr = 0
            lib = self._lib
            if lib is not None:
                lib.pyb_ctx_free(ptr)

    def __del__(self) -> None:
        self.close()


def _get_ctx() -> int:
    handle: _CtxHandle | None = getattr(_THREAD_LOCAL, "ctx_handle", None)
    if handle is not None and handle.ptr:
        return handle.ptr
    handle = _CtxHandle(_get_lib())
    _THREAD_LOCAL.ctx_handle = handle
    return handle.ptr


def _validate_u32_cap(name: str, val: int, *, max_val: int = _U32_MAX) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an integer, got {type(val).__name__}")
    if val < 0 or val > max_val:
        raise ValueError(f"{name} must be in 0..{max_val}, got {val}")
    return val


# ============================================================================
# 3. Public Dataclasses
# ============================================================================


@dataclass(frozen=True)
class ExactPt2:
    """Exact 2D algebraic point in `Q(sqrt(d))`: `(x0 + x1*sqrt(d), y0 + y1*sqrt(d))`."""

    d: int
    x0: Fraction
    x1: Fraction
    y0: Fraction
    y1: Fraction
    dx: float
    dy: float

    @classmethod
    def from_rat(cls, x: NumberLike, y: NumberLike) -> "ExactPt2":
        rx = as_rat(x)
        ry = as_rat(y)
        return cls(
            d=1,
            x0=rx,
            x1=Fraction(0),
            y0=ry,
            y1=Fraction(0),
            dx=float(rx),
            dy=float(ry),
        )

    @property
    def is_rational(self) -> bool:
        return self.d <= 1 or (self.x1 == 0 and self.y1 == 0)

    @property
    def x_exact(self) -> str:
        return _fmt_quad_expr(self.x0, self.x1, self.d)

    @property
    def y_exact(self) -> str:
        return _fmt_quad_expr(self.y0, self.y1, self.d)

    def _to_c(self) -> _PybPt2:
        x0n, x0d = rat_to_i64_pair(self.x0)
        x1n, x1d = rat_to_i64_pair(self.x1)
        y0n, y0d = rat_to_i64_pair(self.y0)
        y1n, y1d = rat_to_i64_pair(self.y1)
        return _PybPt2(
            d=int(self.d if self.d >= 1 else 1),
            x0_num=x0n,
            x0_den=x0d,
            x1_num=x1n,
            x1_den=x1d,
            y0_num=y0n,
            y0_den=y0d,
            y1_num=y1n,
            y1_den=y1d,
            dx=float(self.dx),
            dy=float(self.dy),
        )

    @classmethod
    def _from_c(cls, raw: _PybPt2) -> "ExactPt2":
        return cls(
            d=int(raw.d),
            x0=Fraction(raw.x0_num, raw.x0_den),
            x1=Fraction(raw.x1_num, raw.x1_den),
            y0=Fraction(raw.y0_num, raw.y0_den),
            y1=Fraction(raw.y1_num, raw.y1_den),
            dx=float(raw.dx),
            dy=float(raw.dy),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "d": self.d,
            "x_exact": self.x_exact,
            "y_exact": self.y_exact,
            "dx": self.dx,
            "dy": self.dy,
            "is_rational": self.is_rational,
        }

    def __str__(self) -> str:
        return f"({self.x_exact}, {self.y_exact})"


@dataclass(frozen=True)
class RootBracket:
    """Exact isolated real algebraic root with IVT rational bracket."""

    lo: Fraction
    hi: Fraction
    is_rational: bool
    is_quad: bool = False
    quad_d: int = 1
    quad_r0: Fraction = Fraction(0)
    quad_r1: Fraction = Fraction(0)
    barrier_idx: int | None = None
    factor_mask: int = 0
    approx: float = 0.0

    @property
    def exact_str(self) -> str:
        if self.is_rational:
            return fmt_rat(self.lo)
        if self.is_quad and self.quad_d >= 2:
            return _fmt_quad_expr(self.quad_r0, self.quad_r1, self.quad_d)
        return f"root({fmt_rat(self.lo)}..{fmt_rat(self.hi)})"

    @classmethod
    def _from_pyb_root(cls, r: _PybRoot) -> "RootBracket":
        lo = Fraction(r.lo_num, r.lo_den) if r.lo_den else Fraction(0)
        hi = Fraction(r.hi_num, r.hi_den) if r.hi_den else lo
        is_rat = bool(r.is_rational)
        is_q = bool(r.is_quad)
        qd = int(r.quad_d)
        qr0 = Fraction(r.quad_r0_num, r.quad_r0_den) if r.quad_r0_den else Fraction(0)
        qr1 = Fraction(r.quad_r1_num, r.quad_r1_den) if r.quad_r1_den else Fraction(0)
        if is_rat:
            approx = float(lo)
        elif is_q and qd >= 2:
            approx = float(qr0) + float(qr1) * math.sqrt(float(qd))
        else:
            approx = 0.5 * (float(lo) + float(hi))
        bidx = None if int(r.barrier_idx) == _U64_SENTINEL else int(r.barrier_idx)
        return cls(
            lo=lo,
            hi=hi,
            is_rational=is_rat,
            is_quad=is_q,
            quad_d=qd,
            quad_r0=qr0,
            quad_r1=qr1,
            barrier_idx=bidx,
            approx=approx,
        )


@dataclass(frozen=True)
class ValidInterval:
    """One canonical interval from `#validRange`."""

    lo: Fraction
    hi: Fraction
    lo_closed: bool
    hi_closed: bool
    lo_root: RootBracket
    hi_root: RootBracket

    @property
    def text(self) -> str:
        lb = "[" if self.lo_closed else "("
        rb = "]" if self.hi_closed else ")"
        return f"{lb}{self.lo_root.exact_str}, {self.hi_root.exact_str}{rb}"

    def to_dict(self) -> dict[str, Any]:
        return {
            "lo": self.lo_root.approx,
            "hi": self.hi_root.approx,
            "lo_exact": self.lo_root.exact_str,
            "hi_exact": self.hi_root.exact_str,
            "lo_closed": self.lo_closed,
            "hi_closed": self.hi_closed,
            "text": self.text,
        }


@dataclass(frozen=True)
class ValidRangeResult:
    """Complete `#validRange` result over `[dom_lo, dom_hi]`."""

    domain: tuple[Fraction, Fraction]
    intervals: list[ValidInterval]
    formatted: str
    flint_vr_used: bool


@dataclass(frozen=True)
class FieldInfo:
    """Exact algebraic number field metadata of a `Solid`."""

    kind: int
    name: str
    degree: int
    quad_d: int
    quad_d2: int

    @classmethod
    def from_raw(cls, kind: int, deg: int, d1: int, d2: int) -> "FieldInfo":
        if kind == 0:
            name = "Q"
        elif kind == 1:
            name = "Q(sqrt(2))"
        elif kind == 2:
            name = "Q(sqrt(3))"
        elif kind == 3:
            name = "Q(sqrt(2), sqrt(3))"
        elif kind == 4:
            name = f"Q(sqrt({d1}))"
        elif kind == 5:
            name = f"Q(sqrt({d1}), sqrt({d2}))"
        elif kind == 6:
            name = f"Q(theta) [deg {deg}]"
        else:
            name = f"Field(kind={kind}, deg={deg})"
        return cls(kind=kind, name=name, degree=deg, quad_d=d1, quad_d2=d2)


@dataclass(frozen=True)
class TopologyStats:
    """Topological & algebraic invariants of an exact B-Rep `Solid`."""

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
    field: FieldInfo
    exact_vol: float
    bbox: tuple[float, float, float, float, float, float]

    def to_dict(self) -> dict[str, Any]:
        return {
            "n_faces": self.n_faces,
            "n_sheets": self.n_sheets,
            "n_gverts": self.n_gverts,
            "n_gcurves": self.n_gcurves,
            "n_tverts": self.n_tverts,
            "n_tedges": self.n_tedges,
            "n_hes": self.n_hes,
            "n_hole_rings": self.n_hole_rings,
            "euler_chi": self.euler_chi,
            "genus": self.genus,
            "field_name": self.field.name,
            "field_degree": self.field.degree,
            "field_kind": self.field.kind,
            "field_quad_d": self.field.quad_d,
            "field_quad_d2": self.field.quad_d2,
            "exact_vol": self.exact_vol,
            "bbox": list(self.bbox),
        }


@dataclass(frozen=True)
class MeshData:
    """Watertight triangulated mesh buffer ready for WebGL / Three.js."""

    positions: list[float]
    normals: list[float]
    face_ids: list[int]
    n_tris: int
    watertight_ok: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "positions": self.positions,
            "normals": self.normals,
            "face_ids": self.face_ids,
            "n_tris": self.n_tris,
            "watertight_ok": self.watertight_ok,
        }


@dataclass(frozen=True)
class StepReport:
    """ISO-10303-21 STEP AP214 export + independent watertightness report."""

    ok: bool
    path: str
    n_cartesian_points: int
    n_vertex_points: int
    n_edge_curves: int
    n_oriented_edges: int
    n_edge_loops: int
    n_advanced_faces: int
    n_closed_shells: int
    n_degenerate_edges: int
    n_naked_edges: int
    n_broken_loops: int
    n_collapsed_verts: int
    fail_reason: str
    step_verified_x64: bool = False
    step_export_v2_used: bool = False
    schema: str = "ap214"
    x64_err_code: int = 0


@dataclass(frozen=True)
class FaceQueryResult:
    """Result of `top_face()` or `touch_face()`."""

    valid: bool
    face_id: int
    surf_id: int
    origin: tuple[float, float, float]
    ax_u: tuple[float, float, float]
    ax_v: tuple[float, float, float]
    normal: tuple[float, float, float]
    plane_d: float
    z_approx: float


@dataclass(frozen=True)
class LineQueryResult:
    """Result of `touch_line()`."""

    valid: bool
    unique: bool
    p0: tuple[float, float, float]
    p1: tuple[float, float, float]
    direction: tuple[float, float, float]


@dataclass(frozen=True)
class Constraint2D:
    """Exact 2D algebraic constraint descriptor for `solve_2d` / `the_point_2d`."""

    kind: int
    params: tuple[Fraction, ...]

    def _to_c(self) -> _PybConstraint:
        nums = (ctypes.c_int64 * 6)()
        dens = (ctypes.c_int64 * 6)()
        for i, p in enumerate(self.params):
            n, d = rat_to_i64_pair(p)
            nums[i] = n
            dens[i] = d
        for i in range(len(self.params), 6):
            nums[i] = 0
            dens[i] = 1
        return _PybConstraint(kind=int(self.kind), pad=0, num=nums, den=dens)


# ============================================================================
# 4. 2D Constraint Builders & Exact Algebraic Solvers
# ============================================================================


def line_eq(a: NumberLike, b: NumberLike, c: NumberLike) -> Constraint2D:
    """`a*x + b*y + c == 0`."""
    return Constraint2D(BQ_C_LINE_EQ, (as_rat(a), as_rat(b), as_rat(c)))


def circle_eq(
    cx: NumberLike,
    cy: NumberLike,
    r2: NumberLike | None = None,
    *,
    r: NumberLike | None = None,
) -> Constraint2D:
    """`(x - cx)^2 + (y - cy)^2 == r2` (or `r**2` if keyword `r=` is given)."""
    if r is not None and r2 is not None:
        raise ValueError("Specify either r2 or r, not both")
    if r is not None:
        rr = as_rat(r)
        r2_val = rr * rr
    elif r2 is not None:
        r2_val = as_rat(r2)
    else:
        raise ValueError("circle_eq requires r2 (or keyword r)")
    return Constraint2D(BQ_C_CIRCLE_EQ, (as_rat(cx), as_rat(cy), r2_val))


def left_of(a: tuple[NumberLike, NumberLike], b: tuple[NumberLike, NumberLike]) -> Constraint2D:
    return Constraint2D(BQ_C_LEFT_OF, (as_rat(a[0]), as_rat(a[1]), as_rat(b[0]), as_rat(b[1])))


def right_of(a: tuple[NumberLike, NumberLike], b: tuple[NumberLike, NumberLike]) -> Constraint2D:
    return Constraint2D(BQ_C_RIGHT_OF, (as_rat(a[0]), as_rat(a[1]), as_rat(b[0]), as_rat(b[1])))


def between(a: tuple[NumberLike, NumberLike], b: tuple[NumberLike, NumberLike]) -> Constraint2D:
    return Constraint2D(BQ_C_BETWEEN, (as_rat(a[0]), as_rat(a[1]), as_rat(b[0]), as_rat(b[1])))


def same_side(
    a: tuple[NumberLike, NumberLike],
    b: tuple[NumberLike, NumberLike],
    ref: tuple[NumberLike, NumberLike],
) -> Constraint2D:
    return Constraint2D(
        BQ_C_SAME_SIDE,
        (as_rat(a[0]), as_rat(a[1]), as_rat(b[0]), as_rat(b[1]), as_rat(ref[0]), as_rat(ref[1])),
    )


def halfspace_gt(a: NumberLike, b: NumberLike, c: NumberLike) -> Constraint2D:
    return Constraint2D(BQ_C_HALFSPACE_GT, (as_rat(a), as_rat(b), as_rat(c)))


def halfspace_ge(a: NumberLike, b: NumberLike, c: NumberLike) -> Constraint2D:
    return Constraint2D(BQ_C_HALFSPACE_GE, (as_rat(a), as_rat(b), as_rat(c)))


def halfspace_lt(a: NumberLike, b: NumberLike, c: NumberLike) -> Constraint2D:
    return Constraint2D(BQ_C_HALFSPACE_LT, (as_rat(a), as_rat(b), as_rat(c)))


def halfspace_le(a: NumberLike, b: NumberLike, c: NumberLike) -> Constraint2D:
    return Constraint2D(BQ_C_HALFSPACE_LE, (as_rat(a), as_rat(b), as_rat(c)))


def solve_2d(constraints: Sequence[Constraint2D], max_pts: int = 16) -> list[ExactPt2]:
    """Solve a 2D algebraic constraint system exactly over `Q(sqrt(d))`."""
    max_pts = _validate_u32_cap("max_pts", max_pts)
    lib = _get_lib()
    n_cs = len(constraints)
    arr = (_PybConstraint * max(1, n_cs))()
    for i, c in enumerate(constraints):
        arr[i] = c._to_c()
    pts_buf = (_PybPt2 * max(1, max_pts))()
    n_out = ctypes.c_uint32(0)
    ok = lib.pyb_solve_2d(
        arr if n_cs > 0 else None,
        n_cs,
        pts_buf,
        max_pts,
        ctypes.byref(n_out),
    )
    if not ok:
        raise ValueError("2D constraint system is underconstrained, infinite, or degenerate")
    count = min(int(n_out.value), max_pts)
    return [ExactPt2._from_c(pts_buf[i]) for i in range(count)]


def the_point_2d(constraints: Sequence[Constraint2D]) -> ExactPt2:
    """Solve a 2D constraint system and fail closed unless a UNIQUE exact point exists."""
    lib = _get_lib()
    n_cs = len(constraints)
    arr = (_PybConstraint * max(1, n_cs))()
    for i, c in enumerate(constraints):
        arr[i] = c._to_c()
    pt_out = _PybPt2()
    ok = lib.pyb_the_point_2d(arr if n_cs > 0 else None, n_cs, ctypes.byref(pt_out))
    if not ok:
        raise ValueError("2D constraint system does not admit a unique exact solution")
    return ExactPt2._from_c(pt_out)


def _pack_poly_i64_list(
    polys: Sequence[Sequence[int]],
) -> tuple[Any, Any, Any, int]:
    flat: list[int] = []
    offsets: list[int] = []
    degs: list[int] = []
    for poly in polys:
        if not poly:
            raise ValueError("Polynomial coefficient list must be non-empty")
        offsets.append(len(flat))
        degs.append(len(poly) - 1)
        for c in poly:
            ci = int(c)
            if ci < _I64_MIN or ci > _I64_MAX:
                raise OverflowError(f"Coefficient {ci} overflows int64_t")
            flat.append(ci)
    n = len(polys)
    if n == 0:
        return None, None, None, 0
    c_flat = (ctypes.c_int64 * len(flat))(*flat)
    c_off = (ctypes.c_uint32 * n)(*offsets)
    c_deg = (ctypes.c_uint32 * n)(*degs)
    return c_flat, c_off, c_deg, n


def valid_range_1d(
    barriers: Sequence[Sequence[int]],
    dom_lo: NumberLike,
    dom_hi: NumberLike,
    pred: Callable[[Fraction], bool],
    max_ivs: int = 64,
) -> ValidRangeResult:
    """Compute exact canonical `#validRange` intervals over `[dom_lo, dom_hi]`."""
    max_ivs = _validate_u32_cap("max_ivs", max_ivs)
    lib = _get_lib()
    lo_r = as_rat(dom_lo)
    hi_r = as_rat(dom_hi)
    lo_n, lo_d = rat_to_i64_pair(lo_r)
    hi_n, hi_d = rat_to_i64_pair(hi_r)
    c_flat, c_off, c_deg, n_b = _pack_poly_i64_list(barriers)

    cb_err: list[BaseException] = []

    def _cb(num: int, den: int) -> int:
        try:
            return 1 if pred(Fraction(num, den)) else 0
        except BaseException as exc:
            cb_err.append(exc)
            return 0

    c_cb = _PRED_CB_TYPE(_cb)
    ivs_buf = (_PybInterval * max(1, max_ivs))()
    n_ivs = ctypes.c_uint32(0)
    fmt_buf = ctypes.create_string_buffer(1024)

    ok = lib.pyb_valid_range_1d(
        c_flat,
        c_off,
        c_deg,
        n_b,
        lo_n,
        lo_d,
        hi_n,
        hi_d,
        c_cb,
        ivs_buf,
        max_ivs,
        ctypes.byref(n_ivs),
        fmt_buf,
        len(fmt_buf),
    )
    if cb_err:
        raise cb_err[0]
    if not ok:
        raise ValueError(f"valid_range_1d failed on domain [{lo_r}, {hi_r}]")

    intervals: list[ValidInterval] = []
    for i in range(min(int(n_ivs.value), max_ivs)):
        raw = ivs_buf[i]
        intervals.append(
            ValidInterval(
                lo=Fraction(raw.lo_num, raw.lo_den),
                hi=Fraction(raw.hi_num, raw.hi_den),
                lo_closed=bool(raw.lo_closed),
                hi_closed=bool(raw.hi_closed),
                lo_root=RootBracket._from_pyb_root(raw.lo_root),
                hi_root=RootBracket._from_pyb_root(raw.hi_root),
            )
        )
    flint_used = bool(lib.pyb_capabilities() & _CAP_FLINT_VR)
    return ValidRangeResult(
        domain=(lo_r, hi_r),
        intervals=intervals,
        formatted=fmt_buf.value.decode("utf-8", errors="replace"),
        flint_vr_used=flint_used,
    )


def flint_isolate_factors(
    factors: Sequence[Sequence[int]],
    max_roots: int = 128,
) -> dict[str, Any]:
    """Direct LeanQbe-verified FLINT `QqbarCert` multi-factor root isolation."""
    max_roots = _validate_u32_cap("max_roots", max_roots, max_val=_U32_MAX - 1)
    lib = _get_lib()
    if not (lib.pyb_capabilities() & _CAP_FLINT_VR):
        raise RuntimeError("FLINT valid_range archive is not linked into bridge library")

    c_flat, c_off, c_deg, n_f = _pack_poly_i64_list(factors)
    roots_buf = (_PybFlintRoot * max(1, max_roots))()
    samples_buf = (_PybFlintRat * max(2, max_roots + 1))()
    n_roots = ctypes.c_uint32(0)
    n_samples = ctypes.c_uint32(0)

    rc = lib.pyb_flint_isolate_factors_i64(
        c_flat,
        c_off,
        c_deg,
        n_f,
        roots_buf,
        max_roots,
        ctypes.byref(n_roots),
        samples_buf,
        max_roots + 1,
        ctypes.byref(n_samples),
    )
    if rc != 1:
        raise RuntimeError(f"flint_vr_isolate_factors_i64 failed with code {rc}")

    roots: list[RootBracket] = []
    for i in range(min(int(n_roots.value), max_roots)):
        r = roots_buf[i]
        lo = Fraction(r.lo.num, r.lo.den) if r.lo.exact_i64 and r.lo.den else as_rat(r.lo.approx)
        hi = Fraction(r.hi.num, r.hi.den) if r.hi.exact_i64 and r.hi.den else as_rat(r.hi.approx)
        roots.append(
            RootBracket(
                lo=lo,
                hi=hi,
                is_rational=bool(r.is_exact_rat),
                is_quad=False,
                quad_d=1,
                factor_mask=int(r.factor_mask),
                approx=float(r.mid_f64),
            )
        )

    samples: list[Fraction] = []
    for i in range(min(int(n_samples.value), max_roots + 1)):
        s = samples_buf[i]
        samples.append(Fraction(s.num, s.den) if s.exact_i64 and s.den else as_rat(s.approx))

    return {
        "roots": roots,
        "samples": samples,
        "n_roots": len(roots),
        "n_samples": len(samples),
        "flint_vr_used": True,
    }


def flint_buchberger_elim(
    nvars: int,
    generators: Sequence[Sequence[tuple[int, Sequence[int]]]],
    probe: Sequence[tuple[int, Sequence[int]]] | None = None,
    max_uni_deg: int = 16,
) -> dict[str, Any]:
    """Direct LeanQbe-verified FLINT lex Groebner basis & univariate elimination."""
    max_uni_deg = _validate_u32_cap("max_uni_deg", max_uni_deg, max_val=_U32_MAX - 1)
    lib = _get_lib()
    if not (lib.pyb_capabilities() & _CAP_FLINT_VR):
        raise RuntimeError("FLINT valid_range archive is not linked into bridge library")
    if isinstance(nvars, bool) or not isinstance(nvars, int) or nvars < 1 or nvars > 4:
        raise ValueError("nvars must be in 1..4")
    if not generators:
        raise ValueError("generators must be non-empty")

    def _make_term(coeff: int, exps: Sequence[int]) -> _PybFlintTerm:
        if isinstance(coeff, bool) or not isinstance(coeff, int):
            raise ValueError(f"Term coefficient must be an int, got {type(coeff).__name__}")
        if coeff < _I64_MIN or coeff > _I64_MAX:
            raise ValueError(f"Term coefficient {coeff} overflows int64_t")
        if len(exps) > 4:
            raise ValueError("Exponent tuple length must be <= 4")
        e_arr = (ctypes.c_uint32 * 4)(0, 0, 0, 0)
        for i, e in enumerate(exps):
            if isinstance(e, bool) or not isinstance(e, int):
                raise ValueError(f"Exponent must be an int, got {type(e).__name__}")
            if e < 0 or e > _U32_MAX:
                raise ValueError(f"Exponent {e} out of uint32_t range 0..{_U32_MAX}")
            e_arr[i] = e
        return _PybFlintTerm(coeff=coeff, exp=e_arr)

    flat_terms: list[_PybFlintTerm] = []
    gen_offsets: list[int] = []
    gen_lens: list[int] = []
    for gen in generators:
        gen_offsets.append(len(flat_terms))
        gen_lens.append(len(gen))
        for coeff, exps in gen:
            flat_terms.append(_make_term(coeff, exps))

    c_terms = (_PybFlintTerm * max(1, len(flat_terms)))(*flat_terms)
    c_off = (ctypes.c_uint32 * len(generators))(*gen_offsets)
    c_len = (ctypes.c_uint32 * len(generators))(*gen_lens)

    c_probe = None
    n_probe = 0
    if probe:
        probe_list = [_make_term(c, e) for c, e in probe]
        c_probe = (_PybFlintTerm * len(probe_list))(*probe_list)
        n_probe = len(probe_list)

    uni_buf = (ctypes.c_int64 * (max_uni_deg + 1))()
    info = _PybFlintGbInfo()
    rc = lib.pyb_flint_buchberger_elim_i64(
        int(nvars),
        c_terms,
        c_off,
        c_len,
        len(generators),
        c_probe,
        n_probe,
        uni_buf,
        int(max_uni_deg),
        ctypes.byref(info),
    )
    if rc != 1:
        raise RuntimeError(f"flint_vr_buchberger_elim_i64 failed with code {rc}")

    uni_coeffs: list[int] | None = None
    if info.has_uni_poly:
        uni_coeffs = [int(uni_buf[i]) for i in range(int(info.uni_deg) + 1)]
    return {
        "is_unit_ideal": bool(info.is_unit_ideal),
        "probe_in_ideal": bool(info.probe_in_ideal),
        "gb_len": int(info.gb_len),
        "has_uni_poly": bool(info.has_uni_poly),
        "uni_deg": int(info.uni_deg) if info.has_uni_poly else None,
        "uni_coeffs": uni_coeffs,
    }


def orient3d_i64(
    a: tuple[int, int, int],
    b: tuple[int, int, int],
    c: tuple[int, int, int],
    d: tuple[int, int, int],
) -> int:
    """Exact Tier -1 3D orientation predicate (`-1`, `0`, `+1`) over `int64_t`."""
    lib = _get_lib()
    return int(
        lib.pyb_orient3d_i64(
            a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2], d[0], d[1], d[2]
        )
    )


def quad_sgn(a: NumberLike, b: NumberLike, d: int) -> int:
    """Exact sign in `{-1, 0, +1}` of `a + b*sqrt(d)` with zero rounding error."""
    lib = _get_lib()
    an, ad = rat_to_i64_pair(a)
    bn, bd = rat_to_i64_pair(b)
    return int(lib.pyb_quad_sgn_i64(an, ad, bn, bd, int(d)))


def backend_info() -> dict[str, Any]:
    """Return active backend capabilities and compiled library metadata."""
    if is_strict_verified_only():
        return _sb.strict_backend_info()
    lib = _get_lib()
    caps = int(lib.pyb_capabilities())
    max_deg = int(lib.pyb_max_field_deg())
    x64_mask = int(lib.pyb_verified_x64_active_mask())
    info = _build.get_build_info()
    return {
        "capabilities": caps,
        "brep_core": bool(caps & _CAP_BREP_CORE),
        "flint_vr_active": bool(caps & _CAP_FLINT_VR),
        "flint_solve_active": bool(caps & _CAP_FLINT_SOLVE),
        "nf_primitive_active": bool(caps & _CAP_NF_PRIMITIVE),
        "max_field_deg": max_deg,
        "verified_x64_active": bool(x64_mask != 0),
        "verified_x64_active_mask": x64_mask,
        "verified_x64_images": {
            "pure_gpr_full": bool(x64_mask & (1 << 0)),
            "constraints_solve": bool(x64_mask & (1 << 1)),
            "step_export": bool(x64_mask & (1 << 2)),
            "validmap2d_cert": bool(x64_mask & (1 << 3)),
            "slvs1_krawczyk": bool(x64_mask & (1 << 4)),
            "rur_nfp": bool(x64_mask & (1 << 5)),
            "slvs2_krawczyk": bool(x64_mask & (1 << 6)),
            "step_verify": bool(x64_mask & (1 << 7)),
        },
        "so_path": info.get("so_path"),
        "flint_archive": info.get("flint_archive"),
        "cache_dir": info.get("cache_dir"),
        "bridge_hash": info.get("bridge_hash"),
        "cache_hit": info.get("cache_hit"),
    }


def verified_x64_stats() -> dict[str, Any]:
    """Return live verified x86-64 machine-code symbol invocation statistics."""
    if is_strict_verified_only():
        return _sb.strict_x64_stats()
    lib = _get_lib()
    ctx = _get_ctx()
    st = _PybVerifiedX64Stats()
    lib.pyb_verified_x64_stats(ctx, ctypes.byref(st))
    return {
        "active_mask": int(st.active_mask),
        "total_distinct_syms": int(st.total_distinct_syms),
        "total_calls": int(st.total_calls),
        "pure_gpr_full": {
            "active": bool(st.active_mask & (1 << 0)),
            "fn_mask": int(st.pure_gpr_fn_mask),
            "distinct_syms": int(st.pure_gpr_distinct),
            "calls": int(st.pure_gpr_calls),
        },
        "constraints_solve": {
            "active": bool(st.active_mask & (1 << 1)),
            "fn_mask": int(st.cs_fn_mask),
            "distinct_syms": int(st.cs_distinct),
            "calls": int(st.cs_calls),
            "fallbacks": int(st.cs_fallbacks),
        },
        "step_export": {
            "active": bool(st.active_mask & (1 << 2)),
            "fn_mask": int(st.step_fn_mask),
            "distinct_syms": int(st.step_distinct),
            "calls": int(st.step_calls),
        },
        "validmap2d_cert": {
            "active": bool(st.active_mask & (1 << 3)),
            "fn_mask": int(st.vm2d_fn_mask),
            "distinct_syms": int(st.vm2d_distinct),
            "calls": int(st.vm2d_calls),
        },
        "slvs1_krawczyk": {
            "active": bool(st.active_mask & (1 << 4)),
            "fn_mask": int(st.slvs1_fn_mask),
            "distinct_syms": int(st.slvs1_distinct),
            "calls": int(st.slvs1_calls),
        },
        "rur_nfp": {
            "active": bool(st.active_mask & (1 << 5)),
        },
        "slvs2_krawczyk": {
            "active": bool(st.active_mask & (1 << 6)),
            "fn_mask": int(st.slvs2_fn_mask),
            "distinct_syms": int(st.slvs2_distinct),
            "calls": int(st.slvs2_calls),
        },
        "step_verify": {
            "active": bool(st.active_mask & (1 << 7)),
            "fn_mask": int(st.stepv_fn_mask),
            "distinct_syms": int(st.stepv_distinct),
            "calls": int(st.stepv_calls),
        },
    }


def _require_uint_range(val: Any, name: str, max_val: int) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be a non-bool integer, got {type(val).__name__}")
    if val < 0 or val > max_val:
        raise ValueError(f"{name} out of range [0, {max_val}]: {val}")
    return val


def reset_verified_x64_stats() -> None:
    """Reset live verified x86-64 machine-code invocation counters."""
    if is_strict_verified_only():
        _sb.reset_strict_x64_stats()
        return
    lib = _get_lib()
    ctx = _get_ctx()
    lib.pyb_verified_x64_stats_reset(ctx)


def check_vm2d_cell_bounds(
    u_lo: int,
    u_hi: int,
    v_lo: int,
    v_hi: int,
    u_sample: int,
    v_sample: int,
    fiber_idx: int,
    status: int,
    sample_valid: int,
    barriers_nonzero: int = 1,
) -> bool:
    """Invoke kernel-verified x86-64 `bq_check_vm2d_cell_bounds` live on silicon."""
    lib = _get_lib()
    cell = _PybVm2dCell(
        u_lo=_require_uint_range(u_lo, "u_lo", 0xFFFFFFFF),
        u_hi=_require_uint_range(u_hi, "u_hi", 0xFFFFFFFF),
        v_lo=_require_uint_range(v_lo, "v_lo", 0xFFFFFFFF),
        v_hi=_require_uint_range(v_hi, "v_hi", 0xFFFFFFFF),
        u_sample=_require_uint_range(u_sample, "u_sample", 0xFFFFFFFF),
        v_sample=_require_uint_range(v_sample, "v_sample", 0xFFFFFFFF),
        fiber_idx=_require_uint_range(fiber_idx, "fiber_idx", 0xFFFFFFFF),
        status=_require_uint_range(status, "status", 0xFFFFFFFF),
        sample_valid=_require_uint_range(sample_valid, "sample_valid", 0xFFFFFFFF),
        barriers_nonzero=_require_uint_range(barriers_nonzero, "barriers_nonzero", 0xFFFFFFFF),
    )
    return int(lib.pyb_check_vm2d_cell_bounds(ctypes.byref(cell))) == 1


def check_vm2d_cover(
    fibers: Sequence[tuple[int, int, int, int]],
    cells: Sequence[tuple[int, int, int, int, int, int, int, int, int, int]],
    dom_u: tuple[int, int],
    dom_v: tuple[int, int],
) -> bool:
    """Invoke kernel-verified x86-64 `#validMap2D` fiber partition & 2D cover checkers live."""
    lib = _get_lib()
    if not fibers or not cells:
        return False
    du0 = _require_uint_range(dom_u[0], "dom_u[0]", 0xFFFFFFFF)
    du1 = _require_uint_range(dom_u[1], "dom_u[1]", 0xFFFFFFFF)
    dv0 = _require_uint_range(dom_v[0], "dom_v[0]", 0xFFFFFFFF)
    dv1 = _require_uint_range(dom_v[1], "dom_v[1]", 0xFFFFFFFF)
    c_fibers = (_PybVm2dFiber * len(fibers))(
        *(
            _PybVm2dFiber(
                _require_uint_range(a, "fiber.u_lo", 0xFFFFFFFF),
                _require_uint_range(b, "fiber.u_hi", 0xFFFFFFFF),
                _require_uint_range(s, "fiber.u_sample", 0xFFFFFFFF),
                _require_uint_range(p, "fiber.proj_nonzero", 0xFFFFFFFF),
            )
            for a, b, s, p in fibers
        )
    )
    c_cells = (_PybVm2dCell * len(cells))(
        *(
            _PybVm2dCell(
                _require_uint_range(ul, "cell.u_lo", 0xFFFFFFFF),
                _require_uint_range(uh, "cell.u_hi", 0xFFFFFFFF),
                _require_uint_range(vl, "cell.v_lo", 0xFFFFFFFF),
                _require_uint_range(vh, "cell.v_hi", 0xFFFFFFFF),
                _require_uint_range(us, "cell.u_sample", 0xFFFFFFFF),
                _require_uint_range(vs, "cell.v_sample", 0xFFFFFFFF),
                _require_uint_range(fi, "cell.fiber_idx", 0xFFFFFFFF),
                _require_uint_range(st, "cell.status", 0xFFFFFFFF),
                _require_uint_range(sv, "cell.sample_valid", 0xFFFFFFFF),
                _require_uint_range(bnz, "cell.barriers_nonzero", 0xFFFFFFFF),
            )
            for ul, uh, vl, vh, us, vs, fi, st, sv, bnz in cells
        )
    )
    ok_f = int(lib.pyb_check_vm2d_fiber_partition(c_fibers, len(fibers), du0, du1))
    if ok_f != 1:
        return False
    ok_c = int(lib.pyb_check_vm2d_cover_all(c_fibers, len(fibers), c_cells, len(cells), dv0, dv1))
    return ok_c == 1


def slvs1_expected_bytes(
    flags: int, n_vars: int, m_eqs: int, n_nodes: int, n_consts: int, n_guards: int
) -> int:
    """Invoke kernel-verified x86-64 `slvs1_expected_bytes` live on silicon."""
    lib = _get_lib()
    u64_max = (1 << 64) - 1
    return int(
        lib.pyb_slvs1_expected_bytes(
            _require_uint_range(flags, "flags", u64_max),
            _require_uint_range(n_vars, "n_vars", u64_max),
            _require_uint_range(m_eqs, "m_eqs", u64_max),
            _require_uint_range(n_nodes, "n_nodes", u64_max),
            _require_uint_range(n_consts, "n_consts", u64_max),
            _require_uint_range(n_guards, "n_guards", u64_max),
        )
    )


def slvs1_scratch_bytes(flags: int, n_vars: int, m_eqs: int, n_nodes: int) -> int:
    """Invoke kernel-verified x86-64 `slvs1_scratch_bytes` live on silicon."""
    lib = _get_lib()
    u64_max = (1 << 64) - 1
    return int(
        lib.pyb_slvs1_scratch_bytes(
            _require_uint_range(flags, "flags", u64_max),
            _require_uint_range(n_vars, "n_vars", u64_max),
            _require_uint_range(m_eqs, "m_eqs", u64_max),
            _require_uint_range(n_nodes, "n_nodes", u64_max),
        )
    )


def slvs1_check_krawczyk(in_bytes: bytes, scr_len: int, out_len: int = 48) -> tuple[int, bytes]:
    """Invoke kernel-verified x86-64 `slvs1_check_krawczyk_iv64` live on silicon."""
    if not isinstance(in_bytes, (bytes, bytearray)):
        raise ValueError(f"in_bytes must be bytes or bytearray, got {type(in_bytes).__name__}")
    scr_n = _require_uint_range(scr_len, "scr_len", 64 * 1024 * 1024)
    out_n = _require_uint_range(out_len, "out_len", 64 * 1024 * 1024)
    lib = _get_lib()
    raw = bytes(in_bytes)
    in_buf = (ctypes.c_uint8 * max(1, len(raw))).from_buffer_copy(raw if raw else b"\x00")
    scr_buf = (ctypes.c_uint8 * max(1, scr_n))()
    out_buf = (ctypes.c_uint8 * max(1, out_n))()
    rc = int(
        lib.pyb_slvs1_check_krawczyk_iv64(in_buf, len(raw), scr_buf, scr_n, out_buf, out_n)
    )
    return rc, bytes(out_buf[:out_n])


def solve_poly_system(sys_obj: Any) -> Any:
    """General 0-D semi-algebraic polynomial system solver (delegates to `solve_v02`)."""
    return flint_solve_system(sys_obj)


# ============================================================================
# 5. Solid (Owned Opaque BrepShell Handle)
# ============================================================================


def _unwrap_solid(other: Union["Solid", "Workplane"]) -> "Solid":
    if isinstance(other, Solid):
        return other
    if isinstance(other, Workplane):
        return other.val()
    raise TypeError(f"Expected Solid or Workplane, got {type(other).__name__}")


def _ensure_ccw_poly(pts: Sequence[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
    area2 = Fraction(0)
    n = len(pts)
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        area2 += x0 * y1 - x1 * y0
    if area2 == 0:
        raise ValueError("Degenerate zero-area polygon")
    return list(pts) if area2 > 0 else list(reversed(pts))


class Solid:
    """Owned handle to an exact algebraic `BrepShell` (or strict verified `PybsShell`)."""

    __slots__ = ("_ptr", "_strict")

    def __init__(self, ptr: int, *, _strict: bool = False) -> None:
        if not ptr:
            raise ValueError("Cannot construct Solid from NULL pointer")
        self._ptr: int | None = int(ptr)
        self._strict: bool = bool(_strict)

    def _require_ptr(self) -> int:
        if not self._ptr:
            raise RuntimeError("Solid handle has already been closed")
        return self._ptr

    def close(self) -> None:
        ptr = self._ptr
        if ptr:
            self._ptr = None
            if self._strict:
                if _sb._STRICT_LIB is not None:
                    _sb._STRICT_LIB.pybs_shell_free(ptr)
            elif _LIB is not None:
                _LIB.pyb_shell_free(ptr)

    def __enter__(self) -> "Solid":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass

    @classmethod
    def make_box(
        cls,
        x0: NumberLike,
        y0: NumberLike,
        z0: NumberLike,
        x1: NumberLike,
        y1: NumberLike,
        z1: NumberLike,
    ) -> "Solid":
        vals = [
            *rat_to_i64_pair(x0),
            *rat_to_i64_pair(y0),
            *rat_to_i64_pair(z0),
            *rat_to_i64_pair(x1),
            *rat_to_i64_pair(y1),
            *rat_to_i64_pair(z1),
        ]
        if is_strict_verified_only():
            ptr = _sb.get_strict_lib().pybs_make_box_rat(*vals)
            if not ptr:
                raise ValueError(f"Degenerate box [{x0},{x1}] x [{y0},{y1}] x [{z0},{z1}]")
            return cls(ptr, _strict=True)
        lib = _get_lib()
        ptr = lib.pyb_make_box_rat(*vals)
        if not ptr:
            raise ValueError(f"Degenerate box [{x0},{x1}] x [{y0},{y1}] x [{z0},{z1}]")
        return cls(ptr)

    @classmethod
    def make_cylinder(
        cls,
        cx: NumberLike,
        cy: NumberLike,
        z0: NumberLike,
        z1: NumberLike,
        radius: NumberLike,
    ) -> "Solid":
        if is_strict_verified_only():
            rcx, rcy, rz0, rz1, rr = as_rat(cx), as_rat(cy), as_rat(z0), as_rat(z1), as_rat(radius)
            if any(v.denominator != 1 for v in (rcx, rcy, rz0, rz1, rr)):
                raise StrictUnsupportedError("Strict analytic cylinder requires integer parameters")
            ptr = _sb.get_strict_lib().pybs_make_cyl_z_analytic(
                rcx.numerator, rcy.numerator, rz0.numerator, rz1.numerator, rr.numerator
            )
            if not ptr:
                raise ValueError(f"Degenerate strict cylinder at ({cx},{cy}), z=[{z0},{z1}], r={radius}")
            return cls(ptr, _strict=True)
        lib = _get_lib()
        vals = [
            *rat_to_i64_pair(cx),
            *rat_to_i64_pair(cy),
            *rat_to_i64_pair(z0),
            *rat_to_i64_pair(z1),
            *rat_to_i64_pair(radius),
        ]
        ptr = lib.pyb_make_cyl_z_rat(*vals)
        if not ptr:
            raise ValueError(f"Degenerate cylinder at ({cx},{cy}), z=[{z0},{z1}], r={radius}")
        return cls(ptr)

    @classmethod
    def make_cylinder_at(
        cls,
        center: ExactPt2,
        z0: NumberLike,
        z1: NumberLike,
        radius: NumberLike,
    ) -> "Solid":
        if is_strict_verified_only():
            if not center.is_rational:
                raise StrictUnsupportedError("Strict analytic cylinder requires rational/integer center")
            return cls.make_cylinder(center.x0, center.y0, z0, z1, radius)
        lib = _get_lib()
        c_pt = center._to_c()
        vals = [*rat_to_i64_pair(z0), *rat_to_i64_pair(z1), *rat_to_i64_pair(radius)]
        ptr = lib.pyb_make_cyl_z_pt2(ctypes.byref(c_pt), *vals)
        if not ptr:
            raise ValueError(f"Degenerate cylinder at {center}, z=[{z0},{z1}], r={radius}")
        return cls(ptr)

    @classmethod
    def make_cone(
        cls,
        cx: NumberLike,
        cy: NumberLike,
        z0: NumberLike,
        z1: NumberLike,
        r0: NumberLike,
        r1: NumberLike,
    ) -> "Solid":
        lib = _get_lib()
        vals = [
            *rat_to_i64_pair(cx),
            *rat_to_i64_pair(cy),
            *rat_to_i64_pair(z0),
            *rat_to_i64_pair(z1),
            *rat_to_i64_pair(r0),
            *rat_to_i64_pair(r1),
        ]
        ptr = lib.pyb_make_cone_z_rat(*vals)
        if not ptr:
            raise ValueError(f"Degenerate cone at ({cx},{cy}), z=[{z0},{z1}], r=({r0},{r1})")
        return cls(ptr)

    @classmethod
    def make_cone_at(
        cls,
        center: ExactPt2,
        z0: NumberLike,
        z1: NumberLike,
        r0: NumberLike,
        r1: NumberLike,
    ) -> "Solid":
        lib = _get_lib()
        c_pt = center._to_c()
        vals = [
            *rat_to_i64_pair(z0),
            *rat_to_i64_pair(z1),
            *rat_to_i64_pair(r0),
            *rat_to_i64_pair(r1),
        ]
        ptr = lib.pyb_make_cone_z_pt2(ctypes.byref(c_pt), *vals)
        if not ptr:
            raise ValueError(f"Degenerate cone at {center}, z=[{z0},{z1}], r=({r0},{r1})")
        return cls(ptr)

    @classmethod
    def make_countersink_at(
        cls,
        center: ExactPt2,
        z_bot: NumberLike,
        z_cs_bot: NumberLike,
        z_top: NumberLike,
        r_bore: NumberLike,
        r_top: NumberLike,
    ) -> "Solid":
        lib = _get_lib()
        ctx = _get_ctx()
        c_pt = center._to_c()
        vals = [
            *rat_to_i64_pair(z_bot),
            *rat_to_i64_pair(z_cs_bot),
            *rat_to_i64_pair(z_top),
            *rat_to_i64_pair(r_bore),
            *rat_to_i64_pair(r_top),
        ]
        ptr = lib.pyb_make_countersink_pt2(ctx, ctypes.byref(c_pt), *vals)
        if not ptr:
            raise BooleanError(f"Failed to construct countersink hole at {center}")
        return cls(ptr)

    @classmethod
    def make_sphere(
        cls,
        cx: NumberLike,
        cy: NumberLike,
        cz: NumberLike,
        radius: NumberLike,
    ) -> "Solid":
        if is_strict_verified_only():
            rcx, rcy, rcz, rr = as_rat(cx), as_rat(cy), as_rat(cz), as_rat(radius)
            if any(v.denominator != 1 for v in (rcx, rcy, rcz, rr)):
                raise StrictUnsupportedError("Strict analytic sphere requires integer parameters")
            ptr = _sb.get_strict_lib().pybs_make_sphere_analytic(
                rcx.numerator, rcy.numerator, rcz.numerator, rr.numerator
            )
            if not ptr:
                raise ValueError(f"Degenerate strict sphere at ({cx},{cy},{cz}), r={radius}")
            return cls(ptr, _strict=True)
        lib = _get_lib()
        vals = [
            *rat_to_i64_pair(cx),
            *rat_to_i64_pair(cy),
            *rat_to_i64_pair(cz),
            *rat_to_i64_pair(radius),
        ]
        ptr = lib.pyb_make_sphere_rat(*vals)
        if not ptr:
            raise ValueError(f"Degenerate sphere at ({cx},{cy},{cz}), r={radius}")
        return cls(ptr)

    @classmethod
    def make_extruded_poly(
        cls,
        pts: Sequence[tuple[NumberLike, NumberLike]],
        z0: NumberLike,
        z1: NumberLike,
    ) -> "Solid":
        if len(pts) < 3:
            raise ValueError("Polygon extrusion requires at least 3 vertices")
        rat_pts = [(as_rat(p[0]), as_rat(p[1])) for p in pts]
        ccw = _ensure_ccw_poly(rat_pts)
        n = len(ccw)
        xn = (ctypes.c_int64 * n)()
        xd = (ctypes.c_int64 * n)()
        yn = (ctypes.c_int64 * n)()
        yd = (ctypes.c_int64 * n)()
        for i, (px, py) in enumerate(ccw):
            xn[i], xd[i] = rat_to_i64_pair(px)
            yn[i], yd[i] = rat_to_i64_pair(py)
        z0n, z0d = rat_to_i64_pair(z0)
        z1n, z1d = rat_to_i64_pair(z1)
        if is_strict_verified_only():
            ptr = _sb.get_strict_lib().pybs_make_extruded_poly_z_rat(
                xn, xd, yn, yd, n, z0n, z0d, z1n, z1d
            )
            if not ptr:
                raise ValueError("Degenerate strict extruded polygon")
            return cls(ptr, _strict=True)
        lib = _get_lib()
        ptr = lib.pyb_make_extruded_poly_z_rat(xn, xd, yn, yd, n, z0n, z0d, z1n, z1d)
        if not ptr:
            raise ValueError("Degenerate extruded polygon")
        return cls(ptr)

    @classmethod
    def make_extruded_holed_poly(
        cls,
        loops: Sequence[tuple[Sequence[tuple[int, int]], bool]],
        z0: int,
        z1: int,
        scale_den: int = 1,
    ) -> "Solid":
        return cls(_sb.strict_make_extruded_holed_poly(loops, z0, z1, scale_den), _strict=True)

    @classmethod
    def make_chamfered_box(
        cls, x0: int, y0: int, z0: int, x1: int, y1: int, z1: int, setback: int, *,
        top_edge_mask: int = 0xF, scale_den: int = 1,
    ) -> "Solid":
        ptr = _sb.get_strict_lib().pybs_make_chamfered_box_i64(
            int(x0), int(y0), int(z0), int(x1), int(y1), int(z1), int(setback), int(top_edge_mask), int(scale_den)
        )
        if not ptr:
            raise ValueError("Degenerate strict chamfered box")
        return cls(ptr, _strict=True)

    @classmethod
    def make_eroded_box(
        cls, x0: int, y0: int, z0: int, x1: int, y1: int, z1: int, radius: int, *, scale_den: int = 1
    ) -> "Solid":
        ptr = _sb.get_strict_lib().pybs_make_eroded_box_i64(
            int(x0), int(y0), int(z0), int(x1), int(y1), int(z1), int(radius), int(scale_den)
        )
        if not ptr:
            raise ValueError("Degenerate strict eroded box")
        return cls(ptr, _strict=True)

    @classmethod
    def make_filleted_box(
        cls, x0: int, y0: int, z0: int, x1: int, y1: int, z1: int, r: int, *,
        mode: int = PYBS_FILLET_ROUNDED, scale_den: int = 1,
    ) -> "Solid":
        ptr = _sb.get_strict_lib().pybs_make_filleted_box(
            int(x0), int(y0), int(z0), int(x1), int(y1), int(z1), int(r), int(mode), int(scale_den)
        )
        if not ptr:
            raise ValueError("VKernelFillet rejected filleted box parameters")
        return cls(ptr, _strict=True)

    @classmethod
    def make_analytic_preset(cls, preset_id: int, p0: int = 0, p1: int = 0, p2: int = 0) -> "Solid":
        err = ctypes.create_string_buffer(256)
        ptr = _sb.get_strict_lib().pybs_make_analytic_preset(int(preset_id), int(p0), int(p1), int(p2), err, len(err))
        if not ptr:
            raise ValueError(err.value.decode("utf-8", errors="replace") or "Analytic preset failed")
        return cls(ptr, _strict=True)

    def clone(self) -> "Solid":
        if self._strict:
            ptr = _sb.get_strict_lib().pybs_shell_clone(self._require_ptr())
            if not ptr:
                raise RuntimeError("Failed to clone strict Solid")
            return Solid(ptr, _strict=True)
        lib = _get_lib()
        ptr = lib.pyb_shell_clone(self._require_ptr())
        if not ptr:
            raise RuntimeError("Failed to clone Solid")
        return Solid(ptr)

    def _bool_op(self, other: Union["Solid", "Workplane"], op: int) -> "Solid":
        rhs = _unwrap_solid(other)
        if self._strict or rhs._strict:
            if not (self._strict and rhs._strict):
                raise StrictUnsupportedError("Cannot mix strict and non-strict Solid handles")
            ptr, reason = _sb.strict_bool_raw(self._require_ptr(), rhs._require_ptr(), op)
            if not ptr:
                raise BooleanError(reason)
            return Solid(ptr, _strict=True)
        lib = _get_lib()
        ctx = _get_ctx()
        cert_ok = ctypes.c_int(0)
        err_buf = ctypes.create_string_buffer(256)
        ptr = lib.pyb_boolean_op(
            ctx,
            self._require_ptr(),
            rhs._require_ptr(),
            op,
            ctypes.byref(cert_ok),
            err_buf,
            len(err_buf),
        )
        if not ptr or not cert_ok.value:
            reason = err_buf.value.decode("utf-8", errors="replace") or "CSG Boolean failed closed"
            raise BooleanError(reason)
        return Solid(ptr)

    def union(self, other: Union["Solid", "Workplane"]) -> "Solid":
        return self._bool_op(other, BREP_OP_UNION)

    def cut(self, other: Union["Solid", "Workplane"]) -> "Solid":
        return self._bool_op(other, BREP_OP_DIFFERENCE)

    def intersect(self, other: Union["Solid", "Workplane"]) -> "Solid":
        return self._bool_op(other, BREP_OP_INTERSECTION)

    def translate(
        self,
        vec_or_dx: tuple[NumberLike, NumberLike, NumberLike] | NumberLike,
        dy: NumberLike | None = None,
        dz: NumberLike | None = None,
    ) -> "Solid":
        if isinstance(vec_or_dx, (tuple, list)):
            if len(vec_or_dx) != 3:
                raise ValueError("translate vector must have length 3")
            dx, vy, vz = vec_or_dx[0], vec_or_dx[1], vec_or_dx[2]
        else:
            if dy is None or dz is None:
                raise ValueError("translate requires (dx, dy, dz)")
            dx, vy, vz = vec_or_dx, dy, dz
        vals = [*rat_to_i64_pair(dx), *rat_to_i64_pair(vy), *rat_to_i64_pair(vz)]
        if self._strict:
            ptr = _sb.get_strict_lib().pybs_translate_rat(self._require_ptr(), *vals)
            if not ptr:
                raise RuntimeError("Strict exact translation failed")
            return Solid(ptr, _strict=True)
        lib = _get_lib()
        ptr = lib.pyb_translate_rat(self._require_ptr(), *vals)
        if not ptr:
            raise RuntimeError("Exact rational translation failed")
        return Solid(ptr)

    def rotate_z_cayley(self, p: int, q: int, cx: int = 0, cy: int = 0, cz: int = 0) -> "Solid":
        if not self._strict:
            raise StrictUnsupportedError("rotate_z_cayley requires a strict verified Solid")
        ptr = _sb.get_strict_lib().pybs_rotate_z_cayley(
            self._require_ptr(), int(p), int(q), int(cx), int(cy), int(cz)
        )
        if not ptr:
            raise ValueError("Strict Cayley Z-rotation failed")
        return Solid(ptr, _strict=True)

    def mirror_plane(self, nx: int, ny: int, nz: int, d: int = 0) -> "Solid":
        if not self._strict:
            raise StrictUnsupportedError("mirror_plane requires a strict verified Solid")
        ptr = _sb.get_strict_lib().pybs_mirror_plane(
            self._require_ptr(), int(nx), int(ny), int(nz), int(d)
        )
        if not ptr:
            raise ValueError("Strict mirror plane failed")
        return Solid(ptr, _strict=True)

    def linear_array(self, dx: int, dy: int, dz: int, count: int) -> "Solid":
        if not self._strict:
            raise StrictUnsupportedError("linear_array requires a strict verified Solid")
        ptr = _sb.get_strict_lib().pybs_linear_array(
            self._require_ptr(), int(dx), int(dy), int(dz), int(count)
        )
        if not ptr:
            raise ValueError("Strict linear array failed")
        return Solid(ptr, _strict=True)

    def run_hlr(
        self,
        cam_i64: Sequence[int] = (0, 0, 0, -2, 1, 2, 1, -2, 2, 2, 2, 1, 3),
        *,
        include_creases: bool = True,
        include_hidden: bool = True,
    ) -> dict[str, Any]:
        if not self._strict:
            raise StrictUnsupportedError("run_hlr requires a strict verified Solid")
        return _sb.run_hlr_on_ptr(
            self._require_ptr(),
            cam_i64,
            include_creases=include_creases,
            include_hidden=include_hidden,
        )

    def stats(self) -> TopologyStats:
        if self._strict:
            r = _sb.strict_stats_raw(self._require_ptr())
            return TopologyStats(field=FieldInfo.from_raw(0, 1, 1, 1), **r)
        lib = _get_lib()
        st = _PybShellStats()
        if not lib.pyb_shell_stats(self._require_ptr(), ctypes.byref(st)):
            raise RuntimeError("pyb_shell_stats failed")
        finfo = FieldInfo.from_raw(
            int(st.nf_kind), int(st.nf_deg), int(st.nf_quad_d), int(st.nf_quad_d2)
        )
        return TopologyStats(
            n_faces=int(st.n_faces),
            n_sheets=int(st.n_sheets),
            n_gverts=int(st.n_gverts),
            n_gcurves=int(st.n_gcurves),
            n_tverts=int(st.n_tverts),
            n_tedges=int(st.n_tedges),
            n_hes=int(st.n_hes),
            n_hole_rings=int(st.n_hole_rings),
            euler_chi=int(st.euler_chi),
            genus=int(st.genus),
            field=finfo,
            exact_vol=float(st.exact_vol),
            bbox=tuple(float(st.bbox[i]) for i in range(6)),  # type: ignore[arg-type]
        )

    def minpoly_str(self) -> str:
        """Return the exact primitive minimal polynomial `M(z)` of this solid's field."""
        if self._strict:
            return "z"
        return shell_minpoly_str(self)

    def to_mesh(self, segs_per_quad: int = 16) -> MeshData:
        if self._strict:
            pos, nrm, fids, n, wt = _sb.strict_mesh_raw(self._require_ptr(), segs_per_quad)
            return MeshData(positions=pos, normals=nrm, face_ids=fids, n_tris=n, watertight_ok=wt)
        lib = _get_lib()
        ctx = _get_ctx()
        buf = _PybMeshBuf()
        ok = lib.pyb_export_mesh(ctx, self._require_ptr(), int(segs_per_quad), ctypes.byref(buf))
        if not ok:
            raise RuntimeError("pyb_export_mesh failed")
        try:
            n = int(buf.n_tris)
            if n > 0:
                positions = list(buf.positions[: 9 * n])
                normals = list(buf.normals[: 9 * n])
                face_ids = [int(buf.face_ids[i]) for i in range(n)]
            else:
                positions = []
                normals = []
                face_ids = []
            return MeshData(
                positions=positions,
                normals=normals,
                face_ids=face_ids,
                n_tris=n,
                watertight_ok=bool(buf.watertight_ok),
            )
        finally:
            lib.pyb_free_mesh(ctypes.byref(buf))

    def check_watertight(self, segs_per_quad: int = 16) -> bool:
        return self.to_mesh(segs_per_quad=segs_per_quad).watertight_ok

    def export_step(
        self, path: str | os.PathLike[str], *, schema: str = "ap214"
    ) -> StepReport:
        norm_schema = str(schema).strip().lower()
        if norm_schema not in ("ap214", "ap242"):
            raise ValueError(f"Unsupported STEP schema '{schema}' (expected 'ap214' or 'ap242')")
        out_path = os.fspath(path)
        if self._strict:
            r = _sb.strict_export_step_raw(self._require_ptr(), out_path, norm_schema)
            return StepReport(
                ok=r["ok"], path=out_path, n_cartesian_points=0, n_vertex_points=0, n_edge_curves=0,
                n_oriented_edges=0, n_edge_loops=0, n_advanced_faces=0, n_closed_shells=1 if r["ok"] else 0,
                n_degenerate_edges=0, n_naked_edges=0, n_broken_loops=0, n_collapsed_verts=0,
                fail_reason=r["fail_reason"], step_verified_x64=r["step_verified_x64"],
                step_export_v2_used=r["step_export_v2_used"], schema=norm_schema, x64_err_code=r["x64_err_code"],
            )
        lib = _get_lib()
        rep = _PybStepOut()
        lib.pyb_export_step_ex(
            self._require_ptr(),
            out_path.encode("utf-8"),
            1 if norm_schema == "ap242" else 0,
            ctypes.byref(rep),
        )
        return StepReport(
            ok=bool(rep.ok),
            path=out_path,
            n_cartesian_points=int(rep.n_cartesian_points),
            n_vertex_points=int(rep.n_vertex_points),
            n_edge_curves=int(rep.n_edge_curves),
            n_oriented_edges=int(rep.n_oriented_edges),
            n_edge_loops=int(rep.n_edge_loops),
            n_advanced_faces=int(rep.n_advanced_faces),
            n_closed_shells=int(rep.n_closed_shells),
            n_degenerate_edges=int(rep.n_degenerate_edges),
            n_naked_edges=int(rep.n_naked_edges),
            n_broken_loops=int(rep.n_broken_loops),
            n_collapsed_verts=int(rep.n_collapsed_verts),
            fail_reason=rep.fail_reason.decode("utf-8", errors="replace"),
            step_verified_x64=bool(rep.x64_verified),
            step_export_v2_used=bool(rep.used_export_v2),
            schema=norm_schema,
            x64_err_code=int(rep.x64_err_code),
        )

    def export_step_bytes(self, *, schema: str = "ap214") -> tuple[bytes, StepReport]:
        fd, tmp_name = tempfile.mkstemp(prefix="pybrep_", suffix=".step")
        os.close(fd)
        try:
            rep = self.export_step(tmp_name, schema=schema)
            data = Path(tmp_name).read_bytes() if os.path.isfile(tmp_name) else b""
            return data, rep
        finally:
            try:
                os.unlink(tmp_name)
            except OSError:
                pass

    def export_step_canonical_x64(self, cap: int = 262144) -> bytes:
        """Emit canonical STEP AP214 bytes directly via verified x86-64 `NativeBRepStepExport`."""
        if self._strict:
            data, rep = self.export_step_bytes(schema="ap214")
            if not rep.ok:
                raise RuntimeError(rep.fail_reason or "strict canonical STEP export failed")
            return data
        lib = _get_lib()
        buf = (ctypes.c_uint8 * int(cap))()
        out_len = ctypes.c_size_t(0)
        ok = int(
            lib.pyb_export_step_canonical_x64(
                self._require_ptr(), buf, int(cap), ctypes.byref(out_len)
            )
        )
        if not ok:
            raise RuntimeError("pyb_export_step_canonical_x64 failed or image inactive")
        return bytes(buf[: int(out_len.value)])

    def classify_point(
        self,
        pt_or_x: tuple[NumberLike, NumberLike, NumberLike] | NumberLike,
        y: NumberLike | None = None,
        z: NumberLike | None = None,
    ) -> int:
        if isinstance(pt_or_x, (tuple, list)):
            if len(pt_or_x) != 3:
                raise ValueError("Point must have 3 coordinates")
            px, py, pz = pt_or_x[0], pt_or_x[1], pt_or_x[2]
        else:
            if y is None or z is None:
                raise ValueError("Point requires (x, y, z)")
            px, py, pz = pt_or_x, y, z
        vals = [*rat_to_i64_pair(px), *rat_to_i64_pair(py), *rat_to_i64_pair(pz)]
        if self._strict:
            res = int(_sb.get_strict_lib().pybs_point_in_solid_rat(self._require_ptr(), *vals))
            if res < 0:
                raise RuntimeError("Strict point-in-solid classification failed")
            return res
        lib = _get_lib()
        ctx = _get_ctx()
        res = int(lib.pyb_point_in_solid_rat(ctx, self._require_ptr(), *vals))
        if res < 0:
            raise RuntimeError("Point-in-solid classification failed")
        return res

    def contains_point(
        self,
        pt_or_x: tuple[NumberLike, NumberLike, NumberLike] | NumberLike,
        y: NumberLike | None = None,
        z: NumberLike | None = None,
    ) -> bool:
        return self.classify_point(pt_or_x, y, z) == 1

    def top_face(
        self,
        direction: tuple[int, int, int] = (0, 0, 1),
        require_unique: bool = True,
    ) -> FaceQueryResult:
        lib = _get_lib()
        out = _PybFaceQueryOut()
        lib.pyb_query_top_face(
            self._require_ptr(),
            int(direction[0]),
            int(direction[1]),
            int(direction[2]),
            1 if require_unique else 0,
            ctypes.byref(out),
        )
        return FaceQueryResult(
            valid=bool(out.valid),
            face_id=int(out.face_id),
            surf_id=int(out.surf_id),
            origin=(float(out.origin[0]), float(out.origin[1]), float(out.origin[2])),
            ax_u=(float(out.ax_u[0]), float(out.ax_u[1]), float(out.ax_u[2])),
            ax_v=(float(out.ax_v[0]), float(out.ax_v[1]), float(out.ax_v[2])),
            normal=(float(out.normal[0]), float(out.normal[1]), float(out.normal[2])),
            plane_d=float(out.plane_d),
            z_approx=float(out.z_approx),
        )

    def touch_line(self, other: Union["Solid", "Workplane"]) -> LineQueryResult:
        rhs = _unwrap_solid(other)
        lib = _get_lib()
        ctx = _get_ctx()
        out = _PybLineQueryOut()
        lib.pyb_query_touch_line(ctx, self._require_ptr(), rhs._require_ptr(), ctypes.byref(out))
        return LineQueryResult(
            valid=bool(out.valid),
            unique=bool(out.unique),
            p0=(float(out.p0[0]), float(out.p0[1]), float(out.p0[2])),
            p1=(float(out.p1[0]), float(out.p1[1]), float(out.p1[2])),
            direction=(float(out.dir[0]), float(out.dir[1]), float(out.dir[2])),
        )

    def touch_face(self, other: Union["Solid", "Workplane"]) -> FaceQueryResult:
        rhs = _unwrap_solid(other)
        lib = _get_lib()
        ctx = _get_ctx()
        out = _PybFaceQueryOut()
        lib.pyb_query_touch_face(ctx, self._require_ptr(), rhs._require_ptr(), ctypes.byref(out))
        return FaceQueryResult(
            valid=bool(out.valid),
            face_id=int(out.face_id),
            surf_id=int(out.surf_id),
            origin=(float(out.origin[0]), float(out.origin[1]), float(out.origin[2])),
            ax_u=(float(out.ax_u[0]), float(out.ax_u[1]), float(out.ax_u[2])),
            ax_v=(float(out.ax_v[0]), float(out.ax_v[1]), float(out.ax_v[2])),
            normal=(float(out.normal[0]), float(out.normal[1]), float(out.normal[2])),
            plane_d=float(out.plane_d),
            z_approx=float(out.z_approx),
        )


# ============================================================================
# 6. CadQuery-Compatible Fluent Workplane API
# ============================================================================


def _normalize_centered(centered: bool | tuple[bool, bool, bool]) -> tuple[bool, bool, bool]:
    if isinstance(centered, bool):
        return (centered, centered, centered)
    if isinstance(centered, (tuple, list)) and len(centered) == 3:
        return (bool(centered[0]), bool(centered[1]), bool(centered[2]))
    raise ValueError("centered must be a bool or 3-tuple of bools")


def _offset_pt2(pt: ExactPt2, ox: Fraction, oy: Fraction) -> ExactPt2:
    if ox == 0 and oy == 0:
        return pt
    return ExactPt2(
        d=pt.d,
        x0=pt.x0 + ox,
        x1=pt.x1,
        y0=pt.y0 + oy,
        y1=pt.y1,
        dx=pt.dx + float(ox),
        dy=pt.dy + float(oy),
    )


class Workplane:
    """CadQuery-compatible fluent builder over exact rational & `Q(sqrt(d))` solids."""

    def __init__(
        self,
        plane: str = "XY",
        origin: tuple[NumberLike, NumberLike, NumberLike] = (0, 0, 0),
        *,
        _solid: Solid | None = None,
        _points: list[ExactPt2] | None = None,
        _sketch: tuple[str, Any] | None = None,
    ) -> None:
        self._plane = plane.upper()
        if self._plane not in ("XY", "XZ", "YZ"):
            raise ValueError(f"Unsupported workplane {plane!r}; expected 'XY', 'XZ', or 'YZ'")
        self._origin: tuple[Fraction, Fraction, Fraction] = (
            as_rat(origin[0]),
            as_rat(origin[1]),
            as_rat(origin[2]),
        )
        self._solid: Solid | None = _solid
        self._points: list[ExactPt2] | None = list(_points) if _points is not None else None
        self._sketch: tuple[str, Any] | None = _sketch

    def _spawn(
        self,
        *,
        origin: tuple[Fraction, Fraction, Fraction] | None = None,
        solid: Solid | None = None,
        keep_solid: bool = True,
        points: list[ExactPt2] | None = None,
        keep_points: bool = False,
        sketch: tuple[str, Any] | None = None,
    ) -> "Workplane":
        return Workplane(
            plane=self._plane,
            origin=self._origin if origin is None else origin,
            _solid=solid if solid is not None else (self._solid if keep_solid else None),
            _points=points if points is not None else (self._points if keep_points else None),
            _sketch=sketch,
        )

    def _active_points(self) -> list[ExactPt2]:
        ox, oy, _ = self._origin
        if not self._points:
            return [ExactPt2.from_rat(ox, oy)]
        return [_offset_pt2(pt, ox, oy) for pt in self._points]

    def _combine_solids(self, solids: list[Solid], combine: bool) -> "Workplane":
        if not solids:
            raise ValueError("No solids produced")
        acc = solids[0]
        for s in solids[1:]:
            acc = acc.union(s)
        if combine and self._solid is not None:
            acc = self._solid.union(acc)
        return self._spawn(solid=acc, keep_points=False, sketch=None)

    def workplane(
        self,
        offset: NumberLike = 0,
        origin: tuple[NumberLike, NumberLike, NumberLike] | None = None,
    ) -> "Workplane":
        if origin is not None:
            new_origin = (as_rat(origin[0]), as_rat(origin[1]), as_rat(origin[2]))
        else:
            ox, oy, oz = self._origin
            off = as_rat(offset)
            if self._plane == "XY":
                new_origin = (ox, oy, oz + off)
            elif self._plane == "XZ":
                new_origin = (ox, oy + off, oz)
            else:
                new_origin = (ox + off, oy, oz)
        return self._spawn(origin=new_origin, keep_solid=True, keep_points=False, sketch=None)

    def center(self, x: NumberLike, y: NumberLike) -> "Workplane":
        ox, oy, oz = self._origin
        dx, dy = as_rat(x), as_rat(y)
        return self._spawn(origin=(ox + dx, oy + dy, oz), keep_solid=True, keep_points=False)

    def pushPoints(self, pts: Iterable[ExactPt2 | tuple[NumberLike, NumberLike]]) -> "Workplane":
        out: list[ExactPt2] = []
        for p in pts:
            if isinstance(p, ExactPt2):
                out.append(p)
            else:
                out.append(ExactPt2.from_rat(p[0], p[1]))
        if not out:
            raise ValueError("pushPoints requires at least one point")
        return self._spawn(keep_solid=True, points=out, sketch=self._sketch)

    def box(
        self,
        length: NumberLike,
        width: NumberLike,
        height: NumberLike,
        centered: bool | tuple[bool, bool, bool] = True,
        combine: bool = True,
    ) -> "Workplane":
        lx, ly, lz = as_rat(length), as_rat(width), as_rat(height)
        cx_f, cy_f, cz_f = _normalize_centered(centered)
        oz = self._origin[2]
        half = Fraction(1, 2)
        solids: list[Solid] = []
        for pt in self._active_points():
            if not pt.is_rational:
                raise ValueError("box() requires rational center coordinates")
            px, py = pt.x0, pt.y0
            x0 = px - lx * half if cx_f else px
            x1 = px + lx * half if cx_f else px + lx
            y0 = py - ly * half if cy_f else py
            y1 = py + ly * half if cy_f else py + ly
            z0 = oz - lz * half if cz_f else oz
            z1 = oz + lz * half if cz_f else oz + lz
            solids.append(Solid.make_box(x0, y0, z0, x1, y1, z1))
        return self._combine_solids(solids, combine=combine)

    def cylinder(
        self,
        height: NumberLike,
        radius: NumberLike,
        centered: bool | tuple[bool, bool, bool] = True,
        combine: bool = True,
    ) -> "Workplane":
        h, r = as_rat(height), as_rat(radius)
        _, _, cz_f = _normalize_centered(centered)
        oz = self._origin[2]
        z0 = oz - h / 2 if cz_f else oz
        z1 = oz + h / 2 if cz_f else oz + h
        solids = [Solid.make_cylinder_at(pt, z0, z1, r) for pt in self._active_points()]
        return self._combine_solids(solids, combine=combine)

    def cone(
        self,
        height: NumberLike,
        radius_bottom: NumberLike,
        radius_top: NumberLike,
        centered: bool | tuple[bool, bool, bool] = False,
        combine: bool = True,
    ) -> "Workplane":
        h = as_rat(height)
        rb = as_rat(radius_bottom)
        rt = as_rat(radius_top)
        _, _, cz_f = _normalize_centered(centered)
        oz = self._origin[2]
        z0 = oz - h / 2 if cz_f else oz
        z1 = oz + h / 2 if cz_f else oz + h
        solids = [Solid.make_cone_at(pt, z0, z1, rb, rt) for pt in self._active_points()]
        return self._combine_solids(solids, combine=combine)

    def sphere(self, radius: NumberLike, combine: bool = True) -> "Workplane":
        r = as_rat(radius)
        oz = self._origin[2]
        solids: list[Solid] = []
        for pt in self._active_points():
            if not pt.is_rational:
                raise ValueError("sphere() requires rational center coordinates")
            solids.append(Solid.make_sphere(pt.x0, pt.y0, oz, r))
        return self._combine_solids(solids, combine=combine)

    def polygon(self, pts: Sequence[tuple[NumberLike, NumberLike]]) -> "Workplane":
        if len(pts) < 3:
            raise ValueError("polygon() requires at least 3 vertices")
        rat_pts = [(as_rat(p[0]), as_rat(p[1])) for p in pts]
        return self._spawn(keep_solid=True, keep_points=True, sketch=("poly", rat_pts))

    def rect(
        self,
        w: NumberLike,
        h: NumberLike,
        centered: bool = True,
    ) -> "Workplane":
        rw, rh = as_rat(w), as_rat(h)
        if centered:
            hw, hh = rw / 2, rh / 2
            pts = [(-hw, -hh), (hw, -hh), (hw, hh), (-hw, hh)]
        else:
            pts = [(Fraction(0), Fraction(0)), (rw, Fraction(0)), (rw, rh), (Fraction(0), rh)]
        return self._spawn(keep_solid=True, keep_points=True, sketch=("poly", pts))

    def circle(self, r: NumberLike) -> "Workplane":
        rr = as_rat(r)
        if rr <= 0:
            raise ValueError("circle() radius must be strictly positive")
        return self._spawn(keep_solid=True, keep_points=True, sketch=("circle", rr))

    def extrude(
        self,
        distance: NumberLike,
        both: bool = False,
        combine: bool = True,
    ) -> "Workplane":
        if self._sketch is None:
            raise ValueError("extrude() requires a pending 2D sketch (rect, circle, or polygon)")
        dist = as_rat(distance)
        if dist == 0:
            raise ValueError("extrude() distance must be non-zero")
        oz = self._origin[2]
        if both:
            ad = abs(dist)
            z0, z1 = oz - ad, oz + ad
        elif dist > 0:
            z0, z1 = oz, oz + dist
        else:
            z0, z1 = oz + dist, oz

        kind, payload = self._sketch
        solids: list[Solid] = []
        if kind == "circle":
            for pt in self._active_points():
                solids.append(Solid.make_cylinder_at(pt, z0, z1, payload))
        elif kind == "poly":
            for pt in self._active_points():
                if not pt.is_rational:
                    raise ValueError("Polygon extrusion requires rational placement centers")
                shifted = [(px + pt.x0, py + pt.y0) for px, py in payload]
                solids.append(Solid.make_extruded_poly(shifted, z0, z1))
        else:
            raise ValueError(f"Unknown sketch kind {kind!r}")
        return self._combine_solids(solids, combine=combine)

    def countersink_hole(
        self,
        r_bore: NumberLike,
        r_top: NumberLike,
        *,
        z_bot: NumberLike = -1,
        z_cs_bot: NumberLike = 6,
        z_top: NumberLike = 9,
        cut: bool = True,
    ) -> "Workplane":
        """Build coaxial countersunk hole(s) at active point(s) (including `Q(sqrt(d))`)
        and subtract from the current solid (or return the hole tool if `cut=False`)."""
        oz = self._origin[2]
        zb = oz + as_rat(z_bot)
        zcb = oz + as_rat(z_cs_bot)
        zt = oz + as_rat(z_top)
        holes = [
            Solid.make_countersink_at(pt, zb, zcb, zt, r_bore, r_top)
            for pt in self._active_points()
        ]
        tool = holes[0]
        for h in holes[1:]:
            tool = tool.union(h)
        if cut and self._solid is not None:
            return self._spawn(solid=self._solid.cut(tool), keep_points=False, sketch=None)
        if not cut and self._solid is not None:
            return self._spawn(solid=self._solid.union(tool), keep_points=False, sketch=None)
        return self._spawn(solid=tool, keep_points=False, sketch=None)

    def union(self, other: Union["Solid", "Workplane"]) -> "Workplane":
        return self._spawn(solid=self.val().union(other), keep_points=False, sketch=None)

    def cut(self, other: Union["Solid", "Workplane"]) -> "Workplane":
        return self._spawn(solid=self.val().cut(other), keep_points=False, sketch=None)

    def intersect(self, other: Union["Solid", "Workplane"]) -> "Workplane":
        return self._spawn(solid=self.val().intersect(other), keep_points=False, sketch=None)

    def translate(
        self,
        vec_or_dx: tuple[NumberLike, NumberLike, NumberLike] | NumberLike,
        dy: NumberLike | None = None,
        dz: NumberLike | None = None,
    ) -> "Workplane":
        return self._spawn(
            solid=self.val().translate(vec_or_dx, dy, dz), keep_points=False, sketch=None
        )

    def val(self) -> Solid:
        if self._solid is None:
            raise ValueError("Workplane does not contain a solid yet")
        return self._solid

    def stats(self) -> TopologyStats:
        return self.val().stats()

    def check_watertight(self, segs_per_quad: int = 16) -> bool:
        return self.val().check_watertight(segs_per_quad=segs_per_quad)

    def to_mesh(self, segs_per_quad: int = 16) -> MeshData:
        return self.val().to_mesh(segs_per_quad=segs_per_quad)

    def export_step(
        self, path: str | os.PathLike[str], *, schema: str = "ap214"
    ) -> StepReport:
        return self.val().export_step(path, schema=schema)

    def minpoly_str(self) -> str:
        return self.val().minpoly_str()


def verify_step_file_x64(path: str | os.PathLike[str], *, strict: bool = True) -> StepReport:
    """Verify a `.step` file on disk via live verified x86-64 `NativeBRepStepVerify`."""
    in_path = os.fspath(path)
    if is_strict_verified_only():
        r = _sb.verify_step_file_strict(in_path, strict=strict)
        return StepReport(
            ok=r["ok"],
            path=in_path,
            n_cartesian_points=0,
            n_vertex_points=0,
            n_edge_curves=0,
            n_oriented_edges=0,
            n_edge_loops=0,
            n_advanced_faces=0,
            n_closed_shells=1 if r["ok"] else 0,
            n_degenerate_edges=0,
            n_naked_edges=0,
            n_broken_loops=0,
            n_collapsed_verts=0,
            fail_reason=r["fail_reason"],
            step_verified_x64=r["x64_verified"],
            step_export_v2_used=False,
            schema="strict" if strict else "compat",
            x64_err_code=r["x64_err_code"],
        )
    lib = _get_lib()
    rep = _PybStepOut()
    lib.pyb_verify_step_file_x64(
        in_path.encode("utf-8"), 1 if strict else 0, ctypes.byref(rep)
    )
    return StepReport(
        ok=bool(rep.ok),
        path=in_path,
        n_cartesian_points=int(rep.n_cartesian_points),
        n_vertex_points=int(rep.n_vertex_points),
        n_edge_curves=int(rep.n_edge_curves),
        n_oriented_edges=int(rep.n_oriented_edges),
        n_edge_loops=int(rep.n_edge_loops),
        n_advanced_faces=int(rep.n_advanced_faces),
        n_closed_shells=int(rep.n_closed_shells),
        n_degenerate_edges=int(rep.n_degenerate_edges),
        n_naked_edges=int(rep.n_naked_edges),
        n_broken_loops=int(rep.n_broken_loops),
        n_collapsed_verts=int(rep.n_collapsed_verts),
        fail_reason=rep.fail_reason.decode("utf-8", errors="replace"),
        step_verified_x64=bool(rep.x64_verified),
        step_export_v2_used=bool(rep.used_export_v2),
        schema="strict" if strict else "compat",
        x64_err_code=int(rep.x64_err_code),
    )


try:
    from ._v03_exports import *  # noqa: E402, F401, F403
except ImportError:
    from _v03_exports import *  # type: ignore[no-redef]  # noqa: E402, F401, F403
