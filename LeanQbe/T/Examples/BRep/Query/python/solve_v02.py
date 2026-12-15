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
"""Wave-2 General 0-D Semi-Algebraic Solver & `BREP_NF_PRIMITIVE` (`deg <= 16`) API.

Provides:
  * Sparse multivariate `PolyExpr` / `PolySystem` builders matching
    `BRep/Query/Ref/Syntax.lean` v0.2 & `DemosV02.lean`.
  * `flint_solve_system`, `the_solve`, `for_each_solve`, `flint_nf_join_primitive`,
    `flint_nf_eval_sign`, and `flint_solve_check_rur_cert` with fail-closed RUR
    certificate verification on every returned root.
  * `AlgPool` / `AlgScalar` arena wrapping `BqAlgPool` and exact primitive
    builders (`make_box3_alg`, `make_cyl_z_alg`, `make_cone_z_alg`,
    `make_sphere_alg`, `make_extrude_poly_z_alg`) over `BREP_NF_PRIMITIVE`.
  * `shell_minpoly_str(solid)` for exact minimal polynomial inspection.
"""

from __future__ import annotations

import ctypes
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence, Union

try:
    from . import pybrep_query as pq
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]

NumberLike = pq.NumberLike

FLINT_SOLVE_OK = 1
FLINT_SOLVE_REJECT = 0
FLINT_SOLVE_ERR_INPUT = -1
FLINT_SOLVE_ERR_OOM = -2
FLINT_SOLVE_ERR_CAP = -3
FLINT_SOLVE_POS_DIM = -4
FLINT_SOLVE_DEG_EXCEEDED = -5

FLINT_SOLVE_MAX_DEG = 16
FLINT_SOLVE_MAX_VARS = 16
FLINT_SOLVE_DM_MAX_VARS = 256

INEQ_GT = 0
INEQ_GE = 1
INEQ_NE = 2

_I64_MIN = -(1 << 63) + 1
_I64_MAX = (1 << 63) - 1
_U32_MAX = (1 << 32) - 1
_CAP_FLINT_SOLVE = 4


class PositiveDimError(ValueError):
    """Fail-closed error raised when a polynomial system is positive-dimensional / underconstrained."""


class DegreeExceededError(ValueError):
    """Fail-closed error raised when a primitive field degree exceeds `FLINT_SOLVE_MAX_DEG` (16)."""


# ============================================================================
# 1. ctypes Structs & Lazy Binding for `pybrep_bridge_v02.c`
# ============================================================================


class _PybSolveTerm(ctypes.Structure):
    _fields_ = [
        ("num", ctypes.c_int64),
        ("den", ctypes.c_int64),
        ("num_str", ctypes.c_char_p),
        ("den_str", ctypes.c_char_p),
        ("exp", ctypes.c_uint32 * FLINT_SOLVE_MAX_VARS),
    ]


class _PybSparseVarPow(ctypes.Structure):
    _fields_ = [
        ("var", ctypes.c_uint32),
        ("exp", ctypes.c_uint32),
    ]


class _PybSparseTerm(ctypes.Structure):
    _fields_ = [
        ("num", ctypes.c_int64),
        ("den", ctypes.c_int64),
        ("num_str", ctypes.c_char_p),
        ("den_str", ctypes.c_char_p),
        ("vp_offset", ctypes.c_uint32),
        ("vp_len", ctypes.c_uint32),
    ]


class _PybDmStats(ctypes.Structure):
    _fields_ = [
        ("n_linear_elim", ctypes.c_uint32),
        ("n_scc_blocks", ctypes.c_uint32),
        ("max_block_vars", ctypes.c_uint32),
        ("max_block_eqs", ctypes.c_uint32),
        ("n_nf_joins", ctypes.c_uint32),
    ]


class _PybAlgHandle(ctypes.Structure):
    _fields_ = [
        ("field_id", ctypes.c_uint64),
        ("elem_id", ctypes.c_uint64),
        ("valid", ctypes.c_int32),
        ("pad", ctypes.c_int32),
    ]


_BOUND_LIB_IDS: set[int] = set()


def _bind_v02_lib(lib: ctypes.CDLL) -> None:
    c_vp = ctypes.c_void_p
    c_u32 = ctypes.c_uint32
    c_i32 = ctypes.c_int32
    c_sz = ctypes.c_size_t
    c_cp = ctypes.c_char_p
    c_dbl = ctypes.c_double
    p_u32 = ctypes.POINTER(c_u32)
    p_i32 = ctypes.POINTER(c_i32)
    p_dbl = ctypes.POINTER(c_dbl)
    p_cp = ctypes.POINTER(c_cp)
    p_term = ctypes.POINTER(_PybSolveTerm)
    p_svp = ctypes.POINTER(_PybSparseVarPow)
    p_stm = ctypes.POINTER(_PybSparseTerm)
    p_dms = ctypes.POINTER(_PybDmStats)
    p_alg = ctypes.POINTER(_PybAlgHandle)

    lib.pyb_shell_minpoly_str.argtypes = [c_vp, c_cp, c_sz]
    lib.pyb_shell_minpoly_str.restype = c_i32

    if int(lib.pyb_capabilities()) & _CAP_FLINT_SOLVE:
        lib.pyb_flint_solve_system.argtypes = [
            c_u32, c_u32,
            p_term, c_u32, p_u32, p_u32, c_u32,
            p_term, c_u32, p_u32, p_u32, p_i32, c_u32,
            p_i32,
        ]
        lib.pyb_flint_solve_system.restype = c_vp
        lib.pyb_solve_res_free.argtypes = [c_vp]
        lib.pyb_solve_res_free.restype = None
        lib.pyb_solve_res_summary.argtypes = [c_vp, p_u32, p_i32, p_u32, p_i32]
        lib.pyb_solve_res_summary.restype = c_i32
        lib.pyb_solve_res_root_info.argtypes = [c_vp, c_u32, p_u32, p_u32, p_i32, p_dbl]
        lib.pyb_solve_res_root_info.restype = c_i32
        lib.pyb_solve_res_root_minpoly.argtypes = [c_vp, c_u32, c_u32, c_cp, c_sz, c_cp, c_sz]
        lib.pyb_solve_res_root_minpoly.restype = c_i32
        lib.pyb_solve_res_root_minpoly_str.argtypes = [c_vp, c_u32, c_cp, c_sz]
        lib.pyb_solve_res_root_minpoly_str.restype = c_i32
        lib.pyb_solve_res_root_bracket.argtypes = [c_vp, c_u32, c_i32, c_cp, c_sz, c_cp, c_sz]
        lib.pyb_solve_res_root_bracket.restype = c_i32
        lib.pyb_solve_res_root_coord.argtypes = [
            c_vp, c_u32, c_u32, c_u32, c_cp, c_sz, c_cp, c_sz
        ]
        lib.pyb_solve_res_root_coord.restype = c_i32
        lib.pyb_solve_res_root_approx.argtypes = [c_vp, c_u32, c_u32, p_dbl]
        lib.pyb_solve_res_root_approx.restype = c_i32

        lib.pyb_flint_nf_join_primitive.argtypes = [
            c_u32, p_cp, p_cp, c_cp, c_cp, c_cp, c_cp,
            c_u32, p_cp, p_cp, c_cp, c_cp, c_cp, c_cp,
            p_i32,
        ]
        lib.pyb_flint_nf_join_primitive.restype = c_vp
        lib.pyb_nf_join_free.argtypes = [c_vp]
        lib.pyb_nf_join_free.restype = None
        lib.pyb_nf_join_info.argtypes = [c_vp, p_u32, p_dbl, c_cp, c_sz]
        lib.pyb_nf_join_info.restype = c_i32
        lib.pyb_nf_join_minpoly.argtypes = [c_vp, c_u32, c_cp, c_sz, c_cp, c_sz]
        lib.pyb_nf_join_minpoly.restype = c_i32
        lib.pyb_nf_join_bracket.argtypes = [c_vp, c_i32, c_cp, c_sz, c_cp, c_sz]
        lib.pyb_nf_join_bracket.restype = c_i32
        lib.pyb_nf_join_embed.argtypes = [c_vp, c_i32, c_u32, c_cp, c_sz, c_cp, c_sz]
        lib.pyb_nf_join_embed.restype = c_i32

        lib.pyb_flint_nf_eval_sign.argtypes = [
            c_u32, p_cp, p_cp, c_cp, c_cp, c_cp, c_cp,
            p_cp, p_cp, c_u32, p_i32,
        ]
        lib.pyb_flint_nf_eval_sign.restype = c_i32

        lib.pyb_flint_solve_check_rur_cert.argtypes = [
            c_u32, c_u32,
            p_term, c_u32, p_u32, p_u32, c_u32,
            p_term, c_u32, p_u32, p_u32, p_i32, c_u32,
            c_u32, p_cp, p_cp, c_cp, c_cp, c_cp, c_cp,
            p_cp, p_cp, c_u32,
        ]
        lib.pyb_flint_solve_check_rur_cert.restype = c_i32

        if hasattr(lib, "pyb_flint_solve_system_dm"):
            lib.pyb_flint_solve_system_dm.argtypes = [
                c_u32, c_u32,
                p_svp, c_u32, p_stm, c_u32, p_u32, p_u32, c_u32,
                p_svp, c_u32, p_stm, c_u32, p_u32, p_u32, p_i32, c_u32,
                p_dms, p_i32,
            ]
            lib.pyb_flint_solve_system_dm.restype = c_vp
            lib.pyb_flint_solve_check_rur_cert_sparse.argtypes = [
                c_u32, c_u32,
                p_svp, c_u32, p_stm, c_u32, p_u32, p_u32, c_u32,
                p_svp, c_u32, p_stm, c_u32, p_u32, p_u32, p_i32, c_u32,
                c_u32, p_cp, p_cp, c_cp, c_cp, c_cp, c_cp,
                p_cp, p_cp, c_u32,
            ]
            lib.pyb_flint_solve_check_rur_cert_sparse.restype = c_i32
        if hasattr(lib, "pyb_alg_from_field_poly"):
            lib.pyb_alg_from_field_poly.argtypes = [
                c_vp, c_u32, p_cp, p_cp, c_cp, c_cp, c_cp, c_cp,
                p_cp, p_cp, c_u32, p_alg,
            ]
            lib.pyb_alg_from_field_poly.restype = c_i32

        lib.pyb_alg_pool_new.argtypes = []
        lib.pyb_alg_pool_new.restype = c_vp
        lib.pyb_alg_pool_free.argtypes = [c_vp]
        lib.pyb_alg_pool_free.restype = None
        lib.pyb_alg_from_rat_str.argtypes = [c_vp, c_cp, c_cp, p_alg]
        lib.pyb_alg_from_rat_str.restype = c_i32
        lib.pyb_alg_from_solve_root_var.argtypes = [c_vp, c_vp, c_u32, c_u32, p_alg]
        lib.pyb_alg_from_solve_root_var.restype = c_i32
        lib.pyb_alg_add.argtypes = [c_vp, _PybAlgHandle, _PybAlgHandle, p_alg]
        lib.pyb_alg_add.restype = c_i32
        lib.pyb_alg_sub.argtypes = [c_vp, _PybAlgHandle, _PybAlgHandle, p_alg]
        lib.pyb_alg_sub.restype = c_i32
        lib.pyb_alg_mul.argtypes = [c_vp, _PybAlgHandle, _PybAlgHandle, p_alg]
        lib.pyb_alg_mul.restype = c_i32
        lib.pyb_alg_neg.argtypes = [c_vp, _PybAlgHandle, p_alg]
        lib.pyb_alg_neg.restype = c_i32
        lib.pyb_alg_div.argtypes = [c_vp, _PybAlgHandle, _PybAlgHandle, p_alg]
        lib.pyb_alg_div.restype = c_i32
        lib.pyb_alg_sqrt.argtypes = [c_vp, _PybAlgHandle, p_alg]
        lib.pyb_alg_sqrt.restype = c_i32
        lib.pyb_alg_sgn.argtypes = [c_vp, _PybAlgHandle, p_i32]
        lib.pyb_alg_sgn.restype = c_i32
        lib.pyb_alg_to_double.argtypes = [c_vp, _PybAlgHandle, p_dbl]
        lib.pyb_alg_to_double.restype = c_i32
        lib.pyb_alg_field_info.argtypes = [c_vp, _PybAlgHandle, p_u32, p_u32, c_cp, c_sz]
        lib.pyb_alg_field_info.restype = c_i32

        lib.pyb_make_box3_alg.argtypes = [c_vp] + [_PybAlgHandle] * 6
        lib.pyb_make_box3_alg.restype = c_vp
        lib.pyb_make_cyl_z_alg.argtypes = [c_vp] + [_PybAlgHandle] * 5
        lib.pyb_make_cyl_z_alg.restype = c_vp
        lib.pyb_make_cone_z_alg.argtypes = [c_vp] + [_PybAlgHandle] * 6
        lib.pyb_make_cone_z_alg.restype = c_vp
        lib.pyb_make_sphere_alg.argtypes = [c_vp] + [_PybAlgHandle] * 4
        lib.pyb_make_sphere_alg.restype = c_vp
        lib.pyb_make_extrude_poly_z_alg.argtypes = [
            c_vp, p_alg, p_alg, c_u32, _PybAlgHandle, _PybAlgHandle
        ]
        lib.pyb_make_extrude_poly_z_alg.restype = c_vp


def _get_v02_lib(*, require_solve: bool = True) -> ctypes.CDLL:
    lib = pq._get_lib()
    lid = id(lib)
    if lid not in _BOUND_LIB_IDS:
        with pq._LIB_LOCK:
            if lid not in _BOUND_LIB_IDS:
                _bind_v02_lib(lib)
                _BOUND_LIB_IDS.add(lid)

    if require_solve and not (int(lib.pyb_capabilities()) & _CAP_FLINT_SOLVE):
        raise RuntimeError("flint_solve archive is not linked into bridge library")
    return lib


# ============================================================================
# 2. Validation & Dataclasses
# ============================================================================


def _validate_int_range(name: str, val: Any, lo: int, hi: int) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an integer, got {type(val).__name__}")
    if val < lo or val > hi:
        raise ValueError(f"{name} must be in {lo}..{hi}, got {val}")
    return val


@dataclass(frozen=True)
class AlgField:
    """Canonical real primitive number field `Q(theta) = Q[z]/(M(z))`."""

    deg: int
    minpoly: tuple[int, ...]
    theta_lo: Fraction
    theta_hi: Fraction
    theta_approx: float
    minpoly_str: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "deg": self.deg,
            "minpoly": list(self.minpoly),
            "minpoly_str": self.minpoly_str,
            "theta_lo": pq.fmt_rat(self.theta_lo),
            "theta_hi": pq.fmt_rat(self.theta_hi),
            "theta_approx": self.theta_approx,
        }


@dataclass(frozen=True)
class SolveRoot:
    """One certified real algebraic solution in `Q(theta)^nvars`."""

    field: AlgField
    coords: tuple[tuple[Fraction, ...], ...]
    approx_vals: tuple[float, ...]
    rur_certified: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "field": self.field.to_dict(),
            "coords": [[pq.fmt_rat(c) for c in row] for row in self.coords],
            "approx_vals": list(self.approx_vals),
            "rur_certified": self.rur_certified,
        }


@dataclass(frozen=True)
class SolveResult:
    """Complete 0-D semi-algebraic solve result."""

    roots: list[SolveRoot]
    is_zero_dim: bool
    quotient_dim: int
    status: int


@dataclass(frozen=True)
class NfJoinResult:
    """Primitive field join `Q(alpha, beta) = Q(theta)` with exact embeddings."""

    joined: AlgField
    a_in_joined: tuple[Fraction, ...]
    b_in_joined: tuple[Fraction, ...]


@dataclass(frozen=True)
class DmStats:
    """Dulmage-Mendelsohn decomposition telemetry from `flint_solve_system_dm`."""

    n_linear_elim: int
    n_scc_blocks: int
    max_block_vars: int
    max_block_eqs: int
    n_nf_joins: int

    def to_dict(self) -> dict[str, int]:
        return {
            "n_linear_elim": self.n_linear_elim,
            "n_scc_blocks": self.n_scc_blocks,
            "max_block_vars": self.max_block_vars,
            "max_block_eqs": self.max_block_eqs,
            "n_nf_joins": self.n_nf_joins,
        }


# ============================================================================
# 3. Sparse Multivariate Polynomial DSL (`PolyTerm`, `PolyExpr`, `PolySystem`)
# ============================================================================


@dataclass(frozen=True)
class PolyTerm:
    """Exact sparse polynomial term `coeff * prod (x_i ** e_i)`."""

    coeff: Fraction
    exps: tuple[tuple[int, int], ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "coeff", pq.as_rat(self.coeff))
        merged: dict[int, int] = {}
        for var_idx, power in self.exps:
            vi = _validate_int_range("var_idx", var_idx, 0, FLINT_SOLVE_DM_MAX_VARS - 1)
            pw = _validate_int_range("exp", power, 0, _U32_MAX)
            if pw > 0:
                nv = merged.get(vi, 0) + pw
                _validate_int_range("exp", nv, 0, _U32_MAX)
                merged[vi] = nv
        object.__setattr__(self, "exps", tuple(sorted(merged.items())))


class PolyExpr:
    """Immutable sparse multivariate polynomial over `Q`."""

    __slots__ = ("_monoms",)

    def __init__(self, terms: Sequence[PolyTerm] | dict[tuple[tuple[int, int], ...], Fraction] = ()) -> None:
        acc: dict[tuple[tuple[int, int], ...], Fraction] = {}
        if isinstance(terms, dict):
            for mon, c in terms.items():
                cf = pq.as_rat(c)
                if cf != 0:
                    t = PolyTerm(cf, mon)
                    acc[t.exps] = acc.get(t.exps, Fraction(0)) + t.coeff
        else:
            for t in terms:
                if not isinstance(t, PolyTerm):
                    raise TypeError(f"Expected PolyTerm, got {type(t).__name__}")
                if t.coeff != 0:
                    acc[t.exps] = acc.get(t.exps, Fraction(0)) + t.coeff
        self._monoms: dict[tuple[tuple[int, int], ...], Fraction] = {
            k: v for k, v in sorted(acc.items()) if v != 0
        }

    @property
    def terms(self) -> tuple[PolyTerm, ...]:
        return tuple(PolyTerm(c, m) for m, c in self._monoms.items())

    def __add__(self, other: Union["PolyExpr", NumberLike]) -> "PolyExpr":
        return poly_add(self, other)

    def __radd__(self, other: NumberLike) -> "PolyExpr":
        return poly_add(other, self)

    def __sub__(self, other: Union["PolyExpr", NumberLike]) -> "PolyExpr":
        return poly_sub(self, other)

    def __rsub__(self, other: NumberLike) -> "PolyExpr":
        return poly_sub(other, self)

    def __neg__(self) -> "PolyExpr":
        return PolyExpr({m: -c for m, c in self._monoms.items()})

    def __mul__(self, other: Union["PolyExpr", NumberLike]) -> "PolyExpr":
        return poly_mul(self, other)

    def __rmul__(self, other: NumberLike) -> "PolyExpr":
        return poly_mul(other, self)

    def __pow__(self, power: int) -> "PolyExpr":
        pw = _validate_int_range("power", power, 0, 16)
        res = poly_const(1)
        base = self
        while pw > 0:
            if pw & 1:
                res = poly_mul(res, base)
            pw >>= 1
            if pw > 0:
                base = poly_mul(base, base)
        return res

    def __repr__(self) -> str:
        return f"PolyExpr({list(self.terms)!r})"


def _as_poly(x: PolyExpr | NumberLike) -> PolyExpr:
    return x if isinstance(x, PolyExpr) else poly_const(x)


def poly_const(val: NumberLike) -> PolyExpr:
    c = pq.as_rat(val)
    return PolyExpr({(): c}) if c != 0 else PolyExpr()


def poly_var(idx: int) -> PolyExpr:
    vi = _validate_int_range("var_idx", idx, 0, FLINT_SOLVE_DM_MAX_VARS - 1)
    return PolyExpr({((vi, 1),): Fraction(1)})


def poly_add(a: PolyExpr | NumberLike, b: PolyExpr | NumberLike) -> PolyExpr:
    pa, pb = _as_poly(a), _as_poly(b)
    acc = dict(pa._monoms)
    for m, c in pb._monoms.items():
        acc[m] = acc.get(m, Fraction(0)) + c
    return PolyExpr(acc)


def poly_sub(a: PolyExpr | NumberLike, b: PolyExpr | NumberLike) -> PolyExpr:
    pa, pb = _as_poly(a), _as_poly(b)
    acc = dict(pa._monoms)
    for m, c in pb._monoms.items():
        acc[m] = acc.get(m, Fraction(0)) - c
    return PolyExpr(acc)


def poly_mul(a: PolyExpr | NumberLike, b: PolyExpr | NumberLike) -> PolyExpr:
    pa, pb = _as_poly(a), _as_poly(b)
    acc: dict[tuple[tuple[int, int], ...], Fraction] = {}
    for ma, ca in pa._monoms.items():
        for mb, cb in pb._monoms.items():
            comb = dict(ma)
            for vi, pw in mb:
                nv = comb.get(vi, 0) + pw
                _validate_int_range("exp", nv, 0, _U32_MAX)
                comb[vi] = nv
            key = tuple(sorted(comb.items()))
            acc[key] = acc.get(key, Fraction(0)) + ca * cb
    return PolyExpr(acc)


def poly_sq(a: PolyExpr | NumberLike) -> PolyExpr:
    pa = _as_poly(a)
    return poly_mul(pa, pa)


def dist_sq_2d(
    x1: PolyExpr | NumberLike,
    y1: PolyExpr | NumberLike,
    x2: PolyExpr | NumberLike,
    y2: PolyExpr | NumberLike,
) -> PolyExpr:
    return poly_add(poly_sq(poly_sub(x1, x2)), poly_sq(poly_sub(y1, y2)))


def dist_sq_3d(
    x1: PolyExpr | NumberLike,
    y1: PolyExpr | NumberLike,
    z1: PolyExpr | NumberLike,
    x2: PolyExpr | NumberLike,
    y2: PolyExpr | NumberLike,
    z2: PolyExpr | NumberLike,
) -> PolyExpr:
    return poly_add(
        poly_add(poly_sq(poly_sub(x1, x2)), poly_sq(poly_sub(y1, y2))),
        poly_sq(poly_sub(z1, z2)),
    )


def tangent_circle_circle_eq(
    x: PolyExpr | NumberLike,
    y: PolyExpr | NumberLike,
    r: PolyExpr | NumberLike,
    cx: PolyExpr | NumberLike,
    cy: PolyExpr | NumberLike,
    r_ref: PolyExpr | NumberLike,
) -> PolyExpr:
    """External circle-circle tangency polynomial `(x-cx)^2 + (y-cy)^2 - (r + r_ref)^2`."""
    return poly_sub(dist_sq_2d(x, y, cx, cy), poly_sq(poly_add(r, r_ref)))


@dataclass(frozen=True)
class PolyIneq:
    poly: PolyExpr
    kind: int = INEQ_GT

    def __post_init__(self) -> None:
        if not isinstance(self.poly, PolyExpr):
            object.__setattr__(self, "poly", _as_poly(self.poly))
        _validate_int_range("kind", self.kind, INEQ_GT, INEQ_NE)


@dataclass(frozen=True)
class PolySystem:
    """General 0-D semi-algebraic polynomial system over `nvars` unknowns (`1..16`)."""

    nvars: int
    eqs: tuple[PolyExpr, ...]
    ineqs: tuple[PolyIneq, ...] = ()
    max_deg: int = 0

    def __init__(
        self,
        nvars: int,
        eqs: Sequence[PolyExpr],
        ineqs: Sequence[PolyIneq | tuple[PolyExpr, int]] = (),
        max_deg: int = 0,
    ) -> None:
        nv = _validate_int_range("nvars", nvars, 1, FLINT_SOLVE_MAX_VARS)
        md = _validate_int_range("max_deg", max_deg, 0, FLINT_SOLVE_MAX_DEG)
        norm_eqs = tuple(_as_poly(e) for e in eqs)
        norm_ineqs: list[PolyIneq] = []
        for iq in ineqs:
            if isinstance(iq, PolyIneq):
                norm_ineqs.append(iq)
            elif isinstance(iq, tuple) and len(iq) == 2:
                norm_ineqs.append(PolyIneq(_as_poly(iq[0]), iq[1]))
            else:
                raise TypeError(f"Expected PolyIneq or (PolyExpr, kind), got {type(iq).__name__}")
        for p in [*norm_eqs, *(q.poly for q in norm_ineqs)]:
            for t in p.terms:
                for vi, _ in t.exps:
                    if vi >= nv:
                        raise ValueError(f"Variable index {vi} out of range for nvars={nv}")
        object.__setattr__(self, "nvars", nv)
        object.__setattr__(self, "eqs", norm_eqs)
        object.__setattr__(self, "ineqs", tuple(norm_ineqs))
        object.__setattr__(self, "max_deg", md)


# ============================================================================
# 4. Internal FFI Packing & Unpacking Helpers
# ============================================================================


def _pack_poly_list(
    polys: Sequence[PolyExpr], nvars: int
) -> tuple[Any, int, Any, Any, list[bytes]]:
    flat_terms: list[_PybSolveTerm] = []
    offsets: list[int] = []
    lens: list[int] = []
    keep_bytes: list[bytes] = []
    for p in polys:
        offsets.append(len(flat_terms))
        p_terms = p.terms
        lens.append(len(p_terms))
        for t in p_terms:
            exp_arr = (ctypes.c_uint32 * FLINT_SOLVE_MAX_VARS)()
            for vi, pw in t.exps:
                if vi >= nvars:
                    raise ValueError(f"Variable index {vi} >= nvars={nvars}")
                exp_arr[vi] = pw
            num = t.coeff.numerator
            den = t.coeff.denominator
            if _I64_MIN <= num <= _I64_MAX and 1 <= den <= _I64_MAX:
                flat_terms.append(_PybSolveTerm(num=num, den=den, num_str=None, den_str=None, exp=exp_arr))
            else:
                nb = str(num).encode("ascii")
                db = str(den).encode("ascii")
                keep_bytes.append(nb)
                keep_bytes.append(db)
                flat_terms.append(_PybSolveTerm(num=0, den=1, num_str=nb, den_str=db, exp=exp_arr))
    n_tot = len(flat_terms)
    c_terms = (_PybSolveTerm * max(1, n_tot))(*flat_terms) if n_tot > 0 else None
    n_p = len(polys)
    c_off = (ctypes.c_uint32 * max(1, n_p))(*offsets) if n_p > 0 else None
    c_len = (ctypes.c_uint32 * max(1, n_p))(*lens) if n_p > 0 else None
    return c_terms, n_tot, c_off, c_len, keep_bytes


def _pack_sys(sys_obj: PolySystem) -> tuple[Any, ...]:
    if not isinstance(sys_obj, PolySystem):
        raise TypeError(f"Expected PolySystem, got {type(sys_obj).__name__}")
    eq_t, n_eq_t, eq_o, eq_l, kb1 = _pack_poly_list(sys_obj.eqs, sys_obj.nvars)
    iq_t, n_iq_t, iq_o, iq_l, kb2 = _pack_poly_list([q.poly for q in sys_obj.ineqs], sys_obj.nvars)
    n_iq = len(sys_obj.ineqs)
    iq_k = (ctypes.c_int32 * max(1, n_iq))(*[q.kind for q in sys_obj.ineqs]) if n_iq > 0 else None
    return (
        sys_obj.nvars,
        sys_obj.max_deg,
        eq_t,
        n_eq_t,
        eq_o,
        eq_l,
        len(sys_obj.eqs),
        iq_t,
        n_iq_t,
        iq_o,
        iq_l,
        iq_k,
        n_iq,
        kb1 + kb2,
    )


def _pack_field(field: AlgField) -> tuple[int, Any, Any, bytes, bytes, bytes, bytes, list[bytes]]:
    if not isinstance(field, AlgField):
        raise TypeError(f"Expected AlgField, got {type(field).__name__}")
    deg = _validate_int_range("field.deg", field.deg, 1, FLINT_SOLVE_MAX_DEG)
    if len(field.minpoly) != deg + 1:
        raise ValueError(f"minpoly length {len(field.minpoly)} != deg + 1 ({deg + 1})")
    keep: list[bytes] = []
    mp_n_arr = (ctypes.c_char_p * (deg + 1))()
    mp_d_arr = (ctypes.c_char_p * (deg + 1))()
    one_b = b"1"
    keep.append(one_b)
    for i, c in enumerate(field.minpoly):
        cf = pq.as_rat(c)
        nb = str(cf.numerator).encode("ascii")
        db = str(cf.denominator).encode("ascii")
        keep.extend((nb, db))
        mp_n_arr[i] = nb
        mp_d_arr[i] = db
    lo = pq.as_rat(field.theta_lo)
    hi = pq.as_rat(field.theta_hi)
    lo_n, lo_d = str(lo.numerator).encode("ascii"), str(lo.denominator).encode("ascii")
    hi_n, hi_d = str(hi.numerator).encode("ascii"), str(hi.denominator).encode("ascii")
    keep.extend((lo_n, lo_d, hi_n, hi_d))
    return deg, mp_n_arr, mp_d_arr, lo_n, lo_d, hi_n, hi_d, keep


def _read_frac(getter: Any, *args: Any) -> Fraction:
    nbuf = ctypes.create_string_buffer(2048)
    dbuf = ctypes.create_string_buffer(2048)
    if not getter(*args, nbuf, len(nbuf), dbuf, len(dbuf)):
        raise RuntimeError("Failed reading exact rational from FLINT bridge")
    return Fraction(int(nbuf.value.decode("ascii")), int(dbuf.value.decode("ascii")))


def _extract_solve_result(lib: ctypes.CDLL, handle: int) -> SolveResult:
    n_roots = ctypes.c_uint32(0)
    is_zd = ctypes.c_int32(0)
    qdim = ctypes.c_uint32(0)
    all_cert = ctypes.c_int32(0)
    if not lib.pyb_solve_res_summary(
        handle,
        ctypes.byref(n_roots),
        ctypes.byref(is_zd),
        ctypes.byref(qdim),
        ctypes.byref(all_cert),
    ):
        raise RuntimeError("pyb_solve_res_summary failed")

    roots: list[SolveRoot] = []
    for r in range(int(n_roots.value)):
        deg_c = ctypes.c_uint32(0)
        nv_c = ctypes.c_uint32(0)
        cert_c = ctypes.c_int32(0)
        th_c = ctypes.c_double(0.0)
        if not lib.pyb_solve_res_root_info(
            handle, r, ctypes.byref(deg_c), ctypes.byref(nv_c), ctypes.byref(cert_c), ctypes.byref(th_c)
        ):
            raise RuntimeError(f"pyb_solve_res_root_info failed for root {r}")
        deg = int(deg_c.value)
        nv = int(nv_c.value)

        mp_coeffs: list[int] = []
        for j in range(deg + 1):
            fr = _read_frac(lib.pyb_solve_res_root_minpoly, handle, r, j)
            if fr.denominator != 1:
                raise RuntimeError(f"Non-integer minimal polynomial coefficient {fr}")
            mp_coeffs.append(fr.numerator)

        mp_buf = ctypes.create_string_buffer(1024)
        lib.pyb_solve_res_root_minpoly_str(handle, r, mp_buf, len(mp_buf))
        mp_str = mp_buf.value.decode("utf-8", errors="replace")

        tlo = _read_frac(lib.pyb_solve_res_root_bracket, handle, r, 0)
        thi = _read_frac(lib.pyb_solve_res_root_bracket, handle, r, 1)
        field = AlgField(
            deg=deg,
            minpoly=tuple(mp_coeffs),
            theta_lo=tlo,
            theta_hi=thi,
            theta_approx=float(th_c.value),
            minpoly_str=mp_str,
        )

        coords: list[tuple[Fraction, ...]] = []
        approx_vals: list[float] = []
        for v in range(nv):
            row = tuple(_read_frac(lib.pyb_solve_res_root_coord, handle, r, v, j) for j in range(deg))
            coords.append(row)
            av = ctypes.c_double(0.0)
            lib.pyb_solve_res_root_approx(handle, r, v, ctypes.byref(av))
            approx_vals.append(float(av.value))

        roots.append(
            SolveRoot(
                field=field,
                coords=tuple(coords),
                approx_vals=tuple(approx_vals),
                rur_certified=bool(cert_c.value),
            )
        )

    return SolveResult(
        roots=roots,
        is_zero_dim=bool(is_zd.value),
        quotient_dim=int(qdim.value),
        status=FLINT_SOLVE_OK,
    )


def _solve_raw_handle(sys_obj: PolySystem) -> tuple[ctypes.CDLL, int]:
    lib = _get_v02_lib(require_solve=True)
    packed = _pack_sys(sys_obj)
    *c_args, _keep = packed
    rc = ctypes.c_int32(0)
    handle = lib.pyb_flint_solve_system(*c_args, ctypes.byref(rc))
    rc_val = int(rc.value)
    if not handle or rc_val != FLINT_SOLVE_OK:
        if handle:
            lib.pyb_solve_res_free(handle)
        if rc_val == FLINT_SOLVE_POS_DIM:
            raise PositiveDimError("Polynomial system is positive-dimensional / underconstrained")
        if rc_val == FLINT_SOLVE_DEG_EXCEEDED:
            raise DegreeExceededError(
                f"Primitive field degree exceeded limit (max_deg={sys_obj.max_deg or FLINT_SOLVE_MAX_DEG})"
            )
        raise RuntimeError(f"flint_solve_system failed with code {rc_val}")
    return lib, int(handle)


# ============================================================================
# 5. Public Direct Solver Entrypoints
# ============================================================================


def flint_solve_system(sys_obj: PolySystem) -> SolveResult:
    """Solve a 0-D semi-algebraic system via `flint_solve_system` and verify
    every returned root with independent `flint_solve_check_rur_cert`."""
    lib, handle = _solve_raw_handle(sys_obj)
    try:
        res = _extract_solve_result(lib, handle)
    finally:
        lib.pyb_solve_res_free(handle)

    if not res.is_zero_dim:
        raise PositiveDimError("System did not certify as 0-dimensional")
    for idx, rt in enumerate(res.roots):
        if not rt.rur_certified:
            raise RuntimeError(f"Root #{idx} failed independent flint_solve_check_rur_cert")
    return res


def for_each_solve(sys_obj: PolySystem) -> list[SolveRoot]:
    """Return all RUR-certified real algebraic solutions of a 0-D `PolySystem`."""
    return flint_solve_system(sys_obj).roots


def the_solve(sys_obj: PolySystem) -> SolveRoot:
    """Fail-closed unique solver: returns the unique RUR-certified real solution
    or raises `ValueError` / `PositiveDimError` / `DegreeExceededError`."""
    res = flint_solve_system(sys_obj)
    if len(res.roots) != 1:
        raise ValueError(
            f"the_solve expected exactly 1 certified real solution, found {len(res.roots)}"
        )
    if not res.roots[0].rur_certified:
        raise RuntimeError("Unique solution failed independent RUR certificate check")
    return res.roots[0]


def flint_nf_join_primitive(field_a: AlgField, field_b: AlgField) -> NfJoinResult:
    """Join `Q(alpha)` and `Q(beta)` into a single real primitive field `Q(theta)`
    with D5 dynamic splitting and exact rational embeddings."""
    lib = _get_v02_lib(require_solve=True)
    da, man, mad, lan, lad, han, had, _ka = _pack_field(field_a)
    db, mbn, mbd, lbn, lbd, hbn, hbd, _kb = _pack_field(field_b)
    rc = ctypes.c_int32(0)
    jh = lib.pyb_flint_nf_join_primitive(
        da, man, mad, lan, lad, han, had,
        db, mbn, mbd, lbn, lbd, hbn, hbd,
        ctypes.byref(rc),
    )
    rc_val = int(rc.value)
    if not jh or rc_val != FLINT_SOLVE_OK:
        if jh:
            lib.pyb_nf_join_free(jh)
        if rc_val == FLINT_SOLVE_DEG_EXCEEDED:
            raise DegreeExceededError("Joined primitive field degree exceeded FLINT_SOLVE_MAX_DEG")
        raise RuntimeError(f"flint_nf_join_primitive failed with code {rc_val}")
    try:
        deg_c = ctypes.c_uint32(0)
        th_c = ctypes.c_double(0.0)
        mp_buf = ctypes.create_string_buffer(1024)
        if not lib.pyb_nf_join_info(jh, ctypes.byref(deg_c), ctypes.byref(th_c), mp_buf, len(mp_buf)):
            raise RuntimeError("pyb_nf_join_info failed")
        deg = int(deg_c.value)
        mp: list[int] = []
        for j in range(deg + 1):
            fr = _read_frac(lib.pyb_nf_join_minpoly, jh, j)
            if fr.denominator != 1:
                raise RuntimeError(f"Non-integer joined minimal polynomial coeff {fr}")
            mp.append(fr.numerator)
        tlo = _read_frac(lib.pyb_nf_join_bracket, jh, 0)
        thi = _read_frac(lib.pyb_nf_join_bracket, jh, 1)
        joined = AlgField(
            deg=deg,
            minpoly=tuple(mp),
            theta_lo=tlo,
            theta_hi=thi,
            theta_approx=float(th_c.value),
            minpoly_str=mp_buf.value.decode("utf-8", errors="replace"),
        )
        a_emb = tuple(_read_frac(lib.pyb_nf_join_embed, jh, 0, j) for j in range(deg))
        b_emb = tuple(_read_frac(lib.pyb_nf_join_embed, jh, 1, j) for j in range(deg))
        return NfJoinResult(joined=joined, a_in_joined=a_emb, b_in_joined=b_emb)
    finally:
        lib.pyb_nf_join_free(jh)


def flint_nf_eval_sign(field: AlgField, poly_coeffs: Sequence[NumberLike]) -> int:
    """Certify exact sign `{-1, 0, +1}` of `sum_j poly_coeffs[j] * theta^j` in `Q(theta)`."""
    lib = _get_v02_lib(require_solve=True)
    deg, mn, md, ln, ld, hn, hd, keep = _pack_field(field)
    plen = _validate_int_range("len(poly_coeffs)", len(poly_coeffs), 0, 256)
    pn_arr = (ctypes.c_char_p * max(1, plen))()
    pd_arr = (ctypes.c_char_p * max(1, plen))()
    for i, c in enumerate(poly_coeffs):
        cf = pq.as_rat(c)
        nb = str(cf.numerator).encode("ascii")
        db = str(cf.denominator).encode("ascii")
        keep.extend((nb, db))
        pn_arr[i] = nb
        pd_arr[i] = db
    sgn = ctypes.c_int32(0)
    rc = int(
        lib.pyb_flint_nf_eval_sign(
            deg, mn, md, ln, ld, hn, hd,
            pn_arr if plen > 0 else None,
            pd_arr if plen > 0 else None,
            plen,
            ctypes.byref(sgn),
        )
    )
    if rc != FLINT_SOLVE_OK:
        raise RuntimeError(f"flint_nf_eval_sign failed with code {rc}")
    return int(sgn.value)


def flint_solve_check_rur_cert(sys_obj: PolySystem, root: SolveRoot) -> bool:
    """Independent proof-carrying RUR certificate verifier (returns True iff certified)."""
    lib = _get_v02_lib(require_solve=True)
    if not isinstance(root, SolveRoot):
        raise TypeError(f"Expected SolveRoot, got {type(root).__name__}")
    packed = _pack_sys(sys_obj)
    *c_sys_args, keep = packed
    deg, mn, md, ln, ld, hn, hd, kf = _pack_field(root.field)
    keep.extend(kf)
    if len(root.coords) != sys_obj.nvars:
        return False
    flat_n: list[bytes] = []
    flat_d: list[bytes] = []
    for row in root.coords:
        if len(row) != deg:
            return False
        for c in row:
            cf = pq.as_rat(c)
            flat_n.append(str(cf.numerator).encode("ascii"))
            flat_d.append(str(cf.denominator).encode("ascii"))
    keep.extend(flat_n)
    keep.extend(flat_d)
    nc = len(flat_n)
    cn_arr = (ctypes.c_char_p * max(1, nc))(*flat_n)
    cd_arr = (ctypes.c_char_p * max(1, nc))(*flat_d)
    rc = int(
        lib.pyb_flint_solve_check_rur_cert(
            *c_sys_args, deg, mn, md, ln, ld, hn, hd, cn_arr, cd_arr, nc
        )
    )
    if rc == FLINT_SOLVE_OK:
        return True
    if rc == FLINT_SOLVE_REJECT:
        return False
    raise RuntimeError(f"flint_solve_check_rur_cert errored with code {rc}")


@dataclass(frozen=True)
class SparsePolySystem:
    """Arbitrary-size 0-D semi-algebraic polynomial system (`1..256` vars) for DM/Owen/Sitharam."""

    nvars: int
    eqs: tuple[PolyExpr, ...]
    ineqs: tuple[PolyIneq, ...] = ()
    max_deg: int = 0

    def __init__(
        self,
        nvars: int,
        eqs: Sequence[PolyExpr],
        ineqs: Sequence[PolyIneq | tuple[PolyExpr, int]] = (),
        max_deg: int = 0,
    ) -> None:
        nv = _validate_int_range("nvars", nvars, 1, FLINT_SOLVE_DM_MAX_VARS)
        md = _validate_int_range("max_deg", max_deg, 0, FLINT_SOLVE_MAX_DEG)
        norm_eqs = tuple(_as_poly(e) for e in eqs)
        norm_ineqs: list[PolyIneq] = []
        for iq in ineqs:
            if isinstance(iq, PolyIneq):
                norm_ineqs.append(iq)
            elif isinstance(iq, tuple) and len(iq) == 2:
                norm_ineqs.append(PolyIneq(_as_poly(iq[0]), iq[1]))
            else:
                raise TypeError(f"Expected PolyIneq or (PolyExpr, kind), got {type(iq).__name__}")
        for p in [*norm_eqs, *(q.poly for q in norm_ineqs)]:
            for t in p.terms:
                for vi, _ in t.exps:
                    if vi >= nv:
                        raise ValueError(f"Variable index {vi} out of range for nvars={nv}")
        object.__setattr__(self, "nvars", nv)
        object.__setattr__(self, "eqs", norm_eqs)
        object.__setattr__(self, "ineqs", tuple(norm_ineqs))
        object.__setattr__(self, "max_deg", md)


def _pack_sparse_poly_list(
    polys: Sequence[PolyExpr], nvars: int
) -> tuple[Any, int, Any, int, Any, Any, list[bytes]]:
    flat_vps: list[_PybSparseVarPow] = []
    flat_terms: list[_PybSparseTerm] = []
    offsets: list[int] = []
    lens: list[int] = []
    keep_bytes: list[bytes] = []
    for p in polys:
        offsets.append(len(flat_terms))
        p_terms = p.terms
        lens.append(len(p_terms))
        for t in p_terms:
            vp_off = len(flat_vps)
            for vi, pw in t.exps:
                if vi >= nvars:
                    raise ValueError(f"Variable index {vi} >= nvars={nvars}")
                flat_vps.append(_PybSparseVarPow(var=vi, exp=pw))
            vp_len = len(flat_vps) - vp_off
            num, den = t.coeff.numerator, t.coeff.denominator
            if _I64_MIN <= num <= _I64_MAX and 1 <= den <= _I64_MAX:
                flat_terms.append(
                    _PybSparseTerm(num=num, den=den, num_str=None, den_str=None, vp_offset=vp_off, vp_len=vp_len)
                )
            else:
                nb, db = str(num).encode("ascii"), str(den).encode("ascii")
                keep_bytes.extend((nb, db))
                flat_terms.append(
                    _PybSparseTerm(num=0, den=1, num_str=nb, den_str=db, vp_offset=vp_off, vp_len=vp_len)
                )
    n_vps, n_terms, n_p = len(flat_vps), len(flat_terms), len(polys)
    c_vps = (_PybSparseVarPow * max(1, n_vps))(*flat_vps) if n_vps > 0 else None
    c_terms = (_PybSparseTerm * max(1, n_terms))(*flat_terms) if n_terms > 0 else None
    c_off = (ctypes.c_uint32 * max(1, n_p))(*offsets) if n_p > 0 else None
    c_len = (ctypes.c_uint32 * max(1, n_p))(*lens) if n_p > 0 else None
    return c_vps, n_vps, c_terms, n_terms, c_off, c_len, keep_bytes


def _pack_sparse_sys(sys_obj: PolySystem | SparsePolySystem) -> tuple[Any, ...]:
    if not isinstance(sys_obj, (PolySystem, SparsePolySystem)):
        raise TypeError(f"Expected PolySystem or SparsePolySystem, got {type(sys_obj).__name__}")
    eq_vp, n_eq_vp, eq_t, n_eq_t, eq_o, eq_l, kb1 = _pack_sparse_poly_list(sys_obj.eqs, sys_obj.nvars)
    iq_vp, n_iq_vp, iq_t, n_iq_t, iq_o, iq_l, kb2 = _pack_sparse_poly_list(
        [q.poly for q in sys_obj.ineqs], sys_obj.nvars
    )
    n_iq = len(sys_obj.ineqs)
    iq_k = (ctypes.c_int32 * max(1, n_iq))(*[q.kind for q in sys_obj.ineqs]) if n_iq > 0 else None
    return (
        sys_obj.nvars, sys_obj.max_deg,
        eq_vp, n_eq_vp, eq_t, n_eq_t, eq_o, eq_l, len(sys_obj.eqs),
        iq_vp, n_iq_vp, iq_t, n_iq_t, iq_o, iq_l, iq_k, n_iq,
        kb1 + kb2,
    )


def _solve_dm_raw_handle(sys_obj: PolySystem | SparsePolySystem) -> tuple[ctypes.CDLL, int, DmStats]:
    lib = _get_v02_lib(require_solve=True)
    *c_args, _keep = _pack_sparse_sys(sys_obj)
    c_stats = _PybDmStats()
    rc = ctypes.c_int32(0)
    handle = lib.pyb_flint_solve_system_dm(*c_args, ctypes.byref(c_stats), ctypes.byref(rc))
    rc_val = int(rc.value)
    if not handle or rc_val != FLINT_SOLVE_OK:
        if handle:
            lib.pyb_solve_res_free(handle)
        if rc_val == FLINT_SOLVE_POS_DIM:
            raise PositiveDimError("Polynomial system is positive-dimensional / underconstrained")
        if rc_val == FLINT_SOLVE_DEG_EXCEEDED:
            raise DegreeExceededError(
                f"Primitive field degree exceeded limit (max_deg={sys_obj.max_deg or FLINT_SOLVE_MAX_DEG})"
            )
        raise RuntimeError(f"flint_solve_system_dm failed with code {rc_val}")
    stats = DmStats(
        n_linear_elim=int(c_stats.n_linear_elim),
        n_scc_blocks=int(c_stats.n_scc_blocks),
        max_block_vars=int(c_stats.max_block_vars),
        max_block_eqs=int(c_stats.max_block_eqs),
        n_nf_joins=int(c_stats.n_nf_joins),
    )
    return lib, int(handle), stats


def flint_solve_system_dm(sys_obj: PolySystem | SparsePolySystem) -> tuple[SolveResult, DmStats]:
    """Solve an arbitrary-size (`nvars <= 256`) 0-D semi-algebraic system using C11 DM + sparse RUR cert."""
    lib, handle, stats = _solve_dm_raw_handle(sys_obj)
    try:
        res = _extract_solve_result(lib, handle)
    finally:
        lib.pyb_solve_res_free(handle)
    if not res.is_zero_dim:
        raise PositiveDimError("System did not certify as 0-dimensional")
    for idx, rt in enumerate(res.roots):
        if not rt.rur_certified:
            raise RuntimeError(f"DM Root #{idx} failed independent sparse RUR certification")
    return res, stats


def for_each_solve_dm(sys_obj: PolySystem | SparsePolySystem) -> tuple[list[SolveRoot], DmStats]:
    """Return all sparse-RUR-certified real algebraic solutions via C11 DM decomposition."""
    res, stats = flint_solve_system_dm(sys_obj)
    return res.roots, stats


def the_solve_dm(sys_obj: PolySystem | SparsePolySystem) -> tuple[SolveRoot, DmStats]:
    """Fail-closed unique solver via C11 Dulmage-Mendelsohn decomposition."""
    res, stats = flint_solve_system_dm(sys_obj)
    if len(res.roots) != 1:
        raise ValueError(f"the_solve_dm expected exactly 1 certified real solution, found {len(res.roots)}")
    if not res.roots[0].rur_certified:
        raise RuntimeError("Unique DM solution failed independent sparse RUR certificate check")
    return res.roots[0], stats


def flint_solve_check_rur_cert_sparse(
    sys_obj: PolySystem | SparsePolySystem, root: SolveRoot
) -> bool:
    """Independent proof-carrying sparse RUR certifier (`nvars <= 256`, live x86-64 `NativeBRepRurNfp`)."""
    lib = _get_v02_lib(require_solve=True)
    if not isinstance(root, SolveRoot):
        raise TypeError(f"Expected SolveRoot, got {type(root).__name__}")
    *c_sys_args, keep = _pack_sparse_sys(sys_obj)
    deg, mn, md, ln, ld, hn, hd, kf = _pack_field(root.field)
    keep.extend(kf)
    if len(root.coords) != sys_obj.nvars:
        return False
    flat_n: list[bytes] = []
    flat_d: list[bytes] = []
    for row in root.coords:
        if len(row) != deg:
            return False
        for c in row:
            cf = pq.as_rat(c)
            flat_n.append(str(cf.numerator).encode("ascii"))
            flat_d.append(str(cf.denominator).encode("ascii"))
    keep.extend(flat_n)
    keep.extend(flat_d)
    nc = len(flat_n)
    cn_arr = (ctypes.c_char_p * max(1, nc))(*flat_n)
    cd_arr = (ctypes.c_char_p * max(1, nc))(*flat_d)
    rc = int(
        lib.pyb_flint_solve_check_rur_cert_sparse(
            *c_sys_args, deg, mn, md, ln, ld, hn, hd, cn_arr, cd_arr, nc
        )
    )
    if rc == FLINT_SOLVE_OK:
        return True
    if rc == FLINT_SOLVE_REJECT:
        return False
    raise RuntimeError(f"flint_solve_check_rur_cert_sparse errored with code {rc}")


# ============================================================================
# 6. `AlgPool` / `AlgScalar` & `BREP_NF_PRIMITIVE` (`deg <= 16`) Geometry
# ============================================================================


class AlgScalar:
    """Exact algebraic scalar handle living inside an `AlgPool` (`Q(theta)`, `deg <= 16`)."""

    __slots__ = ("_pool", "_handle")

    def __init__(self, pool: "AlgPool", handle: _PybAlgHandle) -> None:
        if not handle.valid:
            raise ValueError("Invalid algebraic scalar handle")
        self._pool = pool
        self._handle = handle

    def _coerce(self, other: Union["AlgScalar", NumberLike]) -> "AlgScalar":
        if isinstance(other, AlgScalar):
            if other._pool is not self._pool:
                raise ValueError("Cannot combine AlgScalar handles from different AlgPools")
            return other
        return self._pool.rat(other)

    def _binop(self, other: Union["AlgScalar", NumberLike], fn_name: str) -> "AlgScalar":
        rhs = self._coerce(other)
        lib = _get_v02_lib(require_solve=True)
        out = _PybAlgHandle()
        ok = getattr(lib, fn_name)(self._pool._require_ptr(), self._handle, rhs._handle, ctypes.byref(out))
        if not ok or not out.valid:
            raise ArithmeticError(f"{fn_name} failed on exact algebraic scalars")
        return AlgScalar(self._pool, out)

    def __add__(self, other: Union["AlgScalar", NumberLike]) -> "AlgScalar":
        return self._binop(other, "pyb_alg_add")

    def __radd__(self, other: NumberLike) -> "AlgScalar":
        return self._coerce(other)._binop(self, "pyb_alg_add")

    def __sub__(self, other: Union["AlgScalar", NumberLike]) -> "AlgScalar":
        return self._binop(other, "pyb_alg_sub")

    def __rsub__(self, other: NumberLike) -> "AlgScalar":
        return self._coerce(other)._binop(self, "pyb_alg_sub")

    def __mul__(self, other: Union["AlgScalar", NumberLike]) -> "AlgScalar":
        return self._binop(other, "pyb_alg_mul")

    def __rmul__(self, other: NumberLike) -> "AlgScalar":
        return self._coerce(other)._binop(self, "pyb_alg_mul")

    def __truediv__(self, other: Union["AlgScalar", NumberLike]) -> "AlgScalar":
        return self._binop(other, "pyb_alg_div")

    def __rtruediv__(self, other: NumberLike) -> "AlgScalar":
        return self._coerce(other)._binop(self, "pyb_alg_div")

    def __neg__(self) -> "AlgScalar":
        lib = _get_v02_lib(require_solve=True)
        out = _PybAlgHandle()
        if not lib.pyb_alg_neg(self._pool._require_ptr(), self._handle, ctypes.byref(out)):
            raise ArithmeticError("pyb_alg_neg failed")
        return AlgScalar(self._pool, out)

    def sqrt(self) -> "AlgScalar":
        lib = _get_v02_lib(require_solve=True)
        out = _PybAlgHandle()
        if not lib.pyb_alg_sqrt(self._pool._require_ptr(), self._handle, ctypes.byref(out)):
            raise ValueError("Exact algebraic sqrt failed (negative radicand or degree exceeded)")
        return AlgScalar(self._pool, out)

    def sgn(self) -> int:
        lib = _get_v02_lib(require_solve=True)
        s = ctypes.c_int32(0)
        if not lib.pyb_alg_sgn(self._pool._require_ptr(), self._handle, ctypes.byref(s)):
            raise RuntimeError("pyb_alg_sgn failed")
        return int(s.value)

    def to_double(self) -> float:
        lib = _get_v02_lib(require_solve=True)
        v = ctypes.c_double(0.0)
        if not lib.pyb_alg_to_double(self._pool._require_ptr(), self._handle, ctypes.byref(v)):
            raise RuntimeError("pyb_alg_to_double failed")
        return float(v.value)

    def field_info(self) -> tuple[int, int, str]:
        lib = _get_v02_lib(require_solve=True)
        kind = ctypes.c_uint32(0)
        deg = ctypes.c_uint32(0)
        mp_buf = ctypes.create_string_buffer(1024)
        if not lib.pyb_alg_field_info(
            self._pool._require_ptr(),
            self._handle,
            ctypes.byref(kind),
            ctypes.byref(deg),
            mp_buf,
            len(mp_buf),
        ):
            raise RuntimeError("pyb_alg_field_info failed")
        return int(kind.value), int(deg.value), mp_buf.value.decode("utf-8", errors="replace")


class AlgPool:
    """RAII arena owning a native `BqAlgPool` for exact `Q(theta)` (`deg <= 16`) CAD construction."""

    __slots__ = ("_lib", "_ptr")

    def __init__(self) -> None:
        lib = _get_v02_lib(require_solve=True)
        ptr = lib.pyb_alg_pool_new()
        if not ptr:
            raise MemoryError("pyb_alg_pool_new() returned NULL")
        self._lib = lib
        self._ptr: int = int(ptr)

    def _require_ptr(self) -> int:
        if not self._ptr:
            raise RuntimeError("AlgPool has already been closed")
        return self._ptr

    def close(self) -> None:
        ptr = self._ptr
        if ptr:
            self._ptr = 0
            self._lib.pyb_alg_pool_free(ptr)

    def __enter__(self) -> "AlgPool":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass

    def rat(self, val: NumberLike) -> AlgScalar:
        f = pq.as_rat(val)
        out = _PybAlgHandle()
        ok = self._lib.pyb_alg_from_rat_str(
            self._require_ptr(),
            str(f.numerator).encode("ascii"),
            str(f.denominator).encode("ascii"),
            ctypes.byref(out),
        )
        if not ok or not out.valid:
            raise ValueError(f"Failed creating exact algebraic scalar from {val!r}")
        return AlgScalar(self, out)

    def scalar(self, val: AlgScalar | NumberLike) -> AlgScalar:
        if isinstance(val, AlgScalar):
            if val._pool is not self:
                raise ValueError("AlgScalar belongs to a different AlgPool")
            return val
        return self.rat(val)

    def solve_system(self, sys_obj: PolySystem) -> tuple[SolveResult, list[tuple[AlgScalar, ...]]]:
        """Solve `sys_obj`, verify every RUR cert, and import all solutions into this `AlgPool`."""
        lib, handle = _solve_raw_handle(sys_obj)
        try:
            res = _extract_solve_result(lib, handle)
            if not res.is_zero_dim:
                raise PositiveDimError("System did not certify as 0-dimensional")
            imported: list[tuple[AlgScalar, ...]] = []
            for r_idx, rt in enumerate(res.roots):
                if not rt.rur_certified:
                    raise RuntimeError(f"Root #{r_idx} failed independent RUR certificate check")
                row: list[AlgScalar] = []
                for v_idx in range(sys_obj.nvars):
                    h = _PybAlgHandle()
                    if not lib.pyb_alg_from_solve_root_var(
                        self._require_ptr(), handle, r_idx, v_idx, ctypes.byref(h)
                    ):
                        raise RuntimeError(f"Failed importing solved var ({r_idx}, {v_idx}) into AlgPool")
                    row.append(AlgScalar(self, h))
                imported.append(tuple(row))
            return res, imported
        finally:
            lib.pyb_solve_res_free(handle)

    def the_solve(self, sys_obj: PolySystem) -> tuple[SolveRoot, tuple[AlgScalar, ...]]:
        """Solve `sys_obj` fail-closed for a unique certified root and return `(root, scalars)`."""
        res, imported = self.solve_system(sys_obj)
        if len(res.roots) != 1:
            raise ValueError(
                f"the_solve expected exactly 1 certified real solution, found {len(res.roots)}"
            )
        return res.roots[0], imported[0]

    def for_each_solve(self, sys_obj: PolySystem) -> list[tuple[SolveRoot, tuple[AlgScalar, ...]]]:
        """Solve `sys_obj` and return `[(root, scalars), ...]` for every certified real root."""
        res, imported = self.solve_system(sys_obj)
        return list(zip(res.roots, imported))

    def import_root(self, root: SolveRoot) -> tuple[AlgScalar, ...]:
        """Import any certified `SolveRoot` (from DM, Owen, or Sitharam) into this `AlgPool`."""
        if not isinstance(root, SolveRoot):
            raise TypeError(f"Expected SolveRoot, got {type(root).__name__}")
        if not root.rur_certified:
            raise RuntimeError("Refusing to import uncertified SolveRoot into AlgPool")
        deg, mn, md, ln, ld, hn, hd, keep = _pack_field(root.field)
        out_scalars: list[AlgScalar] = []
        for v_idx, poly_row in enumerate(root.coords):
            if len(poly_row) != deg:
                raise ValueError(f"Coordinate #{v_idx} length {len(poly_row)} != field.deg {deg}")
            pn = [str(pq.as_rat(c).numerator).encode("ascii") for c in poly_row]
            pd = [str(pq.as_rat(c).denominator).encode("ascii") for c in poly_row]
            keep.extend(pn)
            keep.extend(pd)
            pn_arr = (ctypes.c_char_p * deg)(*pn)
            pd_arr = (ctypes.c_char_p * deg)(*pd)
            h = _PybAlgHandle()
            if not self._lib.pyb_alg_from_field_poly(
                self._require_ptr(), deg, mn, md, ln, ld, hn, hd, pn_arr, pd_arr, deg, ctypes.byref(h)
            ):
                raise RuntimeError(f"Failed importing SolveRoot coord #{v_idx} into AlgPool")
            out_scalars.append(AlgScalar(self, h))
        return tuple(out_scalars)

    def solve_system_dm(
        self, sys_obj: PolySystem | SparsePolySystem
    ) -> tuple[SolveResult, DmStats, list[tuple[AlgScalar, ...]]]:
        """Solve an arbitrary-size (`nvars <= 256`) system via C11 DM + sparse RUR cert."""
        lib, handle, stats = _solve_dm_raw_handle(sys_obj)
        try:
            res = _extract_solve_result(lib, handle)
            if not res.is_zero_dim:
                raise PositiveDimError("System did not certify as 0-dimensional")
            imported: list[tuple[AlgScalar, ...]] = []
            for r_idx, rt in enumerate(res.roots):
                if not rt.rur_certified:
                    raise RuntimeError(f"DM Root #{r_idx} failed independent sparse RUR cert")
                row: list[AlgScalar] = []
                for v_idx in range(sys_obj.nvars):
                    h = _PybAlgHandle()
                    if not lib.pyb_alg_from_solve_root_var(
                        self._require_ptr(), handle, r_idx, v_idx, ctypes.byref(h)
                    ):
                        raise RuntimeError(f"Failed importing DM var ({r_idx}, {v_idx}) into AlgPool")
                    row.append(AlgScalar(self, h))
                imported.append(tuple(row))
            return res, stats, imported
        finally:
            lib.pyb_solve_res_free(handle)

    def the_solve_dm(
        self, sys_obj: PolySystem | SparsePolySystem
    ) -> tuple[SolveRoot, DmStats, tuple[AlgScalar, ...]]:
        """Fail-closed unique DM solver returning `(root, stats, scalars)`."""
        res, stats, imported = self.solve_system_dm(sys_obj)
        if len(res.roots) != 1:
            raise ValueError(
                f"the_solve_dm expected exactly 1 certified real solution, found {len(res.roots)}"
            )
        return res.roots[0], stats, imported[0]

    def the_solve_near(
        self,
        sys_obj: Any,
        guess: Sequence[NumberLike],
        box_rad: Union[NumberLike, Sequence[NumberLike]] = 1e-6,
        *,
        eps_res: float = 1e-10,
        kappa_max: float = 0.95,
        max_iter: int = 50,
        max_den: int | None = None,
    ) -> tuple[Any, tuple[AlgScalar, ...]]:
        """Run damped Newton from `guess`, certify via verified x86-64 SLVS2/SLVS1 Krawczyk,
        and import the certified coordinates into this `AlgPool`."""
        try:
            from . import slvs2_solve as _s2
        except ImportError:
            import slvs2_solve as _s2  # type: ignore[no-redef]

        rt = _s2.the_solve_near(
            sys_obj,
            guess,
            box_rad,
            eps_res=eps_res,
            kappa_max=kappa_max,
            max_iter=max_iter,
        )
        return rt, rt.alg_scalars(self, max_den=max_den)

    def make_box3(
        self,
        x0: AlgScalar | NumberLike,
        y0: AlgScalar | NumberLike,
        z0: AlgScalar | NumberLike,
        x1: AlgScalar | NumberLike,
        y1: AlgScalar | NumberLike,
        z1: AlgScalar | NumberLike,
    ) -> pq.Solid:
        return make_box3_alg(self, x0, y0, z0, x1, y1, z1)

    def make_cyl_z(
        self,
        cx: AlgScalar | NumberLike,
        cy: AlgScalar | NumberLike,
        r: AlgScalar | NumberLike,
        z0: AlgScalar | NumberLike,
        z1: AlgScalar | NumberLike,
    ) -> pq.Solid:
        return make_cyl_z_alg(self, cx, cy, r, z0, z1)

    def make_cone_z(
        self,
        cx: AlgScalar | NumberLike,
        cy: AlgScalar | NumberLike,
        r0: AlgScalar | NumberLike,
        r1: AlgScalar | NumberLike,
        z0: AlgScalar | NumberLike,
        z1: AlgScalar | NumberLike,
    ) -> pq.Solid:
        return make_cone_z_alg(self, cx, cy, r0, r1, z0, z1)

    def make_sphere(
        self,
        cx: AlgScalar | NumberLike,
        cy: AlgScalar | NumberLike,
        cz: AlgScalar | NumberLike,
        r: AlgScalar | NumberLike,
    ) -> pq.Solid:
        return make_sphere_alg(self, cx, cy, cz, r)

    def make_extrude_poly_z(
        self,
        pts: Sequence[tuple[AlgScalar | NumberLike, AlgScalar | NumberLike]],
        z0: AlgScalar | NumberLike,
        z1: AlgScalar | NumberLike,
    ) -> pq.Solid:
        return make_extrude_poly_z_alg(self, pts, z0, z1)


def make_box3_alg(
    pool: AlgPool,
    x0: AlgScalar | NumberLike,
    y0: AlgScalar | NumberLike,
    z0: AlgScalar | NumberLike,
    x1: AlgScalar | NumberLike,
    y1: AlgScalar | NumberLike,
    z1: AlgScalar | NumberLike,
) -> pq.Solid:
    lib = _get_v02_lib(require_solve=True)
    vals = [pool.scalar(v)._handle for v in (x0, y0, z0, x1, y1, z1)]
    ptr = lib.pyb_make_box3_alg(pool._require_ptr(), *vals)
    if not ptr:
        raise ValueError("Degenerate algebraic box3")
    return pq.Solid(ptr)


def make_cyl_z_alg(
    pool: AlgPool,
    cx: AlgScalar | NumberLike,
    cy: AlgScalar | NumberLike,
    r: AlgScalar | NumberLike,
    z0: AlgScalar | NumberLike,
    z1: AlgScalar | NumberLike,
) -> pq.Solid:
    lib = _get_v02_lib(require_solve=True)
    vals = [pool.scalar(v)._handle for v in (cx, cy, r, z0, z1)]
    ptr = lib.pyb_make_cyl_z_alg(pool._require_ptr(), *vals)
    if not ptr:
        raise ValueError("Degenerate algebraic cylinder")
    return pq.Solid(ptr)


def make_cone_z_alg(
    pool: AlgPool,
    cx: AlgScalar | NumberLike,
    cy: AlgScalar | NumberLike,
    r0: AlgScalar | NumberLike,
    r1: AlgScalar | NumberLike,
    z0: AlgScalar | NumberLike,
    z1: AlgScalar | NumberLike,
) -> pq.Solid:
    lib = _get_v02_lib(require_solve=True)
    vals = [pool.scalar(v)._handle for v in (cx, cy, r0, r1, z0, z1)]
    ptr = lib.pyb_make_cone_z_alg(pool._require_ptr(), *vals)
    if not ptr:
        raise ValueError("Degenerate algebraic cone")
    return pq.Solid(ptr)


def make_sphere_alg(
    pool: AlgPool,
    cx: AlgScalar | NumberLike,
    cy: AlgScalar | NumberLike,
    cz: AlgScalar | NumberLike,
    r: AlgScalar | NumberLike,
) -> pq.Solid:
    lib = _get_v02_lib(require_solve=True)
    vals = [pool.scalar(v)._handle for v in (cx, cy, cz, r)]
    ptr = lib.pyb_make_sphere_alg(pool._require_ptr(), *vals)
    if not ptr:
        raise ValueError("Degenerate algebraic sphere")
    return pq.Solid(ptr)


def make_extrude_poly_z_alg(
    pool: AlgPool,
    pts: Sequence[tuple[AlgScalar | NumberLike, AlgScalar | NumberLike]],
    z0: AlgScalar | NumberLike,
    z1: AlgScalar | NumberLike,
) -> pq.Solid:
    n = _validate_int_range("len(pts)", len(pts), 3, 65536)
    lib = _get_v02_lib(require_solve=True)
    xs = (_PybAlgHandle * n)(*[pool.scalar(p[0])._handle for p in pts])
    ys = (_PybAlgHandle * n)(*[pool.scalar(p[1])._handle for p in pts])
    hz0 = pool.scalar(z0)._handle
    hz1 = pool.scalar(z1)._handle
    ptr = lib.pyb_make_extrude_poly_z_alg(pool._require_ptr(), xs, ys, n, hz0, hz1)
    if not ptr:
        raise ValueError("Degenerate algebraic extruded polygon")
    return pq.Solid(ptr)


def shell_minpoly_str(solid: pq.Solid | pq.Workplane) -> str:
    """Return the exact integer minimal polynomial `M(z)` of `solid`'s number field."""
    s = solid.val() if isinstance(solid, pq.Workplane) else solid
    if not isinstance(s, pq.Solid):
        raise TypeError(f"Expected Solid or Workplane, got {type(solid).__name__}")
    lib = _get_v02_lib(require_solve=False)
    buf = ctypes.create_string_buffer(1024)
    if not lib.pyb_shell_minpoly_str(s._require_ptr(), buf, len(buf)):
        return "z"
    return buf.value.decode("utf-8", errors="replace")
