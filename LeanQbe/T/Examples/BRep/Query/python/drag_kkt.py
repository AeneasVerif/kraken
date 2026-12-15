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
"""Track 5 Prototype: Underconstrained Dragging & Exact Symbolic KKT Optimization.

Implements:
  1. Exact symbolic differentiation (`poly_deriv`, `poly_grad`, `poly_hessian`) and
     exact algebraic evaluation & cross-field comparison (`eval_poly_at_root`,
     `compare_alg_values`) over `BREP_NF_PRIMITIVE` (`Q(theta)`, `deg <= 16`) via
     `flint_nf_join_primitive` + `flint_nf_eval_sign`.
  2. Real `SLVS1` Krawczyk + Neumann rank/DOF native checker bridge wrapping
     `LeanQbe/T/Examples/NumOpt/Slvs/Src/c0/slvs1_krawczyk_checker.h` (pure-GPR
     dyadic ball arithmetic with exact `DOF = n_vars - m_eqs` certification).
  3. Underconstrained dragging (`drag_solve` & `drag_trajectory`):
       - `mode="pin"`: pinned-DOF exact algebraic solve via `flint_solve_system` +
         independent `flint_solve_check_rur_cert`.
       - `mode="min_dist"`: exact normal-equation KKT projection onto `F(x) = 0`
         via `flint_solve_system` + RUR cert + exact algebraic distance comparison.
       - `drag_trajectory`: smooth interactive minimum-norm Gauss-Newton manifold
         continuation certified at EVERY frame via `SLVS1` Krawczyk (`DOF = n - m`).
  4. Exact symbolic KKT optimization (`minimize_exact` / `maximize_exact`):
       - Active-set KKT enumeration over `g_i(x) = 0`, `h_j(x) >= 0`, exact
         RUR-certified stationary solves via `flint_solve_system` +
         `flint_solve_check_rur_cert`, and exact algebraic global optimum selection
         across heterogeneous primitive number fields via `flint_nf_join_primitive`
         + `flint_nf_eval_sign`.
"""

from __future__ import annotations

import ctypes
import hashlib
import itertools
import math
import os
import shutil
import struct
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

try:
    from . import pybrep_query as pq
    from . import solve_v02 as sv2
    from . import slvs2_solve as s2
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]
    import solve_v02 as sv2  # type: ignore[no-redef]
    import slvs2_solve as s2  # type: ignore[no-redef]

NumberLike = pq.NumberLike
PolyExpr = sv2.PolyExpr
PolyIneq = sv2.PolyIneq
PolySystem = sv2.PolySystem
AlgField = sv2.AlgField
SolveRoot = sv2.SolveRoot

# SLVS1 wire ABI constants (matching NumOpt/Slvs/runtime/slvs1_krawczyk_abi.h)
SLVS1_MAGIC = 0x3153564C
SLVS1_VERSION = 1
SLVS1_OK_KRAWCZYK = 1
SLVS1_OK_RESIDUAL = 2
SLVS1_ERR_BAD_WIRE = 3
SLVS1_ERR_RESIDUAL = 4
SLVS1_ERR_RANK = 5
SLVS1_ERR_KRAWCZYK = 6
SLVS1_ERR_DOMAIN = 7
SLVS1_ERR_SCRATCH = 8

SLVS1_OP_CONST = 0
SLVS1_OP_PARAM = 1
SLVS1_OP_ADD = 2
SLVS1_OP_SUB = 3
SLVS1_OP_MUL = 4
SLVS1_OP_DIV = 5
SLVS1_OP_NEG = 6
SLVS1_OP_SQRT = 7
SLVS1_OP_SQUARE = 8

SLVS1_STATUS_NAMES = {
    SLVS1_OK_KRAWCZYK: "SLVS1_OK_KRAWCZYK",
    SLVS1_OK_RESIDUAL: "SLVS1_OK_RESIDUAL",
    SLVS1_ERR_BAD_WIRE: "SLVS1_ERR_BAD_WIRE",
    SLVS1_ERR_RESIDUAL: "SLVS1_ERR_RESIDUAL",
    SLVS1_ERR_RANK: "SLVS1_ERR_RANK",
    SLVS1_ERR_KRAWCZYK: "SLVS1_ERR_KRAWCZYK",
    SLVS1_ERR_DOMAIN: "SLVS1_ERR_DOMAIN",
    SLVS1_ERR_SCRATCH: "SLVS1_ERR_SCRATCH",
}


# ============================================================================
# 1. Exact Symbolic Polynomial Differentiation & Evaluation
# ============================================================================


def poly_deriv(expr: PolyExpr | NumberLike, var_idx: int) -> PolyExpr:
    """Compute exact symbolic partial derivative `d(expr)/d(x_{var_idx})` over Q."""
    p = expr if isinstance(expr, PolyExpr) else pq.poly_const(expr)
    if var_idx < 0 or var_idx >= pq.FLINT_SOLVE_MAX_VARS:
        raise ValueError(f"var_idx {var_idx} out of range 0..{pq.FLINT_SOLVE_MAX_VARS - 1}")
    acc: dict[tuple[tuple[int, int], ...], Fraction] = {}
    for mon, coeff in p._monoms.items():
        d = dict(mon)
        pw = d.get(var_idx, 0)
        if pw <= 0:
            continue
        if pw == 1:
            del d[var_idx]
        else:
            d[var_idx] = pw - 1
        key = tuple(sorted(d.items()))
        acc[key] = acc.get(key, Fraction(0)) + coeff * pw
    return PolyExpr(acc)


def poly_grad(expr: PolyExpr | NumberLike, nvars: int) -> tuple[PolyExpr, ...]:
    """Return exact symbolic gradient `(dP/dx_0, ..., dP/dx_{nvars-1})`."""
    return tuple(poly_deriv(expr, i) for i in range(nvars))


def poly_hessian(expr: PolyExpr | NumberLike, nvars: int) -> tuple[tuple[PolyExpr, ...], ...]:
    """Return exact symbolic Hessian matrix `H[i][j] = d^2 P / (dx_i dx_j)`."""
    g = poly_grad(expr, nvars)
    return tuple(tuple(poly_deriv(g[i], j) for j in range(nvars)) for i in range(nvars))


def poly_is_zero(expr: PolyExpr) -> bool:
    return len(expr._monoms) == 0


def poly_eval_float(expr: PolyExpr, vals: Sequence[float]) -> float:
    """Fast IEEE-754 evaluation of a `PolyExpr` at `vals`."""
    total = 0.0
    for mon, coeff in expr._monoms.items():
        term = float(coeff)
        for vi, pw in mon:
            v = vals[vi]
            if pw == 1:
                term *= v
            elif pw == 2:
                term *= v * v
            else:
                term *= v ** pw
        total += term
    return total


def poly_eval_rat(expr: PolyExpr, vals: Sequence[NumberLike]) -> Fraction:
    """Exact rational evaluation of a `PolyExpr` at rational `vals`."""
    rvals = [pq.as_rat(v) for v in vals]
    total = Fraction(0)
    for mon, coeff in expr._monoms.items():
        term = coeff
        for vi, pw in mon:
            term *= rvals[vi] ** pw
        total += term
    return total


# ============================================================================
# 2. Exact Univariate Arithmetic in Q[z]/(M(z)) & Cross-Field Comparison
# ============================================================================


def _upoly_trim(p: Sequence[Fraction]) -> tuple[Fraction, ...]:
    arr = [Fraction(c) for c in p]
    while arr and arr[-1] == 0:
        arr.pop()
    return tuple(arr)


def _upoly_add(a: Sequence[Fraction], b: Sequence[Fraction]) -> tuple[Fraction, ...]:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _upoly_trim(out)


def _upoly_sub(a: Sequence[Fraction], b: Sequence[Fraction]) -> tuple[Fraction, ...]:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _upoly_trim(out)


def _upoly_neg(a: Sequence[Fraction]) -> tuple[Fraction, ...]:
    return _upoly_trim([-c for c in a])


def _upoly_scale(a: Sequence[Fraction], s: Fraction) -> tuple[Fraction, ...]:
    if s == 0:
        return ()
    return _upoly_trim([c * s for c in a])


def _upoly_mul(a: Sequence[Fraction], b: Sequence[Fraction]) -> tuple[Fraction, ...]:
    if not a or not b:
        return ()
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return _upoly_trim(out)


def _upoly_divmod(
    a: Sequence[Fraction], b: Sequence[Fraction]
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    rem = list(_upoly_trim(a))
    div = _upoly_trim(b)
    if not div:
        raise ZeroDivisionError("Univariate polynomial division by zero")
    db = len(div) - 1
    lcb = div[-1]
    if len(rem) - 1 < db:
        return (), tuple(rem)
    q = [Fraction(0)] * (len(rem) - db)
    while len(rem) - 1 >= db and rem:
        deg_diff = (len(rem) - 1) - db
        factor = rem[-1] / lcb
        q[deg_diff] = factor
        for j in range(db + 1):
            rem[deg_diff + j] -= factor * div[j]
        while rem and rem[-1] == 0:
            rem.pop()
    return _upoly_trim(q), tuple(rem)


def _upoly_rem(a: Sequence[Fraction], mod: Sequence[Fraction]) -> tuple[Fraction, ...]:
    return _upoly_divmod(a, mod)[1]


def _upoly_mul_mod(
    a: Sequence[Fraction], b: Sequence[Fraction], mod: Sequence[Fraction]
) -> tuple[Fraction, ...]:
    return _upoly_rem(_upoly_mul(a, b), mod)


def _upoly_pow_mod(
    base: Sequence[Fraction], exp: int, mod: Sequence[Fraction]
) -> tuple[Fraction, ...]:
    res: tuple[Fraction, ...] = (Fraction(1),)
    cur = _upoly_rem(base, mod)
    e = exp
    while e > 0:
        if e & 1:
            res = _upoly_mul_mod(res, cur, mod)
        e >>= 1
        if e > 0:
            cur = _upoly_mul_mod(cur, cur, mod)
    return res


def _upoly_compose_mod(
    outer: Sequence[Fraction], inner: Sequence[Fraction], mod: Sequence[Fraction]
) -> tuple[Fraction, ...]:
    """Compute `outer(inner(z)) mod mod(z)` via Horner's rule."""
    acc: tuple[Fraction, ...] = ()
    for coeff in reversed(outer):
        acc = _upoly_mul_mod(acc, inner, mod)
        if coeff != 0:
            acc = _upoly_add(acc, (coeff,))
    return _upoly_rem(acc, mod)


def _upoly_xgcd(
    a: Sequence[Fraction], b: Sequence[Fraction]
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...], tuple[Fraction, ...]]:
    """Return `(g, s, t)` with `g` monic (or `()`) and `s*a + t*b = g`."""
    r0, r1 = _upoly_trim(a), _upoly_trim(b)
    s0, s1 = (Fraction(1),), ()
    t0, t1 = (), (Fraction(1),)
    while r1:
        q, r2 = _upoly_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, _upoly_sub(s0, _upoly_mul(q, s1))
        t0, t1 = t1, _upoly_sub(t0, _upoly_mul(q, t1))
    if not r0:
        return (), (), ()
    inv_lc = Fraction(1) / r0[-1]
    return _upoly_scale(r0, inv_lc), _upoly_scale(s0, inv_lc), _upoly_scale(t0, inv_lc)


def _upoly_inv_mod(
    a: Sequence[Fraction], mod: Sequence[Fraction]
) -> tuple[Fraction, ...] | None:
    """Return `a^{-1} mod mod` if `gcd(a, mod) == 1`, else `None` (zero or zero-divisor)."""
    g, s, _ = _upoly_xgcd(a, mod)
    if len(g) != 1 or g[0] != 1:
        return None
    return _upoly_rem(s, mod)


def _pad_poly(p: Sequence[Fraction], deg: int) -> tuple[Fraction, ...]:
    t = _upoly_trim(p)
    if len(t) > deg:
        raise ValueError(f"Reduced polynomial length {len(t)} > field degree {deg}")
    return t + (Fraction(0),) * (deg - len(t))


def _field_mod_poly(field: AlgField) -> tuple[Fraction, ...]:
    return tuple(Fraction(c) for c in field.minpoly)


def eval_poly_at_root(expr: PolyExpr, root: SolveRoot) -> tuple[Fraction, ...]:
    """Evaluate `expr(x_0(theta), ..., x_{n-1}(theta)) mod M(theta)` exactly in Q[theta]/(M)."""
    mod = _field_mod_poly(root.field)
    acc: tuple[Fraction, ...] = ()
    for mon, coeff in expr._monoms.items():
        term: tuple[Fraction, ...] = (coeff,)
        for vi, pw in mon:
            if vi >= len(root.coords):
                raise ValueError(f"Variable index {vi} >= root nvars {len(root.coords)}")
            pw_poly = _upoly_pow_mod(root.coords[vi], pw, mod)
            term = _upoly_mul_mod(term, pw_poly, mod)
        acc = _upoly_add(acc, term)
    return _pad_poly(_upoly_rem(acc, mod), root.field.deg)


def eval_alg_double(field: AlgField, poly: Sequence[Fraction]) -> float:
    """Evaluate `sum_j poly[j] * theta^j` as float for display/logging only."""
    th = field.theta_approx
    acc = 0.0
    for c in reversed(poly):
        acc = acc * th + float(c)
    return acc


def compare_alg_values(
    field_a: AlgField,
    poly_a: Sequence[Fraction],
    field_b: AlgField,
    poly_b: Sequence[Fraction],
) -> int:
    """Exact algebraic comparison `sgn(val_a - val_b) in {-1, 0, +1}` with ZERO float error.

    Uses `flint_nf_eval_sign` directly when `field_a == field_b`, and joins heterogeneous
    primitive number fields via `flint_nf_join_primitive` + exact polynomial composition
    + `flint_nf_eval_sign` otherwise.
    """
    pa = _upoly_trim(poly_a)
    pb = _upoly_trim(poly_b)
    if field_a.deg == field_b.deg and field_a.minpoly == field_b.minpoly:
        # Check if same root bracket (or overlapping bracket of the same root)
        if field_a.theta_lo == field_b.theta_lo and field_a.theta_hi == field_b.theta_hi:
            diff = _upoly_sub(pa, pb)
            if not diff:
                return 0
            return pq.flint_nf_eval_sign(field_a, diff)

    # Pure rational fast path when both polynomials are degree <= 0
    if len(pa) <= 1 and len(pb) <= 1:
        va = pa[0] if pa else Fraction(0)
        vb = pb[0] if pb else Fraction(0)
        return -1 if va < vb else (1 if va > vb else 0)

    if len(pa) <= 1:
        # va - pb(theta_b)
        diff = _upoly_sub(pa, pb)
        return pq.flint_nf_eval_sign(field_b, diff) if diff else 0
    if len(pb) <= 1:
        diff = _upoly_sub(pa, pb)
        return pq.flint_nf_eval_sign(field_a, diff) if diff else 0

    joined = pq.flint_nf_join_primitive(field_a, field_b)
    jmod = _field_mod_poly(joined.joined)
    ea = _upoly_compose_mod(pa, joined.a_in_joined, jmod)
    eb = _upoly_compose_mod(pb, joined.b_in_joined, jmod)
    diff = _upoly_sub(ea, eb)
    if not diff:
        return 0
    return pq.flint_nf_eval_sign(joined.joined, diff)


def _solve_linear_mod(
    A: list[list[tuple[Fraction, ...]]],
    b: list[tuple[Fraction, ...]],
    field: AlgField,
) -> tuple[str, list[tuple[Fraction, ...]] | None]:
    """Exact Gaussian elimination over `Q[z]/(M(z))` for square `k x k` matrix `A`.

    Returns:
      ("ok", x)         if A is provably invertible mod M and x = A^{-1} b
      ("singular", None) if matrix has a provably zero pivot (LICQ / rank-deficient)
      ("split", None)    if a nonzero pivot is a zero-divisor mod M (reducible M; caller falls back to full FLINT)
    """
    k = len(b)
    mod = _field_mod_poly(field)
    mat = [[_upoly_rem(A[i][j], mod) for j in range(k)] for i in range(k)]
    rhs = [_upoly_rem(b[i], mod) for i in range(k)]

    for col in range(k):
        piv_row = -1
        piv_inv = None
        saw_zero_divisor = False
        for r in range(col, k):
            entry = mat[r][col]
            if not entry:
                continue
            # Check exact sign in Q(theta): if entry(theta) == 0, it's genuinely zero on this root
            sgn = pq.flint_nf_eval_sign(field, entry)
            if sgn == 0:
                mat[r][col] = ()
                continue
            inv = _upoly_inv_mod(entry, mod)
            if inv is not None:
                piv_row = r
                piv_inv = inv
                break
            saw_zero_divisor = True

        if piv_row < 0:
            return ("split" if saw_zero_divisor else "singular"), None

        if piv_row != col:
            mat[col], mat[piv_row] = mat[piv_row], mat[col]
            rhs[col], rhs[piv_row] = rhs[piv_row], rhs[col]

        assert piv_inv is not None
        for j in range(col, k):
            mat[col][j] = _upoly_mul_mod(mat[col][j], piv_inv, mod)
        rhs[col] = _upoly_mul_mod(rhs[col], piv_inv, mod)

        for r in range(k):
            if r == col:
                continue
            fac = mat[r][col]
            if not fac:
                continue
            for j in range(col, k):
                mat[r][j] = _upoly_sub(mat[r][j], _upoly_mul_mod(fac, mat[col][j], mod))
            rhs[r] = _upoly_sub(rhs[r], _upoly_mul_mod(fac, rhs[col], mod))

    return "ok", [_pad_poly(_upoly_rem(v, mod), field.deg) for v in rhs]


# ============================================================================
# 3. Native `SLVS1` Krawczyk + Neumann Rank/DOF Checker Bridge
# ============================================================================


class _Slvs1CertOut(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_uint64),
        ("dof", ctypes.c_uint64),
        ("max_abs_res", ctypes.c_double),
        ("kappa_inf", ctypes.c_double),
        ("cert_radius", ctypes.c_double),
        ("reserved", ctypes.c_uint64),
    ]


@dataclass(frozen=True)
class Slvs1CertResult:
    """Result from LeanQbe's pure-GPR `SLVS1` Krawczyk + Neumann rank/DOF checker."""

    certified: bool
    status: int
    status_name: str
    dof: int
    max_abs_res: float
    kappa_inf: float
    cert_radius: float
    free_idx: tuple[int, ...]
    elapsed_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "certified": self.certified,
            "status": self.status,
            "status_name": self.status_name,
            "dof": self.dof,
            "max_abs_res": self.max_abs_res,
            "kappa_inf": self.kappa_inf,
            "cert_radius": self.cert_radius,
            "free_idx": list(self.free_idx),
            "elapsed_ms": self.elapsed_ms,
        }


def warmup_slvs1() -> float:
    """Warm up the kernel-verified SysV x86-64 `SLVS1`/`SLVS2` bridge library."""
    t0 = time.perf_counter()
    pq._get_lib()
    return (time.perf_counter() - t0) * 1000.0


class _Slvs1DagBuilder:
    """Flat topological 9-op `SLVS1` DAG builder with param/const/power CSE."""

    def __init__(self) -> None:
        self.nodes: list[tuple[int, int, int, int]] = []
        self.consts: list[float] = []
        self._const_map: dict[float, int] = {}
        self._param_map: dict[int, int] = {}
        self._pow_cache: dict[tuple[int, int], int] = {}

    def const(self, val: float) -> int:
        v = float(val)
        if v == 0.0:
            v = 0.0
        if v in self._const_map:
            return self._const_map[v]
        ci = len(self.consts)
        self.consts.append(v)
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_CONST, ci, 0, 0))
        self._const_map[v] = ni
        return ni

    def param(self, idx: int) -> int:
        if idx in self._param_map:
            return self._param_map[idx]
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_PARAM, idx, 0, 0))
        self._param_map[idx] = ni
        return ni

    def add(self, a: int, b: int) -> int:
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_ADD, a, b, 0))
        return ni

    def sub(self, a: int, b: int) -> int:
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_SUB, a, b, 0))
        return ni

    def mul(self, a: int, b: int) -> int:
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_MUL, a, b, 0))
        return ni

    def neg(self, a: int) -> int:
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_NEG, a, 0, 0))
        return ni

    def square(self, a: int) -> int:
        ni = len(self.nodes)
        self.nodes.append((SLVS1_OP_SQUARE, a, 0, 0))
        return ni

    def power(self, node: int, exp: int) -> int:
        if exp <= 0:
            return self.const(1.0)
        if exp == 1:
            return node
        key = (node, exp)
        if key in self._pow_cache:
            return self._pow_cache[key]
        if exp == 2:
            out = self.square(node)
        elif exp % 2 == 0:
            half = self.power(node, exp // 2)
            out = self.square(half)
        else:
            prev = self.power(node, exp - 1)
            out = self.mul(prev, node)
        self._pow_cache[key] = out
        return out

    def compile_poly(self, expr: PolyExpr) -> int:
        if not expr._monoms:
            return self.const(0.0)
        acc_node: int | None = None
        for mon, coeff in expr._monoms.items():
            c_val = float(coeff)
            if not mon:
                term_node = self.const(c_val)
            else:
                prod_node: int | None = None
                for vi, pw in mon:
                    pnode = self.power(self.param(vi), pw)
                    prod_node = pnode if prod_node is None else self.mul(prod_node, pnode)
                assert prod_node is not None
                if c_val == 1.0:
                    term_node = prod_node
                elif c_val == -1.0:
                    term_node = self.neg(prod_node)
                else:
                    term_node = self.mul(self.const(c_val), prod_node)
            acc_node = term_node if acc_node is None else self.add(acc_node, term_node)
        assert acc_node is not None
        return acc_node


def _invert_dense_float(M: list[list[float]]) -> list[list[float]] | None:
    """Dense m x m Gaussian elimination with partial pivoting returning `M^{-1}` or `None`."""
    m = len(M)
    A = [list(M[i]) + [1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
    for col in range(m):
        piv = col
        best = abs(A[col][col])
        for r in range(col + 1, m):
            v = abs(A[r][col])
            if v > best:
                best = v
                piv = r
        if best < 1e-15 or not math.isfinite(best):
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_p = 1.0 / A[col][col]
        for j in range(2 * m):
            A[col][j] *= inv_p
        for r in range(m):
            if r == col:
                continue
            fac = A[r][col]
            if fac != 0.0:
                for j in range(2 * m):
                    A[r][j] -= fac * A[col][j]
    return [row[m:] for row in A]


def _mat_inf_norm(M: list[list[float]]) -> float:
    return max((sum(abs(v) for v in row) for row in M), default=0.0)


def choose_best_free_idx(J: list[list[float]]) -> tuple[tuple[int, ...], list[list[float]]]:
    """Select the best-conditioned `m` active columns of `J` (`m x n`) and return `(free_idx, J_y^{-1})`."""
    m = len(J)
    n = len(J[0]) if m > 0 else 0
    if m == 0 or n < m:
        raise ValueError(f"Expected 1 <= m <= n, got m={m}, n={n}")

    # Exhaustive search when C(n, m) <= 500 (guaranteed globally optimal pivot subset!)
    if math.comb(n, m) <= 500:
        best_cond = float("inf")
        best_pair: tuple[tuple[int, ...], list[list[float]]] | None = None
        for comb in itertools.combinations(range(n), m):
            sub = [[J[r][c] for c in comb] for r in range(m)]
            inv = _invert_dense_float(sub)
            if inv is None:
                continue
            cond = _mat_inf_norm(sub) * _mat_inf_norm(inv)
            if cond < best_cond:
                best_cond = cond
                best_pair = (comb, inv)
        if best_pair is not None:
            return best_pair
        raise ValueError("Jacobian is numerically rank-deficient across all column subsets")

    # Fallback: Gaussian elimination with complete pivoting for larger systems
    W = [list(row) for row in J]
    col_perm = list(range(n))
    for k in range(m):
        best = 0.0
        br, bc = k, k
        for r in range(k, m):
            for c in range(k, n):
                v = abs(W[r][c])
                if v > best:
                    best = v
                    br, bc = r, c
        if best < 1e-14:
            raise ValueError("Jacobian is numerically rank-deficient")
        if br != k:
            W[k], W[br] = W[br], W[k]
        if bc != k:
            col_perm[k], col_perm[bc] = col_perm[bc], col_perm[k]
            for r in range(m):
                W[r][k], W[r][bc] = W[r][bc], W[r][k]
        piv = W[k][k]
        for r in range(k + 1, m):
            fac = W[r][k] / piv
            for c in range(k + 1, n):
                W[r][c] -= fac * W[k][c]
    chosen = tuple(sorted(col_perm[:m]))
    sub = [[J[r][c] for c in chosen] for r in range(m)]
    inv = _invert_dense_float(sub)
    if inv is None:
        raise ValueError("Selected pivot submatrix failed inversion")
    return chosen, inv


def slvs1_certify_poly_frame(
    nvars: int,
    eqs: Sequence[PolyExpr],
    x_star: Sequence[float],
    *,
    free_idx: Sequence[int] | None = None,
    box_rad: float | Sequence[float] = 1e-7,
    eps_res: float = 1e-11,
    kappa_max: float = 0.99,
) -> Slvs1CertResult:
    """Certify a constraint-manifold pose `x_star` with LeanQbe's pure-GPR `SLVS1` Krawczyk checker.

    Certifies:
      - Residual `|F_i(x_star)| <= eps_res`
      - Nonsingularity & exact `DOF = nvars - len(eqs)` via Neumann `||I - R J_y([Y])||_inf <= kappa_max < 1`
      - Existence & uniqueness of an exact mathematical root inside `x_star +/- box_rad`.
    """
    t0 = time.perf_counter()
    m = len(eqs)
    if m < 1 or m > nvars:
        raise ValueError(f"Expected 1 <= m <= nvars, got m={m}, nvars={nvars}")
    if len(x_star) != nvars:
        raise ValueError(f"Expected x_star of length {nvars}, got {len(x_star)}")

    # Compute numerical Jacobian at x_star for pivot selection & R ~ J_y^{-1}
    grads = [poly_grad(eq, nvars) for eq in eqs]
    J = [[poly_eval_float(grads[r][c], x_star) for c in range(nvars)] for r in range(m)]

    if free_idx is None:
        chosen_free, R_mat = choose_best_free_idx(J)
    else:
        chosen_free = tuple(int(i) for i in free_idx)
        sub = [[J[r][c] for c in chosen_free] for r in range(m)]
        R_inv = _invert_dense_float(sub)
        if R_inv is None:
            dt_ms = (time.perf_counter() - t0) * 1000.0
            return Slvs1CertResult(
                certified=False,
                status=SLVS1_ERR_RANK,
                status_name=SLVS1_STATUS_NAMES[SLVS1_ERR_RANK],
                dof=0,
                max_abs_res=max(abs(poly_eval_float(e, x_star)) for e in eqs),
                kappa_inf=float("inf"),
                cert_radius=0.0,
                free_idx=chosen_free,
                elapsed_ms=dt_ms,
            )
        R_mat = R_inv

    # Compile polynomial equations into flat topological SLVS1 DAG
    dag = _Slvs1DagBuilder()
    eq_roots = [dag.compile_poly(eq) for eq in eqs]
    n_nodes = len(dag.nodes)
    n_consts = len(dag.consts)

    if isinstance(box_rad, (int, float)):
        rads = [float(box_rad)] * m
    else:
        rads = [float(v) for v in box_rad]
        if len(rads) != m:
            raise ValueError(f"Expected box_rad of length {m}, got {len(rads)}")

    flags = 0
    n_guards = 0
    expected = pq.slvs1_expected_bytes(flags, nvars, m, n_nodes, n_consts, n_guards)
    if expected <= 0:
        raise RuntimeError("Verified x86-64 slvs1_expected_bytes returned 0")

    # Pack exact SLVS1 wire buffer (8-byte aligned sections)
    buf = bytearray()
    buf += struct.pack(
        "<IIIIIIIIddQQ",
        SLVS1_MAGIC,
        SLVS1_VERSION,
        flags,
        nvars,
        m,
        n_nodes,
        n_consts,
        n_guards,
        float(eps_res),
        float(kappa_max),
        expected,
        0,
    )
    for op, a, b, pad in dag.nodes:
        buf += struct.pack("<IIII", op, a, b, pad)
    for cval in dag.consts:
        buf += struct.pack("<d", cval)
    for er in eq_roots:
        buf += struct.pack("<I", er)
    if (4 * m) % 8 != 0:
        buf += b"\x00\x00\x00\x00"
    for fi in chosen_free:
        buf += struct.pack("<I", fi)
    if (4 * m) % 8 != 0:
        buf += b"\x00\x00\x00\x00"
    for xv in x_star:
        buf += struct.pack("<d", float(xv))
    for rv in rads:
        buf += struct.pack("<d", rv)
    for row in R_mat:
        for val in row:
            buf += struct.pack("<d", float(val))

    if len(buf) != expected:
        raise RuntimeError(f"SLVS1 wire length mismatch: packed {len(buf)} != expected {expected}")

    scr_len = pq.slvs1_scratch_bytes(flags, nvars, m, n_nodes)
    rc, out_raw = pq.slvs1_check_krawczyk(bytes(buf), scr_len, 48)
    status_u64, dof_u64, max_res, kappa_inf, cert_rad, _ = struct.unpack("<QQdddQ", out_raw)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    st = int(status_u64)
    return Slvs1CertResult(
        certified=(rc == SLVS1_OK_KRAWCZYK and st == SLVS1_OK_KRAWCZYK),
        status=int(rc),
        status_name=SLVS1_STATUS_NAMES.get(int(rc), f"SLVS1_UNKNOWN({rc})"),
        dof=int(dof_u64),
        max_abs_res=float(max_res),
        kappa_inf=float(kappa_inf),
        cert_radius=float(cert_rad),
        free_idx=chosen_free,
        elapsed_ms=dt_ms,
    )


def slvs2_certify_dag_frame(
    nvars: int,
    eqs: Sequence[s2.DagExpr | PolyExpr],
    x_star: Sequence[float],
    *,
    free_idx: Sequence[int] | None = None,
    box_rad: float | Sequence[float] = 1e-7,
    eps_res: float = 1e-11,
    kappa_max: float = 0.99,
) -> Slvs1CertResult:
    """Certify an algebraic or transcendental (`SIN`/`COS`/`ASIN`/`ACOS`) manifold pose
    `x_star` LIVE via kernel-verified SysV x86-64 `leanqbe_slvs2_check_krawczyk_iv64`."""
    t0 = time.perf_counter()
    dag_eqs = [s2._as_dag(e) for e in eqs]
    m = len(dag_eqs)
    if m < 1 or m > nvars:
        raise ValueError(f"Expected 1 <= m <= nvars, got m={m}, nvars={nvars}")
    if len(x_star) != nvars:
        raise ValueError(f"Expected x_star of length {nvars}, got {len(x_star)}")

    nodes, consts, eq_roots, _, uses_trig = s2.compile_dag_tape(nvars, dag_eqs)
    ev = s2.eval_dag_val_jac(nodes, consts, eq_roots, list(range(nvars)), x_star)
    if ev is None:
        dt_ms = (time.perf_counter() - t0) * 1000.0
        return Slvs1CertResult(
            certified=False,
            status=s2.SLVS1_ERR_DOMAIN,
            status_name=SLVS1_STATUS_NAMES[s2.SLVS1_ERR_DOMAIN],
            dof=0,
            max_abs_res=float("nan"),
            kappa_inf=float("inf"),
            cert_radius=0.0,
            free_idx=tuple(range(m)),
            elapsed_ms=dt_ms,
        )
    f_vec, J_full = ev
    if free_idx is None:
        try:
            chosen_free, R_mat = choose_best_free_idx(J_full)
        except ValueError:
            dt_ms = (time.perf_counter() - t0) * 1000.0
            return Slvs1CertResult(
                certified=False,
                status=SLVS1_ERR_RANK,
                status_name=SLVS1_STATUS_NAMES[SLVS1_ERR_RANK],
                dof=0,
                max_abs_res=max(abs(v) for v in f_vec),
                kappa_inf=float("inf"),
                cert_radius=0.0,
                free_idx=tuple(range(m)),
                elapsed_ms=dt_ms,
            )
    else:
        chosen_free = tuple(int(i) for i in free_idx)
        sub = [[J_full[r][c] for c in chosen_free] for r in range(m)]
        R_inv = _invert_dense_float(sub)
        if R_inv is None:
            dt_ms = (time.perf_counter() - t0) * 1000.0
            return Slvs1CertResult(
                certified=False,
                status=SLVS1_ERR_RANK,
                status_name=SLVS1_STATUS_NAMES[SLVS1_ERR_RANK],
                dof=0,
                max_abs_res=max(abs(v) for v in f_vec),
                kappa_inf=float("inf"),
                cert_radius=0.0,
                free_idx=chosen_free,
                elapsed_ms=dt_ms,
            )
        R_mat = R_inv

    rads = [float(box_rad)] * m if isinstance(box_rad, (int, float)) else [float(v) for v in box_rad]
    wire = s2.pack_slvs_wire(
        use_v2=uses_trig,
        flags=0,
        n_vars=nvars,
        m_eqs=m,
        nodes=nodes,
        consts=consts,
        eq_roots=eq_roots,
        free_idx=chosen_free,
        x_star=[float(v) for v in x_star],
        box_rad=rads,
        r_mat=R_mat,
        x_rad=None,
        guard_roots=[],
        eps_res=eps_res,
        kappa_max=kappa_max,
    )
    cert = s2.slvs_check_krawczyk(wire, use_v2=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return Slvs1CertResult(
        certified=(cert["rc"] == SLVS1_OK_KRAWCZYK and cert["status"] == SLVS1_OK_KRAWCZYK),
        status=int(cert["status"]),
        status_name=str(cert["status_name"]),
        dof=int(cert["dof"]),
        max_abs_res=float(cert["max_abs_res"]),
        kappa_inf=float(cert["kappa_inf"]),
        cert_radius=float(cert["cert_radius"]),
        free_idx=chosen_free,
        elapsed_ms=dt_ms,
    )


def drag_step(
    nvars: int,
    eqs: Sequence[s2.DagExpr | PolyExpr],
    x_curr: Sequence[float],
    target: Sequence[float],
    *,
    weights: Sequence[float] | None = None,
    box_rad: float = 1e-6,
    eps_res: float = 1e-10,
    kappa_max: float = 0.98,
    max_iter: int = 30,
    strict: bool = True,
) -> tuple[tuple[float, ...], Slvs1CertResult]:
    """Perform one minimum-norm predictor-corrector interactive `DOF >= 1` drag step on
    an algebraic or transcendental (`SIN`/`COS`/`ASIN`/`ACOS`) manifold, certified live on
    silicon by kernel-verified SysV x86-64 `SLVS2` Krawczyk (`leanqbe_slvs2_check_krawczyk_iv64`).

    Raises `KrawczykCertError` fail-closed at folds, dead-center singularities, or domain violations
    whenever `strict=True`.
    """
    dag_eqs = [s2._as_dag(e) for e in eqs]
    m = len(dag_eqs)
    if m < 1 or m >= nvars:
        raise ValueError(f"drag_step expects underconstrained 1 <= m < nvars, got m={m}, nvars={nvars}")
    if len(x_curr) != nvars or len(target) != nvars:
        raise ValueError("x_curr and target must have length nvars")

    w = [1.0] * nvars if weights is None else [float(v) for v in weights]
    nodes, consts, eq_roots, _, uses_trig = s2.compile_dag_tape(nvars, dag_eqs)
    x = [float(v) for v in x_curr]

    # Tangential predictor projected onto ker(J(x_curr))
    ev0 = s2.eval_dag_val_jac(nodes, consts, eq_roots, list(range(nvars)), x)
    if ev0 is not None:
        _, J0 = ev0
        delta = [w[i] * (float(target[i]) - x[i]) for i in range(nvars)]
        jjt = [[sum(J0[r][k] * J0[c][k] for k in range(nvars)) for c in range(m)] for r in range(m)]
        inv_jjt = _invert_dense_float(jjt)
        if inv_jjt is not None:
            j_d = [sum(J0[r][k] * delta[k] for k in range(nvars)) for r in range(m)]
            lam = [sum(inv_jjt[r][c] * j_d[c] for c in range(m)) for r in range(m)]
            proj = [delta[k] - sum(J0[r][k] * lam[r] for r in range(m)) for k in range(nvars)]
            x_pred = [x[k] + proj[k] for k in range(nvars)]
            if s2.eval_dag_val_jac(nodes, consts, eq_roots, list(range(nvars)), x_pred) is not None:
                x = x_pred

    # Minimum-norm Gauss-Newton corrector onto F(x) = 0
    for _ in range(max_iter):
        ev = s2.eval_dag_val_jac(nodes, consts, eq_roots, list(range(nvars)), x)
        if ev is None:
            break
        f_vec, J = ev
        res_norm = max(abs(v) for v in f_vec)
        if res_norm <= 1e-14:
            break
        jjt = [[sum(J[r][k] * J[c][k] for k in range(nvars)) for c in range(m)] for r in range(m)]
        inv_jjt = _invert_dense_float(jjt)
        if inv_jjt is None:
            break
        lam = [sum(inv_jjt[r][c] * f_vec[c] for c in range(m)) for r in range(m)]
        dx = [sum(J[r][k] * lam[r] for r in range(m)) for k in range(nvars)]
        alpha = 1.0
        accepted = False
        for _ in range(10):
            cand = [x[k] - alpha * dx[k] for k in range(nvars)]
            ev2 = s2.eval_dag_val_jac(nodes, consts, eq_roots, list(range(nvars)), cand)
            if ev2 is not None and (max(abs(v) for v in ev2[0]) < res_norm or max(abs(v) for v in ev2[0]) <= 1e-14):
                x = cand
                accepted = True
                break
            alpha *= 0.5
        if not accepted:
            break

    cert = slvs2_certify_dag_frame(
        nvars, dag_eqs, x, box_rad=box_rad, eps_res=eps_res, kappa_max=kappa_max
    )
    if strict and not cert.certified:
        raise s2.KrawczykCertError(
            cert.status,
            "Verified x86-64 SLVS2 Krawczyk rejected drag step (fold/singularity/domain violation)",
            max_abs_res=cert.max_abs_res,
            kappa_inf=cert.kappa_inf,
            cert_radius=cert.cert_radius,
            wire_version=2 if uses_trig else 1,
        )
    return tuple(x), cert


# ============================================================================
# 4. Underconstrained Drag (`drag_solve` & `drag_trajectory`)
# ============================================================================


@dataclass(frozen=True)
class DragSolveResult:
    """Exact algebraic result from `drag_solve` (`mode='pin'` or `mode='min_dist'`)."""

    mode: str
    nvars: int
    m_eqs: int
    dof: int
    best_root: SolveRoot
    primal_coords: tuple[tuple[Fraction, ...], ...]
    primal_approx: tuple[float, ...]
    dist_sq_poly: tuple[Fraction, ...]
    dist_sq_approx: float
    all_stationary_roots: list[SolveRoot]
    all_rur_certified: bool
    raw_pos_dim_confirmed: bool
    elapsed_ms: float
    solve_sys: PolySystem = field(repr=False)

    def to_alg_scalars(self, pool: pq.AlgPool) -> tuple[pq.AlgScalar, ...]:
        """Import the exact optimal primal coordinates into `pool` as `BREP_NF_PRIMITIVE` scalars."""
        res, imported = pool.solve_system(self.solve_sys)
        for rt, scalars in zip(res.roots, imported):
            if all(
                compare_alg_values(rt.field, rt.coords[k], self.best_root.field, self.primal_coords[k]) == 0
                for k in range(self.nvars)
            ):
                return scalars[: self.nvars]
        raise RuntimeError("Could not match certified drag_solve root inside AlgPool")

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "nvars": self.nvars,
            "m_eqs": self.m_eqs,
            "dof": self.dof,
            "field": self.best_root.field.to_dict(),
            "primal_coords": [[pq.fmt_rat(c) for c in row] for row in self.primal_coords],
            "primal_approx": list(self.primal_approx),
            "dist_sq_poly": [pq.fmt_rat(c) for c in self.dist_sq_poly],
            "dist_sq_approx": self.dist_sq_approx,
            "n_stationary_roots": len(self.all_stationary_roots),
            "all_rur_certified": self.all_rur_certified,
            "raw_pos_dim_confirmed": self.raw_pos_dim_confirmed,
            "elapsed_ms": self.elapsed_ms,
        }


def drag_solve(
    nvars: int,
    eqs: Sequence[PolyExpr],
    target: Sequence[NumberLike],
    *,
    ineqs: Sequence[PolyIneq | tuple[PolyExpr, int]] = (),
    mode: str = "min_dist",
    pin_vars: Sequence[int] | None = None,
    weights: Sequence[NumberLike] | None = None,
    prev_x: Sequence[NumberLike] | None = None,
    max_deg: int = 0,
    confirm_raw_pos_dim: bool = False,
) -> DragSolveResult:
    """Solve an underconstrained (`m < nvars`, `DOF = nvars - m`) polynomial manifold drag exactly.

    Modes:
      - `mode="pin"`: Pins `DOF = nvars - m` dragged coordinates `x_{i} = target[i]` to produce
        a 0-D system solved via `flint_solve_system` + independent `flint_solve_check_rur_cert`,
        selecting the exact nearest branch to `prev_x` (or `target`) via exact algebraic
        distance comparison (`flint_nf_join_primitive` + `flint_nf_eval_sign`).
      - `mode="min_dist"`: Forms exact normal KKT equations for
        `min (1/2) * sum_k w_k * (x_k - target_k)^2` subject to `F_i(x) = 0`:
          `w_k * (x_k - target_k) + sum_i lambda_i * dF_i/dx_k = 0`, `F_i(x) = 0`
        over `nvars + m` unknowns `(x, lambda)`, solves via `flint_solve_system` + RUR cert,
        and selects the exact algebraic globally nearest point!
    """
    t0 = time.perf_counter()
    m = len(eqs)
    if m < 1 or m >= nvars:
        raise ValueError(f"drag_solve requires underconstrained system 1 <= m < nvars, got m={m}, nvars={nvars}")
    if len(target) != nvars:
        raise ValueError(f"Expected target of length {nvars}, got {len(target)}")
    dof = nvars - m
    t_rat = [pq.as_rat(v) for v in target]
    w_rat = [Fraction(1)] * nvars if weights is None else [pq.as_rat(w) for w in weights]
    if len(w_rat) != nvars:
        raise ValueError(f"Expected weights of length {nvars}, got {len(w_rat)}")
    if any(w < 0 for w in w_rat):
        raise ValueError("Drag weights must be nonnegative")

    raw_pos_dim = False
    if confirm_raw_pos_dim:
        try:
            pq.flint_solve_system(PolySystem(nvars, eqs, ineqs, max_deg=max_deg))
        except pq.PositiveDimError:
            raw_pos_dim = True

    ref_pt = [pq.as_rat(v) for v in prev_x] if prev_x is not None else t_rat
    dist_sq_expr = PolyExpr()
    for k in range(nvars):
        if w_rat[k] != 0:
            diff_k = pq.poly_var(k) - ref_pt[k]
            dist_sq_expr = dist_sq_expr + w_rat[k] * (diff_k * diff_k)
    if poly_is_zero(dist_sq_expr):
        for k in range(nvars):
            diff_k = pq.poly_var(k) - ref_pt[k]
            dist_sq_expr = dist_sq_expr + diff_k * diff_k

    if mode == "pin":
        if pin_vars is None:
            # Prefer variables with strictly positive drag weight, falling back to 0..dof-1
            weighted_idx = [k for k in range(nvars) if w_rat[k] > 0]
            chosen_pins = (weighted_idx + [k for k in range(nvars) if k not in weighted_idx])[:dof]
        else:
            chosen_pins = [int(i) for i in pin_vars]
            if len(chosen_pins) != dof or len(set(chosen_pins)) != dof:
                raise ValueError(f"pin_vars must specify {dof} distinct variable indices, got {chosen_pins}")
        pin_eqs = list(eqs) + [pq.poly_var(k) - t_rat[k] for k in chosen_pins]
        solve_sys = PolySystem(nvars, pin_eqs, ineqs, max_deg=max_deg)
        sol = pq.flint_solve_system(solve_sys)
    elif mode == "min_dist":
        total_vars = nvars + m
        if total_vars > pq.FLINT_SOLVE_MAX_VARS:
            raise ValueError(
                f"KKT min_dist needs {total_vars} vars > FLINT_SOLVE_MAX_VARS ({pq.FLINT_SOLVE_MAX_VARS})"
            )
        kkt_eqs: list[PolyExpr] = []
        grads = [poly_grad(eq, nvars) for eq in eqs]
        for k in range(nvars):
            stat_k = w_rat[k] * (pq.poly_var(k) - t_rat[k])
            for i in range(m):
                lam_i = pq.poly_var(nvars + i)
                stat_k = stat_k + lam_i * grads[i][k]
            kkt_eqs.append(stat_k)
        kkt_eqs.extend(eqs)
        solve_sys = PolySystem(total_vars, kkt_eqs, ineqs, max_deg=max_deg)
        sol = pq.flint_solve_system(solve_sys)
    else:
        raise ValueError(f"Unknown drag_solve mode {mode!r} (expected 'pin' or 'min_dist')")

    if not sol.roots:
        raise ValueError(f"drag_solve(mode={mode!r}) found 0 real feasible solutions")

    # Independent RUR certification check on every returned root
    all_cert = True
    for rt in sol.roots:
        if not rt.rur_certified or not pq.flint_solve_check_rur_cert(solve_sys, rt):
            all_cert = False
    if not all_cert:
        raise RuntimeError("Independent flint_solve_check_rur_cert rejected a drag_solve root")

    # Compare exact algebraic distance squared across all stationary roots
    best_idx = 0
    best_dist_poly = eval_poly_at_root(dist_sq_expr, sol.roots[0])
    for idx in range(1, len(sol.roots)):
        cand_dist_poly = eval_poly_at_root(dist_sq_expr, sol.roots[idx])
        cmp = compare_alg_values(
            sol.roots[idx].field,
            cand_dist_poly,
            sol.roots[best_idx].field,
            best_dist_poly,
        )
        if cmp < 0:
            best_idx = idx
            best_dist_poly = cand_dist_poly

    best_rt = sol.roots[best_idx]
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return DragSolveResult(
        mode=mode,
        nvars=nvars,
        m_eqs=m,
        dof=dof,
        best_root=best_rt,
        primal_coords=best_rt.coords[:nvars],
        primal_approx=best_rt.approx_vals[:nvars],
        dist_sq_poly=best_dist_poly,
        dist_sq_approx=eval_alg_double(best_rt.field, best_dist_poly),
        all_stationary_roots=sol.roots,
        all_rur_certified=all_cert,
        raw_pos_dim_confirmed=raw_pos_dim,
        elapsed_ms=dt_ms,
        solve_sys=solve_sys,
    )


@dataclass(frozen=True)
class DragFrame:
    """Single interactive smooth drag frame with real `SLVS1` Krawczyk certification."""

    frame_idx: int
    target: tuple[float, ...]
    pose: tuple[float, ...]
    residual_inf: float
    target_dist: float
    gn_iters: int
    solve_ms: float
    cert: Slvs1CertResult

    def to_dict(self) -> dict[str, Any]:
        return {
            "frame_idx": self.frame_idx,
            "target": list(self.target),
            "pose": list(self.pose),
            "residual_inf": self.residual_inf,
            "target_dist": self.target_dist,
            "gn_iters": self.gn_iters,
            "solve_ms": self.solve_ms,
            "cert": self.cert.to_dict(),
        }


@dataclass(frozen=True)
class DragTrajectoryResult:
    """Complete interactive drag trajectory with per-frame `SLVS1` Krawczyk certificates."""

    nvars: int
    m_eqs: int
    dof: int
    frames: list[DragFrame]
    all_certified: bool
    all_dof_exact: bool
    max_abs_res: float
    max_kappa_inf: float
    total_solve_ms: float
    total_cert_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "nvars": self.nvars,
            "m_eqs": self.m_eqs,
            "dof": self.dof,
            "n_frames": len(self.frames),
            "all_certified": self.all_certified,
            "all_dof_exact": self.all_dof_exact,
            "max_abs_res": self.max_abs_res,
            "max_kappa_inf": self.max_kappa_inf,
            "total_solve_ms": self.total_solve_ms,
            "total_cert_ms": self.total_cert_ms,
            "mean_frame_total_ms": (
                (self.total_solve_ms + self.total_cert_ms) / max(1, len(self.frames))
            ),
            "frames": [f.to_dict() for f in self.frames],
        }


def _min_norm_gn_project(
    eqs: Sequence[PolyExpr],
    grads: Sequence[Sequence[PolyExpr]],
    x: list[float],
    *,
    max_iters: int = 25,
    tol: float = 1e-14,
) -> tuple[list[float], int, float]:
    """Minimum-norm Gauss-Newton projection `x <- x - J^T (J J^T)^{-1} F(x)` onto `F(x) = 0`."""
    m = len(eqs)
    n = len(x)
    cur = list(x)
    iters = 0
    for it in range(max_iters):
        f = [poly_eval_float(eqs[i], cur) for i in range(m)]
        res = max(abs(v) for v in f)
        if res <= tol:
            return cur, it, res
        J = [[poly_eval_float(grads[i][j], cur) for j in range(n)] for i in range(m)]
        # Normal matrix G = J J^T (m x m)
        G = [[sum(J[i][k] * J[j][k] for k in range(n)) for j in range(m)] for i in range(m)]
        Ginv = _invert_dense_float(G)
        if Ginv is None:
            # Tiny Levenberg-Marquardt damping if near-singular
            for i in range(m):
                G[i][i] += 1e-12
            Ginv = _invert_dense_float(G)
            if Ginv is None:
                return cur, it, res
        # y = G^{-1} f, dx = -J^T y
        y = [sum(Ginv[i][j] * f[j] for j in range(m)) for i in range(m)]
        dx = [-sum(J[i][k] * y[i] for i in range(m)) for k in range(n)]
        # Backtracking line search if step overshoots
        alpha = 1.0
        for _ in range(8):
            cand = [cur[k] + alpha * dx[k] for k in range(n)]
            f_cand = [poly_eval_float(eqs[i], cand) for i in range(m)]
            res_cand = max(abs(v) for v in f_cand)
            if res_cand < res or res_cand <= tol:
                cur = cand
                res = res_cand
                break
            alpha *= 0.5
        else:
            cur = [cur[k] + alpha * dx[k] for k in range(n)]
        iters = it + 1
    f_final = [poly_eval_float(eqs[i], cur) for i in range(m)]
    return cur, iters, max(abs(v) for v in f_final)


def _tangent_project_vec(
    J: list[list[float]], v: Sequence[float]
) -> list[float]:
    """Orthogonal projection `P_{ker J} v = v - J^T (J J^T)^{-1} (J v)`."""
    m = len(J)
    n = len(v)
    Jv = [sum(J[i][k] * v[k] for k in range(n)) for i in range(m)]
    G = [[sum(J[i][k] * J[j][k] for k in range(n)) for j in range(m)] for i in range(m)]
    Ginv = _invert_dense_float(G)
    if Ginv is None:
        return [0.0] * n
    y = [sum(Ginv[i][j] * Jv[j] for j in range(m)) for i in range(m)]
    return [v[k] - sum(J[i][k] * y[i] for i in range(m)) for k in range(n)]


def drag_trajectory(
    nvars: int,
    eqs: Sequence[PolyExpr],
    x_init: Sequence[float],
    target_frames: Sequence[Sequence[float]],
    *,
    weights: Sequence[float] | None = None,
    substeps: int = 4,
    tangent_iters: int = 8,
    eps_res: float = 1e-11,
    box_rad: float = 1e-7,
    kappa_max: float = 0.99,
) -> DragTrajectoryResult:
    """Interactive smooth manifold drag trajectory certified at EVERY frame via `SLVS1` Krawczyk.

    At each drag frame:
      1. Smoothly follows the drag target along the constraint manifold using damped tangent
         projected gradient steps interleaved with minimum-norm Gauss-Newton projection
         `x <- x - J^T (J J^T)^{-1} F(x)`.
      2. Certifies the converged pose via LeanQbe's pure-GPR `SLVS1` Krawczyk + Neumann
         rank/DOF checker (`slvs1_check_krawczyk_iv64`), guaranteeing an exact root inside
         `[x* +/- box_rad]` and exact `DOF = nvars - len(eqs)`.
    """
    m = len(eqs)
    if m < 1 or m >= nvars:
        raise ValueError(f"drag_trajectory requires 1 <= m < nvars, got m={m}, nvars={nvars}")
    dof = nvars - m
    w = [1.0] * nvars if weights is None else [float(v) for v in weights]
    grads = [poly_grad(eq, nvars) for eq in eqs]

    # Project initial pose cleanly onto manifold
    cur, _, _ = _min_norm_gn_project(eqs, grads, [float(v) for v in x_init])

    frames: list[DragFrame] = []
    tot_solve = 0.0
    tot_cert = 0.0

    for f_idx, raw_tgt in enumerate(target_frames):
        tgt = [float(v) for v in raw_tgt]
        if len(tgt) != nvars:
            raise ValueError(f"Frame {f_idx}: target length {len(tgt)} != nvars {nvars}")
        t0 = time.perf_counter()
        gn_total = 0

        # Smooth substeps from current pose toward target, optimizing distance along manifold
        start_pose = list(cur)
        for s in range(1, max(1, substeps) + 1):
            frac = s / float(max(1, substeps))
            sub_tgt = [start_pose[k] + frac * (tgt[k] - start_pose[k]) for k in range(nvars)]
            # Pull toward sub_tgt in tangent space + project onto manifold
            for _ in range(tangent_iters):
                J = [[poly_eval_float(grads[i][j], cur) for j in range(nvars)] for i in range(m)]
                grad_pull = [w[k] * (sub_tgt[k] - cur[k]) for k in range(nvars)]
                d_tan = _tangent_project_vec(J, grad_pull)
                d_norm = math.sqrt(sum(d * d for d in d_tan))
                if d_norm < 1e-13:
                    break
                # Backtracking step on weighted distance after manifold projection
                cur_obj = sum(w[k] * (cur[k] - sub_tgt[k]) ** 2 for k in range(nvars))
                step = 1.0
                improved = False
                for _ls in range(6):
                    trial = [cur[k] + step * d_tan[k] for k in range(nvars)]
                    proj, it_c, res_c = _min_norm_gn_project(eqs, grads, trial, max_iters=15, tol=1e-14)
                    gn_total += it_c
                    proj_obj = sum(w[k] * (proj[k] - sub_tgt[k]) ** 2 for k in range(nvars))
                    if res_c <= 1e-12 and proj_obj <= cur_obj + 1e-15:
                        cur = proj
                        improved = True
                        break
                    step *= 0.5
                if not improved:
                    break

        # Final tight polish on manifold
        cur, it_fin, res_fin = _min_norm_gn_project(eqs, grads, cur, max_iters=25, tol=1e-14)
        gn_total += it_fin
        solve_ms = (time.perf_counter() - t0) * 1000.0
        tot_solve += solve_ms

        # Certify frame with real SLVS1 Krawczyk checker (adaptive radius backoff if needed)
        cert = slvs1_certify_poly_frame(
            nvars, eqs, cur, box_rad=box_rad, eps_res=eps_res, kappa_max=kappa_max
        )
        if not cert.certified and cert.status == SLVS1_ERR_KRAWCZYK:
            for alt_rad in (1e-8, 1e-6, 1e-9, 1e-5):
                alt_cert = slvs1_certify_poly_frame(
                    nvars, eqs, cur, box_rad=alt_rad, eps_res=eps_res, kappa_max=kappa_max
                )
                if alt_cert.certified:
                    cert = alt_cert
                    break
        tot_cert += cert.elapsed_ms

        tdist = math.sqrt(sum(w[k] * (cur[k] - tgt[k]) ** 2 for k in range(nvars)))
        frames.append(
            DragFrame(
                frame_idx=f_idx,
                target=tuple(tgt),
                pose=tuple(cur),
                residual_inf=res_fin,
                target_dist=tdist,
                gn_iters=gn_total,
                solve_ms=solve_ms,
                cert=cert,
            )
        )

    all_cert = all(f.cert.certified for f in frames)
    all_dof = all(f.cert.certified and f.cert.dof == dof for f in frames)
    return DragTrajectoryResult(
        nvars=nvars,
        m_eqs=m,
        dof=dof,
        frames=frames,
        all_certified=all_cert,
        all_dof_exact=all_dof,
        max_abs_res=max((f.cert.max_abs_res for f in frames), default=0.0),
        max_kappa_inf=max((f.cert.kappa_inf for f in frames), default=0.0),
        total_solve_ms=tot_solve,
        total_cert_ms=tot_cert,
    )


# ============================================================================
# 5. Exact Symbolic KKT Optimization (`minimize_exact` / `maximize_exact`)
# ============================================================================


@dataclass(frozen=True)
class KktCandidate:
    """One RUR-certified KKT stationary (or non-LICQ boundary vertex) candidate."""

    active_set: tuple[int, ...]
    root: SolveRoot
    primal_coords: tuple[tuple[Fraction, ...], ...]
    primal_approx: tuple[float, ...]
    eq_multipliers_approx: tuple[float, ...]
    ineq_multipliers_approx: tuple[float, ...]
    obj_poly: tuple[Fraction, ...]
    obj_approx: float
    rur_certified: bool
    kkt_full_certified: bool
    licq_regular: bool
    method: str
    source_sys: PolySystem = field(repr=False)

    def to_alg_scalars(self, pool: pq.AlgPool) -> tuple[pq.AlgScalar, ...]:
        """Import exact primal optimum coordinates into `pool` as `BREP_NF_PRIMITIVE` scalars."""
        nvars = len(self.primal_coords)
        res, imported = pool.solve_system(self.source_sys)
        for rt, scalars in zip(res.roots, imported):
            if all(
                compare_alg_values(rt.field, rt.coords[k], self.root.field, self.primal_coords[k]) == 0
                for k in range(nvars)
            ):
                return scalars[:nvars]
        raise RuntimeError("Could not match certified KKT candidate root inside AlgPool")

    def to_dict(self) -> dict[str, Any]:
        return {
            "active_set": list(self.active_set),
            "field": self.root.field.to_dict(),
            "primal_coords": [[pq.fmt_rat(c) for c in row] for row in self.primal_coords],
            "primal_approx": list(self.primal_approx),
            "eq_multipliers_approx": list(self.eq_multipliers_approx),
            "ineq_multipliers_approx": list(self.ineq_multipliers_approx),
            "obj_poly": [pq.fmt_rat(c) for c in self.obj_poly],
            "obj_approx": self.obj_approx,
            "rur_certified": self.rur_certified,
            "kkt_full_certified": self.kkt_full_certified,
            "licq_regular": self.licq_regular,
            "method": self.method,
        }


@dataclass(frozen=True)
class ActiveSetTrace:
    """Audit record for one enumerated active set `A`."""

    active_set: tuple[int, ...]
    status: str  # "solved", "infeasible", "pos_dim", "deg_exceeded", "var_limit"
    n_candidates: int
    method: str
    elapsed_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "active_set": list(self.active_set),
            "status": self.status,
            "n_candidates": self.n_candidates,
            "method": self.method,
            "elapsed_ms": self.elapsed_ms,
        }


@dataclass(frozen=True)
class KktOptResult:
    """Exact algebraic global optimization result from `minimize_exact` / `maximize_exact`."""

    sense: str  # "min" or "max"
    nvars: int
    n_eqs: int
    n_ineqs_ge: int
    optimum: KktCandidate
    tied_optima: list[KktCandidate]
    all_candidates: list[KktCandidate]
    active_set_traces: list[ActiveSetTrace]
    n_active_sets_enumerated: int
    n_pos_dim_active_sets: int
    all_rur_certified: bool
    exact_cross_field_comparisons: int
    elapsed_ms: float

    def to_alg_scalars(self, pool: pq.AlgPool) -> tuple[pq.AlgScalar, ...]:
        """Import the exact globally optimal primal coordinates into `pool` (`BREP_NF_PRIMITIVE`)."""
        return self.optimum.to_alg_scalars(pool)

    def to_dict(self) -> dict[str, Any]:
        return {
            "sense": self.sense,
            "nvars": self.nvars,
            "n_eqs": self.n_eqs,
            "n_ineqs_ge": self.n_ineqs_ge,
            "optimum": self.optimum.to_dict(),
            "n_tied_optima": len(self.tied_optima),
            "n_candidates": len(self.all_candidates),
            "n_active_sets_enumerated": self.n_active_sets_enumerated,
            "n_pos_dim_active_sets": self.n_pos_dim_active_sets,
            "all_rur_certified": self.all_rur_certified,
            "exact_cross_field_comparisons": self.exact_cross_field_comparisons,
            "elapsed_ms": self.elapsed_ms,
            "active_set_traces": [t.to_dict() for t in self.active_set_traces],
        }


def _build_full_kkt_system(
    nvars: int,
    grad_obj: Sequence[PolyExpr],
    eqs: Sequence[PolyExpr],
    grad_eqs: Sequence[Sequence[PolyExpr]],
    ineqs_ge: Sequence[PolyExpr],
    grad_ineqs: Sequence[Sequence[PolyExpr]],
    active_set: Sequence[int],
    domain_ineqs: Sequence[PolyIneq],
    *,
    maximize: bool,
    max_deg: int,
) -> PolySystem:
    """Build exact KKT polynomial system in `nvars + m + |A|` variables `(x, lambda, mu_A)`.

    Lagrangian: `L = J(x) + sum_i lambda_i g_i(x) + sum_{j in A} mu_j h_j(x)`.
    For minimization (`h_j >= 0`), dual feasibility is `mu_j <= 0` (`-mu_j >= 0`).
    For maximization (`h_j >= 0`), dual feasibility is `mu_j >= 0`.
    """
    m = len(eqs)
    a = len(active_set)
    total_vars = nvars + m + a
    if total_vars > pq.FLINT_SOLVE_MAX_VARS:
        raise ValueError(
            f"KKT system requires {total_vars} variables > FLINT_SOLVE_MAX_VARS ({pq.FLINT_SOLVE_MAX_VARS})"
        )

    kkt_eqs: list[PolyExpr] = []
    for k in range(nvars):
        s_k = grad_obj[k]
        for i in range(m):
            s_k = s_k + pq.poly_var(nvars + i) * grad_eqs[i][k]
        for idx_a, j in enumerate(active_set):
            s_k = s_k + pq.poly_var(nvars + m + idx_a) * grad_ineqs[j][k]
        kkt_eqs.append(s_k)
    kkt_eqs.extend(eqs)
    for j in active_set:
        kkt_eqs.append(ineqs_ge[j])

    active_set_s = set(active_set)
    kkt_ineqs: list[PolyIneq] = list(domain_ineqs)
    for j, h_j in enumerate(ineqs_ge):
        if j not in active_set_s:
            kkt_ineqs.append(PolyIneq(h_j, pq.INEQ_GE))
    for idx_a in range(a):
        mu_var = pq.poly_var(nvars + m + idx_a)
        # Minimize: -mu >= 0 (i.e. mu <= 0); Maximize: mu >= 0
        kkt_ineqs.append(PolyIneq(mu_var if maximize else -mu_var, pq.INEQ_GE))

    return PolySystem(total_vars, kkt_eqs, kkt_ineqs, max_deg=max_deg)


def _solve_opt_exact(
    nvars: int,
    objective: PolyExpr | NumberLike,
    eqs: Sequence[PolyExpr] = (),
    ineqs_ge: Sequence[PolyExpr] = (),
    domain_ineqs: Sequence[PolyIneq | tuple[PolyExpr, int]] = (),
    *,
    maximize: bool = False,
    max_deg: int = 0,
    use_vertex_reduction: bool = True,
) -> KktOptResult:
    """Exact active-set symbolic KKT optimizer with RUR certs & cross-field algebraic comparison."""
    t0_all = time.perf_counter()
    obj_expr = objective if isinstance(objective, PolyExpr) else pq.poly_const(objective)
    eq_list = [e if isinstance(e, PolyExpr) else pq.poly_const(e) for e in eqs]
    ineq_list = [h if isinstance(h, PolyExpr) else pq.poly_const(h) for h in ineqs_ge]
    dom_list: list[PolyIneq] = []
    for iq in domain_ineqs:
        if isinstance(iq, PolyIneq):
            dom_list.append(iq)
        elif isinstance(iq, tuple) and len(iq) == 2:
            dom_list.append(PolyIneq(iq[0], iq[1]))
        else:
            raise TypeError(f"Expected PolyIneq or (PolyExpr, kind), got {type(iq).__name__}")

    m = len(eq_list)
    p = len(ineq_list)
    if nvars < 1 or nvars > pq.FLINT_SOLVE_MAX_VARS:
        raise ValueError(f"nvars must be in 1..{pq.FLINT_SOLVE_MAX_VARS}, got {nvars}")
    if m > nvars:
        raise ValueError(f"More equality constraints ({m}) than variables ({nvars})")

    grad_obj = poly_grad(obj_expr, nvars)
    grad_eqs = [poly_grad(g, nvars) for g in eq_list]
    grad_ineqs = [poly_grad(h, nvars) for h in ineq_list]

    candidates: list[KktCandidate] = []
    traces: list[ActiveSetTrace] = []
    n_pos_dim = 0

    max_active = min(p, nvars - m)
    active_subsets: list[tuple[int, ...]] = []
    for k in range(max_active + 1):
        for comb in itertools.combinations(range(p), k):
            active_subsets.append(comb)

    for aset in active_subsets:
        ta = time.perf_counter()
        a = len(aset)
        aset_set = set(aset)
        total_vars = nvars + m + a

        # Fast path when m + |A| == nvars (vertex active set):
        # Solve the nvars-variable primal system first, compute exact multipliers in Q(theta),
        # and STILL verify the full (nvars + m + |A|)-var KKT system with flint_solve_check_rur_cert!
        did_vertex_path = False
        if use_vertex_reduction and (m + a == nvars):
            did_vertex_path = True
            primal_eqs = list(eq_list) + [ineq_list[j] for j in aset]
            primal_ineqs = list(dom_list) + [
                PolyIneq(ineq_list[j], pq.INEQ_GE) for j in range(p) if j not in aset_set
            ]
            primal_sys = PolySystem(nvars, primal_eqs, primal_ineqs, max_deg=max_deg)
            try:
                psol = pq.flint_solve_system(primal_sys)
            except pq.PositiveDimError:
                n_pos_dim += 1
                traces.append(
                    ActiveSetTrace(aset, "pos_dim", 0, "vertex_primal", (time.perf_counter() - ta) * 1000.0)
                )
                continue
            except pq.DegreeExceededError:
                traces.append(
                    ActiveSetTrace(aset, "deg_exceeded", 0, "vertex_primal", (time.perf_counter() - ta) * 1000.0)
                )
                continue

            if not psol.roots:
                traces.append(
                    ActiveSetTrace(aset, "infeasible", 0, "vertex_primal", (time.perf_counter() - ta) * 1000.0)
                )
                continue

            need_full_fallback = False
            added_here: list[KktCandidate] = []
            full_kkt_sys: PolySystem | None = None
            if total_vars <= pq.FLINT_SOLVE_MAX_VARS:
                full_kkt_sys = _build_full_kkt_system(
                    nvars, grad_obj, eq_list, grad_eqs, ineq_list, grad_ineqs,
                    aset, dom_list, maximize=maximize, max_deg=max_deg,
                )

            for prt in psol.roots:
                if not prt.rur_certified or not pq.flint_solve_check_rur_cert(primal_sys, prt):
                    raise RuntimeError(f"Primal vertex root failed independent RUR cert on active set {aset}")
                # Build exact nvars x nvars Jacobian transpose G^T in Q(theta):
                # G^T [lambda; mu_A] = -grad J(x*)
                active_grads = list(grad_eqs) + [grad_ineqs[j] for j in aset]
                A_mat = [
                    [eval_poly_at_root(active_grads[col][row], prt) for col in range(nvars)]
                    for row in range(nvars)
                ]
                b_vec = [
                    _upoly_neg(eval_poly_at_root(grad_obj[row], prt)) for row in range(nvars)
                ]
                lin_status, mults = _solve_linear_mod(A_mat, b_vec, prt.field)
                if lin_status == "split":
                    need_full_fallback = True
                    break
                if lin_status == "singular":
                    # Non-LICQ / degenerate feasible vertex (Fritz-John boundary point):
                    # Still keep as feasible candidate so cusps are never missed!
                    obj_p = eval_poly_at_root(obj_expr, prt)
                    added_here.append(
                        KktCandidate(
                            active_set=aset,
                            root=prt,
                            primal_coords=prt.coords,
                            primal_approx=prt.approx_vals,
                            eq_multipliers_approx=(),
                            ineq_multipliers_approx=(),
                            obj_poly=obj_p,
                            obj_approx=eval_alg_double(prt.field, obj_p),
                            rur_certified=True,
                            kkt_full_certified=False,
                            licq_regular=False,
                            method="vertex_non_licq",
                            source_sys=primal_sys,
                        )
                    )
                    continue

                assert mults is not None
                lam_polys = mults[:m]
                mu_polys = mults[m:]
                # Exact dual feasibility sign check via flint_nf_eval_sign
                dual_ok = True
                for mu_p in mu_polys:
                    sgn = pq.flint_nf_eval_sign(prt.field, mu_p) if any(c != 0 for c in mu_p) else 0
                    if maximize:
                        if sgn < 0:
                            dual_ok = False
                            break
                    else:
                        if sgn > 0:
                            dual_ok = False
                            break
                if not dual_ok:
                    continue

                # Construct full augmented KKT SolveRoot and certify via flint_solve_check_rur_cert!
                lam_approx = tuple(eval_alg_double(prt.field, lp) for lp in lam_polys)
                mu_approx = tuple(eval_alg_double(prt.field, mp) for mp in mu_polys)
                aug_coords = prt.coords + tuple(lam_polys) + tuple(mu_polys)
                aug_approx = prt.approx_vals + lam_approx + mu_approx
                aug_root = SolveRoot(
                    field=prt.field,
                    coords=aug_coords,
                    approx_vals=aug_approx,
                    rur_certified=True,
                )
                kkt_cert_ok = False
                if full_kkt_sys is not None:
                    kkt_cert_ok = pq.flint_solve_check_rur_cert(full_kkt_sys, aug_root)
                    if not kkt_cert_ok:
                        raise RuntimeError(
                            f"Augmented vertex KKT root failed independent flint_solve_check_rur_cert on active set {aset}"
                        )

                obj_p = eval_poly_at_root(obj_expr, prt)
                added_here.append(
                    KktCandidate(
                        active_set=aset,
                        root=aug_root if kkt_cert_ok else prt,
                        primal_coords=prt.coords,
                        primal_approx=prt.approx_vals,
                        eq_multipliers_approx=lam_approx,
                        ineq_multipliers_approx=mu_approx,
                        obj_poly=obj_p,
                        obj_approx=eval_alg_double(prt.field, obj_p),
                        rur_certified=True,
                        kkt_full_certified=kkt_cert_ok,
                        licq_regular=True,
                        method="vertex_reduced_kkt_rur",
                        source_sys=primal_sys,
                    )
                )

            if not need_full_fallback:
                candidates.extend(added_here)
                traces.append(
                    ActiveSetTrace(
                        aset,
                        "solved" if added_here else "infeasible",
                        len(added_here),
                        "vertex_reduced_kkt_rur",
                        (time.perf_counter() - ta) * 1000.0,
                    )
                )
                continue

        # Standard full KKT solve in FLINT (handles all interior / partial active sets & fallbacks)
        if total_vars > pq.FLINT_SOLVE_MAX_VARS:
            traces.append(
                ActiveSetTrace(aset, "var_limit", 0, "full_kkt_flint", (time.perf_counter() - ta) * 1000.0)
            )
            continue

        kkt_sys = _build_full_kkt_system(
            nvars, grad_obj, eq_list, grad_eqs, ineq_list, grad_ineqs,
            aset, dom_list, maximize=maximize, max_deg=max_deg,
        )
        try:
            ksol = pq.flint_solve_system(kkt_sys)
        except pq.PositiveDimError:
            n_pos_dim += 1
            traces.append(
                ActiveSetTrace(aset, "pos_dim", 0, "full_kkt_flint", (time.perf_counter() - ta) * 1000.0)
            )
            continue
        except pq.DegreeExceededError:
            traces.append(
                ActiveSetTrace(aset, "deg_exceeded", 0, "full_kkt_flint", (time.perf_counter() - ta) * 1000.0)
            )
            continue

        added_full = 0
        for rt in ksol.roots:
            if not rt.rur_certified or not pq.flint_solve_check_rur_cert(kkt_sys, rt):
                raise RuntimeError(f"Full KKT root failed independent RUR cert on active set {aset}")
            obj_p = eval_poly_at_root(obj_expr, rt)
            candidates.append(
                KktCandidate(
                    active_set=aset,
                    root=rt,
                    primal_coords=rt.coords[:nvars],
                    primal_approx=rt.approx_vals[:nvars],
                    eq_multipliers_approx=rt.approx_vals[nvars : nvars + m],
                    ineq_multipliers_approx=rt.approx_vals[nvars + m :],
                    obj_poly=obj_p,
                    obj_approx=eval_alg_double(rt.field, obj_p),
                    rur_certified=True,
                    kkt_full_certified=True,
                    licq_regular=True,
                    method="full_kkt_flint",
                    source_sys=kkt_sys,
                )
            )
            added_full += 1

        traces.append(
            ActiveSetTrace(
                aset,
                "solved" if added_full > 0 else "infeasible",
                added_full,
                "full_kkt_flint" + ("_fallback" if did_vertex_path else ""),
                (time.perf_counter() - ta) * 1000.0,
            )
        )

    if not candidates:
        raise ValueError(
            f"{'maximize_exact' if maximize else 'minimize_exact'} found 0 certified KKT stationary candidates "
            f"(enumerated {len(active_subsets)} active sets, {n_pos_dim} positive-dimensional)"
        )

    # Exact algebraic global optimum selection across all candidates (ZERO float comparison!)
    best_indices: list[int] = [0]
    n_cross_cmp = 0
    for idx in range(1, len(candidates)):
        c_cur = candidates[idx]
        c_best = candidates[best_indices[0]]
        if c_cur.root.field != c_best.root.field:
            n_cross_cmp += 1
        cmp = compare_alg_values(
            c_cur.root.field,
            c_cur.obj_poly,
            c_best.root.field,
            c_best.obj_poly,
        )
        is_better = (cmp > 0) if maximize else (cmp < 0)
        if is_better:
            best_indices = [idx]
        elif cmp == 0:
            best_indices.append(idx)

    # Deduplicate tied optima with identical primal coordinates (e.g., degenerate active sets)
    best_cand = candidates[best_indices[0]]
    tied: list[KktCandidate] = [best_cand]
    for bi in best_indices[1:]:
        cand = candidates[bi]
        same_primal = any(
            all(
                compare_alg_values(
                    cand.root.field, cand.primal_coords[k],
                    existing.root.field, existing.primal_coords[k],
                ) == 0
                for k in range(nvars)
            )
            for existing in tied
        )
        if not same_primal:
            tied.append(cand)

    dt_all = (time.perf_counter() - t0_all) * 1000.0
    return KktOptResult(
        sense="max" if maximize else "min",
        nvars=nvars,
        n_eqs=m,
        n_ineqs_ge=p,
        optimum=best_cand,
        tied_optima=tied,
        all_candidates=candidates,
        active_set_traces=traces,
        n_active_sets_enumerated=len(active_subsets),
        n_pos_dim_active_sets=n_pos_dim,
        all_rur_certified=all(c.rur_certified for c in candidates),
        exact_cross_field_comparisons=n_cross_cmp,
        elapsed_ms=dt_all,
    )


def minimize_exact(
    nvars: int,
    objective: PolyExpr | NumberLike,
    eqs: Sequence[PolyExpr] = (),
    ineqs_ge: Sequence[PolyExpr] = (),
    domain_ineqs: Sequence[PolyIneq | tuple[PolyExpr, int]] = (),
    *,
    max_deg: int = 0,
    use_vertex_reduction: bool = True,
) -> KktOptResult:
    """Find the exact algebraic global minimum of polynomial `objective` subject to
    `g_i(x) = 0` (`eqs`), `h_j(x) >= 0` (`ineqs_ge`), and `domain_ineqs` via active-set
    KKT enumeration + `flint_solve_system` + `flint_solve_check_rur_cert` + exact
    cross-field algebraic comparison (`flint_nf_join_primitive` + `flint_nf_eval_sign`).
    """
    return _solve_opt_exact(
        nvars,
        objective,
        eqs,
        ineqs_ge,
        domain_ineqs,
        maximize=False,
        max_deg=max_deg,
        use_vertex_reduction=use_vertex_reduction,
    )


def maximize_exact(
    nvars: int,
    objective: PolyExpr | NumberLike,
    eqs: Sequence[PolyExpr] = (),
    ineqs_ge: Sequence[PolyExpr] = (),
    domain_ineqs: Sequence[PolyIneq | tuple[PolyExpr, int]] = (),
    *,
    max_deg: int = 0,
    use_vertex_reduction: bool = True,
) -> KktOptResult:
    """Exact symbolic KKT global maximizer (exact mirror of `minimize_exact`)."""
    return _solve_opt_exact(
        nvars,
        objective,
        eqs,
        ineqs_ge,
        domain_ineqs,
        maximize=True,
        max_deg=max_deg,
        use_vertex_reduction=use_vertex_reduction,
    )


__all__ = [
    "SLVS1_MAGIC",
    "SLVS1_VERSION",
    "SLVS1_OK_KRAWCZYK",
    "SLVS1_OK_RESIDUAL",
    "SLVS1_ERR_BAD_WIRE",
    "SLVS1_ERR_RESIDUAL",
    "SLVS1_ERR_RANK",
    "SLVS1_ERR_KRAWCZYK",
    "SLVS1_ERR_DOMAIN",
    "SLVS1_ERR_SCRATCH",
    "Slvs1CertResult",
    "DragSolveResult",
    "DragFrame",
    "DragTrajectoryResult",
    "KktCandidate",
    "ActiveSetTrace",
    "KktOptResult",
    "poly_deriv",
    "poly_grad",
    "poly_hessian",
    "poly_is_zero",
    "poly_eval_float",
    "poly_eval_rat",
    "eval_poly_at_root",
    "eval_alg_double",
    "compare_alg_values",
    "choose_best_free_idx",
    "warmup_slvs1",
    "slvs1_certify_poly_frame",
    "slvs2_certify_dag_frame",
    "drag_step",
    "drag_solve",
    "drag_trajectory",
    "minimize_exact",
    "maximize_exact",
]
