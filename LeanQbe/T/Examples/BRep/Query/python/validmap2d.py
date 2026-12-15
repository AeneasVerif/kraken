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
"""2D `#validMap2D` Exact Cylindrical Algebraic Cell-Decomposition Producer.

Implements exact Collins/McCallum 2D CAD projection (`bivLeadU`, `bivDiscU`,
`bivResU`, and domain-boundary slices) mirroring `BRep/Query/Ref/ValidMap2D.lean`,
exact 1D root isolation via LeanQbe-verified FLINT `flint_isolate_factors`,
exact rational interior sample selection, curved algebraic cell contour tracing,
and LIVE hardware certification of every generated 2D cell partition through the
kernel-verified SysV x86-64 `NativeValidMap2DCert` machine-code image
(`bq_check_vm2d_cell_bounds`, `bq_check_vm2d_fiber_partition`,
`bq_check_vm2d_cover_all`, 568 `.text` bytes, `<= std3`, `0 sorry`).

Concrete 2D parametric CAD models `(u, v)`:
  1. `pocket_2d`     — 2D Stepped Pocket `(wall_t, depth)` matching
                       `ValidMap2DProofs.lean:pocket2DParamProg`
                       (`0 < v < u`, `u + v < 20` on `[0, 20]^2`).
  2. `flange_2d`     — 2D Algebraic Bolt-Flange `(bolt_r, bore_r)` with curved
                       discriminant boundary `u^2 + v^2 < 625`, `u - v > 4`, `v > 4`
                       in `Q(sqrt(2), sqrt(5))` (deg 4).
  3. `bracket_2d`    — 2D Parametric Bracket `(hole_x, hole_y)` with circular
                       boss-exclusion island `(u - 26)^2 + (v - 10)^2 > 25`
                       inside `(3, 37) x (3, 17)` (non-simply-connected valid region).
  4. `apollonius_2d` — 2D Apollonius 3-Tangent Pocket `(plate_h, floor_z)` using
                       live `flint_solve_system` (`rur_certified=True`, `Q(sqrt(2))`)
                       with curved envelope `u^2 + v^2 < 169`, `u - v > 2`, `v > 1`.
"""

from __future__ import annotations

import copy
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Sequence

try:
    from . import _build
    from . import demos_v02
    from . import pybrep_query as pq
except ImportError:
    import _build  # type: ignore[no-redef]
    import demos_v02  # type: ignore[no-redef]
    import pybrep_query as pq  # type: ignore[no-redef]


# ============================================================================
# 1. Exact ABI-Locked C Structs & Live Verified x86-64 NativeValidMap2DCert
# ============================================================================


class Vm2dFiberRec(ctypes.Structure):
    """32-byte LP64 ABI-locked `Vm2dFiberRec` (mirrors `ValidMap2DCert.lean`)."""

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


class Vm2dCellRec(ctypes.Structure):
    """48-byte LP64 ABI-locked `Vm2dCellRec` (mirrors `ValidMap2DCert.lean`)."""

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


if ctypes.sizeof(Vm2dFiberRec) != 32:
    raise AssertionError(f"Vm2dFiberRec size mismatch: {ctypes.sizeof(Vm2dFiberRec)} != 32")
if ctypes.sizeof(Vm2dCellRec) != 48:
    raise AssertionError(f"Vm2dCellRec size mismatch: {ctypes.sizeof(Vm2dCellRec)} != 48")

VM2D_CERT_THEOREM = (
    "LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert.validMap2DCertReal"
)
VM2D_CERT_SYMBOLS = (
    "bq_check_vm2d_cell_bounds",
    "bq_check_vm2d_fiber_partition",
    "bq_check_vm2d_cover_all",
)
VM2D_CERT_TEXT_BYTES = 568


class VerifiedVm2dCertLib:
    """Thread-safe wrapper invoking the kernel-verified SysV x86-64 `NativeValidMap2DCert`
    machine-code image linked directly inside `libpybrep_bridge.so`."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._lib = pq._get_lib()
        info = _build.get_build_info()
        self.so_path = Path(str(info.get("so_path") or "libpybrep_bridge.so"))
        if not (int(self._lib.pyb_verified_x64_active_mask()) & (1 << 3)):
            raise RuntimeError("Verified x86-64 NativeValidMap2DCert image is not active")
        self.cell_bounds_calls = 0
        self.fiber_partition_calls = 0
        self.cover_all_calls = 0

    def check_cell_bounds(self, cell: Vm2dCellRec) -> int:
        c_cell = pq._PybVm2dCell(
            u_lo=int(cell.u_lo),
            u_hi=int(cell.u_hi),
            v_lo=int(cell.v_lo),
            v_hi=int(cell.v_hi),
            u_sample=int(cell.u_sample),
            v_sample=int(cell.v_sample),
            fiber_idx=int(cell.fiber_idx),
            status=int(cell.status),
            sample_valid=int(cell.sample_valid),
            barriers_nonzero=int(cell.barriers_nonzero),
        )
        with self._lock:
            rc = int(self._lib.pyb_check_vm2d_cell_bounds(ctypes.byref(c_cell)))
            self.cell_bounds_calls += 1
            return rc

    def check_fiber_partition(
        self,
        fibers: Sequence[Vm2dFiberRec],
        dom_u_lo: int,
        dom_u_hi: int,
    ) -> int:
        n = len(fibers)
        arr = (pq._PybVm2dFiber * max(1, n))(
            *(
                pq._PybVm2dFiber(
                    u_lo=int(f.u_lo),
                    u_hi=int(f.u_hi),
                    u_sample=int(f.u_sample),
                    proj_nonzero=int(f.proj_nonzero),
                )
                for f in fibers
            )
        )
        with self._lock:
            rc = int(
                self._lib.pyb_check_vm2d_fiber_partition(
                    arr,
                    ctypes.c_uint64(n),
                    ctypes.c_uint64(dom_u_lo),
                    ctypes.c_uint64(dom_u_hi),
                )
            )
            self.fiber_partition_calls += 1
            return rc

    def check_cover_all(
        self,
        fibers: Sequence[Vm2dFiberRec],
        cells: Sequence[Vm2dCellRec],
        dom_v_lo: int,
        dom_v_hi: int,
    ) -> int:
        nf = len(fibers)
        nc = len(cells)
        f_arr = (pq._PybVm2dFiber * max(1, nf))(
            *(
                pq._PybVm2dFiber(
                    u_lo=int(f.u_lo),
                    u_hi=int(f.u_hi),
                    u_sample=int(f.u_sample),
                    proj_nonzero=int(f.proj_nonzero),
                )
                for f in fibers
            )
        )
        c_arr = (pq._PybVm2dCell * max(1, nc))(
            *(
                pq._PybVm2dCell(
                    u_lo=int(c.u_lo),
                    u_hi=int(c.u_hi),
                    v_lo=int(c.v_lo),
                    v_hi=int(c.v_hi),
                    u_sample=int(c.u_sample),
                    v_sample=int(c.v_sample),
                    fiber_idx=int(c.fiber_idx),
                    status=int(c.status),
                    sample_valid=int(c.sample_valid),
                    barriers_nonzero=int(c.barriers_nonzero),
                )
                for c in cells
            )
        )
        with self._lock:
            rc = int(
                self._lib.pyb_check_vm2d_cover_all(
                    f_arr,
                    ctypes.c_uint64(nf),
                    c_arr,
                    ctypes.c_uint64(nc),
                    ctypes.c_uint64(dom_v_lo),
                    ctypes.c_uint64(dom_v_hi),
                )
            )
            self.cover_all_calls += 1
            return rc

    def call_stats(self) -> dict[str, Any]:
        with self._lock:
            return {
                "so_path": str(self.so_path),
                "theorem": VM2D_CERT_THEOREM,
                "text_bytes": VM2D_CERT_TEXT_BYTES,
                "symbols": list(VM2D_CERT_SYMBOLS),
                "cell_bounds_calls": self.cell_bounds_calls,
                "fiber_partition_calls": self.fiber_partition_calls,
                "cover_all_calls": self.cover_all_calls,
                "total_calls": (
                    self.cell_bounds_calls
                    + self.fiber_partition_calls
                    + self.cover_all_calls
                ),
            }


_CERT_LIB_LOCK = threading.Lock()
_CERT_LIB_SINGLETON: VerifiedVm2dCertLib | None = None


def get_verified_cert_lib() -> VerifiedVm2dCertLib:
    global _CERT_LIB_SINGLETON
    with _CERT_LIB_LOCK:
        if _CERT_LIB_SINGLETON is None:
            _CERT_LIB_SINGLETON = VerifiedVm2dCertLib()
        return _CERT_LIB_SINGLETON


# ============================================================================
# 2. Exact Bivariate Polynomial Algebra & Collins/McCallum CAD Projection
#    (Mirrors `LeanQbe/T/Examples/BRep/Query/Ref/ValidMap2D.lean`)
# ============================================================================

FmpzPoly = list[int]
BivZPoly = list[FmpzPoly]


def zpoly_trim(p: Sequence[int]) -> FmpzPoly:
    out = [int(c) for c in p]
    while out and out[-1] == 0:
        out.pop()
    return out


def zpoly_add(a: Sequence[int], b: Sequence[int]) -> FmpzPoly:
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    return zpoly_trim(out)


def zpoly_neg(a: Sequence[int]) -> FmpzPoly:
    return zpoly_trim([-int(c) for c in a])


def zpoly_sub(a: Sequence[int], b: Sequence[int]) -> FmpzPoly:
    return zpoly_add(a, zpoly_neg(b))


def zpoly_scale(c: int, a: Sequence[int]) -> FmpzPoly:
    if c == 0:
        return []
    return zpoly_trim([int(c) * int(x) for x in a])


def zpoly_mul(a: Sequence[int], b: Sequence[int]) -> FmpzPoly:
    ta = zpoly_trim(a)
    tb = zpoly_trim(b)
    if not ta or not tb:
        return []
    out = [0] * (len(ta) + len(tb) - 1)
    for i, ca in enumerate(ta):
        if ca == 0:
            continue
        for j, cb in enumerate(tb):
            out[i + j] += ca * cb
    return zpoly_trim(out)


def zpoly_primitive(p: Sequence[int]) -> FmpzPoly:
    tp = zpoly_trim(p)
    if not tp:
        return []
    g = 0
    for c in tp:
        g = math.gcd(g, abs(c))
    if g > 1:
        tp = [c // g for c in tp]
    if tp[-1] < 0:
        tp = [-c for c in tp]
    return tp


def zpoly_eval_rat(p: Sequence[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def zpoly_eval_float(p: Sequence[int], x: float) -> float:
    acc = 0.0
    for c in reversed(p):
        acc = acc * x + float(c)
    return acc


def zpoly_deriv(p: Sequence[int]) -> FmpzPoly:
    tp = zpoly_trim(p)
    if len(tp) <= 1:
        return []
    return zpoly_trim([i * tp[i] for i in range(1, len(tp))])


def biv_trim(P: Sequence[Sequence[int]]) -> BivZPoly:
    out = [zpoly_trim(a) for a in P]
    while out and not out[-1]:
        out.pop()
    return out


def biv_eval_rat(P: BivZPoly, u: Fraction, v: Fraction) -> Fraction:
    acc = Fraction(0)
    for a in reversed(P):
        acc = acc * v + zpoly_eval_rat(a, u)
    return acc


def biv_eval_at_u_rat(P: BivZPoly, u: Fraction) -> FmpzPoly:
    """Exact primitive integer polynomial in `v` for `P(u, v)` at rational `u`."""
    vals = [zpoly_eval_rat(a, u) for a in P]
    while vals and vals[-1] == 0:
        vals.pop()
    if not vals:
        return []
    lcm_den = 1
    for q in vals:
        lcm_den = math.lcm(lcm_den, q.denominator)
    coeffs = [int(q * lcm_den) for q in vals]
    return zpoly_primitive(coeffs)


def biv_eval_at_v_rat(P: BivZPoly, v: Fraction) -> FmpzPoly:
    """Exact primitive integer polynomial in `u` for `P(u, v)` at rational `v`."""
    tp = biv_trim(P)
    if not tp:
        return []
    max_u = max(len(a) for a in tp)
    acc = [Fraction(0)] * max_u
    v_pow = Fraction(1)
    for a in tp:
        for k, c in enumerate(a):
            if c != 0:
                acc[k] += c * v_pow
        v_pow *= v
    while acc and acc[-1] == 0:
        acc.pop()
    if not acc:
        return []
    lcm_den = 1
    for q in acc:
        lcm_den = math.lcm(lcm_den, q.denominator)
    coeffs = [int(q * lcm_den) for q in acc]
    return zpoly_primitive(coeffs)


def biv_lead_u(P: BivZPoly) -> FmpzPoly:
    tp = biv_trim(P)
    return tp[-1] if tp else []


def biv_deriv_v(P: BivZPoly) -> BivZPoly:
    tp = biv_trim(P)
    if len(tp) <= 1:
        return []
    return biv_trim([zpoly_scale(i, tp[i]) for i in range(1, len(tp))])


def _zpoly_mat_det(mat: list[list[FmpzPoly]]) -> FmpzPoly:
    """Exact determinant over `Z[u]` via Laplace expansion (small CAD degrees <= 6)."""
    n = len(mat)
    if n == 0:
        return [1]
    if n == 1:
        return zpoly_trim(mat[0][0])
    if n == 2:
        return zpoly_sub(zpoly_mul(mat[0][0], mat[1][1]), zpoly_mul(mat[0][1], mat[1][0]))
    acc: FmpzPoly = []
    for j in range(n):
        entry = mat[0][j]
        if not entry:
            continue
        minor = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        sub = _zpoly_mat_det(minor)
        term = zpoly_mul(entry, sub)
        if j % 2 == 1:
            term = zpoly_neg(term)
        acc = zpoly_add(acc, term)
    return zpoly_trim(acc)


def biv_res_u(P: BivZPoly, Q: BivZPoly) -> FmpzPoly:
    """Exact Sylvester resultant `Res_v(P, Q) in Z[u]` (mirrors `ValidMap2D.bivResU`)."""
    tp = biv_trim(P)
    tq = biv_trim(Q)
    if not tp or not tq:
        return []
    m = len(tp) - 1
    n = len(tq) - 1
    if m == 0 and n == 0:
        return [1]
    sz = m + n
    mat: list[list[FmpzPoly]] = [[[] for _ in range(sz)] for _ in range(sz)]
    for i in range(sz):
        for j in range(sz):
            if j < n:
                if j <= i <= j + m:
                    mat[i][j] = tp[i - j]
            else:
                r = j - n
                if r <= i <= r + n:
                    mat[i][j] = tq[i - r]
    return zpoly_primitive(_zpoly_mat_det(mat))


def biv_disc_u(P: BivZPoly) -> FmpzPoly:
    """Exact discriminant projection factor `Res_v(P, d_v P) in Z[u]`."""
    tp = biv_trim(P)
    if len(tp) <= 1:
        return []
    if len(tp) == 2:
        return zpoly_primitive(tp[1])
    return biv_res_u(tp, biv_deriv_v(tp))


def biv_proj_factors(
    barriers: Sequence[BivZPoly],
    v_lo: Fraction,
    v_hi: Fraction,
) -> list[tuple[FmpzPoly, str]]:
    """Collins/McCallum CAD projection factors onto `u`, augmented with domain-box
    top/bottom boundary slices `P(u, v_lo)` and `P(u, v_hi)` so active curves never
    enter or exit `[v_lo, v_hi]` mid-slab."""
    raw: list[tuple[FmpzPoly, str]] = []
    trimmed = [biv_trim(P) for P in barriers]
    for i, P in enumerate(trimmed):
        if len(P) == 1:
            raw.append((zpoly_primitive(P[0]), f"vertical barrier B{i}"))
        elif len(P) >= 2:
            raw.append((zpoly_primitive(biv_lead_u(P)), f"lc_v(B{i})"))
            if len(P) >= 3:
                raw.append((zpoly_primitive(biv_disc_u(P)), f"disc_v(B{i}) = 0 (vertical fold)"))
            raw.append(
                (biv_eval_at_v_rat(P, v_lo), f"B{i}(u, {pq.fmt_rat(v_lo)}) = 0 (bottom boundary)")
            )
            raw.append(
                (biv_eval_at_v_rat(P, v_hi), f"B{i}(u, {pq.fmt_rat(v_hi)}) = 0 (top boundary)")
            )
    for i in range(len(trimmed)):
        if len(trimmed[i]) < 2:
            continue
        for j in range(i + 1, len(trimmed)):
            if len(trimmed[j]) < 2:
                continue
            raw.append((biv_res_u(trimmed[i], trimmed[j]), f"Res_v(B{i}, B{j}) = 0 (curve crossing)"))

    dedup: dict[tuple[int, ...], str] = {}
    for poly, reason in raw:
        tp = zpoly_primitive(poly)
        if len(tp) <= 1:
            continue
        key = tuple(tp)
        if key not in dedup:
            dedup[key] = reason
        elif reason not in dedup[key]:
            dedup[key] = dedup[key] + "; " + reason
    return [(list(k), v) for k, v in dedup.items()]


# ============================================================================
# 3. Exact Rational Sample Picker & Algebraic Root Formatting / Ordering
# ============================================================================


def simplest_rational_in_open(a: Fraction, b: Fraction) -> Fraction:
    """Return the unique rational `p/q` with smallest positive denominator strictly
    inside `(a, b)` via Stern-Brocot / continued-fraction mediant search."""
    if not (a < b):
        raise ValueError(f"Expected a < b, got {a} >= {b}")
    # Check if an integer lies strictly inside (a, b)
    n_lo = math.floor(a) + 1
    n_hi = math.ceil(b) - 1
    if n_lo <= n_hi:
        # Pick integer closest to midpoint for aesthetic centered samples
        mid = (a + b) / 2
        best = round(float(mid))
        best = max(n_lo, min(n_hi, best))
        if a < Fraction(best) < b:
            return Fraction(best)
        return Fraction(n_lo)

    # Otherwise floor(a) == floor(b) = k, reduce to (0, 1)
    k = math.floor(a)
    fa = a - k
    fb = b - k
    # Stern-Brocot tree descent on (0/1, 1/0)
    lp, lq = 0, 1
    rp, rq = 1, 0
    while True:
        mp, mq = lp + rp, lq + rq
        m = Fraction(mp, mq)
        if m <= fa:
            # Step right cleanly using integer floor jump when possible
            lp, lq = mp, mq
        elif m >= fb:
            rp, rq = mp, mq
        else:
            return Fraction(k) + m


def _squarefree_split(n: int) -> tuple[int, int]:
    """Return `(s, d)` such that `n = s^2 * d` with `d` squarefree."""
    if n <= 0:
        return 1, n
    s = 1
    d = n
    f = 2
    while f * f <= d:
        while d % (f * f) == 0:
            s *= f
            d //= f * f
        f += 1 if f == 2 else 2
    return s, d


def _format_root_symbolic(
    rb: pq.RootBracket,
    factors: Sequence[FmpzPoly],
) -> tuple[str, bool, str]:
    """Return `(exact_label, is_quad, minpoly_str)` for an isolated root bracket."""
    if rb.is_rational:
        return pq.fmt_rat(rb.lo), False, ""

    matched_poly: FmpzPoly | None = None
    for idx, poly in enumerate(factors):
        if rb.factor_mask & (1 << idx):
            matched_poly = poly
            break
    if matched_poly is None:
        return rb.exact_str, False, ""

    mp_str = _fmt_univariate_poly(matched_poly, "x")
    if len(matched_poly) == 3:
        c, b, a = matched_poly
        disc = b * b - 4 * a * c
        if disc > 0:
            s, d = _squarefree_split(disc)
            if d == 1:
                # Actually rational
                r_plus = Fraction(-b + s, 2 * a)
                r_minus = Fraction(-b - s, 2 * a)
                chosen = r_plus if rb.lo <= r_plus <= rb.hi else r_minus
                return pq.fmt_rat(chosen), False, mp_str
            # Determine sign branch by comparing approx with -b/(2a)
            center = -b / (2.0 * a)
            sgn = 1 if rb.approx >= center else -1
            r0 = Fraction(-b, 2 * a)
            r1 = Fraction(sgn * s, 2 * a)
            return pq._fmt_quad_expr(r0, r1, d), True, mp_str
    return rb.exact_str, False, mp_str


def _fmt_univariate_poly(poly: Sequence[int], var: str = "u") -> str:
    tp = zpoly_trim(poly)
    if not tp:
        return "0"
    parts: list[str] = []
    for deg in range(len(tp) - 1, -1, -1):
        c = tp[deg]
        if c == 0:
            continue
        sign = "-" if c < 0 else "+"
        ac = abs(c)
        if deg == 0:
            term = str(ac)
        elif deg == 1:
            term = var if ac == 1 else f"{ac}{var}"
        else:
            term = f"{var}^{deg}" if ac == 1 else f"{ac}{var}^{deg}"
        if not parts:
            parts.append(f"-{term}" if c < 0 else term)
        else:
            parts.append(f" {sign} {term}")
    return "".join(parts)


@dataclass
class ExactCoord:
    """Exact rational or isolated real-algebraic coordinate `(lo, hi)`."""

    lo: Fraction
    hi: Fraction
    approx: float
    is_rational: bool
    exact_str: str
    poly: FmpzPoly | None = None  # primitive Z[t] polynomial when irrational

    def refine_once(self) -> None:
        if self.is_rational or self.poly is None or self.lo == self.hi:
            return
        mid = (self.lo + self.hi) / 2
        v_lo = zpoly_eval_rat(self.poly, self.lo)
        v_mid = zpoly_eval_rat(self.poly, mid)
        if v_mid == 0:
            self.lo = mid
            self.hi = mid
            self.approx = float(mid)
            self.is_rational = True
            self.exact_str = pq.fmt_rat(mid)
            return
        if (v_lo < 0 and v_mid > 0) or (v_lo > 0 and v_mid < 0):
            self.hi = mid
        else:
            self.lo = mid
        self.approx = float((self.lo + self.hi) / 2)


def _coords_equal_or_compare(a: ExactCoord, b: ExactCoord) -> int:
    """Exact comparison returning `-1`, `0`, or `+1` for rational/isolated coords."""
    if a.hi < b.lo:
        return -1
    if b.hi < a.lo:
        return 1
    if a.is_rational and b.is_rational:
        return -1 if a.lo < b.lo else (1 if a.lo > b.lo else 0)
    # Check if rational point is an exact root of the irrational polynomial
    if a.is_rational and not b.is_rational and b.poly is not None:
        if zpoly_eval_rat(b.poly, a.lo) == 0:
            return 0
    if b.is_rational and not a.is_rational and a.poly is not None:
        if zpoly_eval_rat(a.poly, b.lo) == 0:
            return 0
    # Check if both irrational coords share the exact same primitive poly and overlap
    if (
        not a.is_rational
        and not b.is_rational
        and a.poly is not None
        and b.poly is not None
        and a.poly == b.poly
    ):
        # Same polynomial and overlapping isolating brackets -> same root if no separation
        for _ in range(80):
            if a.hi < b.lo:
                return -1
            if b.hi < a.lo:
                return 1
            a.refine_once()
            b.refine_once()
        return 0
    # Different polynomials (or rational vs non-root irrational): bisect until strictly disjoint
    for _ in range(120):
        if a.hi < b.lo:
            return -1
        if b.hi < a.lo:
            return 1
        a.refine_once()
        b.refine_once()
    return -1 if a.approx < b.approx else (1 if a.approx > b.approx else 0)


def _build_global_monotone_key_table(coords: Sequence[ExactCoord]) -> list[ExactCoord]:
    """Deduplicate and strictly sort exact coordinates into a monotone key table."""
    unique: list[ExactCoord] = []
    for c in coords:
        # Binary/linear insertion with exact comparison
        inserted = False
        for idx, existing in enumerate(unique):
            cmp_val = _coords_equal_or_compare(c, existing)
            if cmp_val == 0:
                inserted = True
                break
            if cmp_val < 0:
                unique.insert(idx, c)
                inserted = True
                break
        if not inserted:
            unique.append(c)
    # Sanity assert strict monotonicity
    for i in range(len(unique) - 1):
        assert _coords_equal_or_compare(unique[i], unique[i + 1]) < 0
    return unique


def _lookup_key(table: Sequence[ExactCoord], target: ExactCoord) -> int:
    for idx, entry in enumerate(table):
        if _coords_equal_or_compare(target, entry) == 0:
            return idx
    raise KeyError(f"Coordinate {target.exact_str} not found in monotone key table")


# ============================================================================
# 4. Exact Root Isolation Wrapper (FLINT `flint_isolate_factors` + Verification)
# ============================================================================


def _isolate_1d_roots_in_open(
    factors: Sequence[FmpzPoly],
    dom_lo: Fraction,
    dom_hi: Fraction,
) -> list[tuple[pq.RootBracket, FmpzPoly | None]]:
    """Isolate all distinct real roots of `factors` strictly inside `(dom_lo, dom_hi)`
    via live LeanQbe-verified FLINT `flint_isolate_factors`."""
    clean_factors = [zpoly_primitive(f) for f in factors if len(zpoly_primitive(f)) >= 2]
    if not clean_factors:
        return []

    iso = pq.flint_isolate_factors(clean_factors)
    out: list[tuple[pq.RootBracket, FmpzPoly | None]] = []
    for rb in iso["roots"]:
        # Matched primitive polynomial for exact bracket refinement if needed
        mpoly: FmpzPoly | None = None
        for idx, poly in enumerate(clean_factors):
            if rb.factor_mask & (1 << idx):
                mpoly = poly
                break

        lo, hi = rb.lo, rb.hi
        # Refine if bracket straddles dom_lo or dom_hi
        if mpoly is not None and not rb.is_rational:
            c = ExactCoord(lo=lo, hi=hi, approx=rb.approx, is_rational=False, exact_str="", poly=mpoly)
            for _ in range(80):
                if (c.lo > dom_lo or c.hi <= dom_lo) and (c.hi < dom_hi or c.lo >= dom_hi):
                    break
                c.refine_once()
            lo, hi = c.lo, c.hi
            rb = pq.RootBracket(
                lo=lo,
                hi=hi,
                is_rational=c.is_rational,
                is_quad=rb.is_quad,
                quad_d=rb.quad_d,
                factor_mask=rb.factor_mask,
                approx=c.approx,
            )

        if rb.is_rational:
            if not (dom_lo < rb.lo < dom_hi):
                continue
        else:
            if rb.hi <= dom_lo or rb.lo >= dom_hi:
                continue
        out.append((rb, mpoly))
    return out


# ============================================================================
# 5. Curved Algebraic Contour Tracing for 2D CAD Cells & Bifurcation Curves
# ============================================================================


def _real_roots_float_on_interval(
    poly_coeffs: Sequence[float],
    v_lo: float,
    v_hi: float,
) -> list[float]:
    """Fast exact/closed-form real roots in `[v_lo, v_hi]` for degree <= 2 (plus bisection
    fallback for higher degree), used solely for visual SVG curve/polygon rendering."""
    # Trim leading zeros
    p = list(poly_coeffs)
    while len(p) > 1 and abs(p[-1]) < 1e-14:
        p.pop()
    deg = len(p) - 1
    roots: list[float] = []
    eps = 1e-9
    if deg == 1:
        r = -p[0] / p[1]
        if v_lo - eps <= r <= v_hi + eps:
            roots.append(max(v_lo, min(v_hi, r)))
    elif deg == 2:
        c, b, a = p[0], p[1], p[2]
        disc = b * b - 4.0 * a * c
        if disc >= -1e-11:
            sq = math.sqrt(max(0.0, disc))
            for r in ((-b - sq) / (2.0 * a), (-b + sq) / (2.0 * a)):
                if v_lo - eps <= r <= v_hi + eps:
                    roots.append(max(v_lo, min(v_hi, r)))
    elif deg >= 3:
        # Fine grid sign-change scan + bisection
        n_scan = 64
        xs = [v_lo + (v_hi - v_lo) * i / n_scan for i in range(n_scan + 1)]
        vals = [sum(coeff * (x**k) for k, coeff in enumerate(p)) for x in xs]
        for i in range(n_scan):
            if vals[i] == 0.0:
                roots.append(xs[i])
            elif vals[i] * vals[i + 1] < 0.0:
                a0, b0 = xs[i], xs[i + 1]
                va = vals[i]
                for _ in range(40):
                    m = 0.5 * (a0 + b0)
                    vm = sum(coeff * (m**k) for k, coeff in enumerate(p))
                    if va * vm <= 0.0:
                        b0 = m
                    else:
                        a0 = m
                        va = vm
                roots.append(0.5 * (a0 + b0))
        if vals[-1] == 0.0:
            roots.append(xs[-1])

    roots.sort()
    dedup: list[float] = []
    for r in roots:
        if not dedup or abs(r - dedup[-1]) > 1e-7:
            dedup.append(r)
    return dedup


def _eval_biv_v_poly_float(P: BivZPoly, u_val: float) -> list[float]:
    return [zpoly_eval_float(a, u_val) for a in P]


def _fiber_sorted_v_roots_float(
    barriers: Sequence[BivZPoly],
    u_val: float,
    v_lo: float,
    v_hi: float,
) -> list[float]:
    """Return sorted interior roots in `(v_lo, v_hi)` at `u = u_val`."""
    all_r: list[float] = []
    for P in barriers:
        if len(biv_trim(P)) < 2:
            continue
        vp = _eval_biv_v_poly_float(P, u_val)
        for r in _real_roots_float_on_interval(vp, v_lo, v_hi):
            if v_lo + 1e-7 < r < v_hi - 1e-7:
                all_r.append(r)
    all_r.sort()
    dedup: list[float] = []
    for r in all_r:
        if not dedup or abs(r - dedup[-1]) > 1e-6:
            dedup.append(r)
    return dedup


def _trace_cell_polygon(
    barriers: Sequence[BivZPoly],
    u_lo: float,
    u_hi: float,
    v_lo: float,
    v_hi: float,
    cell_rank: int,
    expected_interior_roots: int,
    n_steps: int = 24,
) -> list[list[float]]:
    """Trace the exact curved boundary polygon of cylindrical cell `cell_rank` across
    `[u_lo, u_hi]` where `expected_interior_roots` is invariant on `(u_lo, u_hi)`."""
    span = u_hi - u_lo
    eps_u = min(1e-5 * span, 1e-4)
    us = [u_lo + eps_u]
    for k in range(1, n_steps):
        us.append(u_lo + span * k / n_steps)
    us.append(u_hi - eps_u)

    bot_pts: list[list[float]] = []
    top_pts: list[list[float]] = []
    for idx, uv in enumerate(us):
        roots = _fiber_sorted_v_roots_float(barriers, uv, v_lo, v_hi)
        if len(roots) != expected_interior_roots:
            # Near endpoint pinch, fallback to clamping
            while len(roots) < expected_interior_roots:
                roots.append(v_hi)
            roots = roots[:expected_interior_roots]
        levels = [v_lo, *roots, v_hi]
        u_draw = u_lo if idx == 0 else (u_hi if idx == len(us) - 1 else uv)
        bot_pts.append([round(u_draw, 6), round(levels[cell_rank], 6)])
        top_pts.append([round(u_draw, 6), round(levels[cell_rank + 1], 6)])

    return bot_pts + list(reversed(top_pts))


def _trace_barrier_curves(
    barriers: Sequence[BivZPoly],
    barrier_meta: Sequence[dict[str, str]],
    fibers: Sequence[dict[str, Any]],
    u_lo: float,
    u_hi: float,
    v_lo: float,
    v_hi: float,
    steps_per_slab: int = 24,
) -> list[dict[str, Any]]:
    """Trace exact polylines for every 2D algebraic barrier curve inside the domain box."""
    curves: list[dict[str, Any]] = []
    for b_idx, P in enumerate(barriers):
        tp = biv_trim(P)
        meta = barrier_meta[b_idx] if b_idx < len(barrier_meta) else {}
        polylines: list[list[list[float]]] = []
        if len(tp) == 1:
            # Vertical line(s) P(u) = 0
            u_roots = _real_roots_float_on_interval([float(c) for c in tp[0]], u_lo, u_hi)
            for ur in u_roots:
                polylines.append([[round(ur, 6), round(v_lo, 6)], [round(ur, 6), round(v_hi, 6)]])
        elif len(tp) >= 2:
            # Trace each continuous root branch inside every fiber slab
            for f in fibers:
                fu0, fu1 = float(f["u_lo"]), float(f["u_hi"])
                span = fu1 - fu0
                eps_u = min(1e-5 * span, 1e-4)
                us = [fu0 + eps_u] + [
                    fu0 + span * k / steps_per_slab for k in range(1, steps_per_slab)
                ] + [fu1 - eps_u]
                # Determine branch count at midpoint
                mid_roots = _real_roots_float_on_interval(
                    _eval_biv_v_poly_float(tp, 0.5 * (fu0 + fu1)), v_lo, v_hi
                )
                n_branches = len(mid_roots)
                if n_branches == 0:
                    continue
                branch_pts: list[list[list[float]]] = [[] for _ in range(n_branches)]
                for idx_u, uv in enumerate(us):
                    rs = _real_roots_float_on_interval(_eval_biv_v_poly_float(tp, uv), v_lo, v_hi)
                    u_draw = fu0 if idx_u == 0 else (fu1 if idx_u == len(us) - 1 else uv)
                    if len(rs) == n_branches:
                        for br in range(n_branches):
                            branch_pts[br].append([round(u_draw, 6), round(rs[br], 6)])
                    elif len(rs) == 1 and n_branches == 2 and idx_u in (0, len(us) - 1):
                        # Discriminant fold endpoint: both branches meet at tangent point!
                        for br in range(2):
                            branch_pts[br].append([round(u_draw, 6), round(rs[0], 6)])
                for pts in branch_pts:
                    if len(pts) >= 2:
                        polylines.append(pts)
        curves.append(
            {
                "barrier_idx": b_idx,
                "label": meta.get("label", f"B{b_idx}"),
                "expr": meta.get("expr", f"B{b_idx}(u, v) = 0"),
                "polylines": polylines,
            }
        )
    return curves


# ============================================================================
# 6. Concrete 2D Parametric CAD Models `(u, v)` (4 Models)
# ============================================================================


def _pred_pocket_2d(u: Fraction, v: Fraction) -> bool:
    return Fraction(0) < v < u and (u + v) < Fraction(20)


def _build_pocket_2d(u: Fraction, v: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    if not _pred_pocket_2d(u, v):
        raise pq.ParameterInvalidError(
            "2D stepped pocket requires 0 < v < u and u + v < 20 (ValidMap2DProofs.lean)",
            p_exact=f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        )
    floor = pq.Solid.make_box(0, 0, 0, 20, 10, 2)
    left_wall = pq.Solid.make_box(0, 0, 2, v, 10, 10)
    mid_step = pq.Solid.make_box(v, 0, 2, u, 10, 6)
    right_wall = pq.Solid.make_box(u + v, 0, 2, 20, 10, 10)
    solid = floor.union(left_wall).union(mid_step).union(right_wall)
    extra = {
        "u_wall_step": pq.fmt_rat(u),
        "v_wall_depth": pq.fmt_rat(v),
        "slot_interval_x": f"[{pq.fmt_rat(u)}, {pq.fmt_rat(u + v)}]",
        "remaining_right_wall": pq.fmt_rat(Fraction(20) - u - v),
    }
    return solid, extra


def _pred_flange_2d(u: Fraction, v: Fraction) -> bool:
    return (u * u + v * v) < Fraction(625) and (u - v) > Fraction(4) and v > Fraction(4)


def _build_flange_2d(u: Fraction, v: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    if not _pred_flange_2d(u, v):
        raise pq.ParameterInvalidError(
            "2D bolt-flange requires u^2 + v^2 < 625, u - v > 4, and v > 4",
            p_exact=f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        )
    disk = pq.Solid.make_cylinder(0, 0, 0, 8, 30)
    bore = pq.Solid.make_cylinder(0, 0, -1, 9, v)
    pts2 = pq.solve_2d([pq.circle_eq(0, 0, r=u), pq.line_eq(1, -1, 0)])
    pts5 = pq.solve_2d([pq.circle_eq(0, 0, r=u), pq.line_eq(-1, 2, 0)])
    if len(pts2) != 2 or len(pts5) != 2:
        raise pq.ParameterInvalidError(
            "Algebraic bolt-circle solver did not yield 4 distinct bolt holes",
            p_exact=f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        )
    holes = [pq.Solid.make_cylinder_at(pt, -1, 9, Fraction(3, 2)) for pt in pts2 + pts5]

    def _union_cut() -> pq.Solid:
        tool = bore
        for h in holes:
            tool = tool.union(h)
        return disk.cut(tool)

    def _seq_cut() -> pq.Solid:
        acc = disk.cut(bore)
        for h in holes:
            acc = acc.cut(h)
        return acc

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
            f"Fail-closed CSG rejected flange_2d at ({pq.fmt_rat(u)}, {pq.fmt_rat(v)}): {last_err}",
            p_exact=f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        )

    extra = {
        "bolt_r": pq.fmt_rat(u),
        "bore_r": pq.fmt_rat(v),
        "u2_plus_v2": pq.fmt_rat(u * u + v * v),
        "wall_clearance_mm": pq.fmt_rat(u - v - Fraction(3, 2)),
        "n_bolt_holes": 4,
    }
    return solid, extra


def _pred_bracket_2d(u: Fraction, v: Fraction) -> bool:
    return (
        Fraction(3) < u < Fraction(37)
        and Fraction(3) < v < Fraction(17)
        and ((u - 26) ** 2 + (v - 10) ** 2) > Fraction(25)
    )


def _build_bracket_2d(u: Fraction, v: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    if not _pred_bracket_2d(u, v):
        raise pq.ParameterInvalidError(
            "2D bracket requires 3 < u < 37, 3 < v < 17, and (u - 26)^2 + (v - 10)^2 > 25",
            p_exact=f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        )
    plate = pq.Solid.make_box(0, 0, 0, 40, 20, 6)
    boss = pq.Solid.make_cylinder(26, 10, -6, 0, 3)
    bore = pq.Solid.make_cylinder(u, v, 2, 7, 2)
    solid = plate.union(boss).cut(bore)
    dist2 = (u - 26) ** 2 + (v - 10) ** 2
    extra = {
        "bore_center": f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        "boss_center": "(26, 10)",
        "boss_dist_sq": pq.fmt_rat(dist2),
        "clearance_margin_sq": pq.fmt_rat(dist2 - Fraction(25)),
    }
    return solid, extra


def _pred_apollonius_2d(u: Fraction, v: Fraction) -> bool:
    return v > Fraction(1) and (u - v) > Fraction(2) and (u * u + v * v) < Fraction(169)


def _build_apollonius_2d(u: Fraction, v: Fraction) -> tuple[pq.Solid, dict[str, Any]]:
    if not _pred_apollonius_2d(u, v):
        raise pq.ParameterInvalidError(
            "2D Apollonius pocket requires v > 1, u - v > 2, and u^2 + v^2 < 169",
            p_exact=f"({pq.fmt_rat(u)}, {pq.fmt_rat(v)})",
        )
    with pq.AlgPool() as pool:
        root, (cx, cy, r) = pool.the_solve(demos_v02.apollonius_sys(require_pos_r=True))
        plate = pq.Solid.make_box(-8, -8, 0, 22, 22, u)
        pin1 = pq.Solid.make_cylinder(0, 0, -4, 1, Fraction(5, 2))
        pin2 = pq.Solid.make_cylinder(12, 0, -4, 1, 1)
        pin3 = pq.Solid.make_cylinder(0, 12, -4, 1, 1)
        pocket = pool.make_cyl_z(cx, cy, r, v, u + 1)
        solid = plate.union(pin1.union(pin2).union(pin3)).cut(pocket)
        extra = {
            "plate_height": pq.fmt_rat(u),
            "pocket_floor_z": pq.fmt_rat(v),
            "pocket_depth": pq.fmt_rat(u - v),
            "u2_plus_v2": pq.fmt_rat(u * u + v * v),
            "rur_certified": root.rur_certified,
            "solve_field_deg": root.field.deg,
            "solve_minpoly": root.field.minpoly_str,
        }
        return solid, extra


# Bivariate polynomials in (Z[u])[v]: P(u, v) = sum_i P[i](u) * v^i
MODELS_2D: dict[str, dict[str, Any]] = {
    "pocket_2d": {
        "id": "pocket_2d",
        "name": "2D Stepped Pocket (wall_t, depth)",
        "category": "validMap2D",
        "description": (
            "Exact 2-parameter stepped pocket matching ValidMap2DProofs.lean:pocket2DParamProg. "
            "Valid region is the open triangle 0 < v < u and u + v < 20 on [0, 20]^2."
        ),
        "u_name": "u",
        "u_label": "Step Offset u (wall_t)",
        "u_unit": "mm",
        "v_name": "v",
        "v_label": "Wall / Slot Width v (depth)",
        "v_unit": "mm",
        "dom_u": [Fraction(0), Fraction(20)],
        "dom_v": [Fraction(0), Fraction(20)],
        "default_u": Fraction(5),
        "default_v": Fraction(2),
        "formula_text": "0 < v < u  /\\  u + v < 20",
        "field_badge": "Q",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Proofs/ValidMap2DProofs.lean:pocket2DParamProg",
        "barriers": [
            [[], [1]],          # v = 0
            [[0, 1], [-1]],     # u - v = 0
            [[20, -1], [-1]],   # 20 - u - v = 0
        ],
        "barrier_meta": [
            {"label": "v = 0", "expr": "v = 0 (zero wall thickness)"},
            {"label": "u - v = 0", "expr": "v = u (collapsed mid-step)"},
            {"label": "u + v = 20", "expr": "u + v = 20 (right wall breach)"},
        ],
        "presets": [
            {"label": "Valid (5, 2)", "u": "5", "v": "2"},
            {"label": "Valid (15, 2)", "u": "15", "v": "2"},
            {"label": "Near Apex (10, 9)", "u": "10", "v": "9"},
            {"label": "Bifurcation (10, 10)", "u": "10", "v": "10"},
            {"label": "Invalid (13, 9)", "u": "13", "v": "9"},
        ],
        "pred": _pred_pocket_2d,
        "builder": _build_pocket_2d,
    },
    "flange_2d": {
        "id": "flange_2d",
        "name": "2D Bolt-Flange (bolt_r, bore_r)",
        "category": "validMap2D",
        "description": (
            "Circular flange R=30 with 4 exact Q(sqrt(2), sqrt(5)) bolt holes at radius u "
            "and central bore radius v. Curved discriminant boundary u^2 + v^2 < 625 "
            "(vertical fold at u=25) intersects u - v = 4 at irrational fiber u = 2 + sqrt(1234)/2."
        ),
        "u_name": "u",
        "u_label": "Bolt-Circle Radius u (bolt_r)",
        "u_unit": "mm",
        "v_name": "v",
        "v_label": "Central Bore Radius v (bore_r)",
        "v_unit": "mm",
        "dom_u": [Fraction(2), Fraction(26)],
        "dom_v": [Fraction(2), Fraction(24)],
        "default_u": Fraction(16),
        "default_v": Fraction(8),
        "formula_text": "u^2 + v^2 < 625  /\\  u - v > 4  /\\  v > 4",
        "field_badge": "Q(sqrt(2), sqrt(5))",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Proofs/ValidMap2DProducerSpike.lean:flange2D",
        "barriers": [
            [[625, 0, -1], [], [-1]],  # 625 - u^2 - v^2 = 0
            [[-4, 1], [-1]],           # u - v - 4 = 0
            [[-4], [1]],               # v - 4 = 0
        ],
        "barrier_meta": [
            {"label": "u^2 + v^2 = 625", "expr": "u^2 + v^2 = 25^2 (curved envelope)"},
            {"label": "u - v = 4", "expr": "u - v = 4 (bolt-to-bore wall clearance)"},
            {"label": "v = 4", "expr": "v = 4 (minimum bore radius)"},
        ],
        "presets": [
            {"label": "Nominal (16, 8)", "u": "16", "v": "8"},
            {"label": "Compact (12, 6)", "u": "12", "v": "6"},
            {"label": "High Stress (22, 10)", "u": "22", "v": "10"},
            {"label": "On Circle (20, 15)", "u": "20", "v": "15"},
            {"label": "Bore Clash (10, 8)", "u": "10", "v": "8"},
        ],
        "pred": _pred_flange_2d,
        "builder": _build_flange_2d,
    },
    "bracket_2d": {
        "id": "bracket_2d",
        "name": "2D Bracket Boss-Island (hole_x, hole_y)",
        "category": "validMap2D",
        "description": (
            "Plate [0,40]x[0,20]x[0,6] with bottom mounting boss at (26,10) r=3 and "
            "movable top blind bore (r=2) at (u, v). Non-simply-connected valid region "
            "with circular exclusion island (u - 26)^2 + (v - 10)^2 > 25 (folds at u=21, 31)."
        ),
        "u_name": "u",
        "u_label": "Bore Center X (u)",
        "u_unit": "mm",
        "v_name": "v",
        "v_label": "Bore Center Y (v)",
        "v_unit": "mm",
        "dom_u": [Fraction(0), Fraction(40)],
        "dom_v": [Fraction(0), Fraction(20)],
        "default_u": Fraction(10),
        "default_v": Fraction(10),
        "formula_text": "3 < u < 37  /\\  3 < v < 17  /\\  (u-26)^2 + (v-10)^2 > 25",
        "field_badge": "Q",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/Demos.lean:bracketParamProg (2D)",
        "barriers": [
            [[-3, 1]],                      # u - 3 = 0
            [[37, -1]],                     # 37 - u = 0
            [[-3], [1]],                    # v - 3 = 0
            [[17], [-1]],                   # 17 - v = 0
            [[751, -52, 1], [-20], [1]],    # (u-26)^2 + (v-10)^2 - 25 = u^2 - 52u + 751 - 20v + v^2
        ],
        "barrier_meta": [
            {"label": "u = 3", "expr": "u = 3 (left plate margin)"},
            {"label": "u = 37", "expr": "u = 37 (right plate margin)"},
            {"label": "v = 3", "expr": "v = 3 (bottom plate margin)"},
            {"label": "v = 17", "expr": "v = 17 (top plate margin)"},
            {"label": "(u-26)^2+(v-10)^2=25", "expr": "(u-26)^2 + (v-10)^2 = 5^2 (boss exclusion)"},
        ],
        "presets": [
            {"label": "Left Bay (10, 10)", "u": "10", "v": "10"},
            {"label": "Below Boss (26, 4)", "u": "26", "v": "4"},
            {"label": "Above Boss (26, 16)", "u": "26", "v": "16"},
            {"label": "Right Bay (34, 10)", "u": "34", "v": "10"},
            {"label": "Boss Hit (26, 10)", "u": "26", "v": "10"},
        ],
        "pred": _pred_bracket_2d,
        "builder": _build_bracket_2d,
    },
    "apollonius_2d": {
        "id": "apollonius_2d",
        "name": "2D Apollonius Pocket (plate_h, floor_z)",
        "category": "validMap2D",
        "description": (
            "Live FLINT RUR-certified 3-circle Apollonius pocket in Q(sqrt(2)) parameterized "
            "by plate height u and floor thickness v under curved envelope u^2 + v^2 < 169, "
            "depth u - v > 2, and floor v > 1."
        ),
        "u_name": "u",
        "u_label": "Plate Height u (plate_h)",
        "u_unit": "mm",
        "v_name": "v",
        "v_label": "Pocket Floor Thickness v (floor_z)",
        "v_unit": "mm",
        "dom_u": [Fraction(2), Fraction(14)],
        "dom_v": [Fraction(0), Fraction(12)],
        "default_u": Fraction(9),
        "default_v": Fraction(4),
        "formula_text": "v > 1  /\\  u - v > 2  /\\  u^2 + v^2 < 169",
        "field_badge": "Q(sqrt(2)) [RUR]",
        "lean_ref": "LeanQbe/T/Examples/BRep/Query/Ref/DemosV02.lean:apolloniusPocketDemo (2D)",
        "barriers": [
            [[-1], [1]],                # v - 1 = 0
            [[-2, 1], [-1]],            # u - v - 2 = 0
            [[169, 0, -1], [], [-1]],   # 169 - u^2 - v^2 = 0
        ],
        "barrier_meta": [
            {"label": "v = 1", "expr": "v = 1 (minimum floor thickness)"},
            {"label": "u - v = 2", "expr": "u - v = 2 (minimum pocket depth)"},
            {"label": "u^2 + v^2 = 169", "expr": "u^2 + v^2 = 13^2 (curved mass bound)"},
        ],
        "presets": [
            {"label": "Nominal (9, 4)", "u": "9", "v": "4"},
            {"label": "Compact (6, 2)", "u": "6", "v": "2"},
            {"label": "Deep (11, 3)", "u": "11", "v": "3"},
            {"label": "Pythagorean Edge (12, 5)", "u": "12", "v": "5"},
            {"label": "Breakthrough (8, 1/2)", "u": "8", "v": "1/2"},
        ],
        "pred": _pred_apollonius_2d,
        "builder": _build_apollonius_2d,
    },
}


def list_models_2d() -> list[dict[str, Any]]:
    """Return JSON-safe metadata descriptors for all registered 2D parametric models."""
    out: list[dict[str, Any]] = []
    for m in MODELS_2D.values():
        out.append(
            {
                "id": m["id"],
                "name": m["name"],
                "category": m["category"],
                "description": m["description"],
                "u_name": m["u_name"],
                "u_label": m["u_label"],
                "u_unit": m["u_unit"],
                "v_name": m["v_name"],
                "v_label": m["v_label"],
                "v_unit": m["v_unit"],
                "dom_u": [float(m["dom_u"][0]), float(m["dom_u"][1])],
                "dom_v": [float(m["dom_v"][0]), float(m["dom_v"][1])],
                "dom_u_exact": [pq.fmt_rat(m["dom_u"][0]), pq.fmt_rat(m["dom_u"][1])],
                "dom_v_exact": [pq.fmt_rat(m["dom_v"][0]), pq.fmt_rat(m["dom_v"][1])],
                "default_u": float(m["default_u"]),
                "default_v": float(m["default_v"]),
                "default_u_exact": pq.fmt_rat(m["default_u"]),
                "default_v_exact": pq.fmt_rat(m["default_v"]),
                "formula_text": m["formula_text"],
                "field_badge": m["field_badge"],
                "lean_ref": m["lean_ref"],
                "presets": copy.deepcopy(m["presets"]),
            }
        )
    return out


def is_model_2d(model_id: str) -> bool:
    return model_id in MODELS_2D


def build_model_2d(
    model_id: str,
    u: float | str | Fraction | None = None,
    v: float | str | Fraction | None = None,
) -> tuple[pq.Solid, dict[str, Any]]:
    """Build the certified exact 3D B-Rep solid for 2D model `model_id` at `(u, v)`."""
    if model_id not in MODELS_2D:
        raise KeyError(f"Unknown 2D model_id: {model_id!r}")
    spec = MODELS_2D[model_id]
    raw_u = spec["default_u"] if u is None else u
    raw_v = spec["default_v"] if v is None else v
    try:
        ur = pq.as_rat(raw_u)
        vr = pq.as_rat(raw_v)
    except (ValueError, TypeError, ZeroDivisionError, OverflowError) as exc:
        raise pq.ParameterInvalidError(
            f"Could not parse 2D parameters (u, v): {exc}",
            p_exact=f"({raw_u}, {raw_v})",
        ) from exc

    u_exact = pq.fmt_rat(ur)
    v_exact = pq.fmt_rat(vr)
    try:
        solid, extra = spec["builder"](ur, vr)
    except pq.ParameterInvalidError:
        raise
    except (pq.BooleanError, ValueError, OverflowError) as exc:
        raise pq.ParameterInvalidError(str(exc), p_exact=f"({u_exact}, {v_exact})") from exc

    st = solid.stats()
    minpoly_s = pq.shell_minpoly_str(solid)
    meta: dict[str, Any] = {
        "model_id": model_id,
        "category": "validMap2D",
        "u_float": float(ur),
        "v_float": float(vr),
        "u_exact": u_exact,
        "v_exact": v_exact,
        "p_float": float(ur),
        "p_exact": f"({u_exact}, {v_exact})",
        "valid": True,
        "reason": "OK",
        "field_badge": str(spec["field_badge"]),
        "field_degree": st.field.degree,
        "minpoly": minpoly_s,
        "extra_invariants": extra,
    }
    if "rur_certified" in extra:
        meta["rur_certified"] = bool(extra["rur_certified"])
        meta["d5_splitting"] = True
    return solid, meta


# ============================================================================
# 7. Exact 2D CAD Producer + Live Kernel-Verified x86-64 Certification
# ============================================================================


def run_negative_tamper_tests(
    cert_lib: VerifiedVm2dCertLib,
    fibers_rec: Sequence[Vm2dFiberRec],
    cells_rec: Sequence[Vm2dCellRec],
    dom_u_lo: int,
    dom_u_hi: int,
    dom_v_lo: int,
    dom_v_hi: int,
) -> dict[str, Any]:
    """Run adversarial tamper mutations against the LIVE verified x86-64
    `NativeValidMap2DCert` checkers and assert EVERY tampered certificate returns `0ULL`."""
    results: list[dict[str, Any]] = []

    def _clone_fibers() -> list[Vm2dFiberRec]:
        return [copy.copy(f) for f in fibers_rec]

    def _clone_cells() -> list[Vm2dCellRec]:
        return [copy.copy(c) for c in cells_rec]

    # 1. Overlap in v between adjacent cells in same fiber (if any fiber has >= 2 cells)
    for idx in range(len(cells_rec) - 1):
        if cells_rec[idx].fiber_idx == cells_rec[idx + 1].fiber_idx:
            cs = _clone_cells()
            cs[idx + 1].v_lo = cs[idx].v_hi - 1
            rc = cert_lib.check_cover_all(fibers_rec, cs, dom_v_lo, dom_v_hi)
            results.append(
                {
                    "name": "overlap_v_cells",
                    "symbol": "bq_check_vm2d_cover_all",
                    "rc": rc,
                    "rejected": rc == 0,
                }
            )
            # 2. Gap in v between adjacent cells in same fiber
            cs2 = _clone_cells()
            cs2[idx + 1].v_lo = cs2[idx].v_hi + 1
            rc2 = cert_lib.check_cover_all(fibers_rec, cs2, dom_v_lo, dom_v_hi)
            results.append(
                {
                    "name": "gap_v_cells",
                    "symbol": "bq_check_vm2d_cover_all",
                    "rc": rc2,
                    "rejected": rc2 == 0,
                }
            )
            break

    # 3. Gap in u between adjacent fibers (if >= 2 fibers)
    if len(fibers_rec) >= 2:
        fs = _clone_fibers()
        fs[1].u_lo = fs[0].u_hi + 1
        rc = cert_lib.check_fiber_partition(fs, dom_u_lo, dom_u_hi)
        results.append(
            {
                "name": "gap_u_fibers",
                "symbol": "bq_check_vm2d_fiber_partition",
                "rc": rc,
                "rejected": rc == 0,
            }
        )

        # 4. Overlap in u between adjacent fibers
        fs2 = _clone_fibers()
        fs2[1].u_lo = fs2[0].u_hi - 1
        rc2 = cert_lib.check_fiber_partition(fs2, dom_u_lo, dom_u_hi)
        results.append(
            {
                "name": "overlap_u_fibers",
                "symbol": "bq_check_vm2d_fiber_partition",
                "rc": rc2,
                "rejected": rc2 == 0,
            }
        )

    # 5. Sample point sitting on cell boundary
    c_bad = copy.copy(cells_rec[0])
    c_bad.v_sample = c_bad.v_hi
    rc_b = cert_lib.check_cell_bounds(c_bad)
    results.append(
        {
            "name": "sample_on_boundary",
            "symbol": "bq_check_vm2d_cell_bounds",
            "rc": rc_b,
            "rejected": rc_b == 0,
        }
    )

    # 6. Status / sample_valid mismatch (forged validity bit)
    c_forg = copy.copy(cells_rec[0])
    c_forg.status = 1 - c_forg.sample_valid
    rc_f = cert_lib.check_cell_bounds(c_forg)
    results.append(
        {
            "name": "status_sample_mismatch",
            "symbol": "bq_check_vm2d_cell_bounds",
            "rc": rc_f,
            "rejected": rc_f == 0,
        }
    )

    # 7. Missing barrier non-vanishing witness
    c_nob = copy.copy(cells_rec[0])
    c_nob.barriers_nonzero = 0
    rc_nb = cert_lib.check_cell_bounds(c_nob)
    results.append(
        {
            "name": "barrier_witness_zero",
            "symbol": "bq_check_vm2d_cell_bounds",
            "rc": rc_nb,
            "rejected": rc_nb == 0,
        }
    )

    # 8. Missing projection non-vanishing witness on fiber
    fs_nop = _clone_fibers()
    fs_nop[0].proj_nonzero = 0
    rc_np = cert_lib.check_fiber_partition(fs_nop, dom_u_lo, dom_u_hi)
    results.append(
        {
            "name": "proj_witness_zero",
            "symbol": "bq_check_vm2d_fiber_partition",
            "rc": rc_np,
            "rejected": rc_np == 0,
        }
    )

    all_rejected = all(r["rejected"] for r in results)
    if not all_rejected:
        raise RuntimeError(f"Verified x86-64 tamper check failed to reject: {results}")
    return {
        "all_rejected": all_rejected,
        "passed": sum(1 for r in results if r["rejected"]),
        "total": len(results),
        "cases": results,
    }


def produce_valid_map_2d(
    model_id: str,
    *,
    run_tamper_tests: bool = True,
) -> dict[str, Any]:
    """Compute the exact cylindrical algebraic 2D decomposition for `model_id` and
    certify EVERY fiber & cell LIVE via the kernel-verified SysV x86-64
    `NativeValidMap2DCert` machine-code image."""
    if model_id not in MODELS_2D:
        raise KeyError(f"Unknown 2D model_id: {model_id!r}")

    t0 = time.perf_counter()
    spec = MODELS_2D[model_id]
    barriers: list[BivZPoly] = spec["barriers"]
    barrier_meta: list[dict[str, str]] = spec["barrier_meta"]
    dom_u_lo, dom_u_hi = spec["dom_u"]
    dom_v_lo, dom_v_hi = spec["dom_v"]
    pred: Callable[[Fraction, Fraction], bool] = spec["pred"]

    # Step 1: Exact Collins/McCallum projection onto u + domain-box boundary slices
    proj_pairs = biv_proj_factors(barriers, dom_v_lo, dom_v_hi)
    proj_polys = [p for p, _ in proj_pairs]

    # Step 2: Isolate all critical u-roots in (dom_u_lo, dom_u_hi) via FLINT QqbarCert
    crit_u_raw = _isolate_1d_roots_in_open(proj_polys, dom_u_lo, dom_u_hi)

    u_boundary_coords: list[ExactCoord] = [
        ExactCoord(
            lo=dom_u_lo,
            hi=dom_u_lo,
            approx=float(dom_u_lo),
            is_rational=True,
            exact_str=pq.fmt_rat(dom_u_lo),
        )
    ]
    critical_u_info: list[dict[str, Any]] = []
    for rb, mpoly in crit_u_raw:
        exact_lbl, is_quad, mp_str = _format_root_symbolic(rb, proj_polys)
        reasons: list[str] = []
        for idx, (_, r_txt) in enumerate(proj_pairs):
            if rb.factor_mask & (1 << idx):
                reasons.append(r_txt)
        u_boundary_coords.append(
            ExactCoord(
                lo=rb.lo,
                hi=rb.hi,
                approx=rb.approx,
                is_rational=rb.is_rational,
                exact_str=exact_lbl,
                poly=mpoly,
            )
        )
        critical_u_info.append(
            {
                "value": rb.approx,
                "exact": exact_lbl,
                "lo_bracket": pq.fmt_rat(rb.lo),
                "hi_bracket": pq.fmt_rat(rb.hi),
                "is_rational": rb.is_rational,
                "is_quad": is_quad,
                "minpoly": mp_str,
                "reason": "; ".join(reasons) if reasons else "Critical u-fiber",
            }
        )
    u_boundary_coords.append(
        ExactCoord(
            lo=dom_u_hi,
            hi=dom_u_hi,
            approx=float(dom_u_hi),
            is_rational=True,
            exact_str=pq.fmt_rat(dom_u_hi),
        )
    )

    # Step 3: Build vertical u-slabs & decompose each fiber's v-slice via FLINT
    n_fibers = len(u_boundary_coords) - 1
    raw_fibers: list[dict[str, Any]] = []
    all_v_coords: list[ExactCoord] = [
        ExactCoord(
            lo=dom_v_lo,
            hi=dom_v_lo,
            approx=float(dom_v_lo),
            is_rational=True,
            exact_str=pq.fmt_rat(dom_v_lo),
        ),
        ExactCoord(
            lo=dom_v_hi,
            hi=dom_v_hi,
            approx=float(dom_v_hi),
            is_rational=True,
            exact_str=pq.fmt_rat(dom_v_hi),
        ),
    ]

    for f_idx in range(n_fibers):
        u_left = u_boundary_coords[f_idx]
        u_right = u_boundary_coords[f_idx + 1]
        # Exact rational sample strictly inside (u_left.hi, u_right.lo)
        while u_left.hi >= u_right.lo:
            u_left.refine_once()
            u_right.refine_once()
        u_samp = simplest_rational_in_open(u_left.hi, u_right.lo)
        # Verify projection polynomials all nonzero at u_samp
        proj_nz = all(zpoly_eval_rat(fp, u_samp) != 0 for fp in proj_polys)
        if not proj_nz:
            raise RuntimeError(
                f"Projection barrier vanished at sample u={u_samp} for {model_id}"
            )

        # Evaluate each 2D barrier at u = u_samp -> primitive Z[v] slice polynomials
        v_slice_polys: list[FmpzPoly] = []
        for P in barriers:
            vp = biv_eval_at_u_rat(P, u_samp)
            if len(vp) >= 2:
                v_slice_polys.append(vp)

        # Isolate all v-roots strictly inside (dom_v_lo, dom_v_hi) via FLINT QqbarCert
        v_roots_raw = _isolate_1d_roots_in_open(v_slice_polys, dom_v_lo, dom_v_hi)
        v_bounds: list[ExactCoord] = [
            ExactCoord(
                lo=dom_v_lo,
                hi=dom_v_lo,
                approx=float(dom_v_lo),
                is_rational=True,
                exact_str=pq.fmt_rat(dom_v_lo),
            )
        ]
        for vrb, vpoly in v_roots_raw:
            vlbl, _, _ = _format_root_symbolic(vrb, v_slice_polys)
            vc = ExactCoord(
                lo=vrb.lo,
                hi=vrb.hi,
                approx=vrb.approx,
                is_rational=vrb.is_rational,
                exact_str=vlbl,
                poly=vpoly,
            )
            v_bounds.append(vc)
            all_v_coords.append(vc)
        v_bounds.append(
            ExactCoord(
                lo=dom_v_hi,
                hi=dom_v_hi,
                approx=float(dom_v_hi),
                is_rational=True,
                exact_str=pq.fmt_rat(dom_v_hi),
            )
        )

        # Build cells in this fiber
        fiber_cells: list[dict[str, Any]] = []
        n_v_roots = len(v_roots_raw)
        for c_rank in range(len(v_bounds) - 1):
            v_bot = v_bounds[c_rank]
            v_top = v_bounds[c_rank + 1]
            while v_bot.hi >= v_top.lo:
                v_bot.refine_once()
                v_top.refine_once()
            v_samp = simplest_rational_in_open(v_bot.hi, v_top.lo)
            vs_coord = ExactCoord(
                lo=v_samp,
                hi=v_samp,
                approx=float(v_samp),
                is_rational=True,
                exact_str=pq.fmt_rat(v_samp),
            )
            all_v_coords.append(vs_coord)

            # Exact barrier non-vanishing check at sample (u_samp, v_samp)
            bar_nz = all(biv_eval_rat(P, u_samp, v_samp) != 0 for P in barriers)
            if not bar_nz:
                raise RuntimeError(
                    f"2D barrier vanished at sample ({u_samp}, {v_samp}) for {model_id}"
                )
            is_valid = bool(pred(u_samp, v_samp))

            poly_pts = _trace_cell_polygon(
                barriers,
                u_left.approx,
                u_right.approx,
                float(dom_v_lo),
                float(dom_v_hi),
                c_rank,
                n_v_roots,
            )

            fiber_cells.append(
                {
                    "fiber_idx": f_idx,
                    "cell_rank": c_rank,
                    "v_bot_coord": v_bot,
                    "v_top_coord": v_top,
                    "v_samp_coord": vs_coord,
                    "u_sample_rat": u_samp,
                    "v_sample_rat": v_samp,
                    "valid": is_valid,
                    "status": 1 if is_valid else 0,
                    "sample_valid": 1 if is_valid else 0,
                    "barriers_nonzero": 1 if bar_nz else 0,
                    "polygon": poly_pts,
                }
            )

        raw_fibers.append(
            {
                "fiber_idx": f_idx,
                "u_left": u_left,
                "u_right": u_right,
                "u_sample_rat": u_samp,
                "proj_nonzero": 1 if proj_nz else 0,
                "cells": fiber_cells,
            }
        )

    # Step 4: Encode discrete monotone uint32 order-keys for `NativeValidMap2DCert`
    # U-keys: 0 = u_0, 1 = u_samp_0, 2 = u_1, 3 = u_samp_1, ..., 2*n_fibers = u_n
    dom_u_lo_key = 0
    dom_u_hi_key = 2 * n_fibers

    # Global strictly monotone V-key table covering all fiber v-boundaries & v-samples
    v_key_table = _build_global_monotone_key_table(all_v_coords)
    dom_v_lo_key = _lookup_key(
        v_key_table,
        ExactCoord(dom_v_lo, dom_v_lo, float(dom_v_lo), True, pq.fmt_rat(dom_v_lo)),
    )
    dom_v_hi_key = _lookup_key(
        v_key_table,
        ExactCoord(dom_v_hi, dom_v_hi, float(dom_v_hi), True, pq.fmt_rat(dom_v_hi)),
    )

    fibers_rec: list[Vm2dFiberRec] = []
    cells_rec: list[Vm2dCellRec] = []
    fibers_json: list[dict[str, Any]] = []
    cells_json: list[dict[str, Any]] = []

    for rf in raw_fibers:
        f_idx = rf["fiber_idx"]
        fu_lo_k = 2 * f_idx
        fu_s_k = 2 * f_idx + 1
        fu_hi_k = 2 * f_idx + 2
        fibers_rec.append(
            Vm2dFiberRec(
                u_lo=fu_lo_k,
                u_hi=fu_hi_k,
                u_sample=fu_s_k,
                proj_nonzero=rf["proj_nonzero"],
                pad0=0,
                pad1=0,
                pad2=0,
                pad3=0,
            )
        )
        cell_ids: list[int] = []
        for rc in rf["cells"]:
            cid = len(cells_rec)
            cell_ids.append(cid)
            cv_lo_k = _lookup_key(v_key_table, rc["v_bot_coord"])
            cv_s_k = _lookup_key(v_key_table, rc["v_samp_coord"])
            cv_hi_k = _lookup_key(v_key_table, rc["v_top_coord"])
            cells_rec.append(
                Vm2dCellRec(
                    u_lo=fu_lo_k,
                    u_hi=fu_hi_k,
                    v_lo=cv_lo_k,
                    v_hi=cv_hi_k,
                    u_sample=fu_s_k,
                    v_sample=cv_s_k,
                    fiber_idx=f_idx,
                    status=rc["status"],
                    sample_valid=rc["sample_valid"],
                    barriers_nonzero=rc["barriers_nonzero"],
                    pad0=0,
                    pad1=0,
                )
            )
            cells_json.append(
                {
                    "id": cid,
                    "fiber_idx": f_idx,
                    "cell_rank": rc["cell_rank"],
                    "u_lo": rf["u_left"].approx,
                    "u_hi": rf["u_right"].approx,
                    "u_lo_exact": rf["u_left"].exact_str,
                    "u_hi_exact": rf["u_right"].exact_str,
                    "v_lo": rc["v_bot_coord"].approx,
                    "v_hi": rc["v_top_coord"].approx,
                    "v_lo_exact": rc["v_bot_coord"].exact_str,
                    "v_hi_exact": rc["v_top_coord"].exact_str,
                    "u_sample": float(rc["u_sample_rat"]),
                    "v_sample": float(rc["v_sample_rat"]),
                    "u_sample_exact": pq.fmt_rat(rc["u_sample_rat"]),
                    "v_sample_exact": pq.fmt_rat(rc["v_sample_rat"]),
                    "u_lo_key": fu_lo_k,
                    "u_hi_key": fu_hi_k,
                    "u_sample_key": fu_s_k,
                    "v_lo_key": cv_lo_k,
                    "v_hi_key": cv_hi_k,
                    "v_sample_key": cv_s_k,
                    "valid": rc["valid"],
                    "status": rc["status"],
                    "sample_valid": rc["sample_valid"],
                    "barriers_nonzero": rc["barriers_nonzero"],
                    "polygon": rc["polygon"],
                }
            )

        fibers_json.append(
            {
                "fiber_idx": f_idx,
                "u_lo": rf["u_left"].approx,
                "u_hi": rf["u_right"].approx,
                "u_lo_exact": rf["u_left"].exact_str,
                "u_hi_exact": rf["u_right"].exact_str,
                "u_sample": float(rf["u_sample_rat"]),
                "u_sample_exact": pq.fmt_rat(rf["u_sample_rat"]),
                "u_lo_key": fu_lo_k,
                "u_hi_key": fu_hi_k,
                "u_sample_key": fu_s_k,
                "proj_nonzero": rf["proj_nonzero"],
                "cell_indices": cell_ids,
            }
        )

    # Step 5: LIVE HARDWARE CERTIFICATION via kernel-verified SysV x86-64 machine code!
    cert_lib = get_verified_cert_lib()
    t_cert0 = time.perf_counter()
    cell_bounds_rcs: list[int] = []
    for idx, crec in enumerate(cells_rec):
        rc_c = cert_lib.check_cell_bounds(crec)
        cell_bounds_rcs.append(rc_c)
        cells_json[idx]["x64_cell_bounds_rc"] = rc_c
        if rc_c != 1:
            raise RuntimeError(
                f"LIVE x86-64 bq_check_vm2d_cell_bounds REJECTED cell {idx} of {model_id} (rc={rc_c})"
            )

    fiber_part_rc = cert_lib.check_fiber_partition(fibers_rec, dom_u_lo_key, dom_u_hi_key)
    if fiber_part_rc != 1:
        raise RuntimeError(
            f"LIVE x86-64 bq_check_vm2d_fiber_partition REJECTED {model_id} (rc={fiber_part_rc})"
        )

    cover_all_rc = cert_lib.check_cover_all(
        fibers_rec, cells_rec, dom_v_lo_key, dom_v_hi_key
    )
    if cover_all_rc != 1:
        raise RuntimeError(
            f"LIVE x86-64 bq_check_vm2d_cover_all REJECTED {model_id} (rc={cover_all_rc})"
        )
    cert_us = round((time.perf_counter() - t_cert0) * 1e6, 2)

    tamper_report: dict[str, Any] | None = None
    if run_tamper_tests:
        tamper_report = run_negative_tamper_tests(
            cert_lib,
            fibers_rec,
            cells_rec,
            dom_u_lo_key,
            dom_u_hi_key,
            dom_v_lo_key,
            dom_v_hi_key,
        )

    curves = _trace_barrier_curves(
        barriers,
        barrier_meta,
        fibers_json,
        float(dom_u_lo),
        float(dom_u_hi),
        float(dom_v_lo),
        float(dom_v_hi),
    )

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    n_valid_cells = sum(1 for c in cells_json if c["valid"])
    n_invalid_cells = len(cells_json) - n_valid_cells

    model_meta = next(m for m in list_models_2d() if m["id"] == model_id)
    return {
        "model_id": model_id,
        "model": model_meta,
        "produce_ms": elapsed_ms,
        "dom_u": [float(dom_u_lo), float(dom_u_hi)],
        "dom_v": [float(dom_v_lo), float(dom_v_hi)],
        "dom_u_exact": [pq.fmt_rat(dom_u_lo), pq.fmt_rat(dom_u_hi)],
        "dom_v_exact": [pq.fmt_rat(dom_v_lo), pq.fmt_rat(dom_v_hi)],
        "dom_u_keys": [dom_u_lo_key, dom_u_hi_key],
        "dom_v_keys": [dom_v_lo_key, dom_v_hi_key],
        "n_fibers": n_fibers,
        "n_cells": len(cells_json),
        "n_valid_cells": n_valid_cells,
        "n_invalid_cells": n_invalid_cells,
        "proj_factors": [
            {"poly": p, "formatted": _fmt_univariate_poly(p, "u"), "reason": r}
            for p, r in proj_pairs
        ],
        "critical_u": critical_u_info,
        "fibers": fibers_json,
        "cells": cells_json,
        "curves": curves,
        "x64_cert": {
            "verified": True,
            "theorem": VM2D_CERT_THEOREM,
            "text_bytes": VM2D_CERT_TEXT_BYTES,
            "so_path": str(cert_lib.so_path),
            "cell_bounds_ok": all(rc == 1 for rc in cell_bounds_rcs),
            "cell_bounds_passed": len(cell_bounds_rcs),
            "fiber_partition_ok": fiber_part_rc == 1,
            "cover_all_ok": cover_all_rc == 1,
            "cert_us": cert_us,
            "tamper_tests": tamper_report,
            "live_call_stats": cert_lib.call_stats(),
        },
    }


def main() -> int:
    import json

    summary = {}
    for mid in MODELS_2D:
        res = produce_valid_map_2d(mid, run_tamper_tests=True)
        xc = res["x64_cert"]
        print(
            f"[PASS] {mid:14s} | fibers={res['n_fibers']:2d} cells={res['n_cells']:2d} "
            f"(valid={res['n_valid_cells']:2d}, invalid={res['n_invalid_cells']:2d}) | "
            f"x64_cert=OK ({xc['cert_us']:.1f} us, {xc['text_bytes']} B) | "
            f"tamper={xc['tamper_tests']['passed']}/{xc['tamper_tests']['total']} rejected | "
            f"crit_u={[c['exact'] for c in res['critical_u']]}"
        )
        summary[mid] = {
            "n_fibers": res["n_fibers"],
            "n_cells": res["n_cells"],
            "n_valid_cells": res["n_valid_cells"],
            "n_invalid_cells": res["n_invalid_cells"],
            "critical_u": [c["exact"] for c in res["critical_u"]],
            "produce_ms": res["produce_ms"],
            "cert_us": xc["cert_us"],
        }
    print("Live x86-64 stats:", json.dumps(get_verified_cert_lib().call_stats()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
