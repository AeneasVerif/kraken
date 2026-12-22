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
"""Tier-3 Transcendental & Algebraic `the_solve_near` backed LIVE by kernel-verified
SysV x86-64 `NativeSlvs1Krawczyk` & `NativeSlvs2Krawczyk` machine code.

Provides:
  * Direct FFI wrappers (`slvs2_expected_bytes`, `slvs2_scratch_bytes`,
    `slvs2_check_krawczyk`, `slvs2_ball_sin_cos`, `slvs2_ball_asin`,
    `slvs2_ball_acos`) executing `leanqbe_slvs2_*` live on silicon with strict
    unsigned bounds checks (`_require_uint_range`).
  * Immutable flat-DAG expression builder (`DagExpr`, `DagSystem`, `dag_var`,
    `dag_const`, `dag_sq`, `dag_sqrt`, `dag_sin`, `dag_cos`, `dag_asin`,
    `dag_acos`, `poly_expr_to_dag`).
  * Local branch selector & posterior Krawczyk certifier (`the_solve_near`,
    `NearSolveRoot`, `KrawczykCertError`, `slvs_check_krawczyk`) proving local
    existence, uniqueness, and nonsingularity in `[y* +/- box_rad]` fail-closed.
"""

from __future__ import annotations

import ctypes
import math
import struct
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence, Union

try:
    from . import pybrep_query as pq
    from . import solve_v02 as sv2
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]
    import solve_v02 as sv2  # type: ignore[no-redef]

NumberLike = pq.NumberLike

SLVS1_MAGIC = 0x3153564C
SLVS1_VERSION = 1
SLVS2_MAGIC = 0x3253564C
SLVS2_VERSION = 2

SLVS1_OK_KRAWCZYK = 1
SLVS1_OK_RESIDUAL = 2
SLVS1_ERR_BAD_WIRE = 3
SLVS1_ERR_RESIDUAL = 4
SLVS1_ERR_RANK = 5
SLVS1_ERR_KRAWCZYK = 6
SLVS1_ERR_DOMAIN = 7
SLVS1_ERR_SCRATCH = 8

SLVS1_FLAG_RESIDUAL_ONLY = 1
SLVS1_FLAG_CHECK_BOX_GDT = 2

SLVS_OP_CONST = 0
SLVS_OP_PARAM = 1
SLVS_OP_ADD = 2
SLVS_OP_SUB = 3
SLVS_OP_MUL = 4
SLVS_OP_DIV = 5
SLVS_OP_NEG = 6
SLVS_OP_SQRT = 7
SLVS_OP_SQUARE = 8
SLVS_OP_SIN = 9
SLVS_OP_COS = 10
SLVS_OP_ASIN = 11
SLVS_OP_ACOS = 12

_SLVS_STATUS_NAMES: dict[int, str] = {
    SLVS1_OK_KRAWCZYK: "SLVS1_OK_KRAWCZYK",
    SLVS1_OK_RESIDUAL: "SLVS1_OK_RESIDUAL",
    SLVS1_ERR_BAD_WIRE: "SLVS1_ERR_BAD_WIRE",
    SLVS1_ERR_RESIDUAL: "SLVS1_ERR_RESIDUAL",
    SLVS1_ERR_RANK: "SLVS1_ERR_RANK",
    SLVS1_ERR_KRAWCZYK: "SLVS1_ERR_KRAWCZYK",
    SLVS1_ERR_DOMAIN: "SLVS1_ERR_DOMAIN",
    SLVS1_ERR_SCRATCH: "SLVS1_ERR_SCRATCH",
}

_U64_MAX = (1 << 64) - 1
_MAX_SCRATCH_BYTES = 64 * 1024 * 1024


# ============================================================================
# 1. Direct Live Verified x86-64 `NativeSlvs2Krawczyk` FFI Wrappers
# ============================================================================


def _slvs2_lib_and_prefix() -> tuple[ctypes.CDLL, str]:
    if pq.is_strict_verified_only():
        return pq._sb.get_strict_lib(), "pybs_"
    return pq._get_lib(), "pyb_"


def slvs2_expected_bytes(
    flags: int, n_vars: int, m_eqs: int, n_nodes: int, n_consts: int, n_guards: int
) -> int:
    """Invoke kernel-verified x86-64 `leanqbe_slvs2_expected_bytes` live on silicon."""
    lib, pfx = _slvs2_lib_and_prefix()
    fn = getattr(lib, f"{pfx}slvs2_expected_bytes")
    return int(
        fn(
            pq._require_uint_range(flags, "flags", _U64_MAX),
            pq._require_uint_range(n_vars, "n_vars", _U64_MAX),
            pq._require_uint_range(m_eqs, "m_eqs", _U64_MAX),
            pq._require_uint_range(n_nodes, "n_nodes", _U64_MAX),
            pq._require_uint_range(n_consts, "n_consts", _U64_MAX),
            pq._require_uint_range(n_guards, "n_guards", _U64_MAX),
        )
    )


def slvs2_scratch_bytes(flags: int, n_vars: int, m_eqs: int, n_nodes: int) -> int:
    """Invoke kernel-verified x86-64 `leanqbe_slvs2_scratch_bytes` live on silicon."""
    lib, pfx = _slvs2_lib_and_prefix()
    fn = getattr(lib, f"{pfx}slvs2_scratch_bytes")
    return int(
        fn(
            pq._require_uint_range(flags, "flags", _U64_MAX),
            pq._require_uint_range(n_vars, "n_vars", _U64_MAX),
            pq._require_uint_range(m_eqs, "m_eqs", _U64_MAX),
            pq._require_uint_range(n_nodes, "n_nodes", _U64_MAX),
        )
    )


def slvs2_check_krawczyk(
    in_bytes: bytes, scr_len: int | None = None, out_len: int = 48
) -> tuple[int, bytes]:
    """Invoke kernel-verified x86-64 `leanqbe_slvs2_check_krawczyk_iv64` live on silicon."""
    if not isinstance(in_bytes, (bytes, bytearray)):
        raise ValueError(f"in_bytes must be bytes or bytearray, got {type(in_bytes).__name__}")
    raw = bytes(in_bytes)
    if scr_len is None:
        if len(raw) >= 32:
            _, _, fl, nv, me, nn = struct.unpack_from("<6I", raw, 0)
            scr_n = slvs2_scratch_bytes(fl, nv, me, nn)
            if scr_n > _MAX_SCRATCH_BYTES:
                raise ValueError(f"Computed SLVS2 scratch size exceeds safety limit: {scr_n}")
        else:
            scr_n = 256
    else:
        scr_n = pq._require_uint_range(scr_len, "scr_len", _MAX_SCRATCH_BYTES)
    out_n = pq._require_uint_range(out_len, "out_len", _MAX_SCRATCH_BYTES)
    lib, pfx = _slvs2_lib_and_prefix()
    fn = getattr(lib, f"{pfx}slvs2_check_krawczyk_iv64")
    in_buf = (ctypes.c_uint8 * max(1, len(raw))).from_buffer_copy(raw if raw else b"\x00")
    scr_buf = (ctypes.c_uint8 * max(1, scr_n))()
    out_buf = (ctypes.c_uint8 * max(1, out_n))()
    rc = int(fn(in_buf, len(raw), scr_buf, scr_n, out_buf, out_n))
    return rc, bytes(out_buf[:out_n])


def _fb64_from_float(x: float, rad: int = 0) -> pq._PybFb64:
    if isinstance(x, bool) or not isinstance(x, (int, float)):
        raise ValueError(f"Expected numeric value for BrepFb64, got {type(x).__name__}")
    fx = float(x)
    if not math.isfinite(fx):
        raise ValueError(f"Non-finite BrepFb64 value: {x!r}")
    r = pq._require_uint_range(rad, "rad_m", 0x3FFFFFFF)
    if fx == 0.0:
        return pq._PybFb64(0, r, 0)
    m, e = math.frexp(fx)
    scaled = int(round(m * (1 << 59)))
    return pq._PybFb64(scaled, r, e - 59)


def _fb64_to_tuple(b: pq._PybFb64) -> tuple[int, int, int, float, float]:
    mid_m, rad_m, exp = int(b.mid_m), int(b.rad_m), int(b.exp)
    if rad_m == 0xFFFFFFFF:
        return (mid_m, rad_m, exp, float("nan"), float("inf"))
    return (mid_m, rad_m, exp, math.ldexp(float(mid_m), exp), math.ldexp(float(rad_m), exp))


def slvs2_ball_sin_cos(
    x: float,
) -> tuple[tuple[int, int, int, float, float], tuple[int, int, int, float, float]]:
    """Invoke kernel-verified x86-64 `leanqbe_slvs2_ball_sin_cos` live on silicon."""
    lib, pfx = _slvs2_lib_and_prefix()
    fb_cls = pq._sb._PybsFb64 if pfx == "pybs_" else pq._PybFb64
    raw_x = _fb64_from_float(x)
    bx = fb_cls(raw_x.mid_m, raw_x.rad_m, raw_x.exp)
    bs, bc = fb_cls(), fb_cls()
    if int(getattr(lib, f"{pfx}slvs2_ball_sin_cos")(ctypes.byref(bs), ctypes.byref(bc), ctypes.byref(bx))) != 1:
        raise RuntimeError("Verified x86-64 slvs2_ball_sin_cos is unavailable")
    return _fb64_to_tuple(bs), _fb64_to_tuple(bc)


def slvs2_ball_asin(x: float) -> tuple[int, int, int, float, float]:
    """Invoke kernel-verified x86-64 `leanqbe_slvs2_ball_asin` live on silicon."""
    lib, pfx = _slvs2_lib_and_prefix()
    fb_cls = pq._sb._PybsFb64 if pfx == "pybs_" else pq._PybFb64
    raw_x = _fb64_from_float(x)
    bx, br = fb_cls(raw_x.mid_m, raw_x.rad_m, raw_x.exp), fb_cls()
    if int(getattr(lib, f"{pfx}slvs2_ball_asin")(ctypes.byref(br), ctypes.byref(bx))) != 1:
        raise RuntimeError("Verified x86-64 slvs2_ball_asin is unavailable")
    return _fb64_to_tuple(br)


def slvs2_ball_acos(x: float) -> tuple[int, int, int, float, float]:
    """Invoke kernel-verified x86-64 `leanqbe_slvs2_ball_acos` live on silicon."""
    lib, pfx = _slvs2_lib_and_prefix()
    fb_cls = pq._sb._PybsFb64 if pfx == "pybs_" else pq._PybFb64
    raw_x = _fb64_from_float(x)
    bx, br = fb_cls(raw_x.mid_m, raw_x.rad_m, raw_x.exp), fb_cls()
    if int(getattr(lib, f"{pfx}slvs2_ball_acos")(ctypes.byref(br), ctypes.byref(bx))) != 1:
        raise RuntimeError("Verified x86-64 slvs2_ball_acos is unavailable")
    return _fb64_to_tuple(br)


# ============================================================================
# 2. Flat-DAG Expression Builder & SLVS1/SLVS2 Krawczyk Branch Selector
# ============================================================================


def _validate_int_range(name: str, val: Any, lo: int, hi: int) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an int, got {type(val).__name__}")
    if val < lo or val > hi:
        raise ValueError(f"{name} must be in {lo}..{hi}, got {val}")
    return val


def _validate_finite_float(name: str, val: Any) -> float:
    if isinstance(val, bool):
        raise ValueError(f"{name} must be numeric, not bool")
    if isinstance(val, float):
        fv = float(val)
    elif isinstance(val, (int, Fraction)):
        fv = float(val)
    else:
        fv = float(pq.as_rat(val))
    if not math.isfinite(fv):
        raise ValueError(f"Non-finite {name}: {val!r}")
    return fv


class KrawczykCertError(ValueError):
    """Fail-closed error raised when verified x86-64 SLVS1/SLVS2 Krawczyk rejects a candidate."""

    def __init__(
        self,
        status: int,
        message: str,
        *,
        max_abs_res: float = float("nan"),
        kappa_inf: float = float("nan"),
        cert_radius: float = float("nan"),
        wire_version: int = 2,
    ) -> None:
        self.status = int(status)
        self.status_name = _SLVS_STATUS_NAMES.get(self.status, f"SLVS_STATUS_{self.status}")
        self.max_abs_res = float(max_abs_res)
        self.kappa_inf = float(kappa_inf)
        self.cert_radius = float(cert_radius)
        self.wire_version = int(wire_version)
        super().__init__(
            f"{self.status_name} (SLVS{self.wire_version}): {message} "
            f"[max_abs_res={self.max_abs_res:.3e}, kappa_inf={self.kappa_inf:.3e}, "
            f"cert_radius={self.cert_radius:.3e}]"
        )


@dataclass(frozen=True)
class DagExpr:
    """Immutable algebraic + transcendental expression node targeting SLVS1/SLVS2 flat DAGs."""

    op: int
    arg0: Any = None
    arg1: Any = None

    def __add__(self, other: Union["DagExpr", sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_ADD, self, _as_dag(other))

    def __radd__(self, other: Union[sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_ADD, _as_dag(other), self)

    def __sub__(self, other: Union["DagExpr", sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_SUB, self, _as_dag(other))

    def __rsub__(self, other: Union[sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_SUB, _as_dag(other), self)

    def __mul__(self, other: Union["DagExpr", sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_MUL, self, _as_dag(other))

    def __rmul__(self, other: Union[sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_MUL, _as_dag(other), self)

    def __truediv__(self, other: Union["DagExpr", sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_DIV, self, _as_dag(other))

    def __rtruediv__(self, other: Union[sv2.PolyExpr, NumberLike]) -> "DagExpr":
        return DagExpr(SLVS_OP_DIV, _as_dag(other), self)

    def __neg__(self) -> "DagExpr":
        return DagExpr(SLVS_OP_NEG, self)

    def __pow__(self, power: int) -> "DagExpr":
        pw = _validate_int_range("power", power, 0, 32)
        if pw == 0:
            return dag_const(1.0)
        if pw == 1:
            return self
        if pw == 2:
            return DagExpr(SLVS_OP_SQUARE, self)
        res: DagExpr | None = None
        base = self
        while pw > 0:
            if pw & 1:
                res = base if res is None else DagExpr(SLVS_OP_MUL, res, base)
            pw >>= 1
            if pw > 0:
                base = DagExpr(SLVS_OP_SQUARE, base)
        assert res is not None
        return res


def dag_const(val: NumberLike) -> DagExpr:
    fv = _validate_finite_float("DAG constant", val)
    return DagExpr(SLVS_OP_CONST, fv)


def dag_var(idx: int) -> DagExpr:
    vi = _validate_int_range("var_idx", idx, 0, 2047)
    return DagExpr(SLVS_OP_PARAM, vi)


def dag_sq(a: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    return DagExpr(SLVS_OP_SQUARE, _as_dag(a))


def dag_sqrt(a: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    return DagExpr(SLVS_OP_SQRT, _as_dag(a))


def dag_sin(a: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    return DagExpr(SLVS_OP_SIN, _as_dag(a))


def dag_cos(a: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    return DagExpr(SLVS_OP_COS, _as_dag(a))


def dag_asin(a: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    return DagExpr(SLVS_OP_ASIN, _as_dag(a))


def dag_acos(a: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    return DagExpr(SLVS_OP_ACOS, _as_dag(a))


def poly_expr_to_dag(p: sv2.PolyExpr) -> DagExpr:
    """Lower a sparse `PolyExpr` into an algebraic `DagExpr` (SLVS1 ops 0..8)."""
    terms = p.terms
    if not terms:
        return dag_const(0.0)
    acc: DagExpr | None = None
    for t in terms:
        cf = float(t.coeff)
        if not t.exps:
            mon = dag_const(cf)
        else:
            prod: DagExpr | None = None
            for vi, pw in t.exps:
                vp = dag_var(vi) ** pw
                prod = vp if prod is None else (prod * vp)
            assert prod is not None
            if cf == 1.0:
                mon = prod
            elif cf == -1.0:
                mon = -prod
            else:
                mon = dag_const(cf) * prod
        acc = mon if acc is None else (acc + mon)
    assert acc is not None
    return acc


def _as_dag(x: DagExpr | sv2.PolyExpr | NumberLike) -> DagExpr:
    if isinstance(x, DagExpr):
        return x
    if isinstance(x, sv2.PolyExpr):
        return poly_expr_to_dag(x)
    return dag_const(x)


@dataclass(frozen=True)
class DagSystem:
    """Algebraic / transcendental nonlinear constraint system for verified SLVS1/SLVS2 Krawczyk."""

    nvars: int
    eqs: tuple[DagExpr, ...]
    guards: tuple[DagExpr, ...] = ()
    free_idx: tuple[int, ...] = ()
    fixed_vals: tuple[tuple[int, float], ...] = ()
    param_rad: tuple[tuple[int, float], ...] = ()

    def __init__(
        self,
        nvars: int,
        eqs: Sequence[DagExpr | sv2.PolyExpr | NumberLike],
        *,
        guards: Sequence[DagExpr | sv2.PolyExpr | NumberLike] = (),
        free_idx: Sequence[int] | None = None,
        fixed_vals: Mapping[int, NumberLike] | None = None,
        param_rad: Mapping[int, NumberLike] | None = None,
    ) -> None:
        nv = _validate_int_range("nvars", nvars, 1, 2048)
        norm_eqs = tuple(_as_dag(e) for e in eqs)
        if not norm_eqs:
            raise ValueError("DagSystem requires at least one equation")
        m = len(norm_eqs)
        if m > nv:
            raise ValueError(f"Overdetermined DagSystem: m={m} equations > nvars={nv}")
        norm_guards = tuple(_as_dag(g) for g in guards)
        if free_idx is None:
            fidx = tuple(range(m))
        else:
            fidx = tuple(_validate_int_range("free_idx", i, 0, nv - 1) for i in free_idx)
            if len(fidx) != m or len(set(fidx)) != m:
                raise ValueError(f"free_idx must have {m} distinct variable indices in 0..{nv - 1}")
        fset = set(fidx)
        fv_map: dict[int, float] = {}
        if fixed_vals is not None:
            for k, v in fixed_vals.items():
                ki = _validate_int_range("fixed_var", k, 0, nv - 1)
                if ki in fset:
                    raise ValueError(f"Variable {ki} cannot be both active (free_idx) and fixed")
                fv = _validate_finite_float(f"fixed value for var {ki}", v)
                fv_map[ki] = fv
        pr_map: dict[int, float] = {}
        if param_rad is not None:
            for k, v in param_rad.items():
                ki = _validate_int_range("param_rad_var", k, 0, nv - 1)
                if ki in fset:
                    raise ValueError(f"Active variable {ki} cannot have nonzero param_rad")
                rv = _validate_finite_float(f"param_rad for var {ki}", v)
                if rv < 0.0:
                    raise ValueError(f"Invalid param_rad for var {ki}: {v!r}")
                pr_map[ki] = rv
        object.__setattr__(self, "nvars", nv)
        object.__setattr__(self, "eqs", norm_eqs)
        object.__setattr__(self, "guards", norm_guards)
        object.__setattr__(self, "free_idx", fidx)
        object.__setattr__(self, "fixed_vals", tuple(sorted(fv_map.items())))
        object.__setattr__(self, "param_rad", tuple(sorted(pr_map.items())))


@dataclass(frozen=True)
class NearSolveRoot:
    """Verified x86-64 SLVS1/SLVS2 Krawczyk-certified branch solution from `the_solve_near`."""

    values: tuple[float, ...]
    all_values: tuple[float, ...]
    box_rad: tuple[float, ...]
    intervals: tuple[tuple[float, float], ...]
    status: int
    wire_version: int
    dof: int
    max_abs_res: float
    kappa_inf: float
    cert_radius: float
    newton_iters: int
    krawczyk_certified: bool

    def rat(self, idx: int, max_den: int = 1_000_000) -> Fraction:
        """Return a reduced `Fraction` provably inside the Krawczyk-certified box `[y*_i +/- r_i]`."""
        v = self.values[idx]
        r = self.box_rad[idx]
        exact = Fraction(v)
        cand = exact.limit_denominator(max_den)
        if abs(cand - exact) <= Fraction(r):
            return cand
        return exact

    def rats(self, max_den: int = 1_000_000) -> tuple[Fraction, ...]:
        return tuple(self.rat(i, max_den=max_den) for i in range(len(self.values)))

    def alg_scalars(self, pool: sv2.AlgPool, max_den: int | None = None) -> tuple[sv2.AlgScalar, ...]:
        """Import certified coordinates as exact `AlgScalar`s into `pool`."""
        if max_den is None:
            return tuple(pool.rat(Fraction(v)) for v in self.values)
        return tuple(pool.rat(self.rat(i, max_den=max_den)) for i in range(len(self.values)))

    def to_dict(self) -> dict[str, Any]:
        return {
            "values": list(self.values),
            "all_values": list(self.all_values),
            "box_rad": list(self.box_rad),
            "intervals": [list(iv) for iv in self.intervals],
            "status": self.status,
            "status_name": _SLVS_STATUS_NAMES.get(self.status, str(self.status)),
            "wire_version": self.wire_version,
            "dof": self.dof,
            "max_abs_res": self.max_abs_res,
            "kappa_inf": self.kappa_inf,
            "cert_radius": self.cert_radius,
            "newton_iters": self.newton_iters,
            "krawczyk_certified": self.krawczyk_certified,
        }


def compile_dag_tape(
    nvars: int,
    eqs: Sequence[DagExpr],
    guards: Sequence[DagExpr] = (),
) -> tuple[list[tuple[int, int, int]], list[float], list[int], list[int], bool]:
    nodes: list[tuple[int, int, int]] = []
    consts: list[float] = []
    const_idx: dict[bytes, int] = {}
    node_memo: dict[tuple[int, int, int], int] = {}
    uses_trig = False

    def emit(e: DagExpr) -> int:
        nonlocal uses_trig
        op = e.op
        if op == SLVS_OP_CONST:
            fv = float(e.arg0)
            key_b = struct.pack("<d", fv)
            ci = const_idx.get(key_b)
            if ci is None:
                ci = len(consts)
                consts.append(fv)
                const_idx[key_b] = ci
            spec = (SLVS_OP_CONST, ci, 0)
        elif op == SLVS_OP_PARAM:
            vi = int(e.arg0)
            if vi < 0 or vi >= nvars:
                raise ValueError(f"DAG variable index {vi} out of range 0..{nvars - 1}")
            spec = (SLVS_OP_PARAM, vi, 0)
        elif op in (SLVS_OP_ADD, SLVS_OP_SUB, SLVS_OP_MUL, SLVS_OP_DIV):
            a = emit(e.arg0)
            b = emit(e.arg1)
            spec = (op, a, b)
        elif op in (
            SLVS_OP_NEG,
            SLVS_OP_SQRT,
            SLVS_OP_SQUARE,
            SLVS_OP_SIN,
            SLVS_OP_COS,
            SLVS_OP_ASIN,
            SLVS_OP_ACOS,
        ):
            if op >= SLVS_OP_SIN:
                uses_trig = True
            a = emit(e.arg0)
            spec = (op, a, 0)
        else:
            raise ValueError(f"Unknown SLVS opcode {op}")

        nid = node_memo.get(spec)
        if nid is None:
            nid = len(nodes)
            nodes.append(spec)
            node_memo[spec] = nid
        return nid

    eq_roots = [emit(e) for e in eqs]
    guard_roots = [emit(g) for g in guards]
    return nodes, consts, eq_roots, guard_roots, uses_trig


def eval_dag_val_jac(
    nodes: Sequence[tuple[int, int, int]],
    consts: Sequence[float],
    eq_roots: Sequence[int],
    free_idx: Sequence[int],
    x_vec: Sequence[float],
) -> tuple[list[float], list[list[float]]] | None:
    """Evaluate exact float values and analytical forward-mode Jacobian on a flat SLVS DAG."""
    n_nodes = len(nodes)
    m = len(free_idx)
    var_to_col = {v: c for c, v in enumerate(free_idx)}
    vals = [0.0] * n_nodes
    derivs = [[0.0] * m for _ in range(n_nodes)]

    for i, (op, a, b) in enumerate(nodes):
        if op == SLVS_OP_CONST:
            vals[i] = consts[a]
        elif op == SLVS_OP_PARAM:
            vals[i] = x_vec[a]
            col = var_to_col.get(a)
            if col is not None:
                derivs[i][col] = 1.0
        elif op == SLVS_OP_ADD:
            vals[i] = vals[a] + vals[b]
            da, db = derivs[a], derivs[b]
            derivs[i] = [da[c] + db[c] for c in range(m)]
        elif op == SLVS_OP_SUB:
            vals[i] = vals[a] - vals[b]
            da, db = derivs[a], derivs[b]
            derivs[i] = [da[c] - db[c] for c in range(m)]
        elif op == SLVS_OP_MUL:
            va, vb = vals[a], vals[b]
            vals[i] = va * vb
            da, db = derivs[a], derivs[b]
            derivs[i] = [vb * da[c] + va * db[c] for c in range(m)]
        elif op == SLVS_OP_DIV:
            va, vb = vals[a], vals[b]
            if vb == 0.0:
                return None
            vals[i] = va / vb
            inv_vb2 = 1.0 / (vb * vb)
            da, db = derivs[a], derivs[b]
            derivs[i] = [(vb * da[c] - va * db[c]) * inv_vb2 for c in range(m)]
        elif op == SLVS_OP_NEG:
            vals[i] = -vals[a]
            da = derivs[a]
            derivs[i] = [-da[c] for c in range(m)]
        elif op == SLVS_OP_SQRT:
            va = vals[a]
            if va <= 0.0:
                return None
            sv = math.sqrt(va)
            vals[i] = sv
            fac = 0.5 / sv
            da = derivs[a]
            derivs[i] = [fac * da[c] for c in range(m)]
        elif op == SLVS_OP_SQUARE:
            va = vals[a]
            vals[i] = va * va
            fac = 2.0 * va
            da = derivs[a]
            derivs[i] = [fac * da[c] for c in range(m)]
        elif op == SLVS_OP_SIN:
            va = vals[a]
            vals[i] = math.sin(va)
            fac = math.cos(va)
            da = derivs[a]
            derivs[i] = [fac * da[c] for c in range(m)]
        elif op == SLVS_OP_COS:
            va = vals[a]
            vals[i] = math.cos(va)
            fac = -math.sin(va)
            da = derivs[a]
            derivs[i] = [fac * da[c] for c in range(m)]
        elif op == SLVS_OP_ASIN:
            va = vals[a]
            if abs(va) >= 1.0:
                return None
            vals[i] = math.asin(va)
            fac = 1.0 / math.sqrt(1.0 - va * va)
            da = derivs[a]
            derivs[i] = [fac * da[c] for c in range(m)]
        elif op == SLVS_OP_ACOS:
            va = vals[a]
            if abs(va) >= 1.0:
                return None
            vals[i] = math.acos(va)
            fac = -1.0 / math.sqrt(1.0 - va * va)
            da = derivs[a]
            derivs[i] = [fac * da[c] for c in range(m)]
        else:
            return None
        if not math.isfinite(vals[i]):
            return None

    f_vec = [vals[r] for r in eq_roots]
    j_mat = [derivs[r] for r in eq_roots]
    return f_vec, j_mat


def invert_dense_mat(mat: Sequence[Sequence[float]]) -> list[list[float]] | None:
    m = len(mat)
    aug = [list(mat[r]) + [1.0 if r == c else 0.0 for c in range(m)] for r in range(m)]
    for col in range(m):
        piv = col
        best = abs(aug[col][col])
        for r in range(col + 1, m):
            v = abs(aug[r][col])
            if v > best:
                best = v
                piv = r
        if best < 1e-15 or not math.isfinite(best):
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = 1.0 / aug[col][col]
        row_c = aug[col]
        for j in range(2 * m):
            row_c[j] *= inv_p
        for r in range(m):
            if r == col:
                continue
            f = aug[r][col]
            if f != 0.0:
                row_r = aug[r]
                for j in range(2 * m):
                    row_r[j] -= f * row_c[j]
    return [row[m:] for row in aug]


def pack_slvs_wire(
    *,
    use_v2: bool,
    flags: int,
    n_vars: int,
    m_eqs: int,
    nodes: Sequence[tuple[int, int, int]],
    consts: Sequence[float],
    eq_roots: Sequence[int],
    free_idx: Sequence[int],
    x_star: Sequence[float],
    box_rad: Sequence[float],
    r_mat: Sequence[Sequence[float]] | None,
    x_rad: Sequence[float] | None,
    guard_roots: Sequence[int],
    eps_res: float,
    kappa_max: float,
) -> bytes:
    magic = SLVS2_MAGIC if use_v2 else SLVS1_MAGIC
    version = SLVS2_VERSION if use_v2 else SLVS1_VERSION
    n_nodes = len(nodes)
    n_consts = len(consts)
    n_guards = len(guard_roots) if (flags & SLVS1_FLAG_CHECK_BOX_GDT) else 0
    res_only = bool(flags & SLVS1_FLAG_RESIDUAL_ONLY)
    box_gdt = bool(flags & SLVS1_FLAG_CHECK_BOX_GDT)

    def align8(n: int) -> int:
        return (n + 7) & ~7

    total_bytes = (
        64
        + 16 * n_nodes
        + 8 * n_consts
        + align8(4 * m_eqs)
        + align8(4 * m_eqs)
        + 8 * n_vars
        + 8 * m_eqs
        + (0 if res_only else 8 * m_eqs * m_eqs)
    )
    if box_gdt:
        total_bytes += 8 * n_vars + (align8(4 * n_guards) if n_guards > 0 else 0)

    parts: list[bytes] = [
        struct.pack(
            "<8IddQQ",
            magic,
            version,
            flags,
            n_vars,
            m_eqs,
            n_nodes,
            n_consts,
            n_guards,
            float(eps_res),
            float(kappa_max),
            total_bytes,
            0,
        )
    ]
    for op, a, b in nodes:
        parts.append(struct.pack("<4I", op, a, b, 0))
    if n_consts > 0:
        parts.append(struct.pack(f"<{n_consts}d", *consts))
    parts.append(struct.pack(f"<{m_eqs}I", *eq_roots))
    if (4 * m_eqs) % 8:
        parts.append(b"\x00" * 4)
    parts.append(struct.pack(f"<{m_eqs}I", *free_idx))
    if (4 * m_eqs) % 8:
        parts.append(b"\x00" * 4)
    parts.append(struct.pack(f"<{n_vars}d", *x_star))
    parts.append(struct.pack(f"<{m_eqs}d", *box_rad))
    if not res_only:
        assert r_mat is not None
        flat_r = [float(r_mat[r][c]) for r in range(m_eqs) for c in range(m_eqs)]
        parts.append(struct.pack(f"<{m_eqs * m_eqs}d", *flat_r))
    if box_gdt:
        xr = [0.0] * n_vars if x_rad is None else [float(v) for v in x_rad]
        parts.append(struct.pack(f"<{n_vars}d", *xr))
        if n_guards > 0:
            parts.append(struct.pack(f"<{n_guards}I", *guard_roots))
            if (4 * n_guards) % 8:
                parts.append(b"\x00" * 4)
    buf = b"".join(parts)
    assert len(buf) == total_bytes
    return buf


def slvs_check_krawczyk(wire_bytes: bytes, *, use_v2: bool = True) -> dict[str, Any]:
    """Invoke kernel-verified x86-64 `SLVS2` or `SLVS1` Krawczyk certifier live on silicon."""
    if not isinstance(wire_bytes, (bytes, bytearray)):
        raise ValueError(f"wire_bytes must be bytes or bytearray, got {type(wire_bytes).__name__}")
    raw = bytes(wire_bytes)
    if use_v2:
        if len(raw) >= 32:
            _, _, fl, nv, me, nn, nc, ng = struct.unpack_from("<8I", raw, 0)
            exp_len = slvs2_expected_bytes(fl, nv, me, nn, nc, ng)
            scr_len = slvs2_scratch_bytes(fl, nv, me, nn) if exp_len == len(raw) and exp_len > 0 else 256
        else:
            scr_len = 256
        rc, out_raw = slvs2_check_krawczyk(raw, scr_len=scr_len, out_len=48)
    else:
        if len(raw) >= 32:
            _, _, fl, nv, me, nn, nc, ng = struct.unpack_from("<8I", raw, 0)
            exp_len = pq.slvs1_expected_bytes(fl, nv, me, nn, nc, ng)
            scr_len = pq.slvs1_scratch_bytes(fl, nv, me, nn) if exp_len == len(raw) and exp_len > 0 else 256
        else:
            scr_len = 256
        rc, out_raw = pq.slvs1_check_krawczyk(raw, scr_len, 48)
    if rc == 0:
        raise RuntimeError(
            f"Verified x86-64 {'SLVS2' if use_v2 else 'SLVS1'} Krawczyk machine code is not active"
        )
    status, dof, max_abs_res, kappa_inf, cert_radius, reserved = struct.unpack("<QQdddQ", out_raw)
    return {
        "rc": int(rc),
        "status": int(status),
        "status_name": _SLVS_STATUS_NAMES.get(int(status), f"SLVS_STATUS_{status}"),
        "dof": int(dof),
        "max_abs_res": float(max_abs_res),
        "kappa_inf": float(kappa_inf),
        "cert_radius": float(cert_radius),
        "reserved": int(reserved),
        "verified_x64": True,
    }


def the_solve_near(
    sys_obj: Union[sv2.PolySystem, DagSystem],
    guess: Sequence[NumberLike],
    box_rad: Union[NumberLike, Sequence[NumberLike]] = 1e-6,
    *,
    eps_res: float = 1e-10,
    kappa_max: float = 0.95,
    max_iter: int = 50,
    prefer_slvs2: bool = True,
) -> NearSolveRoot:
    """Tier-3 local branch selector & verified x86-64 SLVS1/SLVS2 Krawczyk certifier.

    Runs damped analytical Newton-Raphson from `guess`, then invokes kernel-verified
    SysV x86-64 `leanqbe_slvs2_check_krawczyk_iv64` (or `leanqbe_slvs1_check_krawczyk_iv64`
    when `prefer_slvs2=False` on pure-algebraic systems) to prove local existence,
    uniqueness, and nonsingularity in `[y* +/- box_rad]`. Fails closed with
    `KrawczykCertError` on fold singularity, bad residual, domain violation, or
    violated inequality guards.
    """
    if isinstance(sys_obj, sv2.PolySystem):
        nvars = sys_obj.nvars
        eqs = tuple(poly_expr_to_dag(e) for e in sys_obj.eqs)
        m = len(eqs)
        if m == 0 or m > nvars:
            raise ValueError(f"the_solve_near requires 1 <= m <= nvars, got m={m}, nvars={nvars}")
        free_idx = tuple(range(m))
        guards_list: list[DagExpr] = []
        for iq in sys_obj.ineqs:
            gd = poly_expr_to_dag(iq.poly)
            if iq.kind == sv2.INEQ_GT:
                guards_list.append(gd)
            elif iq.kind == sv2.INEQ_NE:
                guards_list.append(dag_sq(gd))
            elif iq.kind == sv2.INEQ_GE:
                # Fail-closed: certify strict box positivity via verified x86-64 SLVS1/SLVS2
                # guard (g([X]) > 0 implies g(x*) >= 0 everywhere on the Krawczyk box); only an
                # identically zero polynomial is vacuously >= 0 without a box guard.
                if iq.poly.terms:
                    guards_list.append(gd)
            else:
                raise ValueError(f"Unsupported inequality kind: {iq.kind!r}")
        guards = tuple(guards_list)
        fixed_map: dict[int, float] = {}
        param_rad_map: dict[int, float] = {}
    elif isinstance(sys_obj, DagSystem):
        nvars = sys_obj.nvars
        eqs = sys_obj.eqs
        m = len(eqs)
        free_idx = sys_obj.free_idx
        guards = sys_obj.guards
        fixed_map = dict(sys_obj.fixed_vals)
        param_rad_map = dict(sys_obj.param_rad)
    else:
        raise TypeError(f"Expected PolySystem or DagSystem, got {type(sys_obj).__name__}")

    if len(guess) == m:
        y_init = [_validate_finite_float(f"guess[{i}]", g) for i, g in enumerate(guess)]
        x_vec = [0.0] * nvars
        for k, v in fixed_map.items():
            x_vec[k] = v
        for c, vi in enumerate(free_idx):
            x_vec[vi] = y_init[c]
    elif len(guess) == nvars:
        x_vec = [_validate_finite_float(f"guess[{i}]", g) for i, g in enumerate(guess)]
        for k, v in fixed_map.items():
            x_vec[k] = v
    else:
        raise ValueError(f"guess length {len(guess)} must equal m={m} (active) or nvars={nvars}")

    if isinstance(box_rad, bool):
        raise ValueError("box_rad must be numeric or sequence of numbers, not bool")
    if isinstance(box_rad, (int, float, Fraction)):
        br_list = [_validate_finite_float("box_rad", box_rad)] * m
    else:
        br_list = [_validate_finite_float(f"box_rad[{i}]", r) for i, r in enumerate(box_rad)]
        if len(br_list) != m:
            raise ValueError(f"box_rad length {len(br_list)} != m={m}")
    if any(r <= 0.0 for r in br_list):
        raise ValueError(f"box_rad entries must be finite and > 0, got {br_list}")
    eps_res_f = _validate_finite_float("eps_res", eps_res)
    if eps_res_f < 0.0:
        raise ValueError(f"eps_res must be finite and >= 0, got {eps_res}")
    kappa_max_f = _validate_finite_float("kappa_max", kappa_max)
    if not (0.0 < kappa_max_f < 1.0):
        raise ValueError(f"kappa_max must be in (0, 1), got {kappa_max}")
    max_iter_i = _validate_int_range("max_iter", max_iter, 0, 1000)

    nodes, consts, eq_roots, guard_roots, uses_trig = compile_dag_tape(nvars, eqs, guards)

    iters = 0
    for it in range(1, max_iter_i + 1):
        ev = eval_dag_val_jac(nodes, consts, eq_roots, free_idx, x_vec)
        if ev is None:
            break
        f_vec, j_mat = ev
        res_norm = max(abs(v) for v in f_vec)
        if res_norm <= 1e-14:
            iters = it - 1
            break
        r_mat_it = invert_dense_mat(j_mat)
        if r_mat_it is None:
            iters = it
            break
        step = [sum(r_mat_it[r][c] * f_vec[c] for c in range(m)) for r in range(m)]
        step_norm = max(abs(s) for s in step)
        alpha = 1.0
        accepted = False
        for _ in range(12):
            cand = list(x_vec)
            for c, vi in enumerate(free_idx):
                cand[vi] -= alpha * step[c]
            ev2 = eval_dag_val_jac(nodes, consts, eq_roots, free_idx, cand)
            if ev2 is not None:
                res2 = max(abs(v) for v in ev2[0])
                if res2 < res_norm or res2 <= 1e-14:
                    x_vec = cand
                    accepted = True
                    break
            alpha *= 0.5
        iters = it
        if not accepted or step_norm <= 1e-14:
            break

    ev_final = eval_dag_val_jac(nodes, consts, eq_roots, free_idx, x_vec)
    r_mat = invert_dense_mat(ev_final[1]) if ev_final is not None else None
    if r_mat is None:
        r_mat = [[1.0 if r == c else 0.0 for c in range(m)] for r in range(m)]

    has_gdt = bool(guard_roots) or any(v > 0.0 for v in param_rad_map.values())
    flags = SLVS1_FLAG_CHECK_BOX_GDT if has_gdt else 0
    x_rad = [0.0] * nvars
    for k, rv in param_rad_map.items():
        x_rad[k] = rv

    use_v2_wire = uses_trig
    use_v2_engine = uses_trig or prefer_slvs2
    wire = pack_slvs_wire(
        use_v2=use_v2_wire,
        flags=flags,
        n_vars=nvars,
        m_eqs=m,
        nodes=nodes,
        consts=consts,
        eq_roots=eq_roots,
        free_idx=free_idx,
        x_star=x_vec,
        box_rad=br_list,
        r_mat=r_mat,
        x_rad=x_rad if has_gdt else None,
        guard_roots=guard_roots,
        eps_res=eps_res_f,
        kappa_max=kappa_max_f,
    )
    wire_ver = SLVS2_VERSION if use_v2_wire else SLVS1_VERSION
    cert = slvs_check_krawczyk(wire, use_v2=use_v2_engine)
    if cert["rc"] != SLVS1_OK_KRAWCZYK or cert["status"] != SLVS1_OK_KRAWCZYK:
        raise KrawczykCertError(
            cert["status"],
            "Verified x86-64 Krawczyk certification rejected candidate branch",
            max_abs_res=cert["max_abs_res"],
            kappa_inf=cert["kappa_inf"],
            cert_radius=cert["cert_radius"],
            wire_version=wire_ver,
        )

    active_vals = tuple(x_vec[vi] for vi in free_idx)
    intervals = tuple((active_vals[c] - br_list[c], active_vals[c] + br_list[c]) for c in range(m))
    return NearSolveRoot(
        values=active_vals,
        all_values=tuple(x_vec),
        box_rad=tuple(br_list),
        intervals=intervals,
        status=cert["status"],
        wire_version=wire_ver,
        dof=cert["dof"],
        max_abs_res=cert["max_abs_res"],
        kappa_inf=cert["kappa_inf"],
        cert_radius=cert["cert_radius"],
        newton_iters=iters,
        krawczyk_certified=True,
    )
