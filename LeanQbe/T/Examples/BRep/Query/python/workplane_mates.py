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
"""Arbitrary 3D Datum `Workplane3D`, Hybrid Cayley/Quaternion 3D Assembly Mates,
and Watertight Multi-Part `Assembly` Compound AP214 STEP Export."""

from __future__ import annotations

import ctypes
import math
import os
import re
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence, Union

try:
    from . import pybrep_query as pq
    from . import solve_v02 as sv2
    from . import profiles_ops as po
    from .profiles_ops import (
        BREP_SURF_CYLINDER,
        BREP_SURF_PLANE,
        FaceSummary,
        NumberLike,
        ProfLoop2D,
        ScalarLike,
        _PybFaceSummary,
        _SURF_KIND_NAMES,
        _alg_add3,
        _alg_cross3,
        _alg_det3,
        _alg_dot3,
        _alg_exact_repr,
        _alg_is_one,
        _alg_is_zero,
        _alg_normalize3,
        _alg_scale3,
        _alg_sub3,
        _alg_try_as_rat,
        _ensure_alg_vec3,
        _get_v03_lib,
        _rat_dec_bytes,
        _vec3_try_as_rat,
        extrude_arc_profile,
        revolve,
        transform_rigid_alg,
    )
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]
    import solve_v02 as sv2  # type: ignore[no-redef]
    import profiles_ops as po  # type: ignore[no-redef]
    from profiles_ops import (  # type: ignore[no-redef]
        BREP_SURF_CYLINDER,
        BREP_SURF_PLANE,
        FaceSummary,
        NumberLike,
        ProfLoop2D,
        ScalarLike,
        _PybFaceSummary,
        _SURF_KIND_NAMES,
        _alg_add3,
        _alg_cross3,
        _alg_det3,
        _alg_dot3,
        _alg_exact_repr,
        _alg_is_one,
        _alg_is_zero,
        _alg_normalize3,
        _alg_scale3,
        _alg_sub3,
        _alg_try_as_rat,
        _ensure_alg_vec3,
        _get_v03_lib,
        _rat_dec_bytes,
        _vec3_try_as_rat,
        extrude_arc_profile,
        revolve,
        transform_rigid_alg,
    )

# ============================================================================
# 5. Exact Arbitrary 3D Datum Workplanes (`Workplane3D`) & Face/Axis Queries
# ============================================================================


@dataclass(frozen=True)
class PlaneRef:
    """Exact algebraic 3D oriented datum plane `(origin, normal, ref_u)`."""

    origin: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    normal: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    ref_u: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    pool: sv2.AlgPool
    face_id: int | None = None

    def as_rat_tuple(self) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]] | None:
        o = _vec3_try_as_rat(self.origin)
        n = _vec3_try_as_rat(self.normal)
        u = _vec3_try_as_rat(self.ref_u)
        if o is None or n is None or u is None:
            return None
        return o, n, u


@dataclass(frozen=True)
class AxisRef:
    """Exact algebraic 3D directed datum axis `(origin, direction, ref_u)`."""

    origin: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    direction: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    ref_u: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    pool: sv2.AlgPool
    radius: sv2.AlgScalar | None = None
    face_id: int | None = None

    def as_rat_tuple(self) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]] | None:
        o = _vec3_try_as_rat(self.origin)
        d = _vec3_try_as_rat(self.direction)
        u = _vec3_try_as_rat(self.ref_u)
        if o is None or d is None or u is None:
            return None
        return o, d, u


class Workplane3D:
    """Exact algebraic orthonormal 3D datum workplane `(origin, u, v, normal)` in `SO(3) x R^3`.

    Every frame is certified at construction time to satisfy exact right-handed orthonormality:
      `u.u == 1`, `v.v == 1`, `n.n == 1`, `u.v == 0`, `u.n == 0`, `v.n == 0`, `det([u, v, n]) == +1`.
    """

    def __init__(
        self,
        origin: Sequence[ScalarLike],
        u: Sequence[ScalarLike],
        v: Sequence[ScalarLike],
        normal: Sequence[ScalarLike],
        *,
        pool: sv2.AlgPool | None = None,
        face_id: int | None = None,
    ) -> None:
        if pool is None:
            for seq in (origin, u, v, normal):
                for item in seq:
                    if isinstance(item, sv2.AlgScalar):
                        pool = item._pool
                        break
                if pool is not None:
                    break
            if pool is None:
                pool = sv2.AlgPool()

        self._pool = pool
        self.origin = _ensure_alg_vec3(origin, pool)
        self.u = _ensure_alg_vec3(u, pool)
        self.v = _ensure_alg_vec3(v, pool)
        self.normal = _ensure_alg_vec3(normal, pool)
        self.face_id = face_id

        # Fail-closed exact SO(3) orthonormality certification
        if not (_alg_is_one(_alg_dot3(self.u, self.u)) and
                _alg_is_one(_alg_dot3(self.v, self.v)) and
                _alg_is_one(_alg_dot3(self.normal, self.normal))):
            raise ValueError("Workplane3D basis vectors must be exact unit length")
        if not (_alg_is_zero(_alg_dot3(self.u, self.v)) and
                _alg_is_zero(_alg_dot3(self.u, self.normal)) and
                _alg_is_zero(_alg_dot3(self.v, self.normal))):
            raise ValueError("Workplane3D basis vectors must be mutually orthogonal")
        if not _alg_is_one(_alg_det3(self.u, self.v, self.normal)):
            raise ValueError("Workplane3D frame must be strictly right-handed (det = +1)")

    @property
    def pool(self) -> sv2.AlgPool:
        return self._pool

    @property
    def is_rational(self) -> bool:
        return (
            _vec3_try_as_rat(self.origin) is not None
            and _vec3_try_as_rat(self.u) is not None
            and _vec3_try_as_rat(self.v) is not None
            and _vec3_try_as_rat(self.normal) is not None
        )

    def rot_matrix(self) -> tuple[
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    ]:
        """Return 3x3 column-basis rotation matrix `R = [u | v | normal]`."""
        return (
            (self.u[0], self.v[0], self.normal[0]),
            (self.u[1], self.v[1], self.normal[1]),
            (self.u[2], self.v[2], self.normal[2]),
        )

    def origin_float(self) -> tuple[float, float, float]:
        return (self.origin[0].to_double(), self.origin[1].to_double(), self.origin[2].to_double())

    def normal_float(self) -> tuple[float, float, float]:
        return (self.normal[0].to_double(), self.normal[1].to_double(), self.normal[2].to_double())

    @classmethod
    def xy(cls, origin: Sequence[ScalarLike] = (0, 0, 0), *, pool: sv2.AlgPool | None = None) -> "Workplane3D":
        return cls(origin, (1, 0, 0), (0, 1, 0), (0, 0, 1), pool=pool)

    @classmethod
    def xz(cls, origin: Sequence[ScalarLike] = (0, 0, 0), *, pool: sv2.AlgPool | None = None) -> "Workplane3D":
        return cls(origin, (1, 0, 0), (0, 0, 1), (0, -1, 0), pool=pool)

    @classmethod
    def yz(cls, origin: Sequence[ScalarLike] = (0, 0, 0), *, pool: sv2.AlgPool | None = None) -> "Workplane3D":
        return cls(origin, (0, 1, 0), (0, 0, 1), (1, 0, 0), pool=pool)

    @classmethod
    def from_normal(
        cls,
        origin: Sequence[ScalarLike],
        normal: Sequence[ScalarLike],
        x_hint: Sequence[ScalarLike] | None = None,
        *,
        pool: sv2.AlgPool | None = None,
    ) -> "Workplane3D":
        """Build an exact algebraic right-handed orthonormal `Workplane3D` from any nonzero normal."""
        if pool is None:
            pool = sv2.AlgPool()
        n_hat = _alg_normalize3(_ensure_alg_vec3(normal, pool))
        cands: list[tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]] = []
        if x_hint is not None:
            cands.append(_ensure_alg_vec3(x_hint, pool))
        cands.extend([
            _ensure_alg_vec3((1, 0, 0), pool),
            _ensure_alg_vec3((0, 1, 0), pool),
            _ensure_alg_vec3((0, 0, 1), pool),
        ])
        u_hat = None
        for cand in cands:
            proj = _alg_dot3(cand, n_hat)
            u_raw = _alg_sub3(cand, _alg_scale3(proj, n_hat))
            if _alg_dot3(u_raw, u_raw).sgn() > 0:
                u_hat = _alg_normalize3(u_raw)
                break
        if u_hat is None:
            raise ValueError("Could not build tangent axis orthogonal to normal")
        v_hat = _alg_cross3(n_hat, u_hat)
        return cls(origin, u_hat, v_hat, n_hat, pool=pool)

    def offset(self, dist: ScalarLike) -> "Workplane3D":
        d = dist if isinstance(dist, sv2.AlgScalar) else self._pool.rat(dist)
        new_o = _alg_add3(self.origin, _alg_scale3(d, self.normal))
        return Workplane3D(new_o, self.u, self.v, self.normal, pool=self._pool)

    def translated(
        self,
        du: ScalarLike = 0,
        dv: ScalarLike = 0,
        dn: ScalarLike = 0,
    ) -> "Workplane3D":
        su = du if isinstance(du, sv2.AlgScalar) else self._pool.rat(du)
        sv = dv if isinstance(dv, sv2.AlgScalar) else self._pool.rat(dv)
        sn = dn if isinstance(dn, sv2.AlgScalar) else self._pool.rat(dn)
        new_o = _alg_add3(
            _alg_add3(self.origin, _alg_scale3(su, self.u)),
            _alg_add3(_alg_scale3(sv, self.v), _alg_scale3(sn, self.normal)),
        )
        return Workplane3D(new_o, self.u, self.v, self.normal, pool=self._pool)

    def local_to_world(
        self,
        x: ScalarLike,
        y: ScalarLike,
        z: ScalarLike = 0,
    ) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
        sx = x if isinstance(x, sv2.AlgScalar) else self._pool.rat(x)
        sy = y if isinstance(y, sv2.AlgScalar) else self._pool.rat(y)
        sz = z if isinstance(z, sv2.AlgScalar) else self._pool.rat(z)
        return _alg_add3(
            _alg_add3(self.origin, _alg_scale3(sx, self.u)),
            _alg_add3(_alg_scale3(sy, self.v), _alg_scale3(sz, self.normal)),
        )

    def world_to_local(
        self,
        px: ScalarLike,
        py: ScalarLike,
        pz: ScalarLike,
    ) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
        d = _alg_sub3(_ensure_alg_vec3((px, py, pz), self._pool), self.origin)
        return (_alg_dot3(d, self.u), _alg_dot3(d, self.v), _alg_dot3(d, self.normal))

    def as_plane_ref(self) -> PlaneRef:
        return PlaneRef(
            origin=self.origin,
            normal=self.normal,
            ref_u=self.u,
            pool=self._pool,
            face_id=self.face_id,
        )

    def as_axis_ref(self) -> AxisRef:
        return AxisRef(
            origin=self.origin,
            direction=self.normal,
            ref_u=self.u,
            pool=self._pool,
            face_id=self.face_id,
        )

    def place(self, local_solid: pq.Solid) -> pq.Solid:
        """Transform a solid built in canonical XY `(0,0,0)` into this `Workplane3D`."""
        return transform_rigid_alg(local_solid, self.rot_matrix(), self.origin, pool=self._pool)

    def box(
        self,
        length: NumberLike,
        width: NumberLike,
        height: NumberLike,
        *,
        centered: bool | tuple[bool, bool, bool] = (True, True, False),
    ) -> pq.Solid:
        lx, ly, lz = pq.as_rat(length), pq.as_rat(width), pq.as_rat(height)
        cx, cy, cz = pq._normalize_centered(centered)
        half = Fraction(1, 2)
        x0, x1 = (-lx * half, lx * half) if cx else (Fraction(0), lx)
        y0, y1 = (-ly * half, ly * half) if cy else (Fraction(0), ly)
        z0, z1 = (-lz * half, lz * half) if cz else (Fraction(0), lz)
        local = pq.Solid.make_box(x0, y0, z0, x1, y1, z1)
        try:
            return self.place(local)
        finally:
            local.close()

    def cylinder(
        self,
        height: NumberLike,
        radius: NumberLike,
        *,
        cx: NumberLike = 0,
        cy: NumberLike = 0,
        z0: NumberLike = 0,
    ) -> pq.Solid:
        h = pq.as_rat(height)
        rz0 = pq.as_rat(z0)
        rz1 = rz0 + h
        if rz1 < rz0:
            rz0, rz1 = rz1, rz0
        local = pq.Solid.make_cylinder(cx, cy, rz0, rz1, radius)
        try:
            return self.place(local)
        finally:
            local.close()

    def extrude_arc_profile(
        self,
        loops: Sequence[ProfLoop2D],
        height: NumberLike,
        *,
        z0: NumberLike = 0,
        bot_face_entity: int = 0,
        top_face_entity: int = 0,
        user_color: int = 0,
        user_tag: int = 0,
    ) -> pq.Solid:
        return extrude_arc_profile(
            loops,
            height,
            workplane=self,
            z0=z0,
            bot_face_entity=bot_face_entity,
            top_face_entity=top_face_entity,
            user_color=user_color,
            user_tag=user_tag,
        )

    def revolve(
        self,
        loops: Sequence[ProfLoop2D],
        *,
        angle_deg: NumberLike = 360,
        cayley_quads: int | None = None,
        cayley_t: NumberLike | None = None,
        start_cap_entity: int = 0,
        end_cap_entity: int = 0,
        user_color: int = 0,
        user_tag: int = 0,
    ) -> pq.Solid:
        return revolve(
            loops,
            angle_deg=angle_deg,
            workplane=self,
            cayley_quads=cayley_quads,
            cayley_t=cayley_t,
            start_cap_entity=start_cap_entity,
            end_cap_entity=end_cap_entity,
            user_color=user_color,
            user_tag=user_tag,
        )


def list_faces(solid: pq.Solid) -> list[FaceSummary]:
    """List all B-Rep faces of `solid` with surface kinds, normals, and metadata."""
    lib = _get_v03_lib()
    n_out = ctypes.c_uint32(0)
    if not lib.pyb_shell_list_faces(solid._require_ptr(), None, 0, ctypes.byref(n_out)):
        raise RuntimeError("pyb_shell_list_faces count query failed")
    n = int(n_out.value)
    if n == 0:
        return []
    buf = (_PybFaceSummary * n)()
    if not lib.pyb_shell_list_faces(solid._require_ptr(), buf, n, ctypes.byref(n_out)):
        raise RuntimeError("pyb_shell_list_faces failed")
    res: list[FaceSummary] = []
    for i in range(n):
        f = buf[i]
        sk = int(f.surf_kind)
        res.append(
            FaceSummary(
                face_id=int(f.face_id),
                surf_id=int(f.surf_id),
                surf_kind=sk,
                surf_kind_name=_SURF_KIND_NAMES.get(sk, f"SURF_{sk}"),
                orient=int(f.orient),
                user_face_entity=int(f.user_face_entity),
                user_tag=int(f.user_tag),
                sheet_id=int(f.sheet_id),
                origin=(float(f.origin[0]), float(f.origin[1]), float(f.origin[2])),
                normal=(float(f.normal[0]), float(f.normal[1]), float(f.normal[2])),
                e1=(float(f.e1[0]), float(f.e1[1]), float(f.e1[2])),
                e2=(float(f.e2[0]), float(f.e2[1]), float(f.e2[2])),
                wit_pt3=(float(f.wit_pt3[0]), float(f.wit_pt3[1]), float(f.wit_pt3[2])),
                r_major=float(f.r_major),
                r_minor=float(f.r_minor),
                z0=float(f.z0),
                z1=float(f.z1),
            )
        )
    return res


_DIR_SELECTORS: dict[str, tuple[int, int, int]] = {
    ">X": (1, 0, 0),
    "<X": (-1, 0, 0),
    ">Y": (0, 1, 0),
    "<Y": (0, -1, 0),
    ">Z": (0, 0, 1),
    "<Z": (0, 0, -1),
}


def _resolve_face_id(solid: pq.Solid, selector: Any, *, require_planar: bool = True) -> int:
    if isinstance(selector, int) and not isinstance(selector, bool):
        return selector
    if isinstance(selector, str):
        key = selector.strip().upper()
        if key not in _DIR_SELECTORS:
            raise ValueError(f"Unknown face selector string {selector!r}; expected one of {sorted(_DIR_SELECTORS)}")
        selector = _DIR_SELECTORS[key]
    if isinstance(selector, (tuple, list)) and len(selector) == 3:
        selector = {"direction": selector, "require_parallel": True, "require_unique": True}
    if isinstance(selector, dict):
        if "face_id" in selector:
            return int(selector["face_id"])
        if "entity" in selector:
            ent = int(selector["entity"])
            matches = [
                f.face_id
                for f in list_faces(solid)
                if f.user_face_entity == ent and (not require_planar or f.surf_kind == BREP_SURF_PLANE)
            ]
            if not matches:
                raise ValueError(f"No matching face found with user_face_entity={ent}")
            return matches[0]
        if "direction" in selector:
            dvec = selector["direction"]
            req_par = 1 if selector.get("require_parallel", True) else 0
            req_uniq = 1 if selector.get("require_unique", True) else 0
            dxn, dxd = _rat_dec_bytes(dvec[0])
            dyn, dyd = _rat_dec_bytes(dvec[1])
            dzn, dzd = _rat_dec_bytes(dvec[2])
            fid = ctypes.c_uint32(0)
            lib = _get_v03_lib()
            ok = lib.pyb_select_planar_face_dir(
                solid._require_ptr(),
                dxn, dxd, dyn, dyd, dzn, dzd,
                req_par, req_uniq, ctypes.byref(fid),
            )
            if not ok:
                raise ValueError(f"No matching planar face for direction selector {dvec!r}")
            return int(fid.value)
        if "surf_kind" in selector:
            sk = selector["surf_kind"]
            if isinstance(sk, str):
                sk_up = sk.upper()
                sk = next((k for k, v in _SURF_KIND_NAMES.items() if v == sk_up), -1)
            matches = [f for f in list_faces(solid) if f.surf_kind == int(sk)]
            if "radius_approx" in selector:
                r_tgt = float(selector["radius_approx"])
                matches = [f for f in matches if abs(f.r_major - r_tgt) < 1e-6]
            if "orient" in selector:
                o_tgt = int(selector["orient"])
                matches = [f for f in matches if f.orient == o_tgt]
            if not matches:
                raise ValueError(f"No face matched selector {selector!r}")
            idx = int(selector.get("index", 0))
            return matches[idx].face_id
    raise ValueError(f"Unsupported face selector: {selector!r}")


def workplane_on_face(
    solid: pq.Solid,
    face_selector: Any,
    *,
    origin_mode: int = 0,
    pool: sv2.AlgPool | None = None,
) -> Workplane3D:
    """Attach an exact algebraic orthonormal `Workplane3D` onto a planar face of `solid`.

    Supports axis-aligned selectors (`">Z"`, `"<X"`, ...), arbitrary rational normal directions
    like `(3, 0, 4)` or `(1, 0, 1)`, integer `face_id`, or dict selectors (`{"entity": ...}`).
    """
    fid = _resolve_face_id(solid, face_selector, require_planar=True)
    use_pool = pool if pool is not None else sv2.AlgPool()
    lib = _get_v03_lib()
    o_arr = (sv2._PybAlgHandle * 3)()
    u_arr = (sv2._PybAlgHandle * 3)()
    v_arr = (sv2._PybAlgHandle * 3)()
    n_arr = (sv2._PybAlgHandle * 3)()
    err = ctypes.create_string_buffer(256)
    ok = lib.pyb_face_exact_workplane(
        use_pool._require_ptr(),
        solid._require_ptr(),
        int(fid),
        int(origin_mode),
        o_arr, u_arr, v_arr, n_arr,
        err, len(err),
    )
    if not ok:
        reason = err.value.decode("utf-8", errors="replace") or f"workplane_on_face failed on face {fid}"
        raise ValueError(reason)
    o = tuple(sv2.AlgScalar(use_pool, o_arr[i]) for i in range(3))
    u = tuple(sv2.AlgScalar(use_pool, u_arr[i]) for i in range(3))
    v = tuple(sv2.AlgScalar(use_pool, v_arr[i]) for i in range(3))
    n = tuple(sv2.AlgScalar(use_pool, n_arr[i]) for i in range(3))
    return Workplane3D(o, u, v, n, pool=use_pool, face_id=fid)


def axis_of_face(
    solid: pq.Solid,
    face_selector: Any,
    *,
    pool: sv2.AlgPool | None = None,
) -> AxisRef:
    """Extract the exact algebraic 3D axis of a cylindrical, conical, toroidal, or planar face."""
    fid = _resolve_face_id(solid, face_selector, require_planar=False)
    use_pool = pool if pool is not None else sv2.AlgPool()
    lib = _get_v03_lib()
    o_arr = (sv2._PybAlgHandle * 3)()
    d_arr = (sv2._PybAlgHandle * 3)()
    u_arr = (sv2._PybAlgHandle * 3)()
    r_h = sv2._PybAlgHandle()
    err = ctypes.create_string_buffer(256)
    ok = lib.pyb_face_exact_axis(
        use_pool._require_ptr(),
        solid._require_ptr(),
        int(fid),
        o_arr, d_arr, u_arr, ctypes.byref(r_h),
        err, len(err),
    )
    if not ok:
        reason = err.value.decode("utf-8", errors="replace") or f"axis_of_face failed on face {fid}"
        raise ValueError(reason)
    return AxisRef(
        origin=tuple(sv2.AlgScalar(use_pool, o_arr[i]) for i in range(3)),  # type: ignore[arg-type]
        direction=tuple(sv2.AlgScalar(use_pool, d_arr[i]) for i in range(3)),  # type: ignore[arg-type]
        ref_u=tuple(sv2.AlgScalar(use_pool, u_arr[i]) for i in range(3)),  # type: ignore[arg-type]
        pool=use_pool,
        radius=sv2.AlgScalar(use_pool, r_h),
        face_id=fid,
    )



# ============================================================================
# 7. Exact Algebraic 3D Assembly Mates Solver (`SO(3) x R^3` via `flint_solve`)
# ============================================================================


@dataclass(frozen=True)
class MateConstraint:
    """Exact algebraic 3D assembly mate constraint between fixed body A and moving body B."""

    kind: str
    params: dict[str, Any]


def _coerce_plane_ref(obj: PlaneRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]]) -> PlaneRef:
    if isinstance(obj, PlaneRef):
        return obj
    if isinstance(obj, Workplane3D):
        return obj.as_plane_ref()
    if isinstance(obj, tuple) and len(obj) == 2:
        wp = Workplane3D.from_normal(obj[0], obj[1])
        return wp.as_plane_ref()
    raise TypeError(f"Expected PlaneRef, Workplane3D, or (origin, normal), got {type(obj).__name__}")


def _coerce_axis_ref(obj: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]]) -> AxisRef:
    if isinstance(obj, AxisRef):
        return obj
    if isinstance(obj, Workplane3D):
        return obj.as_axis_ref()
    if isinstance(obj, tuple) and len(obj) == 2:
        wp = Workplane3D.from_normal(obj[0], obj[1])
        return wp.as_axis_ref()
    raise TypeError(f"Expected AxisRef, Workplane3D, or (origin, dir), got {type(obj).__name__}")


def planar_mate(
    faceA: PlaneRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    faceB: PlaneRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    offset: NumberLike = 0,
    *,
    anti_aligned: bool = True,
) -> MateConstraint:
    """Mate planar face B onto planar face A at exact signed normal distance `offset`."""
    return MateConstraint(
        kind="planar_mate",
        params={
            "faceA": _coerce_plane_ref(faceA),
            "faceB": _coerce_plane_ref(faceB),
            "offset": pq.as_rat(offset),
            "anti_aligned": bool(anti_aligned),
        },
    )


def coaxial_mate(
    axisA: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    axisB: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    *,
    aligned: bool = True,
) -> MateConstraint:
    """Align axis B coaxially onto axis A (direction + 2D perpendicular line coincidence)."""
    return MateConstraint(
        kind="coaxial_mate",
        params={
            "axisA": _coerce_axis_ref(axisA),
            "axisB": _coerce_axis_ref(axisB),
            "aligned": bool(aligned),
        },
    )


def angle_mate(
    axisA: AxisRef | Workplane3D,
    axisB: AxisRef | Workplane3D,
    angle_deg: NumberLike = 0,
    *,
    angle_frac: tuple[int, int] | None = None,
    cayley_t: NumberLike | None = None,
) -> MateConstraint:
    """Lock rotation angle around shared axis between `axisA.ref_u` and `R * axisB.ref_u`."""
    return MateConstraint(
        kind="angle_mate",
        params={
            "axisA": _coerce_axis_ref(axisA),
            "axisB": _coerce_axis_ref(axisB),
            "angle_deg": pq.as_rat(angle_deg),
            "angle_frac": angle_frac,
            "cayley_t": None if cayley_t is None else pq.as_rat(cayley_t),
        },
    )


def revolute_joint(
    axisA: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    axisB: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    angle: NumberLike = 0,
    *,
    axial_offset: NumberLike = 0,
    aligned: bool = True,
    angle_frac: tuple[int, int] | None = None,
    cayley_t: NumberLike | None = None,
) -> MateConstraint:
    """Full 6-DOF exact algebraic revolute joint: coaxial + axial lock + exact spin `angle`."""
    return MateConstraint(
        kind="revolute_joint",
        params={
            "axisA": _coerce_axis_ref(axisA),
            "axisB": _coerce_axis_ref(axisB),
            "angle_deg": pq.as_rat(angle),
            "axial_offset": pq.as_rat(axial_offset),
            "aligned": bool(aligned),
            "angle_frac": angle_frac,
            "cayley_t": None if cayley_t is None else pq.as_rat(cayley_t),
        },
    )


def prismatic_joint(
    axisA: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    axisB: AxisRef | Workplane3D | tuple[Sequence[ScalarLike], Sequence[ScalarLike]],
    slide_dist: NumberLike = 0,
    *,
    roll_deg: NumberLike = 0,
    aligned: bool = True,
) -> MateConstraint:
    """Full 6-DOF exact algebraic prismatic joint: coaxial + roll lock + exact axial slide."""
    return MateConstraint(
        kind="prismatic_joint",
        params={
            "axisA": _coerce_axis_ref(axisA),
            "axisB": _coerce_axis_ref(axisB),
            "slide_dist": pq.as_rat(slide_dist),
            "roll_deg": pq.as_rat(roll_deg),
            "aligned": bool(aligned),
        },
    )


@dataclass(frozen=True)
class RigidPose:
    """RUR-certified exact algebraic rigid pose `(R, t) in SO(3) x R^3`."""

    rot: tuple[
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    ]
    trans: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]
    pool: sv2.AlgPool
    param_kind: str
    solve_root: sv2.SolveRoot
    rur_certified: bool
    so3_certified: bool
    n_eqs: int
    n_vars: int
    solve_ms: float

    def apply(self, solid: pq.Solid) -> pq.Solid:
        """Apply this exact rigid pose to `solid`."""
        return transform_rigid_alg(solid, self.rot, self.trans, pool=self.pool)

    def apply_point(
        self,
        pt: Sequence[ScalarLike],
    ) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
        p = _ensure_alg_vec3(pt, self.pool)
        out = []
        for r in range(3):
            out.append(
                self.rot[r][0] * p[0]
                + self.rot[r][1] * p[1]
                + self.rot[r][2] * p[2]
                + self.trans[r]
            )
        return (out[0], out[1], out[2])

    def apply_vector(
        self,
        vec: Sequence[ScalarLike],
    ) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
        v = _ensure_alg_vec3(vec, self.pool)
        out = []
        for r in range(3):
            out.append(
                self.rot[r][0] * v[0]
                + self.rot[r][1] * v[1]
                + self.rot[r][2] * v[2]
            )
        return (out[0], out[1], out[2])

    def apply_workplane(self, wp: Workplane3D) -> Workplane3D:
        return Workplane3D(
            self.apply_point(wp.origin),
            self.apply_vector(wp.u),
            self.apply_vector(wp.v),
            self.apply_vector(wp.normal),
            pool=self.pool,
        )

    def rot_float(self) -> list[list[float]]:
        return [[self.rot[r][c].to_double() for c in range(3)] for r in range(3)]

    def trans_float(self) -> list[float]:
        return [self.trans[i].to_double() for i in range(3)]

    def summary(self) -> dict[str, Any]:
        return {
            "param_kind": self.param_kind,
            "field_deg": self.solve_root.field.deg,
            "field_minpoly": self.solve_root.field.minpoly_str,
            "rur_certified": self.rur_certified,
            "so3_certified": self.so3_certified,
            "n_eqs": self.n_eqs,
            "n_vars": self.n_vars,
            "solve_ms": round(self.solve_ms, 3),
            "rot_float": self.rot_float(),
            "trans_float": self.trans_float(),
        }


def _exact_trig_poly_spec(
    angle_deg: Fraction,
    angle_frac: tuple[int, int] | None,
    cayley_t: Fraction | None,
) -> tuple[Fraction | None, Fraction | None, str | None]:
    """Return `(cos_rat, sin_rat, alg_kind)` for exact angle specification.

    For rational trig angles (0, 90, 180, 270, or rational Cayley t), returns exact `(c, s, None)`.
    For algebraic angles (30, 45, 60, 72, 120, 135, 150, ...), returns `(None, None, tag)`.
    """
    if cayley_t is not None:
        t = pq.as_rat(cayley_t)
        d = 1 + t * t
        return (1 - t * t) / d, (2 * t) / d, None
    if angle_frac is not None:
        k, n = int(angle_frac[0]), int(angle_frac[1])
        k = k % n
        if n == 5 and k in (1, 2, 3, 4):
            return None, None, f"cyc5_{k}"
        angle_deg = Fraction(360 * k, n)

    a = angle_deg % 360
    if a == 0:
        return Fraction(1), Fraction(0), None
    if a == 90:
        return Fraction(0), Fraction(1), None
    if a == 180:
        return Fraction(-1), Fraction(0), None
    if a == 270:
        return Fraction(0), Fraction(-1), None
    if a in (45, 135, 225, 315):
        return None, None, f"deg45_{int(a)}"
    if a in (30, 60, 120, 150, 210, 240, 300, 330):
        return None, None, f"deg30_{int(a)}"
    if a in (72, 144, 216, 288):
        return None, None, f"cyc5_{int(a) // 72}"
    # Exact Cayley rational fallback for arbitrary degree value
    q = int(float(a) // 90.0)
    rem = float(a) - 90.0 * q
    t = Fraction(math.tan(math.radians(rem * 0.5))).limit_denominator(1000000)
    c0, s0 = (1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t)
    if q == 0:
        return c0, s0, None
    if q == 1:
        return -s0, c0, None
    if q == 2:
        return -c0, -s0, None
    return s0, -c0, None


def _vec3_to_poly_exprs(
    v: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    ext_fields: dict[tuple[tuple[int, ...], Fraction, Fraction], int],
    next_var_ref: list[int],
    extra_eqs: list[sv2.PolyExpr],
    extra_ineqs: list[tuple[sv2.PolyExpr, int]],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    """Convert an exact `AlgScalar` 3-vector into 3 `PolyExpr`s over `Q` (adjoining `M(theta)=0` if irrational)."""
    out: list[sv2.PolyExpr] = []
    for comp in v:
        rep = _alg_exact_repr(comp)
        if rep["is_pure_rat"]:
            out.append(sv2.poly_const(rep["coeffs"][0]))
        else:
            key = (rep["minpoly"], rep["theta_lo"], rep["theta_hi"])
            if key not in ext_fields:
                vidx = next_var_ref[0]
                next_var_ref[0] += 1
                ext_fields[key] = vidx
                z = sv2.poly_var(vidx)
                mp_poly = sv2.poly_const(0)
                for deg_j, coeff_j in enumerate(rep["minpoly"]):
                    if coeff_j != 0:
                        mp_poly = mp_poly + sv2.poly_const(coeff_j) * (z ** deg_j)
                extra_eqs.append(mp_poly)
                if rep["theta_lo"] < rep["theta_hi"]:
                    extra_ineqs.append((z - sv2.poly_const(rep["theta_lo"]), sv2.INEQ_GT))
                    extra_ineqs.append((sv2.poly_const(rep["theta_hi"]) - z, sv2.INEQ_GT))
            z = sv2.poly_var(ext_fields[key])
            pe = sv2.poly_const(0)
            for deg_j, cj in enumerate(rep["coeffs"]):
                if cj != 0:
                    pe = pe + sv2.poly_const(cj) * (z ** deg_j)
            out.append(pe)
    return (out[0], out[1], out[2])


def _p_dot3(
    a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    b: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> sv2.PolyExpr:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _p_cross3(
    a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    b: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _p_add3(
    a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    b: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _p_sub3(
    a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    b: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _p_neg3(
    a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    return (-a[0], -a[1], -a[2])


def _p_scale3(
    s: sv2.PolyExpr,
    a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    return (s * a[0], s * a[1], s * a[2])


def _p_is_zero(p: sv2.PolyExpr) -> bool:
    return len(p.terms) == 0


def _quat_rot_matrix_poly(
    w: sv2.PolyExpr,
    x: sv2.PolyExpr,
    y: sv2.PolyExpr,
    z: sv2.PolyExpr,
) -> tuple[
    tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
]:
    one = sv2.poly_const(1)
    two = sv2.poly_const(2)
    return (
        (one - two * (y * y + z * z), two * (x * y - w * z), two * (x * z + w * y)),
        (two * (x * y + w * z), one - two * (x * x + z * z), two * (y * z - w * x)),
        (two * (x * z - w * y), two * (y * z + w * x), one - two * (x * x + y * y)),
    )


def _cayley_rot_num_poly(
    cx: sv2.PolyExpr,
    cy: sv2.PolyExpr,
    cz: sv2.PolyExpr,
) -> tuple[
    sv2.PolyExpr,
    tuple[
        tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    ],
]:
    one = sv2.poly_const(1)
    two = sv2.poly_const(2)
    cx2, cy2, cz2 = cx * cx, cy * cy, cz * cz
    s = one + cx2 + cy2 + cz2
    R_num = (
        (one + cx2 - cy2 - cz2, two * (cx * cy - cz), two * (cx * cz + cy)),
        (two * (cx * cy + cz), one - cx2 + cy2 - cz2, two * (cy * cz - cx)),
        (two * (cx * cz - cy), two * (cy * cz + cx), one - cx2 - cy2 + cz2),
    )
    return s, R_num


def _mat3_mul_p3(
    M: tuple[
        tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    ],
    v: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
    return (
        M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
        M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
        M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
    )


def _add_trig_vars(
    tag: str,
    next_var_ref: list[int],
    eqs: list[sv2.PolyExpr],
    ineqs: list[tuple[sv2.PolyExpr, int]],
) -> tuple[sv2.PolyExpr, sv2.PolyExpr]:
    """Adjoin exact algebraic `(cos, sin)` polynomial variables for standard angles."""
    if tag.startswith("deg45_"):
        deg = int(tag.split("_")[1])
        vidx = next_var_ref[0]
        next_var_ref[0] += 1
        r = sv2.poly_var(vidx)  # r = sqrt(2)/2 -> 2*r^2 - 1 = 0, r > 0
        eqs.append(sv2.poly_const(2) * (r ** 2) - sv2.poly_const(1))
        ineqs.append((r, sv2.INEQ_GT))
        if deg == 45:
            return r, r
        if deg == 135:
            return -r, r
        if deg == 225:
            return -r, -r
        return r, -r

    if tag.startswith("deg30_"):
        deg = int(tag.split("_")[1])
        vidx = next_var_ref[0]
        next_var_ref[0] += 1
        r = sv2.poly_var(vidx)  # r = sqrt(3)/2 -> 4*r^2 - 3 = 0, r > 0
        eqs.append(sv2.poly_const(4) * (r ** 2) - sv2.poly_const(3))
        ineqs.append((r, sv2.INEQ_GT))
        half = sv2.poly_const(Fraction(1, 2))
        table = {
            30: (r, half),
            60: (half, r),
            120: (-half, r),
            150: (-r, half),
            210: (-r, -half),
            240: (-half, -r),
            300: (half, -r),
            330: (r, -half),
        }
        return table[deg]

    if tag.startswith("cyc5_"):
        k = int(tag.split("_")[1])
        c_idx = next_var_ref[0]
        s_idx = next_var_ref[0] + 1
        next_var_ref[0] += 2
        c1 = sv2.poly_var(c_idx)
        s1 = sv2.poly_var(s_idx)
        # Exact pentagon: cos(2pi/5) = (sqrt(5)-1)/4 -> 4c^2 + 2c - 1 = 0, c > 0, s^2 + c^2 = 1, s > 0
        eqs.append(sv2.poly_const(4) * (c1 ** 2) + sv2.poly_const(2) * c1 - sv2.poly_const(1))
        eqs.append((s1 ** 2) + (c1 ** 2) - sv2.poly_const(1))
        ineqs.append((c1, sv2.INEQ_GT))
        ineqs.append((s1, sv2.INEQ_GT))
        if k == 1:
            return c1, s1
        c2 = sv2.poly_const(2) * (c1 ** 2) - sv2.poly_const(1)
        s2 = sv2.poly_const(2) * s1 * c1
        if k == 2:
            return c2, s2
        if k == 3:
            return c2, -s2
        return c1, -s1

    raise ValueError(f"Unsupported algebraic angle tag: {tag}")


def solve_assembly_mates(
    mates: Sequence[MateConstraint],
    *,
    param: str = "quaternion",
    pool: sv2.AlgPool | None = None,
    max_deg: int = sv2.FLINT_SOLVE_MAX_DEG,
) -> RigidPose:
    """Solve a 3D assembly mate system over `SO(3) x R^3` via `flint_solve` + RUR certification.

    Parameters
    ----------
    mates:
        Sequence of `planar_mate`, `coaxial_mate`, `angle_mate`, `revolute_joint`,
        and/or `prismatic_joint` constraints.
    param:
        `"quaternion"` (default, singularity-free everywhere on `SO(3)`, including 180-deg
        opposing mates!) or `"cayley"` (3-var Cayley-Rodrigues rational `SO(3)` for rotations
        away from 180-deg).
    """
    import time

    if not mates:
        raise ValueError("solve_assembly_mates requires at least one mate constraint")
    if param not in ("quaternion", "cayley"):
        raise ValueError(f"param must be 'quaternion' or 'cayley', got {param!r}")

    t0 = time.perf_counter()
    use_pool = pool if pool is not None else sv2.AlgPool()

    # Variable layout:
    #   quaternion: [0]=w, [1]=x, [2]=y, [3]=z, [4]=tx, [5]=ty, [6]=tz, [7..]=aux
    #   cayley:     [0]=cx, [1]=cy, [2]=cz, [3]=tx, [4]=ty, [5]=tz, [6..]=aux
    if param == "quaternion":
        qw, qx, qy, qz = sv2.poly_var(0), sv2.poly_var(1), sv2.poly_var(2), sv2.poly_var(3)
        qvec = (qx, qy, qz)
        tvec = (sv2.poly_var(4), sv2.poly_var(5), sv2.poly_var(6))
        next_var_ref = [7]
        R_poly = _quat_rot_matrix_poly(qw, qx, qy, qz)
        s_cayley = sv2.poly_const(1)
    else:
        cx, cy, cz = sv2.poly_var(0), sv2.poly_var(1), sv2.poly_var(2)
        cvec = (cx, cy, cz)
        tvec = (sv2.poly_var(3), sv2.poly_var(4), sv2.poly_var(5))
        next_var_ref = [6]
        s_cayley, R_poly = _cayley_rot_num_poly(cx, cy, cz)

    eqs: list[sv2.PolyExpr] = []
    ineqs: list[tuple[sv2.PolyExpr, int]] = []
    ext_fields: dict[tuple[tuple[int, ...], Fraction, Fraction], int] = {}

    if param == "quaternion":
        eqs.append(qw * qw + qx * qx + qy * qy + qz * qz - sv2.poly_const(1))

    def _add_vec_align(
        vec_b: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        vec_a_target: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
    ) -> None:
        """Exact linear-in-rotation-params encoding of `R * vec_b == vec_a_target`."""
        diff = _p_sub3(vec_b, vec_a_target)
        s_sum = _p_add3(vec_b, vec_a_target)
        if param == "quaternion":
            # Exact quaternion identity q*(0, a) = (0, b)*q:
            #   qvec . (b - a) == 0  AND  qw*(a - b) + qvec x (a + b) == 0
            # (Purely LINEAR in (w, x, y, z)!)
            e_sc = _p_dot3(qvec, _p_neg3(diff))
            e_v = _p_add3(_p_scale3(qw, diff), _p_cross3(qvec, s_sum))
            for pe in (e_sc, e_v[0], e_v[1], e_v[2]):
                if not _p_is_zero(pe):
                    eqs.append(pe)
        else:
            # Exact Cayley identity: c x (a + b) == b - a  (Purely LINEAR in (cx, cy, cz)!)
            lhs = _p_cross3(cvec, s_sum)
            rhs = _p_neg3(diff)
            e_v = _p_sub3(lhs, rhs)
            for pe in e_v:
                if not _p_is_zero(pe):
                    eqs.append(pe)

    def _add_plane_dist(
        dir_a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        orig_a: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        orig_b: tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr],
        offset_q: Fraction,
    ) -> None:
        """Exact polynomial encoding of `dir_a . (R * orig_b + t - orig_a) == offset_q`."""
        rb = _mat3_mul_p3(R_poly, orig_b)
        if param == "quaternion":
            disp = _p_sub3(_p_add3(rb, tvec), orig_a)
            pe = _p_dot3(dir_a, disp) - sv2.poly_const(offset_q)
        else:
            # Multiply through by s = 1 + |c|^2 > 0: dir_a . (R_num*orig_b + s*(t - orig_a)) - s*offset = 0
            disp = _p_add3(rb, _p_scale3(s_cayley, _p_sub3(tvec, orig_a)))
            pe = _p_dot3(dir_a, disp) - s_cayley * sv2.poly_const(offset_q)
        if not _p_is_zero(pe):
            eqs.append(pe)

    def _p_vec(v: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]) -> tuple[sv2.PolyExpr, sv2.PolyExpr, sv2.PolyExpr]:
        return _vec3_to_poly_exprs(v, ext_fields, next_var_ref, eqs, ineqs)

    def _add_roll_lock(
        axA: AxisRef,
        axB: AxisRef,
        angle_deg: Fraction,
        angle_frac: tuple[int, int] | None,
        cayley_t: Fraction | None,
    ) -> None:
        dA = _p_vec(axA.direction)
        uA = _p_vec(axA.ref_u)
        vA = _p_cross3(dA, uA)
        uB = _p_vec(axB.ref_u)
        c_rat, s_rat, tag = _exact_trig_poly_spec(angle_deg, angle_frac, cayley_t)
        if tag is None:
            assert c_rat is not None and s_rat is not None
            cp, sp = sv2.poly_const(c_rat), sv2.poly_const(s_rat)
        else:
            cp, sp = _add_trig_vars(tag, next_var_ref, eqs, ineqs)
        target_u = _p_add3(_p_scale3(cp, uA), _p_scale3(sp, vA))
        _add_vec_align(uB, target_u)

    for m in mates:
        if m.kind == "planar_mate":
            fA: PlaneRef = m.params["faceA"]
            fB: PlaneRef = m.params["faceB"]
            off: Fraction = m.params["offset"]
            anti: bool = m.params["anti_aligned"]
            nA = _p_vec(fA.normal)
            nB = _p_vec(fB.normal)
            pA = _p_vec(fA.origin)
            pB = _p_vec(fB.origin)
            _add_vec_align(nB, _p_neg3(nA) if anti else nA)
            _add_plane_dist(nA, pA, pB, off)

        elif m.kind == "parallel_mate":
            fA = m.params["faceA"]
            fB = m.params["faceB"]
            anti = m.params["anti_aligned"]
            nA = _p_vec(fA.normal)
            nB = _p_vec(fB.normal)
            _add_vec_align(nB, _p_neg3(nA) if anti else nA)

        elif m.kind == "coaxial_mate":
            axA: AxisRef = m.params["axisA"]
            axB: AxisRef = m.params["axisB"]
            aligned: bool = m.params["aligned"]
            dA = _p_vec(axA.direction)
            uA = _p_vec(axA.ref_u)
            vA = _p_cross3(dA, uA)
            dB = _p_vec(axB.direction)
            pA = _p_vec(axA.origin)
            pB = _p_vec(axB.origin)
            _add_vec_align(dB, dA if aligned else _p_neg3(dA))
            _add_plane_dist(uA, pA, pB, Fraction(0))
            _add_plane_dist(vA, pA, pB, Fraction(0))

        elif m.kind == "angle_mate":
            _add_roll_lock(
                m.params["axisA"],
                m.params["axisB"],
                m.params["angle_deg"],
                m.params["angle_frac"],
                m.params["cayley_t"],
            )

        elif m.kind == "revolute_joint":
            axA = m.params["axisA"]
            axB = m.params["axisB"]
            aligned = m.params["aligned"]
            dA = _p_vec(axA.direction)
            uA = _p_vec(axA.ref_u)
            vA = _p_cross3(dA, uA)
            dB = _p_vec(axB.direction)
            pA = _p_vec(axA.origin)
            pB = _p_vec(axB.origin)
            _add_vec_align(dB, dA if aligned else _p_neg3(dA))
            _add_plane_dist(uA, pA, pB, Fraction(0))
            _add_plane_dist(vA, pA, pB, Fraction(0))
            _add_plane_dist(dA, pA, pB, m.params["axial_offset"])
            _add_roll_lock(
                axA, axB, m.params["angle_deg"], m.params["angle_frac"], m.params["cayley_t"]
            )

        elif m.kind == "prismatic_joint":
            axA = m.params["axisA"]
            axB = m.params["axisB"]
            aligned = m.params["aligned"]
            dA = _p_vec(axA.direction)
            uA = _p_vec(axA.ref_u)
            vA = _p_cross3(dA, uA)
            dB = _p_vec(axB.direction)
            pA = _p_vec(axA.origin)
            pB = _p_vec(axB.origin)
            _add_vec_align(dB, dA if aligned else _p_neg3(dA))
            _add_plane_dist(uA, pA, pB, Fraction(0))
            _add_plane_dist(vA, pA, pB, Fraction(0))
            _add_plane_dist(dA, pA, pB, m.params["slide_dist"])
            _add_roll_lock(axA, axB, m.params["roll_deg"], None, None)

        else:
            raise ValueError(f"Unknown mate constraint kind: {m.kind!r}")

    nvars = next_var_ref[0]
    if nvars > sv2.FLINT_SOLVE_MAX_VARS:
        raise ValueError(f"Mate system uses {nvars} vars > FLINT_SOLVE_MAX_VARS ({sv2.FLINT_SOLVE_MAX_VARS})")

    # Solve ONCE via AlgPool.solve_system (flint_solve + mandatory independent RUR cert).
    # For quaternion double cover S^3 -> SO(3), antipodal roots +q and -q map to the
    # identical exact (R, t) in SO(3) x R^3; we deduplicate exact (R, t) poses and
    # fail closed if 0 poses (inconsistent), >1 distinct poses (ambiguous), or >0 DOF
    # (PositiveDimError).
    sys_obj = sv2.PolySystem(
        nvars=nvars,
        eqs=eqs,
        ineqs=ineqs,
        max_deg=max_deg,
    )
    res, imported_rows = use_pool.solve_system(sys_obj)
    if not res.roots:
        raise ValueError("3D assembly mate system has no real solution (inconsistent mates)")

    one = use_pool.rat(1)
    two = use_pool.rat(2)

    def _extract_rt(vals: tuple[sv2.AlgScalar, ...]) -> tuple[
        tuple[
            tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
            tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
            tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
        ],
        tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
        int,
    ]:
        if param == "quaternion":
            aw, ax, ay, az = vals[0], vals[1], vals[2], vals[3]
            tx, ty, tz = vals[4], vals[5], vals[6]
            rot_m = (
                (one - two * (ay * ay + az * az), two * (ax * ay - aw * az), two * (ax * az + aw * ay)),
                (two * (ax * ay + aw * az), one - two * (ax * ax + az * az), two * (ay * az - aw * ax)),
                (two * (ax * az - aw * ay), two * (ay * az + aw * ax), one - two * (ax * ax + ay * ay)),
            )
            # Canonical positive hemisphere score
            hemi = 0
            for qv in (aw, ax, ay, az):
                s = qv.sgn()
                if s != 0:
                    hemi = s
                    break
            return rot_m, (tx, ty, tz), hemi
        acx, acy, acz = vals[0], vals[1], vals[2]
        tx, ty, tz = vals[3], vals[4], vals[5]
        cx2, cy2, cz2 = acx * acx, acy * acy, acz * acz
        s = one + cx2 + cy2 + cz2
        rot_m = (
            ((one + cx2 - cy2 - cz2) / s, (two * (acx * acy - acz)) / s, (two * (acx * acz + acy)) / s),
            ((two * (acx * acy + acz)) / s, (one - cx2 + cy2 - cz2) / s, (two * (acy * acz - acx)) / s),
            ((two * (acx * acz - acy)) / s, (two * (acy * acz + acx)) / s, (one - cx2 - cy2 + cz2) / s),
        )
        return rot_m, (tx, ty, tz), 1

    def _same_pose(
        r1: tuple[tuple[sv2.AlgScalar, ...], ...],
        t1: tuple[sv2.AlgScalar, ...],
        r2: tuple[tuple[sv2.AlgScalar, ...], ...],
        t2: tuple[sv2.AlgScalar, ...],
    ) -> bool:
        for rr in range(3):
            if (t1[rr] - t2[rr]).sgn() != 0:
                return False
            for cc in range(3):
                if (r1[rr][cc] - r2[rr][cc]).sgn() != 0:
                    return False
        return True

    distinct: list[tuple[sv2.SolveRoot, Any, Any, int]] = []
    for rt, vals in zip(res.roots, imported_rows):
        if not rt.rur_certified:
            raise RuntimeError("flint_solve root failed independent RUR certification")
        rm, tv, hemi = _extract_rt(vals)
        matched = False
        for idx, (e_rt, e_rm, e_tv, e_hemi) in enumerate(distinct):
            if _same_pose(rm, tv, e_rm, e_tv):
                matched = True
                if hemi > e_hemi:
                    distinct[idx] = (rt, rm, tv, hemi)
                break
        if not matched:
            distinct.append((rt, rm, tv, hemi))

    if len(distinct) != 1:
        raise ValueError(
            f"3D assembly mate system has {len(distinct)} distinct real poses (ambiguous — add orientation mate)"
        )

    cert_root, rot, trans_vec, _ = distinct[0]
    tx, ty, tz = trans_vec
    solved_n_eqs = len(sys_obj.eqs)

    # Independent exact SO(3) check in AlgPool: R^T R == I and det(R) == +1!
    c0 = (rot[0][0], rot[1][0], rot[2][0])
    c1 = (rot[0][1], rot[1][1], rot[2][1])
    c2 = (rot[0][2], rot[1][2], rot[2][2])
    so3_ok = (
        _alg_is_one(_alg_dot3(c0, c0))
        and _alg_is_one(_alg_dot3(c1, c1))
        and _alg_is_one(_alg_dot3(c2, c2))
        and _alg_is_zero(_alg_dot3(c0, c1))
        and _alg_is_zero(_alg_dot3(c0, c2))
        and _alg_is_zero(_alg_dot3(c1, c2))
        and _alg_is_one(_alg_det3(c0, c1, c2))
    )
    if not so3_ok:
        raise RuntimeError("Solved pose failed exact SO(3) certification (R^T R = I, det = +1)")

    solve_ms = (time.perf_counter() - t0) * 1000.0
    return RigidPose(
        rot=rot,
        trans=(tx, ty, tz),
        pool=use_pool,
        param_kind=param,
        solve_root=cert_root,
        rur_certified=bool(cert_root.rur_certified),
        so3_certified=so3_ok,
        n_eqs=solved_n_eqs,
        n_vars=nvars,
        solve_ms=solve_ms,
    )


def parallel_mate(
    faceA: Union[PlaneRef, Workplane3D],
    faceB: Union[PlaneRef, Workplane3D],
    *,
    anti_aligned: bool = False,
) -> MateConstraint:
    """Exact 3D parallel normal constraint (`R * nB == ±nA`) leaving translation free."""
    return MateConstraint(
        kind="parallel_mate",
        params={
            "faceA": _coerce_plane_ref(faceA),
            "faceB": _coerce_plane_ref(faceB),
            "anti_aligned": bool(anti_aligned),
        },
    )


def coincident_mate(
    faceA: Union[PlaneRef, Workplane3D],
    faceB: Union[PlaneRef, Workplane3D],
    *,
    anti_aligned: bool = True,
) -> MateConstraint:
    """Exact flush (`offset=0`) planar coincident mate."""
    return planar_mate(faceA, faceB, offset=0, anti_aligned=anti_aligned)


def offset_mate(
    faceA: Union[PlaneRef, Workplane3D],
    faceB: Union[PlaneRef, Workplane3D],
    offset: NumberLike,
    *,
    anti_aligned: bool = True,
) -> MateConstraint:
    """Exact rational-offset planar mate."""
    return planar_mate(faceA, faceB, offset=offset, anti_aligned=anti_aligned)


# ============================================================================
# 8. Multi-Part Watertight `Assembly` (Per-Part Topology + Compound AP214 STEP)
# ============================================================================

_STEP_ENT_ID_RE = re.compile(r"#(\d+)")
_STEP_SAFE_FILE_RE = re.compile(r"[^A-Za-z0-9_.-]+")


def _escape_step_string(label: str, *, fallback: str = "part", max_len: int = 64) -> str:
    """Sanitize a label into a safe ISO-10303-21 single-quoted string payload (preserving `#`, `(`, `)`)."""
    chars = [ch for ch in str(label) if 32 <= ord(ch) <= 126 and ch != "\\"]
    cleaned = "".join(chars).strip()[:max_len]
    if not cleaned:
        cleaned = fallback
    return cleaned.replace("'", "''")


def _sanitize_step_filename(label: str) -> str:
    cleaned = _STEP_SAFE_FILE_RE.sub("_", str(label)).strip("_")
    return cleaned[:48] if cleaned else "assembly"


def _remap_step_entity_refs(rhs: str, id_map: dict[int, int], pname: str) -> str:
    """Remap `#<digits>` entity references in a STEP RHS while skipping single-quoted `'...'` strings."""
    out: list[str] = []
    n = len(rhs)
    i = 0
    while i < n:
        ch = rhs[i]
        if ch == "'":
            start = i
            i += 1
            while i < n:
                if rhs[i] == "'":
                    if i + 1 < n and rhs[i + 1] == "'":
                        i += 2
                        continue
                    i += 1
                    break
                i += 1
            out.append(rhs[start:i])
        elif ch == "#":
            j = i + 1
            while j < n and rhs[j].isdigit():
                j += 1
            if j > i + 1:
                oid = int(rhs[i + 1 : j])
                if oid not in id_map:
                    raise ValueError(f"Dangling STEP reference #{oid} in part {pname!r}")
                out.append(f"#{id_map[oid]}")
                i = j
            else:
                out.append(ch)
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _replace_msb_label(remapped: str, escaped_part: str) -> str:
    """Replace the first single-quoted string argument in `MANIFOLD_SOLID_BREP('...', #shell)`."""
    prefix = "MANIFOLD_SOLID_BREP("
    if not remapped.startswith(prefix):
        return remapped
    i = len(prefix)
    n = len(remapped)
    while i < n and remapped[i] == " ":
        i += 1
    if i < n and remapped[i] == "'":
        i += 1
        while i < n:
            if remapped[i] == "'":
                if i + 1 < n and remapped[i + 1] == "'":
                    i += 2
                    continue
                i += 1
                break
            i += 1
        return f"{prefix}'{escaped_part}'{remapped[i:]}"
    return remapped


def _extract_step_entity_refs(rhs: str) -> list[int]:
    """Return all `#<id>` entity references outside STEP single-quoted string literals."""
    refs: list[int] = []
    i = 0
    n = len(rhs)
    while i < n:
        ch = rhs[i]
        if ch == "'":
            i += 1
            while i < n:
                if rhs[i] == "'":
                    if i + 1 < n and rhs[i + 1] == "'":
                        i += 2
                        continue
                    i += 1
                    break
                i += 1
        elif ch == "#":
            j = i + 1
            while j < n and rhs[j].isdigit():
                j += 1
            if j > i + 1:
                refs.append(int(rhs[i + 1 : j]))
                i = j
            else:
                i += 1
        else:
            i += 1
    return refs


def _merge_ap214_step_parts(
    part_steps: Sequence[tuple[str, bytes]],
    assembly_name: str = "LeanQbe_Assembly",
) -> bytes:
    """Merge independent watertight AP214 STEP solids into one valid compound AP214 STEP file.

    Each part retains its own independent `CLOSED_SHELL` / `MANIFOLD_SOLID_BREP` entity graph
    (zero cross-part `shell_build_topology` seam merging), guaranteeing flush (`offset=0`)
    coaxial assemblies never suffer 4-HE non-manifold bore corruption.
    """
    if not part_steps:
        raise ValueError("Assembly requires at least one part to export STEP")

    safe_asm_str = _escape_step_string(assembly_name, fallback="LeanQbe_Assembly")
    safe_asm_file = _sanitize_step_filename(assembly_name)
    merged_entities: list[str] = []
    msb_ids: list[int] = []
    next_id = 1

    for idx, (pname, raw_bytes) in enumerate(part_steps):
        text = raw_bytes.decode("utf-8", errors="strict")
        in_data = False
        raw_entities: dict[int, str] = {}
        raw_order: list[int] = []
        solid_roots: list[int] = []
        safe_part = _escape_step_string(pname or f"part_{idx}", fallback=f"part_{idx}")

        for raw_line in text.splitlines():
            line = raw_line.strip()
            if line == "DATA;":
                in_data = True
                continue
            if line == "ENDSEC;":
                in_data = False
                continue
            if not in_data or not line.startswith("#"):
                continue
            eq_pos = line.find("=")
            if eq_pos <= 1:
                continue
            old_id = int(line[1:eq_pos])
            if old_id < 1 or old_id in raw_entities:
                raise ValueError(f"Invalid or duplicate STEP entity id #{old_id} in part {pname!r}")
            rhs = line[eq_pos + 1 :].strip()
            raw_entities[old_id] = rhs
            raw_order.append(old_id)
            if rhs.startswith("MANIFOLD_SOLID_BREP(") or rhs.startswith("BREP_WITH_VOIDS("):
                solid_roots.append(old_id)

        if not solid_roots:
            raise ValueError(f"Part {pname!r} missing MANIFOLD_SOLID_BREP entity")

        # Reachable closure of every solid root (strips per-part #1..#18 & ABSR/SDR roots cleanly)
        keep: set[int] = set()
        stack = list(solid_roots)
        while stack:
            cur = stack.pop()
            if cur in keep:
                continue
            if cur not in raw_entities:
                raise ValueError(f"Dangling STEP reference #{cur} in part {pname!r}")
            keep.add(cur)
            for ref in _extract_step_entity_refs(raw_entities[cur]):
                if ref not in keep:
                    stack.append(ref)

        id_map: dict[int, int] = {}
        part_lines: list[tuple[int, str]] = []
        for old_id in raw_order:
            if old_id not in keep:
                continue
            new_id = next_id
            next_id += 1
            id_map[old_id] = new_id
            part_lines.append((new_id, raw_entities[old_id]))

        if not part_lines:
            raise ValueError(f"Part {pname!r} produced no STEP geometry entities")

        for new_id, rhs in part_lines:
            remapped = _remap_step_entity_refs(rhs, id_map, pname)
            if remapped.startswith("MANIFOLD_SOLID_BREP("):
                remapped = _replace_msb_label(remapped, safe_part)
                msb_ids.append(new_id)
            elif remapped.startswith("BREP_WITH_VOIDS("):
                msb_ids.append(new_id)
            merged_entities.append(f"#{new_id}={remapped}")

    i = next_id
    id_app_ctx = i; i += 1
    id_app_proto = i; i += 1
    id_prod_ctx = i; i += 1
    id_prod = i; i += 1
    id_pdf = i; i += 1
    id_pdc = i; i += 1
    id_pd = i; i += 1
    id_pds = i; i += 1
    id_prpc = i; i += 1
    id_len_u = i; i += 1
    id_ang_u = i; i += 1
    id_sol_u = i; i += 1
    id_unc = i; i += 1
    id_geom_ctx = i; i += 1
    id_orig = i; i += 1
    id_dir_z = i; i += 1
    id_dir_x = i; i += 1
    id_axis = i; i += 1
    id_absr = i; i += 1
    id_sdr = i; i += 1

    items_csv = ",".join([f"#{id_axis}", *(f"#{mid}" for mid in msb_ids)])
    footer = [
        f"#{id_app_ctx}=APPLICATION_CONTEXT('core data for automotive mechanical design processes');",
        f"#{id_app_proto}=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#{id_app_ctx});",
        f"#{id_prod_ctx}=PRODUCT_CONTEXT('',#{id_app_ctx},'mechanical');",
        f"#{id_prod}=PRODUCT('{safe_asm_str}','{safe_asm_str}','',(#{id_prod_ctx}));",
        f"#{id_pdf}=PRODUCT_DEFINITION_FORMATION('','',#{id_prod});",
        f"#{id_pdc}=PRODUCT_DEFINITION_CONTEXT('part definition',#{id_app_ctx},'design');",
        f"#{id_pd}=PRODUCT_DEFINITION('design','',#{id_pdf},#{id_pdc});",
        f"#{id_pds}=PRODUCT_DEFINITION_SHAPE('','',#{id_pd});",
        f"#{id_prpc}=PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(#{id_prod}));",
        f"#{id_len_u}=( LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.) );",
        f"#{id_ang_u}=( NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.) );",
        f"#{id_sol_u}=( NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT() );",
        f"#{id_unc}=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-10),#{id_len_u},'distance_accuracy_value','confusion accuracy');",
        f"#{id_geom_ctx}=( GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#{id_unc})) GLOBAL_UNIT_ASSIGNED_CONTEXT((#{id_len_u},#{id_ang_u},#{id_sol_u})) REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY') );",
        f"#{id_orig}=CARTESIAN_POINT('',(0.,0.,0.));",
        f"#{id_dir_z}=DIRECTION('',(0.,0.,1.));",
        f"#{id_dir_x}=DIRECTION('',(1.,0.,0.));",
        f"#{id_axis}=AXIS2_PLACEMENT_3D('',#{id_orig},#{id_dir_z},#{id_dir_x});",
        f"#{id_absr}=ADVANCED_BREP_SHAPE_REPRESENTATION('{safe_asm_str}',({items_csv}),#{id_geom_ctx});",
        f"#{id_sdr}=SHAPE_DEFINITION_REPRESENTATION(#{id_pds},#{id_absr});",
    ]
    header = [
        "ISO-10303-21;",
        "HEADER;",
        f"FILE_DESCRIPTION(('LeanQbe Exact Algebraic B-Rep Multi-Part Assembly ({len(msb_ids)} solids)'),'2;1');",
        f"FILE_NAME('{safe_asm_file}.step','2026-01-01T00:00:00',('LeanQbe'),('LeanQbe'),'pybrep_query v0.3','pybrep_query','');",
        "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));",
        "ENDSEC;",
        "DATA;",
    ]
    out_text = "\n".join(header + merged_entities + footer + ["ENDSEC;", "END-ISO-10303-21;"]) + "\n"
    return out_text.encode("utf-8")


class Assembly:
    """Multi-part exact algebraic assembly preserving independent per-part topology.

    Each part is stored as an independently owned watertight `Solid` copy (cloned when
    `pose is None`, transformed into a fresh `Solid` when `pose` is provided), so caller
    solids remain safe to reuse or close independently and flush (`offset=0`) mated parts
    never merge into non-manifold 4-half-edge seams.
    """

    def __init__(self, name: str = "LeanQbe_Assembly") -> None:
        self.name = str(name)
        self._parts: list[tuple[str, pq.Solid]] = []

    def add_part(self, name: str, solid: pq.Solid, *, pose: RigidPose | None = None) -> "Assembly":
        """Add an independently owned copy of `solid` (optionally transformed by `pose`)."""
        if not isinstance(solid, pq.Solid):
            raise TypeError(f"Expected Solid, got {type(solid).__name__}")
        if pose is not None:
            placed = pose.apply(solid)
        else:
            lib = pq._get_lib()
            cloned_ptr = lib.pyb_shell_clone(solid._require_ptr())
            if not cloned_ptr:
                raise MemoryError("pyb_shell_clone failed while adding part to Assembly")
            placed = pq.Solid(cloned_ptr)
        self._parts.append((str(name), placed))
        return self

    @property
    def parts(self) -> tuple[tuple[str, pq.Solid], ...]:
        return tuple(self._parts)

    def __len__(self) -> int:
        return len(self._parts)

    def total_volume(self) -> float:
        return sum(s.stats().exact_vol for _, s in self._parts)

    def verify_all(self) -> dict[str, Any]:
        """Run `verify_shell_cert` on every independent part in the assembly."""
        reports: dict[str, Any] = {}
        all_ok = True
        for name, solid in self._parts:
            rep = po.verify_shell_cert(solid)
            reports[name] = rep
            if not rep.get("cert_ok"):
                all_ok = False
        return {"all_cert_ok": all_ok, "n_parts": len(self._parts), "parts": reports}

    def to_mesh(self, segs_per_quad: int = 16) -> pq.MeshData:
        """Merge watertight triangle meshes of all parts into a single `MeshData`."""
        if not self._parts:
            raise ValueError("Cannot mesh an empty Assembly")
        pos: list[float] = []
        nrm: list[float] = []
        fids: list[int] = []
        n_tris = 0
        wt_ok = True
        fid_offset = 0
        for _, solid in self._parts:
            md = solid.to_mesh(segs_per_quad=segs_per_quad)
            pos.extend(md.positions)
            nrm.extend(md.normals)
            fids.extend(fid + fid_offset for fid in md.face_ids)
            n_tris += md.n_tris
            wt_ok = wt_ok and md.watertight_ok
            fid_offset += (max(md.face_ids) + 1) if md.face_ids else 1
        return pq.MeshData(
            positions=pos,
            normals=nrm,
            face_ids=fids,
            n_tris=n_tris,
            watertight_ok=wt_ok,
        )

    def export_step_bytes(self) -> tuple[bytes, list[pq.StepReport]]:
        """Verify and export all parts into one compound ISO-10303-21 AP214 STEP byte buffer."""
        if not self._parts:
            raise ValueError("Cannot export STEP for an empty Assembly")
        part_steps: list[tuple[str, bytes]] = []
        reports: list[pq.StepReport] = []
        for name, solid in self._parts:
            raw, rep = solid.export_step_bytes()
            if not rep.ok:
                raise RuntimeError(f"Part {name!r} failed watertight STEP verification: {rep.fail_reason}")
            part_steps.append((name, raw))
            reports.append(rep)
        merged = _merge_ap214_step_parts(part_steps, assembly_name=self.name)
        binfo = pq.backend_info()
        if binfo.get("verified_x64_images", {}).get("step_verify"):
            fd, tmp_name = tempfile.mkstemp(prefix="pybrep_asm_", suffix=".step")
            os.close(fd)
            try:
                Path(tmp_name).write_bytes(merged)
                vrep = pq.verify_step_file_x64(tmp_name, strict=True)
                if not vrep.ok or not vrep.step_verified_x64:
                    raise RuntimeError(
                        f"Merged Assembly STEP failed live NativeBRepStepVerify --strict "
                        f"(err={vrep.x64_err_code}): {vrep.fail_reason}"
                    )
            finally:
                try:
                    os.unlink(tmp_name)
                except OSError:
                    pass
        return merged, reports

    def export_step(self, path: str | os.PathLike[str]) -> list[pq.StepReport]:
        """Write a compound ISO-10303-21 AP214 STEP file containing all independent solids."""
        raw, reports = self.export_step_bytes()
        Path(path).write_bytes(raw)
        return reports

    def close(self) -> None:
        for _, solid in self._parts:
            solid.close()
        self._parts.clear()

    def __enter__(self) -> "Assembly":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()
