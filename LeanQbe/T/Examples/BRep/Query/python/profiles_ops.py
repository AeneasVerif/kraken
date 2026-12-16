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
"""Unified `brep_profiles` Exact Algebraic CAD Operations & Verified x86-64 Telemetry.

Exposes:
  1. Unified `brep_profiles` exact algebraic operations:
     * `ProfSeg2D`, `ProfLoop2D`, `extrude_arc_profile` (mixed lines + circular arcs + circle holes)
     * `revolve` / `lathe` (360-deg & partial-angle revolution around arbitrary 3D axis)
     * `mirror` (arbitrary-plane Householder reflection, det = -1)
     * `linear_array` & `polar_array` (arbitrary-n cyclotomic via `BREP_NF_PRIMITIVE` deg <= 16)
     * `assemble`, `boolean_certified`, `verify_shell_cert`, `export_step_ap214`, `x64_telemetry`
  2. Arbitrary 3D Datum Workplanes (`Workplane3D`) & Face/Axis Extraction:
     * Exact orthonormal right-handed frames `(origin, u, v, normal)` over `Q` or `Q(theta)` (`AlgPool`)
     * `workplane_on_face(solid, face_selector)` attaching a 2D sketch plane onto ANY planar face
       (including angled faces!) with zero floating-point drift
     * `axis_of_face(solid, face_selector)` & `list_faces(solid)`
  3. Exact Algebraic 3D Assembly Mates Solver (`SO(3) x R^3` via `flint_solve` + RUR cert):
     * `PlaneRef`, `AxisRef`, `RigidPose`
     * `planar_mate(faceA, faceB, offset=0, anti_aligned=True)`
     * `coaxial_mate(axisA, axisB, aligned=True)`
     * `revolute_joint(axisA, axisB, angle=0, axial_offset=0, ...)`
     * `prismatic_joint(axisA, axisB, slide_dist=0, roll_deg=0, ...)`
     * `angle_mate(...)` & general `solve_assembly_mates(mates, param="quaternion"|"cayley")`
"""

from __future__ import annotations

import ctypes
import math
import os
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence, Union

try:
    from . import pybrep_query as pq
    from . import solve_v02 as sv2
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]
    import solve_v02 as sv2  # type: ignore[no-redef]

NumberLike = pq.NumberLike
ScalarLike = Union[NumberLike, sv2.AlgScalar]

BREP_PROF_SEG_LINE = 1
BREP_PROF_SEG_ARC = 2
BREP_PROF_LOOP_SEGMENTS = 1
BREP_PROF_LOOP_CIRCLE = 2

BREP_REVOLVE_FULL_360 = 0
BREP_REVOLVE_DEG_MUL_15 = 1
BREP_REVOLVE_CAYLEY_Q = 2

BREP_ARRAY_AUTO_UNION = 0
BREP_ARRAY_FORCE_UNION = 1
BREP_ARRAY_ASSEMBLE_ONLY = 2

BREP_SURF_PLANE = 1
BREP_SURF_CYLINDER = 2
BREP_SURF_SPHERE = 3
BREP_SURF_CONE = 4
BREP_SURF_TORUS = 5
BREP_SURF_HYPERBOLOID = 6

_SURF_KIND_NAMES = {
    BREP_SURF_PLANE: "PLANE",
    BREP_SURF_CYLINDER: "CYLINDER",
    BREP_SURF_SPHERE: "SPHERE",
    BREP_SURF_CONE: "CONE",
    BREP_SURF_TORUS: "TORUS",
    BREP_SURF_HYPERBOLOID: "HYPERBOLOID",
}


# ============================================================================
# 1. ctypes Structs & Lazy Binding for `pybrep_bridge_v03.c`
# ============================================================================


class _PybProfSeg2D(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int32),
        ("ccw", ctypes.c_int32),
        ("u0_num", ctypes.c_char_p),
        ("u0_den", ctypes.c_char_p),
        ("v0_num", ctypes.c_char_p),
        ("v0_den", ctypes.c_char_p),
        ("u1_num", ctypes.c_char_p),
        ("u1_den", ctypes.c_char_p),
        ("v1_num", ctypes.c_char_p),
        ("v1_den", ctypes.c_char_p),
        ("cu_num", ctypes.c_char_p),
        ("cu_den", ctypes.c_char_p),
        ("cv_num", ctypes.c_char_p),
        ("cv_den", ctypes.c_char_p),
        ("face_entity", ctypes.c_uint64),
    ]


class _PybProfLoop2D(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int32),
        ("is_hole", ctypes.c_int32),
        ("seg_offset", ctypes.c_uint32),
        ("n_segs", ctypes.c_uint32),
        ("cu_num", ctypes.c_char_p),
        ("cu_den", ctypes.c_char_p),
        ("cv_num", ctypes.c_char_p),
        ("cv_den", ctypes.c_char_p),
        ("r_num", ctypes.c_char_p),
        ("r_den", ctypes.c_char_p),
        ("circle_face_entity", ctypes.c_uint64),
    ]


class _PybFaceSummary(ctypes.Structure):
    _fields_ = [
        ("face_id", ctypes.c_uint32),
        ("surf_id", ctypes.c_uint32),
        ("surf_kind", ctypes.c_int32),
        ("orient", ctypes.c_int32),
        ("user_face_entity", ctypes.c_uint64),
        ("user_tag", ctypes.c_uint32),
        ("sheet_id", ctypes.c_uint32),
        ("origin", ctypes.c_double * 3),
        ("normal", ctypes.c_double * 3),
        ("e1", ctypes.c_double * 3),
        ("e2", ctypes.c_double * 3),
        ("wit_pt3", ctypes.c_double * 3),
        ("r_major", ctypes.c_double),
        ("r_minor", ctypes.c_double),
        ("z0", ctypes.c_double),
        ("z1", ctypes.c_double),
    ]


class _PybCertReportV03(ctypes.Structure):
    _fields_ = [
        ("ok", ctypes.c_int32),
        ("cond1_uv_partition_ok", ctypes.c_int32),
        ("cond2_cross_disjoint_ok", ctypes.c_int32),
        ("cond3_selection_bijection_ok", ctypes.c_int32),
        ("cond4_manifold_embedded_ok", ctypes.c_int32),
        ("cond5_infinity_orient_ok", ctypes.c_int32),
        ("used_zero_bignum_fast_path", ctypes.c_int32),
        ("verified_x64_active", ctypes.c_int32),
        ("verified_x64_calls", ctypes.c_uint64),
        ("x64_distinct_fns", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
        ("x64_fn_mask", ctypes.c_uint64),
        ("fail_reason", ctypes.c_char * 256),
    ]


_BOUND_V03_IDS: set[int] = set()


def _bind_v03_lib(lib: ctypes.CDLL) -> None:
    c_vp = ctypes.c_void_p
    c_u32 = ctypes.c_uint32
    c_i32 = ctypes.c_int32
    c_u64 = ctypes.c_uint64
    c_sz = ctypes.c_size_t
    c_cp = ctypes.c_char_p
    p_cp = ctypes.POINTER(c_cp)
    p_u32 = ctypes.POINTER(c_u32)
    p_i32 = ctypes.POINTER(c_i32)
    p_u64 = ctypes.POINTER(c_u64)
    p_alg = ctypes.POINTER(sv2._PybAlgHandle)

    lib.pyb_v03_capabilities.argtypes = []
    lib.pyb_v03_capabilities.restype = c_u32

    lib.pyb_ctx_x64_stats.argtypes = [c_vp, p_u64, p_u32, p_u64, c_cp, c_sz]
    lib.pyb_ctx_x64_stats.restype = c_i32

    lib.pyb_verify_shell_cert.argtypes = [c_vp, c_vp, c_cp, c_sz]
    lib.pyb_verify_shell_cert.restype = c_i32

    lib.pyb_make_extrude_profile_rat.argtypes = [
        p_cp, p_cp,  # origin
        p_cp, p_cp,  # u
        p_cp, p_cp,  # v
        p_cp, p_cp,  # n
        p_cp, p_cp,  # tbot
        p_cp, p_cp,  # ttop
        ctypes.POINTER(_PybProfLoop2D), c_u32,
        ctypes.POINTER(_PybProfSeg2D), c_u32,
        c_u64, c_u64, c_u32, c_u32,
        c_cp, c_sz,
    ]
    lib.pyb_make_extrude_profile_rat.restype = c_vp

    lib.pyb_make_revolve_profile_rat.argtypes = [
        p_cp, p_cp,  # orig
        p_cp, p_cp,  # r
        p_cp, p_cp,  # t
        p_cp, p_cp,  # ax
        ctypes.POINTER(_PybProfLoop2D), c_u32,
        ctypes.POINTER(_PybProfSeg2D), c_u32,
        c_i32, c_i32, c_u32, c_cp, c_cp,
        c_u64, c_u64, c_u32, c_u32,
        c_cp, c_sz,
    ]
    lib.pyb_make_revolve_profile_rat.restype = c_vp

    lib.pyb_make_mirror_plane_rat.argtypes = [
        c_vp, c_vp, p_cp, p_cp, p_cp, p_cp, c_i32, c_u64, c_cp, c_sz
    ]
    lib.pyb_make_mirror_plane_rat.restype = c_vp

    lib.pyb_make_linear_array_rat.argtypes = [
        c_vp, c_vp, c_u32, p_cp, p_cp, c_u64, c_cp, c_sz
    ]
    lib.pyb_make_linear_array_rat.restype = c_vp

    lib.pyb_make_polar_array_rat.argtypes = [
        c_vp, c_vp, p_cp, p_cp, p_cp, p_cp, c_u32, c_i32, c_i32, c_u32, c_u64, c_cp, c_sz
    ]
    lib.pyb_make_polar_array_rat.restype = c_vp

    lib.pyb_shell_assemble_v03.argtypes = [c_vp, c_vp, c_cp, c_sz]
    lib.pyb_shell_assemble_v03.restype = c_vp

    lib.pyb_boolean_op_v03.argtypes = [
        c_vp, c_vp, c_vp, c_u64, ctypes.POINTER(_PybCertReportV03)
    ]
    lib.pyb_boolean_op_v03.restype = c_vp

    lib.pyb_export_step_ap214.argtypes = [
        c_vp, c_cp, c_cp, ctypes.POINTER(pq._PybStepOut)
    ]
    lib.pyb_export_step_ap214.restype = c_i32

    lib.pyb_shell_list_faces.argtypes = [
        c_vp, ctypes.POINTER(_PybFaceSummary), c_u32, p_u32
    ]
    lib.pyb_shell_list_faces.restype = c_i32

    lib.pyb_select_planar_face_dir.argtypes = [
        c_vp, c_cp, c_cp, c_cp, c_cp, c_cp, c_cp, c_i32, c_i32, p_u32
    ]
    lib.pyb_select_planar_face_dir.restype = c_i32

    if int(lib.pyb_v03_capabilities()) & 4:
        lib.pyb_shell_transform_rigid_alg.argtypes = [
            c_vp, c_vp, p_alg, p_alg, c_cp, c_sz
        ]
        lib.pyb_shell_transform_rigid_alg.restype = c_vp

        lib.pyb_make_mirror_plane_alg.argtypes = [
            c_vp, c_vp, c_vp, p_alg, p_alg, c_i32, c_u64, c_cp, c_sz
        ]
        lib.pyb_make_mirror_plane_alg.restype = c_vp

        lib.pyb_make_linear_array_alg.argtypes = [
            c_vp, c_vp, c_vp, c_u32, p_alg, c_u64, c_cp, c_sz
        ]
        lib.pyb_make_linear_array_alg.restype = c_vp

        lib.pyb_make_polar_array_alg.argtypes = [
            c_vp, c_vp, c_vp, p_alg, p_alg, c_u32, c_i32, c_i32, c_u32, c_u64, c_cp, c_sz
        ]
        lib.pyb_make_polar_array_alg.restype = c_vp

        lib.pyb_face_exact_workplane.argtypes = [
            c_vp, c_vp, c_u32, c_i32, p_alg, p_alg, p_alg, p_alg, c_cp, c_sz
        ]
        lib.pyb_face_exact_workplane.restype = c_i32

        lib.pyb_face_exact_axis.argtypes = [
            c_vp, c_vp, c_u32, p_alg, p_alg, p_alg, p_alg, c_cp, c_sz
        ]
        lib.pyb_face_exact_axis.restype = c_i32

        lib.pyb_alg_exact_repr.argtypes = [
            c_vp, sv2._PybAlgHandle, p_u32, p_i32,
            c_cp, c_sz, c_cp, c_sz, c_cp, c_sz, c_cp, c_sz,
        ]
        lib.pyb_alg_exact_repr.restype = c_i32


def _get_v03_lib() -> ctypes.CDLL:
    lib = sv2._get_v02_lib(require_solve=True)
    lid = id(lib)
    if lid not in _BOUND_V03_IDS:
        with pq._LIB_LOCK:
            if lid not in _BOUND_V03_IDS:
                _bind_v03_lib(lib)
                _BOUND_V03_IDS.add(lid)
    return lib


def _rat_dec_bytes(val: NumberLike) -> tuple[bytes, bytes]:
    f = pq.as_rat(val)
    return str(f.numerator).encode("ascii"), str(f.denominator).encode("ascii")


def _pack_vec3_dec(vec: Sequence[NumberLike]) -> tuple[Any, Any, list[bytes]]:
    if len(vec) != 3:
        raise ValueError(f"Expected 3D vector, got length {len(vec)}")
    keep: list[bytes] = []
    nums = (ctypes.c_char_p * 3)()
    dens = (ctypes.c_char_p * 3)()
    for i in range(3):
        nb, db = _rat_dec_bytes(vec[i])
        keep.append(nb)
        keep.append(db)
        nums[i] = nb
        dens[i] = db
    return nums, dens, keep


# ============================================================================
# 2. Public Dataclasses & Telemetry
# ============================================================================


@dataclass(frozen=True)
class CertReportV03:
    """Full 5-part `brep_cert_check` report + verified x86-64 call telemetry."""

    ok: bool
    cond1_uv_partition_ok: bool
    cond2_cross_disjoint_ok: bool
    cond3_selection_bijection_ok: bool
    cond4_manifold_embedded_ok: bool
    cond5_infinity_orient_ok: bool
    used_zero_bignum_fast_path: bool
    verified_x64_active: bool
    verified_x64_calls: int
    x64_distinct_fns: int
    x64_fn_mask: int
    fail_reason: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "cond1_uv_partition_ok": self.cond1_uv_partition_ok,
            "cond2_cross_disjoint_ok": self.cond2_cross_disjoint_ok,
            "cond3_selection_bijection_ok": self.cond3_selection_bijection_ok,
            "cond4_manifold_embedded_ok": self.cond4_manifold_embedded_ok,
            "cond5_infinity_orient_ok": self.cond5_infinity_orient_ok,
            "used_zero_bignum_fast_path": self.used_zero_bignum_fast_path,
            "verified_x64_active": self.verified_x64_active,
            "verified_x64_calls": self.verified_x64_calls,
            "x64_distinct_fns": self.x64_distinct_fns,
            "x64_fn_mask": self.x64_fn_mask,
            "fail_reason": self.fail_reason,
        }


@dataclass(frozen=True)
class FaceSummary:
    """Inspectable summary of one B-Rep face."""

    face_id: int
    surf_id: int
    surf_kind: int
    surf_kind_name: str
    orient: int
    user_face_entity: int
    user_tag: int
    sheet_id: int
    origin: tuple[float, float, float]
    normal: tuple[float, float, float]
    e1: tuple[float, float, float]
    e2: tuple[float, float, float]
    wit_pt3: tuple[float, float, float]
    r_major: float
    r_minor: float
    z0: float
    z1: float


@dataclass(frozen=True)
class ProfSeg2D:
    """Exact 2D profile segment (line or circular arc) for `brep_profiles`."""

    kind: int
    u0: Fraction
    v0: Fraction
    u1: Fraction
    v1: Fraction
    cu: Fraction = Fraction(0)
    cv: Fraction = Fraction(0)
    ccw: bool = True
    face_entity: int = 0

    @classmethod
    def line(
        cls,
        u0: NumberLike,
        v0: NumberLike,
        u1: NumberLike,
        v1: NumberLike,
        *,
        face_entity: int = 0,
    ) -> "ProfSeg2D":
        pu0, pv0 = pq.as_rat(u0), pq.as_rat(v0)
        pu1, pv1 = pq.as_rat(u1), pq.as_rat(v1)
        if pu0 == pu1 and pv0 == pv1:
            raise ValueError("Degenerate zero-length line segment")
        return cls(
            kind=BREP_PROF_SEG_LINE,
            u0=pu0,
            v0=pv0,
            u1=pu1,
            v1=pv1,
            face_entity=int(face_entity),
        )

    @classmethod
    def arc(
        cls,
        u0: NumberLike,
        v0: NumberLike,
        u1: NumberLike,
        v1: NumberLike,
        cu: NumberLike,
        cv: NumberLike,
        *,
        ccw: bool = True,
        face_entity: int = 0,
    ) -> "ProfSeg2D":
        pu0, pv0 = pq.as_rat(u0), pq.as_rat(v0)
        pu1, pv1 = pq.as_rat(u1), pq.as_rat(v1)
        pcu, pcv = pq.as_rat(cu), pq.as_rat(cv)
        r0sq = (pu0 - pcu) ** 2 + (pv0 - pcv) ** 2
        r1sq = (pu1 - pcu) ** 2 + (pv1 - pcv) ** 2
        if r0sq <= 0:
            raise ValueError("Arc radius must be strictly positive")
        if r0sq != r1sq:
            raise ValueError(
                f"Arc endpoints not equidistant from center: r0^2={r0sq} != r1^2={r1sq}"
            )
        return cls(
            kind=BREP_PROF_SEG_ARC,
            u0=pu0,
            v0=pv0,
            u1=pu1,
            v1=pv1,
            cu=pcu,
            cv=pcv,
            ccw=bool(ccw),
            face_entity=int(face_entity),
        )


@dataclass(frozen=True)
class ProfLoop2D:
    """Exact 2D closed profile loop (mixed lines+arcs or full circle)."""

    kind: int
    is_hole: bool = False
    segs: tuple[ProfSeg2D, ...] = ()
    cu: Fraction = Fraction(0)
    cv: Fraction = Fraction(0)
    radius: Fraction = Fraction(0)
    circle_face_entity: int = 0

    @classmethod
    def segments(cls, segs: Sequence[ProfSeg2D], *, is_hole: bool = False) -> "ProfLoop2D":
        if not segs:
            raise ValueError("Segment loop must contain at least one segment")
        return cls(kind=BREP_PROF_LOOP_SEGMENTS, is_hole=bool(is_hole), segs=tuple(segs))

    @classmethod
    def circle(
        cls,
        cu: NumberLike,
        cv: NumberLike,
        radius: NumberLike,
        *,
        is_hole: bool = False,
        face_entity: int = 0,
    ) -> "ProfLoop2D":
        r = pq.as_rat(radius)
        if r <= 0:
            raise ValueError("Circle radius must be strictly positive")
        return cls(
            kind=BREP_PROF_LOOP_CIRCLE,
            is_hole=bool(is_hole),
            cu=pq.as_rat(cu),
            cv=pq.as_rat(cv),
            radius=r,
            circle_face_entity=int(face_entity),
        )

    @classmethod
    def polygon(
        cls,
        pts: Sequence[tuple[NumberLike, NumberLike]],
        *,
        is_hole: bool = False,
        face_entity_base: int = 0,
    ) -> "ProfLoop2D":
        if len(pts) < 3:
            raise ValueError("Polygon loop requires at least 3 vertices")
        rpts = [(pq.as_rat(x), pq.as_rat(y)) for x, y in pts]
        segs = []
        n = len(rpts)
        for i in range(n):
            u0, v0 = rpts[i]
            u1, v1 = rpts[(i + 1) % n]
            ent = (face_entity_base + i) if face_entity_base else 0
            segs.append(ProfSeg2D.line(u0, v0, u1, v1, face_entity=ent))
        return cls.segments(segs, is_hole=is_hole)

    @classmethod
    def rounded_rect(
        cls,
        width: NumberLike,
        height: NumberLike,
        corner_radius: NumberLike,
        *,
        cx: NumberLike = 0,
        cy: NumberLike = 0,
        is_hole: bool = False,
        face_entity_base: int = 0,
    ) -> "ProfLoop2D":
        w, h, r = pq.as_rat(width), pq.as_rat(height), pq.as_rat(corner_radius)
        ocx, ocy = pq.as_rat(cx), pq.as_rat(cy)
        if w <= 0 or h <= 0 or r <= 0 or 2 * r >= w or 2 * r >= h:
            raise ValueError("Invalid rounded_rect dimensions")
        hw, hh = w / 2, h / 2
        x0, x1 = ocx - hw, ocx + hw
        y0, y1 = ocy - hh, ocy + hh
        b = int(face_entity_base)
        segs = [
            ProfSeg2D.line(x0 + r, y0, x1 - r, y0, face_entity=b + 1 if b else 0),
            ProfSeg2D.arc(x1 - r, y0, x1, y0 + r, x1 - r, y0 + r, ccw=True, face_entity=b + 2 if b else 0),
            ProfSeg2D.line(x1, y0 + r, x1, y1 - r, face_entity=b + 3 if b else 0),
            ProfSeg2D.arc(x1, y1 - r, x1 - r, y1, x1 - r, y1 - r, ccw=True, face_entity=b + 4 if b else 0),
            ProfSeg2D.line(x1 - r, y1, x0 + r, y1, face_entity=b + 5 if b else 0),
            ProfSeg2D.arc(x0 + r, y1, x0, y1 - r, x0 + r, y1 - r, ccw=True, face_entity=b + 6 if b else 0),
            ProfSeg2D.line(x0, y1 - r, x0, y0 + r, face_entity=b + 7 if b else 0),
            ProfSeg2D.arc(x0, y0 + r, x0 + r, y0, x0 + r, y0 + r, ccw=True, face_entity=b + 8 if b else 0),
        ]
        return cls.segments(segs, is_hole=is_hole)


def _pack_prof_loops(loops: Sequence[ProfLoop2D]) -> tuple[Any, int, Any, int, list[bytes]]:
    if not loops:
        raise ValueError("Profile must contain at least one outer loop")
    keep: list[bytes] = []
    c_loops = (_PybProfLoop2D * len(loops))()
    flat_segs: list[ProfSeg2D] = []
    for i, lp in enumerate(loops):
        if lp.kind == BREP_PROF_LOOP_SEGMENTS:
            off = len(flat_segs)
            flat_segs.extend(lp.segs)
            c_loops[i] = _PybProfLoop2D(
                kind=BREP_PROF_LOOP_SEGMENTS,
                is_hole=1 if lp.is_hole else 0,
                seg_offset=off,
                n_segs=len(lp.segs),
                cu_num=b"0",
                cu_den=b"1",
                cv_num=b"0",
                cv_den=b"1",
                r_num=b"0",
                r_den=b"1",
                circle_face_entity=0,
            )
        elif lp.kind == BREP_PROF_LOOP_CIRCLE:
            cun, cud = _rat_dec_bytes(lp.cu)
            cvn, cvd = _rat_dec_bytes(lp.cv)
            rn, rd = _rat_dec_bytes(lp.radius)
            keep.extend([cun, cud, cvn, cvd, rn, rd])
            c_loops[i] = _PybProfLoop2D(
                kind=BREP_PROF_LOOP_CIRCLE,
                is_hole=1 if lp.is_hole else 0,
                seg_offset=0,
                n_segs=0,
                cu_num=cun,
                cu_den=cud,
                cv_num=cvn,
                cv_den=cvd,
                r_num=rn,
                r_den=rd,
                circle_face_entity=int(lp.circle_face_entity),
            )
        else:
            raise ValueError(f"Unknown ProfLoop2D kind {lp.kind}")

    n_segs = len(flat_segs)
    if n_segs > 0:
        c_segs = (_PybProfSeg2D * n_segs)()
        for idx, s in enumerate(flat_segs):
            u0n, u0d = _rat_dec_bytes(s.u0)
            v0n, v0d = _rat_dec_bytes(s.v0)
            u1n, u1d = _rat_dec_bytes(s.u1)
            v1n, v1d = _rat_dec_bytes(s.v1)
            cun, cud = _rat_dec_bytes(s.cu)
            cvn, cvd = _rat_dec_bytes(s.cv)
            keep.extend([u0n, u0d, v0n, v0d, u1n, u1d, v1n, v1d, cun, cud, cvn, cvd])
            c_segs[idx] = _PybProfSeg2D(
                kind=int(s.kind),
                ccw=1 if s.ccw else 0,
                u0_num=u0n,
                u0_den=u0d,
                v0_num=v0n,
                v0_den=v0d,
                u1_num=u1n,
                u1_den=u1d,
                v1_num=v1n,
                v1_den=v1d,
                cu_num=cun,
                cu_den=cud,
                cv_num=cvn,
                cv_den=cvd,
                face_entity=int(s.face_entity),
            )
    else:
        c_segs = None
    return c_loops, len(loops), c_segs, n_segs, keep


# ============================================================================
# 3. Exact Algebraic Vector Helpers (`AlgPool` / `Fraction`)
# ============================================================================


def _alg_exact_repr(s: sv2.AlgScalar) -> dict[str, Any]:
    lib = _get_v03_lib()
    deg = ctypes.c_uint32(0)
    is_rat = ctypes.c_int32(0)
    mp_buf = ctypes.create_string_buffer(2048)
    lo_buf = ctypes.create_string_buffer(512)
    hi_buf = ctypes.create_string_buffer(512)
    c_buf = ctypes.create_string_buffer(4096)
    ok = lib.pyb_alg_exact_repr(
        s._pool._require_ptr(),
        s._handle,
        ctypes.byref(deg),
        ctypes.byref(is_rat),
        mp_buf, len(mp_buf),
        lo_buf, len(lo_buf),
        hi_buf, len(hi_buf),
        c_buf, len(c_buf),
    )
    if not ok:
        raise RuntimeError("pyb_alg_exact_repr failed")

    def _parse_frac(txt: str) -> Fraction:
        if "/" in txt:
            a, b = txt.split("/", 1)
            return Fraction(int(a), int(b))
        return Fraction(int(txt), 1)

    mp_str = mp_buf.value.decode("ascii")
    mp = tuple(int(x) for x in mp_str.split(",") if x)
    coeffs_str = c_buf.value.decode("ascii")
    coeffs = tuple(_parse_frac(x) for x in coeffs_str.split(",") if x)
    return {
        "deg": int(deg.value),
        "is_pure_rat": bool(is_rat.value),
        "minpoly": mp,
        "theta_lo": _parse_frac(lo_buf.value.decode("ascii")),
        "theta_hi": _parse_frac(hi_buf.value.decode("ascii")),
        "coeffs": coeffs,
    }


def _alg_try_as_rat(s: sv2.AlgScalar) -> Fraction | None:
    rep = _alg_exact_repr(s)
    if rep["is_pure_rat"]:
        return rep["coeffs"][0]
    return None


def _ensure_alg_vec3(
    vec: Sequence[ScalarLike],
    pool: sv2.AlgPool,
) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
    if len(vec) != 3:
        raise ValueError(f"Expected 3D vector, got length {len(vec)}")
    out: list[sv2.AlgScalar] = []
    for x in vec:
        if isinstance(x, sv2.AlgScalar):
            if x._pool is not pool:
                rep = _alg_exact_repr(x)
                if rep["is_pure_rat"]:
                    out.append(pool.rat(rep["coeffs"][0]))
                else:
                    raise ValueError("AlgScalar belongs to a different AlgPool")
            else:
                out.append(x)
        else:
            out.append(pool.rat(x))
    return out[0], out[1], out[2]


def _vec3_try_as_rat(
    v: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> tuple[Fraction, Fraction, Fraction] | None:
    r0 = _alg_try_as_rat(v[0])
    if r0 is None:
        return None
    r1 = _alg_try_as_rat(v[1])
    if r1 is None:
        return None
    r2 = _alg_try_as_rat(v[2])
    if r2 is None:
        return None
    return (r0, r1, r2)


def _alg_dot3(
    a: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    b: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> sv2.AlgScalar:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _alg_cross3(
    a: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    b: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _alg_add3(
    a: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    b: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _alg_sub3(
    a: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    b: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _alg_scale3(
    s: sv2.AlgScalar,
    v: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
    return (s * v[0], s * v[1], s * v[2])


def _alg_normalize3(
    v: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar]:
    n2 = _alg_dot3(v, v)
    if n2.sgn() <= 0:
        raise ValueError("Cannot normalize zero 3D vector")
    ln = n2.sqrt()
    return (v[0] / ln, v[1] / ln, v[2] / ln)


def _alg_det3(
    u: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    v: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
    n: tuple[sv2.AlgScalar, sv2.AlgScalar, sv2.AlgScalar],
) -> sv2.AlgScalar:
    return _alg_dot3(u, _alg_cross3(v, n))


def _alg_is_zero(s: sv2.AlgScalar) -> bool:
    return s.sgn() == 0


def _alg_is_one(s: sv2.AlgScalar) -> bool:
    return (s - s._pool.rat(1)).sgn() == 0


# ============================================================================
# 4. Verified x86-64 Telemetry, Shell Cert, Assembly & Certified Booleans
# ============================================================================


def v03_capabilities() -> dict[str, Any]:
    lib = _get_v03_lib()
    c = int(lib.pyb_v03_capabilities())
    return {
        "raw": c,
        "profiles_active": bool(c & 1),
        "verified_x64_active": bool(c & 2),
        "flint_solve_active": bool(c & 4),
        "primitive_shell_lift_active": bool(c & 8),
    }


def x64_telemetry() -> dict[str, Any]:
    """Return live verified x86-64 call counters for the active thread's `BrepCtx`."""
    lib = _get_v03_lib()
    ctx = pq._get_ctx()
    total = ctypes.c_uint64(0)
    distinct = ctypes.c_uint32(0)
    mask = ctypes.c_uint64(0)
    buf = ctypes.create_string_buffer(512)
    if not lib.pyb_ctx_x64_stats(
        ctx, ctypes.byref(total), ctypes.byref(distinct), ctypes.byref(mask), buf, len(buf)
    ):
        raise RuntimeError("pyb_ctx_x64_stats failed")
    return {
        "verified_x64_linked": bool(int(lib.pyb_v03_capabilities()) & 2),
        "total_calls": int(total.value),
        "distinct_fns": int(distinct.value),
        "fn_mask": int(mask.value),
        "summary": buf.value.decode("utf-8", errors="replace"),
    }


def verify_shell_cert(solid: pq.Solid) -> dict[str, Any]:
    """Certify surface algebra, 2-manifold involution, x86-64 sheet topo, & watertight mesh."""
    lib = _get_v03_lib()
    ctx = pq._get_ctx()
    err = ctypes.create_string_buffer(256)
    ok = int(lib.pyb_verify_shell_cert(ctx, solid._require_ptr(), err, len(err)))
    tel = x64_telemetry()
    if not ok:
        reason = err.value.decode("utf-8", errors="replace") or "shell cert verification failed"
        raise pq.BooleanError(reason)
    return {
        "cert_ok": True,
        "verified_x64_linked": tel["verified_x64_linked"],
        "x64_total_calls": tel["total_calls"],
        "x64_distinct_fns": tel["distinct_fns"],
    }


def boolean_certified(
    a: pq.Solid,
    b: pq.Solid,
    op: int,
) -> tuple[pq.Solid, CertReportV03]:
    """Run fail-closed exact CSG Boolean with automatic `BREP_NF_PRIMITIVE` lifting & 5-part cert."""
    lib = _get_v03_lib()
    ctx = pq._get_ctx()
    rep = _PybCertReportV03()
    ptr = lib.pyb_boolean_op_v03(ctx, a._require_ptr(), b._require_ptr(), int(op), ctypes.byref(rep))
    cert = CertReportV03(
        ok=bool(rep.ok),
        cond1_uv_partition_ok=bool(rep.cond1_uv_partition_ok),
        cond2_cross_disjoint_ok=bool(rep.cond2_cross_disjoint_ok),
        cond3_selection_bijection_ok=bool(rep.cond3_selection_bijection_ok),
        cond4_manifold_embedded_ok=bool(rep.cond4_manifold_embedded_ok),
        cond5_infinity_orient_ok=bool(rep.cond5_infinity_orient_ok),
        used_zero_bignum_fast_path=bool(rep.used_zero_bignum_fast_path),
        verified_x64_active=bool(rep.verified_x64_active),
        verified_x64_calls=int(rep.verified_x64_calls),
        x64_distinct_fns=int(rep.x64_distinct_fns),
        x64_fn_mask=int(rep.x64_fn_mask),
        fail_reason=rep.fail_reason.decode("utf-8", errors="replace"),
    )
    if not ptr or not cert.ok:
        raise pq.BooleanError(cert.fail_reason or "boolean_certified failed closed")
    return pq.Solid(ptr), cert


def assemble(*solids: pq.Solid) -> pq.Solid:
    """Assemble multiple disjoint solids into one exact multi-sheet `Solid` (joins up to deg 16)."""
    if not solids:
        raise ValueError("assemble() requires at least one Solid")
    if len(solids) == 1:
        return solids[0].clone()
    lib = _get_v03_lib()
    err = ctypes.create_string_buffer(256)
    acc = solids[0]
    owns_acc = False
    try:
        for nxt in solids[1:]:
            ptr = lib.pyb_shell_assemble_v03(
                acc._require_ptr(), nxt._require_ptr(), err, len(err)
            )
            if not ptr:
                reason = err.value.decode("utf-8", errors="replace") or "assemble failed"
                raise RuntimeError(reason)
            if owns_acc:
                acc.close()
            acc = pq.Solid(ptr)
            owns_acc = True
        owns_acc = False
        return acc
    finally:
        if owns_acc:
            acc.close()


def export_step_ap214(
    solid: pq.Solid,
    path: str | os.PathLike[str],
    product_name: str = "PyBRepAssembly",
) -> pq.StepReport:
    """Export exact multi-sheet AP214 STEP with complete root entities + watertight check."""
    lib = _get_v03_lib()
    out_path = os.fspath(path)
    rep = pq._PybStepOut()
    lib.pyb_export_step_ap214(
        solid._require_ptr(),
        out_path.encode("utf-8"),
        product_name.encode("utf-8"),
        ctypes.byref(rep),
    )
    return pq.StepReport(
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
        schema="ap214",
        x64_err_code=int(rep.x64_err_code),
    )


def transform_rigid_alg(
    solid: pq.Solid,
    rot_rows: Sequence[Sequence[ScalarLike]],
    trans: Sequence[ScalarLike],
    *,
    pool: sv2.AlgPool | None = None,
) -> pq.Solid:
    """Apply exact certified `SO(3) x R^3` rigid transformation (`det=+1, R^T R=I`) to `solid`."""
    if len(rot_rows) != 3 or any(len(r) != 3 for r in rot_rows):
        raise ValueError("rot_rows must be a 3x3 matrix")
    if len(trans) != 3:
        raise ValueError("trans must be a 3-vector")

    own_pool = pool is None
    if own_pool:
        # Try to reuse an existing AlgScalar's pool if any entry is an AlgScalar
        for row in rot_rows:
            for el in row:
                if isinstance(el, sv2.AlgScalar):
                    pool = el._pool
                    own_pool = False
                    break
            if pool is not None:
                break
        if pool is None:
            for el in trans:
                if isinstance(el, sv2.AlgScalar):
                    pool = el._pool
                    own_pool = False
                    break
        if pool is None:
            pool = sv2.AlgPool()

    assert pool is not None
    try:
        r_arr = (sv2._PybAlgHandle * 9)()
        for r in range(3):
            for c in range(3):
                el = rot_rows[r][c]
                s = el if isinstance(el, sv2.AlgScalar) else pool.rat(el)
                r_arr[r * 3 + c] = s._handle
        t_arr = (sv2._PybAlgHandle * 3)()
        for i in range(3):
            el = trans[i]
            s = el if isinstance(el, sv2.AlgScalar) else pool.rat(el)
            t_arr[i] = s._handle

        lib = _get_v03_lib()
        err = ctypes.create_string_buffer(256)
        ptr = lib.pyb_shell_transform_rigid_alg(
            pool._require_ptr(), solid._require_ptr(), r_arr, t_arr, err, len(err)
        )
        if not ptr:
            reason = err.value.decode("utf-8", errors="replace") or "rigid transform failed"
            raise ValueError(reason)
        return pq.Solid(ptr)
    finally:
        if own_pool:
            pool.close()



# ============================================================================
# 6. Unified `brep_profiles` First-Class Python Operations
# ============================================================================


def extrude_arc_profile(
    loops: Sequence[ProfLoop2D],
    height: NumberLike,
    *,
    workplane: Workplane3D | None = None,
    z0: NumberLike = 0,
    bot_face_entity: int = 0,
    top_face_entity: int = 0,
    user_color: int = 0,
    user_tag: int = 0,
) -> pq.Solid:
    """Exact 3D extrusion of mixed line + circular-arc + hole-circle 2D profiles on any `Workplane3D`."""
    h = pq.as_rat(height)
    if h == 0:
        raise ValueError("extrude_arc_profile height must be non-zero")
    rz0 = pq.as_rat(z0)
    rz1 = rz0 + h
    if rz1 < rz0:
        rz0, rz1 = rz1, rz0

    lib = _get_v03_lib()
    c_loops, n_loops, c_segs, n_segs, keep_l = _pack_prof_loops(loops)
    err = ctypes.create_string_buffer(256)

    if workplane is None or workplane.is_rational:
        if workplane is None:
            orig_r = (Fraction(0), Fraction(0), Fraction(0))
            u_r = (Fraction(1), Fraction(0), Fraction(0))
            v_r = (Fraction(0), Fraction(1), Fraction(0))
            n_r = (Fraction(0), Fraction(0), Fraction(1))
        else:
            orig_r = _vec3_try_as_rat(workplane.origin)  # type: ignore[assignment]
            u_r = _vec3_try_as_rat(workplane.u)  # type: ignore[assignment]
            v_r = _vec3_try_as_rat(workplane.v)  # type: ignore[assignment]
            n_r = _vec3_try_as_rat(workplane.normal)  # type: ignore[assignment]
        tbot_r = tuple(rz0 * n_r[i] for i in range(3))
        ttop_r = tuple(rz1 * n_r[i] for i in range(3))

        on, od, k0 = _pack_vec3_dec(orig_r)
        un, ud, k1 = _pack_vec3_dec(u_r)
        vn, vd, k2 = _pack_vec3_dec(v_r)
        nn, nd, k3 = _pack_vec3_dec(n_r)
        bn, bd, k4 = _pack_vec3_dec(tbot_r)
        tn, td, k5 = _pack_vec3_dec(ttop_r)
        _keep = (keep_l, k0, k1, k2, k3, k4, k5)
        ptr = lib.pyb_make_extrude_profile_rat(
            on, od, un, ud, vn, vd, nn, nd, bn, bd, tn, td,
            c_loops, n_loops, c_segs, n_segs,
            int(bot_face_entity), int(top_face_entity), int(user_color), int(user_tag),
            err, len(err),
        )
        del _keep
        if not ptr:
            raise ValueError(err.value.decode("utf-8", errors="replace") or "extrude_arc_profile failed")
        return pq.Solid(ptr)

    # General algebraic Workplane3D: build exact profile in local XY, then apply exact SO(3) x R^3!
    local = extrude_arc_profile(
        loops,
        rz1 - rz0,
        workplane=None,
        z0=rz0,
        bot_face_entity=bot_face_entity,
        top_face_entity=top_face_entity,
        user_color=user_color,
        user_tag=user_tag,
    )
    try:
        return workplane.place(local)
    finally:
        local.close()


def _req_u32(val: Any, name: str, *, min_val: int = 0, max_val: int = 0xFFFFFFFF) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be a non-bool integer, got {type(val).__name__}")
    if val < min_val or val > max_val:
        raise ValueError(f"{name} out of range [{min_val}, {max_val}]: {val}")
    return val


def _req_i32(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be a non-bool integer, got {type(val).__name__}")
    if val < -(1 << 31) or val > (1 << 31) - 1:
        raise ValueError(f"{name} overflows int32_t: {val}")
    return val


def revolve(
    loops: Sequence[ProfLoop2D],
    *,
    angle_deg: NumberLike = 360,
    axis_origin: Sequence[NumberLike] = (0, 0, 0),
    r_vec: Sequence[NumberLike] = (1, 0, 0),
    t_vec: Sequence[NumberLike] = (0, 1, 0),
    axis_vec: Sequence[NumberLike] = (0, 0, 1),
    workplane: Workplane3D | None = None,
    cayley_quads: int | None = None,
    cayley_t: NumberLike | None = None,
    start_cap_entity: int = 0,
    end_cap_entity: int = 0,
    user_color: int = 0,
    user_tag: int = 0,
) -> pq.Solid:
    """Exact 3D revolution / lathe (`GroupLathe` 360-deg or partial angle) of 2D `(r >= 0, z)` loops."""
    start_cap_entity = _req_u32(start_cap_entity, "start_cap_entity", max_val=(1 << 64) - 1)
    end_cap_entity = _req_u32(end_cap_entity, "end_cap_entity", max_val=(1 << 64) - 1)
    user_color = _req_u32(user_color, "user_color")
    user_tag = _req_u32(user_tag, "user_tag")
    if cayley_quads is not None or cayley_t is not None:
        ang_kind = BREP_REVOLVE_CAYLEY_Q
        deg_mul_15 = 0
        q_quads = 0 if cayley_quads is None else _req_u32(cayley_quads, "cayley_quads", max_val=3)
        tr_n, tr_d = _rat_dec_bytes(0 if cayley_t is None else cayley_t)
    else:
        ang_r = pq.as_rat(angle_deg)
        if ang_r <= 0 or ang_r > 360:
            raise ValueError(f"Revolve angle_deg must be in (0, 360], got {angle_deg}")
        if ang_r == 360:
            ang_kind = BREP_REVOLVE_FULL_360
            deg_mul_15 = 24
            q_quads = 0
            tr_n, tr_d = b"0", b"1"
        elif (ang_r / 15).denominator == 1:
            ang_kind = BREP_REVOLVE_DEG_MUL_15
            deg_mul_15 = int(ang_r / 15)
            q_quads = 0
            tr_n, tr_d = b"0", b"1"
        else:
            # Exact Cayley rational fallback for non-15-deg angles
            q_quads = int(float(ang_r) // 90.0)
            rem = float(ang_r) - 90.0 * q_quads
            t_approx = math.tan(math.radians(rem * 0.5))
            t_rat = Fraction(t_approx).limit_denominator(1000000)
            ang_kind = BREP_REVOLVE_CAYLEY_Q
            deg_mul_15 = 0
            tr_n, tr_d = _rat_dec_bytes(t_rat)

    if workplane is not None and not workplane.is_rational:
        local = revolve(
            loops,
            angle_deg=angle_deg,
            workplane=None,
            cayley_quads=cayley_quads,
            cayley_t=cayley_t,
            start_cap_entity=start_cap_entity,
            end_cap_entity=end_cap_entity,
            user_color=user_color,
            user_tag=user_tag,
        )
        try:
            return workplane.place(local)
        finally:
            local.close()

    if workplane is not None:
        orig_use = _vec3_try_as_rat(workplane.origin)
        r_use = _vec3_try_as_rat(workplane.u)
        t_use = _vec3_try_as_rat(workplane.v)
        ax_use = _vec3_try_as_rat(workplane.normal)
        assert orig_use and r_use and t_use and ax_use
    else:
        orig_use = tuple(pq.as_rat(x) for x in axis_origin)  # type: ignore[assignment]
        r_use = tuple(pq.as_rat(x) for x in r_vec)  # type: ignore[assignment]
        t_use = tuple(pq.as_rat(x) for x in t_vec)  # type: ignore[assignment]
        ax_use = tuple(pq.as_rat(x) for x in axis_vec)  # type: ignore[assignment]

    lib = _get_v03_lib()
    c_loops, n_loops, c_segs, n_segs, keep_l = _pack_prof_loops(loops)
    on, od, k0 = _pack_vec3_dec(orig_use)
    rn, rd, k1 = _pack_vec3_dec(r_use)
    tn, td, k2 = _pack_vec3_dec(t_use)
    an, ad, k3 = _pack_vec3_dec(ax_use)
    err = ctypes.create_string_buffer(256)
    _keep = (keep_l, k0, k1, k2, k3, tr_n, tr_d)
    ptr = lib.pyb_make_revolve_profile_rat(
        on, od, rn, rd, tn, td, an, ad,
        c_loops, n_loops, c_segs, n_segs,
        int(ang_kind), int(deg_mul_15), int(q_quads), tr_n, tr_d,
        int(start_cap_entity), int(end_cap_entity), int(user_color), int(user_tag),
        err, len(err),
    )
    del _keep
    if not ptr:
        raise ValueError(err.value.decode("utf-8", errors="replace") or "revolve failed")
    return pq.Solid(ptr)


lathe = revolve


def mirror(
    solid: pq.Solid,
    plane_pt: Sequence[ScalarLike],
    plane_n: Sequence[ScalarLike],
    *,
    include_original: bool = False,
    flags: int = BREP_ARRAY_AUTO_UNION,
) -> pq.Solid:
    """Exact arbitrary-plane Householder reflection (`det = -1`) restoring right-handed frames."""
    lib = _get_v03_lib()
    ctx = pq._get_ctx()
    err = ctypes.create_string_buffer(256)

    has_alg = any(isinstance(x, sv2.AlgScalar) for x in (*plane_pt, *plane_n))
    if not has_alg:
        pn, pd, k0 = _pack_vec3_dec(plane_pt)  # type: ignore[arg-type]
        nn, nd, k1 = _pack_vec3_dec(plane_n)  # type: ignore[arg-type]
        _keep = (k0, k1)
        ptr = lib.pyb_make_mirror_plane_rat(
            ctx, solid._require_ptr(), pn, pd, nn, nd,
            1 if include_original else 0, int(flags), err, len(err),
        )
        del _keep
    else:
        pool = next(x._pool for x in (*plane_pt, *plane_n) if isinstance(x, sv2.AlgScalar))
        pa = _ensure_alg_vec3(plane_pt, pool)
        na = _ensure_alg_vec3(plane_n, pool)
        p_arr = (sv2._PybAlgHandle * 3)(pa[0]._handle, pa[1]._handle, pa[2]._handle)
        n_arr = (sv2._PybAlgHandle * 3)(na[0]._handle, na[1]._handle, na[2]._handle)
        ptr = lib.pyb_make_mirror_plane_alg(
            ctx, pool._require_ptr(), solid._require_ptr(), p_arr, n_arr,
            1 if include_original else 0, int(flags), err, len(err),
        )
    if not ptr:
        raise ValueError(err.value.decode("utf-8", errors="replace") or "mirror failed")
    return pq.Solid(ptr)


def linear_array(
    solid: pq.Solid,
    count: int,
    step: Sequence[ScalarLike],
    *,
    flags: int = BREP_ARRAY_AUTO_UNION,
) -> pq.Solid:
    """Exact native linear array of `count` copies translated by `k * step`."""
    count = _req_u32(count, "count", min_val=1, max_val=1024)
    flags = _req_u32(flags, "flags", max_val=(1 << 64) - 1)
    lib = _get_v03_lib()
    ctx = pq._get_ctx()
    err = ctypes.create_string_buffer(256)
    has_alg = any(isinstance(x, sv2.AlgScalar) for x in step)
    if not has_alg:
        sn, sd, k0 = _pack_vec3_dec(step)  # type: ignore[arg-type]
        ptr = lib.pyb_make_linear_array_rat(
            ctx, solid._require_ptr(), int(count), sn, sd, int(flags), err, len(err)
        )
        del k0
    else:
        pool = next(x._pool for x in step if isinstance(x, sv2.AlgScalar))
        sa = _ensure_alg_vec3(step, pool)
        s_arr = (sv2._PybAlgHandle * 3)(sa[0]._handle, sa[1]._handle, sa[2]._handle)
        ptr = lib.pyb_make_linear_array_alg(
            ctx, pool._require_ptr(), solid._require_ptr(), int(count), s_arr,
            int(flags), err, len(err),
        )
    if not ptr:
        raise ValueError(err.value.decode("utf-8", errors="replace") or "linear_array failed")
    return pq.Solid(ptr)


def polar_array(
    solid: pq.Solid,
    count: int,
    *,
    axis_origin: Sequence[ScalarLike] = (0, 0, 0),
    axis_dir: Sequence[ScalarLike] = (0, 0, 1),
    axis: AxisRef | None = None,
    offset_num: int = 0,
    step_num: int = 1,
    angle_den: int | None = None,
    flags: int = BREP_ARRAY_AUTO_UNION,
) -> pq.Solid:
    """Exact arbitrary-n polar array (`BREP_NF_PRIMITIVE` cyclotomic deg <= 16, e.g. n=5,7,9,...)."""
    count = _req_u32(count, "count", min_val=1, max_val=1024)
    offset_num = _req_i32(offset_num, "offset_num")
    step_num = _req_i32(step_num, "step_num")
    den = count if angle_den is None else _req_u32(angle_den, "angle_den", min_val=1, max_val=4096)
    flags = _req_u32(flags, "flags", max_val=(1 << 64) - 1)

    if axis is not None:
        rat_t = axis.as_rat_tuple()
        if rat_t is not None:
            axis_origin = rat_t[0]
            axis_dir = rat_t[1]
        else:
            axis_origin = axis.origin
            axis_dir = axis.direction

    lib = _get_v03_lib()
    ctx = pq._get_ctx()
    err = ctypes.create_string_buffer(256)
    has_alg = any(isinstance(x, sv2.AlgScalar) for x in (*axis_origin, *axis_dir))
    if not has_alg:
        on, od, k0 = _pack_vec3_dec(axis_origin)  # type: ignore[arg-type]
        dn, dd, k1 = _pack_vec3_dec(axis_dir)  # type: ignore[arg-type]
        _keep = (k0, k1)
        ptr = lib.pyb_make_polar_array_rat(
            ctx, solid._require_ptr(), on, od, dn, dd,
            int(count), int(offset_num), int(step_num), int(den),
            int(flags), err, len(err),
        )
        del _keep
    else:
        pool = next(x._pool for x in (*axis_origin, *axis_dir) if isinstance(x, sv2.AlgScalar))
        oa = _ensure_alg_vec3(axis_origin, pool)
        da = _alg_normalize3(_ensure_alg_vec3(axis_dir, pool))
        o_arr = (sv2._PybAlgHandle * 3)(oa[0]._handle, oa[1]._handle, oa[2]._handle)
        d_arr = (sv2._PybAlgHandle * 3)(da[0]._handle, da[1]._handle, da[2]._handle)
        ptr = lib.pyb_make_polar_array_alg(
            ctx, pool._require_ptr(), solid._require_ptr(), o_arr, d_arr,
            int(count), int(offset_num), int(step_num), int(den),
            int(flags), err, len(err),
        )
    if not ptr:
        raise ValueError(err.value.decode("utf-8", errors="replace") or "polar_array failed")
    return pq.Solid(ptr)
