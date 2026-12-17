# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Python ctypes bridge to libverified_brep_fc.so (Verified x86-64 B-Rep + OCCT 7.9.2).
Safe to import inside FreeCAD 1.1.3 (freecadcmd & GUI freecad) and plain Python 3.
"""
from __future__ import annotations

import ctypes
import json
import os
import tempfile
from typing import Dict, List, Optional, Tuple

BREP_OK = 1
BREP_NF_Q = 0
BREP_NF_SQRT2 = 1
BREP_NF_SQRT3 = 2
BREP_NF_SQRT2_SQRT3 = 3

SURF_PLANE = 1
SURF_CYLINDER = 2
SURF_SPHERE = 3
SURF_CONE = 4
SURF_TORUS = 5
SURF_HYPERBOLOID = 6


class BrepX64CallStats(ctypes.Structure):
    _fields_ = [
        ("tier0", ctypes.c_uint64),
        ("cert_cond1", ctypes.c_uint64),
        ("cert_v2", ctypes.c_uint64),
        ("point_in_face", ctypes.c_uint64),
        ("quadric_mode_b", ctypes.c_uint64),
        ("uv_arrange", ctypes.c_uint64),
        ("shell_export", ctypes.c_uint64),
        ("toponame", ctypes.c_uint64),
        ("fn_mask", ctypes.c_uint64),
        ("distinct_fns", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
        ("bsp3d_calls", ctypes.c_uint64),
        ("step_export_v2_calls", ctypes.c_uint64),
        ("step_verify_x64_calls", ctypes.c_uint64),
        ("xform_prod_calls", ctypes.c_uint64),
        ("mink_prod_calls", ctypes.c_uint64),
        ("pbt_calls", ctypes.c_uint64),
        ("profile_prod_calls", ctypes.c_uint64),
        ("analytic_total_calls", ctypes.c_uint64),
        ("qcsg_prod_calls", ctypes.c_uint64),
        ("fn_mask_hi", ctypes.c_uint64),
    ]


class BrepX64TopoName(ctypes.Structure):
    _fields_ = [
        ("creator_feature", ctypes.c_uint32),
        ("tool_feature", ctypes.c_uint32),
        ("surf_kind", ctypes.c_uint32),
        ("origin_face", ctypes.c_uint32),
        ("cell_rank", ctypes.c_uint32),
        ("orient_bit", ctypes.c_uint32),
        ("entity_kind", ctypes.c_uint32),
        ("entity_idx", ctypes.c_uint32),
    ]

    def to_dict(self) -> dict:
        return {
            "creator_feature": int(self.creator_feature),
            "tool_feature": int(self.tool_feature),
            "surf_kind": int(self.surf_kind),
            "origin_face": int(self.origin_face),
            "cell_rank": int(self.cell_rank),
            "orient_bit": int(self.orient_bit),
            "entity_kind": int(self.entity_kind),
            "entity_idx": int(self.entity_idx),
        }

    @classmethod
    def from_dict(cls, d: dict) -> "BrepX64TopoName":
        return cls(
            int(d["creator_feature"]),
            int(d["tool_feature"]),
            int(d["surf_kind"]),
            int(d["origin_face"]),
            int(d["cell_rank"]),
            int(d["orient_bit"]),
            int(d.get("entity_kind", 0)),
            int(d.get("entity_idx", 0)),
        )


class BrepStepVerifyReport(ctypes.Structure):
    _fields_ = [
        ("ok", ctypes.c_bool),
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
        ("x64_err_code", ctypes.c_uint64),
        ("x64_verified", ctypes.c_uint32),
        ("used_export_v2", ctypes.c_uint32),
    ]


def _default_so_path() -> str:
    checked: List[str] = []
    for env_key in ("VERIFIED_BREP_FC_LIB", "VERIFIED_BREP_SO"):
        env_p = os.environ.get(env_key)
        if env_p:
            if os.path.exists(env_p):
                return env_p
            checked.append(f"${env_key}={env_p}")

    here = os.path.dirname(os.path.realpath(__file__))
    candidates: List[str] = []
    build_dir = os.environ.get("BUILD_DIR")
    if build_dir:
        candidates.append(os.path.join(build_dir, "libverified_brep_fc.so"))
    candidates.extend([
        os.path.join(here, "libverified_brep_fc.so"),
        os.path.abspath(os.path.join(here, "..", "..", "libverified_brep_fc.so")),
        "/tmp/leanqbe_brep_freecad_build/libverified_brep_fc.so",
    ])
    for cand in candidates:
        if os.path.exists(cand):
            return cand
        checked.append(cand)
    raise FileNotFoundError(
        "libverified_brep_fc.so not found. Build it with build_freecad.sh or set "
        f"VERIFIED_BREP_FC_LIB (checked: {', '.join(checked)})"
    )


def _load_lib() -> ctypes.CDLL:
    lib = ctypes.CDLL(_default_so_path())
    c_vp = ctypes.c_void_p
    c_u32 = ctypes.c_uint32
    c_i32 = ctypes.c_int32
    c_i64 = ctypes.c_int64
    c_u64 = ctypes.c_uint64
    c_dbl = ctypes.c_double
    c_int = ctypes.c_int
    c_chrp = ctypes.c_char_p

    lib.fc_ctx_create.restype = c_vp
    lib.fc_ctx_destroy.argtypes = [c_vp]
    lib.fc_ctx_reset_stats.argtypes = [c_vp]
    lib.fc_ctx_get_stats.argtypes = [
        c_vp,
        ctypes.POINTER(BrepX64CallStats),
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u32),
    ]
    lib.fc_ctx_stats_string.argtypes = [c_vp, c_chrp, ctypes.c_size_t]
    lib.fc_ctx_stats_string.restype = c_int
    lib.fc_x64_supports_r3_p1_1.restype = c_u64
    lib.fc_exact_rat_selftest.restype = c_int

    lib.fc_shape_destroy.argtypes = [c_vp]

    lib.fc_make_box.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_box.restype = c_vp

    lib.fc_make_box_rat.argtypes = [
        c_u32,
        c_i64, c_i64, c_i64, c_i64, c_i64, c_i64,
        c_i64, c_i64, c_i64, c_i64, c_i64, c_i64,
    ]
    lib.fc_make_box_rat.restype = c_vp

    lib.fc_make_cylinder.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_cylinder.restype = c_vp

    lib.fc_make_sphere.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_sphere.restype = c_vp

    lib.fc_make_cone.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_cone.restype = c_vp

    lib.fc_make_torus.argtypes = [c_u32, c_dbl, c_dbl]
    lib.fc_make_torus.restype = c_vp

    lib.fc_make_wedge.argtypes = [
        c_u32, ctypes.POINTER(c_i64), ctypes.POINTER(c_i64), c_u32, c_i64, c_i64
    ]
    lib.fc_make_wedge.restype = c_vp

    lib.fc_make_wedge_f64.argtypes = [
        c_u32, ctypes.POINTER(c_dbl), ctypes.POINTER(c_dbl), c_u32, c_dbl, c_dbl
    ]
    lib.fc_make_wedge_f64.restype = c_vp

    lib.fc_make_hyperboloid.argtypes = [
        c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl
    ]
    lib.fc_make_hyperboloid.restype = c_vp

    lib.fc_transform_z.argtypes = [c_u32, c_vp, c_int, c_int]
    lib.fc_transform_z.restype = c_vp

    lib.fc_transform_axis_angle.argtypes = [
        c_u32, c_vp, c_int, c_int, c_int, c_dbl, c_dbl, c_dbl
    ]
    lib.fc_transform_axis_angle.restype = c_vp

    lib.fc_assemble.argtypes = [c_u32, c_vp, c_vp]
    lib.fc_assemble.restype = c_vp

    for fn_name in ("fc_boolean_fuse", "fc_boolean_cut", "fc_boolean_common"):
        fn = getattr(lib, fn_name)
        fn.argtypes = [c_vp, c_u32, c_vp, c_vp]
        fn.restype = c_vp

    lib.fc_shape_is_valid.argtypes = [c_vp]
    lib.fc_shape_is_valid.restype = c_int
    lib.fc_shape_cert_rc.argtypes = [c_vp]
    lib.fc_shape_cert_rc.restype = c_int
    lib.fc_shape_lineage_rc.argtypes = [c_vp]
    lib.fc_shape_lineage_rc.restype = c_int
    lib.fc_shape_sorted_rc.argtypes = [c_vp]
    lib.fc_shape_sorted_rc.restype = c_int
    lib.fc_shape_volume.argtypes = [c_vp]
    lib.fc_shape_volume.restype = c_dbl
    lib.fc_shape_exact_volume.argtypes = [c_vp]
    lib.fc_shape_exact_volume.restype = c_dbl
    lib.fc_shape_num_faces.argtypes = [c_vp]
    lib.fc_shape_num_faces.restype = c_u32
    lib.fc_shape_num_sheets.argtypes = [c_vp]
    lib.fc_shape_num_sheets.restype = c_u32
    lib.fc_shape_last_bool_ms.argtypes = [c_vp]
    lib.fc_shape_last_bool_ms.restype = c_dbl
    lib.fc_shape_last_cert_ms.argtypes = [c_vp]
    lib.fc_shape_last_cert_ms.restype = c_dbl
    lib.fc_shape_verify_mesh_watertight.argtypes = [c_vp, c_vp, c_u32]
    lib.fc_shape_verify_mesh_watertight.restype = c_u64

    lib.fc_export_stl.argtypes = [c_vp, c_vp, c_chrp, c_u32]
    lib.fc_export_stl.restype = c_u64
    lib.fc_export_step.argtypes = [c_vp, c_chrp]
    lib.fc_export_step.restype = c_u64
    lib.fc_export_step_ap242.argtypes = [c_vp, c_vp, c_chrp]
    lib.fc_export_step_ap242.restype = c_u64
    lib.fc_verify_step_watertight.argtypes = [
        c_vp, c_chrp, ctypes.POINTER(BrepStepVerifyReport)
    ]
    lib.fc_verify_step_watertight.restype = c_u64
    lib.fc_verify_step_file_x64.argtypes = [
        c_vp, c_chrp, c_u64, ctypes.POINTER(BrepStepVerifyReport)
    ]
    lib.fc_verify_step_file_x64.restype = c_u64
    lib.fc_export_occt_brep.argtypes = [
        c_vp, c_vp, c_chrp, c_u32, ctypes.POINTER(c_int), ctypes.POINTER(c_dbl)
    ]
    lib.fc_export_occt_brep.restype = c_u64

    lib.fc_export_mesh_tris.argtypes = [
        c_vp, c_vp, c_u32,
        ctypes.POINTER(ctypes.POINTER(c_dbl)),
        ctypes.POINTER(ctypes.POINTER(c_u32)),
        ctypes.POINTER(c_u32),
    ]
    lib.fc_export_mesh_tris.restype = c_u64
    lib.fc_free_mesh_buffers.argtypes = [
        ctypes.POINTER(c_dbl), ctypes.POINTER(c_u32)
    ]

    lib.fc_shape_get_face_name_str.argtypes = [c_vp, c_u32, c_chrp, ctypes.c_size_t]
    lib.fc_shape_get_face_name_str.restype = c_int
    lib.fc_shape_get_x64_toponame.argtypes = [
        c_vp, c_u32, ctypes.POINTER(BrepX64TopoName)
    ]
    lib.fc_shape_get_x64_toponame.restype = c_int
    lib.fc_shape_resolve_element_str.argtypes = [c_vp, c_chrp]
    lib.fc_shape_resolve_element_str.restype = c_i32
    lib.fc_shape_resolve_element_x64.argtypes = [
        c_vp, c_vp, ctypes.POINTER(BrepX64TopoName)
    ]
    lib.fc_shape_resolve_element_x64.restype = c_i32
    lib.fc_shape_check_toponame_sorted_x64.argtypes = [c_vp, c_vp]
    lib.fc_shape_check_toponame_sorted_x64.restype = c_u64
    lib.fc_verify_lineage_x64.argtypes = [c_vp, c_vp, c_vp, c_vp, c_u32]
    lib.fc_verify_lineage_x64.restype = c_u64
    return lib


_LIB: Optional[ctypes.CDLL] = None


def get_lib() -> ctypes.CDLL:
    global _LIB
    if _LIB is None:
        _LIB = _load_lib()
    return _LIB


class VerifiedBRepContext:
    def __init__(self) -> None:
        self._lib = get_lib()
        self._ptr = self._lib.fc_ctx_create()
        if not self._ptr:
            raise RuntimeError("fc_ctx_create failed")

    def __del__(self) -> None:
        if getattr(self, "_ptr", None):
            try:
                self._lib.fc_ctx_destroy(self._ptr)
            except Exception:
                pass
            self._ptr = None

    @property
    def ptr(self) -> ctypes.c_void_p:
        return self._ptr

    def reset_stats(self) -> None:
        self._lib.fc_ctx_reset_stats(self._ptr)

    def get_stats(self) -> Tuple[BrepX64CallStats, int, int]:
        st = BrepX64CallStats()
        tot = ctypes.c_uint64(0)
        dist = ctypes.c_uint32(0)
        self._lib.fc_ctx_get_stats(
            self._ptr, ctypes.byref(st), ctypes.byref(tot), ctypes.byref(dist)
        )
        return st, int(tot.value), int(dist.value)

    def stats_string(self) -> str:
        buf = ctypes.create_string_buffer(512)
        self._lib.fc_ctx_stats_string(self._ptr, buf, len(buf))
        return buf.value.decode("utf-8", errors="replace")

    def exact_rat_selftest(self) -> int:
        return int(self._lib.fc_exact_rat_selftest())

    def supports_r3_p1_1(self) -> bool:
        return bool(self._lib.fc_x64_supports_r3_p1_1())


_GLOBAL_CTX: Optional[VerifiedBRepContext] = None


def get_context() -> VerifiedBRepContext:
    global _GLOBAL_CTX
    if _GLOBAL_CTX is None:
        _GLOBAL_CTX = VerifiedBRepContext()
    return _GLOBAL_CTX


class VerifiedShape:
    def __init__(self, ptr: ctypes.c_void_p) -> None:
        if not ptr:
            raise RuntimeError("Verified B-Rep kernel returned NULL shape (cert or op failed)")
        self._lib = get_lib()
        self._ptr = ptr

    def __del__(self) -> None:
        if getattr(self, "_ptr", None):
            try:
                self._lib.fc_shape_destroy(self._ptr)
            except Exception:
                pass
            self._ptr = None

    @property
    def ptr(self) -> ctypes.c_void_p:
        return self._ptr

    @classmethod
    def make_box(cls, fid: int, x0: float, y0: float, z0: float, x1: float, y1: float, z1: float) -> "VerifiedShape":
        return cls(get_lib().fc_make_box(fid, x0, y0, z0, x1, y1, z1))

    @classmethod
    def make_cylinder(cls, fid: int, cx: float, cy: float, z0: float, z1: float, r: float) -> "VerifiedShape":
        return cls(get_lib().fc_make_cylinder(fid, cx, cy, z0, z1, r))

    @classmethod
    def make_sphere(cls, fid: int, cx: float, cy: float, cz: float, r: float) -> "VerifiedShape":
        return cls(get_lib().fc_make_sphere(fid, cx, cy, cz, r))

    @classmethod
    def make_cone(cls, fid: int, cx: float, cy: float, z_base: float, z_apex: float, r_base: float) -> "VerifiedShape":
        return cls(get_lib().fc_make_cone(fid, cx, cy, z_base, z_apex, r_base))

    @classmethod
    def make_torus(cls, fid: int, R: float, r: float) -> "VerifiedShape":
        return cls(get_lib().fc_make_torus(fid, R, r))

    @classmethod
    def make_wedge(cls, fid: int, xs: List[float], ys: List[float], z0: float, z1: float) -> "VerifiedShape":
        n = len(xs)
        if n != len(ys) or n < 3:
            raise ValueError("Wedge requires >= 3 matching (x, y) vertices")
        if all(float(v).is_integer() for v in list(xs) + list(ys) + [z0, z1]):
            ax = (ctypes.c_int64 * n)(*[int(round(v)) for v in xs])
            ay = (ctypes.c_int64 * n)(*[int(round(v)) for v in ys])
            return cls(get_lib().fc_make_wedge(fid, ax, ay, n, int(round(z0)), int(round(z1))))
        ax = (ctypes.c_double * n)(*[float(v) for v in xs])
        ay = (ctypes.c_double * n)(*[float(v) for v in ys])
        return cls(get_lib().fc_make_wedge_f64(fid, ax, ay, n, float(z0), float(z1)))

    @classmethod
    def make_hyperboloid(
        cls, fid: int, cx: float, cy: float, z0: float, z1: float,
        r0: float, slope: float, r_bot: float, r_top: float
    ) -> "VerifiedShape":
        return cls(get_lib().fc_make_hyperboloid(fid, cx, cy, z0, z1, r0, slope, r_bot, r_top))

    def transform_z(self, fid: int, nf_kind: int, deg_mul_15: int) -> "VerifiedShape":
        return VerifiedShape(self._lib.fc_transform_z(fid, self._ptr, nf_kind, deg_mul_15))

    def transform_axis_angle(
        self, fid: int, nf_kind: int, axis_idx: int, deg_mul_15: int,
        tx: float = 0.0, ty: float = 0.0, tz: float = 0.0
    ) -> "VerifiedShape":
        return VerifiedShape(
            self._lib.fc_transform_axis_angle(fid, self._ptr, nf_kind, axis_idx, deg_mul_15, tx, ty, tz)
        )

    @classmethod
    def fuse(cls, fid: int, a: "VerifiedShape", b: "VerifiedShape", ctx: Optional[VerifiedBRepContext] = None) -> "VerifiedShape":
        c = ctx or get_context()
        return cls(get_lib().fc_boolean_fuse(c.ptr, fid, a.ptr, b.ptr))

    @classmethod
    def cut(cls, fid: int, a: "VerifiedShape", b: "VerifiedShape", ctx: Optional[VerifiedBRepContext] = None) -> "VerifiedShape":
        c = ctx or get_context()
        return cls(get_lib().fc_boolean_cut(c.ptr, fid, a.ptr, b.ptr))

    @classmethod
    def common(cls, fid: int, a: "VerifiedShape", b: "VerifiedShape", ctx: Optional[VerifiedBRepContext] = None) -> "VerifiedShape":
        c = ctx or get_context()
        return cls(get_lib().fc_boolean_common(c.ptr, fid, a.ptr, b.ptr))

    @property
    def is_valid(self) -> bool:
        return bool(self._lib.fc_shape_is_valid(self._ptr))

    @property
    def cert_rc(self) -> int:
        return int(self._lib.fc_shape_cert_rc(self._ptr))

    @property
    def lineage_rc(self) -> int:
        return int(self._lib.fc_shape_lineage_rc(self._ptr))

    @property
    def sorted_rc(self) -> int:
        return int(self._lib.fc_shape_sorted_rc(self._ptr))

    @property
    def volume(self) -> float:
        return float(self._lib.fc_shape_volume(self._ptr))

    @property
    def exact_volume(self) -> float:
        return float(self._lib.fc_shape_exact_volume(self._ptr))

    @property
    def num_faces(self) -> int:
        return int(self._lib.fc_shape_num_faces(self._ptr))

    @property
    def num_sheets(self) -> int:
        return int(self._lib.fc_shape_num_sheets(self._ptr))

    @property
    def last_bool_ms(self) -> float:
        return float(self._lib.fc_shape_last_bool_ms(self._ptr))

    @property
    def last_cert_ms(self) -> float:
        return float(self._lib.fc_shape_last_cert_ms(self._ptr))

    def verify_mesh_watertight(self, curve_segs: int = 12, ctx: Optional[VerifiedBRepContext] = None) -> bool:
        c = ctx or get_context()
        return int(self._lib.fc_shape_verify_mesh_watertight(c.ptr, self._ptr, curve_segs)) == BREP_OK

    def export_stl(self, path: str, curve_segs: int = 12, ctx: Optional[VerifiedBRepContext] = None) -> bool:
        c = ctx or get_context()
        return int(self._lib.fc_export_stl(c.ptr, self._ptr, path.encode("utf-8"), curve_segs)) == BREP_OK

    def export_step(self, path: str) -> bool:
        return int(self._lib.fc_export_step(self._ptr, path.encode("utf-8"))) == BREP_OK

    def export_step_ap242(self, path: str, ctx: Optional[VerifiedBRepContext] = None) -> bool:
        c = ctx or get_context()
        return int(self._lib.fc_export_step_ap242(c.ptr, self._ptr, path.encode("utf-8"))) == BREP_OK

    def verify_step_watertight(self, path: str) -> Tuple[bool, BrepStepVerifyReport]:
        rep = BrepStepVerifyReport()
        rc = int(self._lib.fc_verify_step_watertight(self._ptr, path.encode("utf-8"), ctypes.byref(rep)))
        return (rc == BREP_OK and bool(rep.ok)), rep

    @staticmethod
    def verify_step_file_x64(
        path: str, strict: bool = True, ctx: Optional[VerifiedBRepContext] = None
    ) -> Tuple[bool, BrepStepVerifyReport]:
        c = ctx or get_context()
        rep = BrepStepVerifyReport()
        rc = int(
            get_lib().fc_verify_step_file_x64(
                c.ptr, path.encode("utf-8"), 1 if strict else 0, ctypes.byref(rep)
            )
        )
        return (rc == BREP_OK and bool(rep.ok)), rep

    def export_occt_brep(
        self, path: str, curve_segs: int = 12, ctx: Optional[VerifiedBRepContext] = None
    ) -> Tuple[bool, bool, float]:
        c = ctx or get_context()
        ov = ctypes.c_int(0)
        ovol = ctypes.c_double(0.0)
        rc = int(
            self._lib.fc_export_occt_brep(
                c.ptr, self._ptr, path.encode("utf-8"), curve_segs,
                ctypes.byref(ov), ctypes.byref(ovol),
            )
        )
        return (rc == BREP_OK), bool(ov.value), float(ovol.value)

    def to_freecad_shape(self, curve_segs: int = 12, ctx: Optional[VerifiedBRepContext] = None):
        """Materialize verified exact shell into a real native FreeCAD Part.Shape."""
        import Part  # Imported lazily so module works outside FreeCAD too

        fd, tmp_brep = tempfile.mkstemp(prefix="vbrep_", suffix=".brep")
        os.close(fd)
        try:
            ok, occ_valid, _occ_vol = self.export_occt_brep(tmp_brep, curve_segs=curve_segs, ctx=ctx)
            if not ok:
                raise RuntimeError("fc_export_occt_brep failed")
            shape = Part.Shape()
            shape.importBrep(tmp_brep)
            return shape, occ_valid
        finally:
            if os.path.exists(tmp_brep):
                os.unlink(tmp_brep)

    def face_names(self) -> List[str]:
        out: List[str] = []
        buf = ctypes.create_string_buffer(128)
        for i in range(self.num_faces):
            if self._lib.fc_shape_get_face_name_str(self._ptr, i, buf, len(buf)) >= 0:
                out.append(buf.value.decode("utf-8"))
        return out

    def x64_toponames(self) -> List[BrepX64TopoName]:
        out: List[BrepX64TopoName] = []
        for i in range(self.num_faces):
            tn = BrepX64TopoName()
            if self._lib.fc_shape_get_x64_toponame(self._ptr, i, ctypes.byref(tn)) == 0:
                out.append(tn)
        return out

    def x64_toponames_json(self) -> str:
        return json.dumps([tn.to_dict() for tn in self.x64_toponames()])

    def resolve_element(self, elem_name: str) -> int:
        return int(self._lib.fc_shape_resolve_element_str(self._ptr, elem_name.encode("utf-8")))

    def resolve_element_x64(
        self, key: BrepX64TopoName, ctx: Optional[VerifiedBRepContext] = None
    ) -> int:
        c = ctx or get_context()
        return int(self._lib.fc_shape_resolve_element_x64(c.ptr, self._ptr, ctypes.byref(key)))

    def check_toponame_sorted_x64(self, ctx: Optional[VerifiedBRepContext] = None) -> bool:
        c = ctx or get_context()
        return int(self._lib.fc_shape_check_toponame_sorted_x64(c.ptr, self._ptr)) == BREP_OK

    def verify_lineage_x64(
        self, a: "VerifiedShape", b: "VerifiedShape", feature_id: int,
        ctx: Optional[VerifiedBRepContext] = None
    ) -> bool:
        c = ctx or get_context()
        return int(self._lib.fc_verify_lineage_x64(c.ptr, a.ptr, b.ptr, self._ptr, feature_id)) == BREP_OK


# Live registry mapping "<DocName>::<ObjName>" -> VerifiedShape (not pickled into .FCStd)
_LIVE_SHAPES: Dict[str, VerifiedShape] = {}


def _obj_key(obj) -> str:
    doc_name = obj.Document.Name if getattr(obj, "Document", None) else "NoDoc"
    return f"{doc_name}::{obj.Name}"


def register_live_shape(obj, shape: VerifiedShape) -> None:
    _LIVE_SHAPES[_obj_key(obj)] = shape


def get_live_shape(obj) -> Optional[VerifiedShape]:
    key = _obj_key(obj)
    sh = _LIVE_SHAPES.get(key)
    if sh is None and getattr(obj, "Proxy", None) is not None and hasattr(obj.Proxy, "ensure_live_shape"):
        sh = obj.Proxy.ensure_live_shape(obj)
    return sh
