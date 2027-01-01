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
"""Strict Verified-Only (`-DBREP_STRICT_VERIFIED_ONLY`) ctypes wrapper for `libpybrep_strict.so`.

Links and invokes ONLY the 28 kernel-verified SysV x86-64 objects (`libvbrep_full.a`,
335 verified symbols, 0 unverified C11 B-Rep symbols, 0 OCCT). Any unsupported
freeform operation fails closed via `StrictUnsupportedError`.
"""

from __future__ import annotations

import copy
import ctypes
import math
import os
import tempfile
import threading
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

try:
    from . import _build
except ImportError:
    import _build  # type: ignore[no-redef]


class StrictUnsupportedError(NotImplementedError):
    """Raised fail-closed when an unverified or freeform op is requested in strict mode."""


PYBS_FAMILY_NAMES: tuple[str, ...] = (
    "profile_prod",
    "xform_prod",
    "minkowski_prod",
    "bsp3d",
    "poly_bool_total",
    "dcel2d",
    "vkernel_poly",
    "vkernel_alg",
    "vkernel_curved_ssi",
    "quadric_csg_prod",
    "analytic_total",
    "vkernel_analytic_bool",
    "vkernel_analytic_xform",
    "vkernel_curved_bool",
    "vkernel_curved_eval",
    "vkernel_ssi_trace",
    "vkernel_cad3d",
    "vkernel_fillet",
    "vkernel_hlr",
    "step_export",
    "step_export_v3",
    "step_verify",
    "step_import",
    "nurbs_ssi",
    "freeform_prod",
    "helix_sweep",
    "shell_offset",
    "slvs2_krawczyk",
)

PYBS_FILLET_ROUNDED = 0
PYBS_FILLET_1EDGE = 1
PYBS_FILLET_4TOP = 2

PYBS_PRESET_STEINMETZ = 1
PYBS_PRESET_SPHERE_IN_BOX_VOID = 2
PYBS_PRESET_HOLLOW_SPHERE_VOID = 3
PYBS_PRESET_TORUS_SPHERE_DIFF = 4
PYBS_PRESET_CONE_CYL_INTER = 5
PYBS_PRESET_OBLIQUE_ELLIPSE = 6


class _PybsStats(ctypes.Structure):
    _fields_ = [
        ("total_calls", ctypes.c_uint64),
        ("per_family", ctypes.c_uint64 * 28),
    ]


class _PybsVkcad3dLoop2D(ctypes.Structure):
    _fields_ = [
        ("seg_start", ctypes.c_uint64),
        ("seg_count", ctypes.c_uint64),
        ("is_hole", ctypes.c_uint64),
        ("pad", ctypes.c_uint64),
    ]


class _PybsVkcad3dSeg2D(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_uint64),
        ("loop_id", ctypes.c_uint64),
        ("x0", ctypes.c_int64),
        ("y0", ctypes.c_int64),
        ("x1", ctypes.c_int64),
        ("y1", ctypes.c_int64),
        ("cx", ctypes.c_int64),
        ("cy", ctypes.c_int64),
        ("r", ctypes.c_int64),
        ("ccw", ctypes.c_uint64),
    ]


class _PybsShellStats(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_uint32),
        ("watertight_ok", ctypes.c_uint32),
        ("n_verts", ctypes.c_uint32),
        ("n_edges", ctypes.c_uint32),
        ("n_faces", ctypes.c_uint32),
        ("n_loops", ctypes.c_uint32),
        ("n_hes", ctypes.c_uint32),
        ("n_shells", ctypes.c_uint32),
        ("euler_chi", ctypes.c_int32),
        ("genus", ctypes.c_int32),
        ("scale_den", ctypes.c_int64),
        ("exact_vol", ctypes.c_double),
        ("bbox", ctypes.c_double * 6),
    ]


class _PybsMeshBuf(ctypes.Structure):
    _fields_ = [
        ("positions", ctypes.POINTER(ctypes.c_double)),
        ("normals", ctypes.POINTER(ctypes.c_double)),
        ("face_ids", ctypes.POINTER(ctypes.c_uint32)),
        ("n_tris", ctypes.c_uint32),
        ("watertight_ok", ctypes.c_int32),
    ]


class _PybsStepOut(ctypes.Structure):
    _fields_ = [
        ("ok", ctypes.c_int32),
        ("used_step_v3", ctypes.c_int32),
        ("x64_verified", ctypes.c_uint32),
        ("is_ap242", ctypes.c_uint32),
        ("byte_len", ctypes.c_uint64),
        ("x64_err_code", ctypes.c_uint64),
        ("fail_reason", ctypes.c_char * 256),
    ]


class _PybsCycloOut(ctypes.Structure):
    _fields_ = [
        ("n", ctypes.c_uint64),
        ("minpoly_deg", ctypes.c_uint64),
        ("cos_lo", ctypes.c_double),
        ("cos_hi", ctypes.c_double),
        ("sin_lo", ctypes.c_double),
        ("sin_hi", ctypes.c_double),
        ("cos_val", ctypes.c_double),
        ("sin_val", ctypes.c_double),
    ]


class _PybsHlrSeg(ctypes.Structure):
    _fields_ = [
        ("u0", ctypes.c_double),
        ("v0", ctypes.c_double),
        ("u1", ctypes.c_double),
        ("v1", ctypes.c_double),
        ("visible", ctypes.c_uint32),
        ("edge_kind", ctypes.c_uint32),
        ("src_edge_id", ctypes.c_uint64),
    ]


class _PybsFb64(ctypes.Structure):
    _fields_ = [
        ("mid_m", ctypes.c_int64),
        ("rad_m", ctypes.c_uint32),
        ("exp", ctypes.c_int32),
    ]


_STRICT_LOCK = threading.Lock()
_STRICT_LIB: ctypes.CDLL | None = None


def _bind_strict_lib(lib: ctypes.CDLL) -> ctypes.CDLL:
    c_vp = ctypes.c_void_p
    c_i64 = ctypes.c_int64
    c_u64 = ctypes.c_uint64
    c_i32 = ctypes.c_int32
    c_u32 = ctypes.c_uint32
    c_sz = ctypes.c_size_t
    c_u8p = ctypes.POINTER(ctypes.c_uint8)

    lib.pybs_capabilities.argtypes = []
    lib.pybs_capabilities.restype = c_u32
    lib.pybs_is_strict_verified_only.argtypes = []
    lib.pybs_is_strict_verified_only.restype = c_i32
    lib.pybs_stats.argtypes = [ctypes.POINTER(_PybsStats)]
    lib.pybs_stats.restype = None
    lib.pybs_stats_reset.argtypes = []
    lib.pybs_stats_reset.restype = None
    lib.pybs_reject_freeform.argtypes = [ctypes.c_char_p, ctypes.c_char_p, c_sz]
    lib.pybs_reject_freeform.restype = c_i32

    lib.pybs_shell_free.argtypes = [c_vp]
    lib.pybs_shell_free.restype = None
    lib.pybs_shell_kind.argtypes = [c_vp]
    lib.pybs_shell_kind.restype = c_u32
    lib.pybs_shell_clone.argtypes = [c_vp]
    lib.pybs_shell_clone.restype = c_vp

    lib.pybs_make_box_rat.argtypes = [c_i64] * 12
    lib.pybs_make_box_rat.restype = c_vp
    lib.pybs_make_extruded_poly_z_rat.argtypes = [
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
    lib.pybs_make_extruded_poly_z_rat.restype = c_vp
    lib.pybs_make_extruded_holed_poly_i64.argtypes = [
        ctypes.POINTER(c_i64),
        ctypes.POINTER(c_i64),
        c_u32,
        ctypes.POINTER(c_u32),
        ctypes.POINTER(c_u32),
        ctypes.POINTER(c_u32),
        c_u32,
        c_i64,
        c_i64,
        c_i64,
    ]
    lib.pybs_make_extruded_holed_poly_i64.restype = c_vp
    lib.pybs_make_chamfered_box_i64.argtypes = [c_i64] * 7 + [c_u32, c_i64]
    lib.pybs_make_chamfered_box_i64.restype = c_vp
    lib.pybs_make_eroded_box_i64.argtypes = [c_i64] * 8
    lib.pybs_make_eroded_box_i64.restype = c_vp

    lib.pybs_translate_rat.argtypes = [c_vp] + [c_i64] * 6
    lib.pybs_translate_rat.restype = c_vp
    lib.pybs_rotate_z_cayley.argtypes = [c_vp] + [c_i64] * 5
    lib.pybs_rotate_z_cayley.restype = c_vp
    lib.pybs_mirror_plane.argtypes = [c_vp] + [c_i64] * 4
    lib.pybs_mirror_plane.restype = c_vp
    lib.pybs_linear_array.argtypes = [c_vp, c_i64, c_i64, c_i64, c_u64]
    lib.pybs_linear_array.restype = c_vp
    lib.pybs_cyclotomic_frame.argtypes = [c_u64, ctypes.POINTER(_PybsCycloOut)]
    lib.pybs_cyclotomic_frame.restype = c_i32
    lib.pybs_sturm_count_i64.argtypes = [
        ctypes.POINTER(c_i64),
        c_u32,
        c_i64,
        c_i64,
        c_i64,
        c_i64,
        ctypes.POINTER(c_u64),
    ]
    lib.pybs_sturm_count_i64.restype = c_i32

    lib.pybs_boolean_op.argtypes = [
        c_vp,
        c_vp,
        c_u64,
        ctypes.POINTER(c_i32),
        ctypes.c_char_p,
        c_sz,
    ]
    lib.pybs_boolean_op.restype = c_vp

    lib.pybs_make_sphere_analytic.argtypes = [c_i64] * 4
    lib.pybs_make_sphere_analytic.restype = c_vp
    lib.pybs_make_cyl_z_analytic.argtypes = [c_i64] * 5
    lib.pybs_make_cyl_z_analytic.restype = c_vp
    lib.pybs_make_analytic_preset.argtypes = [c_u32, c_i64, c_i64, c_i64, ctypes.c_char_p, c_sz]
    lib.pybs_make_analytic_preset.restype = c_vp
    lib.pybs_vkssi_project_cyl_pair.argtypes = [
        c_i64,
        c_i64,
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
    ]
    lib.pybs_vkssi_project_cyl_pair.restype = c_i32
    lib.pybs_vkab_check_pinch_and_escalation.argtypes = [
        c_u32,
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
    ]
    lib.pybs_vkab_check_pinch_and_escalation.restype = c_i32
    lib.pybs_vkcad3d_check_convex_containment.argtypes = [
        c_u64,
        ctypes.POINTER(c_i64),
        c_u64,
        ctypes.POINTER(c_i64),
        c_i64,
    ]
    lib.pybs_vkcad3d_check_convex_containment.restype = c_i32
    lib.pybs_vkcad3d_check_2d_loop_simple.argtypes = [
        ctypes.POINTER(_PybsVkcad3dLoop2D),
        c_u64,
        ctypes.POINTER(_PybsVkcad3dSeg2D),
        c_u64,
        c_u64,
    ]
    lib.pybs_vkcad3d_check_2d_loop_simple.restype = c_i32
    lib.pybs_vkcad3d_run_tangent_cad_demo.argtypes = [
        c_u64,
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
    ]
    lib.pybs_vkcad3d_run_tangent_cad_demo.restype = c_i32

    lib.pybs_make_filleted_box.argtypes = [c_i64] * 7 + [c_u64, c_i64]
    lib.pybs_make_filleted_box.restype = c_vp

    lib.pybs_shell_stats.argtypes = [c_vp, ctypes.POINTER(_PybsShellStats)]
    lib.pybs_shell_stats.restype = c_i32
    lib.pybs_point_in_solid_rat.argtypes = [c_vp] + [c_i64] * 6
    lib.pybs_point_in_solid_rat.restype = c_i32
    lib.pybs_export_mesh.argtypes = [c_vp, c_u32, ctypes.POINTER(_PybsMeshBuf)]
    lib.pybs_export_mesh.restype = c_i32
    lib.pybs_free_mesh.argtypes = [ctypes.POINTER(_PybsMeshBuf)]
    lib.pybs_free_mesh.restype = None

    lib.pybs_run_hlr_shell.argtypes = [
        c_vp,
        ctypes.POINTER(c_i64),
        c_u64,
        c_u64,
        ctypes.POINTER(_PybsHlrSeg),
        c_u64,
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
    ]
    lib.pybs_run_hlr_shell.restype = c_i32

    lib.pybs_export_step_bytes.argtypes = [
        c_vp,
        c_i32,
        c_u8p,
        c_sz,
        ctypes.POINTER(c_sz),
        ctypes.POINTER(_PybsStepOut),
    ]
    lib.pybs_export_step_bytes.restype = c_i32
    lib.pybs_export_step_ex.argtypes = [c_vp, ctypes.c_char_p, c_i32, ctypes.POINTER(_PybsStepOut)]
    lib.pybs_export_step_ex.restype = c_i32
    lib.pybs_verify_step_file.argtypes = [ctypes.c_char_p, c_i32, ctypes.POINTER(_PybsStepOut)]
    lib.pybs_verify_step_file.restype = c_i32

    lib.pybs_slvs2_expected_bytes.argtypes = [c_u64] * 6
    lib.pybs_slvs2_expected_bytes.restype = c_u64
    lib.pybs_slvs2_scratch_bytes.argtypes = [c_u64] * 4
    lib.pybs_slvs2_scratch_bytes.restype = c_u64
    lib.pybs_slvs2_check_krawczyk_iv64.argtypes = [c_u8p, c_u64, c_u8p, c_u64, c_u8p, c_u64]
    lib.pybs_slvs2_check_krawczyk_iv64.restype = c_u64
    p_fb64 = ctypes.POINTER(_PybsFb64)
    lib.pybs_slvs2_ball_sin_cos.argtypes = [p_fb64, p_fb64, p_fb64]
    lib.pybs_slvs2_ball_sin_cos.restype = c_i32
    lib.pybs_slvs2_ball_asin.argtypes = [p_fb64, p_fb64]
    lib.pybs_slvs2_ball_asin.restype = c_i32
    lib.pybs_slvs2_ball_acos.argtypes = [p_fb64, p_fb64]
    lib.pybs_slvs2_ball_acos.restype = c_i32

    # Track E / Stage P2-P5 + Tracks A-D strict verified bindings (`pybrep_bridge_strict_v2.inc`)
    lib.pybs_vkax_transform_analytic.argtypes = [
        c_vp, ctypes.POINTER(c_i64), c_u64, c_i64, c_i64, c_i64, c_i64, ctypes.c_char_p, c_sz
    ]
    lib.pybs_vkax_transform_analytic.restype = c_vp
    lib.pybs_vkfillet_v2_countersink.argtypes = [
        c_i64, c_i64, c_i64, c_i64, c_i64, c_i64, ctypes.POINTER(c_i64), ctypes.POINTER(c_i64)
    ]
    lib.pybs_vkfillet_v2_countersink.restype = c_i32
    lib.pybs_vkfillet_v2_torus_blend.argtypes = [
        c_i64, c_i64, c_i64, c_i64, c_i64, c_i64, ctypes.POINTER(c_i64)
    ]
    lib.pybs_vkfillet_v2_torus_blend.restype = c_i32
    lib.pybs_vkce_certify_ring_and_select.argtypes = [
        ctypes.POINTER(c_i64), c_u64, c_i64, c_i64, c_u64,
        ctypes.POINTER(c_u64), ctypes.POINTER(c_i64)
    ]
    lib.pybs_vkce_certify_ring_and_select.restype = c_i32
    lib.pybs_vkhlr_v2_curved_check.argtypes = [
        c_u32, c_i64, c_i64, c_i64, c_i64, c_i64,
        ctypes.POINTER(c_u64), ctypes.POINTER(c_u64)
    ]
    lib.pybs_vkhlr_v2_curved_check.restype = c_i32
    lib.pybs_stepimp_import_summary.argtypes = [
        ctypes.c_char_p, ctypes.POINTER(c_u64), ctypes.c_char_p, c_sz
    ]
    lib.pybs_stepimp_import_summary.restype = c_i32
    lib.pybs_freeform_and_nurbs_check.argtypes = [c_i64, c_i64, ctypes.POINTER(c_u64)]
    lib.pybs_freeform_and_nurbs_check.restype = c_i32

    # Extension 3 (`NativeBRepVKernelSsiTrace`) + Extension 1 (`ShellOffset`/`HelixSweep`) + Extension 2 (`ext2`)
    lib.pybs_vkst_ssi_check.argtypes = [
        c_i64,
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u64),
    ]
    lib.pybs_vkst_ssi_check.restype = c_i32
    lib.pybs_ext1_stats.argtypes = [ctypes.POINTER(c_u64)]
    lib.pybs_ext1_stats.restype = None
    lib.pybs_shoff_shell_box.argtypes = [
        c_i64, c_i64, c_i64, c_i64, c_i64, c_i64, c_i64, c_u64, c_i64, c_i64,
        ctypes.POINTER(c_i64), ctypes.POINTER(c_i64), ctypes.POINTER(c_u64),
        ctypes.c_char_p, c_sz,
    ]
    lib.pybs_shoff_shell_box.restype = c_i32
    lib.pybs_shoff_offset_wire.argtypes = [
        ctypes.POINTER(c_i64), c_u64, c_i64, c_u64,
        ctypes.POINTER(c_i64), c_u64,
        ctypes.POINTER(c_u64), ctypes.POINTER(c_u64), ctypes.POINTER(c_u64),
        ctypes.c_char_p, c_sz,
    ]
    lib.pybs_shoff_offset_wire.restype = c_i32
    lib.pybs_hxs_coil_spring.argtypes = [
        c_i64, c_i64, c_i64, c_i64, c_i64,
        c_vp, c_u64, ctypes.POINTER(c_u64), c_vp,
        ctypes.c_char_p, c_sz,
    ]
    lib.pybs_hxs_coil_spring.restype = c_i32
    lib.pybs_ext2_nurbs_revolve_patch.argtypes = [c_vp, c_vp, c_u64, c_vp, c_vp]
    lib.pybs_ext2_nurbs_revolve_patch.restype = c_i32
    lib.pybs_ext2_mixed_nurbs_bool_select.argtypes = [
        c_u64, c_vp, c_u64, c_vp, c_u64, ctypes.POINTER(c_u64), ctypes.POINTER(c_u64)
    ]
    lib.pybs_ext2_mixed_nurbs_bool_select.restype = c_i32
    lib.pybs_ext2_export_revolved_nurbs_step.argtypes = [
        c_vp, c_vp, c_u64, ctypes.c_double, c_i32,
        c_u8p, c_sz, ctypes.POINTER(c_sz), ctypes.POINTER(_PybsStepOut),
    ]
    lib.pybs_ext2_export_revolved_nurbs_step.restype = c_i32
    return lib


def get_strict_lib() -> ctypes.CDLL:
    """Lazily build/audit and load `libpybrep_strict.so`."""
    global _STRICT_LIB
    if _STRICT_LIB is not None:
        return _STRICT_LIB
    with _STRICT_LOCK:
        if _STRICT_LIB is None:
            so_path = _build.ensure_strict_bridge_library()
            _STRICT_LIB = _bind_strict_lib(ctypes.CDLL(str(so_path)))
        return _STRICT_LIB


def strict_backend_info() -> dict[str, Any]:
    """Return strict verified-only backend capability and `nm` audit metadata."""
    lib = get_strict_lib()
    caps = int(lib.pybs_capabilities())
    binfo = _build.get_strict_build_info()
    audit = binfo.get("audit") or {}
    return {
        "strict_verified_only": True,
        "capabilities": caps,
        "brep_core": False,
        "flint_vr_active": False,
        "flint_solve_active": False,
        "nf_primitive_active": False,
        "max_field_deg": 32,
        "verified_x64_active": True,
        "verified_x64_active_mask": caps & 0xFFFFFFF,
        "verified_x64_images": {name: bool(caps & (1 << idx)) for idx, name in enumerate(PYBS_FAMILY_NAMES)},
        "so_path": binfo.get("so_path"),
        "cache_dir": binfo.get("cache_dir"),
        "strict_hash": binfo.get("strict_hash"),
        "cache_hit": binfo.get("cache_hit"),
        "audit": audit,
        "verified_total_syms": audit.get("verified_total_syms", 335),
        "unverified_brep_syms": audit.get("unverified_brep_syms", 0),
        "occt_libs": audit.get("occt_libs", 0),
    }


def strict_x64_stats() -> dict[str, Any]:
    """Return live per-family call counts across all 18 verified x86-64 objects."""
    lib = get_strict_lib()
    st = _PybsStats()
    lib.pybs_stats(ctypes.byref(st))
    return {
        "strict_verified_only": True,
        "total_calls": int(st.total_calls),
        "per_family": {name: int(st.per_family[i]) for i, name in enumerate(PYBS_FAMILY_NAMES)},
    }


def reset_strict_x64_stats() -> None:
    get_strict_lib().pybs_stats_reset()


def reject_freeform(op_name: str) -> None:
    """Fail-closed guard rejecting unverified freeform operations in strict mode."""
    lib = get_strict_lib()
    buf = ctypes.create_string_buffer(256)
    lib.pybs_reject_freeform(op_name.encode("utf-8"), buf, len(buf))
    raise StrictUnsupportedError(buf.value.decode("utf-8", errors="replace"))


def cyclotomic_frame(n: int) -> dict[str, Any]:
    """Compute exact Sturm-certified Q(cos 2pi/n) polar frame via verified VKernelAlg."""
    lib = get_strict_lib()
    out = _PybsCycloOut()
    if not lib.pybs_cyclotomic_frame(int(n), ctypes.byref(out)):
        raise ValueError(f"VKernelAlg cyclotomic frame failed for n={n} (expected 3..32)")
    return {
        "n": int(out.n),
        "minpoly_deg": int(out.minpoly_deg),
        "cos_lo": float(out.cos_lo),
        "cos_hi": float(out.cos_hi),
        "sin_lo": float(out.sin_lo),
        "sin_hi": float(out.sin_hi),
        "cos_val": float(out.cos_val),
        "sin_val": float(out.sin_val),
    }


def sturm_count_i64(
    coeffs: Sequence[int],
    lo: tuple[int, int],
    hi: tuple[int, int],
) -> int:
    """Count exact real roots of integer polynomial in (lo, hi] via verified VKernelAlg."""
    lib = get_strict_lib()
    n = len(coeffs)
    arr = (ctypes.c_int64 * n)(*(int(c) for c in coeffs))
    cnt = ctypes.c_uint64(0)
    if not lib.pybs_sturm_count_i64(arr, n, int(lo[0]), int(lo[1]), int(hi[0]), int(hi[1]), ctypes.byref(cnt)):
        raise ValueError("VKernelAlg poly1_sturm_count failed")
    return int(cnt.value)


def vkssi_project_cyl_pair(r1: int, r2: int) -> dict[str, int]:
    """Run verified Stage V3 curved SSI projection on orthogonal cylinders (r1, r2)."""
    lib = get_strict_lib()
    du = ctypes.c_uint64(0)
    dv = ctypes.c_uint64(0)
    fl = ctypes.c_uint64(0)
    if not lib.pybs_vkssi_project_cyl_pair(int(r1), int(r2), ctypes.byref(du), ctypes.byref(dv), ctypes.byref(fl)):
        raise ValueError(f"VKernelCurvedSsi projection failed for r1={r1}, r2={r2}")
    return {"deg_u": int(du.value), "deg_v": int(dv.value), "flags": int(fl.value)}


def vkab_check_pinch_and_escalation(k_sheets: int = 2) -> dict[str, int]:
    """Run verified QuadricCsgProd + AnalyticTotal + VKernelAnalyticBool escalation & pinch check."""
    lib = get_strict_lib()
    esc = ctypes.c_uint64(0)
    tw = ctypes.c_uint64(0)
    if not lib.pybs_vkab_check_pinch_and_escalation(int(k_sheets), ctypes.byref(esc), ctypes.byref(tw)):
        raise ValueError(f"VKernelAnalyticBool pinch/escalation check failed for k={k_sheets}")
    return {"escalation_mask": int(esc.value), "n_twins": int(tw.value)}


def vkcad3d_check_convex_containment(
    a_kind: int,
    a_params: Sequence[int],
    b_kind: int,
    b_params: Sequence[int],
    eps: int = 0,
) -> bool:
    """Run verified Wave G4/G5 exact closed-form convex containment `B + eps subset int(A)`."""
    if len(a_params) != 6 or len(b_params) != 6:
        raise ValueError("a_params and b_params must each have 6 integer entries")
    lib = get_strict_lib()
    ap = (ctypes.c_int64 * 6)(*(int(v) for v in a_params))
    bp = (ctypes.c_int64 * 6)(*(int(v) for v in b_params))
    return bool(lib.pybs_vkcad3d_check_convex_containment(int(a_kind), ap, int(b_kind), bp, int(eps)))


def vkcad3d_check_2d_loop_simple(
    loops: Sequence[tuple[int, int, int]],
    segs: Sequence[tuple[int, int, int, int, int, int, int, int, int, int]],
    *,
    require_pos_area: bool = True,
) -> bool:
    """Run verified Wave G4/G5 exact 2D line/arc/circle loop simplicity & nesting validator."""
    lib = get_strict_lib()
    nl, ns = len(loops), len(segs)
    clps = (_PybsVkcad3dLoop2D * nl)(
        *(_PybsVkcad3dLoop2D(int(a), int(b), int(c), 0) for a, b, c in loops)
    )
    csgs = (_PybsVkcad3dSeg2D * ns)(
        *(_PybsVkcad3dSeg2D(*(int(x) for x in row)) for row in segs)
    )
    return bool(
        lib.pybs_vkcad3d_check_2d_loop_simple(
            clps, nl, csgs, ns, 1 if require_pos_area else 0
        )
    )


def vkcad3d_run_tangent_cad_demo(op: int = 1) -> dict[str, int]:
    """Run verified Wave G4/G5 constructive 3D Collins CAD pipeline on external tangent spheres."""
    lib = get_strict_lib()
    nb, nc, nbnd, nkill = (
        ctypes.c_uint64(0),
        ctypes.c_uint64(0),
        ctypes.c_uint64(0),
        ctypes.c_uint64(0),
    )
    if not lib.pybs_vkcad3d_run_tangent_cad_demo(
        int(op),
        ctypes.byref(nb),
        ctypes.byref(nc),
        ctypes.byref(nbnd),
        ctypes.byref(nkill),
    ):
        raise ValueError(f"VKernelCad3D build_and_regularize failed for op={op}")
    return {
        "n_base": int(nb.value),
        "n_cells": int(nc.value),
        "n_bnd": int(nbnd.value),
        "n_killed_low": int(nkill.value),
    }


def run_hlr_on_ptr(
    ptr: int,
    cam_i64: Sequence[int] = (0, 0, 0, -2, 1, 2, 1, -2, 2, 2, 2, 1, 3),
    *,
    include_creases: bool = True,
    include_hidden: bool = True,
    cap_segs: int = 2048,
) -> dict[str, Any]:
    """Run verified Stage V5a exact 2D analytical HLR on a strict polyhedral shell handle."""
    if len(cam_i64) != 13:
        raise ValueError("cam_i64 must have length 13: [ox,oy,oz, ux,uy,uz, vx,vy,vz, dx,dy,dz, s]")
    lib = get_strict_lib()
    c_cam = (ctypes.c_int64 * 13)(*(int(x) for x in cam_i64))
    segs_buf = (_PybsHlrSeg * int(cap_segs))()
    n_segs = ctypes.c_uint64(0)
    n_vis = ctypes.c_uint64(0)
    if not lib.pybs_run_hlr_shell(
        ptr,
        c_cam,
        1 if include_creases else 0,
        1 if include_hidden else 0,
        segs_buf,
        int(cap_segs),
        ctypes.byref(n_segs),
        ctypes.byref(n_vis),
    ):
        raise RuntimeError("VKernelHlr pybs_run_hlr_shell failed")
    segs = [
        {
            "u0": float(segs_buf[i].u0),
            "v0": float(segs_buf[i].v0),
            "u1": float(segs_buf[i].u1),
            "v1": float(segs_buf[i].v1),
            "visible": bool(segs_buf[i].visible),
            "edge_kind": int(segs_buf[i].edge_kind),
            "src_edge_id": int(segs_buf[i].src_edge_id),
        }
        for i in range(int(n_segs.value))
    ]
    return {"n_segs": int(n_segs.value), "n_visible": int(n_vis.value), "segs": segs}


def strict_make_cyl_ptr(cx: Fraction, cy: Fraction, z0: Fraction, z1: Fraction, r: Fraction) -> int:
    if any(v.denominator != 1 for v in (cx, cy, z0, z1, r)):
        raise StrictUnsupportedError("Strict analytic cylinder requires integer parameters")
    ptr = get_strict_lib().pybs_make_cyl_z_analytic(
        cx.numerator, cy.numerator, z0.numerator, z1.numerator, r.numerator
    )
    if not ptr:
        raise ValueError("Degenerate strict cylinder")
    return int(ptr)


def strict_make_sphere_ptr(cx: Fraction, cy: Fraction, cz: Fraction, r: Fraction) -> int:
    if any(v.denominator != 1 for v in (cx, cy, cz, r)):
        raise StrictUnsupportedError("Strict analytic sphere requires integer parameters")
    ptr = get_strict_lib().pybs_make_sphere_analytic(
        cx.numerator, cy.numerator, cz.numerator, r.numerator
    )
    if not ptr:
        raise ValueError("Degenerate strict sphere")
    return int(ptr)


def strict_make_box_ptr(vals: Sequence[int]) -> int:
    ptr = get_strict_lib().pybs_make_box_rat(*vals)
    if not ptr:
        raise ValueError("Degenerate strict box")
    return int(ptr)


def strict_make_extruded_holed_poly(
    loops: Sequence[tuple[Sequence[tuple[int, int]], bool]],
    z0: int,
    z1: int,
    scale_den: int = 1,
) -> int:
    xs: list[int] = []
    ys: list[int] = []
    starts: list[int] = []
    lens: list[int] = []
    holes: list[int] = []
    for pts, is_hole in loops:
        starts.append(len(xs))
        lens.append(len(pts))
        holes.append(1 if is_hole else 0)
        for px, py in pts:
            xs.append(int(px))
            ys.append(int(py))
    n_tot, n_lp = len(xs), len(loops)
    ptr = get_strict_lib().pybs_make_extruded_holed_poly_i64(
        (ctypes.c_int64 * n_tot)(*xs),
        (ctypes.c_int64 * n_tot)(*ys),
        n_tot,
        (ctypes.c_uint32 * n_lp)(*starts),
        (ctypes.c_uint32 * n_lp)(*lens),
        (ctypes.c_uint32 * n_lp)(*holes),
        n_lp,
        int(z0),
        int(z1),
        int(scale_den),
    )
    if not ptr:
        raise ValueError("Degenerate strict multi-hole polygon extrusion")
    return int(ptr)


def strict_stats_raw(ptr: int) -> dict[str, Any]:
    st = _PybsShellStats()
    if not get_strict_lib().pybs_shell_stats(ptr, ctypes.byref(st)):
        raise RuntimeError("pybs_shell_stats failed")
    return {
        "n_faces": int(st.n_faces),
        "n_sheets": int(st.n_shells),
        "n_gverts": int(st.n_verts),
        "n_gcurves": int(st.n_edges),
        "n_tverts": int(st.n_verts),
        "n_tedges": int(st.n_edges),
        "n_hes": int(st.n_hes),
        "n_hole_rings": max(0, int(st.n_loops) - int(st.n_faces)),
        "euler_chi": int(st.euler_chi),
        "genus": int(st.genus),
        "exact_vol": float(st.exact_vol),
        "bbox": tuple(float(st.bbox[i]) for i in range(6)),
    }


def strict_mesh_raw(ptr: int, segs_per_quad: int) -> tuple[list[float], list[float], list[int], int, bool]:
    lib = get_strict_lib()
    buf = _PybsMeshBuf()
    if not lib.pybs_export_mesh(ptr, int(segs_per_quad), ctypes.byref(buf)):
        raise RuntimeError("pybs_export_mesh failed")
    try:
        n = int(buf.n_tris)
        return (
            list(buf.positions[: 9 * n]) if n > 0 else [],
            list(buf.normals[: 9 * n]) if n > 0 else [],
            [int(buf.face_ids[i]) for i in range(n)] if n > 0 else [],
            n,
            bool(buf.watertight_ok),
        )
    finally:
        lib.pybs_free_mesh(ctypes.byref(buf))


def strict_export_step_raw(ptr: int, out_path: str, schema: str) -> dict[str, Any]:
    lib = get_strict_lib()
    rep = _PybsStepOut()
    lib.pybs_export_step_ex(
        ptr, out_path.encode("utf-8"), 1 if schema == "ap242" else 0, ctypes.byref(rep)
    )
    n_shells = 0
    if rep.ok:
        st = _PybsShellStats()
        if lib.pybs_shell_stats(ptr, ctypes.byref(st)):
            n_shells = int(st.n_shells)
        else:
            n_shells = 1
    return {
        "ok": bool(rep.ok),
        "path": out_path,
        "n_closed_shells": n_shells,
        "fail_reason": rep.fail_reason.decode("utf-8", errors="replace"),
        "step_verified_x64": bool(rep.x64_verified),
        "step_export_v2_used": bool(rep.ok and not rep.used_step_v3),
        "schema": schema,
        "x64_err_code": int(rep.x64_err_code),
    }


def strict_bool_raw(ptr_a: int, ptr_b: int, op: int) -> tuple[int, str]:
    cert_ok = ctypes.c_int32(0)
    err_buf = ctypes.create_string_buffer(256)
    ptr = get_strict_lib().pybs_boolean_op(
        ptr_a, ptr_b, op, ctypes.byref(cert_ok), err_buf, len(err_buf)
    )
    if not ptr or not cert_ok.value:
        return 0, err_buf.value.decode("utf-8", errors="replace") or "Strict Boolean failed closed"
    return int(ptr), ""


def verify_step_file_strict(path: str | os.PathLike[str], *, strict: bool = True) -> dict[str, Any]:
    lib = get_strict_lib()
    p_str = os.fspath(path)
    rep = _PybsStepOut()
    lib.pybs_verify_step_file(p_str.encode("utf-8"), 1 if strict else 0, ctypes.byref(rep))
    return {
        "ok": bool(rep.ok),
        "path": p_str,
        "x64_verified": bool(rep.x64_verified),
        "byte_len": int(rep.byte_len),
        "x64_err_code": int(rep.x64_err_code),
        "fail_reason": rep.fail_reason.decode("utf-8", errors="replace"),
    }


def slvs2_ball_sin_cos_strict(mid_m: int, rad_m: int, exp: int) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    lib = get_strict_lib()
    x = _PybsFb64(int(mid_m), int(rad_m), int(exp))
    so = _PybsFb64()
    co = _PybsFb64()
    if not lib.pybs_slvs2_ball_sin_cos(ctypes.byref(so), ctypes.byref(co), ctypes.byref(x)):
        raise RuntimeError("pybs_slvs2_ball_sin_cos failed")
    return (int(so.mid_m), int(so.rad_m), int(so.exp)), (int(co.mid_m), int(co.rad_m), int(co.exp))


# ============================================================================
# Strict Verified CAD Studio Catalog (ZERO brep_exact_core.c)
# ============================================================================

STRICT_STUDIO_MODELS: dict[str, dict[str, Any]] = {
    "strict_csg_bracket": {
        "id": "strict_csg_bracket",
        "name": "Strict Verified Polyhedral CSG Bracket",
        "category": "strict_v5d",
        "description": "Multi-step verified VKernelPoly + PolyBoolTotal bracket: plate [0,40]x[0,20]x[0,6] + boss - parametric through-pocket at x=p.",
        "param_name": "p",
        "param_label": "Pocket X-Offset",
        "param_unit": "mm",
        "param_default": 10.0,
        "param_default_exact": "10",
        "dom_lo": 4.0,
        "dom_hi": 20.0,
        "step": 1.0,
        "presets": [
            {"label": "Nominal (10 mm)", "value": 10.0, "exact": "10"},
            {"label": "Shifted (14 mm)", "value": 14.0, "exact": "14"},
        ],
        "field_badge": "Q (Strict Verified x64)",
        "lean_ref": "VKernelPoly + PolyBoolTotal + StepExport v2",
    },
    "strict_filleted_block": {
        "id": "strict_filleted_block",
        "name": "Strict Verified 8-Edge Filleted Block",
        "category": "strict_v5d",
        "description": "Exact analytic rolling-ball 8-edge fillet (4 vertical + 4 top edges + 4 top corner spheres, 18 faces, flat bottom) via verified VKernelFillet.",
        "param_name": "r",
        "param_label": "Fillet Radius",
        "param_unit": "mm",
        "param_default": 2.0,
        "param_default_exact": "2",
        "dom_lo": 1.0,
        "dom_hi": 4.0,
        "step": 1.0,
        "presets": [
            {"label": "r = 2 mm", "value": 2.0, "exact": "2"},
            {"label": "r = 3 mm", "value": 3.0, "exact": "3"},
        ],
        "field_badge": "Q (VKernelFillet x64)",
        "lean_ref": "VKernelFillet + StepVerify --strict",
    },
    "strict_rounded_box": {
        "id": "strict_rounded_box",
        "name": "Strict Verified Minkowski Rounded Box",
        "category": "strict_v5d",
        "description": "Complete 26-face Minkowski-dilated rounded box Box(+)B_r via verified VKernelFillet.",
        "param_name": "r",
        "param_label": "Rounding Radius",
        "param_unit": "mm",
        "param_default": 2.0,
        "param_default_exact": "2",
        "dom_lo": 1.0,
        "dom_hi": 6.0,
        "step": 1.0,
        "presets": [{"label": "r = 2 mm", "value": 2.0, "exact": "2"}],
        "field_badge": "Q (VKernelFillet x64)",
        "lean_ref": "VKernelFillet.produce_rounded_box",
    },
    "strict_chamfered_cube": {
        "id": "strict_chamfered_cube",
        "name": "Strict Verified Chamfered Block",
        "category": "strict_v5d",
        "description": "4-edge top chamfer on [0,20]^3 via verified MinkowskiProd + VKernelPoly halfspace materializer.",
        "param_name": "p",
        "param_label": "Chamfer Setback",
        "param_unit": "mm",
        "param_default": 3.0,
        "param_default_exact": "3",
        "dom_lo": 1.0,
        "dom_hi": 8.0,
        "step": 1.0,
        "presets": [{"label": "Setback 3 mm", "value": 3.0, "exact": "3"}],
        "field_badge": "Q (MinkowskiProd x64)",
        "lean_ref": "MinkowskiProd + VKernelPoly",
    },
    "strict_steinmetz": {
        "id": "strict_steinmetz",
        "name": "Strict Verified Steinmetz Bicylinder",
        "category": "strict_v5d",
        "description": "Orthogonal Cylinder X ∩ Cylinder Y with exact ELLIPSE SSI via VKernelAnalyticBool + StepExportV3.",
        "param_name": "r",
        "param_label": "Cylinder Radius",
        "param_unit": "mm",
        "param_default": 16.0,
        "param_default_exact": "16",
        "dom_lo": 4.0,
        "dom_hi": 32.0,
        "step": 2.0,
        "presets": [{"label": "R = 16 mm", "value": 16.0, "exact": "16"}],
        "field_badge": "Curved Analytic (V4a+V4b)",
        "lean_ref": "VKernelAnalyticBool + StepExportV3",
    },
    "strict_sphere_in_box_void": {
        "id": "strict_sphere_in_box_void",
        "name": "Strict Verified Hollow Cavity (Box - Sphere)",
        "category": "strict_v5d",
        "description": "Nested spherical void inside [-10,10]^3 box exporting BREP_WITH_VOIDS + AIC 514 WR5 via StepExportV3.",
        "param_name": "r",
        "param_label": "Cavity Radius",
        "param_unit": "mm",
        "param_default": 5.0,
        "param_default_exact": "5",
        "dom_lo": 2.0,
        "dom_hi": 8.0,
        "step": 1.0,
        "presets": [{"label": "r = 5 mm", "value": 5.0, "exact": "5"}],
        "field_badge": "Curved Analytic WR5 (V4a+V4b)",
        "lean_ref": "VKernelAnalyticBool + StepExportV3",
    },
    "strict_torus_sphere_diff": {
        "id": "strict_torus_sphere_diff",
        "name": "Strict Verified Torus-Sphere Boolean",
        "category": "strict_v5d",
        "description": "Exact Pythagorean Sphere(20) - Torus(21,13) with exact rho=16, z=+-12 intersection circles via StepExportV3.",
        "param_name": "p",
        "param_label": "Scale (fixed 1)",
        "param_unit": "x",
        "param_default": 1.0,
        "param_default_exact": "1",
        "dom_lo": 1.0,
        "dom_hi": 1.0,
        "step": 1.0,
        "presets": [{"label": "Pythagorean (20,21,13)", "value": 1.0, "exact": "1"}],
        "field_badge": "Curved Analytic Torus (V4a+V4b)",
        "lean_ref": "VKernelAnalyticBool + StepExportV3",
    },
}


def list_strict_models() -> list[dict[str, Any]]:
    return [copy.deepcopy(m) for m in STRICT_STUDIO_MODELS.values()]


def get_strict_valid_range(model_id: str) -> dict[str, Any]:
    if model_id not in STRICT_STUDIO_MODELS:
        raise KeyError(model_id)
    meta = STRICT_STUDIO_MODELS[model_id]
    lo = float(meta["dom_lo"])
    hi = float(meta["dom_hi"])
    return {
        "model_id": model_id,
        "strict_verified_only": True,
        "domain": [lo, hi],
        "formatted": f"[{meta['dom_lo']}, {meta['dom_hi']}]",
        "intervals": [
            {
                "lo": lo,
                "hi": hi,
                "lo_exact": str(int(lo)) if lo.is_integer() else str(lo),
                "hi_exact": str(int(hi)) if hi.is_integer() else str(hi),
                "lo_closed": True,
                "hi_closed": True,
                "text": f"[{meta['dom_lo']}, {meta['dom_hi']}]",
            }
        ],
        "bifurcations": [],
        "samples": [{"value": float(meta["param_default"]), "exact": str(meta["param_default_exact"]), "valid": True}],
        "flint_vr_used": False,
    }


def _parse_strict_int(val: Any, default: int, lo: int, hi: int, name: str) -> int:
    if val is None:
        return default
    f = Fraction(str(val))
    if f.denominator != 1:
        raise ValueError(f"{name} must be an integer in [{lo}, {hi}], got {val!r}")
    iv = int(f.numerator)
    if iv < lo or iv > hi:
        raise ValueError(f"{name}={iv} outside valid strict range [{lo}, {hi}]")
    return iv


def build_strict_model_solid(model_id: str, p: Any, solid_cls: type[Any]) -> tuple[Any, dict[str, Any]]:
    """Build a strict verified Studio model backed exclusively by `libpybrep_strict.so`."""
    if model_id not in STRICT_STUDIO_MODELS:
        raise KeyError(model_id)
    meta = copy.deepcopy(STRICT_STUDIO_MODELS[model_id])
    if model_id == "strict_csg_bracket":
        px = _parse_strict_int(p, 10, 4, 20, "p")
        plate = solid_cls(strict_make_box_ptr((0, 1, 0, 1, 0, 1, 40, 1, 20, 1, 6, 1)), _strict=True)
        boss = solid_cls(strict_make_box_ptr((26, 1, 4, 1, 6, 1, 36, 1, 16, 1, 12, 1)), _strict=True)
        pocket = solid_cls(strict_make_box_ptr((px - 3, 1, 7, 1, -1, 1, px + 3, 1, 13, 1, 14, 1)), _strict=True)
        try:
            u = plate.union(boss)
            try:
                sol = u.cut(pocket)
            finally:
                u.close()
        finally:
            plate.close()
            boss.close()
            pocket.close()
        meta.update({"p_exact": str(px), "p_float": float(px), "valid": True, "field_degree": 1})
        return sol, meta
    if model_id == "strict_filleted_block":
        r = _parse_strict_int(p, 2, 1, 4, "r")
        sol = solid_cls.make_filleted_box(0, 0, 0, 12, 14, 10, r, mode=PYBS_FILLET_4TOP)
        meta.update({"p_exact": str(r), "p_float": float(r), "valid": True, "field_degree": 1})
        return sol, meta
    if model_id == "strict_rounded_box":
        r = _parse_strict_int(p, 2, 1, 6, "r")
        sol = solid_cls.make_filleted_box(0, 0, 0, 10, 12, 14, r, mode=PYBS_FILLET_ROUNDED)
        meta.update({"p_exact": str(r), "p_float": float(r), "valid": True, "field_degree": 1})
        return sol, meta
    if model_id == "strict_chamfered_cube":
        sb = _parse_strict_int(p, 3, 1, 8, "p")
        sol = solid_cls.make_chamfered_box(0, 0, 0, 20, 20, 20, sb)
        meta.update({"p_exact": str(sb), "p_float": float(sb), "valid": True, "field_degree": 1})
        return sol, meta
    if model_id == "strict_steinmetz":
        r = _parse_strict_int(p, 16, 4, 32, "r")
        sol = solid_cls.make_analytic_preset(PYBS_PRESET_STEINMETZ, r)
        meta.update({"p_exact": str(r), "p_float": float(r), "valid": True, "field_degree": 2})
        return sol, meta
    if model_id == "strict_sphere_in_box_void":
        r = _parse_strict_int(p, 5, 2, 8, "r")
        sol = solid_cls.make_analytic_preset(PYBS_PRESET_SPHERE_IN_BOX_VOID, 10, r)
        meta.update({"p_exact": str(r), "p_float": float(r), "valid": True, "field_degree": 2})
        return sol, meta
    if model_id == "strict_torus_sphere_diff":
        sol = solid_cls.make_analytic_preset(PYBS_PRESET_TORUS_SPHERE_DIFF)
        meta.update({"p_exact": "1", "p_float": 1.0, "valid": True, "field_degree": 4})
        return sol, meta
    raise KeyError(model_id)
