/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader

/-!
# Track C `NativeBRepVKernelCurvedEval` LP64 ABI-Locked Header
  (`BRep/Src/VKernelCurvedEvalHeader.lean`)

Data-pure C0 header (`brep_vkce_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants for the Verified Curved Boolean Host Evaluation Kernel:
1. Exact 2D periodic-UV planar half-edge arrangement (`brep_vkce_arrange_uv_2d`)
2. Exact 2D multi-ring point-in-UV-loop winding classifier (`brep_vkce_uv_point_winding`)
3. Exact 5-surface SSI monotone chain & cubic Bezier AABB certifier
   (`brep_vkce_certify_ssi_monotone_chain`)
4. Exact 128-bit Gauss-divergence volume & area bracket accumulator
   (`brep_vkce_accumulate_poly_vol_area`)
5. Exact multi-shell outer/cavity (`BREP_WITH_VOIDS`) volume, area, & tight AABB merger
   (`brep_vkce_merge_shell_vol_bounds`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkce_types.h" "
#ifndef LEANQBE_BREP_VKCE_TYPES_H
#define LEANQBE_BREP_VKCE_TYPES_H

#include \"brep_vkab_types.h\"

/* Exact overflow-safe bounds matching Ref/VKernelCurvedEval.lean. */
#define BREP_VKCE_UV_BOUND         268435456ULL    /* 2^28 */
#define BREP_VKCE_UV_SPAN          536870912ULL    /* 2^29 */
#define BREP_VKCE_MAX_SEGS         512ULL
#define BREP_VKCE_MAX_RINGS        256ULL
#define BREP_VKCE_MAX_POLY_PTS     4096ULL
#define BREP_VKCE_COORD_BOUND      16384ULL        /* 2^14 */
#define BREP_VKCE_COORD_SPAN       32768ULL        /* 2^15 */
#define BREP_VKCE_CURVE_MAX_Q      256ULL
#define BREP_VKCE_MAX_QS           8192ULL
#define BREP_VKCE_MAX_TOL          1048576ULL      /* 2^20 */
#define BREP_VKCE_MAX_SAMPLES      4096ULL
#define BREP_VKCE_MAX_STEP_SQ      1073741824ULL   /* 2^30 */
#define BREP_VKCE_MAX_TRIS         16384ULL
#define BREP_VKCE_MAX_SHELLS       1024ULL
#define BREP_VKCE_SHELL_HI_MAX     1125899906842624ULL /* 2^50 */
#define BREP_VKCE_SHELL_HI_SPAN    2251799813685248ULL /* 2^51 */

/* Explicit fail-closed status codes. */
#define BREP_VKCE_ERR_INTERSECT    7ULL

/* Exact 2D point-in-UV-loop winding classification return codes. */
#define BREP_VKCE_WIND_OUTSIDE     0ULL
#define BREP_VKCE_WIND_INSIDE      1ULL
#define BREP_VKCE_WIND_ON_BOUNDARY 2ULL
#define BREP_VKCE_WIND_ERR         3ULL

/* 16-byte exact 2D UV coordinate point. */
typedef struct {
  i64 u; /* offset 0 */
  i64 v; /* offset 8 */
} BrepVkceUvPt;
_Static_assert(sizeof(BrepVkceUvPt) == 16, \"BrepVkceUvPt 16B\");
_Static_assert(offsetof(BrepVkceUvPt, v) == 8, \"BrepVkceUvPt.v\");

/* 48-byte exact 2D UV directed segment (u0, v0) -> (u1, v1). */
typedef struct {
  i64 u0;        /* offset 0  */
  i64 v0;        /* offset 8  */
  i64 u1;        /* offset 16 */
  i64 v1;        /* offset 24 */
  u64 curve_tag; /* offset 32 */
  u64 flags;     /* offset 40 */
} BrepVkceUvSeg;
_Static_assert(sizeof(BrepVkceUvSeg) == 48, \"BrepVkceUvSeg 48B\");
_Static_assert(offsetof(BrepVkceUvSeg, curve_tag) == 32, \"BrepVkceUvSeg.curve_tag\");

/* 32-byte UV planar arrangement descriptor (read-only). */
typedef struct {
  u64 n_segs;   /* offset 0:  1 <= n_segs <= 512 */
  i64 u_period; /* offset 8:  0 (non-periodic) or 1 <= u_period <= 2^28 */
  u64 he_cap;   /* offset 16: must be >= 2 * n_segs */
  u64 loop_cap; /* offset 24: must be >= actual n_loops */
} BrepVkceUvArrDesc;
_Static_assert(sizeof(BrepVkceUvArrDesc) == 32, \"BrepVkceUvArrDesc 32B\");
_Static_assert(offsetof(BrepVkceUvArrDesc, loop_cap) == 24, \"BrepVkceUvArrDesc.loop_cap\");

/* 64-byte UV planar arrangement half-edge output record. */
typedef struct {
  u64 v0;        /* offset 0  */
  u64 v1;        /* offset 8  */
  u64 twin;      /* offset 16 */
  u64 next;      /* offset 24 */
  u64 prev;      /* offset 32 */
  u64 face_loop; /* offset 40 */
  u64 seg_id;    /* offset 48 */
  u64 dir_sense; /* offset 56: 0 = fwd, 1 = rev */
} BrepVkceUvHe;
_Static_assert(sizeof(BrepVkceUvHe) == 64, \"BrepVkceUvHe 64B\");
_Static_assert(offsetof(BrepVkceUvHe, face_loop) == 40, \"BrepVkceUvHe.face_loop\");

/* 48-byte UV planar arrangement closed face loop output record. */
typedef struct {
  u64          first_he; /* offset 0  */
  u64          n_edges;  /* offset 8  */
  BrepVkabI128 area2;    /* offset 16: exact signed 128-bit 2 * Area(L) */
  i64          area_sgn; /* offset 32: -1 (CW hole), 0 (degen), +1 (CCW outer) */
  u64          pad;      /* offset 40 */
} BrepVkceUvLoop;
_Static_assert(sizeof(BrepVkceUvLoop) == 48, \"BrepVkceUvLoop 48B\");
_Static_assert(offsetof(BrepVkceUvLoop, area_sgn) == 32, \"BrepVkceUvLoop.area_sgn\");

/* 64-byte caller-supplied scratch + summary counts for UV arrangement. */
typedef struct {
  BrepVkceUvPt *verts;    /* offset 0:  [vert_cap] unique UV vertices */
  u64           vert_cap; /* offset 8:  must be >= n_verts */
  u64          *order;    /* offset 16: [he_cap] angular sort scratch */
  u64          *visited;  /* offset 24: [he_cap] loop trace visited flags */
  u64           n_verts;  /* offset 32: OUTPUT unique vertex count */
  u64           n_hes;    /* offset 40: OUTPUT 2 * n_segs */
  u64           n_loops;  /* offset 48: OUTPUT extracted closed loop count */
  u64           pad;      /* offset 56 */
} BrepVkceUvArrScratch;
_Static_assert(sizeof(BrepVkceUvArrScratch) == 64, \"BrepVkceUvArrScratch 64B\");
_Static_assert(offsetof(BrepVkceUvArrScratch, n_loops) == 48, \"BrepVkceUvArrScratch.n_loops\");

/* 16-byte closed ring slice descriptor for multi-hole UV winding test. */
typedef struct {
  u64 start; /* offset 0: first vertex index in pts[] */
  u64 count; /* offset 8: >= 3 vertices in ring */
} BrepVkceUvRingSpan;
_Static_assert(sizeof(BrepVkceUvRingSpan) == 16, \"BrepVkceUvRingSpan 16B\");
_Static_assert(offsetof(BrepVkceUvRingSpan, count) == 8, \"BrepVkceUvRingSpan.count\");

/* 64-byte 3D+UV rational curve sample point (x_q/q, y_q/q, z_q/q, u, v, t). */
typedef struct {
  i64 x_q; /* offset 0  */
  i64 y_q; /* offset 8  */
  i64 z_q; /* offset 16 */
  u64 q;   /* offset 24: denominator in [1, 256] */
  i64 u;   /* offset 32 */
  i64 v;   /* offset 40 */
  i64 t;   /* offset 48: strictly monotone curve parameter */
  u64 pad; /* offset 56 */
} BrepVkceSsiSample;
_Static_assert(sizeof(BrepVkceSsiSample) == 64, \"BrepVkceSsiSample 64B\");
_Static_assert(offsetof(BrepVkceSsiSample, t) == 48, \"BrepVkceSsiSample.t\");

/* 80-byte SSI monotone chain + cubic Bezier certifier configuration. */
typedef struct {
  u64                      n_pts;         /* offset 0:  2 <= n_pts <= 4096 */
  u64                      tol_a_num;     /* offset 8:  <= 1048576 */
  u64                      tol_a_den;     /* offset 16: 1 <= tol_a_den <= 1048576 */
  u64                      tol_b_num;     /* offset 24: <= 1048576 */
  u64                      tol_b_den;     /* offset 32: 1 <= tol_b_den <= 1048576 */
  u64                      max_step_sq;   /* offset 40: <= 2^30 */
  u64                      has_endpoints; /* offset 48: 0 or 1 */
  u64                      has_bezier;    /* offset 56: 0 or 1 */
  const BrepVkceSsiSample *endpoints;     /* offset 64: [2] when has_endpoints == 1 */
  const BrepVkceSsiSample *bez_ctrl;      /* offset 72: [4] when has_bezier == 1 */
} BrepVkceSsiCertCfg;
_Static_assert(sizeof(BrepVkceSsiCertCfg) == 80, \"BrepVkceSsiCertCfg 80B\");
_Static_assert(offsetof(BrepVkceSsiCertCfg, bez_ctrl) == 72, \"BrepVkceSsiCertCfg.bez_ctrl\");

/* 64-byte certified SSI chain & convex-hull AABB enclosure output. */
typedef struct {
  i64 min_x;        /* offset 0  */
  i64 min_y;        /* offset 8  */
  i64 min_z;        /* offset 16 */
  i64 max_x;        /* offset 24 */
  i64 max_y;        /* offset 32 */
  i64 max_z;        /* offset 40 */
  u64 n_checked;    /* offset 48 */
  u64 bez_enclosed; /* offset 56: 1 iff cubic Bezier convex-hull AABB certified */
} BrepVkceSsiCertOut;
_Static_assert(sizeof(BrepVkceSsiCertOut) == 64, \"BrepVkceSsiCertOut 64B\");
_Static_assert(offsetof(BrepVkceSsiCertOut, bez_enclosed) == 56,
               \"BrepVkceSsiCertOut.bez_enclosed\");

/* 80-byte oriented 3D triangle with certified chord-deviation error bound. */
typedef struct {
  i64 x0;        /* offset 0  */
  i64 y0;        /* offset 8  */
  i64 z0;        /* offset 16 */
  i64 x1;        /* offset 24 */
  i64 y1;        /* offset 32 */
  i64 z1;        /* offset 40 */
  i64 x2;        /* offset 48 */
  i64 y2;        /* offset 56 */
  i64 z2;        /* offset 64 */
  u64 eps_chord; /* offset 72: <= 16384 */
} BrepVkceTri3;
_Static_assert(sizeof(BrepVkceTri3) == 80, \"BrepVkceTri3 80B\");
_Static_assert(offsetof(BrepVkceTri3, eps_chord) == 72, \"BrepVkceTri3.eps_chord\");

/* 128-byte exact 128-bit Gauss-divergence volume & area bracket accumulator. */
typedef struct {
  BrepVkabI128 vol6;     /* offset 0:   exact 128-bit sum det(v0, v1, v2) */
  BrepVkabI128 vol6_lo;  /* offset 16:  vol6 - vol6_err */
  BrepVkabI128 vol6_hi;  /* offset 32:  vol6 + vol6_err */
  BrepVkabI128 area2_sq; /* offset 48:  exact 128-bit sum ||(v1-v0)x(v2-v0)||^2 */
  BrepVkabI128 area2_lo; /* offset 64:  sum floor(||n_i||) */
  BrepVkabI128 area2_hi; /* offset 80:  sum (ceil(||n_i||) + 2*eps_chord*L1_i) */
  BrepVkabI128 vol6_err; /* offset 96:  sum 3*eps_chord*ceil(||n_i||) */
  u64          n_tris;   /* offset 112 */
  u64          pad;      /* offset 120 */
} BrepVkceVolAreaAcc;
_Static_assert(sizeof(BrepVkceVolAreaAcc) == 128, \"BrepVkceVolAreaAcc 128B\");
_Static_assert(offsetof(BrepVkceVolAreaAcc, n_tris) == 112, \"BrepVkceVolAreaAcc.n_tris\");

/* 128-byte per-shell volume/area & AABB descriptor for BREP_WITH_VOIDS merger. */
typedef struct {
  BrepVkabI128 vol6;      /* offset 0:   > 0 outer, < 0 cavity */
  BrepVkabI128 vol6_err;  /* offset 16:  >= 0 */
  BrepVkabI128 area2_lo;  /* offset 32:  >= 0 */
  BrepVkabI128 area2_hi;  /* offset 48:  >= area2_lo */
  i64          min_x;     /* offset 64  */
  i64          min_y;     /* offset 72  */
  i64          min_z;     /* offset 80  */
  i64          max_x;     /* offset 88  */
  i64          max_y;     /* offset 96  */
  i64          max_z;     /* offset 104 */
  u64          is_cavity; /* offset 112: 0 = outer, 1 = cavity */
  u64          pad;       /* offset 120 */
} BrepVkceShellDesc;
_Static_assert(sizeof(BrepVkceShellDesc) == 128, \"BrepVkceShellDesc 128B\");
_Static_assert(offsetof(BrepVkceShellDesc, is_cavity) == 112, \"BrepVkceShellDesc.is_cavity\");

/* 144-byte merged multi-shell solid volume/area & tight AABB output. */
typedef struct {
  BrepVkabI128 total_vol6;     /* offset 0   */
  BrepVkabI128 total_vol6_lo;  /* offset 16  */
  BrepVkabI128 total_vol6_hi;  /* offset 32  */
  BrepVkabI128 total_area2_lo; /* offset 48  */
  BrepVkabI128 total_area2_hi; /* offset 64  */
  i64          min_x;          /* offset 80  */
  i64          min_y;          /* offset 88  */
  i64          min_z;          /* offset 96  */
  i64          max_x;          /* offset 104 */
  i64          max_y;          /* offset 112 */
  i64          max_z;          /* offset 120 */
  u64          n_outer;        /* offset 128 */
  u64          n_cavity;       /* offset 136 */
} BrepVkceMergedSolid;
_Static_assert(sizeof(BrepVkceMergedSolid) == 144, \"BrepVkceMergedSolid 144B\");
_Static_assert(offsetof(BrepVkceMergedSolid, n_cavity) == 136, \"BrepVkceMergedSolid.n_cavity\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
