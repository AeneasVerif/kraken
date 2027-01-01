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
# Stage P3a `NativeBRepVKernelCurvedBool` LP64 ABI-Locked Header
  (`BRep/Src/VKernelCurvedBoolHeader.lean`)

Data-pure C0 header (`brep_vkcb_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants for the General Face-Level Curved Analytic Boolean Kernel, wire-compatible
byte-for-byte with:
* `BRep/Src/Header.lean` (`brep_types.h`),
* `BRep/Src/VKernelAnalyticBoolHeader.lean` (`brep_vkab_types.h`: `BrepVkabI128`, `BrepVkabSurf`,
  `BrepVkabCsgNode`, `BrepVkabSolidDesc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkcb_types.h" "
#ifndef LEANQBE_BREP_VKCB_TYPES_H
#define LEANQBE_BREP_VKCB_TYPES_H

#include \"brep_vkab_types.h\"

/* Exact overflow-safe bounds matching Ref/VKernelCurvedBool.lean. */
#define BREP_VKCB_COORD_BOUND      16384ULL
#define BREP_VKCB_COORD_SPAN       32768ULL
#define BREP_VKCB_MAX_Q            4096ULL
#define BREP_VKCB_MAX_QS           8192ULL
#define BREP_VKCB_CURVE_MAX_Q      256ULL
#define BREP_VKCB_MAX_TOL          1048576ULL
#define BREP_VKCB_MAX_SAMPLES      4096ULL
#define BREP_VKCB_MAX_CELLS        4096ULL
#define BREP_VKCB_MAX_UV_Q         8ULL
#define BREP_VKCB_UV_PLANE_BOUND   4096ULL
#define BREP_VKCB_UV_ANGLE_BOUND   64ULL
#define BREP_VKCB_UV_AXIAL_BOUND   4096ULL
#define BREP_VKCB_SLAB_BOUND       268435456ULL /* 2^28 */
#define BREP_VKCB_SLAB_SPAN        536870912ULL /* 2^29 */
#define BREP_VKCB_MAX_STITCH       16384ULL

#define BREP_VKCB_EVAL_ERR         2LL
#define BREP_VKCB_CAP_ERR          5LL

/* Boolean opcodes (0=UNION, 1=INTER, 2=DIFF). */
#define BREP_VKCB_OP_UNION         0ULL
#define BREP_VKCB_OP_INTER         1ULL
#define BREP_VKCB_OP_DIFF          2ULL

/* Exact 2D plane-quadric conic kinds (0..7). */
#define BREP_VKCB_CONIC_EMPTY          0ULL
#define BREP_VKCB_CONIC_POINT          1ULL
#define BREP_VKCB_CONIC_LINE           2ULL
#define BREP_VKCB_CONIC_PAIR_OF_LINES  3ULL
#define BREP_VKCB_CONIC_CIRCLE         4ULL
#define BREP_VKCB_CONIC_ELLIPSE        5ULL
#define BREP_VKCB_CONIC_PARABOLA       6ULL
#define BREP_VKCB_CONIC_HYPERBOLA      7ULL

/* Boolean cell classification codes (0..3). */
#define BREP_VKCB_CLS_INSIDE       0ULL
#define BREP_VKCB_CLS_OUTSIDE      1ULL
#define BREP_VKCB_CLS_COINC_SAME   2ULL
#define BREP_VKCB_CLS_COINC_OPP    3ULL

/* Per-cell Boolean survival / orientation-flip output flags. */
#define BREP_VKCB_FLAG_KEEP        1ULL
#define BREP_VKCB_FLAG_FLIP        2ULL

/* 128-byte exact Plane-Quadric 2D conic equation A*u^2 + B*u*v + C*v^2 + D*u + E*v + F = 0. */
typedef struct {
  BrepVkabI128 a;         /* offset 0:   u^2 coeff */
  BrepVkabI128 b;         /* offset 16:  u*v coeff */
  BrepVkabI128 c;         /* offset 32:  v^2 coeff */
  BrepVkabI128 d;         /* offset 48:  u coeff   */
  BrepVkabI128 e;         /* offset 64:  v coeff   */
  BrepVkabI128 f;         /* offset 80:  const     */
  u64          kind;      /* offset 96:  BREP_VKCB_CONIC_* (0..7) */
  i64          disc_sgn;  /* offset 104: sign(B^2 - 4AC) in {-1, 0, +1} */
  i64          apex_dist; /* offset 112: (o_P - o_Q) . W_P */
  u64          flags;     /* offset 120: bit 0 = NONDEGENERATE (kind >= 4) */
} BrepVkcbConic2D;
_Static_assert(sizeof(BrepVkcbConic2D) == 128, \"BrepVkcbConic2D 128B\");
_Static_assert(offsetof(BrepVkcbConic2D, kind) == 96, \"BrepVkcbConic2D.kind\");
_Static_assert(offsetof(BrepVkcbConic2D, flags) == 120, \"BrepVkcbConic2D.flags\");

/* 32-byte exact rational implicit surface evaluation output. */
typedef struct {
  BrepVkabI128 val;     /* offset 0:  exact signed 128-bit q^deg * F_real(p/q) */
  i64          sign;    /* offset 16: exact sign in {-1, 0, +1} */
  u64          q_scale; /* offset 24: exact positive scale q^deg */
} BrepVkcbEvalOut;
_Static_assert(sizeof(BrepVkcbEvalOut) == 32, \"BrepVkcbEvalOut 32B\");
_Static_assert(offsetof(BrepVkcbEvalOut, sign) == 16, \"BrepVkcbEvalOut.sign\");

/* 32-byte exact rational 3D curve sample point (x_q/q, y_q/q, z_q/q). */
typedef struct {
  i64 x_q; /* offset 0  */
  i64 y_q; /* offset 8  */
  i64 z_q; /* offset 16 */
  u64 q;   /* offset 24: denominator in [1, 256] */
} BrepVkcbCurveSample;
_Static_assert(sizeof(BrepVkcbCurveSample) == 32, \"BrepVkcbCurveSample 32B\");
_Static_assert(offsetof(BrepVkcbCurveSample, q) == 24, \"BrepVkcbCurveSample.q\");

/* 32-byte rational 2D UV arrangement cell witness (u_num/q_uv, v_num/q_uv). */
typedef struct {
  i64 u_num;   /* offset 0  */
  i64 v_num;   /* offset 8  */
  u64 q_uv;    /* offset 16: denominator in [1, 8] */
  u64 cell_id; /* offset 24 */
} BrepVkcbUvCell;
_Static_assert(sizeof(BrepVkcbUvCell) == 32, \"BrepVkcbUvCell 32B\");
_Static_assert(offsetof(BrepVkcbUvCell, cell_id) == 24, \"BrepVkcbUvCell.cell_id\");

/* 16-byte caller-owned writable CSG scratch buffer descriptor (keeps <= 6 GPR args!). */
typedef struct {
  i64 *buf; /* offset 0  */
  u64  cap; /* offset 8  */
} BrepVkcbCsgScratch;
_Static_assert(sizeof(BrepVkcbCsgScratch) == 16, \"BrepVkcbCsgScratch 16B\");
_Static_assert(offsetof(BrepVkcbCsgScratch, cap) == 8, \"BrepVkcbCsgScratch.cap\");

/* 16-byte per-cell classification input for Boolean face selection. */
typedef struct {
  u64 cell_id; /* offset 0 */
  u64 cls;     /* offset 8: BREP_VKCB_CLS_* (0..3) */
} BrepVkcbCellClass;
_Static_assert(sizeof(BrepVkcbCellClass) == 16, \"BrepVkcbCellClass 16B\");
_Static_assert(offsetof(BrepVkcbCellClass, cls) == 8, \"BrepVkcbCellClass.cls\");

/* 32-byte side buffer bundle for Boolean face selection (keeps <= 6 GPR args!). */
typedef struct {
  const BrepVkcbCellClass *cells;     /* offset 0  */
  u64                      n_cells;   /* offset 8  */
  u64                     *out_flags; /* offset 16 */
  u64                      pad;       /* offset 24 */
} BrepVkcbSideBuf;
_Static_assert(sizeof(BrepVkcbSideBuf) == 32, \"BrepVkcbSideBuf 32B\");
_Static_assert(offsetof(BrepVkcbSideBuf, out_flags) == 16, \"BrepVkcbSideBuf.out_flags\");

/* 48-byte curved B-Rep stitch verification header. */
typedef struct {
  u64 n_verts;   /* offset 0:  1 <= n_verts <= 16384 */
  u64 n_edges;   /* offset 8:  1 <= n_edges <= 16384 */
  u64 n_hes;     /* offset 16: 2 <= n_hes <= 16384, n_hes == 2 * n_edges */
  u64 n_faces;   /* offset 24: 1 <= n_faces <= 16384 */
  u64 queue_cap; /* offset 32: must be >= n_faces */
  u64 pad;       /* offset 40 */
} BrepVkcbStitchHdr;
_Static_assert(sizeof(BrepVkcbStitchHdr) == 48, \"BrepVkcbStitchHdr 48B\");
_Static_assert(offsetof(BrepVkcbStitchHdr, queue_cap) == 32, \"BrepVkcbStitchHdr.queue_cap\");

/* 64-byte oriented curved B-Rep half-edge record for watertight stitching & shell BFS. */
typedef struct {
  u64 v0;      /* offset 0:  start vertex < n_verts */
  u64 v1;      /* offset 8:  end vertex < n_verts */
  u64 edge_id; /* offset 16: geometric 3D curve edge id < n_edges */
  u64 face_id; /* offset 24: owning face id < n_faces */
  u64 twin;    /* offset 32: twin half-edge id < n_hes */
  u64 next;    /* offset 40: next half-edge in face loop < n_hes */
  u64 prev;    /* offset 48: prev half-edge in face loop < n_hes */
  u64 sense;   /* offset 56: 0 or 1 (opposite on twin) */
} BrepVkcbStitchHe;
_Static_assert(sizeof(BrepVkcbStitchHe) == 64, \"BrepVkcbStitchHe 64B\");
_Static_assert(offsetof(BrepVkcbStitchHe, twin) == 32, \"BrepVkcbStitchHe.twin\");
_Static_assert(offsetof(BrepVkcbStitchHe, sense) == 56, \"BrepVkcbStitchHe.sense\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
