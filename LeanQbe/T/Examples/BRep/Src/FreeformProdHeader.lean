/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header

/-!
# Track D `NativeBRepFreeformProd` LP64 ABI-Locked Header
  (`BRep/Src/FreeformProdHeader.lean`)

Data-pure C0 header (`brep_freeform_prod_types.h`) defining all LP64 `_Static_assert`-locked
structs and exact overflow-safe bounds for the Verified Freeform NURBS Producer
(`EntityBezier2D` extrude, `GroupLoft` ruled & Catmull-Rom cubic loft, `GroupPipe`
orthonormal Bishop-frame sweep with non-foldback elbow guard, and exact rational
Bernstein surface evaluation + convex-hull AABB certifier).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.FreeformProd

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_freeform_prod_types.h" "
#ifndef LEANQBE_BREP_FREEFORM_PROD_TYPES_H
#define LEANQBE_BREP_FREEFORM_PROD_TYPES_H

#include \"brep_types.h\"

/* Status codes (extends brep_types.h; 0 exits, 0 externs). */
#define BREP_FFP_OK                1ULL
#define BREP_FFP_ERR_CAPACITY      5ULL
#define BREP_FFP_ERR_CERT_FAIL     6ULL
#define BREP_FFP_ERR_FOLDBACK      7ULL

/* Exact overflow-safe bounds matching Ref/FreeformProd.lean. */
#define BREP_FFP_ORIGIN_BOUND      1024ULL
#define BREP_FFP_ORIGIN_SPAN       2048ULL
#define BREP_FFP_AXIS_BOUND        256ULL
#define BREP_FFP_AXIS_SPAN         512ULL
#define BREP_FFP_HEIGHT_BOUND      1024ULL
#define BREP_FFP_HEIGHT_SPAN       2048ULL
#define BREP_FFP_PROF_COORD_BOUND  16384ULL
#define BREP_FFP_PROF_COORD_SPAN   32768ULL
#define BREP_FFP_PROF_WEIGHT_MAX   64ULL
#define BREP_FFP_LOFT_COORD_BOUND  1048576ULL
#define BREP_FFP_LOFT_COORD_SPAN   2097152ULL
#define BREP_FFP_LOFT_WEIGHT_MAX   256ULL
#define BREP_FFP_PATCH_COORD_BOUND 1073741824ULL
#define BREP_FFP_PATCH_COORD_SPAN  2147483648ULL
#define BREP_FFP_PATCH_WEIGHT_MAX  1048576ULL
#define BREP_FFP_CURV_MAX          1048576ULL
#define BREP_FFP_EVAL_DEN_MAX      32ULL
#define BREP_FFP_MAX_SEGS          256ULL
#define BREP_FFP_MAX_STATIONS      64ULL
#define BREP_FFP_MAX_LOOP_PTS      192ULL

/* Segment / loft / sweep modes and seam flags. */
#define BREP_FFP_SEG_CUBIC         0ULL
#define BREP_FFP_SEG_LINE          1ULL
#define BREP_FFP_MODE_RULED        0ULL
#define BREP_FFP_MODE_CUBIC        1ULL

#define BREP_FFP_SEAM_CLOSED_U     1ULL
#define BREP_FFP_SEAM_C1_V_PREV    2ULL
#define BREP_FFP_SEAM_C1_V_NEXT    4ULL

/* 32-byte homogeneous 3D rational control point (wx/w, wy/w, wz/w), w >= 1.
 * Byte-for-byte ABI-identical to BrepRatCtrlPt (BezierCert). */
typedef struct {
  i64 wx; /* offset 0  */
  i64 wy; /* offset 8  */
  i64 wz; /* offset 16 */
  i64 w;  /* offset 24 */
} BrepFfpRatPt3;

_Static_assert(sizeof(BrepFfpRatPt3) == 32, \"BrepFfpRatPt3 must be 32 bytes\");
_Static_assert(offsetof(BrepFfpRatPt3, wx) == 0, \"BrepFfpRatPt3.wx\");
_Static_assert(offsetof(BrepFfpRatPt3, wy) == 8, \"BrepFfpRatPt3.wy\");
_Static_assert(offsetof(BrepFfpRatPt3, wz) == 16, \"BrepFfpRatPt3.wz\");
_Static_assert(offsetof(BrepFfpRatPt3, w) == 24, \"BrepFfpRatPt3.w\");

/* 32-byte homogeneous 2D rational profile point (wu/w, wv/w), w >= 1. */
typedef struct {
  i64 wu;  /* offset 0  */
  i64 wv;  /* offset 8  */
  i64 w;   /* offset 16 */
  i64 pad; /* offset 24 */
} BrepFfpRatPt2;

_Static_assert(sizeof(BrepFfpRatPt2) == 32, \"BrepFfpRatPt2 must be 32 bytes\");
_Static_assert(offsetof(BrepFfpRatPt2, w) == 16, \"BrepFfpRatPt2.w\");

/* 64-byte rational 3D AABB [xmin/scale_den, xmax/scale_den] x ...
 * Byte-for-byte ABI-identical to BrepBezierBox3 (BezierCert). */
typedef struct {
  i64 xmin;      /* offset 0  */
  i64 xmax;      /* offset 8  */
  i64 ymin;      /* offset 16 */
  i64 ymax;      /* offset 24 */
  i64 zmin;      /* offset 32 */
  i64 zmax;      /* offset 40 */
  i64 scale_den; /* offset 48 */
  i64 pad;       /* offset 56 */
} BrepFfpBox3;

_Static_assert(sizeof(BrepFfpBox3) == 64, \"BrepFfpBox3 must be 64 bytes\");
_Static_assert(offsetof(BrepFfpBox3, scale_den) == 48, \"BrepFfpBox3.scale_den\");

/* 112-byte right-handed scaled orthonormal 3D frame (O, U, V, W, s) + optional curv_num.
 * Used as workplane (O, U, V, W) in extrude and Bishop section frame (P, N, B, T) in pipe. */
typedef struct {
  i64 ox;       /* offset 0   */
  i64 oy;       /* offset 8   */
  i64 oz;       /* offset 16  */
  i64 ux;       /* offset 24  */
  i64 uy;       /* offset 32  */
  i64 uz;       /* offset 40  */
  i64 vx;       /* offset 48  */
  i64 vy;       /* offset 56  */
  i64 vz;       /* offset 64  */
  i64 wx;       /* offset 72  */
  i64 wy;       /* offset 80  */
  i64 wz;       /* offset 88  */
  i64 s;        /* offset 96:  1 <= s <= 256, U.U = V.V = W.W = s^2, det = s^3 */
  i64 curv_num; /* offset 104: >= 0 curvature numerator (pipe) or 0 (workplane) */
} BrepFfpFrame;

_Static_assert(sizeof(BrepFfpFrame) == 112, \"BrepFfpFrame must be 112 bytes\");
_Static_assert(offsetof(BrepFfpFrame, ux) == 24, \"BrepFfpFrame.ux\");
_Static_assert(offsetof(BrepFfpFrame, vx) == 48, \"BrepFfpFrame.vx\");
_Static_assert(offsetof(BrepFfpFrame, wx) == 72, \"BrepFfpFrame.wx\");
_Static_assert(offsetof(BrepFfpFrame, s) == 96, \"BrepFfpFrame.s\");
_Static_assert(offsetof(BrepFfpFrame, curv_num) == 104, \"BrepFfpFrame.curv_num\");

/* 112-byte 2D rational cubic Bezier / line profile segment on workplane. */
typedef struct {
  i64 wu0;      /* offset 0   */
  i64 wv0;      /* offset 8   */
  i64 w0;       /* offset 16  */
  i64 wu1;      /* offset 24  */
  i64 wv1;      /* offset 32  */
  i64 w1;       /* offset 40  */
  i64 wu2;      /* offset 48  */
  i64 wv2;      /* offset 56  */
  i64 w2;       /* offset 64  */
  i64 wu3;      /* offset 72  */
  i64 wv3;      /* offset 80  */
  i64 w3;       /* offset 88  */
  u64 seg_kind; /* offset 96:  0 = cubic, 1 = line (auto degree-elevated to cubic) */
  u64 pad;      /* offset 104 */
} BrepFfpBezier2DSeg;

_Static_assert(sizeof(BrepFfpBezier2DSeg) == 112, \"BrepFfpBezier2DSeg must be 112 bytes\");
_Static_assert(offsetof(BrepFfpBezier2DSeg, wu3) == 72, \"BrepFfpBezier2DSeg.wu3\");
_Static_assert(offsetof(BrepFfpBezier2DSeg, seg_kind) == 96, \"BrepFfpBezier2DSeg.seg_kind\");

/* 768-byte certified degree-(du,dv) rational Bezier / clamped uniform B-spline patch
 * ready for StepExportV3 (B_SPLINE_SURFACE_WITH_KNOTS). */
typedef struct {
  u64           deg_u;      /* offset 0:   1..3 */
  u64           deg_v;      /* offset 8:   1..3 */
  u64           patch_id;   /* offset 16 */
  u64           n_knots_u;  /* offset 24:  2*(deg_u + 1) */
  u64           n_knots_v;  /* offset 32:  2*(deg_v + 1) */
  u64           seam_flags; /* offset 40:  CLOSED_U | C1_V_PREV | C1_V_NEXT */
  u64           pad0;       /* offset 48 */
  u64           pad1;       /* offset 56 */
  BrepFfpBox3   aabb;       /* offset 64:  64 bytes, certified convex-hull AABB */
  u64           knots_u[8]; /* offset 128: clamped uniform [0^{du+1}, 1^{du+1}] */
  u64           knots_v[8]; /* offset 192: clamped uniform [0^{dv+1}, 1^{dv+1}] */
  BrepFfpRatPt3 ctrl[16];   /* offset 256: ctrl[i*4 + j], 0 <= i <= du, 0 <= j <= dv */
} BrepFfpPatch;

_Static_assert(sizeof(BrepFfpPatch) == 768, \"BrepFfpPatch must be 768 bytes\");
_Static_assert(offsetof(BrepFfpPatch, aabb) == 64, \"BrepFfpPatch.aabb\");
_Static_assert(offsetof(BrepFfpPatch, knots_u) == 128, \"BrepFfpPatch.knots_u\");
_Static_assert(offsetof(BrepFfpPatch, knots_v) == 192, \"BrepFfpPatch.knots_v\");
_Static_assert(offsetof(BrepFfpPatch, ctrl) == 256, \"BrepFfpPatch.ctrl\");

/* 32-byte patch output buffer header. */
typedef struct {
  BrepFfpPatch *patches; /* offset 0  */
  u64           cap;     /* offset 8  */
  u64           count;   /* offset 16 */
  u64           pad;     /* offset 24 */
} BrepFfpPatchBuf;

_Static_assert(sizeof(BrepFfpPatchBuf) == 32, \"BrepFfpPatchBuf must be 32 bytes\");
_Static_assert(offsetof(BrepFfpPatchBuf, count) == 16, \"BrepFfpPatchBuf.count\");

/* 32-byte input descriptor for brep_ffp_extrude_bezier2d. */
typedef struct {
  const BrepFfpFrame       *wp;     /* offset 0  */
  const BrepFfpBezier2DSeg *segs;   /* offset 8  */
  u64                       n_segs; /* offset 16 */
  i64                       height; /* offset 24: nonzero, |height| <= 1024 */
} BrepFfpExtrudeIn;

_Static_assert(sizeof(BrepFfpExtrudeIn) == 32, \"BrepFfpExtrudeIn must be 32 bytes\");
_Static_assert(offsetof(BrepFfpExtrudeIn, height) == 24, \"BrepFfpExtrudeIn.height\");

/* 48-byte input descriptor for brep_ffp_loft_ruled_and_cubic. */
typedef struct {
  const BrepFfpRatPt3 *stations;   /* offset 0:  flattened n_stations * n_pts */
  u64                  n_stations; /* offset 8:  2..64 */
  u64                  n_pts;      /* offset 16: n_segs (du=1) or 3*n_segs (du=3) */
  u64                  deg_u;      /* offset 24: 1 or 3 */
  u64                  mode;       /* offset 32: 0 = ruled (p,1), 1 = cubic C1 (p,3) */
  u64                  pad;        /* offset 40 */
} BrepFfpLoftIn;

_Static_assert(sizeof(BrepFfpLoftIn) == 48, \"BrepFfpLoftIn must be 48 bytes\");
_Static_assert(offsetof(BrepFfpLoftIn, mode) == 32, \"BrepFfpLoftIn.mode\");

/* 64-byte input descriptor for brep_ffp_pipe_sweep_frames. */
typedef struct {
  const BrepFfpFrame  *frames;     /* offset 0:  n_frames orthonormal frames */
  u64                  n_frames;   /* offset 8:  2..64 */
  const BrepFfpRatPt2 *profile;    /* offset 16: n_prof_pts 2D cross-section pts */
  u64                  n_prof_pts; /* offset 24: n_segs (du=1) or 3*n_segs (du=3) */
  u64                  deg_u;      /* offset 32: 1 or 3 */
  u64                  curv_den;   /* offset 40: 1..1048576 curvature denominator */
  u64                  mode;       /* offset 48: 0 = ruled (p,1), 1 = cubic C1 (p,3) */
  u64                  pad;        /* offset 56 */
} BrepFfpPipeIn;

_Static_assert(sizeof(BrepFfpPipeIn) == 64, \"BrepFfpPipeIn must be 64 bytes\");
_Static_assert(offsetof(BrepFfpPipeIn, curv_den) == 40, \"BrepFfpPipeIn.curv_den\");
_Static_assert(offsetof(BrepFfpPipeIn, mode) == 48, \"BrepFfpPipeIn.mode\");

/* 48-byte input & 96-byte output for brep_ffp_eval_bezier_surf_box. */
typedef struct {
  u64 pu;         /* offset 0:  0 <= pu <= qu */
  u64 qu;         /* offset 8:  1 <= qu <= 32 */
  u64 pv;         /* offset 16: 0 <= pv <= qv */
  u64 qv;         /* offset 24: 1 <= qv <= 32 */
  u64 check_aabb; /* offset 32: 0 = compute only, 1 = also verify patch->aabb */
  u64 pad;        /* offset 40 */
} BrepFfpEvalIn;

_Static_assert(sizeof(BrepFfpEvalIn) == 48, \"BrepFfpEvalIn must be 48 bytes\");
_Static_assert(offsetof(BrepFfpEvalIn, check_aabb) == 32, \"BrepFfpEvalIn.check_aabb\");

typedef struct {
  BrepFfpRatPt3 pt;            /* offset 0:  exact homogeneous S(pu/qu, pv/qv) */
  BrepFfpBox3   computed_aabb; /* offset 32: exact integer convex-hull AABB */
} BrepFfpEvalOut;

_Static_assert(sizeof(BrepFfpEvalOut) == 96, \"BrepFfpEvalOut must be 96 bytes\");
_Static_assert(offsetof(BrepFfpEvalOut, computed_aabb) == 32, \"BrepFfpEvalOut.computed_aabb\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.FreeformProd
