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
# `NativeBRepNurbsSsi` LP64 ABI-Locked Header (`BRep/Src/NurbsSsiHeader.lean`)

Data-pure C0 header (`brep_nurbs_ssi_types.h`) defining all LP64 `_Static_assert`-locked structs
and overflow-safe constants for the Verified B-Spline & NURBS Core + Intersection & Ray
Classification Engine, byte-for-byte ABI-compatible with:
* `BRep/Src/VKernelAnalyticBoolHeader.lean` (`BrepVkabSurf`),
* `BRep/Src/BezierCert.lean` (`BrepRatCtrlPt`, `BrepBezierBox3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.NurbsSsi

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

@[expose] public section

c0_header! "brep_nurbs_ssi_types.h" "
#ifndef LEANQBE_BREP_NURBS_SSI_TYPES_H
#define LEANQBE_BREP_NURBS_SSI_TYPES_H

#include \"brep_vkab_types.h\"

/* Return codes (standard fail-closed 1 = ok, 0 = invalid input). */
#define BREP_NURBS_FAIL              0ULL
#define BREP_NURBS_OK                1ULL

/* Export 5 (analytic_hull_prune) classification codes. */
#define BREP_NURBS_MAY_INTERSECT     0LL
#define BREP_NURBS_PRUNE_POS         1LL
#define BREP_NURBS_PRUNE_NEG        (-1LL)

/* Export 6 (patch_pair_prune_and_cone) status codes. */
#define BREP_NURBS_PAIR_INDET        0ULL
#define BREP_NURBS_PAIR_DISJOINT     1ULL
#define BREP_NURBS_PAIR_TRANSVERSE   2ULL

/* Export 7 (ray_patch_krawczyk_cert) status codes. */
#define BREP_NURBS_RAY_INDET         0ULL
#define BREP_NURBS_RAY_UNIQUE_HIT    1ULL
#define BREP_NURBS_RAY_NO_HIT        2ULL

/* Capacity & overflow-safe integer bounds matching Ref/NurbsSsi.lean. */
#define BREP_NURBS_MAX_CTRL          16ULL
#define BREP_NURBS_MAX_KNOTS         20ULL
#define BREP_NURBS_AABB_SCALE        1024LL
#define BREP_NURBS_BERN_SCALE        16384LL
#define BREP_NURBS_NORM_SHIFT_LIM    268435456LL
#define BREP_NURBS_NORM_SHIFT_DEN    65536ULL

/* 32-byte homogeneous weighted integer control point (ABI match with BrepRatCtrlPt). */
typedef struct {
  i64 wx; /* offset 0  */
  i64 wy; /* offset 8  */
  i64 wz; /* offset 16 */
  i64 w;  /* offset 24: positive homogeneous weight w > 0 */
} BrepNurbsCtrlPt;
_Static_assert(sizeof(BrepNurbsCtrlPt) == 32, \"BrepNurbsCtrlPt 32B\");
_Static_assert(offsetof(BrepNurbsCtrlPt, w) == 24, \"BrepNurbsCtrlPt.w\");

/* 64-byte rational 3D AABB [xmin/scale_den, xmax/scale_den] x ...
 * (ABI match with BrepBezierBox3). */
typedef struct {
  i64 xmin;      /* offset 0  */
  i64 xmax;      /* offset 8  */
  i64 ymin;      /* offset 16 */
  i64 ymax;      /* offset 24 */
  i64 zmin;      /* offset 32 */
  i64 zmax;      /* offset 40 */
  i64 scale_den; /* offset 48 */
  i64 pad;       /* offset 56 */
} BrepNurbsBox3;
_Static_assert(sizeof(BrepNurbsBox3) == 64, \"BrepNurbsBox3 64B\");
_Static_assert(offsetof(BrepNurbsBox3, scale_den) == 48, \"BrepNurbsBox3.scale_den\");

/* 704-byte clamped rational B-spline curve (1 <= deg <= 3, deg+1 <= n_ctrl <= 16). */
typedef struct {
  u64             deg;        /* offset 0:   1..3 */
  u64             n_ctrl;     /* offset 8:   deg+1 .. 16 */
  i64             knot_scale; /* offset 16:  positive integer knot upper bound K */
  u64             pad;        /* offset 24 */
  BrepNurbsCtrlPt ctrl[16];   /* offset 32..543  (512B) */
  i64             knots[20];  /* offset 544..703 (160B) */
} BrepNurbsCurve;
_Static_assert(sizeof(BrepNurbsCurve) == 704, \"BrepNurbsCurve 704B\");
_Static_assert(offsetof(BrepNurbsCurve, ctrl) == 32, \"BrepNurbsCurve.ctrl\");
_Static_assert(offsetof(BrepNurbsCurve, knots) == 544, \"BrepNurbsCurve.knots\");

/* 64-byte exact rational curve evaluation + hodograph tangent output. */
typedef struct {
  i64 x;   /* offset 0:  exact homogeneous X */
  i64 y;   /* offset 8:  exact homogeneous Y */
  i64 z;   /* offset 16: exact homogeneous Z */
  i64 w;   /* offset 24: exact positive homogeneous W > 0 */
  i64 dx;  /* offset 32: positive-scaled exact affine tangent X */
  i64 dy;  /* offset 40: positive-scaled exact affine tangent Y */
  i64 dz;  /* offset 48: positive-scaled exact affine tangent Z */
  i64 pad; /* offset 56 */
} BrepNurbsEvalOut;
_Static_assert(sizeof(BrepNurbsEvalOut) == 64, \"BrepNurbsEvalOut 64B\");
_Static_assert(offsetof(BrepNurbsEvalOut, dx) == 32, \"BrepNurbsEvalOut.dx\");

/* 528-byte tensor-product rational Bezier patch (1 <= deg_u, deg_v <= 3, stride-4 ctrl grid). */
typedef struct {
  u64             deg_u;    /* offset 0:  1..3 */
  u64             deg_v;    /* offset 8:  1..3 */
  BrepNurbsCtrlPt ctrl[16]; /* offset 16..527: ctrl[i * 4 + j] */
} BrepNurbsPatch;
_Static_assert(sizeof(BrepNurbsPatch) == 528, \"BrepNurbsPatch 528B\");
_Static_assert(offsetof(BrepNurbsPatch, ctrl) == 16, \"BrepNurbsPatch.ctrl\");

/* 16-byte NURBS-NURBS separation / normal-cone transversality output. */
typedef struct {
  u64 status; /* offset 0: 0=INDET, 1=DISJOINT, 2=TRANSVERSE */
  u64 axis;   /* offset 8: separating axis or monotone cross-product axis (0/1/2) */
} BrepNurbsPairOut;
_Static_assert(sizeof(BrepNurbsPairOut) == 16, \"BrepNurbsPairOut 16B\");

/* 64-byte exact rational 3D ray R(t) = (O + t * D) / scale_den (t > 0). */
typedef struct {
  i64 ox;        /* offset 0  */
  i64 oy;        /* offset 8  */
  i64 oz;        /* offset 16 */
  i64 dx;        /* offset 24 */
  i64 dy;        /* offset 32 */
  i64 dz;        /* offset 40 */
  i64 scale_den; /* offset 48: 1..16 */
  i64 pad;       /* offset 56 */
} BrepNurbsRay;
_Static_assert(sizeof(BrepNurbsRay) == 64, \"BrepNurbsRay 64B\");
_Static_assert(offsetof(BrepNurbsRay, scale_den) == 48, \"BrepNurbsRay.scale_den\");

/* 64-byte candidate rational box [u_lo, u_hi] x [v_lo, v_hi] x [t_lo, t_hi] / box_den. */
typedef struct {
  i64 u_lo;    /* offset 0  */
  i64 u_hi;    /* offset 8  */
  i64 v_lo;    /* offset 16 */
  i64 v_hi;    /* offset 24 */
  i64 t_lo;    /* offset 32 */
  i64 t_hi;    /* offset 40 */
  i64 box_den; /* offset 48: 1..1024 */
  i64 pad;     /* offset 56 */
} BrepNurbsRayBox;
_Static_assert(sizeof(BrepNurbsRayBox) == 64, \"BrepNurbsRayBox 64B\");
_Static_assert(offsetof(BrepNurbsRayBox, box_den) == 48, \"BrepNurbsRayBox.box_den\");

/* 80-byte untrusted approximate inverse Jacobian hint Y = Y_int / y_den (checked soundly). */
typedef struct {
  i64 y[9];  /* offset 0..71: row-major 3x3 integer matrix */
  i64 y_den; /* offset 72:    1..1024 */
} BrepNurbsKrawczykHint;
_Static_assert(sizeof(BrepNurbsKrawczykHint) == 80, \"BrepNurbsKrawczykHint 80B\");
_Static_assert(offsetof(BrepNurbsKrawczykHint, y_den) == 72, \"BrepNurbsKrawczykHint.y_den\");

/* 32-byte ray-patch Krawczyk certification output. */
typedef struct {
  u64 status;   /* offset 0:  0=INDET, 1=UNIQUE_HIT, 2=NO_HIT */
  i64 norm_num; /* offset 8:  ||I - Y*J(B)||_inf scaled by norm_den */
  i64 norm_den; /* offset 16: positive scale S_M = 16384 * y_den */
  i64 det_y;    /* offset 24: det(Y_int) */
} BrepNurbsRayOut;
_Static_assert(sizeof(BrepNurbsRayOut) == 32, \"BrepNurbsRayOut 32B\");
_Static_assert(offsetof(BrepNurbsRayOut, det_y) == 24, \"BrepNurbsRayOut.det_y\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.NurbsSsi
