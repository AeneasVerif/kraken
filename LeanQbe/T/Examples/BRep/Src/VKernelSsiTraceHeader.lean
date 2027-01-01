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
# Extension 3 `NativeBRepVKernelSsiTrace` LP64 ABI-Locked Header
  (`BRep/Src/VKernelSsiTraceHeader.lean`)

Data-pure C0 header (`brep_vkst_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants for the Dual-Arch Verified Pure-Integer Curved SSI Curve Tracer:
1. Exact 5-surface implicit value & analytical gradient (`brep_vkst_eval_surf_grad_q`)
2. Exact 5-surface SSI tangent `T = grad(F_A) x grad(F_B)` & singularity classifier
   (`brep_vkst_ssi_tangent_q`)
3. Exact 2x2 Gram-matrix normal-plane Newton projector (`brep_vkst_newton_project_step`)
4. Bounded certified SSI predictor-corrector curve marcher (`brep_vkst_march_ssi_segment`)
5. Exact plane-crossing & tangency branch splitter (`brep_vkst_detect_branch_and_split`)
6. Exact rational cubic Hermite-to-Bezier edge fitter (`brep_vkst_fit_hermite_bezier_seg`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkst_types.h" "
#ifndef LEANQBE_BREP_VKST_TYPES_H
#define LEANQBE_BREP_VKST_TYPES_H

#include \"brep_vkab_types.h\"

/* Exact overflow-safe bounds matching Ref/VKernelSsiTrace.lean. */
#define BREP_VKST_COORD_BOUND      16384ULL        /* 2^14 */
#define BREP_VKST_COORD_SPAN       32768ULL        /* 2^15 */
#define BREP_VKST_MAX_Q            256ULL
#define BREP_VKST_MAX_QS           4096ULL
#define BREP_VKST_GRAD_BOUND       268435456ULL    /* 2^28 */
#define BREP_VKST_GRAD_SPAN        536870912ULL    /* 2^29 */
#define BREP_VKST_VAL_BOUND        1073741824ULL   /* 2^30 */
#define BREP_VKST_VAL_SPAN         2147483648ULL   /* 2^31 */
#define BREP_VKST_MAX_TOL          1048576ULL      /* 2^20 */
#define BREP_VKST_MAX_NEWTON_ITERS 8ULL
#define BREP_VKST_MAX_H            65536ULL        /* 2^16 */
#define BREP_VKST_MAX_STEPS        256ULL
#define BREP_VKST_MAX_CHAIN        257ULL
#define BREP_VKST_MAX_STEP_SQ      1073741824ULL   /* 2^30 */
#define BREP_VKST_MAX_PLANES       64ULL
#define BREP_VKST_PLANE_A_BOUND    1024ULL
#define BREP_VKST_PLANE_A_SPAN     2048ULL
#define BREP_VKST_PLANE_D_BOUND    268435456ULL    /* 2^28 */
#define BREP_VKST_PLANE_D_SPAN     536870912ULL    /* 2^29 */
#define BREP_VKST_MAX_CSCALE       1024ULL
#define BREP_VKST_PRED_SHIFT_LIM   16777216ULL     /* 2^24 */
#define BREP_VKST_DIV_CAP          8388608ULL      /* 2^23 */
#define BREP_VKST_DIV_SENTINEL     16777216LL      /* 2^24 */

/* SSI tangent transversality / singularity classification codes. */
#define BREP_VKST_TAN_TRANSVERSE   1ULL
#define BREP_VKST_TAN_SINGULAR     2ULL

/* SSI curve marcher certified stop reasons. */
#define BREP_VKST_STOP_CLOSED_LOOP    1ULL
#define BREP_VKST_STOP_BOUNDARY_BOX   2ULL
#define BREP_VKST_STOP_SINGULAR       3ULL
#define BREP_VKST_STOP_MAX_STEPS      4ULL
#define BREP_VKST_STOP_CORRECTOR_FAIL 5ULL

/* Split event kinds for brep_vkst_detect_branch_and_split. */
#define BREP_VKST_SPLIT_PLANE_CROSS   1ULL
#define BREP_VKST_SPLIT_SINGULAR      2ULL

/* 32-byte rational 3D point (x_q/q, y_q/q, z_q/q), 1 <= q <= 256. */
typedef struct {
  i64 x_q; /* offset 0  */
  i64 y_q; /* offset 8  */
  i64 z_q; /* offset 16 */
  u64 q;   /* offset 24 */
} BrepVkstRatPt3;
_Static_assert(sizeof(BrepVkstRatPt3) == 32, \"BrepVkstRatPt3 32B\");
_Static_assert(offsetof(BrepVkstRatPt3, q) == 24, \"BrepVkstRatPt3.q\");

/* 96-byte exact 128-bit 5-surface value & analytical gradient output. */
typedef struct {
  BrepVkabI128 val;     /* offset 0:  q^deg * F_real(p) */
  BrepVkabI128 gx;      /* offset 16: q^(deg-1) * dF/dx */
  BrepVkabI128 gy;      /* offset 32: q^(deg-1) * dF/dy */
  BrepVkabI128 gz;      /* offset 48: q^(deg-1) * dF/dz */
  i64          val_sgn; /* offset 64: sign(F_real(p)) in {-1, 0, +1} */
  u64          q_scale; /* offset 72: q^deg */
  u64          g_scale; /* offset 80: q^(deg-1) */
  u64          grad_nz; /* offset 88: 1 iff (gx, gy, gz) != (0, 0, 0) */
} BrepVkstSurfGradOut;
_Static_assert(sizeof(BrepVkstSurfGradOut) == 96, \"BrepVkstSurfGradOut 96B\");
_Static_assert(offsetof(BrepVkstSurfGradOut, grad_nz) == 88, \"BrepVkstSurfGradOut.grad_nz\");

/* 304-byte SSI tangent T = grad(F_A) x grad(F_B) output + embedded scratch. */
typedef struct {
  i64                 gax;      /* offset 0   */
  i64                 gay;      /* offset 8   */
  i64                 gaz;      /* offset 16  */
  i64                 gbx;      /* offset 24  */
  i64                 gby;      /* offset 32  */
  i64                 gbz;      /* offset 40  */
  i64                 tx;       /* offset 48  */
  i64                 ty;       /* offset 56  */
  i64                 tz;       /* offset 64  */
  BrepVkabI128        norm_sq;  /* offset 72:  exact 128-bit ||T||^2 */
  u64                 status;   /* offset 88:  1 = TRANSVERSE, 2 = SINGULAR */
  u64                 ga_scale; /* offset 96  */
  u64                 gb_scale; /* offset 104 */
  BrepVkstSurfGradOut ga_scr;   /* offset 112: 96B embedded scratch */
  BrepVkstSurfGradOut gb_scr;   /* offset 208: 96B embedded scratch */
} BrepVkstTangentOut;
_Static_assert(sizeof(BrepVkstTangentOut) == 304, \"BrepVkstTangentOut 304B\");
_Static_assert(offsetof(BrepVkstTangentOut, ga_scr) == 112, \"BrepVkstTangentOut.ga_scr\");
_Static_assert(offsetof(BrepVkstTangentOut, gb_scr) == 208, \"BrepVkstTangentOut.gb_scr\");

/* 48-byte normal-plane Newton projector configuration. */
typedef struct {
  u64 q_out;     /* offset 0:  target denominator in [1, 256] */
  u64 tol_a_num; /* offset 8  */
  u64 tol_a_den; /* offset 16 */
  u64 tol_b_num; /* offset 24 */
  u64 tol_b_den; /* offset 32 */
  u64 max_iters; /* offset 40: 1 <= max_iters <= 8 */
} BrepVkstNewtonCfg;
_Static_assert(sizeof(BrepVkstNewtonCfg) == 48, \"BrepVkstNewtonCfg 48B\");
_Static_assert(offsetof(BrepVkstNewtonCfg, max_iters) == 40, \"BrepVkstNewtonCfg.max_iters\");

/* 368-byte normal-plane Newton projector output + embedded scratch. */
typedef struct {
  BrepVkstRatPt3      p_out;      /* offset 0:   32B projected point */
  BrepVkabI128        det_g;      /* offset 32:  det(G) = ||gA x gB||^2 */
  BrepVkabI128        alpha_num;  /* offset 48:  Cramer numerator alpha * det(G) */
  BrepVkabI128        beta_num;   /* offset 64:  Cramer numerator beta * det(G) */
  u64                 iters_used; /* offset 80  */
  u64                 certified;  /* offset 88:  1 iff |F_A|<=tol_a && |F_B|<=tol_b */
  BrepVkstSurfGradOut ga_scr;     /* offset 96:  96B embedded scratch */
  BrepVkstSurfGradOut gb_scr;     /* offset 192: 96B embedded scratch */
  BrepVkstRatPt3      cur_scr;    /* offset 288: 32B embedded scratch */
  BrepVkabI128        den_scr;    /* offset 320: 16B embedded scratch */
  BrepVkabI128        num_scr;    /* offset 336: 16B embedded scratch */
  BrepVkabI128        tmp_scr;    /* offset 352: 16B embedded scratch */
} BrepVkstNewtonOut;
_Static_assert(sizeof(BrepVkstNewtonOut) == 368, \"BrepVkstNewtonOut 368B\");
_Static_assert(offsetof(BrepVkstNewtonOut, ga_scr) == 96, \"BrepVkstNewtonOut.ga_scr\");
_Static_assert(offsetof(BrepVkstNewtonOut, tmp_scr) == 352, \"BrepVkstNewtonOut.tmp_scr\");

/* 176-byte bounded SSI predictor-corrector curve marcher configuration. */
typedef struct {
  BrepVkstRatPt3 p_start;      /* offset 0:   32B certified start point */
  i64            dir_sgn;      /* offset 32:  +1 or -1 */
  u64            h_num;        /* offset 40:  1 <= h_num <= 65536 */
  u64            h_den;        /* offset 48:  1 <= h_den <= 65536 */
  i64            xmin;         /* offset 56  */
  i64            ymin;         /* offset 64  */
  i64            zmin;         /* offset 72  */
  i64            xmax;         /* offset 80  */
  i64            ymax;         /* offset 88  */
  i64            zmax;         /* offset 96  */
  u64            max_steps;    /* offset 104: 1 <= max_steps <= 256 */
  u64            step_max_sq;  /* offset 112: 1 <= step_max_sq <= 2^30 */
  u64            close_tol_sq; /* offset 120: <= 2^30 */
  u64            tol_a_num;    /* offset 128 */
  u64            tol_a_den;    /* offset 136 */
  u64            tol_b_num;    /* offset 144 */
  u64            tol_b_den;    /* offset 152 */
  u64            newton_iters; /* offset 160: 1 <= newton_iters <= 8 */
  u64            out_cap;      /* offset 168: capacity of out_pts[] */
} BrepVkstMarchCfg;
_Static_assert(sizeof(BrepVkstMarchCfg) == 176, \"BrepVkstMarchCfg 176B\");
_Static_assert(offsetof(BrepVkstMarchCfg, out_cap) == 168, \"BrepVkstMarchCfg.out_cap\");

/* 816-byte SSI curve marcher output summary + embedded scratch. */
typedef struct {
  u64                n_pts;       /* offset 0   */
  u64                stop_reason; /* offset 8   */
  i64                last_tx;     /* offset 16  */
  i64                last_ty;     /* offset 24  */
  i64                last_tz;     /* offset 32  */
  u64                closed_flag; /* offset 40  */
  u64                pad0;        /* offset 48  */
  u64                pad1;        /* offset 56  */
  BrepVkstTangentOut tan_scr;     /* offset 64:  304B embedded scratch */
  BrepVkstNewtonCfg  ncfg_scr;    /* offset 368: 48B embedded scratch */
  BrepVkstNewtonOut  nout_scr;    /* offset 416: 368B embedded scratch */
  BrepVkstRatPt3     pred_scr;    /* offset 784: 32B embedded scratch */
} BrepVkstMarchOut;
_Static_assert(sizeof(BrepVkstMarchOut) == 816, \"BrepVkstMarchOut 816B\");
_Static_assert(offsetof(BrepVkstMarchOut, nout_scr) == 416, \"BrepVkstMarchOut.nout_scr\");
_Static_assert(offsetof(BrepVkstMarchOut, pred_scr) == 784, \"BrepVkstMarchOut.pred_scr\");

/* 32-byte exact integer splitting plane ax*x + ay*y + az*z + d = 0. */
typedef struct {
  i64 ax; /* offset 0  */
  i64 ay; /* offset 8  */
  i64 az; /* offset 16 */
  i64 d;  /* offset 24 */
} BrepVkstPlane;
_Static_assert(sizeof(BrepVkstPlane) == 32, \"BrepVkstPlane 32B\");
_Static_assert(offsetof(BrepVkstPlane, d) == 24, \"BrepVkstPlane.d\");

/* 32-byte detected branch/plane split event record. */
typedef struct {
  u64 sample_idx; /* offset 0:  index k in pts[0..n_pts-1] */
  u64 kind;       /* offset 8:  1 = PLANE_CROSS, 2 = SINGULAR */
  u64 plane_idx;  /* offset 16: plane index (or 0 for SINGULAR) */
  u64 pad;        /* offset 24 */
} BrepVkstSplitEvt;
_Static_assert(sizeof(BrepVkstSplitEvt) == 32, \"BrepVkstSplitEvt 32B\");
_Static_assert(offsetof(BrepVkstSplitEvt, plane_idx) == 16, \"BrepVkstSplitEvt.plane_idx\");

/* 48-byte branch/plane splitter input descriptor. */
typedef struct {
  const BrepVkstRatPt3 *pts;      /* offset 0  */
  u64                   n_pts;    /* offset 8:  2 <= n_pts <= 257 */
  const BrepVkstPlane  *planes;   /* offset 16 */
  u64                   n_planes; /* offset 24: 0 <= n_planes <= 64 */
  u64                   out_cap;  /* offset 32 */
  u64                   pad;      /* offset 40 */
} BrepVkstSplitIn;
_Static_assert(sizeof(BrepVkstSplitIn) == 48, \"BrepVkstSplitIn 48B\");
_Static_assert(offsetof(BrepVkstSplitIn, out_cap) == 32, \"BrepVkstSplitIn.out_cap\");

/* 320-byte branch/plane splitter output summary + embedded tangent scratch. */
typedef struct {
  u64                n_splits; /* offset 0  */
  u64                pad;      /* offset 8  */
  BrepVkstTangentOut tan_scr;  /* offset 16: 304B embedded scratch */
} BrepVkstSplitOut;
_Static_assert(sizeof(BrepVkstSplitOut) == 320, \"BrepVkstSplitOut 320B\");
_Static_assert(offsetof(BrepVkstSplitOut, tan_scr) == 16, \"BrepVkstSplitOut.tan_scr\");

/* 144-byte cubic Hermite-to-Bezier segment input descriptor. */
typedef struct {
  BrepVkstRatPt3 p0;    /* offset 0:   32B start point */
  i64            t0x;   /* offset 32  */
  i64            t0y;   /* offset 40  */
  i64            t0z;   /* offset 48  */
  u64            pad0;  /* offset 56  */
  BrepVkstRatPt3 p1;    /* offset 64:  32B end point */
  i64            t1x;   /* offset 96  */
  i64            t1y;   /* offset 104 */
  i64            t1z;   /* offset 112 */
  u64            c_num; /* offset 120: 1 <= c_num <= 1024 */
  u64            c_den; /* offset 128: 1 <= c_den <= 1024 */
  u64            pad1;  /* offset 136 */
} BrepVkstHermiteIn;
_Static_assert(sizeof(BrepVkstHermiteIn) == 144, \"BrepVkstHermiteIn 144B\");
_Static_assert(offsetof(BrepVkstHermiteIn, p1) == 64, \"BrepVkstHermiteIn.p1\");
_Static_assert(offsetof(BrepVkstHermiteIn, c_den) == 128, \"BrepVkstHermiteIn.c_den\");

/* 160-byte exact rational cubic Bezier control polygon + tight integer AABB output. */
typedef struct {
  i64 b0x;   /* offset 0:   B0.x * W */
  i64 b0y;   /* offset 8   */
  i64 b0z;   /* offset 16  */
  i64 b1x;   /* offset 24:  B1.x * W */
  i64 b1y;   /* offset 32  */
  i64 b1z;   /* offset 40  */
  i64 b2x;   /* offset 48:  B2.x * W */
  i64 b2y;   /* offset 56  */
  i64 b2z;   /* offset 64  */
  i64 b3x;   /* offset 72:  B3.x * W */
  i64 b3y;   /* offset 80  */
  i64 b3z;   /* offset 88  */
  u64 w_den; /* offset 96:  exact common denom W = 3 * q0 * q1 * c_den */
  i64 min_x; /* offset 104: exact floor(min(Bi.x) / W) */
  i64 min_y; /* offset 112 */
  i64 min_z; /* offset 120 */
  i64 max_x; /* offset 128: exact ceil(max(Bi.x) / W) */
  i64 max_y; /* offset 136 */
  i64 max_z; /* offset 144 */
  u64 pad;   /* offset 152 */
} BrepVkstBezierOut;
_Static_assert(sizeof(BrepVkstBezierOut) == 160, \"BrepVkstBezierOut 160B\");
_Static_assert(offsetof(BrepVkstBezierOut, w_den) == 96, \"BrepVkstBezierOut.w_den\");
_Static_assert(offsetof(BrepVkstBezierOut, max_z) == 144, \"BrepVkstBezierOut.max_z\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
