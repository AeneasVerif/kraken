/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Extension 3 `NativeBRepVKernelSsiTrace`
 * — Dual-Arch Verified Pure-Integer Curved Surface-Surface Intersection (SSI) Curve Tracer
 * (`19` verified pure-GPR C0 functions: `6` exported + `13` internal helpers, `<= 5` GPR
 * args/fn, `<= std3`, `0 sorry`, `0` externs, `0` exits, `0` floats, `0` relocations):
 *   1. leanqbe_brep_vkst_eval_surf_grad_q: Exact 128-bit 5-surface implicit value `F_s(p)`
 *      and exact analytical gradient `grad F_s(p)` across Plane, Cylinder, Cone, Sphere, Torus
 *   2. leanqbe_brep_vkst_ssi_tangent_q: Exact SSI tangent `T = grad F_A(p) x grad F_B(p)`
 *      + exact 128-bit `||T||^2` classifying TRANSVERSE (1) vs SINGULAR (2)
 *   3. leanqbe_brep_vkst_newton_project_step: Exact 2x2 Gram-matrix Cramer normal-plane
 *      Newton projector onto `F_A = 0 && F_B = 0` with certified residual check
 *   4. leanqbe_brep_vkst_march_ssi_segment: Bounded certified SSI predictor-corrector curve
 *      marcher with `isqrt64` tangent normalization, closed-loop / AABB / singularity stop
 *      detection, residual certification, chord-length bound, & positive forward orientation
 *   5. leanqbe_brep_vkst_detect_branch_and_split: Exact plane-crossing (`F_pl(p_k)*F_pl(p_{k+1})
 *      <= 0`) & tangency (`||T_k||^2 == 0`) branch splitter emitting strictly ascending indices
 *   6. leanqbe_brep_vkst_fit_hermite_bezier_seg: Exact rational cubic Hermite-to-Bezier
 *      control polygon fitter (`B(0)=p0`, `B(1)=p1`, `B'(0)=c*T0`, `B'(1)=c*T1`) + tight AABB.
 *
 * Reuses the ABI-identical 128-byte `BrepVkabSurf` & 16-byte `BrepVkabI128` structs from
 * `brep_vkernel_analytic_bool_proto.h`.
 *
 * Linkage policy:
 *   - Default & `-DBREP_LINK_VERIFIED_VKST_X64`: strong `extern` declarations matching
 *     default `scripts/EmitVKernelSsiTraceAsm.lean` output (`leanqbe_brep_vkst_*`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang without `BREP_LINK_VERIFIED_VKST_X64`): weak
 *     `extern` declarations so linking the verified `.o` dispatches live.
 */
#ifndef LEANQBE_BREP_VKERNEL_SSI_TRACE_PROTO_H
#define LEANQBE_BREP_VKERNEL_SSI_TRACE_PROTO_H

#include <stddef.h>
#include <stdint.h>

#include "brep_vkernel_analytic_bool_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKST_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKST_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Status Codes (Matches Src/VKernelSsiTraceHeader.lean)
 * ============================================================================ */

#define BREP_VKST_OK                   1ULL
#define BREP_VKST_ERR_DEGENERATE       3ULL
#define BREP_VKST_ERR_CAPACITY         5ULL
#define BREP_VKST_ERR_CERT_FAIL        6ULL

#define BREP_VKST_TAN_TRANSVERSE       1ULL
#define BREP_VKST_TAN_SINGULAR         2ULL

#define BREP_VKST_STOP_CLOSED_LOOP     1ULL
#define BREP_VKST_STOP_BOUNDARY_BOX    2ULL
#define BREP_VKST_STOP_SINGULAR        3ULL
#define BREP_VKST_STOP_MAX_STEPS       4ULL
#define BREP_VKST_STOP_CORRECTOR_FAIL  5ULL

#define BREP_VKST_SPLIT_PLANE_CROSS    1ULL
#define BREP_VKST_SPLIT_SINGULAR       2ULL

#define BREP_VKST_COORD_BOUND          16384ULL
#define BREP_VKST_COORD_SPAN           32768ULL
#define BREP_VKST_MAX_Q                256ULL
#define BREP_VKST_MAX_QS               4096ULL
#define BREP_VKST_GRAD_BOUND           268435456ULL
#define BREP_VKST_GRAD_SPAN            536870912ULL
#define BREP_VKST_VAL_BOUND            1073741824ULL
#define BREP_VKST_VAL_SPAN             2147483648ULL
#define BREP_VKST_MAX_TOL              1048576ULL
#define BREP_VKST_MAX_NEWTON_ITERS     8ULL
#define BREP_VKST_MAX_H                65536ULL
#define BREP_VKST_MAX_STEPS            256ULL
#define BREP_VKST_MAX_CHAIN            257ULL
#define BREP_VKST_MAX_STEP_SQ          1073741824ULL
#define BREP_VKST_MAX_PLANES           64ULL
#define BREP_VKST_PLANE_A_BOUND        1024ULL
#define BREP_VKST_PLANE_A_SPAN         2048ULL
#define BREP_VKST_PLANE_D_BOUND        268435456ULL
#define BREP_VKST_PLANE_D_SPAN         536870912ULL
#define BREP_VKST_MAX_CSCALE           1024ULL

/* ============================================================================
 * 2. Exact LP64 ABI-Locked Structs (Zero Hidden Padding, 8-Byte Aligned)
 * ============================================================================ */

/* 32-byte rational 3D point (x_q/q, y_q/q, z_q/q), 1 <= q <= 256. */
typedef struct {
    int64_t  x_q;
    int64_t  y_q;
    int64_t  z_q;
    uint64_t q;
} BrepVkstRatPt3;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstRatPt3) == 32, "BrepVkstRatPt3 must be 32 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstRatPt3, q) == 24, "BrepVkstRatPt3.q");

/* 96-byte exact 128-bit 5-surface implicit value & analytical gradient output. */
typedef struct {
    BrepVkabI128 val;     /* q^deg * F_real(p) */
    BrepVkabI128 gx;      /* q^(deg-1) * dF/dx */
    BrepVkabI128 gy;      /* q^(deg-1) * dF/dy */
    BrepVkabI128 gz;      /* q^(deg-1) * dF/dz */
    int64_t      val_sgn; /* sign(F_real(p)) in {-1, 0, +1} */
    uint64_t     q_scale; /* q^deg */
    uint64_t     g_scale; /* q^(deg-1) */
    uint64_t     grad_nz; /* 1 iff (gx, gy, gz) != (0, 0, 0) */
} BrepVkstSurfGradOut;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstSurfGradOut) == 96,
                        "BrepVkstSurfGradOut must be 96 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstSurfGradOut, grad_nz) == 88,
                        "BrepVkstSurfGradOut.grad_nz");

/* 304-byte SSI tangent T = grad(F_A) x grad(F_B) output + embedded scratch. */
typedef struct {
    int64_t             gax;
    int64_t             gay;
    int64_t             gaz;
    int64_t             gbx;
    int64_t             gby;
    int64_t             gbz;
    int64_t             tx;
    int64_t             ty;
    int64_t             tz;
    BrepVkabI128        norm_sq;  /* exact 128-bit ||T||^2 */
    uint64_t            status;   /* BREP_VKST_TAN_TRANSVERSE (1) or SINGULAR (2) */
    uint64_t            ga_scale; /* q^(degA - 1) */
    uint64_t            gb_scale; /* q^(degB - 1) */
    BrepVkstSurfGradOut ga_scr;   /* internal scratch (zero &local) */
    BrepVkstSurfGradOut gb_scr;   /* internal scratch (zero &local) */
} BrepVkstTangentOut;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstTangentOut) == 304,
                        "BrepVkstTangentOut must be 304 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstTangentOut, ga_scr) == 112,
                        "BrepVkstTangentOut.ga_scr");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstTangentOut, gb_scr) == 208,
                        "BrepVkstTangentOut.gb_scr");

/* 48-byte normal-plane Newton projector configuration. */
typedef struct {
    uint64_t q_out;     /* target denominator in [1, 256] */
    uint64_t tol_a_num; /* |F_A(p_out)| <= tol_a_num / tol_a_den */
    uint64_t tol_a_den; /* 1 <= tol_a_den <= 2^20 */
    uint64_t tol_b_num; /* |F_B(p_out)| <= tol_b_num / tol_b_den */
    uint64_t tol_b_den; /* 1 <= tol_b_den <= 2^20 */
    uint64_t max_iters; /* 1 <= max_iters <= 8 */
} BrepVkstNewtonCfg;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstNewtonCfg) == 48,
                        "BrepVkstNewtonCfg must be 48 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstNewtonCfg, max_iters) == 40,
                        "BrepVkstNewtonCfg.max_iters");

/* 368-byte normal-plane Newton projector output + embedded scratch. */
typedef struct {
    BrepVkstRatPt3      p_out;
    BrepVkabI128        det_g;      /* det(G) = ||gA x gB||^2 */
    BrepVkabI128        alpha_num;  /* Cramer numerator alpha * det(G) */
    BrepVkabI128        beta_num;   /* Cramer numerator beta * det(G) */
    uint64_t            iters_used;
    uint64_t            certified;  /* 1 iff |F_A| <= tol_a && |F_B| <= tol_b */
    BrepVkstSurfGradOut ga_scr;     /* internal scratch */
    BrepVkstSurfGradOut gb_scr;     /* internal scratch */
    BrepVkstRatPt3      cur_scr;    /* internal scratch */
    BrepVkabI128        den_scr;    /* internal scratch */
    BrepVkabI128        num_scr;    /* internal scratch */
    BrepVkabI128        tmp_scr;    /* internal scratch */
} BrepVkstNewtonOut;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstNewtonOut) == 368,
                        "BrepVkstNewtonOut must be 368 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstNewtonOut, ga_scr) == 96,
                        "BrepVkstNewtonOut.ga_scr");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstNewtonOut, tmp_scr) == 352,
                        "BrepVkstNewtonOut.tmp_scr");

/* 176-byte bounded SSI predictor-corrector curve marcher configuration. */
typedef struct {
    BrepVkstRatPt3 p_start;
    int64_t        dir_sgn;      /* +1 or -1 */
    uint64_t       h_num;        /* 1 <= h_num <= 65536 */
    uint64_t       h_den;        /* 1 <= h_den <= 65536 */
    int64_t        xmin;
    int64_t        ymin;
    int64_t        zmin;
    int64_t        xmax;
    int64_t        ymax;
    int64_t        zmax;
    uint64_t       max_steps;    /* 1 <= max_steps <= 256 */
    uint64_t       step_max_sq;  /* 1 <= step_max_sq <= 2^30 */
    uint64_t       close_tol_sq; /* <= 2^30 */
    uint64_t       tol_a_num;
    uint64_t       tol_a_den;
    uint64_t       tol_b_num;
    uint64_t       tol_b_den;
    uint64_t       newton_iters; /* 1 <= newton_iters <= 8 */
    uint64_t       out_cap;      /* capacity of out_pts[] (must be >= 1) */
} BrepVkstMarchCfg;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstMarchCfg) == 176,
                        "BrepVkstMarchCfg must be 176 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstMarchCfg, out_cap) == 168,
                        "BrepVkstMarchCfg.out_cap");

/* 816-byte SSI curve marcher output summary + embedded scratch. */
typedef struct {
    uint64_t           n_pts;
    uint64_t           stop_reason;
    int64_t            last_tx;
    int64_t            last_ty;
    int64_t            last_tz;
    uint64_t           closed_flag;
    uint64_t           pad0;
    uint64_t           pad1;
    BrepVkstTangentOut tan_scr;     /* internal scratch */
    BrepVkstNewtonCfg  ncfg_scr;    /* internal scratch */
    BrepVkstNewtonOut  nout_scr;    /* internal scratch */
    BrepVkstRatPt3     pred_scr;    /* internal scratch */
} BrepVkstMarchOut;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstMarchOut) == 816,
                        "BrepVkstMarchOut must be 816 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstMarchOut, nout_scr) == 416,
                        "BrepVkstMarchOut.nout_scr");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstMarchOut, pred_scr) == 784,
                        "BrepVkstMarchOut.pred_scr");

/* 32-byte exact integer splitting plane ax*x + ay*y + az*z + d = 0. */
typedef struct {
    int64_t ax;
    int64_t ay;
    int64_t az;
    int64_t d;
} BrepVkstPlane;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstPlane) == 32, "BrepVkstPlane must be 32 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstPlane, d) == 24, "BrepVkstPlane.d");

/* 32-byte detected branch/plane split event record. */
typedef struct {
    uint64_t sample_idx;
    uint64_t kind;       /* BREP_VKST_SPLIT_PLANE_CROSS (1) or SINGULAR (2) */
    uint64_t plane_idx;
    uint64_t pad;
} BrepVkstSplitEvt;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstSplitEvt) == 32, "BrepVkstSplitEvt must be 32 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstSplitEvt, plane_idx) == 16,
                        "BrepVkstSplitEvt.plane_idx");

/* 48-byte branch/plane splitter input descriptor. */
typedef struct {
    const BrepVkstRatPt3 *pts;
    uint64_t              n_pts;    /* 2 <= n_pts <= 257 */
    const BrepVkstPlane  *planes;
    uint64_t              n_planes; /* 0 <= n_planes <= 64 */
    uint64_t              out_cap;
    uint64_t              pad;
} BrepVkstSplitIn;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstSplitIn) == 48, "BrepVkstSplitIn must be 48 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstSplitIn, out_cap) == 32, "BrepVkstSplitIn.out_cap");

/* 320-byte branch/plane splitter output summary + embedded tangent scratch. */
typedef struct {
    uint64_t           n_splits;
    uint64_t           pad;
    BrepVkstTangentOut tan_scr; /* internal scratch */
} BrepVkstSplitOut;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstSplitOut) == 320, "BrepVkstSplitOut must be 320 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstSplitOut, tan_scr) == 16, "BrepVkstSplitOut.tan_scr");

/* 144-byte cubic Hermite-to-Bezier segment input descriptor. */
typedef struct {
    BrepVkstRatPt3 p0;
    int64_t        t0x;
    int64_t        t0y;
    int64_t        t0z;
    uint64_t       pad0;
    BrepVkstRatPt3 p1;
    int64_t        t1x;
    int64_t        t1y;
    int64_t        t1z;
    uint64_t       c_num; /* 1 <= c_num <= 1024 */
    uint64_t       c_den; /* 1 <= c_den <= 1024 */
    uint64_t       pad1;
} BrepVkstHermiteIn;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstHermiteIn) == 144,
                        "BrepVkstHermiteIn must be 144 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstHermiteIn, p1) == 64, "BrepVkstHermiteIn.p1");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstHermiteIn, c_den) == 128, "BrepVkstHermiteIn.c_den");

/* 160-byte exact rational cubic Bezier control polygon + tight integer AABB output. */
typedef struct {
    int64_t  b0x, b0y, b0z; /* B0 * w_den */
    int64_t  b1x, b1y, b1z; /* B1 * w_den */
    int64_t  b2x, b2y, b2z; /* B2 * w_den */
    int64_t  b3x, b3y, b3z; /* B3 * w_den */
    uint64_t w_den;         /* exact common denominator 3 * q0 * q1 * c_den */
    int64_t  min_x, min_y, min_z;
    int64_t  max_x, max_y, max_z;
    uint64_t pad;
} BrepVkstBezierOut;
BREP_VKST_STATIC_ASSERT(sizeof(BrepVkstBezierOut) == 160,
                        "BrepVkstBezierOut must be 160 bytes");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstBezierOut, w_den) == 96, "BrepVkstBezierOut.w_den");
BREP_VKST_STATIC_ASSERT(offsetof(BrepVkstBezierOut, max_z) == 144, "BrepVkstBezierOut.max_z");

/* ============================================================================
 * 3. Kernel-Verified Symbol Prototypes (`leanqbe_brep_vkst_*`, 6 exports)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_VKST_X64)
#define BREP_VKST_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKST_LINK_ATTR __attribute__((weak))
#else
#define BREP_VKST_LINK_ATTR
#endif

/*
 * 1. leanqbe_brep_vkst_eval_surf_grad_q(s, pt, out):
 *    Evaluates the exact 128-bit implicit polynomial value `F_raw = q^deg * F_s(p)` and the
 *    exact 128-bit analytical gradient `g_raw = q^(deg-1) * grad F_s(p)` across all 5 analytic
 *    surfaces (Plane, Cylinder, Cone, Sphere, Torus) at rational point `p = (x_q/q, y_q/q, z_q/q)`.
 *    - Preconditions / bounds:
 *      * `s`, `pt`, `out` non-NULL, 8-byte aligned, and `out` disjoint from `s`/`pt`.
 *      * `s` valid `BrepVkabSurf` (orthonormal frame `1 <= frame_scale <= 1024`, valid radii).
 *      * `1 <= pt->q <= BREP_VKST_MAX_Q (256)`, `pt->q * s->frame_scale <= BREP_VKST_MAX_QS (4096)`,
 *        `|pt->{x_q,y_q,z_q}| <= BREP_VKST_COORD_BOUND (16384) * pt->q`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKST_OK (1)`: exact value, gradient, sign, scales, and `grad_nz` written to `*out`.
 *      * `BREP_VKST_ERR_DEGENERATE (3)`: NULL pointer, invalid surface, or out-of-range point;
 *        `*out` is left unmodified (fail-closed).
 */
extern uint64_t leanqbe_brep_vkst_eval_surf_grad_q(
    const BrepVkabSurf *s, const BrepVkstRatPt3 *pt,
    BrepVkstSurfGradOut *out) BREP_VKST_LINK_ATTR;

/*
 * 2. leanqbe_brep_vkst_ssi_tangent_q(sa, sb, pt, out):
 *    Evaluates exact gradients `(gA, gB)` of `(sa, sb)` at `pt` and computes their exact cross
 *    product `T = gA x gB` + exact 128-bit `||T||^2`, classifying exact transversality
 *    (`BREP_VKST_TAN_TRANSVERSE = 1` iff `||T||^2 > 0`) vs tangency/singularity
 *    (`BREP_VKST_TAN_SINGULAR = 2` iff `||T||^2 == 0`).
 *    - Preconditions / bounds:
 *      * `sa`, `sb`, `pt`, `out` non-NULL, 8-byte aligned; `out` disjoint from `sa`/`sb`/`pt`.
 *      * `sa`, `sb`, `pt` satisfy `eval_surf_grad_q` bounds; exact `|gA_i|, |gB_i| <= 2^28`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKST_OK (1)`: exact `gA`, `gB`, `T`, `norm_sq`, `status`, scales written to `*out`.
 *      * `BREP_VKST_ERR_DEGENERATE (3)`: NULL pointer, invalid surface, or out-of-range point.
 *      * `BREP_VKST_ERR_CERT_FAIL (6)`: any gradient component exceeds `BREP_VKST_GRAD_BOUND (2^28)`.
 */
extern uint64_t leanqbe_brep_vkst_ssi_tangent_q(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    const BrepVkstRatPt3 *pt,
    BrepVkstTangentOut *out) BREP_VKST_LINK_ATTR;

/*
 * 3. leanqbe_brep_vkst_newton_project_step(sa, sb, p0, cfg, out):
 *    Executes up to `cfg->max_iters` (`1..8`) verified pure-integer normal-plane Newton
 *    iterations onto `F_A = 0 && F_B = 0` via the exact 2x2 Gram matrix `G = [[gA.gA, gA.gB],
 *    [gA.gB, gB.gB]]` (`det(G) = ||gA x gB||^2 > 0`) and exact 128-bit Cramer's rule,
 *    quantizing the updated point to `cfg->q_out` and certifying `|F_A(p_out)| <= tol_a` and
 *    `|F_B(p_out)| <= tol_b`.
 *    - Preconditions / bounds:
 *      * All 5 pointers non-NULL, 8-byte aligned; `out` disjoint from all read-only inputs.
 *      * `1 <= cfg->q_out <= 256`, `cfg->q_out * s{a,b}->frame_scale <= 4096`,
 *        `1 <= cfg->max_iters <= 8`, `tol_{a,b}_num <= 2^20`, `1 <= tol_{a,b}_den <= 2^20`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKST_OK (1)`: projected point certified (`out->certified == 1`), exact `det_g`,
 *        `alpha_num`, `beta_num`, `iters_used`, and `p_out` written to `*out`.
 *      * `BREP_VKST_ERR_DEGENERATE (3)`: NULL pointer, invalid config/surface/point, or
 *        singular Gram matrix (`det(G) == 0`).
 *      * `BREP_VKST_ERR_CERT_FAIL (6)`: residual/gradient bound exceeded, step left domain, or
 *        residual tolerances not satisfied within `cfg->max_iters`.
 */
extern uint64_t leanqbe_brep_vkst_newton_project_step(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    const BrepVkstRatPt3 *p0, const BrepVkstNewtonCfg *cfg,
    BrepVkstNewtonOut *out) BREP_VKST_LINK_ATTR;

/*
 * 4. leanqbe_brep_vkst_march_ssi_segment(sa, sb, cfg, out_pts, out_info):
 *    Marches a certified SSI curve segment from `cfg->p_start` in direction `cfg->dir_sgn`
 *    (`+1` or `-1`) using exact `isqrt64`-normalized tangent prediction and verified
 *    normal-plane Newton correction. Certifies EVERY emitted sample in `out_pts[0..n_pts-1]`
 *    satisfies `|F_A(p_k)| <= tol_a && |F_B(p_k)| <= tol_b`, AABB containment `[xmin..zmax]`,
 *    step chord bound `0 < ||p_{k+1} - p_k||^2 <= step_max_sq`, and positive forward tangent
 *    orientation `dir_sgn * T_k . (p_{k+1} - p_k) > 0`.
 *    - Preconditions / bounds:
 *      * All 5 pointers non-NULL, 8-byte aligned; `out_pts[cfg->out_cap]` and `out_info`
 *        disjoint from each other and all read-only inputs.
 *      * `1 <= cfg->p_start.q <= 256`, `cfg->p_start.q * s{a,b}->frame_scale <= 4096`,
 *        `cfg->out_cap >= 1`, `cfg->dir_sgn in {+1, -1}`, `1 <= h_num, h_den <= 65536`,
 *        `|xmin..zmax| <= 16384`, `xmin <= xmax`, `ymin <= ymax`, `zmin <= zmax`,
 *        `1 <= max_steps <= 256`, `1 <= step_max_sq <= 2^30`, `close_tol_sq <= 2^30`,
 *        `tol_{a,b}_num <= 2^20`, `1 <= tol_{a,b}_den <= 2^20`, `1 <= newton_iters <= 8`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKST_OK (1)`: march terminated cleanly with `out_info->stop_reason` in
 *        `{CLOSED_LOOP=1, BOUNDARY_BOX=2, SINGULAR=3, MAX_STEPS=4, CORRECTOR_FAIL=5}` and
 *        `out_info->n_pts` certified samples in `out_pts[0..n_pts-1]`.
 *      * `BREP_VKST_ERR_CAPACITY (5)`: `out_cap == 0` or `out_pts` filled before termination.
 *      * `BREP_VKST_ERR_DEGENERATE (3)`: NULL pointer or invalid config/surface.
 *      * `BREP_VKST_ERR_CERT_FAIL (6)`: `p_start` outside AABB or fails residual tolerance.
 */
extern uint64_t leanqbe_brep_vkst_march_ssi_segment(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    const BrepVkstMarchCfg *cfg, BrepVkstRatPt3 *out_pts,
    BrepVkstMarchOut *out_info) BREP_VKST_LINK_ATTR;

/*
 * 5. leanqbe_brep_vkst_detect_branch_and_split(sa, sb, inp, out_splits, out_info):
 *    Scans a traced SSI sample chain `inp->pts[0..n_pts-1]` against `(sa, sb)` and candidate
 *    splitting planes `inp->planes[0..n_planes-1]`, detecting exact tangency points
 *    (`||T_k||^2 == 0`, `SPLIT_SINGULAR = 2`) and exact sign-change crossings
 *    (`F_plane(p_k) * F_plane(p_{k+1}) <= 0`, `SPLIT_PLANE_CROSS = 1`), emitting split events
 *    into `out_splits[0..out_info->n_splits-1]` with strictly ascending `sample_idx`.
 *    - Preconditions / bounds:
 *      * All 5 pointers non-NULL, 8-byte aligned; `out_splits[inp->out_cap]` and `out_info`
 *        disjoint from each other and all read-only inputs.
 *      * `inp->pts` non-NULL, `2 <= inp->n_pts <= 257`, `inp->n_planes <= 64` (and
 *        `inp->planes` non-NULL when `n_planes > 0`), valid surfaces/planes/points.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKST_OK (1)`: all split events written in strictly ascending order.
 *      * `BREP_VKST_ERR_CAPACITY (5)`: more split events detected than `inp->out_cap`.
 *      * `BREP_VKST_ERR_DEGENERATE (3)`: NULL pointer or invalid surfaces/planes/points/counts.
 *      * `BREP_VKST_ERR_CERT_FAIL (6)`: gradient magnitude exceeded `2^28` during tangent check.
 */
extern uint64_t leanqbe_brep_vkst_detect_branch_and_split(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    const BrepVkstSplitIn *inp, BrepVkstSplitEvt *out_splits,
    BrepVkstSplitOut *out_info) BREP_VKST_LINK_ATTR;

/*
 * 6. leanqbe_brep_vkst_fit_hermite_bezier_seg(inp, out):
 *    Constructs the exact rational cubic Bezier control polygon `B0 = p0`,
 *    `B1 = p0 + (c/3)*T0`, `B2 = p1 - (c/3)*T1`, `B3 = p1` over exact common positive
 *    denominator `w_den = 3 * q0 * q1 * c_den` (`c = c_num / c_den`), together with the exact
 *    integer floor/ceil convex-hull 3D AABB `[min_x..max_z]`.
 *    - Preconditions / bounds:
 *      * `inp`, `out` non-NULL, 8-byte aligned, and disjoint.
 *      * `1 <= p0.q, p1.q <= 256`, `1 <= c_num, c_den <= 1024`,
 *        `|p{0,1}.{x,y,z}_q| <= 16384 * q`, `|t{0,1}{x,y,z}| <= 2^28`, `T0 != 0`, `T1 != 0`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKST_OK (1)`: exact scaled control points, `w_den`, and tight AABB written.
 *      * `BREP_VKST_ERR_DEGENERATE (3)`: NULL pointer, zero tangent, or out-of-range input;
 *        `*out` is left unmodified (fail-closed).
 */
extern uint64_t leanqbe_brep_vkst_fit_hermite_bezier_seg(
    const BrepVkstHermiteIn *inp,
    BrepVkstBezierOut *out) BREP_VKST_LINK_ATTR;

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_SSI_TRACE_PROTO_H */
