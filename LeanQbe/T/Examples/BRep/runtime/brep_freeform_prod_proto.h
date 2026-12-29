/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 4 exported kernel-verified
 * SysV x86-64 Track D Pure-GPR Freeform NURBS Producer functions emitted by
 * `scripts/EmitFreeformProdAsm.lean` (from `NativeBRepFreeformProd.brepFfpReal`,
 * 14 verified pure-GPR fns, <= std3, 0 sorry, 0 relocations):
 *   1. leanqbe_brep_ffp_extrude_bezier2d
 *   2. leanqbe_brep_ffp_loft_ruled_and_cubic
 *   3. leanqbe_brep_ffp_pipe_sweep_frames
 *   4. leanqbe_brep_ffp_eval_bezier_surf_box
 *
 * Linkage policy (mirrors brep_vkernel_hlr_proto.h):
 *   - `-DBREP_LINK_VERIFIED_X64_FREEFORM_PROD`: strong externs (hard-requires
 *     `verified_brep_freeform_prod_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs.
 */
#ifndef LEANQBE_BREP_FREEFORM_PROD_PROTO_H
#define LEANQBE_BREP_FREEFORM_PROD_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_FFP_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_FFP_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact status codes & bounds matching BRep/Src/FreeformProdHeader.lean (ABI-locked!) */
#define BREP_FFP_OK                1ULL
#define BREP_FFP_ERR_CAPACITY      5ULL
#define BREP_FFP_ERR_CERT_FAIL     6ULL
#define BREP_FFP_ERR_FOLDBACK      7ULL

#define BREP_FFP_ORIGIN_BOUND      1024LL
#define BREP_FFP_AXIS_BOUND        256LL
#define BREP_FFP_HEIGHT_BOUND      1024LL
#define BREP_FFP_PROF_COORD_BOUND  16384LL
#define BREP_FFP_PROF_WEIGHT_MAX   64LL
#define BREP_FFP_LOFT_COORD_BOUND  1048576LL
#define BREP_FFP_LOFT_WEIGHT_MAX   256LL
#define BREP_FFP_PATCH_COORD_BOUND 1073741824LL
#define BREP_FFP_PATCH_WEIGHT_MAX  1048576LL
#define BREP_FFP_CURV_MAX          1048576ULL
#define BREP_FFP_EVAL_DEN_MAX      32ULL
#define BREP_FFP_MAX_SEGS          256ULL
#define BREP_FFP_MAX_STATIONS      64ULL
#define BREP_FFP_MAX_LOOP_PTS      192ULL

#define BREP_FFP_SEG_CUBIC         0ULL
#define BREP_FFP_SEG_LINE          1ULL
#define BREP_FFP_MODE_RULED        0ULL
#define BREP_FFP_MODE_CUBIC        1ULL

#define BREP_FFP_SEAM_CLOSED_U     1ULL
#define BREP_FFP_SEAM_C1_V_PREV    2ULL
#define BREP_FFP_SEAM_C1_V_NEXT    4ULL

typedef struct {
    int64_t wx;
    int64_t wy;
    int64_t wz;
    int64_t w;
} BrepFfpRatPt3;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpRatPt3) == 32, "BrepFfpRatPt3 must be 32 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpRatPt3, wx) == 0, "BrepFfpRatPt3.wx");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpRatPt3, wy) == 8, "BrepFfpRatPt3.wy");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpRatPt3, wz) == 16, "BrepFfpRatPt3.wz");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpRatPt3, w) == 24, "BrepFfpRatPt3.w");

typedef struct {
    int64_t wu;
    int64_t wv;
    int64_t w;
    int64_t pad;
} BrepFfpRatPt2;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpRatPt2) == 32, "BrepFfpRatPt2 must be 32 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpRatPt2, w) == 16, "BrepFfpRatPt2.w");

typedef struct {
    int64_t xmin;
    int64_t xmax;
    int64_t ymin;
    int64_t ymax;
    int64_t zmin;
    int64_t zmax;
    int64_t scale_den;
    int64_t pad;
} BrepFfpBox3;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpBox3) == 64, "BrepFfpBox3 must be 64 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpBox3, scale_den) == 48, "BrepFfpBox3.scale_den");

typedef struct {
    int64_t ox;
    int64_t oy;
    int64_t oz;
    int64_t ux;
    int64_t uy;
    int64_t uz;
    int64_t vx;
    int64_t vy;
    int64_t vz;
    int64_t wx;
    int64_t wy;
    int64_t wz;
    int64_t s;
    int64_t curv_num;
} BrepFfpFrame;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpFrame) == 112, "BrepFfpFrame must be 112 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpFrame, ux) == 24, "BrepFfpFrame.ux");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpFrame, vx) == 48, "BrepFfpFrame.vx");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpFrame, wx) == 72, "BrepFfpFrame.wx");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpFrame, s) == 96, "BrepFfpFrame.s");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpFrame, curv_num) == 104, "BrepFfpFrame.curv_num");

typedef struct {
    int64_t  wu0;
    int64_t  wv0;
    int64_t  w0;
    int64_t  wu1;
    int64_t  wv1;
    int64_t  w1;
    int64_t  wu2;
    int64_t  wv2;
    int64_t  w2;
    int64_t  wu3;
    int64_t  wv3;
    int64_t  w3;
    uint64_t seg_kind;
    uint64_t pad;
} BrepFfpBezier2DSeg;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpBezier2DSeg) == 112, "BrepFfpBezier2DSeg must be 112 B");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpBezier2DSeg, wu3) == 72, "BrepFfpBezier2DSeg.wu3");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpBezier2DSeg, seg_kind) == 96, "BrepFfpBezier2DSeg.kind");

typedef struct {
    uint64_t      deg_u;
    uint64_t      deg_v;
    uint64_t      patch_id;
    uint64_t      n_knots_u;
    uint64_t      n_knots_v;
    uint64_t      seam_flags;
    uint64_t      pad0;
    uint64_t      pad1;
    BrepFfpBox3   aabb;
    uint64_t      knots_u[8];
    uint64_t      knots_v[8];
    BrepFfpRatPt3 ctrl[16];
} BrepFfpPatch;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpPatch) == 768, "BrepFfpPatch must be 768 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPatch, aabb) == 64, "BrepFfpPatch.aabb");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPatch, knots_u) == 128, "BrepFfpPatch.knots_u");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPatch, knots_v) == 192, "BrepFfpPatch.knots_v");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPatch, ctrl) == 256, "BrepFfpPatch.ctrl");

typedef struct {
    BrepFfpPatch *patches;
    uint64_t      cap;
    uint64_t      count;
    uint64_t      pad;
} BrepFfpPatchBuf;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpPatchBuf) == 32, "BrepFfpPatchBuf must be 32 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPatchBuf, count) == 16, "BrepFfpPatchBuf.count");

typedef struct {
    const BrepFfpFrame       *wp;
    const BrepFfpBezier2DSeg *segs;
    uint64_t                  n_segs;
    int64_t                   height;
} BrepFfpExtrudeIn;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpExtrudeIn) == 32, "BrepFfpExtrudeIn must be 32 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpExtrudeIn, height) == 24, "BrepFfpExtrudeIn.height");

typedef struct {
    const BrepFfpRatPt3 *stations;
    uint64_t             n_stations;
    uint64_t             n_pts;
    uint64_t             deg_u;
    uint64_t             mode;
    uint64_t             pad;
} BrepFfpLoftIn;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpLoftIn) == 48, "BrepFfpLoftIn must be 48 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpLoftIn, mode) == 32, "BrepFfpLoftIn.mode");

typedef struct {
    const BrepFfpFrame  *frames;
    uint64_t             n_frames;
    const BrepFfpRatPt2 *profile;
    uint64_t             n_prof_pts;
    uint64_t             deg_u;
    uint64_t             curv_den;
    uint64_t             mode;
    uint64_t             pad;
} BrepFfpPipeIn;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpPipeIn) == 64, "BrepFfpPipeIn must be 64 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPipeIn, curv_den) == 40, "BrepFfpPipeIn.curv_den");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpPipeIn, mode) == 48, "BrepFfpPipeIn.mode");

typedef struct {
    uint64_t pu;
    uint64_t qu;
    uint64_t pv;
    uint64_t qv;
    uint64_t check_aabb;
    uint64_t pad;
} BrepFfpEvalIn;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpEvalIn) == 48, "BrepFfpEvalIn must be 48 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpEvalIn, check_aabb) == 32, "BrepFfpEvalIn.check_aabb");

typedef struct {
    BrepFfpRatPt3 pt;
    BrepFfpBox3   computed_aabb;
} BrepFfpEvalOut;

BREP_FFP_STATIC_ASSERT(sizeof(BrepFfpEvalOut) == 96, "BrepFfpEvalOut must be 96 bytes");
BREP_FFP_STATIC_ASSERT(offsetof(BrepFfpEvalOut, computed_aabb) == 32, "BrepFfpEvalOut.aabb");

#if defined(BREP_LINK_VERIFIED_X64_FREEFORM_PROD)
#define BREP_FFP_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_FFP_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_FREEFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
/*
 * Export 1: Extrude a closed 2D rational cubic/line profile along a workplane normal.
 * Preconditions:
 *   - `inp` points to a readable 32-byte `BrepFfpExtrudeIn`; `inp->wp` points to a readable
 *     112-byte orthonormal workplane `BrepFfpFrame`; `inp->segs` points to `inp->n_segs`
 *     readable 112-byte `BrepFfpBezier2DSeg` entries (`1 <= n_segs <= 256`).
 *   - `out_buf` points to a writable 32-byte `BrepFfpPatchBuf` disjoint from inputs, with
 *     `out_buf->patches` pointing to `out_buf->cap` writable 768-byte `BrepFfpPatch` slots.
 * Postconditions / Return codes:
 *   - `BREP_FFP_OK (1)`: closed loop + workplane + bounds verified; writes `n_segs` exact
 *     degree-(3, 1) rational Bézier patches with clamped uniform knots & tight convex-hull
 *     AABBs into `out_buf->patches[0..n_segs-1]` and sets `out_buf->count = n_segs`.
 *   - `BREP_FFP_ERR_CAPACITY (5)`: `out_buf->cap < n_segs` (output buffer unchanged).
 *   - `BREP_FFP_ERR_CERT_FAIL (6)`: invalid workplane, height, weights, bounds, or open loop.
 */
extern uint64_t leanqbe_brep_ffp_extrude_bezier2d(
    const BrepFfpExtrudeIn *inp, BrepFfpPatchBuf *out_buf) BREP_FFP_WEAK_ATTR;

/*
 * Export 2: Loft `m >= 2` compatible closed 3D control loops into ruled or smooth cubic NURBS.
 * Preconditions:
 *   - `inp` points to a readable 48-byte `BrepFfpLoftIn` (`2 <= n_stations <= 64`,
 *     `3 <= n_pts <= 192`, `deg_u in {1, 3}`, `deg_u == 3 => n_pts % 3 == 0`, `mode in {0, 1}`).
 *   - `inp->stations` points to `n_stations * n_pts` readable 32-byte `BrepFfpRatPt3` entries.
 *   - `out_buf` points to a writable `BrepFfpPatchBuf` disjoint from inputs, with
 *     `out_buf->patches` having capacity `out_buf->cap` 768-byte slots.
 * Postconditions / Return codes:
 *   - `BREP_FFP_OK (1)`: writes `(n_stations - 1) * n_segs` (`n_segs = n_pts / deg_u`) watertight
 *     degree-(deg_u, mode == 0 ? 1 : 3) NURBS patches with shared boundary polygons, C1 seam
 *     flags on interior cubic spans, and tight convex-hull AABBs; sets `out_buf->count`.
 *   - `BREP_FFP_ERR_CAPACITY (5)`: `out_buf->cap < (n_stations - 1) * n_segs`.
 *   - `BREP_FFP_ERR_CERT_FAIL (6)`: invalid dimensions, bounds, or non-positive cubic weights.
 */
extern uint64_t leanqbe_brep_ffp_loft_ruled_and_cubic(
    const BrepFfpLoftIn *inp, BrepFfpPatchBuf *out_buf) BREP_FFP_WEAK_ATTR;

/*
 * Export 3: Sweep a closed 2D cross-section along orthonormal Bishop rail frames with
 *           non-foldback clearance (`radius_max * curvature_bound < 1`).
 * Preconditions:
 *   - `inp` points to a readable 64-byte `BrepFfpPipeIn` (`2 <= n_frames <= 64`,
 *     `3 <= n_prof_pts <= 192`, `deg_u in {1, 3}`, `1 <= curv_den <= 2^20`, `mode in {0, 1}`).
 *   - `inp->frames` points to `n_frames` readable `BrepFfpFrame`s; `inp->profile` points to
 *     `n_prof_pts` readable `BrepFfpRatPt2`s; `out_buf` is writable & disjoint from inputs.
 * Postconditions / Return codes:
 *   - `BREP_FFP_OK (1)`: all frames orthonormal, strict non-foldback verified, writes
 *     `(n_frames - 1) * (n_prof_pts / deg_u)` watertight swept NURBS tube patches & sets `count`.
 *   - `BREP_FFP_ERR_CAPACITY (5)`: insufficient `out_buf->cap`.
 *   - `BREP_FFP_ERR_CERT_FAIL (6)`: invalid frame orthonormality, bounds, or cubic weights.
 *   - `BREP_FFP_ERR_FOLDBACK (7)`: `(u^2 + v^2) * curv_num^2 >= w^2 * curv_den^2` (self-fold!).
 */
extern uint64_t leanqbe_brep_ffp_pipe_sweep_frames(
    const BrepFfpPipeIn *inp, BrepFfpPatchBuf *out_buf) BREP_FFP_WEAK_ATTR;

/*
 * Export 4: Exact rational tensor-product Bernstein evaluation & convex-hull AABB certifier.
 * Preconditions:
 *   - `patch` points to a readable 768-byte `BrepFfpPatch` (`1 <= deg_u, deg_v <= 3`).
 *   - `inp` points to a readable 48-byte `BrepFfpEvalIn` (`1 <= qu, qv <= 32`, `pu <= qu`,
 *     `pv <= qv`, `check_aabb in {0, 1}`).
 *   - `out` points to a writable 96-byte `BrepFfpEvalOut` disjoint from `patch` and `inp`.
 * Postconditions / Return codes:
 *   - `BREP_FFP_OK (1)`: writes exact homogeneous evaluation `S(pu/qu, pv/qv)` to `out->pt` and
 *     exact tight convex-hull AABB to `out->computed_aabb` (satisfying `S(u, v) in AABB` for all
 *     `u, v in [0, 1]`, and verifying `patch->aabb` containment when `check_aabb != 0`).
 *   - `BREP_FFP_ERR_CERT_FAIL (6)`: invalid patch degrees/weights/bounds, parameters, or AABB.
 */
extern uint64_t leanqbe_brep_ffp_eval_bezier_surf_box(
    const BrepFfpPatch *patch, const BrepFfpEvalIn *inp,
    BrepFfpEvalOut *out) BREP_FFP_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_FREEFORM_PROD_PROTO_H */
