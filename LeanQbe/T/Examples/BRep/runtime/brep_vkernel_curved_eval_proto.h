/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Track C `NativeBRepVKernelCurvedEval`
 * — Dual-Arch Verified Pure-GPR Curved Boolean Host Evaluation Kernel
 * (`17` verified C0 functions: `6` exported + `11` internal helpers, `<= 5` args/fn,
 * `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_vkce_arrange_uv_2d: Exact 128-bit 2D periodic-UV planar half-edge
 *      arrangement builder, non-crossing verifier, & closed face-loop area extractor
 *   2. leanqbe_brep_vkce_uv_point_winding: Exact 128-bit 2D multi-ring point-in-UV-loop
 *      winding number & strict-boundary classifier (OUTSIDE=0, INSIDE=1, ON_BOUNDARY=2)
 *   3. leanqbe_brep_vkce_check_surf: Fail-closed exact 128B BrepVkabSurf validator
 *   4. leanqbe_brep_vkce_certify_ssi_monotone_chain: Exact 5-surface SSI monotone chain,
 *      step-chord, endpoint-incidence, & cubic Bezier convex-hull AABB certifier
 *   5. leanqbe_brep_vkce_accumulate_poly_vol_area: Exact 128-bit Gauss-divergence signed
 *      volume (6*V) & certified triangle-quadrature volume/area error bracket accumulator
 *   6. leanqbe_brep_vkce_merge_shell_vol_bounds: Exact multi-shell outer/cavity
 *      (`BREP_WITH_VOIDS`) volume/area & tight 3D AABB aggregator with V_total > 0 check.
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_VKCE_X64`: strong externs for all 6 symbols (requires linking
 *     `verified_brep_vkernel_curved_eval_x64.o` from `EmitVKernelCurvedEvalAsm.lean`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking the `.o` dispatches live.
 */
#ifndef LEANQBE_BREP_VKERNEL_CURVED_EVAL_PROTO_H
#define LEANQBE_BREP_VKERNEL_CURVED_EVAL_PROTO_H

#include <stddef.h>
#include <stdint.h>

#include "brep_vkernel_analytic_bool_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKCE_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKCE_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Return Codes (Matches Src/VKernelCurvedEvalHeader.lean)
 * ============================================================================ */

#define BREP_VKCE_OK                   1ULL
#define BREP_VKCE_ERR_DEGENERATE       3ULL
#define BREP_VKCE_ERR_CAPACITY         5ULL
#define BREP_VKCE_ERR_CERT_FAIL        6ULL
#define BREP_VKCE_ERR_INTERSECT        7ULL

#define BREP_VKCE_WIND_OUTSIDE         0ULL
#define BREP_VKCE_WIND_INSIDE          1ULL
#define BREP_VKCE_WIND_ON_BOUNDARY     2ULL
#define BREP_VKCE_WIND_ERR             3ULL

#define BREP_VKCE_UV_BOUND             268435456ULL
#define BREP_VKCE_UV_SPAN              536870912ULL
#define BREP_VKCE_MAX_SEGS             512ULL
#define BREP_VKCE_MAX_RINGS            256ULL
#define BREP_VKCE_MAX_POLY_PTS         4096ULL
#define BREP_VKCE_COORD_BOUND          16384ULL
#define BREP_VKCE_COORD_SPAN           32768ULL
#define BREP_VKCE_CURVE_MAX_Q          256ULL
#define BREP_VKCE_MAX_QS               8192ULL
#define BREP_VKCE_MAX_TOL              1048576ULL
#define BREP_VKCE_MAX_SAMPLES          4096ULL
#define BREP_VKCE_MAX_STEP_SQ          1073741824ULL
#define BREP_VKCE_MAX_TRIS             16384ULL
#define BREP_VKCE_MAX_SHELLS           1024ULL
#define BREP_VKCE_SHELL_HI_MAX         1125899906842624ULL
#define BREP_VKCE_SHELL_HI_SPAN        2251799813685248ULL

/* ============================================================================
 * 2. Exact LP64 ABI-Locked Structs (Zero Padding Ambiguity)
 * ============================================================================ */

typedef struct {
    int64_t u;
    int64_t v;
} BrepVkceUvPt;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvPt) == 16, "BrepVkceUvPt must be 16 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvPt, v) == 8, "BrepVkceUvPt.v");

typedef struct {
    int64_t  u0;
    int64_t  v0;
    int64_t  u1;
    int64_t  v1;
    uint64_t curve_tag;
    uint64_t flags;
} BrepVkceUvSeg;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvSeg) == 48, "BrepVkceUvSeg must be 48 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvSeg, curve_tag) == 32, "BrepVkceUvSeg.curve_tag");

typedef struct {
    uint64_t n_segs;
    int64_t  u_period;
    uint64_t he_cap;
    uint64_t loop_cap;
} BrepVkceUvArrDesc;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvArrDesc) == 32, "BrepVkceUvArrDesc must be 32 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvArrDesc, loop_cap) == 24,
                        "BrepVkceUvArrDesc.loop_cap");

typedef struct {
    uint64_t v0;
    uint64_t v1;
    uint64_t twin;
    uint64_t next;
    uint64_t prev;
    uint64_t face_loop;
    uint64_t seg_id;
    uint64_t dir_sense;
} BrepVkceUvHe;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvHe) == 64, "BrepVkceUvHe must be 64 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvHe, face_loop) == 40, "BrepVkceUvHe.face_loop");

typedef struct {
    uint64_t     first_he;
    uint64_t     n_edges;
    BrepVkabI128 area2;
    int64_t      area_sgn;
    uint64_t     pad;
} BrepVkceUvLoop;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvLoop) == 48, "BrepVkceUvLoop must be 48 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvLoop, area_sgn) == 32, "BrepVkceUvLoop.area_sgn");

typedef struct {
    BrepVkceUvPt *verts;
    uint64_t      vert_cap;
    uint64_t     *order;
    uint64_t     *visited;
    uint64_t      n_verts;
    uint64_t      n_hes;
    uint64_t      n_loops;
    uint64_t      pad;
} BrepVkceUvArrScratch;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvArrScratch) == 64,
                        "BrepVkceUvArrScratch must be 64 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvArrScratch, n_loops) == 48,
                        "BrepVkceUvArrScratch.n_loops");

typedef struct {
    uint64_t start;
    uint64_t count;
} BrepVkceUvRingSpan;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceUvRingSpan) == 16,
                        "BrepVkceUvRingSpan must be 16 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceUvRingSpan, count) == 8,
                        "BrepVkceUvRingSpan.count");

typedef struct {
    int64_t  x_q;
    int64_t  y_q;
    int64_t  z_q;
    uint64_t q;
    int64_t  u;
    int64_t  v;
    int64_t  t;
    uint64_t pad;
} BrepVkceSsiSample;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceSsiSample) == 64,
                        "BrepVkceSsiSample must be 64 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceSsiSample, t) == 48, "BrepVkceSsiSample.t");

typedef struct {
    uint64_t                 n_pts;
    uint64_t                 tol_a_num;
    uint64_t                 tol_a_den;
    uint64_t                 tol_b_num;
    uint64_t                 tol_b_den;
    uint64_t                 max_step_sq;
    uint64_t                 has_endpoints;
    uint64_t                 has_bezier;
    const BrepVkceSsiSample *endpoints;
    const BrepVkceSsiSample *bez_ctrl;
} BrepVkceSsiCertCfg;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceSsiCertCfg) == 80,
                        "BrepVkceSsiCertCfg must be 80 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceSsiCertCfg, bez_ctrl) == 72,
                        "BrepVkceSsiCertCfg.bez_ctrl");

typedef struct {
    int64_t  min_x;
    int64_t  min_y;
    int64_t  min_z;
    int64_t  max_x;
    int64_t  max_y;
    int64_t  max_z;
    uint64_t n_checked;
    uint64_t bez_enclosed;
} BrepVkceSsiCertOut;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceSsiCertOut) == 64,
                        "BrepVkceSsiCertOut must be 64 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceSsiCertOut, bez_enclosed) == 56,
                        "BrepVkceSsiCertOut.bez_enclosed");

typedef struct {
    int64_t  x0;
    int64_t  y0;
    int64_t  z0;
    int64_t  x1;
    int64_t  y1;
    int64_t  z1;
    int64_t  x2;
    int64_t  y2;
    int64_t  z2;
    uint64_t eps_chord;
} BrepVkceTri3;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceTri3) == 80, "BrepVkceTri3 must be 80 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceTri3, eps_chord) == 72, "BrepVkceTri3.eps_chord");

typedef struct {
    BrepVkabI128 vol6;
    BrepVkabI128 vol6_lo;
    BrepVkabI128 vol6_hi;
    BrepVkabI128 area2_sq;
    BrepVkabI128 area2_lo;
    BrepVkabI128 area2_hi;
    BrepVkabI128 vol6_err;
    uint64_t     n_tris;
    uint64_t     pad;
} BrepVkceVolAreaAcc;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceVolAreaAcc) == 128,
                        "BrepVkceVolAreaAcc must be 128 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceVolAreaAcc, n_tris) == 112,
                        "BrepVkceVolAreaAcc.n_tris");

typedef struct {
    BrepVkabI128 vol6;
    BrepVkabI128 vol6_err;
    BrepVkabI128 area2_lo;
    BrepVkabI128 area2_hi;
    int64_t      min_x;
    int64_t      min_y;
    int64_t      min_z;
    int64_t      max_x;
    int64_t      max_y;
    int64_t      max_z;
    uint64_t     is_cavity;
    uint64_t     pad;
} BrepVkceShellDesc;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceShellDesc) == 128,
                        "BrepVkceShellDesc must be 128 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceShellDesc, is_cavity) == 112,
                        "BrepVkceShellDesc.is_cavity");

typedef struct {
    BrepVkabI128 total_vol6;
    BrepVkabI128 total_vol6_lo;
    BrepVkabI128 total_vol6_hi;
    BrepVkabI128 total_area2_lo;
    BrepVkabI128 total_area2_hi;
    int64_t      min_x;
    int64_t      min_y;
    int64_t      min_z;
    int64_t      max_x;
    int64_t      max_y;
    int64_t      max_z;
    uint64_t     n_outer;
    uint64_t     n_cavity;
} BrepVkceMergedSolid;
BREP_VKCE_STATIC_ASSERT(sizeof(BrepVkceMergedSolid) == 144,
                        "BrepVkceMergedSolid must be 144 bytes");
BREP_VKCE_STATIC_ASSERT(offsetof(BrepVkceMergedSolid, n_cavity) == 136,
                        "BrepVkceMergedSolid.n_cavity");

/* ============================================================================
 * 3. Strong/Weak Kernel-Verified x86-64 Symbol Prototypes (6 symbols)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_VKCE_X64)
#define BREP_VKCE_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKCE_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_VKCE_LINK_ATTR)
/*
 * 1. brep_vkce_arrange_uv_2d:
 *    Builds and certifies an exact 2D planar (or periodic-u cylindrical/toroidal) UV half-edge
 *    arrangement (DCEL) with exact 128-bit non-crossing, twin involution, CCW cyclic star order,
 *    and signed doubled loop areas (`2 * Area`).
 *    - Preconditions / bounds:
 *      * All 5 pointers and `scr->{verts,order,visited}` must be non-NULL and pairwise disjoint
 *        (output/scratch buffers must not alias read-only `desc`/`segs` or each other).
 *      * `1 <= desc->n_segs <= BREP_VKCE_MAX_SEGS (512)`,
 *        `0 <= desc->u_period <= BREP_VKCE_UV_BOUND (268435456 = 2^28)`,
 *        `desc->he_cap >= 2 * desc->n_segs`, `desc->loop_cap >= 1`.
 *      * Every segment must satisfy `|u0|,|v0|,|u1|,|v1| <= BREP_VKCE_UV_BOUND (268435456)` and
 *        `(u0,v0) != (u1,v1)`.
 *      * Periodic vertical-seam canonicalization (when `desc->u_period > 0`): every segment
 *        endpoint must satisfy `0 <= u0, u1 <= desc->u_period`; endpoints at `u = u_period`
 *        are canonically welded to `u = 0`, and any vertical segment lying along the periodic
 *        seam MUST be supplied at `u = 0` (not `u = u_period`) so seam half-edges match
 *        canonically.
 *      * Buffer capacities: `out_hes[desc->he_cap]`, `out_loops[desc->loop_cap]`,
 *        `scr->verts[scr->vert_cap]`, `scr->order[desc->he_cap]`,
 *        `scr->visited[desc->he_cap]`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKCE_OK (1)`: arrangement certified; `scr->{n_verts,n_hes,n_loops}`,
 *        `out_hes[0..n_hes)`, and `out_loops[0..n_loops)` contain the exact DCEL.
 *      * `BREP_VKCE_ERR_DEGENERATE (3)`: NULL pointer, out-of-range descriptor/segment, or
 *        zero-length segment.
 *      * `BREP_VKCE_ERR_CAPACITY (5)`: insufficient `he_cap`, `vert_cap`, or `loop_cap`.
 *      * `BREP_VKCE_ERR_INTERSECT (7)`: interior segment crossing, overlapping segments, or
 *        duplicate incident ray direction around a canonical vertex.
 *      * On failure, read-only `desc`/`segs` are untouched; caller-owned output/scratch buffers
 *        remain within bounds (`out_hes[0..he_cap)`, `out_loops[0..loop_cap)`, `scr` arrays).
 */
extern uint64_t leanqbe_brep_vkce_arrange_uv_2d(
    const BrepVkceUvArrDesc *desc, const BrepVkceUvSeg *segs,
    BrepVkceUvHe *out_hes, BrepVkceUvLoop *out_loops,
    BrepVkceUvArrScratch *scr) BREP_VKCE_LINK_ATTR;

/*
 * 2. brep_vkce_uv_point_winding:
 *    Exact 128-bit 2D point-in-multi-ring-polygon winding number and strict boundary classifier.
 *    - Preconditions / bounds:
 *      * `pts`, `rings`, `query`, `out_winding` non-NULL; `out_winding` must not alias inputs.
 *      * `1 <= n_rings <= BREP_VKCE_MAX_RINGS (256)`,
 *        `|query->{u,v}| <= BREP_VKCE_UV_BOUND (268435456 = 2^28)`.
 *      * Each ring `r` must satisfy `r.count >= 3`, `r.start + r.count <= BREP_VKCE_MAX_POLY_PTS
 *        (4096)`, `pts[r.start .. r.start + r.count)` readable, and all vertex
 *        `|u|,|v| <= BREP_VKCE_UV_BOUND (268435456)`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKCE_WIND_OUTSIDE (0)`: strictly off boundary, `*out_winding == 0`.
 *      * `BREP_VKCE_WIND_INSIDE (1)`: strictly off boundary, `*out_winding != 0` (exact sum).
 *      * `BREP_VKCE_WIND_ON_BOUNDARY (2)`: `query` lies on a closed ring edge, `*out_winding = 0`.
 *      * `BREP_VKCE_WIND_ERR (3)`: invalid pointer, count, or coordinate bound; `*out_winding`
 *        is left unmodified (fail-closed).
 */
extern uint64_t leanqbe_brep_vkce_uv_point_winding(
    const BrepVkceUvPt *pts, const BrepVkceUvRingSpan *rings,
    uint64_t n_rings, const BrepVkceUvPt *query,
    int64_t *out_winding) BREP_VKCE_LINK_ATTR;

/*
 * 3. brep_vkce_check_surf:
 *    Validates an analytic `BrepVkabSurf` across all 5 surface kinds (`Plane`, `Cylinder`,
 *    `Cone`, `Sphere`, `Torus`): tag range, coordinate/axis bounds, non-zero axis/normal,
 *    strictly positive radii/half-angle slopes, and non-self-intersecting torus (`r2 < r1`).
 *    - Preconditions: `s` readable (`128` B) if non-NULL; pure read-only (writes no memory).
 *    - Return codes: `BREP_VKCE_OK (1)` iff `s != NULL` and valid;
 *      `BREP_VKCE_ERR_DEGENERATE (3)` otherwise.
 */
extern uint64_t leanqbe_brep_vkce_check_surf(
    const BrepVkabSurf *s) BREP_VKCE_LINK_ATTR;

/*
 * 4. brep_vkce_certify_ssi_monotone_chain:
 *    Certifies an ordered rational 3D+UV SSI curve chain against two analytic surfaces `(sa, sb)`:
 *    strict parameter monotonicity (`t_i < t_{i+1}`), bounded consecutive step chords, exact
 *    implicit surface residuals (`|F_a(p_i)| <= tol_a`, `|F_b(p_i)| <= tol_b`), optional exact
 *    endpoint incidence (`cfg->has_endpoints == 1`), and optional cubic Bezier convex-hull AABB
 *    enclosure (`cfg->has_bezier == 1`).
 *    - Preconditions / bounds:
 *      * `sa`, `sb`, `pts`, `cfg`, `out` non-NULL; `out` must not alias any read-only input.
 *      * `2 <= cfg->n_pts <= BREP_VKCE_MAX_SAMPLES (4096)`,
 *        `1 <= tol_{a,b}_den <= BREP_VKCE_MAX_TOL (1048576 = 2^20)`,
 *        `0 <= tol_{a,b}_num <= BREP_VKCE_MAX_TOL (1048576 = 2^20)`,
 *        `1 <= cfg->max_step_sq <= BREP_VKCE_MAX_STEP_SQ (1073741824 = 2^30)`,
 *        `cfg->has_endpoints, cfg->has_bezier in {0, 1}`.
 *      * Sample/control coords: `1 <= q <= BREP_VKCE_CURVE_MAX_Q (256)` AND
 *        `q * s->frame_scale <= BREP_VKCE_MAX_QS (8192)` for both `sa` and `sb`,
 *        `|x_q|,|y_q|,|z_q| <= BREP_VKCE_COORD_BOUND (16384) * q`,
 *        `|u|,|v|,|t| <= BREP_VKCE_UV_BOUND (268435456 = 2^28)`. When enabled,
 *        `cfg->endpoints[2]` and `cfg->bez_ctrl[4]` must be non-NULL and readable.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKCE_OK (1)`: chain certified; `out` receives exact integer floor/ceil AABB,
 *        `n_checked`, and `bez_enclosed` flag.
 *      * `BREP_VKCE_ERR_CERT_FAIL (6)`: any pointer, surface, bound, residual, monotonicity,
 *        chord, endpoint, or Bezier AABB check fails; `*out` is left unmodified (fail-closed).
 */
extern uint64_t leanqbe_brep_vkce_certify_ssi_monotone_chain(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    const BrepVkceSsiSample *pts, const BrepVkceSsiCertCfg *cfg,
    BrepVkceSsiCertOut *out) BREP_VKCE_LINK_ATTR;

/*
 * 5. brep_vkce_accumulate_poly_vol_area:
 *    Accumulates exact 128-bit Gauss-divergence signed volume (`6 * V = sum det(v0,v1,v2)`),
 *    squared normal-norm sum (`sum ||(v1-v0)x(v2-v0)||^2`), and certified chord-deviation error
 *    brackets `[vol6_lo, vol6_hi]` and `[area2_lo, area2_hi]` over oriented 3D triangles.
 *    - Preconditions / bounds:
 *      * `tris` and `acc` non-NULL and disjoint; `1 <= n_tris <= BREP_VKCE_MAX_TRIS (16384)`,
 *        `reset_acc in {0, 1}`.
 *      * Every triangle must satisfy `|x_i|,|y_i|,|z_i| <= BREP_VKCE_COORD_BOUND (16384)` and
 *        `eps_chord <= BREP_VKCE_COORD_BOUND (16384)`.
 *      * When `reset_acc == 0` (incremental batch), `acc->n_tris + n_tris <= BREP_VKCE_MAX_TRIS
 *        (16384)` and existing `acc` high limbs must satisfy
 *        `|vol6.hi| <= BREP_VKCE_SHELL_HI_MAX (1125899906842624 = 2^50)` and
 *        `0 <= {vol6_err,area2_*}.hi <= BREP_VKCE_SHELL_HI_MAX (2^50)`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKCE_OK (1)`: `acc` updated atomically with exact 128-bit totals and brackets.
 *      * `BREP_VKCE_ERR_CAPACITY (5)`: incremental `acc->n_tris + n_tris > BREP_VKCE_MAX_TRIS`;
 *        `*acc` untouched.
 *      * `BREP_VKCE_ERR_DEGENERATE (3)`: NULL pointer, bad `n_tris`/`reset_acc`, out-of-range
 *        accumulator (`reset_acc == 0`), or invalid triangle; `*acc` untouched (fail-closed).
 */
extern uint64_t leanqbe_brep_vkce_accumulate_poly_vol_area(
    const BrepVkceTri3 *tris, uint64_t n_tris,
    uint64_t reset_acc, BrepVkceVolAreaAcc *acc) BREP_VKCE_LINK_ATTR;

/*
 * 6. brep_vkce_merge_shell_vol_bounds:
 *    Combines outer (`is_cavity == 0`, `vol6 > 0`) and cavity (`is_cavity == 1`, `vol6 < 0`)
 *    shell volume/area/AABB descriptors into a certified `BREP_WITH_VOIDS` solid summary.
 *    - Preconditions / bounds:
 *      * `shells` and `out` non-NULL and disjoint;
 *        `1 <= n_shells <= BREP_VKCE_MAX_SHELLS (1024)`.
 *      * Each shell: `is_cavity in {0, 1}`,
 *        `|vol6.hi| <= BREP_VKCE_SHELL_HI_MAX (1125899906842624 = 2^50)`,
 *        `0 <= {vol6_err,area2_*}.hi <= BREP_VKCE_SHELL_HI_MAX (2^50)`,
 *        `area2_lo <= area2_hi`, `|min_*, max_*| <= BREP_VKCE_UV_BOUND (268435456 = 2^28)`,
 *        `min_{x,y,z} <= max_{x,y,z}`.
 *    - Return codes & fail-closed behavior:
 *      * `BREP_VKCE_OK (1)`: at least one outer shell, total signed volume `total_vol6 > 0`,
 *        and every cavity AABB is contained in the outer AABB union; `*out` holds exact totals
 *        and tight AABB.
 *      * `BREP_VKCE_ERR_DEGENERATE (3)`: NULL pointer, bad `n_shells`, or shell range violation;
 *        `*out` untouched.
 *      * `BREP_VKCE_ERR_CERT_FAIL (6)`: sign mismatch on outer/cavity shell, zero outer shells,
 *        `total_vol6 <= 0`, or cavity AABB escaping outer AABB; `*out` untouched (fail-closed).
 */
extern uint64_t leanqbe_brep_vkce_merge_shell_vol_bounds(
    const BrepVkceShellDesc *shells, uint64_t n_shells,
    BrepVkceMergedSolid *out) BREP_VKCE_LINK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_CURVED_EVAL_PROTO_H */
