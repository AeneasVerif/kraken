/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for all 8 exported kernel-verified
 * SysV x86-64 Stage-V3 Curved Analytic SSI & 2D Algebraic DCEL Producer functions
 * emitted by `scripts/EmitVKernelCurvedSsiAsm.lean` (from
 * `NativeBRepVKernelCurvedSsi.brepVkSsiReal`, `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_vkssi_check_surf
 *   2. leanqbe_brep_vkssi_project_pair_to_chart
 *   3. leanqbe_brep_vkssi_eval_poly2_jet
 *   4. leanqbe_brep_vkssi_decompose_monotone_arcs
 *   5. leanqbe_brep_vkssi_angle_lt
 *   6. leanqbe_brep_vkssi_right_angle_lt
 *   7. leanqbe_brep_vkssi_dcel_bind_holes
 *   8. leanqbe_brep_vkssi_arrange_uv_dcel
 *
 * Zero `malloc`, zero floats, zero trig/sqrt, zero `brep_exact_core.c` dependency.
 * Reuses Stage V2's `BrepVkAlgNum`/`BrepVkAlgArena`/`BrepVkAlgPoly2` and Phase 3b's
 * `BrepDcel2D*` ABI byte-for-byte (outputs pass directly into `NativeBRepDcel2D`!).
 *
 * Caller Preconditions (LP64 ABI, 8-byte natural alignment, non-aliasing buffers):
 * - All pointers passed to any exported entrypoint must be 8-byte aligned (LP64 ABI) and
 *   output/scratch buffers must NOT alias input buffers or each other. NULL pointers are checked
 *   fail-closed (`BREP_ERR_DEGENERATE = 3`) on all pointer-taking exports.
 * - `leanqbe_brep_vkssi_project_pair_to_chart`:
 *   * `arena->limbs` has >= `arena->cap` `uint64_t` words, `arena->len <= arena->cap`, and
 *     `arena->tmp` points to >= `16` writable `BrepVkAlgNum` slots.
 *   * `out_poly->c` points to >= `169` (`13 * 13`) writable `BrepVkAlgNum` slots with
 *     `out_poly->stride_u == 13` (`BREP_VKALG_MAX_BIV_LEN`).
 *   * `scr->nums` has >= `scr->nums_cap` slots (`>= BREP_VKSSI_SCR_NUMS_MIN = 2048`), and
 *     `scr->polys` has >= `scr->polys_cap` headers (`>= BREP_VKSSI_SCR_POLYS_MIN = 12`).
 *   * `out_info->flags`: bit 0 = `IS_CURVED` (`bideg >= 2`), bit 1 = `NON_CONSTANT` (non-constant
 *     polynomial; does NOT assert non-empty real locus before Stage-V2/V4 root isolation).
 * - `leanqbe_brep_vkssi_eval_poly2_jet`:
 *   * `arena->tmp` has >= `16` writable `BrepVkAlgNum` slots; `f->c` points to >= `f->len_v *
 *     f->stride_u` normalized committed `BrepVkAlgNum` handles inside `arena->limbs` (`off + len
 *     <= arena->len`, canonical top limb != 0 when `len > 0`).
 *   * `pt`: `|u_num|, |v_num| <= 2^16`, `1 <= u_den, v_den <= 2^16` (checked fail-closed).
 *   * When `fv_sgn != 0`, `(tan_x, tan_y)` is exact GCD-reduced `(tx > 0, |tx|, |ty| <= 2^20)`;
 *     unreducible tangents exceeding `2^20` (or > 2 remaining 32-bit limbs after common zero-limb
 *     stripping) fail closed with `BREP_ERR_CERT_FAIL = 6` (zero silent truncation).
 *   * `curv_sgn` is sign-only `{-1, 0, +1}` of `d^2v/du^2`, NOT full curvature jet rank.
 * - `leanqbe_brep_vkssi_decompose_monotone_arcs`:
 *   * `out_arcs` has >= `arcs_cap` `BrepVkSsiArc` entries (`arcs_cap >= inp->n_samples`).
 *   * `inp->events`, `inp->slabs`, `inp->samples` sized to `n_events`, `n_slabs`, `n_samples`.
 * - `leanqbe_brep_vkssi_angle_lt` / `leanqbe_brep_vkssi_right_angle_lt`:
 *   * Exact overflow-free comparison requires `|tx|, |ty|, |k| <= BREP_VKSSI_MAX_TAN (2^20)` and
 *     `(tx, ty) != (0, 0)`. `right_angle_lt` additionally requires `tx >= 0` (`[-pi/2, +pi/2]`).
 * - `leanqbe_brep_vkssi_arrange_uv_dcel`:
 *   * `verts[0..n_verts-1]` (`2 <= n_verts <= 4096`) and `arcs[0..n_arcs-1]` (`2 <= n_arcs <= 8192`)
 *     must be oriented left-to-right (`u(v_lo) < u(v_hi)` for `u_lo_idx < u_hi_idx`, or exact
 *     vertical `u(v_lo) == u(v_hi)` and `v(v_lo) != v(v_hi)` for `u_lo_idx == u_hi_idx`), with
 *     non-crossing slab fibers (distinct `v_mid` per slab) and outgoing tangent/curvature convention
 *     at `v_lo` (`tan_x, tan_y, curv_k`) and `v_hi` (`tan_hi_x, tan_hi_y, curv_hi_k`).
 *   * `orient == 0` permits multi-slab straight horizontal arcs; `orient != 0` requires single-slab
 *     `u_hi_idx == u_lo_idx + 1`.
 *   * `out`: `hes`/`stars` >= `he_cap >= 2*n_arcs`, `cycles` >= `cyc_cap`, `faces` >= `face_cap`.
 *   * `scr`: `vert_deg`/`vert_off`/`uf_parent`/`comp_map` >= `vert_cap >= n_verts`, `he_cyc` >=
 *     `he_cap >= 2*n_arcs`.
 * - `leanqbe_brep_vkssi_dcel_bind_holes`:
 *   * Requires Stages 1–3 (`build_twins_stars`, `sort_wire_stars`, `extract_cycles`) pre-populated
 *     in `out`/`scr` with `n_he == 2 * n_arcs`, valid `out->eu->{n_verts, n_cycles, n_components}`,
 *     and exact midpoint bounds `|arcs[a].v_mid_num| <= 2^16`, `1 <= arcs[a].v_mid_den <= 2^16`
 *     with distinct `v_mid` across arcs spanning any shared slab (equal `v_mid` fails closed).
 */
#ifndef LEANQBE_BREP_VKERNEL_CURVED_SSI_PROTO_H
#define LEANQBE_BREP_VKERNEL_CURVED_SSI_PROTO_H

#include "brep_vkernel_alg_proto.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKSSI_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKSSI_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds & enums matching BRep/Src/VKernelCurvedSsiHeader.lean (ABI-locked). */
#define BREP_VKSSI_MAX_COORD      65536ULL
#define BREP_VKSSI_COORD_SPAN     131072ULL
#define BREP_VKSSI_MAX_TAN        1048576ULL
#define BREP_VKSSI_TAN_SPAN       2097152ULL
#define BREP_VKSSI_MAX_VERTS      4096ULL
#define BREP_VKSSI_MAX_ARCS       8192ULL
#define BREP_VKSSI_MAX_EVENTS     4096ULL

#define BREP_VKSSI_SCR_NUMS_MIN   2048ULL
#define BREP_VKSSI_SCR_POLYS_MIN  12ULL

#define BREP_VKSSI_SURF_PLANE     0ULL
#define BREP_VKSSI_SURF_CYLINDER  1ULL
#define BREP_VKSSI_SURF_CONE      2ULL
#define BREP_VKSSI_SURF_SPHERE    3ULL
#define BREP_VKSSI_SURF_TORUS     4ULL

#define BREP_VKSSI_CLASS_EMPTY      0ULL
#define BREP_VKSSI_CLASS_COINCIDENT 1ULL
#define BREP_VKSSI_CLASS_CONIC      2ULL
#define BREP_VKSSI_CLASS_QUARTIC    3ULL
#define BREP_VKSSI_CLASS_HIGHER_ALG 4ULL

#define BREP_VKSSI_ARC_ACTIVE     1ULL
#define BREP_VKSSI_ARC_CONIC      2ULL
#define BREP_VKSSI_JET_ON_CURVE   1ULL
#define BREP_VKSSI_JET_REGULAR_V  2ULL

#ifndef LEANQBE_BREP_DCEL2D_CERT_TYPES_H
#define LEANQBE_BREP_DCEL2D_CERT_TYPES_H

#define BREP_DCEL2D_HE_ACTIVE      1u
#define BREP_DCEL2D_HE_CONIC       2u
#define BREP_DCEL2D_HE_OUTER_CYCLE 4u
#define BREP_DCEL2D_HE_MERGED_SEAM 8u
#define BREP_DCEL2D_CYC_HAS_CONIC  1u
#define BREP_DCEL2D_CYC_UNBOUNDED  2u

typedef struct {
    uint32_t v_from;
    uint32_t v_to;
    uint32_t twin;
    uint32_t next;
    uint32_t prev;
    uint32_t face_id;
    uint32_t curve_id;
    uint32_t flags;
} BrepDcel2DHe;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepDcel2DHe) == 32, "BrepDcel2DHe must be 32 bytes");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DHe, twin) == 8, "BrepDcel2DHe.twin");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DHe, face_id) == 20, "BrepDcel2DHe.face_id");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DHe, flags) == 28, "BrepDcel2DHe.flags");

typedef struct {
    uint32_t face_id;
    uint32_t rep_he;
    uint32_t cycle_len;
    uint32_t orient;
    uint32_t enclosed_face;
    uint32_t flags;
    uint32_t he_offset;
    uint32_t comp_id;
} BrepDcel2DCycle;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepDcel2DCycle) == 32, "BrepDcel2DCycle must be 32 bytes");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DCycle, orient) == 12, "BrepDcel2DCycle.orient");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DCycle, enclosed_face) == 16,
                         "BrepDcel2DCycle.enclosed_face");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DCycle, comp_id) == 28, "BrepDcel2DCycle.comp_id");

typedef struct {
    uint64_t vert_id;
    uint64_t he_id;
    uint64_t star_first;
    uint64_t star_deg;
    int64_t  tx;
    int64_t  ty;
    int64_t  kappa;
    uint64_t pad;
} BrepDcel2DStarEntry;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepDcel2DStarEntry) == 64,
                         "BrepDcel2DStarEntry must be 64 bytes");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DStarEntry, tx) == 32, "BrepDcel2DStarEntry.tx");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DStarEntry, kappa) == 48, "BrepDcel2DStarEntry.kappa");

typedef struct {
    uint64_t n_verts;
    uint64_t n_he;
    uint64_t n_faces;
    uint64_t n_cycles;
    uint64_t n_components;
    uint64_t pad0;
    uint64_t pad1;
    uint64_t pad2;
} BrepDcel2DEuler;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepDcel2DEuler) == 64, "BrepDcel2DEuler must be 64 bytes");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DEuler, n_components) == 32,
                         "BrepDcel2DEuler.n_components");

typedef struct {
    uint32_t face_id;
    uint32_t in_a;
    uint32_t in_b;
    uint32_t kept;
    uint32_t merged_face_id;
    uint32_t is_unbounded;
    uint32_t surf_id;
    uint32_t orient_bit;
} BrepDcel2DMergeEntry;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepDcel2DMergeEntry) == 32,
                         "BrepDcel2DMergeEntry must be 32 bytes");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepDcel2DMergeEntry, is_unbounded) == 20,
                         "BrepDcel2DMergeEntry.is_unbounded");
#endif /* LEANQBE_BREP_DCEL2D_CERT_TYPES_H */

typedef struct {
    uint32_t surf_id;
    uint32_t kind;
    uint64_t frame_scale;
    int64_t  cx, cy, cz;
    int64_t  ux, uy, uz;
    int64_t  vx, vy, vz;
    int64_t  wx, wy, wz;
    int64_t  r1, r2;
} BrepVkSsiSurf;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiSurf) == 128, "BrepVkSsiSurf must be 128 bytes");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepVkSsiSurf, frame_scale) == 8, "BrepVkSsiSurf.frame_scale");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepVkSsiSurf, r1) == 112, "BrepVkSsiSurf.r1");
BREP_VKSSI_STATIC_ASSERT(offsetof(BrepVkSsiSurf, r2) == 120, "BrepVkSsiSurf.r2");

typedef struct {
    uint64_t curve_class;
    uint64_t deg_u;
    uint64_t deg_v;
    uint64_t flags; /* bit 0 = IS_CURVED (bideg >= 2), bit 1 = NON_CONSTANT (not real-locus non-emptiness) */
} BrepVkSsiProjResult;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiProjResult) == 32,
                         "BrepVkSsiProjResult must be 32 bytes");

typedef struct {
    BrepVkAlgNum   *nums;
    uint64_t        nums_cap;
    BrepVkAlgPoly2 *polys;
    uint64_t        polys_cap;
} BrepVkSsiProjScratch;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiProjScratch) == 32,
                         "BrepVkSsiProjScratch must be 32 bytes");

typedef struct {
    int64_t  u_num;
    uint64_t u_den;
    int64_t  v_num;
    uint64_t v_den;
} BrepVkSsiPt2Rat;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiPt2Rat) == 32, "BrepVkSsiPt2Rat must be 32 bytes");

typedef struct {
    int64_t  f_sgn;
    int64_t  fu_sgn;
    int64_t  fv_sgn;
    int64_t  mono_sgn;
    int64_t  tan_x;    /* exact gcd-reduced +u tangent dx in [1, 2^20] (0 if fv_sgn == 0) */
    int64_t  tan_y;    /* exact gcd-reduced +u tangent dy in [-2^20, 2^20] */
    int64_t  curv_sgn; /* sign-only d^2v/du^2 in {-1, 0, +1} (not full curvature rank) */
    uint64_t flags; /* bit 0 = IS_CURVED (bideg >= 2), bit 1 = NON_CONSTANT (not real-locus non-emptiness) */
} BrepVkSsiJetOut;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiJetOut) == 64, "BrepVkSsiJetOut must be 64 bytes");

typedef struct {
    uint64_t event_idx;
    int64_t  u_num;
    uint64_t u_den;
    uint64_t crit_kind;
} BrepVkSsiCritEvent;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiCritEvent) == 32, "BrepVkSsiCritEvent must be 32 bytes");

typedef struct {
    uint64_t slab_id;
    uint64_t u_lo_idx;
    uint64_t u_hi_idx;
    uint64_t branch_first;
    uint64_t branch_cnt;
    int64_t  lc_v_sgn;
    int64_t  disc_v_sgn;
    uint64_t flags; /* bit 0 = IS_CURVED (bideg >= 2), bit 1 = NON_CONSTANT (not real-locus non-emptiness) */
} BrepVkSsiCritSlab;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiCritSlab) == 64, "BrepVkSsiCritSlab must be 64 bytes");

typedef struct {
    uint64_t curve_id;
    uint64_t slab_id;
    uint64_t branch_rank;
    uint64_t v_lo_id;
    uint64_t v_hi_id;
    int64_t  v_mid_num;
    uint64_t v_mid_den;
    int64_t  df_du;
    int64_t  df_dv;
    int64_t  tan_lo_x;
    int64_t  tan_lo_y;
    int64_t  curv_lo;
    int64_t  tan_hi_x;
    int64_t  tan_hi_y;
    int64_t  curv_hi;
    uint64_t flags; /* bit 0 = IS_CURVED (bideg >= 2), bit 1 = NON_CONSTANT (not real-locus non-emptiness) */
} BrepVkSsiBranchSample;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiBranchSample) == 128,
                         "BrepVkSsiBranchSample must be 128 bytes");

typedef struct {
    uint64_t curve_id;
    uint64_t u_lo_idx;
    uint64_t u_hi_idx;
    uint64_t branch_rank;
    uint64_t v_lo_id;
    uint64_t v_hi_id;
    int64_t  orient;
    int64_t  tan_x;
    int64_t  tan_y;
    int64_t  curv_k;
    int64_t  tan_hi_x;
    int64_t  tan_hi_y;
    int64_t  curv_hi_k;
    int64_t  v_mid_num;
    uint64_t v_mid_den;
    uint64_t flags; /* bit 0 = IS_CURVED (bideg >= 2), bit 1 = NON_CONSTANT (not real-locus non-emptiness) */
} BrepVkSsiArc;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiArc) == 128, "BrepVkSsiArc must be 128 bytes");

typedef struct {
    const BrepVkSsiCritEvent    *events;
    uint64_t                     n_events;
    const BrepVkSsiCritSlab     *slabs;
    uint64_t                     n_slabs;
    const BrepVkSsiBranchSample *samples;
    uint64_t                     n_samples;
    uint64_t                     n_verts;
    uint64_t                     flags;
} BrepVkSsiDecompIn;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiDecompIn) == 64, "BrepVkSsiDecompIn must be 64 bytes");

typedef struct {
    uint64_t vert_id;
    uint64_t u_event_idx;
    int64_t  u_num;
    uint64_t u_den;
    int64_t  v_num;
    uint64_t v_den;
    uint64_t flags; /* bit 0 = IS_CURVED (bideg >= 2), bit 1 = NON_CONSTANT (not real-locus non-emptiness) */
    uint64_t pad;
} BrepVkSsiVert2;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiVert2) == 64, "BrepVkSsiVert2 must be 64 bytes");

typedef struct {
    BrepDcel2DEuler      *eu;
    BrepDcel2DHe         *hes;
    BrepDcel2DCycle      *cycles;
    BrepDcel2DStarEntry  *stars;
    BrepDcel2DMergeEntry *faces;
    uint64_t              he_cap;
    uint64_t              cyc_cap;
    uint64_t              face_cap;
} BrepVkSsiArrangeOut;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiArrangeOut) == 64,
                         "BrepVkSsiArrangeOut must be 64 bytes");

typedef struct {
    uint64_t *vert_deg;
    uint64_t *vert_off;
    uint64_t *he_cyc;
    uint64_t *uf_parent;
    uint64_t *comp_map;
    uint64_t  vert_cap;
    uint64_t  he_cap;
    uint64_t  surf_id;
} BrepVkSsiArrangeScr;
BREP_VKSSI_STATIC_ASSERT(sizeof(BrepVkSsiArrangeScr) == 64,
                         "BrepVkSsiArrangeScr must be 64 bytes");

#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_CURVED_SSI)
#define BREP_VKSSI_DECL
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKSSI_DECL __attribute__((weak))
#else
#define BREP_VKSSI_DECL
#endif

BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_check_surf(const BrepVkSsiSurf *s);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_project_pair_to_chart(
    BrepVkAlgArena *arena, const BrepVkSsiSurf *sa, const BrepVkSsiSurf *sb,
    BrepVkAlgPoly2 *out_poly, BrepVkSsiProjResult *out_info, BrepVkSsiProjScratch *scr);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_eval_poly2_jet(
    BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, const BrepVkSsiPt2Rat *pt,
    BrepVkSsiJetOut *out_jet);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_decompose_monotone_arcs(
    const BrepVkSsiDecompIn *inp, BrepVkSsiArc *out_arcs, uint64_t arcs_cap,
    uint64_t *out_n_arcs);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_angle_lt(
    int64_t tx1, int64_t ty1, int64_t k1, int64_t tx2, int64_t ty2, int64_t k2);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_right_angle_lt(
    int64_t tx1, int64_t ty1, int64_t k1, int64_t tx2, int64_t ty2, int64_t k2);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_dcel_bind_holes(
    const BrepVkSsiArc *arcs, uint64_t n_arcs, uint64_t n_he, uint64_t n_ccw,
    BrepVkSsiArrangeOut *out, BrepVkSsiArrangeScr *scr);
BREP_VKSSI_DECL uint64_t leanqbe_brep_vkssi_arrange_uv_dcel(
    const BrepVkSsiVert2 *verts, uint64_t n_verts, const BrepVkSsiArc *arcs, uint64_t n_arcs,
    BrepVkSsiArrangeOut *out, BrepVkSsiArrangeScr *scr);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_CURVED_SSI_PROTO_H */
