/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Stage V4a `NativeBRepVKernelAnalyticBool`
 * — Dual-Arch Verified Pure-GPR Total 3D Curved Analytic Boolean Engine
 * (`26` verified C0 functions: `18` exported + `8` internal helpers, `<= std3`,
 * `0 sorry`, `0` relocations):
 *   - All 5 analytic surfaces (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`),
 *     exact zero-`sqrt` implicit sign & 128-bit outward world-space gradient
 *   - Bottom-up non-recursive CSG DAG classifier & exact algebraic ray-casting parity
 *   - Stage V3 / Dcel2DCert 2D UV trim arrangement validator
 *   - Fast-Path (transverse) vs Total CAD Escalation (`jet_ord <= 8`, cusp, coincident,
 *     triple-surface vertex) detector & arbitrary-order `K <= 8` contact-jet sorter
 *   - Fast-Path 3-cell complex builder + coincident/internal wall canceller
 *   - Total CAD Escalation 3D Collins CAD Requicha regularizer + `2k`-sheet non-manifold
 *     pinch twin decomposition + `d >= 3` triple-surface vertex-star link-balance verifier
 *   - Persistent `TopoName` lineage emitter (`DIFF`/`WR5` flip parity & unique `(src,face,patch)`)
 *   - Full watertight, twin-involution, no-slit & `WR5` cavity shell validator
 *   - Direct Stage V4b `BrepStepV3Desc` packer & top-level 1-GPR-arg pipeline orchestrator
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_VKAB_X64`: strong externs for all 18 symbols (requires linking
 *     `verified_brep_vkernel_analytic_bool_x64.o` from `EmitVKernelAnalyticBoolAsm.lean`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking the `.o` dispatches live.
 *
 * ============================================================================
 * Caller Preconditions & Buffer/ABI Contracts (Matches `Spec/VKernelAnalyticBool.lean`)
 * ============================================================================
 *
 * General requirements across all 18 exported symbols:
 *   - LP64 natural alignment (`alignof`) for every non-NULL struct/array pointer.
 *   - Strict non-aliasing: every writable output/scratch buffer MUST be pairwise
 *     disjoint from every read-only input struct/array and from every other output buffer.
 *   - Return codes: `BREP_VKAB_OK (1)`, `BREP_VKAB_ERR_DEGENERATE (3)`,
 *     `BREP_VKAB_ERR_CAPACITY (5)`, `BREP_VKAB_ERR_CERT_FAIL (6)`.
 *   - Overflow-safe integer domains:
 *     * coordinates `|x|, |y|, |z| <= 16384` (`BREP_VKAB_COORD_BOUND`),
 *     * orthonormal frame scale `1 <= frame_scale <= 1024`, `U.U=V.V=W.W=s^2`, `det=s^3`,
 *     * ray directions `|dx|, |dy|, |dz| <= 1024`, table counts `<= 16384`.
 *
 * Per-symbol contracts (18 exported symbols):
 *   1. `leanqbe_brep_vkab_check_surf(s)`:
 *      Fail-closed on `s == NULL` (returns `3`). Non-NULL `s` must back a readable
 *      128-byte `BrepVkabSurf`. Returns `1` iff `VkabSurfValid`, else `3`.
 *   2. `leanqbe_brep_vkab_eval_surf_sign(s, px, py, pz, inward)`:
 *      Fail-closed on `s == NULL`, `inward > 1`, out-of-range coords, or invalid `s`
 *      (returns `BREP_VKAB_EVAL_ERR = 2`). Otherwise returns exact sign `{-1, 0, +1}`.
 *      Cone convention: `(cx, cy, cz)` is treated as the cone APEX with `tan(alpha) = r1 / r2`
 *      (`r2^2 * (lx^2 + ly^2) - r1^2 * lz^2 = 0`; contrast `pack_step_v3_desc` below).
 *   3. `leanqbe_brep_vkab_eval_surf_grad(s, px, py, pz, out)`:
 *      Fail-closed on `s == NULL || out == NULL`, invalid `s`, or out-of-range coords
 *      (returns `3`). Non-NULL `out` must back writable 64-byte `BrepVkabGradOut` disjoint
 *      from `*s`. On `1`, writes exact 128-bit outward world gradient + sign + nonzero flag
 *      (using the same cone apex & `tan(alpha) = r1 / r2` convention as `eval_surf_sign`).
 *   4. `leanqbe_brep_vkab_classify_point_csg(solid, pt, scratch, scratch_cap, out_class)`:
 *      Fail-closed on any NULL arg (returns `3`), invalid counts/DAG/coords (returns `3`),
 *      or `solid->n_nodes > scratch_cap` (returns `5`). Non-NULL `scratch` must back at
 *      least `solid->n_nodes` writable `int64_t` words when `n_nodes <= scratch_cap`;
 *      `out_class` backs 1 writable `uint64_t` (`0=OUTSIDE, 1=INSIDE, 2=ON_BOUNDARY`).
 *   5. `leanqbe_brep_vkab_ray_classify_point(surfs, n_surfs, hits, n_hits, ray, out)`:
 *      Fail-closed on NULL `surfs`/`ray`/`out` (or NULL `hits` with `n_hits > 0`), invalid
 *      bounds, non-monotone `t`, off-surface hit, or tangent zero-dot hit (returns `3`).
 *      `out` backs 96 writable bytes (`BrepVkabRayOut`: scratch grad + dot128 + class/cnt).
 *   6. `leanqbe_brep_vkab_check_trim_dcel2d(view)`:
 *      Fail-closed on NULL `view` or NULL backing arrays (returns `6`) or capacity overflow
 *      (returns `5`). Validates Stage V3 / Dcel2DCert twin involution, strictly increasing
 *      canonical-minimum `rep_he` cycle partition (`prev_rep < rep`), and planar
 *      Euler-Poincare `V - E + F = 1 + C` (`1` iff valid).
 *   7. `leanqbe_brep_vkab_detect_escalation(branches, n_branches, verts, n_verts, out_mask)`:
 *      Fail-closed on `out_mask == NULL`, NULL non-empty arrays, or count `> 16384`
 *      (returns `3`). Writes `0` for Fast-Path or nonzero bitmask (`1|2|4|8`) for CAD
 *      Escalation into `*out_mask` and returns `1` (`max_jet_ord >= 2` or
 *      `BREP_VKAB_BR_TANGENT` sets `BREP_VKAB_ESC_HIGHER_JET (1)`).
 *   8. `leanqbe_brep_vkab_jet8_lt(a, b)`:
 *      Requires non-NULL readable 128-byte `BrepAtotalJetSector` pointers `a, b` with
 *      `jet_ord <= 8` and bounded jet terms. Returns `1` iff `a < b` in strict order, else `0`.
 *   9. `leanqbe_brep_vkab_sort_jet8_sectors(secs, n)`:
 *      Fail-closed on `secs == NULL`, `n < 2`, `n > 16384`, invalid jet, or duplicate jet
 *      (returns `6`). In-place insertion sort on `secs[0..n)`; returns `1` iff strictly sorted.
 *  10. `leanqbe_brep_vkab_fast_build_cells_and_walls(inp, out)`:
 *      Fail-closed on NULL `inp`/`out` or NULL sub-pointers (`3`), insufficient output
 *      capacities (`5`), or invalid witness/patch indices (`6`). Classifies 3-cells via CSG
 *      DAG, cancels internal & redundant coincident walls, and emits `BrepQcsgOutFace`s.
 *  11. `leanqbe_brep_vkab_decompose_branch_pinches(cells, n_cells, branches, n_br, secs, out)`:
 *      `out->n_sectors` is a mandatory caller-supplied IN-field specifying the length of
 *      `secs[]` (must satisfy `2 <= out->n_sectors <= len(secs)` and `<= 16384`; `out->n_twins`
 *      is an OUT-field). Fail-closed on NULL args, out-of-range `out->n_sectors`, invalid ring,
 *      or odd surviving parity (`6`), or `tot_twins > out->twins_cap` (`5`). Sorts each
 *      branch's `jet_ord <= 8` ring in-place and emits fixed-point-free manifold twin
 *      involutions for `2k`-sheet pinches.
 *  12. `leanqbe_brep_vkab_cad_escalate_regularize(inp, out)`:
 *      Fail-closed on NULL top-level `inp`/`out`, on-boundary witness point, or CSG eval error
 *      (`3`), capacity overflow (`5`), or NULL sub-pointers (`inp->solid_a`, `inp->solid_b`,
 *      `inp->base`, `inp->witnesses`, `inp->csg_scratch`, `out->cells3`, `out->bnd_faces`, or
 *      NULL `adjs`/`sheets` when `n_adjs > 0`/`n_sheets > 0`), malformed CAD stack, or an open
 *      3D cell passed as `adjs[a].low_cell` (`6`). Classifies open 3-cells, propagates Requicha
 *      closure to lower-dim cells (killing zero-measure tangent/dangling artifacts), and
 *      extracts surviving boundary sheets.
 *  13. `leanqbe_brep_vkab_check_vertex_stars(cells, n_cells, sheets, n_sheets, view)`:
 *      Fail-closed on NULL args or invalid/unbalanced vertex stars (`6`). Verifies `d >= 3`
 *      triple/high-valence vertex-star link-sphere balance (`in_deg == out_deg` per sheet).
 *  14. `leanqbe_brep_vkab_emit_toponames(lin, op, out, cap, out_cnt)`:
 *      Fail-closed on NULL args (`6`), `op > 2` (`6`), `n_entries > cap` (`5`), or duplicate
 *      `(src_solid, src_face, patch_id)` (`6`). Writes `DIFF`/`WR5` parity-flipped names.
 *  15. `leanqbe_brep_vkab_check_shell_loops(hdr, bufs)`:
 *      Fail-closed on NULL args (`6`), capacity mismatch (`5`), or broken solid/shell/face/
 *      loop contiguous partitions, `WR5` cavity orientation, or non-single-cycle loops (`6`).
 *  16. `leanqbe_brep_vkab_check_shell_watertight(hdr, bufs)`:
 *      Calls `check_shell_loops`, validates all `n_surfs` analytic surfaces, verifies exact
 *      degree-2 opposite-sense twin involution on every closed shell, and rejects zero-length
 *      slit `LINE` edges (`v_start == v_end`). Returns `1`, `5`, or `6`.
 *  17. `leanqbe_brep_vkab_pack_step_v3_desc(hdr, bufs, step_bufs, step_flags, out_desc)`:
 *      Fail-closed on NULL args (`6`), `step_flags > 3` (`6`), watertightness failure (`6`),
 *      or target capacity mismatch (`5`). Packs verified `VkAnalyticShell` directly into a
 *      Stage V4b `BrepStepV3Desc` (exact byte-for-byte ABI lock with `leanqbe_brep_stepv3_export`).
 *      Cone convention: copies `(cx, cy, cz) * hdr->coord_scale` to `BrepStepV3Face.frame.orig`,
 *      sets `r_major_s = face->cone_r_orig_s` (base radius at `frame.orig`), and sets
 *      `r_minor_s = face->cone_semi_s` (semi-angle in `rad * scale`). For a truncated frustum
 *      whose STEP origin differs from the apex, `BrepVkabSurf.(cx,cy,cz)` in the packed shell
 *      must be the STEP origin matching `cone_r_orig_s` (whereas `eval_surf_sign` treats
 *      `(cx,cy,cz)` as the cone apex with `tan(alpha) = r1 / r2`).
 *  18. `leanqbe_brep_vkab_run_analytic_bool(ctx)`:
 *      Top-level 1-GPR-arg verified total analytic Boolean orchestrator: dispatches
 *      `detect_escalation` -> Fast-Path (enforcing `fast_in->op == ctx->op`, else `6`) OR
 *      Total CAD Escalation (enforcing `cad_in->op == ctx->op`, else `6`; plus optional pinch
 *      decomposition & vertex-star verification) -> optional `emit_toponames` ->
 *      `pack_step_v3_desc`. Fail-closed on NULL `ctx`, `op > 2` (`3`), or any stage error.
 */
#ifndef LEANQBE_BREP_VKERNEL_ANALYTIC_BOOL_PROTO_H
#define LEANQBE_BREP_VKERNEL_ANALYTIC_BOOL_PROTO_H

#include <stddef.h>
#include <stdint.h>

#include "brep_vkernel_curved_ssi_proto.h"
#include "brep_quadric_csg_prod_proto.h"
#include "brep_analytic_total_proto.h"
#include "brep_step_export_v3_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKAB_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKAB_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Return Codes (Matches `Src/VKernelAnalyticBoolHeader.lean`)
 * ============================================================================ */

#define BREP_VKAB_OK               1ULL
#define BREP_VKAB_ERR_DEGENERATE   3ULL
#define BREP_VKAB_ERR_CAPACITY     5ULL
#define BREP_VKAB_ERR_CERT_FAIL    6ULL

#define BREP_VKAB_OP_UNION         0ULL
#define BREP_VKAB_OP_INTER         1ULL
#define BREP_VKAB_OP_DIFF          2ULL

#define BREP_VKAB_CLASS_OUTSIDE    0ULL
#define BREP_VKAB_CLASS_INSIDE     1ULL
#define BREP_VKAB_CLASS_ON_BND     2ULL

#define BREP_VKAB_COORD_BOUND      16384ULL
#define BREP_VKAB_COORD_SPAN       32768ULL
#define BREP_VKAB_FRAME_SCALE_MAX  1024ULL
#define BREP_VKAB_RAY_DIR_BOUND    1024ULL
#define BREP_VKAB_RAY_DIR_SPAN     2048ULL
#define BREP_VKAB_MAX_COUNT        16384ULL
#define BREP_VKAB_MAX_NODES        256ULL
#define BREP_VKAB_MAX_HITS         256ULL
#define BREP_VKAB_MAX_SCALE_MUL    1000000ULL
#define BREP_VKAB_STEP_CONE_MAX_6  1570796ULL
#define BREP_VKAB_STEP_CONE_MAX_3  1570ULL
#define BREP_VKAB_STEP_MAX_FLAGS   3ULL
#define BREP_VKAB_STEP_DIR_MAX     1073741824LL

#define BREP_VKAB_EVAL_ERR         2LL

#define BREP_VKAB_SURF_PLANE       0u
#define BREP_VKAB_SURF_CYLINDER    1u
#define BREP_VKAB_SURF_CONE        2u
#define BREP_VKAB_SURF_SPHERE      3u
#define BREP_VKAB_SURF_TORUS       4u

#define BREP_VKAB_STEPV3_PLANE     1u
#define BREP_VKAB_STEPV3_CYLINDER  2u
#define BREP_VKAB_STEPV3_SPHERE    3u
#define BREP_VKAB_STEPV3_CONE      4u
#define BREP_VKAB_STEPV3_TORUS     5u

#define BREP_VKAB_CURVE_LINE        1u
#define BREP_VKAB_CURVE_CIRCLE      2u
#define BREP_VKAB_CURVE_ELLIPSE     3u
#define BREP_VKAB_CURVE_BSPLINE     4u
#define BREP_VKAB_CURVE_RAT_BSPLINE 5u

#define BREP_VKAB_CSG_LEAF         0ULL
#define BREP_VKAB_CSG_UNION        1ULL
#define BREP_VKAB_CSG_INTER        2ULL
#define BREP_VKAB_CSG_DIFF         3ULL
#define BREP_VKAB_CSG_COMP         4ULL

#define BREP_VKAB_ESC_HIGHER_JET   1ULL
#define BREP_VKAB_ESC_CUSP         2ULL
#define BREP_VKAB_ESC_COINCIDENT   4ULL
#define BREP_VKAB_ESC_TRIPLE_VERT  8ULL

#define BREP_VKAB_BR_ACTIVE        1ULL
#define BREP_VKAB_BR_TANGENT       2ULL
#define BREP_VKAB_BR_CUSP          4ULL
#define BREP_VKAB_BR_COINCIDENT    8ULL

/* ============================================================================
 * 2. Exact LP64 ABI-Locked Structs (Zero Padding Ambiguity)
 * ============================================================================ */

typedef struct {
    uint64_t lo;
    int64_t  hi;
} BrepVkabI128;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabI128) == 16, "BrepVkabI128 must be 16 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabI128, hi) == 8, "BrepVkabI128.hi");

typedef struct {
    int64_t  x;
    int64_t  y;
    int64_t  z;
    uint64_t pad;
} BrepVkabPt3;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabPt3) == 32, "BrepVkabPt3 must be 32 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabPt3, z) == 16, "BrepVkabPt3.z");

/* Exact byte-for-byte mirror of Stage V3 BrepVkSsiSurf (128 bytes). */
typedef struct {
    uint32_t surf_id;
    uint32_t kind;
    uint64_t frame_scale;
    int64_t  cx, cy, cz;
    int64_t  ux, uy, uz;
    int64_t  vx, vy, vz;
    int64_t  wx, wy, wz;
    int64_t  r1, r2;
} BrepVkabSurf;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabSurf) == 128, "BrepVkabSurf must be 128 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabSurf, frame_scale) == 8, "BrepVkabSurf.frame_scale");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabSurf, wx) == 88, "BrepVkabSurf.wx");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabSurf, r2) == 120, "BrepVkabSurf.r2");

typedef struct {
    BrepVkabI128 gx;
    BrepVkabI128 gy;
    BrepVkabI128 gz;
    int64_t      sign;
    uint64_t     flags;
} BrepVkabGradOut;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabGradOut) == 64, "BrepVkabGradOut must be 64 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabGradOut, sign) == 48, "BrepVkabGradOut.sign");

typedef struct {
    uint64_t op;
    uint64_t left_idx;
    uint64_t right_idx;
    uint64_t has_slab;
    int64_t  z_lo;
    int64_t  z_hi;
    uint64_t pad0;
    uint64_t pad1;
} BrepVkabCsgNode;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabCsgNode) == 64, "BrepVkabCsgNode must be 64 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabCsgNode, z_lo) == 32, "BrepVkabCsgNode.z_lo");

typedef struct {
    const BrepVkabSurf    *surfs;
    uint64_t               n_surfs;
    const BrepVkabCsgNode *nodes;
    uint64_t               n_nodes;
} BrepVkabSolidDesc;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabSolidDesc) == 32, "BrepVkabSolidDesc must be 32 bytes");

typedef struct {
    int64_t  px, py, pz;
    int64_t  dx, dy, dz;
    uint64_t pad0, pad1;
} BrepVkabRayQuery;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabRayQuery) == 64, "BrepVkabRayQuery must be 64 bytes");

typedef struct {
    uint64_t surf_id;
    uint64_t face_id;
    int64_t  t_num;
    uint64_t t_den;
    int64_t  hit_x, hit_y, hit_z; /* unscaled integer hit coords: t_den*(hit - p) == t_num*d */
    uint64_t in_trim;
} BrepVkabRayHit;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabRayHit) == 64, "BrepVkabRayHit must be 64 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabRayHit, in_trim) == 56, "BrepVkabRayHit.in_trim");

/* 96-byte ray classification scratch + output struct (matches ray_classify_point out_buf). */
typedef struct {
    BrepVkabGradOut grad_scratch; /* offset 0..63  */
    BrepVkabI128    dot_scratch;  /* offset 64..79 */
    uint64_t        cls;          /* offset 80: 0=OUTSIDE, 1=INSIDE */
    uint64_t        trim_hits;    /* offset 88: count of transverse hits in trimmed faces */
} BrepVkabRayOut;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabRayOut) == 96, "BrepVkabRayOut must be 96 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabRayOut, cls) == 80, "BrepVkabRayOut.cls");

typedef struct {
    const BrepDcel2DEuler *eu;
    const BrepDcel2DHe    *hes;
    uint64_t               he_cap;
    const BrepDcel2DCycle *cycles;
    uint64_t               cyc_cap;
    uint64_t               pad;
} BrepVkabDcel2DView;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabDcel2DView) == 48, "BrepVkabDcel2DView must be 48 bytes");

typedef struct {
    uint64_t branch_id;
    uint64_t max_jet_ord;
    uint64_t flags;
    uint64_t sector_deg;
} BrepVkabSsiBranchIn;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabSsiBranchIn) == 32, "BrepVkabSsiBranchIn must be 32 bytes");

typedef struct {
    uint64_t vert_id;
    uint64_t surf_valence;
    uint64_t vert_kind;
    uint64_t flags;
} BrepVkabVertIn;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabVertIn) == 32, "BrepVkabVertIn must be 32 bytes");

typedef struct {
    uint64_t    cell_id;
    uint64_t    is_unbounded;
    uint64_t    comp_id;
    BrepVkabPt3 wit;
    uint64_t    pad1;
} BrepVkabCellWitness;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabCellWitness) == 64, "BrepVkabCellWitness must be 64 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabCellWitness, wit) == 24, "BrepVkabCellWitness.wit");

typedef struct {
    uint64_t face_id;
    uint64_t surf_id;
    uint64_t cell_pos;
    uint64_t cell_neg;
    uint64_t orig_shell;
    uint64_t uv_loop_id;
    int64_t  coinc_sense;
    uint64_t coinc_owner;
} BrepVkabPatchIn;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabPatchIn) == 64, "BrepVkabPatchIn must be 64 bytes");

typedef struct {
    const BrepVkabSolidDesc   *solid_a;
    const BrepVkabSolidDesc   *solid_b;
    const BrepVkabCellWitness *witnesses;
    uint64_t                   n_cells;
    const BrepVkabPatchIn     *patches;
    uint64_t                   n_patches;
    int64_t                   *csg_scratch;
    uint64_t                   scratch_cap;
    uint64_t                   op;
    uint64_t                   n_surfs_all;
} BrepVkabFastIn;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabFastIn) == 80, "BrepVkabFastIn must be 80 bytes");

typedef struct {
    BrepQcsgCell      *cells;
    uint64_t           cells_cap;
    BrepQcsgFacePatch *patches_out;
    uint64_t           patches_cap;
    BrepQcsgOutFace   *bnd_faces;
    uint64_t           bnd_cap;
    uint64_t           n_bnd_faces;
    uint64_t           n_cancelled;
} BrepVkabFastOut;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabFastOut) == 64, "BrepVkabFastOut must be 64 bytes");

typedef struct {
    BrepAtotalPinchTwin *twins;
    uint64_t             twins_cap;
    uint64_t             n_twins;   /* OUT: emitted manifold twin count */
    uint64_t             n_sectors; /* IN:  caller-supplied len(secs[]) (2 <= n_sectors <= 16384) */
} BrepVkabPinchOut;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabPinchOut) == 32, "BrepVkabPinchOut must be 32 bytes");

typedef struct {
    const BrepVkabSolidDesc    *solid_a;
    const BrepVkabSolidDesc    *solid_b;
    const BrepAtotalBaseCell2D *base;
    uint64_t                    n_base;
    const BrepVkabCellWitness  *witnesses;
    uint64_t                    n_cells;
    const BrepAtotalCadAdj     *adjs;
    uint64_t                    n_adjs;
    const BrepAtotalSheet      *sheets;
    uint64_t                    n_sheets;
    int64_t                    *csg_scratch;
    uint64_t                    scratch_cap;
    uint64_t                    op;
    uint64_t                    pad;
} BrepVkabCadIn;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabCadIn) == 112, "BrepVkabCadIn must be 112 bytes");

typedef struct {
    BrepAtotalCadCell3 *cells3;
    uint64_t            cells_cap;
    BrepAtotalBndFace  *bnd_faces;
    uint64_t            bnd_cap;
    uint64_t            n_bnd_faces;
    uint64_t            n_killed_low;
} BrepVkabCadOut;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabCadOut) == 48, "BrepVkabCadOut must be 48 bytes");

typedef struct {
    const BrepAtotalVertStar  *verts;
    uint64_t                   n_verts;
    const BrepAtotalVertIncid *incids;
    uint64_t                   n_incids;
    uint64_t                   n_branches;
    uint64_t                   pad;
} BrepVkabStarView;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabStarView) == 48, "BrepVkabStarView must be 48 bytes");

typedef struct {
    uint64_t src_solid;
    uint64_t src_face;
    uint64_t ssi_partner;
    uint64_t branch_id;
    uint64_t patch_id;
    uint64_t orient_bit;
} BrepVkabTopoName;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabTopoName) == 48, "BrepVkabTopoName must be 48 bytes");

typedef struct {
    const BrepVkabTopoName *src_entries;
    const uint64_t         *is_void_arr;
    uint64_t                n_entries;
    uint64_t                pad;
} BrepVkabLineageIn;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabLineageIn) == 32, "BrepVkabLineageIn must be 32 bytes");

/* Direct zero-copy aliases to Stage V4b StepExportV3 structs (byte-for-byte ABI lock!). */
typedef BrepStepV3Vec3   BrepVkabStepVec3;
typedef BrepStepV3Frame  BrepVkabStepFrame;
typedef BrepStepV3Vert   BrepVkabStepVert;
typedef BrepStepV3CtrlPt BrepVkabStepCtrlPt;
typedef BrepStepV3Knot   BrepVkabStepKnot;
typedef BrepStepV3Pt2    BrepVkabStepPt2;
typedef BrepStepV3Pcurve BrepVkabStepPcurve;
typedef BrepStepV3Edge   BrepVkabStepEdge;
typedef BrepStepV3He     BrepVkabStepHe;
typedef BrepStepV3Loop   BrepVkabStepLoop;
typedef BrepStepV3Face   BrepVkabStepFace;
typedef BrepStepV3Shell  BrepVkabStepShell;
typedef BrepStepV3Solid  BrepVkabStepSolid;
typedef BrepStepV3Desc   BrepVkabStepV3Desc;

typedef struct {
    uint64_t face_id;
    uint64_t shell_id;
    uint64_t surf_id;
    uint64_t orient;
    uint64_t loop_start;
    uint64_t loop_cnt;
    uint64_t cone_r_orig_s;
    uint64_t cone_semi_s;
} BrepVkabFace;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabFace) == 64, "BrepVkabFace must be 64 bytes");

typedef struct {
    uint64_t n_verts;
    uint64_t n_surfs;
    uint64_t n_ctrl_pts;
    uint64_t n_knots;
    uint64_t n_pcurve_pts;
    uint64_t n_pcurves;
    uint64_t n_edges;
    uint64_t n_hes;
    uint64_t n_loops;
    uint64_t n_faces;
    uint64_t n_shells;
    uint64_t n_solids;
    uint64_t coord_scale;
    uint64_t flags;
} BrepVkabShellHdr;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabShellHdr) == 112, "BrepVkabShellHdr must be 112 bytes");

typedef struct {
    const BrepVkabStepVert   *verts;
    uint64_t                  verts_cap;
    const BrepVkabSurf       *surfs;
    uint64_t                  surfs_cap;
    const BrepVkabStepCtrlPt *ctrl_pts;
    uint64_t                  ctrl_cap;
    const BrepVkabStepKnot   *knots;
    uint64_t                  knots_cap;
    const BrepVkabStepPt2    *pcurve_pts;
    uint64_t                  pcurve_pt_cap;
    const BrepVkabStepPcurve *pcurves;
    uint64_t                  pcurves_cap;
    const BrepVkabStepEdge   *edges;
    uint64_t                  edges_cap;
    const BrepVkabStepHe     *hes;
    uint64_t                  hes_cap;
    const BrepVkabStepLoop   *loops;
    uint64_t                  loops_cap;
    const BrepVkabFace       *faces;
    uint64_t                  faces_cap;
    const BrepVkabStepShell  *shells;
    uint64_t                  shells_cap;
    const BrepVkabStepSolid  *solids;
    uint64_t                  solids_cap;
} BrepVkabShellBufs;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabShellBufs) == 192, "BrepVkabShellBufs must be 192 bytes");

typedef struct {
    BrepVkabStepVert   *verts;
    uint64_t            verts_cap;
    BrepVkabStepCtrlPt *ctrl_pts;
    uint64_t            ctrl_cap;
    BrepVkabStepKnot   *knots;
    uint64_t            knots_cap;
    BrepVkabStepPt2    *pcurve_pts;
    uint64_t            pcurve_pt_cap;
    BrepVkabStepPcurve *pcurves;
    uint64_t            pcurves_cap;
    BrepVkabStepEdge   *edges;
    uint64_t            edges_cap;
    BrepVkabStepHe     *hes;
    uint64_t            hes_cap;
    BrepVkabStepLoop   *loops;
    uint64_t            loops_cap;
    BrepVkabStepFace   *faces;
    uint64_t            faces_cap;
    BrepVkabStepShell  *shells;
    uint64_t            shells_cap;
    BrepVkabStepSolid  *solids;
    uint64_t            solids_cap;
} BrepVkabStepV3Bufs;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabStepV3Bufs) == 176, "BrepVkabStepV3Bufs must be 176 bytes");

typedef struct {
    uint64_t                   op;
    uint64_t                   step_flags;
    const BrepVkabSsiBranchIn *ssi_branches;
    uint64_t                   n_ssi_branches;
    const BrepVkabVertIn      *ssi_verts;
    uint64_t                   n_ssi_verts;
    const BrepVkabFastIn      *fast_in;
    BrepVkabFastOut           *fast_out;
    const BrepVkabCadIn       *cad_in;
    BrepVkabCadOut            *cad_out;
    const BrepAtotalBranch    *at_branches;
    uint64_t                   n_at_branches;
    BrepAtotalJetSector       *at_sectors;
    BrepVkabPinchOut          *pinch_out;
    const BrepVkabStarView    *star_view;
    const BrepVkabLineageIn   *lineage_in;
    BrepVkabTopoName          *topo_out;
    uint64_t                   topo_cap;
    const BrepVkabShellHdr    *shell_hdr;
    const BrepVkabShellBufs   *shell_bufs;
    BrepVkabStepV3Bufs        *step_bufs;
    BrepVkabStepV3Desc        *step_desc;
    uint64_t                  *out_esc_mask;
    uint64_t                  *out_topo_cnt;
} BrepVkabPipelineCtx;
BREP_VKAB_STATIC_ASSERT(sizeof(BrepVkabPipelineCtx) == 192, "BrepVkabPipelineCtx must be 192 bytes");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabPipelineCtx, step_desc) == 168, "PipelineCtx.step_desc");
BREP_VKAB_STATIC_ASSERT(offsetof(BrepVkabPipelineCtx, out_topo_cnt) == 184, "PipelineCtx.out_topo");

/* ============================================================================
 * 3. Strong/Weak Kernel-Verified x86-64 Symbol Prototypes (18 symbols)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_VKAB_X64)
#define BREP_VKAB_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKAB_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_VKAB_LINK_ATTR)
extern uint64_t leanqbe_brep_vkab_check_surf(
    const BrepVkabSurf *s) BREP_VKAB_LINK_ATTR;
extern int64_t leanqbe_brep_vkab_eval_surf_sign(
    const BrepVkabSurf *s, int64_t px, int64_t py, int64_t pz,
    uint64_t inward) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_eval_surf_grad(
    const BrepVkabSurf *s, int64_t px, int64_t py, int64_t pz,
    BrepVkabGradOut *out) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_classify_point_csg(
    const BrepVkabSolidDesc *solid, const BrepVkabPt3 *pt,
    int64_t *scratch, uint64_t scratch_cap,
    uint64_t *out_class) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_ray_classify_point(
    const BrepVkabSurf *surfs, uint64_t n_surfs,
    const BrepVkabRayHit *hits, uint64_t n_hits,
    const BrepVkabRayQuery *ray,
    BrepVkabRayOut *out) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_check_trim_dcel2d(
    const BrepVkabDcel2DView *view) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_detect_escalation(
    const BrepVkabSsiBranchIn *branches, uint64_t n_branches,
    const BrepVkabVertIn *verts, uint64_t n_verts,
    uint64_t *out_mask) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_jet8_lt(
    const BrepAtotalJetSector *a,
    const BrepAtotalJetSector *b) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_sort_jet8_sectors(
    BrepAtotalJetSector *secs, uint64_t n) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_fast_build_cells_and_walls(
    const BrepVkabFastIn *inp, BrepVkabFastOut *out) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_decompose_branch_pinches(
    const BrepAtotalCadCell3 *cells, uint64_t n_cells,
    const BrepAtotalBranch *branches, uint64_t n_branches,
    BrepAtotalJetSector *secs,
    BrepVkabPinchOut *out) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_cad_escalate_regularize(
    const BrepVkabCadIn *inp, BrepVkabCadOut *out) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_check_vertex_stars(
    const BrepAtotalCadCell3 *cells, uint64_t n_cells,
    const BrepAtotalSheet *sheets, uint64_t n_sheets,
    const BrepVkabStarView *view) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_emit_toponames(
    const BrepVkabLineageIn *lin, uint64_t op,
    BrepVkabTopoName *out, uint64_t cap,
    uint64_t *out_cnt) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_check_shell_loops(
    const BrepVkabShellHdr *hdr,
    const BrepVkabShellBufs *bufs) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_check_shell_watertight(
    const BrepVkabShellHdr *hdr,
    const BrepVkabShellBufs *bufs) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_pack_step_v3_desc(
    const BrepVkabShellHdr *hdr, const BrepVkabShellBufs *bufs,
    BrepVkabStepV3Bufs *step_bufs, uint64_t step_flags,
    BrepVkabStepV3Desc *out_desc) BREP_VKAB_LINK_ATTR;
extern uint64_t leanqbe_brep_vkab_run_analytic_bool(
    const BrepVkabPipelineCtx *ctx) BREP_VKAB_LINK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_ANALYTIC_BOOL_PROTO_H */
