/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Wave G4 `NativeBRepVKernelCad3D`
 * -- Dual-Arch Verified Pure-GPR Constructive 3D Collins CAD Constructor
 * & Verified Host-Glue Replacements (`<= std3`, `0 sorry`, `0` relocations):
 *   - Stage 1 (3D -> 2D -> 1D): exact 128-bit rational comparison, pairwise
 *     z-projection leading coefficients & critical x-events, collection, and
 *     in-place 128-bit exact sort/deduplication (`cmp_mul128`, `check_surf`,
 *     `eval_surf_sign_q`, `classify_csg_q`, `project_z_pair`, `collect_x_events`,
 *     `sort_dedup_events`)
 *   - Stage 2 (1D -> 2D): alternating fiber/interval base cell complex & exact
 *     q=2 interior rational sample constructor (`build_base_2d`)
 *   - Stage 3 (2D -> 3D): cylindrical stack lifting over each 2D base cell,
 *     exact `(sign_A, sign_B)` classification across all 5 analytic surfaces,
 *     and lower-dim closure adjacency & 2D sheet builder (`lift_one_stack`,
 *     `build_adjs_and_sheets`)
 *   - Stage 4: Requicha `cl(int(RawOp))` regularization & oriented 2-chain
 *     boundary extraction, `2k`-sheet non-manifold pinch twin decomposition &
 *     `d >= 3` vertex-star link-sphere balance verification, and 1-GPR-arg
 *     end-to-end constructive pipeline orchestrator (`regularize_and_extract`,
 *     `verify_pinch_and_stars`, `build_and_regularize`)
 *   - Gap-4a verified host-glue replacements: exact closed-form convex
 *     containment `B subset int(A)`, exact `VkPolyShell + Bsp3D -> PbtArena`
 *     promoter, and exact 2D line/arc/circle loop simplicity & hole-nesting
 *     validator (`check_convex_containment`, `promote_poly_to_pbt`,
 *     `check_2d_loop_simple`)
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_VKCAD3D_X64`: strong externs for all 22 symbols
 *     (requires linking `verified_brep_vkernel_cad3d_x64.o` from
 *     `EmitVKernelCad3DAsm.lean`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking the `.o`
 *     dispatches live while remaining NULL when unlinked.
 *
 * ============================================================================
 * Caller Preconditions & Buffer/ABI Contracts (Matches `Spec/VKernelCad3D.lean`)
 * ============================================================================
 *
 * General requirements across all 22 exported symbols:
 *   - LP64 natural alignment (`alignof`) for every non-NULL struct/array pointer.
 *   - Strict non-aliasing: every writable output/scratch buffer MUST be pairwise
 *     disjoint from every read-only input struct/array and from every other
 *     writable output buffer.
 *   - Return codes: `BREP_VKCAD3D_OK (1)`, `BREP_VKCAD3D_ERR_DEGENERATE (3)`,
 *     `BREP_VKCAD3D_ERR_CAPACITY (5)`, `BREP_VKCAD3D_ERR_CERT_FAIL (6)`.
 *   - Exact overflow-safe integer domains:
 *     * coordinates `|x|, |y|, |z| <= 16384` (`BREP_VKCAD3D_COORD_BOUND`),
 *     * rational point denom `1 <= q <= 4` with `|px|, |py|, |pz| <= 16384 * q`
 *       (at most `65536` when `q == 4`; `BREP_VKCAD3D_EVAL_ERR = 2` if exceeded),
 *     * orthonormal frame scale `1 <= frame_scale <= 1024`,
 *     * rational events `1 <= den <= 2^20`, `|num| <= 2^40`,
 *     * table caps matching `BREP_VKCAD3D_MAX_*`.
 *
 * Per-symbol contracts (22 exported symbols):
 *   1. `leanqbe_brep_vkcad3d_cmp_mul128(a, b, c, d)`:
 *      Pure arithmetic; no pointers. Returns exact `sign(a*b - c*d) in {-1,0,+1}`
 *      for arbitrary 64-bit signed integers using 128-bit emulation.
 *   2. `leanqbe_brep_vkcad3d_check_surf(s)`:
 *      Fail-closed on `s == NULL` (`3`). Non-NULL `s` backs readable 128B
 *      `BrepVkabSurf`. Returns `1` iff `VkabSurfValid`, else `3`.
 *   3. `leanqbe_brep_vkcad3d_eval_surf_sign_q(s, px, py, pz, q, inward)`:
 *      Fail-closed on `s == NULL`, `q == 0 || q > 4`, `inward > 1`, invalid `s`,
 *      or `|px|, |py|, |pz| > 16384 * q` (`BREP_VKCAD3D_EVAL_ERR = 2`). Otherwise
 *      returns exact implicit sign `{-1, 0, +1}` at `(px/q, py/q, pz/q)`.
 *      Cone convention: `(cx, cy, cz)` is the apex with `tan(alpha) = r1 / r2`.
 *   4. `leanqbe_brep_vkcad3d_classify_csg_q(solid, pt, scratch, scratch_cap, out_sign)`:
 *      Fail-closed on NULL args (`3`), invalid solid/DAG/coords (`3`), or
 *      `solid->n_nodes > scratch_cap` (`5`). `scratch` backs writable `int64_t`
 *      array of length `scratch_cap`; `out_sign` backs 1 writable `int64_t`
 *      disjoint from all inputs. On `1`, writes exact sign `{-1, 0, +1}`.
 *   5. `leanqbe_brep_vkcad3d_project_z_pair(sa, sb, out_ev, ev_cap, out_info)`:
 *      Fail-closed on NULL args or invalid surfaces (`3`) or insufficient
 *      `ev_cap` (`5`). `out_ev` backs `ev_cap` writable `BrepVkcad3dRatEvent`s,
 *      `out_info` backs 1 writable `BrepVkcad3dProjInfo`, pairwise disjoint.
 *      Emits axis-aligned silhouette/center/radical-plane candidate x-events
 *      (general non-axis-aligned critical x-events are supplemented via
 *      `extra_ev` in `collect_x_events`).
 *   6. `leanqbe_brep_vkcad3d_collect_x_events(sol_a, sol_b, extra_ev, n_extra, out_buf)`:
 *      Fail-closed on NULL args / NULL `out_buf->events` / `out_buf->proj_tmp` /
 *      NULL `extra_ev` when `n_extra > 0` (`3`), capacity overflow (`5`), or
 *      invalid surface/event (`3`). Writes collected x-events and updates
 *      `out_buf->count`.
 *   7. `leanqbe_brep_vkcad3d_sort_dedup_events(buf)`:
 *      Fail-closed on NULL `buf`/`buf->events` (`3`) or invalid count/event (`3`).
 *      In-place exact 128-bit sort & deduplication (merging `src_mask` on ties);
 *      updates `buf->count` to the strictly increasing unique count.
 *   8. `leanqbe_brep_vkcad3d_build_base_2d(fibers, n_fibers, base_out, samp_out, base_cap, n_base_out)`:
 *      Fail-closed on NULL args (`3`), invalid fiber parity / non-increasing
 *      `y_vals` / out-of-range coords (`3`), or capacity overflow (`5`).
 *      Writes exact alternating 2D base cells into `base_out[0..nb)` and exact
 *      q=2 interior sample points into `samp_out[0..nb)`, setting `*n_base_out = nb`.
 *   9. `leanqbe_brep_vkcad3d_lift_one_stack(ctx, base_idx, stack_first)`:
 *      Fail-closed on NULL `ctx` or required sub-pointers (`3`), out-of-range
 *      `base_idx` / non-increasing `z_roots` / CSG error (`3`), `cells_cap` /
 *      `scratch_cap` overflow (`5`), or `BREP_VKCAD3D_ERR_CERT_FAIL (6)` if any
 *      interior open 3D cell midpoint evaluates to `sa == 0 || sb == 0`
 *      (non-isolated root). Unbounded top/bottom sectors default to outside
 *      (`sigma_a = 1, sigma_b = 1, in_a = 0, in_b = 0`). Emits exact `2*m + 1`
 *      alternating 3D CAD cells into `ctx->cells3[stack_first .. stack_first + 2*m]`,
 *      updates `ctx->base[base_idx].{stack_first, stack_len}`, and writes
 *      `ctx->last_stack_len = 2*m + 1`.
 *  10. `leanqbe_brep_vkcad3d_build_adjs_and_sheets(base, n_base, cells, n_cells, out)`:
 *      Fail-closed on NULL args (`6`), malformed base stack partition or invalid
 *      `extra_adjs`/`extra_sheets` (`6`), or `adjs_cap`/`sheets_cap` overflow
 *      (`5`). Emits exact automatic lower-dim adjacencies & separating 2D sheets
 *      followed by validated extras, updating `out->n_adjs` & `out->n_sheets`.
 *  11. `leanqbe_brep_vkcad3d_regularize_and_extract(base, n_base, cells, n_cells, rin, rout)`:
 *      Fail-closed on NULL args (`6`), invalid `rin->op > 2` or malformed CAD
 *      complex (`6`), or `rout->bnd_cap` overflow (`5`). Computes open-cell
 *      `int(RawOp)` membership in `cells[i].keep_3d` and closed `cl(int(RawOp))`
 *      membership in `cells[i].in_closure`, counts killed lower-dim artifacts in
 *      `rout->n_killed_low`, and extracts oriented boundary faces into
 *      `rout->bnd_faces[0..rout->n_bnd)`.
 *  12. `leanqbe_brep_vkcad3d_verify_pinch_and_stars(cells, n_cells, rin, rout)`:
 *      Fail-closed on NULL args (`6`), malformed branch sector rings / odd
 *      surviving parity / unbalanced `d >= 3` vertex stars (`6`), or
 *      `rout->twins_cap` overflow (`5`). Emits exact fixed-point-free manifold
 *      pinch twin involutions into `rout->twins[0..rout->n_twins)`.
 *  13. `leanqbe_brep_vkcad3d_build_and_regularize(ctx)`:
 *      Top-level 1-GPR-arg 3D Collins CAD pipeline orchestrator: validates
 *      `ctx->flags == 1` & `ctx->op <= 2`, optionally runs Stage 1 candidate
 *      x-event generation into `ctx->ev_buf` when `ctx->ev_buf != NULL`, then
 *      validates, lifts, regularizes, and verifies **caller-supplied** 2D fibers
 *      (`ctx->fibers`, NOT `ctx->ev_buf`), 3D z-roots (`lift_ctx->z_stacks`),
 *      and topology tables (`as_out` extras, `reg_in` branches/sectors/verts/
 *      incids), with unbounded top/bottom z-sectors defaulting to outside
 *      (`sa=1, sb=1, in_a=0, in_b=0`).
 *  14. `leanqbe_brep_vkcad3d_check_convex_containment(a, b, eps)`:
 *      Fail-closed on NULL `a`/`b`, invalid bounds/frame, `eps < 0 || eps > 16384`,
 *      or non-convex `a->kind not in {BOX, CYLINDER, SPHERE}` (`3`). Returns `1`
 *      iff exact closed-form `B + eps-margin subset int(A)` holds, else `3`.
 *      Caller preconditions for `Set3` soundness (`vkCad3d_check_convex_containment_sound`):
 *      `haOrtho` (`a->kind == SPHERE` has orthonormal frame `(u, v, w)` scaled by
 *      `frame_scale`, `vkCad3dPrimFrameOrtho a`; note `a->kind == CYLINDER` is
 *      already checked at runtime) and `hbOrtho` (every non-`BOX` `b` in
 *      `{CYLINDER, CONE, SPHERE, TORUS}` has `vkCad3dPrimFrameOrtho b`).
 *  15. `leanqbe_brep_vkcad3d_promote_poly_to_pbt(inp, out)`:
 *      Fail-closed on NULL pointers (`3`), invalid counts/indices or out-of-range
 *      loop walk (`brep_vkcad3d_promote_loop_verts` checks `cur < nh` and
 *      `vi < nv` over `nhe` steps) (`6`), or arena/plane/vert/node/poly capacity
 *      overflow (`5`). Caller preconditions for exact geometric promotion: closed
 *      half-edge loops (`nhe` steps return to `first_he`), valid BSP child
 *      indices (`child_neg, child_pos < n_nodes`), and single primary loop
 *      `first_loop` per face. Promotes `VkPolyShell` + `Bsp3D` into
 *      `BrepPbtArena` & `BrepPbt*` arrays.
 *  16. `leanqbe_brep_vkcad3d_check_2d_loop_simple(loops, n_loops, segs, n_segs, require_pos_area)`:
 *      Fail-closed on NULL pointers, `require_pos_area > 1`, invalid loop
 *      partition, degenerate segment, wrong orientation (`require_pos_area == 1`),
 *      pairwise segment intersection, or hole outside outer loop (`6`). Returns `1` iff simple.
 *  17. `leanqbe_brep_vkcad3d_isqrt64(n)`:
 *      Pure arithmetic; no pointers. Returns exact floor `s = floor(sqrt(n))`
 *      satisfying `s^2 <= n < (s + 1)^2` for all `uint64_t n`.
 *  18. `leanqbe_brep_vkcad3d_floor_div(num, den)`:
 *      Pure arithmetic; no pointers. Returns exact `floor(num / den)` for
 *      `den > 0` and `|num| < 2^62` (`0` when `den == 0`; zero `sdiv` traps).
 *  19. `leanqbe_brep_vkcad3d_sort_dedup_i64(arr, n)`:
 *      In-place exact ascending sort & deduplication of `arr[0..n)` (`n < 2^60`).
 *      Returns unique count `w <= n` and writes strictly increasing unique values
 *      into `arr[0..w)`.
 *  20. `leanqbe_brep_vkcad3d_build_autonomous_fibers(sol_a, sol_b, ev_buf, actx, out_n_fibers)`:
 *      Fail-closed on NULL args/buffers or invalid event/solid bounds (`3`),
 *      **fail-closed (`3`) on unsupported surfaces (tori `kind == 4` or tilted
 *      cones `kind == 2 && (uz != 0 || vz != 0)`)**, or insufficient workspace
 *      capacities (`x_ints_cap`, `fibers_cap`, `y_pool_cap`, `MAX_Y_PER_FIBER`)
 *      (`5`). All writable workspace buffers in `actx` and `out_n_fibers` must
 *      be pairwise disjoint from each other and from read-only inputs. On `1`,
 *      writes strictly increasing integer x-events into `actx->x_ints_buf[0..m)`,
 *      writes `nf = 2*m + 1` alternating 2D fibers into `actx->fibers_buf[0..nf)`
 *      backed by `actx->y_pool[0..actx->y_pool_used)`, and sets `*out_n_fibers = nf`.
 *  21. `leanqbe_brep_vkcad3d_solve_z_stack_autonomous(sol_a, sol_b, samp, z_out, z_cap, out_n_roots)`:
 *      Fail-closed on NULL args or invalid sample `q != 2` / `|sx_q|, |sy_q| > 32768`
 *      (`3`). For `samp->dim2 < 2`, writes `*out_n_roots = 0` and returns `1`.
 *      For `samp->dim2 >= 2`, **fail-closed (`3`) on tori or tilted cones**, or
 *      insufficient `z_cap` / `MAX_ZROOTS` (`5`). On `1`, writes strictly
 *      increasing deduplicated integer z-roots into `z_out[0..w)` and sets
 *      `*out_n_roots = w`.
 *  22. `leanqbe_brep_vkcad3d_build_autonomous(actx)`:
 *      Top-level 1-GPR-arg self-contained autonomous 3D Collins CAD pipeline
 *      orchestrator executing Stages 1–4 directly from `(sol_a, sol_b, op)` with
 *      ZERO caller-supplied fibers or z-root tables. Caller initializes
 *      `actx->pipe_ctx` (`flags == 1`, `op <= 2`, non-NULL sub-contexts and empty
 *      workspace buffers), zeroes `actx->z_stacks_buf[0..z_stacks_cap)` and
 *      `pipe_ctx->reg_in` (with empty optional extra/pinch/star arrays unless
 *      explicitly supplied), and keeps all writable buffers pairwise disjoint.
 *      Fail-closed (`3`) on NULL pointers, invalid solids, tori, or tilted cones;
 *      returns `5` (`BREP_VKCAD3D_ERR_CAPACITY`) on any workspace overflow;
 *      returns `6` (`BREP_VKCAD3D_ERR_CERT_FAIL`) if `flags != 1`, `op > 2`, or a
 *      lifted open cell midpoint hits a surface (`sa == 0 || sb == 0`).
 *      Formal theorem scope: unconditional totality + exact `SetEq3` with
 *      `RegOp(op, sol_a, sol_b)` + 2-chain flux conservation is formally proved
 *      at the machine-code level (`Amd64` + `Arm64`) for all axis-aligned planar
 *      CSG pairs (`VkCad3dAutoPlanarPairValid`); integer-bracket curved quadrics
 *      (spheres, cylinders, vertical cones) are supported by the same verified
 *      pipeline with concrete curved concentric-spheres totality witnesses.
 */
#ifndef LEANQBE_BREP_VKERNEL_CAD3D_PROTO_H
#define LEANQBE_BREP_VKERNEL_CAD3D_PROTO_H

#include <stddef.h>
#include <stdint.h>

#include "brep_analytic_total_proto.h"
#include "brep_vkernel_analytic_bool_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKCAD3D_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKCAD3D_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Return Codes (Matches `Src/VKernelCad3DHeader.lean`)
 * ============================================================================ */

#define BREP_VKCAD3D_OK               1ULL
#define BREP_VKCAD3D_ERR_DEGENERATE   3ULL
#define BREP_VKCAD3D_ERR_CAPACITY     5ULL
#define BREP_VKCAD3D_ERR_CERT_FAIL    6ULL

#define BREP_VKCAD3D_COORD_BOUND      16384ULL
#define BREP_VKCAD3D_COORD_SPAN       32768ULL
#define BREP_VKCAD3D_MAX_Q            4ULL
#define BREP_VKCAD3D_SCALED_BOUND     65536ULL
#define BREP_VKCAD3D_SCALED_SPAN      131072ULL
#define BREP_VKCAD3D_Z_ROOT_BOUND     16383ULL
#define BREP_VKCAD3D_Z_ROOT_SPAN      32766ULL
#define BREP_VKCAD3D_Z_INF            16384LL
#define BREP_VKCAD3D_MAX_DEN          1048576ULL
#define BREP_VKCAD3D_MAX_NUM          1099511627776ULL
#define BREP_VKCAD3D_MAX_SURFS_PROJ   64ULL
#define BREP_VKCAD3D_MAX_EVENTS       2048ULL
#define BREP_VKCAD3D_MAX_FIBERS       2048ULL
#define BREP_VKCAD3D_MAX_Y_PER_FIBER  256ULL
#define BREP_VKCAD3D_MAX_ZROOTS       256ULL
#define BREP_VKCAD3D_MAX_BASE         4096ULL
#define BREP_VKCAD3D_MAX_CELLS        16384ULL
#define BREP_VKCAD3D_MAX_ADJS         16384ULL
#define BREP_VKCAD3D_MAX_SHEETS       16384ULL
#define BREP_VKCAD3D_MAX_BRANCHES     4096ULL
#define BREP_VKCAD3D_MAX_SECTORS      16384ULL
#define BREP_VKCAD3D_MAX_VERTS        4096ULL
#define BREP_VKCAD3D_MAX_INCIDS       16384ULL
#define BREP_VKCAD3D_MAX_POLY         16384ULL
#define BREP_VKCAD3D_MAX_LOOPS2D      256ULL
#define BREP_VKCAD3D_MAX_SEGS2D       4096ULL
#define BREP_VKCAD3D_SLAB_BOUND       1125899906842624ULL
#define BREP_VKCAD3D_SLAB_SPAN        2251799813685248ULL

#define BREP_VKCAD3D_EVAL_ERR         2LL
#define BREP_VKCAD3D_CTX_ACTIVE       1ULL

#define BREP_VKCAD3D_PRIM_BOX         0ULL
#define BREP_VKCAD3D_PRIM_CYLINDER    1ULL
#define BREP_VKCAD3D_PRIM_CONE        2ULL
#define BREP_VKCAD3D_PRIM_SPHERE      3ULL
#define BREP_VKCAD3D_PRIM_TORUS       4ULL

#define BREP_VKCAD3D_SEG_LINE         0ULL
#define BREP_VKCAD3D_SEG_ARC          1ULL
#define BREP_VKCAD3D_SEG_CIRCLE       2ULL

/* ============================================================================
 * 2. Exact LP64 ABI-Locked Structs (Zero Padding Ambiguity)
 * ============================================================================ */

typedef struct {
    int64_t  x_q;
    int64_t  y_q;
    int64_t  z_q;
    uint64_t q;
} BrepVkcad3dRatPt3;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dRatPt3) == 32, "BrepVkcad3dRatPt3 32B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dRatPt3, q) == 24, "BrepVkcad3dRatPt3.q");

typedef struct {
    int64_t  num;
    uint64_t den;
    uint64_t src_mask;
    uint64_t kind;
} BrepVkcad3dRatEvent;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dRatEvent) == 32, "BrepVkcad3dRatEvent 32B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dRatEvent, kind) == 24, "BrepVkcad3dRatEvent.kind");

typedef struct {
    int64_t  a2;
    int64_t  b2;
    uint64_t n_emitted;
    uint64_t has_rad_plane;
    int64_t  rad_num;
    uint64_t rad_den;
} BrepVkcad3dProjInfo;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dProjInfo) == 48, "BrepVkcad3dProjInfo 48B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dProjInfo, rad_den) == 40, "ProjInfo.rad_den");

typedef struct {
    BrepVkcad3dRatEvent *events;
    uint64_t             cap;
    uint64_t             count;
    BrepVkcad3dProjInfo *proj_tmp;
    uint64_t             pad0;
    uint64_t             pad1;
} BrepVkcad3dEventBuf;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dEventBuf) == 48, "BrepVkcad3dEventBuf 48B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dEventBuf, proj_tmp) == 24, "EventBuf.proj_tmp");

typedef struct {
    int64_t        sx_q;
    uint64_t       dim_x;
    const int64_t *y_vals;
    uint64_t       n_y;
} BrepVkcad3dFiber2DIn;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dFiber2DIn) == 32, "BrepVkcad3dFiber2DIn 32B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dFiber2DIn, n_y) == 24, "Fiber2DIn.n_y");

typedef struct {
    int64_t  sx_q;
    int64_t  sy_q;
    uint64_t q;
    uint64_t fiber_idx;
    uint64_t y_pos;
    uint64_t dim2;
} BrepVkcad3dBaseSample2D;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dBaseSample2D) == 48, "BrepVkcad3dBaseSample2D 48B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dBaseSample2D, dim2) == 40, "BaseSample2D.dim2");

typedef struct {
    int64_t  z_val;
    uint64_t surf_id;
} BrepVkcad3dZRoot;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dZRoot) == 16, "BrepVkcad3dZRoot 16B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dZRoot, surf_id) == 8, "ZRoot.surf_id");

typedef struct {
    const BrepVkcad3dZRoot *roots;
    uint64_t                n_roots;
} BrepVkcad3dZStackIn;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dZStackIn) == 16, "BrepVkcad3dZStackIn 16B");

typedef struct {
    const BrepVkabSolidDesc       *solid_a;
    const BrepVkabSolidDesc       *solid_b;
    BrepAtotalBaseCell2D          *base;
    const BrepVkcad3dBaseSample2D *samples;
    uint64_t                       n_base;
    const BrepVkcad3dZStackIn     *z_stacks;
    BrepAtotalCadCell3            *cells3;
    uint64_t                       cells_cap;
    int64_t                       *csg_scratch;
    uint64_t                       scratch_cap;
    BrepVkcad3dRatPt3             *pt_tmp;
    int64_t                       *sgn_tmp;
    uint64_t                       last_stack_len;
    uint64_t                       pad;
} BrepVkcad3dLiftCtx;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dLiftCtx) == 112, "BrepVkcad3dLiftCtx 112B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dLiftCtx, last_stack_len) == 96,
                           "LiftCtx.last_stack_len");

typedef struct {
    BrepAtotalCadAdj       *adjs;
    uint64_t                adjs_cap;
    uint64_t                n_adjs;
    BrepAtotalSheet        *sheets;
    uint64_t                sheets_cap;
    uint64_t                n_sheets;
    const BrepAtotalCadAdj *extra_adjs;
    uint64_t                n_extra_adjs;
    const BrepAtotalSheet  *extra_sheets;
    uint64_t                n_extra_sheets;
    uint64_t                pad0;
    uint64_t                pad1;
} BrepVkcad3dAdjSheetOut;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dAdjSheetOut) == 96, "BrepVkcad3dAdjSheetOut 96B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dAdjSheetOut, n_extra_sheets) == 72,
                           "AdjSheetOut.n_extra_sheets");

typedef struct {
    const BrepAtotalCadAdj    *adjs;
    uint64_t                   n_adjs;
    const BrepAtotalSheet     *sheets;
    uint64_t                   n_sheets;
    const BrepAtotalBranch    *branches;
    uint64_t                   n_branches;
    const BrepAtotalJetSector *sectors;
    uint64_t                   n_sectors;
    const BrepAtotalVertStar  *verts;
    uint64_t                   n_verts;
    const BrepAtotalVertIncid *incids;
    uint64_t                   n_incids;
    uint64_t                   op;
    uint64_t                   pad;
} BrepVkcad3dRegIn;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dRegIn) == 112, "BrepVkcad3dRegIn 112B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dRegIn, op) == 96, "RegIn.op");

typedef struct {
    BrepAtotalBndFace   *bnd_faces;
    uint64_t             bnd_cap;
    uint64_t             n_bnd;
    BrepAtotalPinchTwin *twins;
    uint64_t             twins_cap;
    uint64_t             n_twins;
    uint64_t             n_killed_low;
    uint64_t             pad;
} BrepVkcad3dRegOut;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dRegOut) == 64, "BrepVkcad3dRegOut 64B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dRegOut, n_killed_low) == 48,
                           "RegOut.n_killed_low");

typedef struct {
    const BrepVkcad3dFiber2DIn *fibers;
    uint64_t                    n_fibers;
    BrepVkcad3dLiftCtx         *lift_ctx;
    BrepVkcad3dAdjSheetOut     *as_out;
    BrepVkcad3dRegIn           *reg_in;
    BrepVkcad3dRegOut          *reg_out;
    BrepVkcad3dBaseSample2D    *samples_buf;
    uint64_t                    base_cap;
    uint64_t                    n_base_out;
    uint64_t                    n_cells_out;
    uint64_t                    op;
    BrepVkcad3dEventBuf        *ev_buf;
    const BrepVkcad3dRatEvent  *extra_ev;
    uint64_t                    n_extra_ev;
    uint64_t                    flags;
    uint64_t                    pad;
} BrepVkcad3dPipelineCtx;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPipelineCtx) == 128, "BrepVkcad3dPipelineCtx 128B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dPipelineCtx, flags) == 112, "PipelineCtx.flags");

typedef struct {
    uint64_t kind;
    uint64_t frame_scale;
    int64_t  cx, cy, cz;
    int64_t  ux, uy, uz;
    int64_t  vx, vy, vz;
    int64_t  wx, wy, wz;
    int64_t  r1, r2;
    int64_t  z0, z1;
    int64_t  bmin_x, bmin_y, bmin_z;
    int64_t  bmax_x, bmax_y, bmax_z;
} BrepVkcad3dPrimDesc;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPrimDesc) == 192, "BrepVkcad3dPrimDesc 192B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dPrimDesc, bmax_z) == 184, "PrimDesc.bmax_z");

typedef struct { int64_t x, y, z, w; } BrepVkcad3dPolyVert;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolyVert) == 32, "PolyVert 32B");

typedef struct {
    uint64_t kind;
    int64_t  p0, p1, p2, p3, orient;
    uint64_t tag0, tag1;
} BrepVkcad3dPolySurf;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolySurf) == 64, "PolySurf 64B");

typedef struct {
    uint64_t surf_id, first_loop, n_loops, topo_tag;
} BrepVkcad3dPolyFace;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolyFace) == 32, "PolyFace 32B");

typedef struct {
    uint64_t face_id, first_he, n_hes, is_hole;
} BrepVkcad3dPolyLoop;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolyLoop) == 32, "PolyLoop 32B");

typedef struct {
    uint64_t v0, v1, twin, next, prev, loop_id;
} BrepVkcad3dPolyHe;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolyHe) == 48, "PolyHe 48B");

typedef struct {
    uint64_t n_verts, n_surfs, n_faces, n_loops, n_hes;
    int64_t  scale_den;
    uint64_t n_shells, flags;
} BrepVkcad3dPolyHdr;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolyHdr) == 64, "PolyHdr 64B");

typedef struct {
    const BrepVkcad3dPolyVert *verts; uint64_t verts_cap;
    const BrepVkcad3dPolySurf *surfs; uint64_t surfs_cap;
    const BrepVkcad3dPolyFace *faces; uint64_t faces_cap;
    const BrepVkcad3dPolyLoop *loops; uint64_t loops_cap;
    const BrepVkcad3dPolyHe   *hes;   uint64_t hes_cap;
} BrepVkcad3dPolyBufs;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPolyBufs) == 80, "PolyBufs 80B");

typedef struct {
    int64_t  a, b, c, d;
    uint64_t is_leaf, solid, child_neg, child_pos;
} BrepVkcad3dBspNode;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dBspNode) == 64, "BspNode 64B");

typedef struct { uint64_t off, len, neg, pad; } BrepVkcad3dPbtNum;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtNum) == 32, "PbtNum 32B");

typedef struct {
    uint64_t          *limbs;
    uint64_t           len;
    uint64_t           cap;
    BrepVkcad3dPbtNum *tmp;
} BrepVkcad3dPbtArena;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtArena) == 32, "PbtArena 32B");

typedef struct {
    BrepVkcad3dPbtNum x, y, z, w;
} BrepVkcad3dPbtHomPt;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtHomPt) == 128, "PbtHomPt 128B");

typedef struct {
    BrepVkcad3dPbtNum a, b, c, d;
} BrepVkcad3dPbtPlane;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtPlane) == 128, "PbtPlane 128B");

typedef struct {
    uint64_t is_leaf, solid, plane_id, child_neg, child_pos, pad0, pad1, pad2;
} BrepVkcad3dPbtBspNode;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtBspNode) == 64, "PbtBspNode 64B");

typedef struct {
    uint64_t plane_id, v_start, v_count, src_solid, face_id, flipped, pad0, pad1;
} BrepVkcad3dPbtPoly;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtPoly) == 64, "PbtPoly 64B");

typedef struct {
    BrepVkcad3dPbtArena *arena;
    BrepVkcad3dPbtHomPt *verts;
    uint64_t             v_len;
    uint64_t             v_cap;
    BrepVkcad3dPbtNum   *eval_buf;
    uint64_t             eval_cap;
    BrepVkcad3dPbtPoly  *poly_tmp;
    uint64_t             pad;
} BrepVkcad3dPbtCtx;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPbtCtx) == 64, "PbtCtx 64B");

typedef struct {
    const BrepVkcad3dPolyHdr  *sh_hdr;
    const BrepVkcad3dPolyBufs *sh_bufs;
    const BrepVkcad3dBspNode  *bsp_nodes;
    uint64_t                   n_nodes;
    uint64_t                   solid_id;
    uint64_t                   pad;
} BrepVkcad3dPromoteIn;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPromoteIn) == 48, "PromoteIn 48B");

typedef struct {
    BrepVkcad3dPbtCtx     *ctx;
    BrepVkcad3dPbtPlane   *planes;
    uint64_t               planes_cap;
    uint64_t               n_planes;
    BrepVkcad3dPbtBspNode *pbt_nodes;
    uint64_t               pbt_nodes_cap;
    BrepVkcad3dPbtPoly    *pbt_polys;
    uint64_t               pbt_polys_cap;
    uint64_t               n_polys;
    uint64_t               pad;
} BrepVkcad3dPromoteOut;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dPromoteOut) == 80, "PromoteOut 80B");

typedef struct {
    uint64_t kind;
    uint64_t loop_id;
    int64_t  x0, y0, x1, y1;
    int64_t  cx, cy, r;
    uint64_t ccw;
} BrepVkcad3dSeg2D;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dSeg2D) == 80, "BrepVkcad3dSeg2D 80B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dSeg2D, ccw) == 72, "Seg2D.ccw");

typedef struct {
    uint64_t seg_start;
    uint64_t seg_count;
    uint64_t is_hole;
    uint64_t pad;
} BrepVkcad3dLoop2D;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dLoop2D) == 32, "BrepVkcad3dLoop2D 32B");

typedef struct {
    BrepVkcad3dPipelineCtx *pipe_ctx;
    BrepVkcad3dFiber2DIn   *fibers_buf;
    uint64_t                fibers_cap;
    int64_t                *y_pool;
    uint64_t                y_pool_cap;
    uint64_t                y_pool_used;
    BrepVkcad3dZStackIn    *z_stacks_buf;
    uint64_t                z_stacks_cap;
    BrepVkcad3dZRoot       *z_pool;
    uint64_t                z_pool_cap;
    uint64_t                z_pool_used;
    int64_t                *x_ints_buf;
    uint64_t                x_ints_cap;
    uint64_t                n_x_ints_out;
} BrepVkcad3dAutoCtx;
BREP_VKCAD3D_STATIC_ASSERT(sizeof(BrepVkcad3dAutoCtx) == 112, "BrepVkcad3dAutoCtx 112B");
BREP_VKCAD3D_STATIC_ASSERT(offsetof(BrepVkcad3dAutoCtx, n_x_ints_out) == 104,
                           "AutoCtx.n_x_ints_out");

/* ============================================================================
 * 3. Strong/Weak Kernel-Verified x86-64 Symbol Prototypes (22 symbols)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_VKCAD3D_X64)
#define BREP_VKCAD3D_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKCAD3D_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_VKCAD3D_LINK_ATTR)
extern int64_t leanqbe_brep_vkcad3d_cmp_mul128(
    int64_t a, int64_t b, int64_t c, int64_t d) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_check_surf(
    const BrepVkabSurf *s) BREP_VKCAD3D_LINK_ATTR;
extern int64_t leanqbe_brep_vkcad3d_eval_surf_sign_q(
    const BrepVkabSurf *s, int64_t px, int64_t py, int64_t pz,
    uint64_t q, uint64_t inward) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_classify_csg_q(
    const BrepVkabSolidDesc *solid, const BrepVkcad3dRatPt3 *pt,
    int64_t *scratch, uint64_t scratch_cap,
    int64_t *out_sign) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_project_z_pair(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    BrepVkcad3dRatEvent *out_ev, uint64_t ev_cap,
    BrepVkcad3dProjInfo *out_info) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_collect_x_events(
    const BrepVkabSolidDesc *sol_a, const BrepVkabSolidDesc *sol_b,
    const BrepVkcad3dRatEvent *extra_ev, uint64_t n_extra,
    BrepVkcad3dEventBuf *out_buf) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_sort_dedup_events(
    BrepVkcad3dEventBuf *buf) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_build_base_2d(
    const BrepVkcad3dFiber2DIn *fibers, uint64_t n_fibers,
    BrepAtotalBaseCell2D *base_out,
    BrepVkcad3dBaseSample2D *samp_out,
    uint64_t base_cap, uint64_t *n_base_out) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_lift_one_stack(
    BrepVkcad3dLiftCtx *ctx, uint64_t base_idx,
    uint64_t stack_first) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_build_adjs_and_sheets(
    const BrepAtotalBaseCell2D *base, uint64_t n_base,
    const BrepAtotalCadCell3 *cells, uint64_t n_cells,
    BrepVkcad3dAdjSheetOut *out) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_regularize_and_extract(
    const BrepAtotalBaseCell2D *base, uint64_t n_base,
    BrepAtotalCadCell3 *cells, uint64_t n_cells,
    const BrepVkcad3dRegIn *rin,
    BrepVkcad3dRegOut *rout) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_verify_pinch_and_stars(
    const BrepAtotalCadCell3 *cells, uint64_t n_cells,
    const BrepVkcad3dRegIn *rin,
    BrepVkcad3dRegOut *rout) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_build_and_regularize(
    BrepVkcad3dPipelineCtx *ctx) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_check_convex_containment(
    const BrepVkcad3dPrimDesc *a, const BrepVkcad3dPrimDesc *b,
    int64_t eps) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_promote_poly_to_pbt(
    const BrepVkcad3dPromoteIn *inp,
    BrepVkcad3dPromoteOut *out) BREP_VKCAD3D_LINK_ATTR;
extern uint64_t leanqbe_brep_vkcad3d_check_2d_loop_simple(
    const BrepVkcad3dLoop2D *loops, uint64_t n_loops,
    const BrepVkcad3dSeg2D *segs, uint64_t n_segs,
    uint64_t require_pos_area) BREP_VKCAD3D_LINK_ATTR;
/* 17. Exact floor integer square root: s^2 <= n < (s + 1)^2 for all u64 n. */
extern uint64_t leanqbe_brep_vkcad3d_isqrt64(
    uint64_t n) BREP_VKCAD3D_LINK_ATTR;
/* 18. Exact floor division floor(num / den) for den > 0, |num| < 2^62 (0 if den == 0). */
extern int64_t leanqbe_brep_vkcad3d_floor_div(
    int64_t num, uint64_t den) BREP_VKCAD3D_LINK_ATTR;
/* 19. In-place ascending sort & deduplication of arr[0..n) -> unique count w <= n. */
extern uint64_t leanqbe_brep_vkcad3d_sort_dedup_i64(
    int64_t *arr, uint64_t n) BREP_VKCAD3D_LINK_ATTR;
/* 20. Autonomous Stage-2 1D x-grid & 2D y-fiber builder (fail-closed on tori/tilted cones). */
extern uint64_t leanqbe_brep_vkcad3d_build_autonomous_fibers(
    const BrepVkabSolidDesc *sol_a, const BrepVkabSolidDesc *sol_b,
    const BrepVkcad3dEventBuf *ev_buf, BrepVkcad3dAutoCtx *actx,
    uint64_t *out_n_fibers) BREP_VKCAD3D_LINK_ATTR;
/* 21. Autonomous Stage-3 per-cell z-root solver (fail-closed on tori/tilted cones for dim2>=2). */
extern uint64_t leanqbe_brep_vkcad3d_solve_z_stack_autonomous(
    const BrepVkabSolidDesc *sol_a, const BrepVkabSolidDesc *sol_b,
    const BrepVkcad3dBaseSample2D *samp, BrepVkcad3dZRoot *z_out,
    uint64_t z_cap, uint64_t *out_n_roots) BREP_VKCAD3D_LINK_ATTR;
/* 22. Top-level 1-arg self-contained autonomous 3D Collins CAD pipeline (Stages 1-4). */
extern uint64_t leanqbe_brep_vkcad3d_build_autonomous(
    BrepVkcad3dAutoCtx *actx) BREP_VKCAD3D_LINK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_CAD3D_PROTO_H */
