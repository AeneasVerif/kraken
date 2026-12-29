/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Stage V4b `NativeBRepStepExportV3`
 * — Dual-Arch Verified Pure-GPR Canonical AP214 Ed.3 / AP242 STEP Exporter v3
 * (`33` verified functions, `15` exported symbols, `<= std3`, `0 sorry`, `0` relocations):
 *   - All 5 analytic surfaces (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`,
 *     `CONICAL_SURFACE`, `TOROIDAL_SURFACE`)
 *   - All 5 edge curve kinds (`LINE`, `CIRCLE`, `ELLIPSE`, degree-1..3 `B_SPLINE_CURVE_WITH_KNOTS`,
 *     strictly ASCII-sorted `RATIONAL_B_SPLINE_CURVE` complex entity) + optional 2D `PCURVE` +
 *     `SURFACE_CURVE`
 *   - Multi-solid `ADVANCED_BREP_SHAPE_REPRESENTATION` & hollow cavities via `BREP_WITH_VOIDS` +
 *     AIC 514 `WR5` (`ORIENTED_CLOSED_SHELL('',*,#c,.F.)`)
 *   - Upfront watertightness & geometry validation (`BREP_STEPV3_OK=1`,
 *     `BREP_STEPV3_ERR_CAPACITY=5`, `BREP_STEPV3_ERR_CERT=6`)
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_STEP_V3_X64`: strong externs for all 15 symbols
 *     (requires linking `verified_brep_step_export_v3_x64.o` from `EmitStepExportV3Asm.lean`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking the `.o` dispatches live.
 *
 * ============================================================================
 * Caller Preconditions & Buffer/ABI Contracts (Matches `Spec/StepExportV3.lean`)
 * ============================================================================
 *
 * A. Top-Level `leanqbe_brep_stepv3_export(desc, buf, cap, out_len)`:
 *   - Alignment & separation: all non-NULL pointers (`desc`, all backing arrays
 *     in `desc`, `buf`, `out_len`) must satisfy natural LP64 alignment (`alignof`)
 *     and MUST NOT alias each other (`buf[0..cap)`, `*out_len`, `*desc`, and all
 *     backing arrays must be pairwise disjoint in memory).
 *   - NULL guards (fail-closed):
 *     * `out_len == NULL` -> returns `BREP_STEPV3_ERR_CERT (6)`; memory untouched.
 *     * `out_len != NULL` and (`desc == NULL` or `buf == NULL`) -> writes
 *       `*out_len = 0` and returns `BREP_STEPV3_ERR_CERT (6)`; `buf` untouched.
 *     * When all three are non-NULL, `desc` must point to a readable `BrepStepV3Desc`
 *       whose non-NULL array pointers back at least their declared `n_*` elements,
 *       and `buf` must back at least `cap` writable bytes.
 *   - Return-code & buffer semantics:
 *     * `BREP_STEPV3_OK (1)`: scene passed full validation (`StepV3SceneValid`),
 *       `cap <= BREP_STEPV3_MAX_CAP`, `*out_len <= cap` holds the exact emitted byte
 *       count, `buf[0..*out_len)` contains the canonical STEP stream and is **NOT
 *       NUL-terminated**, and `buf[*out_len..cap)` is untouched.
 *     * `BREP_STEPV3_ERR_CAPACITY (5)`: either `cap > BREP_STEPV3_MAX_CAP` or the
 *       validated output exceeds `cap`; `*out_len = 0` is written. `buf[0..cap)`
 *       may contain partial writes from emission before overflow (no out-of-bounds
 *       writes beyond `buf[0..cap)`).
 *     * `BREP_STEPV3_ERR_CERT (6)`: scene failed upfront validation or a required /
 *       non-empty array pointer in `desc` was NULL; `*out_len = 0` is written and
 *       `buf[0..cap)` is untouched.
 *
 * B. Direct-Helper Safety Contracts (14 Low-Level Exported Symbols):
 *   Unlike `leanqbe_brep_stepv3_export`, the 14 low-level helpers assume their
 *   separation-logic preconditions directly (no redundant top-level NULL checks):
 *   1. `leanqbe_brep_stepv3_check_ax2(fr)`:
 *      Requires non-NULL, naturally aligned `fr` (`BrepStepV3Frame`). Returns `1`
 *      iff `|ax_i|, |ref_dir_i| <= BREP_STEPV3_DIR_MAX` (`2^30`) and
 *      `ax x ref_dir != 0`, else `0`.
 *   2. `leanqbe_brep_stepv3_validate_counts_verts(desc)`:
 *      Requires non-NULL, naturally aligned `desc` (`StepV3SceneAt`: every non-NULL
 *      backing array pointer must cover its declared `n_*` elements; NULL array
 *      pointers are checked fail-closed). Returns `1` iff counts/flags are in range,
 *      required/non-empty pointers are non-NULL, and `verts[i].geom_vert_id == i`;
 *      else `6`.
 *   3. `leanqbe_brep_stepv3_validate_bspline(desc, is_pcurve, idx)`:
 *      Requires `StepV3CountsValid`, live `desc` (all required/non-empty array
 *      pointers non-NULL, as established by `validate_counts_verts`), and
 *      `idx < desc->n_edges` when `is_pcurve == 0` or `idx < desc->n_pcurves` when
 *      `is_pcurve != 0`. Returns `1` or `6`.
 *   4–8. Pipeline validators `validate_edges_pcurves`, `validate_faces`,
 *      `validate_shells_solids`, `validate_loops`, `validate_twins`:
 *      MUST be invoked in exact pipeline order after every preceding stage returns
 *      `BREP_STEPV3_OK (1)` on the same live `desc`:
 *        `validate_counts_verts` -> `validate_edges_pcurves` -> `validate_faces` ->
 *        `validate_shells_solids` -> `validate_loops` -> `validate_twins`.
 *      In particular, `validate_loops` relies on `validate_faces` (and
 *      `validate_shells_solids`), and `validate_twins` relies on
 *      `validate_edges_pcurves` and `validate_loops`. Calling out of order violates
 *      their WP preconditions and can read out of bounds.
 *   9. `leanqbe_brep_stepv3_emit_header(buf, cap, pos, is_ap242)`:
 *      Requires non-NULL writable `buf[0..cap)`, `cap <= BREP_STEPV3_MAX_CAP`, and
 *      valid `pos` (`pos <= cap` or sticky sentinel `pos == BREP_STEPV3_OVF`).
 *      Returns updated `pos'` (`<= cap` or `BREP_STEPV3_OVF`).
 *  10–14. Section emitters `emit_verts_pts`, `emit_pcurves`, `emit_edges_hes_loops`,
 *      `emit_faces_shells`, `emit_solids_absr` (all `(desc, buf, cap, pos)`):
 *      Require full `StepV3SceneValid` (entire validation pipeline `validate_counts_verts`
 *      through `validate_twins` succeeded), live `desc` and backing arrays, non-NULL
 *      writable `buf[0..cap)`, `cap <= BREP_STEPV3_MAX_CAP`, valid `pos` (`<= cap`
 *      or `BREP_STEPV3_OVF`), and strict non-aliasing between `buf[0..cap)` and
 *      `desc`/all backing arrays. Each returns updated `pos'` (`<= cap` or sticky
 *      `BREP_STEPV3_OVF`).
 *
 * C. Struct Invariants & Per-Kind Parameter Mapping (`StepV3SceneValid`):
 *   - Flags & table counts: `flags <= BREP_STEPV3_MAX_FLAGS (3)`; core tables
 *     (`verts`, `edges`, `hes`, `loops`, `faces`, `shells`, `solids`) require
 *     `1 <= n_* <= BREP_STEPV3_MAX_COUNT`, non-NULL pointers, and
 *     `n_hes == 2 * n_edges`. Optional tables (`ctrl_pts`, `knots`, `pcurve_pts`,
 *     `pcurves`) require `0 <= n_* <= BREP_STEPV3_MAX_COUNT` and their pointers in
 *     `BrepStepV3Desc` may be `NULL` iff their corresponding count is `0`.
 *   - Sequential canonical IDs: `verts[i].geom_vert_id == i`,
 *     `edges[e].geom_edge_id == e`, `faces[f].face_id == f`,
 *     `shells[sh].shell_id == sh`, `solids[sol].solid_id == sol`.
 *   - Exact contiguous partition slices (no gaps/overlaps, exact sum equality):
 *     * `solids -> shells`: `shell_cnt >= 1`, contiguous from `0` to `n_shells`;
 *       for each solid `sol` with `ss = shell_start`, `sc = shell_cnt`:
 *       `shells[ss].solid_id == sol && shells[ss].is_void == 0` (outer shell) and
 *       `shells[ss + k].solid_id == sol && shells[ss + k].is_void == 1` for
 *       `1 <= k < sc` (void cavities -> `BREP_WITH_VOIDS` + AIC 514 `WR5` `.F.`).
 *     * `shells -> faces`: `face_cnt >= 1`, contiguous `0..n_faces`,
 *       `faces[face_start + k].shell_id == sh`, `is_void in {0, 1}`.
 *     * `faces -> loops`: `loop_cnt >= 1`, contiguous `0..n_loops`,
 *       `loops[loop_start + k].face_id == f`, `orient in {0, 1}`, `is_outer in {0, 1}`
 *       with at most one `is_outer == 1` (`FACE_OUTER_BOUND`) per face.
 *     * `loops -> hes`: `he_cnt >= 1`, contiguous `0..n_hes`, single closed
 *       `next`/`prev` cycle with matching `loop_id`, `shell_id == faces[face_id].shell_id`,
 *       and exact `VERTEX_POINT` closure (`end_vert(h) == start_vert(next(h))`).
 *     * Twin involution & degree-2 edge pairing: `sense in {0, 1}` (`1=.T., 0=.F.`),
 *       `twin != h`, `hes[twin].twin == h`, `hes[twin].sense == 1 - sense`, matching
 *       `geom_edge_id` & `shell_id`, and exact bijection with `edges[e].{he_pos, he_neg}`
 *       (`he_pos != he_neg`, `hes[he_pos].sense == 1`, `hes[he_neg].sense == 0`, same
 *       `shell_id`).
 *   - Edge curve parameters (`BrepStepV3Edge`; `v_start, v_end < n_verts`; `pc_cnt <= 2`,
 *     `pc_start + pc_cnt <= n_pcurves` if `pc_cnt > 0`):
 *     * `CURVE_LINE (1)`: `v_start != v_end`, nonzero `frame.ax`, `param0_s > 0`
 *       (vector magnitude); ignores `frame.orig`, `frame.ref_dir`, and `param1_s`
 *       (anchors `LINE` at `verts[v_start].pt`).
 *     * `CURVE_CIRCLE (2)`: valid `frame` (`check_ax2 == 1`), `param0_s > 0` (radius);
 *       ignores `param1_s`.
 *     * `CURVE_ELLIPSE (3)`: valid `frame` (`check_ax2 == 1`),
 *       `param0_s >= param1_s > 0` (`param0_s` = semi-major `a`, `param1_s` = semi-minor `b`).
 *     * `CURVE_BSPLINE (4)` / `CURVE_RAT_BSPLINE (5)`: `1 <= bs_deg <= 3`,
 *       `bs_ctrl_cnt >= bs_deg + 1`, `bs_ctrl_st + bs_ctrl_cnt <= n_ctrl_pts`,
 *       `bs_knot_cnt >= 2`, `bs_knot_st + bs_knot_cnt <= n_knots`, strictly increasing
 *       `knots[j].u_s`, endpoint `1 <= mult <= bs_deg + 1`, interior `1 <= mult <= bs_deg`,
 *       `sum(mult) == bs_ctrl_cnt + bs_deg + 1`; `CURVE_RAT_BSPLINE` also requires
 *       `ctrl_pts[bs_ctrl_st + k].w_s > 0` for all `k < bs_ctrl_cnt` (ignores `frame`,
 *       `param0_s`, `param1_s`).
 *     * `BrepStepV3Pcurve`: `face_id < n_faces` and non-rational B-spline parameter
 *       validity over `pcurve_pts[pt_start..pt_start+pt_cnt)` and `knots`.
 *   - Face surface parameters (`BrepStepV3Face`; all 5 kinds require `check_ax2(&frame) == 1`):
 *     * `SURF_PLANE (1)`: uses `frame` only (`r_major_s`, `r_minor_s` ignored).
 *     * `SURF_CYLINDER (2)` / `SURF_SPHERE (3)`: `r_major_s > 0` (radius); `r_minor_s` ignored.
 *     * `SURF_CONE (4)`: `r_major_s >= 0` (base radius at `frame.orig`) and `r_minor_s`
 *       (semi-angle in scaled radians, `0 < r_minor_s <= BREP_STEPV3_CONE_MAX_6` for
 *       `scale6` or `<= BREP_STEPV3_CONE_MAX_3` for `scale3`, guaranteeing `0 < alpha < pi/2`).
 *     * `SURF_TORUS (5)`: non-spindle `r_major_s > r_minor_s > 0`
 *       (`r_major_s` = major radius `R`, `r_minor_s` = minor radius `r`).
 */
#ifndef LEANQBE_BREP_STEP_EXPORT_V3_PROTO_H
#define LEANQBE_BREP_STEP_EXPORT_V3_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_STEPV3_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_STEPV3_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Return Codes (Matches `Src/StepExportV3.lean`)
 * ============================================================================ */
#define BREP_STEPV3_OK           1ULL
#define BREP_STEPV3_ERR_CAPACITY 5ULL
#define BREP_STEPV3_ERR_CERT     6ULL

#define BREP_STEPV3_OVF          0xFFFFFFFFFFFFFFFFULL
#define BREP_STEPV3_MAX_COUNT    0x03FFFFFFULL
#define BREP_STEPV3_MAX_CAP      0x0FFFFFFFFFFFFFFFULL
#define BREP_STEPV3_DIR_MAX      1073741824LL
#define BREP_STEPV3_CONE_MAX_6   1570796ULL
#define BREP_STEPV3_CONE_MAX_3   1570ULL
#define BREP_STEPV3_MAX_FLAGS    3ULL

/* Flags bits: bit 0 = AP242 (0=AP214 Ed.3), bit 1 = scale_pow10=3 (0=scale_pow10=6). */
#define BREP_STEPV3_FLAG_AP214   0ULL
#define BREP_STEPV3_FLAG_AP242   1ULL
#define BREP_STEPV3_FLAG_SCALE6  0ULL
#define BREP_STEPV3_FLAG_SCALE3  2ULL

/* Analytic surface kinds (all 5 elementary ISO 10303-42 surfaces). */
#define BREP_STEPV3_SURF_PLANE    1u
#define BREP_STEPV3_SURF_CYLINDER 2u
#define BREP_STEPV3_SURF_SPHERE   3u
#define BREP_STEPV3_SURF_CONE     4u
#define BREP_STEPV3_SURF_TORUS    5u

/* Edge curve kinds. */
#define BREP_STEPV3_CURVE_LINE        1u
#define BREP_STEPV3_CURVE_CIRCLE      2u
#define BREP_STEPV3_CURVE_ELLIPSE     3u
#define BREP_STEPV3_CURVE_BSPLINE     4u
#define BREP_STEPV3_CURVE_RAT_BSPLINE 5u

/* ============================================================================
 * 2. LP64 ABI-Locked Structs (100% `_Static_assert`-Verified Byte Layout)
 * ============================================================================ */

typedef struct {
    int64_t x_s; /* offset 0  */
    int64_t y_s; /* offset 8  */
    int64_t z_s; /* offset 16 */
} BrepStepV3Vec3;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Vec3) == 24, "BrepStepV3Vec3 must be 24 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Vec3, y_s) == 8, "BrepStepV3Vec3.y_s");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Vec3, z_s) == 16, "BrepStepV3Vec3.z_s");

typedef struct {
    BrepStepV3Vec3 orig;    /* offset 0  */
    BrepStepV3Vec3 ax;      /* offset 24 */
    BrepStepV3Vec3 ref_dir; /* offset 48 */
} BrepStepV3Frame;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Frame) == 72, "BrepStepV3Frame must be 72 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Frame, ax) == 24, "BrepStepV3Frame.ax");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Frame, ref_dir) == 48, "BrepStepV3Frame.ref_dir");

typedef struct {
    uint64_t       geom_vert_id; /* offset 0  */
    BrepStepV3Vec3 pt;           /* offset 8  */
} BrepStepV3Vert;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Vert) == 32, "BrepStepV3Vert must be 32 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Vert, pt) == 8, "BrepStepV3Vert.pt");

typedef struct {
    BrepStepV3Vec3 pt;  /* offset 0  */
    uint64_t       w_s; /* offset 24 */
} BrepStepV3CtrlPt;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3CtrlPt) == 32, "BrepStepV3CtrlPt must be 32 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3CtrlPt, w_s) == 24, "BrepStepV3CtrlPt.w_s");

typedef struct {
    int64_t  u_s;  /* offset 0 */
    uint64_t mult; /* offset 8 */
} BrepStepV3Knot;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Knot) == 16, "BrepStepV3Knot must be 16 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Knot, mult) == 8, "BrepStepV3Knot.mult");

typedef struct {
    int64_t u_s; /* offset 0 */
    int64_t v_s; /* offset 8 */
} BrepStepV3Pt2;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Pt2) == 16, "BrepStepV3Pt2 must be 16 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Pt2, v_s) == 8, "BrepStepV3Pt2.v_s");

typedef struct {
    uint32_t face_id;    /* offset 0  */
    uint32_t deg;        /* offset 4  */
    uint32_t pt_start;   /* offset 8  */
    uint32_t pt_cnt;     /* offset 12 */
    uint32_t knot_start; /* offset 16 */
    uint32_t knot_cnt;   /* offset 20 */
    uint64_t pad;        /* offset 24 */
} BrepStepV3Pcurve;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Pcurve) == 32, "BrepStepV3Pcurve must be 32 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Pcurve, knot_start) == 16,
                          "BrepStepV3Pcurve.knot_start");

typedef struct {
    uint32_t        geom_edge_id; /* offset 0   */
    uint32_t        curve_kind;   /* offset 4   */
    uint32_t        v_start;      /* offset 8   */
    uint32_t        v_end;        /* offset 12  */
    uint32_t        he_pos;       /* offset 16  */
    uint32_t        he_neg;       /* offset 20  */
    uint32_t        bs_deg;       /* offset 24  */
    uint32_t        bs_ctrl_st;   /* offset 28  */
    uint32_t        bs_ctrl_cnt;  /* offset 32  */
    uint32_t        bs_knot_st;   /* offset 36  */
    uint32_t        bs_knot_cnt;  /* offset 40  */
    uint32_t        pc_start;     /* offset 44  */
    uint32_t        pc_cnt;       /* offset 48  */
    uint32_t        pad0;         /* offset 52  */
    BrepStepV3Frame frame;        /* offset 56  */
    uint64_t        param0_s;     /* offset 128 */
    uint64_t        param1_s;     /* offset 136 */
} BrepStepV3Edge;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Edge) == 144, "BrepStepV3Edge must be 144 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Edge, frame) == 56, "BrepStepV3Edge.frame");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Edge, param0_s) == 128, "BrepStepV3Edge.param0_s");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Edge, param1_s) == 136, "BrepStepV3Edge.param1_s");

typedef struct {
    uint32_t geom_edge_id; /* offset 0  */
    uint32_t sense;        /* offset 4  */
    uint32_t loop_id;      /* offset 8  */
    uint32_t twin;         /* offset 12 */
    uint32_t next;         /* offset 16 */
    uint32_t prev;         /* offset 20 */
    uint32_t shell_id;     /* offset 24 */
    uint32_t pad;          /* offset 28 */
} BrepStepV3He;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3He) == 32, "BrepStepV3He must be 32 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3He, twin) == 12, "BrepStepV3He.twin");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3He, shell_id) == 24, "BrepStepV3He.shell_id");

typedef struct {
    uint32_t he_start; /* offset 0  */
    uint32_t he_cnt;   /* offset 4  */
    uint32_t is_outer; /* offset 8  */
    uint32_t face_id;  /* offset 12 */
} BrepStepV3Loop;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Loop) == 16, "BrepStepV3Loop must be 16 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Loop, face_id) == 12, "BrepStepV3Loop.face_id");

typedef struct {
    uint32_t        face_id;    /* offset 0   */
    uint32_t        shell_id;   /* offset 4   */
    uint32_t        surf_kind;  /* offset 8   */
    uint32_t        orient;     /* offset 12  */
    uint32_t        loop_start; /* offset 16  */
    uint32_t        loop_cnt;   /* offset 20  */
    BrepStepV3Frame frame;      /* offset 24  */
    uint64_t        r_major_s;  /* offset 96  */
    uint64_t        r_minor_s;  /* offset 104 */
    uint64_t        pad0;       /* offset 112 */
    uint64_t        pad1;       /* offset 120 */
} BrepStepV3Face;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Face) == 128, "BrepStepV3Face must be 128 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Face, frame) == 24, "BrepStepV3Face.frame");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Face, r_major_s) == 96, "BrepStepV3Face.r_major_s");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Face, r_minor_s) == 104, "BrepStepV3Face.r_minor_s");

typedef struct {
    uint32_t shell_id;   /* offset 0  */
    uint32_t solid_id;   /* offset 4  */
    uint32_t is_void;    /* offset 8  */
    uint32_t face_start; /* offset 12 */
    uint32_t face_cnt;   /* offset 16 */
    uint32_t pad0;       /* offset 20 */
    uint64_t pad1;       /* offset 24 */
} BrepStepV3Shell;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Shell) == 32, "BrepStepV3Shell must be 32 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Shell, face_start) == 12,
                          "BrepStepV3Shell.face_start");

typedef struct {
    uint32_t solid_id;    /* offset 0  */
    uint32_t shell_start; /* offset 4  */
    uint32_t shell_cnt;   /* offset 8  */
    uint32_t pad;         /* offset 12 */
} BrepStepV3Solid;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Solid) == 16, "BrepStepV3Solid must be 16 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Solid, shell_cnt) == 8, "BrepStepV3Solid.shell_cnt");

typedef struct {
    const BrepStepV3Vert   *verts;        /* offset 0   */
    uint64_t                n_verts;      /* offset 8   */
    const BrepStepV3CtrlPt *ctrl_pts;     /* offset 16  */
    uint64_t                n_ctrl_pts;   /* offset 24  */
    const BrepStepV3Knot   *knots;        /* offset 32  */
    uint64_t                n_knots;      /* offset 40  */
    const BrepStepV3Pt2    *pcurve_pts;   /* offset 48  */
    uint64_t                n_pcurve_pts; /* offset 56  */
    const BrepStepV3Pcurve *pcurves;      /* offset 64  */
    uint64_t                n_pcurves;    /* offset 72  */
    const BrepStepV3Edge   *edges;        /* offset 80  */
    uint64_t                n_edges;      /* offset 88  */
    const BrepStepV3He     *hes;          /* offset 96  */
    uint64_t                n_hes;        /* offset 104 */
    const BrepStepV3Loop   *loops;        /* offset 112 */
    uint64_t                n_loops;      /* offset 120 */
    const BrepStepV3Face   *faces;        /* offset 128 */
    uint64_t                n_faces;      /* offset 136 */
    const BrepStepV3Shell  *shells;       /* offset 144 */
    uint64_t                n_shells;     /* offset 152 */
    const BrepStepV3Solid  *solids;       /* offset 160 */
    uint64_t                n_solids;     /* offset 168 */
    uint64_t                flags;        /* offset 176 */
    uint64_t                pad;          /* offset 184 */
} BrepStepV3Desc;

BREP_STEPV3_STATIC_ASSERT(sizeof(BrepStepV3Desc) == 192, "BrepStepV3Desc must be 192 bytes");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Desc, edges) == 80, "BrepStepV3Desc.edges");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Desc, faces) == 128, "BrepStepV3Desc.faces");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Desc, solids) == 160, "BrepStepV3Desc.solids");
BREP_STEPV3_STATIC_ASSERT(offsetof(BrepStepV3Desc, flags) == 176, "BrepStepV3Desc.flags");

/* ============================================================================
 * 3. Strong/Weak Kernel-Verified x86-64 Symbol Prototypes (15 symbols)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_STEP_V3_X64)
#define BREP_STEPV3_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_STEPV3_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_STEPV3_LINK_ATTR)
extern uint64_t leanqbe_brep_stepv3_check_ax2(
    const BrepStepV3Frame *fr) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_bspline(
    const BrepStepV3Desc *desc, uint64_t is_pcurve, uint64_t idx) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_counts_verts(
    const BrepStepV3Desc *desc) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_edges_pcurves(
    const BrepStepV3Desc *desc) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_faces(
    const BrepStepV3Desc *desc) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_shells_solids(
    const BrepStepV3Desc *desc) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_loops(
    const BrepStepV3Desc *desc) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_validate_twins(
    const BrepStepV3Desc *desc) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_emit_header(
    uint8_t *buf, uint64_t cap, uint64_t pos, uint64_t is_ap242) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_emit_verts_pts(
    const BrepStepV3Desc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_emit_pcurves(
    const BrepStepV3Desc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_emit_edges_hes_loops(
    const BrepStepV3Desc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_emit_faces_shells(
    const BrepStepV3Desc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_emit_solids_absr(
    const BrepStepV3Desc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEPV3_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv3_export(
    const BrepStepV3Desc *desc, uint8_t *buf, uint64_t cap,
    uint64_t *out_len) BREP_STEPV3_LINK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_STEP_EXPORT_V3_PROTO_H */
