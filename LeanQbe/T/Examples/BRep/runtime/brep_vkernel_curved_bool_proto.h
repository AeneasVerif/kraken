/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ declarations for Stage P3a `NativeBRepVKernelCurvedBool`
 * — Dual-Arch Verified Pure-GPR General Face-Level Curved Analytic Boolean Kernel
 * (`16` verified C0 functions: `9` exported + `7` internal helpers, `<= std3`,
 * `0 sorry`, `0` relocations):
 *   - Layer 1: Exact zero-`sqrt` Plane-Quadric (`Cylinder`, `Cone`, `Sphere`) conic
 *     6-coefficient 128-bit reduction & Apollonius conic classification
 *   - Layer 2: Exact scaled rational implicit surface evaluator (`q <= 4096, q*s <= 8192`)
 *     across ALL 5 analytic surfaces + 25-pair 3D intersection curve residual certifier
 *   - Layer 3: Exact 5-surface Weierstrass rational UV-chart lifting + bottom-up CSG DAG
 *     cell classification, Requicha Boolean face selection with coincident normal-parity
 *     tie-breaking, & watertight curved B-Rep stitch verification + BFS shell decomposition.
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_VKCB_X64`: strong externs for all 9 symbols (requires linking
 *     `verified_brep_vkernel_curved_bool_x64.o` from `EmitVKernelCurvedBoolAsm.lean`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking the `.o` dispatches live.
 */
#ifndef LEANQBE_BREP_VKERNEL_CURVED_BOOL_PROTO_H
#define LEANQBE_BREP_VKERNEL_CURVED_BOOL_PROTO_H

#include <stddef.h>
#include <stdint.h>

#include "brep_vkernel_analytic_bool_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKCB_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKCB_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Return Codes (Matches `Src/VKernelCurvedBoolHeader.lean`)
 * ============================================================================ */

#define BREP_VKCB_OK                   1ULL
#define BREP_VKCB_ERR_DEGENERATE       3ULL
#define BREP_VKCB_ERR_CAPACITY         5ULL
#define BREP_VKCB_ERR_CERT_FAIL        6ULL
#define BREP_VKCB_EVAL_ERR             2LL
#define BREP_VKCB_CAP_ERR              5LL

#define BREP_VKCB_OP_UNION             0ULL
#define BREP_VKCB_OP_INTER             1ULL
#define BREP_VKCB_OP_DIFF              2ULL

#define BREP_VKCB_COORD_BOUND          16384ULL
#define BREP_VKCB_COORD_SPAN           32768ULL
#define BREP_VKCB_MAX_Q                4096ULL
#define BREP_VKCB_MAX_QS               8192ULL
#define BREP_VKCB_CURVE_MAX_Q          256ULL
#define BREP_VKCB_MAX_TOL              1048576ULL
#define BREP_VKCB_MAX_SAMPLES          4096ULL
#define BREP_VKCB_MAX_CELLS            4096ULL
#define BREP_VKCB_MAX_UV_Q             8ULL
#define BREP_VKCB_UV_PLANE_BOUND       4096ULL
#define BREP_VKCB_UV_ANGLE_BOUND       64ULL
#define BREP_VKCB_UV_AXIAL_BOUND       4096ULL
#define BREP_VKCB_SLAB_BOUND           268435456ULL
#define BREP_VKCB_SLAB_SPAN            536870912ULL
#define BREP_VKCB_MAX_STITCH           16384ULL

#define BREP_VKCB_CONIC_EMPTY          0ULL
#define BREP_VKCB_CONIC_POINT          1ULL
#define BREP_VKCB_CONIC_LINE           2ULL
#define BREP_VKCB_CONIC_PAIR_OF_LINES  3ULL
#define BREP_VKCB_CONIC_CIRCLE         4ULL
#define BREP_VKCB_CONIC_ELLIPSE        5ULL
#define BREP_VKCB_CONIC_PARABOLA       6ULL
#define BREP_VKCB_CONIC_HYPERBOLA      7ULL

#define BREP_VKCB_CLS_INSIDE           0ULL
#define BREP_VKCB_CLS_OUTSIDE          1ULL
#define BREP_VKCB_CLS_COINC_SAME       2ULL
#define BREP_VKCB_CLS_COINC_OPP        3ULL

#define BREP_VKCB_FLAG_KEEP            1ULL
#define BREP_VKCB_FLAG_FLIP            2ULL

/* ============================================================================
 * 2. Exact LP64 ABI-Locked Structs (Zero Padding Ambiguity)
 * ============================================================================ */

typedef struct {
    BrepVkabI128 a;
    BrepVkabI128 b;
    BrepVkabI128 c;
    BrepVkabI128 d;
    BrepVkabI128 e;
    BrepVkabI128 f;
    uint64_t     kind;
    int64_t      disc_sgn;
    int64_t      apex_dist;
    uint64_t     flags;
} BrepVkcbConic2D;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbConic2D) == 128, "BrepVkcbConic2D must be 128 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbConic2D, kind) == 96, "BrepVkcbConic2D.kind");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbConic2D, flags) == 120, "BrepVkcbConic2D.flags");

typedef struct {
    BrepVkabI128 val;
    int64_t      sign;
    uint64_t     q_scale;
} BrepVkcbEvalOut;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbEvalOut) == 32, "BrepVkcbEvalOut must be 32 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbEvalOut, sign) == 16, "BrepVkcbEvalOut.sign");

typedef struct {
    int64_t  x_q;
    int64_t  y_q;
    int64_t  z_q;
    uint64_t q;
} BrepVkcbCurveSample;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbCurveSample) == 32, "BrepVkcbCurveSample must be 32 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbCurveSample, q) == 24, "BrepVkcbCurveSample.q");

typedef struct {
    int64_t  u_num;
    int64_t  v_num;
    uint64_t q_uv;
    uint64_t cell_id;
} BrepVkcbUvCell;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbUvCell) == 32, "BrepVkcbUvCell must be 32 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbUvCell, cell_id) == 24, "BrepVkcbUvCell.cell_id");

typedef struct {
    int64_t *buf;
    uint64_t cap;
} BrepVkcbCsgScratch;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbCsgScratch) == 16, "BrepVkcbCsgScratch must be 16 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbCsgScratch, cap) == 8, "BrepVkcbCsgScratch.cap");

typedef struct {
    uint64_t cell_id;
    uint64_t cls;
} BrepVkcbCellClass;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbCellClass) == 16, "BrepVkcbCellClass must be 16 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbCellClass, cls) == 8, "BrepVkcbCellClass.cls");

typedef struct {
    const BrepVkcbCellClass *cells;
    uint64_t                 n_cells;
    uint64_t                *out_flags;
    uint64_t                 pad;
} BrepVkcbSideBuf;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbSideBuf) == 32, "BrepVkcbSideBuf must be 32 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbSideBuf, out_flags) == 16, "BrepVkcbSideBuf.out_flags");

typedef struct {
    uint64_t n_verts;
    uint64_t n_edges;
    uint64_t n_hes;
    uint64_t n_faces;
    uint64_t queue_cap;
    uint64_t pad;
} BrepVkcbStitchHdr;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbStitchHdr) == 48, "BrepVkcbStitchHdr must be 48 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbStitchHdr, queue_cap) == 32, "BrepVkcbStitchHdr.queue_cap");

typedef struct {
    uint64_t v0;
    uint64_t v1;
    uint64_t edge_id;
    uint64_t face_id;
    uint64_t twin;
    uint64_t next;
    uint64_t prev;
    uint64_t sense;
} BrepVkcbStitchHe;
BREP_VKCB_STATIC_ASSERT(sizeof(BrepVkcbStitchHe) == 64, "BrepVkcbStitchHe must be 64 bytes");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbStitchHe, twin) == 32, "BrepVkcbStitchHe.twin");
BREP_VKCB_STATIC_ASSERT(offsetof(BrepVkcbStitchHe, sense) == 56, "BrepVkcbStitchHe.sense");

/* ============================================================================
 * 3. Strong/Weak Kernel-Verified x86-64 Symbol Prototypes (9 symbols)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_VKCB_X64)
#define BREP_VKCB_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKCB_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_VKCB_LINK_ATTR)
/*
 * 1. leanqbe_brep_vkcb_check_surf(s)
 *    Validates a 128-byte BrepVkabSurf descriptor (kind in {0..4}, 1 <= frame_scale <= 1024,
 *    |cx,cy,cz| <= 16384, orthogonal integer frame (U,V,W) with ||U||^2 = ||V||^2 = ||W||^2 =
 *    frame_scale^2, right-handed U x V = frame_scale * W, and valid radii r1, r2 for kind).
 *    Returns:
 *      BREP_VKCB_OK (1)             iff s != NULL && VkabSurfValid(*s)
 *      BREP_VKCB_ERR_DEGENERATE (3) otherwise (s == NULL or invalid surface).
 *    Memory: read-only on *s (128 bytes).
 */
extern uint64_t leanqbe_brep_vkcb_check_surf(
    const BrepVkabSurf *s) BREP_VKCB_LINK_ATTR;

/*
 * 2. leanqbe_brep_vkcb_plane_quadric_conic(pl, q, out_conic)
 *    Computes the exact 128-bit 2D conic equation A*u^2 + B*u*v + C*v^2 + D*u + E*v + F = 0
 *    (zero sqrt) and Apollonius kind (BREP_VKCB_CONIC_*) on plane pl's (U_P, V_P) frame
 *    (p(u,v) = o_P + u*U_P + v*V_P, scaled by pl->frame_scale) for quadric q in
 *    {CYLINDER, CONE, SPHERE}.
 *    Returns:
 *      BREP_VKCB_OK (1)             iff all pointers != NULL && VkabSurfValid(*pl) &&
 *                                   pl->kind == PLANE && VkabSurfValid(*q) &&
 *                                   q->kind in {CYLINDER, CONE, SPHERE}
 *      BREP_VKCB_ERR_DEGENERATE (3) otherwise (*out_conic left unmodified).
 *    Memory: *out_conic (128 bytes) must be disjoint from *pl and *q.
 */
extern uint64_t leanqbe_brep_vkcb_plane_quadric_conic(
    const BrepVkabSurf *pl, const BrepVkabSurf *q,
    BrepVkcbConic2D *out_conic) BREP_VKCB_LINK_ATTR;

/*
 * 3. leanqbe_brep_vkcb_eval_surf_val_q(s, px, py, pz, q, out)
 *    Evaluates the exact scaled integer implicit value q^deg * F_s(px/q, py/q, pz/q) as a
 *    signed 128-bit BrepVkabI128 together with sign in {-1, 0, +1} and q_scale = q^deg
 *    (deg = 1 Plane, 2 Cylinder/Cone/Sphere, 4 Torus). Frame vectors scale local coords by
 *    s->frame_scale (exact integer convention matching Spec/VKernelCurvedBool.lean).
 *    Overflow-safe bounds: 1 <= q <= 4096 (BREP_VKCB_MAX_Q), q * s->frame_scale <= 8192
 *    (BREP_VKCB_MAX_QS), |px|, |py|, |pz| <= 16384 * q (BREP_VKCB_COORD_BOUND * q).
 *    Returns:
 *      BREP_VKCB_OK (1)             iff s != NULL && out != NULL && VkabSurfValid(*s) &&
 *                                   bounds hold (*out populated)
 *      BREP_VKCB_ERR_DEGENERATE (3) otherwise (*out left unmodified).
 *    Memory: *out (32 bytes) must be disjoint from *s.
 */
extern uint64_t leanqbe_brep_vkcb_eval_surf_val_q(
    const BrepVkabSurf *s, int64_t px, int64_t py, int64_t pz,
    uint64_t q, BrepVkcbEvalOut *out) BREP_VKCB_LINK_ATTR;

/*
 * 4. leanqbe_brep_vkcb_eval_surf_sign_q(s, px, py, pz, q, inward)
 *    Evaluates exact sign(F_s(px/q, py/q, pz/q)) in {-1, 0, +1} across all 5 analytic surfaces,
 *    negated when inward == 1 (inward must be 0 or 1).
 *    Overflow-safe bounds: same as eval_surf_val_q (1 <= q <= 4096, q * s->frame_scale <= 8192,
 *    |px|, |py|, |pz| <= 16384 * q) and inward <= 1.
 *    Returns:
 *      -1, 0, or +1                 iff s != NULL && VkabSurfValid(*s) && bounds && inward <= 1
 *      BREP_VKCB_EVAL_ERR (+2)      otherwise.
 *    Memory: read-only on *s.
 */
extern int64_t leanqbe_brep_vkcb_eval_surf_sign_q(
    const BrepVkabSurf *s, int64_t px, int64_t py, int64_t pz,
    uint64_t q, uint64_t inward) BREP_VKCB_LINK_ATTR;

/*
 * 5. leanqbe_brep_vkcb_certify_curve_on_pair(sa, sb, pts, n_pts, tol_num, tol_den)
 *    Certifies that every rational 3D sample pts[k] = (x_q/q, y_q/q, z_q/q) satisfies
 *    |F_sa(p_k)| <= tol_num / tol_den and |F_sb(p_k)| <= tol_num / tol_den (exact
 *    cross-multiplied 128-bit integer check, zero floats) and consecutive points are distinct.
 *    Overflow-safe bounds: 2 <= n_pts <= 4096 (BREP_VKCB_MAX_SAMPLES), tol_num <= 1048576,
 *    1 <= tol_den <= 1048576 (BREP_VKCB_MAX_TOL); for every sample pts[k]:
 *    1 <= pts[k].q <= 256 (BREP_VKCB_CURVE_MAX_Q), pts[k].q * sa/sb->frame_scale <= 8192,
 *    |pts[k].{x_q,y_q,z_q}| <= 16384 * pts[k].q.
 *    Returns:
 *      BREP_VKCB_OK (1)             iff pointers != NULL && VkabSurfValid(*sa,*sb) &&
 *                                   all bounds, tolerance checks, and distinctness hold
 *      BREP_VKCB_ERR_CERT_FAIL (6)  otherwise.
 *    Memory: read-only on *sa, *sb, and pts[0..n_pts-1].
 */
extern uint64_t leanqbe_brep_vkcb_certify_curve_on_pair(
    const BrepVkabSurf *sa, const BrepVkabSurf *sb,
    const BrepVkcbCurveSample *pts, uint64_t n_pts,
    uint64_t tol_num, uint64_t tol_den) BREP_VKCB_LINK_ATTR;

/*
 * 6. leanqbe_brep_vkcb_classify_csg_q(solid, px, py, pz, q, scratch)
 *    Evaluates a bottom-up CSG DAG (LEAF with optional z-slab, UNION, INTER, DIFF, COMP) at
 *    rational point (px/q, py/q, pz/q), returning {-1 (inside), 0 (boundary), +1 (outside)}.
 *    Overflow-safe bounds: 1 <= solid->n_surfs <= 16384, 1 <= solid->n_nodes <= 256,
 *    1 <= q <= 4096, |px|, |py|, |pz| <= 16384 * q, every leaf surface satisfies
 *    VkabSurfValid && q * frame_scale <= 8192, slab bounds |z_lo|, |z_hi| <= 2^28 with
 *    z_lo < z_hi, and scratch->buf != NULL with scratch->cap >= solid->n_nodes.
 *    Returns:
 *      -1, 0, or +1                 iff valid solid/point/bounds && scratch->cap >= n_nodes
 *      BREP_VKCB_CAP_ERR (+5)       iff solid header counts valid && scratch->cap < n_nodes
 *      BREP_VKCB_EVAL_ERR (+2)      otherwise (NULL pointers, invalid DAG/surface/bounds).
 *    Memory: scratch->buf[0..scratch->cap-1] must be disjoint from solid, surfs, nodes, scratch.
 */
extern int64_t leanqbe_brep_vkcb_classify_csg_q(
    const BrepVkabSolidDesc *solid, int64_t px, int64_t py, int64_t pz,
    uint64_t q, const BrepVkcbCsgScratch *scratch) BREP_VKCB_LINK_ATTR;

/*
 * 7. leanqbe_brep_vkcb_lift_uv_and_classify_cells(face_surf, other_sol, cells, n_cells,
 *                                                 out_cls, scratch)
 *    Lifts every rational UV cell witness (u_num/q_uv, v_num/q_uv) on face_surf via the exact
 *    5-surface Weierstrass rational chart (scaling denom by face_surf->frame_scale) and
 *    classifies each lifted point against other_sol into out_cls[k] in {-1, 0, +1}.
 *    Overflow-safe bounds: 1 <= n_cells <= 4096 (BREP_VKCB_MAX_CELLS), 1 <= q_uv <= 8
 *    (BREP_VKCB_MAX_UV_Q), |u_num|, |v_num| <= 4096*q_uv (Plane) or |u_num| <= 64,
 *    |v_num| <= 4096 (Cyl/Cone) or |u_num|, |v_num| <= 64 (Sphere/Torus), lifted denominator
 *    1 <= q3 <= 4096 with |px,py,pz| <= 16384*q3 and VkcbSolidDescValidForQ(other_sol, q3),
 *    and scratch->buf != NULL with scratch->cap >= other_sol->n_nodes.
 *    Returns:
 *      BREP_VKCB_OK (1)             iff all inputs valid && scratch->cap >= other_sol->n_nodes
 *      BREP_VKCB_ERR_CAPACITY (5)   iff header counts valid && scratch->cap < other_sol->n_nodes
 *      BREP_VKCB_ERR_DEGENERATE (3) otherwise (NULL pointers, invalid surface/cell/DAG).
 *    Memory: out_cls[0..n_cells-1] and scratch->buf[0..cap-1] must be pairwise disjoint and
 *    disjoint from all read-only inputs.
 */
extern uint64_t leanqbe_brep_vkcb_lift_uv_and_classify_cells(
    const BrepVkabSurf *face_surf, const BrepVkabSolidDesc *other_sol,
    const BrepVkcbUvCell *cells, uint64_t n_cells,
    int64_t *out_cls, const BrepVkcbCsgScratch *scratch) BREP_VKCB_LINK_ATTR;

/*
 * 8. leanqbe_brep_vkcb_select_bool_faces(op, side_a, side_b)
 *    Applies exact Requicha Boolean face survival & orientation-flip rules with coincident
 *    normal-parity tie-breaking for op in {UNION=0, INTER=1, DIFF=2}, writing bitmasks in
 *    {0, KEEP=1, KEEP|FLIP=3} to side_a->out_flags[] and side_b->out_flags[].
 *    Overflow-safe bounds: op <= 2, side_{a,b}->n_cells <= 16384 (non-NULL cells/out_flags
 *    when n_cells > 0), every cells[k].cls <= 3 (BREP_VKCB_CLS_COINC_OPP).
 *    Returns:
 *      BREP_VKCB_OK (1)             iff side_a != NULL && side_b != NULL && op <= 2 &&
 *                                   both sides valid (out_flags populated)
 *      BREP_VKCB_ERR_DEGENERATE (3) otherwise (outputs left unmodified).
 *    Memory: side_a->out_flags and side_b->out_flags must be mutually disjoint and disjoint
 *    from all read-only input descriptors and cells arrays.
 */
extern uint64_t leanqbe_brep_vkcb_select_bool_faces(
    uint64_t op, const BrepVkcbSideBuf *side_a,
    const BrepVkcbSideBuf *side_b) BREP_VKCB_LINK_ATTR;

/*
 * 9. leanqbe_brep_vkcb_verify_curved_stitch(hdr, hes, out_face_shell, bfs_queue, out_n_shells)
 *    Verifies watertight oriented half-edge topology (2*n_edges == n_hes, twin involution
 *    with opposite sense & reversed endpoints, next/prev face-cycle consistency, zero edge/
 *    vertex boundary flux) and runs BFS connected-component decomposition into out_face_shell[]
 *    and *out_n_shells.
 *    Overflow-safe bounds: 1 <= n_verts, n_edges, n_faces <= 16384, 2 <= n_hes <= 16384,
 *    n_hes == 2 * n_edges, hdr->queue_cap >= hdr->n_faces.
 *    Returns:
 *      BREP_VKCB_OK (1)             iff all pointers != NULL && VkcbStitchValid &&
 *                                   hdr->queue_cap >= hdr->n_faces
 *      BREP_VKCB_ERR_CAPACITY (5)   iff VkcbStitchValid && hdr->queue_cap < hdr->n_faces
 *      BREP_VKCB_ERR_CERT_FAIL (6)  otherwise (NULL pointers or topology failure; outputs
 *                                   left unmodified).
 *    Memory: out_face_shell[0..n_faces-1], bfs_queue[0..queue_cap-1], and *out_n_shells must
 *    be pairwise disjoint and disjoint from *hdr and hes[0..n_hes-1].
 */
extern uint64_t leanqbe_brep_vkcb_verify_curved_stitch(
    const BrepVkcbStitchHdr *hdr, const BrepVkcbStitchHe *hes,
    uint64_t *out_face_shell, uint64_t *bfs_queue,
    uint64_t *out_n_shells) BREP_VKCB_LINK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_CURVED_BOOL_PROTO_H */
