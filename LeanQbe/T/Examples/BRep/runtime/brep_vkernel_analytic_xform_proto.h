/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 C ABI Header for Stage P2 NativeBRepVKernelAnalyticXform
 * (6 exported pure-GPR dual-arch verified analytic rigid/mirror transform
 * & general polyhedral-to-analytic promotion functions, 0 externs, 0 relocs).
 */
#ifndef LEANQBE_BREP_VKERNEL_ANALYTIC_XFORM_PROTO_H
#define LEANQBE_BREP_VKERNEL_ANALYTIC_XFORM_PROTO_H

#include <stddef.h>
#include <stdint.h>
#include "brep_vkernel_analytic_bool_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKAX_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKAX_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

#define BREP_VKAX_MAT_SCALE_MAX    1024ULL
#define BREP_VKAX_MAT_ENTRY_BOUND  1024ULL
#define BREP_VKAX_MAT_ENTRY_SPAN   2048ULL
#define BREP_VKAX_STEP_COORD_BOUND 16384000000ULL
#define BREP_VKAX_STEP_COORD_SPAN  32768000000ULL
#define BREP_VKAX_STEP_DIR_BOUND   1073741824ULL
#define BREP_VKAX_STEP_DIR_SPAN    2147483648ULL
#define BREP_VKAX_SLAB_BOUND       281474976710656ULL
#define BREP_VKAX_SLAB_SPAN        562949953421312ULL
#define BREP_VKAX_BSP_COORD_BOUND  262144ULL
#define BREP_VKAX_BSP_COORD_SPAN   524288ULL
#define BREP_VKAX_BSP_D_BOUND      274877906944ULL
#define BREP_VKAX_BSP_D_SPAN       549755813888ULL
#define BREP_VKAX_MAX_BSP_NODES    50ULL

/* 128-byte exact orthogonal rigid/mirror matrix (byte-for-byte ABI match with BrepXformMat3). */
typedef struct {
  int64_t m[9];     /* offset 0..71:  row-major 3x3 integer matrix M (|m[i]| <= 1024) */
  int64_t s;        /* offset 72:     positive common scale denominator (1 <= s <= 1024) */
  int64_t tx;       /* offset 80:     integer translation x (|tx| <= 16384) */
  int64_t ty;       /* offset 88:     integer translation y (|ty| <= 16384) */
  int64_t tz;       /* offset 96:     integer translation z (|tz| <= 16384) */
  int64_t det_sign; /* offset 104:    +1 rigid, -1 mirror, 0 unset */
  int64_t pad0;     /* offset 112 */
  int64_t pad1;     /* offset 120 */
} BrepVkaxMat3;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxMat3) == 128, "BrepVkaxMat3 128B");
BREP_VKAX_STATIC_ASSERT(offsetof(BrepVkaxMat3, s) == 72, "BrepVkaxMat3.s");
BREP_VKAX_STATIC_ASSERT(offsetof(BrepVkaxMat3, tx) == 80, "BrepVkaxMat3.tx");
BREP_VKAX_STATIC_ASSERT(offsetof(BrepVkaxMat3, det_sign) == 104, "BrepVkaxMat3.det_sign");

/* 48-byte writable CSG output bundle (surfs + nodes + out_sol). */
typedef struct {
  BrepVkabSurf      *surfs;     /* offset 0  */
  uint64_t           surfs_cap; /* offset 8  */
  BrepVkabCsgNode   *nodes;     /* offset 16 */
  uint64_t           nodes_cap; /* offset 24 */
  BrepVkabSolidDesc *out_sol;   /* offset 32 */
  uint64_t           pad;       /* offset 40 */
} BrepVkaxCsgOut;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxCsgOut) == 48, "BrepVkaxCsgOut 48B");
BREP_VKAX_STATIC_ASSERT(offsetof(BrepVkaxCsgOut, out_sol) == 32, "BrepVkaxCsgOut.out_sol");

/* 192-byte writable mirror of BrepVkabShellBufs (byte-for-byte ABI lock). */
typedef struct {
  BrepVkabStepVert   *verts;         /* offset 0   */
  uint64_t            verts_cap;     /* offset 8   */
  BrepVkabSurf       *surfs;         /* offset 16  */
  uint64_t            surfs_cap;     /* offset 24  */
  BrepVkabStepCtrlPt *ctrl_pts;      /* offset 32  */
  uint64_t            ctrl_cap;      /* offset 40  */
  BrepVkabStepKnot   *knots;         /* offset 48  */
  uint64_t            knots_cap;     /* offset 56  */
  BrepVkabStepPt2    *pcurve_pts;    /* offset 64  */
  uint64_t            pcurve_pt_cap; /* offset 72  */
  BrepVkabStepPcurve *pcurves;       /* offset 80  */
  uint64_t            pcurves_cap;   /* offset 88  */
  BrepVkabStepEdge   *edges;         /* offset 96  */
  uint64_t            edges_cap;     /* offset 104 */
  BrepVkabStepHe     *hes;           /* offset 112 */
  uint64_t            hes_cap;       /* offset 120 */
  BrepVkabStepLoop   *loops;         /* offset 128 */
  uint64_t            loops_cap;     /* offset 136 */
  BrepVkabFace       *faces;         /* offset 144 */
  uint64_t            faces_cap;     /* offset 152 */
  BrepVkabStepShell  *shells;        /* offset 160 */
  uint64_t            shells_cap;    /* offset 168 */
  BrepVkabStepSolid  *solids;        /* offset 176 */
  uint64_t            solids_cap;    /* offset 184 */
} BrepVkaxShellMutBufs;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxShellMutBufs) == 192, "BrepVkaxShellMutBufs 192B");
BREP_VKAX_STATIC_ASSERT(offsetof(BrepVkaxShellMutBufs, edges) == 96, "BrepVkaxShellMutBufs.edges");
BREP_VKAX_STATIC_ASSERT(offsetof(BrepVkaxShellMutBufs, solids) == 176, "BrepVkaxShellMutBufs.solids");

/* 64-byte byte-for-byte mirror of BrepBsp3DNode. */
typedef struct {
  int64_t  a;         /* offset 0  */
  int64_t  b;         /* offset 8  */
  int64_t  c;         /* offset 16 */
  int64_t  d;         /* offset 24 */
  uint64_t is_leaf;   /* offset 32 */
  uint64_t solid;     /* offset 40 */
  uint64_t child_neg; /* offset 48 */
  uint64_t child_pos; /* offset 56 */
} BrepVkaxBspNode;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxBspNode) == 64, "BrepVkaxBspNode 64B");

/* Byte-for-byte mirrors of VKernelPoly VkPolyShell structs. */
typedef struct { int64_t x; int64_t y; int64_t z; int64_t w; } BrepVkaxPolyVert;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolyVert) == 32, "BrepVkaxPolyVert 32B");

typedef struct {
  uint64_t kind; int64_t p0; int64_t p1; int64_t p2; int64_t p3;
  int64_t orient; uint64_t tag0; uint64_t tag1;
} BrepVkaxPolySurf;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolySurf) == 64, "BrepVkaxPolySurf 64B");

typedef struct {
  uint64_t surf_id; uint64_t first_loop; uint64_t n_loops; uint64_t topo_tag;
} BrepVkaxPolyFace;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolyFace) == 32, "BrepVkaxPolyFace 32B");

typedef struct {
  uint64_t face_id; uint64_t first_he; uint64_t n_hes; uint64_t is_hole;
} BrepVkaxPolyLoop;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolyLoop) == 32, "BrepVkaxPolyLoop 32B");

typedef struct {
  uint64_t v0; uint64_t v1; uint64_t twin; uint64_t next; uint64_t prev; uint64_t loop_id;
} BrepVkaxPolyHe;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolyHe) == 48, "BrepVkaxPolyHe 48B");

typedef struct {
  uint64_t n_verts; uint64_t n_surfs; uint64_t n_faces; uint64_t n_loops;
  uint64_t n_hes; int64_t scale_den; uint64_t n_shells; uint64_t flags;
} BrepVkaxPolyShellHdr;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolyShellHdr) == 64, "BrepVkaxPolyShellHdr 64B");

typedef struct {
  const BrepVkaxPolyVert *verts;     uint64_t verts_cap;
  const BrepVkaxPolySurf *surfs;     uint64_t surfs_cap;
  const BrepVkaxPolyFace *faces;     uint64_t faces_cap;
  const BrepVkaxPolyLoop *loops;     uint64_t loops_cap;
  const BrepVkaxPolyHe   *hes;       uint64_t hes_cap;
} BrepVkaxPolyShellBufs;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPolyShellBufs) == 80, "BrepVkaxPolyShellBufs 80B");

typedef struct {
  const BrepVkaxPolyShellHdr  *sh_hdr;    /* offset 0:  optional (may be NULL) */
  const BrepVkaxPolyShellBufs *sh_bufs;   /* offset 8:  required iff sh_hdr != NULL */
  const BrepVkaxBspNode       *bsp_nodes; /* offset 16: required non-NULL */
  uint64_t                     n_nodes;   /* offset 24: 1..50 */
  uint64_t                     grid_den;  /* offset 32: 1..1000000 */
  uint64_t                     pad;       /* offset 40 */
} BrepVkaxPromoteCsgIn;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPromoteCsgIn) == 48, "BrepVkaxPromoteCsgIn 48B");

typedef struct {
  const BrepVkaxPolyShellHdr  *sh_hdr;          /* offset 0  */
  const BrepVkaxPolyShellBufs *sh_bufs;         /* offset 8  */
  uint64_t                    *he_edge_scratch; /* offset 16 */
  uint64_t                     he_edge_cap;     /* offset 24 */
} BrepVkaxPromoteShellIn;
BREP_VKAX_STATIC_ASSERT(sizeof(BrepVkaxPromoteShellIn) == 32, "BrepVkaxPromoteShellIn 32B");

/*
 * 6 Exported Verified Native Entry Points (0 externs, 0 relocations).
 *
 * Return codes (shared with brep_vkernel_analytic_bool_proto.h):
 *   BREP_VKAB_OK (1):             Operation succeeded; output buffers populated.
 *   BREP_VKAB_ERR_DEGENERATE (3): NULL pointer, invalid/non-orthogonal matrix,
 *                                 divisibility or coordinate/frame/slab bound failure,
 *                                 degenerate geometry, or malformed input topology.
 *   BREP_VKAB_ERR_CAPACITY (5):   Caller-provided output (or scratch) buffer capacity
 *                                 is insufficient for the operation.
 *   BREP_VKAB_ERR_CERT_FAIL (6):  Polyhedral topology/watertightness certificate check
 *                                 failed (e.g., broken twin involution or open loop).
 *
 * STRICT NON-ALIASING / DISJOINT BUFFER PRECONDITION:
 *   All output buffers (out_det_sign, out_s, out->surfs, out->nodes, out->out_sol,
 *   out_bufs->*, out_hdr, inp->he_edge_scratch) MUST be strictly disjoint from all
 *   read-only input buffers (mat, in_s, in_sol, in_hdr, in_bufs->*, inp->*).
 *   In-place aliasing (e.g., passing in_sol->surfs == out->surfs to xform_csg) is
 *   NOT supported and violates the verified separation-logic frame contract!
 */
#if defined(BREP_VKAX_WEAK_LINK) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKAX_LINK_ATTR __attribute__((weak))
#else
#define BREP_VKAX_LINK_ATTR
#endif

/* 1. Validate exact integer orthogonal matrix M/s (1 <= s <= 1024, |m[i]| <= 1024,
 *    |tx,ty,tz| <= 16384, M^T M = s^2 I_3, det(M) = +/- s^3). Writes +1 or -1 to
 *    *out_det_sign on BREP_VKAB_OK (1); returns BREP_VKAB_ERR_DEGENERATE (3) otherwise. */
extern uint64_t leanqbe_brep_vkax_check_rigid_mat(
    const BrepVkaxMat3 *mat, int64_t *out_det_sign) BREP_VKAX_LINK_ATTR;

/* 2. Apply exact rigid/mirror transform mat (det = +/- 1) to any BrepVkabSurf
 *    (PLANE, CYLINDER, CONE, SPHERE, TORUS). Requires exact divisibility of
 *    (M * origin) by mat->s, transformed origin in [-16384, 16384], and reduced
 *    frame_scale in [1, 1024]. Preserves right-handedness (flips v' = -M*v/g on
 *    det = -1) and exact r1, r2. Input in_s and output out_s must be disjoint. */
extern uint64_t leanqbe_brep_vkax_xform_surf(
    const BrepVkaxMat3 *mat, const BrepVkabSurf *in_s,
    BrepVkabSurf *out_s) BREP_VKAX_LINK_ATTR;

/* 3. Apply exact rigid/mirror transform mat to every surface in in_sol and scale
 *    any leaf slab bounds (z_lo, z_hi) by fs_out / fs_in (exact divisibility required
 *    when fs_out != fs_in; |z_lo, z_hi| <= BREP_VKAX_SLAB_BOUND). Returns
 *    BREP_VKAB_ERR_CAPACITY (5) if out->surfs_cap < n_surfs or out->nodes_cap < n_nodes.
 *    Input in_sol buffers and output out buffers MUST be strictly disjoint (aliasing
 *    out->surfs with in_sol->surfs would corrupt slab frame_scale ratios). */
extern uint64_t leanqbe_brep_vkax_xform_csg(
    const BrepVkaxMat3 *mat, const BrepVkabSolidDesc *in_sol,
    const BrepVkaxCsgOut *out) BREP_VKAX_LINK_ATTR;

/* 4. Apply exact rigid/mirror transform mat to an entire VkabShellModel (all 12
 *    geometry & topology arrays). Under det = -1: reverses each loop's half-edge
 *    slice via the closed-form involution pi(h) = st + (st + cnt - 1 - h) so BOTH
 *    VkabShellWatertight AND StepV3LoopsTwinsValid contiguous EDGE_LOOP ordering are
 *    preserved for all he_cnt >= 1; negates pcurve v_s on PLANE faces and u_s on
 *    curved faces (CYLINDER/CONE/SPHERE/TORUS). Requires exact divisibility of vertex/
 *    control-point/edge-origin transforms by mat->s and sufficient capacities in
 *    out_bufs. Input and output buffers must be strictly disjoint. */
extern uint64_t leanqbe_brep_vkax_xform_shell(
    const BrepVkaxMat3 *mat, const BrepVkabShellHdr *in_hdr,
    const BrepVkabShellBufs *in_bufs,
    const BrepVkaxShellMutBufs *out_bufs,
    BrepVkabShellHdr *out_hdr) BREP_VKAX_LINK_ATTR;

/* 5. Promote any well-formed Bsp3D tree (1 <= n_nodes <= 50, optional VkPolyShell
 *    vertices for on-plane origin selection with axis-intercept fallback) into an
 *    exact Requicha SetEq3-equivalent planar VkabSolidDesc CSG DAG (out_ns = 1 + n_nodes,
 *    out_nn = 4 + 5 * n_nodes). inp->grid_den is a validated ABI/metadata field
 *    (required 1 <= grid_den <= 1000000; does not rescale integer BSP plane equations).
 *    Pythagorean planes receive exact Householder SO(3) orthonormal frames; non-
 *    Pythagorean oblique planes receive exact right-handed orthogonal Plane frames.
 *    Input and output buffers must be strictly disjoint. */
extern uint64_t leanqbe_brep_vkax_promote_poly_to_csg(
    const BrepVkaxPromoteCsgIn *inp,
    const BrepVkaxCsgOut *out) BREP_VKAX_LINK_ATTR;

/* 6. Promote any watertight planar integer-grid VkPolyShell directly into a planar
 *    VkabShellModel (emitting positive param0_s = 1 on LINE edges for StepExportV3
 *    StepV3EdgeGeomValid compatibility). Always proves VkabShellLoopsOk and
 *    VkabShellConesOk; upgrades to full VkabShellWatertight when all promoted face
 *    plane frames satisfy VkabSurfValid (i.e., Pythagorean face normals; non-Pythagorean
 *    planes yield valid exact orthogonal unnormalized frames matching Bsp3D SetEq3).
 *    Requires inp->he_edge_scratch (capacity >= n_hes) and disjoint output buffers. */
extern uint64_t leanqbe_brep_vkax_promote_poly_shell(
    const BrepVkaxPromoteShellIn *inp,
    const BrepVkaxShellMutBufs *out_bufs,
    BrepVkabShellHdr *out_hdr) BREP_VKAX_LINK_ATTR;

#ifdef __cplusplus
}
#endif

#endif
