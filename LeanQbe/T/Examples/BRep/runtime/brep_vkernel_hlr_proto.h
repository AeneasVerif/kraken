/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 19 exported kernel-verified
 * SysV x86-64 Stage V5a + V5b/Track D Pure-GPR Exact 2D/Curved Analytic HLR,
 * Silhouette, & Occlusion Producer functions emitted by `scripts/EmitVKernelHlrAsm.lean`
 * (from `NativeBRepVKernelHlr.brepVKernelHlrReal`, 23 verified pure-GPR fns, <= std3,
 * 0 sorry, 0 relocations):
 *   1. leanqbe_brep_vkhlr_cmp_mul_u64
 *   2. leanqbe_brep_vkhlr_sign_lin2
 *   3. leanqbe_brep_vkhlr_check_camera
 *   4. leanqbe_brep_vkhlr_classify_face
 *   5. leanqbe_brep_vkhlr_project_pt
 *   6. leanqbe_brep_vkhlr_project_edge_seg
 *   7. leanqbe_brep_vkhlr_project_front_tris
 *   8. leanqbe_brep_vkhlr_emit_poly_silh_edges
 *   9. leanqbe_brep_vkhlr_emit_cyl_silh
 *  10. leanqbe_brep_vkhlr_emit_sphere_silh
 *  11. leanqbe_brep_vkhlr_emit_cone_silh
 *  12. leanqbe_brep_vkhlr_seg_cross_param
 *  13. leanqbe_brep_vkhlr_sort_splits
 *  14. leanqbe_brep_vkhlr_split_edge_by_occluders
 *  15. leanqbe_brep_vkhlr_ray_hits_tri_front
 *  16. leanqbe_brep_vkhlr_classify_segment_vis
 *  17. leanqbe_brep_vkhlr_run_hlr
 *  18. leanqbe_brep_vkhlr_curved_silhouette
 *  19. leanqbe_brep_vkhlr_ray_quadric_occlude
 *
 * Linkage policy (mirrors brep_xform_prod_proto.h):
 *   - `-DBREP_LINK_VERIFIED_X64_VKERNEL_HLR`: strong externs (hard-requires
 *     `verified_brep_vkernel_hlr_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_vkernel_hlr_x64.o` automatically dispatches live on x86-64
 *     silicon while legacy adapters without it link cleanly with zero undefined
 *     symbols.
 *
 * Caller preconditions (enforced by separation-logic WP specs):
 *   - All pointer parameters must be valid non-NULL pointers to properly aligned
 *     objects/arrays matching their count/capacity arguments; output buffers must
 *     not alias input buffers.
 *   - `leanqbe_brep_vkhlr_sign_lin2(a, x, b, y)` requires `x > INT64_MIN && y > INT64_MIN`
 *     (negating `INT64_MIN` wraps in two's complement).
 *   - `leanqbe_brep_vkhlr_seg_cross_param` returns `{0, 1, 6}`: `1` on strict interior
 *     crossing (writing `t = p/q` to `out_param`), `0` on no crossing, or
 *     `BREP_VKHLR_ERR_CERT_FAIL (6)` if any coordinate violates `|coord| <= 2^18`.
 */
#ifndef LEANQBE_BREP_VKERNEL_HLR_PROTO_H
#define LEANQBE_BREP_VKERNEL_HLR_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKHLR_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKHLR_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact status codes & bounds matching BRep/Src/VKernelHlr.lean (ABI-locked!) */
#define BREP_VKHLR_OK              1ULL
#define BREP_VKHLR_ERR_CAPACITY    5ULL
#define BREP_VKHLR_ERR_CERT_FAIL   6ULL

#define BREP_VKHLR_MAX_COUNT       0x03FFFFFFULL
#define BREP_VKHLR_COORD_BOUND     262144LL               /* 2^18 */
#define BREP_VKHLR_COORD_BOUND_U   262144ULL
#define BREP_VKHLR_COORD_SPAN_U    524288ULL              /* 2^19 */
#define BREP_VKHLR_CONE_BOUND      8192LL                 /* 2^13 */
#define BREP_VKHLR_CONE_BOUND_U    8192ULL
#define BREP_VKHLR_CONE_SPAN_U     16384ULL               /* 2^14 */
#define BREP_VKHLR_MID_DEN_LIMIT   1073741824ULL          /* 2^30 */
#define BREP_VKHLR_SPLIT_MAX_DEN   2305843009213693952ULL /* 2^61 */
#define BREP_VKHLR_MAX_DEN         4611686018427387904ULL /* 2^62 */
#define BREP_VKHLR_NO_OCCLUDER     0xFFFFFFFFFFFFFFFFULL

#define BREP_VKHLR_VIS_HIDDEN      0ULL
#define BREP_VKHLR_VIS_VISIBLE     1ULL

#define BREP_VKHLR_EDGE_SILH       1ULL
#define BREP_VKHLR_EDGE_CREASE_F   2ULL
#define BREP_VKHLR_EDGE_CREASE_B   3ULL
#define BREP_VKHLR_EDGE_QUAD_SILH  4ULL

#define BREP_VKHLR_FACE_BACK       0ULL
#define BREP_VKHLR_FACE_FRONT      1ULL
#define BREP_VKHLR_FACE_GRAZING    2ULL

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
    int64_t dx;
    int64_t dy;
    int64_t dz;
    int64_t s;
    int64_t pad0;
    int64_t pad1;
    int64_t pad2;
} BrepVkHlrCamera;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrCamera) == 128, "BrepVkHlrCamera must be 128 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCamera, ox) == 0, "BrepVkHlrCamera.ox");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCamera, ux) == 24, "BrepVkHlrCamera.ux");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCamera, vx) == 48, "BrepVkHlrCamera.vx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCamera, dx) == 72, "BrepVkHlrCamera.dx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCamera, s) == 96, "BrepVkHlrCamera.s");

typedef struct {
    int64_t x;
    int64_t y;
    int64_t z;
    int64_t pad;
} BrepVkHlrPt3;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrPt3) == 32, "BrepVkHlrPt3 must be 32 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrPt3, x) == 0, "BrepVkHlrPt3.x");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrPt3, y) == 8, "BrepVkHlrPt3.y");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrPt3, z) == 16, "BrepVkHlrPt3.z");

typedef struct {
    int64_t u;
    int64_t v;
    int64_t depth;
    int64_t s;
} BrepVkHlrProjPt;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrProjPt) == 32, "BrepVkHlrProjPt must be 32 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjPt, u) == 0, "BrepVkHlrProjPt.u");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjPt, v) == 8, "BrepVkHlrProjPt.v");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjPt, depth) == 16, "BrepVkHlrProjPt.depth");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjPt, s) == 24, "BrepVkHlrProjPt.s");

typedef struct {
    int64_t  u0;
    int64_t  v0;
    int64_t  z0;
    int64_t  u1;
    int64_t  v1;
    int64_t  z1;
    uint64_t edge_kind;
    uint64_t src_edge_id;
} BrepVkHlrProjEdge;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrProjEdge) == 64, "BrepVkHlrProjEdge must be 64 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjEdge, u0) == 0, "BrepVkHlrProjEdge.u0");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjEdge, u1) == 24, "BrepVkHlrProjEdge.u1");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjEdge, edge_kind) == 48, "BrepVkHlrProjEdge.kind");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjEdge, src_edge_id) == 56, "BrepVkHlrProjEdge.id");

typedef struct {
    BrepVkHlrProjEdge *edges;
    uint64_t           cap;
    uint64_t           count;
    uint64_t           pad;
} BrepVkHlrEdgeBuf;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrEdgeBuf) == 32, "BrepVkHlrEdgeBuf must be 32 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrEdgeBuf, edges) == 0, "BrepVkHlrEdgeBuf.edges");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrEdgeBuf, cap) == 8, "BrepVkHlrEdgeBuf.cap");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrEdgeBuf, count) == 16, "BrepVkHlrEdgeBuf.count");

typedef struct {
    int64_t x0;
    int64_t y0;
    int64_t z0;
    int64_t x1;
    int64_t y1;
    int64_t z1;
    int64_t nlx;
    int64_t nly;
    int64_t nlz;
    int64_t nrx;
    int64_t nry;
    int64_t nrz;
} BrepVkHlrPolyEdge;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrPolyEdge) == 96, "BrepVkHlrPolyEdge must be 96 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrPolyEdge, x0) == 0, "BrepVkHlrPolyEdge.x0");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrPolyEdge, nlx) == 48, "BrepVkHlrPolyEdge.nlx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrPolyEdge, nrx) == 72, "BrepVkHlrPolyEdge.nrx");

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
    uint64_t face_id;
    uint64_t pad0;
    uint64_t pad1;
} BrepVkHlrTri3;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrTri3) == 96, "BrepVkHlrTri3 must be 96 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrTri3, x0) == 0, "BrepVkHlrTri3.x0");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrTri3, x2) == 48, "BrepVkHlrTri3.x2");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrTri3, face_id) == 72, "BrepVkHlrTri3.face_id");

typedef struct {
    int64_t  ua;
    int64_t  va;
    int64_t  za;
    int64_t  ub;
    int64_t  vb;
    int64_t  zb;
    int64_t  uc;
    int64_t  vc;
    int64_t  zc;
    int64_t  area2;
    uint64_t face_id;
    uint64_t pad;
} BrepVkHlrProjTri;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrProjTri) == 96, "BrepVkHlrProjTri must be 96 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjTri, ua) == 0, "BrepVkHlrProjTri.ua");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjTri, area2) == 72, "BrepVkHlrProjTri.area2");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrProjTri, face_id) == 80, "BrepVkHlrProjTri.face_id");

typedef struct {
    uint64_t p;
    uint64_t q;
} BrepVkHlrSplitParam;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrSplitParam) == 16, "BrepVkHlrSplitParam must be 16 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSplitParam, p) == 0, "BrepVkHlrSplitParam.p");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSplitParam, q) == 8, "BrepVkHlrSplitParam.q");

typedef struct {
    int64_t  u0;
    int64_t  v0;
    int64_t  u1;
    int64_t  v1;
    uint64_t p0;
    uint64_t q0;
    uint64_t p1;
    uint64_t q1;
    uint64_t vis_flag;
    uint64_t edge_kind;
    uint64_t occluder_id;
    uint64_t src_edge_id;
} BrepVkHlrOutSeg;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrOutSeg) == 96, "BrepVkHlrOutSeg must be 96 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrOutSeg, u0) == 0, "BrepVkHlrOutSeg.u0");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrOutSeg, p0) == 32, "BrepVkHlrOutSeg.p0");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrOutSeg, vis_flag) == 64, "BrepVkHlrOutSeg.vis_flag");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrOutSeg, occluder_id) == 80, "BrepVkHlrOutSeg.occ");

typedef struct {
    int64_t cx;
    int64_t cy;
    int64_t cz;
    int64_t ax;
    int64_t ay;
    int64_t az;
    int64_t radius;
    int64_t pad;
} BrepVkHlrCylIn;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrCylIn) == 64, "BrepVkHlrCylIn must be 64 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCylIn, radius) == 48, "BrepVkHlrCylIn.radius");

typedef struct {
    uint64_t has_silh;
    int64_t  tx;
    int64_t  ty;
    int64_t  tz;
    int64_t  cu;
    int64_t  cv;
    int64_t  cz;
    int64_t  au;
    int64_t  av;
    int64_t  az;
    int64_t  tu;
    int64_t  tv;
    int64_t  radius;
    int64_t  cam_s;
    int64_t  pad0;
    int64_t  pad1;
} BrepVkHlrCylSilhOut;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrCylSilhOut) == 128, "BrepVkHlrCylSilhOut must be 128 B");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCylSilhOut, tx) == 8, "BrepVkHlrCylSilhOut.tx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCylSilhOut, tu) == 80, "BrepVkHlrCylSilhOut.tu");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCylSilhOut, cam_s) == 104, "BrepVkHlrCylSilhOut.cam_s");

typedef struct {
    int64_t cx;
    int64_t cy;
    int64_t cz;
    int64_t radius;
} BrepVkHlrSphereIn;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrSphereIn) == 32, "BrepVkHlrSphereIn must be 32 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSphereIn, radius) == 24, "BrepVkHlrSphereIn.radius");

typedef struct {
    int64_t cu;
    int64_t cv;
    int64_t cz;
    int64_t r_scaled;
    int64_t radius;
    int64_t cam_s;
    int64_t pad0;
    int64_t pad1;
} BrepVkHlrSphereSilhOut;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrSphereSilhOut) == 64, "BrepVkHlrSphereSilhOut 64 B");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSphereSilhOut, r_scaled) == 24, "BrepVkHlrSphere.r_sc");

typedef struct {
    int64_t vx;
    int64_t vy;
    int64_t vz;
    int64_t ax;
    int64_t ay;
    int64_t az;
    int64_t r_base;
    int64_t h_cone;
} BrepVkHlrConeIn;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrConeIn) == 64, "BrepVkHlrConeIn must be 64 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrConeIn, h_cone) == 56, "BrepVkHlrConeIn.h_cone");

typedef struct {
    uint64_t n_gen;
    int64_t  tx;
    int64_t  ty;
    int64_t  tz;
    int64_t  da;
    uint64_t cross_norm_sq;
    int64_t  vu;
    int64_t  vv;
    int64_t  vz;
    int64_t  au;
    int64_t  av;
    int64_t  az;
} BrepVkHlrConeSilhOut;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrConeSilhOut) == 96, "BrepVkHlrConeSilhOut must be 96 B");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrConeSilhOut, cross_norm_sq) == 40, "BrepVkHlrCone.cn2");

typedef struct {
    const BrepVkHlrTri3     *tris;
    uint64_t                 n_tris;
    const BrepVkHlrPolyEdge *edges;
    uint64_t                 n_edges;
    uint64_t                 include_creases;
    uint64_t                 include_hidden;
    uint64_t                 pad0;
    uint64_t                 pad1;
} BrepVkHlrSceneIn;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrSceneIn) == 64, "BrepVkHlrSceneIn must be 64 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSceneIn, include_creases) == 32, "SceneIn.creases");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSceneIn, include_hidden) == 40, "SceneIn.hidden");

typedef struct {
    BrepVkHlrProjTri    *proj_tris;
    uint64_t             cap_tris;
    uint64_t             n_front_tris;
    uint64_t             scratch_n_splits;
    BrepVkHlrEdgeBuf     edge_buf;
    BrepVkHlrSplitParam *splits;
    uint64_t             cap_splits;
    uint64_t             scratch_occ_id;
    uint64_t             pad;
} BrepVkHlrWorkspace;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrWorkspace) == 96, "BrepVkHlrWorkspace must be 96 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrWorkspace, n_front_tris) == 16, "Workspace.n_front");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrWorkspace, edge_buf) == 32, "Workspace.edge_buf");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrWorkspace, splits) == 64, "Workspace.splits");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrWorkspace, scratch_occ_id) == 80, "Workspace.occ");

typedef struct {
    BrepVkHlrOutSeg *segs;
    uint64_t         cap_segs;
    uint64_t         n_segs;
    uint64_t         n_visible;
} BrepVkHlrOutBuf;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrOutBuf) == 32, "BrepVkHlrOutBuf must be 32 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrOutBuf, n_segs) == 16, "BrepVkHlrOutBuf.n_segs");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrOutBuf, n_visible) == 24, "BrepVkHlrOutBuf.n_visible");

/* Stage V5b / Track D Curved Analytic HLR v2 types (100% additive; V1 ABI untouched). */
#define BREP_VKHLR_SURF_PLANE         0u
#define BREP_VKHLR_SURF_CYLINDER      1u
#define BREP_VKHLR_SURF_CONE          2u
#define BREP_VKHLR_SURF_SPHERE        3u
#define BREP_VKHLR_SURF_TORUS         4u

#define BREP_VKHLR_V2_COORD_BOUND     1024LL
#define BREP_VKHLR_V2_DIR_BOUND       64LL
#define BREP_VKHLR_V2_SCALE_MAX       64ULL
#define BREP_VKHLR_V2_RAD_MAX         256LL
#define BREP_VKHLR_V2_TNUM_MAX        4096ULL
#define BREP_VKHLR_V2_TDEN_MAX        64ULL
#define BREP_VKHLR_V2_SLAB_BOUND      524288LL

#define BREP_VKHLR_SILH_END_ON        0ULL
#define BREP_VKHLR_SILH_CYL_LINES     1ULL
#define BREP_VKHLR_SILH_CONE_LINES    2ULL
#define BREP_VKHLR_SILH_SPHERE_CIRCLE 3ULL
#define BREP_VKHLR_SILH_TORUS_AXIAL   4ULL
#define BREP_VKHLR_SILH_TORUS_GENERAL 5ULL

/* 128-byte analytic surface (BYTE-FOR-BYTE ABI-identical to BrepVkabSurf). */
typedef struct {
    uint32_t surf_id;
    uint32_t kind;
    uint64_t frame_scale;
    int64_t  cx;
    int64_t  cy;
    int64_t  cz;
    int64_t  ux;
    int64_t  uy;
    int64_t  uz;
    int64_t  vx;
    int64_t  vy;
    int64_t  vz;
    int64_t  wx;
    int64_t  wy;
    int64_t  wz;
    int64_t  r1;
    int64_t  r2;
} BrepVkHlrSurf;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrSurf) == 128, "BrepVkHlrSurf must be 128 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSurf, kind) == 4, "BrepVkHlrSurf.kind");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSurf, frame_scale) == 8, "BrepVkHlrSurf.frame_scale");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSurf, cx) == 16, "BrepVkHlrSurf.cx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSurf, wx) == 88, "BrepVkHlrSurf.wx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrSurf, r2) == 120, "BrepVkHlrSurf.r2");

typedef struct {
    uint64_t silh_kind;
    uint64_t n_gen;
    int64_t  gx;
    int64_t  gy;
    int64_t  gz;
    int64_t  du;
    int64_t  dv;
    int64_t  dw;
    uint64_t rho_d_sq;
    int64_t  r_outer;
    int64_t  r_inner;
    int64_t  plane_nx;
    int64_t  plane_ny;
    int64_t  plane_nz;
    uint64_t frame_scale;
    uint64_t pad;
} BrepVkHlrCurvedSilhOut;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrCurvedSilhOut) == 128, "CurvedSilhOut must be 128 B");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCurvedSilhOut, gx) == 16, "CurvedSilhOut.gx");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCurvedSilhOut, rho_d_sq) == 64, "CurvedSilhOut.rho");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrCurvedSilhOut, plane_nx) == 88, "CurvedSilhOut.pnx");

typedef struct {
    int64_t  ox;
    int64_t  oy;
    int64_t  oz;
    int64_t  dx;
    int64_t  dy;
    int64_t  dz;
    uint64_t t_num;
    uint64_t t_den;
    uint64_t has_slab;
    int64_t  z_lo;
    int64_t  z_hi;
    uint64_t pad;
} BrepVkHlrRayOccIn;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrRayOccIn) == 96, "BrepVkHlrRayOccIn must be 96 bytes");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrRayOccIn, t_num) == 48, "BrepVkHlrRayOccIn.t_num");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrRayOccIn, has_slab) == 64, "RayOccIn.has_slab");

typedef struct {
    uint64_t occluded;
    uint64_t surf_kind;
    int64_t  coef_a;
    int64_t  coef_b;
    int64_t  coef_c;
    uint64_t disc_neg;
    uint64_t n_roots;
    uint64_t pad;
} BrepVkHlrRayOccOut;

BREP_VKHLR_STATIC_ASSERT(sizeof(BrepVkHlrRayOccOut) == 64, "BrepVkHlrRayOccOut must be 64 B");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrRayOccOut, coef_a) == 16, "RayOccOut.coef_a");
BREP_VKHLR_STATIC_ASSERT(offsetof(BrepVkHlrRayOccOut, disc_neg) == 40, "RayOccOut.disc_neg");

#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_HLR)
#define BREP_VKHLR_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKHLR_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_HLR) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern uint64_t leanqbe_brep_vkhlr_cmp_mul_u64(
    uint64_t a, uint64_t b, uint64_t c, uint64_t d) BREP_VKHLR_WEAK_ATTR;
/* Requires x > INT64_MIN && y > INT64_MIN. Returns 0 (<0), 1 (=0), or 2 (>0). */
extern uint64_t leanqbe_brep_vkhlr_sign_lin2(
    uint64_t a, int64_t x, uint64_t b, int64_t y) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_check_camera(
    const BrepVkHlrCamera *cam) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_classify_face(
    const BrepVkHlrCamera *cam, int64_t nx, int64_t ny, int64_t nz) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_project_pt(
    const BrepVkHlrCamera *cam, const BrepVkHlrPt3 *pt,
    BrepVkHlrProjPt *out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_project_edge_seg(
    const BrepVkHlrCamera *cam, const BrepVkHlrPt3 *p0, const BrepVkHlrPt3 *p1,
    uint64_t edge_kind, BrepVkHlrProjEdge *out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_project_front_tris(
    const BrepVkHlrCamera *cam, const BrepVkHlrTri3 *tris, uint64_t n_tris,
    BrepVkHlrProjTri *out_tris, uint64_t cap_tris, uint64_t *n_out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_emit_poly_silh_edges(
    const BrepVkHlrCamera *cam, const BrepVkHlrPolyEdge *edges, uint64_t n_edges,
    uint64_t mode, BrepVkHlrEdgeBuf *out_buf) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_emit_cyl_silh(
    const BrepVkHlrCamera *cam, const BrepVkHlrCylIn *cyl,
    BrepVkHlrCylSilhOut *out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_emit_sphere_silh(
    const BrepVkHlrCamera *cam, const BrepVkHlrSphereIn *sph,
    BrepVkHlrSphereSilhOut *out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_emit_cone_silh(
    const BrepVkHlrCamera *cam, const BrepVkHlrConeIn *cone,
    BrepVkHlrConeSilhOut *out) BREP_VKHLR_WEAK_ATTR;
/* Returns 1 (crossed, writes out_param), 0 (no crossing), or 6 (|coord| > 2^18). */
extern uint64_t leanqbe_brep_vkhlr_seg_cross_param(
    const BrepVkHlrProjEdge *edge, int64_t cu0, int64_t cv0, int64_t cu1, int64_t cv1,
    BrepVkHlrSplitParam *out_param) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_sort_splits(
    BrepVkHlrSplitParam *splits, uint64_t *n_inout) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_split_edge_by_occluders(
    const BrepVkHlrProjEdge *edge, const BrepVkHlrProjTri *tris, uint64_t n_tris,
    BrepVkHlrSplitParam *splits, uint64_t cap_splits, uint64_t *n_out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_ray_hits_tri_front(
    const BrepVkHlrProjEdge *edge, uint64_t p_num, uint64_t q_den,
    const BrepVkHlrProjTri *tri) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_classify_segment_vis(
    const BrepVkHlrProjEdge *edge, const BrepVkHlrSplitParam *sp0,
    const BrepVkHlrSplitParam *sp1, const BrepVkHlrProjTri *tris, uint64_t n_tris,
    uint64_t *occ_id_out) BREP_VKHLR_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkhlr_run_hlr(
    const BrepVkHlrCamera *cam, const BrepVkHlrSceneIn *scene,
    BrepVkHlrWorkspace *ws, BrepVkHlrOutBuf *out_buf) BREP_VKHLR_WEAK_ATTR;
/*
 * V2 Export 18: Curved analytic surface silhouette generator & orthogonality certifier.
 * Preconditions:
 *   - `d_view` points to a readable 32-byte `BrepVkHlrPt3` (nonzero, `|x|,|y|,|z| <= 64`).
 *   - `surf` points to a readable 128-byte `BrepVkHlrSurf` (ABI-identical to `BrepVkabSurf`,
 *     `kind in {CYLINDER=1, CONE=2, SPHERE=3, TORUS=4}`, valid orthonormal frame & radii).
 *   - `out` points to a writable 128-byte `BrepVkHlrCurvedSilhOut` disjoint from inputs.
 * Postconditions / Return codes:
 *   - `BREP_VKHLR_OK (1)`: writes exact silhouette classification (`silh_kind`, `n_gen`,
 *     orthogonal generator `g = W x d_view` with `dot(g, d_view) = dot(g, W) = 0`, view
 *     projections `(du, dv, dw)`, `rho_d_sq`, outer/inner radii, and silhouette plane normal).
 *   - `BREP_VKHLR_ERR_CERT_FAIL (6)`: invalid/zero view direction, plane kind, or invalid surface.
 */
extern uint64_t leanqbe_brep_vkhlr_curved_silhouette(
    const BrepVkHlrPt3 *d_view, const BrepVkHlrSurf *surf,
    BrepVkHlrCurvedSilhOut *out) BREP_VKHLR_WEAK_ATTR;

/*
 * V2 Export 19: Exact rational 3D view-ray vs analytic surface occlusion classifier.
 * Preconditions:
 *   - `ray` points to a readable 96-byte `BrepVkHlrRayOccIn` (nonzero direction `|dx..dz| <= 64`,
 *     `|ox..oz| <= 1024`, `1 <= t_num <= 4096`, `1 <= t_den <= 64`, optional axial slab
 *     `has_slab in {0, 1}` with `z_lo <= z_hi`, `|z_lo|, |z_hi| <= 524288`).
 *   - `surf` points to a readable 128-byte `BrepVkHlrSurf` (`kind in {PLANE=0..TORUS=4}`).
 *   - `out` points to a writable 64-byte `BrepVkHlrRayOccOut` disjoint from inputs.
 * Postconditions / Return codes:
 *   - `BREP_VKHLR_OK (1)`: writes occlusion flag (`occluded in {0, 1}`), `surf_kind`, exact
 *     integer quadratic coefficients `(coef_a, coef_b, coef_c)`, `disc_neg`, and `n_roots`:
 *       * `PLANE..SPHERE (0..3)`: exact IFF soundness & completeness (`occluded == 1` iff
 *         there exists `0 < t_hit < t_num / t_den` inside the axial slab with `F(R(t_hit)) = 0`).
 *       * `TORUS (4)`: exact outer bounding-cylinder `rho^2 = (R+r)^2` miss rejection (`disc_neg`
 *         / no roots outside `[0, t_target]`) plus exact equatorial `lz = 0` annulus `[R-r, R+r]`
 *         crossing check (sound sufficient/bounding occlusion certificate, not general quartic IFF).
 *   - `BREP_VKHLR_ERR_CERT_FAIL (6)`: invalid ray, slab bounds, or surface descriptor.
 */
extern uint64_t leanqbe_brep_vkhlr_ray_quadric_occlude(
    const BrepVkHlrRayOccIn *ray, const BrepVkHlrSurf *surf,
    BrepVkHlrRayOccOut *out) BREP_VKHLR_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_HLR_PROTO_H */
