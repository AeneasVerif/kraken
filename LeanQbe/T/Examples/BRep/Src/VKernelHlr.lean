/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage V5a Pure-GPR Exact 2D Analytical HLR & Occlusion Producer (`BRep/Src/VKernelHlr.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero stack allocas, `<= 6` GPR args/fn Extended C0
kernel (`17` functions):
1. `brep_vkhlr_cmp_mul_u64`: exact 128-bit unsigned product comparison `a*b` vs `c*d`.
2. `brep_vkhlr_sign_lin2`: exact sign of `a*x + b*y` (`0 = neg, 1 = zero, 2 = pos`).
3. `brep_vkhlr_check_camera`: exact right-handed scaled orthogonal camera validator.
4. `brep_vkhlr_classify_face`: exact face orientation classifier (`FRONT/GRAZING/BACK`).
5. `brep_vkhlr_project_pt`: exact integer 3D->2D orthographic point projector.
6. `brep_vkhlr_project_edge_seg`: exact 3D->2D edge segment projector.
7. `brep_vkhlr_project_front_tris`: exact front-facing (`area2 > 0`) triangle projector & filter.
8. `brep_vkhlr_emit_poly_silh_edges`: exact polyhedral silhouette & sharp crease extractor.
9. `brep_vkhlr_emit_cyl_silh`: exact cylinder silhouette generator (`t = a x d`).
10. `brep_vkhlr_emit_sphere_silh`: exact sphere silhouette circle generator.
11. `brep_vkhlr_emit_cone_silh`: exact cone silhouette discriminant generator (`0/1/2` lines).
12. `brep_vkhlr_seg_cross_param`: exact 2D open-edge vs closed-segment crossing `t = p / q`.
13. `brep_vkhlr_sort_splits`: exact in-place rational sort + deduplication (`t_0 < ... < t_{m-1}`).
14. `brep_vkhlr_split_edge_by_occluders`: exact 2D edge splitter against all occluder edges.
15. `brep_vkhlr_ray_hits_tri_front`: exact cleared-denominator midpoint ray-triangle occlusion.
16. `brep_vkhlr_classify_segment_vis`: exact sub-segment visibility & occluder witness classifier.
17. `brep_vkhlr_run_hlr`: end-to-end pure-GPR 2D Analytical HLR & occlusion producer.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelHlr

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkernel_hlr_types.h" "
#ifndef LEANQBE_BREP_VKERNEL_HLR_TYPES_H
#define LEANQBE_BREP_VKERNEL_HLR_TYPES_H

#include \"brep_types.h\"

/* Exact overflow-free bounds matching Ref/VKernelHlr.lean */
#define BREP_VKHLR_MAX_COUNT       0x03FFFFFFULL
#define BREP_VKHLR_COORD_BOUND     262144ULL              /* 2^18 */
#define BREP_VKHLR_COORD_SPAN      524288ULL              /* 2^19 */
#define BREP_VKHLR_CONE_BOUND      8192ULL                /* 2^13 */
#define BREP_VKHLR_CONE_SPAN       16384ULL               /* 2^14 */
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

/* 128-byte LP64 ABI-locked right-handed scaled orthographic camera frame. */
typedef struct {
  i64 ox;
  i64 oy;
  i64 oz;
  i64 ux;
  i64 uy;
  i64 uz;
  i64 vx;
  i64 vy;
  i64 vz;
  i64 dx;
  i64 dy;
  i64 dz;
  i64 s;
  i64 pad0;
  i64 pad1;
  i64 pad2;
} BrepVkHlrCamera;

_Static_assert(sizeof(BrepVkHlrCamera) == 128, \"BrepVkHlrCamera must be 128 bytes\");
_Static_assert(offsetof(BrepVkHlrCamera, ox) == 0, \"BrepVkHlrCamera.ox\");
_Static_assert(offsetof(BrepVkHlrCamera, ux) == 24, \"BrepVkHlrCamera.ux\");
_Static_assert(offsetof(BrepVkHlrCamera, vx) == 48, \"BrepVkHlrCamera.vx\");
_Static_assert(offsetof(BrepVkHlrCamera, dx) == 72, \"BrepVkHlrCamera.dx\");
_Static_assert(offsetof(BrepVkHlrCamera, s) == 96, \"BrepVkHlrCamera.s\");

/* 32-byte 3D integer point. */
typedef struct {
  i64 x;
  i64 y;
  i64 z;
  i64 pad;
} BrepVkHlrPt3;

_Static_assert(sizeof(BrepVkHlrPt3) == 32, \"BrepVkHlrPt3 must be 32 bytes\");
_Static_assert(offsetof(BrepVkHlrPt3, x) == 0, \"BrepVkHlrPt3.x\");
_Static_assert(offsetof(BrepVkHlrPt3, y) == 8, \"BrepVkHlrPt3.y\");
_Static_assert(offsetof(BrepVkHlrPt3, z) == 16, \"BrepVkHlrPt3.z\");

/* 32-byte projected 2D point + depth + scale. */
typedef struct {
  i64 u;
  i64 v;
  i64 depth;
  i64 s;
} BrepVkHlrProjPt;

_Static_assert(sizeof(BrepVkHlrProjPt) == 32, \"BrepVkHlrProjPt must be 32 bytes\");
_Static_assert(offsetof(BrepVkHlrProjPt, u) == 0, \"BrepVkHlrProjPt.u\");
_Static_assert(offsetof(BrepVkHlrProjPt, v) == 8, \"BrepVkHlrProjPt.v\");
_Static_assert(offsetof(BrepVkHlrProjPt, depth) == 16, \"BrepVkHlrProjPt.depth\");
_Static_assert(offsetof(BrepVkHlrProjPt, s) == 24, \"BrepVkHlrProjPt.s\");

/* 64-byte projected 2D edge segment. */
typedef struct {
  i64 u0;
  i64 v0;
  i64 z0;
  i64 u1;
  i64 v1;
  i64 z1;
  u64 edge_kind;
  u64 src_edge_id;
} BrepVkHlrProjEdge;

_Static_assert(sizeof(BrepVkHlrProjEdge) == 64, \"BrepVkHlrProjEdge must be 64 bytes\");
_Static_assert(offsetof(BrepVkHlrProjEdge, u0) == 0, \"BrepVkHlrProjEdge.u0\");
_Static_assert(offsetof(BrepVkHlrProjEdge, u1) == 24, \"BrepVkHlrProjEdge.u1\");
_Static_assert(offsetof(BrepVkHlrProjEdge, edge_kind) == 48, \"BrepVkHlrProjEdge.edge_kind\");
_Static_assert(offsetof(BrepVkHlrProjEdge, src_edge_id) == 56, \"BrepVkHlrProjEdge.src_edge_id\");

/* 32-byte projected edge output buffer header. */
typedef struct {
  BrepVkHlrProjEdge *edges;
  u64                cap;
  u64                count;
  u64                pad;
} BrepVkHlrEdgeBuf;

_Static_assert(sizeof(BrepVkHlrEdgeBuf) == 32, \"BrepVkHlrEdgeBuf must be 32 bytes\");
_Static_assert(offsetof(BrepVkHlrEdgeBuf, edges) == 0, \"BrepVkHlrEdgeBuf.edges\");
_Static_assert(offsetof(BrepVkHlrEdgeBuf, cap) == 8, \"BrepVkHlrEdgeBuf.cap\");
_Static_assert(offsetof(BrepVkHlrEdgeBuf, count) == 16, \"BrepVkHlrEdgeBuf.count\");

/* 96-byte 3D polyhedral edge with adjacent outward face normals. */
typedef struct {
  i64 x0;
  i64 y0;
  i64 z0;
  i64 x1;
  i64 y1;
  i64 z1;
  i64 nlx;
  i64 nly;
  i64 nlz;
  i64 nrx;
  i64 nry;
  i64 nrz;
} BrepVkHlrPolyEdge;

_Static_assert(sizeof(BrepVkHlrPolyEdge) == 96, \"BrepVkHlrPolyEdge must be 96 bytes\");
_Static_assert(offsetof(BrepVkHlrPolyEdge, x0) == 0, \"BrepVkHlrPolyEdge.x0\");
_Static_assert(offsetof(BrepVkHlrPolyEdge, nlx) == 48, \"BrepVkHlrPolyEdge.nlx\");
_Static_assert(offsetof(BrepVkHlrPolyEdge, nrx) == 72, \"BrepVkHlrPolyEdge.nrx\");

/* 96-byte 3D occluder triangle. */
typedef struct {
  i64 x0;
  i64 y0;
  i64 z0;
  i64 x1;
  i64 y1;
  i64 z1;
  i64 x2;
  i64 y2;
  i64 z2;
  u64 face_id;
  u64 pad0;
  u64 pad1;
} BrepVkHlrTri3;

_Static_assert(sizeof(BrepVkHlrTri3) == 96, \"BrepVkHlrTri3 must be 96 bytes\");
_Static_assert(offsetof(BrepVkHlrTri3, x0) == 0, \"BrepVkHlrTri3.x0\");
_Static_assert(offsetof(BrepVkHlrTri3, x2) == 48, \"BrepVkHlrTri3.x2\");
_Static_assert(offsetof(BrepVkHlrTri3, face_id) == 72, \"BrepVkHlrTri3.face_id\");

/* 96-byte projected front-facing occluder triangle (area2 > 0). */
typedef struct {
  i64 ua;
  i64 va;
  i64 za;
  i64 ub;
  i64 vb;
  i64 zb;
  i64 uc;
  i64 vc;
  i64 zc;
  i64 area2;
  u64 face_id;
  u64 pad;
} BrepVkHlrProjTri;

_Static_assert(sizeof(BrepVkHlrProjTri) == 96, \"BrepVkHlrProjTri must be 96 bytes\");
_Static_assert(offsetof(BrepVkHlrProjTri, ua) == 0, \"BrepVkHlrProjTri.ua\");
_Static_assert(offsetof(BrepVkHlrProjTri, area2) == 72, \"BrepVkHlrProjTri.area2\");
_Static_assert(offsetof(BrepVkHlrProjTri, face_id) == 80, \"BrepVkHlrProjTri.face_id\");

/* 16-byte exact rational split parameter t = p / q. */
typedef struct {
  u64 p;
  u64 q;
} BrepVkHlrSplitParam;

_Static_assert(sizeof(BrepVkHlrSplitParam) == 16, \"BrepVkHlrSplitParam must be 16 bytes\");
_Static_assert(offsetof(BrepVkHlrSplitParam, p) == 0, \"BrepVkHlrSplitParam.p\");
_Static_assert(offsetof(BrepVkHlrSplitParam, q) == 8, \"BrepVkHlrSplitParam.q\");

/* 96-byte classified 2D HLR output segment ready for SVG/DXF export. */
typedef struct {
  i64 u0;
  i64 v0;
  i64 u1;
  i64 v1;
  u64 p0;
  u64 q0;
  u64 p1;
  u64 q1;
  u64 vis_flag;
  u64 edge_kind;
  u64 occluder_id;
  u64 src_edge_id;
} BrepVkHlrOutSeg;

_Static_assert(sizeof(BrepVkHlrOutSeg) == 96, \"BrepVkHlrOutSeg must be 96 bytes\");
_Static_assert(offsetof(BrepVkHlrOutSeg, u0) == 0, \"BrepVkHlrOutSeg.u0\");
_Static_assert(offsetof(BrepVkHlrOutSeg, p0) == 32, \"BrepVkHlrOutSeg.p0\");
_Static_assert(offsetof(BrepVkHlrOutSeg, vis_flag) == 64, \"BrepVkHlrOutSeg.vis_flag\");
_Static_assert(offsetof(BrepVkHlrOutSeg, occluder_id) == 80, \"BrepVkHlrOutSeg.occluder_id\");

/* 64-byte cylinder input & 128-byte cylinder silhouette output. */
typedef struct {
  i64 cx;
  i64 cy;
  i64 cz;
  i64 ax;
  i64 ay;
  i64 az;
  i64 radius;
  i64 pad;
} BrepVkHlrCylIn;

_Static_assert(sizeof(BrepVkHlrCylIn) == 64, \"BrepVkHlrCylIn must be 64 bytes\");
_Static_assert(offsetof(BrepVkHlrCylIn, radius) == 48, \"BrepVkHlrCylIn.radius\");

typedef struct {
  u64 has_silh;
  i64 tx;
  i64 ty;
  i64 tz;
  i64 cu;
  i64 cv;
  i64 cz;
  i64 au;
  i64 av;
  i64 az;
  i64 tu;
  i64 tv;
  i64 radius;
  i64 cam_s;
  i64 pad0;
  i64 pad1;
} BrepVkHlrCylSilhOut;

_Static_assert(sizeof(BrepVkHlrCylSilhOut) == 128, \"BrepVkHlrCylSilhOut must be 128 bytes\");
_Static_assert(offsetof(BrepVkHlrCylSilhOut, tx) == 8, \"BrepVkHlrCylSilhOut.tx\");
_Static_assert(offsetof(BrepVkHlrCylSilhOut, tu) == 80, \"BrepVkHlrCylSilhOut.tu\");
_Static_assert(offsetof(BrepVkHlrCylSilhOut, cam_s) == 104, \"BrepVkHlrCylSilhOut.cam_s\");

/* 32-byte sphere input & 64-byte sphere silhouette output. */
typedef struct {
  i64 cx;
  i64 cy;
  i64 cz;
  i64 radius;
} BrepVkHlrSphereIn;

_Static_assert(sizeof(BrepVkHlrSphereIn) == 32, \"BrepVkHlrSphereIn must be 32 bytes\");
_Static_assert(offsetof(BrepVkHlrSphereIn, radius) == 24, \"BrepVkHlrSphereIn.radius\");

typedef struct {
  i64 cu;
  i64 cv;
  i64 cz;
  i64 r_scaled;
  i64 radius;
  i64 cam_s;
  i64 pad0;
  i64 pad1;
} BrepVkHlrSphereSilhOut;

_Static_assert(sizeof(BrepVkHlrSphereSilhOut) == 64, \"BrepVkHlrSphereSilhOut must be 64 bytes\");
_Static_assert(offsetof(BrepVkHlrSphereSilhOut, r_scaled) == 24, \"BrepVkHlrSphereSilhOut.r_sc\");

/* 64-byte cone input & 96-byte cone silhouette output. */
typedef struct {
  i64 vx;
  i64 vy;
  i64 vz;
  i64 ax;
  i64 ay;
  i64 az;
  i64 r_base;
  i64 h_cone;
} BrepVkHlrConeIn;

_Static_assert(sizeof(BrepVkHlrConeIn) == 64, \"BrepVkHlrConeIn must be 64 bytes\");
_Static_assert(offsetof(BrepVkHlrConeIn, h_cone) == 56, \"BrepVkHlrConeIn.h_cone\");

typedef struct {
  u64 n_gen;
  i64 tx;
  i64 ty;
  i64 tz;
  i64 da;
  u64 cross_norm_sq;
  i64 vu;
  i64 vv;
  i64 vz;
  i64 au;
  i64 av;
  i64 az;
} BrepVkHlrConeSilhOut;

_Static_assert(sizeof(BrepVkHlrConeSilhOut) == 96, \"BrepVkHlrConeSilhOut must be 96 bytes\");
_Static_assert(offsetof(BrepVkHlrConeSilhOut, cross_norm_sq) == 40, \"BrepVkHlrConeSilhOut.cn2\");

/* 64-byte read-only scene descriptor, 96-byte caller workspace, 32-byte output buffer. */
typedef struct {
  const BrepVkHlrTri3     *tris;
  u64                      n_tris;
  const BrepVkHlrPolyEdge *edges;
  u64                      n_edges;
  u64                      include_creases;
  u64                      include_hidden;
  u64                      pad0;
  u64                      pad1;
} BrepVkHlrSceneIn;

_Static_assert(sizeof(BrepVkHlrSceneIn) == 64, \"BrepVkHlrSceneIn must be 64 bytes\");
_Static_assert(offsetof(BrepVkHlrSceneIn, include_creases) == 32, \"BrepVkHlrSceneIn.creases\");
_Static_assert(offsetof(BrepVkHlrSceneIn, include_hidden) == 40, \"BrepVkHlrSceneIn.hidden\");

typedef struct {
  BrepVkHlrProjTri    *proj_tris;
  u64                  cap_tris;
  u64                  n_front_tris;
  u64                  scratch_n_splits;
  BrepVkHlrEdgeBuf     edge_buf;
  BrepVkHlrSplitParam *splits;
  u64                  cap_splits;
  u64                  scratch_occ_id;
  u64                  pad;
} BrepVkHlrWorkspace;

_Static_assert(sizeof(BrepVkHlrWorkspace) == 96, \"BrepVkHlrWorkspace must be 96 bytes\");
_Static_assert(offsetof(BrepVkHlrWorkspace, n_front_tris) == 16, \"BrepVkHlrWorkspace.n_front\");
_Static_assert(offsetof(BrepVkHlrWorkspace, edge_buf) == 32, \"BrepVkHlrWorkspace.edge_buf\");
_Static_assert(offsetof(BrepVkHlrWorkspace, splits) == 64, \"BrepVkHlrWorkspace.splits\");
_Static_assert(offsetof(BrepVkHlrWorkspace, scratch_occ_id) == 80, \"BrepVkHlrWorkspace.occ\");

typedef struct {
  BrepVkHlrOutSeg *segs;
  u64              cap_segs;
  u64              n_segs;
  u64              n_visible;
} BrepVkHlrOutBuf;

_Static_assert(sizeof(BrepVkHlrOutBuf) == 32, \"BrepVkHlrOutBuf must be 32 bytes\");
_Static_assert(offsetof(BrepVkHlrOutBuf, n_segs) == 16, \"BrepVkHlrOutBuf.n_segs\");
_Static_assert(offsetof(BrepVkHlrOutBuf, n_visible) == 24, \"BrepVkHlrOutBuf.n_visible\");

#endif
"

brep_c0! brepVKernelHlr "
#include \"brep_vkernel_hlr_types.h\"

/* 1. Exact 128-bit unsigned product comparison a*b vs c*d: 1 (<), 2 (>), 0 (==). */
u64 brep_vkhlr_cmp_mul_u64(u64 a, u64 b, u64 c, u64 d) {
  u64 a0 = a & 0xFFFFFFFFULL;
  u64 a1 = a >> 32ULL;
  u64 b0 = b & 0xFFFFFFFFULL;
  u64 b1 = b >> 32ULL;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid1 = (p00 >> 32ULL) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  u64 alo = (p00 & 0xFFFFFFFFULL) | (mid1 << 32ULL);
  u64 ahi = p11 + (p01 >> 32ULL) + (p10 >> 32ULL) + (mid1 >> 32ULL);

  u64 c0 = c & 0xFFFFFFFFULL;
  u64 c1 = c >> 32ULL;
  u64 d0 = d & 0xFFFFFFFFULL;
  u64 d1 = d >> 32ULL;
  u64 q00 = c0 * d0;
  u64 q01 = c0 * d1;
  u64 q10 = c1 * d0;
  u64 q11 = c1 * d1;
  u64 mid2 = (q00 >> 32ULL) + (q01 & 0xFFFFFFFFULL) + (q10 & 0xFFFFFFFFULL);
  u64 clo = (q00 & 0xFFFFFFFFULL) | (mid2 << 32ULL);
  u64 chi = q11 + (q01 >> 32ULL) + (q10 >> 32ULL) + (mid2 >> 32ULL);

  if (ahi < chi) return 1ULL;
  if (ahi > chi) return 2ULL;
  if (alo < clo) return 1ULL;
  if (alo > clo) return 2ULL;
  return 0ULL;
}

/* 2. Exact sign of a*x + b*y (a,b: u64; x,y > INT64_MIN): 0 (<0), 1 (==0), 2 (>0). */
u64 brep_vkhlr_sign_lin2(u64 a, i64 x, u64 b, i64 y) {
  if (x >= 0LL && y >= 0LL) {
    if ((a != 0ULL && x != 0LL) || (b != 0ULL && y != 0LL)) return 2ULL;
    return 1ULL;
  }
  if (x <= 0LL && y <= 0LL) {
    if ((a != 0ULL && x != 0LL) || (b != 0ULL && y != 0LL)) return 0ULL;
    return 1ULL;
  }
  if (x > 0LL) {
    u64 ny = (u64)(0LL - y);
    u64 cmp = brep_vkhlr_cmp_mul_u64(a, (u64)x, b, ny);
    if (cmp == 2ULL) return 2ULL;
    if (cmp == 1ULL) return 0ULL;
    return 1ULL;
  }
  u64 nx = (u64)(0LL - x);
  u64 cmp = brep_vkhlr_cmp_mul_u64(b, (u64)y, a, nx);
  if (cmp == 2ULL) return 2ULL;
  if (cmp == 1ULL) return 0ULL;
  return 1ULL;
}

/* 3. Validate right-handed scaled orthogonal camera frame (M^T M = s^2 I, det = +s^3). */
u64 brep_vkhlr_check_camera(const BrepVkHlrCamera *cam) {
  i64 s = cam->s;
  if (s < 1LL || s > 262144LL) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  if (((u64)ox + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)oy + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)oz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ux + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)uy + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)uz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vy + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)dx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)dy + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)dz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 s2 = s * s;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_ERR_CERT_FAIL;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_ERR_CERT_FAIL;
  if (dx * dx + dy * dy + dz * dz != s2) return BREP_ERR_CERT_FAIL;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_ERR_CERT_FAIL;
  if (ux * dx + uy * dy + uz * dz != 0LL) return BREP_ERR_CERT_FAIL;
  if (vx * dx + vy * dy + vz * dz != 0LL) return BREP_ERR_CERT_FAIL;
  i64 c0 = vy * dz - vz * dy;
  i64 c1 = vx * dz - vz * dx;
  i64 c2 = vx * dy - vy * dx;
  i64 det = ux * c0 - uy * c1 + uz * c2;
  if (det != s2 * s) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 4. Classify face normal relative to camera view direction: 1 front, 2 grazing, 0 back, 6 err. */
u64 brep_vkhlr_classify_face(const BrepVkHlrCamera *cam, i64 nx, i64 ny, i64 nz) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (((u64)nx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ny + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)nz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)nx | (u64)ny | (u64)nz) == 0ULL) return BREP_ERR_CERT_FAIL;
  i64 dot = nx * cam->dx + ny * cam->dy + nz * cam->dz;
  if (dot > 0LL) return BREP_VKHLR_FACE_FRONT;
  if (dot == 0LL) return BREP_VKHLR_FACE_GRAZING;
  return BREP_VKHLR_FACE_BACK;
}

/* 5. Project 3D integer point to exact scaled camera coordinates (u, v, depth, s). */
u64 brep_vkhlr_project_pt(const BrepVkHlrCamera *cam, const BrepVkHlrPt3 *pt,
                          BrepVkHlrProjPt *out) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 x = pt->x;
  i64 y = pt->y;
  i64 z = pt->z;
  if (((u64)x + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  i64 s = cam->s;
  i64 rx = x - ox;
  i64 ry = y - oy;
  i64 rz = z - oz;
  out->u = ux * rx + uy * ry + uz * rz;
  out->v = vx * rx + vy * ry + vz * rz;
  out->depth = dx * rx + dy * ry + dz * rz;
  out->s = s;
  return BREP_OK;
}

/* 6. Project 3D edge segment to bounded 2D projected edge (|u, v, z| <= 2^18). */
u64 brep_vkhlr_project_edge_seg(const BrepVkHlrCamera *cam, const BrepVkHlrPt3 *p0,
                                const BrepVkHlrPt3 *p1, u64 edge_kind,
                                BrepVkHlrProjEdge *out) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 x0 = p0->x;
  i64 y0 = p0->y;
  i64 z0 = p0->z;
  i64 x1 = p1->x;
  i64 y1 = p1->y;
  i64 z1 = p1->z;
  if (((u64)x0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)x1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  i64 rx0 = x0 - ox;
  i64 ry0 = y0 - oy;
  i64 rz0 = z0 - oz;
  i64 u0 = ux * rx0 + uy * ry0 + uz * rz0;
  i64 v0 = vx * rx0 + vy * ry0 + vz * rz0;
  i64 d0 = dx * rx0 + dy * ry0 + dz * rz0;
  i64 rx1 = x1 - ox;
  i64 ry1 = y1 - oy;
  i64 rz1 = z1 - oz;
  i64 u1 = ux * rx1 + uy * ry1 + uz * rz1;
  i64 v1 = vx * rx1 + vy * ry1 + vz * rz1;
  i64 d1 = dx * rx1 + dy * ry1 + dz * rz1;
  if (((u64)u0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)d0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)u1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)d1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  out->u0 = u0;
  out->v0 = v0;
  out->z0 = d0;
  out->u1 = u1;
  out->v1 = v1;
  out->z1 = d1;
  out->edge_kind = edge_kind;
  out->src_edge_id = 0ULL;
  return BREP_OK;
}

/* 7. Project 3D occluder triangles and filter strictly front-facing (area2 > 0) triangles. */
u64 brep_vkhlr_project_front_tris(const BrepVkHlrCamera *cam, const BrepVkHlrTri3 *tris,
                                  u64 n_tris, BrepVkHlrProjTri *out_tris, u64 cap_tris,
                                  u64 *n_out) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (n_tris > BREP_VKHLR_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  u64 cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_tris) {
    i64 x0 = tris[i].x0;
    i64 y0 = tris[i].y0;
    i64 z0 = tris[i].z0;
    i64 x1 = tris[i].x1;
    i64 y1 = tris[i].y1;
    i64 z1 = tris[i].z1;
    i64 x2 = tris[i].x2;
    i64 y2 = tris[i].y2;
    i64 z2 = tris[i].z2;
    if (((u64)x0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)y0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)z0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)x1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)y1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)z1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)x2 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)y2 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)z2 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i64 rx0 = x0 - ox;
    i64 ry0 = y0 - oy;
    i64 rz0 = z0 - oz;
    i64 ua = ux * rx0 + uy * ry0 + uz * rz0;
    i64 va = vx * rx0 + vy * ry0 + vz * rz0;
    i64 za = dx * rx0 + dy * ry0 + dz * rz0;
    i64 rx1 = x1 - ox;
    i64 ry1 = y1 - oy;
    i64 rz1 = z1 - oz;
    i64 ub = ux * rx1 + uy * ry1 + uz * rz1;
    i64 vb = vx * rx1 + vy * ry1 + vz * rz1;
    i64 zb = dx * rx1 + dy * ry1 + dz * rz1;
    i64 rx2 = x2 - ox;
    i64 ry2 = y2 - oy;
    i64 rz2 = z2 - oz;
    i64 uc = ux * rx2 + uy * ry2 + uz * rz2;
    i64 vc = vx * rx2 + vy * ry2 + vz * rz2;
    i64 zc = dx * rx2 + dy * ry2 + dz * rz2;
    if (((u64)ua + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)va + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)za + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)ub + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vb + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)zb + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)uc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)zc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i64 area2 = (ub - ua) * (vc - va) - (vb - va) * (uc - ua);
    if (area2 > 0LL) {
      if (cnt >= cap_tris) return BREP_ERR_CAPACITY;
      out_tris[cnt].ua = ua;
      out_tris[cnt].va = va;
      out_tris[cnt].za = za;
      out_tris[cnt].ub = ub;
      out_tris[cnt].vb = vb;
      out_tris[cnt].zb = zb;
      out_tris[cnt].uc = uc;
      out_tris[cnt].vc = vc;
      out_tris[cnt].zc = zc;
      out_tris[cnt].area2 = area2;
      out_tris[cnt].face_id = tris[i].face_id;
      out_tris[cnt].pad = 0ULL;
      cnt = cnt + 1ULL;
    }
    i = i + 1ULL;
  }
  *n_out = cnt;
  return BREP_OK;
}

/* 8. Extract & project polyhedral silhouette edges (+ sharp creases when mode != 0). */
u64 brep_vkhlr_emit_poly_silh_edges(const BrepVkHlrCamera *cam, const BrepVkHlrPolyEdge *edges,
                                    u64 n_edges, u64 mode, BrepVkHlrEdgeBuf *out_buf) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (n_edges > BREP_VKHLR_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  BrepVkHlrProjEdge *dst = out_buf->edges;
  u64 cap = out_buf->cap;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  u64 cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_edges) {
    i64 x0 = edges[i].x0;
    i64 y0 = edges[i].y0;
    i64 z0 = edges[i].z0;
    i64 x1 = edges[i].x1;
    i64 y1 = edges[i].y1;
    i64 z1 = edges[i].z1;
    i64 nlx = edges[i].nlx;
    i64 nly = edges[i].nly;
    i64 nlz = edges[i].nlz;
    i64 nrx = edges[i].nrx;
    i64 nry = edges[i].nry;
    i64 nrz = edges[i].nrz;
    if (((u64)x0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)y0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)z0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)x1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)y1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)z1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nlx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nly + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nlz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nrx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nry + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nrz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)nlx | (u64)nly | (u64)nlz) == 0ULL) return BREP_ERR_CERT_FAIL;
    if (((u64)nrx | (u64)nry | (u64)nrz) == 0ULL) return BREP_ERR_CERT_FAIL;
    i64 rx0 = x0 - ox;
    i64 ry0 = y0 - oy;
    i64 rz0 = z0 - oz;
    i64 u0 = ux * rx0 + uy * ry0 + uz * rz0;
    i64 v0 = vx * rx0 + vy * ry0 + vz * rz0;
    i64 d0 = dx * rx0 + dy * ry0 + dz * rz0;
    i64 rx1 = x1 - ox;
    i64 ry1 = y1 - oy;
    i64 rz1 = z1 - oz;
    i64 u1 = ux * rx1 + uy * ry1 + uz * rz1;
    i64 v1 = vx * rx1 + vy * ry1 + vz * rz1;
    i64 d1 = dx * rx1 + dy * ry1 + dz * rz1;
    if (((u64)u0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)v0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)d0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)u1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)v1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)d1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i64 dot_l = nlx * dx + nly * dy + nlz * dz;
    i64 dot_r = nrx * dx + nry * dy + nrz * dz;
    i64 sl = 0LL;
    if (dot_l > 0LL) sl = 1LL;
    else if (dot_l < 0LL) sl = 0LL - 1LL;
    i64 sr = 0LL;
    if (dot_r > 0LL) sr = 1LL;
    else if (dot_r < 0LL) sr = 0LL - 1LL;
    i64 cx = nly * nrz - nlz * nry;
    i64 cy = nlz * nrx - nlx * nrz;
    i64 cz = nlx * nry - nly * nrx;
    i64 dot_nn = nlx * nrx + nly * nry + nlz * nrz;
    u64 copl = 0ULL;
    if (((u64)cx | (u64)cy | (u64)cz) == 0ULL) {
      if (dot_nn > 0LL) copl = 1ULL;
    }
    u64 kind = 0ULL;
    if (copl == 0ULL) {
      if (sl * sr <= 0LL) {
        kind = BREP_VKHLR_EDGE_SILH;
      } else if (mode != 0ULL) {
        if (dot_l > 0LL) kind = BREP_VKHLR_EDGE_CREASE_F;
        else kind = BREP_VKHLR_EDGE_CREASE_B;
      }
    }
    if (kind != 0ULL) {
      if (cnt >= cap) return BREP_ERR_CAPACITY;
      dst[cnt].u0 = u0;
      dst[cnt].v0 = v0;
      dst[cnt].z0 = d0;
      dst[cnt].u1 = u1;
      dst[cnt].v1 = v1;
      dst[cnt].z1 = d1;
      dst[cnt].edge_kind = kind;
      dst[cnt].src_edge_id = i;
      cnt = cnt + 1ULL;
    }
    i = i + 1ULL;
  }
  out_buf->count = cnt;
  return BREP_OK;
}

/* 9. Exact cylinder silhouette generator (t = a x d, t.d == 0 & t.a == 0 identically). */
u64 brep_vkhlr_emit_cyl_silh(const BrepVkHlrCamera *cam, const BrepVkHlrCylIn *cyl,
                             BrepVkHlrCylSilhOut *out) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 cx = cyl->cx;
  i64 cy = cyl->cy;
  i64 cz = cyl->cz;
  i64 ax = cyl->ax;
  i64 ay = cyl->ay;
  i64 az = cyl->az;
  i64 r = cyl->radius;
  if (((u64)cx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ax + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ay + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)az + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ax | (u64)ay | (u64)az) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > 262144LL) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  i64 s = cam->s;
  i64 tx = ay * dz - az * dy;
  i64 ty = az * dx - ax * dz;
  i64 tz = ax * dy - ay * dx;
  u64 has = 1ULL;
  if (((u64)tx | (u64)ty | (u64)tz) == 0ULL) has = 0ULL;
  i64 rx = cx - ox;
  i64 ry = cy - oy;
  i64 rz = cz - oz;
  out->has_silh = has;
  out->tx = tx;
  out->ty = ty;
  out->tz = tz;
  out->cu = ux * rx + uy * ry + uz * rz;
  out->cv = vx * rx + vy * ry + vz * rz;
  out->cz = dx * rx + dy * ry + dz * rz;
  out->au = ux * ax + uy * ay + uz * az;
  out->av = vx * ax + vy * ay + vz * az;
  out->az = dx * ax + dy * ay + dz * az;
  out->tu = tx * ux + ty * uy + tz * uz;
  out->tv = tx * vx + ty * vy + tz * vz;
  out->radius = r;
  out->cam_s = s;
  out->pad0 = 0LL;
  out->pad1 = 0LL;
  return BREP_OK;
}

/* 10. Exact sphere silhouette circle generator (projected center & scaled radius s*R). */
u64 brep_vkhlr_emit_sphere_silh(const BrepVkHlrCamera *cam, const BrepVkHlrSphereIn *sph,
                                BrepVkHlrSphereSilhOut *out) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 cx = sph->cx;
  i64 cy = sph->cy;
  i64 cz = sph->cz;
  i64 r = sph->radius;
  if (((u64)cx + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cz + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > 262144LL) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  i64 s = cam->s;
  i64 rx = cx - ox;
  i64 ry = cy - oy;
  i64 rz = cz - oz;
  out->cu = ux * rx + uy * ry + uz * rz;
  out->cv = vx * rx + vy * ry + vz * rz;
  out->cz = dx * rx + dy * ry + dz * rz;
  out->r_scaled = s * r;
  out->radius = r;
  out->cam_s = s;
  out->pad0 = 0LL;
  out->pad1 = 0LL;
  return BREP_OK;
}

/* 11. Exact cone silhouette discriminant generator (r^2*(d.a)^2 vs h^2*||a x d||^2 -> 0/1/2). */
u64 brep_vkhlr_emit_cone_silh(const BrepVkHlrCamera *cam, const BrepVkHlrConeIn *cone,
                              BrepVkHlrConeSilhOut *out) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (cam->s > 8192LL) return BREP_ERR_CERT_FAIL;
  i64 vx0 = cone->vx;
  i64 vy0 = cone->vy;
  i64 vz0 = cone->vz;
  i64 ax = cone->ax;
  i64 ay = cone->ay;
  i64 az = cone->az;
  i64 rb = cone->r_base;
  i64 hc = cone->h_cone;
  if (((u64)vx0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vy0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vz0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ax + BREP_VKHLR_CONE_BOUND) > BREP_VKHLR_CONE_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ay + BREP_VKHLR_CONE_BOUND) > BREP_VKHLR_CONE_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)az + BREP_VKHLR_CONE_BOUND) > BREP_VKHLR_CONE_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ax | (u64)ay | (u64)az) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (rb < 1LL || rb > 8192LL) return BREP_ERR_CERT_FAIL;
  if (hc < 1LL || hc > 8192LL) return BREP_ERR_CERT_FAIL;
  i64 ox = cam->ox;
  i64 oy = cam->oy;
  i64 oz = cam->oz;
  i64 ux = cam->ux;
  i64 uy = cam->uy;
  i64 uz = cam->uz;
  i64 vx = cam->vx;
  i64 vy = cam->vy;
  i64 vz = cam->vz;
  i64 dx = cam->dx;
  i64 dy = cam->dy;
  i64 dz = cam->dz;
  i64 tx = ay * dz - az * dy;
  i64 ty = az * dx - ax * dz;
  i64 tz = ax * dy - ay * dx;
  i64 da = ax * dx + ay * dy + az * dz;
  u64 cross_sq = (u64)(tx * tx + ty * ty + tz * tz);
  u64 r2 = (u64)(rb * rb);
  u64 h2 = (u64)(hc * hc);
  u64 da2 = (u64)(da * da);
  u64 cmp = brep_vkhlr_cmp_mul_u64(r2, da2, h2, cross_sq);
  u64 n_gen = 0ULL;
  if (cmp == 1ULL) n_gen = 2ULL;
  else if (cmp == 0ULL) n_gen = 1ULL;
  i64 rx = vx0 - ox;
  i64 ry = vy0 - oy;
  i64 rz = vz0 - oz;
  out->n_gen = n_gen;
  out->tx = tx;
  out->ty = ty;
  out->tz = tz;
  out->da = da;
  out->cross_norm_sq = cross_sq;
  out->vu = ux * rx + uy * ry + uz * rz;
  out->vv = vx * rx + vy * ry + vz * rz;
  out->vz = dx * rx + dy * ry + dz * rz;
  out->au = ux * ax + uy * ay + uz * az;
  out->av = vx * ax + vy * ay + vz * az;
  out->az = da;
  return BREP_OK;
}

/* 12. Exact 2D open-edge vs closed-segment crossing parameter t = p / q in (0, 1).
 * Returns 1 if strictly crossed (writing t = p/q to out_param), 0 if no crossing,
 * or BREP_ERR_CERT_FAIL (6) if any input coordinate violates |coord| <= 2^18. */
u64 brep_vkhlr_seg_cross_param(const BrepVkHlrProjEdge *edge, i64 cu0, i64 cv0,
                               i64 cu1, i64 cv1, BrepVkHlrSplitParam *out_param) {
  i64 u0 = edge->u0;
  i64 v0 = edge->v0;
  i64 u1 = edge->u1;
  i64 v1 = edge->v1;
  if (((u64)u0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)u1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cu0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cv0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cu1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cv1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 d1 = (cu1 - cu0) * (v0 - cv0) - (cv1 - cv0) * (u0 - cu0);
  i64 d2 = (cu1 - cu0) * (v1 - cv0) - (cv1 - cv0) * (u1 - cu0);
  i64 e1 = (u1 - u0) * (cv0 - v0) - (v1 - v0) * (cu0 - u0);
  i64 e2 = (u1 - u0) * (cv1 - v0) - (v1 - v0) * (cu1 - u0);
  u64 spans = 0ULL;
  if ((e1 <= 0LL && e2 >= 0LL) || (e1 >= 0LL && e2 <= 0LL)) spans = 1ULL;
  if (spans == 0ULL) return 0ULL;
  if (d1 > 0LL && d2 < 0LL) {
    out_param->p = (u64)d1;
    out_param->q = (u64)(d1 - d2);
    return 1ULL;
  }
  if (d1 < 0LL && d2 > 0LL) {
    out_param->p = (u64)(0LL - d1);
    out_param->q = (u64)(d2 - d1);
    return 1ULL;
  }
  return 0ULL;
}

/* 13. Exact in-place rational sort + deduplication (0 <= t_0 < t_1 < ... < t_{m-1} <= 1). */
u64 brep_vkhlr_sort_splits(BrepVkHlrSplitParam *splits, u64 *n_inout) {
  u64 n = *n_inout;
  if (n > BREP_VKHLR_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 v = 0ULL;
  while (v < n) {
    u64 pv = splits[v].p;
    u64 qv = splits[v].q;
    if (qv == 0ULL || qv > BREP_VKHLR_SPLIT_MAX_DEN || pv > qv) return BREP_ERR_CERT_FAIL;
    v = v + 1ULL;
  }
  if (n <= 1ULL) return BREP_OK;
  u64 i = 1ULL;
  while (i < n) {
    u64 j = i;
    while (j > 0ULL) {
      u64 p0 = splits[j - 1ULL].p;
      u64 q0 = splits[j - 1ULL].q;
      u64 p1 = splits[j].p;
      u64 q1 = splits[j].q;
      if (brep_vkhlr_cmp_mul_u64(p1, q0, p0, q1) == 1ULL) {
        splits[j - 1ULL].p = p1;
        splits[j - 1ULL].q = q1;
        splits[j].p = p0;
        splits[j].q = q0;
        j = j - 1ULL;
      } else {
        j = 0ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 out_n = 1ULL;
  u64 k = 1ULL;
  while (k < n) {
    u64 pp = splits[out_n - 1ULL].p;
    u64 pq = splits[out_n - 1ULL].q;
    u64 cp = splits[k].p;
    u64 cq = splits[k].q;
    if (brep_vkhlr_cmp_mul_u64(pp, cq, cp, pq) == 1ULL) {
      splits[out_n].p = cp;
      splits[out_n].q = cq;
      out_n = out_n + 1ULL;
    }
    k = k + 1ULL;
  }
  *n_inout = out_n;
  return BREP_OK;
}

/* 14. Split projected 2D edge against all boundary edges of projected front triangles. */
u64 brep_vkhlr_split_edge_by_occluders(const BrepVkHlrProjEdge *edge,
                                       const BrepVkHlrProjTri *tris, u64 n_tris,
                                       BrepVkHlrSplitParam *splits, u64 cap_splits,
                                       u64 *n_out) {
  i64 u0 = edge->u0;
  i64 v0 = edge->v0;
  i64 z0 = edge->z0;
  i64 u1 = edge->u1;
  i64 v1 = edge->v1;
  i64 z1 = edge->z1;
  if (((u64)u0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)u1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (n_tris > BREP_VKHLR_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (cap_splits < 2ULL) return BREP_ERR_CAPACITY;
  if (cap_splits > BREP_VKHLR_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  splits[0].p = 0ULL;
  splits[0].q = 1ULL;
  splits[1].p = 1ULL;
  splits[1].q = 1ULL;
  u64 cnt = 2ULL;
  u64 j = 0ULL;
  while (j < n_tris) {
    i64 ua = tris[j].ua;
    i64 va = tris[j].va;
    i64 za = tris[j].za;
    i64 ub = tris[j].ub;
    i64 vb = tris[j].vb;
    i64 zb = tris[j].zb;
    i64 uc = tris[j].uc;
    i64 vc = tris[j].vc;
    i64 zc = tris[j].zc;
    i64 a2 = tris[j].area2;
    if (((u64)ua + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)va + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)za + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)ub + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vb + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)zb + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)uc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)zc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i64 calc = (ub - ua) * (vc - va) - (vb - va) * (uc - ua);
    if (a2 <= 0LL || a2 != calc) return BREP_ERR_CERT_FAIL;
    if (cnt < cap_splits) {
      if (brep_vkhlr_seg_cross_param(edge, ua, va, ub, vb, &splits[cnt]) == 1ULL) {
        cnt = cnt + 1ULL;
      }
    } else {
      if (brep_vkhlr_seg_cross_param(edge, ua, va, ub, vb, &splits[0]) == 1ULL) {
        return BREP_ERR_CAPACITY;
      }
    }
    if (cnt < cap_splits) {
      if (brep_vkhlr_seg_cross_param(edge, ub, vb, uc, vc, &splits[cnt]) == 1ULL) {
        cnt = cnt + 1ULL;
      }
    } else {
      if (brep_vkhlr_seg_cross_param(edge, ub, vb, uc, vc, &splits[0]) == 1ULL) {
        return BREP_ERR_CAPACITY;
      }
    }
    if (cnt < cap_splits) {
      if (brep_vkhlr_seg_cross_param(edge, uc, vc, ua, va, &splits[cnt]) == 1ULL) {
        cnt = cnt + 1ULL;
      }
    } else {
      if (brep_vkhlr_seg_cross_param(edge, uc, vc, ua, va, &splits[0]) == 1ULL) {
        return BREP_ERR_CAPACITY;
      }
    }
    j = j + 1ULL;
  }
  *n_out = cnt;
  if (brep_vkhlr_sort_splits(splits, n_out) != BREP_OK) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 15. Exact cleared-denominator ray-triangle front-occlusion test at t = p_num / q_den. */
u64 brep_vkhlr_ray_hits_tri_front(const BrepVkHlrProjEdge *edge, u64 p_num, u64 q_den,
                                  const BrepVkHlrProjTri *tri) {
  if (q_den == 0ULL || q_den > BREP_VKHLR_MAX_DEN || p_num > q_den) return BREP_ERR_CERT_FAIL;
  i64 u0 = edge->u0;
  i64 v0 = edge->v0;
  i64 z0 = edge->z0;
  i64 u1 = edge->u1;
  i64 v1 = edge->v1;
  i64 z1 = edge->z1;
  if (((u64)u0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)u1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 ua = tri->ua;
  i64 va = tri->va;
  i64 za = tri->za;
  i64 ub = tri->ub;
  i64 vb = tri->vb;
  i64 zb = tri->zb;
  i64 uc = tri->uc;
  i64 vc = tri->vc;
  i64 zc = tri->zc;
  i64 a2 = tri->area2;
  if (((u64)ua + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)va + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)za + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ub + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vb + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)zb + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)uc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)zc + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 calc = (ub - ua) * (vc - va) - (vb - va) * (uc - ua);
  if (a2 <= 0LL || a2 != calc) return BREP_ERR_CERT_FAIL;
  u64 wa = q_den - p_num;
  u64 wb = p_num;
  i64 w00 = (uc - ub) * (v0 - vb) - (vc - vb) * (u0 - ub);
  i64 w01 = (uc - ub) * (v1 - vb) - (vc - vb) * (u1 - ub);
  if (brep_vkhlr_sign_lin2(wa, w00, wb, w01) == 0ULL) return 0ULL;
  i64 w10 = (ua - uc) * (v0 - vc) - (va - vc) * (u0 - uc);
  i64 w11 = (ua - uc) * (v1 - vc) - (va - vc) * (u1 - uc);
  if (brep_vkhlr_sign_lin2(wa, w10, wb, w11) == 0ULL) return 0ULL;
  i64 w20 = (ub - ua) * (v0 - va) - (vb - va) * (u0 - ua);
  i64 w21 = (ub - ua) * (v1 - va) - (vb - va) * (u1 - ua);
  if (brep_vkhlr_sign_lin2(wa, w20, wb, w21) == 0ULL) return 0ULL;
  i64 d0 = w00 * (za - z0) + w10 * (zb - z0) + w20 * (zc - z0);
  i64 d1 = w01 * (za - z1) + w11 * (zb - z1) + w21 * (zc - z1);
  if (brep_vkhlr_sign_lin2(wa, d0, wb, d1) == 2ULL) return 1ULL;
  return 0ULL;
}

/* 16. Classify elementary sub-segment (sp0, sp1) visibility & emit occluder face witness. */
u64 brep_vkhlr_classify_segment_vis(const BrepVkHlrProjEdge *edge,
                                    const BrepVkHlrSplitParam *sp0,
                                    const BrepVkHlrSplitParam *sp1,
                                    const BrepVkHlrProjTri *tris, u64 n_tris,
                                    u64 *occ_id_out) {
  i64 u0 = edge->u0;
  i64 v0 = edge->v0;
  i64 z0 = edge->z0;
  i64 u1 = edge->u1;
  i64 v1 = edge->v1;
  i64 z1 = edge->z1;
  if (((u64)u0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z0 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)u1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)v1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z1 + BREP_VKHLR_COORD_BOUND) > BREP_VKHLR_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  u64 p0 = sp0->p;
  u64 q0 = sp0->q;
  u64 p1 = sp1->p;
  u64 q1 = sp1->q;
  if (q0 == 0ULL || q0 > BREP_VKHLR_SPLIT_MAX_DEN || p0 > q0) return BREP_ERR_CERT_FAIL;
  if (q1 == 0ULL || q1 > BREP_VKHLR_SPLIT_MAX_DEN || p1 > q1) return BREP_ERR_CERT_FAIL;
  if (brep_vkhlr_cmp_mul_u64(p0, q1, p1, q0) != 1ULL) return BREP_ERR_CERT_FAIL;
  if (n_tris > BREP_VKHLR_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 p_mid = 0ULL;
  u64 q_mid = 0ULL;
  if (q0 <= BREP_VKHLR_MID_DEN_LIMIT && q1 <= BREP_VKHLR_MID_DEN_LIMIT) {
    p_mid = p0 * q1 + p1 * q0;
    q_mid = 2ULL * q0 * q1;
  } else {
    p_mid = p0 + p1;
    q_mid = q0 + q1;
  }
  u64 j = 0ULL;
  while (j < n_tris) {
    u64 rc = brep_vkhlr_ray_hits_tri_front(edge, p_mid, q_mid, &tris[j]);
    if (rc == BREP_ERR_CERT_FAIL) return BREP_ERR_CERT_FAIL;
    if (rc == 1ULL) {
      *occ_id_out = tris[j].face_id;
      return BREP_VKHLR_VIS_HIDDEN;
    }
    j = j + 1ULL;
  }
  *occ_id_out = BREP_VKHLR_NO_OCCLUDER;
  return BREP_VKHLR_VIS_VISIBLE;
}

/* 17. End-to-end pure-GPR 2D Analytical HLR & occlusion producer. */
u64 brep_vkhlr_run_hlr(const BrepVkHlrCamera *cam, const BrepVkHlrSceneIn *scene,
                       BrepVkHlrWorkspace *ws, BrepVkHlrOutBuf *out_buf) {
  if (brep_vkhlr_check_camera(cam) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 rc_t = brep_vkhlr_project_front_tris(cam, scene->tris, scene->n_tris,
                                           ws->proj_tris, ws->cap_tris, &ws->n_front_tris);
  if (rc_t != BREP_OK) return rc_t;
  u64 rc_e = brep_vkhlr_emit_poly_silh_edges(cam, scene->edges, scene->n_edges,
                                             scene->include_creases, &ws->edge_buf);
  if (rc_e != BREP_OK) return rc_e;
  BrepVkHlrProjTri *ft = ws->proj_tris;
  u64 n_ft = ws->n_front_tris;
  BrepVkHlrProjEdge *pe = ws->edge_buf.edges;
  u64 n_pe = ws->edge_buf.count;
  BrepVkHlrSplitParam *spl = ws->splits;
  u64 cap_spl = ws->cap_splits;
  BrepVkHlrOutSeg *dst = out_buf->segs;
  u64 cap_segs = out_buf->cap_segs;
  u64 incl_hid = scene->include_hidden;
  u64 n_segs = 0ULL;
  u64 n_vis = 0ULL;
  u64 i = 0ULL;
  while (i < n_pe) {
    u64 rc_s = brep_vkhlr_split_edge_by_occluders(&pe[i], ft, n_ft, spl, cap_spl,
                                                  &ws->scratch_n_splits);
    if (rc_s != BREP_OK) return rc_s;
    u64 n_spl = ws->scratch_n_splits;
    u64 k = 0ULL;
    while (k + 1ULL < n_spl) {
      u64 vis = brep_vkhlr_classify_segment_vis(&pe[i], &spl[k], &spl[k + 1ULL],
                                                ft, n_ft, &ws->scratch_occ_id);
      if (vis == BREP_ERR_CERT_FAIL) return BREP_ERR_CERT_FAIL;
      if (vis == BREP_VKHLR_VIS_VISIBLE || incl_hid != 0ULL) {
        if (n_segs >= cap_segs) return BREP_ERR_CAPACITY;
        dst[n_segs].u0 = pe[i].u0;
        dst[n_segs].v0 = pe[i].v0;
        dst[n_segs].u1 = pe[i].u1;
        dst[n_segs].v1 = pe[i].v1;
        dst[n_segs].p0 = spl[k].p;
        dst[n_segs].q0 = spl[k].q;
        dst[n_segs].p1 = spl[k + 1ULL].p;
        dst[n_segs].q1 = spl[k + 1ULL].q;
        dst[n_segs].vis_flag = vis;
        dst[n_segs].edge_kind = pe[i].edge_kind;
        dst[n_segs].occluder_id = ws->scratch_occ_id;
        dst[n_segs].src_edge_id = pe[i].src_edge_id;
        n_segs = n_segs + 1ULL;
        if (vis == BREP_VKHLR_VIS_VISIBLE) n_vis = n_vis + 1ULL;
      }
      k = k + 1ULL;
    }
    i = i + 1ULL;
  }
  out_buf->n_segs = n_segs;
  out_buf->n_visible = n_vis;
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Stage V5a VKernelHlr C0 module (`17` fns). -/
def brepVKernelHlrMod : Module :=
  { fns := brepVKernelHlr_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelHlr
