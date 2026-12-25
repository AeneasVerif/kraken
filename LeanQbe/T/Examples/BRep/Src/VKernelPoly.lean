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
# Stage V1a Pure-GPR Canonical Polyhedral VKernel & Glue Kernels (`BRep/Src/VKernelPoly.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero rodata, zero stack allocas, `<= 6` GPR args/fn
Extended C0 module closing ALL remaining polyhedral C11 glue gaps for Zero-OCCT,
Zero-Unverified-BRep-Code builds (`54` pure-GPR functions: `20` public API exports + `34` helpers):
1. Pure-GPR exact arithmetic (`brep_vk_gcd_u64`, `brep_vk_umul64_hi`, `brep_vk_mul128_hi`,
   `brep_vk_mul_u64_i64_hi`, `brep_vk_hom_pt_eq`, `brep_vk_orient2d`, `brep_vk_proj_uv`,
   `brep_vk_pair_twins`).
2. Canonical arena-backed `VkPolyShell` validator & direct verified converters
   (`brep_vk_check_shell_wf`, `brep_vk_from_profile_prod`, `brep_vk_to_xform_in`,
   `brep_vk_from_xform_out`).
3. Verified exact Eberly descending-`u_max` multi-hole bridging & ear-clipping triangulator
   (`brep_vk_find_eberly_bridge`, `brep_vk_bridge_and_earclip_face`).
4. Verified exact Green-Gauss `6 * Vol`, symbolic exterior-infinity `(+∞, +∞², +∞³)`,
   face-side perturbation evaluator, and polyhedral BSP builder (`brep_vk_shell_signed_vol6`,
   `brep_vk_bsp_eval_inf`, `brep_vk_bsp_eval_face_side`, `brep_vk_face_side_mask`,
   `brep_vk_bsp_build_nonconvex`, `brep_vk_shell_to_bsp`).
5. Verified exact 3×3 Cramer convex half-space intersection vertex & face materializer
   (`brep_vk_cramer_triple`, `brep_vk_check_pt_in_hspaces`, `brep_vk_reduce_cramer_vert`,
   `brep_vk_materialize_hspaces`).
6. Verified direct `VkPolyShell -> NativeBRepStepExport v2` packer (`brep_vk_pack_step_export_v2`)
   and `PolyBoolTotal -> VkPolyShell` T-junction-free watertight reassembler with 128-bit (`<= 4`
   limb) GCD reduction & radial-angle-sorted `2k`-sheet pinch-edge twin pairing
   (`brep_vk_decode_pbt_num`, `brep_vk_gcd_u128`, `brep_vk_div_u128_bounded`,
   `brep_vk_decode_pbt_hom4`, `brep_vk_radial_cmp`, `brep_vk_pair_pinch_edge`,
   `brep_vk_pair_twins_radial`, `brep_vk_pbt_polys_to_shell`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelPoly

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkernel_poly_types.h" "
#ifndef LEANQBE_BREP_VKERNEL_POLY_TYPES_H
#define LEANQBE_BREP_VKERNEL_POLY_TYPES_H

#include \"brep_types.h\"

#define VKPOLY_MAX_COUNT      65536ULL
#define VKPOLY_MAX_HES        2097152ULL
#define VKPOLY_COORD_BOUND    262144ULL
#define VKPOLY_COORD_SPAN     524288ULL
#define VKPOLY_PLANE_D_BOUND  274877906944ULL
#define VKPOLY_PLANE_D_SPAN   549755813888ULL
#define VKPOLY_HOM_BOUND      1073741824ULL
#define VKPOLY_HOM_SPAN       2147483648ULL
#define VKPOLY_HSPACE_N_BOUND 65536ULL
#define VKPOLY_HSPACE_N_SPAN  131072ULL
#define VKPOLY_HSPACE_D_BOUND 4294967296ULL
#define VKPOLY_HSPACE_D_SPAN  8589934592ULL
#define VKPOLY_MAX_HSPACES    64ULL
#define VKPOLY_MAX_EAR_LOOPS  64ULL
#define VKPOLY_MAX_EAR_PTS    4096ULL
#define VKPOLY_MAX_COPIES     4096ULL

#define VKPOLY_SURF_PLANE     0ULL
#define VKPOLY_SURF_CYL       1ULL
#define VKPOLY_SURF_CONE      2ULL
#define VKPOLY_SURF_SPHERE    3ULL
#define VKPOLY_SURF_TORUS     4ULL

#define VKPOLY_SENTINEL_IN    0xFFFFFFFFFFFFFFFFULL
#define VKPOLY_SENTINEL_OUT   0xFFFFFFFFFFFFFFFEULL

/* Canonical arena-backed VkPolyShell records (LP64 ABI-locked). */
typedef struct { i64 x; i64 y; i64 z; i64 w; } VkPolyVert;
_Static_assert(sizeof(VkPolyVert) == 32, \"VkPolyVert 32B\");
_Static_assert(offsetof(VkPolyVert, w) == 24, \"VkPolyVert.w\");

typedef struct {
  u64 kind; i64 p0; i64 p1; i64 p2; i64 p3; i64 orient; u64 tag0; u64 tag1;
} VkPolySurf;
_Static_assert(sizeof(VkPolySurf) == 64, \"VkPolySurf 64B\");
_Static_assert(offsetof(VkPolySurf, orient) == 40, \"VkPolySurf.orient\");
_Static_assert(offsetof(VkPolySurf, tag1) == 56, \"VkPolySurf.tag1\");

typedef struct { u64 surf_id; u64 first_loop; u64 n_loops; u64 topo_tag; } VkPolyFace;
_Static_assert(sizeof(VkPolyFace) == 32, \"VkPolyFace 32B\");
_Static_assert(offsetof(VkPolyFace, topo_tag) == 24, \"VkPolyFace.topo_tag\");

typedef struct { u64 face_id; u64 first_he; u64 n_hes; u64 is_hole; } VkPolyLoop;
_Static_assert(sizeof(VkPolyLoop) == 32, \"VkPolyLoop 32B\");
_Static_assert(offsetof(VkPolyLoop, is_hole) == 24, \"VkPolyLoop.is_hole\");

typedef struct { u64 v0; u64 v1; u64 twin; u64 next; u64 prev; u64 loop_id; } VkPolyHe;
_Static_assert(sizeof(VkPolyHe) == 48, \"VkPolyHe 48B\");
_Static_assert(offsetof(VkPolyHe, loop_id) == 40, \"VkPolyHe.loop_id\");

typedef struct {
  u64 n_verts; u64 n_surfs; u64 n_faces; u64 n_loops;
  u64 n_hes; i64 scale_den; u64 n_shells; u64 flags;
} VkPolyShellHdr;
_Static_assert(sizeof(VkPolyShellHdr) == 64, \"VkPolyShellHdr 64B\");
_Static_assert(offsetof(VkPolyShellHdr, scale_den) == 40, \"VkPolyShellHdr.scale_den\");
_Static_assert(offsetof(VkPolyShellHdr, flags) == 56, \"VkPolyShellHdr.flags\");

typedef struct {
  VkPolyVert *verts; u64 verts_cap;
  VkPolySurf *surfs; u64 surfs_cap;
  VkPolyFace *faces; u64 faces_cap;
  VkPolyLoop *loops; u64 loops_cap;
  VkPolyHe   *hes;   u64 hes_cap;
} VkPolyShellBufs;
_Static_assert(sizeof(VkPolyShellBufs) == 80, \"VkPolyShellBufs 80B\");
_Static_assert(offsetof(VkPolyShellBufs, hes_cap) == 72, \"VkPolyShellBufs.hes_cap\");

typedef struct { u64 lo; i64 hi; } VkPolyI128;
_Static_assert(sizeof(VkPolyI128) == 16, \"VkPolyI128 16B\");

typedef struct { i64 u; i64 v; } VkPolyPt2;
_Static_assert(sizeof(VkPolyPt2) == 16, \"VkPolyPt2 16B\");

typedef struct { u64 start; u64 count; } VkPolyLoop2;
_Static_assert(sizeof(VkPolyLoop2) == 16, \"VkPolyLoop2 16B\");

typedef struct { u64 i0; u64 i1; u64 i2; } VkPolyTri2;
_Static_assert(sizeof(VkPolyTri2) == 24, \"VkPolyTri2 24B\");

typedef struct {
  u64 *ring; u64 ring_cap;
  u64 *hole_order; u64 *hole_rm; u64 hole_cap;
  VkPolyTri2 *tris; u64 tris_cap;
  u64 n_tris; i64 total_area2; u64 pad;
} VkPolyEarOut;
_Static_assert(sizeof(VkPolyEarOut) == 80, \"VkPolyEarOut 80B\");
_Static_assert(offsetof(VkPolyEarOut, total_area2) == 64, \"VkPolyEarOut.total_area2\");

typedef struct {
  i64 px; i64 py; i64 pz; i64 w; i64 nx; i64 ny; i64 nz; i64 dir_s;
} VkPolyFaceSideQuery;
_Static_assert(sizeof(VkPolyFaceSideQuery) == 64, \"VkPolyFaceSideQuery 64B\");

typedef struct {
  u64 *face_pool; u64 pool_cap;
  u64 *stk_node; u64 *stk_start; u64 *stk_len; u64 stk_cap;
  VkPolyPt2 *ear_pts; VkPolyLoop2 *ear_loops; u64 *ear_vids;
  VkPolyEarOut *ear_out; u64 ear_pts_cap; u64 ear_loops_cap;
  VkPolyI128 vol6_tmp; VkPolyFaceSideQuery fq_tmp;
} VkPolyBspWork;
_Static_assert(sizeof(VkPolyBspWork) == 176, \"VkPolyBspWork 176B\");
_Static_assert(offsetof(VkPolyBspWork, vol6_tmp) == 96, \"VkPolyBspWork.vol6_tmp\");
_Static_assert(offsetof(VkPolyBspWork, fq_tmp) == 112, \"VkPolyBspWork.fq_tmp\");

typedef struct {
  VkPolyI128 nx; VkPolyI128 ny; VkPolyI128 nz; i64 det; u64 pad;
} VkPolyCramerPt;
_Static_assert(sizeof(VkPolyCramerPt) == 64, \"VkPolyCramerPt 64B\");
_Static_assert(offsetof(VkPolyCramerPt, det) == 48, \"VkPolyCramerPt.det\");

typedef struct {
  u64 *face_verts; u64 face_verts_cap;
  u64 *aux_buf; u64 aux_cap;
  VkPolyCramerPt cpt_tmp; VkPolyVert cand_tmp;
} VkPolyMatWork;
_Static_assert(sizeof(VkPolyMatWork) == 128, \"VkPolyMatWork 128B\");
_Static_assert(offsetof(VkPolyMatWork, cand_tmp) == 96, \"VkPolyMatWork.cand_tmp\");

/* Exact LP64 mirrors of sibling verified module structs. */
typedef struct { u64 seg_start; u64 seg_count; u64 is_hole; u64 loop_id; } VkProfLoop;
_Static_assert(sizeof(VkProfLoop) == 32, \"VkProfLoop 32B\");
typedef struct {
  const VkProfLoop *loops; u64 n_loops; const u64 *segs_opaque; u64 n_segs;
} VkProfInput;
_Static_assert(sizeof(VkProfInput) == 32, \"VkProfInput 32B\");
typedef struct {
  u64 kind; i64 p0; i64 p1; i64 p2; i64 p3; i64 orient; u64 tag0; u64 tag1;
} VkProfSurf;
_Static_assert(sizeof(VkProfSurf) == 64, \"VkProfSurf 64B\");
typedef struct { u64 surf_id; u64 first_he; u64 n_loops; u64 origin_tag; } VkProfFace;
_Static_assert(sizeof(VkProfFace) == 32, \"VkProfFace 32B\");
typedef struct {
  u64 v0; u64 v1; u64 twin; u64 next; u64 prev; u64 face; u64 loop; u64 flags;
} VkProfHe;
_Static_assert(sizeof(VkProfHe) == 64, \"VkProfHe 64B\");
typedef struct {
  VkPolyVert *verts; u64 verts_cap; VkProfSurf *surfs; u64 surfs_cap;
  VkProfFace *faces; u64 faces_cap; VkProfHe *hes; u64 hes_cap;
} VkProfOutBufs;
_Static_assert(sizeof(VkProfOutBufs) == 64, \"VkProfOutBufs 64B\");
typedef struct {
  u64 n_verts; u64 n_surfs; u64 n_faces; u64 n_hes;
  u64 n_rings; i64 euler; u64 n_edges; u64 pad;
} VkProfCounts;
_Static_assert(sizeof(VkProfCounts) == 64, \"VkProfCounts 64B\");

typedef struct {
  i64 a; i64 b; i64 c; i64 d; i64 scale; u64 instance_id; u64 src_face_id; u64 mirror_flip;
} VkXformPlane;
_Static_assert(sizeof(VkXformPlane) == 64, \"VkXformPlane 64B\");
typedef struct {
  u64 v0; u64 v1; u64 twin; u64 next; u64 prev; u64 face; u64 edge; u64 flags;
} VkXformHe;
_Static_assert(sizeof(VkXformHe) == 64, \"VkXformHe 64B\");
typedef struct {
  const VkPolyVert *verts; u64 n_verts; const VkXformPlane *planes; u64 n_faces;
  const VkXformHe *hes; u64 n_he; u64 n_edges; u64 pad;
} VkXformShellIn;
_Static_assert(sizeof(VkXformShellIn) == 64, \"VkXformShellIn 64B\");
typedef struct {
  VkPolyVert *verts; u64 cap_verts; u64 n_verts;
  VkXformPlane *planes; u64 cap_faces; u64 n_faces;
  VkXformHe *hes; u64 cap_he; u64 n_he; u64 n_edges; i64 det_sign; u64 pad;
} VkXformShellOut;
_Static_assert(sizeof(VkXformShellOut) == 96, \"VkXformShellOut 96B\");
typedef struct {
  VkPolyVert *verts; u64 verts_cap; VkXformPlane *planes; u64 planes_cap;
  VkXformHe *hes; u64 hes_cap;
} VkPolyXformPackBufs;
_Static_assert(sizeof(VkPolyXformPackBufs) == 48, \"VkPolyXformPackBufs 48B\");

typedef struct { i64 a; i64 b; i64 c; i64 d; } VkMinkPlane;
_Static_assert(sizeof(VkMinkPlane) == 32, \"VkMinkPlane 32B\");
typedef struct {
  i64 a; i64 b; i64 c; i64 d; u64 is_leaf; u64 solid; u64 child_neg; u64 child_pos;
} VkBsp3DNode;
_Static_assert(sizeof(VkBsp3DNode) == 64, \"VkBsp3DNode 64B\");
typedef struct { VkBsp3DNode *nodes; u64 cap; u64 count; u64 pad; } VkBsp3DBuf;
_Static_assert(sizeof(VkBsp3DBuf) == 32, \"VkBsp3DBuf 32B\");

typedef struct { u64 geom_vert_id; i64 x_um; i64 y_um; i64 z_um; } VkStepVert;
_Static_assert(sizeof(VkStepVert) == 32, \"VkStepVert 32B\");
typedef struct {
  u64 geom_edge_id; u32 v_start; u32 v_end;
  i64 dir_x_um; i64 dir_y_um; i64 dir_z_um;
  u64 len_um; u32 curve_kind; u32 flags; u64 pad;
} VkStepEdge;
_Static_assert(sizeof(VkStepEdge) == 64, \"VkStepEdge 64B\");
typedef struct { u32 geom_edge_id; u32 sense; u32 loop_id; u32 pad; } VkStepHe;
_Static_assert(sizeof(VkStepHe) == 16, \"VkStepHe 16B\");
typedef struct { u32 he_start; u32 he_cnt; u32 is_outer; u32 face_id; } VkStepLoop;
_Static_assert(sizeof(VkStepLoop) == 16, \"VkStepLoop 16B\");
typedef struct {
  u32 face_id; u32 sheet_id; u32 surf_kind; u32 orient; u32 loop_start; u32 loop_cnt;
  i64 orig_x_um; i64 orig_y_um; i64 orig_z_um;
  i64 ax_x_um; i64 ax_y_um; i64 ax_z_um;
  i64 ref_x_um; i64 ref_y_um; i64 ref_z_um;
  u64 r_major_um; u64 r_minor_um; u64 pad0; u64 pad1;
} VkStepFace;
_Static_assert(sizeof(VkStepFace) == 128, \"VkStepFace 128B\");
typedef struct {
  const VkStepVert *verts; u64 n_verts; const VkStepEdge *edges; u64 n_edges;
  const VkStepHe *hes; u64 n_hes; const VkStepLoop *loops; u64 n_loops;
  const VkStepFace *faces; u64 n_faces; u64 n_sheets; u64 flags;
} VkStepDesc;
_Static_assert(sizeof(VkStepDesc) == 96, \"VkStepDesc 96B\");
typedef struct {
  VkStepVert *verts; u64 verts_cap; VkStepEdge *edges; u64 edges_cap;
  VkStepHe *hes; u64 hes_cap; VkStepLoop *loops; u64 loops_cap;
  VkStepFace *faces; u64 faces_cap; u64 *he_edge_map; u64 he_edge_cap;
} VkPolyStepPackBufs;
_Static_assert(sizeof(VkPolyStepPackBufs) == 96, \"VkPolyStepPackBufs 96B\");

typedef struct { u64 off; u64 len; u64 neg; u64 pad; } VkPbtNum;
_Static_assert(sizeof(VkPbtNum) == 32, \"VkPbtNum 32B\");
typedef struct { VkPbtNum x; VkPbtNum y; VkPbtNum z; VkPbtNum w; } VkPbtHomPt;
_Static_assert(sizeof(VkPbtHomPt) == 128, \"VkPbtHomPt 128B\");
typedef struct { VkPbtNum a; VkPbtNum b; VkPbtNum c; VkPbtNum d; } VkPbtHomPlane;
_Static_assert(sizeof(VkPbtHomPlane) == 128, \"VkPbtHomPlane 128B\");
typedef struct {
  u64 plane_id; u64 v_start; u64 v_count; u64 src_solid;
  u64 face_id; u64 flipped; u64 pad0; u64 pad1;
} VkPbtPoly;
_Static_assert(sizeof(VkPbtPoly) == 64, \"VkPbtPoly 64B\");
typedef struct {
  const u64 *limbs; u64 limbs_len; const VkPbtHomPt *verts; u64 n_verts;
  const VkPbtHomPlane *planes; u64 n_planes; const VkPbtPoly *polys; u64 n_polys;
} VkPolyPbtIn;
_Static_assert(sizeof(VkPolyPbtIn) == 64, \"VkPolyPbtIn 64B\");

#endif
"

brep_c0! brepVKernelPoly "
#include \"brep_vkernel_poly_types.h\"

/* 1. Exact Euclidean unsigned 64-bit GCD. */
u64 brep_vk_gcd_u64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 q = a / b;
    u64 r = a - q * b;
    a = b;
    b = r;
  }
  return a;
}

/* 2. Exact unsigned 64x64 -> high 64 bits of (ua * ub) / 2^64 (pure GPR, 0 mem). */
u64 brep_vk_umul64_hi(u64 ua, u64 ub) {
  u64 a0 = ua & 0xFFFFFFFFULL;
  u64 a1 = ua >> 32ULL;
  u64 b0 = ub & 0xFFFFFFFFULL;
  u64 b1 = ub >> 32ULL;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid = (p00 >> 32ULL) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  return p11 + (p01 >> 32ULL) + (p10 >> 32ULL) + (mid >> 32ULL);
}

/* 3. Exact signed 64x64 -> high 64 bits of floor((a * b) / 2^64) (Hacker's Delight). */
i64 brep_vk_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_vk_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 4. Exact unsigned-64 x signed-64 -> high 64 bits of floor((ux * c) / 2^64). */
i64 brep_vk_mul_u64_i64_hi(u64 ux, i64 c) {
  u64 hi = brep_vk_umul64_hi(ux, (u64)c);
  if (c < 0LL) hi = hi - ux;
  return (i64)hi;
}

/* 5. Exact 128-bit homogeneous vertex equality: x1*w2 == x2*w1, y1*w2 == y2*w1, z1*w2 == z2*w1. */
u64 brep_vk_hom_pt_eq(const VkPolyVert *a, const VkPolyVert *b) {
  i64 aw = a->w;
  i64 bw = b->w;
  if (aw <= 0LL || bw <= 0LL) return 0ULL;
  if ((u64)(a->x * bw) != (u64)(b->x * aw)) return 0ULL;
  if (brep_vk_mul128_hi(a->x, bw) != brep_vk_mul128_hi(b->x, aw)) return 0ULL;
  if ((u64)(a->y * bw) != (u64)(b->y * aw)) return 0ULL;
  if (brep_vk_mul128_hi(a->y, bw) != brep_vk_mul128_hi(b->y, aw)) return 0ULL;
  if ((u64)(a->z * bw) != (u64)(b->z * aw)) return 0ULL;
  if (brep_vk_mul128_hi(a->z, bw) != brep_vk_mul128_hi(b->z, aw)) return 0ULL;
  return 1ULL;
}

/* 6. Exact integer 2D orientation determinant (b - a) x (c - a) (6 GPR args, 0 mem). */
i64 brep_vk_orient2d(i64 au, i64 av, i64 bu, i64 bv, i64 cu, i64 cv) {
  return (bu - au) * (cv - av) - (bv - av) * (cu - au);
}

/* 7. Outward right-hand dominant-axis 2D coordinate selector (proj 0..5, axis 0=u / 1=v). */
i64 brep_vk_proj_uv(const VkPolyVert *v, u64 proj, u64 axis) {
  if (proj == 0ULL) {
    if (axis == 0ULL) return v->x;
    return v->y;
  }
  if (proj == 1ULL) {
    if (axis == 0ULL) return v->y;
    return v->x;
  }
  if (proj == 2ULL) {
    if (axis == 0ULL) return v->z;
    return v->x;
  }
  if (proj == 3ULL) {
    if (axis == 0ULL) return v->x;
    return v->z;
  }
  if (proj == 4ULL) {
    if (axis == 0ULL) return v->y;
    return v->z;
  }
  if (axis == 0ULL) return v->z;
  return v->y;
}

/* 8. Exact opposite-endpoint twin matcher for closed 2-manifold half-edge tables. */
u64 brep_vk_pair_twins(VkPolyHe *hes, u64 n_hes) {
  if (n_hes == 0ULL || n_hes > VKPOLY_MAX_HES) return BREP_ERR_DEGENERATE;
  u64 i = 0ULL;
  while (i < n_hes) {
    hes[i].twin = n_hes;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < n_hes) {
    u64 a = hes[i].v0;
    u64 b = hes[i].v1;
    if (a == b) return BREP_ERR_DEGENERATE;
    u64 found = n_hes;
    u64 cnt = 0ULL;
    u64 j = 0ULL;
    while (j < n_hes) {
      if (j != i && hes[j].v0 == b && hes[j].v1 == a) {
        found = j;
        cnt = cnt + 1ULL;
      }
      j = j + 1ULL;
    }
    if (cnt != 1ULL) return BREP_ERR_DEGENERATE;
    hes[i].twin = found;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 9a. Helper: shell header, capacity, & vertex bounds validator. */
u64 brep_vk_check_shell_hv(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) {
  u64 nv = hdr->n_verts; u64 ns = hdr->n_surfs; u64 nf = hdr->n_faces;
  u64 nl = hdr->n_loops; u64 nh = hdr->n_hes; i64 sd = hdr->scale_den;
  u64 nsh = hdr->n_shells; u64 fl = hdr->flags;
  if (nv == 0ULL || nv > VKPOLY_MAX_COUNT || nv > bufs->verts_cap) return BREP_ERR_CERT_FAIL;
  if (ns == 0ULL || ns > VKPOLY_MAX_COUNT || ns > bufs->surfs_cap) return BREP_ERR_CERT_FAIL;
  if (nf == 0ULL || nf > VKPOLY_MAX_COUNT || nf > bufs->faces_cap) return BREP_ERR_CERT_FAIL;
  if (nl == 0ULL || nl > VKPOLY_MAX_COUNT || nl > bufs->loops_cap) return BREP_ERR_CERT_FAIL;
  if (nh == 0ULL || nh > VKPOLY_MAX_HES || nh > bufs->hes_cap) return BREP_ERR_CERT_FAIL;
  if (sd < 1LL || sd > (i64)VKPOLY_COORD_BOUND) return BREP_ERR_CERT_FAIL;
  if (nsh == 0ULL || nsh > nf || fl > 1ULL) return BREP_ERR_CERT_FAIL;
  const VkPolyVert *verts = bufs->verts;
  u64 i = 0ULL;
  while (i < nv) {
    if (((u64)verts[i].x + VKPOLY_HOM_BOUND) > VKPOLY_HOM_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)verts[i].y + VKPOLY_HOM_BOUND) > VKPOLY_HOM_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)verts[i].z + VKPOLY_HOM_BOUND) > VKPOLY_HOM_SPAN) return BREP_ERR_CERT_FAIL;
    if (verts[i].w < 1LL || verts[i].w > (i64)VKPOLY_HOM_BOUND) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 9b. Helper: shell surface kind, orientation, shell-tag, & plane-bounds validator. */
u64 brep_vk_check_shell_surfs(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) {
  u64 ns = hdr->n_surfs; u64 nsh = hdr->n_shells;
  const VkPolySurf *surfs = bufs->surfs;
  u64 i = 0ULL;
  while (i < ns) {
    u64 sk = surfs[i].kind;
    i64 ori = surfs[i].orient;
    if (sk > 4ULL || (ori != 1LL && ori != (0LL - 1LL))) return BREP_ERR_CERT_FAIL;
    if (nsh > 1ULL && surfs[i].tag0 >= nsh) return BREP_ERR_CERT_FAIL;
    if (sk == VKPOLY_SURF_PLANE) {
      i64 pa = surfs[i].p0; i64 pb = surfs[i].p1; i64 pc = surfs[i].p2; i64 pd = surfs[i].p3;
      if (((u64)pa + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
      if (((u64)pb + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
      if (((u64)pc + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
      if ((((u64)pa | (u64)pb) | (u64)pc) == 0ULL) return BREP_ERR_CERT_FAIL;
      if (((u64)pd + VKPOLY_PLANE_D_BOUND) > VKPOLY_PLANE_D_SPAN) return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 9c. Helper: shell face-loop, loop-halfedge ownership, count-sum, & single-cycle validator. */
u64 brep_vk_check_shell_fl(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) {
  u64 ns = hdr->n_surfs; u64 nf = hdr->n_faces; u64 nl = hdr->n_loops; u64 nh = hdr->n_hes;
  const VkPolyFace *faces = bufs->faces;
  const VkPolyLoop *loops = bufs->loops;
  const VkPolyHe *hes = bufs->hes;
  u64 sum_l = 0ULL;
  u64 i = 0ULL;
  while (i < nf) {
    u64 sid = faces[i].surf_id; u64 flp = faces[i].first_loop; u64 nlc = faces[i].n_loops;
    if (sid >= ns || nlc == 0ULL || flp > nl || nlc > nl - flp) return BREP_ERR_CERT_FAIL;
    if (nlc > nl - sum_l) return BREP_ERR_CERT_FAIL;
    sum_l = sum_l + nlc;
    if (loops[flp].is_hole != 0ULL) return BREP_ERR_CERT_FAIL;
    u64 k = 0ULL;
    while (k < nlc) {
      if (loops[flp + k].face_id != i) return BREP_ERR_CERT_FAIL;
      k = k + 1ULL;
    }
    i = i + 1ULL;
  }
  if (sum_l != nl) return BREP_ERR_CERT_FAIL;
  u64 sum_h = 0ULL;
  i = 0ULL;
  while (i < nl) {
    u64 fid = loops[i].face_id; u64 fhe = loops[i].first_he;
    u64 nhc = loops[i].n_hes; u64 ish = loops[i].is_hole;
    if (fid >= nf || nhc < 2ULL || fhe > nh || nhc > nh - fhe || ish > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (nhc > nh - sum_h) return BREP_ERR_CERT_FAIL;
    sum_h = sum_h + nhc;
    u64 k = 0ULL;
    while (k < nhc) {
      if (hes[fhe + k].loop_id != i) return BREP_ERR_CERT_FAIL;
      k = k + 1ULL;
    }
    u64 cur_h = fhe;
    k = 0ULL;
    while (k < nhc) {
      if (k > 0ULL && cur_h == fhe) return BREP_ERR_CERT_FAIL;
      u64 nx = hes[cur_h].next;
      if (nx >= nh) return BREP_ERR_CERT_FAIL;
      cur_h = nx;
      k = k + 1ULL;
    }
    if (cur_h != fhe) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  if (sum_h != nh) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 9d. Helper: shell half-edge twin involution, next/prev bijection, & loop closure validator. */
u64 brep_vk_check_shell_he(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) {
  u64 nv = hdr->n_verts; u64 nl = hdr->n_loops; u64 nh = hdr->n_hes;
  const VkPolyHe *hes = bufs->hes;
  u64 i = 0ULL;
  while (i < nh) {
    u64 v0 = hes[i].v0; u64 v1 = hes[i].v1; u64 tw = hes[i].twin;
    u64 nx = hes[i].next; u64 pv = hes[i].prev; u64 lid = hes[i].loop_id;
    if (v0 >= nv || v1 >= nv || v0 == v1 || lid >= nl) return BREP_ERR_CERT_FAIL;
    if (tw >= nh || tw == i || nx >= nh || nx == i || pv >= nh || pv == i) {
      return BREP_ERR_CERT_FAIL;
    }
    if (hes[tw].twin != i || hes[tw].v0 != v1 || hes[tw].v1 != v0) return BREP_ERR_CERT_FAIL;
    if (hes[nx].prev != i || hes[pv].next != i) return BREP_ERR_CERT_FAIL;
    if (hes[nx].v0 != v1 || hes[nx].loop_id != lid) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 9. Complete closed 2-manifold watertightness & bounds validator for VkPolyShell. */
u64 brep_vk_check_shell_wf(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) {
  if (brep_vk_check_shell_hv(hdr, bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vk_check_shell_surfs(hdr, bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vk_check_shell_fl(hdr, bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  return brep_vk_check_shell_he(hdr, bufs);
}

/* 10a. Helper: copy vertices & convert ProfileProd surface kinds into VkPolyShell buffers. */
u64 brep_vk_prof_copy_vs(const VkProfOutBufs *pbufs, const VkPolyShellBufs *out_bufs,
                         u64 nv, u64 ns) {
  u64 i = 0ULL;
  while (i < nv) {
    out_bufs->verts[i].x = pbufs->verts[i].x; out_bufs->verts[i].y = pbufs->verts[i].y;
    out_bufs->verts[i].z = pbufs->verts[i].z; out_bufs->verts[i].w = pbufs->verts[i].w;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < ns) {
    u64 pk = pbufs->surfs[i].kind;
    if (pk == 0ULL || pk > 5ULL) return BREP_ERR_CERT_FAIL;
    out_bufs->surfs[i].kind = pk - 1ULL;
    out_bufs->surfs[i].p0 = pbufs->surfs[i].p0; out_bufs->surfs[i].p1 = pbufs->surfs[i].p1;
    out_bufs->surfs[i].p2 = pbufs->surfs[i].p2; out_bufs->surfs[i].p3 = pbufs->surfs[i].p3;
    out_bufs->surfs[i].orient = pbufs->surfs[i].orient;
    out_bufs->surfs[i].tag0 = pbufs->surfs[i].tag0; out_bufs->surfs[i].tag1 = pbufs->surfs[i].tag1;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 10b. Helper: populate cap/side faces, loops, & half-edges from ProfileProd extrude output. */
u64 brep_vk_prof_fill_topo(const VkProfInput *inp, const VkProfOutBufs *pbufs,
                           const VkPolyShellBufs *out_bufs, u64 m) {
  u64 n_lp = inp->n_loops; u64 nh = 6ULL * m;
  const VkProfLoop *plps = inp->loops;
  out_bufs->faces[0].surf_id = 0ULL; out_bufs->faces[0].first_loop = 0ULL;
  out_bufs->faces[0].n_loops = n_lp; out_bufs->faces[0].topo_tag = pbufs->faces[0].origin_tag;
  out_bufs->faces[1].surf_id = 1ULL; out_bufs->faces[1].first_loop = n_lp;
  out_bufs->faces[1].n_loops = n_lp; out_bufs->faces[1].topo_tag = pbufs->faces[1].origin_tag;
  u64 l = 0ULL;
  while (l < n_lp) {
    out_bufs->loops[l].face_id = 0ULL; out_bufs->loops[l].first_he = plps[l].seg_start;
    out_bufs->loops[l].n_hes = plps[l].seg_count; out_bufs->loops[l].is_hole = plps[l].is_hole;
    out_bufs->loops[n_lp + l].face_id = 1ULL;
    out_bufs->loops[n_lp + l].first_he = m + plps[l].seg_start;
    out_bufs->loops[n_lp + l].n_hes = plps[l].seg_count;
    out_bufs->loops[n_lp + l].is_hole = plps[l].is_hole;
    l = l + 1ULL;
  }
  u64 s = 0ULL;
  while (s < m) {
    u64 fi = 2ULL + s; u64 lid = 2ULL * n_lp + s;
    out_bufs->faces[fi].surf_id = fi; out_bufs->faces[fi].first_loop = lid;
    out_bufs->faces[fi].n_loops = 1ULL; out_bufs->faces[fi].topo_tag = pbufs->faces[fi].origin_tag;
    out_bufs->loops[lid].face_id = fi; out_bufs->loops[lid].first_he = 2ULL * m + 4ULL * s;
    out_bufs->loops[lid].n_hes = 4ULL; out_bufs->loops[lid].is_hole = 0ULL;
    s = s + 1ULL;
  }
  u64 i = 0ULL;
  while (i < nh) {
    u64 lid = 0ULL;
    if (i < m) { lid = pbufs->hes[i].loop; }
    else if (i < 2ULL * m) { lid = n_lp + pbufs->hes[i].loop; }
    else { lid = 2ULL * n_lp + ((i - 2ULL * m) >> 2ULL); }
    out_bufs->hes[i].v0 = pbufs->hes[i].v0; out_bufs->hes[i].v1 = pbufs->hes[i].v1;
    out_bufs->hes[i].twin = pbufs->hes[i].twin; out_bufs->hes[i].next = pbufs->hes[i].next;
    out_bufs->hes[i].prev = pbufs->hes[i].prev; out_bufs->hes[i].loop_id = lid;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 10. Direct verified conversion of NativeBRepProfileProd extrude output into VkPolyShell. */
u64 brep_vk_from_profile_prod(const VkProfInput *inp, const VkProfOutBufs *pbufs,
                              const VkProfCounts *pcnt, const VkPolyShellBufs *out_bufs,
                              VkPolyShellHdr *out_hdr) {
  u64 n_lp = inp->n_loops;
  u64 m = inp->n_segs;
  if (n_lp == 0ULL || n_lp > VKPOLY_MAX_COUNT || m < 2ULL || m > 32760ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 nv = 2ULL * m; u64 ns = 2ULL + m; u64 nf = 2ULL + m;
  u64 nl = 2ULL * n_lp + m; u64 nh = 6ULL * m;
  if (nl > VKPOLY_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (pcnt->n_verts != nv || pcnt->n_surfs != ns || pcnt->n_faces != nf || pcnt->n_hes != nh) {
    return BREP_ERR_CERT_FAIL;
  }
  if (out_bufs->verts_cap < nv || out_bufs->surfs_cap < ns || out_bufs->faces_cap < nf ||
      out_bufs->loops_cap < nl || out_bufs->hes_cap < nh) {
    return BREP_ERR_CAPACITY;
  }
  const VkProfLoop *plps = inp->loops;
  u64 cur = 0ULL;
  u64 l = 0ULL;
  while (l < n_lp) {
    u64 st = plps[l].seg_start; u64 cnt = plps[l].seg_count; u64 ish = plps[l].is_hole;
    if (st != cur || cnt < 2ULL || cnt > m - cur || ish > 1ULL) return BREP_ERR_CERT_FAIL;
    if (l == 0ULL && ish != 0ULL) return BREP_ERR_CERT_FAIL;
    cur = cur + cnt;
    l = l + 1ULL;
  }
  if (cur != m) return BREP_ERR_CERT_FAIL;
  if (brep_vk_prof_copy_vs(pbufs, out_bufs, nv, ns) != BREP_OK) return BREP_ERR_CERT_FAIL;
  brep_vk_prof_fill_topo(inp, pbufs, out_bufs, m);
  out_hdr->n_verts = nv; out_hdr->n_surfs = ns; out_hdr->n_faces = nf;
  out_hdr->n_loops = nl; out_hdr->n_hes = nh;
  out_hdr->scale_den = 1LL; out_hdr->n_shells = 1ULL; out_hdr->flags = 0ULL;
  return brep_vk_check_shell_wf(out_hdr, out_bufs);
}

/* 11. Direct verified marshaling from VkPolyShell into NativeBRepXformProd input. */
u64 brep_vk_to_xform_in(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                        const VkPolyXformPackBufs *xbufs, VkXformShellIn *xin) {
  if (brep_vk_check_shell_wf(hdr, bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 nv = hdr->n_verts; u64 nf = hdr->n_faces; u64 nh = hdr->n_hes;
  if (xbufs->verts_cap < nv || xbufs->planes_cap < nf || xbufs->hes_cap < nh) {
    return BREP_ERR_CAPACITY;
  }
  u64 i = 0ULL;
  while (i < nv) {
    i64 vx = bufs->verts[i].x; i64 vy = bufs->verts[i].y; i64 vz = bufs->verts[i].z;
    if (bufs->verts[i].w != 1LL) return BREP_ERR_CERT_FAIL;
    if (((u64)vx + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vy + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vz + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    xbufs->verts[i].x = vx; xbufs->verts[i].y = vy;
    xbufs->verts[i].z = vz; xbufs->verts[i].w = 1LL;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nf) {
    const VkPolySurf *sf = &bufs->surfs[bufs->faces[i].surf_id];
    if (sf->kind != VKPOLY_SURF_PLANE) return BREP_ERR_UNSUPPORTED;
    i64 pa = sf->p0; i64 pb = sf->p1; i64 pc = sf->p2; i64 pd = sf->p3;
    if (sf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd; }
    xbufs->planes[i].a = pa; xbufs->planes[i].b = pb;
    xbufs->planes[i].c = pc; xbufs->planes[i].d = pd;
    xbufs->planes[i].scale = 1LL; xbufs->planes[i].instance_id = 0ULL;
    xbufs->planes[i].src_face_id = i; xbufs->planes[i].mirror_flip = 0ULL;
    i = i + 1ULL;
  }
  u64 ne = 0ULL;
  i = 0ULL;
  while (i < nh) {
    u64 tw = bufs->hes[i].twin;
    xbufs->hes[i].v0 = bufs->hes[i].v0; xbufs->hes[i].v1 = bufs->hes[i].v1;
    xbufs->hes[i].twin = tw; xbufs->hes[i].next = bufs->hes[i].next;
    xbufs->hes[i].prev = bufs->hes[i].prev;
    xbufs->hes[i].face = bufs->loops[bufs->hes[i].loop_id].face_id;
    xbufs->hes[i].flags = 0ULL;
    if (i < tw) { xbufs->hes[i].edge = ne; xbufs->hes[tw].edge = ne; ne = ne + 1ULL; }
    i = i + 1ULL;
  }
  xin->verts = xbufs->verts; xin->n_verts = nv;
  xin->planes = xbufs->planes; xin->n_faces = nf;
  xin->hes = xbufs->hes; xin->n_he = nh; xin->n_edges = ne; xin->pad = 0ULL;
  return BREP_OK;
}

/* 12a. Helper: GCD-reduce & copy transformed vertices and planes into VkPolyShell buffers. */
u64 brep_vk_xform_copy_vp(const VkXformShellOut *xout, const VkPolyShellBufs *out_bufs,
                          u64 onv, u64 xnf, u64 out_shells) {
  u64 i = 0ULL;
  while (i < onv) {
    i64 vx = xout->verts[i].x; i64 vy = xout->verts[i].y;
    i64 vz = xout->verts[i].z; i64 vw = xout->verts[i].w;
    if (vw <= 0LL) return BREP_ERR_CERT_FAIL;
    u64 ax = (u64)vx; if (vx < 0LL) ax = 0ULL - ax;
    u64 ay = (u64)vy; if (vy < 0LL) ay = 0ULL - ay;
    u64 az = (u64)vz; if (vz < 0LL) az = 0ULL - az;
    u64 g = brep_vk_gcd_u64(brep_vk_gcd_u64(ax, ay), brep_vk_gcd_u64(az, (u64)vw));
    if (g > 1ULL) {
      ax = ax / g; ay = ay / g; az = az / g; vw = (i64)((u64)vw / g);
      if (vx < 0LL) { vx = 0LL - (i64)ax; } else { vx = (i64)ax; }
      if (vy < 0LL) { vy = 0LL - (i64)ay; } else { vy = (i64)ay; }
      if (vz < 0LL) { vz = 0LL - (i64)az; } else { vz = (i64)az; }
    }
    out_bufs->verts[i].x = vx; out_bufs->verts[i].y = vy;
    out_bufs->verts[i].z = vz; out_bufs->verts[i].w = vw;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < xnf) {
    i64 sc = xout->planes[i].scale;
    if (sc <= 0LL || sc > (i64)VKPOLY_COORD_BOUND) return BREP_ERR_CERT_FAIL;
    i64 pa = xout->planes[i].a; i64 pb = xout->planes[i].b;
    i64 pc = xout->planes[i].c; i64 pd = xout->planes[i].d;
    if (((u64)pa + VKPOLY_HOM_BOUND) > VKPOLY_HOM_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pb + VKPOLY_HOM_BOUND) > VKPOLY_HOM_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pc + VKPOLY_HOM_BOUND) > VKPOLY_HOM_SPAN) return BREP_ERR_CERT_FAIL;
    pa = pa * sc; pb = pb * sc; pc = pc * sc;
    u64 aa = (u64)pa; if (pa < 0LL) aa = 0ULL - aa;
    u64 ab = (u64)pb; if (pb < 0LL) ab = 0ULL - ab;
    u64 ac = (u64)pc; if (pc < 0LL) ac = 0ULL - ac;
    u64 ad = (u64)pd; if (pd < 0LL) ad = 0ULL - ad;
    u64 g = brep_vk_gcd_u64(brep_vk_gcd_u64(aa, ab), brep_vk_gcd_u64(ac, ad));
    if (g > 1ULL) {
      aa = aa / g; ab = ab / g; ac = ac / g; ad = ad / g;
      if (pa < 0LL) { pa = 0LL - (i64)aa; } else { pa = (i64)aa; }
      if (pb < 0LL) { pb = 0LL - (i64)ab; } else { pb = (i64)ab; }
      if (pc < 0LL) { pc = 0LL - (i64)ac; } else { pc = (i64)ac; }
      if (pd < 0LL) { pd = 0LL - (i64)ad; } else { pd = (i64)ad; }
    }
    u64 sh_tag = 0ULL;
    if (out_shells > 1ULL) sh_tag = xout->planes[i].instance_id;
    out_bufs->surfs[i].kind = VKPOLY_SURF_PLANE;
    out_bufs->surfs[i].p0 = pa; out_bufs->surfs[i].p1 = pb;
    out_bufs->surfs[i].p2 = pc; out_bufs->surfs[i].p3 = pd;
    out_bufs->surfs[i].orient = 1LL; out_bufs->surfs[i].tag0 = sh_tag;
    out_bufs->surfs[i].tag1 = xout->planes[i].src_face_id;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 12b. Helper: replicate template face/loop/half-edge topology across n_copies instances. */
u64 brep_vk_xform_copy_topo(const VkXformShellOut *xout, const VkPolyShellHdr *tpl_hdr,
                            const VkPolyShellBufs *tpl_bufs, const VkPolyShellBufs *out_bufs,
                            u64 n_copies) {
  u64 tnf = tpl_hdr->n_faces; u64 tnl = tpl_hdr->n_loops; u64 tnh = tpl_hdr->n_hes;
  u64 cp = 0ULL;
  while (cp < n_copies) {
    u64 f_off = cp * tnf; u64 l_off = cp * tnl; u64 h_off = cp * tnh;
    u64 f = 0ULL;
    while (f < tnf) {
      out_bufs->faces[f_off + f].surf_id = f_off + f;
      out_bufs->faces[f_off + f].first_loop = l_off + tpl_bufs->faces[f].first_loop;
      out_bufs->faces[f_off + f].n_loops = tpl_bufs->faces[f].n_loops;
      out_bufs->faces[f_off + f].topo_tag = tpl_bufs->faces[f].topo_tag;
      f = f + 1ULL;
    }
    u64 l = 0ULL;
    while (l < tnl) {
      out_bufs->loops[l_off + l].face_id = f_off + tpl_bufs->loops[l].face_id;
      out_bufs->loops[l_off + l].first_he = h_off + tpl_bufs->loops[l].first_he;
      out_bufs->loops[l_off + l].n_hes = tpl_bufs->loops[l].n_hes;
      out_bufs->loops[l_off + l].is_hole = tpl_bufs->loops[l].is_hole;
      l = l + 1ULL;
    }
    u64 h = 0ULL;
    while (h < tnh) {
      u64 gh = h_off + h;
      out_bufs->hes[gh].v0 = xout->hes[gh].v0; out_bufs->hes[gh].v1 = xout->hes[gh].v1;
      out_bufs->hes[gh].twin = xout->hes[gh].twin; out_bufs->hes[gh].next = xout->hes[gh].next;
      out_bufs->hes[gh].prev = xout->hes[gh].prev;
      out_bufs->hes[gh].loop_id = l_off + tpl_bufs->hes[h].loop_id;
      h = h + 1ULL;
    }
    cp = cp + 1ULL;
  }
  return BREP_OK;
}

/* 12. Direct verified unmarshaling from NativeBRepXformProd output into VkPolyShell. */
u64 brep_vk_from_xform_out(const VkXformShellOut *xout, const VkPolyShellHdr *tpl_hdr,
                           const VkPolyShellBufs *tpl_bufs, const VkPolyShellBufs *out_bufs,
                           VkPolyShellHdr *out_hdr) {
  if (brep_vk_check_shell_wf(tpl_hdr, tpl_bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 tnv = tpl_hdr->n_verts; u64 tnf = tpl_hdr->n_faces;
  u64 tnl = tpl_hdr->n_loops; u64 tnh = tpl_hdr->n_hes;
  u64 xnf = xout->n_faces;
  if (xnf == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 n_copies = xnf / tnf;
  if (n_copies == 0ULL || n_copies > VKPOLY_MAX_COPIES || n_copies * tnf != xnf) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 onv = n_copies * tnv; u64 onl = n_copies * tnl; u64 onh = n_copies * tnh;
  if (xout->n_verts != onv || xout->n_he != onh) return BREP_ERR_CERT_FAIL;
  if (onv > VKPOLY_MAX_COUNT || xnf > VKPOLY_MAX_COUNT || onl > VKPOLY_MAX_COUNT ||
      onh > VKPOLY_MAX_HES) {
    return BREP_ERR_CERT_FAIL;
  }
  if (out_bufs->verts_cap < onv || out_bufs->surfs_cap < xnf || out_bufs->faces_cap < xnf ||
      out_bufs->loops_cap < onl || out_bufs->hes_cap < onh) {
    return BREP_ERR_CAPACITY;
  }
  u64 out_shells = n_copies * tpl_hdr->n_shells;
  if (out_shells > xnf) return BREP_ERR_CERT_FAIL;
  if (brep_vk_xform_copy_vp(xout, out_bufs, onv, xnf, out_shells) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  brep_vk_xform_copy_topo(xout, tpl_hdr, tpl_bufs, out_bufs, n_copies);
  out_hdr->n_verts = onv; out_hdr->n_surfs = xnf; out_hdr->n_faces = xnf;
  out_hdr->n_loops = onl; out_hdr->n_hes = onh;
  out_hdr->scale_den = tpl_hdr->scale_den; out_hdr->n_shells = out_shells;
  out_hdr->flags = 0ULL;
  if (out_shells > 1ULL) out_hdr->flags = 1ULL;
  return brep_vk_check_shell_wf(out_hdr, out_bufs);
}

/* 13a. Helper: select angularly visible duplicate occurrence of ring[best_pos]. */
u64 brep_vk_eberly_pick_dup(const VkPolyPt2 *pts, const u64 *ring, u64 ring_len,
                            u64 m_idx, u64 best_pos) {
  i64 mu = pts[m_idx].u; i64 mv = pts[m_idx].v;
  u64 target_vid = ring[best_pos]; u64 chosen = best_pos;
  u64 r = 0ULL;
  while (r < ring_len) {
    if (ring[r] == target_vid) {
      u64 rp = ring_len - 1ULL; if (r > 0ULL) rp = r - 1ULL;
      u64 rn = r + 1ULL; if (rn == ring_len) rn = 0ULL;
      i64 pu = pts[ring[rp]].u; i64 pv = pts[ring[rp]].v;
      i64 cu = pts[ring[r]].u; i64 cv = pts[ring[r]].v;
      i64 nu = pts[ring[rn]].u; i64 nv = pts[ring[rn]].v;
      i64 turn = brep_vk_orient2d(pu, pv, cu, cv, nu, nv);
      i64 o1 = brep_vk_orient2d(pu, pv, cu, cv, mu, mv);
      i64 o2 = brep_vk_orient2d(cu, cv, nu, nv, mu, mv);
      if (turn >= 0LL) {
        if (o1 >= 0LL && o2 >= 0LL && (o1 > 0LL || o2 > 0LL)) chosen = r;
      } else {
        if (o1 > 0LL || o2 > 0LL) chosen = r;
      }
    }
    r = r + 1ULL;
  }
  return chosen;
}

/* 13. Exact Eberly visible bridge vertex finder on current merged CCW ring. */
u64 brep_vk_find_eberly_bridge(const VkPolyPt2 *pts, const u64 *ring, u64 ring_len, u64 m_idx) {
  if (ring_len < 3ULL) return ring_len;
  i64 mu = pts[m_idx].u; i64 mv = pts[m_idx].v;
  u64 found = 0ULL; i64 best_num = 0LL; i64 best_den = 1LL;
  u64 best_edge = ring_len; u64 best_p_pos = ring_len;
  u64 k = 0ULL;
  while (k < ring_len) {
    u64 kn = k + 1ULL; if (kn == ring_len) kn = 0ULL;
    i64 au = pts[ring[k]].u; i64 av = pts[ring[k]].v;
    i64 bu = pts[ring[kn]].u; i64 bv = pts[ring[kn]].v;
    if (av <= mv && mv <= bv && av < bv) {
      i64 den = bv - av;
      i64 num = (au - mu) * den + (mv - av) * (bu - au);
      if (num > 0LL) {
        u64 better = 0ULL;
        if (found == 0ULL) { better = 1ULL; }
        else if (num * best_den < best_num * den) { better = 1ULL; }
        if (better != 0ULL) {
          found = 1ULL; best_num = num; best_den = den; best_edge = k;
          if (av == mv) { best_p_pos = k; }
          else if (bv == mv) { best_p_pos = kn; }
          else if (au > bu) { best_p_pos = k; }
          else { best_p_pos = kn; }
        }
      }
    }
    k = k + 1ULL;
  }
  if (found == 0ULL) return ring_len;
  u64 ek_n = best_edge + 1ULL; if (ek_n == ring_len) ek_n = 0ULL;
  i64 eau = pts[ring[best_edge]].u; i64 eav = pts[ring[best_edge]].v;
  i64 ebu = pts[ring[ek_n]].u; i64 ebv = pts[ring[ek_n]].v;
  i64 ppu = pts[ring[best_p_pos]].u; i64 ppv = pts[ring[best_p_pos]].v;
  u64 best_pos = best_p_pos; u64 has_ref = 0ULL;
  i64 ref_du = 0LL; i64 ref_dv = 1LL; i64 ref_d2 = 0LL;
  u64 r = 0ULL;
  while (r < ring_len) {
    i64 ru = pts[ring[r]].u; i64 rvv = pts[ring[r]].v;
    if ((ru != mu || rvv != mv) && (ru != ppu || rvv != ppv) && ru >= mu) {
      u64 in_tri = 0ULL;
      i64 pdy = ppv - mv;
      if (pdy == 0LL) {
        if (rvv == mv && ru < ppu) in_tri = 1ULL;
      } else {
        i64 rdy = rvv - mv;
        i64 o_mp = brep_vk_orient2d(mu, mv, ppu, ppv, ru, rvv);
        i64 o_ab = brep_vk_orient2d(eau, eav, ebu, ebv, ru, rvv);
        if (pdy > 0LL) { if (rdy >= 0LL && o_mp <= 0LL && o_ab >= 0LL) in_tri = 1ULL; }
        else { if (rdy <= 0LL && o_mp >= 0LL && o_ab >= 0LL) in_tri = 1ULL; }
      }
      if (in_tri != 0ULL) {
        i64 du = ru - mu; i64 dv = rvv - mv;
        if (dv < 0LL) dv = 0LL - dv;
        i64 d2 = du * du + dv * dv;
        u64 take = 0ULL;
        if (has_ref == 0ULL) { take = 1ULL; }
        else if (dv * ref_du < ref_dv * du || (dv * ref_du == ref_dv * du && d2 < ref_d2)) {
          take = 1ULL;
        }
        if (take != 0ULL) {
          has_ref = 1ULL; ref_du = du; ref_dv = dv; ref_d2 = d2; best_pos = r;
        }
      }
    }
    r = r + 1ULL;
  }
  return brep_vk_eberly_pick_dup(pts, ring, ring_len, m_idx, best_pos);
}

/* 14a. Helper: validate 2D ear-clip inputs, compute area2, & sort holes descending u_max. */
u64 brep_vk_ear_prep_holes(const VkPolyPt2 *pts, u64 n_pts,
                           const VkPolyLoop2 *loops, u64 n_loops, VkPolyEarOut *out) {
  u64 i = 0ULL;
  while (i < n_pts) {
    if (((u64)pts[i].u + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pts[i].v + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  u64 cur = 0ULL; i64 expected_area2 = 0LL; u64 l = 0ULL;
  while (l < n_loops) {
    u64 st = loops[l].start; u64 cnt = loops[l].count;
    if (st != cur || cnt < 3ULL || cnt > n_pts - cur) return BREP_ERR_CERT_FAIL;
    i64 la2 = 0LL; u64 best_rm = st; u64 j = 0ULL;
    while (j < cnt) {
      u64 s0 = st + j; u64 jn = j + 1ULL; if (jn == cnt) jn = 0ULL; u64 s1 = st + jn;
      la2 = la2 + (pts[s0].u * pts[s1].v - pts[s1].u * pts[s0].v);
      if (pts[s0].u > pts[best_rm].u ||
          (pts[s0].u == pts[best_rm].u && pts[s0].v > pts[best_rm].v)) {
        best_rm = s0;
      }
      j = j + 1ULL;
    }
    if (l == 0ULL) { if (la2 <= 0LL) return BREP_ERR_DEGENERATE; }
    else { if (la2 >= 0LL) return BREP_ERR_DEGENERATE; }
    expected_area2 = expected_area2 + la2;
    out->hole_order[l] = l; out->hole_rm[l] = best_rm;
    cur = cur + cnt; l = l + 1ULL;
  }
  if (cur != n_pts || expected_area2 <= 0LL) return BREP_ERR_DEGENERATE;
  l = 2ULL;
  while (l < n_loops) {
    u64 key_l = out->hole_order[l]; u64 key_rm = out->hole_rm[l];
    u64 pos = l; u64 moving = 1ULL;
    while (pos > 1ULL && moving != 0ULL) {
      u64 prev_rm = out->hole_rm[pos - 1ULL];
      if (pts[key_rm].u > pts[prev_rm].u ||
          (pts[key_rm].u == pts[prev_rm].u && pts[key_rm].v > pts[prev_rm].v)) {
        out->hole_order[pos] = out->hole_order[pos - 1ULL];
        out->hole_rm[pos] = prev_rm;
        pos = pos - 1ULL;
      } else { moving = 0ULL; }
    }
    out->hole_order[pos] = key_l; out->hole_rm[pos] = key_rm;
    l = l + 1ULL;
  }
  out->total_area2 = expected_area2;
  return BREP_OK;
}

/* 14b. Helper: build outer ring & splice sorted holes via Eberly bridges (rlen or 0). */
u64 brep_vk_ear_bridge_all(const VkPolyPt2 *pts, const VkPolyLoop2 *loops, u64 n_loops,
                           VkPolyEarOut *out) {
  u64 *ring = out->ring; u64 rlen = loops[0].count;
  u64 i = 0ULL;
  while (i < rlen) { ring[i] = i; i = i + 1ULL; }
  u64 l = 1ULL;
  while (l < n_loops) {
    u64 h_id = out->hole_order[l]; u64 m_idx = out->hole_rm[l];
    u64 h_st = loops[h_id].start; u64 h_cnt = loops[h_id].count;
    u64 bpos = brep_vk_find_eberly_bridge(pts, ring, rlen, m_idx);
    if (bpos >= rlen) return 0ULL;
    u64 add = h_cnt + 2ULL; u64 b_vid = ring[bpos];
    u64 mv = rlen;
    while (mv > bpos + 1ULL) { mv = mv - 1ULL; ring[mv + add] = ring[mv]; }
    u64 m_off = m_idx - h_st; u64 j = 0ULL;
    while (j < h_cnt) {
      u64 h_off = m_off + j; if (h_off >= h_cnt) h_off = h_off - h_cnt;
      ring[bpos + 1ULL + j] = h_st + h_off;
      j = j + 1ULL;
    }
    ring[bpos + 1ULL + h_cnt] = m_idx; ring[bpos + 2ULL + h_cnt] = b_vid;
    rlen = rlen + add; l = l + 1ULL;
  }
  return rlen;
}

/* 14. Exact Eberly descending-u_max multi-hole bridging & ear-clipping triangulator. */
u64 brep_vk_bridge_and_earclip_face(const VkPolyPt2 *pts, u64 n_pts,
                                    const VkPolyLoop2 *loops, u64 n_loops,
                                    VkPolyEarOut *out) {
  if (n_loops == 0ULL || n_loops > VKPOLY_MAX_EAR_LOOPS) return BREP_ERR_CERT_FAIL;
  if (n_pts < 3ULL || n_pts > VKPOLY_MAX_EAR_PTS) return BREP_ERR_CERT_FAIL;
  u64 need_ring = n_pts + 2ULL * (n_loops - 1ULL);
  u64 need_tris = need_ring - 2ULL;
  if (out->ring_cap < need_ring || out->tris_cap < need_tris || out->hole_cap < n_loops) {
    return BREP_ERR_CAPACITY;
  }
  u64 rc_p = brep_vk_ear_prep_holes(pts, n_pts, loops, n_loops, out);
  if (rc_p != BREP_OK) return rc_p;
  i64 expected_area2 = out->total_area2;
  u64 rlen = brep_vk_ear_bridge_all(pts, loops, n_loops, out);
  if (rlen != need_ring) return BREP_ERR_DEGENERATE;
  u64 *ring = out->ring;
  u64 n_tris = 0ULL; i64 acc_area2 = 0LL;
  while (rlen > 3ULL) {
    u64 clipped = 0ULL; u64 k = 0ULL;
    while (k < rlen && clipped == 0ULL) {
      u64 kp = rlen - 1ULL; if (k > 0ULL) kp = k - 1ULL;
      u64 kn = k + 1ULL; if (kn == rlen) kn = 0ULL;
      u64 ia = ring[kp]; u64 ib = ring[k]; u64 ic = ring[kn];
      i64 au = pts[ia].u; i64 av = pts[ia].v; i64 bu = pts[ib].u; i64 bv = pts[ib].v;
      i64 cu = pts[ic].u; i64 cv = pts[ic].v;
      i64 a2 = brep_vk_orient2d(au, av, bu, bv, cu, cv);
      if (a2 > 0LL) {
        u64 ok = 1ULL; u64 j = 0ULL;
        while (j < rlen && ok != 0ULL) {
          if (j != kp && j != k && j != kn) {
            u64 id = ring[j]; i64 du = pts[id].u; i64 dv = pts[id].v;
            if (!((du == au && dv == av) || (du == bu && dv == bv) || (du == cu && dv == cv))) {
              if (brep_vk_orient2d(au, av, bu, bv, du, dv) >= 0LL &&
                  brep_vk_orient2d(bu, bv, cu, cv, du, dv) >= 0LL &&
                  brep_vk_orient2d(cu, cv, au, av, du, dv) >= 0LL) {
                ok = 0ULL;
              }
            }
          }
          j = j + 1ULL;
        }
        if (ok != 0ULL) {
          out->tris[n_tris].i0 = ia; out->tris[n_tris].i1 = ib; out->tris[n_tris].i2 = ic;
          n_tris = n_tris + 1ULL; acc_area2 = acc_area2 + a2;
          u64 sh = k;
          while (sh + 1ULL < rlen) { ring[sh] = ring[sh + 1ULL]; sh = sh + 1ULL; }
          rlen = rlen - 1ULL; clipped = 1ULL;
        }
      }
      k = k + 1ULL;
    }
    if (clipped == 0ULL) return BREP_ERR_DEGENERATE;
  }
  u64 r0 = ring[0]; u64 r1 = ring[1]; u64 r2 = ring[2];
  i64 last_a2 = brep_vk_orient2d(pts[r0].u, pts[r0].v, pts[r1].u, pts[r1].v,
                                 pts[r2].u, pts[r2].v);
  if (last_a2 <= 0LL) return BREP_ERR_DEGENERATE;
  out->tris[n_tris].i0 = r0; out->tris[n_tris].i1 = r1; out->tris[n_tris].i2 = r2;
  n_tris = n_tris + 1ULL; acc_area2 = acc_area2 + last_a2;
  if (acc_area2 != expected_area2) return BREP_ERR_DEGENERATE;
  out->n_tris = n_tris; out->total_area2 = acc_area2; out->pad = 0ULL;
  return BREP_OK;
}

/* 15. Exact 128-bit Green-Gauss tetrahedral 6 * Vol over arbitrary planar VkPolyShell. */
u64 brep_vk_shell_signed_vol6(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                              VkPolyI128 *out_vol6) {
  u64 alo = 0ULL; i64 ahi = 0LL; u64 nf = hdr->n_faces; u64 f = 0ULL;
  while (f < nf) {
    u64 flp = bufs->faces[f].first_loop; u64 nlc = bufs->faces[f].n_loops;
    u64 v_anc = bufs->hes[bufs->loops[flp].first_he].v0;
    i64 ax = bufs->verts[v_anc].x; i64 ay = bufs->verts[v_anc].y; i64 az = bufs->verts[v_anc].z;
    u64 lk = 0ULL;
    while (lk < nlc) {
      u64 fhe = bufs->loops[flp + lk].first_he; u64 nhc = bufs->loops[flp + lk].n_hes;
      u64 hk = 0ULL;
      while (hk < nhc) {
        u64 vu = bufs->hes[fhe + hk].v0; u64 vv = bufs->hes[fhe + hk].v1;
        i64 ux = bufs->verts[vu].x; i64 uy = bufs->verts[vu].y; i64 uz = bufs->verts[vu].z;
        i64 vx = bufs->verts[vv].x; i64 vy = bufs->verts[vv].y; i64 vz = bufs->verts[vv].z;
        i64 cx = uy * vz - uz * vy; i64 cy = ux * vz - uz * vx; i64 cz = ux * vy - uy * vx;
        u64 nlo = alo + (u64)(ax * cx); i64 c0 = 0LL; if (nlo < alo) c0 = 1LL;
        alo = nlo; ahi = ahi + brep_vk_mul128_hi(ax, cx) + c0;
        i64 nay = 0LL - ay;
        nlo = alo + (u64)(nay * cy); i64 c1 = 0LL; if (nlo < alo) c1 = 1LL;
        alo = nlo; ahi = ahi + brep_vk_mul128_hi(nay, cy) + c1;
        nlo = alo + (u64)(az * cz); i64 c2 = 0LL; if (nlo < alo) c2 = 1LL;
        alo = nlo; ahi = ahi + brep_vk_mul128_hi(az, cz) + c2;
        hk = hk + 1ULL;
      }
      lk = lk + 1ULL;
    }
    f = f + 1ULL;
  }
  out_vol6->lo = alo; out_vol6->hi = ahi;
  return BREP_OK;
}

/* 16. Exact symbolic exterior-infinity (+inf, +inf^2, +inf^3) evaluation in flat Bsp3D tree. */
u64 brep_vk_bsp_eval_inf(const VkBsp3DNode *nodes, u64 n_nodes) {
  if (n_nodes == 0ULL) return 2ULL;
  u64 idx = 0ULL; u64 steps = 0ULL;
  while (steps <= n_nodes) {
    if (idx >= n_nodes) return 2ULL;
    if (nodes[idx].is_leaf == 1ULL) {
      if (nodes[idx].solid <= 1ULL) return nodes[idx].solid;
      return 2ULL;
    }
    i64 pa = nodes[idx].a; i64 pb = nodes[idx].b; i64 pc = nodes[idx].c;
    i64 sg = 0LL;
    if (pc > 0LL) { sg = 1LL; } else if (pc < 0LL) { sg = 0LL - 1LL; }
    else if (pb > 0LL) { sg = 1LL; } else if (pb < 0LL) { sg = 0LL - 1LL; }
    else if (pa > 0LL) { sg = 1LL; } else if (pa < 0LL) { sg = 0LL - 1LL; }
    if (sg < 0LL) { idx = nodes[idx].child_neg; }
    else if (sg > 0LL) { idx = nodes[idx].child_pos; }
    else { return 2ULL; }
    steps = steps + 1ULL;
  }
  return 2ULL;
}

/* 17. Exact symbolic face-side perturbation evaluator (p + dir_s*eps*n + SoS). */
u64 brep_vk_bsp_eval_face_side(const VkBsp3DNode *nodes, u64 n_nodes,
                               const VkPolyFaceSideQuery *q) {
  if (n_nodes == 0ULL) return 2ULL;
  i64 px = q->px; i64 py = q->py; i64 pz = q->pz; i64 qw = q->w;
  i64 nx = q->nx; i64 ny = q->ny; i64 nz = q->nz; i64 ds = q->dir_s;
  u64 idx = 0ULL; u64 steps = 0ULL;
  while (steps <= n_nodes) {
    if (idx >= n_nodes) return 2ULL;
    if (nodes[idx].is_leaf == 1ULL) {
      if (nodes[idx].solid <= 1ULL) return nodes[idx].solid;
      return 2ULL;
    }
    i64 pa = nodes[idx].a; i64 pb = nodes[idx].b; i64 pc = nodes[idx].c; i64 pd = nodes[idx].d;
    i64 val = pa * px + pb * py + pc * pz + pd * qw;
    if (val < 0LL) { idx = nodes[idx].child_neg; }
    else if (val > 0LL) { idx = nodes[idx].child_pos; }
    else {
      i64 dot = ds * (pa * nx + pb * ny + pc * nz);
      if (dot < 0LL) { idx = nodes[idx].child_neg; }
      else if (dot > 0LL) { idx = nodes[idx].child_pos; }
      else {
        i64 sg = 0LL;
        if (pc > 0LL) { sg = 1LL; } else if (pc < 0LL) { sg = 0LL - 1LL; }
        else if (pb > 0LL) { sg = 1LL; } else if (pb < 0LL) { sg = 0LL - 1LL; }
        else if (pa > 0LL) { sg = 1LL; } else if (pa < 0LL) { sg = 0LL - 1LL; }
        if (sg < 0LL) { idx = nodes[idx].child_neg; }
        else if (sg > 0LL) { idx = nodes[idx].child_pos; }
        else { return 2ULL; }
      }
    }
    steps = steps + 1ULL;
  }
  return 2ULL;
}

/* 18. Classify face vertices against integer plane: bit0=has_neg, bit1=has_pos (0=on plane). */
u64 brep_vk_face_side_mask(const VkPolyShellBufs *bufs, u64 face_idx,
                           i64 pa, i64 pb, i64 pc, i64 pd) {
  u64 flp = bufs->faces[face_idx].first_loop;
  u64 nlc = bufs->faces[face_idx].n_loops;
  u64 mask = 0ULL;
  u64 lk = 0ULL;
  while (lk < nlc) {
    u64 fhe = bufs->loops[flp + lk].first_he;
    u64 nhc = bufs->loops[flp + lk].n_hes;
    u64 hk = 0ULL;
    while (hk < nhc) {
      u64 vid = bufs->hes[fhe + hk].v0;
      i64 ev = pa * bufs->verts[vid].x + pb * bufs->verts[vid].y + pc * bufs->verts[vid].z + pd;
      if (ev < 0LL) mask = mask | 1ULL;
      if (ev > 0LL) mask = mask | 2ULL;
      hk = hk + 1ULL;
    }
    lk = lk + 1ULL;
  }
  return mask;
}

/* 19a. Helper: pick minimum-straddle partitioning face index in face_pool[st..st+len-1]. */
u64 brep_vk_bsp_pick_split(const VkPolyShellBufs *bufs, const u64 *face_pool, u64 st, u64 len) {
  u64 best_idx = 0ULL; u64 best_str = len + 1ULL; u64 ci = 0ULL;
  while (ci < len) {
    u64 cf = face_pool[st + ci];
    const VkPolySurf *csf = &bufs->surfs[bufs->faces[cf].surf_id];
    i64 pa = csf->p0; i64 pb = csf->p1; i64 pc = csf->p2; i64 pd = csf->p3;
    if (csf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd; }
    u64 n_str = 0ULL; u64 oi = 0ULL;
    while (oi < len) {
      if (oi != ci) {
        if (brep_vk_face_side_mask(bufs, face_pool[st + oi], pa, pb, pc, pd) == 3ULL) {
          n_str = n_str + 1ULL;
        }
      }
      oi = oi + 1ULL;
    }
    if (n_str < best_str) { best_str = n_str; best_idx = ci; }
    ci = ci + 1ULL;
  }
  return best_idx;
}

/* 19. Iterative min-split plane-partitioning BSP builder for general non-convex planar shells. */
u64 brep_vk_bsp_build_nonconvex(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                                VkPolyBspWork *work, VkBsp3DBuf *out_bsp) {
  u64 nf = hdr->n_faces;
  if (work->pool_cap < nf || work->stk_cap == 0ULL || out_bsp->cap < 3ULL) {
    return BREP_ERR_CAPACITY;
  }
  u64 i = 0ULL;
  while (i < nf) { work->face_pool[i] = i; i = i + 1ULL; }
  u64 pool_used = nf; u64 n_alloc = 1ULL;
  work->stk_node[0] = 0ULL; work->stk_start[0] = 0ULL; work->stk_len[0] = nf;
  u64 sp = 1ULL;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 u = work->stk_node[sp]; u64 st = work->stk_start[sp]; u64 len = work->stk_len[sp];
    u64 best_idx = brep_vk_bsp_pick_split(bufs, work->face_pool, st, len);
    u64 pf = work->face_pool[st + best_idx];
    const VkPolySurf *psf = &bufs->surfs[bufs->faces[pf].surf_id];
    i64 pa = psf->p0; i64 pb = psf->p1; i64 pc = psf->p2; i64 pd = psf->p3;
    if (psf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd; }
    if (pool_used + 2ULL * len > work->pool_cap) return BREP_ERR_CAPACITY;
    u64 neg_st = pool_used; u64 neg_len = 0ULL;
    u64 pos_st = pool_used + len; u64 pos_len = 0ULL;
    u64 oi = 0ULL;
    while (oi < len) {
      if (oi != best_idx) {
        u64 of = work->face_pool[st + oi];
        u64 msk = brep_vk_face_side_mask(bufs, of, pa, pb, pc, pd);
        if ((msk & 1ULL) != 0ULL) {
          work->face_pool[neg_st + neg_len] = of; neg_len = neg_len + 1ULL;
        }
        if ((msk & 2ULL) != 0ULL) {
          work->face_pool[pos_st + pos_len] = of; pos_len = pos_len + 1ULL;
        }
      }
      oi = oi + 1ULL;
    }
    pool_used = pos_st + pos_len;
    out_bsp->nodes[u].a = pa; out_bsp->nodes[u].b = pb;
    out_bsp->nodes[u].c = pc; out_bsp->nodes[u].d = pd;
    out_bsp->nodes[u].is_leaf = 0ULL; out_bsp->nodes[u].solid = 0ULL;
    if (neg_len == 0ULL) {
      out_bsp->nodes[u].child_neg = VKPOLY_SENTINEL_IN;
    } else {
      if (n_alloc + 2ULL >= out_bsp->cap || sp >= work->stk_cap) return BREP_ERR_CAPACITY;
      u64 cn = n_alloc; n_alloc = n_alloc + 1ULL;
      out_bsp->nodes[u].child_neg = cn;
      work->stk_node[sp] = cn; work->stk_start[sp] = neg_st; work->stk_len[sp] = neg_len;
      sp = sp + 1ULL;
    }
    if (pos_len == 0ULL) {
      out_bsp->nodes[u].child_pos = VKPOLY_SENTINEL_OUT;
    } else {
      if (n_alloc + 2ULL >= out_bsp->cap || sp >= work->stk_cap) return BREP_ERR_CAPACITY;
      u64 cp_nd = n_alloc; n_alloc = n_alloc + 1ULL;
      out_bsp->nodes[u].child_pos = cp_nd;
      work->stk_node[sp] = cp_nd; work->stk_start[sp] = pos_st; work->stk_len[sp] = pos_len;
      sp = sp + 1ULL;
    }
  }
  u64 in_leaf = n_alloc; u64 out_leaf = n_alloc + 1ULL; u64 total = n_alloc + 2ULL;
  if (total > out_bsp->cap) return BREP_ERR_CAPACITY;
  i = 0ULL;
  while (i < n_alloc) {
    if (out_bsp->nodes[i].child_neg == VKPOLY_SENTINEL_IN) {
      out_bsp->nodes[i].child_neg = in_leaf;
    } else if (out_bsp->nodes[i].child_neg == VKPOLY_SENTINEL_OUT) {
      out_bsp->nodes[i].child_neg = out_leaf;
    }
    if (out_bsp->nodes[i].child_pos == VKPOLY_SENTINEL_IN) {
      out_bsp->nodes[i].child_pos = in_leaf;
    } else if (out_bsp->nodes[i].child_pos == VKPOLY_SENTINEL_OUT) {
      out_bsp->nodes[i].child_pos = out_leaf;
    }
    i = i + 1ULL;
  }
  out_bsp->nodes[in_leaf].a = 0LL; out_bsp->nodes[in_leaf].b = 0LL;
  out_bsp->nodes[in_leaf].c = 0LL; out_bsp->nodes[in_leaf].d = 0LL;
  out_bsp->nodes[in_leaf].is_leaf = 1ULL; out_bsp->nodes[in_leaf].solid = 1ULL;
  out_bsp->nodes[in_leaf].child_neg = 0ULL; out_bsp->nodes[in_leaf].child_pos = 0ULL;
  out_bsp->nodes[out_leaf].a = 0LL; out_bsp->nodes[out_leaf].b = 0LL;
  out_bsp->nodes[out_leaf].c = 0LL; out_bsp->nodes[out_leaf].d = 0LL;
  out_bsp->nodes[out_leaf].is_leaf = 1ULL; out_bsp->nodes[out_leaf].solid = 0ULL;
  out_bsp->nodes[out_leaf].child_neg = 0ULL; out_bsp->nodes[out_leaf].child_pos = 0ULL;
  out_bsp->count = total;
  return BREP_OK;
}

/* 20a. Helper: validate integer-grid planar shell & test convexity (0=nonconv, 1=conv, >1=err). */
u64 brep_vk_bsp_check_planar(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) {
  if (hdr->n_shells != 1ULL) return BREP_ERR_UNSUPPORTED;
  u64 nv = hdr->n_verts; u64 nf = hdr->n_faces; u64 i = 0ULL;
  while (i < nv) {
    if (bufs->verts[i].w != 1LL) return BREP_ERR_CERT_FAIL;
    if (((u64)bufs->verts[i].x + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)bufs->verts[i].y + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)bufs->verts[i].z + VKPOLY_COORD_BOUND) > VKPOLY_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  u64 is_convex = 1ULL; u64 f = 0ULL;
  while (f < nf) {
    const VkPolySurf *sf = &bufs->surfs[bufs->faces[f].surf_id];
    if (sf->kind != VKPOLY_SURF_PLANE) return BREP_ERR_UNSUPPORTED;
    i64 pa = sf->p0; i64 pb = sf->p1; i64 pc = sf->p2; i64 pd = sf->p3;
    if (sf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd; }
    if (brep_vk_face_side_mask(bufs, f, pa, pb, pc, pd) != 0ULL) return BREP_ERR_CERT_FAIL;
    if (is_convex != 0ULL) {
      u64 vi = 0ULL;
      while (vi < nv) {
        if (pa * bufs->verts[vi].x + pb * bufs->verts[vi].y +
            pc * bufs->verts[vi].z + pd > 0LL) {
          is_convex = 0ULL;
        }
        vi = vi + 1ULL;
      }
    }
    f = f + 1ULL;
  }
  return is_convex;
}

/* 20b. Helper: verify Bsp3DFlatWf, exterior-infinity OUT, & face-side sn=1, sp=0 for all faces. */
u64 brep_vk_bsp_verify_faces(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                             VkPolyBspWork *work, const VkBsp3DBuf *out_bsp) {
  u64 nf = hdr->n_faces; u64 nn = out_bsp->count;
  if (nn < 3ULL || nn > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < nn) {
    u64 il = out_bsp->nodes[i].is_leaf;
    if (il == 1ULL) {
      if (out_bsp->nodes[i].solid > 1ULL || out_bsp->nodes[i].child_neg != 0ULL ||
          out_bsp->nodes[i].child_pos != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    } else if (il == 0ULL) {
      if (out_bsp->nodes[i].solid != 0ULL ||
          out_bsp->nodes[i].child_neg <= i || out_bsp->nodes[i].child_neg >= nn ||
          out_bsp->nodes[i].child_pos <= i || out_bsp->nodes[i].child_pos >= nn) {
        return BREP_ERR_CERT_FAIL;
      }
    } else { return BREP_ERR_CERT_FAIL; }
    i = i + 1ULL;
  }
  if (brep_vk_bsp_eval_inf(out_bsp->nodes, nn) != 0ULL) return BREP_ERR_CERT_FAIL;
  u64 f = 0ULL;
  while (f < nf) {
    const VkPolySurf *sf = &bufs->surfs[bufs->faces[f].surf_id];
    i64 pa = sf->p0; i64 pb = sf->p1; i64 pc = sf->p2; i64 pd = sf->p3;
    if (sf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd; }
    u64 aa = (u64)pa; if (pa < 0LL) aa = 0ULL - aa;
    u64 ab = (u64)pb; if (pb < 0LL) ab = 0ULL - ab;
    u64 ac = (u64)pc; if (pc < 0LL) ac = 0ULL - ac;
    u64 proj = 5ULL;
    if (ac >= aa && ac >= ab) { if (pc > 0LL) { proj = 0ULL; } else { proj = 1ULL; } }
    else if (ab >= aa && ab > ac) { if (pb > 0LL) { proj = 2ULL; } else { proj = 3ULL; } }
    else if (pa > 0LL) { proj = 4ULL; }
    u64 flp = bufs->faces[f].first_loop; u64 nlc = bufs->faces[f].n_loops;
    if (nlc > work->ear_loops_cap) return BREP_ERR_CAPACITY;
    u64 pt_cur = 0ULL; u64 lk = 0ULL;
    while (lk < nlc) {
      u64 fhe = bufs->loops[flp + lk].first_he; u64 nhc = bufs->loops[flp + lk].n_hes;
      if (pt_cur + nhc > work->ear_pts_cap) return BREP_ERR_CAPACITY;
      work->ear_loops[lk].start = pt_cur; work->ear_loops[lk].count = nhc;
      u64 cur_h = fhe; u64 hk = 0ULL;
      while (hk < nhc) {
        u64 vid = bufs->hes[cur_h].v0;
        work->ear_vids[pt_cur] = vid;
        work->ear_pts[pt_cur].u = brep_vk_proj_uv(&bufs->verts[vid], proj, 0ULL);
        work->ear_pts[pt_cur].v = brep_vk_proj_uv(&bufs->verts[vid], proj, 1ULL);
        pt_cur = pt_cur + 1ULL; cur_h = bufs->hes[cur_h].next; hk = hk + 1ULL;
      }
      lk = lk + 1ULL;
    }
    if (brep_vk_bridge_and_earclip_face(work->ear_pts, pt_cur, work->ear_loops,
                                        nlc, work->ear_out) != BREP_OK ||
        work->ear_out->n_tris == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 v0 = work->ear_vids[work->ear_out->tris[0].i0];
    u64 v1 = work->ear_vids[work->ear_out->tris[0].i1];
    u64 v2 = work->ear_vids[work->ear_out->tris[0].i2];
    i64 px = bufs->verts[v0].x + bufs->verts[v1].x + bufs->verts[v2].x;
    i64 py = bufs->verts[v0].y + bufs->verts[v1].y + bufs->verts[v2].y;
    i64 pz = bufs->verts[v0].z + bufs->verts[v1].z + bufs->verts[v2].z;
    if (pa * px + pb * py + pc * pz + pd * 3LL != 0LL) return BREP_ERR_CERT_FAIL;
    work->fq_tmp.px = px; work->fq_tmp.py = py; work->fq_tmp.pz = pz;
    work->fq_tmp.w = 3LL; work->fq_tmp.nx = pa; work->fq_tmp.ny = pb; work->fq_tmp.nz = pc;
    work->fq_tmp.dir_s = 0LL - 1LL;
    u64 sn = brep_vk_bsp_eval_face_side(out_bsp->nodes, nn, &work->fq_tmp);
    work->fq_tmp.dir_s = 1LL;
    u64 sp_s = brep_vk_bsp_eval_face_side(out_bsp->nodes, nn, &work->fq_tmp);
    if (sn != 1ULL || sp_s != 0ULL) return BREP_ERR_CERT_FAIL;
    f = f + 1ULL;
  }
  return BREP_OK;
}

/* 20. Verified exact polyhedral shell -> Bsp3D builder with volume, inf, & face-side checks. */
u64 brep_vk_shell_to_bsp(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                         VkPolyBspWork *work, VkBsp3DBuf *out_bsp) {
  if (brep_vk_check_shell_wf(hdr, bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 chk = brep_vk_bsp_check_planar(hdr, bufs);
  if (chk > 1ULL) return chk;
  u64 nf = hdr->n_faces;
  brep_vk_shell_signed_vol6(hdr, bufs, &work->vol6_tmp);
  if (work->vol6_tmp.hi < 0LL || (work->vol6_tmp.hi == 0LL && work->vol6_tmp.lo == 0ULL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (chk != 0ULL) {
    u64 total = nf + 2ULL;
    if (out_bsp->cap < total) return BREP_ERR_CAPACITY;
    u64 out_leaf = nf + 1ULL;
    u64 f = 0ULL;
    while (f < nf) {
      const VkPolySurf *sf = &bufs->surfs[bufs->faces[f].surf_id];
      i64 pa = sf->p0; i64 pb = sf->p1; i64 pc = sf->p2; i64 pd = sf->p3;
      if (sf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd; }
      out_bsp->nodes[f].a = pa; out_bsp->nodes[f].b = pb;
      out_bsp->nodes[f].c = pc; out_bsp->nodes[f].d = pd;
      out_bsp->nodes[f].is_leaf = 0ULL; out_bsp->nodes[f].solid = 0ULL;
      out_bsp->nodes[f].child_neg = f + 1ULL; out_bsp->nodes[f].child_pos = out_leaf;
      f = f + 1ULL;
    }
    out_bsp->nodes[nf].a = 0LL; out_bsp->nodes[nf].b = 0LL;
    out_bsp->nodes[nf].c = 0LL; out_bsp->nodes[nf].d = 0LL;
    out_bsp->nodes[nf].is_leaf = 1ULL; out_bsp->nodes[nf].solid = 1ULL;
    out_bsp->nodes[nf].child_neg = 0ULL; out_bsp->nodes[nf].child_pos = 0ULL;
    out_bsp->nodes[out_leaf].a = 0LL; out_bsp->nodes[out_leaf].b = 0LL;
    out_bsp->nodes[out_leaf].c = 0LL; out_bsp->nodes[out_leaf].d = 0LL;
    out_bsp->nodes[out_leaf].is_leaf = 1ULL; out_bsp->nodes[out_leaf].solid = 0ULL;
    out_bsp->nodes[out_leaf].child_neg = 0ULL; out_bsp->nodes[out_leaf].child_pos = 0ULL;
    out_bsp->count = total;
  } else {
    u64 rc_nc = brep_vk_bsp_build_nonconvex(hdr, bufs, work, out_bsp);
    if (rc_nc != BREP_OK) return rc_nc;
  }
  return brep_vk_bsp_verify_faces(hdr, bufs, work, out_bsp);
}

/* 21. Exact 3x3 Cramer solver for plane triple (i, j, l) with det > 0 sign normalization. */
u64 brep_vk_cramer_triple(const VkMinkPlane *planes, u64 i, u64 j, u64 l,
                          VkPolyCramerPt *out) {
  i64 a1 = planes[i].a; i64 b1 = planes[i].b; i64 c1 = planes[i].c; i64 d1 = planes[i].d;
  i64 a2 = planes[j].a; i64 b2 = planes[j].b; i64 c2 = planes[j].c; i64 d2 = planes[j].d;
  i64 a3 = planes[l].a; i64 b3 = planes[l].b; i64 c3 = planes[l].c; i64 d3 = planes[l].d;
  i64 m23_bc = b2 * c3 - b3 * c2; i64 m23_ac = a2 * c3 - a3 * c2; i64 m23_ab = a2 * b3 - a3 * b2;
  i64 det = a1 * m23_bc - b1 * m23_ac + c1 * m23_ab;
  if (det == 0LL) return BREP_ERR_DEGENERATE;
  i64 m13_bc = b1 * c3 - b3 * c1; i64 m12_bc = b1 * c2 - b2 * c1;
  i64 m13_ac = a1 * c3 - a3 * c1; i64 m12_ac = a1 * c2 - a2 * c1;
  i64 m13_ab = a1 * b3 - a3 * b1; i64 m12_ab = a1 * b2 - a2 * b1;
  i64 nd1 = 0LL - d1; i64 nd2 = 0LL - d2; i64 nd3 = 0LL - d3;
  u64 xlo = (u64)(nd1 * m23_bc); i64 xhi = brep_vk_mul128_hi(nd1, m23_bc);
  u64 tl = (u64)(d2 * m13_bc); i64 th = brep_vk_mul128_hi(d2, m13_bc);
  u64 nlo = xlo + tl; i64 cy = 0LL; if (nlo < xlo) cy = 1LL; xlo = nlo; xhi = xhi + th + cy;
  tl = (u64)(nd3 * m12_bc); th = brep_vk_mul128_hi(nd3, m12_bc);
  nlo = xlo + tl; cy = 0LL; if (nlo < xlo) cy = 1LL; xlo = nlo; xhi = xhi + th + cy;
  u64 ylo = (u64)(d1 * m23_ac); i64 yhi = brep_vk_mul128_hi(d1, m23_ac);
  tl = (u64)(nd2 * m13_ac); th = brep_vk_mul128_hi(nd2, m13_ac);
  nlo = ylo + tl; cy = 0LL; if (nlo < ylo) cy = 1LL; ylo = nlo; yhi = yhi + th + cy;
  tl = (u64)(d3 * m12_ac); th = brep_vk_mul128_hi(d3, m12_ac);
  nlo = ylo + tl; cy = 0LL; if (nlo < ylo) cy = 1LL; ylo = nlo; yhi = yhi + th + cy;
  u64 zlo = (u64)(nd1 * m23_ab); i64 zhi = brep_vk_mul128_hi(nd1, m23_ab);
  tl = (u64)(d2 * m13_ab); th = brep_vk_mul128_hi(d2, m13_ab);
  nlo = zlo + tl; cy = 0LL; if (nlo < zlo) cy = 1LL; zlo = nlo; zhi = zhi + th + cy;
  tl = (u64)(nd3 * m12_ab); th = brep_vk_mul128_hi(nd3, m12_ab);
  nlo = zlo + tl; cy = 0LL; if (nlo < zlo) cy = 1LL; zlo = nlo; zhi = zhi + th + cy;
  if (det < 0LL) {
    det = 0LL - det;
    if (xlo == 0ULL) { xhi = 0LL - xhi; } else { xlo = 0ULL - xlo; xhi = (0LL - xhi) - 1LL; }
    if (ylo == 0ULL) { yhi = 0LL - yhi; } else { ylo = 0ULL - ylo; yhi = (0LL - yhi) - 1LL; }
    if (zlo == 0ULL) { zhi = 0LL - zhi; } else { zlo = 0ULL - zlo; zhi = (0LL - zhi) - 1LL; }
  }
  out->nx.lo = xlo; out->nx.hi = xhi; out->ny.lo = ylo; out->ny.hi = yhi;
  out->nz.lo = zlo; out->nz.hi = zhi; out->det = det; out->pad = 0ULL;
  return BREP_OK;
}

/* 22. Exact 128-bit half-space feasibility filter: a_m*X + b_m*Y + c_m*Z + d_m*W <= 0 for all m. */
u64 brep_vk_check_pt_in_hspaces(const VkMinkPlane *planes, u64 k, const VkPolyCramerPt *pt) {
  i64 det = pt->det;
  if (det <= 0LL) return BREP_ERR_CERT_FAIL;
  u64 xlo = pt->nx.lo; i64 xhi = pt->nx.hi;
  u64 ylo = pt->ny.lo; i64 yhi = pt->ny.hi;
  u64 zlo = pt->nz.lo; i64 zhi = pt->nz.hi;
  u64 m = 0ULL;
  while (m < k) {
    i64 pa = planes[m].a; i64 pb = planes[m].b; i64 pc = planes[m].c; i64 pd = planes[m].d;
    u64 elo = xlo * (u64)pa; i64 ehi = xhi * pa + brep_vk_mul_u64_i64_hi(xlo, pa);
    u64 tl = ylo * (u64)pb; i64 th = yhi * pb + brep_vk_mul_u64_i64_hi(ylo, pb);
    u64 nlo = elo + tl; i64 cy = 0LL; if (nlo < elo) cy = 1LL; elo = nlo; ehi = ehi + th + cy;
    tl = zlo * (u64)pc; th = zhi * pc + brep_vk_mul_u64_i64_hi(zlo, pc);
    nlo = elo + tl; cy = 0LL; if (nlo < elo) cy = 1LL; elo = nlo; ehi = ehi + th + cy;
    tl = (u64)(pd * det); th = brep_vk_mul128_hi(pd, det);
    nlo = elo + tl; cy = 0LL; if (nlo < elo) cy = 1LL; elo = nlo; ehi = ehi + th + cy;
    if (ehi > 0LL || (ehi == 0LL && elo != 0ULL)) return BREP_ERR_CERT_FAIL;
    m = m + 1ULL;
  }
  return BREP_OK;
}

/* 23. Exact GCD-reduction of feasible 128-bit Cramer vertex into bounded i64 VkPolyVert. */
u64 brep_vk_reduce_cramer_vert(const VkPolyCramerPt *pt, VkPolyVert *out_v) {
  if (pt->det <= 0LL) return BREP_ERR_CERT_FAIL;
  u64 w = (u64)pt->det; u64 g = w; u64 c_idx = 0ULL;
  while (c_idx < 3ULL) {
    u64 lo = pt->nz.lo; i64 hi = pt->nz.hi;
    if (c_idx == 0ULL) { lo = pt->nx.lo; hi = pt->nx.hi; }
    else if (c_idx == 1ULL) { lo = pt->ny.lo; hi = pt->ny.hi; }
    u64 uhi = (u64)hi;
    if (hi < 0LL) {
      if (lo == 0ULL) { uhi = 0ULL - uhi; } else { lo = 0ULL - lo; uhi = (0ULL - uhi) - 1ULL; }
    }
    u64 r = uhi - (uhi / g) * g; u64 bit = 64ULL;
    while (bit > 0ULL) {
      bit = bit - 1ULL;
      r = (r << 1ULL) | ((lo >> bit) & 1ULL);
      if (r >= g) r = r - g;
    }
    g = brep_vk_gcd_u64(g, r);
    c_idx = c_idx + 1ULL;
  }
  u64 w_red = w / g;
  if (w_red == 0ULL || w_red > VKPOLY_HOM_BOUND) return BREP_ERR_CAPACITY;
  c_idx = 0ULL;
  while (c_idx < 3ULL) {
    u64 lo = pt->nz.lo; i64 hi = pt->nz.hi;
    if (c_idx == 0ULL) { lo = pt->nx.lo; hi = pt->nx.hi; }
    else if (c_idx == 1ULL) { lo = pt->ny.lo; hi = pt->ny.hi; }
    u64 neg = 0ULL; u64 uhi = (u64)hi;
    if (hi < 0LL) {
      neg = 1ULL;
      if (lo == 0ULL) { uhi = 0ULL - uhi; } else { lo = 0ULL - lo; uhi = (0ULL - uhi) - 1ULL; }
    }
    u64 qhi = uhi / g;
    if (qhi != 0ULL) return BREP_ERR_CAPACITY;
    u64 r = uhi - qhi * g; u64 qlo = 0ULL; u64 bit = 64ULL;
    while (bit > 0ULL) {
      bit = bit - 1ULL;
      r = (r << 1ULL) | ((lo >> bit) & 1ULL);
      qlo = qlo << 1ULL;
      if (r >= g) { r = r - g; qlo = qlo | 1ULL; }
    }
    if (qlo > VKPOLY_HOM_BOUND) return BREP_ERR_CAPACITY;
    i64 sv = (i64)qlo; if (neg != 0ULL) sv = 0LL - sv;
    if (c_idx == 0ULL) { out_v->x = sv; }
    else if (c_idx == 1ULL) { out_v->y = sv; }
    else { out_v->z = sv; }
    c_idx = c_idx + 1ULL;
  }
  out_v->w = (i64)w_red;
  return BREP_OK;
}

/* 24a. Helper: enumerate triples (i<j<l), filter feasible Cramer verts, dedup into out_bufs. */
u64 brep_vk_mat_collect_verts(const VkMinkPlane *planes, u64 k, VkPolyMatWork *work,
                              const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) {
  u64 n_verts = 0ULL; u64 i = 0ULL;
  while (i < k) {
    u64 j = i + 1ULL;
    while (j < k) {
      u64 l = j + 1ULL;
      while (l < k) {
        if (brep_vk_cramer_triple(planes, i, j, l, &work->cpt_tmp) == BREP_OK) {
          if (brep_vk_check_pt_in_hspaces(planes, k, &work->cpt_tmp) == BREP_OK) {
            u64 rc_r = brep_vk_reduce_cramer_vert(&work->cpt_tmp, &work->cand_tmp);
            if (rc_r != BREP_OK) return rc_r;
            u64 dup = 0ULL; u64 vi = 0ULL;
            while (vi < n_verts && dup == 0ULL) {
              if (brep_vk_hom_pt_eq(&out_bufs->verts[vi], &work->cand_tmp) == 1ULL) dup = 1ULL;
              vi = vi + 1ULL;
            }
            if (dup == 0ULL) {
              if (n_verts >= out_bufs->verts_cap) return BREP_ERR_CAPACITY;
              out_bufs->verts[n_verts].x = work->cand_tmp.x;
              out_bufs->verts[n_verts].y = work->cand_tmp.y;
              out_bufs->verts[n_verts].z = work->cand_tmp.z;
              out_bufs->verts[n_verts].w = work->cand_tmp.w;
              n_verts = n_verts + 1ULL;
            }
          }
        }
        l = l + 1ULL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  if (n_verts < 4ULL) return BREP_ERR_DEGENERATE;
  out_hdr->n_verts = n_verts;
  return BREP_OK;
}

/* 24b. Helper: exact 128-bit angular CCW sort of face_verts[0..c-1] on dominant-axis proj. */
u64 brep_vk_mat_sort_face(const VkPolyShellBufs *out_bufs, u64 *face_verts, u64 c, u64 proj) {
  u64 piv = 0ULL; u64 si = 1ULL;
  while (si < c) {
    u64 va = face_verts[si]; u64 vb = face_verts[piv];
    i64 wa = out_bufs->verts[va].w; i64 wb = out_bufs->verts[vb].w;
    i64 du = brep_vk_proj_uv(&out_bufs->verts[va], proj, 0ULL) * wb -
             brep_vk_proj_uv(&out_bufs->verts[vb], proj, 0ULL) * wa;
    i64 dv = brep_vk_proj_uv(&out_bufs->verts[va], proj, 1ULL) * wb -
             brep_vk_proj_uv(&out_bufs->verts[vb], proj, 1ULL) * wa;
    if (du < 0LL || (du == 0LL && dv < 0LL)) piv = si;
    si = si + 1ULL;
  }
  u64 tmp_v = face_verts[0];
  face_verts[0] = face_verts[piv]; face_verts[piv] = tmp_v;
  u64 v0_id = face_verts[0];
  i64 u0 = brep_vk_proj_uv(&out_bufs->verts[v0_id], proj, 0ULL);
  i64 s0 = brep_vk_proj_uv(&out_bufs->verts[v0_id], proj, 1ULL);
  i64 w0 = out_bufs->verts[v0_id].w;
  si = 2ULL;
  while (si < c) {
    u64 key = face_verts[si];
    i64 wk = out_bufs->verts[key].w;
    i64 duk = brep_vk_proj_uv(&out_bufs->verts[key], proj, 0ULL) * w0 - u0 * wk;
    i64 dsk = brep_vk_proj_uv(&out_bufs->verts[key], proj, 1ULL) * w0 - s0 * wk;
    u64 pos = si; u64 mv = 1ULL;
    while (pos > 1ULL && mv != 0ULL) {
      u64 pv_id = face_verts[pos - 1ULL];
      i64 wp = out_bufs->verts[pv_id].w;
      i64 dup = brep_vk_proj_uv(&out_bufs->verts[pv_id], proj, 0ULL) * w0 - u0 * wp;
      i64 dsp = brep_vk_proj_uv(&out_bufs->verts[pv_id], proj, 1ULL) * w0 - s0 * wp;
      u64 clo = (u64)(duk * dsp); i64 chi = brep_vk_mul128_hi(duk, dsp);
      i64 ndsk = 0LL - dsk;
      u64 nlo = clo + (u64)(ndsk * dup); i64 cy = 0LL; if (nlo < clo) cy = 1LL;
      clo = nlo; chi = chi + brep_vk_mul128_hi(ndsk, dup) + cy;
      if (chi > 0LL || (chi == 0LL && clo != 0ULL)) {
        face_verts[pos] = pv_id; pos = pos - 1ULL;
      } else { mv = 0ULL; }
    }
    face_verts[pos] = key;
    si = si + 1ULL;
  }
  return BREP_OK;
}

/* 24. Exact convex half-space intersection vertex & face materializer -> watertight VkPolyShell. */
u64 brep_vk_materialize_hspaces(const VkMinkPlane *planes, u64 k, VkPolyMatWork *work,
                                const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) {
  if (k < 4ULL || k > VKPOLY_MAX_HSPACES) return BREP_ERR_CERT_FAIL;
  u64 m = 0ULL;
  while (m < k) {
    i64 pa = planes[m].a; i64 pb = planes[m].b; i64 pc = planes[m].c; i64 pd = planes[m].d;
    if (((u64)pa + VKPOLY_HSPACE_N_BOUND) > VKPOLY_HSPACE_N_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pb + VKPOLY_HSPACE_N_BOUND) > VKPOLY_HSPACE_N_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pc + VKPOLY_HSPACE_N_BOUND) > VKPOLY_HSPACE_N_SPAN) return BREP_ERR_CERT_FAIL;
    if ((((u64)pa | (u64)pb) | (u64)pc) == 0ULL) return BREP_ERR_CERT_FAIL;
    if (((u64)pd + VKPOLY_HSPACE_D_BOUND) > VKPOLY_HSPACE_D_SPAN) return BREP_ERR_CERT_FAIL;
    m = m + 1ULL;
  }
  u64 rc_v = brep_vk_mat_collect_verts(planes, k, work, out_bufs, out_hdr);
  if (rc_v != BREP_OK) return rc_v;
  u64 n_verts = out_hdr->n_verts;
  u64 n_faces = 0ULL; u64 n_hes = 0ULL; m = 0ULL;
  while (m < k) {
    i64 pa = planes[m].a; i64 pb = planes[m].b; i64 pc = planes[m].c; i64 pd = planes[m].d;
    u64 is_dup_pl = 0ULL; u64 mp = 0ULL;
    while (mp < m && is_dup_pl == 0ULL) {
      i64 qa = planes[mp].a; i64 qb = planes[mp].b; i64 qc = planes[mp].c; i64 qd = planes[mp].d;
      if (pa * qb == qa * pb && pa * qc == qa * pc && pb * qc == qb * pc &&
          (pa * qa + pb * qb + pc * qc) > 0LL) {
        if ((u64)(pa * qd) == (u64)(qa * pd) &&
            brep_vk_mul128_hi(pa, qd) == brep_vk_mul128_hi(qa, pd) &&
            (u64)(pb * qd) == (u64)(qb * pd) &&
            brep_vk_mul128_hi(pb, qd) == brep_vk_mul128_hi(qb, pd) &&
            (u64)(pc * qd) == (u64)(qc * pd) &&
            brep_vk_mul128_hi(pc, qd) == brep_vk_mul128_hi(qc, pd)) {
          is_dup_pl = 1ULL;
        }
      }
      mp = mp + 1ULL;
    }
    if (is_dup_pl == 0ULL) {
      u64 c = 0ULL; u64 vi = 0ULL;
      while (vi < n_verts) {
        i64 vx = out_bufs->verts[vi].x; i64 vy = out_bufs->verts[vi].y;
        i64 vz = out_bufs->verts[vi].z; i64 vw = out_bufs->verts[vi].w;
        u64 elo = (u64)(pa * vx); i64 ehi = brep_vk_mul128_hi(pa, vx);
        u64 nlo = elo + (u64)(pb * vy); i64 cy = 0LL; if (nlo < elo) cy = 1LL;
        elo = nlo; ehi = ehi + brep_vk_mul128_hi(pb, vy) + cy;
        nlo = elo + (u64)(pc * vz); cy = 0LL; if (nlo < elo) cy = 1LL;
        elo = nlo; ehi = ehi + brep_vk_mul128_hi(pc, vz) + cy;
        nlo = elo + (u64)(pd * vw); cy = 0LL; if (nlo < elo) cy = 1LL;
        elo = nlo; ehi = ehi + brep_vk_mul128_hi(pd, vw) + cy;
        if (elo == 0ULL && ehi == 0LL) {
          if (c >= work->face_verts_cap) return BREP_ERR_CAPACITY;
          work->face_verts[c] = vi; c = c + 1ULL;
        }
        vi = vi + 1ULL;
      }
      if (c >= 3ULL) {
        if (n_faces >= out_bufs->surfs_cap || n_faces >= out_bufs->faces_cap ||
            n_faces >= out_bufs->loops_cap || n_hes + c > out_bufs->hes_cap) {
          return BREP_ERR_CAPACITY;
        }
        u64 aa = (u64)pa; if (pa < 0LL) aa = 0ULL - aa;
        u64 ab = (u64)pb; if (pb < 0LL) ab = 0ULL - ab;
        u64 ac = (u64)pc; if (pc < 0LL) ac = 0ULL - ac;
        u64 proj = 5ULL;
        if (ac >= aa && ac >= ab) { if (pc > 0LL) { proj = 0ULL; } else { proj = 1ULL; } }
        else if (ab >= aa && ab > ac) { if (pb > 0LL) { proj = 2ULL; } else { proj = 3ULL; } }
        else if (pa > 0LL) { proj = 4ULL; }
        brep_vk_mat_sort_face(out_bufs, work->face_verts, c, proj);
        out_bufs->surfs[n_faces].kind = VKPOLY_SURF_PLANE;
        out_bufs->surfs[n_faces].p0 = pa; out_bufs->surfs[n_faces].p1 = pb;
        out_bufs->surfs[n_faces].p2 = pc; out_bufs->surfs[n_faces].p3 = pd;
        out_bufs->surfs[n_faces].orient = 1LL; out_bufs->surfs[n_faces].tag0 = 0ULL;
        out_bufs->surfs[n_faces].tag1 = m;
        out_bufs->faces[n_faces].surf_id = n_faces; out_bufs->faces[n_faces].first_loop = n_faces;
        out_bufs->faces[n_faces].n_loops = 1ULL; out_bufs->faces[n_faces].topo_tag = m;
        out_bufs->loops[n_faces].face_id = n_faces; out_bufs->loops[n_faces].first_he = n_hes;
        out_bufs->loops[n_faces].n_hes = c; out_bufs->loops[n_faces].is_hole = 0ULL;
        u64 e_i = 0ULL;
        while (e_i < c) {
          u64 en = e_i + 1ULL; if (en == c) en = 0ULL;
          u64 ep = c - 1ULL; if (e_i > 0ULL) ep = e_i - 1ULL;
          out_bufs->hes[n_hes + e_i].v0 = work->face_verts[e_i];
          out_bufs->hes[n_hes + e_i].v1 = work->face_verts[en];
          out_bufs->hes[n_hes + e_i].twin = 0ULL;
          out_bufs->hes[n_hes + e_i].next = n_hes + en;
          out_bufs->hes[n_hes + e_i].prev = n_hes + ep;
          out_bufs->hes[n_hes + e_i].loop_id = n_faces;
          e_i = e_i + 1ULL;
        }
        n_hes = n_hes + c; n_faces = n_faces + 1ULL;
      }
    }
    m = m + 1ULL;
  }
  if (n_faces < 4ULL || n_hes < 12ULL) return BREP_ERR_DEGENERATE;
  if (brep_vk_pair_twins(out_bufs->hes, n_hes) != BREP_OK) return BREP_ERR_DEGENERATE;
  out_hdr->n_verts = n_verts; out_hdr->n_surfs = n_faces; out_hdr->n_faces = n_faces;
  out_hdr->n_loops = n_faces; out_hdr->n_hes = n_hes;
  out_hdr->scale_den = 1LL; out_hdr->n_shells = 1ULL; out_hdr->flags = 0ULL;
  return brep_vk_check_shell_wf(out_hdr, out_bufs);
}

/* 25a. Helper: pack micron vertices, GCD-reduced edges, & he_edge_map for StepExport v2. */
u64 brep_vk_step_pack_ve(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                         const VkPolyStepPackBufs *sbufs) {
  u64 nv = hdr->n_verts; u64 nh = hdr->n_hes; u64 ne_exp = nh >> 1ULL;
  u64 sd = (u64)hdr->scale_den; u64 i = 0ULL;
  while (i < nv) {
    u64 den = (u64)bufs->verts[i].w * sd; u64 half = den >> 1ULL;
    i64 vx = bufs->verts[i].x; i64 vy = bufs->verts[i].y; i64 vz = bufs->verts[i].z;
    u64 ax = (u64)vx; if (vx < 0LL) ax = 0ULL - ax;
    u64 ay = (u64)vy; if (vy < 0LL) ay = 0ULL - ay;
    u64 az = (u64)vz; if (vz < 0LL) az = 0ULL - az;
    i64 sx = (i64)((ax * 1000000ULL + half) / den); if (vx < 0LL) sx = 0LL - sx;
    i64 sy = (i64)((ay * 1000000ULL + half) / den); if (vy < 0LL) sy = 0LL - sy;
    i64 sz = (i64)((az * 1000000ULL + half) / den); if (vz < 0LL) sz = 0LL - sz;
    sbufs->verts[i].geom_vert_id = i;
    sbufs->verts[i].x_um = sx; sbufs->verts[i].y_um = sy; sbufs->verts[i].z_um = sz;
    i = i + 1ULL;
  }
  u64 ne = 0ULL; i = 0ULL;
  while (i < nh) {
    u64 tw = bufs->hes[i].twin;
    if (i < tw) {
      if (ne >= ne_exp) return BREP_ERR_CERT_FAIL;
      u64 vs = bufs->hes[i].v0; u64 ve = bufs->hes[i].v1;
      i64 dx = sbufs->verts[ve].x_um - sbufs->verts[vs].x_um;
      i64 dy = sbufs->verts[ve].y_um - sbufs->verts[vs].y_um;
      i64 dz = sbufs->verts[ve].z_um - sbufs->verts[vs].z_um;
      if ((((u64)dx | (u64)dy) | (u64)dz) == 0ULL) return BREP_ERR_DEGENERATE;
      u64 adx = (u64)dx; if (dx < 0LL) adx = 0ULL - adx;
      u64 ady = (u64)dy; if (dy < 0LL) ady = 0ULL - ady;
      u64 adz = (u64)dz; if (dz < 0LL) adz = 0ULL - adz;
      u64 g = brep_vk_gcd_u64(adx, brep_vk_gcd_u64(ady, adz));
      if (g > 1ULL) { adx = adx / g; ady = ady / g; adz = adz / g; }
      u64 mx = adx; if (ady > mx) mx = ady; if (adz > mx) mx = adz;
      if (mx > 0ULL && mx <= 1000000ULL) {
        u64 mult = 1000000ULL / mx; adx = adx * mult; ady = ady * mult; adz = adz * mult;
      }
      i64 sdx = (i64)adx; if (dx < 0LL) sdx = 0LL - sdx;
      i64 sdy = (i64)ady; if (dy < 0LL) sdy = 0LL - sdy;
      i64 sdz = (i64)adz; if (dz < 0LL) sdz = 0LL - sdz;
      sbufs->edges[ne].geom_edge_id = ne;
      sbufs->edges[ne].v_start = (u32)vs; sbufs->edges[ne].v_end = (u32)ve;
      sbufs->edges[ne].dir_x_um = sdx; sbufs->edges[ne].dir_y_um = sdy;
      sbufs->edges[ne].dir_z_um = sdz; sbufs->edges[ne].len_um = 1000000ULL;
      sbufs->edges[ne].curve_kind = 1u; sbufs->edges[ne].flags = 0u; sbufs->edges[ne].pad = 0ULL;
      sbufs->he_edge_map[i] = ne; sbufs->he_edge_map[tw] = ne;
      ne = ne + 1ULL;
    }
    i = i + 1ULL;
  }
  if (ne != ne_exp) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 25b. Helper: pack half-edge rings & loop descriptors for StepExport v2. */
u64 brep_vk_step_pack_hl(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                         const VkPolyStepPackBufs *sbufs) {
  u64 nl = hdr->n_loops; u64 nh = hdr->n_hes;
  u64 he_cur = 0ULL; u64 l = 0ULL;
  while (l < nl) {
    u64 hs_start = he_cur; u64 hc = bufs->loops[l].n_hes;
    u64 fhe = bufs->loops[l].first_he; u64 cur_h = fhe;
    u64 k = 0ULL;
    while (k < hc) {
      if (k > 0ULL && cur_h == fhe) return BREP_ERR_CERT_FAIL;
      if (bufs->hes[cur_h].loop_id != l) return BREP_ERR_CERT_FAIL;
      u32 sn = 0u; if (cur_h < bufs->hes[cur_h].twin) sn = 1u;
      sbufs->hes[he_cur].geom_edge_id = (u32)sbufs->he_edge_map[cur_h];
      sbufs->hes[he_cur].sense = sn; sbufs->hes[he_cur].loop_id = (u32)l;
      sbufs->hes[he_cur].pad = 0u;
      he_cur = he_cur + 1ULL; cur_h = bufs->hes[cur_h].next; k = k + 1ULL;
    }
    if (cur_h != fhe) return BREP_ERR_CERT_FAIL;
    u32 iso = 1u; if (bufs->loops[l].is_hole != 0ULL) iso = 0u;
    sbufs->loops[l].he_start = (u32)hs_start; sbufs->loops[l].he_cnt = (u32)hc;
    sbufs->loops[l].is_outer = iso; sbufs->loops[l].face_id = (u32)bufs->loops[l].face_id;
    l = l + 1ULL;
  }
  if (he_cur != nh) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 25c. Helper: pack planar faces with orthogonal axis/ref frames & multi-sheet check. */
u64 brep_vk_step_pack_faces(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                            const VkPolyStepPackBufs *sbufs) {
  u64 nf = hdr->n_faces; u64 nsh = hdr->n_shells; u64 f = 0ULL;
  while (f < nf) {
    const VkPolySurf *sf = &bufs->surfs[bufs->faces[f].surf_id];
    if (sf->kind != VKPOLY_SURF_PLANE) return BREP_ERR_UNSUPPORTED;
    i64 pa = sf->p0; i64 pb = sf->p1; i64 pc = sf->p2;
    if (sf->orient < 0LL) { pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; }
    u64 aa = (u64)pa; if (pa < 0LL) aa = 0ULL - aa;
    u64 ab = (u64)pb; if (pb < 0LL) ab = 0ULL - ab;
    u64 ac = (u64)pc; if (pc < 0LL) ac = 0ULL - ac;
    u64 g = brep_vk_gcd_u64(aa, brep_vk_gcd_u64(ab, ac));
    if (g > 1ULL) { aa = aa / g; ab = ab / g; ac = ac / g; }
    u64 mx = aa; if (ab > mx) mx = ab; if (ac > mx) mx = ac;
    if (mx > 0ULL && mx <= 1000000ULL) {
      u64 mult = 1000000ULL / mx; aa = aa * mult; ab = ab * mult; ac = ac * mult;
    }
    i64 axx = (i64)aa; if (pa < 0LL) axx = 0LL - axx;
    i64 axy = (i64)ab; if (pb < 0LL) axy = 0LL - axy;
    i64 axz = (i64)ac; if (pc < 0LL) axz = 0LL - axz;
    i64 rfx = 1000000LL; i64 rfy = 0LL; i64 rfz = 0LL;
    if (axx != 0LL || axy != 0LL) { rfx = 0LL - axy; rfy = axx; rfz = 0LL; }
    u64 v_orig = bufs->hes[bufs->loops[bufs->faces[f].first_loop].first_he].v0;
    u64 sh_id = 0ULL; if (nsh > 1ULL) sh_id = sf->tag0;
    sbufs->faces[f].face_id = (u32)f; sbufs->faces[f].sheet_id = (u32)sh_id;
    sbufs->faces[f].surf_kind = 1u; sbufs->faces[f].orient = 1u;
    sbufs->faces[f].loop_start = (u32)bufs->faces[f].first_loop;
    sbufs->faces[f].loop_cnt = (u32)bufs->faces[f].n_loops;
    sbufs->faces[f].orig_x_um = sbufs->verts[v_orig].x_um;
    sbufs->faces[f].orig_y_um = sbufs->verts[v_orig].y_um;
    sbufs->faces[f].orig_z_um = sbufs->verts[v_orig].z_um;
    sbufs->faces[f].ax_x_um = axx; sbufs->faces[f].ax_y_um = axy; sbufs->faces[f].ax_z_um = axz;
    sbufs->faces[f].ref_x_um = rfx; sbufs->faces[f].ref_y_um = rfy; sbufs->faces[f].ref_z_um = rfz;
    sbufs->faces[f].r_major_um = 0ULL; sbufs->faces[f].r_minor_um = 0ULL;
    sbufs->faces[f].pad0 = 0ULL; sbufs->faces[f].pad1 = 0ULL;
    f = f + 1ULL;
  }
  if (nsh > 1ULL) {
    u64 si = 0ULL;
    while (si < nsh) {
      u64 has_f = 0ULL; f = 0ULL;
      while (f < nf) { if ((u64)sbufs->faces[f].sheet_id == si) has_f = 1ULL; f = f + 1ULL; }
      if (has_f == 0ULL) return BREP_ERR_CERT_FAIL;
      si = si + 1ULL;
    }
  }
  return BREP_OK;
}

/* 25. Direct verified VkPolyShell -> NativeBRepStepExport v2 descriptor packer. */
u64 brep_vk_pack_step_export_v2(const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
                                const VkPolyStepPackBufs *sbufs, u64 step_flags,
                                VkStepDesc *out_desc) {
  if (step_flags > 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_vk_check_shell_wf(hdr, bufs) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 nv = hdr->n_verts; u64 nf = hdr->n_faces; u64 nl = hdr->n_loops;
  u64 nh = hdr->n_hes; u64 nsh = hdr->n_shells;
  if ((nh & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
  u64 ne_exp = nh >> 1ULL;
  if (sbufs->verts_cap < nv || sbufs->edges_cap < ne_exp || sbufs->hes_cap < nh ||
      sbufs->loops_cap < nl || sbufs->faces_cap < nf || sbufs->he_edge_cap < nh) {
    return BREP_ERR_CAPACITY;
  }
  u64 rc_ve = brep_vk_step_pack_ve(hdr, bufs, sbufs);
  if (rc_ve != BREP_OK) return rc_ve;
  u64 rc_hl = brep_vk_step_pack_hl(hdr, bufs, sbufs);
  if (rc_hl != BREP_OK) return rc_hl;
  u64 rc_f = brep_vk_step_pack_faces(hdr, bufs, sbufs);
  if (rc_f != BREP_OK) return rc_f;
  out_desc->verts = sbufs->verts; out_desc->n_verts = nv;
  out_desc->edges = sbufs->edges; out_desc->n_edges = ne_exp;
  out_desc->hes = sbufs->hes; out_desc->n_hes = nh;
  out_desc->loops = sbufs->loops; out_desc->n_loops = nl;
  out_desc->faces = sbufs->faces; out_desc->n_faces = nf;
  out_desc->n_sheets = nsh; out_desc->flags = step_flags;
  return BREP_OK;
}

/* 26. Helper: decode one bounded (<= 2 limb) BrepPbtNum to signed i64 (writes *out). */
u64 brep_vk_decode_pbt_num(const u64 *limbs, u64 llen, const VkPbtNum *n, i64 *out) {
  u64 noff = n->off; u64 nlen = n->len; u64 nneg = n->neg;
  if (nlen > 2ULL || noff > llen || nlen > llen - noff || nneg > 1ULL) return BREP_ERR_CERT_FAIL;
  u64 mag = 0ULL;
  if (nlen == 1ULL) { mag = limbs[noff] & 0xFFFFFFFFULL; }
  else if (nlen == 2ULL) {
    mag = (limbs[noff] & 0xFFFFFFFFULL) | ((limbs[noff + 1ULL] & 0xFFFFFFFFULL) << 32ULL);
  }
  if (mag > 0x3FFFFFFFFFFFFFFFULL) return BREP_ERR_CAPACITY;
  i64 sv = (i64)mag; if (nneg != 0ULL) sv = 0LL - sv;
  *out = sv;
  return BREP_OK;
}

/* 26a. Helper: exact unsigned 128-bit binary Stein GCD (writes out_lo, out_hi). */
u64 brep_vk_gcd_u128(u64 alo, u64 ahi, u64 blo, u64 bhi, i64 *out_lo, i64 *out_hi) {
  if (alo == 0ULL && ahi == 0ULL) { *out_lo = (i64)blo; *out_hi = (i64)bhi; return 0ULL; }
  if (blo == 0ULL && bhi == 0ULL) { *out_lo = (i64)alo; *out_hi = (i64)ahi; return 0ULL; }
  if (ahi == 0ULL && bhi == 0ULL) {
    *out_lo = (i64)brep_vk_gcd_u64(alo, blo); *out_hi = 0LL; return 0ULL;
  }
  u64 shift = 0ULL;
  while (((alo | blo) & 1ULL) == 0ULL) {
    alo = (alo >> 1ULL) | (ahi << 63ULL); ahi = ahi >> 1ULL;
    blo = (blo >> 1ULL) | (bhi << 63ULL); bhi = bhi >> 1ULL;
    shift = shift + 1ULL;
  }
  while ((alo & 1ULL) == 0ULL) {
    alo = (alo >> 1ULL) | (ahi << 63ULL); ahi = ahi >> 1ULL;
  }
  while (blo != 0ULL || bhi != 0ULL) {
    while ((blo & 1ULL) == 0ULL) {
      blo = (blo >> 1ULL) | (bhi << 63ULL); bhi = bhi >> 1ULL;
    }
    if (ahi > bhi || (ahi == bhi && alo > blo)) {
      u64 tlo = alo; u64 thi = ahi; alo = blo; ahi = bhi; blo = tlo; bhi = thi;
    }
    u64 brw = 0ULL; if (blo < alo) brw = 1ULL;
    blo = blo - alo; bhi = bhi - ahi - brw;
  }
  while (shift > 0ULL) {
    ahi = (ahi << 1ULL) | (alo >> 63ULL); alo = alo << 1ULL; shift = shift - 1ULL;
  }
  *out_lo = (i64)alo; *out_hi = (i64)ahi;
  return 0ULL;
}

/* 26b. Helper: exact unsigned 128/128 quotient bounded by max_q (0xFF..F on overflow/div0). */
u64 brep_vk_div_u128_bounded(u64 nlo, u64 nhi, u64 dlo, u64 dhi, u64 max_q) {
  if (dlo == 0ULL && dhi == 0ULL) return 0xFFFFFFFFFFFFFFFFULL;
  if (nhi == 0ULL && dhi == 0ULL) {
    u64 q0 = nlo / dlo;
    if (q0 > max_q) return 0xFFFFFFFFFFFFFFFFULL;
    return q0;
  }
  u64 rlo = 0ULL; u64 rhi = 0ULL; u64 qlo = 0ULL; u64 qhi = 0ULL; u64 bit = 128ULL;
  while (bit > 0ULL) {
    bit = bit - 1ULL;
    u64 nb = nhi >> 63ULL; nhi = (nhi << 1ULL) | (nlo >> 63ULL); nlo = nlo << 1ULL;
    u64 rcy = rhi >> 63ULL; rhi = (rhi << 1ULL) | (rlo >> 63ULL); rlo = (rlo << 1ULL) | nb;
    qhi = (qhi << 1ULL) | (qlo >> 63ULL); qlo = qlo << 1ULL;
    if (rcy != 0ULL || rhi > dhi || (rhi == dhi && rlo >= dlo)) {
      u64 brw = 0ULL; if (rlo < dlo) brw = 1ULL;
      rlo = rlo - dlo; rhi = rhi - dhi - brw; qlo = qlo | 1ULL;
    }
  }
  if (qhi != 0ULL || qlo > max_q) return 0xFFFFFFFFFFFFFFFFULL;
  return qlo;
}

/* 26c. Helper: decode <=4-limb (128-bit) 4-tuple, GCD-reduce, & bound-check into *out.
 * mode==0: vertex (w>0, |x,y,z|,w <= VKPOLY_HOM_BOUND);
 * mode==1: plane (|a,b,c| <= VKPOLY_COORD_BOUND, (a,b,c)!=0, |d| <= VKPOLY_PLANE_D_BOUND);
 * mode==2: flipped plane (same bounds, negated signs). */
u64 brep_vk_decode_pbt_hom4(const u64 *limbs, u64 llen, const VkPbtNum *nums,
                            VkPolyVert *out, u64 mode) {
  u64 glo = 0ULL; u64 ghi = 0ULL; u64 n_nz = 0ULL; u64 i = 0ULL;
  while (i < 4ULL) {
    u64 noff = nums[i].off; u64 nlen = nums[i].len; u64 nneg = nums[i].neg;
    if (nlen > 4ULL || noff > llen || nlen > llen - noff || nneg > 1ULL) return BREP_ERR_CERT_FAIL;
    u64 lo = 0ULL; u64 hi = 0ULL;
    if (nlen >= 1ULL) lo = limbs[noff] & 0xFFFFFFFFULL;
    if (nlen >= 2ULL) lo = lo | ((limbs[noff + 1ULL] & 0xFFFFFFFFULL) << 32ULL);
    if (nlen >= 3ULL) hi = limbs[noff + 2ULL] & 0xFFFFFFFFULL;
    if (nlen == 4ULL) hi = hi | ((limbs[noff + 3ULL] & 0xFFFFFFFFULL) << 32ULL);
    if (mode == 0ULL && i == 3ULL) {
      if ((lo == 0ULL && hi == 0ULL) || nneg != 0ULL) return BREP_ERR_CERT_FAIL;
    }
    if (mode != 0ULL && i < 3ULL) { n_nz = (n_nz | lo) | hi; }
    brep_vk_gcd_u128(glo, ghi, lo, hi, &out->x, &out->y);
    glo = (u64)out->x; ghi = (u64)out->y;
    i = i + 1ULL;
  }
  if (mode != 0ULL && n_nz == 0ULL) return BREP_ERR_CERT_FAIL;
  if (glo == 0ULL && ghi == 0ULL) return BREP_ERR_CERT_FAIL;
  i = 0ULL;
  while (i < 4ULL) {
    u64 noff = nums[i].off; u64 nlen = nums[i].len; u64 nneg = nums[i].neg;
    if (nlen > 4ULL || noff > llen || nlen > llen - noff || nneg > 1ULL) return BREP_ERR_CERT_FAIL;
    u64 lo = 0ULL; u64 hi = 0ULL;
    if (nlen >= 1ULL) lo = limbs[noff] & 0xFFFFFFFFULL;
    if (nlen >= 2ULL) lo = lo | ((limbs[noff + 1ULL] & 0xFFFFFFFFULL) << 32ULL);
    if (nlen >= 3ULL) hi = limbs[noff + 2ULL] & 0xFFFFFFFFULL;
    if (nlen == 4ULL) hi = hi | ((limbs[noff + 3ULL] & 0xFFFFFFFFULL) << 32ULL);
    u64 max_q = VKPOLY_HOM_BOUND;
    if (mode != 0ULL) {
      if (i < 3ULL) { max_q = VKPOLY_COORD_BOUND; } else { max_q = VKPOLY_PLANE_D_BOUND; }
    }
    u64 q = brep_vk_div_u128_bounded(lo, hi, glo, ghi, max_q);
    if (q == 0xFFFFFFFFFFFFFFFFULL) {
      if (mode == 0ULL) return BREP_ERR_CAPACITY;
      return BREP_ERR_CERT_FAIL;
    }
    if (mode == 0ULL && i == 3ULL && q == 0ULL) return BREP_ERR_CAPACITY;
    u64 eff_neg = nneg; if (mode == 2ULL) eff_neg = 1ULL - eff_neg;
    i64 sv = (i64)q; if (eff_neg != 0ULL) sv = 0LL - sv;
    if (i == 0ULL) { out->x = sv; }
    else if (i == 1ULL) { out->y = sv; }
    else if (i == 2ULL) { out->z = sv; }
    else { out->w = sv; }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 27a. Helper: decode (<=4 limbs), 128-bit GCD-reduce, & deduplicate all PBT polygon vertices. */
u64 brep_vk_pbt_collect_verts(const VkPolyPbtIn *pin, VkPolyMatWork *work,
                              const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) {
  u64 np = pin->n_polys; const u64 *limbs = pin->limbs; u64 llen = pin->limbs_len;
  u64 n_verts = 0ULL; u64 p = 0ULL;
  while (p < np) {
    u64 vs = pin->polys[p].v_start; u64 vc = pin->polys[p].v_count;
    if (vc < 3ULL || vs > pin->n_verts || vc > pin->n_verts - vs) return BREP_ERR_CERT_FAIL;
    u64 k = 0ULL;
    while (k < vc) {
      const VkPbtHomPt *hp = &pin->verts[vs + k];
      u64 rc_d = brep_vk_decode_pbt_hom4(limbs, llen, &hp->x, &work->cand_tmp, 0ULL);
      if (rc_d != BREP_OK) return rc_d;
      u64 dup = 0ULL; u64 vi = 0ULL;
      while (vi < n_verts && dup == 0ULL) {
        if (brep_vk_hom_pt_eq(&out_bufs->verts[vi], &work->cand_tmp) == 1ULL) dup = 1ULL;
        vi = vi + 1ULL;
      }
      if (dup == 0ULL) {
        if (n_verts >= out_bufs->verts_cap) return BREP_ERR_CAPACITY;
        out_bufs->verts[n_verts].x = work->cand_tmp.x;
        out_bufs->verts[n_verts].y = work->cand_tmp.y;
        out_bufs->verts[n_verts].z = work->cand_tmp.z;
        out_bufs->verts[n_verts].w = work->cand_tmp.w;
        n_verts = n_verts + 1ULL;
      }
      k = k + 1ULL;
    }
    p = p + 1ULL;
  }
  out_hdr->n_verts = n_verts;
  return BREP_OK;
}

/* 27b. Helper: append va & sorted strict-interior T-junction verts along va->vb (0xFF..F=cap). */
u64 brep_vk_pbt_split_edge(VkPolyMatWork *work, const VkPolyShellBufs *out_bufs,
                           u64 n_verts, u64 va, u64 vb, u64 loop_len) {
  if (loop_len >= work->aux_cap) return 0xFFFFFFFFFFFFFFFFULL;
  work->aux_buf[loop_len] = va;
  u64 ins_start = loop_len + 1ULL; loop_len = loop_len + 1ULL;
  i64 wa = out_bufs->verts[va].w; i64 wb = out_bufs->verts[vb].w;
  i64 dx = out_bufs->verts[vb].x * wa - out_bufs->verts[va].x * wb;
  i64 dy = out_bufs->verts[vb].y * wa - out_bufs->verts[va].y * wb;
  i64 dz = out_bufs->verts[vb].z * wa - out_bufs->verts[va].z * wb;
  u64 vi = 0ULL;
  while (vi < n_verts) {
    if (vi != va && vi != vb) {
      i64 wm = out_bufs->verts[vi].w;
      i64 mx = out_bufs->verts[vi].x * wa - out_bufs->verts[va].x * wm;
      i64 my = out_bufs->verts[vi].y * wa - out_bufs->verts[va].y * wm;
      i64 mz = out_bufs->verts[vi].z * wa - out_bufs->verts[va].z * wm;
      if ((u64)(my * dz) == (u64)(mz * dy) &&
          brep_vk_mul128_hi(my, dz) == brep_vk_mul128_hi(mz, dy) &&
          (u64)(mz * dx) == (u64)(mx * dz) &&
          brep_vk_mul128_hi(mz, dx) == brep_vk_mul128_hi(mx, dz) &&
          (u64)(mx * dy) == (u64)(my * dx) &&
          brep_vk_mul128_hi(mx, dy) == brep_vk_mul128_hi(my, dx)) {
        u64 num_l = 0ULL; i64 num_h = 0LL; u64 den_l = 0ULL; i64 den_h = 0LL;
        if (dx != 0LL) {
          num_l = (u64)(mx * wb); num_h = brep_vk_mul128_hi(mx, wb);
          den_l = (u64)(dx * wm); den_h = brep_vk_mul128_hi(dx, wm);
        } else if (dy != 0LL) {
          num_l = (u64)(my * wb); num_h = brep_vk_mul128_hi(my, wb);
          den_l = (u64)(dy * wm); den_h = brep_vk_mul128_hi(dy, wm);
        } else {
          num_l = (u64)(mz * wb); num_h = brep_vk_mul128_hi(mz, wb);
          den_l = (u64)(dz * wm); den_h = brep_vk_mul128_hi(dz, wm);
        }
        u64 strict_in = 0ULL;
        if (den_h > 0LL || (den_h == 0LL && den_l != 0ULL)) {
          if ((num_h > 0LL || (num_h == 0LL && num_l != 0ULL)) &&
              (num_h < den_h || (num_h == den_h && num_l < den_l))) {
            strict_in = 1ULL;
          }
        } else if (den_h < 0LL) {
          if (num_h < 0LL && (num_h > den_h || (num_h == den_h && num_l > den_l))) {
            strict_in = 1ULL;
          }
        }
        if (strict_in != 0ULL) {
          if (loop_len >= work->aux_cap) return 0xFFFFFFFFFFFFFFFFULL;
          work->aux_buf[loop_len] = vi; loop_len = loop_len + 1ULL;
        }
      }
    }
    vi = vi + 1ULL;
  }
  u64 si = ins_start + 1ULL;
  while (si < loop_len) {
    u64 key = work->aux_buf[si]; u64 pos = si; u64 mv = 1ULL;
    while (pos > ins_start && mv != 0ULL) {
      u64 pv_id = work->aux_buf[pos - 1ULL];
      i64 wk = out_bufs->verts[key].w; i64 wp = out_bufs->verts[pv_id].w;
      i64 cmp = 0LL;
      if (dx != 0LL) {
        cmp = out_bufs->verts[key].x * wp - out_bufs->verts[pv_id].x * wk;
        if (dx < 0LL) cmp = 0LL - cmp;
      } else if (dy != 0LL) {
        cmp = out_bufs->verts[key].y * wp - out_bufs->verts[pv_id].y * wk;
        if (dy < 0LL) cmp = 0LL - cmp;
      } else {
        cmp = out_bufs->verts[key].z * wp - out_bufs->verts[pv_id].z * wk;
        if (dz < 0LL) cmp = 0LL - cmp;
      }
      if (cmp < 0LL) { work->aux_buf[pos] = pv_id; pos = pos - 1ULL; }
      else { mv = 0ULL; }
    }
    work->aux_buf[pos] = key;
    si = si + 1ULL;
  }
  return loop_len;
}

/* 27c. Helper: exact CCW cyclic radial comparator around edge axis ecode (0..5) wrt h0. */
i64 brep_vk_radial_cmp(const VkPolyShellBufs *bufs, u64 va, u64 h0, u64 ha, u64 hb, u64 ecode) {
  u64 s0 = bufs->faces[bufs->loops[bufs->hes[h0].loop_id].face_id].surf_id;
  i64 m0x = bufs->surfs[s0].p0; i64 m0y = bufs->surfs[s0].p1; i64 m0z = bufs->surfs[s0].p2;
  if (bufs->hes[h0].v0 != va) { m0x = 0LL - m0x; m0y = 0LL - m0y; m0z = 0LL - m0z; }
  u64 sa = bufs->faces[bufs->loops[bufs->hes[ha].loop_id].face_id].surf_id;
  i64 max = bufs->surfs[sa].p0; i64 may = bufs->surfs[sa].p1; i64 maz = bufs->surfs[sa].p2;
  if (bufs->hes[ha].v0 != va) { max = 0LL - max; may = 0LL - may; maz = 0LL - maz; }
  u64 sb = bufs->faces[bufs->loops[bufs->hes[hb].loop_id].face_id].surf_id;
  i64 mbx = bufs->surfs[sb].p0; i64 mby = bufs->surfs[sb].p1; i64 mbz = bufs->surfs[sb].p2;
  if (bufs->hes[hb].v0 != va) { mbx = 0LL - mbx; mby = 0LL - mby; mbz = 0LL - mbz; }
  i64 ca = 0LL;
  if (ecode < 2ULL) { ca = m0y * maz - m0z * may; }
  else if (ecode < 4ULL) { ca = m0z * max - m0x * maz; }
  else { ca = m0x * may - m0y * max; }
  if ((ecode & 1ULL) != 0ULL) ca = 0LL - ca;
  i64 da = m0x * max + m0y * may + m0z * maz;
  u64 half_a = 1ULL; if (ca > 0LL || (ca == 0LL && da > 0LL)) half_a = 0ULL;
  i64 cb = 0LL;
  if (ecode < 2ULL) { cb = m0y * mbz - m0z * mby; }
  else if (ecode < 4ULL) { cb = m0z * mbx - m0x * mbz; }
  else { cb = m0x * mby - m0y * mbx; }
  if ((ecode & 1ULL) != 0ULL) cb = 0LL - cb;
  i64 db = m0x * mbx + m0y * mby + m0z * mbz;
  u64 half_b = 1ULL; if (cb > 0LL || (cb == 0LL && db > 0LL)) half_b = 0ULL;
  if (half_a < half_b) return 0LL - 1LL;
  if (half_a > half_b) return 1LL;
  i64 cab = 0LL;
  if (ecode < 2ULL) { cab = may * mbz - maz * mby; }
  else if (ecode < 4ULL) { cab = maz * mbx - max * mbz; }
  else { cab = max * mby - may * mbx; }
  if ((ecode & 1ULL) != 0ULL) cab = 0LL - cab;
  if (cab > 0LL) return 0LL - 1LL;
  if (cab < 0LL) return 1LL;
  return 0LL;
}

/* 27d. Helper: radial-angle-sort 2k incident sheets on edge va->vb & pair BWD with CCW-next FWD. */
u64 brep_vk_pair_pinch_edge(const VkPolyShellBufs *bufs, VkPolyMatWork *work,
                            u64 va, u64 vb, u64 cnt) {
  i64 wa = bufs->verts[va].w; i64 wb = bufs->verts[vb].w;
  i64 ex = bufs->verts[vb].x * wa - bufs->verts[va].x * wb;
  i64 ey = bufs->verts[vb].y * wa - bufs->verts[va].y * wb;
  i64 ez = bufs->verts[vb].z * wa - bufs->verts[va].z * wb;
  u64 ecode = 6ULL;
  if (ex > 0LL) { ecode = 0ULL; }
  else if (ex < 0LL) { ecode = 1ULL; }
  else if (ey > 0LL) { ecode = 2ULL; }
  else if (ey < 0LL) { ecode = 3ULL; }
  else if (ez > 0LL) { ecode = 4ULL; }
  else if (ez < 0LL) { ecode = 5ULL; }
  if (ecode == 6ULL) return BREP_ERR_DEGENERATE;
  u64 h0 = work->aux_buf[0]; u64 si = 1ULL;
  while (si < cnt) {
    u64 key = work->aux_buf[si]; u64 pos = si; u64 mv = 1ULL;
    while (pos > 1ULL && mv != 0ULL) {
      u64 pv = work->aux_buf[pos - 1ULL];
      i64 cmp = brep_vk_radial_cmp(bufs, va, h0, key, pv, ecode);
      if (cmp == 0LL) return BREP_ERR_DEGENERATE;
      if (cmp < 0LL) { work->aux_buf[pos] = pv; pos = pos - 1ULL; }
      else { mv = 0ULL; }
    }
    work->aux_buf[pos] = key;
    si = si + 1ULL;
  }
  u64 k = 0ULL;
  while (k + 1ULL < cnt) {
    if (brep_vk_radial_cmp(bufs, va, h0, work->aux_buf[k], work->aux_buf[k + 1ULL], ecode) >= 0LL) {
      return BREP_ERR_DEGENERATE;
    }
    k = k + 1ULL;
  }
  k = 0ULL;
  while (k < cnt) {
    u64 kn = k + 1ULL; if (kn == cnt) kn = 0ULL;
    u64 hk = work->aux_buf[k]; u64 hkn = work->aux_buf[kn];
    u64 fk = 0ULL; if (bufs->hes[hk].v0 == va) fk = 1ULL;
    u64 fkn = 0ULL; if (bufs->hes[hkn].v0 == va) fkn = 1ULL;
    if (fk == fkn) return BREP_ERR_DEGENERATE;
    k = k + 1ULL;
  }
  k = 0ULL;
  while (k < cnt) {
    u64 kn = k + 1ULL; if (kn == cnt) kn = 0ULL;
    u64 hk = work->aux_buf[k]; u64 hkn = work->aux_buf[kn];
    if (bufs->hes[hk].v0 != va) {
      bufs->hes[hk].twin = hkn;
      bufs->hes[hkn].twin = hk;
    }
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 27e. Helper: radial-aware twin matcher handling 2-sheet & 2k-sheet pinch edges. */
u64 brep_vk_pair_twins_radial(const VkPolyShellBufs *bufs, VkPolyMatWork *work,
                              u64 n_verts, u64 n_polys, u64 n_hes) {
  if (n_hes == 0ULL || n_hes > VKPOLY_MAX_HES) return BREP_ERR_DEGENERATE;
  VkPolyHe *hes = bufs->hes;
  u64 i = 0ULL;
  while (i < n_hes) {
    if (hes[i].v0 >= n_verts || hes[i].v1 >= n_verts || hes[i].v0 == hes[i].v1) {
      return BREP_ERR_DEGENERATE;
    }
    u64 lid = hes[i].loop_id;
    if (lid >= n_polys) return BREP_ERR_DEGENERATE;
    u64 fid = bufs->loops[lid].face_id;
    if (fid >= n_polys) return BREP_ERR_DEGENERATE;
    u64 sid = bufs->faces[fid].surf_id;
    if (sid >= n_polys) return BREP_ERR_DEGENERATE;
    hes[i].twin = n_hes;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < n_hes) {
    if (hes[i].twin == n_hes) {
      u64 va = hes[i].v0; u64 vb = hes[i].v1;
      if (va > vb) { u64 t = va; va = vb; vb = t; }
      u64 cnt = 0ULL; u64 fwd = 0ULL; u64 bwd = 0ULL; u64 j = 0ULL;
      while (j < n_hes) {
        u64 jv0 = hes[j].v0; u64 jv1 = hes[j].v1;
        if ((jv0 == va && jv1 == vb) || (jv0 == vb && jv1 == va)) {
          if (hes[j].twin != n_hes) return BREP_ERR_DEGENERATE;
          if (cnt >= work->aux_cap) return BREP_ERR_CAPACITY;
          work->aux_buf[cnt] = j; cnt = cnt + 1ULL;
          if (jv0 == va) { fwd = fwd + 1ULL; } else { bwd = bwd + 1ULL; }
        }
        j = j + 1ULL;
      }
      if (fwd == 0ULL || fwd != bwd) return BREP_ERR_DEGENERATE;
      if (fwd == 1ULL) {
        u64 h0 = work->aux_buf[0]; u64 h1 = work->aux_buf[1];
        hes[h0].twin = h1; hes[h1].twin = h0;
      } else {
        u64 rc_p = brep_vk_pair_pinch_edge(bufs, work, va, vb, cnt);
        if (rc_p != BREP_OK) return rc_p;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 27. Direct PolyBoolTotal surviving polygons -> T-junction-free watertight VkPolyShell. */
u64 brep_vk_pbt_polys_to_shell(const VkPolyPbtIn *pin, VkPolyMatWork *work,
                               const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) {
  u64 np = pin->n_polys;
  if (np == 0ULL) return BREP_ERR_DEGENERATE;
  if (np > VKPOLY_MAX_COUNT || np > out_bufs->faces_cap || np > out_bufs->surfs_cap ||
      np > out_bufs->loops_cap) {
    return BREP_ERR_CAPACITY;
  }
  u64 rc_cv = brep_vk_pbt_collect_verts(pin, work, out_bufs, out_hdr);
  if (rc_cv != BREP_OK) return rc_cv;
  u64 n_verts = out_hdr->n_verts;
  const u64 *limbs = pin->limbs; u64 llen = pin->limbs_len;
  u64 n_hes = 0ULL; u64 p = 0ULL;
  while (p < np) {
    u64 pid = pin->polys[p].plane_id;
    if (pid >= pin->n_planes) return BREP_ERR_CERT_FAIL;
    const VkPbtHomPlane *hpl = &pin->planes[pid];
    u64 pmode = 1ULL; if (pin->polys[p].flipped != 0ULL) pmode = 2ULL;
    u64 rc_pl = brep_vk_decode_pbt_hom4(limbs, llen, &hpl->a, &work->cand_tmp, pmode);
    if (rc_pl != BREP_OK) return rc_pl;
    out_bufs->surfs[p].kind = VKPOLY_SURF_PLANE;
    out_bufs->surfs[p].p0 = work->cand_tmp.x;
    out_bufs->surfs[p].p1 = work->cand_tmp.y;
    out_bufs->surfs[p].p2 = work->cand_tmp.z;
    out_bufs->surfs[p].p3 = work->cand_tmp.w;
    out_bufs->surfs[p].orient = 1LL; out_bufs->surfs[p].tag0 = 0ULL;
    out_bufs->surfs[p].tag1 = pin->polys[p].face_id;
    u64 vs = pin->polys[p].v_start; u64 vc = pin->polys[p].v_count;
    if (vc < 3ULL || vs > pin->n_verts || vc > pin->n_verts - vs) return BREP_ERR_CERT_FAIL;
    if (vc > work->face_verts_cap) return BREP_ERR_CAPACITY;
    u64 k = 0ULL;
    while (k < vc) {
      u64 src_k = k; if (pin->polys[p].flipped != 0ULL) src_k = (vc - 1ULL) - k;
      const VkPbtHomPt *hp = &pin->verts[vs + src_k];
      u64 rc_v = brep_vk_decode_pbt_hom4(limbs, llen, &hp->x, &work->cand_tmp, 0ULL);
      if (rc_v != BREP_OK) return rc_v;
      u64 found_v = n_verts; u64 vi = 0ULL;
      while (vi < n_verts && found_v == n_verts) {
        if (brep_vk_hom_pt_eq(&out_bufs->verts[vi], &work->cand_tmp) == 1ULL) found_v = vi;
        vi = vi + 1ULL;
      }
      if (found_v >= n_verts) return BREP_ERR_CERT_FAIL;
      work->face_verts[k] = found_v;
      k = k + 1ULL;
    }
    u64 loop_len = 0ULL; k = 0ULL;
    while (k < vc) {
      u64 kn = k + 1ULL; if (kn == vc) kn = 0ULL;
      u64 va = work->face_verts[k]; u64 vb = work->face_verts[kn];
      if (va != vb) {
        loop_len = brep_vk_pbt_split_edge(work, out_bufs, n_verts, va, vb, loop_len);
        if (loop_len == 0xFFFFFFFFFFFFFFFFULL) return BREP_ERR_CAPACITY;
      }
      k = k + 1ULL;
    }
    if (loop_len < 3ULL) return BREP_ERR_DEGENERATE;
    if (n_hes + loop_len > out_bufs->hes_cap) return BREP_ERR_CAPACITY;
    out_bufs->faces[p].surf_id = p; out_bufs->faces[p].first_loop = p;
    out_bufs->faces[p].n_loops = 1ULL; out_bufs->faces[p].topo_tag = pin->polys[p].face_id;
    out_bufs->loops[p].face_id = p; out_bufs->loops[p].first_he = n_hes;
    out_bufs->loops[p].n_hes = loop_len; out_bufs->loops[p].is_hole = 0ULL;
    u64 ei = 0ULL;
    while (ei < loop_len) {
      u64 en = ei + 1ULL; if (en == loop_len) en = 0ULL;
      u64 ep = loop_len - 1ULL; if (ei > 0ULL) ep = ei - 1ULL;
      out_bufs->hes[n_hes + ei].v0 = work->aux_buf[ei];
      out_bufs->hes[n_hes + ei].v1 = work->aux_buf[en];
      out_bufs->hes[n_hes + ei].twin = 0ULL;
      out_bufs->hes[n_hes + ei].next = n_hes + en;
      out_bufs->hes[n_hes + ei].prev = n_hes + ep;
      out_bufs->hes[n_hes + ei].loop_id = p;
      ei = ei + 1ULL;
    }
    n_hes = n_hes + loop_len; p = p + 1ULL;
  }
  u64 rc_pt = brep_vk_pair_twins_radial(out_bufs, work, n_verts, np, n_hes);
  if (rc_pt != BREP_OK) return rc_pt;
  out_hdr->n_verts = n_verts; out_hdr->n_surfs = np; out_hdr->n_faces = np;
  out_hdr->n_loops = np; out_hdr->n_hes = n_hes;
  out_hdr->scale_den = 1LL; out_hdr->n_shells = 1ULL; out_hdr->flags = 0ULL;
  return brep_vk_check_shell_wf(out_hdr, out_bufs);
}
"

def brepVKernelPolyMod : Module :=
  { fns := brepVKernelPoly_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelPoly
