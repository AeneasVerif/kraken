/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 20 exported kernel-verified
 * SysV x86-64 Stage V1a Canonical Polyhedral VKernel & Glue symbols emitted by
 * `scripts/EmitVKernelPolyAsm.lean` (from `NativeBRepVKernelPoly.brepVKernelPolyReal`,
 * 54 verified pure-GPR fns, <= std3, 0 sorry, 0 relocations):
 *    1. leanqbe_brep_vk_gcd_u64
 *    2. leanqbe_brep_vk_mul128_hi
 *    3. leanqbe_brep_vk_mul_u64_i64_hi
 *    4. leanqbe_brep_vk_hom_pt_eq
 *    5. leanqbe_brep_vk_orient2d
 *    6. leanqbe_brep_vk_pair_twins
 *    7. leanqbe_brep_vk_check_shell_wf
 *    8. leanqbe_brep_vk_from_profile_prod
 *    9. leanqbe_brep_vk_to_xform_in
 *   10. leanqbe_brep_vk_from_xform_out
 *   11. leanqbe_brep_vk_bridge_and_earclip_face
 *   12. leanqbe_brep_vk_shell_signed_vol6
 *   13. leanqbe_brep_vk_bsp_eval_inf
 *   14. leanqbe_brep_vk_bsp_eval_face_side
 *   15. leanqbe_brep_vk_shell_to_bsp
 *   16. leanqbe_brep_vk_cramer_triple
 *   17. leanqbe_brep_vk_check_pt_in_hspaces
 *   18. leanqbe_brep_vk_materialize_hspaces
 *   19. leanqbe_brep_vk_pack_step_export_v2
 *   20. leanqbe_brep_vk_pbt_polys_to_shell
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_X64_VKERNEL_POLY`: strong externs (hard-requires
 *     `verified_brep_vkernel_poly_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_vkernel_poly_x64.o` automatically dispatches live on x86-64 silicon.
 */
#ifndef LEANQBE_BREP_VKERNEL_POLY_PROTO_H
#define LEANQBE_BREP_VKERNEL_POLY_PROTO_H

#include "brep_bsp3d_proto.h"
#include "brep_minkowski_prod_proto.h"
#include "brep_poly_bool_total_proto.h"
#include "brep_profile_prod_proto.h"
#include "brep_step_v2_proto.h"
#include "brep_xform_prod_proto.h"
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKPOLY_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKPOLY_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

#ifndef BREP_OK
#define BREP_ERR_OOM         0ULL
#define BREP_OK              1ULL
#define BREP_ERR_BUDGET      2ULL
#define BREP_ERR_DEGENERATE  3ULL
#define BREP_ERR_UNSUPPORTED 4ULL
#define BREP_ERR_CAPACITY    5ULL
#define BREP_ERR_CERT_FAIL   6ULL
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Structs for `NativeBRepVKernelPoly`
 *    (Matches `LeanQbe/T/Examples/BRep/Src/VKernelPoly.lean` byte-for-byte!)
 * ============================================================================ */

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

typedef struct {
    int64_t x;
    int64_t y;
    int64_t z;
    int64_t w;
} VkPolyVert;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyVert) == 32, "VkPolyVert must be 32 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyVert, x) == 0, "VkPolyVert.x");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyVert, y) == 8, "VkPolyVert.y");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyVert, z) == 16, "VkPolyVert.z");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyVert, w) == 24, "VkPolyVert.w");

typedef struct {
    uint64_t kind;
    int64_t  p0;
    int64_t  p1;
    int64_t  p2;
    int64_t  p3;
    int64_t  orient;
    uint64_t tag0;
    uint64_t tag1;
} VkPolySurf;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolySurf) == 64, "VkPolySurf must be 64 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, kind) == 0, "VkPolySurf.kind");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, p0) == 8, "VkPolySurf.p0");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, p1) == 16, "VkPolySurf.p1");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, p2) == 24, "VkPolySurf.p2");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, p3) == 32, "VkPolySurf.p3");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, orient) == 40, "VkPolySurf.orient");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, tag0) == 48, "VkPolySurf.tag0");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolySurf, tag1) == 56, "VkPolySurf.tag1");

typedef struct {
    uint64_t surf_id;
    uint64_t first_loop;
    uint64_t n_loops;
    uint64_t topo_tag;
} VkPolyFace;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyFace) == 32, "VkPolyFace must be 32 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyFace, surf_id) == 0, "VkPolyFace.surf_id");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyFace, first_loop) == 8, "VkPolyFace.first_loop");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyFace, n_loops) == 16, "VkPolyFace.n_loops");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyFace, topo_tag) == 24, "VkPolyFace.topo_tag");

typedef struct {
    uint64_t face_id;
    uint64_t first_he;
    uint64_t n_hes;
    uint64_t is_hole;
} VkPolyLoop;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyLoop) == 32, "VkPolyLoop must be 32 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyLoop, face_id) == 0, "VkPolyLoop.face_id");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyLoop, first_he) == 8, "VkPolyLoop.first_he");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyLoop, n_hes) == 16, "VkPolyLoop.n_hes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyLoop, is_hole) == 24, "VkPolyLoop.is_hole");

typedef struct {
    uint64_t v0;
    uint64_t v1;
    uint64_t twin;
    uint64_t next;
    uint64_t prev;
    uint64_t loop_id;
} VkPolyHe;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyHe) == 48, "VkPolyHe must be 48 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyHe, v0) == 0, "VkPolyHe.v0");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyHe, v1) == 8, "VkPolyHe.v1");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyHe, twin) == 16, "VkPolyHe.twin");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyHe, next) == 24, "VkPolyHe.next");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyHe, prev) == 32, "VkPolyHe.prev");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyHe, loop_id) == 40, "VkPolyHe.loop_id");

typedef struct {
    uint64_t n_verts;
    uint64_t n_surfs;
    uint64_t n_faces;
    uint64_t n_loops;
    uint64_t n_hes;
    int64_t  scale_den;
    uint64_t n_shells;
    uint64_t flags;
} VkPolyShellHdr;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyShellHdr) == 64, "VkPolyShellHdr must be 64 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, n_verts) == 0, "VkPolyShellHdr.n_verts");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, n_surfs) == 8, "VkPolyShellHdr.n_surfs");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, n_faces) == 16, "VkPolyShellHdr.n_faces");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, n_loops) == 24, "VkPolyShellHdr.n_loops");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, n_hes) == 32, "VkPolyShellHdr.n_hes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, scale_den) == 40, "VkPolyShellHdr.scale_den");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, n_shells) == 48, "VkPolyShellHdr.n_shells");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellHdr, flags) == 56, "VkPolyShellHdr.flags");

typedef struct {
    VkPolyVert *verts;
    uint64_t    verts_cap;
    VkPolySurf *surfs;
    uint64_t    surfs_cap;
    VkPolyFace *faces;
    uint64_t    faces_cap;
    VkPolyLoop *loops;
    uint64_t    loops_cap;
    VkPolyHe   *hes;
    uint64_t    hes_cap;
} VkPolyShellBufs;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyShellBufs) == 80, "VkPolyShellBufs must be 80 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellBufs, verts) == 0, "VkPolyShellBufs.verts");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellBufs, surfs) == 16, "VkPolyShellBufs.surfs");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellBufs, faces) == 32, "VkPolyShellBufs.faces");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellBufs, loops) == 48, "VkPolyShellBufs.loops");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellBufs, hes) == 64, "VkPolyShellBufs.hes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyShellBufs, hes_cap) == 72, "VkPolyShellBufs.hes_cap");

typedef struct {
    uint64_t lo;
    int64_t  hi;
} VkPolyI128;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyI128) == 16, "VkPolyI128 must be 16 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyI128, lo) == 0, "VkPolyI128.lo");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyI128, hi) == 8, "VkPolyI128.hi");

typedef struct {
    int64_t u;
    int64_t v;
} VkPolyPt2;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyPt2) == 16, "VkPolyPt2 must be 16 bytes");

typedef struct {
    uint64_t start;
    uint64_t count;
} VkPolyLoop2;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyLoop2) == 16, "VkPolyLoop2 must be 16 bytes");

typedef struct {
    uint64_t i0;
    uint64_t i1;
    uint64_t i2;
} VkPolyTri2;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyTri2) == 24, "VkPolyTri2 must be 24 bytes");

typedef struct {
    uint64_t   *ring;
    uint64_t    ring_cap;
    uint64_t   *hole_order;
    uint64_t   *hole_rm;
    uint64_t    hole_cap;
    VkPolyTri2 *tris;
    uint64_t    tris_cap;
    uint64_t    n_tris;
    int64_t     total_area2;
    uint64_t    pad;
} VkPolyEarOut;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyEarOut) == 80, "VkPolyEarOut must be 80 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyEarOut, hole_order) == 16, "VkPolyEarOut.hole_order");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyEarOut, tris) == 40, "VkPolyEarOut.tris");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyEarOut, n_tris) == 56, "VkPolyEarOut.n_tris");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyEarOut, total_area2) == 64, "VkPolyEarOut.total_area2");

typedef struct {
    int64_t px;
    int64_t py;
    int64_t pz;
    int64_t w;
    int64_t nx;
    int64_t ny;
    int64_t nz;
    int64_t dir_s;
} VkPolyFaceSideQuery;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyFaceSideQuery) == 64,
                          "VkPolyFaceSideQuery must be 64 bytes");

typedef struct {
    uint64_t           *face_pool;
    uint64_t            pool_cap;
    uint64_t           *stk_node;
    uint64_t           *stk_start;
    uint64_t           *stk_len;
    uint64_t            stk_cap;
    VkPolyPt2          *ear_pts;
    VkPolyLoop2        *ear_loops;
    uint64_t           *ear_vids;
    VkPolyEarOut       *ear_out;
    uint64_t            ear_pts_cap;
    uint64_t            ear_loops_cap;
    VkPolyI128          vol6_tmp;
    VkPolyFaceSideQuery fq_tmp;
} VkPolyBspWork;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyBspWork) == 176, "VkPolyBspWork must be 176 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyBspWork, vol6_tmp) == 96, "VkPolyBspWork.vol6_tmp");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyBspWork, fq_tmp) == 112, "VkPolyBspWork.fq_tmp");

typedef struct {
    VkPolyI128 nx;
    VkPolyI128 ny;
    VkPolyI128 nz;
    int64_t    det;
    uint64_t   pad;
} VkPolyCramerPt;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyCramerPt) == 64, "VkPolyCramerPt must be 64 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyCramerPt, det) == 48, "VkPolyCramerPt.det");

typedef struct {
    uint64_t      *face_verts;
    uint64_t       face_verts_cap;
    uint64_t      *aux_buf;
    uint64_t       aux_cap;
    VkPolyCramerPt cpt_tmp;
    VkPolyVert     cand_tmp;
} VkPolyMatWork;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyMatWork) == 128, "VkPolyMatWork must be 128 bytes");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyMatWork, cpt_tmp) == 32, "VkPolyMatWork.cpt_tmp");
BREP_VKPOLY_STATIC_ASSERT(offsetof(VkPolyMatWork, cand_tmp) == 96, "VkPolyMatWork.cand_tmp");

typedef struct {
    BrepXformVert  *verts;
    uint64_t        verts_cap;
    BrepXformPlane *planes;
    uint64_t        planes_cap;
    BrepXformHe    *hes;
    uint64_t        hes_cap;
} VkPolyXformPackBufs;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyXformPackBufs) == 48,
                          "VkPolyXformPackBufs must be 48 bytes");

typedef struct {
    BrepStepVert *verts;
    uint64_t      verts_cap;
    BrepStepEdge *edges;
    uint64_t      edges_cap;
    BrepStepHe   *hes;
    uint64_t      hes_cap;
    BrepStepLoop *loops;
    uint64_t      loops_cap;
    BrepStepFace *faces;
    uint64_t      faces_cap;
    uint64_t     *he_edge_map;
    uint64_t      he_edge_cap;
} VkPolyStepPackBufs;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyStepPackBufs) == 96, "VkPolyStepPackBufs must be 96 bytes");

typedef struct {
    const uint64_t        *limbs;
    uint64_t               limbs_len;
    const BrepPbtHomPt    *verts;
    uint64_t               n_verts;
    const BrepPbtHomPlane *planes;
    uint64_t               n_planes;
    const BrepPbtPoly     *polys;
    uint64_t               n_polys;
} VkPolyPbtIn;

BREP_VKPOLY_STATIC_ASSERT(sizeof(VkPolyPbtIn) == 64, "VkPolyPbtIn must be 64 bytes");

/* ============================================================================
 * 2. Kernel-Verified SysV x86-64 Extern Prototypes (`NativeBRepVKernelPoly`)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_POLY)
#define BREP_VKPOLY_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKPOLY_WEAK_ATTR __attribute__((weak))
#endif

/*
 * Direct-call preconditions on the 5 low-level pure-GPR primitives below (all higher-level
 * entrypoints validate bounds & WF fail-closed themselves before invoking them):
 *  - leanqbe_brep_vk_orient2d: caller enforces |au,av,bu,bv,cu,cv| <= VKPOLY_COORD_BOUND (2^18)
 *    so 2D cross products stay strictly within i64 without wraparound.
 *  - leanqbe_brep_vk_shell_signed_vol6: caller passes a VkPolyShell validated by
 *    leanqbe_brep_vk_check_shell_wf with integer-grid vertices (w == 1, |x,y,z| <= 2^18).
 *  - leanqbe_brep_vk_bsp_eval_face_side: caller passes a well-formed Bsp3D tree (n_nodes >= 1,
 *    valid child indices, bounded planes) and bounded non-degenerate query q.
 *  - leanqbe_brep_vk_cramer_triple: caller enforces valid indices i,j,l and half-space bounds
 *    |a,b,c| <= VKPOLY_HSPACE_N_BOUND (2^16), |d| <= VKPOLY_HSPACE_D_BOUND (2^32).
 *  - leanqbe_brep_vk_check_pt_in_hspaces: caller enforces 1 <= k <= VKPOLY_MAX_HSPACES,
 *    bounded planes (|a,b,c| <= 2^16, |d| <= 2^32), and a valid Cramer point (den > 0).
 *  - leanqbe_brep_vk_pbt_polys_to_shell: decodes up to 4 32-bit limbs (128-bit unsigned
 *    magnitude) per homogeneous vertex/plane coordinate via exact 128-bit binary Stein GCD
 *    reduction before checking VKPOLY_HOM_BOUND / VKPOLY_COORD_BOUND / VKPOLY_PLANE_D_BOUND,
 *    and pairs both 2-sheet manifold edges and 2k-sheet pinch edges via overflow-free exact
 *    CCW radial-angle sorting (strict angular order + FWD/BWD alternation, pairing each BWD
 *    sheet with its CCW-next FWD sheet) before verifying full shell WF.
 */
#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_POLY) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern uint64_t leanqbe_brep_vk_gcd_u64(
    uint64_t a, uint64_t b) BREP_VKPOLY_WEAK_ATTR;
extern int64_t leanqbe_brep_vk_mul128_hi(
    int64_t a, int64_t b) BREP_VKPOLY_WEAK_ATTR;
extern int64_t leanqbe_brep_vk_mul_u64_i64_hi(
    uint64_t ux, int64_t c) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_hom_pt_eq(
    const VkPolyVert *a, const VkPolyVert *b) BREP_VKPOLY_WEAK_ATTR;
extern int64_t leanqbe_brep_vk_orient2d(
    int64_t au, int64_t av, int64_t bu, int64_t bv,
    int64_t cu, int64_t cv) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_pair_twins(
    VkPolyHe *hes, uint64_t n_hes) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_check_shell_wf(
    const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_from_profile_prod(
    const BrepProfInput *inp, const BrepProfOutBufs *pbufs, const BrepProfCounts *pcnt,
    const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_to_xform_in(
    const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
    const VkPolyXformPackBufs *xbufs, BrepXformShellIn *xin) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_from_xform_out(
    const BrepXformShellOut *xout, const VkPolyShellHdr *tpl_hdr,
    const VkPolyShellBufs *tpl_bufs, const VkPolyShellBufs *out_bufs,
    VkPolyShellHdr *out_hdr) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_bridge_and_earclip_face(
    const VkPolyPt2 *pts, uint64_t n_pts, const VkPolyLoop2 *loops, uint64_t n_loops,
    VkPolyEarOut *out) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_shell_signed_vol6(
    const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
    VkPolyI128 *out_vol6) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_bsp_eval_inf(
    const BrepBsp3DNode *nodes, uint64_t n_nodes) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_bsp_eval_face_side(
    const BrepBsp3DNode *nodes, uint64_t n_nodes,
    const VkPolyFaceSideQuery *q) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_shell_to_bsp(
    const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
    VkPolyBspWork *work, BrepBsp3DBuf *out_bsp) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_cramer_triple(
    const BrepMinkPlane *planes, uint64_t i, uint64_t j, uint64_t l,
    VkPolyCramerPt *out) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_check_pt_in_hspaces(
    const BrepMinkPlane *planes, uint64_t k,
    const VkPolyCramerPt *pt) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_materialize_hspaces(
    const BrepMinkPlane *planes, uint64_t k, VkPolyMatWork *work,
    const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_pack_step_export_v2(
    const VkPolyShellHdr *hdr, const VkPolyShellBufs *bufs,
    const VkPolyStepPackBufs *sbufs, uint64_t step_flags,
    BrepStepDesc *out_desc) BREP_VKPOLY_WEAK_ATTR;
extern uint64_t leanqbe_brep_vk_pbt_polys_to_shell(
    const VkPolyPbtIn *pin, VkPolyMatWork *work,
    const VkPolyShellBufs *out_bufs, VkPolyShellHdr *out_hdr) BREP_VKPOLY_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_POLY_PROTO_H */
