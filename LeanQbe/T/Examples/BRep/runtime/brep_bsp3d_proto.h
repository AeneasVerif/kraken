/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations and exact pure-C11 parity mirrors for
 * the 10 exported kernel-verified SysV x86-64 Phase-5a 3D Polyhedral BSP/Nef Boolean
 * producer functions emitted by `scripts/EmitBRepAsm.lean --target bsp3d` and
 * `scripts/EmitBRepCertsAsm.lean --target bsp3d` (from `NativeBRepBsp3D.brepBsp3DReal`,
 * `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_bsp3d_eval_plane
 *   2. leanqbe_brep_bsp3d_check_tree_wf
 *   3. leanqbe_brep_bsp3d_point_in_tree
 *   4. leanqbe_brep_bsp3d_complement
 *   5. leanqbe_brep_bsp3d_prune_inplace
 *   6. leanqbe_brep_bsp3d_boolean_merge
 *   7. leanqbe_brep_bsp3d_classify_poly
 *   8. leanqbe_brep_bsp3d_check_poly_wf
 *   9. leanqbe_brep_bsp3d_classify_poly_in_tree
 *  10. leanqbe_brep_bsp3d_filter_faces
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_X64_BSP3D`: strong externs (hard-requires `verified_brep_bsp3d_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking `verified_brep_bsp3d_x64.o`
 *     automatically dispatches live on x86-64 silicon while legacy adapters linking only
 *     `verified_brep_pure_gpr_full_x64.o` continue linking cleanly with zero undefined symbols.
 */
#ifndef LEANQBE_BREP_BSP3D_PROTO_H
#define LEANQBE_BREP_BSP3D_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_BSP3D_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_BSP3D_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds & tags matching BRep/Src/Bsp3D.lean (byte-for-byte ABI lock!) */
#define BREP_BSP3D_MAX_COUNT          0x0FFFFFFFULL
#define BREP_BSP3D_COORD_BOUND        262144LL          /* 2^18 */
#define BREP_BSP3D_COORD_BOUND_U      262144ULL
#define BREP_BSP3D_COORD_SPAN_U       524288ULL         /* 2^19 */
#define BREP_BSP3D_PLANE_D_BOUND      274877906944LL    /* 2^38 */
#define BREP_BSP3D_PLANE_D_BOUND_U    274877906944ULL
#define BREP_BSP3D_PLANE_D_SPAN_U     549755813888ULL   /* 2^39 */

#define BREP_BSP3D_OP_UNION           0ULL
#define BREP_BSP3D_OP_INTER           1ULL
#define BREP_BSP3D_OP_DIFF            2ULL

#define BREP_BSP3D_OUT                0ULL
#define BREP_BSP3D_IN                 1ULL
#define BREP_BSP3D_ON_BNDRY           2ULL
#define BREP_BSP3D_EVAL_ERR           2LL

#define BREP_BSP3D_POLY_BACK          0ULL
#define BREP_BSP3D_POLY_FRONT         1ULL
#define BREP_BSP3D_POLY_COPLANAR_SAME 2ULL
#define BREP_BSP3D_POLY_COPLANAR_OPP  3ULL
#define BREP_BSP3D_POLY_SPANNING      4ULL

#define BREP_BSP3D_FACE_DISCARD       0ULL
#define BREP_BSP3D_FACE_KEEP          1ULL
#define BREP_BSP3D_FACE_SPLIT_NEEDED  2ULL

typedef struct {
    int64_t  a;
    int64_t  b;
    int64_t  c;
    int64_t  d;
    uint64_t is_leaf;
    uint64_t solid;
    uint64_t child_neg;
    uint64_t child_pos;
} BrepBsp3DNode;

BREP_BSP3D_STATIC_ASSERT(sizeof(BrepBsp3DNode) == 64, "BrepBsp3DNode must be 64 bytes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, a) == 0, "BrepBsp3DNode.a");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, b) == 8, "BrepBsp3DNode.b");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, c) == 16, "BrepBsp3DNode.c");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, d) == 24, "BrepBsp3DNode.d");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, is_leaf) == 32, "BrepBsp3DNode.is_leaf");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, solid) == 40, "BrepBsp3DNode.solid");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, child_neg) == 48, "BrepBsp3DNode.child_neg");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DNode, child_pos) == 56, "BrepBsp3DNode.child_pos");

typedef struct {
    BrepBsp3DNode *nodes;
    uint64_t       cap;
    uint64_t       count;
    uint64_t       pad;
} BrepBsp3DBuf;

BREP_BSP3D_STATIC_ASSERT(sizeof(BrepBsp3DBuf) == 32, "BrepBsp3DBuf must be 32 bytes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DBuf, nodes) == 0, "BrepBsp3DBuf.nodes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DBuf, cap) == 8, "BrepBsp3DBuf.cap");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DBuf, count) == 16, "BrepBsp3DBuf.count");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DBuf, pad) == 24, "BrepBsp3DBuf.pad");

typedef struct {
    int64_t  x;
    int64_t  y;
    int64_t  z;
    uint64_t pad;
} BrepBsp3DVert;

BREP_BSP3D_STATIC_ASSERT(sizeof(BrepBsp3DVert) == 32, "BrepBsp3DVert must be 32 bytes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DVert, x) == 0, "BrepBsp3DVert.x");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DVert, y) == 8, "BrepBsp3DVert.y");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DVert, z) == 16, "BrepBsp3DVert.z");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DVert, pad) == 24, "BrepBsp3DVert.pad");

typedef struct {
    int64_t  a;
    int64_t  b;
    int64_t  c;
    int64_t  d;
    uint64_t v_start;
    uint64_t v_count;
    uint64_t src_solid;
    uint64_t face_id;
} BrepBsp3DPoly;

BREP_BSP3D_STATIC_ASSERT(sizeof(BrepBsp3DPoly) == 64, "BrepBsp3DPoly must be 64 bytes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, a) == 0, "BrepBsp3DPoly.a");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, b) == 8, "BrepBsp3DPoly.b");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, c) == 16, "BrepBsp3DPoly.c");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, d) == 24, "BrepBsp3DPoly.d");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, v_start) == 32, "BrepBsp3DPoly.v_start");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, v_count) == 40, "BrepBsp3DPoly.v_count");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, src_solid) == 48, "BrepBsp3DPoly.src_solid");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPoly, face_id) == 56, "BrepBsp3DPoly.face_id");

typedef struct {
    const BrepBsp3DPoly *polys;
    uint64_t             n_polys;
    const BrepBsp3DVert *verts;
    uint64_t             n_verts;
} BrepBsp3DPolySet;

BREP_BSP3D_STATIC_ASSERT(sizeof(BrepBsp3DPolySet) == 32, "BrepBsp3DPolySet must be 32 bytes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolySet, polys) == 0, "BrepBsp3DPolySet.polys");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolySet, n_polys) == 8, "BrepBsp3DPolySet.n_polys");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolySet, verts) == 16, "BrepBsp3DPolySet.verts");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolySet, n_verts) == 24, "BrepBsp3DPolySet.n_verts");

typedef struct {
    BrepBsp3DPoly *polys;
    uint64_t       cap;
    uint64_t       count;
    uint64_t       splits;
} BrepBsp3DPolyBuf;

BREP_BSP3D_STATIC_ASSERT(sizeof(BrepBsp3DPolyBuf) == 32, "BrepBsp3DPolyBuf must be 32 bytes");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolyBuf, polys) == 0, "BrepBsp3DPolyBuf.polys");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolyBuf, cap) == 8, "BrepBsp3DPolyBuf.cap");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolyBuf, count) == 16, "BrepBsp3DPolyBuf.count");
BREP_BSP3D_STATIC_ASSERT(offsetof(BrepBsp3DPolyBuf, splits) == 24, "BrepBsp3DPolyBuf.splits");

#if defined(BREP_LINK_VERIFIED_X64_BSP3D)
#define BREP_BSP3D_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_BSP3D_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern int64_t  leanqbe_brep_bsp3d_eval_plane(const BrepBsp3DNode *nd,
                                              int64_t x, int64_t y, int64_t z) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_check_tree_wf(const BrepBsp3DNode *nodes,
                                                 uint64_t n_nodes) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_point_in_tree(const BrepBsp3DNode *nodes,
                                                 uint64_t n_nodes,
                                                 int64_t x, int64_t y, int64_t z) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_complement(const BrepBsp3DNode *src, uint64_t n_src,
                                              BrepBsp3DNode *dst, uint64_t cap) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_prune_inplace(BrepBsp3DNode *nodes,
                                                 uint64_t n_nodes) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_boolean_merge(const BrepBsp3DNode *a, uint64_t n_a,
                                                 const BrepBsp3DNode *b, uint64_t n_b,
                                                 uint64_t op, BrepBsp3DBuf *out) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_classify_poly(const BrepBsp3DPoly *poly,
                                                 const BrepBsp3DVert *verts,
                                                 uint64_t n_verts,
                                                 const BrepBsp3DNode *plane_nd) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_check_poly_wf(const BrepBsp3DPoly *poly,
                                                 const BrepBsp3DVert *verts,
                                                 uint64_t n_verts) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_classify_poly_in_tree(const BrepBsp3DPoly *poly,
                                                         const BrepBsp3DVert *verts,
                                                         uint64_t n_verts,
                                                         const BrepBsp3DNode *tree,
                                                         uint64_t n_nodes,
                                                         uint64_t op) BREP_BSP3D_WEAK_ATTR;
extern uint64_t leanqbe_brep_bsp3d_filter_faces(const BrepBsp3DPolySet *src,
                                                const BrepBsp3DNode *tree,
                                                uint64_t n_nodes,
                                                uint64_t op,
                                                BrepBsp3DPolyBuf *out) BREP_BSP3D_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_BSP3D_PROTO_H */
