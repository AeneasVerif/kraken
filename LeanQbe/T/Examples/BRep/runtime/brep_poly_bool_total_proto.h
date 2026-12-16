/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 15 exported kernel-verified
 * SysV x86-64 Track-T1 Arbitrary-Precision Total Polyhedral B-Rep Boolean functions
 * emitted by `scripts/EmitPolyBoolTotalAsm.lean` (from
 * `NativeBRepPolyBoolTotal.brepPolyBoolTotalReal`, `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_pbt_bi_cmp_mag
 *   2. leanqbe_brep_pbt_bi_cmp
 *   3. leanqbe_brep_pbt_bi_add_sub
 *   4. leanqbe_brep_pbt_bi_mul
 *   5. leanqbe_brep_pbt_eval_plane_hom
 *   6. leanqbe_brep_pbt_plane_dot_sgn
 *   7. leanqbe_brep_pbt_hom_pt_eq
 *   8. leanqbe_brep_pbt_hom_edge_isect
 *   9. leanqbe_brep_pbt_sh_split_poly_hom
 *  10. leanqbe_brep_pbt_check_bsp_wf
 *  11. leanqbe_brep_pbt_filter_poly_in_bsp
 *  12. leanqbe_brep_pbt_cancel_coplanar_seams
 *  13. leanqbe_brep_pbt_dihedral_lt
 *  14. leanqbe_brep_pbt_pair_pinch_edge
 *  15. leanqbe_brep_pbt_extract_cellular_shells
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL`: strong externs (hard-requires
 *     `verified_brep_poly_bool_total_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_poly_bool_total_x64.o` automatically dispatches live on x86-64
 *     silicon while legacy targets linking only older object files continue linking cleanly.
 */
#ifndef LEANQBE_BREP_POLY_BOOL_TOTAL_PROTO_H
#define LEANQBE_BREP_POLY_BOOL_TOTAL_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_PBT_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_PBT_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds & tags matching BRep/Src/PolyBoolTotal.lean (byte-for-byte ABI lock!) */
#define BREP_PBT_MAX_COUNT      0x0FFFFFFFULL
#define BREP_PBT_LIMB_MASK      0xFFFFFFFFULL
#define BREP_PBT_LIMB_BASE      0x100000000ULL

#define BREP_PBT_EVAL_INVALID   2LL
#define BREP_PBT_EVAL_CAP       3LL

#define BREP_PBT_SPLIT_COPLANAR 0ULL
#define BREP_PBT_SPLIT_BACK     1ULL
#define BREP_PBT_SPLIT_FRONT    2ULL
#define BREP_PBT_SPLIT_BOTH     3ULL

typedef struct {
    uint64_t off;
    uint64_t len;
    uint64_t neg;
    uint64_t pad;
} BrepPbtNum;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtNum) == 32, "BrepPbtNum must be 32 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtNum, off) == 0, "BrepPbtNum.off");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtNum, len) == 8, "BrepPbtNum.len");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtNum, neg) == 16, "BrepPbtNum.neg");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtNum, pad) == 24, "BrepPbtNum.pad");

typedef struct {
    uint64_t   *limbs;
    uint64_t    len;
    uint64_t    cap;
    BrepPbtNum *tmp;
} BrepPbtArena;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtArena) == 32, "BrepPbtArena must be 32 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtArena, limbs) == 0, "BrepPbtArena.limbs");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtArena, len) == 8, "BrepPbtArena.len");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtArena, cap) == 16, "BrepPbtArena.cap");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtArena, tmp) == 24, "BrepPbtArena.tmp");

typedef struct {
    BrepPbtNum x;
    BrepPbtNum y;
    BrepPbtNum z;
    BrepPbtNum w;
} BrepPbtHomPt;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtHomPt) == 128, "BrepPbtHomPt must be 128 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPt, x) == 0, "BrepPbtHomPt.x");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPt, y) == 32, "BrepPbtHomPt.y");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPt, z) == 64, "BrepPbtHomPt.z");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPt, w) == 96, "BrepPbtHomPt.w");

typedef struct {
    BrepPbtNum a;
    BrepPbtNum b;
    BrepPbtNum c;
    BrepPbtNum d;
} BrepPbtHomPlane;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtHomPlane) == 128, "BrepPbtHomPlane must be 128 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPlane, a) == 0, "BrepPbtHomPlane.a");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPlane, b) == 32, "BrepPbtHomPlane.b");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPlane, c) == 64, "BrepPbtHomPlane.c");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtHomPlane, d) == 96, "BrepPbtHomPlane.d");

typedef struct {
    uint64_t is_leaf;
    uint64_t solid;
    uint64_t plane_id;
    uint64_t child_neg;
    uint64_t child_pos;
    uint64_t pad0;
    uint64_t pad1;
    uint64_t pad2;
} BrepPbtBspNode;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtBspNode) == 64, "BrepPbtBspNode must be 64 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtBspNode, is_leaf) == 0, "BrepPbtBspNode.is_leaf");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtBspNode, child_pos) == 32, "BrepPbtBspNode.child_pos");

typedef struct {
    uint64_t plane_id;
    uint64_t v_start;
    uint64_t v_count;
    uint64_t src_solid;
    uint64_t face_id;
    uint64_t flipped;
    uint64_t pad0;
    uint64_t pad1;
} BrepPbtPoly;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtPoly) == 64, "BrepPbtPoly must be 64 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPoly, plane_id) == 0, "BrepPbtPoly.plane_id");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPoly, flipped) == 40, "BrepPbtPoly.flipped");

typedef struct {
    uint64_t plane_id;
    uint64_t v_start;
    uint64_t v_count;
    uint64_t src_solid;
    uint64_t face_id;
    uint64_t flipped;
    uint64_t node_idx;
    uint64_t stage;
} BrepPbtWorkItem;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtWorkItem) == 64, "BrepPbtWorkItem must be 64 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtWorkItem, node_idx) == 48, "BrepPbtWorkItem.node_idx");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtWorkItem, stage) == 56, "BrepPbtWorkItem.stage");

typedef struct {
    BrepPbtArena *arena;
    BrepPbtHomPt *verts;
    uint64_t      v_len;
    uint64_t      v_cap;
    BrepPbtNum   *eval_buf;
    uint64_t      eval_cap;
    BrepPbtPoly  *poly_tmp;
    uint64_t      pad;
} BrepPbtCtx;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtCtx) == 64, "BrepPbtCtx must be 64 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtCtx, arena) == 0, "BrepPbtCtx.arena");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtCtx, poly_tmp) == 48, "BrepPbtCtx.poly_tmp");

typedef struct {
    const BrepPbtBspNode  *nodes;
    uint64_t               n_nodes;
    const BrepPbtHomPlane *planes;
    uint64_t               n_planes;
    BrepPbtWorkItem       *work;
    uint64_t               work_cap;
} BrepPbtBspView;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtBspView) == 48, "BrepPbtBspView must be 48 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtBspView, work_cap) == 40, "BrepPbtBspView.work_cap");

typedef struct {
    BrepPbtPoly *polys;
    uint64_t     cap;
    uint64_t     count;
    uint64_t     pad;
} BrepPbtPolyBuf;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtPolyBuf) == 32, "BrepPbtPolyBuf must be 32 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPolyBuf, count) == 16, "BrepPbtPolyBuf.count");

typedef struct {
    uint64_t v0;
    uint64_t v1;
    uint64_t face_id;
    uint64_t cancelled;
} BrepPbtDirEdge;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtDirEdge) == 32, "BrepPbtDirEdge must be 32 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtDirEdge, cancelled) == 24, "BrepPbtDirEdge.cancelled");

typedef struct {
    BrepPbtNum wu;
    BrepPbtNum wv;
    uint64_t   he_id;
    uint64_t   dir;
} BrepPbtPinchHe;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtPinchHe) == 80, "BrepPbtPinchHe must be 80 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPinchHe, wu) == 0, "BrepPbtPinchHe.wu");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPinchHe, wv) == 32, "BrepPbtPinchHe.wv");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPinchHe, he_id) == 64, "BrepPbtPinchHe.he_id");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtPinchHe, dir) == 72, "BrepPbtPinchHe.dir");

typedef struct {
    uint64_t face_id;
    uint64_t v0;
    uint64_t v1;
    uint64_t twin;
    uint64_t next;
    uint64_t prev;
    uint64_t pad0;
    uint64_t pad1;
} BrepPbtCellHe;

BREP_PBT_STATIC_ASSERT(sizeof(BrepPbtCellHe) == 64, "BrepPbtCellHe must be 64 bytes");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtCellHe, twin) == 24, "BrepPbtCellHe.twin");
BREP_PBT_STATIC_ASSERT(offsetof(BrepPbtCellHe, prev) == 40, "BrepPbtCellHe.prev");

#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL)
#define BREP_PBT_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_PBT_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern int64_t  leanqbe_brep_pbt_bi_cmp_mag(const uint64_t *limbs, uint64_t off_a,
                                            uint64_t len_a, uint64_t off_b,
                                            uint64_t len_b) BREP_PBT_WEAK_ATTR;
extern int64_t  leanqbe_brep_pbt_bi_cmp(const uint64_t *limbs, const BrepPbtNum *a,
                                        const BrepPbtNum *b) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_bi_add_sub(BrepPbtArena *arena, const BrepPbtNum *a,
                                            const BrepPbtNum *b, uint64_t flip_b,
                                            BrepPbtNum *out) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_bi_mul(BrepPbtArena *arena, const BrepPbtNum *a,
                                        const BrepPbtNum *b,
                                        BrepPbtNum *out) BREP_PBT_WEAK_ATTR;
extern int64_t  leanqbe_brep_pbt_eval_plane_hom(BrepPbtArena *arena, const BrepPbtHomPt *pt,
                                                const BrepPbtHomPlane *pl,
                                                BrepPbtNum *out_val) BREP_PBT_WEAK_ATTR;
extern int64_t  leanqbe_brep_pbt_plane_dot_sgn(BrepPbtArena *arena, const BrepPbtHomPlane *p,
                                               const BrepPbtHomPlane *q) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_hom_pt_eq(BrepPbtArena *arena, const BrepPbtHomPt *p,
                                           const BrepPbtHomPt *q) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_hom_edge_isect(BrepPbtArena *arena, const BrepPbtHomPt *p0,
                                                const BrepPbtHomPt *p1, const BrepPbtNum *e0,
                                                const BrepPbtNum *e1,
                                                BrepPbtHomPt *out_pt) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_sh_split_poly_hom(BrepPbtCtx *ctx, const BrepPbtPoly *in_poly,
                                                   const BrepPbtHomPlane *pl,
                                                   BrepPbtPoly *out_neg,
                                                   BrepPbtPoly *out_pos) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_check_bsp_wf(const BrepPbtBspNode *nodes, uint64_t n_nodes,
                                              const BrepPbtHomPlane *planes,
                                              uint64_t n_planes) BREP_PBT_WEAK_ATTR;
/* Precondition: `in_poly->flipped == 0` and `bsp->planes[in_poly->plane_id]` is outward-oriented
 * (matching the input solid's exterior normal); DIFF automatically sets `flipped = 1` on kept
 * cavity walls from `src_solid == 1`. */
extern uint64_t leanqbe_brep_pbt_filter_poly_in_bsp(BrepPbtCtx *ctx, const BrepPbtBspView *bsp,
                                                    const BrepPbtPoly *in_poly, uint64_t op,
                                                    BrepPbtPolyBuf *out_buf) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_cancel_coplanar_seams(BrepPbtArena *arena,
                                                       const BrepPbtHomPt *verts, uint64_t n_verts,
                                                       BrepPbtDirEdge *edges,
                                                       uint64_t n_edges) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_dihedral_lt(BrepPbtArena *arena, const BrepPbtPinchHe *a,
                                             const BrepPbtPinchHe *b) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_pair_pinch_edge(BrepPbtArena *arena,
                                                 const BrepPbtPinchHe *items, uint64_t deg,
                                                 uint64_t *order,
                                                 uint64_t *out_twins) BREP_PBT_WEAK_ATTR;
extern uint64_t leanqbe_brep_pbt_extract_cellular_shells(const BrepPbtCellHe *hes, uint64_t n_he,
                                                         uint64_t n_faces, uint64_t *face_shell,
                                                         uint64_t *queue,
                                                         uint64_t *n_shells_out) BREP_PBT_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_POLY_BOOL_TOTAL_PROTO_H */
