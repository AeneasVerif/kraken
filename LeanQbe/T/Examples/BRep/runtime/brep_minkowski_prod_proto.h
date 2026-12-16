/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 14 exported kernel-verified
 * SysV x86-64 Phase-6 Wave P6-4 Exact Polyhedral Minkowski & Chamfer Producer
 * functions emitted by `scripts/EmitMinkowskiProdAsm.lean` (from
 * `NativeBRepMinkowskiProd.brepMinkowskiProdReal`, `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_minkp_support_norm
 *   2. leanqbe_brep_minkp_offset_plane_linf
 *   3. leanqbe_brep_minkp_check_offset_planes
 *   4. leanqbe_brep_minkp_check_hspace_bounds
 *   5. leanqbe_brep_minkp_build_hspace_bsp
 *   6. leanqbe_brep_minkp_produce_erode_bsp
 *   7. leanqbe_brep_minkp_produce_dilate_box_bsp
 *   8. leanqbe_brep_minkp_produce_dilate_conv_bsp
 *   9. leanqbe_brep_minkp_make_edge_chamfer_plane
 *  10. leanqbe_brep_minkp_make_corner_chamfer_plane
 *  11. leanqbe_brep_minkp_produce_chamfer_bsp
 *  12. leanqbe_brep_minkp_produce_shell_bsp
 *  13. leanqbe_brep_minkp_check_pt_in_eroded
 *  14. leanqbe_brep_minkp_check_shell_cavity_sep
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_X64_MINKP`: strong externs (hard-requires
 *     `verified_brep_minkowski_prod_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_minkowski_prod_x64.o` automatically dispatches live on x86-64 silicon
 *     while legacy adapters linking only `verified_brep_pure_gpr_full_x64.o` continue linking
 *     cleanly with zero undefined symbols.
 */
#ifndef LEANQBE_BREP_MINKOWSKI_PROD_PROTO_H
#define LEANQBE_BREP_MINKOWSKI_PROD_PROTO_H

#include "brep_bsp3d_proto.h"
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_MINKP_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_MINKP_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds & tags matching BRep/Src/MinkowskiProd.lean (byte-for-byte ABI lock!) */
#define BREP_MINKP_MAX_PLANES      0x03FFFFFFULL
#define BREP_MINKP_COORD_BOUND     262144LL
#define BREP_MINKP_COORD_BOUND_U   262144ULL
#define BREP_MINKP_COORD_SPAN_U    524288ULL
#define BREP_MINKP_PLANE_D_BOUND   274877906944LL
#define BREP_MINKP_PLANE_D_BOUND_U 274877906944ULL
#define BREP_MINKP_PLANE_D_SPAN_U  549755813888ULL

#define BREP_MINKP_METRIC_LINF     0ULL
#define BREP_MINKP_METRIC_L1       1ULL
#define BREP_MINKP_DIR_ERODE       0ULL
#define BREP_MINKP_DIR_DILATE      1ULL

/* 32-byte LP64 ABI-locked oriented integer half-space plane a*x + b*y + c*z + d <= 0. */
typedef struct {
    int64_t a;
    int64_t b;
    int64_t c;
    int64_t d;
} BrepMinkPlane;

BREP_MINKP_STATIC_ASSERT(sizeof(BrepMinkPlane) == 32, "BrepMinkPlane must be 32 bytes");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkPlane, a) == 0, "BrepMinkPlane.a");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkPlane, b) == 8, "BrepMinkPlane.b");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkPlane, c) == 16, "BrepMinkPlane.c");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkPlane, d) == 24, "BrepMinkPlane.d");

/* 48-byte LP64 ABI-locked integer axis-aligned box [x0,x1] x [y0,y1] x [z0,z1]. */
typedef struct {
    int64_t x0;
    int64_t x1;
    int64_t y0;
    int64_t y1;
    int64_t z0;
    int64_t z1;
} BrepMinkBox;

BREP_MINKP_STATIC_ASSERT(sizeof(BrepMinkBox) == 48, "BrepMinkBox must be 48 bytes");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkBox, x0) == 0, "BrepMinkBox.x0");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkBox, x1) == 8, "BrepMinkBox.x1");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkBox, y0) == 16, "BrepMinkBox.y0");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkBox, y1) == 24, "BrepMinkBox.y1");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkBox, z0) == 32, "BrepMinkBox.z0");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkBox, z1) == 40, "BrepMinkBox.z1");

/* 32-byte LP64 ABI-locked shell/cavity parameter block. */
typedef struct {
    int64_t  radius;
    uint64_t metric_kind;
    uint64_t open_mask;
    uint64_t strict;
} BrepMinkShellParams;

BREP_MINKP_STATIC_ASSERT(sizeof(BrepMinkShellParams) == 32, "BrepMinkShellParams must be 32 bytes");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkShellParams, radius) == 0, "BrepMinkShellParams.radius");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkShellParams, metric_kind) == 8,
                         "BrepMinkShellParams.metric_kind");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkShellParams, open_mask) == 16,
                         "BrepMinkShellParams.open_mask");
BREP_MINKP_STATIC_ASSERT(offsetof(BrepMinkShellParams, strict) == 24,
                         "BrepMinkShellParams.strict");

#if defined(BREP_LINK_VERIFIED_X64_MINKP)
#define BREP_MINKP_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_MINKP_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_MINKP) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern int64_t  leanqbe_brep_minkp_support_norm(const BrepMinkPlane *pl,
                                                uint64_t metric_kind) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_offset_plane_linf(const BrepMinkPlane *in_pl, int64_t radius,
                                                     uint64_t metric_kind, uint64_t dir,
                                                     BrepMinkPlane *out_pl) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_check_offset_planes(const BrepMinkPlane *planes,
                                                       uint64_t n_planes, int64_t radius,
                                                       uint64_t metric_kind, uint64_t dir,
                                                       uint64_t open_mask) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_check_hspace_bounds(const BrepMinkPlane *planes,
                                                       uint64_t n_planes,
                                                       const BrepBsp3DVert *wit_pt) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_build_hspace_bsp(const BrepMinkPlane *planes,
                                                    uint64_t n_planes,
                                                    BrepBsp3DBuf *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_produce_erode_bsp(const BrepMinkPlane *planes,
                                                     uint64_t n_planes, int64_t radius,
                                                     uint64_t metric_kind, uint64_t open_mask,
                                                     BrepBsp3DBuf *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_produce_dilate_box_bsp(const BrepMinkBox *box, int64_t radius,
                                                          BrepBsp3DBuf *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_produce_dilate_conv_bsp(const BrepMinkPlane *planes,
                                                           uint64_t n_planes, int64_t radius,
                                                           uint64_t metric_kind,
                                                           BrepBsp3DBuf *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_make_edge_chamfer_plane(const BrepMinkPlane *p1,
                                                           const BrepMinkPlane *p2,
                                                           int64_t s1, int64_t s2,
                                                           int64_t setback,
                                                           BrepMinkPlane *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_make_corner_chamfer_plane(const BrepMinkPlane *p1,
                                                             const BrepMinkPlane *p2,
                                                             const BrepMinkPlane *p3,
                                                             int64_t setback,
                                                             BrepMinkPlane *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_produce_chamfer_bsp(const BrepMinkPlane *base_planes,
                                                       uint64_t n_base,
                                                       const BrepMinkPlane *chamfer_planes,
                                                       uint64_t n_chamfer,
                                                       BrepBsp3DBuf *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_produce_shell_bsp(const BrepMinkPlane *planes,
                                                     uint64_t n_planes, int64_t wall_r,
                                                     uint64_t metric_kind, uint64_t open_mask,
                                                     BrepBsp3DBuf *out) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_check_pt_in_eroded(const BrepMinkPlane *planes,
                                                      uint64_t n_planes,
                                                      const BrepBsp3DVert *v,
                                                      const BrepMinkShellParams *params) BREP_MINKP_WEAK_ATTR;
extern uint64_t leanqbe_brep_minkp_check_shell_cavity_sep(const BrepMinkPlane *planes,
                                                          uint64_t n_planes,
                                                          const BrepBsp3DVert *verts,
                                                          uint64_t n_verts,
                                                          const BrepMinkShellParams *params) BREP_MINKP_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_MINKOWSKI_PROD_PROTO_H */
