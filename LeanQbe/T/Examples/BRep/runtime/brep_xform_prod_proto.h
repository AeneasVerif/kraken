/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 11 exported kernel-verified
 * SysV x86-64 Phase-6 Wave P6-1 Exact Rigid Transform, det = -1 Mirror, Linear Array,
 * & Cayley/Cyclotomic Polar Array B-Rep Producer functions emitted by
 * `scripts/EmitXformProdAsm.lean` (from `NativeBRepXformProd.brepXformProdReal`,
 * 17 verified pure-GPR fns, <= std3, 0 sorry, 0 relocations):
 *   1. leanqbe_brep_xform_check_ortho_mat
 *   2. leanqbe_brep_xform_make_cayley_rot_z
 *   3. leanqbe_brep_xform_make_cayley_quat
 *   4. leanqbe_brep_xform_make_mirror_plane
 *   5. leanqbe_brep_xform_compose_mat
 *   6. leanqbe_brep_xform_apply_points
 *   7. leanqbe_brep_xform_apply_planes
 *   8. leanqbe_brep_xform_check_shell_watertight
 *   9. leanqbe_brep_xform_produce_shell
 *  10. leanqbe_brep_xform_produce_linear_array
 *  11. leanqbe_brep_xform_produce_polar_array
 *
 * Linkage policy (mirrors brep_bsp3d_proto.h):
 *   - `-DBREP_LINK_VERIFIED_X64_XFORM_PROD`: strong externs (hard-requires
 *     `verified_brep_xform_prod_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_xform_prod_x64.o` automatically dispatches live on x86-64 silicon
 *     while legacy adapters linking only `verified_brep_pure_gpr_full_x64.o` continue
 *     linking cleanly with zero undefined symbols.
 */
#ifndef LEANQBE_BREP_XFORM_PROD_PROTO_H
#define LEANQBE_BREP_XFORM_PROD_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_XFORM_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_XFORM_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds matching BRep/Src/XformProd.lean (byte-for-byte ABI lock!) */
#define BREP_XFORM_MAX_COUNT          0x0FFFFFFFULL
#define BREP_XFORM_MAX_COPIES         4096ULL
#define BREP_XFORM_COORD_BOUND        262144LL         /* 2^18 */
#define BREP_XFORM_COORD_BOUND_U      262144ULL
#define BREP_XFORM_COORD_SPAN_U       524288ULL        /* 2^19 */
#define BREP_XFORM_CAYLEY_BOUND       256LL            /* 2^8 */
#define BREP_XFORM_CAYLEY_BOUND_U     256ULL
#define BREP_XFORM_CAYLEY_SPAN_U      512ULL           /* 2^9 */
#define BREP_XFORM_QUAT_BOUND         128LL            /* 2^7 */
#define BREP_XFORM_QUAT_BOUND_U       128ULL
#define BREP_XFORM_QUAT_SPAN_U        256ULL           /* 2^8 */
#define BREP_XFORM_MIRROR_N2_MAX      65536LL          /* 2^16 */
#define BREP_XFORM_PLANE_D26_BOUND    67108864LL       /* 2^26 */
#define BREP_XFORM_PLANE_D26_BOUND_U  67108864ULL
#define BREP_XFORM_PLANE_D26_SPAN_U   134217728ULL     /* 2^27 */
#define BREP_XFORM_PLANE_D38_BOUND    274877906944LL   /* 2^38 */
#define BREP_XFORM_PLANE_D38_BOUND_U  274877906944ULL
#define BREP_XFORM_PLANE_D38_SPAN_U   549755813888ULL  /* 2^39 */

typedef struct {
    int64_t m[9];
    int64_t s;
    int64_t tx;
    int64_t ty;
    int64_t tz;
    int64_t det_sign;
    int64_t pad0;
    int64_t pad1;
} BrepXformMat3;

BREP_XFORM_STATIC_ASSERT(sizeof(BrepXformMat3) == 128, "BrepXformMat3 must be 128 bytes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, m) == 0, "BrepXformMat3.m");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, s) == 72, "BrepXformMat3.s");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, tx) == 80, "BrepXformMat3.tx");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, ty) == 88, "BrepXformMat3.ty");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, tz) == 96, "BrepXformMat3.tz");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, det_sign) == 104, "BrepXformMat3.det_sign");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, pad0) == 112, "BrepXformMat3.pad0");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformMat3, pad1) == 120, "BrepXformMat3.pad1");

typedef struct {
    int64_t x;
    int64_t y;
    int64_t z;
    int64_t w;
} BrepXformVert;

BREP_XFORM_STATIC_ASSERT(sizeof(BrepXformVert) == 32, "BrepXformVert must be 32 bytes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformVert, x) == 0, "BrepXformVert.x");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformVert, y) == 8, "BrepXformVert.y");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformVert, z) == 16, "BrepXformVert.z");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformVert, w) == 24, "BrepXformVert.w");

typedef struct {
    int64_t  a;
    int64_t  b;
    int64_t  c;
    int64_t  d;
    int64_t  scale;
    uint64_t instance_id;
    uint64_t src_face_id;
    uint64_t mirror_flip;
} BrepXformPlane;

BREP_XFORM_STATIC_ASSERT(sizeof(BrepXformPlane) == 64, "BrepXformPlane must be 64 bytes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, a) == 0, "BrepXformPlane.a");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, b) == 8, "BrepXformPlane.b");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, c) == 16, "BrepXformPlane.c");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, d) == 24, "BrepXformPlane.d");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, scale) == 32, "BrepXformPlane.scale");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, instance_id) == 40, "BrepXformPlane.instance_id");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, src_face_id) == 48, "BrepXformPlane.src_face_id");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformPlane, mirror_flip) == 56, "BrepXformPlane.mirror_flip");

typedef struct {
    uint64_t v0;
    uint64_t v1;
    uint64_t twin;
    uint64_t next;
    uint64_t prev;
    uint64_t face;
    uint64_t edge;
    uint64_t flags;
} BrepXformHe;

BREP_XFORM_STATIC_ASSERT(sizeof(BrepXformHe) == 64, "BrepXformHe must be 64 bytes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, v0) == 0, "BrepXformHe.v0");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, v1) == 8, "BrepXformHe.v1");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, twin) == 16, "BrepXformHe.twin");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, next) == 24, "BrepXformHe.next");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, prev) == 32, "BrepXformHe.prev");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, face) == 40, "BrepXformHe.face");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, edge) == 48, "BrepXformHe.edge");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformHe, flags) == 56, "BrepXformHe.flags");

typedef struct {
    const BrepXformVert  *verts;
    uint64_t              n_verts;
    const BrepXformPlane *planes;
    uint64_t              n_faces;
    const BrepXformHe    *hes;
    uint64_t              n_he;
    uint64_t              n_edges;
    uint64_t              pad;
} BrepXformShellIn;

BREP_XFORM_STATIC_ASSERT(sizeof(BrepXformShellIn) == 64, "BrepXformShellIn must be 64 bytes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, verts) == 0, "BrepXformShellIn.verts");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, n_verts) == 8, "BrepXformShellIn.n_verts");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, planes) == 16, "BrepXformShellIn.planes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, n_faces) == 24, "BrepXformShellIn.n_faces");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, hes) == 32, "BrepXformShellIn.hes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, n_he) == 40, "BrepXformShellIn.n_he");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, n_edges) == 48, "BrepXformShellIn.n_edges");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellIn, pad) == 56, "BrepXformShellIn.pad");

typedef struct {
    BrepXformVert  *verts;
    uint64_t        cap_verts;
    uint64_t        n_verts;
    BrepXformPlane *planes;
    uint64_t        cap_faces;
    uint64_t        n_faces;
    BrepXformHe    *hes;
    uint64_t        cap_he;
    uint64_t        n_he;
    uint64_t        n_edges;
    int64_t         det_sign;
    uint64_t        pad;
} BrepXformShellOut;

BREP_XFORM_STATIC_ASSERT(sizeof(BrepXformShellOut) == 96, "BrepXformShellOut must be 96 bytes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, verts) == 0, "BrepXformShellOut.verts");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, cap_verts) == 8, "BrepXformShellOut.cap_verts");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, n_verts) == 16, "BrepXformShellOut.n_verts");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, planes) == 24, "BrepXformShellOut.planes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, cap_faces) == 32, "BrepXformShellOut.cap_faces");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, n_faces) == 40, "BrepXformShellOut.n_faces");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, hes) == 48, "BrepXformShellOut.hes");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, cap_he) == 56, "BrepXformShellOut.cap_he");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, n_he) == 64, "BrepXformShellOut.n_he");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, n_edges) == 72, "BrepXformShellOut.n_edges");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, det_sign) == 80, "BrepXformShellOut.det_sign");
BREP_XFORM_STATIC_ASSERT(offsetof(BrepXformShellOut, pad) == 88, "BrepXformShellOut.pad");

#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD)
#define BREP_XFORM_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_XFORM_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern uint64_t leanqbe_brep_xform_check_ortho_mat(
    const BrepXformMat3 *mat, int64_t *det_sign_out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_make_cayley_rot_z(
    int64_t p, int64_t q, int64_t cx, int64_t cy, int64_t cz,
    BrepXformMat3 *out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_make_cayley_quat(
    int64_t w, int64_t x, int64_t y, int64_t z,
    BrepXformMat3 *out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_make_mirror_plane(
    int64_t nx, int64_t ny, int64_t nz, int64_t d,
    BrepXformMat3 *out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_compose_mat(
    const BrepXformMat3 *a, const BrepXformMat3 *b,
    BrepXformMat3 *out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_apply_points(
    const BrepXformMat3 *mat, const BrepXformVert *src, uint64_t n_verts,
    BrepXformVert *dst, uint64_t cap) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_apply_planes(
    const BrepXformMat3 *mat, const BrepXformPlane *src, uint64_t n_faces,
    BrepXformPlane *dst, uint64_t cap, uint64_t instance_id) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_check_shell_watertight(
    const BrepXformHe *hes, uint64_t n_he, uint64_t n_verts,
    uint64_t n_faces, uint64_t n_edges) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_produce_shell(
    const BrepXformShellIn *src, const BrepXformMat3 *mat, uint64_t instance_id,
    BrepXformShellOut *out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_produce_linear_array(
    const BrepXformShellIn *src, int64_t dx, int64_t dy, int64_t dz,
    uint64_t n_copies, BrepXformShellOut *out) BREP_XFORM_WEAK_ATTR;
extern uint64_t leanqbe_brep_xform_produce_polar_array(
    const BrepXformShellIn *src, const BrepXformMat3 *mats, uint64_t n_copies,
    BrepXformShellOut *out) BREP_XFORM_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_XFORM_PROD_PROTO_H */
