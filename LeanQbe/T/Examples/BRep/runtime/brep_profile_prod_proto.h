/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 14 exported kernel-verified
 * SysV x86-64 pure-GPR 2D-to-3D Extrude & Revolve B-Rep Producer symbols emitted by
 * `scripts/EmitProfileProdAsm.lean` (`<= std3`, `0 sorry`, `0` relocations):
 *
 *    1. leanqbe_brep_prof_check_seg_2d
 *    2. leanqbe_brep_prof_check_loop_2d
 *    3. leanqbe_brep_prof_check_profile_2d
 *    4. leanqbe_brep_prof_extrude_emit_loop
 *    5. leanqbe_brep_prof_produce_extrude
 *    6. leanqbe_brep_prof_check_revolve_params
 *    7. leanqbe_brep_prof_revolve_station_xy
 *    8. leanqbe_brep_prof_revolve_classify_seg
 *    9. leanqbe_brep_prof_revolve_measure
 *   10. leanqbe_brep_prof_revolve_emit_verts
 *   11. leanqbe_brep_prof_revolve_emit_caps
 *   12. leanqbe_brep_prof_revolve_emit_bands
 *   13. leanqbe_brep_prof_produce_revolve
 *   14. leanqbe_brep_prof_check_shell_watertight
 *
 * Linkage policy (mirrors `brep_step_v2_proto.h`):
 *   - `-DBREP_LINK_VERIFIED_X64_PROFILE_PROD`: strong externs for all 14 symbols
 *     (hard-requires `verified_brep_profile_prod_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_profile_prod_x64.o` automatically dispatches live on x86-64
 *     silicon while external callers that have not linked it still compile cleanly.
 */
#ifndef LEANQBE_BREP_PROFILE_PROD_PROTO_H
#define LEANQBE_BREP_PROFILE_PROD_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_PPROD_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_PPROD_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Structs for `NativeBRepProfileProd`
 *    (Matches `LeanQbe/T/Examples/BRep/Src/ProfileProd.lean` byte-for-byte!)
 * ============================================================================ */

#define BREP_PPROD_MAX_SEGS      65536ULL
#define BREP_PPROD_MAX_HES       2097152ULL   /* 32 * 65536 */
#define BREP_PPROD_COORD_BOUND   262144ULL    /* 2^18 */
#define BREP_PPROD_COORD_SPAN    524288ULL    /* 2^19 */
#define BREP_PPROD_CAYLEY_DEN    16384LL      /* 2^14 */

#define BREP_PPROD_SEG_LINE      0ULL
#define BREP_PPROD_SEG_ARC_CCW   1ULL
#define BREP_PPROD_SEG_ARC_CW    2ULL

#define BREP_PPROD_SURF_PLANE    1ULL
#define BREP_PPROD_SURF_CYLINDER 2ULL
#define BREP_PPROD_SURF_CONE     3ULL
#define BREP_PPROD_SURF_SPHERE   4ULL
#define BREP_PPROD_SURF_TORUS    5ULL

#define BREP_PPROD_TAG_CAP0      0ULL
#define BREP_PPROD_TAG_CAP1      1ULL
#define BREP_PPROD_TAG_WALL      2ULL

#define BREP_PPROD_HE_ARC        1ULL
#define BREP_PPROD_HE_SEAM       2ULL
#define BREP_PPROD_HE_POLE       4ULL

typedef struct {
    uint64_t kind;      /* offset 0:  0=LINE, 1=ARC_CCW, 2=ARC_CW */
    int64_t  x0;        /* offset 8:  start x (or r0 for revolve), |x0| <= 2^18 */
    int64_t  y0;        /* offset 16: start y (or z0 for revolve), |y0| <= 2^18 */
    int64_t  x1;        /* offset 24: end x   (or r1 for revolve), |x1| <= 2^18 */
    int64_t  y1;        /* offset 32: end y   (or z1 for revolve), |y1| <= 2^18 */
    int64_t  cx;        /* offset 40: arc center x (0 for LINE),   |cx| <= 2^18 */
    int64_t  cy;        /* offset 48: arc center y (0 for LINE),   |cy| <= 2^18 */
    uint64_t entity_id; /* offset 56: caller CAD provenance entity id */
} BrepProfSeg;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfSeg) == 64, "BrepProfSeg must be 64 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, kind) == 0, "BrepProfSeg.kind");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, x0) == 8, "BrepProfSeg.x0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, y0) == 16, "BrepProfSeg.y0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, x1) == 24, "BrepProfSeg.x1");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, y1) == 32, "BrepProfSeg.y1");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, cx) == 40, "BrepProfSeg.cx");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, cy) == 48, "BrepProfSeg.cy");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSeg, entity_id) == 56, "BrepProfSeg.entity_id");

typedef struct {
    uint64_t seg_start; /* offset 0:  first segment index in segs[] */
    uint64_t seg_count; /* offset 8:  number of segments in this loop */
    uint64_t is_hole;   /* offset 16: 0=outer CCW, 1=inner CW hole */
    uint64_t loop_id;   /* offset 24: caller loop id */
} BrepProfLoop;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfLoop) == 32, "BrepProfLoop must be 32 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfLoop, seg_start) == 0, "BrepProfLoop.seg_start");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfLoop, seg_count) == 8, "BrepProfLoop.seg_count");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfLoop, is_hole) == 16, "BrepProfLoop.is_hole");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfLoop, loop_id) == 24, "BrepProfLoop.loop_id");

typedef struct {
    const BrepProfLoop *loops;   /* offset 0  */
    uint64_t            n_loops; /* offset 8  */
    const BrepProfSeg  *segs;    /* offset 16 */
    uint64_t            n_segs;  /* offset 24 */
} BrepProfInput;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfInput) == 32, "BrepProfInput must be 32 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfInput, loops) == 0, "BrepProfInput.loops");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfInput, n_loops) == 8, "BrepProfInput.n_loops");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfInput, segs) == 16, "BrepProfInput.segs");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfInput, n_segs) == 24, "BrepProfInput.n_segs");

typedef struct {
    int64_t x; /* offset 0  */
    int64_t y; /* offset 8  */
    int64_t z; /* offset 16 */
    int64_t w; /* offset 24 */
} BrepProfVert3;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfVert3) == 32, "BrepProfVert3 must be 32 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfVert3, x) == 0, "BrepProfVert3.x");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfVert3, y) == 8, "BrepProfVert3.y");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfVert3, z) == 16, "BrepProfVert3.z");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfVert3, w) == 24, "BrepProfVert3.w");

typedef struct {
    uint64_t kind;   /* offset 0:  1=PLANE, 2=CYLINDER, 3=CONE, 4=SPHERE, 5=TORUS */
    int64_t  p0;     /* offset 8  */
    int64_t  p1;     /* offset 16 */
    int64_t  p2;     /* offset 24 */
    int64_t  p3;     /* offset 32 */
    int64_t  orient; /* offset 40: +1 outward, -1 inward/concave */
    uint64_t tag0;   /* offset 48: origin kind (0=CAP0, 1=CAP1, 2=WALL) */
    uint64_t tag1;   /* offset 56: entity id */
} BrepProfSurf;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfSurf) == 64, "BrepProfSurf must be 64 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, kind) == 0, "BrepProfSurf.kind");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, p0) == 8, "BrepProfSurf.p0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, p1) == 16, "BrepProfSurf.p1");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, p2) == 24, "BrepProfSurf.p2");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, p3) == 32, "BrepProfSurf.p3");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, orient) == 40, "BrepProfSurf.orient");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, tag0) == 48, "BrepProfSurf.tag0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfSurf, tag1) == 56, "BrepProfSurf.tag1");

typedef struct {
    uint64_t surf_id;    /* offset 0  */
    uint64_t first_he;   /* offset 8  */
    uint64_t n_loops;    /* offset 16 */
    uint64_t origin_tag; /* offset 24 */
} BrepProfFace;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfFace) == 32, "BrepProfFace must be 32 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfFace, surf_id) == 0, "BrepProfFace.surf_id");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfFace, first_he) == 8, "BrepProfFace.first_he");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfFace, n_loops) == 16, "BrepProfFace.n_loops");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfFace, origin_tag) == 24, "BrepProfFace.origin_tag");

typedef struct {
    uint64_t v0;    /* offset 0  */
    uint64_t v1;    /* offset 8  */
    uint64_t twin;  /* offset 16 */
    uint64_t next;  /* offset 24 */
    uint64_t prev;  /* offset 32 */
    uint64_t face;  /* offset 40 */
    uint64_t loop;  /* offset 48 */
    uint64_t flags; /* offset 56 */
} BrepProfHe;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfHe) == 64, "BrepProfHe must be 64 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, v0) == 0, "BrepProfHe.v0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, v1) == 8, "BrepProfHe.v1");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, twin) == 16, "BrepProfHe.twin");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, next) == 24, "BrepProfHe.next");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, prev) == 32, "BrepProfHe.prev");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, face) == 40, "BrepProfHe.face");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, loop) == 48, "BrepProfHe.loop");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfHe, flags) == 56, "BrepProfHe.flags");

typedef struct {
    BrepProfVert3 *verts;     /* offset 0  */
    uint64_t       verts_cap; /* offset 8  */
    BrepProfSurf  *surfs;     /* offset 16 */
    uint64_t       surfs_cap; /* offset 24 */
    BrepProfFace  *faces;     /* offset 32 */
    uint64_t       faces_cap; /* offset 40 */
    BrepProfHe    *hes;       /* offset 48 */
    uint64_t       hes_cap;   /* offset 56 */
} BrepProfOutBufs;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfOutBufs) == 64, "BrepProfOutBufs must be 64 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, verts) == 0, "BrepProfOutBufs.verts");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, verts_cap) == 8, "BrepProfOutBufs.verts_cap");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, surfs) == 16, "BrepProfOutBufs.surfs");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, surfs_cap) == 24, "BrepProfOutBufs.surfs_cap");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, faces) == 32, "BrepProfOutBufs.faces");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, faces_cap) == 40, "BrepProfOutBufs.faces_cap");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, hes) == 48, "BrepProfOutBufs.hes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfOutBufs, hes_cap) == 56, "BrepProfOutBufs.hes_cap");

typedef struct {
    uint64_t n_verts; /* offset 0  */
    uint64_t n_surfs; /* offset 8  */
    uint64_t n_faces; /* offset 16 */
    uint64_t n_hes;   /* offset 24 */
    uint64_t n_rings; /* offset 32 */
    int64_t  euler;   /* offset 40 */
    uint64_t n_edges; /* offset 48 */
    uint64_t pad;     /* offset 56 */
} BrepProfCounts;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfCounts) == 64, "BrepProfCounts must be 64 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, n_verts) == 0, "BrepProfCounts.n_verts");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, n_surfs) == 8, "BrepProfCounts.n_surfs");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, n_faces) == 16, "BrepProfCounts.n_faces");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, n_hes) == 24, "BrepProfCounts.n_hes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, n_rings) == 32, "BrepProfCounts.n_rings");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, euler) == 40, "BrepProfCounts.euler");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, n_edges) == 48, "BrepProfCounts.n_edges");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfCounts, pad) == 56, "BrepProfCounts.pad");

typedef struct {
    int64_t  z0;      /* offset 0  */
    int64_t  z1;      /* offset 8  */
    uint64_t bot_tag; /* offset 16 */
    uint64_t top_tag; /* offset 24 */
} BrepProfExtrudeParams;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfExtrudeParams) == 32,
                         "BrepProfExtrudeParams must be 32 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfExtrudeParams, z0) == 0, "BrepProfExtrudeParams.z0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfExtrudeParams, z1) == 8, "BrepProfExtrudeParams.z1");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfExtrudeParams, bot_tag) == 16,
                         "BrepProfExtrudeParams.bot_tag");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfExtrudeParams, top_tag) == 24,
                         "BrepProfExtrudeParams.top_tag");

typedef struct {
    uint64_t full_360; /* offset 0:  1=full 360 deg (4 quadrants), 0=partial angle */
    uint64_t q_quads;  /* offset 8:  0..3 full 90-deg quadrants */
    int64_t  t_num;    /* offset 16: Cayley half-angle tangent numerator (0 <= p < q) */
    int64_t  t_den;    /* offset 24: Cayley half-angle tangent denominator (1 <= q <= 16384) */
    uint64_t cap0_tag; /* offset 32: start cap entity id */
    uint64_t cap1_tag; /* offset 40: end cap entity id */
    uint64_t pad0;     /* offset 48 */
    uint64_t pad1;     /* offset 56 */
} BrepProfRevolveParams;

BREP_PPROD_STATIC_ASSERT(sizeof(BrepProfRevolveParams) == 64,
                         "BrepProfRevolveParams must be 64 bytes");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, full_360) == 0,
                         "BrepProfRevolveParams.full_360");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, q_quads) == 8,
                         "BrepProfRevolveParams.q_quads");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, t_num) == 16,
                         "BrepProfRevolveParams.t_num");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, t_den) == 24,
                         "BrepProfRevolveParams.t_den");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, cap0_tag) == 32,
                         "BrepProfRevolveParams.cap0_tag");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, cap1_tag) == 40,
                         "BrepProfRevolveParams.cap1_tag");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, pad0) == 48,
                         "BrepProfRevolveParams.pad0");
BREP_PPROD_STATIC_ASSERT(offsetof(BrepProfRevolveParams, pad1) == 56,
                         "BrepProfRevolveParams.pad1");

/* ============================================================================
 * 2. Kernel-Verified SysV x86-64 Extern Prototypes (`NativeBRepProfileProd`)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_X64_PROFILE_PROD)
#define BREP_PPROD_EXTERN extern
#define BREP_PPROD_HAVE_DECLS 1
#define BREP_PPROD_IS_STRONG 1
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_PPROD_EXTERN __attribute__((weak)) extern
#define BREP_PPROD_HAVE_DECLS 1
#define BREP_PPROD_IS_STRONG 0
#else
#define BREP_PPROD_HAVE_DECLS 0
#define BREP_PPROD_IS_STRONG 0
#endif

#if BREP_PPROD_HAVE_DECLS
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_check_seg_2d(
    const BrepProfSeg *seg, uint64_t is_revolve);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_check_loop_2d(
    const BrepProfSeg *segs, uint64_t n_segs, const BrepProfLoop *lp, uint64_t is_revolve);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_check_profile_2d(
    const BrepProfInput *inp, uint64_t is_revolve);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_extrude_emit_loop(
    const BrepProfSeg *segs, const BrepProfLoop *lp, const BrepProfExtrudeParams *ext,
    const BrepProfOutBufs *bufs, uint64_t m_total, uint64_t loop_idx);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_produce_extrude(
    const BrepProfInput *inp, const BrepProfExtrudeParams *ext,
    const BrepProfOutBufs *bufs, BrepProfCounts *counts);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_check_revolve_params(
    const BrepProfRevolveParams *rev);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_revolve_station_xy(
    const BrepProfRevolveParams *rev, uint64_t k, int64_t r, int64_t z, BrepProfVert3 *out_v);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_revolve_classify_seg(
    const BrepProfSeg *seg, BrepProfSurf *out_surf);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_revolve_measure(
    const BrepProfInput *inp, const BrepProfRevolveParams *rev, BrepProfCounts *counts);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_revolve_emit_verts(
    const BrepProfInput *inp, const BrepProfRevolveParams *rev, BrepProfVert3 *verts_out);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_revolve_emit_caps(
    const BrepProfInput *inp, const BrepProfRevolveParams *rev, const BrepProfOutBufs *bufs);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_revolve_emit_bands(
    const BrepProfInput *inp, const BrepProfRevolveParams *rev, const BrepProfOutBufs *bufs);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_produce_revolve(
    const BrepProfInput *inp, const BrepProfRevolveParams *rev,
    const BrepProfOutBufs *bufs, BrepProfCounts *counts);
BREP_PPROD_EXTERN uint64_t leanqbe_brep_prof_check_shell_watertight(
    const BrepProfHe *hes, uint64_t n_hes, uint64_t n_verts, uint64_t n_faces);
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_PROFILE_PROD_PROTO_H */
