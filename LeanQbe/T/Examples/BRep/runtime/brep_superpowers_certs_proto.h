/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 19 kernel-verified SysV x86-64
 * Phase-2 B-Rep Superpowers certificate checkers emitted by scripts/EmitBRepCertsAsm.lean:
 *   1. NativeBRepMinkowskiCert (5 exported fns): offset-plane, cyl-edge, sphere-corner,
 *      batch offset-cert verifier, and morphological AABB monotonicity checker.
 *   2. NativeBRepProfilesCert  (9 exported fns): EntityArc2D exact circle, revolve profile
 *      bounds, cleared-denominator Householder det=-1 mirror + 3-way restoration, and
 *      Dune 3D R02 orientation-flip-invariant edge-level TNP lineage checker.
 *   3. NativeBRepBezierCert    (5 exported fns): rational cubic/bicubic Bezier convex-hull
 *      control-net box, midpoint de Casteljau, C0/G1 join, R08 hourglass r=0 pinch guard,
 *      and R03 fail-closed transcendental helix guard.
 */
#ifndef LEANQBE_BREP_SUPERPOWERS_CERTS_PROTO_H
#define LEANQBE_BREP_SUPERPOWERS_CERTS_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_CERT_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_CERT_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. NativeBRepMinkowskiCert (5 exported pure-GPR fns; returns 0=fail, 1=ok)
 * ============================================================================ */
#define BREP_MINK_KIND_OFFSET_PLANE  0u
#define BREP_MINK_KIND_CYL_EDGE      1u
#define BREP_MINK_KIND_SPHERE_CORNER 2u

#define BREP_MINK_OP_DILATE          0ULL
#define BREP_MINK_OP_ERODE           1ULL
#define BREP_MINK_OP_OPEN_CLOSE      2ULL
#define BREP_MINK_OP_SHELL_CAVITY    3ULL

typedef struct {
    uint32_t kind;  /* 0=OFFSET_PLANE, 1=CYL_EDGE, 2=SPHERE_CORNER */
    uint32_t flags; /* reserved */
    int32_t  r_num; /* 1..16384 */
    int32_t  r_den; /* 1..16384 */
    int64_t  d0;    /* base plane offset */
    int64_t  d1;    /* outward shifted plane offset */
    int64_t  nx;    /* outward normal X */
    int64_t  ny;    /* outward normal Y */
    int64_t  nz;    /* outward normal Z */
    int64_t  ax;    /* edge axis foot A.x / corner vertex V.x */
    int64_t  ay;    /* edge axis foot A.y / corner vertex V.y */
    int64_t  az;    /* edge axis foot A.z / corner vertex V.z */
    int64_t  dx;    /* edge axis direction D.x */
    int64_t  dy;    /* edge axis direction D.y */
    int64_t  dz;    /* edge axis direction D.z */
    int64_t  px;    /* seam contact point P.x */
    int64_t  py;    /* seam contact point P.y */
    int64_t  pz;    /* seam contact point P.z */
} BrepX64MinkOffsetCert;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64MinkOffsetCert) == 128,
                        "BrepX64MinkOffsetCert must be 128 bytes");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, kind) == 0, "kind");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, r_num) == 8, "r_num");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, r_den) == 12, "r_den");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, d0) == 16, "d0");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, d1) == 24, "d1");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, nx) == 32, "nx");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, ax) == 56, "ax");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, dx) == 80, "dx");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, px) == 104, "px");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkOffsetCert, pz) == 120, "pz");

typedef struct {
    int64_t  lo_a[3];
    int64_t  hi_a[3];
    int64_t  lo_b[3];
    int64_t  hi_b[3];
    int64_t  r;
    uint64_t op; /* 0=DILATE, 1=ERODE, 2=OPEN_CLOSE, 3=SHELL_CAVITY */
} BrepX64MinkBoundsCert;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64MinkBoundsCert) == 112,
                        "BrepX64MinkBoundsCert must be 112 bytes");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkBoundsCert, lo_a) == 0, "lo_a");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkBoundsCert, hi_a) == 24, "hi_a");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkBoundsCert, lo_b) == 48, "lo_b");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkBoundsCert, hi_b) == 72, "hi_b");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkBoundsCert, r) == 96, "r");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MinkBoundsCert, op) == 104, "op");

uint64_t leanqbe_brep_mink_check_offset_plane(const BrepX64MinkOffsetCert *c);
uint64_t leanqbe_brep_mink_check_cyl_edge(const BrepX64MinkOffsetCert *c);
uint64_t leanqbe_brep_mink_check_sphere_corner(const BrepX64MinkOffsetCert *c);
uint64_t leanqbe_brep_check_minkowski_offset(const BrepX64MinkOffsetCert *certs, uint64_t n_certs);
uint64_t leanqbe_brep_mink_check_bounds_monotone(const BrepX64MinkBoundsCert *b);

/* ============================================================================
 * 2. NativeBRepProfilesCert (9 exported pure-GPR fns; BREP_OK=1, CERT_FAIL=6)
 * ============================================================================ */
#define BREP_PROF_CERT_OK   1ULL
#define BREP_PROF_CERT_FAIL 6ULL

typedef struct {
    int64_t cx;
    int64_t cy;
    int64_t sx;
    int64_t sy;
    int64_t ex;
    int64_t ey;
    int64_t ccw;
    int64_t pad;
} BrepX64Arc2DCert;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64Arc2DCert) == 64, "BrepX64Arc2DCert must be 64 bytes");

typedef struct {
    int64_t r;
    int64_t z;
} BrepX64RevolveProfilePt;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64RevolveProfilePt) == 16,
                        "BrepX64RevolveProfilePt must be 16 bytes");

typedef struct {
    int64_t c[9]; /* u=(c[0..2]), v=(c[3..5]), w=(c[6..8]) */
} BrepX64Basis3I64;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64Basis3I64) == 72, "BrepX64Basis3I64 must be 72 bytes");

typedef struct {
    int64_t          nx;
    int64_t          ny;
    int64_t          nz;
    int64_t          loop_reversed;
    BrepX64Basis3I64 in_basis;
    BrepX64Basis3I64 raw_basis;
    BrepX64Basis3I64 out_basis;
    int64_t          pad;
} BrepX64MirrorFrameCert;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64MirrorFrameCert) == 256,
                        "BrepX64MirrorFrameCert must be 256 bytes");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MirrorFrameCert, in_basis) == 32, "in_basis");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MirrorFrameCert, raw_basis) == 104, "raw_basis");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64MirrorFrameCert, out_basis) == 176, "out_basis");

typedef struct {
    uint32_t creator_feature;
    uint32_t face_a;
    uint32_t face_b;
    uint32_t edge_rank;
    uint32_t orient_bit;
    uint32_t entity_kind; /* 1 = EDGE */
    uint32_t edge_idx;    /* transient shell index (ignored by key cmp) */
    uint32_t kept;        /* 0 = dropped, 1 = kept */
} BrepX64EdgeLineageEntry;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64EdgeLineageEntry) == 32,
                        "BrepX64EdgeLineageEntry must be 32 bytes");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64EdgeLineageEntry, entity_kind) == 20, "entity_kind");
BREP_CERT_STATIC_ASSERT(offsetof(BrepX64EdgeLineageEntry, kept) == 28, "kept");

uint64_t leanqbe_brep_prof_basis3_bounded(const BrepX64Basis3I64 *b);
int64_t  leanqbe_brep_prof_basis3_det(const BrepX64Basis3I64 *b);
uint64_t leanqbe_brep_prof_basis3_householder_ok(const BrepX64MirrorFrameCert *m);
uint64_t leanqbe_brep_prof_basis3_restore_ok(const BrepX64Basis3I64 *raw,
                                             const BrepX64Basis3I64 *out);
uint64_t leanqbe_brep_prof_check_arc2d_exact(const BrepX64Arc2DCert *arc);
uint64_t leanqbe_brep_prof_check_revolve_bounds(const BrepX64RevolveProfilePt *pts,
                                                uint64_t n_pts, int64_t sweep_flag);
uint64_t leanqbe_brep_prof_check_mirror_det_flip(const BrepX64MirrorFrameCert *m);
uint64_t leanqbe_brep_toponame_edge_key_cmp(const BrepX64EdgeLineageEntry *a,
                                            const BrepX64EdgeLineageEntry *b);
uint64_t leanqbe_brep_toponame_check_edge_lineage(const BrepX64EdgeLineageEntry *edges,
                                                  uint64_t n_edges,
                                                  uint64_t expected_feature);

/* ============================================================================
 * 3. NativeBRepBezierCert (5 exported pure-GPR fns)
 * ============================================================================ */
#define BREP_BEZIER_FAIL                      0ULL
#define BREP_BEZIER_OK                        1ULL

#define BREP_LATHE_INVALID                    0ULL
#define BREP_LATHE_REGULAR                    1ULL
#define BREP_LATHE_PINCH_DETECTED             2ULL

#define BREP_HELIX_FAIL_CLOSED_TRANSCENDENTAL 0ULL
#define BREP_HELIX_ALGEBRAIC_ADMISSIBLE       1ULL

typedef struct {
    int64_t wx;
    int64_t wy;
    int64_t wz;
    int64_t w; /* strictly positive homogeneous weight */
} BrepX64RatCtrlPt;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64RatCtrlPt) == 32, "BrepX64RatCtrlPt must be 32 bytes");

typedef struct {
    int64_t xmin;
    int64_t xmax;
    int64_t ymin;
    int64_t ymax;
    int64_t zmin;
    int64_t zmax;
    int64_t scale_den;
    int64_t pad;
} BrepX64BezierBox3;

BREP_CERT_STATIC_ASSERT(sizeof(BrepX64BezierBox3) == 64, "BrepX64BezierBox3 must be 64 bytes");

uint64_t leanqbe_brep_bezier_check_ctrl_net_box(const BrepX64RatCtrlPt *pts,
                                                uint64_t n_pts,
                                                const BrepX64BezierBox3 *box);
uint64_t leanqbe_brep_bezier_check_de_casteljau_mid(const BrepX64RatCtrlPt *c4,
                                                    const BrepX64RatCtrlPt *mid_pt);
uint64_t leanqbe_brep_bezier_check_c1_join(const BrepX64RatCtrlPt *seg_a,
                                           const BrepX64RatCtrlPt *seg_b);
uint64_t leanqbe_brep_lathe_check_pinch_guard(const BrepX64RatCtrlPt *profile,
                                              uint64_t n_pts);
uint64_t leanqbe_brep_helix_check_rational_guard(int64_t sweep_nz, int64_t pitch_nz,
                                                 int64_t radius_pos, int64_t const_pitch);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_SUPERPOWERS_CERTS_PROTO_H */
