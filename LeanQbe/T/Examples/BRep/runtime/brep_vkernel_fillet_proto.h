/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 12 exported kernel-verified
 * SysV x86-64 Stage V5b Exact Analytic Rolling-Ball Fillet & Spherical-Corner
 * Rounding Producer functions emitted by `scripts/EmitVKernelFilletAsm.lean`
 * (from `NativeBRepVKernelFillet.brepVkFilletReal`, `<= std3`, `0 sorry`,
 * `0` relocations):
 *   1.  leanqbe_brep_vkfillet_check_plane
 *   2.  leanqbe_brep_vkfillet_check_box
 *   3.  leanqbe_brep_vkfillet_plane_plane_cyl
 *   4.  leanqbe_brep_vkfillet_plane_cyl_torus
 *   5.  leanqbe_brep_vkfillet_3plane_sphere
 *   6.  leanqbe_brep_vkfillet_check_cyl_g1_cert
 *   7.  leanqbe_brep_vkfillet_check_torus_g1_cert
 *   8.  leanqbe_brep_vkfillet_check_sphere_g1_cert
 *   9.  leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign
 *  10.  leanqbe_brep_vkfillet_check_shell_watertight
 *  11.  leanqbe_brep_vkfillet_produce_rounded_box
 *  12.  leanqbe_brep_vkfillet_produce_filleted_box
 *
 * Linkage policy:
 *   - `-DBREP_LINK_VERIFIED_X64_VKERNEL_FILLET`: strong externs (hard-requires
 *     `verified_brep_vkernel_fillet_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_vkernel_fillet_x64.o` automatically dispatches live on x86-64
 *     silicon while callers that haven't linked it still link cleanly.
 */
#ifndef LEANQBE_BREP_VKERNEL_FILLET_PROTO_H
#define LEANQBE_BREP_VKERNEL_FILLET_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKFILLET_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKFILLET_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Status return codes matching `BRep/Src/Header.lean` (total fail-closed C0 ABI) */
#define BREP_VKFILLET_OK              1ULL
#define BREP_VKFILLET_ERR_CAPACITY    5ULL
#define BREP_VKFILLET_ERR_CERT_FAIL   6ULL

/* Exact bounds & tags matching `BRep/Src/VKernelFillet.lean` (byte-for-byte ABI lock!) */
#define BREP_VKFILLET_COORD_BOUND     65536ULL
#define BREP_VKFILLET_COORD_BOUND_I   65536LL
#define BREP_VKFILLET_COORD_SPAN      131072ULL
#define BREP_VKFILLET_EXT_BOUND       131072ULL
#define BREP_VKFILLET_EXT_SPAN        262144ULL
#define BREP_VKFILLET_NORM_BOUND      128ULL
#define BREP_VKFILLET_NORM_BOUND_I    128LL
#define BREP_VKFILLET_NORM_SPAN       256ULL
#define BREP_VKFILLET_PLANE_D_BOUND   16777216ULL
#define BREP_VKFILLET_PLANE_D_SPAN    33554432ULL
#define BREP_VKFILLET_MAX_HES         4096ULL

#define BREP_VKFILLET_SURF_PLANE      1ULL
#define BREP_VKFILLET_SURF_CYLINDER   2ULL
#define BREP_VKFILLET_SURF_SPHERE     4ULL
#define BREP_VKFILLET_SURF_TORUS      5ULL

#define BREP_VKFILLET_HE_LINE         0ULL
#define BREP_VKFILLET_HE_ARC          1ULL

#define BREP_VKFILLET_MODE_ROUNDED    0ULL
#define BREP_VKFILLET_MODE_FILLET1    1ULL
#define BREP_VKFILLET_MODE_FILLET4TOP 2ULL

#define BREP_VKFILLET_SDF_ERR         2LL

/* 64-byte LP64 ABI-locked oriented plane n . x = d with exact integer norm ||n|| = norm_s. */
typedef struct {
    int64_t  nx;     /* offset 0  */
    int64_t  ny;     /* offset 8  */
    int64_t  nz;     /* offset 16 */
    int64_t  norm_s; /* offset 24 */
    int64_t  d;      /* offset 32 */
    uint64_t pad0;   /* offset 40 */
    uint64_t pad1;   /* offset 48 */
    uint64_t pad2;   /* offset 56 */
} BrepVkFilletPlane;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletPlane) == 64, "BrepVkFilletPlane == 64 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletPlane, nx) == 0, "BrepVkFilletPlane.nx");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletPlane, norm_s) == 24, "BrepVkFilletPlane.norm_s");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletPlane, d) == 32, "BrepVkFilletPlane.d");

/* 144-byte LP64 ABI-locked plane-plane cylindrical rolling-ball fillet descriptor + G1 cert. */
typedef struct {
    uint64_t surf_kind; /* offset 0   */
    int64_t  orient;    /* offset 8   */
    int64_t  radius;    /* offset 16  */
    int64_t  denom;     /* offset 24  */
    int64_t  c0x;       /* offset 32  */
    int64_t  c0y;       /* offset 40  */
    int64_t  c0z;       /* offset 48  */
    int64_t  ax;        /* offset 56  */
    int64_t  ay;        /* offset 64  */
    int64_t  az;        /* offset 72  */
    int64_t  t1x;       /* offset 80  */
    int64_t  t1y;       /* offset 88  */
    int64_t  t1z;       /* offset 96  */
    int64_t  t1_denom;  /* offset 104 */
    int64_t  t2x;       /* offset 112 */
    int64_t  t2y;       /* offset 120 */
    int64_t  t2z;       /* offset 128 */
    int64_t  t2_denom;  /* offset 136 */
} BrepVkFilletCylOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletCylOut) == 144, "BrepVkFilletCylOut == 144 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCylOut, c0x) == 32, "BrepVkFilletCylOut.c0x");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCylOut, t1x) == 80, "BrepVkFilletCylOut.t1x");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCylOut, t2_denom) == 136,
                            "BrepVkFilletCylOut.t2_denom");

/* 64-byte LP64 ABI-locked coaxial plane-cylinder toroidal fillet input block. */
typedef struct {
    int64_t z0;       /* offset 0  */
    int64_t plane_nz; /* offset 8  */
    int64_t cx;       /* offset 16 */
    int64_t cy;       /* offset 24 */
    int64_t r_cyl;    /* offset 32 */
    int64_t cyl_out;  /* offset 40 */
    int64_t radius;   /* offset 48 */
    int64_t convex;   /* offset 56 */
} BrepVkFilletTorusIn;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletTorusIn) == 64, "BrepVkFilletTorusIn == 64 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletTorusIn, r_cyl) == 32, "BrepVkFilletTorusIn.r_cyl");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletTorusIn, convex) == 56,
                            "BrepVkFilletTorusIn.convex");

/* 128-byte LP64 ABI-locked non-spindle toroidal fillet descriptor + dual-ring G1 cert. */
typedef struct {
    uint64_t surf_kind;   /* offset 0   */
    int64_t  orient;      /* offset 8   */
    int64_t  cx;          /* offset 16  */
    int64_t  cy;          /* offset 24  */
    int64_t  cz;          /* offset 32  */
    int64_t  r_maj;       /* offset 40  */
    int64_t  r_min;       /* offset 48  */
    int64_t  ring1_z;     /* offset 56  */
    int64_t  ring1_rho;   /* offset 64  */
    int64_t  ring2_z;     /* offset 72  */
    int64_t  ring2_rho;   /* offset 80  */
    int64_t  plane_nz;    /* offset 88  */
    int64_t  cyl_out;     /* offset 96  */
    uint64_t non_spindle; /* offset 104 */
    uint64_t pad0;        /* offset 112 */
    uint64_t pad1;        /* offset 120 */
} BrepVkFilletTorusOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletTorusOut) == 128, "BrepVkFilletTorusOut == 128 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletTorusOut, r_maj) == 40,
                            "BrepVkFilletTorusOut.r_maj");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletTorusOut, non_spindle) == 104,
                            "BrepVkFilletTorusOut.non_spindle");

/* 192-byte LP64 ABI-locked 3-plane corner spherical blend descriptor + triple-plane G1 cert. */
typedef struct {
    uint64_t surf_kind; /* offset 0   */
    int64_t  orient;    /* offset 8   */
    int64_t  radius;    /* offset 16  */
    int64_t  denom;     /* offset 24  */
    int64_t  cx;        /* offset 32  */
    int64_t  cy;        /* offset 40  */
    int64_t  cz;        /* offset 48  */
    int64_t  p1x;       /* offset 56  */
    int64_t  p1y;       /* offset 64  */
    int64_t  p1z;       /* offset 72  */
    int64_t  p1_denom;  /* offset 80  */
    int64_t  p2x;       /* offset 88  */
    int64_t  p2y;       /* offset 96  */
    int64_t  p2z;       /* offset 104 */
    int64_t  p2_denom;  /* offset 112 */
    int64_t  p3x;       /* offset 120 */
    int64_t  p3y;       /* offset 128 */
    int64_t  p3z;       /* offset 136 */
    int64_t  p3_denom;  /* offset 144 */
    int64_t  det_raw;   /* offset 152 */
    uint64_t pad0;      /* offset 160 */
    uint64_t pad1;      /* offset 168 */
    uint64_t pad2;      /* offset 176 */
    uint64_t pad3;      /* offset 184 */
} BrepVkFilletSphereOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletSphereOut) == 192,
                            "BrepVkFilletSphereOut == 192 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletSphereOut, cx) == 32,
                            "BrepVkFilletSphereOut.cx");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletSphereOut, det_raw) == 152,
                            "BrepVkFilletSphereOut.det_raw");

/* 64-byte LP64 ABI-locked axis-aligned box + fillet radius & production mode descriptor. */
typedef struct {
    int64_t  x0;   /* offset 0  */
    int64_t  x1;   /* offset 8  */
    int64_t  y0;   /* offset 16 */
    int64_t  y1;   /* offset 24 */
    int64_t  z0;   /* offset 32 */
    int64_t  z1;   /* offset 40 */
    int64_t  r;    /* offset 48 */
    uint64_t mode; /* offset 56 */
} BrepVkFilletBox;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletBox) == 64, "BrepVkFilletBox == 64 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletBox, r) == 48, "BrepVkFilletBox.r");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletBox, mode) == 56, "BrepVkFilletBox.mode");

/* 32-byte LP64 ABI-locked exact integer 3D vertex record. */
typedef struct {
    int64_t  x;   /* offset 0  */
    int64_t  y;   /* offset 8  */
    int64_t  z;   /* offset 16 */
    uint64_t pad; /* offset 24 */
} BrepVkFilletVert;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletVert) == 32, "BrepVkFilletVert == 32 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletVert, z) == 16, "BrepVkFilletVert.z");

/* 128-byte LP64 ABI-locked exact analytic surface record (PLANE/CYLINDER/SPHERE/TORUS). */
typedef struct {
    uint64_t kind;    /* offset 0   */
    int64_t  orient;  /* offset 8   */
    int64_t  ox;      /* offset 16  */
    int64_t  oy;      /* offset 24  */
    int64_t  oz;      /* offset 32  */
    int64_t  ax;      /* offset 40  */
    int64_t  ay;      /* offset 48  */
    int64_t  az;      /* offset 56  */
    int64_t  rx;      /* offset 64  */
    int64_t  ry;      /* offset 72  */
    int64_t  rz;      /* offset 80  */
    int64_t  r_maj;   /* offset 88  */
    int64_t  r_min;   /* offset 96  */
    int64_t  span_lo; /* offset 104 */
    int64_t  span_hi; /* offset 112 */
    uint64_t tag;     /* offset 120 */
} BrepVkFilletSurf;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletSurf) == 128, "BrepVkFilletSurf == 128 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletSurf, ox) == 16, "BrepVkFilletSurf.ox");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletSurf, r_maj) == 88, "BrepVkFilletSurf.r_maj");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletSurf, tag) == 120, "BrepVkFilletSurf.tag");

/* 32-byte LP64 ABI-locked face record referencing a surface and cyclic half-edge loop. */
typedef struct {
    uint64_t surf_id;  /* offset 0  */
    uint64_t first_he; /* offset 8  */
    uint64_t n_hes;    /* offset 16 */
    uint64_t tag;      /* offset 24 */
} BrepVkFilletFace;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletFace) == 32, "BrepVkFilletFace == 32 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletFace, first_he) == 8,
                            "BrepVkFilletFace.first_he");

/* 64-byte LP64 ABI-locked oriented half-edge record with exact twin/next/prev links. */
typedef struct {
    uint64_t v0;      /* offset 0  */
    uint64_t v1;      /* offset 8  */
    uint64_t twin;    /* offset 16 */
    uint64_t next;    /* offset 24 */
    uint64_t prev;    /* offset 32 */
    uint64_t face;    /* offset 40 */
    uint64_t flags;   /* offset 48 */
    uint64_t edge_id; /* offset 56 */
} BrepVkFilletHe;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletHe) == 64, "BrepVkFilletHe == 64 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletHe, twin) == 16, "BrepVkFilletHe.twin");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletHe, edge_id) == 56, "BrepVkFilletHe.edge_id");

/* 64-byte LP64 ABI-locked caller-owned flat output buffer descriptor (zero malloc). */
typedef struct {
    BrepVkFilletVert *verts;     /* offset 0  */
    uint64_t          verts_cap; /* offset 8  */
    BrepVkFilletSurf *surfs;     /* offset 16 */
    uint64_t          surfs_cap; /* offset 24 */
    BrepVkFilletFace *faces;     /* offset 32 */
    uint64_t          faces_cap; /* offset 40 */
    BrepVkFilletHe   *hes;       /* offset 48 */
    uint64_t          hes_cap;   /* offset 56 */
} BrepVkFilletShellBufs;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletShellBufs) == 64,
                            "BrepVkFilletShellBufs == 64 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletShellBufs, hes) == 48,
                            "BrepVkFilletShellBufs.hes");

/* 64-byte LP64 ABI-locked shell topology counts & Euler characteristic summary. */
typedef struct {
    uint64_t n_verts;   /* offset 0  */
    uint64_t n_surfs;   /* offset 8  */
    uint64_t n_faces;   /* offset 16 */
    uint64_t n_edges;   /* offset 24 */
    uint64_t n_hes;     /* offset 32 */
    int64_t  euler;     /* offset 40 */
    uint64_t n_cyls;    /* offset 48 */
    uint64_t n_spheres; /* offset 56 */
} BrepVkFilletCounts;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletCounts) == 64, "BrepVkFilletCounts == 64 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCounts, euler) == 40,
                            "BrepVkFilletCounts.euler");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCounts, n_spheres) == 56,
                            "BrepVkFilletCounts.n_spheres");

#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_FILLET)
#define BREP_VKFILLET_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKFILLET_WEAK_ATTR __attribute__((weak))
#endif

/*
 * Caller-Enforced Preconditions (required by verified separation-logic contracts
 * in `LeanQbe/T/Examples/BRep/Spec/VKernelFillet.lean`):
 *   1. Non-NULL pointers: every pointer argument and every backing array pointer
 *      inside `BrepVkFilletShellBufs` (`verts`, `surfs`, `faces`, `hes`) when its
 *      capacity is non-zero MUST be a valid non-NULL aligned pointer.
 *   2. Non-aliasing: mutable output structs/buffers (`out`, `cnt`, and
 *      `bufs->{verts,surfs,faces,hes}`) MUST be pairwise disjoint and disjoint
 *      from all read-only input structs (`p1..p3`, `inp`, `box`, `bufs`).
 *   3. Minimum buffer capacities (producers return `BREP_VKFILLET_ERR_CAPACITY = 5`
 *      fail-closed without writing if undersized; `check_shell_watertight` guards
 *      all 4 capacities before reading `faces`/`hes` and requires caller backing
 *      allocations of at least `faces_cap` faces and `hes_cap` half-edges):
 *        - `MODE_ROUNDED (0)`:    verts >= 24, surfs >= 26, faces >= 26, hes >= 96
 *        - `MODE_FILLET1 (1)`:    verts >= 10, surfs >= 7,  faces >= 7,  hes >= 30
 *        - `MODE_FILLET4TOP (2)`: verts >= 20, surfs >= 18, faces >= 18, hes >= 72
 *   4. `eval_rounded_box_sdf_sign` mode semantics: calls `check_box(box)` first
 *      (requiring `box->mode in {0, 1, 2}`, and `2*r < min(Lx, Ly, Lz)` when
 *      `mode != 0`), then evaluates the exact zero-sqrt SDF sign against the
 *      Minkowski-dilated rounded box `Box(b) (+) B_r^2` (`-1` inside, `0` on
 *      boundary, `+1` outside; `BREP_VKFILLET_SDF_ERR = 2` on invalid input).
 */
#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_FILLET) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern uint64_t leanqbe_brep_vkfillet_check_plane(
    const BrepVkFilletPlane *pl) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_check_box(
    const BrepVkFilletBox *box) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_plane_plane_cyl(
    const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
    int64_t r, int64_t convex,
    BrepVkFilletCylOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_plane_cyl_torus(
    const BrepVkFilletTorusIn *inp,
    BrepVkFilletTorusOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_3plane_sphere(
    const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
    const BrepVkFilletPlane *p3, int64_t r, int64_t convex,
    BrepVkFilletSphereOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_check_cyl_g1_cert(
    const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
    const BrepVkFilletCylOut *cyl) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_check_torus_g1_cert(
    const BrepVkFilletTorusIn *inp,
    const BrepVkFilletTorusOut *tor) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_check_sphere_g1_cert(
    const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
    const BrepVkFilletPlane *p3,
    const BrepVkFilletSphereOut *sph) BREP_VKFILLET_WEAK_ATTR;
extern int64_t leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(
    const BrepVkFilletBox *box,
    int64_t px, int64_t py, int64_t pz) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_check_shell_watertight(
    const BrepVkFilletShellBufs *bufs,
    const BrepVkFilletCounts *cnt) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_produce_rounded_box(
    const BrepVkFilletBox *box,
    const BrepVkFilletShellBufs *bufs,
    BrepVkFilletCounts *cnt) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_produce_filleted_box(
    const BrepVkFilletBox *box,
    const BrepVkFilletShellBufs *bufs,
    BrepVkFilletCounts *cnt) BREP_VKFILLET_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_FILLET_PROTO_H */
