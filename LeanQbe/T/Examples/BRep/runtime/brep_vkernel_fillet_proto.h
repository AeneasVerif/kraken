/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 17 exported kernel-verified
 * SysV x86-64 Stage V5b Exact Analytic Rolling-Ball Fillet, General Curved Chamfer,
 * Countersink, & Spherical-Corner Rounding Producer functions emitted by
 * `scripts/EmitVKernelFilletAsm.lean` (from `NativeBRepVKernelFillet.brepVkFilletReal`,
 * `<= std3`, `0 sorry`, `0` relocations):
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
 *  13.  leanqbe_brep_vkfillet_chamfer_dihedral_plane
 *  14.  leanqbe_brep_vkfillet_chamfer_cyl_countersink
 *  15.  leanqbe_brep_vkfillet_blend_dihedral_cyl
 *  16.  leanqbe_brep_vkfillet_blend_plane_cyl_torus
 *  17.  leanqbe_brep_vkfillet_blend_corner_sphere_general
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
#define BREP_VKFILLET_ERR_DEGENERATE  3ULL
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
#define BREP_VKFILLET_SURF_CONE       3ULL
#define BREP_VKFILLET_SURF_SPHERE     4ULL
#define BREP_VKFILLET_SURF_TORUS      5ULL

#define BREP_VKFILLET_V2_COORD_BOUND   16384ULL
#define BREP_VKFILLET_V2_COORD_BOUND_I 16384LL
#define BREP_VKFILLET_V2_COORD_SPAN    32768ULL
#define BREP_VKFILLET_V2_DIST_MAX      1024LL
#define BREP_VKFILLET_V2_Q_MAX         16LL
#define BREP_VKFILLET_V2_RMAJ_MAX      32768LL
#define BREP_VKFILLET_V2_U32_LIMIT     4294967296ULL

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

/* ============================================================================
 * Track B V2 LP64 ABI-Locked Structs (Exports 13..17)
 * ============================================================================ */

/* 80-byte exact right-handed orthonormal 3D frame (U.U=V.V=W.W=s^2, det=s^3). */
typedef struct {
    uint64_t frame_scale; /* offset 0:  s in [1, 128] */
    int64_t  ux;          /* offset 8  */
    int64_t  uy;          /* offset 16 */
    int64_t  uz;          /* offset 24 */
    int64_t  vx;          /* offset 32 */
    int64_t  vy;          /* offset 40 */
    int64_t  vz;          /* offset 48 */
    int64_t  wx;          /* offset 56 */
    int64_t  wy;          /* offset 64 */
    int64_t  wz;          /* offset 72 */
} BrepVkFilletFrame;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletFrame) == 80, "BrepVkFilletFrame == 80 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletFrame, wx) == 56, "BrepVkFilletFrame.wx");

/* 128-byte input for Export 13: general dihedral planar edge chamfer. */
typedef struct {
    int64_t p0x;    /* offset 0   */
    int64_t p0y;    /* offset 8   */
    int64_t p0z;    /* offset 16  */
    int64_t n1x;    /* offset 24  */
    int64_t n1y;    /* offset 32  */
    int64_t n1z;    /* offset 40  */
    int64_t s1;     /* offset 48  */
    int64_t n2x;    /* offset 56  */
    int64_t n2y;    /* offset 64  */
    int64_t n2z;    /* offset 72  */
    int64_t s2;     /* offset 80  */
    int64_t norm_q; /* offset 88  */
    int64_t d1_num; /* offset 96  */
    int64_t d2_num; /* offset 104 */
    int64_t den;    /* offset 112 */
    int64_t convex; /* offset 120 */
} BrepVkFilletDihedralChamferIn;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletDihedralChamferIn) == 128,
                            "BrepVkFilletDihedralChamferIn == 128 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletDihedralChamferIn, d1_num) == 96,
                            "BrepVkFilletDihedralChamferIn.d1_num");

/* 192-byte output for Export 13: exact bevel plane + trim lines + positive clearance. */
typedef struct {
    uint64_t surf_kind;     /* offset 0   */
    int64_t  orient;        /* offset 8   */
    int64_t  ax;            /* offset 16  */
    int64_t  ay;            /* offset 24  */
    int64_t  az;            /* offset 32  */
    int64_t  cross_sq;      /* offset 40  */
    int64_t  nbx;           /* offset 48  */
    int64_t  nby;           /* offset 56  */
    int64_t  nbz;           /* offset 64  */
    int64_t  d_bevel_num;   /* offset 72  */
    int64_t  d_bevel_den;   /* offset 80  */
    int64_t  clearance_num; /* offset 88  */
    int64_t  q1x;           /* offset 96  */
    int64_t  q1y;           /* offset 104 */
    int64_t  q1z;           /* offset 112 */
    int64_t  q2x;           /* offset 120 */
    int64_t  q2y;           /* offset 128 */
    int64_t  q2z;           /* offset 136 */
    int64_t  q_den;         /* offset 144 */
    int64_t  cpx;           /* offset 152 */
    int64_t  cpy;           /* offset 160 */
    int64_t  cpz;           /* offset 168 */
    int64_t  cp_den;        /* offset 176 */
    uint64_t cert_ok;       /* offset 184 */
} BrepVkFilletDihedralChamferOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletDihedralChamferOut) == 192,
                            "BrepVkFilletDihedralChamferOut == 192 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletDihedralChamferOut, q1x) == 96,
                            "BrepVkFilletDihedralChamferOut.q1x");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletDihedralChamferOut, cert_ok) == 184,
                            "BrepVkFilletDihedralChamferOut.cert_ok");

/* 112-byte input for Export 14: circular-hole & outer-boss conical countersink. */
typedef struct {
    int64_t  ccx;     /* offset 0   */
    int64_t  ccy;     /* offset 8   */
    int64_t  ccz;     /* offset 16  */
    int64_t  r_cyl;   /* offset 24  */
    int64_t  cyl_out; /* offset 32: +1 outer boss, -1 inner hole */
    int64_t  cpx;     /* offset 40  */
    int64_t  cpy;     /* offset 48  */
    int64_t  cpz;     /* offset 56  */
    int64_t  wpx;     /* offset 64  */
    int64_t  wpy;     /* offset 72  */
    int64_t  wpz;     /* offset 80  */
    int64_t  d_ax;    /* offset 88  */
    int64_t  d_rad;   /* offset 96  */
    uint64_t surf_id; /* offset 104 */
} BrepVkFilletCountersinkIn;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletCountersinkIn) == 112,
                            "BrepVkFilletCountersinkIn == 112 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCountersinkIn, d_ax) == 88,
                            "BrepVkFilletCountersinkIn.d_ax");

/* 240-byte output for Export 14: exact CONICAL_SURFACE countersink descriptor. */
typedef struct {
    uint64_t surf_kind;   /* offset 0:   BREP_VKFILLET_SURF_CONE (3) */
    uint64_t surf_id;     /* offset 8    */
    uint64_t frame_scale; /* offset 16   */
    int64_t  ux;          /* offset 24   */
    int64_t  uy;          /* offset 32   */
    int64_t  uz;          /* offset 40   */
    int64_t  vx;          /* offset 48   */
    int64_t  vy;          /* offset 56   */
    int64_t  vz;          /* offset 64   */
    int64_t  wx;          /* offset 72   */
    int64_t  wy;          /* offset 80   */
    int64_t  wz;          /* offset 88   */
    int64_t  r1;          /* offset 96:  d_rad */
    int64_t  r2;          /* offset 104: d_ax  */
    int64_t  apex_x_num;  /* offset 112  */
    int64_t  apex_y_num;  /* offset 120  */
    int64_t  apex_z_num;  /* offset 128  */
    int64_t  apex_den;    /* offset 136  */
    int64_t  o0_x_num;    /* offset 144  */
    int64_t  o0_y_num;    /* offset 152  */
    int64_t  o0_z_num;    /* offset 160  */
    int64_t  o0_den;      /* offset 168  */
    int64_t  r_plane;     /* offset 176  */
    int64_t  r_cyl;       /* offset 184  */
    int64_t  z_lo_num;    /* offset 192  */
    int64_t  z_hi_num;    /* offset 200  */
    int64_t  z_den;       /* offset 208  */
    int64_t  plane_sgn;   /* offset 216  */
    int64_t  cyl_out;     /* offset 224  */
    uint64_t cert_ok;     /* offset 232  */
} BrepVkFilletCountersinkOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletCountersinkOut) == 240,
                            "BrepVkFilletCountersinkOut == 240 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCountersinkOut, apex_x_num) == 112,
                            "BrepVkFilletCountersinkOut.apex_x_num");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCountersinkOut, cert_ok) == 232,
                            "BrepVkFilletCountersinkOut.cert_ok");

/* 112-byte input for Export 15: general dihedral cylindrical rolling-ball fillet. */
typedef struct {
    int64_t p0x;    /* offset 0   */
    int64_t p0y;    /* offset 8   */
    int64_t p0z;    /* offset 16  */
    int64_t n1x;    /* offset 24  */
    int64_t n1y;    /* offset 32  */
    int64_t n1z;    /* offset 40  */
    int64_t s1;     /* offset 48  */
    int64_t n2x;    /* offset 56  */
    int64_t n2y;    /* offset 64  */
    int64_t n2z;    /* offset 72  */
    int64_t s2;     /* offset 80  */
    int64_t norm_q; /* offset 88  */
    int64_t radius; /* offset 96  */
    int64_t convex; /* offset 104 */
} BrepVkFilletDihedralCylIn;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletDihedralCylIn) == 112,
                            "BrepVkFilletDihedralCylIn == 112 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletDihedralCylIn, radius) == 96,
                            "BrepVkFilletDihedralCylIn.radius");

/* 192-byte output for Export 15: general dihedral cylindrical fillet + G1 cert. */
typedef struct {
    uint64_t surf_kind; /* offset 0   */
    int64_t  orient;    /* offset 8   */
    int64_t  radius;    /* offset 16  */
    int64_t  norm_q;    /* offset 24  */
    int64_t  r_sq;      /* offset 32  */
    int64_t  denom;     /* offset 40  */
    int64_t  c0x;       /* offset 48  */
    int64_t  c0y;       /* offset 56  */
    int64_t  c0z;       /* offset 64  */
    int64_t  ax;        /* offset 72  */
    int64_t  ay;        /* offset 80  */
    int64_t  az;        /* offset 88  */
    int64_t  l1x;       /* offset 96  */
    int64_t  l1y;       /* offset 104 */
    int64_t  l1z;       /* offset 112 */
    int64_t  l1_denom;  /* offset 120 */
    int64_t  l2x;       /* offset 128 */
    int64_t  l2y;       /* offset 136 */
    int64_t  l2z;       /* offset 144 */
    int64_t  l2_denom;  /* offset 152 */
    int64_t  g1_dot1;   /* offset 160 */
    int64_t  g1_dot2;   /* offset 168 */
    uint64_t cert_ok;   /* offset 176 */
    uint64_t pad0;      /* offset 184 */
} BrepVkFilletDihedralCylOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletDihedralCylOut) == 192,
                            "BrepVkFilletDihedralCylOut == 192 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletDihedralCylOut, l1x) == 96,
                            "BrepVkFilletDihedralCylOut.l1x");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletDihedralCylOut, cert_ok) == 176,
                            "BrepVkFilletDihedralCylOut.cert_ok");

/* 112-byte input for Export 16: arbitrary-frame plane-cylinder toroidal fillet. */
typedef struct {
    int64_t  ccx;     /* offset 0   */
    int64_t  ccy;     /* offset 8   */
    int64_t  ccz;     /* offset 16  */
    int64_t  r_cyl;   /* offset 24  */
    int64_t  cyl_out; /* offset 32  */
    int64_t  cpx;     /* offset 40  */
    int64_t  cpy;     /* offset 48  */
    int64_t  cpz;     /* offset 56  */
    int64_t  wpx;     /* offset 64  */
    int64_t  wpy;     /* offset 72  */
    int64_t  wpz;     /* offset 80  */
    int64_t  radius;  /* offset 88  */
    int64_t  convex;  /* offset 96  */
    uint64_t pad0;    /* offset 104 */
} BrepVkFilletPlaneCylTorusIn;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletPlaneCylTorusIn) == 112,
                            "BrepVkFilletPlaneCylTorusIn == 112 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletPlaneCylTorusIn, radius) == 88,
                            "BrepVkFilletPlaneCylTorusIn.radius");

/* 224-byte output for Export 16: arbitrary-frame non-spindle toroidal fillet + G1 cert. */
typedef struct {
    uint64_t surf_kind;   /* offset 0   */
    int64_t  orient;      /* offset 8   */
    uint64_t frame_scale; /* offset 16  */
    int64_t  ux;          /* offset 24  */
    int64_t  uy;          /* offset 32  */
    int64_t  uz;          /* offset 40  */
    int64_t  vx;          /* offset 48  */
    int64_t  vy;          /* offset 56  */
    int64_t  vz;          /* offset 64  */
    int64_t  wx;          /* offset 72  */
    int64_t  wy;          /* offset 80  */
    int64_t  wz;          /* offset 88  */
    int64_t  ctor_x_num;  /* offset 96  */
    int64_t  ctor_y_num;  /* offset 104 */
    int64_t  ctor_z_num;  /* offset 112 */
    int64_t  ctor_den;    /* offset 120 */
    int64_t  o0_x_num;    /* offset 128 */
    int64_t  o0_y_num;    /* offset 136 */
    int64_t  o0_z_num;    /* offset 144 */
    int64_t  r_maj;       /* offset 152 */
    int64_t  r_min;       /* offset 160 */
    int64_t  r_cyl;       /* offset 168 */
    int64_t  axial_off;   /* offset 176 */
    int64_t  plane_sgn;   /* offset 184 */
    int64_t  cyl_out;     /* offset 192 */
    uint64_t non_spindle; /* offset 200 */
    uint64_t cert_ok;     /* offset 208 */
    uint64_t pad0;        /* offset 216 */
} BrepVkFilletPlaneCylTorusOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletPlaneCylTorusOut) == 224,
                            "BrepVkFilletPlaneCylTorusOut == 224 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletPlaneCylTorusOut, r_maj) == 152,
                            "BrepVkFilletPlaneCylTorusOut.r_maj");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletPlaneCylTorusOut, cert_ok) == 208,
                            "BrepVkFilletPlaneCylTorusOut.cert_ok");

/* 144-byte input for Export 17: general 3-plane corner spherical blend. */
typedef struct {
    int64_t p0x;    /* offset 0   */
    int64_t p0y;    /* offset 8   */
    int64_t p0z;    /* offset 16  */
    int64_t n1x;    /* offset 24  */
    int64_t n1y;    /* offset 32  */
    int64_t n1z;    /* offset 40  */
    int64_t s1;     /* offset 48  */
    int64_t n2x;    /* offset 56  */
    int64_t n2y;    /* offset 64  */
    int64_t n2z;    /* offset 72  */
    int64_t s2;     /* offset 80  */
    int64_t n3x;    /* offset 88  */
    int64_t n3y;    /* offset 96  */
    int64_t n3z;    /* offset 104 */
    int64_t s3;     /* offset 112 */
    int64_t norm_q; /* offset 120 */
    int64_t radius; /* offset 128 */
    int64_t convex; /* offset 136 */
} BrepVkFilletCornerSphereIn;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletCornerSphereIn) == 144,
                            "BrepVkFilletCornerSphereIn == 144 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCornerSphereIn, radius) == 128,
                            "BrepVkFilletCornerSphereIn.radius");

/* 192-byte output for Export 17: general 3-plane corner spherical blend + G1 cert. */
typedef struct {
    uint64_t surf_kind; /* offset 0   */
    int64_t  orient;    /* offset 8   */
    int64_t  radius;    /* offset 16  */
    int64_t  norm_q;    /* offset 24  */
    int64_t  r_sq;      /* offset 32  */
    int64_t  denom;     /* offset 40  */
    int64_t  cx;        /* offset 48  */
    int64_t  cy;        /* offset 56  */
    int64_t  cz;        /* offset 64  */
    int64_t  p1x;       /* offset 72  */
    int64_t  p1y;       /* offset 80  */
    int64_t  p1z;       /* offset 88  */
    int64_t  p1_denom;  /* offset 96  */
    int64_t  p2x;       /* offset 104 */
    int64_t  p2y;       /* offset 112 */
    int64_t  p2z;       /* offset 120 */
    int64_t  p2_denom;  /* offset 128 */
    int64_t  p3x;       /* offset 136 */
    int64_t  p3y;       /* offset 144 */
    int64_t  p3z;       /* offset 152 */
    int64_t  p3_denom;  /* offset 160 */
    int64_t  det_raw;   /* offset 168 */
    uint64_t cert_ok;   /* offset 176 */
    uint64_t pad0;      /* offset 184 */
} BrepVkFilletCornerSphereOut;

BREP_VKFILLET_STATIC_ASSERT(sizeof(BrepVkFilletCornerSphereOut) == 192,
                            "BrepVkFilletCornerSphereOut == 192 B");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCornerSphereOut, p1x) == 72,
                            "BrepVkFilletCornerSphereOut.p1x");
BREP_VKFILLET_STATIC_ASSERT(offsetof(BrepVkFilletCornerSphereOut, cert_ok) == 176,
                            "BrepVkFilletCornerSphereOut.cert_ok");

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

/*
 * Track B V2 Exports (13..17) — Per-Function Caller Contracts:
 *   All 5 functions require non-NULL aligned pointers, mutable `out` strictly
 *   disjoint from all read-only inputs (`fr`, `inp`), and return:
 *     - `BREP_VKFILLET_OK (1)` on valid input (writing exact certified output),
 *     - `BREP_VKFILLET_ERR_DEGENERATE (3)` fail-closed WITHOUT modifying `out`
 *       on degenerate geometry, non-perpendicular axes, spindle/out-of-bounds
 *       radii, invalid orthonormal frame, or out-of-range coordinates.
 *   13. `chamfer_dihedral_plane(inp, out)`:
 *       |p0| <= 16384, |n1|,|n2| <= 128, s1,s2 in [1,128], norm_q in [1,16],
 *       ||n_i||^2 = norm_q * s_i^2, d1_num,d2_num,den in [1,1024], convex in {-1,+1},
 *       ||n1 x n2||^2 > 0.
 *   14. `chamfer_cyl_countersink(fr, inp, out)`:
 *       Valid right-handed orthonormal `fr` (s in [1,128]), |C_c|,|C_p| <= 16384,
 *       W_p = +/-W, r_cyl,d_ax,d_rad in [1,16384], cyl_out in {-1,+1}, surf_id < 2^32,
 *       r_plane = r_cyl - cyl_out * d_rad in [1, 16384].
 *   15. `blend_dihedral_cyl(inp, out)`:
 *       |p0| <= 16384, ||n_i||^2 = norm_q * s_i^2 (norm_q in [1,16]), radius in [1,16384],
 *       convex in {-1,+1}, ||n1 x n2||^2 > 0.
 *   16. `blend_plane_cyl_torus(fr, inp, out)`:
 *       Valid orthonormal `fr`, |C_c|,|C_p| <= 16384, W_p = +/-W, r_cyl,radius in [1,16384],
 *       cyl_out,convex in {-1,+1}, strictly non-spindle r_maj = r_cyl - convex*cyl_out*r
 *       satisfying r < r_maj <= 32768.
 *   17. `blend_corner_sphere_general(inp, out)`:
 *       |p0| <= 16384, ||n_i||^2 = norm_q * s_i^2 (i=1..3, norm_q in [1,16]),
 *       radius in [1,16384], convex in {-1,+1}, det(n1,n2,n3) != 0.
 */
extern uint64_t leanqbe_brep_vkfillet_chamfer_dihedral_plane(
    const BrepVkFilletDihedralChamferIn *inp,
    BrepVkFilletDihedralChamferOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_chamfer_cyl_countersink(
    const BrepVkFilletFrame *fr,
    const BrepVkFilletCountersinkIn *inp,
    BrepVkFilletCountersinkOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_blend_dihedral_cyl(
    const BrepVkFilletDihedralCylIn *inp,
    BrepVkFilletDihedralCylOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_blend_plane_cyl_torus(
    const BrepVkFilletFrame *fr,
    const BrepVkFilletPlaneCylTorusIn *inp,
    BrepVkFilletPlaneCylTorusOut *out) BREP_VKFILLET_WEAK_ATTR;
extern uint64_t leanqbe_brep_vkfillet_blend_corner_sphere_general(
    const BrepVkFilletCornerSphereIn *inp,
    BrepVkFilletCornerSphereOut *out) BREP_VKFILLET_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_VKERNEL_FILLET_PROTO_H */
