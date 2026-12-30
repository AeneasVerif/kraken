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
# Stage V5b Pure-GPR Exact Analytic Constant-Radius Rolling-Ball Fillet &
  Spherical-Corner Rounding Producer (`BRep/Src/VKernelFillet.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero rodata, zero stack allocas, `<= 6` GPR args/fn
Extended C0 kernel (`24` functions: `12` public API exports + `12` internal sequential helpers):
1. `brep_vkfillet_check_plane`: validates Pythagorean/unit-normal plane (`|n|,s <= 128`,
   `|d|<=2^24`).
2. `brep_vkfillet_check_box`: validates box, positive radius `r <= 2^16`, mode (`0..2`), and
   `2*r < min(Lx, Ly, Lz)` for filleted modes.
3. `brep_vkfillet_plane_plane_cyl`: exact rolling-ball cylindrical fillet spine + `G^1` contact
   lines.
4. `brep_vkfillet_plane_cyl_torus`: exact coaxial plane–cylinder non-spindle toroidal fillet.
5. `brep_vkfillet_3plane_sphere`: exact 3-plane Cramer spherical corner blend + 3 `G^1` contacts.
6. `brep_vkfillet_check_cyl_g1_cert`: independent exact `G^1` + incidence checker for cylinder
   fillet.
7. `brep_vkfillet_check_torus_g1_cert`: independent exact `G^1` + non-spindle checker for torus
   fillet.
8. `brep_vkfillet_check_sphere_g1_cert`: independent exact `G^1` + Cramer checker for sphere blend.
9. `brep_vkfillet_eval_rounded_box_sdf_sign`: exact zero-`sqrt` SDF sign against `Box(b) ⊕ B_r^2`.
10. `brep_vkfillet_check_shell_watertight`: closed 2-manifold twin/`next`/`prev`/Euler `χ = 2`.
11–14, 16–19. Sequential flat-buffer emitters (`write_he`, `emit_rbox_*`, `emit_fbox1_shell`,
    `emit_fbox4_*`).
15. `brep_vkfillet_produce_rounded_box`: complete watertight 26-face `Box(b) ⊕ B_r^2` producer.
20. `brep_vkfillet_produce_filleted_box`: watertight 7-face single-edge & 18-face 4-top-edge +
    4-corner-sphere filleted box producer.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelFillet

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkernel_fillet_types.h" "
#ifndef LEANQBE_BREP_VKERNEL_FILLET_TYPES_H
#define LEANQBE_BREP_VKERNEL_FILLET_TYPES_H

#include \"brep_types.h\"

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

#define BREP_VKFILLET_V2_COORD_BOUND  16384ULL
#define BREP_VKFILLET_V2_COORD_BOUND_I 16384LL
#define BREP_VKFILLET_V2_COORD_SPAN   32768ULL
#define BREP_VKFILLET_V2_DIST_MAX     1024LL
#define BREP_VKFILLET_V2_Q_MAX        16LL
#define BREP_VKFILLET_V2_RMAJ_MAX     32768LL
#define BREP_VKFILLET_V2_U32_LIMIT    4294967296ULL

#define BREP_VKFILLET_HE_LINE         0ULL
#define BREP_VKFILLET_HE_ARC          1ULL

#define BREP_VKFILLET_MODE_ROUNDED    0ULL
#define BREP_VKFILLET_MODE_FILLET1    1ULL
#define BREP_VKFILLET_MODE_FILLET4TOP 2ULL

#define BREP_VKFILLET_SDF_ERR         2LL

typedef struct {
  i64 nx;     /* offset 0  */
  i64 ny;     /* offset 8  */
  i64 nz;     /* offset 16 */
  i64 norm_s; /* offset 24 */
  i64 d;      /* offset 32 */
  u64 pad0;   /* offset 40 */
  u64 pad1;   /* offset 48 */
  u64 pad2;   /* offset 56 */
} BrepVkFilletPlane;
_Static_assert(sizeof(BrepVkFilletPlane) == 64, \"BrepVkFilletPlane must be 64 bytes\");
_Static_assert(offsetof(BrepVkFilletPlane, nx) == 0, \"BrepVkFilletPlane.nx\");
_Static_assert(offsetof(BrepVkFilletPlane, norm_s) == 24, \"BrepVkFilletPlane.norm_s\");
_Static_assert(offsetof(BrepVkFilletPlane, d) == 32, \"BrepVkFilletPlane.d\");

typedef struct {
  u64 surf_kind; /* offset 0   */
  i64 orient;    /* offset 8   */
  i64 radius;    /* offset 16  */
  i64 denom;     /* offset 24  */
  i64 c0x;       /* offset 32  */
  i64 c0y;       /* offset 40  */
  i64 c0z;       /* offset 48  */
  i64 ax;        /* offset 56  */
  i64 ay;        /* offset 64  */
  i64 az;        /* offset 72  */
  i64 t1x;       /* offset 80  */
  i64 t1y;       /* offset 88  */
  i64 t1z;       /* offset 96  */
  i64 t1_denom;  /* offset 104 */
  i64 t2x;       /* offset 112 */
  i64 t2y;       /* offset 120 */
  i64 t2z;       /* offset 128 */
  i64 t2_denom;  /* offset 136 */
} BrepVkFilletCylOut;
_Static_assert(sizeof(BrepVkFilletCylOut) == 144, \"BrepVkFilletCylOut must be 144 bytes\");
_Static_assert(offsetof(BrepVkFilletCylOut, c0x) == 32, \"BrepVkFilletCylOut.c0x\");
_Static_assert(offsetof(BrepVkFilletCylOut, t1x) == 80, \"BrepVkFilletCylOut.t1x\");
_Static_assert(offsetof(BrepVkFilletCylOut, t2_denom) == 136, \"BrepVkFilletCylOut.t2_denom\");

typedef struct {
  i64 z0;       /* offset 0  */
  i64 plane_nz; /* offset 8  */
  i64 cx;       /* offset 16 */
  i64 cy;       /* offset 24 */
  i64 r_cyl;    /* offset 32 */
  i64 cyl_out;  /* offset 40 */
  i64 radius;   /* offset 48 */
  i64 convex;   /* offset 56 */
} BrepVkFilletTorusIn;
_Static_assert(sizeof(BrepVkFilletTorusIn) == 64, \"BrepVkFilletTorusIn must be 64 bytes\");
_Static_assert(offsetof(BrepVkFilletTorusIn, r_cyl) == 32, \"BrepVkFilletTorusIn.r_cyl\");
_Static_assert(offsetof(BrepVkFilletTorusIn, convex) == 56, \"BrepVkFilletTorusIn.convex\");

typedef struct {
  u64 surf_kind;   /* offset 0   */
  i64 orient;      /* offset 8   */
  i64 cx;          /* offset 16  */
  i64 cy;          /* offset 24  */
  i64 cz;          /* offset 32  */
  i64 r_maj;       /* offset 40  */
  i64 r_min;       /* offset 48  */
  i64 ring1_z;     /* offset 56  */
  i64 ring1_rho;   /* offset 64  */
  i64 ring2_z;     /* offset 72  */
  i64 ring2_rho;   /* offset 80  */
  i64 plane_nz;    /* offset 88  */
  i64 cyl_out;     /* offset 96  */
  u64 non_spindle; /* offset 104 */
  u64 pad0;        /* offset 112 */
  u64 pad1;        /* offset 120 */
} BrepVkFilletTorusOut;
_Static_assert(sizeof(BrepVkFilletTorusOut) == 128, \"BrepVkFilletTorusOut must be 128 bytes\");
_Static_assert(offsetof(BrepVkFilletTorusOut, r_maj) == 40, \"BrepVkFilletTorusOut.r_maj\");
_Static_assert(offsetof(BrepVkFilletTorusOut, non_spindle) == 104, \"BrepVkFilletTorusOut.ns\");

typedef struct {
  u64 surf_kind; /* offset 0   */
  i64 orient;    /* offset 8   */
  i64 radius;    /* offset 16  */
  i64 denom;     /* offset 24  */
  i64 cx;        /* offset 32  */
  i64 cy;        /* offset 40  */
  i64 cz;        /* offset 48  */
  i64 p1x;       /* offset 56  */
  i64 p1y;       /* offset 64  */
  i64 p1z;       /* offset 72  */
  i64 p1_denom;  /* offset 80  */
  i64 p2x;       /* offset 88  */
  i64 p2y;       /* offset 96  */
  i64 p2z;       /* offset 104 */
  i64 p2_denom;  /* offset 112 */
  i64 p3x;       /* offset 120 */
  i64 p3y;       /* offset 128 */
  i64 p3z;       /* offset 136 */
  i64 p3_denom;  /* offset 144 */
  i64 det_raw;   /* offset 152 */
  u64 pad0;      /* offset 160 */
  u64 pad1;      /* offset 168 */
  u64 pad2;      /* offset 176 */
  u64 pad3;      /* offset 184 */
} BrepVkFilletSphereOut;
_Static_assert(sizeof(BrepVkFilletSphereOut) == 192, \"BrepVkFilletSphereOut must be 192 bytes\");
_Static_assert(offsetof(BrepVkFilletSphereOut, cx) == 32, \"BrepVkFilletSphereOut.cx\");
_Static_assert(offsetof(BrepVkFilletSphereOut, det_raw) == 152, \"BrepVkFilletSphereOut.det_raw\");

typedef struct {
  i64 x0;   /* offset 0  */
  i64 x1;   /* offset 8  */
  i64 y0;   /* offset 16 */
  i64 y1;   /* offset 24 */
  i64 z0;   /* offset 32 */
  i64 z1;   /* offset 40 */
  i64 r;    /* offset 48 */
  u64 mode; /* offset 56 */
} BrepVkFilletBox;
_Static_assert(sizeof(BrepVkFilletBox) == 64, \"BrepVkFilletBox must be 64 bytes\");
_Static_assert(offsetof(BrepVkFilletBox, r) == 48, \"BrepVkFilletBox.r\");
_Static_assert(offsetof(BrepVkFilletBox, mode) == 56, \"BrepVkFilletBox.mode\");

typedef struct {
  i64 x;   /* offset 0  */
  i64 y;   /* offset 8  */
  i64 z;   /* offset 16 */
  u64 pad; /* offset 24 */
} BrepVkFilletVert;
_Static_assert(sizeof(BrepVkFilletVert) == 32, \"BrepVkFilletVert must be 32 bytes\");
_Static_assert(offsetof(BrepVkFilletVert, z) == 16, \"BrepVkFilletVert.z\");

typedef struct {
  u64 kind;    /* offset 0   */
  i64 orient;  /* offset 8   */
  i64 ox;      /* offset 16  */
  i64 oy;      /* offset 24  */
  i64 oz;      /* offset 32  */
  i64 ax;      /* offset 40  */
  i64 ay;      /* offset 48  */
  i64 az;      /* offset 56  */
  i64 rx;      /* offset 64  */
  i64 ry;      /* offset 72  */
  i64 rz;      /* offset 80  */
  i64 r_maj;   /* offset 88  */
  i64 r_min;   /* offset 96  */
  i64 span_lo; /* offset 104 */
  i64 span_hi; /* offset 112 */
  u64 tag;     /* offset 120 */
} BrepVkFilletSurf;
_Static_assert(sizeof(BrepVkFilletSurf) == 128, \"BrepVkFilletSurf must be 128 bytes\");
_Static_assert(offsetof(BrepVkFilletSurf, ox) == 16, \"BrepVkFilletSurf.ox\");
_Static_assert(offsetof(BrepVkFilletSurf, r_maj) == 88, \"BrepVkFilletSurf.r_maj\");
_Static_assert(offsetof(BrepVkFilletSurf, tag) == 120, \"BrepVkFilletSurf.tag\");

typedef struct {
  u64 surf_id;  /* offset 0  */
  u64 first_he; /* offset 8  */
  u64 n_hes;    /* offset 16 */
  u64 tag;      /* offset 24 */
} BrepVkFilletFace;
_Static_assert(sizeof(BrepVkFilletFace) == 32, \"BrepVkFilletFace must be 32 bytes\");
_Static_assert(offsetof(BrepVkFilletFace, first_he) == 8, \"BrepVkFilletFace.first_he\");

typedef struct {
  u64 v0;      /* offset 0  */
  u64 v1;      /* offset 8  */
  u64 twin;    /* offset 16 */
  u64 next;    /* offset 24 */
  u64 prev;    /* offset 32 */
  u64 face;    /* offset 40 */
  u64 flags;   /* offset 48 */
  u64 edge_id; /* offset 56 */
} BrepVkFilletHe;
_Static_assert(sizeof(BrepVkFilletHe) == 64, \"BrepVkFilletHe must be 64 bytes\");
_Static_assert(offsetof(BrepVkFilletHe, twin) == 16, \"BrepVkFilletHe.twin\");
_Static_assert(offsetof(BrepVkFilletHe, edge_id) == 56, \"BrepVkFilletHe.edge_id\");

typedef struct {
  BrepVkFilletVert *verts;     /* offset 0  */
  u64               verts_cap; /* offset 8  */
  BrepVkFilletSurf *surfs;     /* offset 16 */
  u64               surfs_cap; /* offset 24 */
  BrepVkFilletFace *faces;     /* offset 32 */
  u64               faces_cap; /* offset 40 */
  BrepVkFilletHe   *hes;       /* offset 48 */
  u64               hes_cap;   /* offset 56 */
} BrepVkFilletShellBufs;
_Static_assert(sizeof(BrepVkFilletShellBufs) == 64, \"BrepVkFilletShellBufs must be 64 bytes\");
_Static_assert(offsetof(BrepVkFilletShellBufs, hes) == 48, \"BrepVkFilletShellBufs.hes\");

typedef struct {
  u64 n_verts;   /* offset 0  */
  u64 n_surfs;   /* offset 8  */
  u64 n_faces;   /* offset 16 */
  u64 n_edges;   /* offset 24 */
  u64 n_hes;     /* offset 32 */
  i64 euler;     /* offset 40 */
  u64 n_cyls;    /* offset 48 */
  u64 n_spheres; /* offset 56 */
} BrepVkFilletCounts;
_Static_assert(sizeof(BrepVkFilletCounts) == 64, \"BrepVkFilletCounts must be 64 bytes\");
_Static_assert(offsetof(BrepVkFilletCounts, euler) == 40, \"BrepVkFilletCounts.euler\");
_Static_assert(offsetof(BrepVkFilletCounts, n_spheres) == 56, \"BrepVkFilletCounts.n_spheres\");

/* V2 Exact Orthonormal Frame (80 B): U.U=V.V=W.W=s^2, mutually orthogonal, det=s^3. */
typedef struct {
  u64 frame_scale; /* offset 0: s in [1, 128] */
  i64 ux;          /* offset 8  */
  i64 uy;          /* offset 16 */
  i64 uz;          /* offset 24 */
  i64 vx;          /* offset 32 */
  i64 vy;          /* offset 40 */
  i64 vz;          /* offset 48 */
  i64 wx;          /* offset 56 */
  i64 wy;          /* offset 64 */
  i64 wz;          /* offset 72 */
} BrepVkFilletFrame;
_Static_assert(sizeof(BrepVkFilletFrame) == 80, \"BrepVkFilletFrame must be 80 bytes\");
_Static_assert(offsetof(BrepVkFilletFrame, wx) == 56, \"BrepVkFilletFrame.wx\");

/* V2 Export 13 In (128 B): General Dihedral Planar Edge Chamfer input. */
typedef struct {
  i64 p0x;    /* offset 0   */
  i64 p0y;    /* offset 8   */
  i64 p0z;    /* offset 16  */
  i64 n1x;    /* offset 24  */
  i64 n1y;    /* offset 32  */
  i64 n1z;    /* offset 40  */
  i64 s1;     /* offset 48  */
  i64 n2x;    /* offset 56  */
  i64 n2y;    /* offset 64  */
  i64 n2z;    /* offset 72  */
  i64 s2;     /* offset 80  */
  i64 norm_q; /* offset 88  */
  i64 d1_num; /* offset 96  */
  i64 d2_num; /* offset 104 */
  i64 den;    /* offset 112 */
  i64 convex; /* offset 120 */
} BrepVkFilletDihedralChamferIn;
_Static_assert(sizeof(BrepVkFilletDihedralChamferIn) == 128, \"DihedralChamferIn 128B\");
_Static_assert(offsetof(BrepVkFilletDihedralChamferIn, d1_num) == 96, \"DihedralChamferIn.d1\");

/* V2 Export 13 Out (192 B): General Dihedral Planar Edge Chamfer output + trim lines. */
typedef struct {
  u64 surf_kind;     /* offset 0   */
  i64 orient;        /* offset 8   */
  i64 ax;            /* offset 16  */
  i64 ay;            /* offset 24  */
  i64 az;            /* offset 32  */
  i64 cross_sq;      /* offset 40  */
  i64 nbx;           /* offset 48  */
  i64 nby;           /* offset 56  */
  i64 nbz;           /* offset 64  */
  i64 d_bevel_num;   /* offset 72  */
  i64 d_bevel_den;   /* offset 80  */
  i64 clearance_num; /* offset 88  */
  i64 q1x;           /* offset 96  */
  i64 q1y;           /* offset 104 */
  i64 q1z;           /* offset 112 */
  i64 q2x;           /* offset 120 */
  i64 q2y;           /* offset 128 */
  i64 q2z;           /* offset 136 */
  i64 q_den;         /* offset 144 */
  i64 cpx;           /* offset 152 */
  i64 cpy;           /* offset 160 */
  i64 cpz;           /* offset 168 */
  i64 cp_den;        /* offset 176 */
  u64 cert_ok;       /* offset 184 */
} BrepVkFilletDihedralChamferOut;
_Static_assert(sizeof(BrepVkFilletDihedralChamferOut) == 192, \"DihedralChamferOut 192B\");
_Static_assert(offsetof(BrepVkFilletDihedralChamferOut, q1x) == 96, \"DihedralChamferOut.q1x\");
_Static_assert(offsetof(BrepVkFilletDihedralChamferOut, cert_ok) == 184, \"DihedralChamferOut.ok\");

/* V2 Export 14 In (112 B): Circular-Hole & Boss Conical Countersink input. */
typedef struct {
  i64 ccx;     /* offset 0   */
  i64 ccy;     /* offset 8   */
  i64 ccz;     /* offset 16  */
  i64 r_cyl;   /* offset 24  */
  i64 cyl_out; /* offset 32: +1 outer boss, -1 inner hole */
  i64 cpx;     /* offset 40  */
  i64 cpy;     /* offset 48  */
  i64 cpz;     /* offset 56  */
  i64 wpx;     /* offset 64  */
  i64 wpy;     /* offset 72  */
  i64 wpz;     /* offset 80  */
  i64 d_ax;    /* offset 88  */
  i64 d_rad;   /* offset 96  */
  u64 surf_id; /* offset 104 */
} BrepVkFilletCountersinkIn;
_Static_assert(sizeof(BrepVkFilletCountersinkIn) == 112, \"CountersinkIn 112B\");
_Static_assert(offsetof(BrepVkFilletCountersinkIn, d_ax) == 88, \"CountersinkIn.d_ax\");

/* V2 Export 14 Out (240 B): Conical Countersink BrepVkabSurf-compatible output. */
typedef struct {
  u64 surf_kind;   /* offset 0:   BREP_VKFILLET_SURF_CONE (3) */
  u64 surf_id;     /* offset 8    */
  u64 frame_scale; /* offset 16   */
  i64 ux;          /* offset 24   */
  i64 uy;          /* offset 32   */
  i64 uz;          /* offset 40   */
  i64 vx;          /* offset 48   */
  i64 vy;          /* offset 56   */
  i64 vz;          /* offset 64   */
  i64 wx;          /* offset 72   */
  i64 wy;          /* offset 80   */
  i64 wz;          /* offset 88   */
  i64 r1;          /* offset 96:  d_rad */
  i64 r2;          /* offset 104: d_ax  */
  i64 apex_x_num;  /* offset 112  */
  i64 apex_y_num;  /* offset 120  */
  i64 apex_z_num;  /* offset 128  */
  i64 apex_den;    /* offset 136  */
  i64 o0_x_num;    /* offset 144  */
  i64 o0_y_num;    /* offset 152  */
  i64 o0_z_num;    /* offset 160  */
  i64 o0_den;      /* offset 168  */
  i64 r_plane;     /* offset 176  */
  i64 r_cyl;       /* offset 184  */
  i64 z_lo_num;    /* offset 192  */
  i64 z_hi_num;    /* offset 200  */
  i64 z_den;       /* offset 208  */
  i64 plane_sgn;   /* offset 216  */
  i64 cyl_out;     /* offset 224  */
  u64 cert_ok;     /* offset 232  */
} BrepVkFilletCountersinkOut;
_Static_assert(sizeof(BrepVkFilletCountersinkOut) == 240, \"CountersinkOut 240B\");
_Static_assert(offsetof(BrepVkFilletCountersinkOut, apex_x_num) == 112, \"CountersinkOut.apex\");
_Static_assert(offsetof(BrepVkFilletCountersinkOut, cert_ok) == 232, \"CountersinkOut.cert_ok\");

/* V2 Export 15 In (112 B): General Dihedral Cylindrical Rolling-Ball Fillet input. */
typedef struct {
  i64 p0x;    /* offset 0   */
  i64 p0y;    /* offset 8   */
  i64 p0z;    /* offset 16  */
  i64 n1x;    /* offset 24  */
  i64 n1y;    /* offset 32  */
  i64 n1z;    /* offset 40  */
  i64 s1;     /* offset 48  */
  i64 n2x;    /* offset 56  */
  i64 n2y;    /* offset 64  */
  i64 n2z;    /* offset 72  */
  i64 s2;     /* offset 80  */
  i64 norm_q; /* offset 88  */
  i64 radius; /* offset 96  */
  i64 convex; /* offset 104 */
} BrepVkFilletDihedralCylIn;
_Static_assert(sizeof(BrepVkFilletDihedralCylIn) == 112, \"DihedralCylIn 112B\");
_Static_assert(offsetof(BrepVkFilletDihedralCylIn, radius) == 96, \"DihedralCylIn.radius\");

/* V2 Export 15 Out (192 B): General Dihedral Cylindrical Fillet output + G1 cert. */
typedef struct {
  u64 surf_kind; /* offset 0   */
  i64 orient;    /* offset 8   */
  i64 radius;    /* offset 16  */
  i64 norm_q;    /* offset 24  */
  i64 r_sq;      /* offset 32  */
  i64 denom;     /* offset 40  */
  i64 c0x;       /* offset 48  */
  i64 c0y;       /* offset 56  */
  i64 c0z;       /* offset 64  */
  i64 ax;        /* offset 72  */
  i64 ay;        /* offset 80  */
  i64 az;        /* offset 88  */
  i64 l1x;       /* offset 96  */
  i64 l1y;       /* offset 104 */
  i64 l1z;       /* offset 112 */
  i64 l1_denom;  /* offset 120 */
  i64 l2x;       /* offset 128 */
  i64 l2y;       /* offset 136 */
  i64 l2z;       /* offset 144 */
  i64 l2_denom;  /* offset 152 */
  i64 g1_dot1;   /* offset 160 */
  i64 g1_dot2;   /* offset 168 */
  u64 cert_ok;   /* offset 176 */
  u64 pad0;      /* offset 184 */
} BrepVkFilletDihedralCylOut;
_Static_assert(sizeof(BrepVkFilletDihedralCylOut) == 192, \"DihedralCylOut 192B\");
_Static_assert(offsetof(BrepVkFilletDihedralCylOut, l1x) == 96, \"DihedralCylOut.l1x\");
_Static_assert(offsetof(BrepVkFilletDihedralCylOut, cert_ok) == 176, \"DihedralCylOut.cert_ok\");

/* V2 Export 16 In (112 B): General Frame Plane-Cylinder Toroidal Rolling-Ball Fillet input. */
typedef struct {
  i64 ccx;     /* offset 0   */
  i64 ccy;     /* offset 8   */
  i64 ccz;     /* offset 16  */
  i64 r_cyl;   /* offset 24  */
  i64 cyl_out; /* offset 32  */
  i64 cpx;     /* offset 40  */
  i64 cpy;     /* offset 48  */
  i64 cpz;     /* offset 56  */
  i64 wpx;     /* offset 64  */
  i64 wpy;     /* offset 72  */
  i64 wpz;     /* offset 80  */
  i64 radius;  /* offset 88  */
  i64 convex;  /* offset 96  */
  u64 pad0;    /* offset 104 */
} BrepVkFilletPlaneCylTorusIn;
_Static_assert(sizeof(BrepVkFilletPlaneCylTorusIn) == 112, \"PlaneCylTorusIn 112B\");
_Static_assert(offsetof(BrepVkFilletPlaneCylTorusIn, radius) == 88, \"PlaneCylTorusIn.radius\");

/* V2 Export 16 Out (224 B): General Frame Plane-Cylinder Toroidal Fillet output + G1 cert. */
typedef struct {
  u64 surf_kind;   /* offset 0   */
  i64 orient;      /* offset 8   */
  u64 frame_scale; /* offset 16  */
  i64 ux;          /* offset 24  */
  i64 uy;          /* offset 32  */
  i64 uz;          /* offset 40  */
  i64 vx;          /* offset 48  */
  i64 vy;          /* offset 56  */
  i64 vz;          /* offset 64  */
  i64 wx;          /* offset 72  */
  i64 wy;          /* offset 80  */
  i64 wz;          /* offset 88  */
  i64 ctor_x_num;  /* offset 96  */
  i64 ctor_y_num;  /* offset 104 */
  i64 ctor_z_num;  /* offset 112 */
  i64 ctor_den;    /* offset 120 */
  i64 o0_x_num;    /* offset 128 */
  i64 o0_y_num;    /* offset 136 */
  i64 o0_z_num;    /* offset 144 */
  i64 r_maj;       /* offset 152 */
  i64 r_min;       /* offset 160 */
  i64 r_cyl;       /* offset 168 */
  i64 axial_off;   /* offset 176 */
  i64 plane_sgn;   /* offset 184 */
  i64 cyl_out;     /* offset 192 */
  u64 non_spindle; /* offset 200 */
  u64 cert_ok;     /* offset 208 */
  u64 pad0;        /* offset 216 */
} BrepVkFilletPlaneCylTorusOut;
_Static_assert(sizeof(BrepVkFilletPlaneCylTorusOut) == 224, \"PlaneCylTorusOut 224B\");
_Static_assert(offsetof(BrepVkFilletPlaneCylTorusOut, r_maj) == 152, \"PlaneCylTorusOut.r_maj\");
_Static_assert(offsetof(BrepVkFilletPlaneCylTorusOut, cert_ok) == 208, \"PlaneCylTorusOut.ok\");

/* V2 Export 17 In (144 B): General 3-Plane Corner Spherical Blend input. */
typedef struct {
  i64 p0x;    /* offset 0   */
  i64 p0y;    /* offset 8   */
  i64 p0z;    /* offset 16  */
  i64 n1x;    /* offset 24  */
  i64 n1y;    /* offset 32  */
  i64 n1z;    /* offset 40  */
  i64 s1;     /* offset 48  */
  i64 n2x;    /* offset 56  */
  i64 n2y;    /* offset 64  */
  i64 n2z;    /* offset 72  */
  i64 s2;     /* offset 80  */
  i64 n3x;    /* offset 88  */
  i64 n3y;    /* offset 96  */
  i64 n3z;    /* offset 104 */
  i64 s3;     /* offset 112 */
  i64 norm_q; /* offset 120 */
  i64 radius; /* offset 128 */
  i64 convex; /* offset 136 */
} BrepVkFilletCornerSphereIn;
_Static_assert(sizeof(BrepVkFilletCornerSphereIn) == 144, \"CornerSphereIn 144B\");
_Static_assert(offsetof(BrepVkFilletCornerSphereIn, radius) == 128, \"CornerSphereIn.radius\");

/* V2 Export 17 Out (192 B): General 3-Plane Corner Spherical Blend output + G1 cert. */
typedef struct {
  u64 surf_kind; /* offset 0   */
  i64 orient;    /* offset 8   */
  i64 radius;    /* offset 16  */
  i64 norm_q;    /* offset 24  */
  i64 r_sq;      /* offset 32  */
  i64 denom;     /* offset 40  */
  i64 cx;        /* offset 48  */
  i64 cy;        /* offset 56  */
  i64 cz;        /* offset 64  */
  i64 p1x;       /* offset 72  */
  i64 p1y;       /* offset 80  */
  i64 p1z;       /* offset 88  */
  i64 p1_denom;  /* offset 96  */
  i64 p2x;       /* offset 104 */
  i64 p2y;       /* offset 112 */
  i64 p2z;       /* offset 120 */
  i64 p2_denom;  /* offset 128 */
  i64 p3x;       /* offset 136 */
  i64 p3y;       /* offset 144 */
  i64 p3z;       /* offset 152 */
  i64 p3_denom;  /* offset 160 */
  i64 det_raw;   /* offset 168 */
  u64 cert_ok;   /* offset 176 */
  u64 pad0;      /* offset 184 */
} BrepVkFilletCornerSphereOut;
_Static_assert(sizeof(BrepVkFilletCornerSphereOut) == 192, \"CornerSphereOut 192B\");
_Static_assert(offsetof(BrepVkFilletCornerSphereOut, p1x) == 72, \"CornerSphereOut.p1x\");
_Static_assert(offsetof(BrepVkFilletCornerSphereOut, cert_ok) == 176, \"CornerSphereOut.ok\");

#endif
"

brep_c0! brepVKernelFillet "
#include \"brep_vkernel_fillet_types.h\"

/* 1. Validate Pythagorean/unit-normal plane (|n|,norm_s <= 128, ||n||^2 == s^2, |d| <= 2^24). */
u64 brep_vkfillet_check_plane(const BrepVkFilletPlane *pl) {
  i64 nx = pl->nx;
  i64 ny = pl->ny;
  i64 nz = pl->nz;
  i64 ns = pl->norm_s;
  i64 d  = pl->d;
  if (((u64)nx + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ny + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)nz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (ns < 1LL || ns > BREP_VKFILLET_NORM_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (nx * nx + ny * ny + nz * nz != ns * ns) return BREP_ERR_CERT_FAIL;
  if (((u64)d + BREP_VKFILLET_PLANE_D_BOUND) > BREP_VKFILLET_PLANE_D_SPAN) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 2. Validate axis-aligned box, fillet radius, mode (0..2), and 2*r < min_dim on fillet modes. */
u64 brep_vkfillet_check_box(const BrepVkFilletBox *box) {
  i64 x0 = box->x0;
  i64 x1 = box->x1;
  i64 y0 = box->y0;
  i64 y1 = box->y1;
  i64 z0 = box->z0;
  i64 z1 = box->z1;
  i64 r  = box->r;
  u64 md = box->mode;
  if (((u64)x0 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)x1 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y0 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y1 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z0 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z1 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (x0 >= x1) return BREP_ERR_CERT_FAIL;
  if (y0 >= y1) return BREP_ERR_CERT_FAIL;
  if (z0 >= z1) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (md > BREP_VKFILLET_MODE_FILLET4TOP) return BREP_ERR_CERT_FAIL;
  if (md != BREP_VKFILLET_MODE_ROUNDED) {
    i64 r2 = r + r;
    if (r2 >= x1 - x0) return BREP_ERR_CERT_FAIL;
    if (r2 >= y1 - y0) return BREP_ERR_CERT_FAIL;
    if (r2 >= z1 - z0) return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 3. Exact plane-plane rolling-ball cylindrical fillet + G^1 tangency contact lines. */
u64 brep_vkfillet_plane_plane_cyl(const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
                                  i64 r, i64 convex, BrepVkFilletCylOut *out) {
  if (brep_vkfillet_check_plane(p1) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkfillet_check_plane(p2) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (convex != 1LL && convex != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  i64 n1x = p1->nx; i64 n1y = p1->ny; i64 n1z = p1->nz; i64 s1 = p1->norm_s; i64 d1 = p1->d;
  i64 n2x = p2->nx; i64 n2y = p2->ny; i64 n2z = p2->nz; i64 s2 = p2->norm_s; i64 d2 = p2->d;
  i64 ax = n1y * n2z - n1z * n2y;
  i64 ay = n1z * n2x - n1x * n2z;
  i64 az = n1x * n2y - n1y * n2x;
  i64 denom = ax * ax + ay * ay + az * az;
  if (denom <= 0LL) return BREP_ERR_CERT_FAIL;
  i64 e1 = d1 - convex * r * s1;
  i64 e2 = d2 - convex * r * s2;
  i64 ux = e1 * n2x - e2 * n1x;
  i64 uy = e1 * n2y - e2 * n1y;
  i64 uz = e1 * n2z - e2 * n1z;
  i64 c0x = uy * az - uz * ay;
  i64 c0y = uz * ax - ux * az;
  i64 c0z = ux * ay - uy * ax;
  i64 k1 = convex * r * denom;
  out->surf_kind = BREP_VKFILLET_SURF_CYLINDER;
  out->orient    = convex;
  out->radius    = r;
  out->denom     = denom;
  out->c0x       = c0x;
  out->c0y       = c0y;
  out->c0z       = c0z;
  out->ax        = ax;
  out->ay        = ay;
  out->az        = az;
  out->t1x       = s1 * c0x + k1 * n1x;
  out->t1y       = s1 * c0y + k1 * n1y;
  out->t1z       = s1 * c0z + k1 * n1z;
  out->t1_denom  = denom * s1;
  out->t2x       = s2 * c0x + k1 * n2x;
  out->t2y       = s2 * c0y + k1 * n2y;
  out->t2z       = s2 * c0z + k1 * n2z;
  out->t2_denom  = denom * s2;
  return BREP_OK;
}

/* 4. Exact coaxial plane-cylinder non-spindle toroidal fillet + G^1 contact rings. */
u64 brep_vkfillet_plane_cyl_torus(const BrepVkFilletTorusIn *inp, BrepVkFilletTorusOut *out) {
  i64 z0 = inp->z0;
  i64 pnz = inp->plane_nz;
  i64 cx = inp->cx;
  i64 cy = inp->cy;
  i64 rcyl = inp->r_cyl;
  i64 cout = inp->cyl_out;
  i64 r = inp->radius;
  i64 cvx = inp->convex;
  if (((u64)z0 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cx + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (rcyl < 1LL || rcyl > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (pnz != 1LL && pnz != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  if (cout != 1LL && cout != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  if (cvx != 1LL && cvx != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  i64 rmaj = rcyl - cvx * cout * r;
  if (rmaj <= r) return BREP_ERR_CERT_FAIL;
  i64 cz = z0 - cvx * pnz * r;
  out->surf_kind   = BREP_VKFILLET_SURF_TORUS;
  out->orient      = cvx;
  out->cx          = cx;
  out->cy          = cy;
  out->cz          = cz;
  out->r_maj       = rmaj;
  out->r_min       = r;
  out->ring1_z     = z0;
  out->ring1_rho   = rmaj;
  out->ring2_z     = cz;
  out->ring2_rho   = rcyl;
  out->plane_nz    = pnz;
  out->cyl_out     = cout;
  out->non_spindle = 1ULL;
  out->pad0        = 0ULL;
  out->pad1        = 0ULL;
  return BREP_OK;
}

/* 5. Exact 3-plane Cramer spherical corner blend + 3 G^1 tangency contact points. */
u64 brep_vkfillet_3plane_sphere(const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
                                const BrepVkFilletPlane *p3, i64 r, i64 convex,
                                BrepVkFilletSphereOut *out) {
  if (brep_vkfillet_check_plane(p1) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkfillet_check_plane(p2) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkfillet_check_plane(p3) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (convex != 1LL && convex != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  i64 n1x = p1->nx; i64 n1y = p1->ny; i64 n1z = p1->nz; i64 s1 = p1->norm_s; i64 d1 = p1->d;
  i64 n2x = p2->nx; i64 n2y = p2->ny; i64 n2z = p2->nz; i64 s2 = p2->norm_s; i64 d2 = p2->d;
  i64 n3x = p3->nx; i64 n3y = p3->ny; i64 n3z = p3->nz; i64 s3 = p3->norm_s; i64 d3 = p3->d;
  i64 w1x = n2y * n3z - n2z * n3y;
  i64 w1y = n2z * n3x - n2x * n3z;
  i64 w1z = n2x * n3y - n2y * n3x;
  i64 det = n1x * w1x + n1y * w1y + n1z * w1z;
  if (det == 0LL) return BREP_ERR_CERT_FAIL;
  i64 w2x = n3y * n1z - n3z * n1y;
  i64 w2y = n3z * n1x - n3x * n1z;
  i64 w2z = n3x * n1y - n3y * n1x;
  i64 w3x = n1y * n2z - n1z * n2y;
  i64 w3y = n1z * n2x - n1x * n2z;
  i64 w3z = n1x * n2y - n1y * n2x;
  i64 e1 = d1 - convex * r * s1;
  i64 e2 = d2 - convex * r * s2;
  i64 e3 = d3 - convex * r * s3;
  i64 rx = e1 * w1x + e2 * w2x + e3 * w3x;
  i64 ry = e1 * w1y + e2 * w2y + e3 * w3y;
  i64 rz = e1 * w1z + e2 * w2z + e3 * w3z;
  i64 denom = det;
  i64 cx = rx; i64 cy = ry; i64 cz = rz;
  if (det < 0LL) {
    denom = 0LL - det;
    cx = 0LL - rx;
    cy = 0LL - ry;
    cz = 0LL - rz;
  }
  i64 k = convex * r * denom;
  out->surf_kind = BREP_VKFILLET_SURF_SPHERE;
  out->orient    = convex;
  out->radius    = r;
  out->denom     = denom;
  out->cx        = cx;
  out->cy        = cy;
  out->cz        = cz;
  out->p1x       = s1 * cx + k * n1x;
  out->p1y       = s1 * cy + k * n1y;
  out->p1z       = s1 * cz + k * n1z;
  out->p1_denom  = denom * s1;
  out->p2x       = s2 * cx + k * n2x;
  out->p2y       = s2 * cy + k * n2y;
  out->p2z       = s2 * cz + k * n2z;
  out->p2_denom  = denom * s2;
  out->p3x       = s3 * cx + k * n3x;
  out->p3y       = s3 * cy + k * n3y;
  out->p3z       = s3 * cz + k * n3z;
  out->p3_denom  = denom * s3;
  out->det_raw   = det;
  out->pad0      = 0ULL;
  out->pad1      = 0ULL;
  out->pad2      = 0ULL;
  out->pad3      = 0ULL;
  return BREP_OK;
}

/* 6. Independent exact G^1 + incidence certificate checker for BrepVkFilletCylOut. */
u64 brep_vkfillet_check_cyl_g1_cert(const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
                                    const BrepVkFilletCylOut *cyl) {
  if (brep_vkfillet_check_plane(p1) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkfillet_check_plane(p2) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (cyl->surf_kind != BREP_VKFILLET_SURF_CYLINDER) return BREP_ERR_CERT_FAIL;
  i64 cvx = cyl->orient;
  i64 r = cyl->radius;
  if (cvx != 1LL && cvx != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  i64 n1x = p1->nx; i64 n1y = p1->ny; i64 n1z = p1->nz; i64 s1 = p1->norm_s; i64 d1 = p1->d;
  i64 n2x = p2->nx; i64 n2y = p2->ny; i64 n2z = p2->nz; i64 s2 = p2->norm_s; i64 d2 = p2->d;
  i64 ax = n1y * n2z - n1z * n2y;
  i64 ay = n1z * n2x - n1x * n2z;
  i64 az = n1x * n2y - n1y * n2x;
  i64 denom = ax * ax + ay * ay + az * az;
  if (denom <= 0LL) return BREP_ERR_CERT_FAIL;
  if (cyl->denom != denom) return BREP_ERR_CERT_FAIL;
  if (cyl->ax != ax) return BREP_ERR_CERT_FAIL;
  if (cyl->ay != ay) return BREP_ERR_CERT_FAIL;
  if (cyl->az != az) return BREP_ERR_CERT_FAIL;
  i64 e1 = d1 - cvx * r * s1;
  i64 e2 = d2 - cvx * r * s2;
  i64 ux = e1 * n2x - e2 * n1x;
  i64 uy = e1 * n2y - e2 * n1y;
  i64 uz = e1 * n2z - e2 * n1z;
  i64 c0x = uy * az - uz * ay;
  i64 c0y = uz * ax - ux * az;
  i64 c0z = ux * ay - uy * ax;
  if (cyl->c0x != c0x) return BREP_ERR_CERT_FAIL;
  if (cyl->c0y != c0y) return BREP_ERR_CERT_FAIL;
  if (cyl->c0z != c0z) return BREP_ERR_CERT_FAIL;
  i64 k1 = cvx * r * denom;
  if (cyl->t1x != s1 * c0x + k1 * n1x) return BREP_ERR_CERT_FAIL;
  if (cyl->t1y != s1 * c0y + k1 * n1y) return BREP_ERR_CERT_FAIL;
  if (cyl->t1z != s1 * c0z + k1 * n1z) return BREP_ERR_CERT_FAIL;
  if (cyl->t1_denom != denom * s1) return BREP_ERR_CERT_FAIL;
  if (cyl->t2x != s2 * c0x + k1 * n2x) return BREP_ERR_CERT_FAIL;
  if (cyl->t2y != s2 * c0y + k1 * n2y) return BREP_ERR_CERT_FAIL;
  if (cyl->t2z != s2 * c0z + k1 * n2z) return BREP_ERR_CERT_FAIL;
  if (cyl->t2_denom != denom * s2) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 7. Independent exact G^1 + non-spindle certificate checker for BrepVkFilletTorusOut. */
u64 brep_vkfillet_check_torus_g1_cert(const BrepVkFilletTorusIn *inp,
                                      const BrepVkFilletTorusOut *tor) {
  i64 z0 = inp->z0; i64 pnz = inp->plane_nz;
  i64 cx = inp->cx; i64 cy = inp->cy;
  i64 rcyl = inp->r_cyl; i64 cout = inp->cyl_out;
  i64 r = inp->radius; i64 cvx = inp->convex;
  if (((u64)z0 + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cx + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + BREP_VKFILLET_COORD_BOUND) > BREP_VKFILLET_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (rcyl < 1LL || rcyl > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (pnz != 1LL && pnz != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  if (cout != 1LL && cout != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  if (cvx != 1LL && cvx != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  i64 rmaj = rcyl - cvx * cout * r;
  if (rmaj <= r) return BREP_ERR_CERT_FAIL;
  i64 cz = z0 - cvx * pnz * r;
  if (tor->surf_kind != BREP_VKFILLET_SURF_TORUS) return BREP_ERR_CERT_FAIL;
  if (tor->orient != cvx) return BREP_ERR_CERT_FAIL;
  if (tor->cx != cx) return BREP_ERR_CERT_FAIL;
  if (tor->cy != cy) return BREP_ERR_CERT_FAIL;
  if (tor->cz != cz) return BREP_ERR_CERT_FAIL;
  if (tor->r_maj != rmaj) return BREP_ERR_CERT_FAIL;
  if (tor->r_min != r) return BREP_ERR_CERT_FAIL;
  if (tor->ring1_z != z0) return BREP_ERR_CERT_FAIL;
  if (tor->ring1_rho != rmaj) return BREP_ERR_CERT_FAIL;
  if (tor->ring2_z != cz) return BREP_ERR_CERT_FAIL;
  if (tor->ring2_rho != rcyl) return BREP_ERR_CERT_FAIL;
  if (tor->plane_nz != pnz) return BREP_ERR_CERT_FAIL;
  if (tor->cyl_out != cout) return BREP_ERR_CERT_FAIL;
  if (tor->non_spindle != 1ULL) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 8. Independent exact G^1 + Cramer certificate checker for BrepVkFilletSphereOut. */
u64 brep_vkfillet_check_sphere_g1_cert(const BrepVkFilletPlane *p1, const BrepVkFilletPlane *p2,
                                       const BrepVkFilletPlane *p3,
                                       const BrepVkFilletSphereOut *sph) {
  if (brep_vkfillet_check_plane(p1) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkfillet_check_plane(p2) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkfillet_check_plane(p3) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (sph->surf_kind != BREP_VKFILLET_SURF_SPHERE) return BREP_ERR_CERT_FAIL;
  i64 cvx = sph->orient;
  i64 r = sph->radius;
  if (cvx != 1LL && cvx != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
  if (r < 1LL || r > BREP_VKFILLET_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  i64 n1x = p1->nx; i64 n1y = p1->ny; i64 n1z = p1->nz; i64 s1 = p1->norm_s; i64 d1 = p1->d;
  i64 n2x = p2->nx; i64 n2y = p2->ny; i64 n2z = p2->nz; i64 s2 = p2->norm_s; i64 d2 = p2->d;
  i64 n3x = p3->nx; i64 n3y = p3->ny; i64 n3z = p3->nz; i64 s3 = p3->norm_s; i64 d3 = p3->d;
  i64 w1x = n2y * n3z - n2z * n3y;
  i64 w1y = n2z * n3x - n2x * n3z;
  i64 w1z = n2x * n3y - n2y * n3x;
  i64 det = n1x * w1x + n1y * w1y + n1z * w1z;
  if (det == 0LL) return BREP_ERR_CERT_FAIL;
  i64 w2x = n3y * n1z - n3z * n1y;
  i64 w2y = n3z * n1x - n3x * n1z;
  i64 w2z = n3x * n1y - n3y * n1x;
  i64 w3x = n1y * n2z - n1z * n2y;
  i64 w3y = n1z * n2x - n1x * n2z;
  i64 w3z = n1x * n2y - n1y * n2x;
  i64 e1 = d1 - cvx * r * s1;
  i64 e2 = d2 - cvx * r * s2;
  i64 e3 = d3 - cvx * r * s3;
  i64 rx = e1 * w1x + e2 * w2x + e3 * w3x;
  i64 ry = e1 * w1y + e2 * w2y + e3 * w3y;
  i64 rz = e1 * w1z + e2 * w2z + e3 * w3z;
  i64 denom = det;
  i64 cx = rx; i64 cy = ry; i64 cz = rz;
  if (det < 0LL) {
    denom = 0LL - det;
    cx = 0LL - rx;
    cy = 0LL - ry;
    cz = 0LL - rz;
  }
  if (sph->denom != denom) return BREP_ERR_CERT_FAIL;
  if (sph->det_raw != det) return BREP_ERR_CERT_FAIL;
  if (sph->cx != cx) return BREP_ERR_CERT_FAIL;
  if (sph->cy != cy) return BREP_ERR_CERT_FAIL;
  if (sph->cz != cz) return BREP_ERR_CERT_FAIL;
  i64 k = cvx * r * denom;
  if (sph->p1x != s1 * cx + k * n1x) return BREP_ERR_CERT_FAIL;
  if (sph->p1y != s1 * cy + k * n1y) return BREP_ERR_CERT_FAIL;
  if (sph->p1z != s1 * cz + k * n1z) return BREP_ERR_CERT_FAIL;
  if (sph->p1_denom != denom * s1) return BREP_ERR_CERT_FAIL;
  if (sph->p2x != s2 * cx + k * n2x) return BREP_ERR_CERT_FAIL;
  if (sph->p2y != s2 * cy + k * n2y) return BREP_ERR_CERT_FAIL;
  if (sph->p2z != s2 * cz + k * n2z) return BREP_ERR_CERT_FAIL;
  if (sph->p2_denom != denom * s2) return BREP_ERR_CERT_FAIL;
  if (sph->p3x != s3 * cx + k * n3x) return BREP_ERR_CERT_FAIL;
  if (sph->p3y != s3 * cy + k * n3y) return BREP_ERR_CERT_FAIL;
  if (sph->p3z != s3 * cz + k * n3z) return BREP_ERR_CERT_FAIL;
  if (sph->p3_denom != denom * s3) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 9. Exact zero-sqrt signed distance sign (-1=in, 0=on, +1=out, 2=err) for Box(b) (+) B_r^2. */
i64 brep_vkfillet_eval_rounded_box_sdf_sign(const BrepVkFilletBox *box, i64 px, i64 py, i64 pz) {
  if (brep_vkfillet_check_box(box) != BREP_OK) return BREP_VKFILLET_SDF_ERR;
  if (((u64)px + BREP_VKFILLET_EXT_BOUND) > BREP_VKFILLET_EXT_SPAN) return BREP_VKFILLET_SDF_ERR;
  if (((u64)py + BREP_VKFILLET_EXT_BOUND) > BREP_VKFILLET_EXT_SPAN) return BREP_VKFILLET_SDF_ERR;
  if (((u64)pz + BREP_VKFILLET_EXT_BOUND) > BREP_VKFILLET_EXT_SPAN) return BREP_VKFILLET_SDF_ERR;
  i64 x0 = box->x0; i64 x1 = box->x1;
  i64 y0 = box->y0; i64 y1 = box->y1;
  i64 z0 = box->z0; i64 z1 = box->z1;
  i64 r  = box->r;
  i64 qx = px;
  if (qx < x0) { qx = x0; } else { if (qx > x1) qx = x1; }
  i64 qy = py;
  if (qy < y0) { qy = y0; } else { if (qy > y1) qy = y1; }
  i64 qz = pz;
  if (qz < z0) { qz = z0; } else { if (qz > z1) qz = z1; }
  i64 dx = px - qx;
  i64 dy = py - qy;
  i64 dz = pz - qz;
  i64 d2 = dx * dx + dy * dy + dz * dz;
  i64 r2 = r * r;
  if (d2 < r2) return 0LL - 1LL;
  if (d2 == r2) return 0LL;
  return 1LL;
}

/* 10. Closed genus-0 2-manifold watertightness & Euler chi = 2 verifier (capacity-guarded). */
u64 brep_vkfillet_check_shell_watertight(const BrepVkFilletShellBufs *bufs,
                                         const BrepVkFilletCounts *cnt) {
  u64 nv = cnt->n_verts;
  u64 ns = cnt->n_surfs;
  u64 nf = cnt->n_faces;
  u64 ne = cnt->n_edges;
  u64 nh = cnt->n_hes;
  i64 eu = cnt->euler;
  if (nv < 4ULL) return BREP_ERR_CERT_FAIL;
  if (ns < 4ULL) return BREP_ERR_CERT_FAIL;
  if (nf < 4ULL) return BREP_ERR_CERT_FAIL;
  if (ne < 6ULL) return BREP_ERR_CERT_FAIL;
  if (nh > BREP_VKFILLET_MAX_HES) return BREP_ERR_CERT_FAIL;
  if (nh != ne + ne) return BREP_ERR_CERT_FAIL;
  if (nv > BREP_VKFILLET_MAX_HES) return BREP_ERR_CERT_FAIL;
  if (ns > BREP_VKFILLET_MAX_HES) return BREP_ERR_CERT_FAIL;
  if (nf > BREP_VKFILLET_MAX_HES) return BREP_ERR_CERT_FAIL;
  if (eu != 2LL) return BREP_ERR_CERT_FAIL;
  if ((i64)nv - (i64)ne + (i64)nf != eu) return BREP_ERR_CERT_FAIL;
  if (bufs->verts_cap < nv) return BREP_ERR_CAPACITY;
  if (bufs->surfs_cap < ns) return BREP_ERR_CAPACITY;
  if (bufs->faces_cap < nf) return BREP_ERR_CAPACITY;
  if (bufs->hes_cap   < nh) return BREP_ERR_CAPACITY;
  const BrepVkFilletFace *faces = bufs->faces;
  const BrepVkFilletHe *hes = bufs->hes;
  u64 h = 0ULL;
  while (h < nh) {
    u64 v0 = hes[h].v0;
    u64 v1 = hes[h].v1;
    u64 tw = hes[h].twin;
    u64 nx = hes[h].next;
    u64 pv = hes[h].prev;
    u64 fc = hes[h].face;
    u64 fl = hes[h].flags;
    u64 ed = hes[h].edge_id;
    if (v0 >= nv) return BREP_ERR_CERT_FAIL;
    if (v1 >= nv) return BREP_ERR_CERT_FAIL;
    if (v0 == v1) return BREP_ERR_CERT_FAIL;
    if (tw >= nh) return BREP_ERR_CERT_FAIL;
    if (tw == h) return BREP_ERR_CERT_FAIL;
    if (nx >= nh) return BREP_ERR_CERT_FAIL;
    if (pv >= nh) return BREP_ERR_CERT_FAIL;
    if (fc >= nf) return BREP_ERR_CERT_FAIL;
    if (ed >= ne) return BREP_ERR_CERT_FAIL;
    if (fl > 1ULL) return BREP_ERR_CERT_FAIL;
    if (hes[tw].twin != h) return BREP_ERR_CERT_FAIL;
    if (hes[tw].v0 != v1) return BREP_ERR_CERT_FAIL;
    if (hes[tw].v1 != v0) return BREP_ERR_CERT_FAIL;
    if (hes[tw].edge_id != ed) return BREP_ERR_CERT_FAIL;
    if (hes[tw].flags != fl) return BREP_ERR_CERT_FAIL;
    if (hes[tw].face == fc) return BREP_ERR_CERT_FAIL;
    if (hes[nx].prev != h) return BREP_ERR_CERT_FAIL;
    if (hes[nx].v0 != v1) return BREP_ERR_CERT_FAIL;
    if (hes[nx].face != fc) return BREP_ERR_CERT_FAIL;
    if (hes[pv].next != h) return BREP_ERR_CERT_FAIL;
    if (hes[pv].face != fc) return BREP_ERR_CERT_FAIL;
    h = h + 1ULL;
  }
  u64 f = 0ULL;
  u64 sum_fnh = 0ULL;
  while (f < nf) {
    u64 sid = faces[f].surf_id;
    u64 fhe = faces[f].first_he;
    u64 fnh = faces[f].n_hes;
    if (sid >= ns) return BREP_ERR_CERT_FAIL;
    if (fnh < 3ULL) return BREP_ERR_CERT_FAIL;
    if (fhe >= nh) return BREP_ERR_CERT_FAIL;
    if (fnh > nh - sum_fnh) return BREP_ERR_CERT_FAIL;
    sum_fnh = sum_fnh + fnh;
    if (hes[fhe].face != f) return BREP_ERR_CERT_FAIL;
    u64 cur = hes[fhe].next;
    u64 k = 1ULL;
    while (k < fnh) {
      if (cur == fhe) return BREP_ERR_CERT_FAIL;
      if (hes[cur].face != f) return BREP_ERR_CERT_FAIL;
      cur = hes[cur].next;
      k = k + 1ULL;
    }
    if (cur != fhe) return BREP_ERR_CERT_FAIL;
    f = f + 1ULL;
  }
  if (sum_fnh != nh) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 11. Internal helper: write one 64-byte BrepVkFilletHe unpacking 4 pairs of 32-bit fields. */
u64 brep_vkfillet_write_he(BrepVkFilletHe *hes, u64 idx,
                           u64 v0_v1, u64 tw_nx, u64 pv_fc, u64 fl_ed) {
  BrepVkFilletHe *h = &hes[idx];
  h->v0      = v0_v1 & 0xFFFFFFFFULL;
  h->v1      = v0_v1 >> 32;
  h->twin    = tw_nx & 0xFFFFFFFFULL;
  h->next    = tw_nx >> 32;
  h->prev    = pv_fc & 0xFFFFFFFFULL;
  h->face    = pv_fc >> 32;
  h->flags   = fl_ed & 0xFFFFFFFFULL;
  h->edge_id = fl_ed >> 32;
  return BREP_OK;
}

/* 11b. Internal helper: write one axis-aligned planar BrepVkFilletSurf (dir in 0..5). */
u64 brep_vkfillet_write_plane(BrepVkFilletSurf *surfs, u64 idx,
                              i64 ox, i64 oy, i64 oz, u64 dir) {
  i64 sgn  = (i64)((dir & 1ULL) + (dir & 1ULL)) - 1LL;
  u64 axis = dir >> 1;
  i64 is_x = (i64)(axis >> 1);
  i64 is_y = (i64)(axis & 1ULL);
  i64 is_z = 1LL - is_x - is_y;
  BrepVkFilletSurf *p = &surfs[idx];
  p->kind = BREP_VKFILLET_SURF_PLANE; p->orient = 1LL;
  p->ox = ox; p->oy = oy; p->oz = oz;
  p->ax = sgn * is_x; p->ay = sgn * is_y; p->az = sgn * is_z;
  p->rx = 1LL - is_x; p->ry = is_x; p->rz = 0LL;
  p->r_maj = 0LL; p->r_min = 0LL;
  p->span_lo = 0LL; p->span_hi = 0LL;
  p->tag = 0ULL;
  return BREP_OK;
}

/* 12. Internal helper: emit all 24 rounded-box vertices sequentially (1 branchless 8-iter loop). */
u64 brep_vkfillet_emit_rbox_verts(const BrepVkFilletBox *box, BrepVkFilletVert *verts) {
  i64 x0 = box->x0; i64 dx = box->x1 - x0;
  i64 y0 = box->y0; i64 dy = box->y1 - y0;
  i64 z0 = box->z0; i64 dz = box->z1 - z0;
  i64 r  = box->r;
  u64 c  = 0ULL;
  while (c < 8ULL) {
    i64 ix = (i64)(c & 1ULL);
    i64 iy = (i64)((c >> 1) & 1ULL);
    i64 iz = (i64)((c >> 2) & 1ULL);
    i64 bx = x0 + ix * dx;
    i64 by = y0 + iy * dy;
    i64 bz = z0 + iz * dz;
    i64 sx = (ix + ix - 1LL) * r;
    i64 sy = (iy + iy - 1LL) * r;
    i64 sz = (iz + iz - 1LL) * r;
    u64 k = c + c + c;
    verts[k].x        = bx + sx; verts[k].y        = by;      verts[k].z        = bz;
    verts[k].pad        = 0ULL;
    verts[k + 1ULL].x = bx;      verts[k + 1ULL].y = by + sy; verts[k + 1ULL].z = bz;
    verts[k + 1ULL].pad = 0ULL;
    verts[k + 2ULL].x = bx;      verts[k + 2ULL].y = by;      verts[k + 2ULL].z = bz + sz;
    verts[k + 2ULL].pad = 0ULL;
    c = c + 1ULL;
  }
  return BREP_OK;
}

/* 13. Internal helper: emit all 26 rounded-box analytic surfaces sequentially. */
u64 brep_vkfillet_emit_rbox_surfs(const BrepVkFilletBox *box, BrepVkFilletSurf *surfs) {
  i64 x0 = box->x0; i64 x1 = box->x1; i64 dx = x1 - x0;
  i64 y0 = box->y0; i64 y1 = box->y1; i64 dy = y1 - y0;
  i64 z0 = box->z0; i64 z1 = box->z1; i64 dz = z1 - z0;
  i64 r  = box->r;
  /* 6 planes (0..5: -Z, +Z, -Y, +Y, -X, +X) */
  brep_vkfillet_write_plane(surfs, 0ULL, x0,     y0,     z0 - r, 0ULL);
  brep_vkfillet_write_plane(surfs, 1ULL, x0,     y0,     z1 + r, 1ULL);
  brep_vkfillet_write_plane(surfs, 2ULL, x0,     y0 - r, z0,     2ULL);
  brep_vkfillet_write_plane(surfs, 3ULL, x0,     y1 + r, z0,     3ULL);
  brep_vkfillet_write_plane(surfs, 4ULL, x0 - r, y0,     z0,     4ULL);
  brep_vkfillet_write_plane(surfs, 5ULL, x1 + r, y0,     z0,     5ULL);

  /* 4 Z-cylinders (6..9) */
  u64 qz = 0ULL;
  while (qz < 4ULL) {
    i64 ix = (i64)(qz & 1ULL);
    i64 iy = (i64)(qz >> 1);
    u64 idx = 6ULL + qz;
    surfs[idx].kind = BREP_VKFILLET_SURF_CYLINDER; surfs[idx].orient = 1LL;
    surfs[idx].ox = x0 + ix * dx; surfs[idx].oy = y0 + iy * dy; surfs[idx].oz = z0;
    surfs[idx].ax = 0LL; surfs[idx].ay = 0LL; surfs[idx].az = 1LL;
    surfs[idx].rx = 1LL; surfs[idx].ry = 0LL; surfs[idx].rz = 0LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = z0; surfs[idx].span_hi = z1; surfs[idx].tag = 1ULL;
    qz = qz + 1ULL;
  }
  /* 4 X-cylinders (10..13) */
  u64 qx = 0ULL;
  while (qx < 4ULL) {
    i64 iy = (i64)(qx & 1ULL);
    i64 iz = (i64)(qx >> 1);
    u64 idx = 10ULL + qx;
    surfs[idx].kind = BREP_VKFILLET_SURF_CYLINDER; surfs[idx].orient = 1LL;
    surfs[idx].ox = x0; surfs[idx].oy = y0 + iy * dy; surfs[idx].oz = z0 + iz * dz;
    surfs[idx].ax = 1LL; surfs[idx].ay = 0LL; surfs[idx].az = 0LL;
    surfs[idx].rx = 0LL; surfs[idx].ry = 1LL; surfs[idx].rz = 0LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = x0; surfs[idx].span_hi = x1; surfs[idx].tag = 1ULL;
    qx = qx + 1ULL;
  }
  /* 4 Y-cylinders (14..17) */
  u64 qy = 0ULL;
  while (qy < 4ULL) {
    i64 ix = (i64)(qy & 1ULL);
    i64 iz = (i64)(qy >> 1);
    u64 idx = 14ULL + qy;
    surfs[idx].kind = BREP_VKFILLET_SURF_CYLINDER; surfs[idx].orient = 1LL;
    surfs[idx].ox = x0 + ix * dx; surfs[idx].oy = y0; surfs[idx].oz = z0 + iz * dz;
    surfs[idx].ax = 0LL; surfs[idx].ay = 1LL; surfs[idx].az = 0LL;
    surfs[idx].rx = 0LL; surfs[idx].ry = 0LL; surfs[idx].rz = 1LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = y0; surfs[idx].span_hi = y1; surfs[idx].tag = 1ULL;
    qy = qy + 1ULL;
  }
  /* 8 corner octant-spheres (18..25) */
  u64 c = 0ULL;
  while (c < 8ULL) {
    i64 ix = (i64)(c & 1ULL);
    i64 iy = (i64)((c >> 1) & 1ULL);
    i64 iz = (i64)((c >> 2) & 1ULL);
    u64 idx = 18ULL + c;
    surfs[idx].kind = BREP_VKFILLET_SURF_SPHERE; surfs[idx].orient = 1LL;
    surfs[idx].ox = x0 + ix * dx; surfs[idx].oy = y0 + iy * dy; surfs[idx].oz = z0 + iz * dz;
    surfs[idx].ax = 0LL; surfs[idx].ay = 0LL; surfs[idx].az = 1LL;
    surfs[idx].rx = 1LL; surfs[idx].ry = 0LL; surfs[idx].rz = 0LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = 0LL; surfs[idx].span_hi = 0LL; surfs[idx].tag = 2ULL;
    c = c + 1ULL;
  }
  return BREP_OK;
}

/* 14a. Internal helper: emit 26 rounded-box faces & 24 planar HEs (0..23). */
u64 brep_vkfillet_emit_rbox_planes_topo(BrepVkFilletFace *faces, BrepVkFilletHe *hes) {
  u64 f = 0ULL;
  while (f < 18ULL) {
    faces[f].surf_id  = f;
    faces[f].first_he = f << 2;
    faces[f].n_hes    = 4ULL;
    u64 tg = 1ULL;
    if (f < 6ULL) tg = 0ULL;
    faces[f].tag      = tg;
    f = f + 1ULL;
  }
  u64 cs = 0ULL;
  while (cs < 8ULL) {
    u64 fi = 18ULL + cs;
    faces[fi].surf_id  = fi;
    faces[fi].first_he = 72ULL + cs + cs + cs;
    faces[fi].n_hes    = 3ULL;
    faces[fi].tag      = 2ULL;
    cs = cs + 1ULL;
  }
  /* 24 planar HEs (faces 0..5, HEs 0..23) */
  brep_vkfillet_write_he(hes, 0ULL,  0x800000002ULL,  0x10000003bULL,
                           0x3ULL, 0x1000000000ULL);
  brep_vkfillet_write_he(hes, 1ULL,  0xb00000008ULL, 0x20000002fULL,
                           0x0ULL, 0xa00000000ULL);
  brep_vkfillet_write_he(hes, 2ULL,  0x50000000bULL, 0x30000003dULL,
                           0x1ULL, 0x1200000000ULL);
  brep_vkfillet_write_he(hes, 3ULL,  0x200000005ULL,  0x29ULL,
                           0x2ULL, 0x800000000ULL);
  brep_vkfillet_write_he(hes, 4ULL,  0x110000000eULL,0x500000033ULL,
                           0x100000007ULL, 0xc00000000ULL);
  brep_vkfillet_write_he(hes, 5ULL,  0x1700000011ULL,0x600000047ULL,
                           0x100000004ULL, 0x1600000000ULL);
  brep_vkfillet_write_he(hes, 6ULL,  0x1400000017ULL,0x700000035ULL,
                           0x100000005ULL, 0xe00000000ULL);
  brep_vkfillet_write_he(hes, 7ULL,  0xe00000014ULL,0x400000041ULL,
                           0x100000006ULL, 0x1400000000ULL);
  brep_vkfillet_write_he(hes, 8ULL,  0x400000001ULL,  0x90000002bULL,
                           0x20000000bULL,0x900000000ULL);
  brep_vkfillet_write_he(hes, 9ULL,  0x1000000004ULL, 0xa0000001fULL,
                           0x200000008ULL, 0x200000000ULL);
  brep_vkfillet_write_he(hes, 10ULL, 0xd00000010ULL,0xb00000031ULL,
                           0x200000009ULL, 0xd00000000ULL);
  brep_vkfillet_write_he(hes, 11ULL, 0x10000000dULL, 0x800000019ULL,
                           0x20000000aULL,0x0ULL);
  brep_vkfillet_write_he(hes, 12ULL, 0x1300000007ULL, 0xd00000023ULL,
                           0x30000000fULL,0x400000000ULL);
  brep_vkfillet_write_he(hes, 13ULL, 0x1600000013ULL,0xe00000037ULL,
                           0x30000000cULL,0xf00000000ULL);
  brep_vkfillet_write_he(hes, 14ULL, 0xa00000016ULL,0xf00000025ULL,
                           0x30000000dULL,0x600000000ULL);
  brep_vkfillet_write_he(hes, 15ULL, 0x70000000aULL, 0xc0000002dULL,
                           0x30000000eULL,0xb00000000ULL);
  brep_vkfillet_write_he(hes, 16ULL, 0xc00000000ULL, 0x110000001bULL,
                           0x400000013ULL,0x100000000ULL);
  brep_vkfillet_write_he(hes, 17ULL, 0x120000000cULL,0x1200000043ULL,
                           0x400000010ULL,0x1500000000ULL);
  brep_vkfillet_write_he(hes, 18ULL, 0x600000012ULL, 0x1300000021ULL,
                           0x400000011ULL,0x500000000ULL);
  brep_vkfillet_write_he(hes, 19ULL, 0x6ULL,  0x1000000039ULL,
                           0x400000012ULL,0x1100000000ULL);
  brep_vkfillet_write_he(hes, 20ULL, 0x900000003ULL,  0x150000003fULL,
                           0x500000017ULL,0x1300000000ULL);
  brep_vkfillet_write_he(hes, 21ULL, 0x1500000009ULL, 0x1600000027ULL,
                           0x500000014ULL,0x700000000ULL);
  brep_vkfillet_write_he(hes, 22ULL, 0xf00000015ULL,0x1700000045ULL,
                           0x500000015ULL,0x1700000000ULL);
  brep_vkfillet_write_he(hes, 23ULL, 0x30000000fULL, 0x140000001dULL,
                           0x500000016ULL,0x300000000ULL);
  return BREP_OK;
}

/* 14b. Internal helper: emit 72 rounded-box blend HEs (24..95). */
u64 brep_vkfillet_emit_rbox_blends_topo(BrepVkFilletHe *hes) {
  brep_vkfillet_write_he(hes,24ULL,0x100000000ULL,0x190000004aULL,0x60000001bULL,0x1800000001ULL);
  brep_vkfillet_write_he(hes,25ULL,0xd00000001ULL,0x1a0000000bULL,0x600000018ULL,0x0ULL);
  brep_vkfillet_write_he(hes,26ULL,0xc0000000dULL,0x1b00000054ULL,0x600000019ULL,0x2400000001ULL);
  brep_vkfillet_write_he(hes,27ULL,0xcULL,0x1800000010ULL,0x60000001aULL,0x100000000ULL);
  brep_vkfillet_write_he(hes,28ULL,0x300000004ULL,0x1d0000004bULL,0x70000001fULL,0x1b00000001ULL);
  brep_vkfillet_write_he(hes,29ULL,0xf00000003ULL,0x1e00000017ULL,0x70000001cULL,0x300000000ULL);
  brep_vkfillet_write_he(hes,30ULL,0x100000000fULL,0x1f00000059ULL,0x70000001dULL,0x2700000001ULL);
  brep_vkfillet_write_he(hes,31ULL,0x400000010ULL,0x1c00000009ULL,0x70000001eULL,0x200000000ULL);
  brep_vkfillet_write_he(hes,32ULL,0x600000007ULL,0x210000004eULL,0x800000023ULL,0x1e00000001ULL);
  brep_vkfillet_write_he(hes,33ULL,0x1200000006ULL,0x2200000012ULL,0x800000020ULL,0x500000000ULL);
  brep_vkfillet_write_he(hes,34ULL,0x1300000012ULL,0x230000005cULL,0x800000021ULL,0x2a00000001ULL);
  brep_vkfillet_write_he(hes,35ULL,0x700000013ULL,0x200000000cULL,0x800000022ULL,0x400000000ULL);
  brep_vkfillet_write_he(hes,36ULL,0xa00000009ULL,0x2500000053ULL,0x900000027ULL,0x2100000001ULL);
  brep_vkfillet_write_he(hes,37ULL,0x160000000aULL,0x260000000eULL,0x900000024ULL,0x600000000ULL);
  brep_vkfillet_write_he(hes,38ULL,0x1500000016ULL,0x270000005dULL,0x900000025ULL,0x2d00000001ULL);
  brep_vkfillet_write_he(hes,39ULL,0x900000015ULL,0x2400000015ULL,0x900000026ULL,0x700000000ULL);
  brep_vkfillet_write_he(hes,40ULL,0x200000001ULL,0x2900000049ULL,0xa0000002bULL,0x1900000001ULL);
  brep_vkfillet_write_he(hes,41ULL,0x500000002ULL,0x2a00000003ULL,0xa00000028ULL,0x800000000ULL);
  brep_vkfillet_write_he(hes,42ULL,0x400000005ULL,0x2b0000004cULL,0xa00000029ULL,0x1c00000001ULL);
  brep_vkfillet_write_he(hes,43ULL,0x100000004ULL,0x2800000008ULL,0xa0000002aULL,0x900000000ULL);
  brep_vkfillet_write_he(hes,44ULL,0x700000008ULL,0x2d0000004fULL,0xb0000002fULL,0x1f00000001ULL);
  brep_vkfillet_write_he(hes,45ULL,0xa00000007ULL,0x2e0000000fULL,0xb0000002cULL,0xb00000000ULL);
  brep_vkfillet_write_he(hes,46ULL,0xb0000000aULL,0x2f00000052ULL,0xb0000002dULL,0x2200000001ULL);
  brep_vkfillet_write_he(hes,47ULL,0x80000000bULL,0x2c00000001ULL,0xb0000002eULL,0xa00000000ULL);
  brep_vkfillet_write_he(hes,48ULL,0xd0000000eULL,0x3100000055ULL,0xc00000033ULL,0x2500000001ULL);
  brep_vkfillet_write_he(hes,49ULL,0x100000000dULL,0x320000000aULL,0xc00000030ULL,0xd00000000ULL);
  brep_vkfillet_write_he(hes,50ULL,0x1100000010ULL,0x3300000058ULL,0xc00000031ULL,0x2800000001ULL);
  brep_vkfillet_write_he(hes,51ULL,0xe00000011ULL,0x3000000004ULL,0xc00000032ULL,0xc00000000ULL);
  brep_vkfillet_write_he(hes,52ULL,0x1400000013ULL,0x350000005bULL,0xd00000037ULL,0x2b00000001ULL);
  brep_vkfillet_write_he(hes,53ULL,0x1700000014ULL,0x3600000006ULL,0xd00000034ULL,0xe00000000ULL);
  brep_vkfillet_write_he(hes,54ULL,0x1600000017ULL,0x370000005eULL,0xd00000035ULL,0x2e00000001ULL);
  brep_vkfillet_write_he(hes,55ULL,0x1300000016ULL,0x340000000dULL,0xd00000036ULL,0xf00000000ULL);
  brep_vkfillet_write_he(hes,56ULL,0x2ULL,0x3900000048ULL,0xe0000003bULL,0x1a00000001ULL);
  brep_vkfillet_write_he(hes,57ULL,0x600000000ULL,0x3a00000013ULL,0xe00000038ULL,0x1100000000ULL);
  brep_vkfillet_write_he(hes,58ULL,0x800000006ULL,0x3b00000050ULL,0xe00000039ULL,0x2000000001ULL);
  brep_vkfillet_write_he(hes,59ULL,0x200000008ULL,0x3800000000ULL,0xe0000003aULL,0x1000000000ULL);
  brep_vkfillet_write_he(hes,60ULL,0x500000003ULL,0x3d0000004dULL,0xf0000003fULL,0x1d00000001ULL);
  brep_vkfillet_write_he(hes,61ULL,0xb00000005ULL,0x3e00000002ULL,0xf0000003cULL,0x1200000000ULL);
  brep_vkfillet_write_he(hes,62ULL,0x90000000bULL,0x3f00000051ULL,0xf0000003dULL,0x2300000001ULL);
  brep_vkfillet_write_he(hes,63ULL,0x300000009ULL,0x3c00000014ULL,0xf0000003eULL,0x1300000000ULL);
  brep_vkfillet_write_he(hes,64ULL,0xe0000000cULL,0x4100000056ULL,0x1000000043ULL,0x2600000001ULL);
  brep_vkfillet_write_he(hes,65ULL,0x140000000eULL,0x4200000007ULL,0x1000000040ULL,0x1400000000ULL);
  brep_vkfillet_write_he(hes,66ULL,0x1200000014ULL,0x430000005aULL,0x1000000041ULL,0x2c00000001ULL);
  brep_vkfillet_write_he(hes,67ULL,0xc00000012ULL,0x4000000011ULL,0x1000000042ULL,0x1500000000ULL);
  brep_vkfillet_write_he(hes,68ULL,0xf00000011ULL,0x4500000057ULL,0x1100000047ULL,0x2900000001ULL);
  brep_vkfillet_write_he(hes,69ULL,0x150000000fULL,0x4600000016ULL,0x1100000044ULL,0x1700000000ULL);
  brep_vkfillet_write_he(hes,70ULL,0x1700000015ULL,0x470000005fULL,0x1100000045ULL,0x2f00000001ULL);
  brep_vkfillet_write_he(hes,71ULL,0x1100000017ULL,0x4400000005ULL,0x1100000046ULL,0x1600000000ULL);
  brep_vkfillet_write_he(hes,72ULL,0x200000000ULL,0x4900000038ULL,0x120000004aULL,0x1a00000001ULL);
  brep_vkfillet_write_he(hes,73ULL,0x100000002ULL,0x4a00000028ULL,0x1200000048ULL,0x1900000001ULL);
  brep_vkfillet_write_he(hes,74ULL,0x1ULL,0x4800000018ULL,0x1200000049ULL,0x1800000001ULL);
  brep_vkfillet_write_he(hes,75ULL,0x400000003ULL,0x4c0000001cULL,0x130000004dULL,0x1b00000001ULL);
  brep_vkfillet_write_he(hes,76ULL,0x500000004ULL,0x4d0000002aULL,0x130000004bULL,0x1c00000001ULL);
  brep_vkfillet_write_he(hes,77ULL,0x300000005ULL,0x4b0000003cULL,0x130000004cULL,0x1d00000001ULL);
  brep_vkfillet_write_he(hes,78ULL,0x700000006ULL,0x4f00000020ULL,0x1400000050ULL,0x1e00000001ULL);
  brep_vkfillet_write_he(hes,79ULL,0x800000007ULL,0x500000002cULL,0x140000004eULL,0x1f00000001ULL);
  brep_vkfillet_write_he(hes,80ULL,0x600000008ULL,0x4e0000003aULL,0x140000004fULL,0x2000000001ULL);
  brep_vkfillet_write_he(hes,81ULL,0xb00000009ULL,0x520000003eULL,0x1500000053ULL,0x2300000001ULL);
  brep_vkfillet_write_he(hes,82ULL,0xa0000000bULL,0x530000002eULL,0x1500000051ULL,0x2200000001ULL);
  brep_vkfillet_write_he(hes,83ULL,0x90000000aULL,0x5100000024ULL,0x1500000052ULL,0x2100000001ULL);
  brep_vkfillet_write_he(hes,84ULL,0xd0000000cULL,0x550000001aULL,0x1600000056ULL,0x2400000001ULL);
  brep_vkfillet_write_he(hes,85ULL,0xe0000000dULL,0x5600000030ULL,0x1600000054ULL,0x2500000001ULL);
  brep_vkfillet_write_he(hes,86ULL,0xc0000000eULL,0x5400000040ULL,0x1600000055ULL,0x2600000001ULL);
  brep_vkfillet_write_he(hes,87ULL,0x110000000fULL,0x5800000044ULL,0x1700000059ULL,0x2900000001ULL);
  brep_vkfillet_write_he(hes,88ULL,0x1000000011ULL,0x5900000032ULL,0x1700000057ULL,0x2800000001ULL);
  brep_vkfillet_write_he(hes,89ULL,0xf00000010ULL,0x570000001eULL,0x1700000058ULL,0x2700000001ULL);
  brep_vkfillet_write_he(hes,90ULL,0x1400000012ULL,0x5b00000042ULL,0x180000005cULL,0x2c00000001ULL);
  brep_vkfillet_write_he(hes,91ULL,0x1300000014ULL,0x5c00000034ULL,0x180000005aULL,0x2b00000001ULL);
  brep_vkfillet_write_he(hes,92ULL,0x1200000013ULL,0x5a00000022ULL,0x180000005bULL,0x2a00000001ULL);
  brep_vkfillet_write_he(hes,93ULL,0x1600000015ULL,0x5e00000026ULL,0x190000005fULL,0x2d00000001ULL);
  brep_vkfillet_write_he(hes,94ULL,0x1700000016ULL,0x5f00000036ULL,0x190000005dULL,0x2e00000001ULL);
  brep_vkfillet_write_he(hes,95ULL,0x1500000017ULL,0x5d00000046ULL,0x190000005eULL,0x2f00000001ULL);
  return BREP_OK;
}

/* 15. Exact Complete 26-Face Watertight Rounded Box Producer (Box(b) (+) B_r^2). */
u64 brep_vkfillet_produce_rounded_box(const BrepVkFilletBox *box,
                                      const BrepVkFilletShellBufs *bufs,
                                      BrepVkFilletCounts *cnt) {
  if (brep_vkfillet_check_box(box) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (box->mode != BREP_VKFILLET_MODE_ROUNDED) return BREP_ERR_CERT_FAIL;
  if (bufs->verts_cap < 24ULL) return BREP_ERR_CAPACITY;
  if (bufs->surfs_cap < 26ULL) return BREP_ERR_CAPACITY;
  if (bufs->faces_cap < 26ULL) return BREP_ERR_CAPACITY;
  if (bufs->hes_cap < 96ULL) return BREP_ERR_CAPACITY;
  brep_vkfillet_emit_rbox_verts(box, bufs->verts);
  brep_vkfillet_emit_rbox_surfs(box, bufs->surfs);
  brep_vkfillet_emit_rbox_planes_topo(bufs->faces, bufs->hes);
  brep_vkfillet_emit_rbox_blends_topo(bufs->hes);
  cnt->n_verts   = 24ULL;
  cnt->n_surfs   = 26ULL;
  cnt->n_faces   = 26ULL;
  cnt->n_edges   = 48ULL;
  cnt->n_hes     = 96ULL;
  cnt->euler     = 2LL;
  cnt->n_cyls    = 12ULL;
  cnt->n_spheres = 8ULL;
  return BREP_OK;
}

/* 16a. Internal helper: emit 10 verts & 7 surfaces for mode=1 single-edge filleted box. */
u64 brep_vkfillet_emit_fbox1_geom(const BrepVkFilletBox *box,
                                  BrepVkFilletVert *v,
                                  BrepVkFilletSurf *s) {
  i64 x0 = box->x0; i64 x1 = box->x1;
  i64 y0 = box->y0; i64 y1 = box->y1;
  i64 z0 = box->z0; i64 z1 = box->z1;
  i64 r  = box->r;
  v[0].x = x0;     v[0].y = y0; v[0].z = z0;     v[0].pad = 0ULL;
  v[1].x = x1;     v[1].y = y0; v[1].z = z0;     v[1].pad = 0ULL;
  v[2].x = x1;     v[2].y = y1; v[2].z = z0;     v[2].pad = 0ULL;
  v[3].x = x0;     v[3].y = y1; v[3].z = z0;     v[3].pad = 0ULL;
  v[4].x = x0;     v[4].y = y0; v[4].z = z1;     v[4].pad = 0ULL;
  v[5].x = x0;     v[5].y = y1; v[5].z = z1;     v[5].pad = 0ULL;
  v[6].x = x1 - r; v[6].y = y0; v[6].z = z1;     v[6].pad = 0ULL;
  v[7].x = x1 - r; v[7].y = y1; v[7].z = z1;     v[7].pad = 0ULL;
  v[8].x = x1;     v[8].y = y0; v[8].z = z1 - r; v[8].pad = 0ULL;
  v[9].x = x1;     v[9].y = y1; v[9].z = z1 - r; v[9].pad = 0ULL;

  brep_vkfillet_write_plane(s, 0ULL, x0, y0, z0, 0ULL);
  brep_vkfillet_write_plane(s, 1ULL, x0, y0, z1, 1ULL);
  brep_vkfillet_write_plane(s, 2ULL, x0, y0, z0, 2ULL);
  brep_vkfillet_write_plane(s, 3ULL, x0, y1, z0, 3ULL);
  brep_vkfillet_write_plane(s, 4ULL, x0, y0, z0, 4ULL);
  brep_vkfillet_write_plane(s, 5ULL, x1, y0, z0, 5ULL);

  BrepVkFilletSurf *s6 = &s[6];
  s6->kind = 2ULL; s6->orient = 1LL; s6->ox = x1 - r; s6->oy = y0; s6->oz = z1 - r;
  s6->ax = 0LL; s6->ay = 1LL; s6->az = 0LL; s6->rx = 0LL; s6->ry = 0LL; s6->rz = 1LL;
  s6->r_maj = r; s6->r_min = 0LL; s6->span_lo = y0; s6->span_hi = y1; s6->tag = 1ULL;
  return BREP_OK;
}

/* 16b. Internal helper: emit 7 faces & 30 half-edges for mode=1 single-edge filleted box. */
u64 brep_vkfillet_emit_fbox1_topo(BrepVkFilletFace *f, BrepVkFilletHe *h) {
  f[0].surf_id = 0ULL; f[0].first_he = 0ULL;  f[0].n_hes = 4ULL; f[0].tag = 0ULL;
  f[1].surf_id = 1ULL; f[1].first_he = 4ULL;  f[1].n_hes = 4ULL; f[1].tag = 0ULL;
  f[2].surf_id = 2ULL; f[2].first_he = 8ULL;  f[2].n_hes = 5ULL; f[2].tag = 0ULL;
  f[3].surf_id = 3ULL; f[3].first_he = 13ULL; f[3].n_hes = 5ULL; f[3].tag = 0ULL;
  f[4].surf_id = 4ULL; f[4].first_he = 18ULL; f[4].n_hes = 4ULL; f[4].tag = 0ULL;
  f[5].surf_id = 5ULL; f[5].first_he = 22ULL; f[5].n_hes = 4ULL; f[5].tag = 0ULL;
  f[6].surf_id = 6ULL; f[6].first_he = 26ULL; f[6].n_hes = 4ULL; f[6].tag = 1ULL;

  brep_vkfillet_write_he(h, 0ULL,  0x300000000ULL, 0x100000015ULL,
                           0x3ULL, 0x0ULL);
  brep_vkfillet_write_he(h, 1ULL,  0x200000003ULL, 0x200000011ULL,
                           0x0ULL, 0x100000000ULL);
  brep_vkfillet_write_he(h, 2ULL,  0x100000002ULL, 0x300000016ULL,
                           0x1ULL, 0x200000000ULL);
  brep_vkfillet_write_he(h, 3ULL,  0x1ULL, 0x8ULL,
                           0x2ULL, 0x300000000ULL);
  brep_vkfillet_write_he(h, 4ULL,  0x600000004ULL, 0x50000000bULL,
                           0x100000007ULL, 0x400000000ULL);
  brep_vkfillet_write_he(h, 5ULL,  0x700000006ULL, 0x60000001dULL,
                           0x100000004ULL, 0x500000000ULL);
  brep_vkfillet_write_he(h, 6ULL,  0x500000007ULL, 0x70000000eULL,
                           0x100000005ULL, 0x600000000ULL);
  brep_vkfillet_write_he(h, 7ULL,  0x400000005ULL, 0x400000013ULL,
                           0x100000006ULL, 0x700000000ULL);
  brep_vkfillet_write_he(h, 8ULL,  0x100000000ULL, 0x900000003ULL,
                           0x20000000cULL,0x300000000ULL);
  brep_vkfillet_write_he(h, 9ULL,  0x800000001ULL, 0xa00000019ULL,
                           0x200000008ULL, 0x800000000ULL);
  brep_vkfillet_write_he(h, 10ULL, 0x600000008ULL, 0xb0000001aULL,
                           0x200000009ULL, 0x900000001ULL);
  brep_vkfillet_write_he(h, 11ULL, 0x400000006ULL, 0xc00000004ULL,
                           0x20000000aULL,0x400000000ULL);
  brep_vkfillet_write_he(h, 12ULL, 0x4ULL, 0x800000012ULL,
                           0x20000000bULL,0xa00000000ULL);
  brep_vkfillet_write_he(h, 13ULL, 0x500000003ULL, 0xe00000014ULL,
                           0x300000011ULL,0xb00000000ULL);
  brep_vkfillet_write_he(h, 14ULL, 0x700000005ULL, 0xf00000006ULL,
                           0x30000000dULL,0x600000000ULL);
  brep_vkfillet_write_he(h, 15ULL, 0x900000007ULL, 0x100000001cULL,
                           0x30000000eULL,0xc00000001ULL);
  brep_vkfillet_write_he(h, 16ULL, 0x200000009ULL, 0x1100000017ULL,
                           0x30000000fULL,0xd00000000ULL);
  brep_vkfillet_write_he(h, 17ULL, 0x300000002ULL, 0xd00000001ULL,
                           0x300000010ULL,0x100000000ULL);
  brep_vkfillet_write_he(h, 18ULL, 0x400000000ULL, 0x130000000cULL,
                           0x400000015ULL,0xa00000000ULL);
  brep_vkfillet_write_he(h, 19ULL, 0x500000004ULL, 0x1400000007ULL,
                           0x400000012ULL,0x700000000ULL);
  brep_vkfillet_write_he(h, 20ULL, 0x300000005ULL, 0x150000000dULL,
                           0x400000013ULL,0xb00000000ULL);
  brep_vkfillet_write_he(h, 21ULL, 0x3ULL, 0x1200000000ULL,
                           0x400000014ULL,0x0ULL);
  brep_vkfillet_write_he(h, 22ULL, 0x200000001ULL, 0x1700000002ULL,
                           0x500000019ULL,0x200000000ULL);
  brep_vkfillet_write_he(h, 23ULL, 0x900000002ULL, 0x1800000010ULL,
                           0x500000016ULL,0xd00000000ULL);
  brep_vkfillet_write_he(h, 24ULL, 0x800000009ULL, 0x190000001bULL,
                           0x500000017ULL,0xe00000000ULL);
  brep_vkfillet_write_he(h, 25ULL, 0x100000008ULL, 0x1600000009ULL,
                           0x500000018ULL,0x800000000ULL);
  brep_vkfillet_write_he(h, 26ULL, 0x800000006ULL, 0x1b0000000aULL,
                           0x60000001dULL,0x900000001ULL);
  brep_vkfillet_write_he(h, 27ULL, 0x900000008ULL, 0x1c00000018ULL,
                           0x60000001aULL,0xe00000000ULL);
  brep_vkfillet_write_he(h, 28ULL, 0x700000009ULL, 0x1d0000000fULL,
                           0x60000001bULL,0xc00000001ULL);
  brep_vkfillet_write_he(h, 29ULL, 0x600000007ULL, 0x1a00000005ULL,
                           0x60000001cULL,0x500000000ULL);
  return BREP_OK;
}

/* 17a. Internal helper: emit 20 vertices for 4-top-edge + 4-corner-sphere box. */
u64 brep_vkfillet_emit_fbox4_verts(const BrepVkFilletBox *box, BrepVkFilletVert *verts) {
  i64 x0 = box->x0; i64 x1 = box->x1; i64 dx = x1 - x0;
  i64 y0 = box->y0; i64 y1 = box->y1; i64 dy = y1 - y0;
  i64 z0 = box->z0; i64 z1 = box->z1; i64 r  = box->r;
  i64 ax0 = x0 + r; i64 ax1 = x1 - r; i64 adx = ax1 - ax0;
  i64 ay0 = y0 + r; i64 ay1 = y1 - r; i64 ady = ay1 - ay0;
  i64 az1 = z1 - r;
  /* 20 vertices: bottom ring (0..7), mid ring (8..15), top ring (16..19) */
  u64 q0 = 0ULL;
  while (q0 < 4ULL) {
    i64 ix = (i64)(q0 & 1ULL); i64 iy = (i64)(q0 >> 1);
    u64 k = q0 + q0;
    verts[k].x        = x0 + ix * dx;   verts[k].y        = ay0 + iy * ady;
    verts[k].z        = z0; verts[k].pad        = 0ULL;
    verts[k + 1ULL].x = ax0 + ix * adx; verts[k + 1ULL].y = y0 + iy * dy;
    verts[k + 1ULL].z = z0; verts[k + 1ULL].pad = 0ULL;
    q0 = q0 + 1ULL;
  }
  u64 q1 = 0ULL;
  while (q1 < 4ULL) {
    i64 ix = (i64)(q1 & 1ULL); i64 iy = (i64)(q1 >> 1);
    u64 k = 8ULL + q1 + q1;
    verts[k].x        = x0 + ix * dx;   verts[k].y        = ay0 + iy * ady;
    verts[k].z        = az1; verts[k].pad        = 0ULL;
    verts[k + 1ULL].x = ax0 + ix * adx; verts[k + 1ULL].y = y0 + iy * dy;
    verts[k + 1ULL].z = az1; verts[k + 1ULL].pad = 0ULL;
    q1 = q1 + 1ULL;
  }
  u64 q2 = 0ULL;
  while (q2 < 4ULL) {
    i64 ix = (i64)(q2 & 1ULL); i64 iy = (i64)(q2 >> 1);
    u64 k = 16ULL + q2;
    verts[k].x = ax0 + ix * adx; verts[k].y = ay0 + iy * ady; verts[k].z = z1; verts[k].pad = 0ULL;
    q2 = q2 + 1ULL;
  }
  return BREP_OK;
}

/* 17b. Internal helper: emit 18 surfaces for 4-top-edge + 4-corner-sphere box. */
u64 brep_vkfillet_emit_fbox4_surfs(const BrepVkFilletBox *box, BrepVkFilletSurf *surfs) {
  i64 x0 = box->x0; i64 x1 = box->x1;
  i64 y0 = box->y0; i64 y1 = box->y1;
  i64 z0 = box->z0; i64 z1 = box->z1; i64 r  = box->r;
  i64 ax0 = x0 + r; i64 ax1 = x1 - r; i64 adx = ax1 - ax0;
  i64 ay0 = y0 + r; i64 ay1 = y1 - r; i64 ady = ay1 - ay0;
  i64 az1 = z1 - r;
  /* 6 planes (0..5) */
  brep_vkfillet_write_plane(surfs, 0ULL, x0, y0, z0, 0ULL);
  brep_vkfillet_write_plane(surfs, 1ULL, x0, y0, z1, 1ULL);
  brep_vkfillet_write_plane(surfs, 2ULL, x0, y0, z0, 2ULL);
  brep_vkfillet_write_plane(surfs, 3ULL, x0, y1, z0, 3ULL);
  brep_vkfillet_write_plane(surfs, 4ULL, x0, y0, z0, 4ULL);
  brep_vkfillet_write_plane(surfs, 5ULL, x1, y0, z0, 5ULL);

  /* 4 vertical Z-cylinders (6..9) */
  u64 qz = 0ULL;
  while (qz < 4ULL) {
    i64 ix = (i64)(qz & 1ULL); i64 iy = (i64)(qz >> 1);
    u64 idx = 6ULL + qz;
    surfs[idx].kind = 2ULL; surfs[idx].orient = 1LL;
    surfs[idx].ox = ax0 + ix * adx; surfs[idx].oy = ay0 + iy * ady; surfs[idx].oz = z0;
    surfs[idx].ax = 0LL; surfs[idx].ay = 0LL; surfs[idx].az = 1LL;
    surfs[idx].rx = 1LL; surfs[idx].ry = 0LL; surfs[idx].rz = 0LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = z0; surfs[idx].span_hi = az1; surfs[idx].tag = 1ULL;
    qz = qz + 1ULL;
  }
  /* 2 top X-cylinders (10..11) */
  u64 qx = 0ULL;
  while (qx < 2ULL) {
    u64 idx = 10ULL + qx;
    surfs[idx].kind = 2ULL; surfs[idx].orient = 1LL;
    surfs[idx].ox = ax0; surfs[idx].oy = ay0 + (i64)qx * ady; surfs[idx].oz = az1;
    surfs[idx].ax = 1LL; surfs[idx].ay = 0LL; surfs[idx].az = 0LL;
    surfs[idx].rx = 0LL; surfs[idx].ry = 1LL; surfs[idx].rz = 0LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = ax0; surfs[idx].span_hi = ax1; surfs[idx].tag = 1ULL;
    qx = qx + 1ULL;
  }
  /* 2 top Y-cylinders (12..13) */
  u64 qy = 0ULL;
  while (qy < 2ULL) {
    u64 idx = 12ULL + qy;
    surfs[idx].kind = 2ULL; surfs[idx].orient = 1LL;
    surfs[idx].ox = ax0 + (i64)qy * adx; surfs[idx].oy = ay0; surfs[idx].oz = az1;
    surfs[idx].ax = 0LL; surfs[idx].ay = 1LL; surfs[idx].az = 0LL;
    surfs[idx].rx = 0LL; surfs[idx].ry = 0LL; surfs[idx].rz = 1LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = ay0; surfs[idx].span_hi = ay1; surfs[idx].tag = 1ULL;
    qy = qy + 1ULL;
  }
  /* 4 top corner octant-spheres (14..17) */
  u64 qs = 0ULL;
  while (qs < 4ULL) {
    i64 ix = (i64)(qs & 1ULL); i64 iy = (i64)(qs >> 1);
    u64 idx = 14ULL + qs;
    surfs[idx].kind = 4ULL; surfs[idx].orient = 1LL;
    surfs[idx].ox = ax0 + ix * adx; surfs[idx].oy = ay0 + iy * ady; surfs[idx].oz = az1;
    surfs[idx].ax = 0LL; surfs[idx].ay = 0LL; surfs[idx].az = 1LL;
    surfs[idx].rx = 1LL; surfs[idx].ry = 0LL; surfs[idx].rz = 0LL;
    surfs[idx].r_maj = r; surfs[idx].r_min = 0LL;
    surfs[idx].span_lo = 0LL; surfs[idx].span_hi = 0LL; surfs[idx].tag = 2ULL;
    qs = qs + 1ULL;
  }
  return BREP_OK;
}

/* 18. Internal helper: emit 18 faces & 28 planar HEs (0..27) for mode=2 filleted box. */
u64 brep_vkfillet_emit_fbox4_planes_topo(BrepVkFilletFace *faces, BrepVkFilletHe *h) {
  faces[0].surf_id = 0ULL; faces[0].first_he = 0ULL; faces[0].n_hes = 8ULL; faces[0].tag = 0ULL;
  u64 k = 0ULL;
  while (k < 13ULL) {
    u64 fi = 1ULL + k;
    faces[fi].surf_id  = fi;
    faces[fi].first_he = 8ULL + (k << 2);
    faces[fi].n_hes    = 4ULL;
    u64 tg = 1ULL;
    if (k < 5ULL) tg = 0ULL;
    faces[fi].tag      = tg;
    k = k + 1ULL;
  }
  u64 q = 0ULL;
  while (q < 4ULL) {
    u64 fi = 14ULL + q;
    faces[fi].surf_id  = fi;
    faces[fi].first_he = 60ULL + q + q + q;
    faces[fi].n_hes    = 3ULL;
    faces[fi].tag      = 2ULL;
    q = q + 1ULL;
  }
  brep_vkfillet_write_he(h, 0ULL,  0x400000000ULL,  0x100000017ULL,
                           0x7ULL, 0x0ULL);
  brep_vkfillet_write_he(h, 1ULL,  0x500000004ULL,  0x200000024ULL,
                           0x0ULL, 0x100000001ULL);
  brep_vkfillet_write_he(h, 2ULL,  0x700000005ULL,  0x300000013ULL,
                           0x1ULL, 0x200000000ULL);
  brep_vkfillet_write_he(h, 3ULL,  0x600000007ULL,  0x400000028ULL,
                           0x2ULL, 0x300000001ULL);
  brep_vkfillet_write_he(h, 4ULL,  0x200000006ULL,  0x500000018ULL,
                           0x3ULL, 0x400000000ULL);
  brep_vkfillet_write_he(h, 5ULL,  0x300000002ULL,  0x600000020ULL,
                           0x4ULL, 0x500000001ULL);
  brep_vkfillet_write_he(h, 6ULL,  0x100000003ULL,  0x70000000cULL,
                           0x5ULL, 0x600000000ULL);
  brep_vkfillet_write_he(h, 7ULL,  0x1ULL,  0x1cULL,
                           0x6ULL, 0x700000001ULL);
  brep_vkfillet_write_he(h, 8ULL,  0x1100000010ULL,0x90000002fULL,
                           0x10000000bULL,0x800000000ULL);
  brep_vkfillet_write_he(h, 9ULL,  0x1300000011ULL,0xa0000003bULL,
                           0x100000008ULL, 0x900000000ULL);
  brep_vkfillet_write_he(h, 10ULL, 0x1200000013ULL,0xb00000031ULL,
                           0x100000009ULL, 0xa00000000ULL);
  brep_vkfillet_write_he(h, 11ULL, 0x1000000012ULL,0x800000035ULL,
                           0x10000000aULL,0xb00000000ULL);
  brep_vkfillet_write_he(h, 12ULL, 0x300000001ULL,  0xd00000006ULL,
                           0x20000000fULL,0x600000000ULL);
  brep_vkfillet_write_he(h, 13ULL, 0xb00000003ULL, 0xe00000023ULL,
                           0x20000000cULL,0xc00000000ULL);
  brep_vkfillet_write_he(h, 14ULL, 0x90000000bULL, 0xf0000002dULL,
                           0x20000000dULL,0xd00000000ULL);
  brep_vkfillet_write_he(h, 15ULL, 0x100000009ULL,  0xc0000001dULL,
                           0x20000000eULL,0xe00000000ULL);
  brep_vkfillet_write_he(h, 16ULL, 0xd00000005ULL, 0x1100000027ULL,
                           0x300000013ULL,0xf00000000ULL);
  brep_vkfillet_write_he(h, 17ULL, 0xf0000000dULL,0x1200000033ULL,
                           0x300000010ULL,0x1000000000ULL);
  brep_vkfillet_write_he(h, 18ULL, 0x70000000fULL, 0x1300000029ULL,
                           0x300000011ULL,0x1100000000ULL);
  brep_vkfillet_write_he(h, 19ULL, 0x500000007ULL,  0x1000000002ULL,
                           0x300000012ULL,0x200000000ULL);
  brep_vkfillet_write_he(h, 20ULL, 0x800000000ULL,  0x150000001fULL,
                           0x400000017ULL,0x1200000000ULL);
  brep_vkfillet_write_he(h, 21ULL, 0xc00000008ULL, 0x1600000037ULL,
                           0x400000014ULL,0x1300000000ULL);
  brep_vkfillet_write_he(h, 22ULL, 0x40000000cULL, 0x1700000025ULL,
                           0x400000015ULL,0x1400000000ULL);
  brep_vkfillet_write_he(h, 23ULL, 0x4ULL,  0x1400000000ULL,
                           0x400000016ULL,0x0ULL);
  brep_vkfillet_write_he(h, 24ULL, 0x600000002ULL,  0x1900000004ULL,
                           0x50000001bULL,0x400000000ULL);
  brep_vkfillet_write_he(h, 25ULL, 0xe00000006ULL, 0x1a0000002bULL,
                           0x500000018ULL,0x1500000000ULL);
  brep_vkfillet_write_he(h, 26ULL, 0xa0000000eULL,0x1b00000039ULL,
                           0x500000019ULL,0x1600000000ULL);
  brep_vkfillet_write_he(h, 27ULL, 0x20000000aULL, 0x1800000021ULL,
                           0x50000001aULL,0x1700000000ULL);
  return BREP_OK;
}

/* 19. Internal helper: emit 44 cylinder + sphere blend HEs (28..71) for mode=2 filleted box. */
u64 brep_vkfillet_emit_fbox4_blends_topo(BrepVkFilletHe *h) {
  brep_vkfillet_write_he(h, 28ULL, 0x100000000ULL,  0x1d00000007ULL,
                           0x60000001fULL, 0x700000001ULL);
  brep_vkfillet_write_he(h, 29ULL, 0x900000001ULL,  0x1e0000000fULL,
                           0x60000001cULL, 0xe00000000ULL);
  brep_vkfillet_write_he(h, 30ULL, 0x800000009ULL,  0x1f0000003cULL,
                           0x60000001dULL, 0x1800000001ULL);
  brep_vkfillet_write_he(h, 31ULL, 0x8ULL,  0x1c00000014ULL,
                           0x60000001eULL, 0x1200000000ULL);
  brep_vkfillet_write_he(h, 32ULL, 0x200000003ULL,  0x2100000005ULL,
                           0x700000023ULL, 0x500000001ULL);
  brep_vkfillet_write_he(h, 33ULL, 0xa00000002ULL, 0x220000001bULL,
                           0x700000020ULL, 0x1700000000ULL);
  brep_vkfillet_write_he(h, 34ULL, 0xb0000000aULL,0x2300000041ULL,
                           0x700000021ULL, 0x1900000001ULL);
  brep_vkfillet_write_he(h, 35ULL, 0x30000000bULL, 0x200000000dULL,
                           0x700000022ULL, 0xc00000000ULL);
  brep_vkfillet_write_he(h, 36ULL, 0x400000005ULL,  0x2500000001ULL,
                           0x800000027ULL, 0x100000001ULL);
  brep_vkfillet_write_he(h, 37ULL, 0xc00000004ULL, 0x2600000016ULL,
                           0x800000024ULL, 0x1400000000ULL);
  brep_vkfillet_write_he(h, 38ULL, 0xd0000000cULL,0x2700000044ULL,
                           0x800000025ULL, 0x1a00000001ULL);
  brep_vkfillet_write_he(h, 39ULL, 0x50000000dULL, 0x2400000010ULL,
                           0x800000026ULL, 0xf00000000ULL);
  brep_vkfillet_write_he(h, 40ULL, 0x700000006ULL,  0x2900000003ULL,
                           0x90000002bULL, 0x300000001ULL);
  brep_vkfillet_write_he(h, 41ULL, 0xf00000007ULL, 0x2a00000012ULL,
                           0x900000028ULL, 0x1100000000ULL);
  brep_vkfillet_write_he(h, 42ULL, 0xe0000000fULL,0x2b00000045ULL,
                           0x900000029ULL, 0x1b00000001ULL);
  brep_vkfillet_write_he(h, 43ULL, 0x60000000eULL, 0x2800000019ULL,
                           0x90000002aULL, 0x1500000000ULL);
  brep_vkfillet_write_he(h, 44ULL, 0x900000010ULL, 0x2d0000003dULL,
                           0xa0000002fULL,0x1c00000001ULL);
  brep_vkfillet_write_he(h, 45ULL, 0xb00000009ULL, 0x2e0000000eULL,
                           0xa0000002cULL,0xd00000000ULL);
  brep_vkfillet_write_he(h, 46ULL, 0x110000000bULL,0x2f00000040ULL,
                           0xa0000002dULL,0x1d00000001ULL);
  brep_vkfillet_write_he(h, 47ULL, 0x1000000011ULL,0x2c00000008ULL,
                           0xa0000002eULL,0x800000000ULL);
  brep_vkfillet_write_he(h, 48ULL, 0x120000000dULL,0x3100000043ULL,
                           0xb00000033ULL,0x1e00000001ULL);
  brep_vkfillet_write_he(h, 49ULL, 0x1300000012ULL,0x320000000aULL,
                           0xb00000030ULL,0xa00000000ULL);
  brep_vkfillet_write_he(h, 50ULL, 0xf00000013ULL,0x3300000046ULL,
                           0xb00000031ULL,0x1f00000001ULL);
  brep_vkfillet_write_he(h, 51ULL, 0xd0000000fULL,0x3000000011ULL,
                           0xb00000032ULL,0x1000000000ULL);
  brep_vkfillet_write_he(h, 52ULL, 0x1000000008ULL, 0x350000003eULL,
                           0xc00000037ULL,0x2000000001ULL);
  brep_vkfillet_write_he(h, 53ULL, 0x1200000010ULL,0x360000000bULL,
                           0xc00000034ULL,0xb00000000ULL);
  brep_vkfillet_write_he(h, 54ULL, 0xc00000012ULL,0x3700000042ULL,
                           0xc00000035ULL,0x2100000001ULL);
  brep_vkfillet_write_he(h, 55ULL, 0x80000000cULL, 0x3400000015ULL,
                           0xc00000036ULL,0x1300000000ULL);
  brep_vkfillet_write_he(h, 56ULL, 0xa00000011ULL,0x390000003fULL,
                           0xd0000003bULL,0x2200000001ULL);
  brep_vkfillet_write_he(h, 57ULL, 0xe0000000aULL,0x3a0000001aULL,
                           0xd00000038ULL,0x1600000000ULL);
  brep_vkfillet_write_he(h, 58ULL, 0x130000000eULL,0x3b00000047ULL,
                           0xd00000039ULL,0x2300000001ULL);
  brep_vkfillet_write_he(h, 59ULL, 0x1100000013ULL,0x3800000009ULL,
                           0xd0000003aULL,0x900000000ULL);
  brep_vkfillet_write_he(h, 60ULL, 0x900000008ULL,  0x3d0000001eULL,
                           0xe0000003eULL,0x1800000001ULL);
  brep_vkfillet_write_he(h, 61ULL, 0x1000000009ULL, 0x3e0000002cULL,
                           0xe0000003cULL,0x1c00000001ULL);
  brep_vkfillet_write_he(h, 62ULL, 0x800000010ULL, 0x3c00000034ULL,
                           0xe0000003dULL,0x2000000001ULL);
  brep_vkfillet_write_he(h, 63ULL, 0x110000000aULL,0x4000000038ULL,
                           0xf00000041ULL,0x2200000001ULL);
  brep_vkfillet_write_he(h, 64ULL, 0xb00000011ULL,0x410000002eULL,
                           0xf0000003fULL,0x1d00000001ULL);
  brep_vkfillet_write_he(h, 65ULL, 0xa0000000bULL,0x3f00000022ULL,
                           0xf00000040ULL,0x1900000001ULL);
  brep_vkfillet_write_he(h, 66ULL, 0x120000000cULL,0x4300000036ULL,
                           0x1000000044ULL,0x2100000001ULL);
  brep_vkfillet_write_he(h, 67ULL, 0xd00000012ULL,0x4400000030ULL,
                           0x1000000042ULL,0x1e00000001ULL);
  brep_vkfillet_write_he(h, 68ULL, 0xc0000000dULL,0x4200000026ULL,
                           0x1000000043ULL,0x1a00000001ULL);
  brep_vkfillet_write_he(h, 69ULL, 0xf0000000eULL,0x460000002aULL,
                           0x1100000047ULL,0x1b00000001ULL);
  brep_vkfillet_write_he(h, 70ULL, 0x130000000fULL,0x4700000032ULL,
                           0x1100000045ULL,0x1f00000001ULL);
  brep_vkfillet_write_he(h, 71ULL, 0xe00000013ULL,0x450000003aULL,
                           0x1100000046ULL,0x2300000001ULL);
  return BREP_OK;
}

/* 20. Exact Single-Edge (mode=1, 7F) & 4-Top-Edge + 4-Sphere (mode=2, 18F) Filleted Box. */
u64 brep_vkfillet_produce_filleted_box(const BrepVkFilletBox *box,
                                       const BrepVkFilletShellBufs *bufs,
                                       BrepVkFilletCounts *cnt) {
  if (brep_vkfillet_check_box(box) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 md = box->mode;
  if (md == BREP_VKFILLET_MODE_FILLET1) {
    if (bufs->verts_cap < 10ULL) return BREP_ERR_CAPACITY;
    if (bufs->surfs_cap < 7ULL) return BREP_ERR_CAPACITY;
    if (bufs->faces_cap < 7ULL) return BREP_ERR_CAPACITY;
    if (bufs->hes_cap < 30ULL) return BREP_ERR_CAPACITY;
    brep_vkfillet_emit_fbox1_geom(box, bufs->verts, bufs->surfs);
    brep_vkfillet_emit_fbox1_topo(bufs->faces, bufs->hes);
    cnt->n_verts   = 10ULL;
    cnt->n_surfs   = 7ULL;
    cnt->n_faces   = 7ULL;
    cnt->n_edges   = 15ULL;
    cnt->n_hes     = 30ULL;
    cnt->euler     = 2LL;
    cnt->n_cyls    = 1ULL;
    cnt->n_spheres = 0ULL;
    return BREP_OK;
  }
  if (md == BREP_VKFILLET_MODE_FILLET4TOP) {
    if (bufs->verts_cap < 20ULL) return BREP_ERR_CAPACITY;
    if (bufs->surfs_cap < 18ULL) return BREP_ERR_CAPACITY;
    if (bufs->faces_cap < 18ULL) return BREP_ERR_CAPACITY;
    if (bufs->hes_cap < 72ULL) return BREP_ERR_CAPACITY;
    brep_vkfillet_emit_fbox4_verts(box, bufs->verts);
    brep_vkfillet_emit_fbox4_surfs(box, bufs->surfs);
    brep_vkfillet_emit_fbox4_planes_topo(bufs->faces, bufs->hes);
    brep_vkfillet_emit_fbox4_blends_topo(bufs->hes);
    cnt->n_verts   = 20ULL;
    cnt->n_surfs   = 18ULL;
    cnt->n_faces   = 18ULL;
    cnt->n_edges   = 36ULL;
    cnt->n_hes     = 72ULL;
    cnt->euler     = 2LL;
    cnt->n_cyls    = 8ULL;
    cnt->n_spheres = 4ULL;
    return BREP_OK;
  }
  return BREP_ERR_CERT_FAIL;
}

/* 21. V2 internal helper: validate scaled-normal vector ||n||^2 == q * s^2. */
u64 brep_vkfillet_check_qnorm(i64 nx, i64 ny, i64 nz, i64 s, i64 q) {
  if (((u64)nx + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ny + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)nz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (s < 1LL) return BREP_ERR_CERT_FAIL;
  if (s > BREP_VKFILLET_NORM_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (q < 1LL) return BREP_ERR_CERT_FAIL;
  if (q > BREP_VKFILLET_V2_Q_MAX) return BREP_ERR_CERT_FAIL;
  if (nx * nx + ny * ny + nz * nz != q * s * s) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 22. V2 internal helper: validate right-handed orthonormal frame (s in [1, 128]). */
u64 brep_vkfillet_check_frame(const BrepVkFilletFrame *fr) {
  u64 sc_u = fr->frame_scale;
  i64 ux = fr->ux; i64 uy = fr->uy; i64 uz = fr->uz;
  i64 vx = fr->vx; i64 vy = fr->vy; i64 vz = fr->vz;
  i64 wx = fr->wx; i64 wy = fr->wy; i64 wz = fr->wz;
  if (sc_u < 1ULL) return BREP_ERR_CERT_FAIL;
  if (sc_u > BREP_VKFILLET_NORM_BOUND) return BREP_ERR_CERT_FAIL;
  if (((u64)ux + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)uy + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)uz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vx + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vy + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)wx + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)wy + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)wz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) return BREP_ERR_CERT_FAIL;
  i64 sc = (i64)sc_u;
  i64 s2 = sc * sc;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_ERR_CERT_FAIL;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_ERR_CERT_FAIL;
  if (wx * wx + wy * wy + wz * wz != s2) return BREP_ERR_CERT_FAIL;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_ERR_CERT_FAIL;
  if (vx * wx + vy * wy + vz * wz != 0LL) return BREP_ERR_CERT_FAIL;
  if (wx * ux + wy * uy + wz * uz != 0LL) return BREP_ERR_CERT_FAIL;
  i64 cx = uy * vz - uz * vy;
  i64 cy = uz * vx - ux * vz;
  i64 cz = ux * vy - uy * vx;
  if (cx * wx + cy * wy + cz * wz != s2 * sc) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 23. [V2 EXPORT 13] General Dihedral Planar Edge Chamfer (arbitrary angle, sym/asym). */
u64 brep_vkfillet_chamfer_dihedral_plane(const BrepVkFilletDihedralChamferIn *inp,
                                         BrepVkFilletDihedralChamferOut *out) {
  i64 p0x = inp->p0x; i64 p0y = inp->p0y; i64 p0z = inp->p0z;
  i64 n1x = inp->n1x; i64 n1y = inp->n1y; i64 n1z = inp->n1z; i64 s1 = inp->s1;
  i64 n2x = inp->n2x; i64 n2y = inp->n2y; i64 n2z = inp->n2z; i64 s2 = inp->s2;
  i64 q   = inp->norm_q;
  i64 d1  = inp->d1_num; i64 d2 = inp->d2_num; i64 den = inp->den;
  i64 cvx = inp->convex;
  if (((u64)p0x + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p0y + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p0z + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkfillet_check_qnorm(n1x, n1y, n1z, s1, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkfillet_check_qnorm(n2x, n2y, n2z, s2, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (d1 < 1LL) return BREP_ERR_DEGENERATE;
  if (d1 > BREP_VKFILLET_V2_DIST_MAX) return BREP_ERR_DEGENERATE;
  if (d2 < 1LL) return BREP_ERR_DEGENERATE;
  if (d2 > BREP_VKFILLET_V2_DIST_MAX) return BREP_ERR_DEGENERATE;
  if (den < 1LL) return BREP_ERR_DEGENERATE;
  if (den > BREP_VKFILLET_V2_DIST_MAX) return BREP_ERR_DEGENERATE;
  if (((u64)cvx + 1ULL) > 2ULL) return BREP_ERR_DEGENERATE;
  if (cvx == 0LL) return BREP_ERR_DEGENERATE;
  i64 ax = n1y * n2z - n1z * n2y;
  i64 ay = n1z * n2x - n1x * n2z;
  i64 az = n1x * n2y - n1y * n2x;
  i64 csq = ax * ax + ay * ay + az * az;
  if (csq <= 0LL) return BREP_ERR_DEGENERATE;
  i64 dot12 = n1x * n2x + n1y * n2y + n1z * n2z;
  i64 n1sq = q * s1 * s1;
  i64 n2sq = q * s2 * s2;
  i64 v1x = n1sq * n2x - dot12 * n1x;
  i64 v1y = n1sq * n2y - dot12 * n1y;
  i64 v1z = n1sq * n2z - dot12 * n1z;
  i64 v2x = n2sq * n1x - dot12 * n2x;
  i64 v2y = n2sq * n1y - dot12 * n2y;
  i64 v2z = n2sq * n1z - dot12 * n2z;
  i64 qden = den * csq;
  i64 k1 = cvx * d1 * q * s2;
  i64 k2 = cvx * d2 * q * s1;
  i64 q1x = qden * p0x - k1 * v1x;
  i64 q1y = qden * p0y - k1 * v1y;
  i64 q1z = qden * p0z - k1 * v1z;
  i64 q2x = qden * p0x - k2 * v2x;
  i64 q2y = qden * p0y - k2 * v2y;
  i64 q2z = qden * p0z - k2 * v2z;
  i64 w1 = d1 * s2;
  i64 w2 = d2 * s1;
  i64 nbx = w2 * n2x + w1 * n1x;
  i64 nby = w2 * n2y + w1 * n1y;
  i64 nbz = w2 * n2z + w1 * n1z;
  i64 clr = q * d1 * d2 * s1 * s2;
  i64 db_num = den * (nbx * p0x + nby * p0y + nbz * p0z) - cvx * clr;
  out->surf_kind     = BREP_VKFILLET_SURF_PLANE;
  out->orient        = cvx;
  out->ax            = ax;
  out->ay            = ay;
  out->az            = az;
  out->cross_sq      = csq;
  out->nbx           = nbx;
  out->nby           = nby;
  out->nbz           = nbz;
  out->d_bevel_num   = db_num;
  out->d_bevel_den   = den;
  out->clearance_num = clr;
  out->q1x           = q1x;
  out->q1y           = q1y;
  out->q1z           = q1z;
  out->q2x           = q2x;
  out->q2y           = q2y;
  out->q2z           = q2z;
  out->q_den         = qden;
  out->cpx           = q1x + q2x;
  out->cpy           = q1y + q2y;
  out->cpz           = q1z + q2z;
  out->cp_den        = qden + qden;
  out->cert_ok       = 1ULL;
  return BREP_OK;
}

/* 24. [V2 EXPORT 14] Circular-Hole & Boss Conical Countersink (Plane n Cyl -> CONE). */
u64 brep_vkfillet_chamfer_cyl_countersink(const BrepVkFilletFrame *fr,
                                          const BrepVkFilletCountersinkIn *inp,
                                          BrepVkFilletCountersinkOut *out) {
  if (brep_vkfillet_check_frame(fr) != BREP_OK) return BREP_ERR_DEGENERATE;
  i64 ccx = inp->ccx; i64 ccy = inp->ccy; i64 ccz = inp->ccz;
  i64 rcyl = inp->r_cyl; i64 cout = inp->cyl_out;
  i64 cpx = inp->cpx; i64 cpy = inp->cpy; i64 cpz = inp->cpz;
  i64 wpx = inp->wpx; i64 wpy = inp->wpy; i64 wpz = inp->wpz;
  i64 dax = inp->d_ax; i64 drad = inp->d_rad;
  u64 sid = inp->surf_id;
  if (((u64)ccx + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)ccy + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)ccz + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cpx + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cpy + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cpz + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)wpx + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)wpy + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)wpz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (rcyl < 1LL) return BREP_ERR_DEGENERATE;
  if (rcyl > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (((u64)cout + 1ULL) > 2ULL) return BREP_ERR_DEGENERATE;
  if (cout == 0LL) return BREP_ERR_DEGENERATE;
  if (dax < 1LL) return BREP_ERR_DEGENERATE;
  if (dax > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (drad < 1LL) return BREP_ERR_DEGENERATE;
  if (drad > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (sid >= BREP_VKFILLET_V2_U32_LIMIT) return BREP_ERR_DEGENERATE;
  i64 r_pl = rcyl - cout * drad;
  if (r_pl < 1LL) return BREP_ERR_DEGENERATE;
  if (r_pl > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  u64 sc_u = fr->frame_scale;
  i64 ux = fr->ux; i64 uy = fr->uy; i64 uz = fr->uz;
  i64 vx = fr->vx; i64 vy = fr->vy; i64 vz = fr->vz;
  i64 wx = fr->wx; i64 wy = fr->wy; i64 wz = fr->wz;
  i64 dot_w = wpx * wx + wpy * wy + wpz * wz;
  i64 ps = 1LL;
  if (dot_w < 0LL) ps = 0LL - 1LL;
  if (wpx != ps * wx) return BREP_ERR_DEGENERATE;
  if (wpy != ps * wy) return BREP_ERR_DEGENERATE;
  if (wpz != ps * wz) return BREP_ERR_DEGENERATE;
  i64 sc = (i64)sc_u;
  i64 s2 = sc * sc;
  i64 dw = (cpx - ccx) * wx + (cpy - ccy) * wy + (cpz - ccz) * wz;
  i64 o0x = s2 * ccx + dw * wx;
  i64 o0y = s2 * ccy + dw * wy;
  i64 o0z = s2 * ccz + dw * wz;
  i64 ak = cout * ps * sc * r_pl * dax;
  i64 apx = drad * o0x + ak * wx;
  i64 apy = drad * o0y + ak * wy;
  i64 apz = drad * o0z + ak * wz;
  i64 z_pl = r_pl * dax;
  i64 z_cy = rcyl * dax;
  i64 z_lo = z_pl;
  i64 z_hi = z_cy;
  if (z_cy < z_pl) {
    z_lo = z_cy;
    z_hi = z_pl;
  }
  out->surf_kind   = BREP_VKFILLET_SURF_CONE;
  out->surf_id     = sid;
  out->frame_scale = sc_u;
  out->ux          = ux;
  out->uy          = uy;
  out->uz          = uz;
  out->vx          = vx;
  out->vy          = vy;
  out->vz          = vz;
  out->wx          = wx;
  out->wy          = wy;
  out->wz          = wz;
  out->r1          = drad;
  out->r2          = dax;
  out->apex_x_num  = apx;
  out->apex_y_num  = apy;
  out->apex_z_num  = apz;
  out->apex_den    = s2 * drad;
  out->o0_x_num    = o0x;
  out->o0_y_num    = o0y;
  out->o0_z_num    = o0z;
  out->o0_den      = s2;
  out->r_plane     = r_pl;
  out->r_cyl       = rcyl;
  out->z_lo_num    = z_lo;
  out->z_hi_num    = z_hi;
  out->z_den       = drad;
  out->plane_sgn   = ps;
  out->cyl_out     = cout;
  out->cert_ok     = 1ULL;
  return BREP_OK;
}

/* 25. [V2 EXPORT 15] General Dihedral Plane-Plane Cylindrical Rolling-Ball Fillet. */
u64 brep_vkfillet_blend_dihedral_cyl(const BrepVkFilletDihedralCylIn *inp,
                                     BrepVkFilletDihedralCylOut *out) {
  i64 p0x = inp->p0x; i64 p0y = inp->p0y; i64 p0z = inp->p0z;
  i64 n1x = inp->n1x; i64 n1y = inp->n1y; i64 n1z = inp->n1z; i64 s1 = inp->s1;
  i64 n2x = inp->n2x; i64 n2y = inp->n2y; i64 n2z = inp->n2z; i64 s2 = inp->s2;
  i64 q   = inp->norm_q;
  i64 r   = inp->radius;
  i64 cvx = inp->convex;
  if (((u64)p0x + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p0y + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p0z + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkfillet_check_qnorm(n1x, n1y, n1z, s1, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkfillet_check_qnorm(n2x, n2y, n2z, s2, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (r < 1LL) return BREP_ERR_DEGENERATE;
  if (r > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (((u64)cvx + 1ULL) > 2ULL) return BREP_ERR_DEGENERATE;
  if (cvx == 0LL) return BREP_ERR_DEGENERATE;
  i64 ax = n1y * n2z - n1z * n2y;
  i64 ay = n1z * n2x - n1x * n2z;
  i64 az = n1x * n2y - n1y * n2x;
  i64 denom = ax * ax + ay * ay + az * az;
  if (denom <= 0LL) return BREP_ERR_DEGENERATE;
  i64 e1 = (0LL - cvx) * q * r * s1;
  i64 e2 = (0LL - cvx) * q * r * s2;
  i64 ux = e1 * n2x - e2 * n1x;
  i64 uy = e1 * n2y - e2 * n1y;
  i64 uz = e1 * n2z - e2 * n1z;
  i64 c0x = denom * p0x + (uy * az - uz * ay);
  i64 c0y = denom * p0y + (uz * ax - ux * az);
  i64 c0z = denom * p0z + (ux * ay - uy * ax);
  i64 k1 = cvx * r * denom;
  out->surf_kind = BREP_VKFILLET_SURF_CYLINDER;
  out->orient    = cvx;
  out->radius    = r;
  out->norm_q    = q;
  out->r_sq      = q * r * r;
  out->denom     = denom;
  out->c0x       = c0x;
  out->c0y       = c0y;
  out->c0z       = c0z;
  out->ax        = ax;
  out->ay        = ay;
  out->az        = az;
  out->l1x       = s1 * c0x + k1 * n1x;
  out->l1y       = s1 * c0y + k1 * n1y;
  out->l1z       = s1 * c0z + k1 * n1z;
  out->l1_denom  = denom * s1;
  out->l2x       = s2 * c0x + k1 * n2x;
  out->l2y       = s2 * c0y + k1 * n2y;
  out->l2z       = s2 * c0z + k1 * n2z;
  out->l2_denom  = denom * s2;
  out->g1_dot1   = e1;
  out->g1_dot2   = e2;
  out->cert_ok   = 1ULL;
  out->pad0      = 0ULL;
  return BREP_OK;
}

/* 26. [V2 EXPORT 16] General Frame Plane-Cylinder Toroidal Rolling-Ball Fillet. */
u64 brep_vkfillet_blend_plane_cyl_torus(const BrepVkFilletFrame *fr,
                                        const BrepVkFilletPlaneCylTorusIn *inp,
                                        BrepVkFilletPlaneCylTorusOut *out) {
  if (brep_vkfillet_check_frame(fr) != BREP_OK) return BREP_ERR_DEGENERATE;
  i64 ccx = inp->ccx; i64 ccy = inp->ccy; i64 ccz = inp->ccz;
  i64 rcyl = inp->r_cyl; i64 cout = inp->cyl_out;
  i64 cpx = inp->cpx; i64 cpy = inp->cpy; i64 cpz = inp->cpz;
  i64 wpx = inp->wpx; i64 wpy = inp->wpy; i64 wpz = inp->wpz;
  i64 r   = inp->radius; i64 cvx = inp->convex;
  if (((u64)ccx + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)ccy + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)ccz + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cpx + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cpy + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cpz + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)wpx + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)wpy + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)wpz + BREP_VKFILLET_NORM_BOUND) > BREP_VKFILLET_NORM_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (rcyl < 1LL) return BREP_ERR_DEGENERATE;
  if (rcyl > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (r < 1LL) return BREP_ERR_DEGENERATE;
  if (r > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (((u64)cout + 1ULL) > 2ULL) return BREP_ERR_DEGENERATE;
  if (cout == 0LL) return BREP_ERR_DEGENERATE;
  if (((u64)cvx + 1ULL) > 2ULL) return BREP_ERR_DEGENERATE;
  if (cvx == 0LL) return BREP_ERR_DEGENERATE;
  i64 rmaj = rcyl - cvx * cout * r;
  if (rmaj <= r) return BREP_ERR_DEGENERATE;
  if (rmaj > BREP_VKFILLET_V2_RMAJ_MAX) return BREP_ERR_DEGENERATE;
  u64 sc_u = fr->frame_scale;
  i64 ux = fr->ux; i64 uy = fr->uy; i64 uz = fr->uz;
  i64 vx = fr->vx; i64 vy = fr->vy; i64 vz = fr->vz;
  i64 wx = fr->wx; i64 wy = fr->wy; i64 wz = fr->wz;
  i64 dot_w = wpx * wx + wpy * wy + wpz * wz;
  i64 ps = 1LL;
  if (dot_w < 0LL) ps = 0LL - 1LL;
  if (wpx != ps * wx) return BREP_ERR_DEGENERATE;
  if (wpy != ps * wy) return BREP_ERR_DEGENERATE;
  if (wpz != ps * wz) return BREP_ERR_DEGENERATE;
  i64 sc = (i64)sc_u;
  i64 s2 = sc * sc;
  i64 dw = (cpx - ccx) * wx + (cpy - ccy) * wy + (cpz - ccz) * wz;
  i64 o0x = s2 * ccx + dw * wx;
  i64 o0y = s2 * ccy + dw * wy;
  i64 o0z = s2 * ccz + dw * wz;
  i64 aoff = (0LL - cvx) * ps * r;
  i64 ct_k = aoff * sc;
  out->surf_kind   = BREP_VKFILLET_SURF_TORUS;
  out->orient      = cvx;
  out->frame_scale = sc_u;
  out->ux          = ux;
  out->uy          = uy;
  out->uz          = uz;
  out->vx          = vx;
  out->vy          = vy;
  out->vz          = vz;
  out->wx          = wx;
  out->wy          = wy;
  out->wz          = wz;
  out->ctor_x_num  = o0x + ct_k * wx;
  out->ctor_y_num  = o0y + ct_k * wy;
  out->ctor_z_num  = o0z + ct_k * wz;
  out->ctor_den    = s2;
  out->o0_x_num    = o0x;
  out->o0_y_num    = o0y;
  out->o0_z_num    = o0z;
  out->r_maj       = rmaj;
  out->r_min       = r;
  out->r_cyl       = rcyl;
  out->axial_off   = aoff;
  out->plane_sgn   = ps;
  out->cyl_out     = cout;
  out->non_spindle = 1ULL;
  out->cert_ok     = 1ULL;
  out->pad0        = 0ULL;
  return BREP_OK;
}

/* 27. [V2 EXPORT 17] General 3-Plane Corner Spherical Blend (Cramer + norm_q). */
u64 brep_vkfillet_blend_corner_sphere_general(const BrepVkFilletCornerSphereIn *inp,
                                              BrepVkFilletCornerSphereOut *out) {
  i64 p0x = inp->p0x; i64 p0y = inp->p0y; i64 p0z = inp->p0z;
  i64 n1x = inp->n1x; i64 n1y = inp->n1y; i64 n1z = inp->n1z; i64 s1 = inp->s1;
  i64 n2x = inp->n2x; i64 n2y = inp->n2y; i64 n2z = inp->n2z; i64 s2 = inp->s2;
  i64 n3x = inp->n3x; i64 n3y = inp->n3y; i64 n3z = inp->n3z; i64 s3 = inp->s3;
  i64 q   = inp->norm_q;
  i64 r   = inp->radius;
  i64 cvx = inp->convex;
  if (((u64)p0x + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p0y + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p0z + BREP_VKFILLET_V2_COORD_BOUND) > BREP_VKFILLET_V2_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkfillet_check_qnorm(n1x, n1y, n1z, s1, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkfillet_check_qnorm(n2x, n2y, n2z, s2, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkfillet_check_qnorm(n3x, n3y, n3z, s3, q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (r < 1LL) return BREP_ERR_DEGENERATE;
  if (r > BREP_VKFILLET_V2_COORD_BOUND_I) return BREP_ERR_DEGENERATE;
  if (((u64)cvx + 1ULL) > 2ULL) return BREP_ERR_DEGENERATE;
  if (cvx == 0LL) return BREP_ERR_DEGENERATE;
  i64 w1x = n2y * n3z - n2z * n3y;
  i64 w1y = n2z * n3x - n2x * n3z;
  i64 w1z = n2x * n3y - n2y * n3x;
  i64 det = n1x * w1x + n1y * w1y + n1z * w1z;
  if (det == 0LL) return BREP_ERR_DEGENERATE;
  i64 w2x = n3y * n1z - n3z * n1y;
  i64 w2y = n3z * n1x - n3x * n1z;
  i64 w2z = n3x * n1y - n3y * n1x;
  i64 w3x = n1y * n2z - n1z * n2y;
  i64 w3y = n1z * n2x - n1x * n2z;
  i64 w3z = n1x * n2y - n1y * n2x;
  i64 e1 = (0LL - cvx) * q * r * s1;
  i64 e2 = (0LL - cvx) * q * r * s2;
  i64 e3 = (0LL - cvx) * q * r * s3;
  i64 ox = e1 * w1x + e2 * w2x + e3 * w3x;
  i64 oy = e1 * w1y + e2 * w2y + e3 * w3y;
  i64 oz = e1 * w1z + e2 * w2z + e3 * w3z;
  i64 denom = det;
  i64 cx = denom * p0x + ox;
  i64 cy = denom * p0y + oy;
  i64 cz = denom * p0z + oz;
  if (det < 0LL) {
    denom = 0LL - det;
    cx = denom * p0x - ox;
    cy = denom * p0y - oy;
    cz = denom * p0z - oz;
  }
  i64 k = cvx * r * denom;
  out->surf_kind = BREP_VKFILLET_SURF_SPHERE;
  out->orient    = cvx;
  out->radius    = r;
  out->norm_q    = q;
  out->r_sq      = q * r * r;
  out->denom     = denom;
  out->cx        = cx;
  out->cy        = cy;
  out->cz        = cz;
  out->p1x       = s1 * cx + k * n1x;
  out->p1y       = s1 * cy + k * n1y;
  out->p1z       = s1 * cz + k * n1z;
  out->p1_denom  = denom * s1;
  out->p2x       = s2 * cx + k * n2x;
  out->p2y       = s2 * cy + k * n2y;
  out->p2z       = s2 * cz + k * n2z;
  out->p2_denom  = denom * s2;
  out->p3x       = s3 * cx + k * n3x;
  out->p3y       = s3 * cy + k * n3y;
  out->p3z       = s3 * cz + k * n3z;
  out->p3_denom  = denom * s3;
  out->det_raw   = det;
  out->cert_ok   = 1ULL;
  out->pad0      = 0ULL;
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Stage V5b Rolling-Ball Fillet C0 module (`31` fns). -/
def brepVKernelFilletMod : Module :=
  { fns := brepVKernelFillet_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelFillet
