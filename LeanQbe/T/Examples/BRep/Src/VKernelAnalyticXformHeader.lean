/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader

/-!
# Stage P2 `NativeBRepVKernelAnalyticXform` LP64 ABI-Locked Header
  (`BRep/Src/VKernelAnalyticXformHeader.lean`)

Data-pure C0 header (`brep_vkax_types.h`) defining all LP64 `_Static_assert`-locked structs
and overflow-safe constants for the Verified Analytic Rigid Transform & Polyhedral-to-Analytic
Promotion Engine, byte-for-byte ABI-compatible with:
* `BRep/Src/VKernelAnalyticBoolHeader.lean` (`BrepVkabSurf`, `BrepVkabCsgNode`,
  `BrepVkabSolidDesc`, `BrepVkabShellHdr`, `BrepVkabShellBufs`, `BrepVkabStep*`),
* `BRep/Src/XformProd.lean` (`BrepXformMat3`),
* `BRep/Src/Bsp3D.lean` (`BrepBsp3DNode`),
* `BRep/Src/VKernelPoly.lean` (`VkPolyVert`, `VkPolySurf`, `VkPolyFace`, `VkPolyLoop`,
  `VkPolyHe`, `VkPolyShellHdr`, `VkPolyShellBufs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

@[expose] public section

c0_header! "brep_vkax_types.h" "
#ifndef LEANQBE_BREP_VKAX_TYPES_H
#define LEANQBE_BREP_VKAX_TYPES_H

#include \"brep_vkab_types.h\"

/* Exact overflow-safe bounds matching Ref/VKernelAnalyticXform.lean. */
#define BREP_VKAX_MAT_SCALE_MAX    1024ULL
#define BREP_VKAX_MAT_ENTRY_BOUND  1024ULL
#define BREP_VKAX_MAT_ENTRY_SPAN   2048ULL
#define BREP_VKAX_STEP_COORD_BOUND 16384000000ULL
#define BREP_VKAX_STEP_COORD_SPAN  32768000000ULL
#define BREP_VKAX_STEP_DIR_BOUND   1073741824ULL
#define BREP_VKAX_STEP_DIR_SPAN    2147483648ULL
#define BREP_VKAX_SLAB_BOUND       281474976710656ULL
#define BREP_VKAX_SLAB_SPAN        562949953421312ULL
#define BREP_VKAX_BSP_COORD_BOUND  262144ULL
#define BREP_VKAX_BSP_COORD_SPAN   524288ULL
#define BREP_VKAX_BSP_D_BOUND      274877906944ULL
#define BREP_VKAX_BSP_D_SPAN       549755813888ULL
#define BREP_VKAX_MAX_BSP_NODES    50ULL

/* 128-byte exact orthogonal rigid/mirror matrix (BYTE-FOR-BYTE ABI match with BrepXformMat3!). */
typedef struct {
  i64 m[9];     /* offset 0..71:  row-major 3x3 integer matrix M (|m[i]| <= 1024) */
  i64 s;        /* offset 72:     positive common scale denominator (1 <= s <= 1024) */
  i64 tx;       /* offset 80:     integer translation x (|tx| <= 16384) */
  i64 ty;       /* offset 88:     integer translation y (|ty| <= 16384) */
  i64 tz;       /* offset 96:     integer translation z (|tz| <= 16384) */
  i64 det_sign; /* offset 104:    +1 rigid, -1 mirror, 0 unset */
  i64 pad0;     /* offset 112 */
  i64 pad1;     /* offset 120 */
} BrepVkaxMat3;
_Static_assert(sizeof(BrepVkaxMat3) == 128, \"BrepVkaxMat3 128B\");
_Static_assert(offsetof(BrepVkaxMat3, s) == 72, \"BrepVkaxMat3.s\");
_Static_assert(offsetof(BrepVkaxMat3, tx) == 80, \"BrepVkaxMat3.tx\");
_Static_assert(offsetof(BrepVkaxMat3, det_sign) == 104, \"BrepVkaxMat3.det_sign\");

/* 48-byte writable CSG output bundle (surfs + nodes + out_sol). */
typedef struct {
  BrepVkabSurf      *surfs;     /* offset 0  */
  u64                surfs_cap; /* offset 8  */
  BrepVkabCsgNode   *nodes;     /* offset 16 */
  u64                nodes_cap; /* offset 24 */
  BrepVkabSolidDesc *out_sol;   /* offset 32 */
  u64                pad;       /* offset 40 */
} BrepVkaxCsgOut;
_Static_assert(sizeof(BrepVkaxCsgOut) == 48, \"BrepVkaxCsgOut 48B\");
_Static_assert(offsetof(BrepVkaxCsgOut, out_sol) == 32, \"BrepVkaxCsgOut.out_sol\");

/* 192-byte writable mirror of BrepVkabShellBufs (byte-for-byte ABI lock!). */
typedef struct {
  BrepVkabStepVert   *verts;         /* offset 0   */
  u64                 verts_cap;     /* offset 8   */
  BrepVkabSurf       *surfs;         /* offset 16  */
  u64                 surfs_cap;     /* offset 24  */
  BrepVkabStepCtrlPt *ctrl_pts;      /* offset 32  */
  u64                 ctrl_cap;      /* offset 40  */
  BrepVkabStepKnot   *knots;         /* offset 48  */
  u64                 knots_cap;     /* offset 56  */
  BrepVkabStepPt2    *pcurve_pts;    /* offset 64  */
  u64                 pcurve_pt_cap; /* offset 72  */
  BrepVkabStepPcurve *pcurves;       /* offset 80  */
  u64                 pcurves_cap;   /* offset 88  */
  BrepVkabStepEdge   *edges;         /* offset 96  */
  u64                 edges_cap;     /* offset 104 */
  BrepVkabStepHe     *hes;           /* offset 112 */
  u64                 hes_cap;       /* offset 120 */
  BrepVkabStepLoop   *loops;         /* offset 128 */
  u64                 loops_cap;     /* offset 136 */
  BrepVkabFace       *faces;         /* offset 144 */
  u64                 faces_cap;     /* offset 152 */
  BrepVkabStepShell  *shells;        /* offset 160 */
  u64                 shells_cap;    /* offset 168 */
  BrepVkabStepSolid  *solids;        /* offset 176 */
  u64                 solids_cap;    /* offset 184 */
} BrepVkaxShellMutBufs;
_Static_assert(sizeof(BrepVkaxShellMutBufs) == 192, \"BrepVkaxShellMutBufs 192B\");
_Static_assert(offsetof(BrepVkaxShellMutBufs, edges) == 96, \"BrepVkaxShellMutBufs.edges\");
_Static_assert(offsetof(BrepVkaxShellMutBufs, solids) == 176, \"BrepVkaxShellMutBufs.solids\");

/* 64-byte byte-for-byte mirror of BrepBsp3DNode. */
typedef struct {
  i64 a;         /* offset 0  */
  i64 b;         /* offset 8  */
  i64 c;         /* offset 16 */
  i64 d;         /* offset 24 */
  u64 is_leaf;   /* offset 32 */
  u64 solid;     /* offset 40 */
  u64 child_neg; /* offset 48 */
  u64 child_pos; /* offset 56 */
} BrepVkaxBspNode;
_Static_assert(sizeof(BrepVkaxBspNode) == 64, \"BrepVkaxBspNode 64B\");
_Static_assert(offsetof(BrepVkaxBspNode, is_leaf) == 32, \"BrepVkaxBspNode.is_leaf\");
_Static_assert(offsetof(BrepVkaxBspNode, child_pos) == 56, \"BrepVkaxBspNode.child_pos\");

/* Byte-for-byte mirrors of VKernelPoly VkPolyShell structs. */
typedef struct { i64 x; i64 y; i64 z; i64 w; } BrepVkaxPolyVert;
_Static_assert(sizeof(BrepVkaxPolyVert) == 32, \"BrepVkaxPolyVert 32B\");

typedef struct {
  u64 kind; i64 p0; i64 p1; i64 p2; i64 p3; i64 orient; u64 tag0; u64 tag1;
} BrepVkaxPolySurf;
_Static_assert(sizeof(BrepVkaxPolySurf) == 64, \"BrepVkaxPolySurf 64B\");

typedef struct {
  u64 surf_id; u64 first_loop; u64 n_loops; u64 topo_tag;
} BrepVkaxPolyFace;
_Static_assert(sizeof(BrepVkaxPolyFace) == 32, \"BrepVkaxPolyFace 32B\");

typedef struct {
  u64 face_id; u64 first_he; u64 n_hes; u64 is_hole;
} BrepVkaxPolyLoop;
_Static_assert(sizeof(BrepVkaxPolyLoop) == 32, \"BrepVkaxPolyLoop 32B\");

typedef struct {
  u64 v0; u64 v1; u64 twin; u64 next; u64 prev; u64 loop_id;
} BrepVkaxPolyHe;
_Static_assert(sizeof(BrepVkaxPolyHe) == 48, \"BrepVkaxPolyHe 48B\");

typedef struct {
  u64 n_verts; u64 n_surfs; u64 n_faces; u64 n_loops;
  u64 n_hes; i64 scale_den; u64 n_shells; u64 flags;
} BrepVkaxPolyShellHdr;
_Static_assert(sizeof(BrepVkaxPolyShellHdr) == 64, \"BrepVkaxPolyShellHdr 64B\");

typedef struct {
  const BrepVkaxPolyVert *verts;     u64 verts_cap;
  const BrepVkaxPolySurf *surfs;     u64 surfs_cap;
  const BrepVkaxPolyFace *faces;     u64 faces_cap;
  const BrepVkaxPolyLoop *loops;     u64 loops_cap;
  const BrepVkaxPolyHe   *hes;       u64 hes_cap;
} BrepVkaxPolyShellBufs;
_Static_assert(sizeof(BrepVkaxPolyShellBufs) == 80, \"BrepVkaxPolyShellBufs 80B\");

/* 48-byte input bundle for brep_vkax_promote_poly_to_csg. */
typedef struct {
  const BrepVkaxPolyShellHdr  *sh_hdr;    /* offset 0:  optional (may be NULL) */
  const BrepVkaxPolyShellBufs *sh_bufs;   /* offset 8:  required iff sh_hdr != NULL */
  const BrepVkaxBspNode       *bsp_nodes; /* offset 16: required non-NULL */
  u64                          n_nodes;   /* offset 24: 1..50 */
  u64                          grid_den;  /* offset 32: 1..1000000 */
  u64                          pad;       /* offset 40 */
} BrepVkaxPromoteCsgIn;
_Static_assert(sizeof(BrepVkaxPromoteCsgIn) == 48, \"BrepVkaxPromoteCsgIn 48B\");
_Static_assert(offsetof(BrepVkaxPromoteCsgIn, bsp_nodes) == 16, \"PromoteCsgIn.bsp_nodes\");

/* 32-byte input bundle for brep_vkax_promote_poly_shell. */
typedef struct {
  const BrepVkaxPolyShellHdr  *sh_hdr;          /* offset 0  */
  const BrepVkaxPolyShellBufs *sh_bufs;         /* offset 8  */
  u64                         *he_edge_scratch; /* offset 16 */
  u64                          he_edge_cap;     /* offset 24 */
} BrepVkaxPromoteShellIn;
_Static_assert(sizeof(BrepVkaxPromoteShellIn) == 32, \"BrepVkaxPromoteShellIn 32B\");
_Static_assert(offsetof(BrepVkaxPromoteShellIn, he_edge_cap) == 24, \"PromoteShellIn.cap\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
