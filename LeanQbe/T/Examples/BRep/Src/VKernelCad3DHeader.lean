/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader

/-!
# Wave G4 `NativeBRepVKernelCad3D` LP64 ABI-Locked Header
  (`BRep/Src/VKernelCad3DHeader.lean`)

Data-pure C0 header (`brep_vkcad3d_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants for the Verified Constructive 3D Collins CAD Constructor and Verified Host-Glue
Replacements, wire-compatible byte-for-byte with:
* `BRep/Src/Header.lean` (`brep_types.h`),
* `BRep/Src/AnalyticTotal.lean` (`brep_analytic_total_types.h`),
* `BRep/Src/VKernelAnalyticBoolHeader.lean` (`brep_vkab_types.h`),
* `BRep/Src/VKernelPoly.lean` (`VkPolyShell*`), `BRep/Src/Bsp3D.lean` (`BrepBsp3DNode`),
  and `BRep/Src/PolyBoolTotal.lean` (`BrepPbt*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCad3D

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkcad3d_types.h" "
#ifndef LEANQBE_BREP_VKCAD3D_TYPES_H
#define LEANQBE_BREP_VKCAD3D_TYPES_H

#include \"brep_vkab_types.h\"

/* Exact overflow-safe bounds matching Ref/VKernelCad3D.lean. */
#define BREP_VKCAD3D_COORD_BOUND      16384ULL
#define BREP_VKCAD3D_COORD_SPAN       32768ULL
#define BREP_VKCAD3D_MAX_Q            4ULL
#define BREP_VKCAD3D_SCALED_BOUND     65536ULL
#define BREP_VKCAD3D_SCALED_SPAN      131072ULL
#define BREP_VKCAD3D_Z_ROOT_BOUND     16383ULL
#define BREP_VKCAD3D_Z_ROOT_SPAN      32766ULL
#define BREP_VKCAD3D_Z_INF            16384LL
#define BREP_VKCAD3D_MAX_DEN          1048576ULL
#define BREP_VKCAD3D_MAX_NUM          1099511627776ULL
#define BREP_VKCAD3D_MAX_SURFS_PROJ   64ULL
#define BREP_VKCAD3D_MAX_EVENTS       2048ULL
#define BREP_VKCAD3D_MAX_FIBERS       2048ULL
#define BREP_VKCAD3D_MAX_Y_PER_FIBER  256ULL
#define BREP_VKCAD3D_MAX_ZROOTS       256ULL
#define BREP_VKCAD3D_MAX_BASE         4096ULL
#define BREP_VKCAD3D_MAX_CELLS        16384ULL
#define BREP_VKCAD3D_MAX_ADJS         16384ULL
#define BREP_VKCAD3D_MAX_SHEETS       16384ULL
#define BREP_VKCAD3D_MAX_BRANCHES     4096ULL
#define BREP_VKCAD3D_MAX_SECTORS      16384ULL
#define BREP_VKCAD3D_MAX_VERTS        4096ULL
#define BREP_VKCAD3D_MAX_INCIDS       16384ULL
#define BREP_VKCAD3D_MAX_POLY         16384ULL
#define BREP_VKCAD3D_MAX_LOOPS2D      256ULL
#define BREP_VKCAD3D_MAX_SEGS2D       4096ULL
#define BREP_VKCAD3D_SLAB_BOUND       1125899906842624ULL /* 2^50 */
#define BREP_VKCAD3D_SLAB_SPAN        2251799813685248ULL /* 2^51 */

#define BREP_VKCAD3D_EVAL_ERR         2LL
#define BREP_VKCAD3D_CTX_ACTIVE       1ULL

/* Primitive kinds for exact closed-form convex containment. */
#define BREP_VKCAD3D_PRIM_BOX         0ULL
#define BREP_VKCAD3D_PRIM_CYLINDER    1ULL
#define BREP_VKCAD3D_PRIM_CONE        2ULL
#define BREP_VKCAD3D_PRIM_SPHERE      3ULL
#define BREP_VKCAD3D_PRIM_TORUS       4ULL

/* 2D loop segment kinds. */
#define BREP_VKCAD3D_SEG_LINE         0ULL
#define BREP_VKCAD3D_SEG_ARC          1ULL
#define BREP_VKCAD3D_SEG_CIRCLE       2ULL

/* ============================================================================
 * 1. Exact Rational 3D Point & Stage-1 Projection Event Structs
 * ============================================================================ */

/* 32-byte exact rational 3D point (x_q / q, y_q / q, z_q / q), 1 <= q <= 4. */
typedef struct {
  i64 x_q; /* offset 0  */
  i64 y_q; /* offset 8  */
  i64 z_q; /* offset 16 */
  u64 q;   /* offset 24: denominator in [1, 4] */
} BrepVkcad3dRatPt3;
_Static_assert(sizeof(BrepVkcad3dRatPt3) == 32, \"BrepVkcad3dRatPt3 32B\");
_Static_assert(offsetof(BrepVkcad3dRatPt3, q) == 24, \"BrepVkcad3dRatPt3.q\");

/* 32-byte exact rational 1D x-event (num / den, den in [1, 2^20]). */
typedef struct {
  i64 num;      /* offset 0  */
  u64 den;      /* offset 8  */
  u64 src_mask; /* offset 16: bit 0 = solid A, bit 1 = solid B */
  u64 kind;     /* offset 24: 0=CENTER/PLANE, 1=SILHOUETTE, 2=RADICAL, 3=EXTRA */
} BrepVkcad3dRatEvent;
_Static_assert(sizeof(BrepVkcad3dRatEvent) == 32, \"BrepVkcad3dRatEvent 32B\");
_Static_assert(offsetof(BrepVkcad3dRatEvent, kind) == 24, \"BrepVkcad3dRatEvent.kind\");

/* 48-byte pairwise z-projection summary. */
typedef struct {
  i64 a2;            /* offset 0:  world z^2 coeff of surf A (0 for plane) */
  i64 b2;            /* offset 8:  world z^2 coeff of surf B (0 for plane) */
  u64 n_emitted;     /* offset 16: number of x-events emitted for (A, B) */
  u64 has_rad_plane; /* offset 24: 1 iff exact rational radical-plane x-event emitted */
  i64 rad_num;       /* offset 32: radical plane x numerator */
  u64 rad_den;       /* offset 40: radical plane x denominator (>= 1) */
} BrepVkcad3dProjInfo;
_Static_assert(sizeof(BrepVkcad3dProjInfo) == 48, \"BrepVkcad3dProjInfo 48B\");
_Static_assert(offsetof(BrepVkcad3dProjInfo, rad_den) == 40, \"BrepVkcad3dProjInfo.rad_den\");

/* 48-byte Stage-1 rational x-event collection & sort/dedup buffer. */
typedef struct {
  BrepVkcad3dRatEvent *events;   /* offset 0  */
  u64                  cap;      /* offset 8  */
  u64                  count;    /* offset 16 */
  BrepVkcad3dProjInfo *proj_tmp; /* offset 24: caller 1-slot scratch */
  u64                  pad0;     /* offset 32 */
  u64                  pad1;     /* offset 40 */
} BrepVkcad3dEventBuf;
_Static_assert(sizeof(BrepVkcad3dEventBuf) == 48, \"BrepVkcad3dEventBuf 48B\");
_Static_assert(offsetof(BrepVkcad3dEventBuf, proj_tmp) == 24, \"BrepVkcad3dEventBuf.proj_tmp\");

/* ============================================================================
 * 2. Stage-2 1D->2D Base Cell Complex & Stage-3 2D->3D Stack Lifting Structs
 * ============================================================================ */

/* 32-byte 1D x-fiber descriptor for 1D->2D base complex construction. */
typedef struct {
  i64        sx_q;   /* offset 0:  exact q=2 x-sample (|sx_q| <= 32768) */
  u64        dim_x;  /* offset 8:  1=open x-interval (even), 0=x-event (odd) */
  const i64 *y_vals; /* offset 16: strictly increasing integer y-sections in [-16383,16383] */
  u64        n_y;    /* offset 24: number of y-sections (<= 256) */
} BrepVkcad3dFiber2DIn;
_Static_assert(sizeof(BrepVkcad3dFiber2DIn) == 32, \"BrepVkcad3dFiber2DIn 32B\");
_Static_assert(offsetof(BrepVkcad3dFiber2DIn, n_y) == 24, \"BrepVkcad3dFiber2DIn.n_y\");

/* 48-byte exact rational 2D base-cell interior sample point (sx_q/q, sy_q/q). */
typedef struct {
  i64 sx_q;      /* offset 0  */
  i64 sy_q;      /* offset 8  */
  u64 q;         /* offset 16: 2 */
  u64 fiber_idx; /* offset 24 */
  u64 y_pos;     /* offset 32: 0 .. 2*n_y */
  u64 dim2;      /* offset 40: 0, 1, or 2 */
} BrepVkcad3dBaseSample2D;
_Static_assert(sizeof(BrepVkcad3dBaseSample2D) == 48, \"BrepVkcad3dBaseSample2D 48B\");
_Static_assert(offsetof(BrepVkcad3dBaseSample2D, dim2) == 40, \"BrepVkcad3dBaseSample2D.dim2\");

/* 16-byte z-section root entry over a 2D base cell. */
typedef struct {
  i64 z_val;   /* offset 0: integer z-root in [-16383, 16383] */
  u64 surf_id; /* offset 8: supporting analytic surface id (< 2^32) */
} BrepVkcad3dZRoot;
_Static_assert(sizeof(BrepVkcad3dZRoot) == 16, \"BrepVkcad3dZRoot 16B\");
_Static_assert(offsetof(BrepVkcad3dZRoot, surf_id) == 8, \"BrepVkcad3dZRoot.surf_id\");

/* 16-byte per-base-cell z-root slice descriptor. */
typedef struct {
  const BrepVkcad3dZRoot *roots;   /* offset 0 */
  u64                     n_roots; /* offset 8: <= 256 */
} BrepVkcad3dZStackIn;
_Static_assert(sizeof(BrepVkcad3dZStackIn) == 16, \"BrepVkcad3dZStackIn 16B\");

/* 112-byte Stage-3 cylindrical stack lifting context. */
typedef struct {
  const BrepVkabSolidDesc       *solid_a;        /* offset 0   */
  const BrepVkabSolidDesc       *solid_b;        /* offset 8   */
  BrepAtotalBaseCell2D          *base;           /* offset 16  */
  const BrepVkcad3dBaseSample2D *samples;        /* offset 24  */
  u64                            n_base;         /* offset 32  */
  const BrepVkcad3dZStackIn     *z_stacks;       /* offset 40  */
  BrepAtotalCadCell3            *cells3;         /* offset 48  */
  u64                            cells_cap;      /* offset 56  */
  i64                           *csg_scratch;    /* offset 64  */
  u64                            scratch_cap;    /* offset 72  */
  BrepVkcad3dRatPt3             *pt_tmp;         /* offset 80  */
  i64                           *sgn_tmp;        /* offset 88: 2-slot [sa, sb] */
  u64                            last_stack_len; /* offset 96: OUT from lift_one_stack */
  u64                            pad;            /* offset 104 */
} BrepVkcad3dLiftCtx;
_Static_assert(sizeof(BrepVkcad3dLiftCtx) == 112, \"BrepVkcad3dLiftCtx 112B\");
_Static_assert(offsetof(BrepVkcad3dLiftCtx, last_stack_len) == 96, \"LiftCtx.last_stack_len\");

/* 96-byte Stage-3 adjacency & separating-sheet output bundle. */
typedef struct {
  BrepAtotalCadAdj       *adjs;           /* offset 0  */
  u64                     adjs_cap;       /* offset 8  */
  u64                     n_adjs;         /* offset 16 */
  BrepAtotalSheet        *sheets;         /* offset 24 */
  u64                     sheets_cap;     /* offset 32 */
  u64                     n_sheets;       /* offset 40 */
  const BrepAtotalCadAdj *extra_adjs;     /* offset 48 */
  u64                     n_extra_adjs;   /* offset 56 */
  const BrepAtotalSheet  *extra_sheets;   /* offset 64 */
  u64                     n_extra_sheets; /* offset 72 */
  u64                     pad0;           /* offset 80 */
  u64                     pad1;           /* offset 88 */
} BrepVkcad3dAdjSheetOut;
_Static_assert(sizeof(BrepVkcad3dAdjSheetOut) == 96, \"BrepVkcad3dAdjSheetOut 96B\");
_Static_assert(offsetof(BrepVkcad3dAdjSheetOut, n_extra_sheets) == 72, \"AdjSheetOut.n_ex_sh\");

/* 112-byte Stage-4 regularization / pinch / vertex-star input view. */
typedef struct {
  const BrepAtotalCadAdj    *adjs;       /* offset 0   */
  u64                        n_adjs;     /* offset 8   */
  const BrepAtotalSheet     *sheets;     /* offset 16  */
  u64                        n_sheets;   /* offset 24  */
  const BrepAtotalBranch    *branches;   /* offset 32  */
  u64                        n_branches; /* offset 40  */
  const BrepAtotalJetSector *sectors;    /* offset 48  */
  u64                        n_sectors;  /* offset 56  */
  const BrepAtotalVertStar  *verts;      /* offset 64  */
  u64                        n_verts;    /* offset 72  */
  const BrepAtotalVertIncid *incids;     /* offset 80  */
  u64                        n_incids;   /* offset 88  */
  u64                        op;         /* offset 96: 0=UNION, 1=INTER, 2=DIFF */
  u64                        pad;        /* offset 104 */
} BrepVkcad3dRegIn;
_Static_assert(sizeof(BrepVkcad3dRegIn) == 112, \"BrepVkcad3dRegIn 112B\");
_Static_assert(offsetof(BrepVkcad3dRegIn, op) == 96, \"BrepVkcad3dRegIn.op\");

/* 64-byte Stage-4 regularization / boundary / pinch output bundle. */
typedef struct {
  BrepAtotalBndFace   *bnd_faces;    /* offset 0  */
  u64                  bnd_cap;      /* offset 8  */
  u64                  n_bnd;        /* offset 16 */
  BrepAtotalPinchTwin *twins;        /* offset 24 */
  u64                  twins_cap;    /* offset 32 */
  u64                  n_twins;      /* offset 40 */
  u64                  n_killed_low; /* offset 48 */
  u64                  pad;          /* offset 56 */
} BrepVkcad3dRegOut;
_Static_assert(sizeof(BrepVkcad3dRegOut) == 64, \"BrepVkcad3dRegOut 64B\");
_Static_assert(offsetof(BrepVkcad3dRegOut, n_killed_low) == 48, \"RegOut.n_killed_low\");

/* 128-byte Stage-4 end-to-end constructive 3D Collins CAD pipeline context. */
typedef struct {
  const BrepVkcad3dFiber2DIn *fibers;      /* offset 0   */
  u64                         n_fibers;    /* offset 8   */
  BrepVkcad3dLiftCtx         *lift_ctx;    /* offset 16  */
  BrepVkcad3dAdjSheetOut     *as_out;      /* offset 24  */
  BrepVkcad3dRegIn           *reg_in;      /* offset 32  */
  BrepVkcad3dRegOut          *reg_out;     /* offset 40  */
  BrepVkcad3dBaseSample2D    *samples_buf; /* offset 48  */
  u64                         base_cap;    /* offset 56  */
  u64                         n_base_out;  /* offset 64  */
  u64                         n_cells_out; /* offset 72  */
  u64                         op;          /* offset 80  */
  BrepVkcad3dEventBuf        *ev_buf;      /* offset 88: optional Stage-1 buffer */
  const BrepVkcad3dRatEvent  *extra_ev;    /* offset 96  */
  u64                         n_extra_ev;  /* offset 104 */
  u64                         flags;       /* offset 112: 1 = active */
  u64                         pad;         /* offset 120 */
} BrepVkcad3dPipelineCtx;
_Static_assert(sizeof(BrepVkcad3dPipelineCtx) == 128, \"BrepVkcad3dPipelineCtx 128B\");
_Static_assert(offsetof(BrepVkcad3dPipelineCtx, flags) == 112, \"PipelineCtx.flags\");

/* ============================================================================
 * 3. Gap-4a Verified Host-Glue Replacement Structs
 * ============================================================================ */

/* 192-byte exact integer analytic primitive descriptor for closed-form containment. */
typedef struct {
  u64 kind;        /* offset 0:   0=BOX, 1=CYLINDER, 2=CONE, 3=SPHERE, 4=TORUS */
  u64 frame_scale; /* offset 8:   s in [1, 1024] */
  i64 cx;          /* offset 16  */
  i64 cy;          /* offset 24  */
  i64 cz;          /* offset 32  */
  i64 ux;          /* offset 40  */
  i64 uy;          /* offset 48  */
  i64 uz;          /* offset 56  */
  i64 vx;          /* offset 64  */
  i64 vy;          /* offset 72  */
  i64 vz;          /* offset 80  */
  i64 wx;          /* offset 88  */
  i64 wy;          /* offset 96  */
  i64 wz;          /* offset 104 */
  i64 r1;          /* offset 112: R (cyl/sph/torus) or cone radial slope */
  i64 r2;          /* offset 120: cone axial slope or torus minor r < R */
  i64 z0;          /* offset 128: axial lower bound (unscaled integer) */
  i64 z1;          /* offset 136: axial upper bound (z0 < z1) */
  i64 bmin_x;      /* offset 144: exact conservative AABB min */
  i64 bmin_y;      /* offset 152 */
  i64 bmin_z;      /* offset 160 */
  i64 bmax_x;      /* offset 168: exact conservative AABB max */
  i64 bmax_y;      /* offset 176 */
  i64 bmax_z;      /* offset 184 */
} BrepVkcad3dPrimDesc;
_Static_assert(sizeof(BrepVkcad3dPrimDesc) == 192, \"BrepVkcad3dPrimDesc 192B\");
_Static_assert(offsetof(BrepVkcad3dPrimDesc, bmax_z) == 184, \"PrimDesc.bmax_z\");

/* Exact LP64 mirrors of VkPolyShell / BrepBsp3DNode / BrepPbt* for promote_poly_to_pbt. */
typedef struct { i64 x; i64 y; i64 z; i64 w; } BrepVkcad3dPolyVert;
_Static_assert(sizeof(BrepVkcad3dPolyVert) == 32, \"PolyVert 32B\");

typedef struct {
  u64 kind; i64 p0; i64 p1; i64 p2; i64 p3; i64 orient; u64 tag0; u64 tag1;
} BrepVkcad3dPolySurf;
_Static_assert(sizeof(BrepVkcad3dPolySurf) == 64, \"PolySurf 64B\");

typedef struct { u64 surf_id; u64 first_loop; u64 n_loops; u64 topo_tag; } BrepVkcad3dPolyFace;
_Static_assert(sizeof(BrepVkcad3dPolyFace) == 32, \"PolyFace 32B\");

typedef struct { u64 face_id; u64 first_he; u64 n_hes; u64 is_hole; } BrepVkcad3dPolyLoop;
_Static_assert(sizeof(BrepVkcad3dPolyLoop) == 32, \"PolyLoop 32B\");

typedef struct { u64 v0; u64 v1; u64 twin; u64 next; u64 prev; u64 loop_id; } BrepVkcad3dPolyHe;
_Static_assert(sizeof(BrepVkcad3dPolyHe) == 48, \"PolyHe 48B\");

typedef struct {
  u64 n_verts; u64 n_surfs; u64 n_faces; u64 n_loops;
  u64 n_hes; i64 scale_den; u64 n_shells; u64 flags;
} BrepVkcad3dPolyHdr;
_Static_assert(sizeof(BrepVkcad3dPolyHdr) == 64, \"PolyHdr 64B\");

typedef struct {
  const BrepVkcad3dPolyVert *verts; u64 verts_cap;
  const BrepVkcad3dPolySurf *surfs; u64 surfs_cap;
  const BrepVkcad3dPolyFace *faces; u64 faces_cap;
  const BrepVkcad3dPolyLoop *loops; u64 loops_cap;
  const BrepVkcad3dPolyHe   *hes;   u64 hes_cap;
} BrepVkcad3dPolyBufs;
_Static_assert(sizeof(BrepVkcad3dPolyBufs) == 80, \"PolyBufs 80B\");

typedef struct {
  i64 a; i64 b; i64 c; i64 d; u64 is_leaf; u64 solid; u64 child_neg; u64 child_pos;
} BrepVkcad3dBspNode;
_Static_assert(sizeof(BrepVkcad3dBspNode) == 64, \"BspNode 64B\");

typedef struct { u64 off; u64 len; u64 neg; u64 pad; } BrepVkcad3dPbtNum;
_Static_assert(sizeof(BrepVkcad3dPbtNum) == 32, \"PbtNum 32B\");

typedef struct {
  u64 *limbs; u64 len; u64 cap; BrepVkcad3dPbtNum *tmp;
} BrepVkcad3dPbtArena;
_Static_assert(sizeof(BrepVkcad3dPbtArena) == 32, \"PbtArena 32B\");

typedef struct {
  BrepVkcad3dPbtNum x; BrepVkcad3dPbtNum y; BrepVkcad3dPbtNum z; BrepVkcad3dPbtNum w;
} BrepVkcad3dPbtHomPt;
_Static_assert(sizeof(BrepVkcad3dPbtHomPt) == 128, \"PbtHomPt 128B\");

typedef struct {
  BrepVkcad3dPbtNum a; BrepVkcad3dPbtNum b; BrepVkcad3dPbtNum c; BrepVkcad3dPbtNum d;
} BrepVkcad3dPbtPlane;
_Static_assert(sizeof(BrepVkcad3dPbtPlane) == 128, \"PbtPlane 128B\");

typedef struct {
  u64 is_leaf; u64 solid; u64 plane_id; u64 child_neg; u64 child_pos;
  u64 pad0; u64 pad1; u64 pad2;
} BrepVkcad3dPbtBspNode;
_Static_assert(sizeof(BrepVkcad3dPbtBspNode) == 64, \"PbtBspNode 64B\");

typedef struct {
  u64 plane_id; u64 v_start; u64 v_count; u64 src_solid;
  u64 face_id; u64 flipped; u64 pad0; u64 pad1;
} BrepVkcad3dPbtPoly;
_Static_assert(sizeof(BrepVkcad3dPbtPoly) == 64, \"PbtPoly 64B\");

typedef struct {
  BrepVkcad3dPbtArena *arena;
  BrepVkcad3dPbtHomPt *verts;
  u64                  v_len;
  u64                  v_cap;
  BrepVkcad3dPbtNum   *eval_buf;
  u64                  eval_cap;
  BrepVkcad3dPbtPoly  *poly_tmp;
  u64                  pad;
} BrepVkcad3dPbtCtx;
_Static_assert(sizeof(BrepVkcad3dPbtCtx) == 64, \"PbtCtx 64B\");

/* 48-byte input bundle for brep_vkcad3d_promote_poly_to_pbt. */
typedef struct {
  const BrepVkcad3dPolyHdr  *sh_hdr;    /* offset 0  */
  const BrepVkcad3dPolyBufs *sh_bufs;   /* offset 8  */
  const BrepVkcad3dBspNode  *bsp_nodes; /* offset 16 */
  u64                        n_nodes;   /* offset 24 */
  u64                        solid_id;  /* offset 32: 0 or 1 */
  u64                        pad;       /* offset 40 */
} BrepVkcad3dPromoteIn;
_Static_assert(sizeof(BrepVkcad3dPromoteIn) == 48, \"PromoteIn 48B\");

/* 80-byte output bundle for brep_vkcad3d_promote_poly_to_pbt. */
typedef struct {
  BrepVkcad3dPbtCtx     *ctx;           /* offset 0  */
  BrepVkcad3dPbtPlane   *planes;        /* offset 8  */
  u64                    planes_cap;    /* offset 16 */
  u64                    n_planes;      /* offset 24: in/out */
  BrepVkcad3dPbtBspNode *pbt_nodes;     /* offset 32 */
  u64                    pbt_nodes_cap; /* offset 40 */
  BrepVkcad3dPbtPoly    *pbt_polys;     /* offset 48 */
  u64                    pbt_polys_cap; /* offset 56 */
  u64                    n_polys;       /* offset 64: out */
  u64                    pad;           /* offset 72 */
} BrepVkcad3dPromoteOut;
_Static_assert(sizeof(BrepVkcad3dPromoteOut) == 80, \"PromoteOut 80B\");

/* 80-byte exact integer 2D line/arc/circle segment descriptor. */
typedef struct {
  u64 kind;    /* offset 0:  0=LINE, 1=ARC, 2=FULL_CIRCLE */
  u64 loop_id; /* offset 8:  owning loop index */
  i64 x0;      /* offset 16: |x0| <= 16384 */
  i64 y0;      /* offset 24 */
  i64 x1;      /* offset 32 */
  i64 y1;      /* offset 40 */
  i64 cx;      /* offset 48: arc/circle center */
  i64 cy;      /* offset 56 */
  i64 r;       /* offset 64: positive integer radius (0 for LINE) */
  u64 ccw;     /* offset 72: 1=CCW, 0=CW */
} BrepVkcad3dSeg2D;
_Static_assert(sizeof(BrepVkcad3dSeg2D) == 80, \"BrepVkcad3dSeg2D 80B\");
_Static_assert(offsetof(BrepVkcad3dSeg2D, ccw) == 72, \"Seg2D.ccw\");

/* 32-byte exact 2D loop slice descriptor. */
typedef struct {
  u64 seg_start; /* offset 0  */
  u64 seg_count; /* offset 8  */
  u64 is_hole;   /* offset 16: 0=outer (loop 0), 1=hole (loop >= 1) */
  u64 pad;       /* offset 24 */
} BrepVkcad3dLoop2D;
_Static_assert(sizeof(BrepVkcad3dLoop2D) == 32, \"BrepVkcad3dLoop2D 32B\");

/* ============================================================================
 * 4. Group 5: Self-Contained Autonomous 3D Collins CAD Context (`112 B`)
 * ============================================================================ */

/* 112-byte caller-supplied workspace context for brep_vkcad3d_build_autonomous. */
typedef struct {
  BrepVkcad3dPipelineCtx *pipe_ctx;     /* offset 0   */
  BrepVkcad3dFiber2DIn   *fibers_buf;   /* offset 8   */
  u64                     fibers_cap;   /* offset 16  */
  i64                    *y_pool;       /* offset 24  */
  u64                     y_pool_cap;   /* offset 32  */
  u64                     y_pool_used;  /* offset 40:  OUT */
  BrepVkcad3dZStackIn    *z_stacks_buf; /* offset 48  */
  u64                     z_stacks_cap; /* offset 56  */
  BrepVkcad3dZRoot       *z_pool;       /* offset 64  */
  u64                     z_pool_cap;   /* offset 72  */
  u64                     z_pool_used;  /* offset 80:  OUT */
  i64                    *x_ints_buf;   /* offset 88  */
  u64                     x_ints_cap;   /* offset 96  */
  u64                     n_x_ints_out; /* offset 104: OUT */
} BrepVkcad3dAutoCtx;
_Static_assert(sizeof(BrepVkcad3dAutoCtx) == 112, \"BrepVkcad3dAutoCtx 112B\");
_Static_assert(offsetof(BrepVkcad3dAutoCtx, n_x_ints_out) == 104, \"AutoCtx.n_x_ints_out\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelCad3D
