/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
meta import LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
meta import LeanQbe.T.Examples.BRep.Src.AnalyticTotal

/-!
# Stage V4a `NativeBRepVKernelAnalyticBool` LP64 ABI-Locked Header
  (`BRep/Src/VKernelAnalyticBoolHeader.lean`)

Data-pure C0 header (`brep_vkab_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants for the Verified Total 3D Curved Analytic Boolean Engine, wire-compatible
byte-for-byte with:
* `BRep/Src/Header.lean` (`brep_types.h`),
* `BRep/Src/Dcel2DCert.lean` (`brep_dcel2d_cert_types.h`) & Stage V3 `BrepVkSsiSurf`,
* `BRep/Src/QuadricCsgProd.lean` (`brep_quadric_csg_prod_types.h`),
* `BRep/Src/AnalyticTotal.lean` (`brep_analytic_total_types.h`),
* Stage V4b `BRep/Src/StepExportV3.lean` (`BrepStepV3Desc` & all 11 sub-records).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkab_types.h" "
#ifndef LEANQBE_BREP_VKAB_TYPES_H
#define LEANQBE_BREP_VKAB_TYPES_H

#include \"brep_types.h\"
#include \"brep_dcel2d_cert_types.h\"
#include \"brep_quadric_csg_prod_types.h\"
#include \"brep_analytic_total_types.h\"

/* Exact overflow-safe bounds matching Ref/VKernelAnalyticBool.lean. */
#define BREP_VKAB_COORD_BOUND      16384ULL
#define BREP_VKAB_COORD_SPAN       32768ULL
#define BREP_VKAB_FRAME_SCALE_MAX  1024ULL
#define BREP_VKAB_RAY_DIR_BOUND    1024ULL
#define BREP_VKAB_RAY_DIR_SPAN     2048ULL
#define BREP_VKAB_MAX_COUNT        16384ULL
#define BREP_VKAB_MAX_NODES        256ULL
#define BREP_VKAB_MAX_HITS         256ULL
#define BREP_VKAB_MAX_SCALE_MUL    1000000ULL
#define BREP_VKAB_STEP_CONE_MAX_6  1570796ULL
#define BREP_VKAB_STEP_CONE_MAX_3  1570ULL
#define BREP_VKAB_STEP_MAX_FLAGS   3ULL
#define BREP_VKAB_STEP_DIR_MAX     1073741824LL

#define BREP_VKAB_EVAL_ERR         2LL

/* Analytic surface kinds (exact V3 BrepVkSsiSurf numbering). */
#define BREP_VKAB_SURF_PLANE       0u
#define BREP_VKAB_SURF_CYLINDER    1u
#define BREP_VKAB_SURF_CONE        2u
#define BREP_VKAB_SURF_SPHERE      3u
#define BREP_VKAB_SURF_TORUS       4u

/* StepExportV3 surface kinds (ISO 10303-42 V4b numbering: Cone=4, Sphere=3). */
#define BREP_VKAB_STEPV3_PLANE     1u
#define BREP_VKAB_STEPV3_CYLINDER  2u
#define BREP_VKAB_STEPV3_SPHERE    3u
#define BREP_VKAB_STEPV3_CONE      4u
#define BREP_VKAB_STEPV3_TORUS     5u

/* Edge curve kinds (exact StepExportV3 numbering). */
#define BREP_VKAB_CURVE_LINE        1u
#define BREP_VKAB_CURVE_CIRCLE      2u
#define BREP_VKAB_CURVE_ELLIPSE     3u
#define BREP_VKAB_CURVE_BSPLINE     4u
#define BREP_VKAB_CURVE_RAT_BSPLINE 5u

/* Non-recursive bottom-up CSG DAG node opcodes. */
#define BREP_VKAB_CSG_LEAF         0ULL
#define BREP_VKAB_CSG_UNION        1ULL
#define BREP_VKAB_CSG_INTER        2ULL
#define BREP_VKAB_CSG_DIFF         3ULL
#define BREP_VKAB_CSG_COMP         4ULL

/* CAD escalation bitmask flags. */
#define BREP_VKAB_ESC_HIGHER_JET   1ULL
#define BREP_VKAB_ESC_CUSP         2ULL
#define BREP_VKAB_ESC_COINCIDENT   4ULL
#define BREP_VKAB_ESC_TRIPLE_VERT  8ULL

/* Branch input flags. */
#define BREP_VKAB_BR_ACTIVE        1ULL
#define BREP_VKAB_BR_TANGENT       2ULL
#define BREP_VKAB_BR_CUSP          4ULL
#define BREP_VKAB_BR_COINCIDENT    8ULL

/* Signed 128-bit exact integer (two's complement hi*2^64 + lo). */
typedef struct {
  u64 lo; /* offset 0 */
  i64 hi; /* offset 8 */
} BrepVkabI128;
_Static_assert(sizeof(BrepVkabI128) == 16, \"BrepVkabI128 16B\");
_Static_assert(offsetof(BrepVkabI128, hi) == 8, \"BrepVkabI128.hi\");

/* 32-byte exact integer 3D point. */
typedef struct {
  i64 x;   /* offset 0  */
  i64 y;   /* offset 8  */
  i64 z;   /* offset 16 */
  u64 pad; /* offset 24 */
} BrepVkabPt3;
_Static_assert(sizeof(BrepVkabPt3) == 32, \"BrepVkabPt3 32B\");
_Static_assert(offsetof(BrepVkabPt3, z) == 16, \"BrepVkabPt3.z\");

/* 128-byte analytic surface (BYTE-FOR-BYTE ABI-identical to Stage V3 BrepVkSsiSurf!). */
typedef struct {
  u32 surf_id;     /* offset 0   */
  u32 kind;        /* offset 4:  0=PLANE, 1=CYL, 2=CONE, 3=SPHERE, 4=TORUS */
  u64 frame_scale; /* offset 8:  s in [1, 1024], U.U=V.V=W.W=s^2, det=s^3 */
  i64 cx;          /* offset 16  */
  i64 cy;          /* offset 24  */
  i64 cz;          /* offset 32  */
  i64 ux;          /* offset 40: ref_dir */
  i64 uy;          /* offset 48  */
  i64 uz;          /* offset 56  */
  i64 vx;          /* offset 64  */
  i64 vy;          /* offset 72  */
  i64 vz;          /* offset 80  */
  i64 wx;          /* offset 88: axis / normal */
  i64 wy;          /* offset 96  */
  i64 wz;          /* offset 104 */
  i64 r1;          /* offset 112: R (cyl/sph/torus) or cone radial slope */
  i64 r2;          /* offset 120: cone axial slope or torus minor r < R */
} BrepVkabSurf;
_Static_assert(sizeof(BrepVkabSurf) == 128, \"BrepVkabSurf 128B\");
_Static_assert(offsetof(BrepVkabSurf, frame_scale) == 8, \"BrepVkabSurf.frame_scale\");
_Static_assert(offsetof(BrepVkabSurf, wx) == 88, \"BrepVkabSurf.wx\");
_Static_assert(offsetof(BrepVkabSurf, r2) == 120, \"BrepVkabSurf.r2\");

/* 64-byte exact 128-bit world-space gradient + exact surface sign output. */
typedef struct {
  BrepVkabI128 gx;    /* offset 0  */
  BrepVkabI128 gy;    /* offset 16 */
  BrepVkabI128 gz;    /* offset 32 */
  i64          sign;  /* offset 48: -1, 0, +1 */
  u64          flags; /* offset 56: bit 0 = NONZERO_GRAD */
} BrepVkabGradOut;
_Static_assert(sizeof(BrepVkabGradOut) == 64, \"BrepVkabGradOut 64B\");
_Static_assert(offsetof(BrepVkabGradOut, sign) == 48, \"BrepVkabGradOut.sign\");

/* 64-byte bottom-up CSG DAG node (supports non-convex trimmed solids, cavities & tori). */
typedef struct {
  u64 op;         /* offset 0:  LEAF/UNION/INTER/DIFF/COMP */
  u64 left_idx;   /* offset 8:  surf_idx (LEAF) or child idx < i */
  u64 right_idx;  /* offset 16: inward (LEAF) or child idx < i */
  u64 has_slab;   /* offset 24: 1 iff finite axial slab [z_lo, z_hi] active */
  i64 z_lo;       /* offset 32: lower local axial bound (scaled by s) */
  i64 z_hi;       /* offset 40: upper local axial bound (scaled by s) */
  u64 pad0;       /* offset 48 */
  u64 pad1;       /* offset 56 */
} BrepVkabCsgNode;
_Static_assert(sizeof(BrepVkabCsgNode) == 64, \"BrepVkabCsgNode 64B\");
_Static_assert(offsetof(BrepVkabCsgNode, z_lo) == 32, \"BrepVkabCsgNode.z_lo\");

/* 32-byte solid descriptor (analytic surfaces + bottom-up CSG DAG). */
typedef struct {
  const BrepVkabSurf    *surfs;   /* offset 0  */
  u64                    n_surfs; /* offset 8  */
  const BrepVkabCsgNode *nodes;   /* offset 16 */
  u64                    n_nodes; /* offset 24 */
} BrepVkabSolidDesc;
_Static_assert(sizeof(BrepVkabSolidDesc) == 32, \"BrepVkabSolidDesc 32B\");
_Static_assert(offsetof(BrepVkabSolidDesc, n_nodes) == 24, \"BrepVkabSolidDesc.n_nodes\");

/* 64-byte exact integer ray query R(t) = origin + t * dir (t > 0). */
typedef struct {
  i64 px;  /* offset 0  */
  i64 py;  /* offset 8  */
  i64 pz;  /* offset 16 */
  i64 dx;  /* offset 24 */
  i64 dy;  /* offset 32 */
  i64 dz;  /* offset 40 */
  u64 pad0;/* offset 48 */
  u64 pad1;/* offset 56 */
} BrepVkabRayQuery;
_Static_assert(sizeof(BrepVkabRayQuery) == 64, \"BrepVkabRayQuery 64B\");

/* 64-byte certified exact rational ray-surface crossing witness t = t_num / t_den > 0. */
typedef struct {
  u64 surf_id;   /* offset 0:  index into surfs[] */
  u64 face_id;   /* offset 8:  trimmed face id */
  i64 t_num;     /* offset 16: > 0 */
  u64 t_den;     /* offset 24: >= 1, <= 1024 */
  i64 hit_x;     /* offset 32: exact unscaled integer hit coords (t_den*(hit_x - px) == t_num*dx) */
  i64 hit_y;     /* offset 40 */
  i64 hit_z;     /* offset 48 */
  u64 in_trim;   /* offset 56: 1 iff hit lies strictly inside trimmed face */
} BrepVkabRayHit;
_Static_assert(sizeof(BrepVkabRayHit) == 64, \"BrepVkabRayHit 64B\");
_Static_assert(offsetof(BrepVkabRayHit, in_trim) == 56, \"BrepVkabRayHit.in_trim\");

/* 48-byte 2D face-trim DCEL view (wire-compatible with Stage V3 / Dcel2DCert). */
typedef struct {
  const BrepDcel2DEuler *eu;      /* offset 0  */
  const BrepDcel2DHe    *hes;     /* offset 8  */
  u64                    he_cap;  /* offset 16 */
  const BrepDcel2DCycle *cycles;  /* offset 24 */
  u64                    cyc_cap; /* offset 32 */
  u64                    pad;     /* offset 40 */
} BrepVkabDcel2DView;
_Static_assert(sizeof(BrepVkabDcel2DView) == 48, \"BrepVkabDcel2DView 48B\");

/* 32-byte pairwise SSI branch summary for escalation detection. */
typedef struct {
  u64 branch_id;   /* offset 0  */
  u64 max_jet_ord; /* offset 8:  1..8 */
  u64 flags;       /* offset 16: ACTIVE | TANGENT | CUSP | COINCIDENT */
  u64 sector_deg;  /* offset 24 */
} BrepVkabSsiBranchIn;
_Static_assert(sizeof(BrepVkabSsiBranchIn) == 32, \"BrepVkabSsiBranchIn 32B\");

/* 32-byte vertex summary for escalation detection. */
typedef struct {
  u64 vert_id;      /* offset 0  */
  u64 surf_valence; /* offset 8:  >= 3 triggers triple-vertex CAD escalation */
  u64 vert_kind;    /* offset 16 */
  u64 flags;        /* offset 24 */
} BrepVkabVertIn;
_Static_assert(sizeof(BrepVkabVertIn) == 32, \"BrepVkabVertIn 32B\");

/* 64-byte open 3-cell witness point descriptor. */
typedef struct {
  u64         cell_id;      /* offset 0  */
  u64         is_unbounded; /* offset 8:  1 iff unbounded outer cell (cell 0) */
  u64         comp_id;      /* offset 16 */
  BrepVkabPt3 wit;          /* offset 24: exact integer witness point (32B) */
  u64         pad1;         /* offset 56 */
} BrepVkabCellWitness;
_Static_assert(sizeof(BrepVkabCellWitness) == 64, \"BrepVkabCellWitness 64B\");
_Static_assert(offsetof(BrepVkabCellWitness, wit) == 24, \"BrepVkabCellWitness.wit\");

/* 64-byte input face-patch incidence record (handles coincident same/opp-sense patches). */
typedef struct {
  u64 face_id;     /* offset 0  */
  u64 surf_id;     /* offset 8  */
  u64 cell_pos;    /* offset 16 */
  u64 cell_neg;    /* offset 24 */
  u64 orig_shell;  /* offset 32: 0=A, 1=B */
  u64 uv_loop_id;  /* offset 40 */
  i64 coinc_sense; /* offset 48: 0=unique, +1=same-sense dup, -1=opp-sense dup */
  u64 coinc_owner; /* offset 56: 0=primary kept rep, 1=redundant duplicate partner */
} BrepVkabPatchIn;
_Static_assert(sizeof(BrepVkabPatchIn) == 64, \"BrepVkabPatchIn 64B\");

/* 80-byte Fast-Path 3-cell complex builder input bundle. */
typedef struct {
  const BrepVkabSolidDesc   *solid_a;     /* offset 0  */
  const BrepVkabSolidDesc   *solid_b;     /* offset 8  */
  const BrepVkabCellWitness *witnesses;   /* offset 16 */
  u64                        n_cells;     /* offset 24 */
  const BrepVkabPatchIn     *patches;     /* offset 32 */
  u64                        n_patches;   /* offset 40 */
  i64                       *csg_scratch; /* offset 48 */
  u64                        scratch_cap; /* offset 56 */
  u64                        op;          /* offset 64: 0=UNION, 1=INTER, 2=DIFF */
  u64                        n_surfs_all; /* offset 72 */
} BrepVkabFastIn;
_Static_assert(sizeof(BrepVkabFastIn) == 80, \"BrepVkabFastIn 80B\");

/* 64-byte Fast-Path 3-cell complex builder output bundle (QuadricCsgProd ABI!). */
typedef struct {
  BrepQcsgCell      *cells;        /* offset 0  */
  u64                cells_cap;    /* offset 8  */
  BrepQcsgFacePatch *patches_out;  /* offset 16 */
  u64                patches_cap;  /* offset 24 */
  BrepQcsgOutFace   *bnd_faces;    /* offset 32 */
  u64                bnd_cap;      /* offset 40 */
  u64                n_bnd_faces;  /* offset 48 */
  u64                n_cancelled;  /* offset 56 */
} BrepVkabFastOut;
_Static_assert(sizeof(BrepVkabFastOut) == 64, \"BrepVkabFastOut 64B\");

/* 32-byte pinch decomposition output buffer (AnalyticTotal ABI!). */
typedef struct {
  BrepAtotalPinchTwin *twins;     /* offset 0  */
  u64                  twins_cap; /* offset 8  */
  u64                  n_twins;   /* offset 16 */
  u64                  n_sectors; /* offset 24 */
} BrepVkabPinchOut;
_Static_assert(sizeof(BrepVkabPinchOut) == 32, \"BrepVkabPinchOut 32B\");

/* 112-byte Total CAD Escalation input bundle (AnalyticTotal T2b ABI!). */
typedef struct {
  const BrepVkabSolidDesc    *solid_a;     /* offset 0   */
  const BrepVkabSolidDesc    *solid_b;     /* offset 8   */
  const BrepAtotalBaseCell2D *base;        /* offset 16  */
  u64                         n_base;      /* offset 24  */
  const BrepVkabCellWitness  *witnesses;   /* offset 32  */
  u64                         n_cells;     /* offset 40  */
  const BrepAtotalCadAdj     *adjs;        /* offset 48  */
  u64                         n_adjs;      /* offset 56  */
  const BrepAtotalSheet      *sheets;      /* offset 64  */
  u64                         n_sheets;    /* offset 72  */
  i64                        *csg_scratch; /* offset 80  */
  u64                         scratch_cap; /* offset 88  */
  u64                         op;          /* offset 96  */
  u64                         pad;         /* offset 104 */
} BrepVkabCadIn;
_Static_assert(sizeof(BrepVkabCadIn) == 112, \"BrepVkabCadIn 112B\");

/* 48-byte Total CAD Escalation output bundle (AnalyticTotal T2b ABI!). */
typedef struct {
  BrepAtotalCadCell3 *cells3;       /* offset 0  */
  u64                 cells_cap;    /* offset 8  */
  BrepAtotalBndFace  *bnd_faces;    /* offset 16 */
  u64                 bnd_cap;      /* offset 24 */
  u64                 n_bnd_faces;  /* offset 32 */
  u64                 n_killed_low; /* offset 40: lower-dim cells killed by regularization */
} BrepVkabCadOut;
_Static_assert(sizeof(BrepVkabCadOut) == 48, \"BrepVkabCadOut 48B\");

/* 48-byte triple/high-valence vertex-star verification view (AnalyticTotal ABI!). */
typedef struct {
  const BrepAtotalVertStar  *verts;      /* offset 0  */
  u64                        n_verts;    /* offset 8  */
  const BrepAtotalVertIncid *incids;     /* offset 16 */
  u64                        n_incids;   /* offset 24 */
  u64                        n_branches; /* offset 32 */
  u64                        pad;        /* offset 40 */
} BrepVkabStarView;
_Static_assert(sizeof(BrepVkabStarView) == 48, \"BrepVkabStarView 48B\");

/* 48-byte persistent topological naming lineage record. */
typedef struct {
  u64 src_solid;   /* offset 0:  0=A, 1=B, 2=SSI_DERIVED */
  u64 src_face;    /* offset 8:  parent face id */
  u64 ssi_partner; /* offset 16: partner surface/face id (or UINT64_MAX if none) */
  u64 branch_id;   /* offset 24: SSI branch id */
  u64 patch_id;    /* offset 32: unique split patch rank within (src_solid, src_face) */
  u64 orient_bit;  /* offset 40: 0=same sense, 1=flipped (DIFF tool / WR5 cavity) */
} BrepVkabTopoName;
_Static_assert(sizeof(BrepVkabTopoName) == 48, \"BrepVkabTopoName 48B\");

/* 32-byte lineage input descriptor for TopoName emission. */
typedef struct {
  const BrepVkabTopoName *src_entries; /* offset 0  */
  const u64              *is_void_arr; /* offset 8:  per-entry 0/1 cavity flag */
  u64                     n_entries;   /* offset 16 */
  u64                     pad;         /* offset 24 */
} BrepVkabLineageIn;
_Static_assert(sizeof(BrepVkabLineageIn) == 32, \"BrepVkabLineageIn 32B\");

/* ---- Exact LP64 mirrors of Stage V4b StepExportV3 structs (byte-for-byte ABI lock!) ---- */
typedef struct { i64 x_s; i64 y_s; i64 z_s; } BrepVkabStepVec3;
_Static_assert(sizeof(BrepVkabStepVec3) == 24, \"BrepVkabStepVec3 24B\");

typedef struct {
  BrepVkabStepVec3 orig;    /* offset 0  */
  BrepVkabStepVec3 ax;      /* offset 24 */
  BrepVkabStepVec3 ref_dir; /* offset 48 */
} BrepVkabStepFrame;
_Static_assert(sizeof(BrepVkabStepFrame) == 72, \"BrepVkabStepFrame 72B\");

typedef struct { u64 geom_vert_id; BrepVkabStepVec3 pt; } BrepVkabStepVert;
_Static_assert(sizeof(BrepVkabStepVert) == 32, \"BrepVkabStepVert 32B\");

typedef struct { BrepVkabStepVec3 pt; u64 w_s; } BrepVkabStepCtrlPt;
_Static_assert(sizeof(BrepVkabStepCtrlPt) == 32, \"BrepVkabStepCtrlPt 32B\");

typedef struct { i64 u_s; u64 mult; } BrepVkabStepKnot;
_Static_assert(sizeof(BrepVkabStepKnot) == 16, \"BrepVkabStepKnot 16B\");

typedef struct { i64 u_s; i64 v_s; } BrepVkabStepPt2;
_Static_assert(sizeof(BrepVkabStepPt2) == 16, \"BrepVkabStepPt2 16B\");

typedef struct {
  u32 face_id; u32 deg; u32 pt_start; u32 pt_cnt; u32 knot_start; u32 knot_cnt; u64 pad;
} BrepVkabStepPcurve;
_Static_assert(sizeof(BrepVkabStepPcurve) == 32, \"BrepVkabStepPcurve 32B\");

typedef struct {
  u32 geom_edge_id; u32 curve_kind; u32 v_start; u32 v_end;
  u32 he_pos; u32 he_neg; u32 bs_deg; u32 bs_ctrl_st; u32 bs_ctrl_cnt;
  u32 bs_knot_st; u32 bs_knot_cnt; u32 pc_start; u32 pc_cnt; u32 pad0;
  BrepVkabStepFrame frame;
  u64 param0_s; u64 param1_s;
} BrepVkabStepEdge;
_Static_assert(sizeof(BrepVkabStepEdge) == 144, \"BrepVkabStepEdge 144B\");
_Static_assert(offsetof(BrepVkabStepEdge, frame) == 56, \"BrepVkabStepEdge.frame\");
_Static_assert(offsetof(BrepVkabStepEdge, param0_s) == 128, \"BrepVkabStepEdge.param0_s\");

typedef struct {
  u32 geom_edge_id; u32 sense; u32 loop_id; u32 twin; u32 next; u32 prev; u32 shell_id; u32 pad;
} BrepVkabStepHe;
_Static_assert(sizeof(BrepVkabStepHe) == 32, \"BrepVkabStepHe 32B\");

typedef struct { u32 he_start; u32 he_cnt; u32 is_outer; u32 face_id; } BrepVkabStepLoop;
_Static_assert(sizeof(BrepVkabStepLoop) == 16, \"BrepVkabStepLoop 16B\");

typedef struct {
  u32 face_id; u32 shell_id; u32 surf_kind; u32 orient; u32 loop_start; u32 loop_cnt;
  BrepVkabStepFrame frame;
  u64 r_major_s; u64 r_minor_s; u64 pad0; u64 pad1;
} BrepVkabStepFace;
_Static_assert(sizeof(BrepVkabStepFace) == 128, \"BrepVkabStepFace 128B\");
_Static_assert(offsetof(BrepVkabStepFace, frame) == 24, \"BrepVkabStepFace.frame\");
_Static_assert(offsetof(BrepVkabStepFace, r_major_s) == 96, \"BrepVkabStepFace.r_major_s\");

typedef struct {
  u32 shell_id; u32 solid_id; u32 is_void; u32 face_start; u32 face_cnt; u32 pad0; u64 pad1;
} BrepVkabStepShell;
_Static_assert(sizeof(BrepVkabStepShell) == 32, \"BrepVkabStepShell 32B\");

typedef struct { u32 solid_id; u32 shell_start; u32 shell_cnt; u32 pad; } BrepVkabStepSolid;
_Static_assert(sizeof(BrepVkabStepSolid) == 16, \"BrepVkabStepSolid 16B\");

/* 192-byte StepExportV3 scene descriptor (BYTE-FOR-BYTE identical to BrepStepV3Desc!). */
typedef struct {
  const BrepVkabStepVert   *verts;        /* offset 0   */
  u64                       n_verts;      /* offset 8   */
  const BrepVkabStepCtrlPt *ctrl_pts;     /* offset 16  */
  u64                       n_ctrl_pts;   /* offset 24  */
  const BrepVkabStepKnot   *knots;        /* offset 32  */
  u64                       n_knots;      /* offset 40  */
  const BrepVkabStepPt2    *pcurve_pts;   /* offset 48  */
  u64                       n_pcurve_pts; /* offset 56  */
  const BrepVkabStepPcurve *pcurves;      /* offset 64  */
  u64                       n_pcurves;    /* offset 72  */
  const BrepVkabStepEdge   *edges;        /* offset 80  */
  u64                       n_edges;      /* offset 88  */
  const BrepVkabStepHe     *hes;          /* offset 96  */
  u64                       n_hes;        /* offset 104 */
  const BrepVkabStepLoop   *loops;        /* offset 112 */
  u64                       n_loops;      /* offset 120 */
  const BrepVkabStepFace   *faces;        /* offset 128 */
  u64                       n_faces;      /* offset 136 */
  const BrepVkabStepShell  *shells;       /* offset 144 */
  u64                       n_shells;     /* offset 152 */
  const BrepVkabStepSolid  *solids;       /* offset 160 */
  u64                       n_solids;     /* offset 168 */
  u64                       flags;        /* offset 176 */
  u64                       pad;          /* offset 184 */
} BrepVkabStepV3Desc;
_Static_assert(sizeof(BrepVkabStepV3Desc) == 192, \"BrepVkabStepV3Desc 192B\");
_Static_assert(offsetof(BrepVkabStepV3Desc, faces) == 128, \"BrepVkabStepV3Desc.faces\");
_Static_assert(offsetof(BrepVkabStepV3Desc, flags) == 176, \"BrepVkabStepV3Desc.flags\");

/* ---- Canonical Arena VkAnalyticShell Records ---- */
typedef struct {
  u64 face_id;        /* offset 0  */
  u64 shell_id;       /* offset 8  */
  u64 surf_id;        /* offset 16 */
  u64 orient;         /* offset 24: 0 or 1 */
  u64 loop_start;     /* offset 32 */
  u64 loop_cnt;       /* offset 40 */
  u64 cone_r_orig_s;  /* offset 48: cone base radius at orig (scaled) */
  u64 cone_semi_s;    /* offset 56: cone semi-angle in rad*scale (for StepExportV3) */
} BrepVkabFace;
_Static_assert(sizeof(BrepVkabFace) == 64, \"BrepVkabFace 64B\");

/* 112-byte canonical VkAnalyticShell counts header. */
typedef struct {
  u64 n_verts;      /* offset 0   */
  u64 n_surfs;      /* offset 8   */
  u64 n_ctrl_pts;   /* offset 16  */
  u64 n_knots;      /* offset 24  */
  u64 n_pcurve_pts; /* offset 32  */
  u64 n_pcurves;    /* offset 40  */
  u64 n_edges;      /* offset 48  */
  u64 n_hes;        /* offset 56  */
  u64 n_loops;      /* offset 64  */
  u64 n_faces;      /* offset 72  */
  u64 n_shells;     /* offset 80  */
  u64 n_solids;     /* offset 88  */
  u64 coord_scale;  /* offset 96: 1..1000000 integer coord scale factor for STEP */
  u64 flags;        /* offset 104 */
} BrepVkabShellHdr;
_Static_assert(sizeof(BrepVkabShellHdr) == 112, \"BrepVkabShellHdr 112B\");

/* 192-byte canonical VkAnalyticShell buffer bundle with explicit per-array capacities. */
typedef struct {
  const BrepVkabStepVert   *verts;        /* offset 0   */
  u64                       verts_cap;    /* offset 8   */
  const BrepVkabSurf       *surfs;        /* offset 16  */
  u64                       surfs_cap;    /* offset 24  */
  const BrepVkabStepCtrlPt *ctrl_pts;     /* offset 32  */
  u64                       ctrl_cap;     /* offset 40  */
  const BrepVkabStepKnot   *knots;        /* offset 48  */
  u64                       knots_cap;    /* offset 56  */
  const BrepVkabStepPt2    *pcurve_pts;   /* offset 64  */
  u64                       pcurve_pt_cap;/* offset 72  */
  const BrepVkabStepPcurve *pcurves;      /* offset 80  */
  u64                       pcurves_cap;  /* offset 88  */
  const BrepVkabStepEdge   *edges;        /* offset 96  */
  u64                       edges_cap;    /* offset 104 */
  const BrepVkabStepHe     *hes;          /* offset 112 */
  u64                       hes_cap;      /* offset 120 */
  const BrepVkabStepLoop   *loops;        /* offset 128 */
  u64                       loops_cap;    /* offset 136 */
  const BrepVkabFace       *faces;        /* offset 144 */
  u64                       faces_cap;    /* offset 152 */
  const BrepVkabStepShell  *shells;       /* offset 160 */
  u64                       shells_cap;   /* offset 168 */
  const BrepVkabStepSolid  *solids;       /* offset 176 */
  u64                       solids_cap;   /* offset 184 */
} BrepVkabShellBufs;
_Static_assert(sizeof(BrepVkabShellBufs) == 192, \"BrepVkabShellBufs 192B\");

/* 176-byte caller-owned writable StepExportV3 target buffers with explicit capacities. */
typedef struct {
  BrepVkabStepVert   *verts;        /* offset 0   */
  u64                 verts_cap;    /* offset 8   */
  BrepVkabStepCtrlPt *ctrl_pts;     /* offset 16  */
  u64                 ctrl_cap;     /* offset 24  */
  BrepVkabStepKnot   *knots;        /* offset 32  */
  u64                 knots_cap;    /* offset 40  */
  BrepVkabStepPt2    *pcurve_pts;   /* offset 48  */
  u64                 pcurve_pt_cap;/* offset 56  */
  BrepVkabStepPcurve *pcurves;      /* offset 64  */
  u64                 pcurves_cap;  /* offset 72  */
  BrepVkabStepEdge   *edges;        /* offset 80  */
  u64                 edges_cap;    /* offset 88  */
  BrepVkabStepHe     *hes;          /* offset 96  */
  u64                 hes_cap;      /* offset 104 */
  BrepVkabStepLoop   *loops;        /* offset 112 */
  u64                 loops_cap;    /* offset 120 */
  BrepVkabStepFace   *faces;        /* offset 128 */
  u64                 faces_cap;    /* offset 136 */
  BrepVkabStepShell  *shells;       /* offset 144 */
  u64                 shells_cap;   /* offset 152 */
  BrepVkabStepSolid  *solids;       /* offset 160 */
  u64                 solids_cap;   /* offset 168 */
} BrepVkabStepV3Bufs;
_Static_assert(sizeof(BrepVkabStepV3Bufs) == 176, \"BrepVkabStepV3Bufs 176B\");

/* 192-byte top-level verified analytic Boolean pipeline context (1 GPR arg!). */
typedef struct {
  u64                       op;            /* offset 0:   0=UNION, 1=INTER, 2=DIFF */
  u64                       step_flags;    /* offset 8:   StepExportV3 flags (0..3) */
  const BrepVkabSsiBranchIn *ssi_branches; /* offset 16  */
  u64                       n_ssi_branches;/* offset 24  */
  const BrepVkabVertIn     *ssi_verts;     /* offset 32  */
  u64                       n_ssi_verts;   /* offset 40  */
  const BrepVkabFastIn     *fast_in;       /* offset 48  */
  BrepVkabFastOut          *fast_out;      /* offset 56  */
  const BrepVkabCadIn      *cad_in;        /* offset 64  */
  BrepVkabCadOut           *cad_out;       /* offset 72  */
  const BrepAtotalBranch   *at_branches;   /* offset 80  */
  u64                       n_at_branches; /* offset 88  */
  BrepAtotalJetSector      *at_sectors;    /* offset 96  */
  BrepVkabPinchOut         *pinch_out;     /* offset 104 */
  const BrepVkabStarView   *star_view;     /* offset 112 */
  const BrepVkabLineageIn  *lineage_in;    /* offset 120 */
  BrepVkabTopoName         *topo_out;      /* offset 128 */
  u64                       topo_cap;      /* offset 136 */
  const BrepVkabShellHdr   *shell_hdr;     /* offset 144 */
  const BrepVkabShellBufs  *shell_bufs;    /* offset 152 */
  BrepVkabStepV3Bufs       *step_bufs;     /* offset 160 */
  BrepVkabStepV3Desc       *step_desc;     /* offset 168 */
  u64                      *out_esc_mask;  /* offset 176 */
  u64                      *out_topo_cnt;  /* offset 184 */
} BrepVkabPipelineCtx;
_Static_assert(sizeof(BrepVkabPipelineCtx) == 192, \"BrepVkabPipelineCtx 192B\");
_Static_assert(offsetof(BrepVkabPipelineCtx, step_desc) == 168, \"BrepVkabPipelineCtx.step_desc\");
_Static_assert(offsetof(BrepVkabPipelineCtx, out_topo_cnt) == 184, \"PipelineCtx.out_topo_cnt\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
