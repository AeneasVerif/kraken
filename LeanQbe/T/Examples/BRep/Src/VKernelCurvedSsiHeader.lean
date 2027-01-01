/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAlgHeader
public import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAlgHeader
meta import LeanQbe.T.Examples.BRep.Src.Dcel2DCert

/-!
# Stage V3 `NativeBRepVKernelCurvedSsi` LP64 ABI-Locked Header
  (`BRep/Src/VKernelCurvedSsiHeader.lean`)

Data-pure C0 header (`brep_vkssi_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants shared by `BRep/Src/VKernelCurvedSsi.lean` and
`BRep/runtime/brep_vkernel_curved_ssi_proto.h`, reusing Stage V2's `brep_vkalg_types.h` and
Phase 3b's `brep_dcel2d_cert_types.h` byte-for-byte with zero conversion glue.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkssi_types.h" "
#ifndef LEANQBE_BREP_VKSSI_TYPES_H
#define LEANQBE_BREP_VKSSI_TYPES_H

#include \"brep_types.h\"
#include \"brep_vkalg_types.h\"
#include \"brep_dcel2d_cert_types.h\"

/* Exact bounds matching BRep/Ref/VKernelCurvedSsi.lean (ABI-locked). */
#define BREP_VKSSI_MAX_COORD      65536ULL
#define BREP_VKSSI_COORD_SPAN     131072ULL
#define BREP_VKSSI_MAX_TAN        1048576ULL
#define BREP_VKSSI_TAN_SPAN       2097152ULL
#define BREP_VKSSI_MAX_VERTS      4096ULL
#define BREP_VKSSI_MAX_ARCS       8192ULL
#define BREP_VKSSI_MAX_EVENTS     4096ULL

#define BREP_VKSSI_SCR_NUMS_MIN   2048ULL
#define BREP_VKSSI_SCR_POLYS_MIN  12ULL

/* Analytic surface kinds. */
#define BREP_VKSSI_SURF_PLANE     0ULL
#define BREP_VKSSI_SURF_CYLINDER  1ULL
#define BREP_VKSSI_SURF_CONE      2ULL
#define BREP_VKSSI_SURF_SPHERE    3ULL
#define BREP_VKSSI_SURF_TORUS     4ULL

/* Exact algebraic SSI curve classifications. */
#define BREP_VKSSI_CLASS_EMPTY      0ULL
#define BREP_VKSSI_CLASS_COINCIDENT 1ULL
#define BREP_VKSSI_CLASS_CONIC      2ULL
#define BREP_VKSSI_CLASS_QUARTIC    3ULL
#define BREP_VKSSI_CLASS_HIGHER_ALG 4ULL

/* Arc / slab / jet flags. */
#define BREP_VKSSI_ARC_ACTIVE     1ULL
#define BREP_VKSSI_ARC_CONIC      2ULL
#define BREP_VKSSI_JET_ON_CURVE   1ULL
#define BREP_VKSSI_JET_REGULAR_V  2ULL

/* 128-byte LP64 ABI-locked 3D analytic surface with exact integer orthonormal frame. */
typedef struct {
  u32 surf_id;     /* offset 0:   surface id */
  u32 kind;        /* offset 4:   0=PLANE, 1=CYLINDER, 2=CONE, 3=SPHERE, 4=TORUS */
  u64 frame_scale; /* offset 8:   s in [1, 2^16] with U.U = V.V = W.W = s^2, det = s^3 */
  i64 cx;          /* offset 16:  center / origin / apex x (|cx| <= 2^16) */
  i64 cy;          /* offset 24:  center / origin / apex y */
  i64 cz;          /* offset 32:  center / origin / apex z */
  i64 ux;          /* offset 40:  local X axis U */
  i64 uy;          /* offset 48 */
  i64 uz;          /* offset 56 */
  i64 vx;          /* offset 64:  local Y axis V */
  i64 vy;          /* offset 72 */
  i64 vz;          /* offset 80 */
  i64 wx;          /* offset 88:  local Z / normal / revolution axis W */
  i64 wy;          /* offset 96 */
  i64 wz;          /* offset 104 */
  i64 r1;          /* offset 112: R > 0 (cyl/sphere/torus) or radial slope (cone) */
  i64 r2;          /* offset 120: axial slope > 0 (cone) or minor r < R (torus) */
} BrepVkSsiSurf;

_Static_assert(sizeof(BrepVkSsiSurf) == 128, \"BrepVkSsiSurf must be 128 bytes\");
_Static_assert(offsetof(BrepVkSsiSurf, surf_id) == 0, \"BrepVkSsiSurf.surf_id\");
_Static_assert(offsetof(BrepVkSsiSurf, kind) == 4, \"BrepVkSsiSurf.kind\");
_Static_assert(offsetof(BrepVkSsiSurf, frame_scale) == 8, \"BrepVkSsiSurf.frame_scale\");
_Static_assert(offsetof(BrepVkSsiSurf, cx) == 16, \"BrepVkSsiSurf.cx\");
_Static_assert(offsetof(BrepVkSsiSurf, ux) == 40, \"BrepVkSsiSurf.ux\");
_Static_assert(offsetof(BrepVkSsiSurf, vx) == 64, \"BrepVkSsiSurf.vx\");
_Static_assert(offsetof(BrepVkSsiSurf, wx) == 88, \"BrepVkSsiSurf.wx\");
_Static_assert(offsetof(BrepVkSsiSurf, r1) == 112, \"BrepVkSsiSurf.r1\");
_Static_assert(offsetof(BrepVkSsiSurf, r2) == 120, \"BrepVkSsiSurf.r2\");

/* 32-byte LP64 ABI-locked SSI projection classification metadata. */
typedef struct {
  u64 curve_class; /* offset 0:  EMPTY/COINCIDENT/CONIC/QUARTIC/HIGHER_ALG */
  u64 deg_u;       /* offset 8:  exact trimmed u-degree (0 if empty/coincident) */
  u64 deg_v;       /* offset 16: exact trimmed v-degree (0 if empty/coincident) */
  u64 flags;       /* offset 24: bit 0 = IS_CURVED, bit 1 = NON_CONSTANT (not real locus) */
} BrepVkSsiProjResult;

_Static_assert(sizeof(BrepVkSsiProjResult) == 32, \"BrepVkSsiProjResult must be 32 bytes\");
_Static_assert(offsetof(BrepVkSsiProjResult, curve_class) == 0, \"BrepVkSsiProjResult.class\");
_Static_assert(offsetof(BrepVkSsiProjResult, deg_u) == 8, \"BrepVkSsiProjResult.deg_u\");
_Static_assert(offsetof(BrepVkSsiProjResult, deg_v) == 16, \"BrepVkSsiProjResult.deg_v\");
_Static_assert(offsetof(BrepVkSsiProjResult, flags) == 24, \"BrepVkSsiProjResult.flags\");

/* 32-byte LP64 ABI-locked caller-owned projection scratch buffer (ZERO malloc). */
typedef struct {
  BrepVkAlgNum   *nums;      /* offset 0:  >= 2048 BrepVkAlgNum slots */
  u64             nums_cap;  /* offset 8 */
  BrepVkAlgPoly2 *polys;     /* offset 16: >= 12 BrepVkAlgPoly2 headers */
  u64             polys_cap; /* offset 24 */
} BrepVkSsiProjScratch;

_Static_assert(sizeof(BrepVkSsiProjScratch) == 32, \"BrepVkSsiProjScratch must be 32 bytes\");
_Static_assert(offsetof(BrepVkSsiProjScratch, nums) == 0, \"BrepVkSsiProjScratch.nums\");
_Static_assert(offsetof(BrepVkSsiProjScratch, polys) == 16, \"BrepVkSsiProjScratch.polys\");

/* 32-byte LP64 ABI-locked exact rational 2D chart sample point (u_num/u_den, v_num/v_den). */
typedef struct {
  i64 u_num; /* offset 0 */
  u64 u_den; /* offset 8:  >= 1 */
  i64 v_num; /* offset 16 */
  u64 v_den; /* offset 24: >= 1 */
} BrepVkSsiPt2Rat;

_Static_assert(sizeof(BrepVkSsiPt2Rat) == 32, \"BrepVkSsiPt2Rat must be 32 bytes\");
_Static_assert(offsetof(BrepVkSsiPt2Rat, u_num) == 0, \"BrepVkSsiPt2Rat.u_num\");
_Static_assert(offsetof(BrepVkSsiPt2Rat, v_den) == 24, \"BrepVkSsiPt2Rat.v_den\");

/* 64-byte LP64 ABI-locked exact bivariate derivative & 2nd-order curvature-jet output. */
typedef struct {
  i64 f_sgn;    /* offset 0:  exact sign of F(u, v) in {-1, 0, +1} */
  i64 fu_sgn;   /* offset 8:  exact sign of dF/du */
  i64 fv_sgn;   /* offset 16: exact sign of dF/dv */
  i64 mono_sgn; /* offset 24: exact monotonicity sign -fu_sgn * fv_sgn */
  i64 tan_x;    /* offset 32: exact gcd-reduced +u tangent dx in [1, 2^20] (0 if fv==0) */
  i64 tan_y;    /* offset 40: exact gcd-reduced +u tangent dy in [-2^20, 2^20] */
  i64 curv_sgn; /* offset 48: sign-only d^2v/du^2 in {-1, 0, +1} (not full curvature rank) */
  u64 flags;    /* offset 56: ON_CURVE | REGULAR_V */
} BrepVkSsiJetOut;

_Static_assert(sizeof(BrepVkSsiJetOut) == 64, \"BrepVkSsiJetOut must be 64 bytes\");
_Static_assert(offsetof(BrepVkSsiJetOut, f_sgn) == 0, \"BrepVkSsiJetOut.f_sgn\");
_Static_assert(offsetof(BrepVkSsiJetOut, tan_x) == 32, \"BrepVkSsiJetOut.tan_x\");
_Static_assert(offsetof(BrepVkSsiJetOut, flags) == 56, \"BrepVkSsiJetOut.flags\");

/* 32-byte LP64 ABI-locked sorted critical u-event (from VKernelAlg lc_v/Disc_v/Res_v). */
typedef struct {
  u64 event_idx; /* offset 0 */
  i64 u_num;     /* offset 8:  |u_num| <= 2^16 */
  u64 u_den;     /* offset 16: 1 <= u_den <= 2^16 */
  u64 crit_kind; /* offset 24: 0=BOX, 1=LC_V, 2=DISC_V, 3=FOLD_DU, 4=PAIR_RES */
} BrepVkSsiCritEvent;

_Static_assert(sizeof(BrepVkSsiCritEvent) == 32, \"BrepVkSsiCritEvent must be 32 bytes\");
_Static_assert(offsetof(BrepVkSsiCritEvent, event_idx) == 0, \"BrepVkSsiCritEvent.event_idx\");
_Static_assert(offsetof(BrepVkSsiCritEvent, crit_kind) == 24, \"BrepVkSsiCritEvent.crit_kind\");

/* 64-byte LP64 ABI-locked critical-free open slab (u_lo, u_hi) descriptor. */
typedef struct {
  u64 slab_id;      /* offset 0 */
  u64 u_lo_idx;     /* offset 8:  == slab_id */
  u64 u_hi_idx;     /* offset 16: == slab_id + 1 */
  u64 branch_first; /* offset 24: contiguous slice offset into samples[] */
  u64 branch_cnt;   /* offset 32: number of real v-branches r_k on this slab */
  i64 lc_v_sgn;     /* offset 40: +-1 (0 rejected fail-closed as vertical pole!) */
  i64 disc_v_sgn;   /* offset 48: +-1 (0 rejected fail-closed as singularity!) */
  u64 flags;        /* offset 56: ACTIVE | CONIC */
} BrepVkSsiCritSlab;

_Static_assert(sizeof(BrepVkSsiCritSlab) == 64, \"BrepVkSsiCritSlab must be 64 bytes\");
_Static_assert(offsetof(BrepVkSsiCritSlab, slab_id) == 0, \"BrepVkSsiCritSlab.slab_id\");
_Static_assert(offsetof(BrepVkSsiCritSlab, lc_v_sgn) == 40, \"BrepVkSsiCritSlab.lc_v_sgn\");
_Static_assert(offsetof(BrepVkSsiCritSlab, flags) == 56, \"BrepVkSsiCritSlab.flags\");

/* 128-byte LP64 ABI-locked per-branch fiber sample input to decompose_monotone_arcs. */
typedef struct {
  u64 curve_id;    /* offset 0 */
  u64 slab_id;     /* offset 8 */
  u64 branch_rank; /* offset 16: 0 .. branch_cnt - 1 */
  u64 v_lo_id;     /* offset 24: vertex id at u_lo */
  u64 v_hi_id;     /* offset 32: vertex id at u_hi (!= v_lo_id) */
  i64 v_mid_num;   /* offset 40: strictly ordered midpoint root numerator */
  u64 v_mid_den;   /* offset 48: strictly positive midpoint root denominator */
  i64 df_du;       /* offset 56: exact dF/du sign or value (|df_du| <= 2^20) */
  i64 df_dv;       /* offset 64: exact nonzero dF/dv sign or value (|df_dv| <= 2^20) */
  i64 tan_lo_x;    /* offset 72: outgoing tangent dx at v_lo */
  i64 tan_lo_y;    /* offset 80: outgoing tangent dy at v_lo */
  i64 curv_lo;     /* offset 88: signed curvature jet rank at v_lo */
  i64 tan_hi_x;    /* offset 96: outgoing tangent dx at v_hi (backward along arc) */
  i64 tan_hi_y;    /* offset 104 */
  i64 curv_hi;     /* offset 112 */
  u64 flags;       /* offset 120: ACTIVE | CONIC */
} BrepVkSsiBranchSample;

_Static_assert(sizeof(BrepVkSsiBranchSample) == 128, \"BrepVkSsiBranchSample must be 128 bytes\");
_Static_assert(offsetof(BrepVkSsiBranchSample, curve_id) == 0, \"BrepVkSsiBranchSample.curve_id\");
_Static_assert(offsetof(BrepVkSsiBranchSample, df_du) == 56, \"BrepVkSsiBranchSample.df_du\");
_Static_assert(offsetof(BrepVkSsiBranchSample, flags) == 120, \"BrepVkSsiBranchSample.flags\");

/* 128-byte LP64 ABI-locked emitted smooth monotone SSI UV arc. */
typedef struct {
  u64 curve_id;    /* offset 0 */
  u64 u_lo_idx;    /* offset 8 */
  u64 u_hi_idx;    /* offset 16 */
  u64 branch_rank; /* offset 24 */
  u64 v_lo_id;     /* offset 32 */
  u64 v_hi_id;     /* offset 40 */
  i64 orient;      /* offset 48: monotonicity sign {-1,0,+1}; 0 allows multi-slab horiz */
  i64 tan_x;       /* offset 56: outgoing tangent dx at v_lo */
  i64 tan_y;       /* offset 64: outgoing tangent dy at v_lo */
  i64 curv_k;      /* offset 72: signed curvature jet at v_lo */
  i64 tan_hi_x;    /* offset 80: outgoing tangent dx at v_hi */
  i64 tan_hi_y;    /* offset 88: outgoing tangent dy at v_hi */
  i64 curv_hi_k;   /* offset 96: signed curvature jet at v_hi */
  i64 v_mid_num;   /* offset 104: exact slab-midpoint ordinate numerator */
  u64 v_mid_den;   /* offset 112: exact slab-midpoint ordinate denominator (>= 1) */
  u64 flags;       /* offset 120: ACTIVE | CONIC */
} BrepVkSsiArc;

_Static_assert(sizeof(BrepVkSsiArc) == 128, \"BrepVkSsiArc must be 128 bytes\");
_Static_assert(offsetof(BrepVkSsiArc, curve_id) == 0, \"BrepVkSsiArc.curve_id\");
_Static_assert(offsetof(BrepVkSsiArc, orient) == 48, \"BrepVkSsiArc.orient\");
_Static_assert(offsetof(BrepVkSsiArc, v_mid_num) == 104, \"BrepVkSsiArc.v_mid_num\");
_Static_assert(offsetof(BrepVkSsiArc, flags) == 120, \"BrepVkSsiArc.flags\");

/* 64-byte LP64 ABI-locked input bundle for brep_vkssi_decompose_monotone_arcs. */
typedef struct {
  const BrepVkSsiCritEvent    *events;    /* offset 0 */
  u64                          n_events;  /* offset 8 */
  const BrepVkSsiCritSlab     *slabs;     /* offset 16 */
  u64                          n_slabs;   /* offset 24 */
  const BrepVkSsiBranchSample *samples;   /* offset 32 */
  u64                          n_samples; /* offset 40 */
  u64                          n_verts;   /* offset 48 */
  u64                          flags;     /* offset 56 */
} BrepVkSsiDecompIn;

_Static_assert(sizeof(BrepVkSsiDecompIn) == 64, \"BrepVkSsiDecompIn must be 64 bytes\");
_Static_assert(offsetof(BrepVkSsiDecompIn, events) == 0, \"BrepVkSsiDecompIn.events\");
_Static_assert(offsetof(BrepVkSsiDecompIn, n_verts) == 48, \"BrepVkSsiDecompIn.n_verts\");

/* 64-byte LP64 ABI-locked 2D arrangement vertex with exact rational coordinates. */
typedef struct {
  u64 vert_id;     /* offset 0 */
  u64 u_event_idx; /* offset 8 */
  i64 u_num;       /* offset 16: |u_num| <= 2^16 */
  u64 u_den;       /* offset 24: 1 <= u_den <= 2^16 */
  i64 v_num;       /* offset 32: |v_num| <= 2^16 */
  u64 v_den;       /* offset 40: 1 <= v_den <= 2^16 */
  u64 flags;       /* offset 48 */
  u64 pad;         /* offset 56 */
} BrepVkSsiVert2;

_Static_assert(sizeof(BrepVkSsiVert2) == 64, \"BrepVkSsiVert2 must be 64 bytes\");
_Static_assert(offsetof(BrepVkSsiVert2, vert_id) == 0, \"BrepVkSsiVert2.vert_id\");
_Static_assert(offsetof(BrepVkSsiVert2, v_den) == 40, \"BrepVkSsiVert2.v_den\");

/* 64-byte LP64 ABI-locked DCEL arrangement output bundle (NativeBRepDcel2D ABI!). */
typedef struct {
  BrepDcel2DEuler      *eu;       /* offset 0 */
  BrepDcel2DHe         *hes;      /* offset 8 */
  BrepDcel2DCycle      *cycles;   /* offset 16 */
  BrepDcel2DStarEntry  *stars;    /* offset 24 */
  BrepDcel2DMergeEntry *faces;    /* offset 32 */
  u64                   he_cap;   /* offset 40 */
  u64                   cyc_cap;  /* offset 48 */
  u64                   face_cap; /* offset 56 */
} BrepVkSsiArrangeOut;

_Static_assert(sizeof(BrepVkSsiArrangeOut) == 64, \"BrepVkSsiArrangeOut must be 64 bytes\");
_Static_assert(offsetof(BrepVkSsiArrangeOut, eu) == 0, \"BrepVkSsiArrangeOut.eu\");
_Static_assert(offsetof(BrepVkSsiArrangeOut, face_cap) == 56, \"BrepVkSsiArrangeOut.face_cap\");

/* 64-byte LP64 ABI-locked DCEL arrangement caller scratch bundle (ZERO malloc). */
typedef struct {
  u64 *vert_deg;  /* offset 0:  >= n_verts words */
  u64 *vert_off;  /* offset 8:  >= n_verts words */
  u64 *he_cyc;    /* offset 16: >= n_he words */
  u64 *uf_parent; /* offset 24: >= n_verts words */
  u64 *comp_map;  /* offset 32: >= n_verts words */
  u64  vert_cap;  /* offset 40 */
  u64  he_cap;    /* offset 48 */
  u64  surf_id;   /* offset 56: supporting surface id for BrepDcel2DMergeEntry */
} BrepVkSsiArrangeScr;

_Static_assert(sizeof(BrepVkSsiArrangeScr) == 64, \"BrepVkSsiArrangeScr must be 64 bytes\");
_Static_assert(offsetof(BrepVkSsiArrangeScr, vert_deg) == 0, \"BrepVkSsiArrangeScr.vert_deg\");
_Static_assert(offsetof(BrepVkSsiArrangeScr, surf_id) == 56, \"BrepVkSsiArrangeScr.surf_id\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
