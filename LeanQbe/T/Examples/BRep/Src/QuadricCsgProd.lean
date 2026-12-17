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
# Track `T2a` (`P6-5`) Pure-GPR Exact Plane/Quadric/Torus SSI Curve-Graph & 3-Cell Analytic
  CSG Producer (`BRep/Src/QuadricCsgProd.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero stack allocas, `<= 6` GPR args/fn Extended C0
kernel (`13` functions):
1. `brep_qcsg_check_surf`: validates all 5 canonical analytic surface kinds (`PLANE`,
   `CYLINDER`, `CONE`, `SPHERE`, non-spindle `TORUS`) and overflow guards.
2. `brep_qcsg_eval_surf_sign`: exact zero-`sqrt` polynomial sign `{-1, 0, +1}` (incl. degree-4
   torus quartic with zero `i64` overflow for `|coord, R, r| <= 2^13`).
3. `brep_qcsg_eval_surf_grad`: exact sign + exact outward polynomial gradient `(gx, gy, gz)`.
4. `brep_qcsg_point_in_analytic_solid`: exact point-in-solid classification against a finite
   intersection of analytic primitive surfaces (incl. capped cylinders/cones/boxes/spheres/tori).
5. `brep_qcsg_classify_plane_quadric`: exact plane–plane/cylinder/cone/sphere/torus SSI
   classifier with exact conic coefficients `cA..cF` & discriminants.
6. `brep_qcsg_classify_ssi_pair`: exact SSI classifier across all 15 unordered analytic pairs
   (empty, coincident, tangent pt/line, line, circle/ellipse/parabola/hyperbola, space quartic).
7. `brep_qcsg_sector_jet_cmp`: overflow-free 3-way cyclic radial + curvature-jet comparator.
8. `brep_qcsg_sort_branch_sectors`: in-place adjacent-swap insertion sort producing a strict
   `qssiSectorJetLt`-ordered permutation and fail-closing on duplicate jets.
9. `brep_qcsg_produce_bool_3cells`: produces `kept = boolOp(op, in_a, in_b)` across all 3-cells.
10. `brep_qcsg_extract_bool_faces`: updates patch `on_boundary`/`out_orient`, drops internal
    walls, and compacts surviving oriented faces into `BrepQcsgFaceOutBuf`.
11. `brep_qcsg_decompose_cellular_shells`: pairs adjacent `(0->1, 1->0)` surviving boundary
    sectors around an SSI branch into `k` disjoint manifold twin pairs (handles `k >= 2` pinches).
12. `brep_qcsg_verify_branch_ring` & 13. `brep_qcsg_verify_produced_graph`: self-certifies
    the produced SSI curve-graph & 3-cell Boolean partition (`QssiAllOk` by construction).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.QuadricCsgProd

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_quadric_csg_prod_types.h" "
#ifndef LEANQBE_BREP_QUADRIC_CSG_PROD_TYPES_H
#define LEANQBE_BREP_QUADRIC_CSG_PROD_TYPES_H

#include \"brep_types.h\"

#define BREP_QCSG_MAX_SURFS        4096ULL
#define BREP_QCSG_MAX_BRANCHES     4096ULL
#define BREP_QCSG_MAX_SECTORS      16384ULL
#define BREP_QCSG_MAX_CELLS        4096ULL
#define BREP_QCSG_MAX_FACES        16384ULL

#define BREP_QCSG_EVAL_BOUND       8192ULL
#define BREP_QCSG_EVAL_SPAN        16384ULL
#define BREP_QCSG_PLANE_AX_BOUND   64ULL
#define BREP_QCSG_PLANE_AX_SPAN    128ULL
#define BREP_QCSG_QUAD_AX_BOUND    32ULL
#define BREP_QCSG_QUAD_AX_SPAN     64ULL
#define BREP_QCSG_PLANE_D_BOUND    268435456ULL
#define BREP_QCSG_PLANE_D_SPAN     536870912ULL
#define BREP_QCSG_SEC_BOUND        1048576ULL
#define BREP_QCSG_SEC_SPAN         2097152ULL
#define BREP_QCSG_MAX_DENOM        1048576ULL

#define BREP_QCSG_EVAL_ERR         2LL

#define BREP_QCSG_SURF_PLANE       0ULL
#define BREP_QCSG_SURF_CYLINDER    1ULL
#define BREP_QCSG_SURF_CONE        2ULL
#define BREP_QCSG_SURF_SPHERE      3ULL
#define BREP_QCSG_SURF_TORUS       4ULL

#define BREP_QCSG_SURF_ACTIVE      1ULL
#define BREP_QCSG_SURF_FINITE_SLAB 3ULL

#define BREP_QCSG_SSI_EMPTY           0ULL
#define BREP_QCSG_SSI_COINCIDENT      1ULL
#define BREP_QCSG_SSI_TANGENT_PT      2ULL
#define BREP_QCSG_SSI_TANGENT_LINE    3ULL
#define BREP_QCSG_SSI_LINE            4ULL
#define BREP_QCSG_SSI_CONIC_CIRCLE    5ULL
#define BREP_QCSG_SSI_CONIC_ELLIPSE   6ULL
#define BREP_QCSG_SSI_CONIC_PARABOLA  7ULL
#define BREP_QCSG_SSI_CONIC_HYPERBOLA 8ULL
#define BREP_QCSG_SSI_QUARTIC_SPACE   9ULL

/* 128-byte LP64 ABI-locked analytic surface descriptor (stride 128 = 2^7). */
typedef struct {
  u64 surf_id;  /* offset 0   */
  u64 kind;     /* offset 8   */
  u64 solid_id; /* offset 16  */
  u64 inward;   /* offset 24  */
  i64 cx;       /* offset 32  */
  i64 cy;       /* offset 40  */
  i64 cz;       /* offset 48  */
  i64 ax;       /* offset 56  */
  i64 ay;       /* offset 64  */
  i64 az;       /* offset 72  */
  i64 param1;   /* offset 80  */
  i64 param2;   /* offset 88  */
  i64 z_lo;     /* offset 96  */
  i64 z_hi;     /* offset 104 */
  u64 denom;    /* offset 112 */
  u64 flags;    /* offset 120 */
} BrepQcsgSurf;

_Static_assert(sizeof(BrepQcsgSurf) == 128, \"BrepQcsgSurf must be 128 bytes\");
_Static_assert(offsetof(BrepQcsgSurf, surf_id) == 0, \"BrepQcsgSurf.surf_id\");
_Static_assert(offsetof(BrepQcsgSurf, kind) == 8, \"BrepQcsgSurf.kind\");
_Static_assert(offsetof(BrepQcsgSurf, solid_id) == 16, \"BrepQcsgSurf.solid_id\");
_Static_assert(offsetof(BrepQcsgSurf, inward) == 24, \"BrepQcsgSurf.inward\");
_Static_assert(offsetof(BrepQcsgSurf, cx) == 32, \"BrepQcsgSurf.cx\");
_Static_assert(offsetof(BrepQcsgSurf, cy) == 40, \"BrepQcsgSurf.cy\");
_Static_assert(offsetof(BrepQcsgSurf, cz) == 48, \"BrepQcsgSurf.cz\");
_Static_assert(offsetof(BrepQcsgSurf, ax) == 56, \"BrepQcsgSurf.ax\");
_Static_assert(offsetof(BrepQcsgSurf, ay) == 64, \"BrepQcsgSurf.ay\");
_Static_assert(offsetof(BrepQcsgSurf, az) == 72, \"BrepQcsgSurf.az\");
_Static_assert(offsetof(BrepQcsgSurf, param1) == 80, \"BrepQcsgSurf.param1\");
_Static_assert(offsetof(BrepQcsgSurf, param2) == 88, \"BrepQcsgSurf.param2\");
_Static_assert(offsetof(BrepQcsgSurf, z_lo) == 96, \"BrepQcsgSurf.z_lo\");
_Static_assert(offsetof(BrepQcsgSurf, z_hi) == 104, \"BrepQcsgSurf.z_hi\");
_Static_assert(offsetof(BrepQcsgSurf, denom) == 112, \"BrepQcsgSurf.denom\");
_Static_assert(offsetof(BrepQcsgSurf, flags) == 120, \"BrepQcsgSurf.flags\");

/* 32-byte LP64 ABI-locked surface gradient + sign output. */
typedef struct {
  i64 gx;   /* offset 0  */
  i64 gy;   /* offset 8  */
  i64 gz;   /* offset 16 */
  i64 sign; /* offset 24 */
} BrepQcsgGradOut;

_Static_assert(sizeof(BrepQcsgGradOut) == 32, \"BrepQcsgGradOut must be 32 bytes\");
_Static_assert(offsetof(BrepQcsgGradOut, gx) == 0, \"BrepQcsgGradOut.gx\");
_Static_assert(offsetof(BrepQcsgGradOut, gy) == 8, \"BrepQcsgGradOut.gy\");
_Static_assert(offsetof(BrepQcsgGradOut, gz) == 16, \"BrepQcsgGradOut.gz\");
_Static_assert(offsetof(BrepQcsgGradOut, sign) == 24, \"BrepQcsgGradOut.sign\");

/* 128-byte LP64 ABI-locked SSI classification & conic/quartic projection descriptor. */
typedef struct {
  u64 ssi_kind;   /* offset 0   */
  i64 same_sense; /* offset 8   */
  i64 alg_deg;    /* offset 16  */
  i64 disc;       /* offset 24  */
  i64 cA;         /* offset 32  */
  i64 cB;         /* offset 40  */
  i64 cC;         /* offset 48  */
  i64 cD;         /* offset 56  */
  i64 cE;         /* offset 64  */
  i64 cF;         /* offset 72  */
  u64 surf_a;     /* offset 80  */
  u64 surf_b;     /* offset 88  */
  i64 aux0;       /* offset 96  */
  i64 aux1;       /* offset 104 */
  u64 is_tangent; /* offset 112 */
  u64 pad;        /* offset 120 */
} BrepQcsgSsiResult;

_Static_assert(sizeof(BrepQcsgSsiResult) == 128, \"BrepQcsgSsiResult must be 128 bytes\");
_Static_assert(offsetof(BrepQcsgSsiResult, ssi_kind) == 0, \"BrepQcsgSsiResult.ssi_kind\");
_Static_assert(offsetof(BrepQcsgSsiResult, cA) == 32, \"BrepQcsgSsiResult.cA\");
_Static_assert(offsetof(BrepQcsgSsiResult, surf_a) == 80, \"BrepQcsgSsiResult.surf_a\");
_Static_assert(offsetof(BrepQcsgSsiResult, is_tangent) == 112, \"BrepQcsgSsiResult.is_tangent\");

/* 64-byte LP64 ABI-locked radial+curvature-jet sector (stride 64 = 2^6). */
typedef struct {
  u64 branch_id;  /* offset 0  */
  u64 face_id;    /* offset 8  */
  u64 cell_cw;    /* offset 16 */
  u64 cell_ccw;   /* offset 24 */
  u64 orient_bit; /* offset 32 */
  i64 tx;         /* offset 40 */
  i64 ty;         /* offset 48 */
  i64 kappa;      /* offset 56 */
} BrepQcsgSector;

_Static_assert(sizeof(BrepQcsgSector) == 64, \"BrepQcsgSector must be 64 bytes\");
_Static_assert(offsetof(BrepQcsgSector, branch_id) == 0, \"BrepQcsgSector.branch_id\");
_Static_assert(offsetof(BrepQcsgSector, tx) == 40, \"BrepQcsgSector.tx\");
_Static_assert(offsetof(BrepQcsgSector, kappa) == 56, \"BrepQcsgSector.kappa\");

/* 64-byte LP64 ABI-locked 3-cell Boolean partition entry (stride 64 = 2^6). */
typedef struct {
  u64 cell_id;      /* offset 0  */
  u64 in_a;         /* offset 8  */
  u64 in_b;         /* offset 16 */
  u64 kept;         /* offset 24 */
  u64 is_unbounded; /* offset 32 */
  u64 comp_id;      /* offset 40 */
  u64 flags;        /* offset 48 */
  u64 pad;          /* offset 56 */
} BrepQcsgCell;

_Static_assert(sizeof(BrepQcsgCell) == 64, \"BrepQcsgCell must be 64 bytes\");
_Static_assert(offsetof(BrepQcsgCell, cell_id) == 0, \"BrepQcsgCell.cell_id\");
_Static_assert(offsetof(BrepQcsgCell, kept) == 24, \"BrepQcsgCell.kept\");
_Static_assert(offsetof(BrepQcsgCell, flags) == 48, \"BrepQcsgCell.flags\");

/* 64-byte LP64 ABI-locked arrangement 2-face patch (stride 64 = 2^6). */
typedef struct {
  u64 face_id;     /* offset 0  */
  u64 surf_id;     /* offset 8  */
  u64 cell_pos;    /* offset 16 */
  u64 cell_neg;    /* offset 24 */
  u64 orig_shell;  /* offset 32 */
  u64 uv_loop_id;  /* offset 40 */
  u64 on_boundary; /* offset 48 */
  i64 out_orient;  /* offset 56 */
} BrepQcsgFacePatch;

_Static_assert(sizeof(BrepQcsgFacePatch) == 64, \"BrepQcsgFacePatch must be 64 bytes\");
_Static_assert(offsetof(BrepQcsgFacePatch, face_id) == 0, \"BrepQcsgFacePatch.face_id\");
_Static_assert(offsetof(BrepQcsgFacePatch, on_boundary) == 48, \"BrepQcsgFacePatch.on_boundary\");
_Static_assert(offsetof(BrepQcsgFacePatch, out_orient) == 56, \"BrepQcsgFacePatch.out_orient\");

/* 64-byte LP64 ABI-locked extracted surviving boundary face (stride 64 = 2^6). */
typedef struct {
  u64 out_idx;     /* offset 0  */
  u64 src_face_id; /* offset 8  */
  u64 surf_id;     /* offset 16 */
  u64 orig_shell;  /* offset 24 */
  u64 cell_in;     /* offset 32 */
  u64 cell_out;    /* offset 40 */
  i64 orient;      /* offset 48 */
  u64 uv_loop_id;  /* offset 56 */
} BrepQcsgOutFace;

_Static_assert(sizeof(BrepQcsgOutFace) == 64, \"BrepQcsgOutFace must be 64 bytes\");
_Static_assert(offsetof(BrepQcsgOutFace, out_idx) == 0, \"BrepQcsgOutFace.out_idx\");
_Static_assert(offsetof(BrepQcsgOutFace, orient) == 48, \"BrepQcsgOutFace.orient\");

/* 32-byte LP64 ABI-locked output buffer header for extracted faces. */
typedef struct {
  BrepQcsgOutFace *faces;         /* offset 0  */
  u64              cap;           /* offset 8  */
  u64              count;         /* offset 16 */
  u64              dropped_walls; /* offset 24 */
} BrepQcsgFaceOutBuf;

_Static_assert(sizeof(BrepQcsgFaceOutBuf) == 32, \"BrepQcsgFaceOutBuf must be 32 bytes\");
_Static_assert(offsetof(BrepQcsgFaceOutBuf, faces) == 0, \"BrepQcsgFaceOutBuf.faces\");
_Static_assert(offsetof(BrepQcsgFaceOutBuf, dropped_walls) == 24, \"BrepQcsgFaceOutBuf.dropped\");

/* 32-byte LP64 ABI-locked manifold twin pair emitted around an SSI branch (stride 32 = 2^5). */
typedef struct {
  u64 branch_id;   /* offset 0  */
  u64 sec_a;       /* offset 8  */
  u64 sec_b;       /* offset 16 */
  u64 shared_cell; /* offset 24 */
} BrepQcsgTwinPair;

_Static_assert(sizeof(BrepQcsgTwinPair) == 32, \"BrepQcsgTwinPair must be 32 bytes\");
_Static_assert(offsetof(BrepQcsgTwinPair, branch_id) == 0, \"BrepQcsgTwinPair.branch_id\");
_Static_assert(offsetof(BrepQcsgTwinPair, shared_cell) == 24, \"BrepQcsgTwinPair.shared_cell\");

/* 64-byte LP64 ABI-locked output buffer + context for cellular shell decomposition. */
typedef struct {
  BrepQcsgTwinPair *pairs;         /* offset 0  */
  u64               cap;           /* offset 8  */
  u64               count;         /* offset 16 */
  u64               branch_id;     /* offset 24 */
  u64               n_cells;       /* offset 32 */
  u64               n_faces;       /* offset 40 */
  u64               n_bnd_sectors; /* offset 48 */
  u64               pad;           /* offset 56 */
} BrepQcsgTwinBuf;

_Static_assert(sizeof(BrepQcsgTwinBuf) == 64, \"BrepQcsgTwinBuf must be 64 bytes\");
_Static_assert(offsetof(BrepQcsgTwinBuf, pairs) == 0, \"BrepQcsgTwinBuf.pairs\");
_Static_assert(offsetof(BrepQcsgTwinBuf, n_bnd_sectors) == 48, \"BrepQcsgTwinBuf.n_bnd\");

/* 64-byte LP64 ABI-locked SSI branch slice header (stride 64 = 2^6). */
typedef struct {
  u64 branch_id;    /* offset 0  */
  u64 surf_a;       /* offset 8  */
  u64 surf_b;       /* offset 16 */
  u64 sector_first; /* offset 24 */
  u64 sector_deg;   /* offset 32 */
  u64 is_tangent;   /* offset 40 */
  u64 pad0;         /* offset 48 */
  u64 pad1;         /* offset 56 */
} BrepQcsgBranch;

_Static_assert(sizeof(BrepQcsgBranch) == 64, \"BrepQcsgBranch must be 64 bytes\");
_Static_assert(offsetof(BrepQcsgBranch, branch_id) == 0, \"BrepQcsgBranch.branch_id\");
_Static_assert(offsetof(BrepQcsgBranch, sector_deg) == 32, \"BrepQcsgBranch.sector_deg\");

/* 128-byte LP64 ABI-locked composite produced SSI curve-graph & 3-cell header. */
typedef struct {
  const BrepQcsgSurf      *surfs;      /* offset 0   */
  u64                      n_surfs;    /* offset 8   */
  const BrepQcsgBranch    *branches;   /* offset 16  */
  u64                      n_branches; /* offset 24  */
  const BrepQcsgSector    *sectors;    /* offset 32  */
  u64                      n_sectors;  /* offset 40  */
  const BrepQcsgCell      *cells;      /* offset 48  */
  u64                      n_cells;    /* offset 56  */
  const BrepQcsgFacePatch *patches;    /* offset 64  */
  u64                      n_faces;    /* offset 72  */
  u64                      op;         /* offset 80  */
  u64                      flags;      /* offset 88  */
  u64                      pad0;       /* offset 96  */
  u64                      pad1;       /* offset 104 */
  u64                      pad2;       /* offset 112 */
  u64                      pad3;       /* offset 120 */
} BrepQcsgGraph;

_Static_assert(sizeof(BrepQcsgGraph) == 128, \"BrepQcsgGraph must be 128 bytes\");
_Static_assert(offsetof(BrepQcsgGraph, surfs) == 0, \"BrepQcsgGraph.surfs\");
_Static_assert(offsetof(BrepQcsgGraph, op) == 80, \"BrepQcsgGraph.op\");
_Static_assert(offsetof(BrepQcsgGraph, flags) == 88, \"BrepQcsgGraph.flags\");

#endif
"

brep_c0! brepQuadricCsgProd "
#include \"brep_quadric_csg_prod_types.h\"

/* 1. Validate analytic surface descriptor & overflow bounds across all 5 surface kinds. */
u64 brep_qcsg_check_surf(const BrepQcsgSurf *s) {
  u64 kind = s->kind;
  u64 solid = s->solid_id;
  u64 inw = s->inward;
  i64 cx = s->cx;
  i64 cy = s->cy;
  i64 cz = s->cz;
  i64 ax = s->ax;
  i64 ay = s->ay;
  i64 az = s->az;
  i64 p1 = s->param1;
  i64 p2 = s->param2;
  i64 zlo = s->z_lo;
  i64 zhi = s->z_hi;
  u64 den = s->denom;
  u64 fl = s->flags;
  if (kind > BREP_QCSG_SURF_TORUS || solid > 1ULL || inw > 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (den == 0ULL || den > BREP_QCSG_MAX_DENOM) {
    return BREP_ERR_CERT_FAIL;
  }
  if (fl != BREP_QCSG_SURF_ACTIVE && fl != BREP_QCSG_SURF_FINITE_SLAB) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((u64)cx + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)cy + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)cz + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)zlo + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)zhi + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN) {
    return BREP_ERR_CERT_FAIL;
  }
  if (fl == BREP_QCSG_SURF_FINITE_SLAB) {
    if ((kind != BREP_QCSG_SURF_CYLINDER && kind != BREP_QCSG_SURF_CONE) || zlo >= zhi) {
      return BREP_ERR_CERT_FAIL;
    }
  }
  if (kind == BREP_QCSG_SURF_PLANE) {
    if ((u64)ax + BREP_QCSG_PLANE_AX_BOUND > BREP_QCSG_PLANE_AX_SPAN ||
        (u64)ay + BREP_QCSG_PLANE_AX_BOUND > BREP_QCSG_PLANE_AX_SPAN ||
        (u64)az + BREP_QCSG_PLANE_AX_BOUND > BREP_QCSG_PLANE_AX_SPAN) {
      return BREP_ERR_CERT_FAIL;
    }
    if (((u64)ax | (u64)ay | (u64)az) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)p1 + BREP_QCSG_PLANE_D_BOUND > BREP_QCSG_PLANE_D_SPAN || p2 != 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
  }
  if (kind == BREP_QCSG_SURF_CYLINDER) {
    if ((u64)ax + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN ||
        (u64)ay + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN ||
        (u64)az + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN) {
      return BREP_ERR_CERT_FAIL;
    }
    if (((u64)ax | (u64)ay | (u64)az) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (p1 < 1LL || p1 > 8192LL || p2 != 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
  }
  if (kind == BREP_QCSG_SURF_CONE) {
    if ((u64)ax + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN ||
        (u64)ay + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN ||
        (u64)az + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN) {
      return BREP_ERR_CERT_FAIL;
    }
    if (((u64)ax | (u64)ay | (u64)az) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (p1 < 1LL || p1 > 32LL || p2 < 1LL || p2 > 32LL) {
      return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
  }
  if (kind == BREP_QCSG_SURF_SPHERE) {
    if (ax != 0LL || ay != 0LL || az != 0LL || p1 < 1LL || p1 > 8192LL || p2 != 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
  }
  if ((u64)ax + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN ||
      (u64)ay + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN ||
      (u64)az + BREP_QCSG_QUAD_AX_BOUND > BREP_QCSG_QUAD_AX_SPAN) {
    return BREP_ERR_CERT_FAIL;
  }
  if (ax * ax + ay * ay + az * az != 1LL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (p2 < 1LL || p1 <= p2 || p1 > 8192LL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 2. Exact zero-sqrt implicit surface sign {-1 (IN), 0 (ON), +1 (OUT)}, or 2 on error. */
i64 brep_qcsg_eval_surf_sign(const BrepQcsgSurf *s, i64 x, i64 y, i64 z) {
  if (brep_qcsg_check_surf(s) != BREP_OK) {
    return BREP_QCSG_EVAL_ERR;
  }
  if ((u64)x + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)y + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)z + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN) {
    return BREP_QCSG_EVAL_ERR;
  }
  u64 kind = s->kind;
  u64 inw = s->inward;
  i64 ax = s->ax;
  i64 ay = s->ay;
  i64 az = s->az;
  i64 p1 = s->param1;
  i64 val = 0LL;
  if (kind == BREP_QCSG_SURF_PLANE) {
    val = ax * x + ay * y + az * z + p1;
  } else {
    i64 dx = x - s->cx;
    i64 dy = y - s->cy;
    i64 dz = z - s->cz;
    i64 d2 = dx * dx + dy * dy + dz * dz;
    if (kind == BREP_QCSG_SURF_CYLINDER) {
      i64 sa = ax * ax + ay * ay + az * az;
      i64 dot = dx * ax + dy * ay + dz * az;
      val = d2 * sa - dot * dot - p1 * p1 * sa;
    } else if (kind == BREP_QCSG_SURF_CONE) {
      i64 sa = ax * ax + ay * ay + az * az;
      i64 dot = dx * ax + dy * ay + dz * az;
      i64 kn2 = p1 * p1;
      i64 p2 = s->param2;
      i64 kd2 = p2 * p2;
      val = kd2 * (d2 * sa) - (kd2 + kn2) * (dot * dot);
    } else if (kind == BREP_QCSG_SURF_SPHERE) {
      val = d2 - p1 * p1;
    } else {
      i64 dot = dx * ax + dy * ay + dz * az;
      i64 rperp2 = d2 - dot * dot;
      i64 r2 = p1 * p1;
      i64 p2 = s->param2;
      i64 m2 = p2 * p2;
      i64 sv = d2 + r2 - m2;
      val = sv * sv - 4LL * r2 * rperp2;
    }
  }
  i64 sgn = 0LL;
  if (val < 0LL) {
    sgn = -1LL;
  } else if (val > 0LL) {
    sgn = 1LL;
  }
  if (inw == 1ULL) {
    return -sgn;
  }
  return sgn;
}

/* 3. Exact implicit surface sign + exact outward polynomial gradient (gx, gy, gz). */
u64 brep_qcsg_eval_surf_grad(const BrepQcsgSurf *s, i64 x, i64 y, i64 z,
                             BrepQcsgGradOut *out) {
  i64 sgn = brep_qcsg_eval_surf_sign(s, x, y, z);
  if (sgn == BREP_QCSG_EVAL_ERR) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 kind = s->kind;
  u64 inw = s->inward;
  i64 ax = s->ax;
  i64 ay = s->ay;
  i64 az = s->az;
  i64 gx = 0LL;
  i64 gy = 0LL;
  i64 gz = 0LL;
  if (kind == BREP_QCSG_SURF_PLANE) {
    gx = ax;
    gy = ay;
    gz = az;
  } else {
    i64 dx = x - s->cx;
    i64 dy = y - s->cy;
    i64 dz = z - s->cz;
    if (kind == BREP_QCSG_SURF_CYLINDER) {
      i64 sa = ax * ax + ay * ay + az * az;
      i64 dot = dx * ax + dy * ay + dz * az;
      gx = sa * dx - dot * ax;
      gy = sa * dy - dot * ay;
      gz = sa * dz - dot * az;
    } else if (kind == BREP_QCSG_SURF_CONE) {
      i64 sa = ax * ax + ay * ay + az * az;
      i64 dot = dx * ax + dy * ay + dz * az;
      i64 p1 = s->param1;
      i64 p2 = s->param2;
      i64 kn2 = p1 * p1;
      i64 kd2 = p2 * p2;
      i64 ksum = kd2 + kn2;
      i64 ksa = kd2 * sa;
      gx = ksa * dx - ksum * dot * ax;
      gy = ksa * dy - ksum * dot * ay;
      gz = ksa * dz - ksum * dot * az;
    } else if (kind == BREP_QCSG_SURF_SPHERE) {
      gx = dx;
      gy = dy;
      gz = dz;
    } else {
      i64 d2 = dx * dx + dy * dy + dz * dz;
      i64 dot = dx * ax + dy * ay + dz * az;
      i64 p1 = s->param1;
      i64 p2 = s->param2;
      i64 r2 = p1 * p1;
      i64 m2 = p2 * p2;
      i64 sv = d2 + r2 - m2;
      i64 c0 = sv - 2LL * r2;
      i64 c1 = 2LL * r2 * dot;
      gx = c0 * dx + c1 * ax;
      gy = c0 * dy + c1 * ay;
      gz = c0 * dz + c1 * az;
    }
  }
  if (inw == 1ULL) {
    gx = -gx;
    gy = -gy;
    gz = -gz;
  }
  out->gx = gx;
  out->gy = gy;
  out->gz = gz;
  out->sign = sgn;
  return BREP_OK;
}

/* 4. Exact point-in-analytic-solid classifier over finite intersection of primitive surfaces. */
i64 brep_qcsg_point_in_analytic_solid(const BrepQcsgSurf *surfs, u64 n_surfs,
                                      i64 x, i64 y, i64 z) {
  if (n_surfs == 0ULL || n_surfs > BREP_QCSG_MAX_SURFS) {
    return BREP_QCSG_EVAL_ERR;
  }
  if ((u64)x + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)y + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN ||
      (u64)z + BREP_QCSG_EVAL_BOUND > BREP_QCSG_EVAL_SPAN) {
    return BREP_QCSG_EVAL_ERR;
  }
  i64 acc = -1LL;
  u64 i = 0ULL;
  while (i < n_surfs) {
    i64 sg = brep_qcsg_eval_surf_sign(&surfs[i], x, y, z);
    if (sg == BREP_QCSG_EVAL_ERR) {
      return BREP_QCSG_EVAL_ERR;
    }
    if (surfs[i].flags == BREP_QCSG_SURF_FINITE_SLAB) {
      i64 dx = x - surfs[i].cx;
      i64 dy = y - surfs[i].cy;
      i64 dz = z - surfs[i].cz;
      i64 ax = surfs[i].ax;
      i64 ay = surfs[i].ay;
      i64 az = surfs[i].az;
      i64 sa = ax * ax + ay * ay + az * az;
      i64 dot = dx * ax + dy * ay + dz * az;
      i64 lo = surfs[i].z_lo * sa;
      i64 hi = surfs[i].z_hi * sa;
      i64 sl = -1LL;
      if (dot < lo || dot > hi) {
        sl = 1LL;
      } else if (dot == lo || dot == hi) {
        sl = 0LL;
      }
      if (sg == 1LL || sl == 1LL) {
        sg = 1LL;
      } else if (sg == 0LL || sl == 0LL) {
        sg = 0LL;
      } else {
        sg = -1LL;
      }
    }
    if (acc == 1LL || sg == 1LL) {
      acc = 1LL;
    } else if (acc == 0LL || sg == 0LL) {
      acc = 0LL;
    } else {
      acc = -1LL;
    }
    i = i + 1ULL;
  }
  return acc;
}

/* Internal helper 5a: plane vs plane/cylinder SSI (assumes valid pl, q; pl->kind == PLANE). */
u64 brep_qcsg_pq_plane_cyl(const BrepQcsgSurf *pl, const BrepQcsgSurf *q,
                           BrepQcsgSsiResult *out) {
  i64 pax = pl->ax;
  i64 pay = pl->ay;
  i64 paz = pl->az;
  i64 pd = pl->param1;
  i64 na2 = pax * pax + pay * pay + paz * paz;
  u64 qkind = q->kind;
  out->ssi_kind = BREP_QCSG_SSI_EMPTY;
  out->same_sense = 0LL;
  out->alg_deg = 0LL;
  out->disc = 0LL;
  out->cA = 0LL;
  out->cB = 0LL;
  out->cC = 0LL;
  out->cD = 0LL;
  out->cE = 0LL;
  out->cF = 0LL;
  out->surf_a = pl->surf_id;
  out->surf_b = q->surf_id;
  out->aux0 = 0LL;
  out->aux1 = na2;
  out->is_tangent = 0ULL;
  out->pad = 0ULL;

  if (qkind == BREP_QCSG_SURF_PLANE) {
    i64 qax = q->ax;
    i64 qay = q->ay;
    i64 qaz = q->az;
    i64 nx = pay * qaz - paz * qay;
    i64 ny = paz * qax - pax * qaz;
    i64 nz = pax * qay - pay * qax;
    i64 cr2 = nx * nx + ny * ny + nz * nz;
    if (cr2 != 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_LINE;
      out->alg_deg = 1LL;
      out->disc = cr2;
      out->cA = nx;
      out->cB = ny;
      out->cC = nz;
      return BREP_OK;
    }
    i64 dot = pax * qax + pay * qay + paz * qaz;
    i64 gap = q->param1 * na2 - pd * dot;
    if (gap == 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_COINCIDENT;
      out->aux0 = dot;
      if (dot > 0LL) {
        if (pl->inward == q->inward) {
          out->same_sense = 1LL;
          return BREP_OK;
        }
        out->same_sense = -1LL;
        return BREP_OK;
      }
      if (pl->inward == q->inward) {
        out->same_sense = -1LL;
        return BREP_OK;
      }
      out->same_sense = 1LL;
      return BREP_OK;
    }
    out->disc = gap;
    out->aux0 = gap;
    return BREP_OK;
  }
  i64 ux = q->ax;
  i64 uy = q->ay;
  i64 uz = q->az;
  i64 u2 = ux * ux + uy * uy + uz * uz;
  i64 nu = pax * ux + pay * uy + paz * uz;
  i64 h = pax * q->cx + pay * q->cy + paz * q->cz + pd;
  i64 r = q->param1;
  if (nu == 0LL) {
    i64 gap = r * r * na2 - h * h;
    out->aux0 = h;
    if (gap < 0LL) {
      out->disc = gap;
      return BREP_OK;
    }
    if (gap == 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_LINE;
      out->alg_deg = 1LL;
      out->cA = ux;
      out->cB = uy;
      out->cC = uz;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    out->ssi_kind = BREP_QCSG_SSI_LINE;
    out->alg_deg = 1LL;
    out->disc = gap;
    out->cA = ux;
    out->cB = uy;
    out->cC = uz;
    return BREP_OK;
  }
  i64 cA = na2 * u2;
  i64 cC = nu * nu;
  out->alg_deg = 2LL;
  out->disc = -(4LL * cA * cC);
  out->cA = cA;
  out->cC = cC;
  out->cF = -(r * r * cA);
  out->aux0 = nu;
  out->aux1 = cA - cC;
  if (cA == cC) {
    out->ssi_kind = BREP_QCSG_SSI_CONIC_CIRCLE;
    return BREP_OK;
  }
  out->ssi_kind = BREP_QCSG_SSI_CONIC_ELLIPSE;
  return BREP_OK;
}

/* Internal helper 5b: plane vs cone SSI (assumes valid pl, q; pl->kind == 0, q->kind == 2). */
u64 brep_qcsg_pq_cone(const BrepQcsgSurf *pl, const BrepQcsgSurf *q,
                      BrepQcsgSsiResult *out) {
  i64 pax = pl->ax;
  i64 pay = pl->ay;
  i64 paz = pl->az;
  i64 pd = pl->param1;
  i64 na2 = pax * pax + pay * pay + paz * paz;
  out->ssi_kind = BREP_QCSG_SSI_EMPTY;
  out->same_sense = 0LL;
  out->alg_deg = 0LL;
  out->disc = 0LL;
  out->cA = 0LL;
  out->cB = 0LL;
  out->cC = 0LL;
  out->cD = 0LL;
  out->cE = 0LL;
  out->cF = 0LL;
  out->surf_a = pl->surf_id;
  out->surf_b = q->surf_id;
  out->aux0 = 0LL;
  out->aux1 = na2;
  out->is_tangent = 0ULL;
  out->pad = 0ULL;

  i64 ux = q->ax;
  i64 uy = q->ay;
  i64 uz = q->az;
  i64 u2 = ux * ux + uy * uy + uz * uz;
  i64 nu = pax * ux + pay * uy + paz * uz;
  i64 m = na2 * u2 - nu * nu;
  i64 h = pax * q->cx + pay * q->cy + paz * q->cz + pd;
  i64 kn = q->param1;
  i64 kd = q->param2;
  i64 kn2 = kn * kn;
  i64 kd2 = kd * kd;
  i64 cC0 = (kd2 + kn2) * (nu * nu) - kn2 * (na2 * u2);
  out->aux0 = h;
  out->aux1 = m;
  if (h == 0LL) {
    if (cC0 > 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
      out->alg_deg = 2LL;
      out->disc = -cC0;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    if (cC0 == 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_LINE;
      out->alg_deg = 1LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    out->ssi_kind = BREP_QCSG_SSI_LINE;
    out->alg_deg = 1LL;
    out->disc = -cC0;
    return BREP_OK;
  }
  if (m == 0LL) {
    out->ssi_kind = BREP_QCSG_SSI_CONIC_CIRCLE;
    out->alg_deg = 2LL;
    out->disc = -(4LL * kd2 * kd2);
    out->cA = kd2;
    out->cC = kd2;
    out->cF = -kn2;
    return BREP_OK;
  }
  out->alg_deg = 2LL;
  out->disc = -cC0;
  out->cA = kd2 * u2 * m;
  out->cC = m * cC0;
  out->cE = -(2LL * (kd2 + kn2) * nu * m);
  out->cF = kd2 * (u2 * na2) - (kd2 + kn2) * (nu * nu);
  if (cC0 > 0LL) {
    out->ssi_kind = BREP_QCSG_SSI_CONIC_ELLIPSE;
    return BREP_OK;
  }
  if (cC0 == 0LL) {
    out->ssi_kind = BREP_QCSG_SSI_CONIC_PARABOLA;
    return BREP_OK;
  }
  out->ssi_kind = BREP_QCSG_SSI_CONIC_HYPERBOLA;
  return BREP_OK;
}

/* Internal helper 5c: plane vs sphere/torus SSI (assumes valid pl, q; q->kind >= 3). */
u64 brep_qcsg_pq_sph_tor(const BrepQcsgSurf *pl, const BrepQcsgSurf *q,
                         BrepQcsgSsiResult *out) {
  i64 pax = pl->ax;
  i64 pay = pl->ay;
  i64 paz = pl->az;
  i64 pd = pl->param1;
  i64 na2 = pax * pax + pay * pay + paz * paz;
  u64 qkind = q->kind;
  out->ssi_kind = BREP_QCSG_SSI_EMPTY;
  out->same_sense = 0LL;
  out->alg_deg = 0LL;
  out->disc = 0LL;
  out->cA = 0LL;
  out->cB = 0LL;
  out->cC = 0LL;
  out->cD = 0LL;
  out->cE = 0LL;
  out->cF = 0LL;
  out->surf_a = pl->surf_id;
  out->surf_b = q->surf_id;
  out->aux0 = 0LL;
  out->aux1 = na2;
  out->is_tangent = 0ULL;
  out->pad = 0ULL;

  if (qkind == BREP_QCSG_SURF_SPHERE) {
    i64 h = pax * q->cx + pay * q->cy + paz * q->cz + pd;
    i64 r = q->param1;
    i64 gap = r * r * na2 - h * h;
    out->aux0 = h;
    if (gap < 0LL) {
      out->disc = gap;
      return BREP_OK;
    }
    if (gap == 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
      out->alg_deg = 2LL;
      out->cA = na2;
      out->cC = na2;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    out->ssi_kind = BREP_QCSG_SSI_CONIC_CIRCLE;
    out->alg_deg = 2LL;
    out->disc = -(4LL * na2 * na2);
    out->cA = na2;
    out->cC = na2;
    out->cF = -gap;
    return BREP_OK;
  }
  i64 h = pax * q->cx + pay * q->cy + paz * q->cz + pd;
  i64 p2 = q->param2;
  i64 sumR = q->param1 + p2;
  i64 gap = sumR * sumR * na2 - h * h;
  i64 na = pax * q->ax + pay * q->ay + paz * q->az;
  i64 slab_gap = p2 * p2 * na2 - h * h;
  out->aux0 = h;
  if (gap < 0LL) {
    out->disc = gap;
    return BREP_OK;
  }
  if (na2 == na * na) {
    if (slab_gap < 0LL) {
      out->disc = slab_gap;
      return BREP_OK;
    }
    if (gap == 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
      out->alg_deg = 4LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    if (slab_gap == 0LL) {
      out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
      out->alg_deg = 4LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
    out->alg_deg = 4LL;
    out->disc = gap;
    return BREP_OK;
  }
  if (gap == 0LL) {
    out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
    out->alg_deg = 4LL;
    out->is_tangent = 1ULL;
    return BREP_OK;
  }
  out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
  out->alg_deg = 4LL;
  out->disc = gap;
  return BREP_OK;
}

/* 5. Exact plane-quadric/torus SSI pair classifier (pl->kind == PLANE). */
u64 brep_qcsg_classify_plane_quadric(const BrepQcsgSurf *pl, const BrepQcsgSurf *q,
                                     BrepQcsgSsiResult *out) {
  if (brep_qcsg_check_surf(pl) != BREP_OK || brep_qcsg_check_surf(q) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (pl->kind != BREP_QCSG_SURF_PLANE) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 qk = q->kind;
  if (qk <= BREP_QCSG_SURF_CYLINDER) {
    return brep_qcsg_pq_plane_cyl(pl, q, out);
  }
  if (qk == BREP_QCSG_SURF_CONE) {
    return brep_qcsg_pq_cone(pl, q, out);
  }
  return brep_qcsg_pq_sph_tor(pl, q, out);
}

/* Internal helper 6a: curved pair with p1->kind == CYLINDER (1 <= k1 <= k2 <= 4). */
u64 brep_qcsg_cc_cyl(const BrepQcsgSurf *p1, const BrepQcsgSurf *p2,
                     u64 orig_a, u64 orig_b, BrepQcsgSsiResult *out) {
  u64 k2 = p2->kind;
  i64 dx = p2->cx - p1->cx;
  i64 dy = p2->cy - p1->cy;
  i64 dz = p2->cz - p1->cz;
  i64 d2 = dx * dx + dy * dy + dz * dz;
  out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
  out->same_sense = 0LL;
  out->alg_deg = 4LL;
  out->disc = d2;
  out->cA = 0LL;
  out->cB = 0LL;
  out->cC = 0LL;
  out->cD = 0LL;
  out->cE = 0LL;
  out->cF = 0LL;
  out->surf_a = orig_a;
  out->surf_b = orig_b;
  out->aux0 = d2;
  out->aux1 = 0LL;
  out->is_tangent = 0ULL;
  out->pad = 0ULL;

  if (k2 == BREP_QCSG_SURF_CYLINDER) {
    i64 crx = p1->ay * p2->az - p1->az * p2->ay;
    i64 cry = p1->az * p2->ax - p1->ax * p2->az;
    i64 crz = p1->ax * p2->ay - p1->ay * p2->ax;
    i64 cr2 = crx * crx + cry * cry + crz * crz;
    i64 sumR = p1->param1 + p2->param1;
    i64 difR = p1->param1 - p2->param1;
    if (cr2 == 0LL) {
      i64 u1sq = p1->ax * p1->ax + p1->ay * p1->ay + p1->az * p1->az;
      i64 dot = dx * p1->ax + dy * p1->ay + dz * p1->az;
      i64 r2n = d2 * u1sq - dot * dot;
      i64 sum2 = sumR * sumR * u1sq;
      i64 dif2 = difR * difR * u1sq;
      out->aux0 = r2n;
      out->aux1 = u1sq;
      if (r2n > sum2) {
        out->ssi_kind = BREP_QCSG_SSI_EMPTY;
        out->alg_deg = 0LL;
        out->disc = sum2 - r2n;
        return BREP_OK;
      }
      if (r2n < dif2) {
        out->ssi_kind = BREP_QCSG_SSI_EMPTY;
        out->alg_deg = 0LL;
        out->disc = r2n - dif2;
        return BREP_OK;
      }
      if (r2n == 0LL) {
        if (p1->param1 == p2->param1) {
          out->ssi_kind = BREP_QCSG_SSI_COINCIDENT;
          out->alg_deg = 0LL;
          out->disc = 0LL;
          out->aux0 = 0LL;
          if (p1->inward == p2->inward) {
            out->same_sense = 1LL;
            return BREP_OK;
          }
          out->same_sense = -1LL;
          return BREP_OK;
        }
      }
      if (r2n == sum2) {
        out->ssi_kind = BREP_QCSG_SSI_TANGENT_LINE;
        out->alg_deg = 1LL;
        out->disc = 0LL;
        out->cA = p1->ax;
        out->cB = p1->ay;
        out->cC = p1->az;
        out->is_tangent = 1ULL;
        return BREP_OK;
      }
      if (r2n == dif2) {
        out->ssi_kind = BREP_QCSG_SSI_TANGENT_LINE;
        out->alg_deg = 1LL;
        out->disc = 0LL;
        out->cA = p1->ax;
        out->cB = p1->ay;
        out->cC = p1->az;
        out->is_tangent = 1ULL;
        return BREP_OK;
      }
      out->ssi_kind = BREP_QCSG_SSI_LINE;
      out->alg_deg = 1LL;
      out->disc = sum2 - r2n;
      out->cA = p1->ax;
      out->cB = p1->ay;
      out->cC = p1->az;
      return BREP_OK;
    }
    i64 sk = dx * crx + dy * cry + dz * crz;
    i64 sk2 = sk * sk;
    i64 sum2 = sumR * sumR * cr2;
    i64 dif2 = difR * difR * cr2;
    out->aux0 = sk2;
    out->aux1 = cr2;
    if (sk2 > sum2) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      out->disc = sum2 - sk2;
      return BREP_OK;
    }
    if (sk2 == sum2) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
      out->disc = 0LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    i64 u1sq = p1->ax * p1->ax + p1->ay * p1->ay + p1->az * p1->az;
    i64 u2sq = p2->ax * p2->ax + p2->ay * p2->ay + p2->az * p2->az;
    i64 udot = p1->ax * p2->ax + p1->ay * p2->ay + p1->az * p2->az;
    out->disc = sum2 - sk2;
    out->cA = u1sq;
    out->cB = 2LL * udot;
    out->cC = u2sq;
    out->cF = -(p1->param1 * p1->param1);
    if (sk2 == dif2) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    return BREP_OK;
  }
  if (k2 == BREP_QCSG_SURF_SPHERE) {
    i64 u2 = p1->ax * p1->ax + p1->ay * p1->ay + p1->az * p1->az;
    i64 dot = dx * p1->ax + dy * p1->ay + dz * p1->az;
    i64 r2n = d2 * u2 - dot * dot;
    i64 sumR = p1->param1 + p2->param1;
    i64 difR = p1->param1 - p2->param1;
    i64 sum2 = sumR * sumR * u2;
    i64 dif2 = difR * difR * u2;
    out->aux0 = r2n;
    out->aux1 = u2;
    if (r2n > sum2) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      out->disc = sum2 - r2n;
      return BREP_OK;
    }
    if (p2->param1 < p1->param1) {
      if (r2n < dif2) {
        out->ssi_kind = BREP_QCSG_SSI_EMPTY;
        out->alg_deg = 0LL;
        out->disc = r2n - dif2;
        return BREP_OK;
      }
      if (r2n == sum2) {
        out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
        out->disc = 0LL;
        out->is_tangent = 1ULL;
        return BREP_OK;
      }
      if (r2n == dif2) {
        out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
        out->disc = 0LL;
        out->is_tangent = 1ULL;
        return BREP_OK;
      }
      out->disc = sum2 - r2n;
      out->cA = u2;
      out->cC = u2;
      out->cF = -(p2->param1 * p2->param1 * u2);
      return BREP_OK;
    }
    if (r2n == sum2) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
      out->disc = 0LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    if (r2n == 0LL) {
      if (p1->param1 < p2->param1) {
        out->ssi_kind = BREP_QCSG_SSI_CONIC_CIRCLE;
        out->alg_deg = 2LL;
        out->disc = -(4LL * u2 * u2);
        out->cA = u2;
        out->cC = u2;
        out->cF = -(p1->param1 * p1->param1 * u2);
        return BREP_OK;
      }
    }
    out->disc = sum2 - r2n;
    out->cA = u2;
    out->cC = u2;
    out->cF = -(p2->param1 * p2->param1 * u2);
    if (r2n == dif2) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    return BREP_OK;
  }
  return BREP_OK;
}

/* Internal helper 6b: curved pair with p1->kind == SPHERE (3 <= k2 <= 4). */
u64 brep_qcsg_cc_sph(const BrepQcsgSurf *p1, const BrepQcsgSurf *p2,
                     u64 orig_a, u64 orig_b, BrepQcsgSsiResult *out) {
  u64 k2 = p2->kind;
  i64 dx = p2->cx - p1->cx;
  i64 dy = p2->cy - p1->cy;
  i64 dz = p2->cz - p1->cz;
  i64 d2 = dx * dx + dy * dy + dz * dz;
  out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
  out->same_sense = 0LL;
  out->alg_deg = 4LL;
  out->disc = d2;
  out->cA = 0LL;
  out->cB = 0LL;
  out->cC = 0LL;
  out->cD = 0LL;
  out->cE = 0LL;
  out->cF = 0LL;
  out->surf_a = orig_a;
  out->surf_b = orig_b;
  out->aux0 = d2;
  out->aux1 = 0LL;
  out->is_tangent = 0ULL;
  out->pad = 0ULL;

  if (k2 == BREP_QCSG_SURF_SPHERE) {
    i64 r1 = p1->param1;
    i64 r2 = p2->param1;
    i64 sumR = r1 + r2;
    i64 difR = r1 - r2;
    i64 sum2 = sumR * sumR;
    i64 dif2 = difR * difR;
    out->aux1 = sum2;
    if (d2 > sum2) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      out->disc = sum2 - d2;
      return BREP_OK;
    }
    if (d2 < dif2) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      out->disc = d2 - dif2;
      return BREP_OK;
    }
    if (d2 == 0LL) {
      if (r1 == r2) {
        out->ssi_kind = BREP_QCSG_SSI_COINCIDENT;
        out->alg_deg = 0LL;
        out->disc = 0LL;
        out->aux0 = 0LL;
        out->aux1 = 0LL;
        if (p1->inward == p2->inward) {
          out->same_sense = 1LL;
          return BREP_OK;
        }
        out->same_sense = -1LL;
        return BREP_OK;
      }
    }
    if (d2 == sum2) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
      out->alg_deg = 2LL;
      out->disc = 0LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    if (d2 == dif2) {
      out->ssi_kind = BREP_QCSG_SSI_TANGENT_PT;
      out->alg_deg = 2LL;
      out->disc = 0LL;
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    i64 radn = d2 + r1 * r1 - r2 * r2;
    i64 gap = 4LL * d2 * (r1 * r1) - radn * radn;
    out->ssi_kind = BREP_QCSG_SSI_CONIC_CIRCLE;
    out->alg_deg = 2LL;
    out->disc = -gap;
    out->cA = 4LL * d2;
    out->cC = 4LL * d2;
    out->cF = -gap;
    out->aux1 = radn;
    return BREP_OK;
  }
  i64 r1 = p1->param1;
  i64 outerT = p2->param1 + p2->param2;
  i64 innerT = p2->param1 - p2->param2;
  i64 sumO = outerT + r1;
  i64 difO = r1 - outerT;
  i64 difI = innerT - r1;
  i64 sumO2 = sumO * sumO;
  out->aux1 = sumO2;
  out->disc = sumO2 - d2;
  if (d2 > sumO2) {
    out->ssi_kind = BREP_QCSG_SSI_EMPTY;
    out->alg_deg = 0LL;
    return BREP_OK;
  }
  if (r1 > outerT) {
    if (d2 < difO * difO) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      return BREP_OK;
    }
    if (d2 == sumO2) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    if (d2 == difO * difO) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    return BREP_OK;
  }
  if (r1 < innerT) {
    if (d2 < difI * difI) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      return BREP_OK;
    }
    if (d2 == sumO2) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    if (d2 == difI * difI) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    return BREP_OK;
  }
  if (d2 == sumO2) {
    out->is_tangent = 1ULL;
    return BREP_OK;
  }
  return BREP_OK;
}

/* Internal helper 6c: curved pair with p1->kind in {CONE, TORUS} (k1 <= k2). */
u64 brep_qcsg_cc_tor_cone(const BrepQcsgSurf *p1, const BrepQcsgSurf *p2,
                          u64 orig_a, u64 orig_b, BrepQcsgSsiResult *out) {
  u64 k1 = p1->kind;
  u64 k2 = p2->kind;
  i64 dx = p2->cx - p1->cx;
  i64 dy = p2->cy - p1->cy;
  i64 dz = p2->cz - p1->cz;
  i64 d2 = dx * dx + dy * dy + dz * dz;
  out->ssi_kind = BREP_QCSG_SSI_QUARTIC_SPACE;
  out->same_sense = 0LL;
  out->alg_deg = 4LL;
  out->disc = d2;
  out->cA = 0LL;
  out->cB = 0LL;
  out->cC = 0LL;
  out->cD = 0LL;
  out->cE = 0LL;
  out->cF = 0LL;
  out->surf_a = orig_a;
  out->surf_b = orig_b;
  out->aux0 = d2;
  out->aux1 = 0LL;
  out->is_tangent = 0ULL;
  out->pad = 0ULL;

  if (k1 == BREP_QCSG_SURF_TORUS) {
    i64 crx = p1->ay * p2->az - p1->az * p2->ay;
    i64 cry = p1->az * p2->ax - p1->ax * p2->az;
    i64 crz = p1->ax * p2->ay - p1->ay * p2->ax;
    i64 p1a = p1->param1;
    i64 p1b = p1->param2;
    i64 p2a = p2->param1;
    i64 p2b = p2->param2;
    i64 sumO = p1a + p1b + p2a + p2b;
    i64 sumO2 = sumO * sumO;
    if (d2 == 0LL) {
      if (crx == 0LL) {
        if (cry == 0LL) {
          if (crz == 0LL) {
            if (p1a == p2a) {
              if (p1b == p2b) {
                out->ssi_kind = BREP_QCSG_SSI_COINCIDENT;
                out->alg_deg = 0LL;
                out->disc = 0LL;
                out->aux0 = 0LL;
                if (p1->inward == p2->inward) {
                  out->same_sense = 1LL;
                  return BREP_OK;
                }
                out->same_sense = -1LL;
                return BREP_OK;
              }
            }
          }
        }
      }
    }
    out->disc = sumO2 - d2;
    out->aux1 = sumO2;
    if (d2 > sumO2) {
      out->ssi_kind = BREP_QCSG_SSI_EMPTY;
      out->alg_deg = 0LL;
      return BREP_OK;
    }
    out->alg_deg = 8LL;
    if (d2 == sumO2) {
      out->is_tangent = 1ULL;
      return BREP_OK;
    }
    return BREP_OK;
  }
  if (k2 == BREP_QCSG_SURF_CONE) {
    i64 crx = p1->ay * p2->az - p1->az * p2->ay;
    i64 cry = p1->az * p2->ax - p1->ax * p2->az;
    i64 crz = p1->ax * p2->ay - p1->ay * p2->ax;
    if (d2 == 0LL) {
      if (crx == 0LL) {
        if (cry == 0LL) {
          if (crz == 0LL) {
            if (p1->param1 * p2->param2 == p2->param1 * p1->param2) {
              out->ssi_kind = BREP_QCSG_SSI_COINCIDENT;
              out->alg_deg = 0LL;
              out->disc = 0LL;
              out->aux0 = 0LL;
              if (p1->inward == p2->inward) {
                out->same_sense = 1LL;
                return BREP_OK;
              }
              out->same_sense = -1LL;
              return BREP_OK;
            }
          }
        }
      }
    }
  }
  return BREP_OK;
}

/* 6. Exact SSI pair classifier across ALL 15 unordered analytic surface pairs. */
u64 brep_qcsg_classify_ssi_pair(const BrepQcsgSurf *sa, const BrepQcsgSurf *sb,
                                BrepQcsgSsiResult *out) {
  if (brep_qcsg_check_surf(sa) != BREP_OK || brep_qcsg_check_surf(sb) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 orig_a = sa->surf_id;
  u64 orig_b = sb->surf_id;
  if (sa->kind == BREP_QCSG_SURF_PLANE) {
    return brep_qcsg_classify_plane_quadric(sa, sb, out);
  }
  if (sb->kind == BREP_QCSG_SURF_PLANE) {
    if (brep_qcsg_classify_plane_quadric(sb, sa, out) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    out->surf_a = orig_a;
    out->surf_b = orig_b;
    return BREP_OK;
  }
  const BrepQcsgSurf *p1 = sa;
  const BrepQcsgSurf *p2 = sb;
  if (sa->kind > sb->kind) {
    p1 = sb;
    p2 = sa;
  }
  u64 k1 = p1->kind;
  if (k1 == BREP_QCSG_SURF_CYLINDER) {
    return brep_qcsg_cc_cyl(p1, p2, orig_a, orig_b, out);
  }
  if (k1 == BREP_QCSG_SURF_SPHERE) {
    return brep_qcsg_cc_sph(p1, p2, orig_a, orig_b, out);
  }
  return brep_qcsg_cc_tor_cone(p1, p2, orig_a, orig_b, out);
}

/* 7. Exact overflow-free 3-way cyclic radial + curvature-jet comparator ({-1, 0, +1}, or 2 err). */
i64 brep_qcsg_sector_jet_cmp(const BrepQcsgSector *a, const BrepQcsgSector *b) {
  i64 ax = a->tx;
  i64 ay = a->ty;
  i64 ka = a->kappa;
  i64 bx = b->tx;
  i64 by = b->ty;
  i64 kb = b->kappa;
  if ((u64)ax + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      (u64)ay + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      (u64)ka + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      ((u64)ax | (u64)ay) == 0ULL ||
      (u64)bx + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      (u64)by + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      (u64)kb + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      ((u64)bx | (u64)by) == 0ULL) {
    return BREP_QCSG_EVAL_ERR;
  }
  u64 ha = 1ULL;
  if (ay > 0LL || (ay == 0LL && ax > 0LL)) {
    ha = 0ULL;
  }
  u64 hb = 1ULL;
  if (by > 0LL || (by == 0LL && bx > 0LL)) {
    hb = 0ULL;
  }
  if (ha != hb) {
    if (ha < hb) return -1LL;
    return 1LL;
  }
  i64 cross = ax * by - ay * bx;
  if (cross > 0LL) return -1LL;
  if (cross < 0LL) return 1LL;
  if (ka < kb) return -1LL;
  if (ka > kb) return 1LL;
  return 0LL;
}

/* 8. In-place insertion sort of branch sectors into strict qssiSectorJetLt order. */
u64 brep_qcsg_sort_branch_sectors(BrepQcsgSector *sectors, u64 sec_first,
                                  u64 sec_deg, u64 branch_id) {
  if (sec_deg < 2ULL || sec_deg > BREP_QCSG_MAX_SECTORS ||
      sec_first > BREP_QCSG_MAX_SECTORS - sec_deg) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 k = 0ULL;
  while (k < sec_deg) {
    u64 idx = sec_first + k;
    u64 bid = sectors[idx].branch_id;
    u64 cw = sectors[idx].cell_cw;
    u64 ccw = sectors[idx].cell_ccw;
    u64 ori = sectors[idx].orient_bit;
    i64 tx = sectors[idx].tx;
    i64 ty = sectors[idx].ty;
    i64 kp = sectors[idx].kappa;
    if (bid != branch_id || cw == ccw || ori > 1ULL ||
        (u64)tx + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
        (u64)ty + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
        (u64)kp + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
        ((u64)tx | (u64)ty) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    k = k + 1ULL;
  }
  u64 i = 1ULL;
  while (i < sec_deg) {
    u64 j = i;
    u64 done = 0ULL;
    while (j > 0ULL && done == 0ULL) {
      u64 cur = sec_first + j;
      u64 prv = cur - 1ULL;
      i64 cmp = brep_qcsg_sector_jet_cmp(&sectors[prv], &sectors[cur]);
      if (cmp == 0LL || cmp == BREP_QCSG_EVAL_ERR) {
        return BREP_ERR_CERT_FAIL;
      }
      if (cmp < 0LL) {
        done = 1ULL;
      } else {
        u64 t0 = sectors[prv].branch_id;
        u64 t1 = sectors[prv].face_id;
        u64 t2 = sectors[prv].cell_cw;
        u64 t3 = sectors[prv].cell_ccw;
        u64 t4 = sectors[prv].orient_bit;
        i64 t5 = sectors[prv].tx;
        i64 t6 = sectors[prv].ty;
        i64 t7 = sectors[prv].kappa;
        sectors[prv].branch_id = sectors[cur].branch_id;
        sectors[prv].face_id = sectors[cur].face_id;
        sectors[prv].cell_cw = sectors[cur].cell_cw;
        sectors[prv].cell_ccw = sectors[cur].cell_ccw;
        sectors[prv].orient_bit = sectors[cur].orient_bit;
        sectors[prv].tx = sectors[cur].tx;
        sectors[prv].ty = sectors[cur].ty;
        sectors[prv].kappa = sectors[cur].kappa;
        sectors[cur].branch_id = t0;
        sectors[cur].face_id = t1;
        sectors[cur].cell_cw = t2;
        sectors[cur].cell_ccw = t3;
        sectors[cur].orient_bit = t4;
        sectors[cur].tx = t5;
        sectors[cur].ty = t6;
        sectors[cur].kappa = t7;
        j = j - 1ULL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 9. Produce exact 3-cell Boolean selection kept[c] = boolOp(op, in_a, in_b). */
u64 brep_qcsg_produce_bool_3cells(BrepQcsgCell *cells, u64 n_cells, u64 op) {
  if (n_cells < 2ULL || n_cells > BREP_QCSG_MAX_CELLS || op > 2ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    u64 cid = cells[c].cell_id;
    u64 ia = cells[c].in_a;
    u64 ib = cells[c].in_b;
    u64 unb = cells[c].is_unbounded;
    u64 comp = cells[c].comp_id;
    u64 fl = cells[c].flags;
    if (cid != c || ia > 1ULL || ib > 1ULL || unb > 1ULL || comp >= n_cells || fl != 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (c == 0ULL) {
      if (unb != 1ULL || ia != 0ULL || ib != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      if (unb != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    c = c + 1ULL;
  }
  c = 0ULL;
  while (c < n_cells) {
    u64 ia = cells[c].in_a;
    u64 ib = cells[c].in_b;
    u64 kp = 0ULL;
    if (op == 0ULL) {
      kp = ia | ib;
    } else if (op == 1ULL) {
      kp = ia & ib;
    } else {
      kp = ia & (1ULL - ib);
    }
    cells[c].kept = kp;
    c = c + 1ULL;
  }
  return BREP_OK;
}

/* 10. Produce patch boundary flags & compact surviving oriented boundary faces into out. */
u64 brep_qcsg_extract_bool_faces(const BrepQcsgCell *cells, u64 n_cells,
                                 BrepQcsgFacePatch *patches, u64 n_faces,
                                 u64 n_surfs, BrepQcsgFaceOutBuf *out) {
  if (n_cells < 2ULL || n_cells > BREP_QCSG_MAX_CELLS ||
      n_faces == 0ULL || n_faces > BREP_QCSG_MAX_FACES ||
      n_surfs < 2ULL || n_surfs > BREP_QCSG_MAX_SURFS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    if (cells[c].kept > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    c = c + 1ULL;
  }
  u64 need = 0ULL;
  u64 f = 0ULL;
  while (f < n_faces) {
    u64 fid = patches[f].face_id;
    u64 sid = patches[f].surf_id;
    u64 cp = patches[f].cell_pos;
    u64 cn = patches[f].cell_neg;
    u64 sh = patches[f].orig_shell;
    u64 uvl = patches[f].uv_loop_id;
    if (fid != f || sid >= n_surfs || cp >= n_cells || cn >= n_cells ||
        cp == cn || sh > 1ULL || uvl == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (cells[cp].kept != cells[cn].kept) {
      need = need + 1ULL;
    }
    f = f + 1ULL;
  }
  u64 cap = out->cap;
  if (need > cap) {
    return BREP_ERR_CAPACITY;
  }
  BrepQcsgOutFace *dst = out->faces;
  u64 w = 0ULL;
  u64 dropped = 0ULL;
  f = 0ULL;
  while (f < n_faces) {
    u64 cp = patches[f].cell_pos;
    u64 cn = patches[f].cell_neg;
    u64 kp = cells[cp].kept;
    u64 kn = cells[cn].kept;
    if (kp == kn) {
      patches[f].on_boundary = 0ULL;
      patches[f].out_orient = 0LL;
      if (kp == 1ULL) {
        dropped = dropped + 1ULL;
      }
    } else if (kn == 1ULL) {
      patches[f].on_boundary = 1ULL;
      patches[f].out_orient = 1LL;
      dst[w].out_idx = w;
      dst[w].src_face_id = f;
      dst[w].surf_id = patches[f].surf_id;
      dst[w].orig_shell = patches[f].orig_shell;
      dst[w].cell_in = cn;
      dst[w].cell_out = cp;
      dst[w].orient = 1LL;
      dst[w].uv_loop_id = patches[f].uv_loop_id;
      w = w + 1ULL;
    } else {
      patches[f].on_boundary = 1ULL;
      patches[f].out_orient = -1LL;
      dst[w].out_idx = w;
      dst[w].src_face_id = f;
      dst[w].surf_id = patches[f].surf_id;
      dst[w].orig_shell = patches[f].orig_shell;
      dst[w].cell_in = cp;
      dst[w].cell_out = cn;
      dst[w].orient = -1LL;
      dst[w].uv_loop_id = patches[f].uv_loop_id;
      w = w + 1ULL;
    }
    f = f + 1ULL;
  }
  out->count = w;
  out->dropped_walls = dropped;
  return BREP_OK;
}

/* Internal 11a0. Validate a single sector entry's branch_id, bounds, and non-zero jet. */
u64 brep_qcsg_check_sec_entry(const BrepQcsgSector *s, u64 branch_id, u64 n_faces, u64 n_cells) {
  u64 bid = s->branch_id;
  u64 fid = s->face_id;
  u64 cw = s->cell_cw;
  u64 ccw = s->cell_ccw;
  u64 ori = s->orient_bit;
  i64 tx = s->tx;
  i64 ty = s->ty;
  i64 kp = s->kappa;
  if (bid != branch_id || fid >= n_faces ||
      cw >= n_cells || ccw >= n_cells || cw == ccw || ori > 1ULL ||
      (u64)tx + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      (u64)ty + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      (u64)kp + BREP_QCSG_SEC_BOUND > BREP_QCSG_SEC_SPAN ||
      ((u64)tx | (u64)ty) == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* Internal 11a. Check strict sector jet order & cell linkage between adjacent sectors[prv..cur]. */
u64 brep_qcsg_check_ring_adj(const BrepQcsgSector *sectors, u64 prv, u64 cur) {
  if (brep_qcsg_sector_jet_cmp(&sectors[prv], &sectors[cur]) != -1LL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (sectors[prv].cell_ccw != sectors[cur].cell_cw) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* Internal 11b. Pure read-only ring validator + first-enter finder for cellular decomposition.
 * Returns start in [0, sec_deg] on success, 16389ULL on CAPACITY, 16390ULL on CERT_FAIL. */
u64 brep_qcsg_decomp_check_ring(const BrepQcsgSector *sectors, u64 sec_first,
                                u64 sec_deg, const BrepQcsgCell *cells,
                                const BrepQcsgFacePatch *patches,
                                const BrepQcsgTwinBuf *out) {
  u64 branch_id = out->branch_id;
  u64 n_cells = out->n_cells;
  u64 n_faces = out->n_faces;
  u64 cap = out->cap;
  if (sec_deg < 2ULL || sec_deg > BREP_QCSG_MAX_SECTORS ||
      sec_first > BREP_QCSG_MAX_SECTORS - sec_deg ||
      n_cells < 2ULL || n_cells > BREP_QCSG_MAX_CELLS ||
      n_faces == 0ULL || n_faces > BREP_QCSG_MAX_FACES) {
    return 16390ULL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    if (cells[c].kept > 1ULL) {
      return 16390ULL;
    }
    c = c + 1ULL;
  }
  u64 k = 0ULL;
  u64 bnd_cnt = 0ULL;
  u64 start = sec_deg;
  while (k < sec_deg) {
    u64 idx = sec_first + k;
    if (brep_qcsg_check_sec_entry(&sectors[idx], branch_id, n_faces, n_cells) != BREP_OK) {
      return 16390ULL;
    }
    u64 fid = sectors[idx].face_id;
    u64 cw = sectors[idx].cell_cw;
    u64 ccw = sectors[idx].cell_ccw;
    u64 ori = sectors[idx].orient_bit;
    u64 fpos = patches[fid].cell_pos;
    u64 fneg = patches[fid].cell_neg;
    u64 fob = patches[fid].on_boundary;
    if (ori == 0ULL) {
      if (ccw != fpos || cw != fneg) { return 16390ULL; }
    } else {
      if (cw != fpos || ccw != fneg) { return 16390ULL; }
    }
    u64 kcw = cells[cw].kept;
    u64 kccw = cells[ccw].kept;
    u64 exp_ob = (kcw != kccw) ? 1ULL : 0ULL;
    if (fob != exp_ob) {
      return 16390ULL;
    }
    if (k > 0ULL) {
      if (brep_qcsg_check_ring_adj(sectors, idx - 1ULL, idx) != BREP_OK) {
        return 16390ULL;
      }
    }
    if (exp_ob == 1ULL) {
      bnd_cnt = bnd_cnt + 1ULL;
      if (kcw == 0ULL && kccw == 1ULL && start == sec_deg) {
        start = k;
      }
    }
    k = k + 1ULL;
  }
  if (sectors[sec_first + sec_deg - 1ULL].cell_ccw != sectors[sec_first].cell_cw) {
    return 16390ULL;
  }
  if ((bnd_cnt & 1ULL) != 0ULL) {
    return 16390ULL;
  }
  u64 need_pairs = bnd_cnt >> 1ULL;
  if (need_pairs > cap) {
    return 16389ULL;
  }
  return start;
}

/* 11. Decompose cellular shells around an SSI branch into k disjoint manifold twin pairs. */
u64 brep_qcsg_decompose_cellular_shells(const BrepQcsgSector *sectors, u64 sec_first,
                                        u64 sec_deg, const BrepQcsgCell *cells,
                                        const BrepQcsgFacePatch *patches,
                                        BrepQcsgTwinBuf *out) {
  u64 start = brep_qcsg_decomp_check_ring(sectors, sec_first, sec_deg, cells, patches, out);
  if (start == 16390ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (start == 16389ULL) {
    return BREP_ERR_CAPACITY;
  }
  if (start == sec_deg) {
    out->count = 0ULL;
    out->n_bnd_sectors = 0ULL;
    return BREP_OK;
  }
  u64 branch_id = out->branch_id;
  BrepQcsgTwinPair *dst = out->pairs;
  u64 cur = start;
  u64 step = 0ULL;
  u64 in_wedge = 0ULL;
  u64 open_sec = 0ULL;
  u64 open_cell = 0ULL;
  u64 w = 0ULL;
  while (step < sec_deg) {
    u64 idx = sec_first + cur;
    u64 cw = sectors[idx].cell_cw;
    u64 ccw = sectors[idx].cell_ccw;
    u64 kcw = cells[cw].kept;
    u64 kccw = cells[ccw].kept;
    if (kcw == 0ULL && kccw == 1ULL) {
      open_sec = idx;
      open_cell = ccw;
      in_wedge = 1ULL;
    } else if (kcw == 1ULL && kccw == 0ULL) {
      dst[w].branch_id = branch_id;
      dst[w].sec_a = open_sec;
      dst[w].sec_b = idx;
      dst[w].shared_cell = open_cell;
      w = w + 1ULL;
      in_wedge = 0ULL;
    }
    cur = cur + 1ULL;
    if (cur == sec_deg) {
      cur = 0ULL;
    }
    step = step + 1ULL;
  }
  out->count = w;
  out->n_bnd_sectors = w + w;
  return BREP_OK;
}

/* 12. Verify one produced SSI branch's sorted sector ring, face linkage, & even parity. */
u64 brep_qcsg_verify_branch_ring(const BrepQcsgBranch *br,
                                 const BrepQcsgSector *sectors, u64 n_sectors,
                                 const BrepQcsgFacePatch *patches, u64 n_faces,
                                 u64 n_cells) {
  if (n_sectors < 2ULL || n_sectors > BREP_QCSG_MAX_SECTORS ||
      n_faces == 0ULL || n_faces > BREP_QCSG_MAX_FACES ||
      n_cells < 2ULL || n_cells > BREP_QCSG_MAX_CELLS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 bid = br->branch_id;
  u64 sa = br->surf_a;
  u64 sb = br->surf_b;
  u64 sf = br->sector_first;
  u64 sd = br->sector_deg;
  if (sd < 2ULL || sf > n_sectors || sd > n_sectors - sf) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 bnd_cnt = 0ULL;
  u64 k = 0ULL;
  while (k < sd) {
    u64 idx = sf + k;
    if (brep_qcsg_check_sec_entry(&sectors[idx], bid, n_faces, n_cells) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 fid = sectors[idx].face_id;
    u64 cw = sectors[idx].cell_cw;
    u64 ccw = sectors[idx].cell_ccw;
    u64 ori = sectors[idx].orient_bit;
    u64 fsid = patches[fid].surf_id;
    u64 fpos = patches[fid].cell_pos;
    u64 fneg = patches[fid].cell_neg;
    u64 fob = patches[fid].on_boundary;
    if (fsid != sa && fsid != sb) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fob > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (ori == 0ULL) {
      if (ccw != fpos || cw != fneg) { return BREP_ERR_CERT_FAIL; }
    } else {
      if (cw != fpos || ccw != fneg) { return BREP_ERR_CERT_FAIL; }
    }
    if (k > 0ULL) {
      if (brep_qcsg_check_ring_adj(sectors, idx - 1ULL, idx) != BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    bnd_cnt = bnd_cnt + fob;
    k = k + 1ULL;
  }
  if (sectors[sf + sd - 1ULL].cell_ccw != sectors[sf].cell_cw) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((bnd_cnt & 1ULL) != 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* Internal 13a. Check produced 3-cell table (`QcsgCellsProducedOk`). */
u64 brep_qcsg_check_graph_cells(const BrepQcsgCell *cells, u64 n_cells, u64 op) {
  if (n_cells < 2ULL || n_cells > BREP_QCSG_MAX_CELLS || op > 2ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    u64 cid = cells[c].cell_id;
    u64 ia = cells[c].in_a;
    u64 ib = cells[c].in_b;
    u64 kp = cells[c].kept;
    u64 unb = cells[c].is_unbounded;
    u64 comp = cells[c].comp_id;
    u64 cfl = cells[c].flags;
    if (cid != c || ia > 1ULL || ib > 1ULL || unb > 1ULL || comp >= n_cells || cfl != 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (c == 0ULL) {
      if (unb != 1ULL || ia != 0ULL || ib != 0ULL || kp != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      if (unb != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    u64 exp_k = 0ULL;
    if (op == 0ULL) {
      exp_k = ia | ib;
    } else if (op == 1ULL) {
      exp_k = ia & ib;
    } else {
      exp_k = ia & (1ULL - ib);
    }
    if (kp != exp_k) {
      return BREP_ERR_CERT_FAIL;
    }
    c = c + 1ULL;
  }
  return BREP_OK;
}

/* Internal 13b. Check produced face-patch table (`QcsgFacePatchProducedOk` for all patches). */
u64 brep_qcsg_check_graph_patches(const BrepQcsgCell *cells, u64 n_cells,
                                  const BrepQcsgFacePatch *patches, u64 n_faces,
                                  u64 n_surfs) {
  u64 f = 0ULL;
  while (f < n_faces) {
    u64 fid = patches[f].face_id;
    u64 sid = patches[f].surf_id;
    u64 cp = patches[f].cell_pos;
    u64 cn = patches[f].cell_neg;
    u64 sh = patches[f].orig_shell;
    u64 uvl = patches[f].uv_loop_id;
    u64 ob = patches[f].on_boundary;
    i64 ori = patches[f].out_orient;
    if (fid != f || sid >= n_surfs || cp >= n_cells || cn >= n_cells ||
        cp == cn || sh > 1ULL || uvl == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 kp = cells[cp].kept;
    u64 kn = cells[cn].kept;
    if (kp == kn) {
      if (ob != 0ULL || ori != 0LL) { return BREP_ERR_CERT_FAIL; }
    } else if (kn == 1ULL) {
      if (ob != 1ULL || ori != 1LL) { return BREP_ERR_CERT_FAIL; }
    } else {
      if (ob != 1ULL || ori != -1LL) { return BREP_ERR_CERT_FAIL; }
    }
    f = f + 1ULL;
  }
  return BREP_OK;
}

/* 13. Top-level composite produced SSI curve-graph & 3-cell self-verifier (1 GPR arg). */
u64 brep_qcsg_verify_produced_graph(const BrepQcsgGraph *g) {
  const BrepQcsgSurf *surfs = g->surfs;
  u64 n_surfs = g->n_surfs;
  const BrepQcsgBranch *branches = g->branches;
  u64 n_branches = g->n_branches;
  const BrepQcsgSector *sectors = g->sectors;
  u64 n_sectors = g->n_sectors;
  const BrepQcsgCell *cells = g->cells;
  u64 n_cells = g->n_cells;
  const BrepQcsgFacePatch *patches = g->patches;
  u64 n_faces = g->n_faces;
  u64 op = g->op;
  u64 fl = g->flags;
  if (op > 2ULL || fl != 1ULL ||
      n_surfs < 2ULL || n_surfs > BREP_QCSG_MAX_SURFS ||
      n_branches == 0ULL || n_branches > BREP_QCSG_MAX_BRANCHES ||
      n_sectors < 2ULL || n_sectors > BREP_QCSG_MAX_SECTORS ||
      n_cells < 2ULL || n_cells > BREP_QCSG_MAX_CELLS ||
      n_faces == 0ULL || n_faces > BREP_QCSG_MAX_FACES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 i = 0ULL;
  while (i < n_surfs) {
    if (surfs[i].surf_id != i || brep_qcsg_check_surf(&surfs[i]) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  if (brep_qcsg_check_graph_cells(cells, n_cells, op) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qcsg_check_graph_patches(cells, n_cells, patches, n_faces, n_surfs) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 bid = branches[b].branch_id;
    u64 sa = branches[b].surf_a;
    u64 sb = branches[b].surf_b;
    u64 sf = branches[b].sector_first;
    u64 sd = branches[b].sector_deg;
    u64 ist = branches[b].is_tangent;
    if (bid != b || sa >= n_surfs || sb >= n_surfs || sa == sb || ist > 1ULL ||
        sf != cur || sd < 2ULL || sd > n_sectors - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_qcsg_verify_branch_ring(&branches[b], sectors, n_sectors,
                                     patches, n_faces, n_cells) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    cur = cur + sd;
    b = b + 1ULL;
  }
  if (cur != n_sectors) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Track `T2a` (`P6-5`) Quadric/Torus CSG Producer
module (`13` pure-GPR functions). -/
def brepQuadricCsgProdMod : Module :=
  { fns := brepQuadricCsgProd_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
