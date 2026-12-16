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
# Phase 5b Pure-GPR 3D Quadric/Torus SSI Curve-Graph & 3-Cell Boundary Certifier
  (`BRep/Src/QuadricSsiCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero heap writes (`ml = m` read-only!), `<= 6` GPR
args/fn Extended C0 kernel (`12` functions):
1. `brep_qssi_sector_jet_lt`: overflow-free CCW cyclic radial + curvature-jet comparator
   (`|tx|, |ty|, |kappa| <= 2^20`, `(tx, ty) != (0, 0)`).
2. `brep_qssi_check_surfaces`: validates plane/cylinder/cone/sphere/non-spindle torus surface
   table (`R > 0`, `R_major > r_minor > 0`, nonzero axis/normal, exact rational scale `denom`).
3. `brep_qssi_check_vert_deg` & `brep_qssi_check_verts`: exact read-only incidence-degree
   accounting (`cnt == expected_deg`, `>= 2`, even) across all critical vertices.
4. `brep_qssi_check_branches`: validates SSI curve-graph branches (`surf_a != surf_b < n_surfs`,
   `v0, v1 < n_verts`, `t_lo < t_hi`, UV-pullback links, algebraic vanishing & monotone flags,
   contiguous sector-slice partition, plus `brep_qssi_check_verts`).
5. `brep_qssi_check_one_branch_sectors` & `brep_qssi_check_edge_sectors`: validates exact 3D
   cyclic knife-edge radial + curvature-jet sector ordering and cyclic 3-cell alternation
   (`sector[k].cell_ccw == sector[(k+1)%deg].cell_cw`) around every SSI branch.
6. `brep_qssi_check_cells` & `brep_qssi_check_cells_boundary`: validates 3-cell Boolean
   partition (`cell 0` unique unbounded outer cell with `0, 0, 0`, exact `kept == boolOp`),
   2-chain internal `kept-kept` wall flux cancellation, and exact outward boundary extraction
   (`on_boundary == 1` with `flip == 1` iff `kept(cell_pos) == 1 && kept(cell_neg) == 0`).
7. `brep_qssi_check_branch_parity` & `brep_qssi_check_sector_face_parity`: cross-links every
   sector to its incident 3D face (`surf_id` & oriented `(cell_pos, cell_neg)` match) and
   certifies even 2-manifold boundary parity around every curved SSI branch (closing `Cond4`).
8. `brep_qssi_check_all`: single 1-GPR-arg composite entry point certifying all 5 stages.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.QuadricSsiCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_quadric_ssi_cert_types.h" "
#ifndef LEANQBE_BREP_QUADRIC_SSI_CERT_TYPES_H
#define LEANQBE_BREP_QUADRIC_SSI_CERT_TYPES_H

#include \"brep_types.h\"

#define BREP_QSSI_MAX_SURFS    4096ULL
#define BREP_QSSI_MAX_VERTS    4096ULL
#define BREP_QSSI_MAX_BRANCHES 4096ULL
#define BREP_QSSI_MAX_SECTORS  16384ULL
#define BREP_QSSI_MAX_CELLS    4096ULL
#define BREP_QSSI_MAX_FACES    16384ULL
#define BREP_QSSI_MAX_COORD    1048576LL
#define BREP_QSSI_SHIFT_OFFSET 1048576ULL
#define BREP_QSSI_SHIFT_MAX    2097152ULL
#define BREP_QSSI_MAX_ALG_DEG  16ULL

#define BREP_QSSI_SURF_PLANE    0ULL
#define BREP_QSSI_SURF_CYLINDER 1ULL
#define BREP_QSSI_SURF_CONE     2ULL
#define BREP_QSSI_SURF_SPHERE   3ULL
#define BREP_QSSI_SURF_TORUS    4ULL

#define BREP_QSSI_SURF_ACTIVE   1u
#define BREP_QSSI_SURF_INWARD   2u

#define BREP_QSSI_VERT_ACTIVE   1u
#define BREP_QSSI_VERT_ALG_CERT 2u

#define BREP_QSSI_BR_ACTIVE     1u
#define BREP_QSSI_BR_ALG_VANISH 2u
#define BREP_QSSI_BR_MONOTONE   4u
#define BREP_QSSI_BR_TANGENT    8u

#define BREP_QSSI_SEC_ACTIVE    1u
#define BREP_QSSI_SEC_TANGENT   2u

#define BREP_QSSI_CELL_ACTIVE   1u

#define BREP_QSSI_FACE_ACTIVE   1u
#define BREP_QSSI_FACE_CANCEL   2u

#define BREP_QSSI_CERT_ACTIVE   1ULL

/* 64-byte LP64 ABI-locked implicit quadric/torus surface descriptor (stride 64 = 2^6). */
typedef struct {
  u32 surf_id;  /* offset 0:  canonical index == i */
  u32 kind;     /* offset 4:  0=PLANE, 1=CYLINDER, 2=CONE, 3=SPHERE, 4=TORUS */
  u32 solid_id; /* offset 8:  0=SOLID_A, 1=SOLID_B */
  u32 flags;    /* offset 12: ACTIVE (1) | optional INWARD (2) */
  i64 ax;       /* offset 16: normal/axis X (|ax| <= 2^20) */
  i64 ay;       /* offset 24: normal/axis Y (|ay| <= 2^20) */
  i64 az;       /* offset 32: normal/axis Z (|az| <= 2^20) */
  i64 param1;   /* offset 40: R (cyl/sph), k_num (cone), R_major (torus), d (plane) */
  i64 param2;   /* offset 48: k_den (cone), r_minor (torus), 0 (others) */
  u64 denom;    /* offset 56: positive exact rational scale denominator (1..2^20) */
} BrepQssiSurf;

_Static_assert(sizeof(BrepQssiSurf) == 64, \"BrepQssiSurf must be 64 bytes\");
_Static_assert(offsetof(BrepQssiSurf, surf_id) == 0, \"BrepQssiSurf.surf_id\");
_Static_assert(offsetof(BrepQssiSurf, kind) == 4, \"BrepQssiSurf.kind\");
_Static_assert(offsetof(BrepQssiSurf, solid_id) == 8, \"BrepQssiSurf.solid_id\");
_Static_assert(offsetof(BrepQssiSurf, flags) == 12, \"BrepQssiSurf.flags\");
_Static_assert(offsetof(BrepQssiSurf, ax) == 16, \"BrepQssiSurf.ax\");
_Static_assert(offsetof(BrepQssiSurf, ay) == 24, \"BrepQssiSurf.ay\");
_Static_assert(offsetof(BrepQssiSurf, az) == 32, \"BrepQssiSurf.az\");
_Static_assert(offsetof(BrepQssiSurf, param1) == 40, \"BrepQssiSurf.param1\");
_Static_assert(offsetof(BrepQssiSurf, param2) == 48, \"BrepQssiSurf.param2\");
_Static_assert(offsetof(BrepQssiSurf, denom) == 56, \"BrepQssiSurf.denom\");

/* 32-byte LP64 ABI-locked SSI critical vertex descriptor (stride 32 = 2^5). */
typedef struct {
  u32 vert_id;      /* offset 0:  canonical index == v */
  u32 expected_deg; /* offset 4:  incident branch endpoint count (>= 2, even) */
  u32 crit_kind;    /* offset 8:  0=REGULAR, 1=TANGENCY, 2=SILHOUETTE, 3=TRIPLE */
  u32 flags;        /* offset 12: ACTIVE | ALG_CERT (3) */
  u32 surf_a;       /* offset 16: supporting surface A (< n_surfs) */
  u32 surf_b;       /* offset 20: supporting surface B (< n_surfs, != surf_a) */
  u32 alg_deg;      /* offset 24: algebraic degree of critical point (1..16) */
  u32 pad;          /* offset 28: reserved */
} BrepQssiVert;

_Static_assert(sizeof(BrepQssiVert) == 32, \"BrepQssiVert must be 32 bytes\");
_Static_assert(offsetof(BrepQssiVert, vert_id) == 0, \"BrepQssiVert.vert_id\");
_Static_assert(offsetof(BrepQssiVert, expected_deg) == 4, \"BrepQssiVert.expected_deg\");
_Static_assert(offsetof(BrepQssiVert, crit_kind) == 8, \"BrepQssiVert.crit_kind\");
_Static_assert(offsetof(BrepQssiVert, flags) == 12, \"BrepQssiVert.flags\");
_Static_assert(offsetof(BrepQssiVert, surf_a) == 16, \"BrepQssiVert.surf_a\");
_Static_assert(offsetof(BrepQssiVert, surf_b) == 20, \"BrepQssiVert.surf_b\");
_Static_assert(offsetof(BrepQssiVert, alg_deg) == 24, \"BrepQssiVert.alg_deg\");
_Static_assert(offsetof(BrepQssiVert, pad) == 28, \"BrepQssiVert.pad\");

/* 64-byte LP64 ABI-locked SSI curve-graph branch descriptor (stride 64 = 2^6). */
typedef struct {
  u32 branch_id;    /* offset 0:  canonical index == b */
  u32 surf_a;       /* offset 4:  first intersecting surface (< n_surfs) */
  u32 surf_b;       /* offset 8:  second intersecting surface (< n_surfs, != surf_a) */
  u32 v0;           /* offset 12: start critical vertex (< n_verts) */
  u32 v1;           /* offset 16: end critical vertex (< n_verts) */
  u32 uv_curve_a;   /* offset 20: non-zero UV pullback curve id on surf_a */
  u32 uv_curve_b;   /* offset 24: non-zero UV pullback curve id on surf_b */
  u32 flags;        /* offset 28: ACTIVE|ALG_VANISH|MONOTONE (7) | optional TANGENT (15) */
  i64 t_lo;         /* offset 32: parameter lower bound (|t_lo| <= 2^20) */
  i64 t_hi;         /* offset 40: parameter upper bound (|t_hi| <= 2^20, t_lo < t_hi) */
  u64 sector_first; /* offset 48: contiguous start index in sectors[] */
  u64 sector_deg;   /* offset 56: number of incident sectors around this branch (>= 2) */
} BrepQssiBranch;

_Static_assert(sizeof(BrepQssiBranch) == 64, \"BrepQssiBranch must be 64 bytes\");
_Static_assert(offsetof(BrepQssiBranch, branch_id) == 0, \"BrepQssiBranch.branch_id\");
_Static_assert(offsetof(BrepQssiBranch, surf_a) == 4, \"BrepQssiBranch.surf_a\");
_Static_assert(offsetof(BrepQssiBranch, surf_b) == 8, \"BrepQssiBranch.surf_b\");
_Static_assert(offsetof(BrepQssiBranch, v0) == 12, \"BrepQssiBranch.v0\");
_Static_assert(offsetof(BrepQssiBranch, v1) == 16, \"BrepQssiBranch.v1\");
_Static_assert(offsetof(BrepQssiBranch, uv_curve_a) == 20, \"BrepQssiBranch.uv_curve_a\");
_Static_assert(offsetof(BrepQssiBranch, uv_curve_b) == 24, \"BrepQssiBranch.uv_curve_b\");
_Static_assert(offsetof(BrepQssiBranch, flags) == 28, \"BrepQssiBranch.flags\");
_Static_assert(offsetof(BrepQssiBranch, t_lo) == 32, \"BrepQssiBranch.t_lo\");
_Static_assert(offsetof(BrepQssiBranch, t_hi) == 40, \"BrepQssiBranch.t_hi\");
_Static_assert(offsetof(BrepQssiBranch, sector_first) == 48, \"BrepQssiBranch.sector_first\");
_Static_assert(offsetof(BrepQssiBranch, sector_deg) == 56, \"BrepQssiBranch.sector_deg\");

/* 64-byte LP64 ABI-locked radial+curvature-jet sector around an SSI branch (stride 64 = 2^6). */
typedef struct {
  u32 branch_id;  /* offset 0:  owning SSI branch (< n_branches) */
  u32 face_id;    /* offset 4:  incident 3D face (< n_faces) */
  u32 cell_cw;    /* offset 8:  3-cell on CW side (< n_cells) */
  u32 cell_ccw;   /* offset 12: 3-cell on CCW side (< n_cells, != cell_cw) */
  u32 orient_bit; /* offset 16: 0 => (ccw=pos, cw=neg), 1 => (cw=pos, ccw=neg) */
  u32 flags;      /* offset 20: ACTIVE (1) | optional TANGENT (3) */
  i64 tx;         /* offset 24: normal-plane radial tangent X (|tx| <= 2^20) */
  i64 ty;         /* offset 32: normal-plane radial tangent Y (|ty| <= 2^20) */
  i64 kappa;      /* offset 40: signed curvature-jet rank (|kappa| <= 2^20) */
  u64 surf_id;    /* offset 48: supporting surface id (matches faces[face_id].surf_id) */
  u64 pad;        /* offset 56: reserved */
} BrepQssiSector;

_Static_assert(sizeof(BrepQssiSector) == 64, \"BrepQssiSector must be 64 bytes\");
_Static_assert(offsetof(BrepQssiSector, branch_id) == 0, \"BrepQssiSector.branch_id\");
_Static_assert(offsetof(BrepQssiSector, face_id) == 4, \"BrepQssiSector.face_id\");
_Static_assert(offsetof(BrepQssiSector, cell_cw) == 8, \"BrepQssiSector.cell_cw\");
_Static_assert(offsetof(BrepQssiSector, cell_ccw) == 12, \"BrepQssiSector.cell_ccw\");
_Static_assert(offsetof(BrepQssiSector, orient_bit) == 16, \"BrepQssiSector.orient_bit\");
_Static_assert(offsetof(BrepQssiSector, flags) == 20, \"BrepQssiSector.flags\");
_Static_assert(offsetof(BrepQssiSector, tx) == 24, \"BrepQssiSector.tx\");
_Static_assert(offsetof(BrepQssiSector, ty) == 32, \"BrepQssiSector.ty\");
_Static_assert(offsetof(BrepQssiSector, kappa) == 40, \"BrepQssiSector.kappa\");
_Static_assert(offsetof(BrepQssiSector, surf_id) == 48, \"BrepQssiSector.surf_id\");
_Static_assert(offsetof(BrepQssiSector, pad) == 56, \"BrepQssiSector.pad\");

/* 32-byte LP64 ABI-locked 3-cell Boolean partition entry (stride 32 = 2^5). */
typedef struct {
  u32 cell_id;      /* offset 0:  canonical index == c */
  u32 in_a;         /* offset 4:  0 or 1 */
  u32 in_b;         /* offset 8:  0 or 1 */
  u32 kept;         /* offset 12: 0 or 1 == boolOp(op, in_a, in_b) */
  u32 is_unbounded; /* offset 16: 1 iff c == 0 (unique outer cell: in_a=in_b=kept=0) */
  u32 comp_id;      /* offset 20: connected component id (< n_cells) */
  u32 flags;        /* offset 24: ACTIVE (1) */
  u32 pad;          /* offset 28: reserved */
} BrepQssiCell;

_Static_assert(sizeof(BrepQssiCell) == 32, \"BrepQssiCell must be 32 bytes\");
_Static_assert(offsetof(BrepQssiCell, cell_id) == 0, \"BrepQssiCell.cell_id\");
_Static_assert(offsetof(BrepQssiCell, in_a) == 4, \"BrepQssiCell.in_a\");
_Static_assert(offsetof(BrepQssiCell, in_b) == 8, \"BrepQssiCell.in_b\");
_Static_assert(offsetof(BrepQssiCell, kept) == 12, \"BrepQssiCell.kept\");
_Static_assert(offsetof(BrepQssiCell, is_unbounded) == 16, \"BrepQssiCell.is_unbounded\");
_Static_assert(offsetof(BrepQssiCell, comp_id) == 20, \"BrepQssiCell.comp_id\");
_Static_assert(offsetof(BrepQssiCell, flags) == 24, \"BrepQssiCell.flags\");
_Static_assert(offsetof(BrepQssiCell, pad) == 28, \"BrepQssiCell.pad\");

/* 32-byte LP64 ABI-locked 3D curved face & boundary extraction entry (stride 32 = 2^5). */
typedef struct {
  u32 face_id;     /* offset 0:  canonical index == f */
  u32 surf_id;     /* offset 4:  supporting surface (< n_surfs) */
  u32 cell_pos;    /* offset 8:  3-cell on +normal side (< n_cells) */
  u32 cell_neg;    /* offset 12: 3-cell on -normal side (< n_cells, != cell_pos) */
  u32 on_boundary; /* offset 16: 1 iff kept(cell_pos) != kept(cell_neg), else 0 */
  u32 flip;        /* offset 20: 1 iff kept(cell_pos) == 1 && kept(cell_neg) == 0 */
  u32 uv_loop_id;  /* offset 24: non-zero UV trimming loop certificate id */
  u32 flags;       /* offset 28: ACTIVE (1), or ACTIVE|CANCEL (3) iff kept-kept wall */
} BrepQssiFace;

_Static_assert(sizeof(BrepQssiFace) == 32, \"BrepQssiFace must be 32 bytes\");
_Static_assert(offsetof(BrepQssiFace, face_id) == 0, \"BrepQssiFace.face_id\");
_Static_assert(offsetof(BrepQssiFace, surf_id) == 4, \"BrepQssiFace.surf_id\");
_Static_assert(offsetof(BrepQssiFace, cell_pos) == 8, \"BrepQssiFace.cell_pos\");
_Static_assert(offsetof(BrepQssiFace, cell_neg) == 12, \"BrepQssiFace.cell_neg\");
_Static_assert(offsetof(BrepQssiFace, on_boundary) == 16, \"BrepQssiFace.on_boundary\");
_Static_assert(offsetof(BrepQssiFace, flip) == 20, \"BrepQssiFace.flip\");
_Static_assert(offsetof(BrepQssiFace, uv_loop_id) == 24, \"BrepQssiFace.uv_loop_id\");
_Static_assert(offsetof(BrepQssiFace, flags) == 28, \"BrepQssiFace.flags\");

/* 128-byte LP64 ABI-locked top-level composite 3D Quadric/Torus SSI certificate. */
typedef struct {
  const BrepQssiSurf   *surfs;      /* offset 0   */
  u64                   n_surfs;    /* offset 8   */
  const BrepQssiVert   *verts;      /* offset 16  */
  u64                   n_verts;    /* offset 24  */
  const BrepQssiBranch *branches;   /* offset 32  */
  u64                   n_branches; /* offset 40  */
  const BrepQssiSector *sectors;    /* offset 48  */
  u64                   n_sectors;  /* offset 56  */
  const BrepQssiCell   *cells;      /* offset 64  */
  u64                   n_cells;    /* offset 72  */
  const BrepQssiFace   *faces;      /* offset 80  */
  u64                   n_faces;    /* offset 88  */
  u64                   op;         /* offset 96:  0=UNION, 1=INTER, 2=DIFF */
  u64                   flags;      /* offset 104: BREP_QSSI_CERT_ACTIVE (1) */
  u64                   pad0;       /* offset 112: reserved */
  u64                   pad1;       /* offset 120: reserved */
} BrepQssiCert;

_Static_assert(sizeof(BrepQssiCert) == 128, \"BrepQssiCert must be 128 bytes\");
_Static_assert(offsetof(BrepQssiCert, surfs) == 0, \"BrepQssiCert.surfs\");
_Static_assert(offsetof(BrepQssiCert, n_surfs) == 8, \"BrepQssiCert.n_surfs\");
_Static_assert(offsetof(BrepQssiCert, verts) == 16, \"BrepQssiCert.verts\");
_Static_assert(offsetof(BrepQssiCert, n_verts) == 24, \"BrepQssiCert.n_verts\");
_Static_assert(offsetof(BrepQssiCert, branches) == 32, \"BrepQssiCert.branches\");
_Static_assert(offsetof(BrepQssiCert, n_branches) == 40, \"BrepQssiCert.n_branches\");
_Static_assert(offsetof(BrepQssiCert, sectors) == 48, \"BrepQssiCert.sectors\");
_Static_assert(offsetof(BrepQssiCert, n_sectors) == 56, \"BrepQssiCert.n_sectors\");
_Static_assert(offsetof(BrepQssiCert, cells) == 64, \"BrepQssiCert.cells\");
_Static_assert(offsetof(BrepQssiCert, n_cells) == 72, \"BrepQssiCert.n_cells\");
_Static_assert(offsetof(BrepQssiCert, faces) == 80, \"BrepQssiCert.faces\");
_Static_assert(offsetof(BrepQssiCert, n_faces) == 88, \"BrepQssiCert.n_faces\");
_Static_assert(offsetof(BrepQssiCert, op) == 96, \"BrepQssiCert.op\");
_Static_assert(offsetof(BrepQssiCert, flags) == 104, \"BrepQssiCert.flags\");
_Static_assert(offsetof(BrepQssiCert, pad0) == 112, \"BrepQssiCert.pad0\");
_Static_assert(offsetof(BrepQssiCert, pad1) == 120, \"BrepQssiCert.pad1\");

#endif
"

brep_c0! brepQuadricSsiCert "
#include \"brep_quadric_ssi_cert_types.h\"

/* 1. Exact overflow-free CCW cyclic radial + curvature-jet comparator (|tx|,|ty|,|k| <= 2^20). */
u64 brep_qssi_sector_jet_lt(const BrepQssiSector *a, const BrepQssiSector *b) {
  i64 ax = a->tx;
  i64 ay = a->ty;
  i64 bx = b->tx;
  i64 by = b->ty;
  i64 ka = a->kappa;
  i64 kb = b->kappa;
  u64 ha = 1ULL;
  if (ay > 0LL || (ay == 0LL && ax > 0LL)) {
    ha = 0ULL;
  }
  u64 hb = 1ULL;
  if (by > 0LL || (by == 0LL && bx > 0LL)) {
    hb = 0ULL;
  }
  if (ha != hb) {
    if (ha < hb) return 1ULL;
    return 0ULL;
  }
  i64 cross = ax * by - ay * bx;
  if (cross > 0LL) return 1ULL;
  if (cross < 0LL) return 0ULL;
  if (ka < kb) return 1ULL;
  return 0ULL;
}

/* 2. Stage 1: Validate plane/cylinder/cone/sphere/non-spindle torus surface table. */
u64 brep_qssi_check_surfaces(const BrepQssiSurf *surfs, u64 n_surfs) {
  if (n_surfs < 2ULL || n_surfs > BREP_QSSI_MAX_SURFS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 i = 0ULL;
  while (i < n_surfs) {
    u64 sid = (u64)surfs[i].surf_id;
    u64 kind = (u64)surfs[i].kind;
    u64 solid = (u64)surfs[i].solid_id;
    u32 fl = surfs[i].flags;
    if (sid != i || kind > BREP_QSSI_SURF_TORUS || solid > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fl != 1u && fl != 3u) {
      return BREP_ERR_CERT_FAIL;
    }
    i64 ax = surfs[i].ax;
    i64 ay = surfs[i].ay;
    i64 az = surfs[i].az;
    i64 p1 = surfs[i].param1;
    i64 p2 = surfs[i].param2;
    u64 den = surfs[i].denom;
    if ((u64)ax + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)ay + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)az + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)p1 + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)p2 + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX) {
      return BREP_ERR_CERT_FAIL;
    }
    if (den == 0ULL || den > BREP_QSSI_SHIFT_OFFSET) {
      return BREP_ERR_CERT_FAIL;
    }
    if (kind != BREP_QSSI_SURF_SPHERE) {
      if (ax == 0LL && ay == 0LL && az == 0LL) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    if (kind == BREP_QSSI_SURF_CYLINDER || kind == BREP_QSSI_SURF_SPHERE) {
      if (p1 <= 0LL) return BREP_ERR_CERT_FAIL;
    }
    if (kind == BREP_QSSI_SURF_CONE) {
      if (p1 <= 0LL || p2 <= 0LL) return BREP_ERR_CERT_FAIL;
    }
    if (kind == BREP_QSSI_SURF_TORUS) {
      if (p2 <= 0LL || p1 <= p2) return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 3. Helper: Exact branch-endpoint degree accounting for one critical vertex v_id. */
u64 brep_qssi_check_vert_deg(const BrepQssiBranch *branches, u64 n_branches,
                             u64 v_id, u64 expected_deg) {
  if (n_branches == 0ULL || n_branches > BREP_QSSI_MAX_BRANCHES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cnt = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 v0 = (u64)branches[b].v0;
    u64 v1 = (u64)branches[b].v1;
    if (v0 == v_id) {
      cnt = cnt + 1ULL;
    }
    if (v1 == v_id) {
      cnt = cnt + 1ULL;
    }
    b = b + 1ULL;
  }
  if (cnt != expected_deg || cnt < 2ULL || (cnt & 1ULL) != 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 4. Helper: Validate all critical vertices and exact branch-endpoint degree accounting. */
u64 brep_qssi_check_verts(const BrepQssiVert *verts, u64 n_verts,
                          const BrepQssiBranch *branches, u64 n_branches,
                          u64 n_surfs) {
  if (n_verts == 0ULL || n_verts > BREP_QSSI_MAX_VERTS ||
      n_branches == 0ULL || n_branches > BREP_QSSI_MAX_BRANCHES ||
      n_surfs < 2ULL || n_surfs > BREP_QSSI_MAX_SURFS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 v = 0ULL;
  while (v < n_verts) {
    u64 vid = (u64)verts[v].vert_id;
    u64 edeg = (u64)verts[v].expected_deg;
    u64 ckind = (u64)verts[v].crit_kind;
    u32 fl = verts[v].flags;
    u64 sa = (u64)verts[v].surf_a;
    u64 sb = (u64)verts[v].surf_b;
    u64 adeg = (u64)verts[v].alg_deg;
    if (vid != v || edeg < 2ULL || (edeg & 1ULL) != 0ULL ||
        ckind > 3ULL || fl != 3u ||
        sa >= n_surfs || sb >= n_surfs || sa == sb ||
        adeg == 0ULL || adeg > BREP_QSSI_MAX_ALG_DEG) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_qssi_check_vert_deg(branches, n_branches, v, edeg) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    v = v + 1ULL;
  }
  return BREP_OK;
}

/* 5. Stage 2: Validate SSI curve-graph branches + critical-vertex degree accounting. */
u64 brep_qssi_check_branches(const BrepQssiVert *verts, u64 n_verts,
                             const BrepQssiBranch *branches, u64 n_branches,
                             u64 n_surfs, u64 n_sectors) {
  if (n_verts == 0ULL || n_verts > BREP_QSSI_MAX_VERTS ||
      n_branches == 0ULL || n_branches > BREP_QSSI_MAX_BRANCHES ||
      n_surfs < 2ULL || n_surfs > BREP_QSSI_MAX_SURFS ||
      n_sectors < 2ULL || n_sectors > BREP_QSSI_MAX_SECTORS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur_sec = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 bid = (u64)branches[b].branch_id;
    u64 sa = (u64)branches[b].surf_a;
    u64 sb = (u64)branches[b].surf_b;
    u64 v0 = (u64)branches[b].v0;
    u64 v1 = (u64)branches[b].v1;
    u64 uva = (u64)branches[b].uv_curve_a;
    u64 uvb = (u64)branches[b].uv_curve_b;
    u32 fl = branches[b].flags;
    i64 tlo = branches[b].t_lo;
    i64 thi = branches[b].t_hi;
    u64 sf = branches[b].sector_first;
    u64 sd = branches[b].sector_deg;
    if (bid != b || sa >= n_surfs || sb >= n_surfs || sa == sb ||
        v0 >= n_verts || v1 >= n_verts || uva == 0ULL || uvb == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fl != 7u && fl != 15u) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)tlo + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)thi + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        tlo >= thi) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sf != cur_sec || sd < 2ULL || sd > n_sectors - cur_sec) {
      return BREP_ERR_CERT_FAIL;
    }
    cur_sec = cur_sec + sd;
    b = b + 1ULL;
  }
  if (cur_sec != n_sectors) {
    return BREP_ERR_CERT_FAIL;
  }
  return brep_qssi_check_verts(verts, n_verts, branches, n_branches, n_surfs);
}

/* 6. Helper: Validate cyclic knife-edge sector ordering & 3-cell alternation on one branch. */
u64 brep_qssi_check_one_branch_sectors(const BrepQssiSector *sectors, u64 sec_first,
                                       u64 sec_deg, u64 branch_id,
                                       u64 n_cells, u64 n_faces) {
  if (sec_deg < 2ULL || sec_deg > BREP_QSSI_MAX_SECTORS ||
      sec_first > BREP_QSSI_MAX_SECTORS - sec_deg ||
      n_cells < 2ULL || n_cells > BREP_QSSI_MAX_CELLS ||
      n_faces == 0ULL || n_faces > BREP_QSSI_MAX_FACES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 k = 0ULL;
  while (k < sec_deg) {
    u64 idx = sec_first + k;
    u64 bid = (u64)sectors[idx].branch_id;
    u64 fid = (u64)sectors[idx].face_id;
    u64 ccw = (u64)sectors[idx].cell_ccw;
    u64 cw = (u64)sectors[idx].cell_cw;
    u64 ori = (u64)sectors[idx].orient_bit;
    u32 fl = sectors[idx].flags;
    i64 tx = sectors[idx].tx;
    i64 ty = sectors[idx].ty;
    i64 kp = sectors[idx].kappa;
    if (bid != branch_id || fid >= n_faces ||
        cw >= n_cells || ccw >= n_cells || cw == ccw || ori > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fl != 1u && fl != 3u) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)tx + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)ty + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        (u64)kp + BREP_QSSI_SHIFT_OFFSET > BREP_QSSI_SHIFT_MAX ||
        ((u64)tx | (u64)ty) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (k > 0ULL) {
      u64 prv = idx - 1ULL;
      if (brep_qssi_sector_jet_lt(&sectors[prv], &sectors[idx]) != 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 prv_ccw = (u64)sectors[prv].cell_ccw;
      if (prv_ccw != cw) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    k = k + 1ULL;
  }
  u64 last_ccw = (u64)sectors[sec_first + sec_deg - 1ULL].cell_ccw;
  u64 first_cw = (u64)sectors[sec_first].cell_cw;
  if (last_ccw != first_cw) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 7. Stage 3: Validate cyclic knife-edge sector ordering across all SSI branches. */
u64 brep_qssi_check_edge_sectors(const BrepQssiBranch *branches, u64 n_branches,
                                 const BrepQssiSector *sectors, u64 n_sectors,
                                 u64 n_cells, u64 n_faces) {
  if (n_branches == 0ULL || n_branches > BREP_QSSI_MAX_BRANCHES ||
      n_sectors < 2ULL || n_sectors > BREP_QSSI_MAX_SECTORS ||
      n_cells < 2ULL || n_cells > BREP_QSSI_MAX_CELLS ||
      n_faces == 0ULL || n_faces > BREP_QSSI_MAX_FACES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 sf = branches[b].sector_first;
    u64 sd = branches[b].sector_deg;
    if (sf != cur || sd < 2ULL || sd > n_sectors - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_qssi_check_one_branch_sectors(sectors, cur, sd, b, n_cells, n_faces) != BREP_OK) {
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

/* 8. Helper: Validate 3-cell Boolean partition & unique unbounded outer cell 0. */
u64 brep_qssi_check_cells(const BrepQssiCell *cells, u64 n_cells, u64 op) {
  if (n_cells < 2ULL || n_cells > BREP_QSSI_MAX_CELLS || op > 2ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    u64 cid = (u64)cells[c].cell_id;
    u64 ia = (u64)cells[c].in_a;
    u64 ib = (u64)cells[c].in_b;
    u64 kp = (u64)cells[c].kept;
    u64 unb = (u64)cells[c].is_unbounded;
    u64 comp = (u64)cells[c].comp_id;
    u32 fl = cells[c].flags;
    if (cid != c || ia > 1ULL || ib > 1ULL || kp > 1ULL ||
        unb > 1ULL || comp >= n_cells || fl != 1u) {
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

/* 9. Stage 4: Validate 3-cell Boolean partition & exact 2-manifold boundary extraction. */
u64 brep_qssi_check_cells_boundary(const BrepQssiCell *cells, u64 n_cells,
                                   const BrepQssiFace *faces, u64 n_faces,
                                   u64 n_surfs, u64 op) {
  if (n_faces == 0ULL || n_faces > BREP_QSSI_MAX_FACES ||
      n_surfs < 2ULL || n_surfs > BREP_QSSI_MAX_SURFS) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qssi_check_cells(cells, n_cells, op) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 f = 0ULL;
  while (f < n_faces) {
    u64 fid = (u64)faces[f].face_id;
    u64 sid = (u64)faces[f].surf_id;
    u64 cp = (u64)faces[f].cell_pos;
    u64 cn = (u64)faces[f].cell_neg;
    u64 ob = (u64)faces[f].on_boundary;
    u64 fp = (u64)faces[f].flip;
    u64 uvl = (u64)faces[f].uv_loop_id;
    u32 fl = faces[f].flags;
    if (fid != f || sid >= n_surfs || cp >= n_cells || cn >= n_cells ||
        cp == cn || ob > 1ULL || fp > 1ULL || uvl == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fl != 1u && fl != 3u) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 kp = (u64)cells[cp].kept;
    u64 kn = (u64)cells[cn].kept;
    if (kp == kn) {
      if (ob != 0ULL || fp != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if (kp == 1ULL) {
        if (fl != 3u) return BREP_ERR_CERT_FAIL;
      } else {
        if (fl != 1u) return BREP_ERR_CERT_FAIL;
      }
    } else {
      if (ob != 1ULL || fp != kp || fl != 1u) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    f = f + 1ULL;
  }
  return BREP_OK;
}

/* 10. Helper: Cross-link sectors->faces & verify even boundary parity for one SSI branch. */
u64 brep_qssi_check_branch_parity(const BrepQssiBranch *br,
                                  const BrepQssiSector *sectors, u64 n_sectors,
                                  const BrepQssiFace *faces, u64 n_faces) {
  if (n_sectors < 2ULL || n_sectors > BREP_QSSI_MAX_SECTORS ||
      n_faces == 0ULL || n_faces > BREP_QSSI_MAX_FACES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 sf = br->sector_first;
  u64 sd = br->sector_deg;
  u64 sa = (u64)br->surf_a;
  u64 sb = (u64)br->surf_b;
  if (sd < 2ULL || sf > n_sectors || sd > n_sectors - sf) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 bnd_cnt = 0ULL;
  u64 k = 0ULL;
  while (k < sd) {
    u64 idx = sf + k;
    u64 fid = (u64)sectors[idx].face_id;
    u64 cw = (u64)sectors[idx].cell_cw;
    u64 ccw = (u64)sectors[idx].cell_ccw;
    u64 ori = (u64)sectors[idx].orient_bit;
    u64 ssid = sectors[idx].surf_id;
    if (fid >= n_faces || ori > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 fsid = (u64)faces[fid].surf_id;
    u64 fpos = (u64)faces[fid].cell_pos;
    u64 fneg = (u64)faces[fid].cell_neg;
    u64 fob = (u64)faces[fid].on_boundary;
    if (ssid != fsid || (ssid != sa && ssid != sb) || fob > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (ori == 0ULL) {
      if (ccw != fpos || cw != fneg) return BREP_ERR_CERT_FAIL;
    } else {
      if (cw != fpos || ccw != fneg) return BREP_ERR_CERT_FAIL;
    }
    bnd_cnt = bnd_cnt + fob;
    k = k + 1ULL;
  }
  if ((bnd_cnt & 1ULL) != 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 11. Stage 5: Cross-link all sectors to faces & verify even 2-manifold parity on every branch. */
u64 brep_qssi_check_sector_face_parity(const BrepQssiBranch *branches, u64 n_branches,
                                       const BrepQssiSector *sectors, u64 n_sectors,
                                       const BrepQssiFace *faces, u64 n_faces) {
  if (n_branches == 0ULL || n_branches > BREP_QSSI_MAX_BRANCHES ||
      n_sectors < 2ULL || n_sectors > BREP_QSSI_MAX_SECTORS ||
      n_faces == 0ULL || n_faces > BREP_QSSI_MAX_FACES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 sf = branches[b].sector_first;
    u64 sd = branches[b].sector_deg;
    if (sf != cur || sd < 2ULL || sd > n_sectors - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_qssi_check_branch_parity(&branches[b], sectors, n_sectors, faces, n_faces) !=
        BREP_OK) {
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

/* 12. Stage 6: Top-level composite 3D Quadric/Torus SSI certifier (1 GPR arg). */
u64 brep_qssi_check_all(const BrepQssiCert *cert) {
  const BrepQssiSurf *surfs = cert->surfs;
  u64 n_surfs = cert->n_surfs;
  const BrepQssiVert *verts = cert->verts;
  u64 n_verts = cert->n_verts;
  const BrepQssiBranch *branches = cert->branches;
  u64 n_branches = cert->n_branches;
  const BrepQssiSector *sectors = cert->sectors;
  u64 n_sectors = cert->n_sectors;
  const BrepQssiCell *cells = cert->cells;
  u64 n_cells = cert->n_cells;
  const BrepQssiFace *faces = cert->faces;
  u64 n_faces = cert->n_faces;
  u64 op = cert->op;
  u64 fl = cert->flags;
  if (op > 2ULL || fl != BREP_QSSI_CERT_ACTIVE) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qssi_check_surfaces(surfs, n_surfs) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qssi_check_branches(verts, n_verts, branches, n_branches,
                               n_surfs, n_sectors) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qssi_check_edge_sectors(branches, n_branches, sectors, n_sectors,
                                   n_cells, n_faces) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qssi_check_cells_boundary(cells, n_cells, faces, n_faces,
                                     n_surfs, op) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_qssi_check_sector_face_parity(branches, n_branches, sectors, n_sectors,
                                         faces, n_faces) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Phase-5b Quadric/Torus SSI C0 module (`12` fns). -/
def brepQuadricSsiCertMod : Module :=
  { fns := brepQuadricSsiCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
