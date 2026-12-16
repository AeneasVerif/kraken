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
# Track `T2b` Pure-GPR Verified Analytic CAD Total Boolean Engine (`BRep/Src/AnalyticTotal.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero rodata, `<= 6` GPR args/fn Extended C0 kernel
(`16` functions) closing conditional geometric totality for ALL analytic CAD solids (planes,
cylinders, cones, spheres, tori — degree `<= 4`):
1. `brep_atotal_jet_valid` & `brep_atotal_jet_lt`: arbitrary-order (`jet_ord <= 8`) local
   contact-jet validator & strict Plücker + lexicographic Taylor/Puiseux comparator.
2. `brep_atotal_swap_sectors` & `brep_atotal_sort_jet_sectors`: in-place strict arbitrary-order
   contact-jet sorter rejecting colliding identical jets fail-closed (`BREP_ERR_CERT_FAIL = 6`).
3. `brep_atotal_check_one_stack` & `brep_atotal_check_cad3d_wf`: exact 3D Collins CAD cylindrical
   cell-stack verifier (alternating open z-sectors & z-sections, monotone `z_lo/z_hi`, unbounded
   bottom/top outer sectors, sign consistency, and lower-to-open3D adjacency validation).
4. `brep_atotal_classify_open_cells_3d`, `brep_atotal_propagate_closure_3d`, &
   `brep_atotal_regularize_bool_3d`: total Requicha `cl(int(RawOp op A B))` 3D CAD Boolean
   regularization automatically eliminating zero-thickness tangency curves, isolated contact
   points, and internal osculating membranes.
5. `brep_atotal_extract_reg_boundary`: total oriented 2-chain regularized boundary sheet
   extractor with exact internal/osculating wall cancellation (`keep_below == keep_above`).
6. `brep_atotal_sort_all_branches`, `brep_atotal_decompose_branch_pinch`, &
   `brep_atotal_decompose_cellular_pinches`: non-manifold `2k`-sheet (`k >= 1`) tangent/Viviani
   cellular pinch decomposition emitting exact manifold twin involutions (`twin[twin[i]] = i`).
7. `brep_atotal_check_one_vertex_star` & `brep_atotal_check_triple_vertex_star`: triple-surface &
   high-valence (`d >= 3`) singular vertex link-sphere balance verifier (`∂(∂C) = 0`).
8. `brep_atotal_run_boolean_pipeline`: single 1-GPR-arg end-to-end verified orchestrator.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.AnalyticTotal

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_analytic_total_types.h" "
#ifndef LEANQBE_BREP_ANALYTIC_TOTAL_TYPES_H
#define LEANQBE_BREP_ANALYTIC_TOTAL_TYPES_H

#include \"brep_types.h\"

#define BREP_ATOTAL_MAX_JET_ORD  8ULL
#define BREP_ATOTAL_MAX_COORD    1048576LL
#define BREP_ATOTAL_SHIFT_OFF    1048576ULL
#define BREP_ATOTAL_SHIFT_MAX    2097152ULL
#define BREP_ATOTAL_MAX_BASE     4096ULL
#define BREP_ATOTAL_MAX_CELLS    16384ULL
#define BREP_ATOTAL_MAX_ADJS     16384ULL
#define BREP_ATOTAL_MAX_SHEETS   16384ULL
#define BREP_ATOTAL_MAX_BRANCHES 4096ULL
#define BREP_ATOTAL_MAX_SECTORS  16384ULL
#define BREP_ATOTAL_MAX_VERTS    4096ULL
#define BREP_ATOTAL_MAX_INCIDS   16384ULL

#define BREP_ATOTAL_FLAG_ACTIVE    1u
#define BREP_ATOTAL_FLAG_UNBOUNDED 3u
#define BREP_ATOTAL_CTX_ACTIVE     1ULL

/* 128-byte LP64 ABI-locked arbitrary-order (K <= 8) local contact-jet sector (stride 128 = 2^7). */
typedef struct {
  i64 tx;         /* offset 0:   normal-plane radial tangent X (|tx| <= 2^20) */
  i64 ty;         /* offset 8:   normal-plane radial tangent Y (|ty| <= 2^20, (tx,ty) != (0,0)) */
  i64 jet_c[8];   /* offset 16:  scaled Taylor/Puiseux local sheet height coeffs (|c[k]| <= 2^20) */
  u32 jet_ord;    /* offset 80:  active contact-jet order (1..8; 1 matches QssiSectorJetLt) */
  u32 surf_id;    /* offset 84:  supporting analytic surface id (plane/cyl/cone/sphere/torus) */
  u32 side_flag;  /* offset 88:  solid membership/side bitmask */
  u32 cell_below; /* offset 92:  3D CAD cell on CW / below side (< n_cells) */
  u32 cell_above; /* offset 96:  3D CAD cell on CCW / above side (< n_cells) */
  u32 face_id;    /* offset 100: incident 2D sheet / face index */
  u32 orient_bit; /* offset 104: 0 => (above=pos, below=neg), 1 => (below=pos, above=neg) */
  u32 flags;      /* offset 108: bit 0=ACTIVE (1), bit 1=TANGENT (2), bit 2=CUSP (4) */
  u64 branch_id;  /* offset 112: owning SSI/pinch curve branch id */
  u64 pad;        /* offset 120: reserved */
} BrepAtotalJetSector;

_Static_assert(sizeof(BrepAtotalJetSector) == 128, \"BrepAtotalJetSector must be 128 bytes\");
_Static_assert(offsetof(BrepAtotalJetSector, tx) == 0, \"BrepAtotalJetSector.tx\");
_Static_assert(offsetof(BrepAtotalJetSector, ty) == 8, \"BrepAtotalJetSector.ty\");
_Static_assert(offsetof(BrepAtotalJetSector, jet_c) == 16, \"BrepAtotalJetSector.jet_c\");
_Static_assert(offsetof(BrepAtotalJetSector, jet_ord) == 80, \"BrepAtotalJetSector.jet_ord\");
_Static_assert(offsetof(BrepAtotalJetSector, surf_id) == 84, \"BrepAtotalJetSector.surf_id\");
_Static_assert(offsetof(BrepAtotalJetSector, side_flag) == 88, \"BrepAtotalJetSector.side_flag\");
_Static_assert(offsetof(BrepAtotalJetSector, cell_below) == 92, \"BrepAtotalJetSector.cell_below\");
_Static_assert(offsetof(BrepAtotalJetSector, cell_above) == 96, \"BrepAtotalJetSector.cell_above\");
_Static_assert(offsetof(BrepAtotalJetSector, face_id) == 100, \"BrepAtotalJetSector.face_id\");
_Static_assert(offsetof(BrepAtotalJetSector, orient_bit) == 104, \"AtotalJetSector.orient_bit\");
_Static_assert(offsetof(BrepAtotalJetSector, flags) == 108, \"BrepAtotalJetSector.flags\");
_Static_assert(offsetof(BrepAtotalJetSector, branch_id) == 112, \"BrepAtotalJetSector.branch_id\");
_Static_assert(offsetof(BrepAtotalJetSector, pad) == 120, \"BrepAtotalJetSector.pad\");

/* 32-byte LP64 ABI-locked 2D Collins CAD base cell descriptor (stride 32 = 2^5). */
typedef struct {
  u32 base_id;     /* offset 0:  canonical index == b */
  u32 dim2;        /* offset 4:  0=POINT (triple/cusp), 1=CURVE (1D proj), 2=SECTOR (open 2D) */
  u32 stack_first; /* offset 8:  contiguous start index in cells3[] */
  u32 stack_len;   /* offset 12: vertical z-stack length == 2*r_b + 1 (odd, >= 1) */
  u32 cad2d_cell;  /* offset 16: link to Phase 3d 2D CAD / AutoBarrier cell id */
  u32 flags;       /* offset 20: ACTIVE (1) */
  u64 pad;         /* offset 24: reserved */
} BrepAtotalBaseCell2D;

_Static_assert(sizeof(BrepAtotalBaseCell2D) == 32, \"BrepAtotalBaseCell2D must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, base_id) == 0, \"BrepAtotalBaseCell2D.base_id\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, dim2) == 4, \"BrepAtotalBaseCell2D.dim2\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, stack_first) == 8, \"AtotalBaseCell2D.stack_first\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, stack_len) == 12, \"BrepAtotalBaseCell2D.stack_len\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, cad2d_cell) == 16, \"AtotalBaseCell2D.cad2d_cell\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, flags) == 20, \"BrepAtotalBaseCell2D.flags\");
_Static_assert(offsetof(BrepAtotalBaseCell2D, pad) == 24, \"BrepAtotalBaseCell2D.pad\");

/* 64-byte LP64 ABI-locked 3D Collins CAD cylindrical stack cell (stride 64 = 2^6). */
typedef struct {
  u32 cell_id;    /* offset 0:  canonical index == c */
  u32 base_id;    /* offset 4:  owning 2D base cell (< n_base) */
  u32 stack_pos;  /* offset 8:  0..stack_len-1 (even=open z-sector, odd=z-section sheet) */
  u32 is_section; /* offset 12: 0=open z-sector, 1=z-section surface sheet */
  i32 sigma_a;    /* offset 16: sign wrt solid A (-1=IN, 0=ON, +1=OUT) */
  i32 sigma_b;    /* offset 20: sign wrt solid B (-1=IN, 0=ON, +1=OUT) */
  u32 in_a;       /* offset 24: 1 iff inside A, 0 otherwise */
  u32 in_b;       /* offset 28: 1 iff inside B, 0 otherwise */
  i64 z_lo;       /* offset 32: ordered vertical lower rank (|z_lo| <= 2^20) */
  i64 z_hi;       /* offset 40: ordered vertical upper rank (|z_hi| <= 2^20) */
  u32 surf_id;    /* offset 48: supporting analytic surface id */
  u32 keep_3d;    /* offset 52: OUTPUT: 1 iff kept full-dim open 3D cell */
  u32 in_closure; /* offset 56: OUTPUT: 1 iff in cl(int(RawOp op A B)) */
  u32 flags;      /* offset 60: ACTIVE (1) | optional UNBOUNDED (3) */
} BrepAtotalCadCell3;

_Static_assert(sizeof(BrepAtotalCadCell3) == 64, \"BrepAtotalCadCell3 must be 64 bytes\");
_Static_assert(offsetof(BrepAtotalCadCell3, cell_id) == 0, \"BrepAtotalCadCell3.cell_id\");
_Static_assert(offsetof(BrepAtotalCadCell3, base_id) == 4, \"BrepAtotalCadCell3.base_id\");
_Static_assert(offsetof(BrepAtotalCadCell3, stack_pos) == 8, \"BrepAtotalCadCell3.stack_pos\");
_Static_assert(offsetof(BrepAtotalCadCell3, is_section) == 12, \"BrepAtotalCadCell3.is_section\");
_Static_assert(offsetof(BrepAtotalCadCell3, sigma_a) == 16, \"BrepAtotalCadCell3.sigma_a\");
_Static_assert(offsetof(BrepAtotalCadCell3, sigma_b) == 20, \"BrepAtotalCadCell3.sigma_b\");
_Static_assert(offsetof(BrepAtotalCadCell3, in_a) == 24, \"BrepAtotalCadCell3.in_a\");
_Static_assert(offsetof(BrepAtotalCadCell3, in_b) == 28, \"BrepAtotalCadCell3.in_b\");
_Static_assert(offsetof(BrepAtotalCadCell3, z_lo) == 32, \"BrepAtotalCadCell3.z_lo\");
_Static_assert(offsetof(BrepAtotalCadCell3, z_hi) == 40, \"BrepAtotalCadCell3.z_hi\");
_Static_assert(offsetof(BrepAtotalCadCell3, surf_id) == 48, \"BrepAtotalCadCell3.surf_id\");
_Static_assert(offsetof(BrepAtotalCadCell3, keep_3d) == 52, \"BrepAtotalCadCell3.keep_3d\");
_Static_assert(offsetof(BrepAtotalCadCell3, in_closure) == 56, \"BrepAtotalCadCell3.in_closure\");
_Static_assert(offsetof(BrepAtotalCadCell3, flags) == 60, \"BrepAtotalCadCell3.flags\");

/* 32-byte LP64 ABI-locked lower-dim-to-open3D CAD cell adjacency edge (stride 32 = 2^5). */
typedef struct {
  u32 low_cell;  /* offset 0:  lower-dim cell (dim < 3) in cells3[] */
  u32 open_cell; /* offset 4:  adjacent full-dim open 3D cell (dim2==2 && is_section==0) */
  u32 adj_kind;  /* offset 8:  0=Z_BELOW, 1=Z_ABOVE, 2=WALL_NEG, 3=WALL_POS, 4=CURVE, 5=VERT */
  u32 flags;     /* offset 12: ACTIVE (1) */
  u64 pad0;      /* offset 16: reserved */
  u64 pad1;      /* offset 24: reserved */
} BrepAtotalCadAdj;

_Static_assert(sizeof(BrepAtotalCadAdj) == 32, \"BrepAtotalCadAdj must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalCadAdj, low_cell) == 0, \"BrepAtotalCadAdj.low_cell\");
_Static_assert(offsetof(BrepAtotalCadAdj, open_cell) == 4, \"BrepAtotalCadAdj.open_cell\");
_Static_assert(offsetof(BrepAtotalCadAdj, adj_kind) == 8, \"BrepAtotalCadAdj.adj_kind\");
_Static_assert(offsetof(BrepAtotalCadAdj, flags) == 12, \"BrepAtotalCadAdj.flags\");
_Static_assert(offsetof(BrepAtotalCadAdj, pad0) == 16, \"BrepAtotalCadAdj.pad0\");
_Static_assert(offsetof(BrepAtotalCadAdj, pad1) == 24, \"BrepAtotalCadAdj.pad1\");

/* 32-byte LP64 ABI-locked 2D separating sheet descriptor (stride 32 = 2^5). */
typedef struct {
  u32 sheet_id;   /* offset 0:  canonical index == s */
  u32 cell_id;    /* offset 4:  corresponding 2D cell in cells3[] */
  u32 surf_id;    /* offset 8:  supporting analytic surface id */
  u32 cell_below; /* offset 12: open 3D cell on -normal side (< n_cells) */
  u32 cell_above; /* offset 16: open 3D cell on +normal side (< n_cells, != cell_below) */
  u32 uv_loop_id; /* offset 20: non-zero UV trimming loop id */
  u32 flags;      /* offset 24: ACTIVE (1) | optional VERTICAL (2) | optional OSCULATING (4) */
  u32 pad;        /* offset 28: reserved */
} BrepAtotalSheet;

_Static_assert(sizeof(BrepAtotalSheet) == 32, \"BrepAtotalSheet must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalSheet, sheet_id) == 0, \"BrepAtotalSheet.sheet_id\");
_Static_assert(offsetof(BrepAtotalSheet, cell_id) == 4, \"BrepAtotalSheet.cell_id\");
_Static_assert(offsetof(BrepAtotalSheet, surf_id) == 8, \"BrepAtotalSheet.surf_id\");
_Static_assert(offsetof(BrepAtotalSheet, cell_below) == 12, \"BrepAtotalSheet.cell_below\");
_Static_assert(offsetof(BrepAtotalSheet, cell_above) == 16, \"BrepAtotalSheet.cell_above\");
_Static_assert(offsetof(BrepAtotalSheet, uv_loop_id) == 20, \"BrepAtotalSheet.uv_loop_id\");
_Static_assert(offsetof(BrepAtotalSheet, flags) == 24, \"BrepAtotalSheet.flags\");
_Static_assert(offsetof(BrepAtotalSheet, pad) == 28, \"BrepAtotalSheet.pad\");

/* 32-byte LP64 ABI-locked emitted regularized boundary face (stride 32 = 2^5). */
typedef struct {
  u32 out_id;     /* offset 0:  canonical output index 0..count-1 */
  u32 sheet_id;   /* offset 4:  source sheet index */
  u32 surf_id;    /* offset 8:  supporting analytic surface id */
  u32 cell_in;    /* offset 12: kept open 3D cell (keep_3d == 1) */
  u32 cell_out;   /* offset 16: exterior/dropped open 3D cell (keep_3d == 0) */
  i32 orient;     /* offset 20: +1 (below->above) or -1 (above->below) */
  u32 uv_loop_id; /* offset 24: UV trimming loop id */
  u32 flags;      /* offset 28: ACTIVE (1) */
} BrepAtotalBndFace;

_Static_assert(sizeof(BrepAtotalBndFace) == 32, \"BrepAtotalBndFace must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalBndFace, out_id) == 0, \"BrepAtotalBndFace.out_id\");
_Static_assert(offsetof(BrepAtotalBndFace, sheet_id) == 4, \"BrepAtotalBndFace.sheet_id\");
_Static_assert(offsetof(BrepAtotalBndFace, surf_id) == 8, \"BrepAtotalBndFace.surf_id\");
_Static_assert(offsetof(BrepAtotalBndFace, cell_in) == 12, \"BrepAtotalBndFace.cell_in\");
_Static_assert(offsetof(BrepAtotalBndFace, cell_out) == 16, \"BrepAtotalBndFace.cell_out\");
_Static_assert(offsetof(BrepAtotalBndFace, orient) == 20, \"BrepAtotalBndFace.orient\");
_Static_assert(offsetof(BrepAtotalBndFace, uv_loop_id) == 24, \"BrepAtotalBndFace.uv_loop_id\");
_Static_assert(offsetof(BrepAtotalBndFace, flags) == 28, \"BrepAtotalBndFace.flags\");

/* 32-byte LP64 ABI-locked output buffer descriptor for regularized boundary faces. */
typedef struct {
  BrepAtotalBndFace *faces; /* offset 0 */
  u64                cap;   /* offset 8 */
  u64                count; /* offset 16 */
  u64                pad;   /* offset 24 */
} BrepAtotalBndBuf;

_Static_assert(sizeof(BrepAtotalBndBuf) == 32, \"BrepAtotalBndBuf must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalBndBuf, faces) == 0, \"BrepAtotalBndBuf.faces\");
_Static_assert(offsetof(BrepAtotalBndBuf, cap) == 8, \"BrepAtotalBndBuf.cap\");
_Static_assert(offsetof(BrepAtotalBndBuf, count) == 16, \"BrepAtotalBndBuf.count\");
_Static_assert(offsetof(BrepAtotalBndBuf, pad) == 24, \"BrepAtotalBndBuf.pad\");

/* 32-byte LP64 ABI-locked SSI/pinch curve branch descriptor (stride 32 = 2^5). */
typedef struct {
  u32 branch_id;    /* offset 0:  canonical index == b */
  u32 sector_first; /* offset 4:  contiguous start index in sectors[] */
  u32 sector_deg;   /* offset 8:  incident sector count (>= 2) */
  u32 v0;           /* offset 12: start critical vertex (< n_verts) */
  u32 v1;           /* offset 16: end critical vertex (< n_verts) */
  u32 flags;        /* offset 20: ACTIVE (1) | optional TANGENT (2) | optional CUSP (4) */
  u64 pad;          /* offset 24: reserved */
} BrepAtotalBranch;

_Static_assert(sizeof(BrepAtotalBranch) == 32, \"BrepAtotalBranch must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalBranch, branch_id) == 0, \"BrepAtotalBranch.branch_id\");
_Static_assert(offsetof(BrepAtotalBranch, sector_first) == 4, \"BrepAtotalBranch.sector_first\");
_Static_assert(offsetof(BrepAtotalBranch, sector_deg) == 8, \"BrepAtotalBranch.sector_deg\");
_Static_assert(offsetof(BrepAtotalBranch, v0) == 12, \"BrepAtotalBranch.v0\");
_Static_assert(offsetof(BrepAtotalBranch, v1) == 16, \"BrepAtotalBranch.v1\");
_Static_assert(offsetof(BrepAtotalBranch, flags) == 20, \"BrepAtotalBranch.flags\");
_Static_assert(offsetof(BrepAtotalBranch, pad) == 24, \"BrepAtotalBranch.pad\");

/* 32-byte LP64 ABI-locked emitted manifold pinch twin pairing (stride 32 = 2^5). */
typedef struct {
  u32 branch_id;  /* offset 0:  owning curve branch */
  u32 slot_idx;   /* offset 4:  0..2k-1 surviving slot index within branch */
  u32 sector_idx; /* offset 8:  index in sorted sectors[] */
  u32 face_id;    /* offset 12: incident sheet/face id */
  u32 twin_slot;  /* offset 16: paired manifold twin slot (twin[twin[p]] == p, != p) */
  u32 twin_sec;   /* offset 20: paired sector index */
  u32 shell_pair; /* offset 24: manifold solid-wedge pair index 0..k-1 */
  i32 orient;     /* offset 28: +1 or -1 boundary orientation */
} BrepAtotalPinchTwin;

_Static_assert(sizeof(BrepAtotalPinchTwin) == 32, \"BrepAtotalPinchTwin must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalPinchTwin, branch_id) == 0, \"BrepAtotalPinchTwin.branch_id\");
_Static_assert(offsetof(BrepAtotalPinchTwin, slot_idx) == 4, \"BrepAtotalPinchTwin.slot_idx\");
_Static_assert(offsetof(BrepAtotalPinchTwin, sector_idx) == 8, \"BrepAtotalPinchTwin.sector_idx\");
_Static_assert(offsetof(BrepAtotalPinchTwin, face_id) == 12, \"BrepAtotalPinchTwin.face_id\");
_Static_assert(offsetof(BrepAtotalPinchTwin, twin_slot) == 16, \"BrepAtotalPinchTwin.twin_slot\");
_Static_assert(offsetof(BrepAtotalPinchTwin, twin_sec) == 20, \"BrepAtotalPinchTwin.twin_sec\");
_Static_assert(offsetof(BrepAtotalPinchTwin, shell_pair) == 24, \"BrepAtotalPinchTwin.shell_pair\");
_Static_assert(offsetof(BrepAtotalPinchTwin, orient) == 28, \"BrepAtotalPinchTwin.orient\");

/* 32-byte LP64 ABI-locked output buffer descriptor for manifold pinch twins. */
typedef struct {
  BrepAtotalPinchTwin *twins; /* offset 0 */
  u64                  cap;   /* offset 8 */
  u64                  count; /* offset 16 */
  u64                  pad;   /* offset 24 */
} BrepAtotalTwinBuf;

_Static_assert(sizeof(BrepAtotalTwinBuf) == 32, \"BrepAtotalTwinBuf must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalTwinBuf, twins) == 0, \"BrepAtotalTwinBuf.twins\");
_Static_assert(offsetof(BrepAtotalTwinBuf, cap) == 8, \"BrepAtotalTwinBuf.cap\");
_Static_assert(offsetof(BrepAtotalTwinBuf, count) == 16, \"BrepAtotalTwinBuf.count\");
_Static_assert(offsetof(BrepAtotalTwinBuf, pad) == 24, \"BrepAtotalTwinBuf.pad\");

/* 32-byte LP64 ABI-locked triple/high-valence vertex star descriptor (stride 32 = 2^5). */
typedef struct {
  u32 vert_id;      /* offset 0:  canonical vertex index == v */
  u32 surf_valence; /* offset 4:  incident surface count (>= 2; >= 3 for triple/high-valence) */
  u32 inc_first;    /* offset 8:  contiguous start index in incids[] */
  u32 inc_count;    /* offset 12: number of incident directed boundary half-edges at v */
  u32 vert_kind;    /* offset 16: 0=REGULAR, 1=TRIPLE, 2=TANGENT_POLE, 3=CUSP_APEX */
  u32 flags;        /* offset 20: ACTIVE (1) */
  u64 pad;          /* offset 24: reserved */
} BrepAtotalVertStar;

_Static_assert(sizeof(BrepAtotalVertStar) == 32, \"BrepAtotalVertStar must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalVertStar, vert_id) == 0, \"BrepAtotalVertStar.vert_id\");
_Static_assert(offsetof(BrepAtotalVertStar, surf_valence) == 4, \"AtotalVertStar.surf_valence\");
_Static_assert(offsetof(BrepAtotalVertStar, inc_first) == 8, \"BrepAtotalVertStar.inc_first\");
_Static_assert(offsetof(BrepAtotalVertStar, inc_count) == 12, \"BrepAtotalVertStar.inc_count\");
_Static_assert(offsetof(BrepAtotalVertStar, vert_kind) == 16, \"BrepAtotalVertStar.vert_kind\");
_Static_assert(offsetof(BrepAtotalVertStar, flags) == 20, \"BrepAtotalVertStar.flags\");
_Static_assert(offsetof(BrepAtotalVertStar, pad) == 24, \"BrepAtotalVertStar.pad\");

/* 32-byte LP64 ABI-locked vertex link-sphere incidence record (stride 32 = 2^5). */
typedef struct {
  u32 vert_id;   /* offset 0:  owning vertex id */
  u32 branch_id; /* offset 4:  incident curve branch id (< n_branches) */
  u32 sheet_id;  /* offset 8:  incident 2D sheet id (< n_sheets) */
  u32 dir_in;    /* offset 12: 1=entering v, 0=leaving v */
  u32 pair_idx;  /* offset 16: paired opp-dir incidence index in [0..inc_count-1] on same sheet */
  u32 flags;     /* offset 20: ACTIVE (1) */
  u64 pad;       /* offset 24: reserved */
} BrepAtotalVertIncid;

_Static_assert(sizeof(BrepAtotalVertIncid) == 32, \"BrepAtotalVertIncid must be 32 bytes\");
_Static_assert(offsetof(BrepAtotalVertIncid, vert_id) == 0, \"BrepAtotalVertIncid.vert_id\");
_Static_assert(offsetof(BrepAtotalVertIncid, branch_id) == 4, \"BrepAtotalVertIncid.branch_id\");
_Static_assert(offsetof(BrepAtotalVertIncid, sheet_id) == 8, \"BrepAtotalVertIncid.sheet_id\");
_Static_assert(offsetof(BrepAtotalVertIncid, dir_in) == 12, \"BrepAtotalVertIncid.dir_in\");
_Static_assert(offsetof(BrepAtotalVertIncid, pair_idx) == 16, \"BrepAtotalVertIncid.pair_idx\");
_Static_assert(offsetof(BrepAtotalVertIncid, flags) == 20, \"BrepAtotalVertIncid.flags\");
_Static_assert(offsetof(BrepAtotalVertIncid, pad) == 24, \"BrepAtotalVertIncid.pad\");

/* 224-byte LP64 ABI-locked top-level Analytic Total Boolean pipeline context. */
typedef struct {
  const BrepAtotalBaseCell2D *base_cells; /* offset 0 */
  u64                         n_base;     /* offset 8 */
  BrepAtotalCadCell3         *cells3;     /* offset 16 */
  u64                         n_cells;    /* offset 24 */
  const BrepAtotalCadAdj     *adjs;       /* offset 32 */
  u64                         n_adjs;     /* offset 40 */
  const BrepAtotalSheet      *sheets;     /* offset 48 */
  u64                         n_sheets;   /* offset 56 */
  const BrepAtotalBranch     *branches;   /* offset 64 */
  u64                         n_branches; /* offset 72 */
  BrepAtotalJetSector        *sectors;    /* offset 80 */
  u64                         n_sectors;  /* offset 88 */
  const BrepAtotalVertStar   *verts;      /* offset 96 */
  u64                         n_verts;    /* offset 104 */
  const BrepAtotalVertIncid  *incids;     /* offset 112 */
  u64                         n_incids;   /* offset 120 */
  BrepAtotalBndBuf            bnd_out;    /* offset 128..159 */
  BrepAtotalTwinBuf           twin_out;   /* offset 160..191 */
  u64                         op;         /* offset 192: 0=UNION, 1=INTER, 2=DIFF */
  u64                         flags;      /* offset 200: BREP_ATOTAL_CTX_ACTIVE (1) */
  u64                         pad0;       /* offset 208 */
  u64                         pad1;       /* offset 216 */
} BrepAtotalPipelineCtx;

_Static_assert(sizeof(BrepAtotalPipelineCtx) == 224, \"BrepAtotalPipelineCtx must be 224 bytes\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, base_cells) == 0, \"AtotalPipelineCtx.base_cells\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_base) == 8, \"BrepAtotalPipelineCtx.n_base\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, cells3) == 16, \"BrepAtotalPipelineCtx.cells3\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_cells) == 24, \"BrepAtotalPipelineCtx.n_cells\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, adjs) == 32, \"BrepAtotalPipelineCtx.adjs\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_adjs) == 40, \"BrepAtotalPipelineCtx.n_adjs\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, sheets) == 48, \"BrepAtotalPipelineCtx.sheets\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_sheets) == 56, \"BrepAtotalPipelineCtx.n_sheets\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, branches) == 64, \"BrepAtotalPipelineCtx.branches\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_branches) == 72, \"AtotalPipelineCtx.n_branches\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, sectors) == 80, \"BrepAtotalPipelineCtx.sectors\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_sectors) == 88, \"AtotalPipelineCtx.n_sectors\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, verts) == 96, \"BrepAtotalPipelineCtx.verts\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_verts) == 104, \"BrepAtotalPipelineCtx.n_verts\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, incids) == 112, \"BrepAtotalPipelineCtx.incids\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, n_incids) == 120, \"AtotalPipelineCtx.n_incids\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, bnd_out) == 128, \"BrepAtotalPipelineCtx.bnd_out\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, twin_out) == 160, \"AtotalPipelineCtx.twin_out\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, op) == 192, \"BrepAtotalPipelineCtx.op\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, flags) == 200, \"BrepAtotalPipelineCtx.flags\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, pad0) == 208, \"BrepAtotalPipelineCtx.pad0\");
_Static_assert(offsetof(BrepAtotalPipelineCtx, pad1) == 216, \"BrepAtotalPipelineCtx.pad1\");

#endif
"

brep_c0! brepAnalyticTotal "
#include \"brep_analytic_total_types.h\"

/* 1. Validate a single arbitrary-order (1 <= jet_ord <= 8) local contact-jet sector. */
u64 brep_atotal_jet_valid(const BrepAtotalJetSector *s) {
  u64 jo = (u64)s->jet_ord;
  if (jo == 0ULL || jo > BREP_ATOTAL_MAX_JET_ORD) return 0ULL;
  i64 tx = s->tx;
  i64 ty = s->ty;
  if ((u64)tx + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
      (u64)ty + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
      ((u64)tx | (u64)ty) == 0ULL) {
    return 0ULL;
  }
  u64 k = 0ULL;
  while (k < BREP_ATOTAL_MAX_JET_ORD) {
    i64 ck = s->jet_c[k];
    if ((u64)ck + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX) {
      return 0ULL;
    }
    if (k >= jo && ck != 0LL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  return 1ULL;
}

/* 2. Arbitrary-order (K <= 8) strict contact-jet sector comparator (0 overflow). */
u64 brep_atotal_jet_lt(const BrepAtotalJetSector *a, const BrepAtotalJetSector *b) {
  i64 ax = a->tx;
  i64 ay = a->ty;
  i64 bx = b->tx;
  i64 by = b->ty;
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
  u64 k = 0ULL;
  while (k < BREP_ATOTAL_MAX_JET_ORD) {
    i64 ca = a->jet_c[k];
    i64 cb = b->jet_c[k];
    if (ca < cb) return 1ULL;
    if (cb < ca) return 0ULL;
    k = k + 1ULL;
  }
  return 0ULL;
}

/* 3. Swap two disjoint 128-byte BrepAtotalJetSector records in place. */
u64 brep_atotal_swap_sectors(BrepAtotalJetSector *a, BrepAtotalJetSector *b) {
  i64 tx_a = a->tx;
  i64 ty_a = a->ty;
  a->tx = b->tx;
  a->ty = b->ty;
  b->tx = tx_a;
  b->ty = ty_a;
  u64 k = 0ULL;
  while (k < BREP_ATOTAL_MAX_JET_ORD) {
    i64 ca = a->jet_c[k];
    a->jet_c[k] = b->jet_c[k];
    b->jet_c[k] = ca;
    k = k + 1ULL;
  }
  u32 u0 = a->jet_ord;    a->jet_ord = b->jet_ord;       b->jet_ord = u0;
  u32 u1 = a->surf_id;    a->surf_id = b->surf_id;       b->surf_id = u1;
  u32 u2 = a->side_flag;  a->side_flag = b->side_flag;   b->side_flag = u2;
  u32 u3 = a->cell_below; a->cell_below = b->cell_below; b->cell_below = u3;
  u32 u4 = a->cell_above; a->cell_above = b->cell_above; b->cell_above = u4;
  u32 u5 = a->face_id;    a->face_id = b->face_id;       b->face_id = u5;
  u32 u6 = a->orient_bit; a->orient_bit = b->orient_bit; b->orient_bit = u6;
  u32 u7 = a->flags;      a->flags = b->flags;           b->flags = u7;
  u64 b0 = a->branch_id;  a->branch_id = b->branch_id;   b->branch_id = b0;
  u64 b1 = a->pad;        a->pad = b->pad;               b->pad = b1;
  return BREP_OK;
}

/* 4. In-place strict arbitrary-order contact-jet sorter (rejects colliding jets fail-closed). */
u64 brep_atotal_sort_jet_sectors(BrepAtotalJetSector *sectors, u64 n) {
  if (n < 2ULL || n > BREP_ATOTAL_MAX_SECTORS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 v = 0ULL;
  while (v < n) {
    if (brep_atotal_jet_valid(&sectors[v]) != 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    v = v + 1ULL;
  }
  u64 i = 1ULL;
  while (i < n) {
    u64 j = i;
    u64 done = 0ULL;
    while (j > 0ULL && done == 0ULL) {
      u64 prv = j - 1ULL;
      if (brep_atotal_jet_lt(&sectors[prv], &sectors[j]) == 1ULL) {
        done = 1ULL;
      } else if (brep_atotal_jet_lt(&sectors[j], &sectors[prv]) == 1ULL) {
        brep_atotal_swap_sectors(&sectors[prv], &sectors[j]);
        j = prv;
      } else {
        return BREP_ERR_CERT_FAIL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 5a. Leaf helper: Validate flags, signs, and membership bits for one 3D CAD cell
 * (mode: 0 = unbounded end sector, 1 = interior open sector, 2 = 2D section sheet). */
u64 brep_atotal_check_cell_signs(u64 fl, i64 sa, i64 sb, u64 ia, u64 ib, u64 mode) {
  if (mode == 0ULL) {
    if (fl != (u64)BREP_ATOTAL_FLAG_UNBOUNDED || sa != 1LL || sb != 1LL ||
        ia != 0ULL || ib != 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
  }
  if (fl != (u64)BREP_ATOTAL_FLAG_ACTIVE) {
    return BREP_ERR_CERT_FAIL;
  }
  if (mode == 1ULL) {
    if (sa == 1LL) {
      if (ia != 0ULL) return BREP_ERR_CERT_FAIL;
    } else if (sa == (0LL - 1LL)) {
      if (ia != 1ULL) return BREP_ERR_CERT_FAIL;
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    if (sb == 1LL) {
      if (ib != 0ULL) return BREP_ERR_CERT_FAIL;
    } else if (sb == (0LL - 1LL)) {
      if (ib != 1ULL) return BREP_ERR_CERT_FAIL;
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
  }
  if (sa < (0LL - 1LL) || sa > 1LL || sb < (0LL - 1LL) || sb > 1LL ||
      ia > 1ULL || ib > 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 5. Helper: Validate one vertical z-stack over 2D base cell base_id. */
u64 brep_atotal_check_one_stack(const BrepAtotalCadCell3 *cells3, u64 sf, u64 sl,
                                u64 base_id, u64 n_cells) {
  if (sl == 0ULL || (sl & 1ULL) == 0ULL ||
      n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      sf > n_cells || sl > n_cells - sf) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 k = 0ULL;
  while (k < sl) {
    u64 idx = sf + k;
    u64 cid = (u64)cells3[idx].cell_id;
    u64 bid = (u64)cells3[idx].base_id;
    u64 sp  = (u64)cells3[idx].stack_pos;
    u64 sec = (u64)cells3[idx].is_section;
    i64 sa  = (i64)cells3[idx].sigma_a;
    i64 sb  = (i64)cells3[idx].sigma_b;
    u64 ia  = (u64)cells3[idx].in_a;
    u64 ib  = (u64)cells3[idx].in_b;
    i64 zlo = cells3[idx].z_lo;
    i64 zhi = cells3[idx].z_hi;
    u64 fl  = (u64)cells3[idx].flags;
    if (cid != idx || bid != base_id || sp != k || sec != (k & 1ULL)) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)zlo + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
        (u64)zhi + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sec == 0ULL) {
      if (zlo >= zhi) return BREP_ERR_CERT_FAIL;
    } else {
      if (zlo != zhi) return BREP_ERR_CERT_FAIL;
    }
    if (k > 0ULL) {
      if (cells3[idx - 1ULL].z_hi != zlo) return BREP_ERR_CERT_FAIL;
    }
    u64 mode = 1ULL;
    if (sec != 0ULL) {
      mode = 2ULL;
    } else if (k == 0ULL || k + 1ULL == sl) {
      mode = 0ULL;
    }
    if (brep_atotal_check_cell_signs(fl, sa, sb, ia, ib, mode) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 6. Verify 3D Collins CAD cylindrical cell-stack & adjacency well-formedness. */
u64 brep_atotal_check_cad3d_wf(const BrepAtotalBaseCell2D *base_cells, u64 n_base,
                               const BrepAtotalCadCell3 *cells3, u64 n_cells,
                               const BrepAtotalCadAdj *adjs, u64 n_adjs) {
  if (n_base == 0ULL || n_base > BREP_ATOTAL_MAX_BASE ||
      n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_adjs > BREP_ATOTAL_MAX_ADJS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 b = 0ULL;
  while (b < n_base) {
    u64 bid = (u64)base_cells[b].base_id;
    u64 d2  = (u64)base_cells[b].dim2;
    u64 sf  = (u64)base_cells[b].stack_first;
    u64 sl  = (u64)base_cells[b].stack_len;
    u32 fl  = base_cells[b].flags;
    if (bid != b || d2 > 2ULL || fl != BREP_ATOTAL_FLAG_ACTIVE ||
        sf != cur || sl == 0ULL || (sl & 1ULL) == 0ULL || sl > n_cells - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_atotal_check_one_stack(cells3, sf, sl, b, n_cells) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    cur = cur + sl;
    b = b + 1ULL;
  }
  if (cur != n_cells) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 a = 0ULL;
  while (a < n_adjs) {
    u64 lc = (u64)adjs[a].low_cell;
    u64 oc = (u64)adjs[a].open_cell;
    u64 ak = (u64)adjs[a].adj_kind;
    u32 fl = adjs[a].flags;
    if (lc >= n_cells || oc >= n_cells || ak > 5ULL || fl != BREP_ATOTAL_FLAG_ACTIVE) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 ob = (u64)cells3[oc].base_id;
    u64 osec = (u64)cells3[oc].is_section;
    u64 lb = (u64)cells3[lc].base_id;
    u64 lsec = (u64)cells3[lc].is_section;
    if (ob >= n_base || lb >= n_base) return BREP_ERR_CERT_FAIL;
    if ((u64)base_cells[ob].dim2 != 2ULL || osec != 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)base_cells[lb].dim2 == 2ULL && lsec == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    a = a + 1ULL;
  }
  return BREP_OK;
}

/* 7. Regularize Step 1: Classify full-dim open 3D cells via op, zero all lower-dim cells. */
u64 brep_atotal_classify_open_cells_3d(const BrepAtotalBaseCell2D *base_cells, u64 n_base,
                                       BrepAtotalCadCell3 *cells3, u64 n_cells, u64 op) {
  if (n_base == 0ULL || n_base > BREP_ATOTAL_MAX_BASE ||
      n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS || op > 2ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    u64 bid = (u64)cells3[c].base_id;
    u64 sec = (u64)cells3[c].is_section;
    u64 ia  = (u64)cells3[c].in_a;
    u64 ib  = (u64)cells3[c].in_b;
    if (bid >= n_base || ia > 1ULL || ib > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 d2 = (u64)base_cells[bid].dim2;
    u64 kp = 0ULL;
    if (d2 == 2ULL && sec == 0ULL) {
      if (op == 0ULL) {
        kp = ia | ib;
      } else if (op == 1ULL) {
        kp = ia & ib;
      } else {
        kp = ia & (1ULL - ib);
      }
    }
    cells3[c].keep_3d = (u32)kp;
    cells3[c].in_closure = (u32)kp;
    c = c + 1ULL;
  }
  return BREP_OK;
}

/* 8. Regularize Step 2: Propagate cl(int(RawOp)) closure membership to adjacent lower-dim cells. */
u64 brep_atotal_propagate_closure_3d(BrepAtotalCadCell3 *cells3, u64 n_cells,
                                     const BrepAtotalCadAdj *adjs, u64 n_adjs) {
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS || n_adjs > BREP_ATOTAL_MAX_ADJS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 a = 0ULL;
  while (a < n_adjs) {
    u64 lc = (u64)adjs[a].low_cell;
    u64 oc = (u64)adjs[a].open_cell;
    if (lc >= n_cells || oc >= n_cells) {
      return BREP_ERR_CERT_FAIL;
    }
    if (cells3[oc].keep_3d != 0u) {
      cells3[lc].in_closure = 1u;
    }
    a = a + 1ULL;
  }
  return BREP_OK;
}

/* 9. Total regularized 3D CAD Boolean classification (composing classify + closure propagation). */
u64 brep_atotal_regularize_bool_3d(BrepAtotalPipelineCtx *ctx) {
  const BrepAtotalBaseCell2D *base = ctx->base_cells;
  u64 n_base = ctx->n_base;
  BrepAtotalCadCell3 *cells3 = ctx->cells3;
  u64 n_cells = ctx->n_cells;
  const BrepAtotalCadAdj *adjs = ctx->adjs;
  u64 n_adjs = ctx->n_adjs;
  u64 op = ctx->op;
  if (brep_atotal_classify_open_cells_3d(base, n_base, cells3, n_cells, op) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  return brep_atotal_propagate_closure_3d(cells3, n_cells, adjs, n_adjs);
}

/* 10. Total regularized 2-chain boundary sheet extractor (drops internal/osculating walls). */
u64 brep_atotal_extract_reg_boundary(const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                     const BrepAtotalSheet *sheets, u64 n_sheets,
                                     BrepAtotalBndBuf *out) {
  u64 cap = out->cap;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_sheets > BREP_ATOTAL_MAX_SHEETS || cap > BREP_ATOTAL_MAX_SHEETS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    if ((u64)cells3[c].keep_3d > 1ULL) return BREP_ERR_CERT_FAIL;
    c = c + 1ULL;
  }
  u64 s = 0ULL;
  while (s < n_sheets) {
    u64 sid = (u64)sheets[s].sheet_id;
    u64 cid = (u64)sheets[s].cell_id;
    u64 cb  = (u64)sheets[s].cell_below;
    u64 ca  = (u64)sheets[s].cell_above;
    u64 uvl = (u64)sheets[s].uv_loop_id;
    u32 fl  = sheets[s].flags;
    if (sid != s || cid >= n_cells || cb >= n_cells || ca >= n_cells ||
        cb == ca || uvl == 0ULL || (fl & 1u) == 0u || (u64)fl > 7ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    s = s + 1ULL;
  }
  BrepAtotalBndFace *faces = out->faces;
  u64 cnt = 0ULL;
  s = 0ULL;
  while (s < n_sheets) {
    u64 cb = (u64)sheets[s].cell_below;
    u64 ca = (u64)sheets[s].cell_above;
    u64 kb = (u64)cells3[cb].keep_3d;
    u64 ka = (u64)cells3[ca].keep_3d;
    if (kb != ka) {
      if (cnt >= cap) {
        out->count = cnt;
        return BREP_ERR_CAPACITY;
      }
      faces[cnt].out_id = (u32)cnt;
      faces[cnt].sheet_id = sheets[s].sheet_id;
      faces[cnt].surf_id = sheets[s].surf_id;
      if (kb == 1ULL) {
        faces[cnt].cell_in = (u32)cb;
        faces[cnt].cell_out = (u32)ca;
        faces[cnt].orient = (i32)1;
      } else {
        faces[cnt].cell_in = (u32)ca;
        faces[cnt].cell_out = (u32)cb;
        faces[cnt].orient = (i32)(0LL - 1LL);
      }
      faces[cnt].uv_loop_id = sheets[s].uv_loop_id;
      faces[cnt].flags = BREP_ATOTAL_FLAG_ACTIVE;
      cnt = cnt + 1ULL;
    }
    s = s + 1ULL;
  }
  out->count = cnt;
  return BREP_OK;
}

/* 11. Validate branch slice partition and sort every branch's sectors in-place by contact jet. */
u64 brep_atotal_sort_all_branches(const BrepAtotalBranch *branches, u64 n_branches,
                                  BrepAtotalJetSector *sectors, u64 n_sectors, u64 n_verts) {
  if (n_branches > BREP_ATOTAL_MAX_BRANCHES ||
      n_sectors > BREP_ATOTAL_MAX_SECTORS ||
      n_verts > BREP_ATOTAL_MAX_VERTS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 bid = (u64)branches[b].branch_id;
    u64 sf  = (u64)branches[b].sector_first;
    u64 sd  = (u64)branches[b].sector_deg;
    u64 v0  = (u64)branches[b].v0;
    u64 v1  = (u64)branches[b].v1;
    u32 fl  = branches[b].flags;
    if (bid != b || sf != cur || sd < 2ULL || sd > n_sectors - cur ||
        v0 >= n_verts || v1 >= n_verts || (fl & 1u) == 0u || (u64)fl > 7ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_atotal_sort_jet_sectors(&sectors[sf], sd) != BREP_OK) {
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

/* 12. Decompose one 2k-sheet branch (transverse, Viviani cusp, or tangent pinch) into twins. */
u64 brep_atotal_decompose_branch_pinch(const BrepAtotalCadCell3 *cells3, u64 n_cells,
                                       const BrepAtotalJetSector *sectors,
                                       u64 sec_first, u64 sec_deg, BrepAtotalTwinBuf *out) {
  u64 cap = out->cap;
  u64 base_out = out->count;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      sec_deg < 2ULL || sec_deg > BREP_ATOTAL_MAX_SECTORS ||
      sec_first > BREP_ATOTAL_MAX_SECTORS - sec_deg ||
      cap > BREP_ATOTAL_MAX_SECTORS || base_out > cap) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 m = 0ULL;
  u64 first_kb = 0ULL;
  u64 k = 0ULL;
  while (k < sec_deg) {
    u64 idx = sec_first + k;
    u64 cb = (u64)sectors[idx].cell_below;
    u64 ca = (u64)sectors[idx].cell_above;
    if (cb >= n_cells || ca >= n_cells || cb == ca) return BREP_ERR_CERT_FAIL;
    u64 kb = (u64)cells3[cb].keep_3d;
    u64 ka = (u64)cells3[ca].keep_3d;
    if (kb > 1ULL || ka > 1ULL) return BREP_ERR_CERT_FAIL;
    if (brep_atotal_jet_valid(&sectors[idx]) != 1ULL) return BREP_ERR_CERT_FAIL;
    if (k > 0ULL) {
      u64 prv = idx - 1ULL;
      if (brep_atotal_jet_lt(&sectors[prv], &sectors[idx]) != 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if ((u64)sectors[prv].cell_above != cb) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    if (kb != ka) {
      if (m == 0ULL) first_kb = kb;
      m = m + 1ULL;
    }
    k = k + 1ULL;
  }
  if ((u64)sectors[sec_first + sec_deg - 1ULL].cell_above !=
      (u64)sectors[sec_first].cell_below) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((m & 1ULL) != 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (m > cap - base_out) {
    return BREP_ERR_CAPACITY;
  }
  BrepAtotalPinchTwin *twins = out->twins;
  u64 p = 0ULL;
  k = 0ULL;
  while (k < sec_deg) {
    u64 idx = sec_first + k;
    u64 cb = (u64)sectors[idx].cell_below;
    u64 ca = (u64)sectors[idx].cell_above;
    u64 kb = (u64)cells3[cb].keep_3d;
    u64 ka = (u64)cells3[ca].keep_3d;
    if (kb != ka) {
      u64 dst = base_out + p;
      twins[dst].branch_id = (u32)sectors[idx].branch_id;
      twins[dst].slot_idx = (u32)p;
      twins[dst].sector_idx = (u32)idx;
      twins[dst].face_id = sectors[idx].face_id;
      twins[dst].twin_slot = 0u;
      twins[dst].twin_sec = 0u;
      twins[dst].shell_pair = 0u;
      if (kb == 1ULL) {
        twins[dst].orient = (i32)1;
      } else {
        twins[dst].orient = (i32)(0LL - 1LL);
      }
      p = p + 1ULL;
    }
    k = k + 1ULL;
  }
  u64 half = m >> 1ULL;
  u64 pair = 0ULL;
  while (pair < half) {
    u64 a = pair * 2ULL;
    u64 b = a + 1ULL;
    if (first_kb != 0ULL) {
      a = pair * 2ULL + 1ULL;
      b = a + 1ULL;
      if (b == m) b = 0ULL;
    }
    u64 da = base_out + a;
    u64 db = base_out + b;
    u32 sa = twins[da].sector_idx;
    u32 sb = twins[db].sector_idx;
    twins[da].twin_slot = (u32)b;
    twins[da].twin_sec = sb;
    twins[da].shell_pair = (u32)pair;
    twins[db].twin_slot = (u32)a;
    twins[db].twin_sec = sa;
    twins[db].shell_pair = (u32)pair;
    pair = pair + 1ULL;
  }
  out->count = base_out + m;
  return BREP_OK;
}

/* 13. Decompose cellular pinches across all branches into manifold twin involutions. */
u64 brep_atotal_decompose_cellular_pinches(BrepAtotalPipelineCtx *ctx) {
  const BrepAtotalCadCell3 *cells3 = ctx->cells3;
  u64 n_cells = ctx->n_cells;
  const BrepAtotalBranch *branches = ctx->branches;
  u64 n_branches = ctx->n_branches;
  const BrepAtotalJetSector *sectors = ctx->sectors;
  u64 n_sectors = ctx->n_sectors;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_branches > BREP_ATOTAL_MAX_BRANCHES ||
      n_sectors > BREP_ATOTAL_MAX_SECTORS ||
      ctx->twin_out.cap > BREP_ATOTAL_MAX_SECTORS) {
    return BREP_ERR_CERT_FAIL;
  }
  ctx->twin_out.count = 0ULL;
  u64 cur = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 sf = (u64)branches[b].sector_first;
    u64 sd = (u64)branches[b].sector_deg;
    if (sf != cur || sd < 2ULL || sd > n_sectors - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 rc = brep_atotal_decompose_branch_pinch(cells3, n_cells, sectors, sf, sd, &ctx->twin_out);
    if (rc != BREP_OK) {
      return rc;
    }
    cur = cur + sd;
    b = b + 1ULL;
  }
  if (cur != n_sectors) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 14. Helper: Verify link-sphere sheet balance at one (possibly triple/high-valence) vertex. */
u64 brep_atotal_check_one_vertex_star(const BrepAtotalPipelineCtx *ctx, u64 v_idx) {
  const BrepAtotalCadCell3 *cells3 = ctx->cells3;
  u64 n_cells = ctx->n_cells;
  const BrepAtotalSheet *sheets = ctx->sheets;
  u64 n_sheets = ctx->n_sheets;
  u64 n_branches = ctx->n_branches;
  const BrepAtotalVertStar *verts = ctx->verts;
  u64 n_verts = ctx->n_verts;
  const BrepAtotalVertIncid *incids = ctx->incids;
  u64 n_incids = ctx->n_incids;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_sheets > BREP_ATOTAL_MAX_SHEETS || n_branches > BREP_ATOTAL_MAX_BRANCHES ||
      v_idx >= n_verts || n_verts > BREP_ATOTAL_MAX_VERTS ||
      n_incids > BREP_ATOTAL_MAX_INCIDS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 vid = (u64)verts[v_idx].vert_id;
  u64 val = (u64)verts[v_idx].surf_valence;
  u64 ifirst = (u64)verts[v_idx].inc_first;
  u64 icnt = (u64)verts[v_idx].inc_count;
  u64 vk = (u64)verts[v_idx].vert_kind;
  u32 vfl = verts[v_idx].flags;
  if (vid != v_idx || val < 2ULL || vk > 3ULL || vfl != BREP_ATOTAL_FLAG_ACTIVE ||
      ifirst > n_incids || icnt > n_incids - ifirst) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 j = 0ULL;
  while (j < icnt) {
    u64 idx = ifirst + j;
    u64 iv = (u64)incids[idx].vert_id;
    u64 ib = (u64)incids[idx].branch_id;
    u64 is = (u64)incids[idx].sheet_id;
    u64 di = (u64)incids[idx].dir_in;
    u64 pi = (u64)incids[idx].pair_idx;
    u32 ifl = incids[idx].flags;
    if (iv != v_idx || ib >= n_branches || is >= n_sheets ||
        di > 1ULL || ifl != BREP_ATOTAL_FLAG_ACTIVE) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 cb = (u64)sheets[is].cell_below;
    u64 ca = (u64)sheets[is].cell_above;
    if (cb >= n_cells || ca >= n_cells || cb == ca) return BREP_ERR_CERT_FAIL;
    u64 kb = (u64)cells3[cb].keep_3d;
    u64 ka = (u64)cells3[ca].keep_3d;
    if (kb > 1ULL || ka > 1ULL) return BREP_ERR_CERT_FAIL;
    if (kb != ka) {
      if (pi >= icnt || pi == j) return BREP_ERR_CERT_FAIL;
      u64 pidx = ifirst + pi;
      if ((u64)incids[pidx].vert_id != v_idx ||
          (u64)incids[pidx].sheet_id != is ||
          (u64)incids[pidx].dir_in != (1ULL - di) ||
          (u64)incids[pidx].pair_idx != j) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 15. Verify link-sphere sheet balance across all vertices (including d >= 3 triple vertices). */
u64 brep_atotal_check_triple_vertex_star(const BrepAtotalPipelineCtx *ctx) {
  u64 n_cells = ctx->n_cells;
  u64 n_sheets = ctx->n_sheets;
  u64 n_branches = ctx->n_branches;
  const BrepAtotalVertStar *verts = ctx->verts;
  u64 n_verts = ctx->n_verts;
  u64 n_incids = ctx->n_incids;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_sheets > BREP_ATOTAL_MAX_SHEETS || n_branches > BREP_ATOTAL_MAX_BRANCHES ||
      n_verts > BREP_ATOTAL_MAX_VERTS || n_incids > BREP_ATOTAL_MAX_INCIDS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 v = 0ULL;
  while (v < n_verts) {
    u64 ifirst = (u64)verts[v].inc_first;
    u64 icnt = (u64)verts[v].inc_count;
    if (ifirst != cur || icnt > n_incids - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_atotal_check_one_vertex_star(ctx, v) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    cur = cur + icnt;
    v = v + 1ULL;
  }
  if (cur != n_incids) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 16. Top-level end-to-end verified Analytic Total Boolean pipeline orchestrator (1 GPR arg). */
u64 brep_atotal_run_boolean_pipeline(BrepAtotalPipelineCtx *ctx) {
  u64 op = ctx->op;
  u64 fl = ctx->flags;
  if (op > 2ULL || fl != BREP_ATOTAL_CTX_ACTIVE) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_atotal_check_cad3d_wf(ctx->base_cells, ctx->n_base,
                                 ctx->cells3, ctx->n_cells,
                                 ctx->adjs, ctx->n_adjs) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_atotal_regularize_bool_3d(ctx) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 rc_bnd = brep_atotal_extract_reg_boundary(ctx->cells3, ctx->n_cells,
                                                ctx->sheets, ctx->n_sheets,
                                                &ctx->bnd_out);
  if (rc_bnd != BREP_OK) {
    return rc_bnd;
  }
  if (brep_atotal_sort_all_branches(ctx->branches, ctx->n_branches,
                                    ctx->sectors, ctx->n_sectors,
                                    ctx->n_verts) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 rc_pinch = brep_atotal_decompose_cellular_pinches(ctx);
  if (rc_pinch != BREP_OK) {
    return rc_pinch;
  }
  if (brep_atotal_check_triple_vertex_star(ctx) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Track-T2b Analytic Total Boolean C0 module (`17` fns). -/
def brepAnalyticTotalMod : Module :=
  { fns := brepAnalyticTotal_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.AnalyticTotal
