/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 16 exported kernel-verified
 * SysV x86-64 pure-GPR Analytic Total Boolean / Exact 3D Collins CAD / Higher-Order
 * Contact-Jet / Cellular Pinch / Triple-Surface Vertex-Star symbols emitted by
 * `scripts/EmitAnalyticTotalAsm.lean` (`<= std3`, `0 sorry`, `0` relocations):
 *
 *    1. leanqbe_brep_atotal_jet_valid
 *    2. leanqbe_brep_atotal_jet_lt
 *    3. leanqbe_brep_atotal_swap_sectors
 *    4. leanqbe_brep_atotal_sort_jet_sectors
 *    5. leanqbe_brep_atotal_check_one_stack
 *    6. leanqbe_brep_atotal_check_cad3d_wf
 *    7. leanqbe_brep_atotal_classify_open_cells_3d
 *    8. leanqbe_brep_atotal_propagate_closure_3d
 *    9. leanqbe_brep_atotal_regularize_bool_3d
 *   10. leanqbe_brep_atotal_extract_reg_boundary
 *   11. leanqbe_brep_atotal_sort_all_branches
 *   12. leanqbe_brep_atotal_decompose_branch_pinch
 *   13. leanqbe_brep_atotal_decompose_cellular_pinches
 *   14. leanqbe_brep_atotal_check_one_vertex_star
 *   15. leanqbe_brep_atotal_check_triple_vertex_star
 *   16. leanqbe_brep_atotal_run_boolean_pipeline
 *
 * Linkage policy (mirrors `brep_profile_prod_proto.h` & `brep_poly_bool_total_proto.h`):
 *   - `-DBREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL`: strong externs for all 16 symbols
 *     (hard-requires `verified_brep_analytic_total_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_analytic_total_x64.o` automatically dispatches live on x86-64
 *     silicon while external callers that have not linked it still compile cleanly.
 */
#ifndef LEANQBE_BREP_ANALYTIC_TOTAL_PROTO_H
#define LEANQBE_BREP_ANALYTIC_TOTAL_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_ATOTAL_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_ATOTAL_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Structs for `NativeBRepAnalyticTotal`
 *    (Matches `LeanQbe/T/Examples/BRep/Src/AnalyticTotal.lean` byte-for-byte!)
 * ============================================================================ */

#define BREP_ATOTAL_MAX_JET_ORD   8ULL
#define BREP_ATOTAL_MAX_COORD     1048576LL
#define BREP_ATOTAL_SHIFT_OFF     1048576ULL
#define BREP_ATOTAL_SHIFT_MAX     2097152ULL
#define BREP_ATOTAL_MAX_BASE      4096ULL
#define BREP_ATOTAL_MAX_CELLS     16384ULL
#define BREP_ATOTAL_MAX_ADJS      16384ULL
#define BREP_ATOTAL_MAX_SHEETS    16384ULL
#define BREP_ATOTAL_MAX_BRANCHES  4096ULL
#define BREP_ATOTAL_MAX_SECTORS   16384ULL
#define BREP_ATOTAL_MAX_VERTS     4096ULL
#define BREP_ATOTAL_MAX_INCIDS    16384ULL

#define BREP_ATOTAL_FLAG_ACTIVE    1u
#define BREP_ATOTAL_FLAG_UNBOUNDED 3u
#define BREP_ATOTAL_CTX_ACTIVE     1ULL

#define BREP_ATOTAL_OP_UNION       0ULL
#define BREP_ATOTAL_OP_INTER       1ULL
#define BREP_ATOTAL_OP_DIFF        2ULL

/* 128-byte LP64 ABI-locked arbitrary-order (K <= 8) local contact-jet sector. */
typedef struct {
    int64_t  tx;         /* offset 0:   normal-plane radial tangent X (|tx| <= 2^20) */
    int64_t  ty;         /* offset 8:   normal-plane radial tangent Y (|ty| <= 2^20, !=(0,0)) */
    int64_t  jet_c[8];   /* offset 16:  Taylor/Puiseux sheet height coeffs (|c[k]| <= 2^20) */
    uint32_t jet_ord;    /* offset 80:  active contact-jet order (1..8) */
    uint32_t surf_id;    /* offset 84:  supporting analytic surface id */
    uint32_t side_flag;  /* offset 88:  solid membership/side bitmask */
    uint32_t cell_below; /* offset 92:  3D CAD cell on CW / below side (< n_cells) */
    uint32_t cell_above; /* offset 96:  3D CAD cell on CCW / above side (< n_cells) */
    uint32_t face_id;    /* offset 100: incident 2D sheet / face index */
    uint32_t orient_bit; /* offset 104: 0=above-pos, 1=below-pos */
    uint32_t flags;      /* offset 108: bit 0=ACTIVE (1), bit 1=TANGENT (2), bit 2=CUSP (4) */
    uint64_t branch_id;  /* offset 112: owning SSI/pinch curve branch id */
    uint64_t pad;        /* offset 120: reserved */
} BrepAtotalJetSector;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalJetSector) == 128,
                          "BrepAtotalJetSector must be 128 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, tx) == 0, "BrepAtotalJetSector.tx");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, ty) == 8, "BrepAtotalJetSector.ty");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, jet_c) == 16, "BrepAtotalJetSector.jet_c");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, jet_ord) == 80,
                          "BrepAtotalJetSector.jet_ord");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, surf_id) == 84,
                          "BrepAtotalJetSector.surf_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, side_flag) == 88,
                          "BrepAtotalJetSector.side_flag");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, cell_below) == 92,
                          "BrepAtotalJetSector.cell_below");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, cell_above) == 96,
                          "BrepAtotalJetSector.cell_above");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, face_id) == 100,
                          "BrepAtotalJetSector.face_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, orient_bit) == 104,
                          "BrepAtotalJetSector.orient_bit");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, flags) == 108,
                          "BrepAtotalJetSector.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, branch_id) == 112,
                          "BrepAtotalJetSector.branch_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalJetSector, pad) == 120, "BrepAtotalJetSector.pad");

/* 32-byte LP64 ABI-locked 2D Collins CAD base cell descriptor. */
typedef struct {
    uint32_t base_id;     /* offset 0:  canonical index == b */
    uint32_t dim2;        /* offset 4:  0=POINT, 1=CURVE, 2=SECTOR */
    uint32_t stack_first; /* offset 8:  contiguous start index in cells3[] */
    uint32_t stack_len;   /* offset 12: vertical z-stack length == 2*r_b + 1 (odd, >= 1) */
    uint32_t cad2d_cell;  /* offset 16: link to Phase 3d 2D CAD cell id */
    uint32_t flags;       /* offset 20: ACTIVE (1) */
    uint64_t pad;         /* offset 24: reserved */
} BrepAtotalBaseCell2D;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalBaseCell2D) == 32,
                          "BrepAtotalBaseCell2D must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, base_id) == 0,
                          "BrepAtotalBaseCell2D.base_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, dim2) == 4, "BrepAtotalBaseCell2D.dim2");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, stack_first) == 8,
                          "BrepAtotalBaseCell2D.stack_first");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, stack_len) == 12,
                          "BrepAtotalBaseCell2D.stack_len");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, cad2d_cell) == 16,
                          "BrepAtotalBaseCell2D.cad2d_cell");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, flags) == 20,
                          "BrepAtotalBaseCell2D.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBaseCell2D, pad) == 24, "BrepAtotalBaseCell2D.pad");

/* 64-byte LP64 ABI-locked 3D Collins CAD cylindrical stack cell. */
typedef struct {
    uint32_t cell_id;    /* offset 0:  canonical index == c */
    uint32_t base_id;    /* offset 4:  owning 2D base cell (< n_base) */
    uint32_t stack_pos;  /* offset 8:  0..stack_len-1 (even=open z-sector, odd=z-section) */
    uint32_t is_section; /* offset 12: 0=open z-sector, 1=z-section surface sheet */
    int32_t  sigma_a;    /* offset 16: sign wrt solid A (-1=IN, 0=ON, +1=OUT) */
    int32_t  sigma_b;    /* offset 20: sign wrt solid B (-1=IN, 0=ON, +1=OUT) */
    uint32_t in_a;       /* offset 24: 1 iff inside A, 0 otherwise */
    uint32_t in_b;       /* offset 28: 1 iff inside B, 0 otherwise */
    int64_t  z_lo;       /* offset 32: ordered vertical lower rank (|z_lo| <= 2^20) */
    int64_t  z_hi;       /* offset 40: ordered vertical upper rank (|z_hi| <= 2^20) */
    uint32_t surf_id;    /* offset 48: supporting analytic surface id */
    uint32_t keep_3d;    /* offset 52: OUTPUT: 1 iff kept full-dim open 3D cell */
    uint32_t in_closure; /* offset 56: OUTPUT: 1 iff in cl(int(RawOp op A B)) */
    uint32_t flags;      /* offset 60: ACTIVE (1) | optional UNBOUNDED (3) */
} BrepAtotalCadCell3;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalCadCell3) == 64,
                          "BrepAtotalCadCell3 must be 64 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, cell_id) == 0,
                          "BrepAtotalCadCell3.cell_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, base_id) == 4,
                          "BrepAtotalCadCell3.base_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, stack_pos) == 8,
                          "BrepAtotalCadCell3.stack_pos");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, is_section) == 12,
                          "BrepAtotalCadCell3.is_section");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, sigma_a) == 16,
                          "BrepAtotalCadCell3.sigma_a");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, sigma_b) == 20,
                          "BrepAtotalCadCell3.sigma_b");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, in_a) == 24, "BrepAtotalCadCell3.in_a");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, in_b) == 28, "BrepAtotalCadCell3.in_b");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, z_lo) == 32, "BrepAtotalCadCell3.z_lo");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, z_hi) == 40, "BrepAtotalCadCell3.z_hi");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, surf_id) == 48,
                          "BrepAtotalCadCell3.surf_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, keep_3d) == 52,
                          "BrepAtotalCadCell3.keep_3d");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, in_closure) == 56,
                          "BrepAtotalCadCell3.in_closure");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadCell3, flags) == 60, "BrepAtotalCadCell3.flags");

/* 32-byte LP64 ABI-locked lower-dim-to-open3D CAD cell adjacency edge. */
typedef struct {
    uint32_t low_cell;  /* offset 0:  lower-dim cell (dim < 3) in cells3[] */
    uint32_t open_cell; /* offset 4:  adjacent full-dim open 3D cell */
    uint32_t adj_kind;  /* offset 8:  0..5 adjacency kind */
    uint32_t flags;     /* offset 12: ACTIVE (1) */
    uint64_t pad0;      /* offset 16: reserved */
    uint64_t pad1;      /* offset 24: reserved */
} BrepAtotalCadAdj;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalCadAdj) == 32, "BrepAtotalCadAdj must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadAdj, low_cell) == 0, "BrepAtotalCadAdj.low_cell");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadAdj, open_cell) == 4,
                          "BrepAtotalCadAdj.open_cell");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadAdj, adj_kind) == 8, "BrepAtotalCadAdj.adj_kind");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadAdj, flags) == 12, "BrepAtotalCadAdj.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadAdj, pad0) == 16, "BrepAtotalCadAdj.pad0");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalCadAdj, pad1) == 24, "BrepAtotalCadAdj.pad1");

/* 32-byte LP64 ABI-locked 2D separating sheet descriptor. */
typedef struct {
    uint32_t sheet_id;   /* offset 0:  canonical index == s */
    uint32_t cell_id;    /* offset 4:  corresponding 2D cell in cells3[] */
    uint32_t surf_id;    /* offset 8:  supporting analytic surface id */
    uint32_t cell_below; /* offset 12: open 3D cell on -normal side (< n_cells) */
    uint32_t cell_above; /* offset 16: open 3D cell on +normal side (< n_cells, != cell_below) */
    uint32_t uv_loop_id; /* offset 20: non-zero UV trimming loop id */
    uint32_t flags;      /* offset 24: ACTIVE (1) | VERTICAL (2) | OSCULATING (4) */
    uint32_t pad;        /* offset 28: reserved */
} BrepAtotalSheet;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalSheet) == 32, "BrepAtotalSheet must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, sheet_id) == 0, "BrepAtotalSheet.sheet_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, cell_id) == 4, "BrepAtotalSheet.cell_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, surf_id) == 8, "BrepAtotalSheet.surf_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, cell_below) == 12,
                          "BrepAtotalSheet.cell_below");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, cell_above) == 16,
                          "BrepAtotalSheet.cell_above");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, uv_loop_id) == 20,
                          "BrepAtotalSheet.uv_loop_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, flags) == 24, "BrepAtotalSheet.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalSheet, pad) == 28, "BrepAtotalSheet.pad");

/* 32-byte LP64 ABI-locked emitted regularized boundary face. */
typedef struct {
    uint32_t out_id;     /* offset 0:  canonical output index 0..count-1 */
    uint32_t sheet_id;   /* offset 4:  source sheet index */
    uint32_t surf_id;    /* offset 8:  supporting analytic surface id */
    uint32_t cell_in;    /* offset 12: kept open 3D cell (keep_3d == 1) */
    uint32_t cell_out;   /* offset 16: exterior/dropped open 3D cell (keep_3d == 0) */
    int32_t  orient;     /* offset 20: +1 (below->above) or -1 (above->below) */
    uint32_t uv_loop_id; /* offset 24: UV trimming loop id */
    uint32_t flags;      /* offset 28: ACTIVE (1) */
} BrepAtotalBndFace;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalBndFace) == 32,
                          "BrepAtotalBndFace must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, out_id) == 0, "BrepAtotalBndFace.out_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, sheet_id) == 4,
                          "BrepAtotalBndFace.sheet_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, surf_id) == 8, "BrepAtotalBndFace.surf_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, cell_in) == 12,
                          "BrepAtotalBndFace.cell_in");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, cell_out) == 16,
                          "BrepAtotalBndFace.cell_out");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, orient) == 20, "BrepAtotalBndFace.orient");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, uv_loop_id) == 24,
                          "BrepAtotalBndFace.uv_loop_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndFace, flags) == 28, "BrepAtotalBndFace.flags");

/* 32-byte LP64 ABI-locked output buffer descriptor for regularized boundary faces. */
typedef struct {
    BrepAtotalBndFace *faces; /* offset 0 */
    uint64_t           cap;   /* offset 8 */
    uint64_t           count; /* offset 16 */
    uint64_t           pad;   /* offset 24 */
} BrepAtotalBndBuf;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalBndBuf) == 32, "BrepAtotalBndBuf must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndBuf, faces) == 0, "BrepAtotalBndBuf.faces");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndBuf, cap) == 8, "BrepAtotalBndBuf.cap");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndBuf, count) == 16, "BrepAtotalBndBuf.count");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBndBuf, pad) == 24, "BrepAtotalBndBuf.pad");

/* 32-byte LP64 ABI-locked SSI/pinch curve branch descriptor. */
typedef struct {
    uint32_t branch_id;    /* offset 0:  canonical index == b */
    uint32_t sector_first; /* offset 4:  contiguous start index in sectors[] */
    uint32_t sector_deg;   /* offset 8:  incident sector count (>= 2) */
    uint32_t v0;           /* offset 12: start critical vertex (< n_verts) */
    uint32_t v1;           /* offset 16: end critical vertex (< n_verts) */
    uint32_t flags;        /* offset 20: ACTIVE (1) | TANGENT (2) | CUSP (4) */
    uint64_t pad;          /* offset 24: reserved */
} BrepAtotalBranch;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalBranch) == 32, "BrepAtotalBranch must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, branch_id) == 0,
                          "BrepAtotalBranch.branch_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, sector_first) == 4,
                          "BrepAtotalBranch.sector_first");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, sector_deg) == 8,
                          "BrepAtotalBranch.sector_deg");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, v0) == 12, "BrepAtotalBranch.v0");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, v1) == 16, "BrepAtotalBranch.v1");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, flags) == 20, "BrepAtotalBranch.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalBranch, pad) == 24, "BrepAtotalBranch.pad");

/* 32-byte LP64 ABI-locked emitted manifold pinch twin pairing. */
typedef struct {
    uint32_t branch_id;  /* offset 0:  owning curve branch */
    uint32_t slot_idx;   /* offset 4:  0..2k-1 surviving slot index within branch */
    uint32_t sector_idx; /* offset 8:  index in sorted sectors[] */
    uint32_t face_id;    /* offset 12: incident sheet/face id */
    uint32_t twin_slot;  /* offset 16: paired manifold twin slot (twin[twin[p]] == p, != p) */
    uint32_t twin_sec;   /* offset 20: paired sector index */
    uint32_t shell_pair; /* offset 24: manifold solid-wedge pair index 0..k-1 */
    int32_t  orient;     /* offset 28: +1 or -1 boundary orientation */
} BrepAtotalPinchTwin;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalPinchTwin) == 32,
                          "BrepAtotalPinchTwin must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, branch_id) == 0,
                          "BrepAtotalPinchTwin.branch_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, slot_idx) == 4,
                          "BrepAtotalPinchTwin.slot_idx");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, sector_idx) == 8,
                          "BrepAtotalPinchTwin.sector_idx");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, face_id) == 12,
                          "BrepAtotalPinchTwin.face_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, twin_slot) == 16,
                          "BrepAtotalPinchTwin.twin_slot");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, twin_sec) == 20,
                          "BrepAtotalPinchTwin.twin_sec");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, shell_pair) == 24,
                          "BrepAtotalPinchTwin.shell_pair");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPinchTwin, orient) == 28,
                          "BrepAtotalPinchTwin.orient");

/* 32-byte LP64 ABI-locked output buffer descriptor for manifold pinch twins. */
typedef struct {
    BrepAtotalPinchTwin *twins; /* offset 0 */
    uint64_t             cap;   /* offset 8 */
    uint64_t             count; /* offset 16 */
    uint64_t             pad;   /* offset 24 */
} BrepAtotalTwinBuf;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalTwinBuf) == 32,
                          "BrepAtotalTwinBuf must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalTwinBuf, twins) == 0, "BrepAtotalTwinBuf.twins");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalTwinBuf, cap) == 8, "BrepAtotalTwinBuf.cap");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalTwinBuf, count) == 16, "BrepAtotalTwinBuf.count");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalTwinBuf, pad) == 24, "BrepAtotalTwinBuf.pad");

/* 32-byte LP64 ABI-locked triple/high-valence vertex star descriptor. */
typedef struct {
    uint32_t vert_id;      /* offset 0:  canonical vertex index == v */
    uint32_t surf_valence; /* offset 4:  incident surface count (>= 2; >= 3 for triple+) */
    uint32_t inc_first;    /* offset 8:  contiguous start index in incids[] */
    uint32_t inc_count;    /* offset 12: number of incident directed boundary half-edges at v */
    uint32_t vert_kind;    /* offset 16: 0=REGULAR, 1=TRIPLE, 2=TANGENT_POLE, 3=CUSP_APEX */
    uint32_t flags;        /* offset 20: ACTIVE (1) */
    uint64_t pad;          /* offset 24: reserved */
} BrepAtotalVertStar;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalVertStar) == 32,
                          "BrepAtotalVertStar must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, vert_id) == 0,
                          "BrepAtotalVertStar.vert_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, surf_valence) == 4,
                          "BrepAtotalVertStar.surf_valence");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, inc_first) == 8,
                          "BrepAtotalVertStar.inc_first");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, inc_count) == 12,
                          "BrepAtotalVertStar.inc_count");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, vert_kind) == 16,
                          "BrepAtotalVertStar.vert_kind");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, flags) == 20, "BrepAtotalVertStar.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertStar, pad) == 24, "BrepAtotalVertStar.pad");

/* 32-byte LP64 ABI-locked vertex link-sphere incidence record. */
typedef struct {
    uint32_t vert_id;   /* offset 0:  owning vertex id */
    uint32_t branch_id; /* offset 4:  incident curve branch id (< n_branches) */
    uint32_t sheet_id;  /* offset 8:  incident 2D sheet id (< n_sheets) */
    uint32_t dir_in;    /* offset 12: 1=entering v, 0=leaving v */
    uint32_t pair_idx;  /* offset 16: paired opp-dir incidence index in [0..inc_count-1] */
    uint32_t flags;     /* offset 20: ACTIVE (1) */
    uint64_t pad;       /* offset 24: reserved */
} BrepAtotalVertIncid;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalVertIncid) == 32,
                          "BrepAtotalVertIncid must be 32 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, vert_id) == 0,
                          "BrepAtotalVertIncid.vert_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, branch_id) == 4,
                          "BrepAtotalVertIncid.branch_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, sheet_id) == 8,
                          "BrepAtotalVertIncid.sheet_id");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, dir_in) == 12,
                          "BrepAtotalVertIncid.dir_in");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, pair_idx) == 16,
                          "BrepAtotalVertIncid.pair_idx");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, flags) == 20,
                          "BrepAtotalVertIncid.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalVertIncid, pad) == 24, "BrepAtotalVertIncid.pad");

/* 224-byte LP64 ABI-locked top-level Analytic Total Boolean pipeline context. */
typedef struct {
    const BrepAtotalBaseCell2D *base_cells; /* offset 0 */
    uint64_t                    n_base;     /* offset 8 */
    BrepAtotalCadCell3         *cells3;     /* offset 16 */
    uint64_t                    n_cells;    /* offset 24 */
    const BrepAtotalCadAdj     *adjs;       /* offset 32 */
    uint64_t                    n_adjs;     /* offset 40 */
    const BrepAtotalSheet      *sheets;     /* offset 48 */
    uint64_t                    n_sheets;   /* offset 56 */
    const BrepAtotalBranch     *branches;   /* offset 64 */
    uint64_t                    n_branches; /* offset 72 */
    BrepAtotalJetSector        *sectors;    /* offset 80 */
    uint64_t                    n_sectors;  /* offset 88 */
    const BrepAtotalVertStar   *verts;      /* offset 96 */
    uint64_t                    n_verts;    /* offset 104 */
    const BrepAtotalVertIncid  *incids;     /* offset 112 */
    uint64_t                    n_incids;   /* offset 120 */
    BrepAtotalBndBuf            bnd_out;    /* offset 128..159 */
    BrepAtotalTwinBuf           twin_out;   /* offset 160..191 */
    uint64_t                    op;         /* offset 192: 0=UNION, 1=INTER, 2=DIFF */
    uint64_t                    flags;      /* offset 200: BREP_ATOTAL_CTX_ACTIVE (1) */
    uint64_t                    pad0;       /* offset 208 */
    uint64_t                    pad1;       /* offset 216 */
} BrepAtotalPipelineCtx;

BREP_ATOTAL_STATIC_ASSERT(sizeof(BrepAtotalPipelineCtx) == 224,
                          "BrepAtotalPipelineCtx must be 224 bytes");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, base_cells) == 0,
                          "BrepAtotalPipelineCtx.base_cells");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_base) == 8,
                          "BrepAtotalPipelineCtx.n_base");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, cells3) == 16,
                          "BrepAtotalPipelineCtx.cells3");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_cells) == 24,
                          "BrepAtotalPipelineCtx.n_cells");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, adjs) == 32,
                          "BrepAtotalPipelineCtx.adjs");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_adjs) == 40,
                          "BrepAtotalPipelineCtx.n_adjs");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, sheets) == 48,
                          "BrepAtotalPipelineCtx.sheets");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_sheets) == 56,
                          "BrepAtotalPipelineCtx.n_sheets");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, branches) == 64,
                          "BrepAtotalPipelineCtx.branches");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_branches) == 72,
                          "BrepAtotalPipelineCtx.n_branches");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, sectors) == 80,
                          "BrepAtotalPipelineCtx.sectors");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_sectors) == 88,
                          "BrepAtotalPipelineCtx.n_sectors");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, verts) == 96,
                          "BrepAtotalPipelineCtx.verts");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_verts) == 104,
                          "BrepAtotalPipelineCtx.n_verts");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, incids) == 112,
                          "BrepAtotalPipelineCtx.incids");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, n_incids) == 120,
                          "BrepAtotalPipelineCtx.n_incids");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, bnd_out) == 128,
                          "BrepAtotalPipelineCtx.bnd_out");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, twin_out) == 160,
                          "BrepAtotalPipelineCtx.twin_out");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, op) == 192,
                          "BrepAtotalPipelineCtx.op");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, flags) == 200,
                          "BrepAtotalPipelineCtx.flags");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, pad0) == 208,
                          "BrepAtotalPipelineCtx.pad0");
BREP_ATOTAL_STATIC_ASSERT(offsetof(BrepAtotalPipelineCtx, pad1) == 216,
                          "BrepAtotalPipelineCtx.pad1");

/* ============================================================================
 * 2. Kernel-Verified SysV x86-64 Extern Prototypes (`NativeBRepAnalyticTotal`)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL)
#define BREP_ATOTAL_EXTERN extern
#define BREP_ATOTAL_HAVE_DECLS 1
#define BREP_ATOTAL_IS_STRONG 1
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_ATOTAL_EXTERN __attribute__((weak)) extern
#define BREP_ATOTAL_HAVE_DECLS 1
#define BREP_ATOTAL_IS_STRONG 0
#else
#define BREP_ATOTAL_HAVE_DECLS 0
#define BREP_ATOTAL_IS_STRONG 0
#endif

#if BREP_ATOTAL_HAVE_DECLS
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_jet_valid(const BrepAtotalJetSector *s);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_jet_lt(
    const BrepAtotalJetSector *a, const BrepAtotalJetSector *b);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_swap_sectors(
    BrepAtotalJetSector *a, BrepAtotalJetSector *b);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_sort_jet_sectors(
    BrepAtotalJetSector *sectors, uint64_t n);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_check_one_stack(
    const BrepAtotalCadCell3 *cells3, uint64_t sf, uint64_t sl,
    uint64_t base_id, uint64_t n_cells);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_check_cad3d_wf(
    const BrepAtotalBaseCell2D *base_cells, uint64_t n_base,
    const BrepAtotalCadCell3 *cells3, uint64_t n_cells,
    const BrepAtotalCadAdj *adjs, uint64_t n_adjs);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_classify_open_cells_3d(
    const BrepAtotalBaseCell2D *base_cells, uint64_t n_base,
    BrepAtotalCadCell3 *cells3, uint64_t n_cells, uint64_t op);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_propagate_closure_3d(
    BrepAtotalCadCell3 *cells3, uint64_t n_cells,
    const BrepAtotalCadAdj *adjs, uint64_t n_adjs);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_regularize_bool_3d(BrepAtotalPipelineCtx *ctx);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_extract_reg_boundary(
    const BrepAtotalCadCell3 *cells3, uint64_t n_cells,
    const BrepAtotalSheet *sheets, uint64_t n_sheets, BrepAtotalBndBuf *out);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_sort_all_branches(
    const BrepAtotalBranch *branches, uint64_t n_branches,
    BrepAtotalJetSector *sectors, uint64_t n_sectors, uint64_t n_verts);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_decompose_branch_pinch(
    const BrepAtotalCadCell3 *cells3, uint64_t n_cells,
    const BrepAtotalJetSector *sectors, uint64_t sf, uint64_t sd,
    BrepAtotalTwinBuf *out);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_decompose_cellular_pinches(
    BrepAtotalPipelineCtx *ctx);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_check_one_vertex_star(
    const BrepAtotalPipelineCtx *ctx, uint64_t v_idx);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_check_triple_vertex_star(
    const BrepAtotalPipelineCtx *ctx);
BREP_ATOTAL_EXTERN uint64_t leanqbe_brep_atotal_run_boolean_pipeline(
    BrepAtotalPipelineCtx *ctx);
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_ANALYTIC_TOTAL_PROTO_H */
