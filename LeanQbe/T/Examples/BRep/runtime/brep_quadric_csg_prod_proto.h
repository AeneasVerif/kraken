/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 13 exported kernel-verified
 * SysV x86-64 Track T2a (Phase 6 P6-5) Exact Plane/Quadric/Torus SSI Curve-Graph &
 * 3-Cell Analytic CSG Producer functions emitted by `scripts/EmitQuadricCsgProdAsm.lean`
 * (from `NativeBRepQuadricCsgProd.brepQuadricCsgProdReal`, 24 verified pure-GPR fns,
 * <= std3, 0 sorry, 0 relocations):
 *   1. leanqbe_brep_qcsg_check_surf
 *   2. leanqbe_brep_qcsg_eval_surf_sign
 *   3. leanqbe_brep_qcsg_eval_surf_grad
 *   4. leanqbe_brep_qcsg_point_in_analytic_solid
 *   5. leanqbe_brep_qcsg_classify_plane_quadric
 *   6. leanqbe_brep_qcsg_classify_ssi_pair
 *   7. leanqbe_brep_qcsg_sector_jet_cmp
 *   8. leanqbe_brep_qcsg_sort_branch_sectors
 *   9. leanqbe_brep_qcsg_produce_bool_3cells
 *  10. leanqbe_brep_qcsg_extract_bool_faces
 *  11. leanqbe_brep_qcsg_decompose_cellular_shells
 *  12. leanqbe_brep_qcsg_verify_branch_ring
 *  13. leanqbe_brep_qcsg_verify_produced_graph
 *
 * Linkage policy (mirrors brep_xform_prod_proto.h):
 *   - `-DBREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD`: strong externs (hard-requires
 *     `verified_brep_quadric_csg_prod_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking
 *     `verified_brep_quadric_csg_prod_x64.o` automatically dispatches live on x86-64
 *     silicon while legacy adapters continue linking cleanly with zero undefined symbols.
 */
#ifndef LEANQBE_BREP_QUADRIC_CSG_PROD_PROTO_H
#define LEANQBE_BREP_QUADRIC_CSG_PROD_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_QCSG_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_QCSG_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds matching BRep/Src/QuadricCsgProd.lean (byte-for-byte ABI lock!) */
#define BREP_QCSG_MAX_SURFS           4096ULL
#define BREP_QCSG_MAX_BRANCHES        4096ULL
#define BREP_QCSG_MAX_SECTORS         16384ULL
#define BREP_QCSG_MAX_CELLS           4096ULL
#define BREP_QCSG_MAX_FACES           16384ULL

#define BREP_QCSG_EVAL_BOUND          8192ULL
#define BREP_QCSG_EVAL_SPAN           16384ULL
#define BREP_QCSG_PLANE_AX_BOUND      64ULL
#define BREP_QCSG_PLANE_AX_SPAN       128ULL
#define BREP_QCSG_QUAD_AX_BOUND       32ULL
#define BREP_QCSG_QUAD_AX_SPAN        64ULL
#define BREP_QCSG_PLANE_D_BOUND       268435456ULL
#define BREP_QCSG_PLANE_D_SPAN        536870912ULL
#define BREP_QCSG_SEC_BOUND           1048576ULL
#define BREP_QCSG_SEC_SPAN            2097152ULL
#define BREP_QCSG_MAX_DENOM           1048576ULL

#define BREP_QCSG_EVAL_ERR            2LL

#define BREP_QCSG_SURF_PLANE          0ULL
#define BREP_QCSG_SURF_CYLINDER       1ULL
#define BREP_QCSG_SURF_CONE           2ULL
#define BREP_QCSG_SURF_SPHERE         3ULL
#define BREP_QCSG_SURF_TORUS          4ULL

#define BREP_QCSG_SURF_ACTIVE         1ULL
#define BREP_QCSG_SURF_FINITE_SLAB    3ULL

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
    uint64_t surf_id;
    uint64_t kind;
    uint64_t solid_id;
    uint64_t inward;
    int64_t  cx;
    int64_t  cy;
    int64_t  cz;
    int64_t  ax;
    int64_t  ay;
    int64_t  az;
    int64_t  param1;
    int64_t  param2;
    int64_t  z_lo;
    int64_t  z_hi;
    uint64_t denom;
    uint64_t flags;
} BrepQcsgSurf;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgSurf) == 128, "BrepQcsgSurf must be 128 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, surf_id) == 0, "BrepQcsgSurf.surf_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, kind) == 8, "BrepQcsgSurf.kind");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, solid_id) == 16, "BrepQcsgSurf.solid_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, inward) == 24, "BrepQcsgSurf.inward");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, cx) == 32, "BrepQcsgSurf.cx");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, cy) == 40, "BrepQcsgSurf.cy");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, cz) == 48, "BrepQcsgSurf.cz");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, ax) == 56, "BrepQcsgSurf.ax");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, ay) == 64, "BrepQcsgSurf.ay");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, az) == 72, "BrepQcsgSurf.az");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, param1) == 80, "BrepQcsgSurf.param1");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, param2) == 88, "BrepQcsgSurf.param2");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, z_lo) == 96, "BrepQcsgSurf.z_lo");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, z_hi) == 104, "BrepQcsgSurf.z_hi");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, denom) == 112, "BrepQcsgSurf.denom");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSurf, flags) == 120, "BrepQcsgSurf.flags");

/* 32-byte LP64 ABI-locked surface gradient + sign output. */
typedef struct {
    int64_t gx;
    int64_t gy;
    int64_t gz;
    int64_t sign;
} BrepQcsgGradOut;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgGradOut) == 32, "BrepQcsgGradOut must be 32 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGradOut, gx) == 0, "BrepQcsgGradOut.gx");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGradOut, gy) == 8, "BrepQcsgGradOut.gy");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGradOut, gz) == 16, "BrepQcsgGradOut.gz");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGradOut, sign) == 24, "BrepQcsgGradOut.sign");

/* 128-byte LP64 ABI-locked SSI classification & conic/quartic projection descriptor. */
typedef struct {
    uint64_t ssi_kind;
    int64_t  same_sense;
    int64_t  alg_deg;
    int64_t  disc;
    int64_t  cA;
    int64_t  cB;
    int64_t  cC;
    int64_t  cD;
    int64_t  cE;
    int64_t  cF;
    uint64_t surf_a;
    uint64_t surf_b;
    int64_t  aux0;
    int64_t  aux1;
    uint64_t is_tangent;
    uint64_t pad;
} BrepQcsgSsiResult;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgSsiResult) == 128, "BrepQcsgSsiResult must be 128 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, ssi_kind) == 0, "BrepQcsgSsiResult.ssi_kind");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, same_sense) == 8,
                        "BrepQcsgSsiResult.same_sense");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, alg_deg) == 16, "BrepQcsgSsiResult.alg_deg");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, disc) == 24, "BrepQcsgSsiResult.disc");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, cA) == 32, "BrepQcsgSsiResult.cA");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, cB) == 40, "BrepQcsgSsiResult.cB");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, cC) == 48, "BrepQcsgSsiResult.cC");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, cD) == 56, "BrepQcsgSsiResult.cD");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, cE) == 64, "BrepQcsgSsiResult.cE");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, cF) == 72, "BrepQcsgSsiResult.cF");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, surf_a) == 80, "BrepQcsgSsiResult.surf_a");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, surf_b) == 88, "BrepQcsgSsiResult.surf_b");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, aux0) == 96, "BrepQcsgSsiResult.aux0");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, aux1) == 104, "BrepQcsgSsiResult.aux1");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, is_tangent) == 112,
                        "BrepQcsgSsiResult.is_tangent");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSsiResult, pad) == 120, "BrepQcsgSsiResult.pad");

/* 64-byte LP64 ABI-locked radial+curvature-jet sector (stride 64 = 2^6). */
typedef struct {
    uint64_t branch_id;
    uint64_t face_id;
    uint64_t cell_cw;
    uint64_t cell_ccw;
    uint64_t orient_bit;
    int64_t  tx;
    int64_t  ty;
    int64_t  kappa;
} BrepQcsgSector;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgSector) == 64, "BrepQcsgSector must be 64 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, branch_id) == 0, "BrepQcsgSector.branch_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, face_id) == 8, "BrepQcsgSector.face_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, cell_cw) == 16, "BrepQcsgSector.cell_cw");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, cell_ccw) == 24, "BrepQcsgSector.cell_ccw");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, orient_bit) == 32, "BrepQcsgSector.orient_bit");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, tx) == 40, "BrepQcsgSector.tx");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, ty) == 48, "BrepQcsgSector.ty");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgSector, kappa) == 56, "BrepQcsgSector.kappa");

/* 64-byte LP64 ABI-locked 3-cell Boolean partition entry (stride 64 = 2^6). */
typedef struct {
    uint64_t cell_id;
    uint64_t in_a;
    uint64_t in_b;
    uint64_t kept;
    uint64_t is_unbounded;
    uint64_t comp_id;
    uint64_t flags;
    uint64_t pad;
} BrepQcsgCell;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgCell) == 64, "BrepQcsgCell must be 64 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, cell_id) == 0, "BrepQcsgCell.cell_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, in_a) == 8, "BrepQcsgCell.in_a");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, in_b) == 16, "BrepQcsgCell.in_b");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, kept) == 24, "BrepQcsgCell.kept");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, is_unbounded) == 32, "BrepQcsgCell.is_unbounded");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, comp_id) == 40, "BrepQcsgCell.comp_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, flags) == 48, "BrepQcsgCell.flags");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgCell, pad) == 56, "BrepQcsgCell.pad");

/* 64-byte LP64 ABI-locked arrangement 2-face patch (stride 64 = 2^6). */
typedef struct {
    uint64_t face_id;
    uint64_t surf_id;
    uint64_t cell_pos;
    uint64_t cell_neg;
    uint64_t orig_shell;
    uint64_t uv_loop_id;
    uint64_t on_boundary;
    int64_t  out_orient;
} BrepQcsgFacePatch;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgFacePatch) == 64, "BrepQcsgFacePatch must be 64 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, face_id) == 0, "BrepQcsgFacePatch.face_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, surf_id) == 8, "BrepQcsgFacePatch.surf_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, cell_pos) == 16, "BrepQcsgFacePatch.cell_pos");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, cell_neg) == 24, "BrepQcsgFacePatch.cell_neg");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, orig_shell) == 32,
                        "BrepQcsgFacePatch.orig_shell");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, uv_loop_id) == 40,
                        "BrepQcsgFacePatch.uv_loop_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, on_boundary) == 48,
                        "BrepQcsgFacePatch.on_boundary");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFacePatch, out_orient) == 56,
                        "BrepQcsgFacePatch.out_orient");

/* 64-byte LP64 ABI-locked extracted surviving boundary face (stride 64 = 2^6). */
typedef struct {
    uint64_t out_idx;
    uint64_t src_face_id;
    uint64_t surf_id;
    uint64_t orig_shell;
    uint64_t cell_in;
    uint64_t cell_out;
    int64_t  orient;
    uint64_t uv_loop_id;
} BrepQcsgOutFace;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgOutFace) == 64, "BrepQcsgOutFace must be 64 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, out_idx) == 0, "BrepQcsgOutFace.out_idx");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, src_face_id) == 8, "BrepQcsgOutFace.src_face_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, surf_id) == 16, "BrepQcsgOutFace.surf_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, orig_shell) == 24, "BrepQcsgOutFace.orig_shell");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, cell_in) == 32, "BrepQcsgOutFace.cell_in");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, cell_out) == 40, "BrepQcsgOutFace.cell_out");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, orient) == 48, "BrepQcsgOutFace.orient");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgOutFace, uv_loop_id) == 56, "BrepQcsgOutFace.uv_loop_id");

/* 32-byte LP64 ABI-locked output buffer header for extracted faces. */
typedef struct {
    BrepQcsgOutFace *faces;
    uint64_t         cap;
    uint64_t         count;
    uint64_t         dropped_walls;
} BrepQcsgFaceOutBuf;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgFaceOutBuf) == 32, "BrepQcsgFaceOutBuf must be 32 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFaceOutBuf, faces) == 0, "BrepQcsgFaceOutBuf.faces");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFaceOutBuf, cap) == 8, "BrepQcsgFaceOutBuf.cap");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFaceOutBuf, count) == 16, "BrepQcsgFaceOutBuf.count");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgFaceOutBuf, dropped_walls) == 24,
                        "BrepQcsgFaceOutBuf.dropped_walls");

/* 32-byte LP64 ABI-locked manifold twin pair emitted around an SSI branch (stride 32 = 2^5). */
typedef struct {
    uint64_t branch_id;
    uint64_t sec_a;
    uint64_t sec_b;
    uint64_t shared_cell;
} BrepQcsgTwinPair;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgTwinPair) == 32, "BrepQcsgTwinPair must be 32 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinPair, branch_id) == 0, "BrepQcsgTwinPair.branch_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinPair, sec_a) == 8, "BrepQcsgTwinPair.sec_a");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinPair, sec_b) == 16, "BrepQcsgTwinPair.sec_b");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinPair, shared_cell) == 24,
                        "BrepQcsgTwinPair.shared_cell");

/* 64-byte LP64 ABI-locked output buffer + context for cellular shell decomposition. */
typedef struct {
    BrepQcsgTwinPair *pairs;
    uint64_t          cap;
    uint64_t          count;
    uint64_t          branch_id;
    uint64_t          n_cells;
    uint64_t          n_faces;
    uint64_t          n_bnd_sectors;
    uint64_t          pad;
} BrepQcsgTwinBuf;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgTwinBuf) == 64, "BrepQcsgTwinBuf must be 64 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, pairs) == 0, "BrepQcsgTwinBuf.pairs");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, cap) == 8, "BrepQcsgTwinBuf.cap");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, count) == 16, "BrepQcsgTwinBuf.count");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, branch_id) == 24, "BrepQcsgTwinBuf.branch_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, n_cells) == 32, "BrepQcsgTwinBuf.n_cells");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, n_faces) == 40, "BrepQcsgTwinBuf.n_faces");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, n_bnd_sectors) == 48,
                        "BrepQcsgTwinBuf.n_bnd_sectors");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgTwinBuf, pad) == 56, "BrepQcsgTwinBuf.pad");

/* 64-byte LP64 ABI-locked SSI branch slice header (stride 64 = 2^6). */
typedef struct {
    uint64_t branch_id;
    uint64_t surf_a;
    uint64_t surf_b;
    uint64_t sector_first;
    uint64_t sector_deg;
    uint64_t is_tangent;
    uint64_t pad0;
    uint64_t pad1;
} BrepQcsgBranch;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgBranch) == 64, "BrepQcsgBranch must be 64 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, branch_id) == 0, "BrepQcsgBranch.branch_id");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, surf_a) == 8, "BrepQcsgBranch.surf_a");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, surf_b) == 16, "BrepQcsgBranch.surf_b");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, sector_first) == 24,
                        "BrepQcsgBranch.sector_first");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, sector_deg) == 32, "BrepQcsgBranch.sector_deg");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, is_tangent) == 40, "BrepQcsgBranch.is_tangent");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, pad0) == 48, "BrepQcsgBranch.pad0");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgBranch, pad1) == 56, "BrepQcsgBranch.pad1");

/* 128-byte LP64 ABI-locked composite produced SSI curve-graph & 3-cell header. */
typedef struct {
    const BrepQcsgSurf      *surfs;
    uint64_t                 n_surfs;
    const BrepQcsgBranch    *branches;
    uint64_t                 n_branches;
    const BrepQcsgSector    *sectors;
    uint64_t                 n_sectors;
    const BrepQcsgCell      *cells;
    uint64_t                 n_cells;
    const BrepQcsgFacePatch *patches;
    uint64_t                 n_faces;
    uint64_t                 op;
    uint64_t                 flags;
    uint64_t                 pad0;
    uint64_t                 pad1;
    uint64_t                 pad2;
    uint64_t                 pad3;
} BrepQcsgGraph;

BREP_QCSG_STATIC_ASSERT(sizeof(BrepQcsgGraph) == 128, "BrepQcsgGraph must be 128 bytes");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, surfs) == 0, "BrepQcsgGraph.surfs");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, n_surfs) == 8, "BrepQcsgGraph.n_surfs");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, branches) == 16, "BrepQcsgGraph.branches");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, n_branches) == 24, "BrepQcsgGraph.n_branches");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, sectors) == 32, "BrepQcsgGraph.sectors");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, n_sectors) == 40, "BrepQcsgGraph.n_sectors");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, cells) == 48, "BrepQcsgGraph.cells");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, n_cells) == 56, "BrepQcsgGraph.n_cells");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, patches) == 64, "BrepQcsgGraph.patches");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, n_faces) == 72, "BrepQcsgGraph.n_faces");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, op) == 80, "BrepQcsgGraph.op");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, flags) == 88, "BrepQcsgGraph.flags");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, pad0) == 96, "BrepQcsgGraph.pad0");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, pad1) == 104, "BrepQcsgGraph.pad1");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, pad2) == 112, "BrepQcsgGraph.pad2");
BREP_QCSG_STATIC_ASSERT(offsetof(BrepQcsgGraph, pad3) == 120, "BrepQcsgGraph.pad3");

#if defined(BREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD)
#define BREP_QCSG_WEAK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_QCSG_WEAK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
extern uint64_t leanqbe_brep_qcsg_check_surf(
    const BrepQcsgSurf *s) BREP_QCSG_WEAK_ATTR;
extern int64_t leanqbe_brep_qcsg_eval_surf_sign(
    const BrepQcsgSurf *s, int64_t x, int64_t y, int64_t z) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_eval_surf_grad(
    const BrepQcsgSurf *s, int64_t x, int64_t y, int64_t z,
    BrepQcsgGradOut *out) BREP_QCSG_WEAK_ATTR;
extern int64_t leanqbe_brep_qcsg_point_in_analytic_solid(
    const BrepQcsgSurf *surfs, uint64_t n_surfs,
    int64_t x, int64_t y, int64_t z) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_classify_plane_quadric(
    const BrepQcsgSurf *pl, const BrepQcsgSurf *q,
    BrepQcsgSsiResult *out) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_classify_ssi_pair(
    const BrepQcsgSurf *sa, const BrepQcsgSurf *sb,
    BrepQcsgSsiResult *out) BREP_QCSG_WEAK_ATTR;
extern int64_t leanqbe_brep_qcsg_sector_jet_cmp(
    const BrepQcsgSector *a, const BrepQcsgSector *b) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_sort_branch_sectors(
    BrepQcsgSector *sectors, uint64_t sec_first,
    uint64_t sec_deg, uint64_t branch_id) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_produce_bool_3cells(
    BrepQcsgCell *cells, uint64_t n_cells, uint64_t op) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_extract_bool_faces(
    const BrepQcsgCell *cells, uint64_t n_cells,
    BrepQcsgFacePatch *patches, uint64_t n_faces,
    uint64_t n_surfs, BrepQcsgFaceOutBuf *out) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_decompose_cellular_shells(
    const BrepQcsgSector *sectors, uint64_t sec_first,
    uint64_t sec_deg, const BrepQcsgCell *cells,
    const BrepQcsgFacePatch *patches,
    BrepQcsgTwinBuf *out) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_verify_branch_ring(
    const BrepQcsgBranch *br,
    const BrepQcsgSector *sectors, uint64_t n_sectors,
    const BrepQcsgFacePatch *patches, uint64_t n_faces,
    uint64_t n_cells) BREP_QCSG_WEAK_ATTR;
extern uint64_t leanqbe_brep_qcsg_verify_produced_graph(
    const BrepQcsgGraph *g) BREP_QCSG_WEAK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_QUADRIC_CSG_PROD_PROTO_H */
