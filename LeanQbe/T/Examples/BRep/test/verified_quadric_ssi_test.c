/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 Silicon Unit Test for ALL 12 Kernel-Verified Phase-5b 3D Quadric/Torus SSI
 * Curve-Graph & 3-Cell Boundary Extraction Checkers emitted by scripts/EmitQuadricSsiAsm.lean
 * (from NativeBRepQuadricSsi.brepQuadricSsiReal / brepQuadricSsiImg_ok, 0 relocations):
 *   1. leanqbe_brep_qssi_sector_jet_lt
 *   2. leanqbe_brep_qssi_check_surfaces
 *   3. leanqbe_brep_qssi_check_vert_deg
 *   4. leanqbe_brep_qssi_check_verts
 *   5. leanqbe_brep_qssi_check_branches
 *   6. leanqbe_brep_qssi_check_one_branch_sectors
 *   7. leanqbe_brep_qssi_check_edge_sectors
 *   8. leanqbe_brep_qssi_check_cells
 *   9. leanqbe_brep_qssi_check_cells_boundary
 *  10. leanqbe_brep_qssi_check_branch_parity
 *  11. leanqbe_brep_qssi_check_sector_face_parity
 *  12. leanqbe_brep_qssi_check_all
 *
 * Exercises positive 3D curved Boolean SSI curve-graphs:
 *   - Steinmetz Cylinder-Cylinder (UNION / INTER / DIFF, 2 ellipses, 2 deg-4 critical pts)
 *   - Viviani Cylinder-Sphere (deg-4 figure-8, deg-4 tangency & curvature-jet knife-edge sectors)
 *   - Oblique Cylinder-Cone (UNION / INTER / DIFF)
 *   - Sphere-Torus Genus-1 Cavity (UNION / INTER / DIFF, internal wall flux cancellation)
 * AND 20 adversarial fail-closed counterexamples under -O3 AND ASan+UBSan+LSan!
 */
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define BREP_OK            1ULL
#define BREP_ERR_CERT_FAIL 6ULL

#define BREP_OP_UNION 0ULL
#define BREP_OP_INTER 1ULL
#define BREP_OP_DIFF  2ULL

#define BREP_QSSI_SURF_PLANE    0u
#define BREP_QSSI_SURF_CYLINDER 1u
#define BREP_QSSI_SURF_CONE     2u
#define BREP_QSSI_SURF_SPHERE   3u
#define BREP_QSSI_SURF_TORUS    4u

#define BREP_QSSI_SURF_ACTIVE   1u
#define BREP_QSSI_SURF_INWARD   2u

#define BREP_QSSI_VERT_REGULAR    0u
#define BREP_QSSI_VERT_TANGENCY   1u
#define BREP_QSSI_VERT_SILHOUETTE 2u
#define BREP_QSSI_VERT_TRIPLE     3u
#define BREP_QSSI_VERT_FLAGS      3u

#define BREP_QSSI_BR_FLAGS        7u
#define BREP_QSSI_BR_TANGENT      15u

#define BREP_QSSI_SEC_ACTIVE      1u
#define BREP_QSSI_SEC_TANGENT     3u

#define BREP_QSSI_CELL_ACTIVE     1u

#define BREP_QSSI_FACE_ACTIVE     1u
#define BREP_QSSI_FACE_CANCEL     3u

#define BREP_QSSI_CERT_ACTIVE     1ULL

typedef struct {
    uint32_t surf_id;
    uint32_t kind;
    uint32_t solid_id;
    uint32_t flags;
    int64_t  ax;
    int64_t  ay;
    int64_t  az;
    int64_t  param1;
    int64_t  param2;
    uint64_t denom;
} BrepQssiSurf;

_Static_assert(sizeof(BrepQssiSurf) == 64, "BrepQssiSurf must be 64 bytes");
_Static_assert(offsetof(BrepQssiSurf, surf_id) == 0, "BrepQssiSurf.surf_id");
_Static_assert(offsetof(BrepQssiSurf, kind) == 4, "BrepQssiSurf.kind");
_Static_assert(offsetof(BrepQssiSurf, solid_id) == 8, "BrepQssiSurf.solid_id");
_Static_assert(offsetof(BrepQssiSurf, flags) == 12, "BrepQssiSurf.flags");
_Static_assert(offsetof(BrepQssiSurf, ax) == 16, "BrepQssiSurf.ax");
_Static_assert(offsetof(BrepQssiSurf, ay) == 24, "BrepQssiSurf.ay");
_Static_assert(offsetof(BrepQssiSurf, az) == 32, "BrepQssiSurf.az");
_Static_assert(offsetof(BrepQssiSurf, param1) == 40, "BrepQssiSurf.param1");
_Static_assert(offsetof(BrepQssiSurf, param2) == 48, "BrepQssiSurf.param2");
_Static_assert(offsetof(BrepQssiSurf, denom) == 56, "BrepQssiSurf.denom");

typedef struct {
    uint32_t vert_id;
    uint32_t expected_deg;
    uint32_t crit_kind;
    uint32_t flags;
    uint32_t surf_a;
    uint32_t surf_b;
    uint32_t alg_deg;
    uint32_t pad;
} BrepQssiVert;

_Static_assert(sizeof(BrepQssiVert) == 32, "BrepQssiVert must be 32 bytes");
_Static_assert(offsetof(BrepQssiVert, vert_id) == 0, "BrepQssiVert.vert_id");
_Static_assert(offsetof(BrepQssiVert, expected_deg) == 4, "BrepQssiVert.expected_deg");
_Static_assert(offsetof(BrepQssiVert, crit_kind) == 8, "BrepQssiVert.crit_kind");
_Static_assert(offsetof(BrepQssiVert, flags) == 12, "BrepQssiVert.flags");
_Static_assert(offsetof(BrepQssiVert, surf_a) == 16, "BrepQssiVert.surf_a");
_Static_assert(offsetof(BrepQssiVert, surf_b) == 20, "BrepQssiVert.surf_b");
_Static_assert(offsetof(BrepQssiVert, alg_deg) == 24, "BrepQssiVert.alg_deg");
_Static_assert(offsetof(BrepQssiVert, pad) == 28, "BrepQssiVert.pad");

typedef struct {
    uint32_t branch_id;
    uint32_t surf_a;
    uint32_t surf_b;
    uint32_t v0;
    uint32_t v1;
    uint32_t uv_curve_a;
    uint32_t uv_curve_b;
    uint32_t flags;
    int64_t  t_lo;
    int64_t  t_hi;
    uint64_t sector_first;
    uint64_t sector_deg;
} BrepQssiBranch;

_Static_assert(sizeof(BrepQssiBranch) == 64, "BrepQssiBranch must be 64 bytes");
_Static_assert(offsetof(BrepQssiBranch, branch_id) == 0, "BrepQssiBranch.branch_id");
_Static_assert(offsetof(BrepQssiBranch, surf_a) == 4, "BrepQssiBranch.surf_a");
_Static_assert(offsetof(BrepQssiBranch, surf_b) == 8, "BrepQssiBranch.surf_b");
_Static_assert(offsetof(BrepQssiBranch, v0) == 12, "BrepQssiBranch.v0");
_Static_assert(offsetof(BrepQssiBranch, v1) == 16, "BrepQssiBranch.v1");
_Static_assert(offsetof(BrepQssiBranch, uv_curve_a) == 20, "BrepQssiBranch.uv_curve_a");
_Static_assert(offsetof(BrepQssiBranch, uv_curve_b) == 24, "BrepQssiBranch.uv_curve_b");
_Static_assert(offsetof(BrepQssiBranch, flags) == 28, "BrepQssiBranch.flags");
_Static_assert(offsetof(BrepQssiBranch, t_lo) == 32, "BrepQssiBranch.t_lo");
_Static_assert(offsetof(BrepQssiBranch, t_hi) == 40, "BrepQssiBranch.t_hi");
_Static_assert(offsetof(BrepQssiBranch, sector_first) == 48, "BrepQssiBranch.sector_first");
_Static_assert(offsetof(BrepQssiBranch, sector_deg) == 56, "BrepQssiBranch.sector_deg");

typedef struct {
    uint32_t branch_id;
    uint32_t face_id;
    uint32_t cell_cw;
    uint32_t cell_ccw;
    uint32_t orient_bit;
    uint32_t flags;
    int64_t  tx;
    int64_t  ty;
    int64_t  kappa;
    uint64_t surf_id;
    uint64_t pad;
} BrepQssiSector;

_Static_assert(sizeof(BrepQssiSector) == 64, "BrepQssiSector must be 64 bytes");
_Static_assert(offsetof(BrepQssiSector, branch_id) == 0, "BrepQssiSector.branch_id");
_Static_assert(offsetof(BrepQssiSector, face_id) == 4, "BrepQssiSector.face_id");
_Static_assert(offsetof(BrepQssiSector, cell_cw) == 8, "BrepQssiSector.cell_cw");
_Static_assert(offsetof(BrepQssiSector, cell_ccw) == 12, "BrepQssiSector.cell_ccw");
_Static_assert(offsetof(BrepQssiSector, orient_bit) == 16, "BrepQssiSector.orient_bit");
_Static_assert(offsetof(BrepQssiSector, flags) == 20, "BrepQssiSector.flags");
_Static_assert(offsetof(BrepQssiSector, tx) == 24, "BrepQssiSector.tx");
_Static_assert(offsetof(BrepQssiSector, ty) == 32, "BrepQssiSector.ty");
_Static_assert(offsetof(BrepQssiSector, kappa) == 40, "BrepQssiSector.kappa");
_Static_assert(offsetof(BrepQssiSector, surf_id) == 48, "BrepQssiSector.surf_id");
_Static_assert(offsetof(BrepQssiSector, pad) == 56, "BrepQssiSector.pad");

typedef struct {
    uint32_t cell_id;
    uint32_t in_a;
    uint32_t in_b;
    uint32_t kept;
    uint32_t is_unbounded;
    uint32_t comp_id;
    uint32_t flags;
    uint32_t pad;
} BrepQssiCell;

_Static_assert(sizeof(BrepQssiCell) == 32, "BrepQssiCell must be 32 bytes");
_Static_assert(offsetof(BrepQssiCell, cell_id) == 0, "BrepQssiCell.cell_id");
_Static_assert(offsetof(BrepQssiCell, in_a) == 4, "BrepQssiCell.in_a");
_Static_assert(offsetof(BrepQssiCell, in_b) == 8, "BrepQssiCell.in_b");
_Static_assert(offsetof(BrepQssiCell, kept) == 12, "BrepQssiCell.kept");
_Static_assert(offsetof(BrepQssiCell, is_unbounded) == 16, "BrepQssiCell.is_unbounded");
_Static_assert(offsetof(BrepQssiCell, comp_id) == 20, "BrepQssiCell.comp_id");
_Static_assert(offsetof(BrepQssiCell, flags) == 24, "BrepQssiCell.flags");
_Static_assert(offsetof(BrepQssiCell, pad) == 28, "BrepQssiCell.pad");

typedef struct {
    uint32_t face_id;
    uint32_t surf_id;
    uint32_t cell_pos;
    uint32_t cell_neg;
    uint32_t on_boundary;
    uint32_t flip;
    uint32_t uv_loop_id;
    uint32_t flags;
} BrepQssiFace;

_Static_assert(sizeof(BrepQssiFace) == 32, "BrepQssiFace must be 32 bytes");
_Static_assert(offsetof(BrepQssiFace, face_id) == 0, "BrepQssiFace.face_id");
_Static_assert(offsetof(BrepQssiFace, surf_id) == 4, "BrepQssiFace.surf_id");
_Static_assert(offsetof(BrepQssiFace, cell_pos) == 8, "BrepQssiFace.cell_pos");
_Static_assert(offsetof(BrepQssiFace, cell_neg) == 12, "BrepQssiFace.cell_neg");
_Static_assert(offsetof(BrepQssiFace, on_boundary) == 16, "BrepQssiFace.on_boundary");
_Static_assert(offsetof(BrepQssiFace, flip) == 20, "BrepQssiFace.flip");
_Static_assert(offsetof(BrepQssiFace, uv_loop_id) == 24, "BrepQssiFace.uv_loop_id");
_Static_assert(offsetof(BrepQssiFace, flags) == 28, "BrepQssiFace.flags");

typedef struct {
    const BrepQssiSurf   *surfs;
    uint64_t              n_surfs;
    const BrepQssiVert   *verts;
    uint64_t              n_verts;
    const BrepQssiBranch *branches;
    uint64_t              n_branches;
    const BrepQssiSector *sectors;
    uint64_t              n_sectors;
    const BrepQssiCell   *cells;
    uint64_t              n_cells;
    const BrepQssiFace   *faces;
    uint64_t              n_faces;
    uint64_t              op;
    uint64_t              flags;
    uint64_t              pad0;
    uint64_t              pad1;
} BrepQssiCert;

_Static_assert(sizeof(BrepQssiCert) == 128, "BrepQssiCert must be 128 bytes");
_Static_assert(offsetof(BrepQssiCert, surfs) == 0, "BrepQssiCert.surfs");
_Static_assert(offsetof(BrepQssiCert, n_surfs) == 8, "BrepQssiCert.n_surfs");
_Static_assert(offsetof(BrepQssiCert, verts) == 16, "BrepQssiCert.verts");
_Static_assert(offsetof(BrepQssiCert, n_verts) == 24, "BrepQssiCert.n_verts");
_Static_assert(offsetof(BrepQssiCert, branches) == 32, "BrepQssiCert.branches");
_Static_assert(offsetof(BrepQssiCert, n_branches) == 40, "BrepQssiCert.n_branches");
_Static_assert(offsetof(BrepQssiCert, sectors) == 48, "BrepQssiCert.sectors");
_Static_assert(offsetof(BrepQssiCert, n_sectors) == 56, "BrepQssiCert.n_sectors");
_Static_assert(offsetof(BrepQssiCert, cells) == 64, "BrepQssiCert.cells");
_Static_assert(offsetof(BrepQssiCert, n_cells) == 72, "BrepQssiCert.n_cells");
_Static_assert(offsetof(BrepQssiCert, faces) == 80, "BrepQssiCert.faces");
_Static_assert(offsetof(BrepQssiCert, n_faces) == 88, "BrepQssiCert.n_faces");
_Static_assert(offsetof(BrepQssiCert, op) == 96, "BrepQssiCert.op");
_Static_assert(offsetof(BrepQssiCert, flags) == 104, "BrepQssiCert.flags");
_Static_assert(offsetof(BrepQssiCert, pad0) == 112, "BrepQssiCert.pad0");
_Static_assert(offsetof(BrepQssiCert, pad1) == 120, "BrepQssiCert.pad1");

extern uint64_t leanqbe_brep_qssi_sector_jet_lt(const BrepQssiSector *a,
                                                const BrepQssiSector *b);
extern uint64_t leanqbe_brep_qssi_check_surfaces(const BrepQssiSurf *surfs, uint64_t n_surfs);
extern uint64_t leanqbe_brep_qssi_check_vert_deg(const BrepQssiBranch *branches,
                                                 uint64_t n_branches,
                                                 uint64_t v_id, uint64_t expected_deg);
extern uint64_t leanqbe_brep_qssi_check_verts(const BrepQssiVert *verts, uint64_t n_verts,
                                              const BrepQssiBranch *branches, uint64_t n_branches,
                                              uint64_t n_surfs);
extern uint64_t leanqbe_brep_qssi_check_branches(const BrepQssiVert *verts, uint64_t n_verts,
                                                 const BrepQssiBranch *branches,
                                                 uint64_t n_branches,
                                                 uint64_t n_surfs, uint64_t n_sectors);
extern uint64_t leanqbe_brep_qssi_check_one_branch_sectors(const BrepQssiSector *sectors,
                                                           uint64_t sec_first, uint64_t sec_deg,
                                                           uint64_t branch_id,
                                                           uint64_t n_cells, uint64_t n_faces);
extern uint64_t leanqbe_brep_qssi_check_edge_sectors(const BrepQssiBranch *branches,
                                                     uint64_t n_branches,
                                                     const BrepQssiSector *sectors,
                                                     uint64_t n_sectors,
                                                     uint64_t n_cells, uint64_t n_faces);
extern uint64_t leanqbe_brep_qssi_check_cells(const BrepQssiCell *cells, uint64_t n_cells,
                                              uint64_t op);
extern uint64_t leanqbe_brep_qssi_check_cells_boundary(const BrepQssiCell *cells,
                                                       uint64_t n_cells,
                                                       const BrepQssiFace *faces,
                                                       uint64_t n_faces,
                                                       uint64_t n_surfs, uint64_t op);
extern uint64_t leanqbe_brep_qssi_check_branch_parity(const BrepQssiBranch *br,
                                                      const BrepQssiSector *sectors,
                                                      uint64_t n_sectors,
                                                      const BrepQssiFace *faces,
                                                      uint64_t n_faces);
extern uint64_t leanqbe_brep_qssi_check_sector_face_parity(const BrepQssiBranch *branches,
                                                           uint64_t n_branches,
                                                           const BrepQssiSector *sectors,
                                                           uint64_t n_sectors,
                                                           const BrepQssiFace *faces,
                                                           uint64_t n_faces);
extern uint64_t leanqbe_brep_qssi_check_all(const BrepQssiCert *cert);

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *name) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", name);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", name);
    }
}

static uint32_t bool_keep(uint64_t op, uint32_t ia, uint32_t ib) {
    if (op == BREP_OP_UNION) return (ia | ib) ? 1u : 0u;
    if (op == BREP_OP_INTER) return (ia & ib) ? 1u : 0u;
    return (ia && !ib) ? 1u : 0u;
}

static void populate_4cell_faces(uint64_t op, BrepQssiCell cells[4], BrepQssiFace faces[4]) {
    const uint32_t ia[4] = { 0u, 1u, 0u, 1u };
    const uint32_t ib[4] = { 0u, 0u, 1u, 1u };
    for (uint32_t c = 0u; c < 4u; c++) {
        cells[c].cell_id = c;
        cells[c].in_a = ia[c];
        cells[c].in_b = ib[c];
        cells[c].kept = bool_keep(op, ia[c], ib[c]);
        cells[c].is_unbounded = (c == 0u) ? 1u : 0u;
        cells[c].comp_id = 0u;
        cells[c].flags = BREP_QSSI_CELL_ACTIVE;
        cells[c].pad = 0u;
    }
    /* f0 (surf 0): pos=0, neg=1; f1 (surf 0): pos=2, neg=3;
     * f2 (surf 1): pos=0, neg=2; f3 (surf 1): pos=1, neg=3. */
    const uint32_t f_surf[4] = { 0u, 0u, 1u, 1u };
    const uint32_t f_pos[4]  = { 0u, 2u, 0u, 1u };
    const uint32_t f_neg[4]  = { 1u, 3u, 2u, 3u };
    for (uint32_t f = 0u; f < 4u; f++) {
        uint32_t kp = cells[f_pos[f]].kept;
        uint32_t kn = cells[f_neg[f]].kept;
        faces[f].face_id = f;
        faces[f].surf_id = f_surf[f];
        faces[f].cell_pos = f_pos[f];
        faces[f].cell_neg = f_neg[f];
        faces[f].uv_loop_id = 100u + f;
        if (kp == kn) {
            faces[f].on_boundary = 0u;
            faces[f].flip = 0u;
            faces[f].flags = (kp == 1u) ? BREP_QSSI_FACE_CANCEL : BREP_QSSI_FACE_ACTIVE;
        } else {
            faces[f].on_boundary = 1u;
            faces[f].flip = kp;
            faces[f].flags = BREP_QSSI_FACE_ACTIVE;
        }
    }
}

/* ============================================================================
 * 1. Exact Knife-Edge Radial + Curvature-Jet Sector Comparator
 * ============================================================================ */
static void test_sector_jet_lt(void) {
    printf("\n=== [1/6] brep_qssi_sector_jet_lt (CCW radial + curvature-jet order) ===\n");
    const BrepQssiSector ring[8] = {
        { 0, 0, 0, 1, 0, 1,  1,  0, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1,  1,  1, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1,  0,  1, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1, -1,  1, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1, -1,  0, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1, -1, -1, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1,  0, -1, 0, 0, 0 },
        { 0, 0, 0, 1, 0, 1,  1, -1, 0, 0, 0 },
    };
    int ok = 1;
    for (int i = 0; i < 8; i++) {
        if (leanqbe_brep_qssi_sector_jet_lt(&ring[i], &ring[i]) != 0ULL) ok = 0;
        for (int j = i + 1; j < 8; j++) {
            if (leanqbe_brep_qssi_sector_jet_lt(&ring[i], &ring[j]) != 1ULL) ok = 0;
            if (leanqbe_brep_qssi_sector_jet_lt(&ring[j], &ring[i]) != 0ULL) ok = 0;
        }
    }
    check(ok, "T1.1 8-direction CCW ring strict total order (irrefl + asymm + trans)");

    /* Collinear knife-edge / Viviani tangent rays resolved by signed curvature kappa */
    BrepQssiSector k1 = { 0, 0, 0, 1, 0, 3,  1048576,  524288, -12, 0, 0 };
    BrepQssiSector k2 = { 0, 1, 1, 2, 0, 3,   524288,  262144,   0, 1, 0 }; /* 0.5x scaled ray */
    BrepQssiSector k3 = { 0, 2, 2, 3, 0, 3,  1048576,  524288,   9, 0, 0 };
    check(leanqbe_brep_qssi_sector_jet_lt(&k1, &k2) == 1ULL &&
          leanqbe_brep_qssi_sector_jet_lt(&k2, &k3) == 1ULL &&
          leanqbe_brep_qssi_sector_jet_lt(&k1, &k3) == 1ULL &&
          leanqbe_brep_qssi_sector_jet_lt(&k3, &k1) == 0ULL,
          "T1.2 max-bound +-2^20 collinear knife-edge sectors resolved by kappa (-12 < 0 < +9)");
}

/* ============================================================================
 * 2. Steinmetz Cylinder-Cylinder (2 ellipses, 2 degree-4 critical points)
 * ============================================================================ */
static void test_steinmetz_cyl_cyl(void) {
    printf("\n=== [2/6] Steinmetz Cylinder-Cylinder (UNION / INTER / DIFF) ===\n");
    const BrepQssiSurf surfs[2] = {
        { 0, BREP_QSSI_SURF_CYLINDER, 0, BREP_QSSI_SURF_ACTIVE, 0, 0, 1, 100, 0, 100 },
        { 1, BREP_QSSI_SURF_CYLINDER, 1, BREP_QSSI_SURF_ACTIVE, 0, 1, 0, 100, 0, 100 },
    };
    /* Two crossing points (+1,0,0) and (-1,0,0), each of degree 4 */
    const BrepQssiVert verts[2] = {
        { 0, 4, BREP_QSSI_VERT_TANGENCY, BREP_QSSI_VERT_FLAGS, 0, 1, 2, 0 },
        { 1, 4, BREP_QSSI_VERT_TANGENCY, BREP_QSSI_VERT_FLAGS, 0, 1, 2, 0 },
    };
    /* Four monotone quarter-ellipse branches connecting v0 <-> v1 */
    const BrepQssiBranch branches[4] = {
        { 0, 0, 1, 0, 1, 11, 21, BREP_QSSI_BR_FLAGS, -100, 100,  0, 4 },
        { 1, 0, 1, 1, 0, 12, 22, BREP_QSSI_BR_FLAGS, -100, 100,  4, 4 },
        { 2, 0, 1, 0, 1, 13, 23, BREP_QSSI_BR_FLAGS, -100, 100,  8, 4 },
        { 3, 0, 1, 1, 0, 14, 24, BREP_QSSI_BR_FLAGS, -100, 100, 12, 4 },
    };
    BrepQssiSector sectors[16];
    for (uint32_t b = 0u; b < 4u; b++) {
        uint32_t base = 4u * b;
        /* Cyclic cell alternation: 1 -> 0 -> 2 -> 3 -> 1 */
        sectors[base + 0u] = (BrepQssiSector){ b, 0, 1, 0, 0, 1,  10,   0, 0, 0, 0 };
        sectors[base + 1u] = (BrepQssiSector){ b, 2, 0, 2, 1, 1,   0,  10, 0, 1, 0 };
        sectors[base + 2u] = (BrepQssiSector){ b, 1, 2, 3, 1, 1, -10,   0, 0, 0, 0 };
        sectors[base + 3u] = (BrepQssiSector){ b, 3, 3, 1, 0, 1,   0, -10, 0, 1, 0 };
    }

    const uint64_t ops[3] = { BREP_OP_UNION, BREP_OP_INTER, BREP_OP_DIFF };
    const char *names[3] = {
        "T2.1 Steinmetz Cylinder-Cylinder UNION (2 cancelled internal walls, 16 sectors)",
        "T2.2 Steinmetz Cylinder-Cylinder INTER (bicylinder, 4 deg-4 branches)",
        "T2.3 Steinmetz Cylinder-Cylinder DIFF (flipped cutout face f3, even parity)",
    };
    for (int k = 0; k < 3; k++) {
        BrepQssiCell cells[4];
        BrepQssiFace faces[4];
        populate_4cell_faces(ops[k], cells, faces);
        BrepQssiCert cert = {
            surfs, 2, verts, 2, branches, 4, sectors, 16, cells, 4, faces, 4,
            ops[k], BREP_QSSI_CERT_ACTIVE, 0, 0
        };
        check(leanqbe_brep_qssi_check_all(&cert) == BREP_OK, names[k]);
    }
    /* Exercise individual stage helpers directly */
    check(leanqbe_brep_qssi_check_vert_deg(branches, 4, 0, 4) == BREP_OK &&
          leanqbe_brep_qssi_check_verts(verts, 2, branches, 4, 2) == BREP_OK &&
          leanqbe_brep_qssi_check_one_branch_sectors(sectors, 0, 4, 0, 4, 4) == BREP_OK,
          "T2.4 direct Steinmetz helper checks (check_vert_deg, check_verts, one_branch_sectors)");
}

/* ============================================================================
 * 3. Viviani Cylinder-Sphere Figure-8 (deg-4 double point + knife-edge kappa!)
 * ============================================================================ */
static void test_viviani_cyl_sphere(void) {
    printf("\n=== [3/6] Viviani Cylinder-Sphere Figure-8 (tangency + knife-edge sectors) ===\n");
    const BrepQssiSurf surfs[2] = {
        { 0, BREP_QSSI_SURF_SPHERE,   0, BREP_QSSI_SURF_ACTIVE, 0, 0, 0, 200, 0, 100 },
        { 1, BREP_QSSI_SURF_CYLINDER, 1, BREP_QSSI_SURF_ACTIVE, 0, 0, 1, 100, 0, 100 },
    };
    /* Single degree-4 tangency vertex (2, 0, 0) where both figure-8 lobes meet! */
    const BrepQssiVert verts[1] = {
        { 0, 4, BREP_QSSI_VERT_TANGENCY, BREP_QSSI_VERT_FLAGS, 0, 1, 4, 0 },
    };
    /* Two closed figure-8 lobes (upper z >= 0, lower z <= 0), v0 == v1 == 0 */
    const BrepQssiBranch branches[2] = {
        { 0, 0, 1, 0, 0, 31, 41, BREP_QSSI_BR_TANGENT, 0, 314, 0, 4 },
        { 1, 0, 1, 0, 0, 32, 42, BREP_QSSI_BR_TANGENT, 0, 314, 4, 4 },
    };
    /* Knife-edge tangential sectors sharing exact rays (100, 0) and (-100, 0),
     * separated strictly by curvature-jet kappa (-20 < +10 and -10 < +20)! */
    const BrepQssiSector sectors[8] = {
        /* Branch 0 (upper lobe): cyclic 1 -> 0 -> 2 -> 3 -> 1 */
        { 0, 0, 1, 0, 0, BREP_QSSI_SEC_TANGENT,  100, 0, -20, 0, 0 },
        { 0, 2, 0, 2, 1, BREP_QSSI_SEC_TANGENT,  100, 0,  10, 1, 0 },
        { 0, 1, 2, 3, 1, BREP_QSSI_SEC_TANGENT, -100, 0, -10, 0, 0 },
        { 0, 3, 3, 1, 0, BREP_QSSI_SEC_TANGENT, -100, 0,  20, 1, 0 },
        /* Branch 1 (lower lobe): cyclic 1 -> 0 -> 2 -> 3 -> 1 */
        { 1, 0, 1, 0, 0, BREP_QSSI_SEC_TANGENT,  100, 0, -20, 0, 0 },
        { 1, 2, 0, 2, 1, BREP_QSSI_SEC_TANGENT,  100, 0,  10, 1, 0 },
        { 1, 1, 2, 3, 1, BREP_QSSI_SEC_TANGENT, -100, 0, -10, 0, 0 },
        { 1, 3, 3, 1, 0, BREP_QSSI_SEC_TANGENT, -100, 0,  20, 1, 0 },
    };
    const uint64_t ops[3] = { BREP_OP_UNION, BREP_OP_INTER, BREP_OP_DIFF };
    const char *names[3] = {
        "T3.1 Viviani Cylinder-Sphere UNION (deg-4 double point + tangent kappa sectors)",
        "T3.2 Viviani Cylinder-Sphere INTER (Viviani window, knife-edge sectors)",
        "T3.3 Viviani Cylinder-Sphere DIFF (sphere with Viviani cylindrical bore)",
    };
    for (int k = 0; k < 3; k++) {
        BrepQssiCell cells[4];
        BrepQssiFace faces[4];
        populate_4cell_faces(ops[k], cells, faces);
        BrepQssiCert cert = {
            surfs, 2, verts, 1, branches, 2, sectors, 8, cells, 4, faces, 4,
            ops[k], BREP_QSSI_CERT_ACTIVE, 0, 0
        };
        check(leanqbe_brep_qssi_check_all(&cert) == BREP_OK, names[k]);
        check(leanqbe_brep_qssi_check_branch_parity(&branches[0], sectors, 8, faces, 4) == BREP_OK,
              "T3.x Viviani branch 0 even boundary parity direct check");
    }
}

/* ============================================================================
 * 4. Oblique Cylinder-Cone (UNION / INTER / DIFF)
 * ============================================================================ */
static void test_oblique_cyl_cone(void) {
    printf("\n=== [4/6] Oblique Cylinder-Cone (UNION / INTER / DIFF) ===\n");
    const BrepQssiSurf surfs[2] = {
        { 0, BREP_QSSI_SURF_CYLINDER, 0, BREP_QSSI_SURF_ACTIVE, 0, 0, 1, 300,   0, 100 },
        { 1, BREP_QSSI_SURF_CONE,     1, BREP_QSSI_SURF_ACTIVE, 1, 0, 2,   1,   2, 100 },
    };
    const BrepQssiVert verts[2] = {
        { 0, 2, BREP_QSSI_VERT_SILHOUETTE, BREP_QSSI_VERT_FLAGS, 0, 1, 4, 0 },
        { 1, 2, BREP_QSSI_VERT_SILHOUETTE, BREP_QSSI_VERT_FLAGS, 0, 1, 4, 0 },
    };
    const BrepQssiBranch branches[2] = {
        { 0, 0, 1, 0, 1, 51, 61, BREP_QSSI_BR_FLAGS, -500, 500, 0, 4 },
        { 1, 0, 1, 1, 0, 52, 62, BREP_QSSI_BR_FLAGS, -500, 500, 4, 4 },
    };
    const BrepQssiSector sectors[8] = {
        { 0, 0, 1, 0, 0, 1,  30,  10, 0, 0, 0 },
        { 0, 2, 0, 2, 1, 1, -10,  30, 0, 1, 0 },
        { 0, 1, 2, 3, 1, 1, -30, -10, 0, 0, 0 },
        { 0, 3, 3, 1, 0, 1,  10, -30, 0, 1, 0 },
        { 1, 0, 1, 0, 0, 1,  30,  10, 0, 0, 0 },
        { 1, 2, 0, 2, 1, 1, -10,  30, 0, 1, 0 },
        { 1, 1, 2, 3, 1, 1, -30, -10, 0, 0, 0 },
        { 1, 3, 3, 1, 0, 1,  10, -30, 0, 1, 0 },
    };
    const uint64_t ops[3] = { BREP_OP_UNION, BREP_OP_INTER, BREP_OP_DIFF };
    const char *names[3] = {
        "T4.1 Oblique Cylinder-Cone UNION",
        "T4.2 Oblique Cylinder-Cone INTER",
        "T4.3 Oblique Cylinder-Cone DIFF",
    };
    for (int k = 0; k < 3; k++) {
        BrepQssiCell cells[4];
        BrepQssiFace faces[4];
        populate_4cell_faces(ops[k], cells, faces);
        BrepQssiCert cert = {
            surfs, 2, verts, 2, branches, 2, sectors, 8, cells, 4, faces, 4,
            ops[k], BREP_QSSI_CERT_ACTIVE, 0, 0
        };
        check(leanqbe_brep_qssi_check_all(&cert) == BREP_OK, names[k]);
    }
}

/* ============================================================================
 * 5. Sphere-Torus Genus-1 Cavity (DIFF, INTER, & UNION internal wall cancel)
 * ============================================================================ */
static void test_sphere_torus_genus1(void) {
    printf("\n=== [5/6] Sphere-Torus Genus-1 Cavity (DIFF / INTER / UNION) ===\n");
    const BrepQssiSurf surfs[2] = {
        { 0, BREP_QSSI_SURF_SPHERE, 0, BREP_QSSI_SURF_ACTIVE, 0, 0, 0, 500,   0, 100 },
        /* Non-spindle ring torus: R_major = 400/100 = 4 > r_minor = 100/100 = 1 > 0 */
        { 1, BREP_QSSI_SURF_TORUS,  1, BREP_QSSI_SURF_ACTIVE, 0, 0, 1, 400, 100, 100 },
    };
    const BrepQssiVert verts[2] = {
        { 0, 2, BREP_QSSI_VERT_REGULAR, BREP_QSSI_VERT_FLAGS, 0, 1, 4, 0 },
        { 1, 2, BREP_QSSI_VERT_REGULAR, BREP_QSSI_VERT_FLAGS, 0, 1, 4, 0 },
    };
    /* Two closed latitude SSI loops on the genus-1 torus */
    const BrepQssiBranch branches[2] = {
        { 0, 0, 1, 0, 0, 71, 81, BREP_QSSI_BR_FLAGS, 0, 628, 0, 4 },
        { 1, 0, 1, 1, 1, 72, 82, BREP_QSSI_BR_FLAGS, 0, 628, 4, 4 },
    };
    const BrepQssiSector sectors[8] = {
        { 0, 0, 1, 0, 0, 1,  4,  3, 0, 0, 0 },
        { 0, 2, 0, 2, 1, 1, -3,  4, 0, 1, 0 },
        { 0, 1, 2, 3, 1, 1, -4, -3, 0, 0, 0 },
        { 0, 3, 3, 1, 0, 1,  3, -4, 0, 1, 0 },
        { 1, 0, 1, 0, 0, 1,  4,  3, 0, 0, 0 },
        { 1, 2, 0, 2, 1, 1, -3,  4, 0, 1, 0 },
        { 1, 1, 2, 3, 1, 1, -4, -3, 0, 0, 0 },
        { 1, 3, 3, 1, 0, 1,  3, -4, 0, 1, 0 },
    };
    const uint64_t ops[3] = { BREP_OP_DIFF, BREP_OP_INTER, BREP_OP_UNION };
    const char *names[3] = {
        "T5.1 Sphere-Torus Genus-1 Cavity DIFF (toroidal groove carved out, flip=1 on f3)",
        "T5.2 Sphere-Torus Genus-1 INTER (annular lens inside torus)",
        "T5.3 Sphere-Torus Genus-1 UNION (internal kept-kept walls f1,f3 flux-cancelled)",
    };
    for (int k = 0; k < 3; k++) {
        BrepQssiCell cells[4];
        BrepQssiFace faces[4];
        populate_4cell_faces(ops[k], cells, faces);
        BrepQssiCert cert = {
            surfs, 2, verts, 2, branches, 2, sectors, 8, cells, 4, faces, 4,
            ops[k], BREP_QSSI_CERT_ACTIVE, 0, 0
        };
        check(leanqbe_brep_qssi_check_all(&cert) == BREP_OK, names[k]);
        check(leanqbe_brep_qssi_check_cells(cells, 4, ops[k]) == BREP_OK,
              "T5.x direct check_cells pass");
    }
}

/* ============================================================================
 * 6. 20 Adversarial Fail-Closed Counterexamples
 * ============================================================================ */
static void test_adversarial_fail_closed(void) {
    printf("\n=== [6/6] 20 Adversarial Fail-Closed Counterexamples ===\n");
    const BrepQssiSurf base_surfs[2] = {
        { 0, BREP_QSSI_SURF_SPHERE, 0, BREP_QSSI_SURF_ACTIVE, 0, 0, 0, 500,   0, 100 },
        { 1, BREP_QSSI_SURF_TORUS,  1, BREP_QSSI_SURF_ACTIVE, 0, 0, 1, 400, 100, 100 },
    };
    const BrepQssiVert base_verts[1] = {
        { 0, 4, BREP_QSSI_VERT_TANGENCY, BREP_QSSI_VERT_FLAGS, 0, 1, 4, 0 },
    };
    const BrepQssiBranch base_branches[2] = {
        { 0, 0, 1, 0, 0, 11, 21, BREP_QSSI_BR_TANGENT, 0, 100, 0, 4 },
        { 1, 0, 1, 0, 0, 12, 22, BREP_QSSI_BR_TANGENT, 0, 100, 4, 4 },
    };
    const BrepQssiSector base_sectors[8] = {
        { 0, 0, 1, 0, 0, 3,  100, 0, -20, 0, 0 },
        { 0, 2, 0, 2, 1, 3,  100, 0,  10, 1, 0 },
        { 0, 1, 2, 3, 1, 3, -100, 0, -10, 0, 0 },
        { 0, 3, 3, 1, 0, 3, -100, 0,  20, 1, 0 },
        { 1, 0, 1, 0, 0, 3,  100, 0, -20, 0, 0 },
        { 1, 2, 0, 2, 1, 3,  100, 0,  10, 1, 0 },
        { 1, 1, 2, 3, 1, 3, -100, 0, -10, 0, 0 },
        { 1, 3, 3, 1, 0, 3, -100, 0,  20, 1, 0 },
    };
    BrepQssiCell base_cells[4];
    BrepQssiFace base_faces[4];
    populate_4cell_faces(BREP_OP_UNION, base_cells, base_faces);

    /* Sanity check baseline passes */
    BrepQssiCert ok_cert = {
        base_surfs, 2, base_verts, 1, base_branches, 2, base_sectors, 8,
        base_cells, 4, base_faces, 4, BREP_OP_UNION, BREP_QSSI_CERT_ACTIVE, 0, 0
    };
    check(leanqbe_brep_qssi_check_all(&ok_cert) == BREP_OK, "E0 baseline valid cert passes");

    /* E1: Inverted curvature-jet sector order (kappa_0 >= kappa_1) */
    {
        BrepQssiSector s[8];
        memcpy(s, base_sectors, sizeof(s));
        s[0].kappa = 10; /* ties s[1].kappa == 10 */
        BrepQssiCert c = ok_cert; c.sectors = s;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E1 reject inverted/tied curvature-jet sector order");
    }
    /* E2: Broken cyclic 3-cell alternation */
    {
        BrepQssiSector s[8];
        memcpy(s, base_sectors, sizeof(s));
        s[1].cell_cw = 3; /* breaks s[0].cell_ccw (0) == s[1].cell_cw */
        BrepQssiCert c = ok_cert; c.sectors = s;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E2 reject broken adjacent cyclic 3-cell alternation");
    }
    /* E3: Broken wrap-around cyclic 3-cell alternation */
    {
        BrepQssiSector s[8];
        memcpy(s, base_sectors, sizeof(s));
        s[3].cell_ccw = 2; /* breaks s[3].cell_ccw == s[0].cell_cw (1) */
        BrepQssiCert c = ok_cert; c.sectors = s;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E3 reject broken wrap-around cyclic 3-cell alternation");
    }
    /* E4: Odd naked boundary edge (3 incident on_boundary=1 faces!) */
    {
        BrepQssiFace f[4];
        memcpy(f, base_faces, sizeof(f));
        f[1].on_boundary = 1u; /* now f0,f1,f2 are on_boundary=1 -> count=3 (odd!) */
        check(leanqbe_brep_qssi_check_sector_face_parity(
                  base_branches, 2, base_sectors, 8, f, 4) == BREP_ERR_CERT_FAIL,
              "E4 reject odd-degree naked boundary edge (bnd_cnt = 3)");
    }
    /* E5: Kept unbounded outer cell 0 */
    {
        BrepQssiCell cl[4];
        memcpy(cl, base_cells, sizeof(cl));
        cl[0].in_a = 1u; cl[0].kept = 1u;
        BrepQssiCert c = ok_cert; c.cells = cl;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E5 reject kept unbounded outer cell 0");
    }
    /* E6: Uncancelled internal kept-kept wall (on_boundary=1 or missing CANCEL flag) */
    {
        BrepQssiFace f1[4], f2[4];
        memcpy(f1, base_faces, sizeof(f1));
        memcpy(f2, base_faces, sizeof(f2));
        f1[1].on_boundary = 1u;
        f2[1].flags = BREP_QSSI_FACE_ACTIVE; /* missing CANCEL bit on kept-kept wall */
        BrepQssiCert c1 = ok_cert; c1.faces = f1;
        BrepQssiCert c2 = ok_cert; c2.faces = f2;
        check(leanqbe_brep_qssi_check_all(&c1) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_all(&c2) == BREP_ERR_CERT_FAIL,
              "E6 reject uncancelled kept-kept wall (on_boundary=1 or missing CANCEL flag)");
    }
    /* E7: Flipped boundary orientation error in DIFF (flip=0 when kept(pos)=1, kept(neg)=0) */
    {
        BrepQssiCell cl[4];
        BrepQssiFace f[4];
        populate_4cell_faces(BREP_OP_DIFF, cl, f);
        f[3].flip = 0u; /* must be 1u! */
        BrepQssiCert c = ok_cert; c.cells = cl; c.faces = f; c.op = BREP_OP_DIFF;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E7 reject inverted outward boundary orientation (flip=0 on 1->0 face)");
    }
    /* E8: Degenerate spindle torus (R_major <= r_minor) */
    {
        BrepQssiSurf su[2];
        memcpy(su, base_surfs, sizeof(su));
        su[1].param1 = 100; su[1].param2 = 100; /* R == r spindle! */
        BrepQssiCert c = ok_cert; c.surfs = su;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E8 reject degenerate spindle torus (R_major <= r_minor)");
    }
    /* E9: Self-intersecting branch (surf_a == surf_b) */
    {
        BrepQssiBranch br[2];
        memcpy(br, base_branches, sizeof(br));
        br[0].surf_b = 0u;
        BrepQssiCert c = ok_cert; c.branches = br;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E9 reject branch with surf_a == surf_b");
    }
    /* E10: Non-monotone branch parameter interval (t_lo >= t_hi) */
    {
        BrepQssiBranch br[2];
        memcpy(br, base_branches, sizeof(br));
        br[0].t_lo = 100; br[0].t_hi = 100;
        BrepQssiCert c = ok_cert; c.branches = br;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E10 reject non-monotone branch interval (t_lo >= t_hi)");
    }
    /* E11: Critical vertex degree mismatch */
    {
        BrepQssiVert vt[1];
        memcpy(vt, base_verts, sizeof(vt));
        vt[0].expected_deg = 2u; /* actual incidence is 4! */
        BrepQssiCert c = ok_cert; c.verts = vt;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E11 reject critical vertex expected_deg mismatch (2 != 4)");
    }
    /* E12: Cross-table sector.surf_id != face.surf_id */
    {
        BrepQssiSector s[8];
        memcpy(s, base_sectors, sizeof(s));
        s[0].surf_id = 1u; /* face 0 has surf_id == 0 */
        BrepQssiCert c = ok_cert; c.sectors = s;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E12 reject cross-table sector.surf_id != face.surf_id");
    }
    /* E13: Cross-table sector orient_bit mismatch with face (cell_pos, cell_neg) */
    {
        BrepQssiSector s[8];
        memcpy(s, base_sectors, sizeof(s));
        s[0].orient_bit = 1u; /* flips expected (pos, neg) */
        BrepQssiCert c = ok_cert; c.sectors = s;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL,
              "E13 reject cross-table sector orient_bit vs face cell_pos/cell_neg");
    }
    /* E14: Out-of-bounds indices (face_id, cell_pos, v0) */
    {
        BrepQssiSector s[8]; memcpy(s, base_sectors, sizeof(s)); s[0].face_id = 4u;
        BrepQssiFace f[4]; memcpy(f, base_faces, sizeof(f)); f[0].cell_pos = 4u;
        BrepQssiBranch br[2]; memcpy(br, base_branches, sizeof(br)); br[0].v0 = 1u;
        BrepQssiCert c1 = ok_cert; c1.sectors = s;
        BrepQssiCert c2 = ok_cert; c2.faces = f;
        BrepQssiCert c3 = ok_cert; c3.branches = br;
        check(leanqbe_brep_qssi_check_all(&c1) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_all(&c2) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_all(&c3) == BREP_ERR_CERT_FAIL,
              "E14 reject OOB indices (face_id, cell_pos, v0)");
    }
    /* E15: Degenerate counts (n = 0, n = 1, UINT64_MAX) */
    {
        check(leanqbe_brep_qssi_check_surfaces(base_surfs, 0ULL) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_surfaces(base_surfs, 1ULL) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_surfaces(base_surfs, UINT64_MAX) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_branches(base_verts, 0ULL, base_branches, 2ULL, 2ULL, 8ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_edge_sectors(base_branches, 2ULL, base_sectors, UINT64_MAX,
                                                   4ULL, 4ULL) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_cells_boundary(base_cells, 1ULL, base_faces, 4ULL, 2ULL, 0ULL)
                  == BREP_ERR_CERT_FAIL,
              "E15 reject degenerate counts (n=0, n=1, UINT64_MAX)");
    }
    /* E16: Extreme INT64_MIN coordinates (unsigned shift bound catches with zero UB!) */
    {
        BrepQssiSurf su[2]; memcpy(su, base_surfs, sizeof(su)); su[0].param1 = INT64_MIN;
        BrepQssiBranch br[2]; memcpy(br, base_branches, sizeof(br)); br[0].t_lo = INT64_MIN;
        BrepQssiSector sc[8]; memcpy(sc, base_sectors, sizeof(sc)); sc[0].tx = INT64_MIN;
        check(leanqbe_brep_qssi_check_surfaces(su, 2ULL) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_branches(base_verts, 1ULL, br, 2ULL, 2ULL, 8ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_edge_sectors(base_branches, 2ULL, sc, 8ULL, 4ULL, 4ULL)
                  == BREP_ERR_CERT_FAIL,
              "E16 reject INT64_MIN coordinates cleanly across surfaces/branches/sectors");
    }
    /* E17: Exact off-by-one coordinate bounds +-(2^20 + 1) across surfaces/branches/sectors */
    {
        const int64_t hi_oob = 1048577LL;
        const int64_t lo_oob = -1048577LL;
        BrepQssiSurf su1[2], su2[2];
        memcpy(su1, base_surfs, sizeof(su1)); su1[0].param1 = hi_oob;
        memcpy(su2, base_surfs, sizeof(su2)); su2[1].ax = lo_oob;
        BrepQssiBranch br1[2], br2[2];
        memcpy(br1, base_branches, sizeof(br1)); br1[0].t_hi = hi_oob;
        memcpy(br2, base_branches, sizeof(br2)); br2[0].t_lo = lo_oob;
        BrepQssiSector sc1[8], sc2[8], sc3[8];
        memcpy(sc1, base_sectors, sizeof(sc1)); sc1[0].tx = hi_oob;
        memcpy(sc2, base_sectors, sizeof(sc2)); sc2[0].ty = lo_oob;
        memcpy(sc3, base_sectors, sizeof(sc3)); sc3[0].kappa = hi_oob;
        check(leanqbe_brep_qssi_check_surfaces(su1, 2ULL) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_surfaces(su2, 2ULL) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_branches(base_verts, 1ULL, br1, 2ULL, 2ULL, 8ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_branches(base_verts, 1ULL, br2, 2ULL, 2ULL, 8ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_edge_sectors(base_branches, 2ULL, sc1, 8ULL, 4ULL, 4ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_edge_sectors(base_branches, 2ULL, sc2, 8ULL, 4ULL, 4ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_edge_sectors(base_branches, 2ULL, sc3, 8ULL, 4ULL, 4ULL)
                  == BREP_ERR_CERT_FAIL,
              "E17 reject exact off-by-one +-(2^20 + 1) coordinate bounds");
    }
    /* E18: u64 sector_first + sector_deg wraparound overflow attack */
    {
        BrepQssiBranch br_wrap = base_branches[0];
        br_wrap.sector_first = UINT64_MAX - 1ULL;
        br_wrap.sector_deg = 4ULL; /* wraps u64 to 2 < n_sectors! */
        check(leanqbe_brep_qssi_check_one_branch_sectors(
                  base_sectors, UINT64_MAX - 1ULL, 4ULL, 0ULL, 4ULL, 4ULL)
                  == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_branch_parity(&br_wrap, base_sectors, 8ULL, base_faces, 4ULL)
                  == BREP_ERR_CERT_FAIL,
              "E18 reject u64 sector_first + sector_deg wraparound overflow");
    }
    /* E19: Upper-32-bit smuggling in 64-bit sectors[].surf_id ((1ULL << 32) | face.surf_id) */
    {
        BrepQssiSector sc[8];
        memcpy(sc, base_sectors, sizeof(sc));
        sc[0].surf_id = (1ULL << 32) | (uint64_t)base_faces[0].surf_id;
        BrepQssiCert c = ok_cert; c.sectors = sc;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_sector_face_parity(
                  base_branches, 2ULL, sc, 8ULL, base_faces, 4ULL) == BREP_ERR_CERT_FAIL,
              "E19 reject upper-32-bit smuggling in sectors[].surf_id");
    }
    /* E20: Degenerate zero tangent vector (tx, ty) == (0, 0) */
    {
        BrepQssiSector sc[8];
        memcpy(sc, base_sectors, sizeof(sc));
        sc[0].tx = 0LL; sc[0].ty = 0LL;
        BrepQssiCert c = ok_cert; c.sectors = sc;
        check(leanqbe_brep_qssi_check_all(&c) == BREP_ERR_CERT_FAIL &&
              leanqbe_brep_qssi_check_one_branch_sectors(sc, 0ULL, 4ULL, 0ULL, 4ULL, 4ULL)
                  == BREP_ERR_CERT_FAIL,
              "E20 reject degenerate zero tangent vector (tx, ty) = (0, 0)");
    }
}

int main(void) {
    printf("======================================================================\n");
    printf(" LeanQbe Phase 5b Verified 3D Quadric/Torus SSI Silicon Test (12 fns)\n");
    printf("======================================================================\n");
    test_sector_jet_lt();
    test_steinmetz_cyl_cyl();
    test_viviani_cyl_sphere();
    test_oblique_cyl_cone();
    test_sphere_torus_genus1();
    test_adversarial_fail_closed();
    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
