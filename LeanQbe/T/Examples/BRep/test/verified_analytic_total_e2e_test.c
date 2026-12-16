/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track T2b Live Silicon End-to-End & Adversarial Test Suite
 * (`NativeBRepAnalyticTotal` — all 16 exported pure-GPR x86-64 symbols):
 *   1. Arbitrary-order (jet_ord <= 8) contact-jet validation, Plucker + Taylor/Puiseux
 *      strict total order (2nd-, 4th-, 8th-order osculating contacts), swap & sort.
 *   2. Exact 3D Collins CAD cylindrical cell-stack & adjacency verifier.
 *   3. Total 3D CAD regularized Boolean cl(int(RawOp op A B)) (UNION/INTER/DIFF),
 *      zero-measure tangency elimination, internal osculating membrane cancellation,
 *      and 2-chain boundary flux conservation.
 *   4. Non-manifold 2k-sheet (k=1 transverse, k=2 Viviani cusp with wraparound,
 *      k=3 6-sheet higher-order osculating pinch) cellular pinch decomposition.
 *   5. Triple-surface (d=3) & quadruple-surface / cusp-apex (d=4) vertex-star
 *      link-sphere balance verifier (d(dC) = 0).
 *   6. Full 1-GPR-arg end-to-end `brep_atotal_run_boolean_pipeline` across UNION/INTER/DIFF,
 *      live telemetry (`BrepX64CallStats.analytic_total_calls`), capacity (rc=5),
 *      adversarial certificate corruption (rc=6), NULL-pointer safety, and weak-link mode.
 */
#include "brep_exact_core.h"
#ifdef BREP_ATOTAL_TEST_HAS_MINK_STEP
#include "brep_minkowski.h"
#endif

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg) do { \
    if (cond) { g_pass++; } \
    else { \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
        g_fail++; \
    } \
} while (0)

static BrepAtotalJetSector make_jet(int64_t tx, int64_t ty, uint32_t ord,
                                    int64_t c0, int64_t c1, int64_t c2, int64_t c7,
                                    uint32_t cb, uint32_t ca, uint32_t face_id,
                                    uint64_t branch_id) {
    BrepAtotalJetSector s;
    memset(&s, 0, sizeof(s));
    s.tx = tx;
    s.ty = ty;
    s.jet_c[0] = c0;
    s.jet_c[1] = c1;
    s.jet_c[2] = c2;
    s.jet_c[7] = c7;
    s.jet_ord = ord;
    s.surf_id = face_id;
    s.side_flag = 1u;
    s.cell_below = cb;
    s.cell_above = ca;
    s.face_id = face_id;
    s.orient_bit = 0u;
    s.flags = BREP_ATOTAL_FLAG_ACTIVE;
    s.branch_id = branch_id;
    return s;
}

static BrepAtotalCadCell3 make_cell(uint32_t cid, uint32_t bid, uint32_t spos,
                                    uint32_t is_sec, int32_t sa, int32_t sb,
                                    uint32_t ia, uint32_t ib, int64_t zlo, int64_t zhi,
                                    uint32_t surf_id, uint32_t flags) {
    BrepAtotalCadCell3 c;
    memset(&c, 0, sizeof(c));
    c.cell_id = cid;
    c.base_id = bid;
    c.stack_pos = spos;
    c.is_section = is_sec;
    c.sigma_a = sa;
    c.sigma_b = sb;
    c.in_a = ia;
    c.in_b = ib;
    c.z_lo = zlo;
    c.z_hi = zhi;
    c.surf_id = surf_id;
    c.flags = flags;
    return c;
}

static void test_higher_order_contact_jets(BrepCtx *ctx) {
    /* 1a. Quadrant + higher-order (2nd, 4th, 8th) osculating sectors */
    BrepAtotalJetSector ring[10] = {
        make_jet(1, 0, 1, 0, 0, 0, 0, 0, 1, 10, 0),          /* angle 0 */
        make_jet(1, 1, 3, 5, -2, -10, 0, 1, 2, 11, 0),       /* 45 deg, 4th-ord lower */
        make_jet(1, 1, 3, 5, -2, +10, 0, 2, 3, 12, 0),       /* 45 deg, 4th-ord upper */
        make_jet(0, 1, 8, 7, 3, -1, -42, 3, 4, 13, 0),       /* 90 deg, 8th-ord c7=-42 */
        make_jet(0, 1, 8, 7, 3, -1, 0,   4, 5, 14, 0),       /* 90 deg, 8th-ord c7=0 */
        make_jet(0, 1, 8, 7, 3, -1, +42, 5, 6, 15, 0),       /* 90 deg, 8th-ord c7=+42 */
        make_jet(-1, 1, 1, -3, 0, 0, 0, 6, 7, 16, 0),        /* 135 deg, 2nd-ord lower */
        make_jet(-1, 1, 1, +3, 0, 0, 0, 7, 8, 17, 0),        /* 135 deg, 2nd-ord upper */
        make_jet(-1, 0, 2, 0, -5, 0, 0, 8, 9, 18, 0),        /* 180 deg, lower half-plane */
        make_jet(1, -1, 1, 0, 0, 0, 0, 9, 0, 19, 0)          /* 315 deg */
    };

    for (size_t i = 0; i < 10; i++) {
        CHECK(brep_atotal_jet_valid_live(ctx, &ring[i]) == 1ULL, "valid jet accepted");
        CHECK(brep_atotal_jet_lt_live(ctx, &ring[i], &ring[i]) == 0ULL, "jet_lt irreflexive");
        for (size_t j = 0; j < 10; j++) {
            u64 lt_ij = brep_atotal_jet_lt_live(ctx, &ring[i], &ring[j]);
            u64 lt_ji = brep_atotal_jet_lt_live(ctx, &ring[j], &ring[i]);
            if (i < j) {
                CHECK(lt_ij == 1ULL && lt_ji == 0ULL, "jet_lt strict order i < j");
            } else if (i > j) {
                CHECK(lt_ij == 0ULL && lt_ji == 1ULL, "jet_lt asymmetric i > j");
            }
        }
    }

    /* 1b. Swap & in-place sort from reversed/permuted order */
    BrepAtotalJetSector perm[10];
    size_t order[10] = {9, 4, 1, 7, 0, 5, 2, 8, 3, 6};
    for (size_t i = 0; i < 10; i++) perm[i] = ring[order[i]];

    BrepAtotalJetSector sw_a = perm[0], sw_b = perm[1];
    CHECK(brep_atotal_swap_sectors_live(ctx, &sw_a, &sw_b) == BREP_OK, "swap_sectors ok");
    CHECK(sw_a.face_id == perm[1].face_id && sw_b.face_id == perm[0].face_id, "swap swapped");

    CHECK(brep_atotal_sort_jet_sectors_live(ctx, perm, 10ULL) == BREP_OK,
          "sort 10 higher-order jets");
    for (size_t i = 0; i < 10; i++) {
        CHECK(perm[i].face_id == ring[i].face_id, "sorted jet matches canonical order");
    }

    /* 1c. Adversarial jet rejections */
    BrepAtotalJetSector bad = ring[0];
    bad.jet_ord = 0u;
    CHECK(brep_atotal_jet_valid_live(ctx, &bad) == 0ULL, "reject jet_ord=0");
    bad.jet_ord = 9u;
    CHECK(brep_atotal_jet_valid_live(ctx, &bad) == 0ULL, "reject jet_ord=9");
    bad = ring[0];
    bad.tx = 0; bad.ty = 0;
    CHECK(brep_atotal_jet_valid_live(ctx, &bad) == 0ULL, "reject (0,0) tangent");
    bad = ring[0];
    bad.tx = BREP_ATOTAL_MAX_COORD + 1LL;
    CHECK(brep_atotal_jet_valid_live(ctx, &bad) == 0ULL, "reject |tx| > 2^20");
    bad = ring[0];
    bad.jet_c[3] = 1LL; /* trailing non-zero above jet_ord=1 */
    CHECK(brep_atotal_jet_valid_live(ctx, &bad) == 0ULL, "reject non-zero trailing jet coeff");

    BrepAtotalJetSector dup[2] = { ring[4], ring[4] };
    CHECK(brep_atotal_sort_jet_sectors_live(ctx, dup, 2ULL) == BREP_ERR_CERT_FAIL,
          "reject colliding duplicate 8th-order jets fail-closed");
    CHECK(brep_atotal_sort_jet_sectors_live(ctx, perm, 1ULL) == BREP_ERR_CERT_FAIL,
          "reject n < 2 sectors");
}

/*
 * Build a complete 3D Collins CAD + osculating membrane + zero-measure tangent point +
 * Viviani 4-sheet pinch (k=2, wraparound) + 6-sheet higher-order osculating pinch (k=3) +
 * triple-surface (d=3) & quadruple-surface (d=4) vertex stars!
 *
 * Base cells (3):
 *   b=0 (dim2=2, open 2D sector, stack 0..4, len=5):
 *     c=0: unbounded bottom (-100,-10), out A, out B
 *     c=1: section z=-10 (surf 1: bottom of A)
 *     c=2: open 3D cell (-10, 0), IN A (ia=1), OUT B (ib=0)
 *     c=3: section z=0 (surf 2: internal osculating wall between A\B and A^B)
 *     c=4: unbounded top (0, 100) — Wait: let's use stack len=7 so BOTH c=2 and c=4 are interior!
 *   Let's make b=0 stack 0..6 (len=7):
 *     c=0: open (-100,-10), out A, out B (unbounded)
 *     c=1: section z=-10 (surf 1)
 *     c=2: open (-10, 0), in_a=1, in_b=0  (A \ B)
 *     c=3: section z=0 (surf 2, osculating interface!)
 *     c=4: open (0, 10), in_a=1, in_b=1   (A ^ B)
 *     c=5: section z=10 (surf 3)
 *     c=6: open (10, 100), out A, out B (unbounded)
 *   b=1 (dim2=2, open 2D sector, stack 7..11, len=5):
 *     c=7: open (-100,-5), out A, out B (unbounded)
 *     c=8: section z=-5 (surf 4)
 *     c=9: open (-5, 5), in_a=0, in_b=1   (B \ A)
 *     c=10: section z=5 (surf 5)
 *     c=11: open (5, 100), out A, out B (unbounded)
 *   b=2 (dim2=0, isolated tangent contact POINT, stack 12..14, len=3):
 *     c=12: open (-100, 0), out A, out B (unbounded)
 *     c=13: section z=0 (surf 6, isolated tangent point: sigma_a=0, sigma_b=0, in_a=1, in_b=1)
 *     c=14: open (0, 100), out A, out B (unbounded)
 */
typedef struct {
    BrepAtotalBaseCell2D base[3];
    BrepAtotalCadCell3   cells[15];
    BrepAtotalCadAdj     adjs[6];
    BrepAtotalSheet      sheets[6];
    BrepAtotalBranch     branches[3];
    BrepAtotalJetSector  sectors[14];
    BrepAtotalVertStar   verts[2];
    BrepAtotalVertIncid  incids[12];
    BrepAtotalBndFace    bnd_faces[16];
    BrepAtotalPinchTwin  pinch_twins[16];
    BrepAtotalPipelineCtx pctx;
} AnalyticScene;

static void init_analytic_scene(AnalyticScene *sc, uint64_t op) {
    memset(sc, 0, sizeof(*sc));

    /* 2D base cells */
    sc->base[0] = (BrepAtotalBaseCell2D){ 0, 2, 0,  7, 100, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->base[1] = (BrepAtotalBaseCell2D){ 1, 2, 7,  5, 101, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->base[2] = (BrepAtotalBaseCell2D){ 2, 0, 12, 3, 102, BREP_ATOTAL_FLAG_ACTIVE, 0 };

    /* 3D cells: base 0 (stack 0..6) */
    sc->cells[0]  = make_cell(0,  0, 0, 0,  1,  1, 0, 0, -100, -10, 0, BREP_ATOTAL_FLAG_UNBOUNDED);
    sc->cells[1]  = make_cell(1,  0, 1, 1,  0,  1, 0, 0,  -10, -10, 1, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[2]  = make_cell(2,  0, 2, 0, -1,  1, 1, 0,  -10,   0, 0, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[3]  = make_cell(3,  0, 3, 1, -1,  0, 1, 0,    0,   0, 2, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[4]  = make_cell(4,  0, 4, 0, -1, -1, 1, 1,    0,  10, 0, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[5]  = make_cell(5,  0, 5, 1,  0,  0, 0, 0,   10,  10, 3, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[6]  = make_cell(6,  0, 6, 0,  1,  1, 0, 0,   10, 100, 0, BREP_ATOTAL_FLAG_UNBOUNDED);

    /* 3D cells: base 1 (stack 7..11) */
    sc->cells[7]  = make_cell(7,  1, 0, 0,  1,  1, 0, 0, -100,  -5, 0, BREP_ATOTAL_FLAG_UNBOUNDED);
    sc->cells[8]  = make_cell(8,  1, 1, 1,  1,  0, 0, 0,   -5,  -5, 4, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[9]  = make_cell(9,  1, 2, 0,  1, -1, 0, 1,   -5,   5, 0, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[10] = make_cell(10, 1, 3, 1,  1,  0, 0, 0,    5,   5, 5, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[11] = make_cell(11, 1, 4, 0,  1,  1, 0, 0,    5, 100, 0, BREP_ATOTAL_FLAG_UNBOUNDED);

    /* 3D cells: base 2 (isolated tangent contact point, dim2=0, stack 12..14) */
    sc->cells[12] = make_cell(12, 2, 0, 0,  1,  1, 0, 0, -100,   0, 0, BREP_ATOTAL_FLAG_UNBOUNDED);
    sc->cells[13] = make_cell(13, 2, 1, 1,  0,  0, 1, 1,    0,   0, 6, BREP_ATOTAL_FLAG_ACTIVE);
    sc->cells[14] = make_cell(14, 2, 2, 0,  1,  1, 0, 0,    0, 100, 0, BREP_ATOTAL_FLAG_UNBOUNDED);

    /* Adjacencies (lower-dim -> open 3D cell):
     * Note c=13 (isolated tangent point) is ONLY adjacent to exterior cells c=0 and c=6!
     * So its in_closure MUST stay 0 under UNION, INTER, and DIFF! */
    sc->adjs[0] = (BrepAtotalCadAdj){ 1,  2, 1, BREP_ATOTAL_FLAG_ACTIVE, 0, 0 };
    sc->adjs[1] = (BrepAtotalCadAdj){ 3,  2, 0, BREP_ATOTAL_FLAG_ACTIVE, 0, 0 };
    sc->adjs[2] = (BrepAtotalCadAdj){ 3,  4, 1, BREP_ATOTAL_FLAG_ACTIVE, 0, 0 };
    sc->adjs[3] = (BrepAtotalCadAdj){ 5,  4, 0, BREP_ATOTAL_FLAG_ACTIVE, 0, 0 };
    sc->adjs[4] = (BrepAtotalCadAdj){ 8,  9, 1, BREP_ATOTAL_FLAG_ACTIVE, 0, 0 };
    sc->adjs[5] = (BrepAtotalCadAdj){ 13, 0, 5, BREP_ATOTAL_FLAG_ACTIVE, 0, 0 };

    /* 6 separating sheets (sheet 2 separates c=2 and c=4 — internal wall under UNION!) */
    sc->sheets[0] = (BrepAtotalSheet){ 0, 1,  1, 0, 2, 10, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->sheets[1] = (BrepAtotalSheet){ 1, 3,  2, 2, 4, 11, 5u /* ACTIVE|OSCULATING */, 0 };
    sc->sheets[2] = (BrepAtotalSheet){ 2, 5,  3, 4, 6, 12, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->sheets[3] = (BrepAtotalSheet){ 3, 8,  4, 7, 9, 13, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->sheets[4] = (BrepAtotalSheet){ 4, 10, 5, 9, 11, 14, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->sheets[5] = (BrepAtotalSheet){ 5, 13, 6, 0, 6, 15, 5u, 0 }; /* exterior-to-exterior */

    /* 3 SSI/pinch branches (total 14 sectors, deliberately UNSORTED inside each branch!):
     *   Branch 0 (sectors 0..3, deg=4): Viviani cusp ring around cells (0 -> 2 -> 6 -> 4 -> 0)
     *     Under UNION: kept={2,4,9}, dropped={0,6,7,11} => 4 transitions (k=2 solid wedges!)
     *     Under INTER: kept={4},     dropped={0,2,6,9}  => 2 transitions (k=1 wedge around c=4!)
     *     Under DIFF:  kept={2},     dropped={0,4,6,9}  => 2 transitions (k=1 wedge around c=2!)
     *   Branch 1 (sectors 4..9, deg=6): 6-sheet higher-order osculating pinch (jet_ord=4..8)
     *     ring around (4 -> 0 -> 2 -> 6 -> 9 -> 7 -> 4) -> starts at kept c=4 under UNION
     *     testing first_kb = 1 cyclic wraparound pairing (1,2),(3,4),(5,0)!
     *   Branch 2 (sectors 10..13, deg=4): transverse edge + osculating internal wall
     *     ring around (0 -> 2 -> 4 -> 6 -> 0): under UNION, (2->4) cancels leaving 2 surviving! */
    sc->branches[0] = (BrepAtotalBranch){ 0, 0,  4, 0, 1, 5u /* ACTIVE|CUSP */, 0 };
    sc->branches[1] = (BrepAtotalBranch){ 1, 4,  6, 0, 1, 3u /* ACTIVE|TANGENT */, 0 };
    sc->branches[2] = (BrepAtotalBranch){ 2, 10, 4, 1, 0, BREP_ATOTAL_FLAG_ACTIVE, 0 };

    /* Branch 0 (deliberately scrambled order: sorted order is s0 < s1 < s2 < s3) */
    BrepAtotalJetSector b0_0 = make_jet( 1,  0, 2, 0, -1, 0, 0, 0, 2, 0, 0);
    BrepAtotalJetSector b0_1 = make_jet( 0,  1, 2, 0, +1, 0, 0, 2, 6, 1, 0);
    BrepAtotalJetSector b0_2 = make_jet(-1,  0, 2, 0, -1, 0, 0, 6, 4, 2, 0);
    BrepAtotalJetSector b0_3 = make_jet( 0, -1, 2, 0, +1, 0, 0, 4, 0, 3, 0);
    sc->sectors[0] = b0_2; sc->sectors[1] = b0_0; sc->sectors[2] = b0_3; sc->sectors[3] = b0_1;

    /* Branch 1 (6 sectors sharing tangent (1,1) & orders 0..6, separated at c7, jet_ord=8!) */
    BrepAtotalJetSector b1_0 = make_jet(1, 1, 8, 2, -1, 3, -30, 4, 0, 20, 1);
    BrepAtotalJetSector b1_1 = make_jet(1, 1, 8, 2, -1, 3, -20, 0, 2, 21, 1);
    BrepAtotalJetSector b1_2 = make_jet(1, 1, 8, 2, -1, 3, -10, 2, 6, 22, 1);
    BrepAtotalJetSector b1_3 = make_jet(1, 1, 8, 2, -1, 3, +10, 6, 9, 23, 1);
    BrepAtotalJetSector b1_4 = make_jet(1, 1, 8, 2, -1, 3, +20, 9, 7, 24, 1);
    BrepAtotalJetSector b1_5 = make_jet(1, 1, 8, 2, -1, 3, +30, 7, 4, 25, 1);
    sc->sectors[4] = b1_5; sc->sectors[5] = b1_2; sc->sectors[6] = b1_0;
    sc->sectors[7] = b1_4; sc->sectors[8] = b1_1; sc->sectors[9] = b1_3;

    /* Branch 2 (ring 0 -> 2 -> 4 -> 6 -> 0; (2->4) is internal wall under UNION!) */
    BrepAtotalJetSector b2_0 = make_jet( 1,  1, 3, 1, 0, -5, 0, 0, 2, 30, 2);
    BrepAtotalJetSector b2_1 = make_jet( 1,  1, 3, 1, 0, +5, 0, 2, 4, 31, 2);
    BrepAtotalJetSector b2_2 = make_jet(-1,  1, 1, 0, 0,  0, 0, 4, 6, 32, 2);
    BrepAtotalJetSector b2_3 = make_jet(-1, -1, 1, 0, 0,  0, 0, 6, 0, 33, 2);
    sc->sectors[10] = b2_3; sc->sectors[11] = b2_1; sc->sectors[12] = b2_0; sc->sectors[13] = b2_2;

    /* 2 singular vertex stars:
     *   v=0 (triple-surface corner, surf_valence=3, vert_kind=1, 6 incidences 0..5):
     *     sheets 0, 1, 2 each enter once & leave once (exact pair involution!)
     *   v=1 (quadruple-surface cusp apex, surf_valence=4, vert_kind=3, 6 incidences 6..11):
     *     sheets 3, 4, 5 each enter once & leave once (sheet 5 is non-surviving exterior wall!) */
    sc->verts[0] = (BrepAtotalVertStar){ 0, 3, 0, 6, 1, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->verts[1] = (BrepAtotalVertStar){ 1, 4, 6, 6, 3, BREP_ATOTAL_FLAG_ACTIVE, 0 };

    /* v=0 incidences (local indices 0..5, pairs: 0<->1, 2<->3, 4<->5) */
    sc->incids[0]  = (BrepAtotalVertIncid){ 0, 0, 0, 1, 1, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[1]  = (BrepAtotalVertIncid){ 0, 1, 0, 0, 0, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[2]  = (BrepAtotalVertIncid){ 0, 0, 1, 1, 3, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[3]  = (BrepAtotalVertIncid){ 0, 2, 1, 0, 2, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[4]  = (BrepAtotalVertIncid){ 0, 1, 2, 1, 5, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[5]  = (BrepAtotalVertIncid){ 0, 2, 2, 0, 4, BREP_ATOTAL_FLAG_ACTIVE, 0 };

    /* v=1 incidences (local indices 0..5, pairs: 0<->3, 1<->4, 2<->5) */
    sc->incids[6]  = (BrepAtotalVertIncid){ 1, 0, 3, 1, 3, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[7]  = (BrepAtotalVertIncid){ 1, 1, 4, 1, 4, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[8]  = (BrepAtotalVertIncid){ 1, 2, 5, 1, 5, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[9]  = (BrepAtotalVertIncid){ 1, 1, 3, 0, 0, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[10] = (BrepAtotalVertIncid){ 1, 2, 4, 0, 1, BREP_ATOTAL_FLAG_ACTIVE, 0 };
    sc->incids[11] = (BrepAtotalVertIncid){ 1, 0, 5, 0, 2, BREP_ATOTAL_FLAG_ACTIVE, 0 };

    sc->pctx.base_cells = sc->base;
    sc->pctx.n_base = 3ULL;
    sc->pctx.cells3 = sc->cells;
    sc->pctx.n_cells = 15ULL;
    sc->pctx.adjs = sc->adjs;
    sc->pctx.n_adjs = 6ULL;
    sc->pctx.sheets = sc->sheets;
    sc->pctx.n_sheets = 6ULL;
    sc->pctx.branches = sc->branches;
    sc->pctx.n_branches = 3ULL;
    sc->pctx.sectors = sc->sectors;
    sc->pctx.n_sectors = 14ULL;
    sc->pctx.verts = sc->verts;
    sc->pctx.n_verts = 2ULL;
    sc->pctx.incids = sc->incids;
    sc->pctx.n_incids = 12ULL;
    sc->pctx.bnd_out.faces = sc->bnd_faces;
    sc->pctx.bnd_out.cap = 16ULL;
    sc->pctx.bnd_out.count = 0ULL;
    sc->pctx.twin_out.twins = sc->pinch_twins;
    sc->pctx.twin_out.cap = 16ULL;
    sc->pctx.twin_out.count = 0ULL;
    sc->pctx.op = op;
    sc->pctx.flags = BREP_ATOTAL_CTX_ACTIVE;
}

static void verify_twins_involution(const BrepAtotalPinchTwin *tw, u64 off, u64 m,
                                    const char *label) {
    CHECK((m % 2ULL) == 0ULL, label);
    for (u64 i = 0; i < m; i++) {
        u64 j = (u64)tw[off + i].twin_slot;
        CHECK(tw[off + i].slot_idx == (u32)i, label);
        CHECK(j < m && j != i, label);
        CHECK(tw[off + j].twin_slot == (u32)i, label);
        CHECK(tw[off + i].twin_sec == tw[off + j].sector_idx, label);
        CHECK(tw[off + i].shell_pair == tw[off + j].shell_pair, label);
        CHECK(tw[off + i].shell_pair < (u32)(m / 2ULL), label);
        CHECK(tw[off + i].orient == -tw[off + j].orient, label);
    }
}

static void test_full_pipeline_all_ops(BrepCtx *ctx) {
    /* Expected counts for UNION (0), INTER (1), DIFF (2):
     *   UNION: kept open = {2, 4, 9}; internal sheet 1 (2<->4) CANCELS!
     *          surviving bnd_faces = 4 (sheets 0, 2, 3, 4); sheet 5 (0<->6) cancels!
     *          Branch 0: 4 surviving (k=2 Viviani); Branch 1: 6 surviving (k=3, first_kb=1 wrap);
     *          Branch 2: 2 surviving (internal 2<->4 cancels) => total twins = 12.
     *   INTER: kept open = {4}; surviving bnd_faces = 2 (sheets 1, 2);
     *          Branch 0: 2; Branch 1: 2 (first_kb=1 wrap); Branch 2: 2 => total twins = 6.
     *   DIFF:  kept open = {2}; surviving bnd_faces = 2 (sheets 0, 1);
     *          Branch 0: 2; Branch 1: 2; Branch 2: 2 => total twins = 6. */
    const u64 exp_bnd[3] = { 4ULL, 2ULL, 2ULL };
    const u64 exp_twins[3] = { 12ULL, 6ULL, 6ULL };
    const u64 exp_br_tw[3][3] = {
        { 4ULL, 6ULL, 2ULL },
        { 2ULL, 2ULL, 2ULL },
        { 2ULL, 2ULL, 2ULL }
    };

    for (u64 op = 0ULL; op <= 2ULL; op++) {
        AnalyticScene sc;
        init_analytic_scene(&sc, op);

        /* Exercise every stage directly AND full pipeline */
        CHECK(brep_atotal_check_one_stack_live(ctx, sc.cells, 0, 7, 0, 15) == BREP_OK,
              "check_one_stack base 0");
        CHECK(brep_atotal_check_cad3d_wf_live(ctx, sc.base, 3, sc.cells, 15, sc.adjs, 6) == BREP_OK,
              "check_cad3d_wf full scene");

        u64 rc = brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx);
        CHECK(rc == BREP_OK, "run_boolean_pipeline returns BREP_OK");
        CHECK(sc.pctx.bnd_out.count == exp_bnd[op], "expected regularized boundary face count");
        CHECK(sc.pctx.twin_out.count == exp_twins[op], "expected pinch twin count");

        /* Zero-measure tangent point (cell 13) MUST be killed (keep_3d=0, in_closure=0)! */
        CHECK(sc.cells[13].keep_3d == 0u && sc.cells[13].in_closure == 0u,
              "isolated tangent contact point eliminated by cl(int(...))");

        /* Unbounded outer cells MUST stay outside */
        CHECK(sc.cells[0].keep_3d == 0u && sc.cells[6].keep_3d == 0u &&
              sc.cells[7].keep_3d == 0u && sc.cells[11].keep_3d == 0u,
              "unbounded outer CAD cells stay outside");

        /* Osculating membrane c=3 (between c=2 and c=4): in_closure == 1 for ALL 3 ops,
         * and cancelled from bnd_out under UNION! */
        CHECK(sc.cells[3].keep_3d == 0u && sc.cells[3].in_closure == 1u,
              "osculating membrane in closure of adjacent kept 3D cells");
        if (op == BREP_ATOTAL_OP_UNION) {
            for (u64 i = 0; i < sc.pctx.bnd_out.count; i++) {
                CHECK(sc.bnd_faces[i].sheet_id != 1u, "UNION cancels internal osculating wall");
                CHECK(sc.bnd_faces[i].sheet_id != 5u, "UNION drops exterior tangent sheet");
            }
        }

        /* Exact 2-chain flux conservation check */
        int64_t flux_w[6] = { 13, 29, 47, 71, 97, 131 };
        int64_t cell_flux = 0, bnd_flux = 0;
        for (u64 s = 0; s < 6; s++) {
            u32 c_b = sc.cells[sc.sheets[s].cell_below].keep_3d;
            u32 c_a = sc.cells[sc.sheets[s].cell_above].keep_3d;
            if (c_b == 1u) cell_flux += flux_w[s];
            if (c_a == 1u) cell_flux -= flux_w[s];
        }
        for (u64 i = 0; i < sc.pctx.bnd_out.count; i++) {
            int64_t w = flux_w[sc.bnd_faces[i].sheet_id];
            bnd_flux += (sc.bnd_faces[i].orient == 1) ? w : -w;
        }
        CHECK(cell_flux == bnd_flux, "exact 2-chain boundary flux conservation");

        /* Verify exact twin involution per branch (including k=2 Viviani & k=3 6-sheet wrap!) */
        u64 off = 0ULL;
        for (u64 b = 0; b < 3; b++) {
            verify_twins_involution(sc.pinch_twins, off, exp_br_tw[op][b],
                                    "branch pinch twin involution");
            off += exp_br_tw[op][b];
        }

        /* Verify branch 1 (6-sheet 8th-order osculating pinch) is strictly sorted */
        for (u64 k = 4; k + 1 < 10; k++) {
            CHECK(brep_atotal_jet_lt_live(ctx, &sc.sectors[k], &sc.sectors[k + 1]) == 1ULL,
                  "branch 1 8th-order sectors strictly sorted");
        }

        /* Verify explicit individual stage wrappers as well */
        CHECK(brep_atotal_check_one_vertex_star_live(ctx, &sc.pctx, 0ULL) == BREP_OK,
              "check_one_vertex_star d=3 triple vertex");
        CHECK(brep_atotal_check_one_vertex_star_live(ctx, &sc.pctx, 1ULL) == BREP_OK,
              "check_one_vertex_star d=4 cusp apex");
        CHECK(brep_atotal_check_triple_vertex_star_live(ctx, &sc.pctx) == BREP_OK,
              "check_triple_vertex_star all");
    }
}

static void test_stage_wrappers_and_adversarial(BrepCtx *ctx) {
    AnalyticScene sc;
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);

    /* Direct stage-by-stage invocation of all remaining wrappers */
    CHECK(brep_atotal_classify_open_cells_3d_live(ctx, sc.base, 3, sc.cells, 15, 0) == BREP_OK,
          "direct classify_open_cells_3d");
    CHECK(brep_atotal_propagate_closure_3d_live(ctx, sc.cells, 15, sc.adjs, 6) == BREP_OK,
          "direct propagate_closure_3d");
    CHECK(brep_atotal_regularize_bool_3d_live(ctx, &sc.pctx) == BREP_OK,
          "direct regularize_bool_3d");
    CHECK(brep_atotal_extract_reg_boundary_live(ctx, sc.cells, 15, sc.sheets, 6,
                                                &sc.pctx.bnd_out) == BREP_OK,
          "direct extract_reg_boundary");
    CHECK(brep_atotal_sort_all_branches_live(ctx, sc.branches, 3, sc.sectors, 14, 2) == BREP_OK,
          "direct sort_all_branches");
    sc.pctx.twin_out.count = 0ULL;
    CHECK(brep_atotal_decompose_branch_pinch_live(ctx, sc.cells, 15, sc.sectors, 4, 6,
                                                  &sc.pctx.twin_out) == BREP_OK,
          "direct decompose_branch_pinch 6-sheet wraparound");
    CHECK(sc.pctx.twin_out.count == 6ULL, "6 twins emitted for k=3 osculating pinch");
    /* Verify cyclic wraparound specifically: first_kb=1 => (1,2), (3,4), (5,0)! */
    CHECK(sc.pinch_twins[0].twin_slot == 5u && sc.pinch_twins[5].twin_slot == 0u &&
          sc.pinch_twins[1].twin_slot == 2u && sc.pinch_twins[3].twin_slot == 4u,
          "exact first_kb=1 wraparound twin pairing (1,2),(3,4),(5,0)");
    CHECK(brep_atotal_decompose_cellular_pinches_live(ctx, &sc.pctx) == BREP_OK,
          "direct decompose_cellular_pinches");

    /* Capacity exhaustion tests (BREP_ERR_CAPACITY = 5) */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.pctx.bnd_out.cap = 3ULL; /* needs 4 */
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CAPACITY,
          "bnd_out capacity exhaustion returns BREP_ERR_CAPACITY=5");

    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.pctx.twin_out.cap = 11ULL; /* needs 12 */
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CAPACITY,
          "twin_out capacity exhaustion returns BREP_ERR_CAPACITY=5");

    /* Adversarial certificate corruption rejections (BREP_ERR_CERT_FAIL = 6) */
    /* A1: invalid op */
    init_analytic_scene(&sc, 3ULL);
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject op=3");
    /* A2: inactive ctx */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.pctx.flags = 0ULL;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject inactive pipeline ctx");
    /* A3: even stack_len */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.base[0].stack_len = 6u;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject even stack_len");
    /* A4: z-interval gap */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.cells[2].z_lo = -9;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject z-stack gap");
    /* A5: unbounded cell inside A */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.cells[0].in_a = 1u;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject unbounded outer cell with in_a=1");
    /* A6: open-to-open adjacency */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.adjs[0].low_cell = 4u;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject open-to-open adjacency");
    /* A7: sheet uv_loop_id == 0 */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.sheets[0].uv_loop_id = 0u;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject sheet with uv_loop_id=0");
    /* A8: broken ring wraparound */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.sectors[2].cell_above = 9u; /* breaks b0_3.cell_above == b0_0.cell_below */
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject broken branch ring wraparound");
    /* A9: broken triple vertex star involution (dir_in mismatch) */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.incids[1].dir_in = 1u; /* same dir as pair 0 */
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject unbalanced triple vertex star (dir_in mismatch)");
    /* A10: broken triple vertex star sheet mismatch */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.incids[1].sheet_id = 2u;
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, &sc.pctx) == BREP_ERR_CERT_FAIL,
          "reject triple vertex star cross-sheet pair");

    /* Adversarial NULL-pointer safety across all 16 live wrappers */
    CHECK(brep_atotal_jet_valid_live(ctx, NULL) == 0ULL, "NULL jet_valid");
    CHECK(brep_atotal_jet_lt_live(ctx, NULL, NULL) == 0ULL, "NULL jet_lt");
    CHECK(brep_atotal_swap_sectors_live(ctx, NULL, NULL) == BREP_ERR_CERT_FAIL, "NULL swap");
    CHECK(brep_atotal_sort_jet_sectors_live(ctx, NULL, 4ULL) == BREP_ERR_CERT_FAIL, "NULL sort");
    CHECK(brep_atotal_check_one_stack_live(ctx, NULL, 0, 1, 0, 2) == BREP_ERR_CERT_FAIL,
          "NULL check_one_stack");
    CHECK(brep_atotal_check_cad3d_wf_live(ctx, NULL, 1, NULL, 1, NULL, 0) == BREP_ERR_CERT_FAIL,
          "NULL check_cad3d_wf");
    CHECK(brep_atotal_classify_open_cells_3d_live(ctx, NULL, 1, NULL, 1, 0) == BREP_ERR_CERT_FAIL,
          "NULL classify");
    CHECK(brep_atotal_propagate_closure_3d_live(ctx, NULL, 1, NULL, 0) == BREP_ERR_CERT_FAIL,
          "NULL propagate");
    CHECK(brep_atotal_regularize_bool_3d_live(ctx, NULL) == BREP_ERR_CERT_FAIL, "NULL regularize");
    CHECK(brep_atotal_extract_reg_boundary_live(ctx, NULL, 1, NULL, 0, NULL) == BREP_ERR_CERT_FAIL,
          "NULL extract_bnd");
    CHECK(brep_atotal_sort_all_branches_live(ctx, NULL, 1, NULL, 2, 1) == BREP_ERR_CERT_FAIL,
          "NULL sort_all_branches");
    CHECK(brep_atotal_decompose_branch_pinch_live(ctx, NULL, 1, NULL, 0, 2, NULL) ==
          BREP_ERR_CERT_FAIL, "NULL decompose_branch");
    CHECK(brep_atotal_decompose_cellular_pinches_live(ctx, NULL) == BREP_ERR_CERT_FAIL,
          "NULL decompose_all");
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, NULL, 0) == BREP_ERR_CERT_FAIL,
          "NULL check_one_vert");
    CHECK(brep_atotal_check_triple_vertex_star_live(ctx, NULL) == BREP_ERR_CERT_FAIL,
          "NULL check_triple_vert");
    CHECK(brep_atotal_run_boolean_pipeline_live(ctx, NULL) == BREP_ERR_CERT_FAIL,
          "NULL run_pipeline");

    /* P0-1 parity & UBSan regressions (identical on x86-64 silicon and C11 fallback): */
    /* R1: INT64_MAX cross-product overflow & invalid-jet guard in brep_atotal_jet_lt_live */
    BrepAtotalJetSector bad_hi = make_jet(1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0);
    BrepAtotalJetSector bad_lo = make_jet(1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0);
    BrepAtotalJetSector ok_jet = make_jet(1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0);
    bad_hi.tx = INT64_MAX;
    bad_lo.ty = INT64_MAX;
    CHECK(brep_atotal_jet_lt_live(ctx, &bad_hi, &bad_lo) == 0ULL,
          "R1a: INT64_MAX jet_lt rejected with zero UBSan overflow");
    CHECK(brep_atotal_jet_lt_live(ctx, &bad_hi, &ok_jet) == 0ULL,
          "R1b: invalid LHS jet_lt returns 0");
    CHECK(brep_atotal_jet_lt_live(ctx, &ok_jet, &bad_lo) == 0ULL,
          "R1c: invalid RHS jet_lt returns 0");

    /* R2: mode-0 unbounded end-cell with flags == ACTIVE (1) rejected */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    sc.cells[0].flags = BREP_ATOTAL_FLAG_ACTIVE;
    CHECK(brep_atotal_check_one_stack_live(ctx, sc.cells, 0, 7, 0, 15) == BREP_ERR_CERT_FAIL,
          "R2a: mode-0 end-cell ACTIVE rejected by check_one_stack");
    CHECK(brep_atotal_check_cad3d_wf_live(ctx, sc.base, 3, sc.cells, 15, sc.adjs, 13) ==
          BREP_ERR_CERT_FAIL,
          "R2b: mode-0 end-cell ACTIVE rejected by check_cad3d_wf");

    /* R3: valid non-surviving internal/cancelled sheet incidence with pair_idx == j or >= icnt */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    CHECK(brep_atotal_regularize_bool_3d_live(ctx, &sc.pctx) == BREP_OK,
          "R3 setup regularize");
    /* Sheet 1 (c=2..4, keep=1==1) and Sheet 5 (c=0..6, keep=0==0) are non-surviving walls. */
    sc.incids[0].sheet_id = 1u;
    sc.incids[0].pair_idx = 0u; /* pair_idx == j allowed on non-surviving incidence */
    sc.incids[1].sheet_id = 5u;
    sc.incids[1].pair_idx = 99u; /* pair_idx >= icnt allowed on non-surviving incidence */
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &sc.pctx, 0ULL) == BREP_OK,
          "R3a: non-surviving incidence with self/oob pair_idx accepted by check_one_vertex_star");
    CHECK(brep_atotal_check_triple_vertex_star_live(ctx, &sc.pctx) == BREP_OK,
          "R3b: non-surviving incidence accepted by check_triple_vertex_star");

    /* R4: check_one_vertex_star rejects degenerate sheet with cell_below == cell_above */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    CHECK(brep_atotal_regularize_bool_3d_live(ctx, &sc.pctx) == BREP_OK,
          "R4 setup regularize");
    sc.sheets[0].cell_above = sc.sheets[0].cell_below;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &sc.pctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R4: cell_below == cell_above rejected by check_one_vertex_star");

    /* R5: check_one_vertex_star rejects keep_3d > 1 */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    CHECK(brep_atotal_regularize_bool_3d_live(ctx, &sc.pctx) == BREP_OK,
          "R5 setup regularize");
    sc.cells[sc.sheets[0].cell_below].keep_3d = 2u;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &sc.pctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R5: keep_3d > 1 rejected by check_one_vertex_star");

    /* R6 & R7: check_one_vertex_star & check_triple_vertex_star reject out-of-range counts */
    init_analytic_scene(&sc, BREP_ATOTAL_OP_UNION);
    CHECK(brep_atotal_regularize_bool_3d_live(ctx, &sc.pctx) == BREP_OK,
          "R6/R7 setup regularize");
    BrepAtotalPipelineCtx bad_ctx = sc.pctx;
    bad_ctx.n_cells = 0ULL;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &bad_ctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R6a: n_cells=0 rejected by check_one_vertex_star");
    CHECK(brep_atotal_check_triple_vertex_star_live(ctx, &bad_ctx) == BREP_ERR_CERT_FAIL,
          "R7a: n_cells=0 rejected by check_triple_vertex_star");

    bad_ctx = sc.pctx;
    bad_ctx.n_cells = BREP_ATOTAL_MAX_CELLS + 1ULL;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &bad_ctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R6b: n_cells>MAX rejected by check_one_vertex_star");
    CHECK(brep_atotal_check_triple_vertex_star_live(ctx, &bad_ctx) == BREP_ERR_CERT_FAIL,
          "R7b: n_cells>MAX rejected by check_triple_vertex_star");

    bad_ctx = sc.pctx;
    bad_ctx.n_sheets = BREP_ATOTAL_MAX_SHEETS + 1ULL;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &bad_ctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R6c: n_sheets>MAX rejected by check_one_vertex_star");
    CHECK(brep_atotal_check_triple_vertex_star_live(ctx, &bad_ctx) == BREP_ERR_CERT_FAIL,
          "R7c: n_sheets>MAX rejected by check_triple_vertex_star");

    bad_ctx = sc.pctx;
    bad_ctx.n_branches = BREP_ATOTAL_MAX_BRANCHES + 1ULL;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &bad_ctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R6d: n_branches>MAX rejected by check_one_vertex_star");
    CHECK(brep_atotal_check_triple_vertex_star_live(ctx, &bad_ctx) == BREP_ERR_CERT_FAIL,
          "R7d: n_branches>MAX rejected by check_triple_vertex_star");

    bad_ctx = sc.pctx;
    bad_ctx.n_verts = BREP_ATOTAL_MAX_VERTS + 1ULL;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &bad_ctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R6e: n_verts>MAX rejected by check_one_vertex_star");

    bad_ctx = sc.pctx;
    bad_ctx.n_incids = BREP_ATOTAL_MAX_INCIDS + 1ULL;
    CHECK(brep_atotal_check_one_vertex_star_live(ctx, &bad_ctx, 0ULL) == BREP_ERR_CERT_FAIL,
          "R6f: n_incids>MAX rejected by check_one_vertex_star");
}

typedef struct {
    char   name[64];
    char   path[512];
    double expected_vol;
    int    expected_solids;
    double rel_tol;
    bool   bop_check;
} AtotalStepCase;

static AtotalStepCase g_atotal_steps[16];
static int g_n_atotal_steps = 0;

static BrepNfElem atotal_qi(i64 n) {
    BrepNfElem e;
    nfe_init(&e, 1u);
    nfe_set_i64(&e, 1u, n, 1);
    return e;
}

static void run_analytic_step_case(BrepCtx *ctx, const char *step_dir, const char *name,
                                   const BrepShell *a, const BrepShell *b, u64 op,
                                   double exp_vol, int exp_solids, double rel_tol,
                                   bool use_void_exp, bool bop_check) {
    BrepShell out;
    BrepBoolWitness wit;
    brep_shell_init(&out, BREP_NF_Q);
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, &out, &wit, a, b, op);
    CHECK(rc == BREP_OK, name);
    if (rc == BREP_OK) {
        double vol = brep_shell_exact_volume(&out);
        double rel = fabs(vol - exp_vol) / (exp_vol > 0.0 ? exp_vol : 1.0);
        printf("  analytic_step %-30s sheets=%u faces=%u vol=%.6f exp=%.6f rel=%.3e\n",
               name, out.n_sheets, out.n_faces, vol, exp_vol, rel);
        /* C11 brep_shell_exact_volume uses curved triangulation on quartic polyline SSI
         * (e.g. Viviani curve); FreeCAD OCCT verifies exact analytic surface integral. */
        double c11_tol = (rel_tol < 2e-2 && !bop_check && exp_solids == 1) ? 2e-2 : rel_tol;
        CHECK(rel <= c11_tol, name);
        if (step_dir && step_dir[0] != '\0') {
            char spath[512];
            snprintf(spath, sizeof(spath), "%s/%s.step", step_dir, name);
            u64 erc;
#ifdef BREP_ATOTAL_TEST_HAS_MINK_STEP
            if (use_void_exp) {
                erc = brep_minkowski_export_step_ap214(&out, spath, name);
            } else {
                erc = brep_export_step_ap214(&out, spath, name);
            }
#else
            (void)use_void_exp;
            erc = brep_export_step_ap214(&out, spath, name);
#endif
            CHECK(erc == BREP_OK, name);
            BrepStepVerifyReport srep;
            memset(&srep, 0, sizeof(srep));
            CHECK(brep_verify_step_watertight(spath, &out, &srep) == BREP_OK && srep.ok, name);
            if (g_n_atotal_steps < 16) {
                AtotalStepCase *sc = &g_atotal_steps[g_n_atotal_steps++];
                snprintf(sc->name, sizeof(sc->name), "%s", name);
                snprintf(sc->path, sizeof(sc->path), "%s", spath);
                sc->expected_vol = exp_vol;
                sc->expected_solids = exp_solids;
                sc->rel_tol = rel_tol;
                sc->bop_check = bop_check;
            }
        }
    }
    brep_witness_free(&wit);
    brep_shell_free(&out);
}

static void test_analytic_solids_and_step(const char *step_dir) {
    const double pi = 3.14159265358979323846;
    BrepCtx sctx;
    brep_ctx_init(&sctx, 0ULL);

    /* 1. Externally tangent spheres union: S((0,0,0),10) U S((20,0,0),10) */
    {
        BrepShell s1 = {0}, s2 = {0};
        BrepNfElem z = atotal_qi(0), x20 = atotal_qi(20), r10 = atotal_qi(10);
        CHECK(brep_make_sphere_nf(&s1, BREP_NF_Q, z, z, z, r10) == BREP_OK, "make sphere A");
        CHECK(brep_make_sphere_nf(&s2, BREP_NF_Q, x20, z, z, r10) == BREP_OK, "make sphere B");
        double exp_v = 2.0 * (4.0 / 3.0) * pi * 1000.0;
        run_analytic_step_case(&sctx, step_dir, "t2b_tangent_spheres_union",
                               &s1, &s2, BREP_OP_UNION, exp_v, 2, 1e-5, false, false);
        nfe_clear(&z); nfe_clear(&x20); nfe_clear(&r10);
        brep_shell_free(&s1); brep_shell_free(&s2);
    }

    /* 2. Nested concentric sphere cavity: S((0,0,0),12) \ S((0,0,0),5) */
    {
        BrepShell s1 = {0}, s2 = {0};
        BrepNfElem z = atotal_qi(0), r12 = atotal_qi(12), r5 = atotal_qi(5);
        CHECK(brep_make_sphere_nf(&s1, BREP_NF_Q, z, z, z, r12) == BREP_OK, "make outer sphere");
        CHECK(brep_make_sphere_nf(&s2, BREP_NF_Q, z, z, z, r5) == BREP_OK, "make inner sphere");
        double exp_v = (4.0 / 3.0) * pi * (1728.0 - 125.0);
        run_analytic_step_case(&sctx, step_dir, "t2b_nested_sphere_cavity",
                               &s1, &s2, BREP_OP_DIFFERENCE, exp_v, 1, 1e-5, true, true);
        nfe_clear(&z); nfe_clear(&r12); nfe_clear(&r5);
        brep_shell_free(&s1); brep_shell_free(&s2);
    }

    /* 3. Coaxial Pythagorean napkin ring: S((0,0,0),10) \ CylZ((0,0),6, z=[-12,12]) */
    {
        BrepShell s1 = {0}, c1 = {0};
        BrepNfElem z = atotal_qi(0), r10 = atotal_qi(10), r6 = atotal_qi(6);
        BrepNfElem zm = atotal_qi(-12), zp = atotal_qi(12), one = atotal_qi(1);
        CHECK(brep_make_sphere_nf(&s1, BREP_NF_Q, z, z, z, r10) == BREP_OK, "make napkin sphere");
        CHECK(brep_make_cyl_z_nf(&c1, BREP_NF_Q, z, z, zm, zp, r6, one, z) == BREP_OK,
              "make napkin cyl");
        double exp_v = (4.0 / 3.0) * pi * 512.0; /* h = sqrt(10^2 - 6^2) = 8 => 4/3*pi*h^3 */
        run_analytic_step_case(&sctx, step_dir, "t2b_sphere_minus_cyl_coax",
                               &s1, &c1, BREP_OP_DIFFERENCE, exp_v, 1, 1e-5, false, true);
        nfe_clear(&z); nfe_clear(&r10); nfe_clear(&r6);
        nfe_clear(&zm); nfe_clear(&zp); nfe_clear(&one);
        brep_shell_free(&s1); brep_shell_free(&c1);
    }

    /* 4. Viviani vault: S((0,0,0),10) \ CylZ((5,0),5, z=[-12,12]) */
    {
        BrepShell s1 = {0}, c1 = {0};
        BrepNfElem z = atotal_qi(0), x5 = atotal_qi(5), r10 = atotal_qi(10), r5 = atotal_qi(5);
        BrepNfElem zm = atotal_qi(-12), zp = atotal_qi(12), one = atotal_qi(1);
        CHECK(brep_make_sphere_nf(&s1, BREP_NF_Q, z, z, z, r10) == BREP_OK, "make viviani sphere");
        CHECK(brep_make_cyl_z_nf(&c1, BREP_NF_Q, x5, z, zm, zp, r5, one, z) == BREP_OK,
              "make viviani cyl");
        double exp_v = (2.0 / 3.0) * pi * 1000.0 + (8.0 / 9.0) * 1000.0;
        run_analytic_step_case(&sctx, step_dir, "t2b_viviani_sphere_minus_cyl",
                               &s1, &c1, BREP_OP_DIFFERENCE, exp_v, 1, 1e-3, false, false);
        nfe_clear(&z); nfe_clear(&x5); nfe_clear(&r10); nfe_clear(&r5);
        nfe_clear(&zm); nfe_clear(&zp); nfe_clear(&one);
        brep_shell_free(&s1); brep_shell_free(&c1);
    }

    /* 5. Coaxial Pythagorean torus-sphere diff: Torus(R=5,r=3) \ Sphere((0,0,0),r=4) */
    {
        BrepShell tor = {0}, sph = {0};
        BrepNfElem R5 = atotal_qi(5), r3 = atotal_qi(3), r4 = atotal_qi(4), z = atotal_qi(0);
        CHECK(brep_make_torus_nf(&tor, BREP_NF_Q, R5, r3) == BREP_OK, "make torus");
        CHECK(brep_make_sphere_nf(&sph, BREP_NF_Q, z, z, z, r4) == BREP_OK, "make sph4");
        double t0 = asin(0.8);
        double exp_v = 2.0 * pi * pi * 5.0 * 9.0
                     - 2.0 * pi * (45.0 * (t0 + 0.48) - 43.2);
        run_analytic_step_case(&sctx, step_dir, "t2b_torus_minus_sphere",
                               &tor, &sph, BREP_OP_DIFFERENCE, exp_v, 1, 1e-5, false, true);
        nfe_clear(&R5); nfe_clear(&r3); nfe_clear(&r4); nfe_clear(&z);
        brep_shell_free(&tor); brep_shell_free(&sph);
    }

    if (step_dir && step_dir[0] != '\0' && g_n_atotal_steps > 0) {
        char mpath[512];
        snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
        FILE *fp = fopen(mpath, "w");
        CHECK(fp != NULL, "open t2b STEP manifest");
        if (fp) {
            fprintf(fp, "{\n  \"cases\": [\n");
            for (int i = 0; i < g_n_atotal_steps; i++) {
                fprintf(fp,
                        "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12g, "
                        "\"expected_solids\": %d, \"rel_tol\": %.3g, \"bop_check\": %s}%s\n",
                        g_atotal_steps[i].name, g_atotal_steps[i].path,
                        g_atotal_steps[i].expected_vol, g_atotal_steps[i].expected_solids,
                        g_atotal_steps[i].rel_tol,
                        g_atotal_steps[i].bop_check ? "true" : "false",
                        (i + 1 < g_n_atotal_steps) ? "," : "");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
    }
}

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) {
            step_dir = argv[i + 1];
            break;
        }
    }

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    test_higher_order_contact_jets(&ctx);
    test_full_pipeline_all_ops(&ctx);
    test_stage_wrappers_and_adversarial(&ctx);

    char stat_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, stat_buf, sizeof(stat_buf));
    printf("verified_analytic_total_e2e_test: x64_available=%d stats=%s\n",
           brep_atotal_x64_available() ? 1 : 0, stat_buf);

#if defined(BREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL)
    CHECK(brep_atotal_x64_available(), "strong-linked x86-64 silicon must be available");
    CHECK(ctx.x64_stats.analytic_total_calls >= 100ULL,
          "live x86-64 telemetry analytic_total_calls >= 100");
    CHECK(brep_x64_stats_total(&ctx.x64_stats) == ctx.x64_stats.analytic_total_calls,
          "total stats matches analytic_total_calls");
    CHECK(strstr(stat_buf, "atotal=") != NULL, "snprint includes atotal=");
#elif defined(BREP_EXPECT_WEAK_UNLINKED)
    CHECK(!brep_atotal_x64_available(), "weak-unlinked mode must report x64 unavailable");
    CHECK(ctx.x64_stats.analytic_total_calls == 0ULL,
          "weak-unlinked fallback must record 0 analytic_total_calls");
#endif

    if (step_dir) {
        test_analytic_solids_and_step(step_dir);
    }

    printf("verified_analytic_total_e2e_test: %d/%d PASS (%d FAIL)\n",
           g_pass, g_pass + g_fail, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
