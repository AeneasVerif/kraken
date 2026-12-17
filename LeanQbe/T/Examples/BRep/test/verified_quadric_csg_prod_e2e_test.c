/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track T2a (Phase 6 P6-5) Live Verified x86-64 Silicon & C11-Parity E2E Suite
 * for `NativeBRepQuadricCsgProd` (`13` exported pure-GPR symbols / `24` verified fns,
 * `<= std3`, `0 sorry`, `0` relocations).
 *
 * Exercises:
 *   1. `brep_qcsg_check_surf` (all 5 analytic kinds + finite slabs + fail-closed guards)
 *   2. `brep_qcsg_eval_surf_sign` (all 5 kinds incl. degree-4 non-spindle torus + large coords)
 *   3. `brep_qcsg_eval_surf_grad` (exact outward polynomial gradients + inward flip)
 *   4. `brep_qcsg_point_in_analytic_solid` (capped cylinder, capped cone, box, sphere, torus)
 *   5. `brep_qcsg_classify_plane_quadric` (plane vs plane/cyl/cone/sphere/torus + conics)
 *   6. `brep_qcsg_classify_ssi_pair` (all 15 unordered analytic pairs + symmetry)
 *   7. `brep_qcsg_sector_jet_cmp` (full 360-deg cyclic order + curvature-jet tie-break)
 *   8. `brep_qcsg_sort_branch_sectors` (in-place insertion sort + duplicate fail-close)
 *   9. `brep_qcsg_produce_bool_3cells` (UNION / INTERSECTION / DIFFERENCE truth tables)
 *  10. `brep_qcsg_extract_bool_faces` (boundary face compaction + internal wall drop + cap err)
 *  11. `brep_qcsg_decompose_cellular_shells` (k=0 internal, k=1 transverse, k=2 non-manifold pinch)
 *  12. `brep_qcsg_verify_branch_ring` & 13. `brep_qcsg_verify_produced_graph` (end-to-end
 *      composite produced curve-graph + 1-bit tamper fail-closed rejection)
 *  14. Live `brep_boolean_exec` curved analytic Booleans (box-cylinder, sphere+box, torus&box)
 *      verifying `ctx.x64_stats.qcsg_prod_calls > 0` when linked (`== 0` when weak-unlinked).
 */

#include "brep_exact_core.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

#define QCSG_CHECK(cond, msg) do {                                            \
    if (cond) {                                                               \
        g_pass++;                                                             \
    } else {                                                                  \
        g_fail++;                                                             \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));     \
    }                                                                         \
} while (0)

static BrepQcsgSurf mk_plane(u64 id, u64 solid, u64 inw, i64 ax, i64 ay, i64 az, i64 d) {
    BrepQcsgSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_QCSG_SURF_PLANE;
    s.solid_id = solid;
    s.inward = inw;
    s.ax = ax;
    s.ay = ay;
    s.az = az;
    s.param1 = d;
    s.denom = 1ULL;
    s.flags = BREP_QCSG_SURF_ACTIVE;
    return s;
}

static BrepQcsgSurf mk_cyl(u64 id, u64 solid, u64 inw, i64 cx, i64 cy, i64 cz,
                           i64 ax, i64 ay, i64 az, i64 r) {
    BrepQcsgSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_QCSG_SURF_CYLINDER;
    s.solid_id = solid;
    s.inward = inw;
    s.cx = cx;
    s.cy = cy;
    s.cz = cz;
    s.ax = ax;
    s.ay = ay;
    s.az = az;
    s.param1 = r;
    s.denom = 1ULL;
    s.flags = BREP_QCSG_SURF_ACTIVE;
    return s;
}

static BrepQcsgSurf mk_cone(u64 id, u64 solid, u64 inw, i64 cx, i64 cy, i64 cz,
                            i64 ax, i64 ay, i64 az, i64 kn, i64 kd) {
    BrepQcsgSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_QCSG_SURF_CONE;
    s.solid_id = solid;
    s.inward = inw;
    s.cx = cx;
    s.cy = cy;
    s.cz = cz;
    s.ax = ax;
    s.ay = ay;
    s.az = az;
    s.param1 = kn;
    s.param2 = kd;
    s.denom = 1ULL;
    s.flags = BREP_QCSG_SURF_ACTIVE;
    return s;
}

static BrepQcsgSurf mk_sphere(u64 id, u64 solid, u64 inw, i64 cx, i64 cy, i64 cz, i64 r) {
    BrepQcsgSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_QCSG_SURF_SPHERE;
    s.solid_id = solid;
    s.inward = inw;
    s.cx = cx;
    s.cy = cy;
    s.cz = cz;
    s.param1 = r;
    s.denom = 1ULL;
    s.flags = BREP_QCSG_SURF_ACTIVE;
    return s;
}

static BrepQcsgSurf mk_torus(u64 id, u64 solid, u64 inw, i64 cx, i64 cy, i64 cz,
                             i64 ax, i64 ay, i64 az, i64 R, i64 r) {
    BrepQcsgSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_QCSG_SURF_TORUS;
    s.solid_id = solid;
    s.inward = inw;
    s.cx = cx;
    s.cy = cy;
    s.cz = cz;
    s.ax = ax;
    s.ay = ay;
    s.az = az;
    s.param1 = R;
    s.param2 = r;
    s.denom = 1ULL;
    s.flags = BREP_QCSG_SURF_ACTIVE;
    return s;
}

static void test_surfaces_and_eval(BrepCtx *ctx) {
    BrepQcsgSurf pl = mk_plane(0, 0, 0, 0, 0, 1, -5);
    BrepQcsgSurf cy = mk_cyl(1, 0, 0, 0, 0, 0, 0, 0, 1, 10);
    BrepQcsgSurf co = mk_cone(2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1);
    BrepQcsgSurf sp = mk_sphere(3, 0, 0, 0, 0, 0, 10);
    BrepQcsgSurf to = mk_torus(4, 0, 0, 0, 0, 0, 0, 0, 1, 10, 3);

    /* 1. Positive surface checks across all 5 kinds + finite slab */
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &pl) == BREP_OK, "check plane");
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &cy) == BREP_OK, "check cyl");
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &co) == BREP_OK, "check cone");
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &sp) == BREP_OK, "check sphere");
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &to) == BREP_OK, "check torus");

    BrepQcsgSurf cy_slab = cy;
    cy_slab.flags = BREP_QCSG_SURF_FINITE_SLAB;
    cy_slab.z_lo = -20;
    cy_slab.z_hi = 20;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &cy_slab) == BREP_OK, "check finite slab cyl");

    /* Fail-closed surface checks */
    BrepQcsgSurf bad = pl;
    bad.kind = 5;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "bad kind");
    bad = pl; bad.solid_id = 2;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "bad solid_id");
    bad = pl; bad.denom = 0;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "bad denom 0");
    bad = pl; bad.ax = 0; bad.ay = 0; bad.az = 0;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "zero plane axis");
    bad = cy_slab; bad.z_lo = 20; bad.z_hi = 20;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "degenerate slab");
    bad = sp; bad.flags = BREP_QCSG_SURF_FINITE_SLAB; bad.z_lo = -1; bad.z_hi = 1;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "slab on sphere");
    bad = sp; bad.param1 = 0;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "zero sphere R");
    bad = to; bad.param2 = 10;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "spindle torus R==r");
    bad = to; bad.ax = 1; bad.az = 1;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "non-unit torus axis");
    bad = sp; bad.cx = 8193;
    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, &bad) == BREP_ERR_CERT_FAIL, "overflow guard cx");

    /* 2. Exact surface sign evaluation across all 5 kinds */
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &pl, 0, 0, 4) == -1LL, "plane IN");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &pl, 0, 0, 5) == 0LL, "plane ON");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &pl, 0, 0, 6) == 1LL, "plane OUT");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &cy, 6, 8, 99) == 0LL, "cyl ON (6,8)");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &cy, 3, 4, 0) == -1LL, "cyl IN");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &cy, 11, 0, 0) == 1LL, "cyl OUT");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &co, 5, 0, 5) == 0LL, "cone ON");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &co, 3, 0, 5) == -1LL, "cone IN");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &co, 6, 0, 5) == 1LL, "cone OUT");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &sp, 6, 8, 0) == 0LL, "sphere ON");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &sp, 0, 0, 0) == -1LL, "sphere IN");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &sp, 10, 1, 0) == 1LL, "sphere OUT");

    /* Degree-4 non-spindle torus (R=10, r=3): hole center OUT, ring core IN, equators ON */
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &to, 0, 0, 0) == 1LL, "torus hole OUT");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &to, 10, 0, 0) == -1LL, "torus core IN");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &to, 13, 0, 0) == 0LL, "torus outer eq ON");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &to, 7, 0, 0) == 0LL, "torus inner eq ON");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &to, 10, 0, 3) == 0LL, "torus top ridge ON");

    /* High-magnitude torus quartic (zero i64 overflow at boundary 8192!) */
    BrepQcsgSurf big_to = mk_torus(5, 0, 0, 0, 0, 0, 0, 0, 1, 4000, 1000);
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &big_to, 5000, 0, 0) == 0LL, "big torus ON");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &big_to, 4500, 0, 0) == -1LL, "big torus IN");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &big_to, 8192, 0, 0) == 1LL, "big torus OUT");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &big_to, 8193, 0, 0) == BREP_QCSG_EVAL_ERR,
               "eval x out of range fail-close");

    /* Inward orientation flip */
    BrepQcsgSurf sp_in = sp;
    sp_in.inward = 1;
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, &sp_in, 0, 0, 0) == 1LL, "inward sphere flips");

    /* 3. Exact outward polynomial gradients */
    BrepQcsgGradOut g;
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &pl, 0, 0, 5, &g) == BREP_OK &&
               g.sign == 0 && g.gx == 0 && g.gy == 0 && g.gz == 1, "plane grad");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &cy, 10, 0, 7, &g) == BREP_OK &&
               g.sign == 0 && g.gx == 10 && g.gy == 0 && g.gz == 0, "cyl grad");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &co, 5, 0, 5, &g) == BREP_OK &&
               g.sign == 0 && g.gx == 5 && g.gy == 0 && g.gz == -5, "cone grad orthog gen");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &sp, 0, -10, 0, &g) == BREP_OK &&
               g.sign == 0 && g.gx == 0 && g.gy == -10 && g.gz == 0, "sphere grad");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &to, 13, 0, 0, &g) == BREP_OK &&
               g.sign == 0 && g.gx > 0 && g.gy == 0 && g.gz == 0, "torus outer eq grad +x");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &to, 7, 0, 0, &g) == BREP_OK &&
               g.sign == 0 && g.gx < 0 && g.gy == 0 && g.gz == 0, "torus inner eq grad -x");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &to, 10, 0, 3, &g) == BREP_OK &&
               g.sign == 0 && g.gx == 0 && g.gy == 0 && g.gz > 0, "torus top ridge grad +z");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &sp_in, 10, 0, 0, &g) == BREP_OK &&
               g.gx == -10 && g.gy == 0 && g.gz == 0, "inward grad negated");

    /* 4. Exact point-in-analytic-solid (capped cylinder = cyl + 2 cap planes) */
    BrepQcsgSurf capped_cyl[3] = {
        mk_cyl(0, 0, 0, 0, 0, 0, 0, 0, 1, 10),
        mk_plane(1, 0, 0, 0, 0, 1, -20),
        mk_plane(2, 0, 0, 0, 0, -1, -20)
    };
    QCSG_CHECK(brep_qcsg_live_point_in_analytic_solid(ctx, capped_cyl, 3, 0, 0, 0) == -1LL,
               "capped cyl center IN");
    QCSG_CHECK(brep_qcsg_live_point_in_analytic_solid(ctx, capped_cyl, 3, 10, 0, 20) == 0LL,
               "capped cyl rim ON");
    QCSG_CHECK(brep_qcsg_live_point_in_analytic_solid(ctx, capped_cyl, 3, 0, 0, 21) == 1LL,
               "capped cyl above cap OUT");
    QCSG_CHECK(brep_qcsg_live_point_in_analytic_solid(ctx, capped_cyl, 0, 0, 0, 0) ==
               BREP_QCSG_EVAL_ERR, "point_in_solid n_surfs==0 fail-close");
}

static void test_ssi_classification(BrepCtx *ctx) {
    BrepQcsgSsiResult r, r2;
    /* 5. Plane-Quadric SSI classification */
    BrepQcsgSurf pz0 = mk_plane(0, 0, 0, 0, 0, 1, 0);
    BrepQcsgSurf pz5 = mk_plane(1, 1, 0, 0, 0, 1, -5);
    BrepQcsgSurf px0 = mk_plane(2, 1, 0, 1, 0, 0, 0);
    BrepQcsgSurf px10 = mk_plane(3, 1, 0, 1, 0, 0, -10);
    BrepQcsgSurf ptilt = mk_plane(4, 1, 0, 1, 0, 1, 0);
    BrepQcsgSurf cyz = mk_cyl(5, 1, 0, 0, 0, 0, 0, 0, 1, 10);
    BrepQcsgSurf coz = mk_cone(6, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1);
    BrepQcsgSurf sp0 = mk_sphere(7, 1, 0, 0, 0, 0, 10);
    BrepQcsgSurf to0 = mk_torus(8, 1, 0, 0, 0, 0, 0, 0, 1, 10, 3);

    /* Plane-Plane */
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &pz0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_COINCIDENT, "plane-plane coincident");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &pz5, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_EMPTY, "plane-plane parallel empty");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &px0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_LINE && r.alg_deg == 1, "plane-plane line");

    /* Plane-Cylinder */
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &cyz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_CIRCLE && r.alg_deg == 2, "plane-cyl circle");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &ptilt, &cyz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_ELLIPSE && r.alg_deg == 2, "plane-cyl ellipse");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &px10, &cyz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_TANGENT_LINE && r.is_tangent == 1, "plane-cyl tangent");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &px0, &cyz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_LINE, "plane-cyl axial lines");

    /* Plane-Cone (all conic sections!) */
    BrepQcsgSurf p_par = mk_plane(9, 0, 0, 1, 0, 1, -4);
    BrepQcsgSurf p_hyp = mk_plane(10, 0, 0, 1, 0, 0, -4);
    BrepQcsgSurf p_ell = mk_plane(11, 0, 0, 1, 0, 2, -6);
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &coz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_TANGENT_PT, "plane-cone apex pt");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz5, &coz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_CIRCLE, "plane-cone circle");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &p_ell, &coz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_ELLIPSE, "plane-cone ellipse");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &p_par, &coz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_PARABOLA, "plane-cone parabola");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &p_hyp, &coz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_HYPERBOLA, "plane-cone hyperbola");

    /* Plane-Sphere & Plane-Torus */
    BrepQcsgSurf pz15 = mk_plane(12, 0, 0, 0, 0, 1, -15);
    BrepQcsgSurf pz10 = mk_plane(13, 0, 0, 0, 0, 1, -10);
    BrepQcsgSurf pz3 = mk_plane(20, 0, 0, 0, 0, 1, -3);
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &sp0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_CIRCLE && r.disc < 0 && r.cF < 0,
               "plane-sphere circle");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz10, &sp0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_TANGENT_PT && r.is_tangent == 1, "plane-sphere tangent");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz15, &sp0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_EMPTY, "plane-sphere empty");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz0, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4 && r.is_tangent == 0,
               "plane-torus equatorial quartic");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz3, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.is_tangent == 1,
               "plane-torus top-ridge tangent quartic");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &pz15, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_EMPTY, "plane-torus disjoint empty");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &px0, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "plane-torus quartic");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &sp0, &pz0, &r) == BREP_ERR_CERT_FAIL,
               "plane_quadric rejects non-plane 1st arg");

    /* 6. All 15 unordered analytic pairs via brep_qcsg_classify_ssi_pair + symmetry */
    BrepQcsgSurf cyz6 = mk_cyl(21, 0, 0, 0, 0, 0, 0, 0, 1, 6);
    BrepQcsgSurf cyx = mk_cyl(14, 0, 0, 0, 0, 0, 1, 0, 0, 8);
    BrepQcsgSurf sp12 = mk_sphere(15, 0, 0, 12, 0, 0, 10);
    BrepQcsgSurf sp20 = mk_sphere(16, 0, 0, 20, 0, 0, 10);
    BrepQcsgSurf sp30 = mk_sphere(17, 0, 0, 30, 0, 0, 10);
    BrepQcsgSurf to_shift = mk_torus(18, 0, 0, 5, 0, 0, 0, 0, 1, 10, 3);
    BrepQcsgSurf to_far = mk_torus(22, 0, 0, 40, 0, 0, 0, 0, 1, 10, 3);
    BrepQcsgSurf co_shift = mk_cone(19, 0, 0, 2, 0, 0, 0, 0, 1, 1, 2);

    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp0, &sp12, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_CIRCLE, "sphere-sphere circle");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp0, &sp20, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_TANGENT_PT && r.is_tangent == 1,
               "sphere-sphere ext tan");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp0, &sp30, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_EMPTY, "sphere-sphere disjoint");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &cyz, &cyx, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE, "cyl-cyl orthogonal quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &cyz6, &sp0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_CONIC_CIRCLE, "cyl-sphere coaxial circle");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &cyz, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "cyl-torus quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &cyz, &coz, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "cyl-cone quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp0, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "sphere-torus quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &coz, &sp0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "cone-sphere quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &coz, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "cone-torus quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &coz, &co_shift, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 4, "cone-cone quartic");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &to0, &to_shift, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_QUARTIC_SPACE && r.alg_deg == 8, "torus-torus deg-8");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &to0, &to_far, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_EMPTY, "torus-torus disjoint");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &to0, &to0, &r) == BREP_OK &&
               r.ssi_kind == BREP_QCSG_SSI_COINCIDENT && r.same_sense == 1, "torus-torus coinc");

    /* Symmetry check on reversed surface ordering */
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp0, &pz0, &r) == BREP_OK &&
               brep_qcsg_live_classify_ssi_pair(ctx, &pz0, &sp0, &r2) == BREP_OK &&
               r.ssi_kind == r2.ssi_kind, "ssi symmetry sphere-plane");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &to0, &cyz, &r) == BREP_OK &&
               brep_qcsg_live_classify_ssi_pair(ctx, &cyz, &to0, &r2) == BREP_OK &&
               r.ssi_kind == r2.ssi_kind, "ssi symmetry torus-cyl");
}

static void test_sector_sort_cells_faces_cellular_graph(BrepCtx *ctx) {
    /* 7. Sector jet comparator across all 8 cyclic octants + curvature-jet tie-break */
    BrepQcsgSector ring[8] = {
        { 0, 0, 0, 1, 0,  1,  0,  0 },
        { 0, 1, 1, 2, 0,  1,  1,  0 },
        { 0, 2, 2, 3, 0,  0,  1,  0 },
        { 0, 3, 3, 4, 0, -1,  1,  0 },
        { 0, 4, 4, 5, 0, -1,  0,  0 },
        { 0, 5, 5, 6, 0, -1, -1,  0 },
        { 0, 6, 6, 7, 0,  0, -1,  0 },
        { 0, 7, 7, 0, 0,  1, -1,  0 },
    };
    for (int i = 0; i < 8; i++) {
        QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, &ring[i], &ring[i]) == 0LL, "jet irrefl");
        for (int j = i + 1; j < 8; j++) {
            QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, &ring[i], &ring[j]) == -1LL, "jet <");
            QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, &ring[j], &ring[i]) == 1LL, "jet >");
        }
    }
    BrepQcsgSector t1 = { 0, 0, 0, 1, 0, 1, 0, -5 };
    BrepQcsgSector t2 = { 0, 1, 1, 2, 0, 1, 0,  5 };
    QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, &t1, &t2) == -1LL, "curvature jet tie-break");

    /* 8. Sector sorter: scrambled 4-sector transverse branch -> strict cyclic order */
    BrepQcsgSector secs[4] = {
        { 0, 2, 2, 3, 0, -1,  0, 0 },
        { 0, 0, 0, 1, 0,  1,  0, 0 },
        { 0, 3, 3, 0, 1,  0, -1, 0 },
        { 0, 1, 1, 2, 1,  0,  1, 0 },
    };
    QCSG_CHECK(brep_qcsg_live_sort_branch_sectors(ctx, secs, 0, 4, 0) == BREP_OK,
               "sort 4 sectors");
    QCSG_CHECK(secs[0].face_id == 0 && secs[1].face_id == 1 &&
               secs[2].face_id == 2 && secs[3].face_id == 3, "sorted cyclic face order");

    /* Duplicate jet fail-closed */
    BrepQcsgSector dup[2] = {
        { 0, 0, 0, 1, 0, 1, 0, 7 },
        { 0, 1, 1, 0, 0, 2, 0, 7 },
    };
    QCSG_CHECK(brep_qcsg_live_sort_branch_sectors(ctx, dup, 0, 2, 0) == BREP_ERR_CERT_FAIL,
               "sort rejects duplicate ray+kappa jet");

    /* 9. 3-cell Boolean producer: 4 cells around a transverse Sphere/Cylinder SSI branch
     *   cell 0: (inA=0, inB=0, unbounded=1) -> exterior
     *   cell 1: (inA=1, inB=0) -> A \ B
     *   cell 2: (inA=1, inB=1) -> A ∩ B
     *   cell 3: (inA=0, inB=1) -> B \ A
     */
    BrepQcsgCell cells_u[4] = {
        { 0, 0, 0, 0, 1, 0, 1, 0 },
        { 1, 1, 0, 0, 0, 1, 1, 0 },
        { 2, 1, 1, 0, 0, 2, 1, 0 },
        { 3, 0, 1, 0, 0, 3, 1, 0 },
    };
    QCSG_CHECK(brep_qcsg_live_produce_bool_3cells(ctx, cells_u, 4, 0) == BREP_OK,
               "produce 3-cells UNION");
    QCSG_CHECK(cells_u[0].kept == 0 && cells_u[1].kept == 1 &&
               cells_u[2].kept == 1 && cells_u[3].kept == 1, "UNION truth table");

    BrepQcsgCell cells_i[4] = {
        { 0, 0, 0, 0, 1, 0, 1, 0 },
        { 1, 1, 0, 0, 0, 1, 1, 0 },
        { 2, 1, 1, 0, 0, 2, 1, 0 },
        { 3, 0, 1, 0, 0, 3, 1, 0 },
    };
    QCSG_CHECK(brep_qcsg_live_produce_bool_3cells(ctx, cells_i, 4, 1) == BREP_OK,
               "produce 3-cells INTER");
    QCSG_CHECK(cells_i[0].kept == 0 && cells_i[1].kept == 0 &&
               cells_i[2].kept == 1 && cells_i[3].kept == 0, "INTER truth table");

    BrepQcsgCell cells_d[4] = {
        { 0, 0, 0, 0, 1, 0, 1, 0 },
        { 1, 1, 0, 0, 0, 1, 1, 0 },
        { 2, 1, 1, 0, 0, 2, 1, 0 },
        { 3, 0, 1, 0, 0, 3, 1, 0 },
    };
    QCSG_CHECK(brep_qcsg_live_produce_bool_3cells(ctx, cells_d, 4, 2) == BREP_OK,
               "produce 3-cells DIFF");
    QCSG_CHECK(cells_d[0].kept == 0 && cells_d[1].kept == 1 &&
               cells_d[2].kept == 0 && cells_d[3].kept == 0, "DIFF truth table");
    QCSG_CHECK(brep_qcsg_live_produce_bool_3cells(ctx, cells_d, 4, 3) == BREP_ERR_CERT_FAIL,
               "produce 3-cells bad op fail-close");

    /* 10. Face extraction on UNION (2 surviving boundary faces, 2 dropped internal walls!)
     *   face 0 (surf 0): cell_pos=1, cell_neg=0 (orient_bit=0 -> cw=0, ccw=1) -> kept(1)!=kept(0)
     *   face 1 (surf 1): cell_pos=1, cell_neg=2 (orient_bit=1 -> cw=1, ccw=2) -> internal wall!
     *   face 2 (surf 0): cell_pos=3, cell_neg=2 (orient_bit=0 -> cw=2, ccw=3) -> internal wall!
     *   face 3 (surf 1): cell_pos=3, cell_neg=0 (orient_bit=1 -> cw=3, ccw=0) -> kept(3)!=kept(0)
     */
    BrepQcsgFacePatch patches[4] = {
        { 0, 0, 1, 0, 0, 10, 0, 0 },
        { 1, 1, 1, 2, 1, 11, 0, 0 },
        { 2, 0, 3, 2, 0, 12, 0, 0 },
        { 3, 1, 3, 0, 1, 13, 0, 0 },
    };
    BrepQcsgOutFace out_faces[4];
    BrepQcsgFaceOutBuf fbuf = { out_faces, 1, 0, 0 };
    QCSG_CHECK(brep_qcsg_live_extract_bool_faces(ctx, cells_u, 4, patches, 4, 2, &fbuf) ==
               BREP_ERR_CAPACITY, "extract faces capacity fail-close");
    fbuf.cap = 4;
    QCSG_CHECK(brep_qcsg_live_extract_bool_faces(ctx, cells_u, 4, patches, 4, 2, &fbuf) == BREP_OK,
               "extract faces UNION");
    QCSG_CHECK(fbuf.count == 2 && fbuf.dropped_walls == 2,
               "2 boundary faces + 2 cancelled internal walls");
    QCSG_CHECK(patches[0].on_boundary == 1 && patches[1].on_boundary == 0 &&
               patches[2].on_boundary == 0 && patches[3].on_boundary == 1,
               "patch on_boundary flags exact");

    /* 11. Cellular shell decomposition (k=1 transverse branch -> 1 manifold twin pair) */
    BrepQcsgTwinPair twins[4];
    BrepQcsgTwinBuf tbuf = { twins, 4, 0, 0, 4, 4, 0, 0 };
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, secs, 0, 4, cells_u, patches, &tbuf)
               == BREP_OK, "decompose k=1 transverse branch");
    QCSG_CHECK(tbuf.count == 1 && tbuf.n_bnd_sectors == 2 &&
               twins[0].sec_a == 0 && twins[0].sec_b == 3,
               "transverse twin pair (sec 0 <-> sec 3)");

    /* 11b. Non-manifold pinch (k=2 surviving boundary pairs -> 2 disjoint manifold twin pairs!) */
    BrepQcsgCell pcells[4] = {
        { 0, 0, 0, 0, 1, 0, 1, 0 },
        { 1, 1, 0, 1, 0, 1, 1, 0 },
        { 2, 0, 0, 0, 0, 2, 1, 0 },
        { 3, 0, 1, 1, 0, 3, 1, 0 },
    };
    BrepQcsgFacePatch ppatches[4] = {
        { 0, 0, 1, 0, 0, 20, 1, -1 },
        { 1, 1, 1, 2, 1, 21, 1, -1 },
        { 2, 0, 3, 2, 0, 22, 1, -1 },
        { 3, 1, 3, 0, 1, 23, 1, -1 },
    };
    BrepQcsgTwinPair ptwins[4];
    BrepQcsgTwinBuf ptbuf = { ptwins, 1, 0, 0, 4, 4, 0, 0 };
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, secs, 0, 4, pcells, ppatches, &ptbuf)
               == BREP_ERR_CAPACITY, "pinch k=2 capacity guard");
    ptbuf.cap = 4;
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, secs, 0, 4, pcells, ppatches, &ptbuf)
               == BREP_OK, "decompose k=2 non-manifold pinch");
    QCSG_CHECK(ptbuf.count == 2 && ptbuf.n_bnd_sectors == 4 &&
               ptwins[0].shared_cell == 1 && ptwins[1].shared_cell == 3,
               "k=2 pinch yields 2 disjoint manifold twin pairs on kept cells 1 & 3");

    /* 12 & 13. Branch ring & composite produced graph self-verification */
    BrepQcsgSurf gsurfs[2] = {
        mk_sphere(0, 0, 0, 0, 0, 0, 10),
        mk_cyl(1, 1, 0, 5, 0, 0, 0, 0, 1, 6),
    };
    BrepQcsgBranch gbr[1] = { { 0, 0, 1, 0, 4, 0, 0, 0 } };
    QCSG_CHECK(brep_qcsg_live_verify_branch_ring(ctx, &gbr[0], secs, 4, patches, 4, 4) == BREP_OK,
               "verify_branch_ring OK");
    BrepQcsgGraph graph = {
        gsurfs, 2, gbr, 1, secs, 4, cells_u, 4, patches, 4, 0, 1, 0, 0, 0, 0
    };
    QCSG_CHECK(brep_qcsg_live_verify_produced_graph(ctx, &graph) == BREP_OK,
               "verify_produced_graph OK (complete T2a pipeline)");

    /* 1-bit tamper tests -> fail-closed rejection */
    BrepQcsgCell bad_cells[4];
    memcpy(bad_cells, cells_u, sizeof(cells_u));
    bad_cells[2].kept = 0; /* wrong UNION kept bit */
    BrepQcsgGraph bad_g = graph;
    bad_g.cells = bad_cells;
    QCSG_CHECK(brep_qcsg_live_verify_produced_graph(ctx, &bad_g) == BREP_ERR_CERT_FAIL,
               "graph rejects tampered cell kept bit");

    BrepQcsgFacePatch bad_patches[4];
    memcpy(bad_patches, patches, sizeof(patches));
    bad_patches[1].on_boundary = 1; /* fake internal wall marked boundary */
    bad_g = graph;
    bad_g.patches = bad_patches;
    QCSG_CHECK(brep_qcsg_live_verify_produced_graph(ctx, &bad_g) == BREP_ERR_CERT_FAIL,
               "graph rejects tampered patch on_boundary");

    BrepQcsgSector bad_secs[4];
    memcpy(bad_secs, secs, sizeof(secs));
    BrepQcsgSector sw = bad_secs[0];
    bad_secs[0] = bad_secs[1];
    bad_secs[1] = sw;
    bad_g = graph;
    bad_g.sectors = bad_secs;
    QCSG_CHECK(brep_qcsg_live_verify_produced_graph(ctx, &bad_g) == BREP_ERR_CERT_FAIL,
               "graph rejects unsorted branch ring");
}

static void test_null_and_zero_cap_guards(BrepCtx *ctx) {
    /* [P1-1] NULL-pointer fail-closed guards across ALL 13 brep_qcsg_live_* wrappers */
    BrepQcsgSurf sp = mk_sphere(0, 0, 0, 0, 0, 0, 10);
    BrepQcsgGradOut g;
    BrepQcsgSsiResult r;
    BrepQcsgSector sec = { 0, 0, 0, 1, 0, 1, 0, 0 };
    BrepQcsgBranch br = { 0, 0, 1, 0, 2, 0, 0, 0 };
    BrepQcsgCell cells[2] = {
        { 0, 0, 0, 0, 1, 0, 1, 0 },
        { 1, 1, 0, 1, 0, 1, 1, 0 },
    };
    BrepQcsgFacePatch patches[2] = {
        { 0, 0, 1, 0, 0, 10, 1, -1 },
        { 1, 1, 1, 0, 1, 11, 1, -1 },
    };
    BrepQcsgSector secs[2] = {
        { 0, 0, 0, 1, 0,  1, 0, 0 },
        { 0, 1, 1, 0, 1, -1, 0, 0 },
    };

    QCSG_CHECK(brep_qcsg_live_check_surf(ctx, NULL) == BREP_ERR_CERT_FAIL, "check_surf(NULL)");
    QCSG_CHECK(brep_qcsg_live_eval_surf_sign(ctx, NULL, 0, 0, 0) == BREP_QCSG_EVAL_ERR,
               "eval_surf_sign(NULL)");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, NULL, 0, 0, 0, &g) == BREP_ERR_CERT_FAIL,
               "eval_surf_grad(NULL, out)");
    QCSG_CHECK(brep_qcsg_live_eval_surf_grad(ctx, &sp, 0, 0, 0, NULL) == BREP_ERR_CERT_FAIL,
               "eval_surf_grad(s, NULL)");
    QCSG_CHECK(brep_qcsg_live_point_in_analytic_solid(ctx, NULL, 1, 0, 0, 0) == BREP_QCSG_EVAL_ERR,
               "point_in_analytic_solid(NULL)");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, NULL, &sp, &r) == BREP_ERR_CERT_FAIL,
               "classify_plane_quadric(NULL, q, r)");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &sp, NULL, &r) == BREP_ERR_CERT_FAIL,
               "classify_plane_quadric(pl, NULL, r)");
    QCSG_CHECK(brep_qcsg_live_classify_plane_quadric(ctx, &sp, &sp, NULL) == BREP_ERR_CERT_FAIL,
               "classify_plane_quadric(pl, q, NULL)");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, NULL, &sp, &r) == BREP_ERR_CERT_FAIL,
               "classify_ssi_pair(NULL, sb, r)");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp, NULL, &r) == BREP_ERR_CERT_FAIL,
               "classify_ssi_pair(sa, NULL, r)");
    QCSG_CHECK(brep_qcsg_live_classify_ssi_pair(ctx, &sp, &sp, NULL) == BREP_ERR_CERT_FAIL,
               "classify_ssi_pair(sa, sb, NULL)");
    QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, NULL, &sec) == BREP_QCSG_EVAL_ERR,
               "sector_jet_cmp(NULL, b) == EVAL_ERR");
    QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, &sec, NULL) == BREP_QCSG_EVAL_ERR,
               "sector_jet_cmp(a, NULL) == EVAL_ERR");
    QCSG_CHECK(brep_qcsg_live_sector_jet_cmp(ctx, NULL, NULL) == BREP_QCSG_EVAL_ERR,
               "sector_jet_cmp(NULL, NULL) == EVAL_ERR");
    QCSG_CHECK(brep_qcsg_live_sort_branch_sectors(ctx, NULL, 0, 2, 0) == BREP_ERR_CERT_FAIL,
               "sort_branch_sectors(NULL)");
    QCSG_CHECK(brep_qcsg_live_produce_bool_3cells(ctx, NULL, 2, 0) == BREP_ERR_CERT_FAIL,
               "produce_bool_3cells(NULL)");
    QCSG_CHECK(brep_qcsg_live_extract_bool_faces(ctx, NULL, 2, patches, 2, 2, NULL) ==
               BREP_ERR_CERT_FAIL, "extract_bool_faces(NULL)");
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, NULL, 0, 2, cells, patches, NULL) ==
               BREP_ERR_CERT_FAIL, "decompose_cellular_shells(NULL)");
    QCSG_CHECK(brep_qcsg_live_verify_branch_ring(ctx, NULL, secs, 2, patches, 2, 2) ==
               BREP_ERR_CERT_FAIL, "verify_branch_ring(NULL br)");
    QCSG_CHECK(brep_qcsg_live_verify_branch_ring(ctx, &br, NULL, 2, patches, 2, 2) ==
               BREP_ERR_CERT_FAIL, "verify_branch_ring(NULL secs)");
    QCSG_CHECK(brep_qcsg_live_verify_branch_ring(ctx, &br, secs, 2, NULL, 2, 2) ==
               BREP_ERR_CERT_FAIL, "verify_branch_ring(NULL patches)");
    QCSG_CHECK(brep_qcsg_live_verify_produced_graph(ctx, NULL) == BREP_ERR_CERT_FAIL,
               "verify_produced_graph(NULL)");

    /* [P2-1] {NULL, cap=0} zero-capacity probes vs {NULL, cap>0} fail-closed */
    BrepQcsgFaceOutBuf zfbuf = { NULL, 0ULL, 0ULL, 0ULL };
    QCSG_CHECK(brep_qcsg_live_extract_bool_faces(ctx, cells, 2, patches, 2, 2, &zfbuf) ==
               BREP_ERR_CAPACITY, "extract_bool_faces {NULL, cap=0} returns CAPACITY");
    BrepQcsgFaceOutBuf nfbuf = { NULL, 4ULL, 0ULL, 0ULL };
    QCSG_CHECK(brep_qcsg_live_extract_bool_faces(ctx, cells, 2, patches, 2, 2, &nfbuf) ==
               BREP_ERR_CERT_FAIL, "extract_bool_faces {NULL, cap>0} fails closed");

    BrepQcsgTwinBuf ztbuf = { NULL, 0ULL, 0ULL, 0ULL, 2ULL, 2ULL, 0ULL, 0ULL };
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, secs, 0, 2, cells, patches, &ztbuf) ==
               BREP_ERR_CAPACITY, "decompose {NULL, cap=0} k=1 returns CAPACITY");
    BrepQcsgCell k0_cells[2] = {
        { 0, 0, 0, 0, 1, 0, 1, 0 },
        { 1, 0, 0, 0, 0, 1, 1, 0 },
    };
    BrepQcsgFacePatch k0_patches[2] = {
        { 0, 0, 1, 0, 0, 10, 0, 0 },
        { 1, 1, 1, 0, 1, 11, 0, 0 },
    };
    BrepQcsgTwinBuf zt0 = { NULL, 0ULL, 99ULL, 0ULL, 2ULL, 2ULL, 99ULL, 0ULL };
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, secs, 0, 2, k0_cells, k0_patches,
                                                        &zt0) == BREP_OK &&
               zt0.count == 0ULL && zt0.n_bnd_sectors == 0ULL,
               "decompose {NULL, cap=0} k=0 returns OK with count=0");
    BrepQcsgTwinBuf ntbuf = { NULL, 4ULL, 0ULL, 0ULL, 2ULL, 2ULL, 0ULL, 0ULL };
    QCSG_CHECK(brep_qcsg_live_decompose_cellular_shells(ctx, secs, 0, 2, cells, patches, &ntbuf) ==
               BREP_ERR_CERT_FAIL, "decompose {NULL, cap>0} fails closed");
}

typedef struct {
    char   name[64];
    char   path[512];
    double expected_vol;
    int    expected_solids;
    double rel_tol;
    bool   bop_check;
} QcsgStepCase;

static QcsgStepCase g_qcsg_steps[8];
static int g_n_qcsg_steps = 0;

static BrepNfElem mk_q_nfe(i64 num, i64 den) {
    BrepNfElem e;
    nfe_init(&e, 1u);
    nfe_set_i64(&e, 1u, num, den);
    return e;
}

static void run_curved_step_case(BrepCtx *ctx, const char *step_dir, const char *name,
                                 const BrepShell *a, const BrepShell *b, u64 op,
                                 double exp_vol, double rel_tol) {
    BrepShell out;
    BrepBoolWitness wit;
    BrepCertReport rep;
    brep_shell_init(&out, BREP_NF_Q);
    brep_witness_init(&wit);
    memset(&rep, 0, sizeof(rep));

    u64 before = ctx->x64_stats.qcsg_prod_calls;
    u64 rc = brep_boolean_exec(ctx, &out, &wit, a, b, op);
    QCSG_CHECK(rc == BREP_OK, name);
    QCSG_CHECK(brep_cert_check(ctx, &rep, &wit, &out, a, b) == BREP_OK, name);
    u64 delta = ctx->x64_stats.qcsg_prod_calls - before;
#ifdef BREP_EXPECT_WEAK_UNLINKED
    QCSG_CHECK(delta == 0ULL, "weak-unlinked curved boolean records 0 qcsg_prod_calls");
#else
    QCSG_CHECK(delta > 0ULL, "live curved boolean records >0 qcsg_prod_calls on silicon");
#endif
    if (rc == BREP_OK) {
        double vol = brep_shell_exact_volume(&out);
        double rel = fabs(vol - exp_vol) / (exp_vol > 0.0 ? exp_vol : 1.0);
        printf("  qcsg_step %-26s sheets=%u faces=%u vol=%.6f exp=%.6f rel=%.3e qcsgp=+%llu\n",
               name, out.n_sheets, out.n_faces, vol, exp_vol, rel, (unsigned long long)delta);
        QCSG_CHECK(rel <= rel_tol, name);
        if (step_dir && step_dir[0] != '\0') {
            char spath[512];
            snprintf(spath, sizeof(spath), "%s/%s.step", step_dir, name);
            QCSG_CHECK(brep_export_step_ap214(&out, spath, name) == BREP_OK, name);
            BrepStepVerifyReport srep;
            memset(&srep, 0, sizeof(srep));
            QCSG_CHECK(brep_verify_step_watertight(spath, &out, &srep) == BREP_OK && srep.ok, name);
            if (g_n_qcsg_steps < 8) {
                QcsgStepCase *sc = &g_qcsg_steps[g_n_qcsg_steps++];
                snprintf(sc->name, sizeof(sc->name), "%s", name);
                snprintf(sc->path, sizeof(sc->path), "%s", spath);
                sc->expected_vol = exp_vol;
                sc->expected_solids = 1;
                sc->rel_tol = rel_tol;
                sc->bop_check = true;
            }
        }
    }
    brep_witness_free(&wit);
    brep_shell_free(&out);
}

static void test_live_boolean_exec_curved(BrepCtx *ctx, const char *step_dir) {
    const double pi = 3.14159265358979323846;
    BrepNfElem e0 = mk_q_nfe(0, 1), e1 = mk_q_nfe(1, 1);
    BrepNfElem r5 = mk_q_nfe(5, 1), r6 = mk_q_nfe(6, 1), r8 = mk_q_nfe(8, 1), r10 = mk_q_nfe(10, 1);
    BrepNfElem z12 = mk_q_nfe(12, 1);
    BrepNfElem zm10 = mk_q_nfe(-10, 1), zp10 = mk_q_nfe(10, 1);
    BrepNfElem zm12 = mk_q_nfe(-12, 1), zp12 = mk_q_nfe(12, 1);
    BrepNfElem zm15 = mk_q_nfe(-15, 1), zp15 = mk_q_nfe(15, 1);

    /* Case 1: Box[-10,10]^3 \ CylZ((0,0), R=5, z=[-15,15]) */
    {
        BrepShell box, cyl;
        brep_shell_init(&box, BREP_NF_Q);
        brep_shell_init(&cyl, BREP_NF_Q);
        QCSG_CHECK(brep_make_box_i64(&box, -10, -10, -10, 10, 10, 10) == BREP_OK, "make box");
        QCSG_CHECK(brep_make_cyl_z_nf(&cyl, BREP_NF_Q, e0, e0, zm15, zp15, r5, e1, e0) == BREP_OK,
                   "make cyl5");
        run_curved_step_case(ctx, step_dir, "t2a_box_minus_cyl",
                             &box, &cyl, BREP_OP_DIFFERENCE, 8000.0 - 500.0 * pi, 1e-5);

        /* [P1-2] Tampered witness point off-surface MUST fail closed with BREP_ERR_CERT_FAIL */
        BrepShell bad_out;
        BrepBoolWitness bad_wit;
        brep_shell_init(&bad_out, BREP_NF_Q);
        brep_witness_init(&bad_wit);
        for (u32 fi = 0u; fi < cyl.n_faces; fi++) {
            if (cyl.surfs[cyl.faces[fi].surf_id].kind == BREP_SURF_CYLINDER) {
                nfe_set_i64(&cyl.faces[fi].wit_pt3.x, 1u, 100, 1);
                nfe_set_i64(&cyl.faces[fi].wit_pt3.y, 1u, 0, 1);
                nfe_set_i64(&cyl.faces[fi].wit_pt3.z, 1u, 0, 1);
                break;
            }
        }
        QCSG_CHECK(brep_boolean_exec(ctx, &bad_out, &bad_wit, &box, &cyl, BREP_OP_DIFFERENCE) ==
                   BREP_ERR_CERT_FAIL,
                   "load-bearing witness check rejects off-surface tampered wit_pt3 fail-closed");
        brep_witness_free(&bad_wit);
        brep_shell_free(&bad_out);
        brep_shell_free(&cyl);
        brep_shell_free(&box);
    }

    /* Case 2: Coaxial hollow pipe CylZ(R=10,z=[-10,10]) \ CylZ(R=8,z=[-12,12])
     * Note 8*sqrt(2) = 11.31 > 10 so Tier-0 AABB/IA cannot prune the 4 concentric cyl-cyl
     * pairs; verified x86-64 NativeBRepQuadricCsgProd certifies SSI_EMPTY & prunes all 4! */
    {
        BrepShell c_out, c_in;
        brep_shell_init(&c_out, BREP_NF_Q);
        brep_shell_init(&c_in, BREP_NF_Q);
        QCSG_CHECK(brep_make_cyl_z_nf(&c_out, BREP_NF_Q, e0, e0, zm10, zp10, r10, e1, e0) ==
                   BREP_OK, "make outer cyl10");
        QCSG_CHECK(brep_make_cyl_z_nf(&c_in, BREP_NF_Q, e0, e0, zm12, zp12, r8, e1, e0) ==
                   BREP_OK, "make inner cyl8");
        u64 pruned_before = brep_qcsg_prod_live_pruned_pairs();
        run_curved_step_case(ctx, step_dir, "t2a_cyl_minus_cyl_coax",
                             &c_out, &c_in, BREP_OP_DIFFERENCE, 720.0 * pi, 1e-5);
        u64 pruned_delta = brep_qcsg_prod_live_pruned_pairs() - pruned_before;
        QCSG_CHECK(pruned_delta >= 4ULL,
                   "load-bearing SSI_EMPTY prunes >= 4 concentric cyl-cyl candidate pairs");
        brep_shell_free(&c_in);
        brep_shell_free(&c_out);
    }

    /* Case 3: Pythagorean napkin ring Sphere(R=10) \ CylZ(R=6,z=[-12,12]) -> 4/3*pi*8^3 */
    {
        BrepShell sph, cyl;
        brep_shell_init(&sph, BREP_NF_Q);
        brep_shell_init(&cyl, BREP_NF_Q);
        QCSG_CHECK(brep_make_sphere_nf(&sph, BREP_NF_Q, e0, e0, e0, r10) == BREP_OK, "make sph10");
        QCSG_CHECK(brep_make_cyl_z_nf(&cyl, BREP_NF_Q, e0, e0, zm12, zp12, r6, e1, e0) == BREP_OK,
                   "make napkin cyl6");
        run_curved_step_case(ctx, step_dir, "t2a_sph_minus_cyl_coax",
                             &sph, &cyl, BREP_OP_DIFFERENCE, (4.0 / 3.0) * pi * 512.0, 1e-5);
        brep_shell_free(&cyl);
        brep_shell_free(&sph);
    }

    /* Case 4: Pythagorean intersecting spheres S((0,0,0),10) U S((0,0,12),10) -> 7168*pi/3
     * Exact latitude intersection circle at z=6, r=8 (exact AP214 CIRCLE edge!) */
    {
        BrepShell s1, s2;
        brep_shell_init(&s1, BREP_NF_Q);
        brep_shell_init(&s2, BREP_NF_Q);
        QCSG_CHECK(brep_make_sphere_nf(&s1, BREP_NF_Q, e0, e0, e0, r10) == BREP_OK, "make sph A");
        QCSG_CHECK(brep_make_sphere_nf(&s2, BREP_NF_Q, e0, e0, z12, r10) == BREP_OK, "make sph B");
        run_curved_step_case(ctx, step_dir, "t2a_sph_union_sph",
                             &s1, &s2, BREP_OP_UNION, (7168.0 / 3.0) * pi, 1e-5);
        brep_shell_free(&s2);
        brep_shell_free(&s1);
    }

    if (step_dir && step_dir[0] != '\0' && g_n_qcsg_steps > 0) {
        char mpath[512];
        snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
        FILE *fp = fopen(mpath, "w");
        QCSG_CHECK(fp != NULL, "open t2a STEP manifest");
        if (fp) {
            fprintf(fp, "{\n  \"cases\": [\n");
            for (int i = 0; i < g_n_qcsg_steps; i++) {
                fprintf(fp,
                        "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12g, "
                        "\"expected_solids\": %d, \"rel_tol\": %.3g, \"bop_check\": %s}%s\n",
                        g_qcsg_steps[i].name, g_qcsg_steps[i].path,
                        g_qcsg_steps[i].expected_vol, g_qcsg_steps[i].expected_solids,
                        g_qcsg_steps[i].rel_tol,
                        g_qcsg_steps[i].bop_check ? "true" : "false",
                        (i + 1 < g_n_qcsg_steps) ? "," : "");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
    }

    nfe_clear(&e0); nfe_clear(&e1); nfe_clear(&r5); nfe_clear(&r6); nfe_clear(&r8); nfe_clear(&r10);
    nfe_clear(&z12); nfe_clear(&zm10); nfe_clear(&zp10);
    nfe_clear(&zm12); nfe_clear(&zp12); nfe_clear(&zm15); nfe_clear(&zp15);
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
    brep_qcsg_prod_reset_x64_stats();

#ifdef BREP_EXPECT_WEAK_UNLINKED
    QCSG_CHECK(!brep_qcsg_x64_available(), "weak-unlinked mode reports x64_available == false");
#else
    QCSG_CHECK(brep_qcsg_x64_available(), "strong-linked mode reports x64_available == true");
#endif

    test_surfaces_and_eval(&ctx);
    test_ssi_classification(&ctx);
    test_sector_sort_cells_faces_cellular_graph(&ctx);
    test_null_and_zero_cap_guards(&ctx);
    test_live_boolean_exec_curved(&ctx, step_dir);

#ifdef BREP_EXPECT_WEAK_UNLINKED
    QCSG_CHECK(ctx.x64_stats.qcsg_prod_calls == 0ULL, "weak-unlinked qcsg_prod_calls == 0");
    QCSG_CHECK(brep_qcsg_prod_live_calls() == 0ULL, "weak-unlinked atomic calls == 0");
#else
    QCSG_CHECK(ctx.x64_stats.qcsg_prod_calls >= 60ULL, "strong-linked qcsg_prod_calls >= 60");
    QCSG_CHECK(brep_x64_stats_distinct(&ctx.x64_stats) >= 13u,
               "all 13 distinct qcsg symbols tracked in fn_mask_hi");
    QCSG_CHECK(brep_qcsg_prod_live_calls() == ctx.x64_stats.qcsg_prod_calls,
               "atomic counter matches ctx.x64_stats.qcsg_prod_calls");
#endif

    char sbuf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, sbuf, sizeof(sbuf));
    printf("T2a NativeBRepQuadricCsgProd E2E (%s): pass=%d fail=%d pruned=%llu | %s\n",
#ifdef BREP_EXPECT_WEAK_UNLINKED
           "C11-parity/unlinked",
#else
           "verified-x64-silicon",
#endif
           g_pass, g_fail, (unsigned long long)brep_qcsg_prod_live_pruned_pairs(), sbuf);
    return (g_fail == 0) ? 0 : 1;
}
