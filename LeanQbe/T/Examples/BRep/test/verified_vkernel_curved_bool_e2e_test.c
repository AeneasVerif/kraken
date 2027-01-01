/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage P3a — Live Silicon E2E & Guard-Page Verification Suite for
 * `NativeBRepVKernelCurvedBool` (`9` exported pure-GPR symbols, `<= std3`,
 * `0 sorry`, `0` relocations):
 *   1. Layer 1 (`plane_quadric_conic`):
 *      - `Plane ∩ Cylinder`: circle, tilted (3,4,5) ellipse, 2 parallel lines, 1 line, empty
 *      - `Plane ∩ Cone`: circle, ellipse, parabola, hyperbola, point, line, pair of lines
 *      - `Plane ∩ Sphere`: circle, point, empty
 *      - Exact 128-bit conic algebraic identity Q(u,v) == F_Q(o_P + u*U_P + v*V_P)
 *   2. Layer 2 (`eval_surf_val_q`, `eval_surf_sign_q`, `certify_curve_on_pair`):
 *      - All 5 analytic surfaces (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`)
 *      - Exact conic curves (`tol=0`) + `Cyl ⊕ Cyl` (Steinmetz) & `Cone ⊕ Cyl` & `Torus ⊕ Plane`
 *      - Fail-closed off-surface / duplicate-sample / bad-bounds probes
 *   3. Layer 3 (`classify_csg_q`, `lift_uv_and_classify_cells`, `select_bool_faces`,
 *      `verify_curved_stitch`):
 *      - All 5 Weierstrass UV charts lifted & classified against multi-node CSG DAGs
 *      - Full 3 x 4 x 2 Boolean selection truth table (zero coincident double-emission)
 *      - Multi-shell BFS stitch verification (1-shell, 2-shell, 3-shell) + fail-closed probes
 *   4. Live `mprotect(..., PROT_NONE)` guard-page OOB probes on ALL 9 exported symbols
 *      + weak-link unlinked NULL check.
 */

#define _GNU_SOURCE
#include "brep_vkernel_curved_bool_proto.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t  i64;

static int g_pass = 0;
static int g_fail = 0;

static void check(bool cond, const char *msg) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", msg);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", msg);
    }
}

#if defined(BREP_EXPECT_WEAK_UNLINKED)
int main(void) {
    printf("=== Stage P3a NativeBRepVKernelCurvedBool Weak-Link Unlinked Check ===\n");
    check(leanqbe_brep_vkcb_check_surf == NULL, "weak check_surf == NULL");
    check(leanqbe_brep_vkcb_plane_quadric_conic == NULL, "weak plane_quadric_conic == NULL");
    check(leanqbe_brep_vkcb_eval_surf_val_q == NULL, "weak eval_surf_val_q == NULL");
    check(leanqbe_brep_vkcb_eval_surf_sign_q == NULL, "weak eval_surf_sign_q == NULL");
    check(leanqbe_brep_vkcb_certify_curve_on_pair == NULL, "weak certify_curve_on_pair == NULL");
    check(leanqbe_brep_vkcb_classify_csg_q == NULL, "weak classify_csg_q == NULL");
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells == NULL,
          "weak lift_uv_and_classify_cells == NULL");
    check(leanqbe_brep_vkcb_select_bool_faces == NULL, "weak select_bool_faces == NULL");
    check(leanqbe_brep_vkcb_verify_curved_stitch == NULL, "weak verify_curved_stitch == NULL");
    printf("Weak-link summary: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#else

static __int128 i128_of(BrepVkabI128 x) {
    return (__int128)((((unsigned __int128)(uint64_t)x.hi) << 64) | (unsigned __int128)x.lo);
}

static BrepVkabSurf make_surf_std(u32 id, u32 kind, i64 cx, i64 cy, i64 cz, i64 r1, i64 r2) {
    BrepVkabSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = kind;
    s.frame_scale = 1ULL;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = 1; s.uy = 0; s.uz = 0;
    s.vx = 0; s.vy = 1; s.vz = 0;
    s.wx = 0; s.wy = 0; s.wz = 1;
    s.r1 = r1; s.r2 = r2;
    return s;
}

static BrepVkabSurf make_plane_frame(u32 id, u64 sc, i64 cx, i64 cy, i64 cz,
                                     i64 ux, i64 uy, i64 uz,
                                     i64 vx, i64 vy, i64 vz,
                                     i64 wx, i64 wy, i64 wz) {
    BrepVkabSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = BREP_VKAB_SURF_PLANE;
    s.frame_scale = sc;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = ux; s.uy = uy; s.uz = uz;
    s.vx = vx; s.vy = vy; s.vz = vz;
    s.wx = wx; s.wy = wy; s.wz = wz;
    return s;
}

static __int128 eval_conic_int(const BrepVkcbConic2D *c, i64 u, i64 v) {
    __int128 U = u, V = v;
    return i128_of(c->a) * U * U + i128_of(c->b) * U * V + i128_of(c->c) * V * V +
           i128_of(c->d) * U + i128_of(c->e) * V + i128_of(c->f);
}

static void verify_conic_identity(const BrepVkabSurf *pl, const BrepVkabSurf *q,
                                  const BrepVkcbConic2D *c, const char *label) {
    bool all_ok = true;
    for (i64 u = -2; u <= 2; u++) {
        for (i64 v = -2; v <= 2; v++) {
            i64 px = pl->cx + u * pl->ux + v * pl->vx;
            i64 py = pl->cy + u * pl->uy + v * pl->vy;
            i64 pz = pl->cz + u * pl->uz + v * pl->vz;
            BrepVkcbEvalOut ev;
            u64 rc = leanqbe_brep_vkcb_eval_surf_val_q(q, px, py, pz, 1ULL, &ev);
            if (rc != BREP_VKCB_OK || i128_of(ev.val) != eval_conic_int(c, u, v)) {
                all_ok = false;
            }
        }
    }
    check(all_ok, label);
}

/* Guard-page helper: allocate [RW page ... | PROT_NONE guard page] with buffer flush at end. */
typedef struct {
    void  *base;
    size_t map_len;
    void  *ptr;
} GuardBuf;

static GuardBuf guard_alloc(size_t nbytes) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096U;
    size_t data_pages = (nbytes + page - 1U) / page;
    if (data_pages == 0U) data_pages = 1U;
    size_t total = (data_pages + 1U) * page;
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    if (mprotect((char *)base + data_pages * page, page, PROT_NONE) != 0) {
        perror("mprotect");
        exit(2);
    }
    size_t aligned = (nbytes + 15U) & ~(size_t)15U;
    void *ptr = (char *)base + data_pages * page - aligned;
    GuardBuf g = { base, total, ptr };
    return g;
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.map_len);
}

/* ============================================================================
 * Test 1: Layer 1 — Plane-Quadric Conic Classification (Cyl, Cone, Sphere)
 * ============================================================================ */
static void test_layer1_conics(void) {
    printf("[1] Layer 1: Plane-Quadric Conic Classification & Algebraic Identity\n");
    BrepVkcbConic2D c;

    /* 1a. Plane ∩ Cylinder: circle, tilted (3,4,5) ellipse, 2 lines, 1 line, empty */
    BrepVkabSurf cyl = make_surf_std(1, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 10, 0);
    BrepVkabSurf pl_horiz = make_plane_frame(0, 1, 0, 0, 5, 1,0,0, 0,1,0, 0,0,1);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_horiz, &cyl, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_CIRCLE && c.disc_sgn == -1 && c.flags == 1ULL,
          "Plane ∩ Cyl perpendicular -> CIRCLE");
    verify_conic_identity(&pl_horiz, &cyl, &c, "Plane ∩ Cyl circle exact 25-pt identity");

    BrepVkabSurf pl_tilt = make_plane_frame(0, 5, 0, 0, 0, 4,0,-3, 0,5,0, 3,0,4);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_tilt, &cyl, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_ELLIPSE && c.disc_sgn == -1 && c.flags == 1ULL,
          "Tilted (3,4,5) Plane ∩ Cyl -> ELLIPSE");
    verify_conic_identity(&pl_tilt, &cyl, &c, "Tilted Plane ∩ Cyl ellipse exact 25-pt identity");

    BrepVkabSurf pl_v_in = make_plane_frame(0, 1, 6, 0, 0, 0,1,0, 0,0,1, 1,0,0);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_v_in, &cyl, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_PAIR_OF_LINES && c.disc_sgn == 0 && c.flags == 0ULL,
          "Parallel secant Plane (x=6) ∩ Cyl(R=10) -> PAIR_OF_LINES");
    verify_conic_identity(&pl_v_in, &cyl, &c, "Plane ∩ Cyl 2-lines exact identity");

    BrepVkabSurf pl_v_tan = make_plane_frame(0, 1, 10, 0, 0, 0,1,0, 0,0,1, 1,0,0);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_v_tan, &cyl, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_LINE && c.disc_sgn == 0 && c.flags == 0ULL,
          "Parallel tangent Plane (x=10) ∩ Cyl(R=10) -> LINE");

    BrepVkabSurf pl_v_out = make_plane_frame(0, 1, 12, 0, 0, 0,1,0, 0,0,1, 1,0,0);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_v_out, &cyl, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_EMPTY && c.disc_sgn == 0 && c.flags == 0ULL,
          "Parallel disjoint Plane (x=12) ∩ Cyl(R=10) -> EMPTY");

    /* 1b. Plane ∩ Cone: circle, ellipse, parabola, hyperbola, point, line, pair of lines */
    BrepVkabSurf cone = make_surf_std(2, BREP_VKAB_SURF_CONE, 0, 0, 0, 3, 4); /* r1=3, r2=4 */
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_horiz, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_CIRCLE && c.disc_sgn == -1 && c.flags == 1ULL,
          "Horizontal Plane (z=5) ∩ Cone(3,4) -> CIRCLE");
    verify_conic_identity(&pl_horiz, &cone, &c, "Plane ∩ Cone circle exact identity");

    /* Cone(3,4): generator slope r1/r2 = 3/4. Normal (3,0,4) has r2*nz = 16 > r1*nx = 9 -> ELLIPSE */
    BrepVkabSurf pl_cone_ell = make_plane_frame(0, 5, 0, 0, 5, 4,0,-3, 0,5,0, 3,0,4);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_cone_ell, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_ELLIPSE && c.disc_sgn == -1 && c.flags == 1ULL,
          "Tilted Plane (W=(3,0,4), z=5) ∩ Cone(3,4) -> ELLIPSE");
    verify_conic_identity(&pl_cone_ell, &cone, &c, "Plane ∩ Cone ellipse exact identity");

    /* Normal (4,0,3) has r2*nz = 12 == r1*nx = 12 -> PARABOLA! */
    BrepVkabSurf pl_cone_par = make_plane_frame(0, 5, 0, 0, 5, 3,0,-4, 0,5,0, 4,0,3);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_cone_par, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_PARABOLA && c.disc_sgn == 0 && c.flags == 1ULL,
          "Generator-parallel Plane (W=(4,0,3), z=5) ∩ Cone(3,4) -> PARABOLA");
    verify_conic_identity(&pl_cone_par, &cone, &c, "Plane ∩ Cone parabola exact identity");

    /* Vertical plane x=5 -> HYPERBOLA */
    BrepVkabSurf pl_cone_hyp = make_plane_frame(0, 1, 5, 0, 0, 0,1,0, 0,0,1, 1,0,0);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_cone_hyp, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_HYPERBOLA && c.disc_sgn == 1 && c.flags == 1ULL,
          "Vertical Plane (x=5) ∩ Cone(3,4) -> HYPERBOLA");
    verify_conic_identity(&pl_cone_hyp, &cone, &c, "Plane ∩ Cone hyperbola exact identity");

    /* Through-apex degenerate cone sections */
    BrepVkabSurf pl_apex_pt = make_plane_frame(0, 1, 0, 0, 0, 1,0,0, 0,1,0, 0,0,1);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_apex_pt, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_POINT && c.disc_sgn == -1 && c.flags == 0ULL,
          "Apex horizontal Plane ∩ Cone -> POINT");

    BrepVkabSurf pl_apex_ln = make_plane_frame(0, 5, 0, 0, 0, 3,0,-4, 0,5,0, 4,0,3);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_apex_ln, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_LINE && c.disc_sgn == 0 && c.flags == 0ULL,
          "Apex tangent Plane ∩ Cone -> LINE");

    BrepVkabSurf pl_apex_2l = make_plane_frame(0, 1, 0, 0, 0, 0,1,0, 0,0,1, 1,0,0);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_apex_2l, &cone, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_PAIR_OF_LINES && c.disc_sgn == 1 && c.flags == 0ULL,
          "Apex vertical Plane ∩ Cone -> PAIR_OF_LINES");

    /* 1c. Plane ∩ Sphere: circle, point, empty */
    BrepVkabSurf sph = make_surf_std(3, BREP_VKAB_SURF_SPHERE, 0, 0, 0, 10, 0);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_horiz, &sph, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_CIRCLE && c.disc_sgn == -1 && c.flags == 1ULL,
          "Plane (z=5) ∩ Sphere(R=10) -> CIRCLE");
    verify_conic_identity(&pl_horiz, &sph, &c, "Plane ∩ Sphere circle exact identity");

    BrepVkabSurf pl_sph_tan = make_plane_frame(0, 1, 0, 0, 10, 1,0,0, 0,1,0, 0,0,1);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_sph_tan, &sph, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_POINT && c.disc_sgn == -1 && c.flags == 0ULL,
          "Tangent Plane (z=10) ∩ Sphere(R=10) -> POINT");

    BrepVkabSurf pl_sph_out = make_plane_frame(0, 1, 0, 0, 15, 1,0,0, 0,1,0, 0,0,1);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_sph_out, &sph, &c) == BREP_VKCB_OK &&
          c.kind == BREP_VKCB_CONIC_EMPTY && c.disc_sgn == -1 && c.flags == 0ULL,
          "Disjoint Plane (z=15) ∩ Sphere(R=10) -> EMPTY");

    /* Fail-closed checks */
    BrepVkabSurf torus = make_surf_std(4, BREP_VKAB_SURF_TORUS, 0, 0, 0, 10, 3);
    check(leanqbe_brep_vkcb_plane_quadric_conic(&pl_horiz, &torus, &c) == BREP_VKCB_ERR_DEGENERATE,
          "Plane ∩ Torus rejected by plane_quadric_conic (rc=3)");
    check(leanqbe_brep_vkcb_plane_quadric_conic(&cyl, &sph, &c) == BREP_VKCB_ERR_DEGENERATE,
          "Non-plane first arg rejected (rc=3)");
    check(leanqbe_brep_vkcb_plane_quadric_conic(NULL, &sph, &c) == BREP_VKCB_ERR_DEGENERATE,
          "NULL pl rejected (rc=3)");
}

/* ============================================================================
 * Test 2: Layer 2 — 5-Surface Rational Evaluator & 25-Pair Curve Certifier
 * ============================================================================ */
static void test_layer2_curves(void) {
    printf("[2] Layer 2: 5-Surface Rational Evaluator & Curve Residual Certification\n");
    BrepVkabSurf pl    = make_surf_std(0, BREP_VKAB_SURF_PLANE, 0, 0, 0, 0, 0);
    BrepVkabSurf cyl   = make_surf_std(1, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 5, 0);
    BrepVkabSurf cone  = make_surf_std(2, BREP_VKAB_SURF_CONE, 0, 0, 0, 3, 4);
    BrepVkabSurf sph   = make_surf_std(3, BREP_VKAB_SURF_SPHERE, 0, 0, 0, 5, 0);
    BrepVkabSurf torus = make_surf_std(4, BREP_VKAB_SURF_TORUS, 0, 0, 0, 10, 3);

    BrepVkcbEvalOut ev;
    check(leanqbe_brep_vkcb_eval_surf_val_q(&pl, 0, 0, -3, 2, &ev) == BREP_VKCB_OK &&
          ev.sign == -1 && ev.q_scale == 2 && i128_of(ev.val) == -3,
          "eval_surf_val_q Plane exact rational (-3/2)");
    check(leanqbe_brep_vkcb_eval_surf_val_q(&cyl, 6, 8, 10, 2, &ev) == BREP_VKCB_OK &&
          ev.sign == 0 && ev.q_scale == 4 && i128_of(ev.val) == 0,
          "eval_surf_val_q Cylinder on-surface (3,4,5) at q=2");
    check(leanqbe_brep_vkcb_eval_surf_val_q(&cone, 3, 0, 4, 1, &ev) == BREP_VKCB_OK &&
          ev.sign == 0 && i128_of(ev.val) == 0,
          "eval_surf_val_q Cone(3,4) on-surface (3,0,4)");
    check(leanqbe_brep_vkcb_eval_surf_val_q(&sph, 0, 3, 4, 1, &ev) == BREP_VKCB_OK &&
          ev.sign == 0 && i128_of(ev.val) == 0,
          "eval_surf_val_q Sphere(5) on-surface (0,3,4)");
    check(leanqbe_brep_vkcb_eval_surf_val_q(&torus, 13, 0, 0, 1, &ev) == BREP_VKCB_OK &&
          ev.sign == 0 && ev.q_scale == 1 && i128_of(ev.val) == 0,
          "eval_surf_val_q Torus(10,3) on-surface outer equator (13,0,0)");
    check(leanqbe_brep_vkcb_eval_surf_val_q(&torus, 10, 0, 0, 1, &ev) == BREP_VKCB_OK &&
          ev.sign == -1,
          "eval_surf_val_q Torus(10,3) inside tube (10,0,0)");

    /* Steinmetz orthogonal Cyl ⊕ Cyl: x^2+y^2=25 and y^2+z^2=25 -> exact rational points (x=±z) */
    BrepVkabSurf cyl_x = make_surf_std(10, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 5, 0);
    cyl_x.ux = 0; cyl_x.uy = 1; cyl_x.uz = 0;
    cyl_x.vx = 0; cyl_x.vy = 0; cyl_x.vz = 1;
    cyl_x.wx = 1; cyl_x.wy = 0; cyl_x.wz = 0;
    BrepVkcbCurveSample steinmetz_pts[4] = {
        {  5, 0,  5, 1 },
        {  4, 3,  4, 1 },
        {  3, 4,  3, 1 },
        {  0, 5,  0, 1 }
    };
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&cyl, &cyl_x, steinmetz_pts, 4, 0, 1)
          == BREP_VKCB_OK,
          "Steinmetz Cyl ⊕ Cyl exact curve certified (tol=0)");

    /* Cone(3,4) ∩ Cyl(R=3) -> horizontal circle z=4, x^2+y^2=9 (exact rational points q=5) */
    BrepVkabSurf cyl3 = make_surf_std(11, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 3, 0);
    BrepVkcbCurveSample cone_cyl_pts[3] = {
        { 15,  0, 20, 5 },
        {  9, 12, 20, 5 },
        {  0, 15, 20, 5 }
    };
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&cone, &cyl3, cone_cyl_pts, 3, 0, 1)
          == BREP_VKCB_OK,
          "Cone ⊕ Cyl exact circle curve certified at q=5 (tol=0)");

    /* Torus(10,3) ∩ Plane(z=0) -> outer equator circle R=13 (approx + exact) */
    BrepVkcbCurveSample torus_pl_pts[3] = {
        { 13,  0, 0, 1 },
        { 12,  5, 0, 1 },
        {  5, 12, 0, 1 }
    };
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&torus, &pl, torus_pl_pts, 3, 0, 1)
          == BREP_VKCB_OK,
          "Torus ⊕ Plane exact outer circle certified (tol=0)");

    /* Approximate B-spline sample with tight rational tolerance (tol = 1/100) */
    BrepVkcbCurveSample approx_pts[2] = {
        { 500, 0, 0, 100 },
        { 500, 1, 0, 100 } /* x^2+y^2-25 = 1/10000 <= 1/100 */
    };
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&cyl, &pl, approx_pts, 2, 1, 100)
          == BREP_VKCB_OK,
          "Approximate rational B-spline sample certified within tol=1/100");
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&cyl, &pl, approx_pts, 2, 0, 1)
          == BREP_VKCB_ERR_CERT_FAIL,
          "Approximate sample rejected at tol=0 (rc=6)");

    /* Duplicate consecutive sample rejected */
    BrepVkcbCurveSample dup_pts[2] = {
        { 5, 0, 0, 1 },
        { 10, 0, 0, 2 } /* equal rational point (5, 0, 0)! */
    };
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&cyl, &pl, dup_pts, 2, 0, 1)
          == BREP_VKCB_ERR_CERT_FAIL,
          "Duplicate rational consecutive sample rejected (rc=6)");

    /* eval_surf_sign_q with inward = 1 (and fail-closed inward = 2) */
    check(leanqbe_brep_vkcb_eval_surf_sign_q(&cyl, 0, 0, 0, 1, 0) == -1 &&
          leanqbe_brep_vkcb_eval_surf_sign_q(&cyl, 0, 0, 0, 1, 1) == 1 &&
          leanqbe_brep_vkcb_eval_surf_sign_q(&cyl, 10, 0, 0, 1, 1) == -1 &&
          leanqbe_brep_vkcb_eval_surf_sign_q(&cyl, 5, 0, 0, 1, 1) == 0 &&
          leanqbe_brep_vkcb_eval_surf_sign_q(&cyl, 0, 0, 0, 1, 2) == BREP_VKCB_EVAL_ERR,
          "eval_surf_sign_q inward=1 flip (inside->+1, outside->-1, on->0) & inward=2 err");

    /* Non-unit frame_scale = 5 on eval_surf_val_q & certify_curve_on_pair */
    BrepVkabSurf pl_s5 = make_plane_frame(20, 5, 0, 0, 0, 4,0,-3, 0,5,0, 3,0,4);
    BrepVkabSurf cyl_s5 = pl_s5;
    cyl_s5.surf_id = 21;
    cyl_s5.kind = BREP_VKAB_SURF_CYLINDER;
    cyl_s5.r1 = 5;
    check(leanqbe_brep_vkcb_eval_surf_val_q(&pl_s5, 3, 0, 4, 1, &ev) == BREP_VKCB_OK &&
          ev.sign == 1 && i128_of(ev.val) == 25 && ev.q_scale == 1,
          "eval_surf_val_q non-unit frame_scale=5 Plane (3,0,4) -> val=25, sign=+1");
    check(leanqbe_brep_vkcb_eval_surf_val_q(&cyl_s5, 4, 0, -3, 1, &ev) == BREP_VKCB_OK &&
          ev.sign == 0 && i128_of(ev.val) == 0 && ev.q_scale == 1,
          "eval_surf_val_q non-unit frame_scale=5 Cylinder on-surface (4,0,-3)");
    BrepVkcbCurveSample s5_pts[2] = {
        { 4, 0, -3, 1 },
        { 0, 5,  0, 1 }
    };
    check(leanqbe_brep_vkcb_certify_curve_on_pair(&pl_s5, &cyl_s5, s5_pts, 2, 0, 1)
          == BREP_VKCB_OK,
          "certify_curve_on_pair non-unit frame_scale=5 Plane ⊕ Cylinder exact (tol=0)");
}

/* ============================================================================
 * Test 3: Layer 3 — UV Lift+Classify, Boolean Selection, & Curved Stitch BFS
 * ============================================================================ */
static void test_layer3_cells_select_stitch(void) {
    printf("[3] Layer 3: UV Lift+Classify, Boolean Face Selection, & Curved Stitch BFS\n");

    /* Target solid: Sphere centered at (0,0,0) with R=10 (single CSG leaf node). */
    BrepVkabSurf sph10 = make_surf_std(0, BREP_VKAB_SURF_SPHERE, 0, 0, 0, 10, 0);
    BrepVkabCsgNode sph_node;
    memset(&sph_node, 0, sizeof(sph_node));
    sph_node.op = BREP_VKAB_CSG_LEAF;
    sph_node.left_idx = 0;
    sph_node.right_idx = 0;
    BrepVkabSolidDesc sol_sph = { &sph10, 1, &sph_node, 1 };

    i64 scr_buf[16];
    BrepVkcbCsgScratch scr = { scr_buf, 16 };
    i64 out_cls[4];

    /* 3a. Lift & classify on Plane z=0: (0,0) INSIDE, (10,0) ON, (15,0) OUTSIDE */
    BrepVkabSurf pl0 = make_surf_std(1, BREP_VKAB_SURF_PLANE, 0, 0, 0, 0, 0);
    BrepVkcbUvCell pl_cells[3] = {
        {  0, 0, 1, 0 },
        { 10, 0, 1, 1 },
        { 15, 0, 1, 2 }
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&pl0, &sol_sph, pl_cells, 3, out_cls, &scr)
          == BREP_VKCB_OK && out_cls[0] == -1 && out_cls[1] == 0 && out_cls[2] == 1,
          "Plane UV lift+classify against Sphere(10): [-1, 0, +1]");

    /* 3b. Lift & classify on Cylinder(R=6): v=0 -> (6,0,0) INSIDE, v=8 -> (6,0,8) ON, v=12 -> OUTSIDE */
    BrepVkabSurf cyl6 = make_surf_std(2, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 6, 0);
    BrepVkcbUvCell cyl_cells[3] = {
        { 0,  0, 1, 0 },
        { 0,  8, 1, 1 },
        { 0, 12, 1, 2 }
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&cyl6, &sol_sph, cyl_cells, 3, out_cls, &scr)
          == BREP_VKCB_OK && out_cls[0] == -1 && out_cls[1] == 0 && out_cls[2] == 1,
          "Cylinder UV Weierstrass lift+classify against Sphere(10): [-1, 0, +1]");

    /* 3c. Lift & classify on Cone(3,4): v=1 -> (3,0,4) INSIDE, v=2 -> (6,0,8) ON, v=3 -> OUTSIDE */
    BrepVkabSurf cone34 = make_surf_std(3, BREP_VKAB_SURF_CONE, 0, 0, 0, 3, 4);
    BrepVkcbUvCell cone_cells[3] = {
        { 0, 1, 1, 0 },
        { 0, 2, 1, 1 },
        { 0, 3, 1, 2 }
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&cone34, &sol_sph, cone_cells, 3, out_cls, &scr)
          == BREP_VKCB_OK && out_cls[0] == -1 && out_cls[1] == 0 && out_cls[2] == 1,
          "Cone UV Weierstrass lift+classify against Sphere(10): [-1, 0, +1]");

    /* 3d. Lift & classify on Sphere(R=5, cx=8): u=0,v=0 -> (8,0,5) INSIDE(89<100); u=1,v=0 -> (13,0,0) OUTSIDE */
    BrepVkabSurf sph5 = make_surf_std(4, BREP_VKAB_SURF_SPHERE, 8, 0, 0, 5, 0);
    BrepVkcbUvCell sph_cells[2] = {
        { 0, 0, 1, 0 },
        { 1, 0, 1, 1 }
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&sph5, &sol_sph, sph_cells, 2, out_cls, &scr)
          == BREP_VKCB_OK && out_cls[0] == -1 && out_cls[1] == 1,
          "Sphere UV stereographic lift+classify against Sphere(10): [-1, +1]");

    /* 3e. Lift & classify on Torus(R=8, r=3): (u=0,v=0)->(11,0,0) OUTSIDE; (u=0,v=1)->(8,0,3) INSIDE(73<100) */
    BrepVkabSurf tor83 = make_surf_std(5, BREP_VKAB_SURF_TORUS, 0, 0, 0, 8, 3);
    BrepVkcbUvCell tor_cells[2] = {
        { 0, 0, 1, 0 },
        { 0, 1, 1, 1 }
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&tor83, &sol_sph, tor_cells, 2, out_cls, &scr)
          == BREP_VKCB_OK && out_cls[0] == 1 && out_cls[1] == -1,
          "Torus UV Weierstrass lift+classify against Sphere(10): [+1, -1]");

    /* Capacity error check */
    BrepVkcbCsgScratch scr_small = { scr_buf, 0 };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&pl0, &sol_sph, pl_cells, 3, out_cls, &scr_small)
          == BREP_VKCB_ERR_CAPACITY,
          "lift_uv_and_classify_cells capacity check (rc=5)");

    /* 3f. select_bool_faces full truth table */
    BrepVkcbCellClass ca[4] = {
        {0, BREP_VKCB_CLS_INSIDE}, {1, BREP_VKCB_CLS_OUTSIDE},
        {2, BREP_VKCB_CLS_COINC_SAME}, {3, BREP_VKCB_CLS_COINC_OPP}
    };
    BrepVkcbCellClass cb[4] = {
        {0, BREP_VKCB_CLS_INSIDE}, {1, BREP_VKCB_CLS_OUTSIDE},
        {2, BREP_VKCB_CLS_COINC_SAME}, {3, BREP_VKCB_CLS_COINC_OPP}
    };
    u64 fa[4], fb[4];
    BrepVkcbSideBuf sa = { ca, 4, fa, 0 };
    BrepVkcbSideBuf sb = { cb, 4, fb, 0 };

    check(leanqbe_brep_vkcb_select_bool_faces(BREP_VKCB_OP_UNION, &sa, &sb) == BREP_VKCB_OK &&
          fa[0] == 0 && fa[1] == 1 && fa[2] == 1 && fa[3] == 0 &&
          fb[0] == 0 && fb[1] == 1 && fb[2] == 0 && fb[3] == 0,
          "select_bool_faces UNION exact flags & zero coincident double-emit");
    check(leanqbe_brep_vkcb_select_bool_faces(BREP_VKCB_OP_INTER, &sa, &sb) == BREP_VKCB_OK &&
          fa[0] == 1 && fa[1] == 0 && fa[2] == 1 && fa[3] == 0 &&
          fb[0] == 1 && fb[1] == 0 && fb[2] == 0 && fb[3] == 0,
          "select_bool_faces INTER exact flags & zero coincident double-emit");
    check(leanqbe_brep_vkcb_select_bool_faces(BREP_VKCB_OP_DIFF, &sa, &sb) == BREP_VKCB_OK &&
          fa[0] == 0 && fa[1] == 1 && fa[2] == 0 && fa[3] == 1 &&
          fb[0] == 3 && fb[1] == 0 && fb[2] == 0 && fb[3] == 0,
          "select_bool_faces DIFF exact flags (B-inside KEEP|FLIP=3, COINC_OPP A=1 B=0)");
    check(leanqbe_brep_vkcb_select_bool_faces(3ULL, &sa, &sb) == BREP_VKCB_ERR_DEGENERATE,
          "select_bool_faces invalid op=3 rejected (rc=3)");

    /* 3g. verify_curved_stitch: 2-shell split (4 faces, 4 edges, 8 half-edges) */
    BrepVkcbStitchHdr hdr = { 4, 4, 8, 4, 4, 0 };
    BrepVkcbStitchHe hes[8] = {
        { 0, 1, 0, 0, 2, 1, 1, 0 },
        { 1, 0, 1, 0, 3, 0, 0, 0 },
        { 1, 0, 0, 1, 0, 3, 3, 1 },
        { 0, 1, 1, 1, 1, 2, 2, 1 },
        { 2, 3, 2, 2, 6, 5, 5, 0 },
        { 3, 2, 3, 2, 7, 4, 4, 0 },
        { 3, 2, 2, 3, 4, 7, 7, 1 },
        { 2, 3, 3, 3, 5, 6, 6, 1 }
    };
    u64 face_shell[4], bfs_q[4], n_shells = 0;
    check(leanqbe_brep_vkcb_verify_curved_stitch(&hdr, hes, face_shell, bfs_q, &n_shells)
          == BREP_VKCB_OK && n_shells == 2 &&
          face_shell[0] == 0 && face_shell[1] == 0 &&
          face_shell[2] == 1 && face_shell[3] == 1,
          "verify_curved_stitch 2-shell curved split -> n_shells=2, [0,0,1,1]");

    /* Fail-closed stitch checks */
    BrepVkcbStitchHdr hdr_smallq = hdr;
    hdr_smallq.queue_cap = 3;
    check(leanqbe_brep_vkcb_verify_curved_stitch(&hdr_smallq, hes, face_shell, bfs_q, &n_shells)
          == BREP_VKCB_ERR_CAPACITY,
          "verify_curved_stitch queue_cap < n_faces -> CAPACITY (rc=5)");

    BrepVkcbStitchHe bad_hes[8];
    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[2].v0 = 0; /* break endpoint reversal */
    check(leanqbe_brep_vkcb_verify_curved_stitch(&hdr, bad_hes, face_shell, bfs_q, &n_shells)
          == BREP_VKCB_ERR_CERT_FAIL,
          "verify_curved_stitch broken twin endpoint reversal -> CERT_FAIL (rc=6)");

    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[2].sense = 0; /* break opposite sense */
    check(leanqbe_brep_vkcb_verify_curved_stitch(&hdr, bad_hes, face_shell, bfs_q, &n_shells)
          == BREP_VKCB_ERR_CERT_FAIL,
          "verify_curved_stitch same twin sense -> CERT_FAIL (rc=6)");

    /* 3h. Non-unit frame_scale = 5 on lift_uv_and_classify_cells (Plane & Cylinder) */
    BrepVkabSurf pl_s5 = make_plane_frame(30, 5, 0, 0, 0, 4,0,-3, 0,5,0, 3,0,4);
    BrepVkcbUvCell pl_s5_cells[3] = {
        {  0, 0, 1, 0 }, /* (0,0,0) -> INSIDE sph10 (-1) */
        { 10, 0, 1, 1 }, /* (8,0,-6) -> ON sph10 (0) */
        { 15, 0, 1, 2 }  /* (12,0,-9) -> OUTSIDE sph10 (+1) */
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&pl_s5, &sol_sph, pl_s5_cells, 3,
          out_cls, &scr) == BREP_VKCB_OK &&
          out_cls[0] == -1 && out_cls[1] == 0 && out_cls[2] == 1,
          "lift_uv_and_classify_cells non-unit frame_scale=5 Plane: [-1, 0, +1]");

    BrepVkabSurf cyl_s5 = pl_s5;
    cyl_s5.surf_id = 31;
    cyl_s5.kind = BREP_VKAB_SURF_CYLINDER;
    cyl_s5.r1 = 5;
    BrepVkcbUvCell cyl_s5_cells[2] = {
        { 0,  0, 1, 0 }, /* (4,0,-3) -> r^2=25 < 100 (-1) */
        { 0, 10, 1, 1 }  /* (10,0,5) -> r^2=125 > 100 (+1) */
    };
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells(&cyl_s5, &sol_sph, cyl_s5_cells, 2,
          out_cls, &scr) == BREP_VKCB_OK &&
          out_cls[0] == -1 && out_cls[1] == 1,
          "lift_uv_and_classify_cells non-unit frame_scale=5 Cylinder: [-1, +1]");

    /* 3i. Multi-node CSG DAGs: UNION, INTER, DIFF, COMP, & has_slab = 1 */
    BrepVkabSurf csg_surfs[3] = {
        make_surf_std(0, BREP_VKAB_SURF_SPHERE, 0, 0, 0, 6, 0),
        make_surf_std(1, BREP_VKAB_SURF_SPHERE, 8, 0, 0, 6, 0),
        make_surf_std(2, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 5, 0)
    };
    BrepVkabCsgNode slab_node;
    memset(&slab_node, 0, sizeof(slab_node));
    slab_node.op = BREP_VKAB_CSG_LEAF;
    slab_node.left_idx = 2;
    slab_node.has_slab = 1;
    slab_node.z_lo = -4;
    slab_node.z_hi = 4;
    BrepVkabSolidDesc sol_slab = { csg_surfs, 3, &slab_node, 1 };
    check(leanqbe_brep_vkcb_classify_csg_q(&sol_slab, 0, 0, 0, 1, &scr) == -1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_slab, 0, 0, 4, 1, &scr) == 0 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_slab, 0, 0, 5, 1, &scr) == 1,
          "classify_csg_q leaf with has_slab=1 (inside=-1, cap=0, outside=+1)");

    BrepVkabCsgNode dag_nodes[5];
    memset(dag_nodes, 0, sizeof(dag_nodes));
    dag_nodes[0].op = BREP_VKAB_CSG_LEAF;  dag_nodes[0].left_idx = 0;
    dag_nodes[1].op = BREP_VKAB_CSG_LEAF;  dag_nodes[1].left_idx = 1;
    dag_nodes[2].op = BREP_VKAB_CSG_UNION; dag_nodes[2].left_idx = 0; dag_nodes[2].right_idx = 1;
    BrepVkabSolidDesc sol_u = { csg_surfs, 3, dag_nodes, 3 };
    check(leanqbe_brep_vkcb_classify_csg_q(&sol_u, 0, 0, 0, 1, &scr) == -1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_u, 8, 0, 0, 1, &scr) == -1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_u, 15, 0, 0, 1, &scr) == 1,
          "classify_csg_q multi-node UNION(S0, S1)");

    dag_nodes[2].op = BREP_VKAB_CSG_INTER;
    check(leanqbe_brep_vkcb_classify_csg_q(&sol_u, 4, 0, 0, 1, &scr) == -1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_u, 2, 0, 0, 1, &scr) == 0 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_u, 0, 0, 0, 1, &scr) == 1,
          "classify_csg_q multi-node INTER(S0, S1)");

    dag_nodes[2].op = BREP_VKAB_CSG_DIFF;
    check(leanqbe_brep_vkcb_classify_csg_q(&sol_u, 0, 0, 0, 1, &scr) == -1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_u, 2, 0, 0, 1, &scr) == 0 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_u, 4, 0, 0, 1, &scr) == 1,
          "classify_csg_q multi-node DIFF(S0, S1)");

    dag_nodes[1].op = BREP_VKAB_CSG_COMP; dag_nodes[1].left_idx = 0;
    BrepVkabSolidDesc sol_c = { csg_surfs, 3, dag_nodes, 2 };
    check(leanqbe_brep_vkcb_classify_csg_q(&sol_c, 0, 0, 0, 1, &scr) == 1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_c, 6, 0, 0, 1, &scr) == 0 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_c, 10, 0, 0, 1, &scr) == -1,
          "classify_csg_q multi-node COMP(S0)");

    /* 5-node composed DAG: COMP(DIFF(UNION(S0, S1), SLAB_CYL)) */
    memset(dag_nodes, 0, sizeof(dag_nodes));
    dag_nodes[0].op = BREP_VKAB_CSG_LEAF;  dag_nodes[0].left_idx = 0;
    dag_nodes[1].op = BREP_VKAB_CSG_LEAF;  dag_nodes[1].left_idx = 1;
    dag_nodes[2].op = BREP_VKAB_CSG_UNION; dag_nodes[2].left_idx = 0; dag_nodes[2].right_idx = 1;
    dag_nodes[3] = slab_node;
    dag_nodes[4].op = BREP_VKAB_CSG_DIFF;  dag_nodes[4].left_idx = 2; dag_nodes[4].right_idx = 3;
    BrepVkabSolidDesc sol_dag5 = { csg_surfs, 3, dag_nodes, 5 };
    check(leanqbe_brep_vkcb_classify_csg_q(&sol_dag5, 0, 0, 0, 1, &scr) == 1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_dag5, 0, 0, 5, 1, &scr) == -1 &&
          leanqbe_brep_vkcb_classify_csg_q(&sol_dag5, 8, 0, 0, 1, &scr) == -1,
          "classify_csg_q 5-node DAG DIFF(UNION(S0,S1), SLAB_CYL)");

    /* 3j. 3-shell curved stitch BFS decomposition (6 faces, 6 edges, 12 half-edges) */
    BrepVkcbStitchHdr hdr3 = { 6, 6, 12, 6, 6, 0 };
    BrepVkcbStitchHe hes3[12] = {
        { 0, 1, 0, 0,  2,  1,  1, 0 },
        { 1, 0, 1, 0,  3,  0,  0, 0 },
        { 1, 0, 0, 1,  0,  3,  3, 1 },
        { 0, 1, 1, 1,  1,  2,  2, 1 },
        { 2, 3, 2, 2,  6,  5,  5, 0 },
        { 3, 2, 3, 2,  7,  4,  4, 0 },
        { 3, 2, 2, 3,  4,  7,  7, 1 },
        { 2, 3, 3, 3,  5,  6,  6, 1 },
        { 4, 5, 4, 4, 10,  9,  9, 0 },
        { 5, 4, 5, 4, 11,  8,  8, 0 },
        { 5, 4, 4, 5,  8, 11, 11, 1 },
        { 4, 5, 5, 5,  9, 10, 10, 1 }
    };
    u64 face_shell3[6], bfs_q3[6], n_shells3 = 0;
    check(leanqbe_brep_vkcb_verify_curved_stitch(&hdr3, hes3, face_shell3, bfs_q3, &n_shells3)
          == BREP_VKCB_OK && n_shells3 == 3 &&
          face_shell3[0] == 0 && face_shell3[1] == 0 &&
          face_shell3[2] == 1 && face_shell3[3] == 1 &&
          face_shell3[4] == 2 && face_shell3[5] == 2,
          "verify_curved_stitch 3-shell curved BFS -> n_shells=3, [0,0,1,1,2,2]");
}

/* ============================================================================
 * Test 4: Live `mprotect(PROT_NONE)` Guard-Page OOB Probes (All 9 Exports!)
 * ============================================================================ */
static void test_guard_pages_all_9_exports(void) {
    printf("[4] Guard-Page (`mprotect PROT_NONE`) OOB Verification on All 9 Exports\n");

    GuardBuf g_pl   = guard_alloc(sizeof(BrepVkabSurf));
    GuardBuf g_cyl  = guard_alloc(sizeof(BrepVkabSurf));
    GuardBuf g_con  = guard_alloc(sizeof(BrepVkcbConic2D));
    GuardBuf g_ev   = guard_alloc(sizeof(BrepVkcbEvalOut));
    GuardBuf g_pts  = guard_alloc(2 * sizeof(BrepVkcbCurveSample));
    GuardBuf g_nd   = guard_alloc(sizeof(BrepVkabCsgNode));
    GuardBuf g_sol  = guard_alloc(sizeof(BrepVkabSolidDesc));
    GuardBuf g_sb   = guard_alloc(sizeof(i64));
    GuardBuf g_scr  = guard_alloc(sizeof(BrepVkcbCsgScratch));
    GuardBuf g_uv   = guard_alloc(sizeof(BrepVkcbUvCell));
    GuardBuf g_ocls = guard_alloc(sizeof(i64));
    GuardBuf g_ca   = guard_alloc(sizeof(BrepVkcbCellClass));
    GuardBuf g_fa   = guard_alloc(sizeof(u64));
    GuardBuf g_sa   = guard_alloc(sizeof(BrepVkcbSideBuf));
    GuardBuf g_shdr = guard_alloc(sizeof(BrepVkcbStitchHdr));
    GuardBuf g_shes = guard_alloc(4 * sizeof(BrepVkcbStitchHe));
    GuardBuf g_fsh  = guard_alloc(2 * sizeof(u64));
    GuardBuf g_bq   = guard_alloc(2 * sizeof(u64));
    GuardBuf g_nsh  = guard_alloc(sizeof(u64));

    BrepVkabSurf pl  = make_plane_frame(0, 1, 0, 0, 0, 1,0,0, 0,1,0, 0,0,1);
    BrepVkabSurf cyl = make_surf_std(1, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 5, 0);
    memcpy(g_pl.ptr, &pl, sizeof(pl));
    memcpy(g_cyl.ptr, &cyl, sizeof(cyl));

    check(leanqbe_brep_vkcb_check_surf((const BrepVkabSurf *)g_cyl.ptr) == BREP_VKCB_OK,
          "guard-page check_surf");
    check(leanqbe_brep_vkcb_plane_quadric_conic((const BrepVkabSurf *)g_pl.ptr,
          (const BrepVkabSurf *)g_cyl.ptr, (BrepVkcbConic2D *)g_con.ptr) == BREP_VKCB_OK,
          "guard-page plane_quadric_conic");
    check(leanqbe_brep_vkcb_eval_surf_val_q((const BrepVkabSurf *)g_cyl.ptr,
          5, 0, 0, 1, (BrepVkcbEvalOut *)g_ev.ptr) == BREP_VKCB_OK,
          "guard-page eval_surf_val_q");
    check(leanqbe_brep_vkcb_eval_surf_sign_q((const BrepVkabSurf *)g_cyl.ptr,
          0, 0, 0, 1, 0) == -1,
          "guard-page eval_surf_sign_q");

    BrepVkcbCurveSample pts[2] = { {5, 0, 0, 1}, {0, 5, 0, 1} };
    memcpy(g_pts.ptr, pts, sizeof(pts));
    check(leanqbe_brep_vkcb_certify_curve_on_pair((const BrepVkabSurf *)g_pl.ptr,
          (const BrepVkabSurf *)g_cyl.ptr, (const BrepVkcbCurveSample *)g_pts.ptr, 2, 0, 1)
          == BREP_VKCB_OK,
          "guard-page certify_curve_on_pair");

    BrepVkabCsgNode nd;
    memset(&nd, 0, sizeof(nd));
    nd.op = BREP_VKAB_CSG_LEAF;
    memcpy(g_nd.ptr, &nd, sizeof(nd));
    BrepVkabSolidDesc sol = { (const BrepVkabSurf *)g_cyl.ptr, 1,
                              (const BrepVkabCsgNode *)g_nd.ptr, 1 };
    memcpy(g_sol.ptr, &sol, sizeof(sol));
    BrepVkcbCsgScratch scr = { (i64 *)g_sb.ptr, 1 };
    memcpy(g_scr.ptr, &scr, sizeof(scr));

    check(leanqbe_brep_vkcb_classify_csg_q((const BrepVkabSolidDesc *)g_sol.ptr,
          0, 0, 0, 1, (const BrepVkcbCsgScratch *)g_scr.ptr) == -1,
          "guard-page classify_csg_q");

    BrepVkcbUvCell uvc = { 0, 0, 1, 0 };
    memcpy(g_uv.ptr, &uvc, sizeof(uvc));
    check(leanqbe_brep_vkcb_lift_uv_and_classify_cells((const BrepVkabSurf *)g_pl.ptr,
          (const BrepVkabSolidDesc *)g_sol.ptr, (const BrepVkcbUvCell *)g_uv.ptr, 1,
          (i64 *)g_ocls.ptr, (const BrepVkcbCsgScratch *)g_scr.ptr) == BREP_VKCB_OK &&
          *(i64 *)g_ocls.ptr == -1,
          "guard-page lift_uv_and_classify_cells");

    BrepVkcbCellClass cc = { 0, BREP_VKCB_CLS_OUTSIDE };
    memcpy(g_ca.ptr, &cc, sizeof(cc));
    BrepVkcbSideBuf sb = { (const BrepVkcbCellClass *)g_ca.ptr, 1, (u64 *)g_fa.ptr, 0 };
    memcpy(g_sa.ptr, &sb, sizeof(sb));
    BrepVkcbSideBuf sb_empty = { NULL, 0, NULL, 0 };
    check(leanqbe_brep_vkcb_select_bool_faces(BREP_VKCB_OP_UNION,
          (const BrepVkcbSideBuf *)g_sa.ptr, &sb_empty) == BREP_VKCB_OK &&
          *(u64 *)g_fa.ptr == 1ULL,
          "guard-page select_bool_faces");

    BrepVkcbStitchHdr shdr = { 2, 2, 4, 2, 2, 0 };
    BrepVkcbStitchHe shes[4] = {
        { 0, 1, 0, 0, 2, 1, 1, 0 },
        { 1, 0, 1, 0, 3, 0, 0, 0 },
        { 1, 0, 0, 1, 0, 3, 3, 1 },
        { 0, 1, 1, 1, 1, 2, 2, 1 }
    };
    memcpy(g_shdr.ptr, &shdr, sizeof(shdr));
    memcpy(g_shes.ptr, shes, sizeof(shes));
    check(leanqbe_brep_vkcb_verify_curved_stitch((const BrepVkcbStitchHdr *)g_shdr.ptr,
          (const BrepVkcbStitchHe *)g_shes.ptr, (u64 *)g_fsh.ptr, (u64 *)g_bq.ptr,
          (u64 *)g_nsh.ptr) == BREP_VKCB_OK && *(u64 *)g_nsh.ptr == 1ULL,
          "guard-page verify_curved_stitch");

    guard_free(g_pl); guard_free(g_cyl); guard_free(g_con); guard_free(g_ev);
    guard_free(g_pts); guard_free(g_nd); guard_free(g_sol); guard_free(g_sb);
    guard_free(g_scr); guard_free(g_uv); guard_free(g_ocls); guard_free(g_ca);
    guard_free(g_fa); guard_free(g_sa); guard_free(g_shdr); guard_free(g_shes);
    guard_free(g_fsh); guard_free(g_bq); guard_free(g_nsh);
}

int main(void) {
    printf("=== Stage P3a NativeBRepVKernelCurvedBool Live Silicon E2E Suite ===\n");
    test_layer1_conics();
    test_layer2_curves();
    test_layer3_cells_select_stitch();
    test_guard_pages_all_9_exports();
    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#endif
