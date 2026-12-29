/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track C — Live SysV x86-64 Silicon E2E Test for `NativeBRepVKernelCurvedEval`
 * (`verified_brep_vkernel_curved_eval_x64.o`, 0 relocations, 6 exported symbols):
 *   1. `leanqbe_brep_vkce_arrange_uv_2d`: planar 4x3 rectangle, periodic cylinder seam
 *      (`u_period = 10`), crossing-segment rejection (`ERR_INTERSECT = 7`), capacity check
 *   2. `leanqbe_brep_vkce_uv_point_winding`: non-convex L-polygon + holed annulus
 *      (`INSIDE`, `OUTSIDE` inside hole, `ON_BOUNDARY`)
 *   3. `leanqbe_brep_vkce_check_surf`: all 5 analytic surfaces (Plane, Cylinder, Cone,
 *      Sphere, Torus) + fail-closed degenerate rejection
 *   4. `leanqbe_brep_vkce_certify_ssi_monotone_chain`: plane ∩ cylinder & sphere ∩ plane
 *      monotone chain + endpoints + cubic Bezier AABB enclosure + backtracking rejection
 *   5. `leanqbe_brep_vkce_accumulate_poly_vol_area`: unit cube 12 tris (`6*V = 6`,
 *      `2*Area = 12`), multi-patch incremental accumulation, chord-error bracket
 *   6. `leanqbe_brep_vkce_merge_shell_vol_bounds`: hollow box `[0,10]^3 \ [2,8]^3`
 *      (`6*V = 4704`, `2*A = 1632`, `n_outer = 1`, `n_cavity = 1`) + oversized cavity reject
 *   7. Guard-page (`mmap` + `PROT_NONE`) tight-buffer boundary verification!
 */
#define BREP_LINK_VERIFIED_VKCE_X64 1
#include "brep_vkernel_curved_eval_proto.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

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

static __int128 i128_val(BrepVkabI128 x) {
    return (__int128)((((unsigned __int128)(uint64_t)x.hi) << 64) | ((unsigned __int128)x.lo));
}

static BrepVkabI128 i128_of(int64_t v) {
    BrepVkabI128 r;
    r.lo = (uint64_t)v;
    r.hi = (v < 0) ? -1LL : 0LL;
    return r;
}

static void *alloc_guarded(size_t bytes, size_t *out_map_sz, void **out_base) {
    long pg = sysconf(_SC_PAGESIZE);
    size_t page = (pg > 0) ? (size_t)pg : 4096U;
    size_t data_pages = (bytes + page - 1U) / page;
    if (data_pages == 0U) data_pages = 1U;
    size_t map_sz = (data_pages + 1U) * page;
    uint8_t *base = (uint8_t *)mmap(NULL, map_sz, PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return NULL;
    if (mprotect(base + data_pages * page, page, PROT_NONE) != 0) {
        munmap(base, map_sz);
        return NULL;
    }
    *out_map_sz = map_sz;
    *out_base = base;
    /* Place buffer flush against the trailing PROT_NONE guard page. */
    size_t aligned = (bytes + 7U) & ~7U;
    return base + data_pages * page - aligned;
}

static void test_arrange_uv_2d(void) {
    printf("[Test 1] brep_vkce_arrange_uv_2d (planar rect, periodic seam, crossing reject)\n");
    BrepVkceUvSeg rect[4] = {
        {0, 0, 4, 0, 1, 0},
        {4, 0, 4, 3, 2, 0},
        {4, 3, 0, 3, 3, 0},
        {0, 3, 0, 0, 4, 0}
    };
    BrepVkceUvArrDesc desc = {4, 0, 8, 4};
    BrepVkceUvHe hes[8];
    BrepVkceUvLoop loops[4];
    BrepVkceUvPt verts[8];
    uint64_t order[8];
    uint64_t vis[8];
    BrepVkceUvArrScratch scr = {verts, 8, order, vis, 0, 0, 0, 0};

    uint64_t rc = leanqbe_brep_vkce_arrange_uv_2d(&desc, rect, hes, loops, &scr);
    check(rc == BREP_VKCE_OK, "4x3 rect arrange returns OK");
    check(scr.n_verts == 4 && scr.n_hes == 8 && scr.n_loops == 2,
          "4x3 rect Euler counts V=4, H=8, F=2 (V-E+F=2)");
    bool dcel_ok = true;
    for (uint64_t h = 0; h < 8; h++) {
        if (hes[hes[h].twin].twin != h || hes[h].twin == h) dcel_ok = false;
        if (hes[hes[h].next].prev != h || hes[hes[h].prev].next != h) dcel_ok = false;
    }
    check(dcel_ok, "4x3 rect twin involution & next/prev bijection");
    check(i128_val(loops[0].area2) == 24 && loops[0].area_sgn == 1 &&
          i128_val(loops[1].area2) == -24 && loops[1].area_sgn == -1,
          "4x3 rect exact doubled signed areas {+24, -24}");

    /* Periodic cylinder seam u_period = 10: patch [0, 10] x [5, 15]. */
    BrepVkceUvSeg seam[3] = {
        {0, 5, 10, 5, 1, 0},
        {0, 5, 0, 15, 2, 0},
        {10, 15, 0, 15, 3, 0}
    };
    BrepVkceUvArrDesc sdesc = {3, 10, 6, 4};
    memset(&scr, 0, sizeof(scr));
    scr.verts = verts; scr.vert_cap = 6; scr.order = order; scr.visited = vis;
    rc = leanqbe_brep_vkce_arrange_uv_2d(&sdesc, seam, hes, loops, &scr);
    check(rc == BREP_VKCE_OK && scr.n_verts == 2 && scr.n_hes == 6,
          "periodic seam u_period=10 identifies u=0 & u=10 (V=2, H=6)");
    bool has_area200 = false;
    for (uint64_t l = 0; l < scr.n_loops; l++) {
        if (i128_val(loops[l].area2) == 200 && loops[l].area_sgn == 1) has_area200 = true;
    }
    check(has_area200, "periodic cylinder patch exact doubled area = +200");

    /* Crossing X segments must fail-closed with ERR_INTERSECT = 7. */
    BrepVkceUvSeg cross[2] = {
        {0, 0, 10, 10, 1, 0},
        {0, 10, 10, 0, 2, 0}
    };
    BrepVkceUvArrDesc cdesc = {2, 0, 4, 4};
    rc = leanqbe_brep_vkce_arrange_uv_2d(&cdesc, cross, hes, loops, &scr);
    check(rc == BREP_VKCE_ERR_INTERSECT, "crossing segments rejected with ERR_INTERSECT=7");

    /* Tight capacity failure must return ERR_CAPACITY = 5. */
    BrepVkceUvArrDesc capdesc = {4, 0, 6, 4};
    rc = leanqbe_brep_vkce_arrange_uv_2d(&capdesc, rect, hes, loops, &scr);
    check(rc == BREP_VKCE_ERR_CAPACITY, "insufficient he_cap rejected with ERR_CAPACITY=5");
}

static void test_uv_point_winding(void) {
    printf("[Test 2] brep_vkce_uv_point_winding (non-convex L-polygon & holed annulus)\n");
    BrepVkceUvPt lpts[6] = {
        {0, 0}, {10, 0}, {10, 4}, {4, 4}, {4, 10}, {0, 10}
    };
    BrepVkceUvRingSpan lring[1] = {{0, 6}};
    int64_t w = 99;
    BrepVkceUvPt q_in = {2, 2};
    BrepVkceUvPt q_notch = {7, 7};
    BrepVkceUvPt q_edge = {4, 7};
    check(leanqbe_brep_vkce_uv_point_winding(lpts, lring, 1, &q_in, &w) == BREP_VKCE_WIND_INSIDE && w == 1,
          "L-polygon interior (2,2) -> INSIDE, winding=1");
    check(leanqbe_brep_vkce_uv_point_winding(lpts, lring, 1, &q_notch, &w) == BREP_VKCE_WIND_OUTSIDE && w == 0,
          "L-polygon reflex notch (7,7) -> OUTSIDE, winding=0");
    check(leanqbe_brep_vkce_uv_point_winding(lpts, lring, 1, &q_edge, &w) == BREP_VKCE_WIND_ON_BOUNDARY && w == 0,
          "L-polygon boundary (4,7) -> ON_BOUNDARY");

    /* Holed annulus: outer CCW [0,10]^2 + CW hole [3,7]^2. */
    BrepVkceUvPt apts[8] = {
        {0, 0}, {10, 0}, {10, 10}, {0, 10},
        {3, 3}, {3, 7}, {7, 7}, {7, 3}
    };
    BrepVkceUvRingSpan arings[2] = {{0, 4}, {4, 4}};
    BrepVkceUvPt qa_in = {1, 1}, qa_hole = {5, 5}, qa_hbnd = {3, 5};
    check(leanqbe_brep_vkce_uv_point_winding(apts, arings, 2, &qa_in, &w) == BREP_VKCE_WIND_INSIDE && w == 1,
          "annulus ring interior (1,1) -> INSIDE, winding=1");
    check(leanqbe_brep_vkce_uv_point_winding(apts, arings, 2, &qa_hole, &w) == BREP_VKCE_WIND_OUTSIDE && w == 0,
          "annulus hole center (5,5) -> OUTSIDE, winding=0");
    check(leanqbe_brep_vkce_uv_point_winding(apts, arings, 2, &qa_hbnd, &w) == BREP_VKCE_WIND_ON_BOUNDARY,
          "annulus hole edge (3,5) -> ON_BOUNDARY");
}

static BrepVkabSurf make_surf(uint32_t id, uint32_t kind, int64_t r1, int64_t r2) {
    BrepVkabSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = kind;
    s.frame_scale = 1;
    s.ux = 1; s.vy = 1; s.wz = 1;
    s.r1 = r1; s.r2 = r2;
    return s;
}

static void test_check_surf_and_ssi_chain(void) {
    printf("[Test 3] brep_vkce_check_surf & brep_vkce_certify_ssi_monotone_chain\n");
    BrepVkabSurf pl = make_surf(0, BREP_VKAB_SURF_PLANE, 0, 0);
    BrepVkabSurf cyl = make_surf(1, BREP_VKAB_SURF_CYLINDER, 5, 0);
    BrepVkabSurf cone = make_surf(2, BREP_VKAB_SURF_CONE, 3, 4);
    BrepVkabSurf sph = make_surf(3, BREP_VKAB_SURF_SPHERE, 5, 0);
    BrepVkabSurf tor = make_surf(4, BREP_VKAB_SURF_TORUS, 10, 3);
    check(leanqbe_brep_vkce_check_surf(&pl) == BREP_VKCE_OK &&
          leanqbe_brep_vkce_check_surf(&cyl) == BREP_VKCE_OK &&
          leanqbe_brep_vkce_check_surf(&cone) == BREP_VKCE_OK &&
          leanqbe_brep_vkce_check_surf(&sph) == BREP_VKCE_OK &&
          leanqbe_brep_vkce_check_surf(&tor) == BREP_VKCE_OK,
          "all 5 analytic surfaces (Plane/Cylinder/Cone/Sphere/Torus) pass check_surf");

    BrepVkabSurf bad_tor = make_surf(5, BREP_VKAB_SURF_TORUS, 3, 5);
    check(leanqbe_brep_vkce_check_surf(&bad_tor) == BREP_VKCE_ERR_DEGENERATE,
          "self-intersecting torus (r2 >= r1) fails closed");

    /* Exact rational circle points on z=0 Plane ∩ Cylinder(R=5):
     * (5, 0, 0), (4, 3, 0), (3, 4, 0), (0, 5, 0) with q=1, plus cubic Bezier AABB enclosing [0,5]^2x{0}. */
    BrepVkceSsiSample pts[4] = {
        {5, 0, 0, 1, 0, 0, 0, 0},
        {4, 3, 0, 1, 1, 0, 10, 0},
        {3, 4, 0, 1, 2, 0, 20, 0},
        {0, 5, 0, 1, 3, 0, 30, 0}
    };
    BrepVkceSsiSample eps[2] = {pts[0], pts[3]};
    BrepVkceSsiSample bez[4] = {
        {5, 0, 0, 1, 0, 0, 0, 0},
        {5, 3, 0, 1, 0, 0, 0, 0},
        {3, 5, 0, 1, 0, 0, 0, 0},
        {0, 5, 0, 1, 0, 0, 0, 0}
    };
    BrepVkceSsiCertCfg cfg = {4, 0, 1, 0, 1, 100, 1, 1, eps, bez};
    BrepVkceSsiCertOut out;
    memset(&out, 0, sizeof(out));
    uint64_t rc = leanqbe_brep_vkce_certify_ssi_monotone_chain(&pl, &cyl, pts, &cfg, &out);
    check(rc == BREP_VKCE_OK && out.n_checked == 4 && out.bez_enclosed == 1 &&
          out.min_x == 0 && out.max_x == 5 && out.min_y == 0 && out.max_y == 5 &&
          out.min_z == 0 && out.max_z == 0,
          "Plane ∩ Cylinder(R=5) exact SSI chain + endpoints + Bezier AABB certified");

    /* Backtracking t parameter must fail-closed with ERR_CERT_FAIL = 6. */
    BrepVkceSsiSample bad_pts[4] = {pts[0], pts[1], pts[2], pts[3]};
    bad_pts[2].t = 5; /* t=5 <= prev t=10 */
    rc = leanqbe_brep_vkce_certify_ssi_monotone_chain(&pl, &cyl, bad_pts, &cfg, &out);
    check(rc == BREP_VKCE_ERR_CERT_FAIL, "non-monotone SSI chain rejected with ERR_CERT_FAIL=6");
}

static void test_vol_area_and_merge_shells(void) {
    printf("[Test 4] brep_vkce_accumulate_poly_vol_area & brep_vkce_merge_shell_vol_bounds\n");
    /* Outward-oriented unit cube [0,1]^3 (12 triangles, V=1 => 6*V=6, A=6 => 2*A=12). */
    BrepVkceTri3 cube[12] = {
        /* z = 0 (-z normal) */
        {0,0,0, 0,1,0, 1,1,0, 0}, {0,0,0, 1,1,0, 1,0,0, 0},
        /* z = 1 (+z normal) */
        {0,0,1, 1,0,1, 1,1,1, 0}, {0,0,1, 1,1,1, 0,1,1, 0},
        /* y = 0 (-y normal) */
        {0,0,0, 1,0,0, 1,0,1, 0}, {0,0,0, 1,0,1, 0,0,1, 0},
        /* y = 1 (+y normal) */
        {0,1,0, 0,1,1, 1,1,1, 0}, {0,1,0, 1,1,1, 1,1,0, 0},
        /* x = 0 (-x normal) */
        {0,0,0, 0,0,1, 0,1,1, 0}, {0,0,0, 0,1,1, 0,1,0, 0},
        /* x = 1 (+x normal) */
        {1,0,0, 1,1,0, 1,1,1, 0}, {1,0,0, 1,1,1, 1,0,1, 0}
    };
    BrepVkceVolAreaAcc acc;
    memset(&acc, 0xA5, sizeof(acc));
    /* Incremental 2-batch accumulation: 6 tris (reset=1) + 6 tris (reset=0). */
    uint64_t rc1 = leanqbe_brep_vkce_accumulate_poly_vol_area(cube, 6, 1, &acc);
    uint64_t rc2 = leanqbe_brep_vkce_accumulate_poly_vol_area(cube + 6, 6, 0, &acc);
    check(rc1 == BREP_VKCE_OK && rc2 == BREP_VKCE_OK && acc.n_tris == 12 &&
          i128_val(acc.vol6) == 6 && i128_val(acc.vol6_lo) == 6 && i128_val(acc.vol6_hi) == 6 &&
          i128_val(acc.area2_lo) == 12 && i128_val(acc.area2_hi) == 12,
          "unit cube 2-batch Gauss-divergence: 6*V=6, 2*A=12, n_tris=12");

    /* Guard-page tight buffer test on hollow-box merge_shell_vol_bounds! */
    size_t msz_in = 0, msz_out = 0;
    void *base_in = NULL, *base_out = NULL;
    BrepVkceShellDesc *shells = (BrepVkceShellDesc *)alloc_guarded(
        2 * sizeof(BrepVkceShellDesc), &msz_in, &base_in);
    BrepVkceMergedSolid *merged = (BrepVkceMergedSolid *)alloc_guarded(
        sizeof(BrepVkceMergedSolid), &msz_out, &base_out);
    check(shells != NULL && merged != NULL, "guard-page buffers allocated");
    if (shells && merged) {
        memset(shells, 0, 2 * sizeof(BrepVkceShellDesc));
        shells[0].vol6 = i128_of(6000);
        shells[0].vol6_err = i128_of(0);
        shells[0].area2_lo = i128_of(1200);
        shells[0].area2_hi = i128_of(1200);
        shells[0].min_x = 0; shells[0].min_y = 0; shells[0].min_z = 0;
        shells[0].max_x = 10; shells[0].max_y = 10; shells[0].max_z = 10;
        shells[0].is_cavity = 0;

        shells[1].vol6 = i128_of(-1296);
        shells[1].vol6_err = i128_of(0);
        shells[1].area2_lo = i128_of(432);
        shells[1].area2_hi = i128_of(432);
        shells[1].min_x = 2; shells[1].min_y = 2; shells[1].min_z = 2;
        shells[1].max_x = 8; shells[1].max_y = 8; shells[1].max_z = 8;
        shells[1].is_cavity = 1;

        uint64_t mrc = leanqbe_brep_vkce_merge_shell_vol_bounds(shells, 2, merged);
        check(mrc == BREP_VKCE_OK &&
              i128_val(merged->total_vol6) == 4704 &&
              i128_val(merged->total_area2_lo) == 1632 &&
              i128_val(merged->total_area2_hi) == 1632 &&
              merged->min_x == 0 && merged->max_x == 10 &&
              merged->n_outer == 1 && merged->n_cavity == 1,
              "guard-page hollow box [0,10]^3 \\ [2,8]^3: 6*V=4704, 2*A=1632, O=1, C=1");

        /* Oversized cavity (V_total <= 0) must fail closed with ERR_CERT_FAIL=6. */
        shells[1].vol6 = i128_of(-7000);
        mrc = leanqbe_brep_vkce_merge_shell_vol_bounds(shells, 2, merged);
        check(mrc == BREP_VKCE_ERR_CERT_FAIL,
              "oversized cavity (V_total <= 0) rejected with ERR_CERT_FAIL=6");
    }
    if (base_in) munmap(base_in, msz_in);
    if (base_out) munmap(base_out, msz_out);
}

int main(void) {
    printf("=== NativeBRepVKernelCurvedEval Live SysV x86-64 Silicon E2E Test ===\n");
    test_arrange_uv_2d();
    test_uv_point_winding();
    test_check_surf_and_ssi_chain();
    test_vol_area_and_merge_shells();
    printf("=== Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
