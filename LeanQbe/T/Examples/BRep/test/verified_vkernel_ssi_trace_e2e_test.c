/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Extension 3 — Live SysV x86-64 Silicon E2E Test for `NativeBRepVKernelSsiTrace`
 * (`verified_brep_vkernel_ssi_trace_x64.o`, 0 relocations, 6 exported symbols):
 *   1. `leanqbe_brep_vkst_eval_surf_grad_q`: all 5 analytic surfaces (Plane, Cylinder,
 *      Cone, Sphere, Torus) exact 128-bit value + analytical gradient + fail-closed checks
 *   2. `leanqbe_brep_vkst_ssi_tangent_q`: Plane∩Cylinder ellipse, Steinmetz Cyl∩Cyl,
 *      Cone∩Cylinder, Torus∩Plane transverse tangents + exact orthogonality + tangent
 *      Cylinder∩Plane singularity (`BREP_VKST_TAN_SINGULAR = 2`)
 *   3. `leanqbe_brep_vkst_newton_project_step`: normal-plane Newton corrector onto
 *      Plane∩Cylinder & Steinmetz Cyl∩Cyl + tangent-pair fail-closed rejection
 *   4. `leanqbe_brep_vkst_march_ssi_segment`: closed ellipse loop (`STOP_CLOSED_LOOP`),
 *      Steinmetz Cyl∩Cyl formal witness (`n_pts = 5`), AABB clip (`STOP_BOUNDARY_BOX`),
 *      singularity stop (`STOP_SINGULAR`), off-by-1 `ERR_CAPACITY`, & uncertified start
 *   5. `leanqbe_brep_vkst_detect_branch_and_split`: plane crossings + singular point
 *      in strictly ascending order + off-by-1 `ERR_CAPACITY`
 *   6. `leanqbe_brep_vkst_fit_hermite_bezier_seg`: exact rational cubic Hermite-to-Bezier
 *      endpoint interpolation, tangent alignment, tight convex-hull AABB, & fail-closed
 *   7. Guard-page (`mmap` + `mprotect(PROT_NONE)`) tight-buffer boundary verification!
 */
#include "brep_vkernel_ssi_trace_proto.h"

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
    size_t aligned = (bytes + 7U) & ~7U;
    return base + data_pages * page - aligned;
}

static BrepVkabSurf make_tilt_plane(void) {
    BrepVkabSurf s = {0, BREP_VKAB_SURF_PLANE, 5, 0, 0, 0,
                      5, 0, 0, 0, 4, -3, 0, 3, 4, 0, 0};
    return s;
}

static BrepVkabSurf make_plane_z0(void) {
    BrepVkabSurf s = {10, BREP_VKAB_SURF_PLANE, 1, 0, 0, 0,
                      1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0};
    return s;
}

static BrepVkabSurf make_plane_x5(void) {
    BrepVkabSurf s = {11, BREP_VKAB_SURF_PLANE, 1, 5, 0, 0,
                      0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0};
    return s;
}

static BrepVkabSurf make_cyl_z(uint32_t id, int64_t r) {
    BrepVkabSurf s = {id, BREP_VKAB_SURF_CYLINDER, 1, 0, 0, 0,
                      1, 0, 0, 0, 1, 0, 0, 0, 1, r, 0};
    return s;
}

static BrepVkabSurf make_cyl_x(uint32_t id, int64_t r) {
    BrepVkabSurf s = {id, BREP_VKAB_SURF_CYLINDER, 1, 0, 0, 0,
                      0, 1, 0, 0, 0, 1, 1, 0, 0, r, 0};
    return s;
}

static BrepVkabSurf make_cone_z(uint32_t id, int64_t r1, int64_t r2) {
    BrepVkabSurf s = {id, BREP_VKAB_SURF_CONE, 1, 0, 0, 0,
                      1, 0, 0, 0, 1, 0, 0, 0, 1, r1, r2};
    return s;
}

static BrepVkabSurf make_sphere(uint32_t id, int64_t r) {
    BrepVkabSurf s = {id, BREP_VKAB_SURF_SPHERE, 1, 0, 0, 0,
                      1, 0, 0, 0, 1, 0, 0, 0, 1, r, 0};
    return s;
}

static BrepVkabSurf make_torus(uint32_t id, int64_t r_maj, int64_t r_min) {
    BrepVkabSurf s = {id, BREP_VKAB_SURF_TORUS, 1, 0, 0, 0,
                      1, 0, 0, 0, 1, 0, 0, 0, 1, r_maj, r_min};
    return s;
}

static void test_eval_surf_grad_q(void) {
    printf("[Test 1] brep_vkst_eval_surf_grad_q (all 5 analytic surfaces + fail-closed)\n");
    BrepVkstSurfGradOut out;

    /* Plane 3y + 4z = 0 at (1, 2, -1) with q = 2 => p_q = (2, 4, -2), F_q = 3*4 + 4*(-2) = 4. */
    BrepVkabSurf pl = make_tilt_plane();
    BrepVkstRatPt3 p_pl = {2, 4, -2, 2};
    uint64_t rc = leanqbe_brep_vkst_eval_surf_grad_q(&pl, &p_pl, &out);
    check(rc == BREP_VKST_OK && i128_val(out.val) == 4 && out.val_sgn == 1 &&
          i128_val(out.gx) == 0 && i128_val(out.gy) == 3 && i128_val(out.gz) == 4 &&
          out.q_scale == 2 && out.g_scale == 1 && out.grad_nz == 1,
          "Plane: exact val=4, grad=(0,3,4), q_scale=2, g_scale=1");

    /* Cylinder x^2 + y^2 - 25 = 0 at (3, 4, 7), q = 1 => val=0, grad=(6,8,0). */
    BrepVkabSurf cyl = make_cyl_z(1, 5);
    BrepVkstRatPt3 p_cyl = {3, 4, 7, 1};
    rc = leanqbe_brep_vkst_eval_surf_grad_q(&cyl, &p_cyl, &out);
    check(rc == BREP_VKST_OK && i128_val(out.val) == 0 && out.val_sgn == 0 &&
          i128_val(out.gx) == 6 && i128_val(out.gy) == 8 && i128_val(out.gz) == 0 &&
          out.q_scale == 1 && out.g_scale == 1 && out.grad_nz == 1,
          "Cylinder: exact on-surface val=0, grad=(6,8,0)");

    /* Cone r2^2*(x^2+y^2) - r1^2*z^2 = 0 with r1=3, r2=4 at (3,0,4), q=2 => (6,0,8). */
    BrepVkabSurf cone = make_cone_z(2, 3, 4);
    BrepVkstRatPt3 p_cone = {6, 0, 8, 2};
    rc = leanqbe_brep_vkst_eval_surf_grad_q(&cone, &p_cone, &out);
    check(rc == BREP_VKST_OK && i128_val(out.val) == 0 && out.val_sgn == 0 &&
          i128_val(out.gx) == 192 && i128_val(out.gy) == 0 && i128_val(out.gz) == -144 &&
          out.q_scale == 4 && out.g_scale == 2 && out.grad_nz == 1,
          "Cone: exact on-surface val=0, grad=(192,0,-144) at q=2");

    /* Sphere x^2 + y^2 + z^2 - 100 = 0 at (6, 8, 0), q=1 => val=0, grad=(12,16,0). */
    BrepVkabSurf sph = make_sphere(3, 10);
    BrepVkstRatPt3 p_sph = {6, 8, 0, 1};
    rc = leanqbe_brep_vkst_eval_surf_grad_q(&sph, &p_sph, &out);
    check(rc == BREP_VKST_OK && i128_val(out.val) == 0 && out.val_sgn == 0 &&
          i128_val(out.gx) == 12 && i128_val(out.gy) == 16 && i128_val(out.gz) == 0,
          "Sphere: exact on-surface val=0, grad=(12,16,0)");

    /* Torus R=5, r=2 at outer equator (7, 0, 0), q=1:
     * rho^2=49, z^2=0, d^2=49, qv=49+25-4=70, qxy=49-25-4=20,
     * F = 70^2 - 4*25*49 = 4900 - 4900 = 0, gx = 4*7*20 = 560, gy=0, gz=0. */
    BrepVkabSurf tor = make_torus(4, 5, 2);
    BrepVkstRatPt3 p_tor = {7, 0, 0, 1};
    rc = leanqbe_brep_vkst_eval_surf_grad_q(&tor, &p_tor, &out);
    check(rc == BREP_VKST_OK && i128_val(out.val) == 0 && out.val_sgn == 0 &&
          i128_val(out.gx) == 560 && i128_val(out.gy) == 0 && i128_val(out.gz) == 0 &&
          out.q_scale == 1 && out.g_scale == 1 && out.grad_nz == 1,
          "Torus: exact outer-equator val=0, grad=(560,0,0)");

    /* Fail-closed: null pointer & q = 0. */
    BrepVkstRatPt3 bad_q = {0, 0, 0, 0};
    check(leanqbe_brep_vkst_eval_surf_grad_q(NULL, &p_pl, &out) == BREP_VKST_ERR_DEGENERATE,
          "eval_surf_grad_q rejects NULL surface");
    check(leanqbe_brep_vkst_eval_surf_grad_q(&pl, &bad_q, &out) == BREP_VKST_ERR_DEGENERATE,
          "eval_surf_grad_q rejects q=0");
}

static void test_ssi_tangent_q(void) {
    printf("[Test 2] brep_vkst_ssi_tangent_q (transverse 5-surface pairs + singularity)\n");
    BrepVkstTangentOut tout;

    /* Plane 3y+4z=0 ∩ CylZ(R=5) at (5,0,0): gA=(0,3,4), gB=(10,0,0), T=(0,40,-30), ||T||^2=2500. */
    BrepVkabSurf pl = make_tilt_plane();
    BrepVkabSurf cyl5 = make_cyl_z(1, 5);
    BrepVkstRatPt3 p_ell = {5, 0, 0, 1};
    uint64_t rc = leanqbe_brep_vkst_ssi_tangent_q(&pl, &cyl5, &p_ell, &tout);
    check(rc == BREP_VKST_OK && tout.status == BREP_VKST_TAN_TRANSVERSE &&
          tout.tx == 0 && tout.ty == 40 && tout.tz == -30 && i128_val(tout.norm_sq) == 2500,
          "Plane∩Cyl ellipse witness: TRANSVERSE, T=(0,40,-30), ||T||^2=2500");
    check(tout.tx * tout.gax + tout.ty * tout.gay + tout.tz * tout.gaz == 0 &&
          tout.tx * tout.gbx + tout.ty * tout.gby + tout.tz * tout.gbz == 0,
          "Plane∩Cyl exact orthogonality T.gA = 0 && T.gB = 0");

    /* Steinmetz CylX(R=10) ∩ CylZ(R=10) at (6, 8, 6). */
    BrepVkabSurf cx10 = make_cyl_x(2, 10);
    BrepVkabSurf cz10 = make_cyl_z(3, 10);
    BrepVkstRatPt3 p_st = {6, 8, 6, 1};
    rc = leanqbe_brep_vkst_ssi_tangent_q(&cx10, &cz10, &p_st, &tout);
    check(rc == BREP_VKST_OK && tout.status == BREP_VKST_TAN_TRANSVERSE &&
          i128_val(tout.norm_sq) > 0 &&
          tout.tx * tout.gax + tout.ty * tout.gay + tout.tz * tout.gaz == 0 &&
          tout.tx * tout.gbx + tout.ty * tout.gby + tout.tz * tout.gbz == 0,
          "Steinmetz CylX∩CylZ at (6,8,6): TRANSVERSE & exact orthogonality");

    /* Cone ∩ Cylinder & Torus ∩ Plane. */
    BrepVkabSurf cone = make_cone_z(4, 3, 4);
    BrepVkstRatPt3 p_cc = {6, 0, 8, 2};
    rc = leanqbe_brep_vkst_ssi_tangent_q(&cone, &cx10, &p_cc, &tout);
    check(rc == BREP_VKST_OK && tout.status == BREP_VKST_TAN_TRANSVERSE &&
          tout.tx * tout.gax + tout.ty * tout.gay + tout.tz * tout.gaz == 0 &&
          tout.tx * tout.gbx + tout.ty * tout.gby + tout.tz * tout.gbz == 0,
          "Cone∩CylX: TRANSVERSE & exact orthogonality");

    BrepVkabSurf tor = make_torus(5, 5, 2);
    BrepVkabSurf pz0 = make_plane_z0();
    BrepVkstRatPt3 p_tp = {7, 0, 0, 1};
    rc = leanqbe_brep_vkst_ssi_tangent_q(&tor, &pz0, &p_tp, &tout);
    check(rc == BREP_VKST_OK && tout.status == BREP_VKST_TAN_TRANSVERSE &&
          tout.tx == 0 && tout.ty == -560 && tout.tz == 0 &&
          tout.tx * tout.gax + tout.ty * tout.gay + tout.tz * tout.gaz == 0 &&
          tout.tx * tout.gbx + tout.ty * tout.gby + tout.tz * tout.gbz == 0,
          "Torus∩Plane(z=0) at (7,0,0): TRANSVERSE T=(0,-560,0) & exact orthogonality");

    /* Tangent Cylinder(R=5) ∩ Plane(x=5) at (5,0,0): gA=(10,0,0), gB=(1,0,0) => SINGULAR! */
    BrepVkabSurf px5 = make_plane_x5();
    rc = leanqbe_brep_vkst_ssi_tangent_q(&cyl5, &px5, &p_ell, &tout);
    check(rc == BREP_VKST_OK && tout.status == BREP_VKST_TAN_SINGULAR &&
          tout.tx == 0 && tout.ty == 0 && tout.tz == 0 && i128_val(tout.norm_sq) == 0,
          "Tangent CylZ(R=5)∩Plane(x=5) at (5,0,0): exact SINGULAR (||T||^2=0)");
}

static void test_newton_project_step(void) {
    printf("[Test 3] brep_vkst_newton_project_step (normal-plane projection + singular reject)\n");
    BrepVkabSurf cx10 = make_cyl_x(2, 10);
    BrepVkabSurf cz10 = make_cyl_z(3, 10);
    BrepVkstNewtonCfg ncfg = {16, 2, 1, 2, 1, 4};
    BrepVkstNewtonOut nout;

    /* Perturbed point near Steinmetz (6, 8, 6) at q=16: (104/16, 136/16, 102/16). */
    BrepVkstRatPt3 p_pert = {104, 136, 102, 16};
    uint64_t rc = leanqbe_brep_vkst_newton_project_step(&cx10, &cz10, &p_pert, &ncfg, &nout);
    check(rc == BREP_VKST_OK && nout.certified == 1 && nout.iters_used >= 1 &&
          nout.iters_used <= 4 && i128_val(nout.det_g) > 0 && nout.p_out.q == 16,
          "Newton projects perturbed Steinmetz point onto CylX10∩CylZ10 (certified=1)");

    /* Verify strict residual reduction on both surfaces. */
    BrepVkstSurfGradOut g0a, g0b, g1a, g1b;
    leanqbe_brep_vkst_eval_surf_grad_q(&cx10, &p_pert, &g0a);
    leanqbe_brep_vkst_eval_surf_grad_q(&cz10, &p_pert, &g0b);
    leanqbe_brep_vkst_eval_surf_grad_q(&cx10, &nout.p_out, &g1a);
    leanqbe_brep_vkst_eval_surf_grad_q(&cz10, &nout.p_out, &g1b);
    __int128 r0a = i128_val(g0a.val); if (r0a < 0) r0a = -r0a;
    __int128 r0b = i128_val(g0b.val); if (r0b < 0) r0b = -r0b;
    __int128 r1a = i128_val(g1a.val); if (r1a < 0) r1a = -r1a;
    __int128 r1b = i128_val(g1b.val); if (r1b < 0) r1b = -r1b;
    check(r1a < r0a && r1b < r0b && r1a <= 2 * 256 && r1b <= 2 * 256,
          "Newton achieves strict residual reduction within certified bounds");

    /* Singular tangent pair: CylZ(R=5) ∩ Plane(x=5) at (5,0,0) -> ERR_DEGENERATE. */
    BrepVkabSurf cyl5 = make_cyl_z(1, 5);
    BrepVkabSurf px5 = make_plane_x5();
    BrepVkstRatPt3 p_tan = {5, 0, 0, 1};
    rc = leanqbe_brep_vkst_newton_project_step(&cyl5, &px5, &p_tan, &ncfg, &nout);
    check(rc == BREP_VKST_ERR_DEGENERATE,
          "Newton rejects singular tangent pair with ERR_DEGENERATE");
}

static void test_march_ssi_segment(void) {
    printf("[Test 4] brep_vkst_march_ssi_segment (closed loop, Steinmetz, AABB, singular, cap)\n");
    BrepVkstRatPt3 pts[256];
    BrepVkstMarchOut info;

    /* 4a. Formal witness: Steinmetz CylX(R=10) ∩ CylZ(R=10), 4 steps -> STOP_MAX_STEPS, n_pts=5. */
    BrepVkabSurf cx10 = make_cyl_x(2, 10);
    BrepVkabSurf cz10 = make_cyl_z(3, 10);
    BrepVkstMarchCfg st_cfg = {
        {96, 128, 96, 16}, 1, 1, 2,
        -12, -12, -12, 12, 12, 12,
        4, 4, 1, 2, 1, 2, 1, 4, 8
    };
    uint64_t rc = leanqbe_brep_vkst_march_ssi_segment(&cx10, &cz10, &st_cfg, pts, &info);
    check(rc == BREP_VKST_OK && info.n_pts == 5 &&
          info.stop_reason == BREP_VKST_STOP_MAX_STEPS && info.closed_flag == 0,
          "Steinmetz witness: rc=OK, n_pts=5, STOP_MAX_STEPS");

    /* 4b. Full closed loop on Plane(3y+4z=0) ∩ CylZ(R=5) ellipse! */
    BrepVkabSurf pl = make_tilt_plane();
    BrepVkabSurf cyl5 = make_cyl_z(1, 5);
    BrepVkstMarchCfg ell_cfg = {
        {80, 0, 0, 16}, 1, 1, 1,
        -10, -10, -10, 10, 10, 10,
        120, 4, 1, 2, 1, 2, 1, 4, 128
    };
    rc = leanqbe_brep_vkst_march_ssi_segment(&pl, &cyl5, &ell_cfg, pts, &info);
    check(rc == BREP_VKST_OK && info.stop_reason == BREP_VKST_STOP_CLOSED_LOOP &&
          info.closed_flag == 1 && info.n_pts >= 4 && info.n_pts <= 121,
          "Plane∩Cyl ellipse full march terminates with STOP_CLOSED_LOOP & closed_flag=1");

    /* Verify every emitted ellipse sample lies within certified tolerances. */
    bool all_cert = true;
    for (uint64_t i = 0; i < info.n_pts; i++) {
        BrepVkstSurfGradOut ga, gb;
        if (leanqbe_brep_vkst_eval_surf_grad_q(&pl, &pts[i], &ga) != BREP_VKST_OK ||
            leanqbe_brep_vkst_eval_surf_grad_q(&cyl5, &pts[i], &gb) != BREP_VKST_OK) {
            all_cert = false;
            break;
        }
        __int128 va = i128_val(ga.val); if (va < 0) va = -va;
        __int128 vb = i128_val(gb.val); if (vb < 0) vb = -vb;
        if (va > (__int128)(2U * ga.q_scale) || vb > (__int128)(2U * gb.q_scale)) {
            all_cert = false;
            break;
        }
    }
    check(all_cert, "Every emitted sample of closed ellipse loop satisfies |F_A|,|F_B| <= tol");

    /* 4c. Boundary box clip: tight AABB xmax = 6, ymax = 3 -> STOP_BOUNDARY_BOX. */
    BrepVkstMarchCfg box_cfg = ell_cfg;
    box_cfg.ymax = 3;
    rc = leanqbe_brep_vkst_march_ssi_segment(&pl, &cyl5, &box_cfg, pts, &info);
    check(rc == BREP_VKST_OK && info.stop_reason == BREP_VKST_STOP_BOUNDARY_BOX &&
          info.n_pts >= 2 && info.closed_flag == 0,
          "Tight AABB march terminates cleanly with STOP_BOUNDARY_BOX");

    /* 4d. Singularity stop: tangent CylZ(R=5) ∩ Plane(x=5) at (5,0,0) -> STOP_SINGULAR. */
    BrepVkabSurf px5 = make_plane_x5();
    BrepVkstMarchCfg sing_cfg = ell_cfg;
    sing_cfg.p_start.x_q = 80; sing_cfg.p_start.y_q = 0; sing_cfg.p_start.z_q = 0;
    rc = leanqbe_brep_vkst_march_ssi_segment(&cyl5, &px5, &sing_cfg, pts, &info);
    check(rc == BREP_VKST_OK && info.stop_reason == BREP_VKST_STOP_SINGULAR && info.n_pts == 1,
          "Tangent pair march stops immediately with STOP_SINGULAR (n_pts=1)");

    /* 4e. Off-by-1 capacity failure & uncertified start rejection. */
    BrepVkstMarchCfg cap_cfg = st_cfg;
    cap_cfg.out_cap = 3;
    rc = leanqbe_brep_vkst_march_ssi_segment(&cx10, &cz10, &cap_cfg, pts, &info);
    check(rc == BREP_VKST_ERR_CAPACITY && info.n_pts == 3,
          "March with out_cap=3 on 4-step curve returns ERR_CAPACITY");

    BrepVkstMarchCfg bad_st = st_cfg;
    bad_st.p_start.x_q = 0; /* (0, 8, 6) not on CylZ(R=10) */
    rc = leanqbe_brep_vkst_march_ssi_segment(&cx10, &cz10, &bad_st, pts, &info);
    check(rc == BREP_VKST_ERR_CERT_FAIL,
          "March with uncertified start point fails closed with ERR_CERT_FAIL");
}

static void test_detect_branch_and_split(void) {
    printf("[Test 5] brep_vkst_detect_branch_and_split (plane crossings + singularity + cap)\n");
    BrepVkabSurf pl = make_tilt_plane();
    BrepVkabSurf cyl5 = make_cyl_z(1, 5);
    BrepVkstRatPt3 pts[128];
    BrepVkstMarchOut minfo;
    BrepVkstMarchCfg ell_cfg = {
        {80, 0, 0, 16}, 1, 1, 1,
        -10, -10, -10, 10, 10, 10,
        120, 4, 1, 2, 1, 2, 1, 4, 128
    };
    uint64_t rc = leanqbe_brep_vkst_march_ssi_segment(&pl, &cyl5, &ell_cfg, pts, &minfo);
    check(rc == BREP_VKST_OK && minfo.n_pts >= 4, "Prepared closed ellipse chain for splitter");

    /* Split planes x = 0 and y = 0 (crosses ellipse at 4 cardinal points). */
    BrepVkstPlane planes[2] = {
        {1, 0, 0, 0},
        {0, 1, 0, 0}
    };
    BrepVkstSplitEvt evts[32];
    BrepVkstSplitOut sinfo;
    BrepVkstSplitIn sinp = {pts, minfo.n_pts, planes, 2, 32, 0};
    rc = leanqbe_brep_vkst_detect_branch_and_split(&pl, &cyl5, &sinp, evts, &sinfo);
    bool asc = true;
    for (uint64_t i = 1; i < sinfo.n_splits; i++) {
        if (evts[i - 1].sample_idx >= evts[i].sample_idx) asc = false;
    }
    check(rc == BREP_VKST_OK && sinfo.n_splits >= 4 && asc,
          "Ellipse split by x=0 & y=0 finds >= 4 crossings in strictly ascending order");

    /* Singularity split: tangent CylZ(R=5) ∩ Plane(x=5) at (5,0,0) -> SPLIT_SINGULAR. */
    BrepVkabSurf px5 = make_plane_x5();
    BrepVkstRatPt3 spts[2] = {{5, 0, 0, 1}, {5, 0, 2, 1}};
    BrepVkstSplitIn sing_in = {spts, 2, NULL, 0, 8, 0};
    rc = leanqbe_brep_vkst_detect_branch_and_split(&cyl5, &px5, &sing_in, evts, &sinfo);
    check(rc == BREP_VKST_OK && sinfo.n_splits == 2 &&
          evts[0].sample_idx == 0 && evts[0].kind == BREP_VKST_SPLIT_SINGULAR &&
          evts[1].sample_idx == 1 && evts[1].kind == BREP_VKST_SPLIT_SINGULAR,
          "Tangent pair emits SPLIT_SINGULAR events at exact singular indices");

    /* Off-by-1 capacity failure. */
    BrepVkstSplitIn cap_in = {pts, minfo.n_pts, planes, 2, 2, 0};
    rc = leanqbe_brep_vkst_detect_branch_and_split(&pl, &cyl5, &cap_in, evts, &sinfo);
    check(rc == BREP_VKST_ERR_CAPACITY,
          "Splitter with out_cap=2 on >=4 crossings returns ERR_CAPACITY");
}

static void test_fit_hermite_bezier_seg(void) {
    printf("[Test 6] brep_vkst_fit_hermite_bezier_seg (interpolation, tangents, AABB, fail-closed)\n");
    BrepVkstHermiteIn hin = {
        {5, 0, 0, 1}, 0, 40, -30, 0,
        {0, 5, -3, 1}, -40, 0, 0, 1, 10, 0
    };
    BrepVkstBezierOut bout;
    uint64_t rc = leanqbe_brep_vkst_fit_hermite_bezier_seg(&hin, &bout);
    /* W = 3 * 1 * 1 * 10 = 30; k0 = 30, k1 = 30, kt = 1:
     * B0 = (150, 0, 0), B1 = (150, 40, -30), B2 = (40, 150, -90), B3 = (0, 150, -90). */
    check(rc == BREP_VKST_OK && bout.w_den == 30 &&
          bout.b0x == 150 && bout.b0y == 0 && bout.b0z == 0 &&
          bout.b1x == 150 && bout.b1y == 40 && bout.b1z == -30 &&
          bout.b2x == 40 && bout.b2y == 150 && bout.b2z == -90 &&
          bout.b3x == 0 && bout.b3y == 150 && bout.b3z == -90,
          "Exact rational cubic Bezier control polygon matches Hermite formula");
    check(3 * (bout.b1x - bout.b0x) * 10 == 30 * 0 &&
          3 * (bout.b1y - bout.b0y) * 10 == 30 * 40 &&
          3 * (bout.b1z - bout.b0z) * 10 == 30 * (-30) &&
          3 * (bout.b3x - bout.b2x) * 10 == 30 * (-40),
          "Exact endpoint tangent derivatives B'(0) = (1/10)*T0 and B'(1) = (1/10)*T1");
    check(bout.min_x == 0 && bout.max_x == 5 &&
          bout.min_y == 0 && bout.max_y == 5 &&
          bout.min_z == -3 && bout.max_z == 0,
          "Exact tight convex-hull integer AABB [0..5] x [0..5] x [-3..0]");

    /* Fail-closed: zero endpoint tangent rejected. */
    BrepVkstHermiteIn bad_h = hin;
    bad_h.t0x = 0; bad_h.t0y = 0; bad_h.t0z = 0;
    check(leanqbe_brep_vkst_fit_hermite_bezier_seg(&bad_h, &bout) == BREP_VKST_ERR_DEGENERATE,
          "Hermite fitter rejects zero endpoint tangent with ERR_DEGENERATE");
}

static void test_guard_pages(void) {
    printf("[Test 7] mprotect(PROT_NONE) guard-page tight-buffer tests across all 6 exports\n");
    size_t m1, m2, m3, m4, m5, m6, m7, m8;
    void *b1, *b2, *b3, *b4, *b5, *b6, *b7, *b8;

    BrepVkabSurf *sa = (BrepVkabSurf *)alloc_guarded(sizeof(BrepVkabSurf), &m1, &b1);
    BrepVkabSurf *sb = (BrepVkabSurf *)alloc_guarded(sizeof(BrepVkabSurf), &m2, &b2);
    BrepVkstRatPt3 *pt = (BrepVkstRatPt3 *)alloc_guarded(sizeof(BrepVkstRatPt3), &m3, &b3);
    BrepVkstSurfGradOut *gout = (BrepVkstSurfGradOut *)alloc_guarded(sizeof(BrepVkstSurfGradOut), &m4, &b4);
    BrepVkstTangentOut *tout = (BrepVkstTangentOut *)alloc_guarded(sizeof(BrepVkstTangentOut), &m5, &b5);
    BrepVkstNewtonOut *nout = (BrepVkstNewtonOut *)alloc_guarded(sizeof(BrepVkstNewtonOut), &m6, &b6);
    BrepVkstRatPt3 *mpts = (BrepVkstRatPt3 *)alloc_guarded(8U * sizeof(BrepVkstRatPt3), &m7, &b7);
    BrepVkstMarchOut *minfo = (BrepVkstMarchOut *)alloc_guarded(sizeof(BrepVkstMarchOut), &m8, &b8);
    check(sa && sb && pt && gout && tout && nout && mpts && minfo,
          "Allocated 8 PROT_NONE-guarded buffers");
    if (!(sa && sb && pt && gout && tout && nout && mpts && minfo)) return;

    *sa = make_cyl_x(2, 10);
    *sb = make_cyl_z(3, 10);
    pt->x_q = 96; pt->y_q = 128; pt->z_q = 96; pt->q = 16;

    uint64_t r1 = leanqbe_brep_vkst_eval_surf_grad_q(sa, pt, gout);
    uint64_t r2 = leanqbe_brep_vkst_ssi_tangent_q(sa, sb, pt, tout);
    BrepVkstNewtonCfg ncfg = {16, 2, 1, 2, 1, 4};
    uint64_t r3 = leanqbe_brep_vkst_newton_project_step(sa, sb, pt, &ncfg, nout);
    BrepVkstMarchCfg mcfg = {
        {96, 128, 96, 16}, 1, 1, 2,
        -12, -12, -12, 12, 12, 12,
        4, 4, 1, 2, 1, 2, 1, 4, 8
    };
    uint64_t r4 = leanqbe_brep_vkst_march_ssi_segment(sa, sb, &mcfg, mpts, minfo);
    check(r1 == BREP_VKST_OK && r2 == BREP_VKST_OK && r3 == BREP_VKST_OK &&
          r4 == BREP_VKST_OK && minfo->n_pts == 5,
          "Exports 1..4 execute cleanly flush against PROT_NONE guard pages");

    size_t m9, m10, m11, m12;
    void *b9, *b10, *b11, *b12;
    BrepVkstSplitEvt *sevts = (BrepVkstSplitEvt *)alloc_guarded(4U * sizeof(BrepVkstSplitEvt), &m9, &b9);
    BrepVkstSplitOut *sinfo = (BrepVkstSplitOut *)alloc_guarded(sizeof(BrepVkstSplitOut), &m10, &b10);
    BrepVkstHermiteIn *hin = (BrepVkstHermiteIn *)alloc_guarded(sizeof(BrepVkstHermiteIn), &m11, &b11);
    BrepVkstBezierOut *bout = (BrepVkstBezierOut *)alloc_guarded(sizeof(BrepVkstBezierOut), &m12, &b12);
    check(sevts && sinfo && hin && bout, "Allocated 4 additional PROT_NONE-guarded buffers");
    if (sevts && sinfo && hin && bout) {
        BrepVkstPlane pl0 = {1, 0, 0, -6};
        BrepVkstSplitIn sinp = {mpts, minfo->n_pts, &pl0, 1, 4, 0};
        uint64_t r5 = leanqbe_brep_vkst_detect_branch_and_split(sa, sb, &sinp, sevts, sinfo);
        memset(hin, 0, sizeof(*hin));
        hin->p0 = mpts[0]; hin->t0x = tout->tx; hin->t0y = tout->ty; hin->t0z = tout->tz;
        hin->p1 = mpts[4]; hin->t1x = minfo->last_tx; hin->t1y = minfo->last_ty; hin->t1z = minfo->last_tz;
        hin->c_num = 1; hin->c_den = 1000;
        uint64_t r6 = leanqbe_brep_vkst_fit_hermite_bezier_seg(hin, bout);
        check(r5 == BREP_VKST_OK && r6 == BREP_VKST_OK && bout->w_den == 3U * 16U * 16U * 1000U,
              "Exports 5..6 execute cleanly flush against PROT_NONE guard pages");
        munmap(b9, m9); munmap(b10, m10); munmap(b11, m11); munmap(b12, m12);
    }
    munmap(b1, m1); munmap(b2, m2); munmap(b3, m3); munmap(b4, m4);
    munmap(b5, m5); munmap(b6, m6); munmap(b7, m7); munmap(b8, m8);
}

int main(void) {
    printf("=== Extension 3 Verified Pure-GPR SSI Curve Tracer Live x86-64 E2E ===\n");
    test_eval_surf_grad_q();
    test_ssi_tangent_q();
    test_newton_project_step();
    test_march_ssi_segment();
    test_detect_branch_and_split();
    test_fit_hermite_bezier_seg();
    test_guard_pages();
    printf("=== Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
