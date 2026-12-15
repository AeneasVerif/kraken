/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_hlr_test.c — Native Analytical 2D HLR & Silhouette Regression Suite.
 *
 * Covers:
 *   1. All 14 T60-T62 periodic-sliver analytical silhouette cases (cylinders,
 *      cones, frustums, hemispheres, full sphere, axial & equatorial tori)
 *      asserting projected 2D silhouette area rel_err <= 1e-6, zero wrapped
 *      > 2*pi periodic arcs, and zero phantom internal loops, plus oblique
 *      torus silhouette & literal 0.5-deg angular-sliver wedge face.
 *   2. Box with through-hole (front, top, isometric views: exact visible/hidden
 *      splitting, hidden bore rulings, hole-subtracted projected area).
 *   3. L-bracket occluding a cylindrical boss (exact partial occlusion split).
 *   4. 30-deg tilted cylinder-on-box Q(sqrt(3)) Boolean + SSI curve HLR.
 *   5. 4-part assembly orthographic views (Shower holder, BasePlate, Collet,
 *      Wedge) via multi-shell brep_hlr_project_shells + SVG export validation.
 */
#define _POSIX_C_SOURCE 200809L
#include "brep_hlr.h"
#include "brep_minkowski.h"
#include "brep_profiles.h"

#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#ifndef M_PI
#define M_PI 3.141592653589793238462643383279502884
#endif

static int g_pass = 0;
static int g_fail = 0;
static double g_max_t60_rel_err = 0.0;
static const char *g_svg_dir = "/tmp/phase4a_hlr_freeform/hlr_svg";

static void ensure_dir(const char *path) {
    char buf[512];
    size_t len = strlen(path);
    if (len >= sizeof(buf)) return;
    memcpy(buf, path, len + 1u);
    for (size_t i = 1; i < len; i++) {
        if (buf[i] == '/') {
            buf[i] = '\0';
            (void)mkdir(buf, 0755);
            buf[i] = '/';
        }
    }
    (void)mkdir(buf, 0755);
}

static BrepNfElem q_i64(i64 n) {
    BrepNfElem e;
    nfe_init(&e, 1u);
    nfe_set_i64(&e, 1u, n, 1);
    return e;
}

static bool audit_hlr_result(const BrepHlrResult *res, int *n_wrapped_out, int *n_nan_out) {
    int wrapped = 0, nans = 0;
    for (u32 i = 0; i < res->n_curves; i++) {
        const BrepHlrCurve2D *c = &res->curves[i];
        if (!isfinite(c->p0[0]) || !isfinite(c->p0[1]) || !isfinite(c->p1[0]) || !isfinite(c->p1[1])) {
            nans++;
        }
        if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
            double span = fabs(c->a1 - c->a0);
            if (!isfinite(span) || !isfinite(c->rx) || !isfinite(c->ry)) nans++;
            if (span > 2.0 * M_PI + 1e-9) wrapped++;
        }
    }
    if (n_wrapped_out) *n_wrapped_out = wrapped;
    if (n_nan_out) *n_nan_out = nans;
    return (wrapped == 0 && nans == 0);
}

static bool check_svg_nonempty(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) return false;
    char hdr[64] = {0};
    size_t n = fread(hdr, 1, sizeof(hdr) - 1u, fp);
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fclose(fp);
    return (n > 20 && sz > 150 && strstr(hdr, "<?xml") != NULL);
}

/* Exact analytical 2D projected area formulas matching occt_hlr_regressions_test.c */
static double calc_cyl_proj_area(double r, double h, double vx, double vy, double vz) {
    double norm = sqrt(vx * vx + vy * vy + vz * vz);
    double cos_t = fabs(vz) / norm;
    double sin_t = sqrt(vx * vx + vy * vy) / norm;
    return M_PI * r * r * cos_t + 2.0 * r * h * sin_t;
}

static double calc_frustum_proj_area(double r1, double r2, double h,
                                     double vx, double vy, double vz) {
    double norm = sqrt(vx * vx + vy * vy + vz * vz);
    double cos_t = fabs(vz) / norm;
    double sin_t = sqrt(vx * vx + vy * vy) / norm;
    if (sin_t < 1e-12) return M_PI * fmax(r1, r2) * fmax(r1, r2);
    if (cos_t < 1e-12) return (r1 + r2) * h;
    double tan_a = fabs(r1 - r2) / h;
    double sin_psi = (tan_a * cos_t) / sin_t;
    if (sin_psi >= 1.0) return M_PI * fmax(r1, r2) * fmax(r1, r2) * cos_t;
    double psi = asin(sin_psi);
    double cot_psi = cos(psi) / sin_psi;
    double rmax = fmax(r1, r2), rmin = fmin(r1, r2);
    return cos_t * (cot_psi * (rmax * rmax - rmin * rmin)
                    + 0.5 * (M_PI + 2.0 * psi) * rmax * rmax
                    + 0.5 * (M_PI - 2.0 * psi) * rmin * rmin);
}

static double calc_hemi_proj_area(double r, double vx, double vy, double vz) {
    double norm = sqrt(vx * vx + vy * vy + vz * vz);
    double cos_t = fabs(vz) / norm;
    return 0.5 * M_PI * r * r * (1.0 + cos_t);
}

static bool run_t60_case(const char *id, const BrepShell *sh,
                         double vx, double vy, double vz,
                         double exp_area, double rel_tol,
                         u32 min_outlines, bool track_max_err) {
    double orig[3] = { 0.0, 0.0, 0.0 };
    double vdir[3] = { vx, vy, vz };
    BrepHlrProj proj;
    brep_hlr_proj_from_dir(&proj, orig, vdir);
    BrepHlrResult res;
    u64 rc = brep_hlr_project_shell(sh, &proj, &res);

    int wrapped = 0, nans = 0;
    bool audit_ok = (rc == BREP_OK) && audit_hlr_result(&res, &wrapped, &nans);
    double got_area = brep_hlr_projected_area(&res);
    double rel_err = fabs(got_area - exp_area) / fmax(1.0, fabs(exp_area));
    if (track_max_err && rel_err > g_max_t60_rel_err) g_max_t60_rel_err = rel_err;

    char svg_path[512];
    snprintf(svg_path, sizeof(svg_path), "%s/%s.svg", g_svg_dir, id);
    u64 erc = brep_hlr_export_svg(&res, svg_path, 0.0, true);
    bool svg_ok = (erc == BREP_OK) && check_svg_nonempty(svg_path);

    bool ok = audit_ok && svg_ok && (res.n_visible > 0u)
              && (res.n_outlines >= min_outlines)
              && (rel_err <= rel_tol);
    if (ok) {
        g_pass++;
        printf("  [PASS] %-28s | V=%3u H=%3u Out=%2u wrap=%d | area=%12.4f exp=%12.4f rel=%.2e\n",
               id, res.n_visible, res.n_hidden, res.n_outlines, wrapped,
               got_area, exp_area, rel_err);
    } else {
        g_fail++;
        printf("  [FAIL] %-28s | rc=%llu V=%3u H=%3u Out=%2u wrap=%d nan=%d svg=%d | area=%12.4f exp=%12.4f rel=%.2e (tol=%.1e)\n",
               id, (unsigned long long)rc, res.n_visible, res.n_hidden, res.n_outlines,
               wrapped, nans, svg_ok ? 1 : 0, got_area, exp_area, rel_err, rel_tol);
    }
    brep_hlr_result_free(&res);
    return ok;
}

static bool certified_bool(BrepCtx *ctx, BrepShell *out,
                           const BrepShell *a, const BrepShell *b, u64 op) {
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, out, &wit, a, b, op);
    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, out, a, b) : BREP_ERR_CERT_FAIL;
    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK) {
        brep_shell_free(out);
        return false;
    }
    return true;
}

/* ============================================================================
 * Suite 1: 14 T60-T62 Periodic-Sliver Analytical Silhouette Cases + Oblique Torus
 * ============================================================================ */

static void test_t60_t62_sliver_suite(BrepCtx *ctx) {
    printf("\n=== [1/5] T60-T62 Periodic-Sliver Analytical Silhouette Suite (14 exact + 2 extras) ===\n");
    BrepNumField nf_q;
    nf_init_field(&nf_q, BREP_NF_Q);

    /* T60a: Cylinder R=250, H=500, vdir=(-5, 1e8, 1e8) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(500), r = q_i64(250);
        BrepShell sh = {0};
        if (brep_make_cyl_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r) == BREP_OK) {
            run_t60_case("T60a_cyl_r250_sliver_neg", &sh, -5.0, 1e8, 1e8,
                         calc_cyl_proj_area(250.0, 500.0, -5.0, 1e8, 1e8), 1e-6, 2u, true);
        } else g_fail++;
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    }

    /* T60b: Cylinder R=1000, H=2000, vdir=(5, 1e8, 1e8) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(2000), r = q_i64(1000);
        BrepShell sh = {0};
        if (brep_make_cyl_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r) == BREP_OK) {
            run_t60_case("T60b_cyl_r1000_sliver_pos", &sh, 5.0, 1e8, 1e8,
                         calc_cyl_proj_area(1000.0, 2000.0, 5.0, 1e8, 1e8), 1e-6, 2u, true);
        } else g_fail++;
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    }

    /* T60c & T60d: Cylinder R=20, H=40, axial view + 0.001-deg angular sliver view */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(40), r = q_i64(20);
        BrepShell sh = {0};
        if (brep_make_cyl_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r) == BREP_OK) {
            run_t60_case("T60c_cyl_r20_axial", &sh, 0.0, 0.0, 1.0,
                         M_PI * 400.0, 1e-6, 0u, true);
            double ang = 0.001 * M_PI / 180.0;
            run_t60_case("T60d_cyl_r20_0p001deg", &sh, sin(ang), cos(ang), 1.0,
                         calc_cyl_proj_area(20.0, 40.0, sin(ang), cos(ang), 1.0), 1e-6, 2u, true);
        } else g_fail += 2;
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    }

    /* T61a & T61c: Cone R1=12, H=20 (exact 3-4-5 slope), periodic sliver + steep top inside opening angle */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), zb = q_i64(0), za = q_i64(20), rb = q_i64(12);
        BrepShell sh = {0};
        if (brep_make_cone_z_nf(&sh, BREP_NF_Q, cx, cy, zb, za, rb) == BREP_OK) {
            run_t60_case("T61a_cone_r12_h20_sliver", &sh, -59999996.0, 80000003.0, 1e8,
                         calc_frustum_proj_area(12.0, 0.0, 20.0, -59999996.0, 80000003.0, 1e8),
                         1e-6, 2u, true);
            /* Steep view: |a.N| = 10/sqrt(102) = 0.9901 > cos(atan(3/5)) = 0.8575 -> 0 side rulings! */
            run_t60_case("T61c_cone_r12_steep_top", &sh, 1.0, 1.0, 10.0,
                         calc_frustum_proj_area(12.0, 0.0, 20.0, 1.0, 1.0, 10.0),
                         1e-6, 0u, true);
        } else g_fail += 2;
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&zb); nfe_clear(&za); nfe_clear(&rb);
    }

    /* T61b: Frustum R1=12, R2=6, H=10, periodic sliver */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(10), r0 = q_i64(12), r1 = q_i64(6);
        BrepShell sh = {0};
        if (brep_make_cone_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r0, &r1) == BREP_OK) {
            run_t60_case("T61b_frustum_r12_r6_sliver", &sh, -59999996.0, 80000003.0, 1e8,
                         calc_frustum_proj_area(12.0, 6.0, 10.0, -59999996.0, 80000003.0, 1e8),
                         1e-6, 2u, true);
        } else g_fail++;
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0); nfe_clear(&r1);
    }

    /* T61d: Frustum R1=10, R2=5, H=15, 0.01-deg side view */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(15), r0 = q_i64(10), r1 = q_i64(5);
        BrepShell sh = {0};
        if (brep_make_cone_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r0, &r1) == BREP_OK) {
            double ang = 0.01 * M_PI / 180.0;
            run_t60_case("T61d_frustum_0p01deg_side", &sh, sin(ang), cos(ang), 0.0,
                         (10.0 + 5.0) * 15.0, 1e-6, 2u, true);
        } else g_fail++;
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0); nfe_clear(&r1);
    }

    /* T62a & T62b: Upper hemisphere R=10, top & underside 45-deg sliver views */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), cz = q_i64(0), r = q_i64(10);
        BrepShell sph = {0}, box = {0}, hemi = {0};
        bool ok = (brep_make_sphere_nf(&sph, BREP_NF_Q, cx, cy, cz, r) == BREP_OK)
               && (brep_make_box_i64(&box, -20, -20, 0, 20, 20, 20) == BREP_OK)
               && certified_bool(ctx, &hemi, &sph, &box, BREP_OP_INTERSECTION);
        if (ok) {
            run_t60_case("T62a_hemi_r10_top_sliver", &hemi, -5.0, 1e8, 1e8,
                         calc_hemi_proj_area(10.0, -5.0, 1e8, 1e8), 1e-6, 1u, true);
            run_t60_case("T62b_hemi_r10_bot_sliver", &hemi, 5.0, 1e8, -1e8,
                         calc_hemi_proj_area(10.0, 5.0, 1e8, -1e8), 1e-6, 1u, true);
        } else g_fail += 2;
        brep_shell_free(&hemi); brep_shell_free(&box); brep_shell_free(&sph);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
    }

    /* T62c: Upper hemisphere R=100, top 45-deg sliver view */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), cz = q_i64(0), r = q_i64(100);
        BrepShell sph = {0}, box = {0}, hemi = {0};
        bool ok = (brep_make_sphere_nf(&sph, BREP_NF_Q, cx, cy, cz, r) == BREP_OK)
               && (brep_make_box_i64(&box, -200, -200, 0, 200, 200, 200) == BREP_OK)
               && certified_bool(ctx, &hemi, &sph, &box, BREP_OP_INTERSECTION);
        if (ok) {
            run_t60_case("T62c_hemi_r100_top_sliver", &hemi, -5.0, 1e8, 1e8,
                         calc_hemi_proj_area(100.0, -5.0, 1e8, 1e8), 1e-6, 1u, true);
        } else g_fail++;
        brep_shell_free(&hemi); brep_shell_free(&box); brep_shell_free(&sph);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
    }

    /* T62d: Full sphere R=15, 0.001-deg oblique sliver view */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), cz = q_i64(0), r = q_i64(15);
        BrepShell sph = {0};
        if (brep_make_sphere_nf(&sph, BREP_NF_Q, cx, cy, cz, r) == BREP_OK) {
            run_t60_case("T62d_sphere_r15_sliver", &sph, 1.0, 100000.0, 100000.0,
                         M_PI * 225.0, 1e-6, 1u, true);
        } else g_fail++;
        brep_shell_free(&sph);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
    }

    /* T62e, T62f & T62g: Torus R=20, r=6 (axial, equatorial, and oblique views!) */
    {
        BrepNfElem R = q_i64(20), r = q_i64(6);
        BrepShell tor = {0};
        if (brep_make_torus_nf(&tor, BREP_NF_Q, R, r) == BREP_OK) {
            run_t60_case("T62e_torus_axial", &tor, 0.0, 0.0, 1.0,
                         4.0 * M_PI * 20.0 * 6.0, 1e-6, 2u, true);
            run_t60_case("T62f_torus_equatorial", &tor, 0.0, 1.0, 0.0,
                         4.0 * 20.0 * 6.0 + M_PI * 36.0, 1e-6, 2u, true);

            /* Oblique torus view: verify explicit psi(phi) branches, zero wrap, positive area */
            double orig[3] = {0, 0, 0}, vdir[3] = { 1.0, 100000.0, 100000.0 };
            BrepHlrProj proj;
            brep_hlr_proj_from_dir(&proj, orig, vdir);
            BrepHlrResult res;
            u64 rc = brep_hlr_project_shell(&tor, &proj, &res);
            int wrapped = 0, nans = 0;
            bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &wrapped, &nans);
            double area = brep_hlr_projected_area(&res);
            char svg_path[512];
            snprintf(svg_path, sizeof(svg_path), "%s/T62g_torus_oblique.svg", g_svg_dir);
            bool sok = (brep_hlr_export_svg(&res, svg_path, 0.0, true) == BREP_OK) && check_svg_nonempty(svg_path);
            bool ok = aok && sok && res.n_outlines >= 2u && res.n_visible >= 2u && area > 500.0 && area < 2200.0;
            if (ok) {
                g_pass++;
                printf("  [PASS] %-28s | V=%3u H=%3u Out=%2u wrap=%d | oblique area=%10.4f\n",
                       "T62g_torus_oblique", res.n_visible, res.n_hidden, res.n_outlines, wrapped, area);
            } else {
                g_fail++;
                printf("  [FAIL] %-28s | rc=%llu V=%u H=%u Out=%u wrap=%d area=%.4f\n",
                       "T62g_torus_oblique", (unsigned long long)rc, res.n_visible, res.n_hidden, res.n_outlines, wrapped, area);
            }
            brep_hlr_result_free(&res);
        } else g_fail += 3;
        brep_shell_free(&tor);
        nfe_clear(&R); nfe_clear(&r);
    }

    /* T60e: Literal 0.5-deg narrow cylindrical arc sliver wedge via brep_profiles Cayley snap */
    {
        BrepProfSeg2D segs[3];
        for (int k = 0; k < 3; k++) brep_prof_seg_init(&segs[k]);
        double rad = 50.0, ang = 0.5 * M_PI / 180.0;
        bool sn = brep_prof_snap_arc_f64(&segs[0], rad, 0.0, rad * cos(ang), rad * sin(ang),
                                         0.0, 0.0, true, 1ULL, 1000000LL, 1e-9);
        brep_prof_seg_set_line_i64(&segs[1], 0, 0, 0, 0, 2ULL);
        brep_prof_seg_set_line_i64(&segs[2], 0, 0, 0, 0, 3ULL);
        /* Set center vertex (0,0) explicitly between seg1 and seg2 */
        br_set_i64(&segs[1].u1, 0, 1); br_set_i64(&segs[1].v1, 0, 1);
        br_set_i64(&segs[2].u0, 0, 1); br_set_i64(&segs[2].v0, 0, 1);
        br_copy(&segs[1].u0, &segs[0].u1); br_copy(&segs[1].v0, &segs[0].v1);
        br_copy(&segs[2].u1, &segs[0].u0); br_copy(&segs[2].v1, &segs[0].v0);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 3u; lp.segs = segs;
        BrepBigRat o[3], u[3], v[3], n[3], tb[3], tt[3];
        for (int c = 0; c < 3; c++) {
            br_init(&o[c]); br_init(&u[c]); br_init(&v[c]); br_init(&n[c]); br_init(&tb[c]); br_init(&tt[c]);
        }
        br_set_i64(&u[0], 1, 1); br_set_i64(&v[1], 1, 1); br_set_i64(&n[2], 1, 1);
        br_set_i64(&tb[2], 0, 1); br_set_i64(&tt[2], 20, 1);
        BrepShell wedge = {0};
        u64 rc = sn ? brep_make_extrude_profile_rat(&wedge, o, u, v, n, tb, tt, &lp, 1u, 10ULL, 11ULL, 0u, 1u)
                    : BREP_ERR_DEGENERATE;
        if (rc == BREP_OK) {
            /* Top view: exact sector area 0.5 * R^2 * theta */
            double x0 = br_to_double(&segs[0].u0), y0 = br_to_double(&segs[0].v0);
            double x1 = br_to_double(&segs[0].u1), y1 = br_to_double(&segs[0].v1);
            double actual_ang = atan2(y1, x1) - atan2(y0, x0);
            double r_act = hypot(x0, y0);
            run_t60_case("T60e_sliver_0p5deg_wedge", &wedge, 0.0, 0.0, 1.0,
                         0.5 * r_act * r_act * actual_ang, 1e-5, 0u, false);
        } else {
            g_fail++;
            printf("  [FAIL] T60e_sliver_0p5deg_wedge: build rc=%llu\n", (unsigned long long)rc);
        }
        brep_shell_free(&wedge);
        brep_prof_loop_clear(&lp);
        for (int k = 0; k < 3; k++) brep_prof_seg_clear(&segs[k]);
        for (int c = 0; c < 3; c++) {
            br_clear(&o[c]); br_clear(&u[c]); br_clear(&v[c]); br_clear(&n[c]); br_clear(&tb[c]); br_clear(&tt[c]);
        }
    }

    nf_clear(&nf_q);
}

/* ============================================================================
 * Suite 2: Box with Through-Hole (Front, Top, Isometric Views)
 * ============================================================================ */

static void test_box_through_hole(BrepCtx *ctx) {
    printf("\n=== [2/5] Box with Through-Hole (Front, Top, Isometric Views) ===\n");
    BrepNumField nf_q;
    nf_init_field(&nf_q, BREP_NF_Q);
    BrepNfElem cx = q_i64(10), cy = q_i64(10), z0 = q_i64(-2), z1 = q_i64(22), r = q_i64(4);
    BrepShell box = {0}, bore = {0}, part = {0};
    bool ok_b = (brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20) == BREP_OK)
             && (brep_make_cyl_z_nf_elem(&bore, &nf_q, &cx, &cy, &z0, &z1, &r) == BREP_OK)
             && certified_bool(ctx, &part, &box, &bore, BREP_OP_DIFFERENCE);
    brep_shell_free(&box); brep_shell_free(&bore);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    nf_clear(&nf_q);
    if (!ok_b) { g_fail += 3; printf("  [FAIL] box_through_hole build failed\n"); return; }

    double orig[3] = { 10.0, 10.0, 10.0 };

    /* Front view (0, -1, 0): 4 visible box outer edges (area=400), >=2 hidden bore silhouette lines */
    {
        double vd[3] = { 0.0, -1.0, 0.0 };
        BrepHlrProj proj; brep_hlr_proj_from_dir(&proj, orig, vd);
        BrepHlrResult res;
        u64 rc = brep_hlr_project_shell(&part, &proj, &res);
        int w = 0, nn = 0;
        bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
        double area = brep_hlr_projected_area(&res);
        double rel = fabs(area - 400.0) / 400.0;
        char sp[512]; snprintf(sp, sizeof(sp), "%s/box_hole_front.svg", g_svg_dir);
        bool sok = (brep_hlr_export_svg(&res, sp, 0.0, true) == BREP_OK) && check_svg_nonempty(sp);
        bool ok = aok && sok && res.n_visible == 4u && res.n_hidden >= 2u && rel < 1e-6;
        if (ok) g_pass++; else g_fail++;
        printf("  [%s] box_hole_front       | V=%2u H=%2u Out=%u splits=%u area=%.4f (exp=400.0 rel=%.2e)\n",
               ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, res.n_outlines, res.n_splits, area, rel);
        brep_hlr_result_free(&res);
    }

    /* Top view (0, 0, 1): visible box + visible hole circle, area = 400 - 16*pi */
    {
        double vd[3] = { 0.0, 0.0, 1.0 };
        BrepHlrProj proj; brep_hlr_proj_from_dir(&proj, orig, vd);
        BrepHlrResult res;
        u64 rc = brep_hlr_project_shell(&part, &proj, &res);
        int w = 0, nn = 0;
        bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
        double exp_a = 400.0 - 16.0 * M_PI;
        double area = brep_hlr_projected_area(&res);
        double rel = fabs(area - exp_a) / exp_a;
        char sp[512]; snprintf(sp, sizeof(sp), "%s/box_hole_top.svg", g_svg_dir);
        bool sok = (brep_hlr_export_svg(&res, sp, 0.0, true) == BREP_OK) && check_svg_nonempty(sp);
        bool ok = aok && sok && res.n_visible >= 5u && rel < 1e-6;
        if (ok) g_pass++; else g_fail++;
        printf("  [%s] box_hole_top         | V=%2u H=%2u Out=%u splits=%u area=%.4f (exp=%.4f rel=%.2e)\n",
               ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, res.n_outlines, res.n_splits, area, exp_a, rel);
        brep_hlr_result_free(&res);
    }

    /* Isometric view (1, 1, 1): visible + hidden splits on bore & box back edges! */
    {
        double vd[3] = { 1.0, 1.0, 1.0 };
        BrepHlrProj proj; brep_hlr_proj_from_dir(&proj, orig, vd);
        BrepHlrResult res;
        u64 rc = brep_hlr_project_shell(&part, &proj, &res);
        int w = 0, nn = 0;
        bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
        /* Isometric area of 20^3 cube = sqrt(3)*400 = 692.82032302755 (through-hole doesn't open sky along (1,1,1)) */
        double exp_a = sqrt(3.0) * 400.0;
        double area = brep_hlr_projected_area(&res);
        double rel = fabs(area - exp_a) / exp_a;
        char sp[512]; snprintf(sp, sizeof(sp), "%s/box_hole_iso.svg", g_svg_dir);
        bool sok = (brep_hlr_export_svg(&res, sp, 0.0, true) == BREP_OK) && check_svg_nonempty(sp);
        bool ok = aok && sok && res.n_visible >= 10u && res.n_hidden >= 4u && res.n_splits > 0u && rel < 1e-5;
        if (ok) g_pass++; else g_fail++;
        printf("  [%s] box_hole_iso         | V=%2u H=%2u Out=%u splits=%u area=%.4f (exp=%.4f rel=%.2e)\n",
               ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, res.n_outlines, res.n_splits, area, exp_a, rel);
        brep_hlr_result_free(&res);
    }

    brep_shell_free(&part);
}

/* ============================================================================
 * Suite 3: L-Bracket Occluding a Cylindrical Boss
 * ============================================================================ */

static void test_lbracket_occluding_boss(BrepCtx *ctx) {
    printf("\n=== [3/5] L-Bracket Occluding a Cylindrical Boss ===\n");
    BrepNumField nf_q;
    nf_init_field(&nf_q, BREP_NF_Q);
    BrepShell base = {0}, wall = {0}, lbrk = {0}, boss = {0}, comb = {0};
    BrepNfElem cx = q_i64(13), cy = q_i64(10), z0 = q_i64(4), z1 = q_i64(18), r = q_i64(4);
    bool ok_b = (brep_make_box_i64(&base, 0, 0, 0, 20, 20, 4) == BREP_OK)
             && (brep_make_box_i64(&wall, 0, 0, 4, 5, 20, 12) == BREP_OK)
             && certified_bool(ctx, &lbrk, &base, &wall, BREP_OP_UNION)
             && (brep_make_cyl_z_nf_elem(&boss, &nf_q, &cx, &cy, &z0, &z1, &r) == BREP_OK)
             && certified_bool(ctx, &comb, &lbrk, &boss, BREP_OP_UNION);
    brep_shell_free(&base); brep_shell_free(&wall); brep_shell_free(&lbrk); brep_shell_free(&boss);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    nf_clear(&nf_q);
    if (!ok_b) { g_fail++; printf("  [FAIL] lbracket_boss build failed\n"); return; }

    /* View from -X (-1, 0, 0): vertical wall x in [0,5], z in [0,12] occludes boss z in [4,12],
     * while boss top z in [12,18] protrudes visibly above the wall!
     * Exact projected area = 20*12 (wall) + 8*6 (protruding boss diam 8 x height 6) = 288.0! */
    double orig[3] = { 0.0, 10.0, 10.0 }, vd[3] = { -1.0, 0.0, 0.0 };
    BrepHlrProj proj; brep_hlr_proj_from_dir(&proj, orig, vd);
    BrepHlrResult res;
    u64 rc = brep_hlr_project_shell(&comb, &proj, &res);
    int w = 0, nn = 0;
    bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
    double area = brep_hlr_projected_area(&res);
    double rel = fabs(area - 288.0) / 288.0;
    char sp[512]; snprintf(sp, sizeof(sp), "%s/lbracket_boss_side.svg", g_svg_dir);
    bool sok = (brep_hlr_export_svg(&res, sp, 0.0, true) == BREP_OK) && check_svg_nonempty(sp);
    /* Verify BOTH visible AND hidden outline rulings exist on the partially-occluded boss! */
    u32 vis_out = 0u, hid_out = 0u;
    for (u32 i = 0; i < res.n_curves; i++) {
        if (res.curves[i].edge_class == BREP_HLR_EDGE_OUTLINE) {
            if (res.curves[i].visible) vis_out++; else hid_out++;
        }
    }
    bool ok = aok && sok && vis_out >= 2u && hid_out >= 2u && res.n_splits >= 2u && rel < 1e-6;
    if (ok) g_pass++; else g_fail++;
    printf("  [%s] lbracket_boss_side   | V=%2u H=%2u Out(V=%u,H=%u) splits=%u area=%.4f (exp=288.0 rel=%.2e)\n",
           ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, vis_out, hid_out, res.n_splits, area, rel);
    brep_hlr_result_free(&res);
    brep_shell_free(&comb);
}

/* ============================================================================
 * Suite 4: Tilted 30-deg Cylinder-on-Box Boolean (Q(sqrt(3)))
 * ============================================================================ */

static void test_tilted_cyl_on_box(BrepCtx *ctx) {
    printf("\n=== [4/5] Tilted 30-deg Cylinder-on-Box Boolean (Q(sqrt(3))) ===\n");
    BrepNumField nf_s3;
    nf_init_field(&nf_s3, BREP_NF_SQRT3);
    BrepNfElem c0, z0, z1, r, cs, sn;
    nfe_init(&c0, 2u); nfe_init(&z0, 2u); nfe_init(&z1, 2u); nfe_init(&r, 2u);
    nfe_init(&cs, 2u); nfe_init(&sn, 2u);
    nfe_set_i64(&c0, 2u, 0, 1); nfe_set_i64(&z0, 2u, -5, 1);
    nfe_set_i64(&z1, 2u, 20, 1); nfe_set_i64(&r, 2u, 5, 1);
    brep_exact_angle_trig(BREP_NF_SQRT3, 2, &cs, &sn); /* 30 deg */

    BrepShell cyl0 = {0}, cyl_rot = {0}, box = {0}, comb = {0};
    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], 2u);
            nfe_set_i64(&rot[i][j], 2u, (i == j) ? 1 : 0, 1);
        }
    /* Rotate around Y by 30 deg */
    nfe_copy(&rot[0][0], &cs); nfe_copy(&rot[0][2], &sn);
    nfe_neg(&rot[2][0], &sn);  nfe_copy(&rot[2][2], &cs);
    BrepVec3Nf tr;
    nfe_init(&tr.x, 2u); nfe_init(&tr.y, 2u); nfe_init(&tr.z, 2u);
    nfe_set_i64(&tr.x, 2u, 10, 1); nfe_set_i64(&tr.y, 2u, 10, 1); nfe_set_i64(&tr.z, 2u, 10, 1);

    bool ok_b = (brep_make_cyl_z_nf_elem(&cyl0, &nf_s3, &c0, &c0, &z0, &z1, &r) == BREP_OK)
             && (brep_shell_transform_field(&cyl_rot, &cyl0, &nf_s3, rot, &tr) == BREP_OK)
             && (brep_make_box_i64(&box, 0, 0, 0, 20, 20, 10) == BREP_OK)
             && certified_bool(ctx, &comb, &box, &cyl_rot, BREP_OP_UNION);

    brep_shell_free(&cyl0); brep_shell_free(&cyl_rot); brep_shell_free(&box);
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r); nfe_clear(&cs); nfe_clear(&sn);
    nf_clear_field(&nf_s3);
    if (!ok_b) { g_fail++; printf("  [FAIL] tilted_cyl_on_box build failed\n"); return; }

    double orig[3] = { 10.0, 10.0, 10.0 }, vd[3] = { 1.0, -2.0, 1.5 };
    BrepHlrProj proj; brep_hlr_proj_from_dir(&proj, orig, vd);
    BrepHlrResult res;
    u64 rc = brep_hlr_project_shell(&comb, &proj, &res);
    int w = 0, nn = 0;
    bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
    double area = brep_hlr_projected_area(&res);
    char sp[512]; snprintf(sp, sizeof(sp), "%s/tilted_cyl_box_iso.svg", g_svg_dir);
    bool sok = (brep_hlr_export_svg(&res, sp, 0.0, true) == BREP_OK) && check_svg_nonempty(sp);
    bool ok = aok && sok && res.n_visible >= 10u && res.n_hidden >= 4u && res.n_outlines >= 2u && area > 400.0;
    if (ok) g_pass++; else g_fail++;
    printf("  [%s] tilted_cyl_box_iso   | V=%2u H=%2u Out=%u splits=%u area=%.4f\n",
           ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, res.n_outlines, res.n_splits, area);
    brep_hlr_result_free(&res);
    brep_shell_free(&comb);
}

/* ============================================================================
 * Suite 5: 4-Part Assembly Orthographic Views (Shower holder, BasePlate, Collet, Wedge)
 * ============================================================================ */

static bool translate_shell_q(BrepShell *out, const BrepShell *in, i64 dx, i64 dy, i64 dz) {
    u32 d = in->nf.deg;
    BrepNfElem I[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&I[i][j], d);
            nfe_set_i64(&I[i][j], d, (i == j) ? 1 : 0, 1);
        }
    BrepVec3Nf tr;
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    nfe_set_i64(&tr.x, d, dx, 1); nfe_set_i64(&tr.y, d, dy, 1); nfe_set_i64(&tr.z, d, dz, 1);
    u64 rc = brep_shell_transform_field(out, in, &in->nf, I, &tr);
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) nfe_clear(&I[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return (rc == BREP_OK);
}

static void test_4part_assembly_views(BrepCtx *ctx) {
    printf("\n=== [5/5] 4-Part Assembly Orthographic Views (Shower holder, BasePlate, Collet, Wedge) ===\n");
    BrepNumField nf_q;
    nf_init_field(&nf_q, BREP_NF_Q);
    BrepShell parts[4];
    memset(parts, 0, sizeof(parts));
    bool ok_all = true;

    /* Part 1: Shower holder (frustum body + back block + axial bore + side slot) */
    {
        BrepNfElem c0 = q_i64(0), z0 = q_i64(0), z1 = q_i64(30), r0 = q_i64(14), r1 = q_i64(10);
        BrepNfElem bz0 = q_i64(-2), bz1 = q_i64(32), br = q_i64(7);
        BrepShell cone = {0}, blk = {0}, bore = {0}, slot = {0}, t1 = {0}, t2 = {0};
        ok_all &= (brep_make_cone_z_nf_elem(&cone, &nf_q, &c0, &c0, &z0, &z1, &r0, &r1) == BREP_OK)
               && (brep_make_box_i64(&blk, -16, -6, 0, 0, 6, 30) == BREP_OK)
               && certified_bool(ctx, &t1, &cone, &blk, BREP_OP_UNION)
               && (brep_make_cyl_z_nf_elem(&bore, &nf_q, &c0, &c0, &bz0, &bz1, &br) == BREP_OK)
               && certified_bool(ctx, &t2, &t1, &bore, BREP_OP_DIFFERENCE)
               && (brep_make_box_i64(&slot, 0, -3, -2, 20, 3, 32) == BREP_OK)
               && certified_bool(ctx, &parts[0], &t2, &slot, BREP_OP_DIFFERENCE);
        brep_shell_free(&cone); brep_shell_free(&blk); brep_shell_free(&bore);
        brep_shell_free(&slot); brep_shell_free(&t1); brep_shell_free(&t2);
        nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0); nfe_clear(&r1);
        nfe_clear(&bz0); nfe_clear(&bz1); nfe_clear(&br);
    }

    /* Part 2: BasePlate (disc + central plug + countersunk hole, shifted to x=+50) */
    {
        BrepNfElem c0 = q_i64(0), z0 = q_i64(0), z1 = q_i64(6), r0 = q_i64(18);
        BrepNfElem pz1 = q_i64(14), pr = q_i64(8), hz0 = q_i64(-2), hz1 = q_i64(16), hr = q_i64(4);
        BrepShell disc = {0}, plug = {0}, hole = {0}, t1 = {0}, raw = {0};
        ok_all &= (brep_make_cyl_z_nf_elem(&disc, &nf_q, &c0, &c0, &z0, &z1, &r0) == BREP_OK)
               && (brep_make_cyl_z_nf_elem(&plug, &nf_q, &c0, &c0, &z1, &pz1, &pr) == BREP_OK)
               && certified_bool(ctx, &t1, &disc, &plug, BREP_OP_UNION)
               && (brep_make_cyl_z_nf_elem(&hole, &nf_q, &c0, &c0, &hz0, &hz1, &hr) == BREP_OK)
               && certified_bool(ctx, &raw, &t1, &hole, BREP_OP_DIFFERENCE)
               && translate_shell_q(&parts[1], &raw, 50, 0, 0);
        brep_shell_free(&disc); brep_shell_free(&plug); brep_shell_free(&hole);
        brep_shell_free(&t1); brep_shell_free(&raw);
        nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0);
        nfe_clear(&pz1); nfe_clear(&pr); nfe_clear(&hz0); nfe_clear(&hz1); nfe_clear(&hr);
    }

    /* Part 3: Collet (slotted tapered cylinder sleeve, shifted to y=+50) */
    {
        BrepNfElem c0 = q_i64(0), z0 = q_i64(0), z1 = q_i64(24), r0 = q_i64(10);
        BrepNfElem hz0 = q_i64(-2), hz1 = q_i64(26), hr = q_i64(6);
        BrepShell cyl = {0}, bore = {0}, sl1 = {0}, sl2 = {0}, t1 = {0}, t2 = {0}, raw = {0};
        ok_all &= (brep_make_cyl_z_nf_elem(&cyl, &nf_q, &c0, &c0, &z0, &z1, &r0) == BREP_OK)
               && (brep_make_cyl_z_nf_elem(&bore, &nf_q, &c0, &c0, &hz0, &hz1, &hr) == BREP_OK)
               && certified_bool(ctx, &t1, &cyl, &bore, BREP_OP_DIFFERENCE)
               && (brep_make_box_i64(&sl1, -12, -1, 8, 12, 1, 26) == BREP_OK)
               && certified_bool(ctx, &t2, &t1, &sl1, BREP_OP_DIFFERENCE)
               && (brep_make_box_i64(&sl2, -1, -12, 8, 1, 12, 26) == BREP_OK)
               && certified_bool(ctx, &raw, &t2, &sl2, BREP_OP_DIFFERENCE)
               && translate_shell_q(&parts[2], &raw, 0, 50, 0);
        brep_shell_free(&cyl); brep_shell_free(&bore); brep_shell_free(&sl1);
        brep_shell_free(&sl2); brep_shell_free(&t1); brep_shell_free(&t2); brep_shell_free(&raw);
        nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0);
        nfe_clear(&hz0); nfe_clear(&hz1); nfe_clear(&hr);
    }

    /* Part 4: Wedge (tapered frustum + central bore + flat sides, shifted to (50, 50, 0)) */
    {
        BrepNfElem c0 = q_i64(0), z0 = q_i64(0), z1 = q_i64(18), r0 = q_i64(12), r1 = q_i64(5);
        BrepNfElem hz0 = q_i64(-2), hz1 = q_i64(20), hr = q_i64(3);
        BrepShell fr = {0}, clip = {0}, bore = {0}, t1 = {0}, raw = {0};
        ok_all &= (brep_make_cone_z_nf_elem(&fr, &nf_q, &c0, &c0, &z0, &z1, &r0, &r1) == BREP_OK)
               && (brep_make_box_i64(&clip, -9, -9, -1, 9, 9, 20) == BREP_OK)
               && certified_bool(ctx, &t1, &fr, &clip, BREP_OP_INTERSECTION)
               && (brep_make_cyl_z_nf_elem(&bore, &nf_q, &c0, &c0, &hz0, &hz1, &hr) == BREP_OK)
               && certified_bool(ctx, &raw, &t1, &bore, BREP_OP_DIFFERENCE)
               && translate_shell_q(&parts[3], &raw, 50, 50, 0);
        brep_shell_free(&fr); brep_shell_free(&clip); brep_shell_free(&bore);
        brep_shell_free(&t1); brep_shell_free(&raw);
        nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0); nfe_clear(&r1);
        nfe_clear(&hz0); nfe_clear(&hz1); nfe_clear(&hr);
    }
    nf_clear(&nf_q);

    if (!ok_all) {
        g_fail += 4;
        printf("  [FAIL] 4-part assembly build failed\n");
        for (int i = 0; i < 4; i++) brep_shell_free(&parts[i]);
        return;
    }

    const BrepShell *ptrs[4] = { &parts[0], &parts[1], &parts[2], &parts[3] };
    const char *vnames[4] = { "asm4_front", "asm4_top", "asm4_side", "asm4_iso" };
    const double vdirs[4][3] = {
        { 0.0, -1.0, 0.0 },
        { 0.0,  0.0, 1.0 },
        { 1.0,  0.0, 0.0 },
        { 1.0, -1.2, 1.0 }
    };
    double orig[3] = { 25.0, 25.0, 10.0 };

    for (int v = 0; v < 4; v++) {
        BrepHlrProj proj;
        brep_hlr_proj_from_dir(&proj, orig, vdirs[v]);
        BrepHlrResult res;
        u64 rc = brep_hlr_project_shells(ptrs, 4u, &proj, &res);
        int w = 0, nn = 0;
        bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
        double area = brep_hlr_projected_area(&res);
        char sp[512]; snprintf(sp, sizeof(sp), "%s/%s.svg", g_svg_dir, vnames[v]);
        bool sok = (brep_hlr_export_svg(&res, sp, 0.0, true) == BREP_OK) && check_svg_nonempty(sp);
        bool ok = aok && sok && res.n_visible >= 12u && res.n_hidden >= 4u && area > 100.0;
        if (ok) g_pass++; else g_fail++;
        printf("  [%s] %-20s | V=%3u H=%3u Out=%2u splits=%3u wrap=%d area=%10.4f\n",
               ok ? "PASS" : "FAIL", vnames[v], res.n_visible, res.n_hidden,
               res.n_outlines, res.n_splits, w, area);
        brep_hlr_result_free(&res);
    }

    for (int i = 0; i < 4; i++) brep_shell_free(&parts[i]);
}

/* ============================================================================
 * Suite 6: 1P Adversarial Review Regressions (P0-2, P1-1..4, P1-6, P2-1, P2-3)
 * ============================================================================ */

static void test_hlr_review_regressions(BrepCtx *ctx) {
    printf("\n=== [6/6] 1P Adversarial Review Regressions (P0-2, P1-1..4, P1-6, P2-1, P2-3) ===\n");

    /* P0-2 & P1-4: 3-4-5 Hyperboloid (r0=3, slope=1, z in [-4,4], view (0,1,0)) + UINT32_MAX-1 subdivs! */
    {
        BrepNfElem c0 = q_i64(0), z0 = q_i64(-4), z1 = q_i64(4), r0 = q_i64(3), sl = q_i64(1), r5 = q_i64(5);
        BrepShell hyp = {0};
        if (brep_make_hyperboloid_z_nf(&hyp, BREP_NF_Q, c0, c0, z0, z1, r0, sl, r5, r5) == BREP_OK) {
            double orig[3] = {0, 0, 0}, vd[3] = {0, 1, 0};
            BrepHlrProj proj;
            brep_hlr_proj_from_dir(&proj, orig, vd);
            proj.curve_subdivs = UINT32_MAX - 1u; /* P0-2 integer wraparound stress! */
            BrepHlrResult res;
            u64 rc = brep_hlr_project_shell(&hyp, &proj, &res);
            int w = 0, nn = 0;
            bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
            /* Exact analytical projected area = 2 * int_{-4}^{4} sqrt(9 + z^2) dz = 40 + 18*ln(3) */
            double exp_a = 40.0 + 18.0 * log(3.0);
            double got_a = brep_hlr_projected_area(&res);
            double rel = fabs(got_a - exp_a) / exp_a;
            bool ok = aok && res.n_outlines >= 2u && rel < 1e-3;
            if (ok) g_pass++; else g_fail++;
            printf("  [%s] P0-2/P1-4 hyperboloid_wrap | V=%2u H=%2u Out=%2u area=%.4f (exp=%.4f rel=%.2e)\n",
                   ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, res.n_outlines, got_a, exp_a, rel);
            brep_hlr_result_free(&res);
        } else { g_fail++; printf("  [FAIL] P0-2/P1-4 hyperboloid build failed\n"); }
        brep_shell_free(&hyp);
        nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r0); nfe_clear(&sl); nfe_clear(&r5);
    }

    /* P1-1: Sphere-octant micro-sliver view_dir=(1.0, 1.0, -5e-11) -> zero phantom full 2*pi circles! */
    {
        BrepNfElem c0 = q_i64(0), r = q_i64(10);
        BrepShell sph = {0}, box = {0}, oct = {0};
        bool ok_b = (brep_make_sphere_nf(&sph, BREP_NF_Q, c0, c0, c0, r) == BREP_OK)
                 && (brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20) == BREP_OK)
                 && certified_bool(ctx, &oct, &sph, &box, BREP_OP_INTERSECTION);
        brep_shell_free(&sph); brep_shell_free(&box);
        nfe_clear(&c0); nfe_clear(&r);
        if (ok_b) {
            double orig[3] = {0, 0, 0}, vd[3] = {1.0, 1.0, -5e-11};
            BrepHlrProj proj;
            brep_hlr_proj_from_dir(&proj, orig, vd);
            BrepHlrResult res;
            u64 rc = brep_hlr_project_shell(&oct, &proj, &res);
            int w = 0, nn = 0, full_circ = 0;
            bool aok = (rc == BREP_OK) && audit_hlr_result(&res, &w, &nn);
            for (u32 i = 0; i < res.n_curves; i++) {
                if ((res.curves[i].kind == BREP_HLR_ARC || res.curves[i].kind == BREP_HLR_ELLIPSE) &&
                    fabs(res.curves[i].a1 - res.curves[i].a0) > 1.9 * M_PI) {
                    full_circ++;
                }
            }
            /* Octant projected from (1,1,0)/sqrt(2) is upper half of ellipse (R/sqrt(2)) x R:
             * exact area = 0.5 * pi * (R/sqrt(2)) * R = 111.07207345 (NOT full disk 314.16!) */
            double exp_a = (0.5 * M_PI * 100.0) / sqrt(2.0);
            double got_a = brep_hlr_projected_area(&res);
            double rel = fabs(got_a - exp_a) / exp_a;
            bool ok = aok && full_circ == 0 && rel < 1e-6;
            if (ok) g_pass++; else g_fail++;
            printf("  [%s] P1-1 sphere_oct_microsliv  | V=%2u H=%2u full=%d area=%.4f (exp=%.4f rel=%.2e)\n",
                   ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, full_circ, got_a, exp_a, rel);
            brep_hlr_result_free(&res);
        } else { g_fail++; printf("  [FAIL] P1-1 sphere octant build failed\n"); }
        brep_shell_free(&oct);
    }

    /* P1-2: Rounded cylinder (R=10, H=20, r=2) equatorial view (0,1,0) -> partial torus fillets qv=0,3! */
    {
        BrepShell rcyl = {0};
        u64 brc = brep_minkowski_make_rounded_cyl_z_i64(&rcyl, 0, 0, 0, 20, 10, 2, 1);
        if (brc == BREP_OK) {
            /* Outer width = 2*(R+r) = 24, total height = H + 2*r = 24;
             * 2D projection = rectangle 24x24 minus 4 corners of radius r=2: 24*24 - (4 - pi)*4 = 576 - 16 + 4*pi = 572.5663706! */
            double exp_a = 560.0 + 4.0 * M_PI;
            run_t60_case("P1-2_rounded_cyl_equatorial", &rcyl, 0.0, 1.0, 0.0, exp_a, 1e-5, 2u, false);
        } else { g_fail++; printf("  [FAIL] P1-2 rounded cyl build rc=%llu\n", (unsigned long long)brc); }
        brep_shell_free(&rcyl);
    }

    /* P1-3: Offset camera origin=(0,0,1000) viewing [0,10]^3 box along (0,0,1) -> area=100.0! */
    {
        BrepShell box = {0};
        brep_make_box_i64(&box, 0, 0, 0, 10, 10, 10);
        double orig[3] = {0.0, 0.0, 1000.0}, vd[3] = {0.0, 0.0, 1.0};
        BrepHlrProj proj; brep_hlr_proj_from_dir(&proj, orig, vd);
        BrepHlrResult res;
        u64 rc = brep_hlr_project_shell(&box, &proj, &res);
        double got_a = brep_hlr_projected_area(&res);
        double rel = fabs(got_a - 100.0) / 100.0;
        bool ok = (rc == BREP_OK) && rel < 1e-6;
        if (ok) g_pass++; else g_fail++;
        printf("  [%s] P1-3 offset_camera_z1000   | V=%2u H=%2u area=%.4f (exp=100.0 rel=%.2e)\n",
               ok ? "PASS" : "FAIL", res.n_visible, res.n_hidden, got_a, rel);
        brep_hlr_result_free(&res);
        brep_shell_free(&box);
    }

    /* P2-1: Thin-walled annular tube (R=10, r=9.999) axial view (0,0,1) -> area=0.0628287! */
    {
        BrepNumField nf_q; nf_init_field(&nf_q, BREP_NF_Q);
        BrepNfElem c0 = q_i64(0), z0 = q_i64(0), z1 = q_i64(10), r_out = q_i64(10);
        BrepNfElem iz0 = q_i64(-1), iz1 = q_i64(11), r_in;
        nfe_init(&r_in, 1u); nfe_set_i64(&r_in, 1u, 9999, 1000);
        BrepShell co = {0}, ci = {0}, tube = {0};
        bool ok_b = (brep_make_cyl_z_nf_elem(&co, &nf_q, &c0, &c0, &z0, &z1, &r_out) == BREP_OK)
                 && (brep_make_cyl_z_nf_elem(&ci, &nf_q, &c0, &c0, &iz0, &iz1, &r_in) == BREP_OK)
                 && certified_bool(ctx, &tube, &co, &ci, BREP_OP_DIFFERENCE);
        brep_shell_free(&co); brep_shell_free(&ci);
        nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r_out);
        nfe_clear(&iz0); nfe_clear(&iz1); nfe_clear(&r_in); nf_clear(&nf_q);
        if (ok_b) {
            double exp_a = M_PI * (100.0 - 9.999 * 9.999);
            run_t60_case("P2-1_thin_tube_axial", &tube, 0.0, 0.0, 1.0, exp_a, 1e-4, 0u, false);
        } else { g_fail++; printf("  [FAIL] P2-1 thin tube build failed\n"); }
        brep_shell_free(&tube);
    }

    /* P1-6 / P2-3: NaN / zero view_dir fail-closed & NULL quat_xyzw safe init */
    {
        BrepShell box = {0};
        brep_make_box_i64(&box, 0, 0, 0, 10, 10, 10);
        BrepHlrProj bad_proj;
        memset(&bad_proj, 0, sizeof(bad_proj));
        bad_proj.view_dir[0] = NAN; bad_proj.axis_u[0] = 1.0; bad_proj.axis_v[1] = 1.0;
        BrepHlrResult res;
        u64 rc_nan = brep_hlr_project_shell(&box, &bad_proj, &res);

        BrepHlrProj qproj;
        brep_hlr_proj_from_quat(&qproj, NULL, NULL); /* must initialize valid identity frame cleanly */
        u64 rc_q = brep_hlr_project_shell(&box, &qproj, &res);
        bool ok = (rc_nan != BREP_OK) && (rc_q == BREP_OK) && fabs(brep_hlr_projected_area(&res) - 100.0) < 1e-5;
        brep_hlr_result_free(&res);
        brep_shell_free(&box);
        if (ok) { g_pass++; printf("  [PASS] P1-6/P2-3 nan_and_null_quat  | NaN rejected fail-closed & NULL quat safe\n"); }
        else    { g_fail++; printf("  [FAIL] P1-6/P2-3 nan_and_null_quat  | rc_nan=%llu rc_q=%llu\n", (unsigned long long)rc_nan, (unsigned long long)rc_q); }
    }
}

int main(void) {
    ensure_dir(g_svg_dir);
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    printf("==================================================================================\n");
    printf("Phase 4a Native Analytical 2D HLR & Silhouette Verification Suite (Zero-OCCT)\n");
    printf("==================================================================================\n");

    test_t60_t62_sliver_suite(&ctx);
    test_box_through_hole(&ctx);
    test_lbracket_occluding_boss(&ctx);
    test_tilted_cyl_on_box(&ctx);
    test_4part_assembly_views(&ctx);
    test_hlr_review_regressions(&ctx);

    char x64buf[256];
    brep_x64_stats_snprint(&ctx.x64_stats, x64buf, sizeof(x64buf));
    printf("\n==================================================================================\n");
    printf("HLR SUMMARY: %d / %d PASS (fail=%d) | max T60-T62 rel_err = %.3e\n",
           g_pass, g_pass + g_fail, g_fail, g_max_t60_rel_err);
    printf("LIVE VERIFIED X86-64: %s\n", x64buf);
    printf("==================================================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
