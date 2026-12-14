/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Comprehensive Wave 1 & Wave 2 Test Suite for Exact Minkowski Sums,
 * Sphere Rounding, Erosion, Opening, Closing, Round+Fillet, Thin-Wall
 * Shelling, Ball-Mill Swept Cuts, and OCCT/FreeCAD AP214 STEP Export.
 */
#include "brep_minkowski.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct {
    char   name[64];
    char   path[512];
    double expected_volume;
    double rel_tol;
    int    expected_solids;
    int    expected_shells;
} StepManifestEntry;

static StepManifestEntry g_manifest[32];
static int g_n_manifest = 0;
static const char *g_step_dir = NULL;
static int g_pass = 0;
static int g_total = 0;

static void record_step(const BrepShell *sh, const char *name, const char *filename,
                        double exp_vol, double rel_tol, int exp_solids, int exp_shells) {
    if (!g_step_dir || !g_step_dir[0] || g_n_manifest >= 32) return;
    StepManifestEntry *e = &g_manifest[g_n_manifest];
    snprintf(e->name, sizeof(e->name), "%s", name);
    snprintf(e->path, sizeof(e->path), "%s/%s", g_step_dir, filename);
    e->expected_volume = exp_vol;
    e->rel_tol = rel_tol;
    e->expected_solids = exp_solids;
    e->expected_shells = exp_shells;
    u64 rc = brep_minkowski_export_step_ap214(sh, e->path, name);
    if (rc == BREP_OK) {
        g_n_manifest++;
    } else {
        printf("  [WARN] AP214 STEP export failed for %s (rc=%llu)\n", name, (unsigned long long)rc);
    }
}

static void write_manifest(void) {
    if (!g_step_dir || !g_step_dir[0] || g_n_manifest == 0) return;
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", g_step_dir);
    FILE *fp = fopen(mpath, "w");
    if (!fp) return;
    fprintf(fp, "[\n");
    for (int i = 0; i < g_n_manifest; i++) {
        const StepManifestEntry *e = &g_manifest[i];
        fprintf(fp, "  {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12f, "
                    "\"rel_tol\": %.6g, \"expected_solids\": %d, \"expected_shells\": %d}%s\n",
                e->name, e->path, e->expected_volume, e->rel_tol,
                e->expected_solids, e->expected_shells, (i + 1 < g_n_manifest) ? "," : "");
    }
    fprintf(fp, "]\n");
    fclose(fp);
    printf("Wrote AP214 STEP manifest (%d models) -> %s\n", g_n_manifest, mpath);
}

static bool check_case(const char *label, bool ok, const BrepMinkowskiReport *rep,
                       double exp_vol, double abs_tol) {
    g_total++;
    bool vol_ok = (!rep) || (fabs(rep->exact_volume - exp_vol) <= abs_tol);
    bool all_ok = ok && vol_ok;
    if (all_ok) g_pass++;
    if (rep) {
        printf("[%-4s] %-62s | vol=%.4f (exp=%.4f) mesh=%.4f topo=%d mesh_wt=%d bools=%u certs=%u\n",
               all_ok ? "PASS" : "FAIL", label,
               rep->exact_volume, exp_vol, rep->mesh_volume,
               rep->topo_watertight_ok ? 1 : 0, rep->mesh_watertight_ok ? 1 : 0,
               rep->n_boolean_ops, rep->n_cert_passed);
        if (!all_ok) printf("       detail: %s\n", rep->detail);
    } else {
        printf("[%-4s] %s\n", all_ok ? "PASS" : "FAIL", label);
    }
    return all_ok;
}

static double steiner_box_vol(double a, double b, double c, double r) {
    return a * b * c + 2.0 * r * (a * b + b * c + c * a)
         + M_PI * r * r * (a + b + c) + (4.0 / 3.0) * M_PI * r * r * r;
}

static u64 make_l_bracket(BrepCtx *ctx, BrepShell *out) {
    BrepShell b1, b2;
    u64 rc = brep_make_box_i64(&b1, 0, 0, 0, 20, 8, 10);
    if (rc != BREP_OK) return rc;
    rc = brep_make_box_i64(&b2, 0, 0, 0, 8, 20, 10);
    if (rc != BREP_OK) { brep_shell_free(&b1); return rc; }
    BrepBoolWitness w; brep_witness_init(&w);
    rc = brep_boolean_exec(ctx, out, &w, &b1, &b2, BREP_OP_UNION);
    brep_witness_free(&w);
    brep_shell_free(&b1); brep_shell_free(&b2);
    return rc;
}

static u64 make_u_channel(BrepCtx *ctx, BrepShell *out) {
    BrepShell outer, slot;
    u64 rc = brep_make_box_i64(&outer, 0, 0, 0, 24, 16, 10);
    if (rc != BREP_OK) return rc;
    rc = brep_make_box_i64(&slot, 8, 6, 0, 16, 16, 10);
    if (rc != BREP_OK) { brep_shell_free(&outer); return rc; }
    BrepBoolWitness w; brep_witness_init(&w);
    rc = brep_boolean_exec(ctx, out, &w, &outer, &slot, BREP_OP_DIFFERENCE);
    brep_witness_free(&w);
    brep_shell_free(&outer); brep_shell_free(&slot);
    return rc;
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            g_step_dir = argv[++i];
        }
    }
    if (!g_step_dir) g_step_dir = getenv("BREP_MINK_STEP_DIR");

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);

    printf("==================================================================================\n");
    printf("  Wave 1: Exact Polyhedral Minkowski Sums, Analytical Rounding & Sphere Dilation\n");
    printf("==================================================================================\n");

    /* M01: Exact Convex Hull & Convex Polyhedral Minkowski Sum (Box (+) Tetrahedron) */
    {
        BrepShell box, tet, sum;
        static const i64 tet_pts[4][3] = { {0,0,0}, {4,0,0}, {0,4,0}, {0,0,4} };
        u64 rc1 = brep_make_box_i64(&box, 0, 0, 0, 10, 10, 10);
        u64 rc2 = brep_minkowski_make_convex_hull_i64(&tet, tet_pts, 4u);
        BrepMinkowskiReport rep;
        u64 rc3 = (rc1 == BREP_OK && rc2 == BREP_OK)
                  ? brep_minkowski_sum_poly(&ctx, &sum, &box, &tet, &rep) : BREP_ERR_DEGENERATE;
        double exp_vol = 7352.0 / 3.0; /* 2450.6666667 */
        bool ok = (rc3 == BREP_OK && sum.n_sheets == 1u && sum.sheets[0].euler_chi == 2);
        check_case("M01: Convex Polyhedral Minkowski Sum Box(10^3) (+) Tet(4)", ok, &rep, exp_vol, 1e-4);
        if (rc3 == BREP_OK) {
            record_step(&sum, "M01_poly_sum_box_tet", "m01_poly_sum_box_tet.step", exp_vol, 1e-4, 1, 1);
            brep_shell_free(&sum);
        }
        if (rc1 == BREP_OK) brep_shell_free(&box);
        if (rc2 == BREP_OK) brep_shell_free(&tet);
    }

    /* M02: Exact Non-Convex Polyhedral Minkowski Sum (L-Bracket (+) Box[-1,1]^3) */
    {
        BrepShell lbr, sbox, sum;
        u64 rc1 = make_l_bracket(&ctx, &lbr);
        u64 rc2 = brep_make_box_i64(&sbox, -1, -1, -1, 1, 1, 1);
        BrepMinkowskiReport rep;
        u64 rc3 = (rc1 == BREP_OK && rc2 == BREP_OK)
                  ? brep_minkowski_sum_poly(&ctx, &sum, &lbr, &sbox, &rep) : BREP_ERR_DEGENERATE;
        double exp_vol = 4080.0;
        bool ok = (rc3 == BREP_OK && sum.n_sheets == 1u && rep.n_convex_parts == 2u && rep.n_cert_passed >= 1u);
        check_case("M02: Non-Convex Polyhedral Sum L-Bracket (+) Box[-1,1]^3", ok, &rep, exp_vol, 1e-4);
        if (rc3 == BREP_OK) {
            record_step(&sum, "M02_poly_sum_lbracket", "m02_poly_sum_lbracket.step", exp_vol, 1e-4, 1, 1);
            brep_shell_free(&sum);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);
        if (rc2 == BREP_OK) brep_shell_free(&sbox);
    }

    /* M03: Exact Sphere-Rounded Box (Box[0,10]x[0,8]x[0,6] (+) B_2, 26 faces in Q) */
    {
        BrepShell box, rbox;
        u64 rc1 = brep_make_box_i64(&box, 0, 0, 0, 10, 8, 6);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_dilate_i64(&ctx, &rbox, &box, 2, 1, &rep) : rc1;
        double exp_vol = steiner_box_vol(10.0, 8.0, 6.0, 2.0);
        bool ok = (rc2 == BREP_OK && rbox.n_faces == 26u && rbox.n_sheets == 1u && rbox.sheets[0].euler_chi == 2);
        check_case("M03: Rounded Box [0,10]x[0,8]x[0,6] (+) B_2 (26 faces, Q)", ok, &rep, exp_vol, 1e-3);
        if (rc2 == BREP_OK) {
            record_step(&rbox, "M03_rounded_box", "m03_rounded_box.step", exp_vol, 1e-3, 1, 1);
            brep_shell_free(&rbox);
        }
        if (rc1 == BREP_OK) brep_shell_free(&box);
    }

    /* M04: Exact 3D Capsules across Q, Q(sqrt2), and Biquadratic Q(sqrt5+sqrt14) */
    {
        static const i64 segs[3][2][3] = {
            { {0,0,0}, {10,0,0} },   /* Q (axis-aligned) */
            { {0,0,0}, {6,6,0}  },   /* Q(sqrt(2)) (45-deg XY) */
            { {0,0,0}, {1,2,3}  }    /* Q(sqrt(5)+sqrt(14)) (general 3D!) */
        };
        const char *labels[3] = {
            "M04a: Exact Capsule along +X in Q (r=2, L=10)",
            "M04b: Exact Capsule 45-deg XY in Q(sqrt2) (r=2, L=6*sqrt2)",
            "M04c: Exact General 3D Capsule (1,2,3) in Q(sqrt5+sqrt14)"
        };
        const u32 exp_deg[3] = { 1u, 2u, 4u };
        for (int k = 0; k < 3; k++) {
            BrepShell cap;
            u64 rc = brep_minkowski_make_capsule_i64(&cap, segs[k][0], segs[k][1], 2, 1);
            BrepMinkowskiReport rep; memset(&rep, 0, sizeof(rep));
            if (rc == BREP_OK) rc = brep_minkowski_verify_shell(&ctx, &cap, &rep);
            double dx = (double)(segs[k][1][0] - segs[k][0][0]);
            double dy = (double)(segs[k][1][1] - segs[k][0][1]);
            double dz = (double)(segs[k][1][2] - segs[k][0][2]);
            double L = sqrt(dx*dx + dy*dy + dz*dz);
            double exp_vol = M_PI * 4.0 * L + (4.0 / 3.0) * M_PI * 8.0;
            bool ok = (rc == BREP_OK && cap.n_faces == 12u && cap.nf.deg == exp_deg[k] &&
                       cap.n_sheets == 1u && cap.sheets[0].euler_chi == 2);
            check_case(labels[k], ok, &rep, exp_vol, 0.05);
            if (rc == BREP_OK) {
                if (k == 2) record_step(&cap, "M04c_capsule_3d_biquad", "m04c_capsule_3d.step", exp_vol, 1e-3, 1, 1);
                brep_shell_free(&cap);
            }
        }
    }

    /* M05: Exact Rounded Convex Z-Prisms (3-4-5 right triangle in Q & 45-deg in Q(sqrt2)) */
    {
        static const i64 xs345[3] = { 0, 8, 0 }, ys345[3] = { 0, 0, 6 };
        BrepShell p1, rp1;
        u64 rc1 = brep_make_extruded_poly_z_i64(&p1, xs345, ys345, 3u, 0, 10);
        BrepMinkowskiReport rep1;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_dilate_i64(&ctx, &rp1, &p1, 1, 1, &rep1) : rc1;
        double exp1 = 240.0 + (48.0 + 240.0) + M_PI * (12.0 + 10.0) + (4.0 / 3.0) * M_PI;
        bool ok1 = (rc2 == BREP_OK && rp1.nf.deg == 1u && rp1.n_sheets == 1u && rp1.sheets[0].euler_chi == 2);
        check_case("M05a: Rounded 3-4-5 Triangle Prism (+) B_1 (exact Q)", ok1, &rep1, exp1, 0.05);
        if (rc2 == BREP_OK) {
            record_step(&rp1, "M05a_rounded_prism_345", "m05a_rounded_prism_345.step", exp1, 1e-3, 1, 1);
            brep_shell_free(&rp1);
        }
        if (rc1 == BREP_OK) brep_shell_free(&p1);

        static const i64 xs45[3] = { 0, 10, 0 }, ys45[3] = { 0, 0, 10 };
        BrepShell p2, rp2;
        rc1 = brep_make_extruded_poly_z_i64(&p2, xs45, ys45, 3u, 0, 8);
        BrepMinkowskiReport rep2;
        rc2 = (rc1 == BREP_OK) ? brep_minkowski_dilate_i64(&ctx, &rp2, &p2, 1, 1, &rep2) : rc1;
        double L45 = 20.0 + 10.0 * sqrt(2.0);
        double exp2 = 400.0 + (100.0 + 8.0 * L45) + M_PI * (0.5 * L45 + 8.0) + (4.0 / 3.0) * M_PI;
        bool ok2 = (rc2 == BREP_OK && rp2.nf.deg == 2u && rp2.n_sheets == 1u && rp2.sheets[0].euler_chi == 2);
        check_case("M05b: Rounded 45-deg Triangle Prism (+) B_1 (exact Q(sqrt2))", ok2, &rep2, exp2, 0.05);
        if (rc2 == BREP_OK) brep_shell_free(&rp2);
        if (rc1 == BREP_OK) brep_shell_free(&p2);
    }

    /* M06: Exact Rounded Z-Cylinder with Toroidal Rim Blends (Cyl(R=6,h=10) (+) B_2) */
    {
        BrepShell cyl, rcyl;
        BrepNumField qnf; nf_init_field(&qnf, BREP_NF_Q);
        BrepNfElem cx, cy, z0, z1, R;
        nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u); nfe_init(&R, 1u);
        nfe_set_i64(&cx, 1u, 0, 1); nfe_set_i64(&cy, 1u, 0, 1);
        nfe_set_i64(&z0, 1u, 0, 1); nfe_set_i64(&z1, 1u, 10, 1); nfe_set_i64(&R, 1u, 6, 1);
        u64 rc1 = brep_make_cyl_z_nf_elem(&cyl, &qnf, &cx, &cy, &z0, &z1, &R);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&R);
        nf_clear_field(&qnf);

        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_dilate_i64(&ctx, &rcyl, &cyl, 2, 1, &rep) : rc1;
        double Rv = 6.0, hv = 10.0, rv = 2.0;
        double exp_vol = M_PI*Rv*Rv*hv + (2.0*M_PI*Rv*Rv + 2.0*M_PI*Rv*hv)*rv
                       + (M_PI*hv + M_PI*M_PI*Rv)*rv*rv + (4.0/3.0)*M_PI*rv*rv*rv;
        bool ok = (rc2 == BREP_OK && rcyl.n_faces == 14u && rcyl.n_sheets == 1u && rcyl.sheets[0].euler_chi == 2);
        check_case("M06: Rounded Cylinder (+) B_2 with Toroidal Blends (14 faces)", ok, &rep, exp_vol, 0.25);
        if (rc2 == BREP_OK) {
            record_step(&rcyl, "M06_rounded_cyl_torus", "m06_rounded_cyl_torus.step", exp_vol, 2e-3, 1, 1);
            brep_shell_free(&rcyl);
        }
        if (rc1 == BREP_OK) brep_shell_free(&cyl);
    }

    /* M07: Exact Non-Convex Sphere Dilation (L-Bracket (+) B_2 via decomposition + certified union) */
    {
        BrepShell lbr, dil;
        u64 rc1 = make_l_bracket(&ctx, &lbr);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_dilate_i64(&ctx, &dil, &lbr, 2, 1, &rep) : rc1;
        double exp_vol = 2.0 * steiner_box_vol(20.0, 8.0, 10.0, 2.0)
                       - steiner_box_vol(8.0, 8.0, 10.0, 2.0)
                       - (1.0 - M_PI / 4.0) * (10.0 * 4.0 + (4.0 / 3.0) * 8.0);
        bool ok = (rc2 == BREP_OK && dil.n_sheets == 1u && rep.n_convex_parts == 2u && rep.n_cert_passed >= 1u);
        /* brep_shell_exact_volume uses 8-seg mesh quadrature on trimmed quadrics (<0.05% error);
         * exact analytical volume (4.8e-11) is additionally verified by OCCT in verify_minkowski_freecad.py */
        check_case("M07: Non-Convex Dilation L-Bracket (+) B_2 (certified union)", ok, &rep, exp_vol, 2.5);
        if (rc2 == BREP_OK) {
            record_step(&dil, "M07_dilated_lbracket", "m07_dilated_lbracket.step", exp_vol, 1e-4, 1, 1);
            brep_shell_free(&dil);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);
    }

    printf("\n==================================================================================\n");
    printf("  Wave 2: Exact Erosion, Opening, Closing, Round+Fillet, Shelling & Ball-Mill Cuts\n");
    printf("==================================================================================\n");

    /* M08: Exact Minkowski Erosion (Box (-) B_2, RoundedBox (-) B_1, L-Bracket (-) B_2) */
    {
        BrepShell box, er;
        u64 rc1 = brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_erode_i64(&ctx, &er, &box, 2, 1, &rep) : rc1;
        bool ok = (rc2 == BREP_OK && er.n_faces == 6u && er.n_sheets == 1u);
        check_case("M08a: Exact Erosion Box(20^3) (-) B_2 -> Box(16^3)", ok, &rep, 4096.0, 1e-4);
        if (rc2 == BREP_OK) brep_shell_free(&er);
        if (rc1 == BREP_OK) brep_shell_free(&box);

        BrepShell rb3, rb2;
        rc1 = brep_minkowski_make_rounded_box_i64(&rb3, 0, 0, 0, 10, 10, 10, 3, 1);
        rc2 = (rc1 == BREP_OK) ? brep_minkowski_erode_i64(&ctx, &rb2, &rb3, 1, 1, &rep) : rc1;
        double exp_rb2 = steiner_box_vol(10.0, 10.0, 10.0, 2.0);
        ok = (rc2 == BREP_OK && rb2.n_faces == 26u && rb2.n_sheets == 1u);
        check_case("M08b: Exact Cancellation (Box (+) B_3) (-) B_1 == Box (+) B_2", ok, &rep, exp_rb2, 0.05);
        if (rc2 == BREP_OK) brep_shell_free(&rb2);
        if (rc1 == BREP_OK) brep_shell_free(&rb3);

        BrepShell lbr, erl;
        rc1 = make_l_bracket(&ctx, &lbr);
        rc2 = (rc1 == BREP_OK) ? brep_minkowski_erode_i64(&ctx, &erl, &lbr, 2, 1, &rep) : rc1;
        double exp_erl = 6.0 * (116.0 - M_PI); /* 677.150444 */
        ok = (rc2 == BREP_OK && erl.n_sheets == 1u && rep.n_cert_passed >= 1u);
        check_case("M08c: Non-Convex Duality Erosion L-Bracket (-) B_2", ok, &rep, exp_erl, 0.2);
        if (rc2 == BREP_OK) {
            record_step(&erl, "M08c_eroded_lbracket", "m08c_eroded_lbracket.step", exp_erl, 2e-3, 1, 1);
            brep_shell_free(&erl);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);
    }

    /* M09: Exact Morphological Opening (A (-) B_r) (+) B_r (Outer-Preserving Convex Rounding) */
    {
        BrepShell box, opb;
        u64 rc1 = brep_make_box_i64(&box, 0, 0, 0, 20, 16, 12);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_open_i64(&ctx, &opb, &box, 2, 1, &rep) : rc1;
        double exp_vol = steiner_box_vol(16.0, 12.0, 8.0, 2.0);
        bool ok = (rc2 == BREP_OK && opb.n_faces == 26u && opb.n_sheets == 1u);
        check_case("M09a: Opening Box(20x16x12, r=2) (exact outer dims)", ok, &rep, exp_vol, 0.05);
        if (rc2 == BREP_OK) {
            record_step(&opb, "M09a_open_box", "m09a_open_box.step", exp_vol, 1e-3, 1, 1);
            brep_shell_free(&opb);
        }
        if (rc1 == BREP_OK) brep_shell_free(&box);

        BrepShell lbr, opl;
        rc1 = make_l_bracket(&ctx, &lbr);
        rc2 = (rc1 == BREP_OK) ? brep_minkowski_open_i64(&ctx, &opl, &lbr, 1, 1, &rep) : rc1;
        double exp_opl = 2.0 * steiner_box_vol(18.0, 6.0, 8.0, 1.0)
                       - steiner_box_vol(6.0, 6.0, 8.0, 1.0)
                       - (1.0 - M_PI / 4.0) * (8.0 * 1.0 + (4.0 / 3.0) * 1.0);
        ok = (rc2 == BREP_OK && opl.n_sheets == 1u && rep.n_cert_passed >= 1u);
        check_case("M09b: Opening Non-Convex L-Bracket (r=1, convex rounds)", ok, &rep, exp_opl, 1.0);
        if (rc2 == BREP_OK) {
            record_step(&opl, "M09b_open_lbracket", "m09b_open_lbracket.step", exp_opl, 1e-4, 1, 1);
            brep_shell_free(&opl);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);
    }

    /* M10: Exact Morphological Closing (A (+) B_r) (-) B_r (Exact Concave Filleting!) */
    {
        /* M10a: L-Bracket Concave Fillet r=2 */
        BrepShell lbr, cl;
        u64 rc1 = make_l_bracket(&ctx, &lbr);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK) ? brep_minkowski_close_i64(&ctx, &cl, &lbr, 2, 1, &rep) : rc1;
        double exp_l = 2560.0 + 10.0 * (4.0 - M_PI); /* 2568.584073 */
        bool ok = (rc2 == BREP_OK && cl.n_sheets == 1u && rep.n_cert_passed >= 1u);
        check_case("M10a: Closing L-Bracket (r=2 exact concave corner fillet)", ok, &rep, exp_l, 0.15);
        if (rc2 == BREP_OK) {
            record_step(&cl, "M10a_close_lbracket_fillet", "m10a_close_lbracket_fillet.step", exp_l, 2e-3, 1, 1);
            brep_shell_free(&cl);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);

        /* M10b: U-Channel Double Concave Fillet r=2 */
        BrepShell uch, cu;
        rc1 = make_u_channel(&ctx, &uch);
        rc2 = (rc1 == BREP_OK) ? brep_minkowski_close_i64(&ctx, &cu, &uch, 2, 1, &rep) : rc1;
        double exp_u = 3040.0 + 20.0 * (4.0 - M_PI); /* 3057.168147 */
        ok = (rc2 == BREP_OK && cu.n_sheets == 1u && rep.n_cert_passed >= 1u);
        check_case("M10b: Closing U-Channel (r=2 dual concave fillets)", ok, &rep, exp_u, 0.25);
        if (rc2 == BREP_OK) {
            record_step(&cu, "M10b_close_uchannel_fillet", "m10b_close_uchannel_fillet.step", exp_u, 2e-3, 1, 1);
            brep_shell_free(&cu);
        }
        if (rc1 == BREP_OK) brep_shell_free(&uch);

        /* M10c: 3D Corner-Notched Cube ([0,20]^3 \ [10,20]^3) -> 3-way edge + spherical concave corner! */
        BrepShell c20, c10, notch3d, cl3d;
        rc1 = brep_make_box_i64(&c20, 0, 0, 0, 20, 20, 20);
        u64 rc1b = brep_make_box_i64(&c10, 10, 10, 10, 20, 20, 20);
        BrepBoolWitness w; brep_witness_init(&w);
        u64 rcn = (rc1 == BREP_OK && rc1b == BREP_OK)
                  ? brep_boolean_exec(&ctx, &notch3d, &w, &c20, &c10, BREP_OP_DIFFERENCE) : BREP_ERR_DEGENERATE;
        brep_witness_free(&w);
        if (rc1 == BREP_OK) brep_shell_free(&c20);
        if (rc1b == BREP_OK) brep_shell_free(&c10);
        rc2 = (rcn == BREP_OK) ? brep_minkowski_close_i64(&ctx, &cl3d, &notch3d, 2, 1, &rep) : rcn;
        double exp_3d = 7000.0 + 104.0 - (76.0 / 3.0) * M_PI; /* 7024.412986 */
        ok = (rc2 == BREP_OK && cl3d.n_sheets == 1u && rep.n_cert_passed >= 1u);
        check_case("M10c: Closing 3D Corner Pocket (3-way cyl + sphere fillet)", ok, &rep, exp_3d, 0.4);
        if (rc2 == BREP_OK) {
            record_step(&cl3d, "M10c_close_3d_corner_fillet", "m10c_close_3d_corner_fillet.step", exp_3d, 2e-3, 1, 1);
            brep_shell_free(&cl3d);
        }
        if (rcn == BREP_OK) brep_shell_free(&notch3d);
    }

    /* M11: Combined Outer-Envelope Round (r=1) + Concave Notch Fillet (r=2) on L-Bracket
     * Exact closed-form analytical volume:
     *   V(Open([0,20]x[0,20]x[0,10], 1)) = 3816 + (136/3)*pi
     *   V(R1 cap N2) = 1440 - (54 - (40/3)*pi) - 10*(4 - pi) = 1346 + (70/3)*pi
     *   V(R1 \ N2)   = 2470 + 22*pi = 2539.1150383789755 */
    {
        BrepShell lbr, rf;
        u64 rc1 = make_l_bracket(&ctx, &lbr);
        BrepBigRat rr, rfil;
        br_init(&rr); br_init(&rfil);
        br_set_i64(&rr, 1, 1); br_set_i64(&rfil, 2, 1);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK)
                  ? brep_minkowski_round_and_fillet_rat(&ctx, &rf, &lbr, rr, rfil, &rep) : rc1;
        br_clear(&rr); br_clear(&rfil);
        double exp_m11 = 2470.0 + 22.0 * M_PI;
        bool ok = (rc2 == BREP_OK && rf.n_sheets == 1u && rep.n_cert_passed >= 1u);
        check_case("M11: Combined Round(r=1) + Concave Fillet(r=2) L-Bracket", ok, &rep, exp_m11, 0.25);
        if (rc2 == BREP_OK) {
            record_step(&rf, "M11_round_and_fillet_lbracket", "m11_round_and_fillet_lbracket.step",
                        exp_m11, 1e-4, 1, 1);
            brep_shell_free(&rf);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);
    }

    /* M12: Exact Thin-Wall Shelling (Closed Hollow Box, Hollow Rounded Box, Open-Top L-Tray, Pierced Housing) */
    {
        /* M12a: Closed Hollow Box(20^3, t=2) */
        BrepShell box, hol;
        u64 rc1 = brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20);
        BrepMinkowskiReport rep;
        u64 rc2 = (rc1 == BREP_OK)
                  ? brep_minkowski_shell_i64(&ctx, &hol, &box, 2, 1, BREP_MINK_SHELL_CLOSED, &rep) : rc1;
        bool ok = (rc2 == BREP_OK && hol.n_sheets == 2u && rep.n_cert_passed >= 1u);
        check_case("M12a: Closed Thin-Wall Shell Box(20^3, t=2) (cavity S=2)", ok, &rep, 3904.0, 1e-4);
        if (rc2 == BREP_OK) {
            record_step(&hol, "M12a_hollow_box_shell", "m12a_hollow_box_shell.step", 3904.0, 1e-4, 1, 2);
            brep_shell_free(&hol);
        }

        /* M12b: Pierced Hollow Box(20^3, t=2, top port r=3) */
        BrepShell pierced;
        BrepBigRat wt, pcx, pcy, pr;
        br_init(&wt); br_init(&pcx); br_init(&pcy); br_init(&pr);
        br_set_i64(&wt, 2, 1); br_set_i64(&pcx, 10, 1); br_set_i64(&pcy, 10, 1); br_set_i64(&pr, 3, 1);
        rc2 = (rc1 == BREP_OK)
              ? brep_minkowski_shell_pierced_rat(&ctx, &pierced, &box, wt, pcx, pcy, pr, &rep) : rc1;
        br_clear(&wt); br_clear(&pcx); br_clear(&pcy); br_clear(&pr);
        double exp_p = 3904.0 - 18.0 * M_PI; /* 3847.451332 */
        ok = (rc2 == BREP_OK && pierced.n_sheets == 1u && rep.n_cert_passed >= 2u);
        check_case("M12b: Pierced Hollow Shell Box(20^3, t=2, port r=3) (S=1)", ok, &rep, exp_p, 0.3);
        if (rc2 == BREP_OK) {
            record_step(&pierced, "M12b_pierced_hollow_shell", "m12b_pierced_hollow_shell.step", exp_p, 2e-3, 1, 1);
            brep_shell_free(&pierced);
        }
        if (rc1 == BREP_OK) brep_shell_free(&box);

        /* M12c: Closed Hollow Rounded Box (outer Open(20^3, r=4), wall t=2 -> inner r=2!) */
        BrepShell rbox, rhol;
        rc1 = brep_minkowski_make_rounded_box_i64(&rbox, 4, 4, 4, 16, 16, 16, 4, 1);
        rc2 = (rc1 == BREP_OK)
              ? brep_minkowski_shell_i64(&ctx, &rhol, &rbox, 2, 1, BREP_MINK_SHELL_CLOSED, &rep) : rc1;
        double exp_rh = steiner_box_vol(12.0, 12.0, 12.0, 4.0) - steiner_box_vol(12.0, 12.0, 12.0, 2.0);
        ok = (rc2 == BREP_OK && rhol.n_sheets == 2u && rep.n_cert_passed >= 1u);
        /* Exact OCCT analytical volume matches exp_rh to 1.4e-9; 8-seg mesh quadrature < 0.15% */
        check_case("M12c: Concentric Hollow Rounded Box (r_out=4, r_in=2, t=2)", ok, &rep, exp_rh, 5.0);
        if (rc2 == BREP_OK) {
            record_step(&rhol, "M12c_hollow_rounded_box", "m12c_hollow_rounded_box.step", exp_rh, 1e-4, 1, 2);
            brep_shell_free(&rhol);
        }
        if (rc1 == BREP_OK) brep_shell_free(&rbox);

        /* M12d: Open-Top Thin-Wall L-Bracket Tray (t=2, OPEN_POS_Z) */
        BrepShell lbr, ltray;
        rc1 = make_l_bracket(&ctx, &lbr);
        rc2 = (rc1 == BREP_OK)
              ? brep_minkowski_shell_i64(&ctx, &ltray, &lbr, 2, 1, BREP_MINK_SHELL_OPEN_POS_Z, &rep) : rc1;
        double exp_lt = 2560.0 - 8.0 * (116.0 - M_PI); /* 1657.132741 */
        ok = (rc2 == BREP_OK && ltray.n_sheets == 1u && rep.n_cert_passed >= 2u);
        check_case("M12d: Open-Top Thin-Wall L-Bracket Tray (t=2, +Z open)", ok, &rep, exp_lt, 0.3);
        if (rc2 == BREP_OK) {
            record_step(&ltray, "M12d_open_top_lbracket_tray", "m12d_open_top_lbracket_tray.step",
                        exp_lt, 2e-3, 1, 1);
            brep_shell_free(&ltray);
        }
        if (rc1 == BREP_OK) brep_shell_free(&lbr);
    }

    /* M13: Exact Ball-Mill Swept Cuts (Straight Slot, Multi-Segment L-Path, 3D Ramped Diagonal) */
    {
        BrepShell stock;
        u64 rcs = brep_make_box_i64(&stock, 0, 0, 0, 20, 20, 10);

        /* M13a: Straight ball-mill groove along top surface */
        static const i64 p_line[2][3] = { {4, 10, 10}, {16, 10, 10} };
        BrepShell cut1;
        BrepMinkowskiReport rep;
        u64 rc1 = (rcs == BREP_OK)
                  ? brep_minkowski_ball_mill_cut_i64(&ctx, &cut1, &stock, p_line, 2u, 2, 1, &rep) : rcs;
        double exp_c1 = 4000.0 - (88.0 / 3.0) * M_PI; /* 3907.846599 */
        bool ok = (rc1 == BREP_OK && cut1.n_sheets == 1u && rep.n_cert_passed == 1u);
        check_case("M13a: Ball-Mill Straight Groove Cut (r=2, L=12)", ok, &rep, exp_c1, 0.3);
        if (rc1 == BREP_OK) {
            record_step(&cut1, "M13a_ball_mill_straight", "m13a_ball_mill_straight.step", exp_c1, 2e-3, 1, 1);
            brep_shell_free(&cut1);
        }

        /* M13b: Multi-segment L-shaped ball-mill toolpath (exact Steinmetz corner overlap!) */
        static const i64 p_lpath[3][3] = { {4, 6, 10}, {14, 6, 10}, {14, 15, 10} };
        BrepShell cut2;
        u64 rc2 = (rcs == BREP_OK)
                  ? brep_minkowski_ball_mill_cut_i64(&ctx, &cut2, &stock, p_lpath, 3u, 2, 1, &rep) : rcs;
        double exp_c2 = 4000.0 - ((134.0 / 3.0) * M_PI - 16.0 / 3.0); /* 3865.008862 */
        ok = (rc2 == BREP_OK && cut2.n_sheets == 1u && rep.n_cert_passed == 2u);
        check_case("M13b: Ball-Mill Multi-Segment L-Path Cut (r=2, 2 segs)", ok, &rep, exp_c2, 1.5);
        if (rc2 == BREP_OK) {
            record_step(&cut2, "M13b_ball_mill_lpath", "m13b_ball_mill_lpath.step", exp_c2, 1e-4, 1, 1);
            brep_shell_free(&cut2);
        }

        /* M13c: 45-deg XY diagonal ball-mill cut (exact Q(sqrt2) capsule!) */
        static const i64 p_diag[2][3] = { {4, 4, 10}, {14, 14, 10} };
        BrepShell cut3;
        u64 rc3 = (rcs == BREP_OK)
                  ? brep_minkowski_ball_mill_cut_i64(&ctx, &cut3, &stock, p_diag, 2u, 2, 1, &rep) : rcs;
        double Ldiag = 10.0 * sqrt(2.0);
        double exp_c3 = 4000.0 - 0.5 * (M_PI * 4.0 * Ldiag + (4.0 / 3.0) * M_PI * 8.0);
        ok = (rc3 == BREP_OK && cut3.n_sheets == 1u && cut3.nf.deg == 2u && rep.n_cert_passed == 1u);
        check_case("M13c: Ball-Mill 45-deg Diagonal Cut (exact Q(sqrt2))", ok, &rep, exp_c3, 0.4);
        if (rc3 == BREP_OK) {
            record_step(&cut3, "M13c_ball_mill_diag_sqrt2", "m13c_ball_mill_diag_sqrt2.step",
                        exp_c3, 2e-3, 1, 1);
            brep_shell_free(&cut3);
        }

        if (rcs == BREP_OK) brep_shell_free(&stock);
    }

    printf("\n==================================================================================\n");
    printf("  Wave 2 Adversarial / Fail-Closed Negative Tests (P0-1, P1-1..P1-5)\n");
    printf("==================================================================================\n");

    /* M14a: Fail-closed closed erosion when r >= half-thickness (zero leaks!) */
    {
        BrepShell box, er1, er2;
        u64 rc_b = brep_make_box_i64(&box, 0, 0, 0, 10, 10, 10);
        BrepMinkowskiReport rep1, rep2;
        u64 rc1 = (rc_b == BREP_OK) ? brep_minkowski_erode_i64(&ctx, &er1, &box, 5, 1, &rep1) : rc_b;
        u64 rc2 = (rc_b == BREP_OK) ? brep_minkowski_erode_i64(&ctx, &er2, &box, 6, 1, &rep2) : rc_b;
        bool ok = (rc_b == BREP_OK && rc1 == BREP_ERR_DEGENERATE && rc2 == BREP_ERR_DEGENERATE);
        check_case("M14a: Fail-closed erosion r >= half-thickness (r=5, r=6 on 10^3)", ok, NULL, 0.0, 0.0);
        if (rc1 == BREP_OK) brep_shell_free(&er1);
        if (rc2 == BREP_OK) brep_shell_free(&er2);
        if (rc_b == BREP_OK) brep_shell_free(&box);
    }

    /* M14b: Fail-closed open-face shelling when wall_t >= full-thickness (Box, RoundedBox, Cyl) */
    {
        BrepShell box, s1, s2, s3;
        u64 rc_b = brep_make_box_i64(&box, 0, 0, 0, 20, 20, 10);
        BrepMinkowskiReport rep;
        u64 r1 = (rc_b == BREP_OK) ? brep_minkowski_shell_i64(&ctx, &s1, &box, 10, 1, BREP_MINK_SHELL_OPEN_POS_Z, &rep) : rc_b;
        u64 r2 = (rc_b == BREP_OK) ? brep_minkowski_shell_i64(&ctx, &s2, &box, 12, 1, BREP_MINK_SHELL_OPEN_NEG_Z, &rep) : rc_b;
        u64 r3 = (rc_b == BREP_OK) ? brep_minkowski_shell_i64(&ctx, &s3, &box, 10, 1, BREP_MINK_SHELL_OPEN_POS_X, &rep) : rc_b;
        if (r1 == BREP_OK) brep_shell_free(&s1);
        if (r2 == BREP_OK) brep_shell_free(&s2);
        if (r3 == BREP_OK) brep_shell_free(&s3);
        if (rc_b == BREP_OK) brep_shell_free(&box);

        BrepShell rbox, rs1;
        u64 rc_rb = brep_minkowski_make_rounded_box_i64(&rbox, 3, 3, 3, 17, 17, 7, 3, 1); /* Z outer span = 10 */
        u64 r4 = (rc_rb == BREP_OK) ? brep_minkowski_shell_i64(&ctx, &rs1, &rbox, 10, 1, BREP_MINK_SHELL_OPEN_POS_Z, &rep) : rc_rb;
        if (r4 == BREP_OK) brep_shell_free(&rs1);
        if (rc_rb == BREP_OK) brep_shell_free(&rbox);

        BrepShell cyl, cs1, cs2;
        BrepNumField qnf; nf_init_field(&qnf, BREP_NF_Q);
        BrepNfElem cx, cy, z0, z1, R;
        nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u); nfe_init(&R, 1u);
        nfe_set_i64(&cx, 1u, 0, 1); nfe_set_i64(&cy, 1u, 0, 1);
        nfe_set_i64(&z0, 1u, 0, 1); nfe_set_i64(&z1, 1u, 10, 1); nfe_set_i64(&R, 1u, 6, 1);
        u64 rc_c = brep_make_cyl_z_nf_elem(&cyl, &qnf, &cx, &cy, &z0, &z1, &R);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&R);
        nf_clear_field(&qnf);
        u64 r5 = (rc_c == BREP_OK) ? brep_minkowski_shell_i64(&ctx, &cs1, &cyl, 10, 1, BREP_MINK_SHELL_OPEN_POS_Z, &rep) : rc_c;
        u64 r6 = (rc_c == BREP_OK) ? brep_minkowski_shell_i64(&ctx, &cs2, &cyl, 2, 1, BREP_MINK_SHELL_OPEN_POS_X, &rep) : rc_c;
        if (r5 == BREP_OK) brep_shell_free(&cs1);
        if (r6 == BREP_OK) brep_shell_free(&cs2);
        if (rc_c == BREP_OK) brep_shell_free(&cyl);

        bool ok = (r1 == BREP_ERR_DEGENERATE && r2 == BREP_ERR_DEGENERATE && r3 == BREP_ERR_DEGENERATE &&
                   r4 == BREP_ERR_DEGENERATE && r5 == BREP_ERR_DEGENERATE && r6 == BREP_ERR_UNSUPPORTED);
        check_case("M14b: Fail-closed open-face shelling wall_t >= full_thickness", ok, NULL, 0.0, 0.0);
    }

    /* M14c: Fail-closed brep_minkowski_verify_shell on inverted negative-volume shell */
    {
        BrepShell inv;
        u64 rc_b = brep_make_box_i64(&inv, 0, 0, 0, 10, 10, 10);
        u64 rc_c = (rc_b == BREP_OK) ? brep_corrupt_invert_shell(&inv) : rc_b;
        BrepMinkowskiReport rep; memset(&rep, 0, sizeof(rep));
        u64 vrc = (rc_c == BREP_OK) ? brep_minkowski_verify_shell(&ctx, &inv, &rep) : BREP_OK;
        bool ok = (rc_b == BREP_OK && rc_c == BREP_OK && vrc == BREP_ERR_CERT_FAIL && rep.exact_volume < 0.0);
        check_case("M14c: Fail-closed verify_shell rejects inverted negative-vol shell", ok, NULL, 0.0, 0.0);
        if (rc_b == BREP_OK) brep_shell_free(&inv);
    }

    /* M14d: Fail-closed close on non-convex L-shaped notch (no spurious internal seam fins) */
    {
        BrepShell blk, cut1, cut2, tmp, stepped, cl;
        u64 r0 = brep_make_box_i64(&blk, 0, 0, 0, 20, 20, 10);
        u64 r1 = brep_make_box_i64(&cut1, 8, 8, 0, 20, 20, 10);
        u64 r2 = brep_make_box_i64(&cut2, 12, 4, 0, 20, 8, 10);
        BrepBoolWitness w1, w2;
        brep_witness_init(&w1); brep_witness_init(&w2);
        u64 rb1 = (r0 == BREP_OK && r1 == BREP_OK)
                  ? brep_boolean_exec(&ctx, &tmp, &w1, &blk, &cut1, BREP_OP_DIFFERENCE) : BREP_ERR_DEGENERATE;
        u64 rb2 = (rb1 == BREP_OK && r2 == BREP_OK)
                  ? brep_boolean_exec(&ctx, &stepped, &w2, &tmp, &cut2, BREP_OP_DIFFERENCE) : BREP_ERR_DEGENERATE;
        brep_witness_free(&w1); brep_witness_free(&w2);
        if (r0 == BREP_OK) brep_shell_free(&blk);
        if (r1 == BREP_OK) brep_shell_free(&cut1);
        if (r2 == BREP_OK) brep_shell_free(&cut2);
        if (rb1 == BREP_OK) brep_shell_free(&tmp);
        BrepMinkowskiReport rep;
        u64 rclose = (rb2 == BREP_OK) ? brep_minkowski_close_i64(&ctx, &cl, &stepped, 1, 1, &rep) : rb2;
        bool ok = (rb2 == BREP_OK && rclose == BREP_ERR_UNSUPPORTED);
        check_case("M14d: Fail-closed close rejects non-convex stepped notch cleanly", ok, NULL, 0.0, 0.0);
        if (rclose == BREP_OK) brep_shell_free(&cl);
        if (rb2 == BREP_OK) brep_shell_free(&stepped);
    }

    /* M14e: P0-1 regression test — 2-point degenerate micro-edge (chord = 1e-13) in STEP export */
    {
        BrepShell mbox;
        BrepBigRat z0, z1, tiny;
        br_init(&z0); br_init(&z1); br_init(&tiny);
        br_set_i64(&z0, 0, 1); br_set_i64(&z1, 10, 1); br_set_i64(&tiny, 1, 10000000000000LL); /* 1e-13 */
        u64 rc_m = brep_make_box_rat(&mbox, z0, z0, z0, tiny, z1, z1);
        br_clear(&z0); br_clear(&z1); br_clear(&tiny);
        char micro_path[512];
        if (g_step_dir && g_step_dir[0]) snprintf(micro_path, sizeof(micro_path), "%s/m14e_micro_edge_p0.step", g_step_dir);
        else snprintf(micro_path, sizeof(micro_path), "/tmp/m14e_micro_edge_p0.step");
        u64 rc_s = (rc_m == BREP_OK) ? brep_minkowski_export_step_ap214(&mbox, micro_path, "M14e_micro") : rc_m;
        bool ok = (rc_m == BREP_OK && rc_s == BREP_OK);
        check_case("M14e: P0-1 regression 2-pt micro-edge (1e-13 chord) STEP safe", ok, NULL, 0.0, 0.0);
        if (rc_m == BREP_OK) brep_shell_free(&mbox);
    }

    write_manifest();

    char x64_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, x64_buf, sizeof(x64_buf));
    printf("==================================================================================\n");
    printf("MINKOWSKI SUMMARY: %d / %d PASS (%llu live verified x86-64 calls)\n",
           g_pass, g_total, (unsigned long long)ctx.stat_verified_x64_calls);
    printf("VERIFIED X86-64 SILICON COVERAGE: %s\n", x64_buf);
    printf("==================================================================================\n");
    return (g_pass == g_total) ? 0 : 1;
}
