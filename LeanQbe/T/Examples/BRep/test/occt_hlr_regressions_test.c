/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * occt_hlr_regressions_test.c — Exact Algebraic B-Rep Builder & Analytic AP214
 * STEP Generator for OCCT HLR Periodic-Sliver Regressions (T60-T62).
 *
 * Targets the upstream OCCT HLR bug in:
 *   HLRBRep_Algo -> HLRBRep_HLRToShape -> HLRBRep::MakeEdge ->
 *   BRepLib_MakeEdge2d::Init -> ElCLib::AdjustPeriodic
 * where a visible or hidden periodic-curve interval [U1, U2] with
 * U2 - U1 < Precision::Confusion() (1e-7) gets wrapped by `U2 += 2*pi` into a
 * spurious full closed circle/ellipse, breaking downstream 2D wire joining,
 * planar face building, and 2D projection export (e.g. Dune 3D).
 *
 * All 7 geometries (T60a, T60b, T61a, T61b, T62a, T62b, T62c) use 100% exact
 * rational Q coordinates and rational view directions, verified live with
 * LeanQbe kernel-verified x86-64 checkers (when compiled with
 * -DBREP_LINK_VERIFIED_X64) and exported via brep_minkowski_export_step_ap214
 * with exact analytic CYLINDRICAL_SURFACE, CONICAL_SURFACE, SPHERICAL_SURFACE,
 * and CIRCLE entities.
 */

#include "brep_minkowski.h"
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct {
    char   id[32];
    char   kind[32];        /* "cylinder", "cone", "frustum", "hemisphere" */
    char   step_path[512];
    double r1;
    double r2;
    double h;
    double vx, vy, vz;      /* exact rational HLR projection direction */
    double expected_vol;
    double expected_area_2d;
    int    expected_stock_v_spurious;   /* stock OCCT 7.9.2/8.1.0 VCompound spurious full arcs */
    int    expected_stock_o_spurious;   /* stock OCCT 7.9.2/8.1.0 OutLineVCompound spurious arcs */
} HlrManifestEntry;

static HlrManifestEntry g_entries[16];
static int g_n_entries = 0;
static const char *g_step_dir = "/tmp/occt_hlr_step";
static int g_pass = 0;
static int g_fail = 0;

static void fprint_json_escaped(FILE *fp, const char *s) {
    fputc('"', fp);
    for (const unsigned char *p = (const unsigned char *)s; p && *p; p++) {
        if (*p == '"' || *p == '\\') { fputc('\\', fp); fputc((int)*p, fp); }
        else if (*p == '\n') { fputs("\\n", fp); }
        else if (*p < 0x20u) { fprintf(fp, "\\u%04x", (unsigned)*p); }
        else { fputc((int)*p, fp); }
    }
    fputc('"', fp);
}

static BrepNfElem q_i64(i64 n) {
    BrepNfElem e;
    nfe_init(&e, 1u);
    nfe_set_i64(&e, 1u, n, 1);
    return e;
}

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
    double tan_a = (r1 - r2) / h;
    double sin_psi = (tan_a * cos_t) / sin_t;
    if (sin_psi >= 1.0) {
        return M_PI * r1 * r1 * cos_t;
    }
    double psi = asin(sin_psi);
    double cot_psi = cos(psi) / sin_psi;
    return cos_t * (cot_psi * (r1 * r1 - r2 * r2)
                    + 0.5 * (M_PI + 2.0 * psi) * r1 * r1
                    + 0.5 * (M_PI - 2.0 * psi) * r2 * r2);
}

static double calc_hemi_proj_area(double r, double vx, double vy, double vz) {
    double norm = sqrt(vx * vx + vy * vy + vz * vz);
    double cos_t = fabs(vz) / norm;
    return 0.5 * M_PI * r * r * (1.0 + cos_t);
}

static bool verify_and_export(BrepCtx *ctx,
                              const BrepShell *sh,
                              const BrepBoolWitness *wit,
                              const BrepShell *shA,
                              const BrepShell *shB,
                              const char *id,
                              const char *kind,
                              double r1, double r2, double h,
                              double vx, double vy, double vz,
                              double exp_vol,
                              double exp_area_2d,
                              int exp_stock_v,
                              int exp_stock_o) {
    BrepCertReport crep;
    memset(&crep, 0, sizeof(crep));
    u64 crc = BREP_OK;
    if (wit != NULL && shA != NULL && shB != NULL) {
        crc = brep_cert_check(ctx, &crep, wit, sh, shA, shB);
    }

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 8u, 0ULL);
    u64 wrc = (mrc == BREP_OK) ? brep_x64_verify_mesh_out_watertight(ctx, &mesh) : BREP_ERR_CERT_FAIL;
    brep_mesh_free(&mesh);

    i32 chi = 0;
    for (u32 si = 0u; si < sh->n_sheets; si++) chi += sh->sheets[si].euler_chi;

    double vol = brep_shell_exact_volume(sh);
    double rel_err = fabs(vol - exp_vol) / fmax(1.0, fabs(exp_vol));

    char step_path[512];
    snprintf(step_path, sizeof(step_path), "%s/%s.step", g_step_dir, id);
    u64 erc = brep_minkowski_export_step_ap214(sh, step_path, id);

    BrepStepVerifyReport srep;
    memset(&srep, 0, sizeof(srep));
    u64 vrc = (erc == BREP_OK) ? brep_verify_step_watertight(step_path, sh, &srep)
                               : BREP_ERR_CERT_FAIL;

    bool ok = (crc == BREP_OK) && (mrc == BREP_OK) && (wrc == BREP_OK)
              && (sh->n_sheets == 1u) && (chi == 2)
              && (rel_err < 1e-3) && (erc == BREP_OK) && (vrc == BREP_OK) && srep.ok;
    if (ok) {
        g_pass++;
        printf("[PASS] %s (%s): F=%u S=%u chi=%d vol=%.4f (exp=%.4f rel=%.2e) "
               "STEP=OK (V=%u E=%u) area2d=%.4f\n",
               id, kind, sh->n_faces, sh->n_sheets, chi,
               vol, exp_vol, rel_err,
               srep.n_vertex_points, srep.n_edge_curves, exp_area_2d);
    } else {
        g_fail++;
        printf("[FAIL] %s (%s): crc=%llu(%s) mrc=%llu wrc=%llu S=%u chi=%d vol=%.4f(exp=%.4f) "
               "erc=%llu vrc=%llu(%s)\n",
               id, kind,
               (unsigned long long)crc, crep.fail_reason,
               (unsigned long long)mrc, (unsigned long long)wrc,
               sh->n_sheets, chi, vol, exp_vol,
               (unsigned long long)erc, (unsigned long long)vrc, srep.fail_reason);
    }

    if (ok && g_n_entries < 16) {
        HlrManifestEntry *e = &g_entries[g_n_entries++];
        snprintf(e->id, sizeof(e->id), "%s", id);
        snprintf(e->kind, sizeof(e->kind), "%s", kind);
        snprintf(e->step_path, sizeof(e->step_path), "%s", step_path);
        e->r1 = r1;
        e->r2 = r2;
        e->h = h;
        e->vx = vx;
        e->vy = vy;
        e->vz = vz;
        e->expected_vol = exp_vol;
        e->expected_area_2d = exp_area_2d;
        e->expected_stock_v_spurious = exp_stock_v;
        e->expected_stock_o_spurious = exp_stock_o;
    }
    return ok;
}

static void build_t60_cylinders(BrepCtx *ctx) {
    BrepNumField nf_q;
    nf_init_field(&nf_q, BREP_NF_Q);

    /* T60a: Cylinder R=250, H=500, vdir=(-5, 1e8, 1e8) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(500), r = q_i64(250);
        BrepShell sh = {0};
        u64 rc = brep_make_cyl_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r);
        if (rc == BREP_OK) {
            verify_and_export(ctx, &sh, NULL, NULL, NULL,
                              "T60a_tilted_cyl_r250", "cylinder",
                              250.0, 250.0, 500.0,
                              -5.0, 100000000.0, 100000000.0,
                              M_PI * 250.0 * 250.0 * 500.0,
                              calc_cyl_proj_area(250.0, 500.0, -5.0, 100000000.0, 100000000.0),
                              2, 0);
        } else {
            g_fail++;
            printf("[FAIL] T60a_tilted_cyl_r250: constructor rc=%llu\n", (unsigned long long)rc);
        }
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    }

    /* T60b: Cylinder R=1000, H=2000, vdir=(5, 1e8, 1e8) (opposite side of seam) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(2000), r = q_i64(1000);
        BrepShell sh = {0};
        u64 rc = brep_make_cyl_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r);
        if (rc == BREP_OK) {
            verify_and_export(ctx, &sh, NULL, NULL, NULL,
                              "T60b_tilted_cyl_r1000", "cylinder",
                              1000.0, 1000.0, 2000.0,
                              5.0, 100000000.0, 100000000.0,
                              M_PI * 1000.0 * 1000.0 * 2000.0,
                              calc_cyl_proj_area(1000.0, 2000.0, 5.0, 100000000.0, 100000000.0),
                              2, 0);
        } else {
            g_fail++;
            printf("[FAIL] T60b_tilted_cyl_r1000: constructor rc=%llu\n", (unsigned long long)rc);
        }
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
    }

    nf_clear(&nf_q);
}

static void build_t61_cones(BrepCtx *ctx) {
    BrepNumField nf_q;
    nf_init_field(&nf_q, BREP_NF_Q);

    /* T61a: Right circular cone R1=12, R2=0, H=20 (exact 3-4-5 slope tan(alpha)=3/5) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), zb = q_i64(0), za = q_i64(20), rb = q_i64(12);
        BrepShell sh = {0};
        u64 rc = brep_make_cone_z_nf(&sh, BREP_NF_Q, cx, cy, zb, za, rb);
        if (rc == BREP_OK) {
            verify_and_export(ctx, &sh, NULL, NULL, NULL,
                              "T61a_tilted_cone_r12_h20", "cone",
                              12.0, 0.0, 20.0,
                              -59999996.0, 80000003.0, 100000000.0,
                              (1.0 / 3.0) * M_PI * 12.0 * 12.0 * 20.0,
                              calc_frustum_proj_area(12.0, 0.0, 20.0,
                                                     -59999996.0, 80000003.0, 100000000.0),
                              1, 0);
        } else {
            g_fail++;
            printf("[FAIL] T61a_tilted_cone_r12_h20: constructor rc=%llu\n", (unsigned long long)rc);
        }
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&zb); nfe_clear(&za); nfe_clear(&rb);
    }

    /* T61b: Cone frustum R1=12, R2=6, H=10 (same exact 3-4-5 slope tan(alpha)=3/5) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), z0 = q_i64(0), z1 = q_i64(10);
        BrepNfElem r0 = q_i64(12), r1 = q_i64(6);
        BrepShell sh = {0};
        u64 rc = brep_make_cone_z_nf_elem(&sh, &nf_q, &cx, &cy, &z0, &z1, &r0, &r1);
        if (rc == BREP_OK) {
            verify_and_export(ctx, &sh, NULL, NULL, NULL,
                              "T61b_tilted_frustum_r12_r6_h10", "frustum",
                              12.0, 6.0, 10.0,
                              -59999996.0, 80000003.0, 100000000.0,
                              (1.0 / 3.0) * M_PI * 10.0 * (12.0 * 12.0 + 12.0 * 6.0 + 6.0 * 6.0),
                              calc_frustum_proj_area(12.0, 6.0, 10.0,
                                                     -59999996.0, 80000003.0, 100000000.0),
                              2, 0);
        } else {
            g_fail++;
            printf("[FAIL] T61b_tilted_frustum_r12_r6_h10: constructor rc=%llu\n",
                   (unsigned long long)rc);
        }
        brep_shell_free(&sh);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
        nfe_clear(&r0); nfe_clear(&r1);
    }

    nf_clear(&nf_q);
}

static void build_t62_hemispheres(BrepCtx *ctx) {
    /* T62a & T62b: Exact Upper Hemisphere R=10 (Sphere(0,0,0,10) ^ Box([-20,20]^2 x [0,20])) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), cz = q_i64(0), r = q_i64(10);
        BrepShell sph = {0}, box = {0}, hemi = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        u64 rc1 = brep_make_sphere_nf(&sph, BREP_NF_Q, cx, cy, cz, r);
        u64 rc2 = brep_make_box_i64(&box, -20, -20, 0, 20, 20, 20);
        u64 rc3 = (rc1 == BREP_OK && rc2 == BREP_OK)
                      ? brep_boolean_exec(ctx, &hemi, &wit, &sph, &box, BREP_OP_INTERSECTION)
                      : BREP_ERR_DEGENERATE;
        if (rc3 == BREP_OK) {
            double vol = (2.0 / 3.0) * M_PI * 10.0 * 10.0 * 10.0;
            /* T62a: Top-tilted 45 deg view */
            verify_and_export(ctx, &hemi, &wit, &sph, &box,
                              "T62a_tilted_hemi_r10_top", "hemisphere",
                              10.0, 0.0, 10.0,
                              -5.0, 100000000.0, 100000000.0,
                              vol,
                              calc_hemi_proj_area(10.0, -5.0, 100000000.0, 100000000.0),
                              1, 2);
            /* T62b: Underside-tilted 45 deg view */
            verify_and_export(ctx, &hemi, &wit, &sph, &box,
                              "T62b_tilted_hemi_r10_bot", "hemisphere",
                              10.0, 0.0, 10.0,
                              5.0, 100000000.0, -100000000.0,
                              vol,
                              calc_hemi_proj_area(10.0, 5.0, 100000000.0, -100000000.0),
                              1, 2);
        } else {
            g_fail += 2;
            printf("[FAIL] T62a/b hemisphere R=10: rc1=%llu rc2=%llu rc3=%llu\n",
                   (unsigned long long)rc1, (unsigned long long)rc2, (unsigned long long)rc3);
        }
        brep_witness_free(&wit);
        brep_shell_free(&hemi);
        brep_shell_free(&box);
        brep_shell_free(&sph);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
    }

    /* T62c: Exact Upper Hemisphere R=100 (large-radius high-length sliver check) */
    {
        BrepNfElem cx = q_i64(0), cy = q_i64(0), cz = q_i64(0), r = q_i64(100);
        BrepShell sph = {0}, box = {0}, hemi = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        u64 rc1 = brep_make_sphere_nf(&sph, BREP_NF_Q, cx, cy, cz, r);
        u64 rc2 = brep_make_box_i64(&box, -200, -200, 0, 200, 200, 200);
        u64 rc3 = (rc1 == BREP_OK && rc2 == BREP_OK)
                      ? brep_boolean_exec(ctx, &hemi, &wit, &sph, &box, BREP_OP_INTERSECTION)
                      : BREP_ERR_DEGENERATE;
        if (rc3 == BREP_OK) {
            double vol = (2.0 / 3.0) * M_PI * 100.0 * 100.0 * 100.0;
            verify_and_export(ctx, &hemi, &wit, &sph, &box,
                              "T62c_tilted_hemi_r100_top", "hemisphere",
                              100.0, 0.0, 100.0,
                              -5.0, 100000000.0, 100000000.0,
                              vol,
                              calc_hemi_proj_area(100.0, -5.0, 100000000.0, 100000000.0),
                              1, 2);
        } else {
            g_fail++;
            printf("[FAIL] T62c hemisphere R=100: rc1=%llu rc2=%llu rc3=%llu\n",
                   (unsigned long long)rc1, (unsigned long long)rc2, (unsigned long long)rc3);
        }
        brep_witness_free(&wit);
        brep_shell_free(&hemi);
        brep_shell_free(&box);
        brep_shell_free(&sph);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
    }
}

static bool write_manifest(void) {
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", g_step_dir);
    FILE *fp = fopen(mpath, "w");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot write manifest %s\n", mpath);
        return false;
    }
    fprintf(fp, "{\n  \"cases\": [\n");
    for (int i = 0; i < g_n_entries; i++) {
        const HlrManifestEntry *e = &g_entries[i];
        fprintf(fp, "    {\n");
        fprintf(fp, "      \"id\": "); fprint_json_escaped(fp, e->id); fprintf(fp, ",\n");
        fprintf(fp, "      \"kind\": "); fprint_json_escaped(fp, e->kind); fprintf(fp, ",\n");
        fprintf(fp, "      \"step_path\": "); fprint_json_escaped(fp, e->step_path); fprintf(fp, ",\n");
        fprintf(fp, "      \"r1\": %.17g,\n", e->r1);
        fprintf(fp, "      \"r2\": %.17g,\n", e->r2);
        fprintf(fp, "      \"h\": %.17g,\n", e->h);
        fprintf(fp, "      \"vx\": %.17g,\n", e->vx);
        fprintf(fp, "      \"vy\": %.17g,\n", e->vy);
        fprintf(fp, "      \"vz\": %.17g,\n", e->vz);
        fprintf(fp, "      \"expected_vol\": %.17g,\n", e->expected_vol);
        fprintf(fp, "      \"expected_area_2d\": %.17g,\n", e->expected_area_2d);
        fprintf(fp, "      \"expected_stock_v_spurious\": %d,\n", e->expected_stock_v_spurious);
        fprintf(fp, "      \"expected_stock_o_spurious\": %d\n", e->expected_stock_o_spurious);
        fprintf(fp, "    }%s\n", (i + 1 < g_n_entries) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("Wrote HLR manifest (%d cases) -> %s\n", g_n_entries, mpath);
    return true;
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            g_step_dir = argv[++i];
        } else {
            fprintf(stderr, "Usage: %s [--step-dir <dir>]\n", argv[0]);
            return 2;
        }
    }

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);
    printf("== OCCT HLR Periodic-Sliver Regressions (T60-T62) — Exact B-Rep & Analytic AP214 STEP ==\n");
    build_t60_cylinders(&ctx);
    build_t61_cones(&ctx);
    build_t62_hemispheres(&ctx);

    if (!write_manifest()) g_fail++;

    char stat_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, stat_buf, sizeof(stat_buf));
    printf("Live verified x86-64 telemetry: %s\n", stat_buf);
    printf("== Summary: %d passed, %d failed ==\n", g_pass, g_fail);
    return (g_fail == 0 && g_pass == 7) ? 0 : 1;
}
