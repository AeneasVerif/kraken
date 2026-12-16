/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-3 — Live End-to-End Verified STEP v2 Test Suite
 * (`NativeBRepStepExport` v2 + `NativeBRepStepVerify --strict`, <= std3, 0 sorry)
 *
 * Exercises live x86-64 STEP v2 production & strict on-disk verification across:
 *   1. Strict ISO 10303-21:2002 REAL formatter (`brep_fmt_step_real`).
 *   2. Polyhedral box, multi-step CSG notched cube, non-convex L-shape prism
 *      -> live verified `NativeBRepStepExport` v2 (AP214 Ed.3 & AP242) + `NativeBRepStepVerify --strict`.
 *   3. `brep_profiles` extruded arc profile & revolved countersunk flange (genus 1)
 *      -> AP214 Ed.3 & AP242 strict `flags=1` (`err=0`, closing the bare-integer `err=111` gap).
 *   4. `brep_minkowski` hollow box (`M12a`) & hollow rounded box (`M12c`, AIC 514 `WR5 .F.`)
 *      -> AP214 Ed.3 & AP242 with mandatory post-export live `NativeBRepStepVerify --strict`.
 *   5. `brep_freeform` smooth C^2 loft (`L03`) & 3D cubic-rail pipe (`P03`)
 *      -> AP214 Ed.3 & AP242 with mandatory post-export live `NativeBRepStepVerify --strict`.
 *   6. Adversarial on-disk byte-tamper suite (6/6 fail-closed with exact `err_code`).
 *   7. Writes `<step-dir>/manifest.json` for FreeCAD 1.1.3 (`BRepCheck=OK + BOPCheck=OK`).
 */

#include "brep_exact_core.h"
#include "brep_profiles.h"
#include "brep_minkowski.h"
#include "brep_freeform.h"

#include <inttypes.h>
#include <locale.h>
#include <math.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PI_C 3.14159265358979323846

typedef struct {
    char   name[128];
    char   fname[128];
    double exp_vol;
    double rel_tol;
    int    exp_solids;
    int    exp_shells;
} ManifestCase;

static ManifestCase g_cases[64];
static u32 g_n_cases = 0u;
static const char *g_step_dir = "/tmp/brep_p6_3/e2e_step";
static bool g_weak_fallback_mode = false;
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

static void record_manifest(const char *name, const char *fname, double exp_vol,
                            double rel_tol, int exp_solids, int exp_shells) {
    if (g_n_cases >= 64u) return;
    ManifestCase *c = &g_cases[g_n_cases++];
    snprintf(c->name, sizeof(c->name), "%s", name);
    snprintf(c->fname, sizeof(c->fname), "%s", fname);
    c->exp_vol = exp_vol;
    c->rel_tol = rel_tol;
    c->exp_solids = exp_solids;
    c->exp_shells = exp_shells;
}

static void write_manifest(void) {
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", g_step_dir);
    FILE *fp = fopen(mpath, "wb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot write manifest %s\n", mpath);
        g_fail++;
        return;
    }
    fprintf(fp, "{\n  \"cases\": [\n");
    for (u32 i = 0u; i < g_n_cases; i++) {
        const ManifestCase *c = &g_cases[i];
        fprintf(fp,
                "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12f, "
                "\"rel_tol\": %.6g, \"expected_solids\": %d, \"expected_shells\": %d, "
                "\"max_geom_tol\": 1e-7}%s\n",
                c->name, c->fname, c->exp_vol, c->rel_tol, c->exp_solids, c->exp_shells,
                (i + 1u < g_n_cases) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("Wrote FreeCAD manifest (%u STEP files) -> %s\n", g_n_cases, mpath);
}

static char *read_file_text(const char *path, size_t *out_len) {
    if (out_len) *out_len = 0u;
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz < 0 || fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return NULL; }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return NULL; }
    size_t nr = (sz > 0) ? fread(buf, 1u, (size_t)sz, fp) : 0u;
    fclose(fp);
    buf[nr] = '\0';
    if (out_len) *out_len = nr;
    return buf;
}

static bool write_file_text(const char *path, const char *buf, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    bool ok = (fwrite(buf, 1u, len, fp) == len) && (ferror(fp) == 0);
    if (fclose(fp) != 0) ok = false;
    return ok;
}

static char *replace_once_str(const char *src, const char *needle, const char *repl) {
    const char *pos = strstr(src, needle);
    if (!pos) return NULL;
    size_t pre = (size_t)(pos - src);
    size_t nlen = strlen(needle);
    size_t rlen = strlen(repl);
    size_t slen = strlen(src);
    char *out = (char *)malloc(slen - nlen + rlen + 1u);
    if (!out) return NULL;
    memcpy(out, src, pre);
    memcpy(out + pre, repl, rlen);
    memcpy(out + pre + rlen, pos + nlen, slen - pre - nlen + 1u);
    return out;
}

static double steiner_box_vol(double lx, double ly, double lz, double r) {
    return lx * ly * lz
         + 2.0 * r * (lx * ly + ly * lz + lz * lx)
         + PI_C * r * r * (lx + ly + lz)
         + (4.0 / 3.0) * PI_C * r * r * r;
}

static void verify_and_check_schema(BrepCtx *ctx, const char *path, const BrepShell *ref_sh,
                                    bool is_ap242, const char *label) {
    size_t flen = 0u;
    char *txt = read_file_text(path, &flen);
    bool has_schema = false;
    if (txt) {
        const char *want = is_ap242
            ? "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }"
            : "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }";
        has_schema = (strstr(txt, want) != NULL);
        free(txt);
    }

    u64 v_before = ctx->x64_stats.step_verify_x64_calls;
    BrepStepVerifyReport xrep;
    u64 xrc = brep_verify_step_file_x64(ctx, path, BREP_STEPV_FLAG_STRICT, &xrep);
    bool x_ok = (xrc == BREP_OK && xrep.ok && xrep.x64_err_code == 0ULL);
    if (!g_weak_fallback_mode) {
        x_ok = x_ok && (xrep.x64_verified == 1u) && (ctx->x64_stats.step_verify_x64_calls > v_before);
    } else {
        x_ok = x_ok && (xrep.x64_verified == 0u);
    }

    bool wt_ok = true;
    if (ref_sh) {
        BrepStepVerifyReport wrep;
        u64 wrc = brep_verify_step_watertight(path, ref_sh, &wrep);
        wt_ok = (wrc == BREP_OK && wrep.ok && wrep.n_naked_edges == 0u &&
                 wrep.n_broken_loops == 0u && wrep.n_collapsed_verts == 0u);
    }

    char msg[256];
    snprintf(msg, sizeof(msg), "%s (%s, %zu B, strict_err=%" PRIu64 ", x64_ver=%u)",
             label, is_ap242 ? "AP242" : "AP214 Ed.3", flen,
             xrep.x64_err_code, xrep.x64_verified);
    if (!(has_schema && x_ok && wt_ok)) {
        fprintf(stderr, "    detail: has_schema=%d x_ok=%d wt_ok=%d reason='%s'\n",
                has_schema ? 1 : 0, x_ok ? 1 : 0, wt_ok ? 1 : 0, xrep.fail_reason);
    }
    check(has_schema && x_ok && wt_ok, msg);
}

/* ============================================================================
 * Part 1: Strict ISO 10303-21:2002 Real Formatter Tests
 * ============================================================================ */

static void test_fmt_step_real(void) {
    printf("\n=== [1/6] Strict ISO 10303-21:2002 Real Formatter (`brep_fmt_step_real`) ===\n");
    char b[64];
    check(brep_fmt_step_real(b, sizeof(b), 0.0) && strcmp(b, "0.") == 0, "fmt 0.0 -> '0.'");
    check(brep_fmt_step_real(b, sizeof(b), -0.0) && strcmp(b, "0.") == 0, "fmt -0.0 -> '0.'");
    check(brep_fmt_step_real(b, sizeof(b), 10.0) && strcmp(b, "10.") == 0, "fmt 10.0 -> '10.'");
    check(brep_fmt_step_real(b, sizeof(b), -42.0) && strcmp(b, "-42.") == 0, "fmt -42.0 -> '-42.'");
    check(brep_fmt_step_real(b, sizeof(b), 1e-12) && strchr(b, '.') != NULL &&
          strchr(b, 'E') != NULL && strchr(b, 'e') == NULL, "fmt 1e-12 has '.' and uppercase 'E'");
    check(brep_fmt_step_real(b, sizeof(b), 1e20) && strchr(b, '.') != NULL &&
          strchr(b, 'E') != NULL && strchr(b, 'e') == NULL, "fmt 1e20 has '.' and uppercase 'E'");
    check(!brep_fmt_step_real(b, sizeof(b), NAN), "fmt NAN rejected fail-closed");
    check(!brep_fmt_step_real(b, sizeof(b), INFINITY), "fmt +Inf rejected fail-closed");
    check(!brep_fmt_step_real(b, sizeof(b), -INFINITY), "fmt -Inf rejected fail-closed");
}

/* ============================================================================
 * Part 2: Polyhedral & Multi-Step CSG via Live NativeBRepStepExport v2
 * ============================================================================ */

static void export_poly_both(BrepCtx *ctx, const BrepShell *sh, const char *base,
                             double exp_vol) {
    for (int mode = 0; mode < 2; mode++) {
        bool is_242 = (mode == 1);
        char fname[128], path[512], label[160];
        snprintf(fname, sizeof(fname), "%s_%s.step", base, is_242 ? "ap242" : "ap214");
        snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
        snprintf(label, sizeof(label), "%s -> NativeBRepStepExport v2", base);

        u64 exp_before = ctx->x64_stats.step_export_v2_calls;
        u64 ver_before = ctx->x64_stats.step_verify_x64_calls;
        u64 rc = brep_export_step_verified_v2(
            ctx, sh, path, base, is_242 ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214);
        bool used_v2 = g_weak_fallback_mode
            ? (ctx->x64_stats.step_export_v2_calls == exp_before)
            : (ctx->x64_stats.step_export_v2_calls > exp_before &&
               ctx->x64_stats.step_verify_x64_calls > ver_before);
        check(rc == BREP_OK && used_v2, label);
        verify_and_check_schema(ctx, path, sh, is_242, base);
        record_manifest(fname, fname, exp_vol, 1e-6, 1, 1);
    }
}

static void test_polyhedral_and_csg(BrepCtx *ctx) {
    printf("\n=== [2/6] Polyhedral Box + Multi-Step CSG (Notched Cube, L-Shape) ===\n");
    /* 1. Box 10x20x30 */
    {
        BrepShell box;
        check(brep_make_box_i64(&box, 0, 0, 0, 10, 20, 30) == BREP_OK, "build Box(10x20x30)");
        export_poly_both(ctx, &box, "p6_box", 6000.0);
        brep_shell_free(&box);
    }
    /* 2. Notched cube [0,20]^3 - [10,25]^3 -> vol 7000 */
    {
        BrepShell a, b, c;
        BrepBoolWitness wit;
        BrepCertReport crep;
        brep_witness_init(&wit);
        brep_make_box_i64(&a, 0, 0, 0, 20, 20, 20);
        brep_make_box_i64(&b, 10, 10, 10, 25, 25, 25);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &crep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK, "build & certify CSG Notched Cube");
        export_poly_both(ctx, &c, "p6_notched_cube", 7000.0);
        brep_witness_free(&wit);
        brep_shell_free(&c); brep_shell_free(&b); brep_shell_free(&a);
    }
    /* 3. Non-convex L-shape extruded polygon (area = 20*20 - 10*10 = 300, h = 10 -> vol = 3000) */
    {
        const i64 xs[6] = { 0, 20, 20, 10, 10, 0 };
        const i64 ys[6] = { 0, 0, 10, 10, 20, 20 };
        BrepShell lsh;
        check(brep_make_extruded_poly_z_i64(&lsh, xs, ys, 6u, 0, 10) == BREP_OK, "build L-Shape prism");
        export_poly_both(ctx, &lsh, "p6_l_shape", 3000.0);
        brep_shell_free(&lsh);
    }
}

/* ============================================================================
 * Part 3: `brep_profiles` Extruded Arc Profile & Revolved Countersunk Flange
 * ============================================================================ */

static void test_profiles_strict(BrepCtx *ctx) {
    printf("\n=== [3/6] `brep_profiles` Extruded & Revolved (AP214 Ed.3 + AP242, strict=1) ===\n");
    BrepBigRat orig[3], uvec[3], vvec[3], nvec[3], tbot[3], ttop[3];
    for (int i = 0; i < 3; i++) {
        br_init(&orig[i]); br_init(&uvec[i]); br_init(&vvec[i]);
        br_init(&nvec[i]); br_init(&tbot[i]); br_init(&ttop[i]);
        br_set_i64(&orig[i], 0, 1); br_set_i64(&tbot[i], 0, 1); br_set_i64(&ttop[i], 0, 1);
    }
    br_set_i64(&uvec[0], 1, 1); br_set_i64(&uvec[1], 0, 1); br_set_i64(&uvec[2], 0, 1);
    br_set_i64(&vvec[0], 0, 1); br_set_i64(&vvec[1], 1, 1); br_set_i64(&vvec[2], 0, 1);
    br_set_i64(&nvec[0], 0, 1); br_set_i64(&nvec[1], 0, 1); br_set_i64(&nvec[2], 1, 1);
    br_set_i64(&ttop[2], 8, 1);

    /* 3a: Stadium slot: 2 lines + 2 semicircular arcs (length 10, radius 4 -> A = 80 + 16*pi, h=8) */
    {
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, -4, 10, -4, 101ULL);
        brep_prof_seg_set_arc_i64(&segs[1], 10, -4, 10, 4, 10, 0, true, 102ULL);
        brep_prof_seg_set_line_i64(&segs[2], 10, 4, 0, 4, 103ULL);
        brep_prof_seg_set_arc_i64(&segs[3], 0, 4, 0, -4, 0, 0, true, 104ULL);
        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_extrude_profile_rat(&sh, orig, uvec, vvec, nvec, tbot, ttop,
                                               &lp, 1u, 105ULL, 106ULL, 0u, 0u);
        double exp_vol = 8.0 * (80.0 + 16.0 * PI_C);
        check(rc == BREP_OK, "build brep_profiles extruded stadium slot");
        if (rc == BREP_OK) {
            for (int mode = 0; mode < 2; mode++) {
                bool is_242 = (mode == 1);
                char fname[128], path[512];
                snprintf(fname, sizeof(fname), "p6_prof_extrude_%s.step", is_242 ? "ap242" : "ap214");
                snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
                u64 gexp0 = 0, gver0 = 0, gexp1 = 0, gver1 = 0;
                brep_step_v2_global_stats(&gexp0, &gver0);
                u64 erc = is_242
                    ? brep_export_step_ap242(&sh, path, "p6_prof_extrude")
                    : brep_export_step_ap214(&sh, path, "p6_prof_extrude");
                brep_step_v2_global_stats(&gexp1, &gver1);
                bool ok_e = (erc == BREP_OK) && (g_weak_fallback_mode || gver1 > gver0);
                check(ok_e, is_242 ? "brep_profiles extrude AP242 export + x64 strict gate"
                                   : "brep_profiles extrude AP214 Ed.3 export + x64 strict gate");
                verify_and_check_schema(ctx, path, &sh, is_242, "p6_prof_extrude");
                record_manifest(fname, fname, exp_vol, 1e-5, 1, 1);
            }
            brep_shell_free(&sh);
        }
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* 3b: Revolved 360-deg chamfered/countersunk flange (genus 1, CONICAL_SURFACE + CYL + PLANE) */
    {
        BrepProfSeg2D segs[7];
        for (int i = 0; i < 7; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 4, 0, 1101ULL);
        brep_prof_seg_set_line_i64(&segs[1], 4, 0, 4, 1, 1102ULL);
        brep_prof_seg_set_line_i64(&segs[2], 4, 1, 3, 2, 1103ULL);
        brep_prof_seg_set_line_i64(&segs[3], 3, 2, 2, 2, 1104ULL);
        brep_prof_seg_set_line_i64(&segs[4], 2, 2, 2, 3, 1105ULL);
        brep_prof_seg_set_line_i64(&segs[5], 2, 3, 1, 2, 1106ULL);
        brep_prof_seg_set_line_i64(&segs[6], 1, 2, 1, 0, 1107ULL);
        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 7u; lp.segs = segs;

        BrepRevolveAngle ang360;
        brep_revolve_angle_init(&ang360);
        ang360.kind = BREP_REVOLVE_FULL_360;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, uvec, vvec, nvec, &lp, 1u, &ang360,
                                               0ULL, 0ULL, 0u, 0u);
        double exp_vol = 28.0 * PI_C;
        check(rc == BREP_OK, "build brep_profiles revolved countersunk flange (CONICAL_SURFACE)");
        if (rc == BREP_OK) {
            for (int mode = 0; mode < 2; mode++) {
                bool is_242 = (mode == 1);
                char fname[128], path[512];
                snprintf(fname, sizeof(fname), "p6_prof_revolve_%s.step", is_242 ? "ap242" : "ap214");
                snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
                u64 erc = is_242
                    ? brep_export_step_ap242(&sh, path, "p6_prof_revolve")
                    : brep_export_step_ap214(&sh, path, "p6_prof_revolve");
                check(erc == BREP_OK, is_242 ? "brep_profiles revolve AP242 export"
                                             : "brep_profiles revolve AP214 Ed.3 export");
                verify_and_check_schema(ctx, path, &sh, is_242, "p6_prof_revolve");
                record_manifest(fname, fname, exp_vol, 1e-5, 1, 1);
            }
            brep_shell_free(&sh);
        }
        brep_revolve_angle_clear(&ang360);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 7; i++) brep_prof_seg_clear(&segs[i]);
    }

    for (int i = 0; i < 3; i++) {
        br_clear(&orig[i]); br_clear(&uvec[i]); br_clear(&vvec[i]);
        br_clear(&nvec[i]); br_clear(&tbot[i]); br_clear(&ttop[i]);
    }
}

/* ============================================================================
 * Part 4: `brep_minkowski` Hollow Box (M12a) & Hollow Rounded Box (M12c, WR5 .F.)
 * ============================================================================ */

static void test_minkowski_hollow(BrepCtx *ctx, char *m12a_path_out, size_t m12a_sz) {
    printf("\n=== [4/6] `brep_minkowski` M12a & M12c Hollow Voids (AIC 514 WR5 .F.) ===\n");
    /* M12a */
    {
        BrepShell box, hol;
        BrepMinkowskiReport mrep;
        u64 rc1 = brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20);
        u64 rc2 = (rc1 == BREP_OK)
                  ? brep_minkowski_shell_i64(ctx, &hol, &box, 2, 1, BREP_MINK_SHELL_CLOSED, &mrep) : rc1;
        check(rc2 == BREP_OK && hol.n_sheets == 2u, "build M12a hollow box (S=2, cavity)");
        if (rc2 == BREP_OK) {
            for (int mode = 0; mode < 2; mode++) {
                bool is_242 = (mode == 1);
                char fname[128], path[512];
                snprintf(fname, sizeof(fname), "p6_m12a_hollow_%s.step", is_242 ? "ap242" : "ap214");
                snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
                if (!is_242 && m12a_path_out) snprintf(m12a_path_out, m12a_sz, "%s", path);
                u64 gexp0 = 0, gver0 = 0, gexp1 = 0, gver1 = 0;
                brep_step_v2_global_stats(&gexp0, &gver0);
                u64 erc = is_242
                    ? brep_minkowski_export_step_ap242(&hol, path, "p6_m12a_hollow")
                    : brep_minkowski_export_step_ap214(&hol, path, "p6_m12a_hollow");
                brep_step_v2_global_stats(&gexp1, &gver1);
                check(erc == BREP_OK && (g_weak_fallback_mode || gver1 > gver0),
                      is_242 ? "M12a AP242 post-export strict gate" : "M12a AP214 Ed.3 post-export strict gate");
                verify_and_check_schema(ctx, path, NULL, is_242, "p6_m12a_hollow");
                record_manifest(fname, fname, 3904.0, 1e-4, 1, 2);
            }
            brep_shell_free(&hol);
        }
        if (rc1 == BREP_OK) brep_shell_free(&box);
    }

    /* M12c */
    {
        BrepShell rbox, rhol;
        BrepMinkowskiReport mrep;
        u64 rc1 = brep_minkowski_make_rounded_box_i64(&rbox, 4, 4, 4, 16, 16, 16, 4, 1);
        u64 rc2 = (rc1 == BREP_OK)
                  ? brep_minkowski_shell_i64(ctx, &rhol, &rbox, 2, 1, BREP_MINK_SHELL_CLOSED, &mrep) : rc1;
        double exp_rh = steiner_box_vol(12.0, 12.0, 12.0, 4.0) - steiner_box_vol(12.0, 12.0, 12.0, 2.0);
        check(rc2 == BREP_OK && rhol.n_sheets == 2u, "build M12c hollow rounded box (S=2, WR5 .F.)");
        if (rc2 == BREP_OK) {
            for (int mode = 0; mode < 2; mode++) {
                bool is_242 = (mode == 1);
                char fname[128], path[512];
                snprintf(fname, sizeof(fname), "p6_m12c_hollow_round_%s.step", is_242 ? "ap242" : "ap214");
                snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
                u64 gexp0 = 0, gver0 = 0, gexp1 = 0, gver1 = 0;
                brep_step_v2_global_stats(&gexp0, &gver0);
                u64 erc = is_242
                    ? brep_minkowski_export_step_ap242(&rhol, path, "p6_m12c_hollow_round")
                    : brep_minkowski_export_step_ap214(&rhol, path, "p6_m12c_hollow_round");
                brep_step_v2_global_stats(&gexp1, &gver1);
                check(erc == BREP_OK && (g_weak_fallback_mode || gver1 > gver0),
                      is_242 ? "M12c AP242 post-export strict gate" : "M12c AP214 Ed.3 post-export strict gate");
                verify_and_check_schema(ctx, path, NULL, is_242, "p6_m12c_hollow_round");
                record_manifest(fname, fname, exp_rh, 1e-4, 1, 2);
            }
            brep_shell_free(&rhol);
        }
        if (rc1 == BREP_OK) brep_shell_free(&rbox);
    }
}

/* ============================================================================
 * Part 5: `brep_freeform` Smooth C^2 Loft (L03) & 3D Cubic-Rail Pipe (P03)
 * ============================================================================ */

static BrepFfSeg2D ff_mk_line(double x0, double y0, double x1, double y1) {
    BrepFfSeg2D s;
    memset(&s, 0, sizeof(s));
    s.kind = BREP_FF_SEG_LINE;
    s.p0[0] = x0; s.p0[1] = y0;
    s.p1[0] = x1; s.p1[1] = y1;
    return s;
}

static BrepFfSeg2D ff_mk_arc(double x0, double y0, double x1, double y1,
                             double cx, double cy, bool ccw) {
    BrepFfSeg2D s;
    memset(&s, 0, sizeof(s));
    s.kind = BREP_FF_SEG_ARC;
    s.p0[0] = x0; s.p0[1] = y0;
    s.p1[0] = x1; s.p1[1] = y1;
    s.center[0] = cx; s.center[1] = cy;
    s.ccw = ccw;
    return s;
}

static void test_freeform_loft_pipe(BrepCtx *ctx) {
    printf("\n=== [5/6] `brep_freeform` Smooth Loft (L03) & 3D Pipe (P03) (AP214 Ed.3 + AP242) ===\n");
    /* L03: 3-section smooth C^2 rational Bezier loft */
    {
        BrepFfSeg2D sq8[8] = {
            ff_mk_line( 10,   0,  10,  10), ff_mk_line( 10,  10,   0,  10),
            ff_mk_line(  0,  10, -10,  10), ff_mk_line(-10,  10, -10,   0),
            ff_mk_line(-10,   0, -10, -10), ff_mk_line(-10, -10,   0, -10),
            ff_mk_line(  0, -10,  10, -10), ff_mk_line( 10, -10,  10,   0)
        };
        BrepFfSeg2D oct8[8] = {
            ff_mk_line( 9,  3,  3,  9), ff_mk_line( 3,  9, -3,  9),
            ff_mk_line(-3,  9, -9,  3), ff_mk_line(-9,  3, -9, -3),
            ff_mk_line(-9, -3, -3, -9), ff_mk_line(-3, -9,  3, -9),
            ff_mk_line( 3, -9,  9, -3), ff_mk_line( 9, -3,  9,  3)
        };
        BrepLoftSection secs[3];
        memset(secs, 0, sizeof(secs));
        brep_ff_workplane_xy(&secs[0].wp, 0.0);  secs[0].profile.n_segs = 8u; secs[0].profile.segs = sq8;
        brep_ff_workplane_xy(&secs[1].wp, 10.0); secs[1].profile.n_segs = 8u; secs[1].profile.segs = oct8;
        brep_ff_workplane_xy(&secs[2].wp, 20.0); secs[2].profile.is_circle = true; secs[2].profile.circle_radius = 7.0;

        BrepFreeformSolid sol;
        BrepFfReport rep;
        u64 rc = brep_loft_profiles_smooth(ctx, &sol, secs, 3u, &rep);
        check(rc == BREP_OK && rep.topo_ok && rep.volume > 0.0, "build L03 freeform smooth C^2 loft");
        if (rc == BREP_OK) {
            for (int mode = 0; mode < 2; mode++) {
                bool is_242 = (mode == 1);
                char fname[128], path[512];
                snprintf(fname, sizeof(fname), "p6_ff_loft_%s.step", is_242 ? "ap242" : "ap214");
                snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
                u64 gexp0 = 0, gver0 = 0, gexp1 = 0, gver1 = 0;
                brep_step_v2_global_stats(&gexp0, &gver0);
                u64 erc = is_242
                    ? brep_freeform_solid_export_step_ap242(&sol, path, "p6_ff_loft")
                    : brep_freeform_solid_export_step_ap214(&sol, path, "p6_ff_loft");
                brep_step_v2_global_stats(&gexp1, &gver1);
                check(erc == BREP_OK && (g_weak_fallback_mode || gver1 > gver0),
                      is_242 ? "L03 loft AP242 post-export strict gate" : "L03 loft AP214 Ed.3 post-export strict gate");
                verify_and_check_schema(ctx, path, NULL, is_242, "p6_ff_loft");
                record_manifest(fname, fname, rep.volume, 2e-2, 1, 1);
            }
            brep_freeform_solid_free(&sol);
        }
    }

    /* P03: 3D cubic-rail Bishop RMF pipe */
    {
        BrepFfSeg2D segs[8] = {
            ff_mk_line( 2.0, -0.75,  2.0,  0.75),
            ff_mk_arc ( 2.0,  0.75,  1.5,  1.25,  1.5,  0.75, true),
            ff_mk_line( 1.5,  1.25, -1.5,  1.25),
            ff_mk_arc (-1.5,  1.25, -2.0,  0.75, -1.5,  0.75, true),
            ff_mk_line(-2.0,  0.75, -2.0, -0.75),
            ff_mk_arc (-2.0, -0.75, -1.5, -1.25, -1.5, -0.75, true),
            ff_mk_line(-1.5, -1.25,  1.5, -1.25),
            ff_mk_arc ( 1.5, -1.25,  2.0, -0.75,  1.5, -0.75, true)
        };
        BrepFfLoop2D prof = { false, false, {0, 0}, 0.0, 0ULL, 8u, segs };
        const double rail[4][3] = { {0, 0, 0}, {12, 0, 5}, {16, 12, 12}, {13, 16, 24} };
        BrepFreeformSolid sol;
        BrepFfReport rep;
        u64 rc = brep_pipe_sweep_cubic_rail(ctx, &sol, rail, &prof, 4u, &rep);
        check(rc == BREP_OK && rep.topo_ok && rep.volume > 0.0, "build P03 freeform 3D cubic-rail pipe");
        if (rc == BREP_OK) {
            for (int mode = 0; mode < 2; mode++) {
                bool is_242 = (mode == 1);
                char fname[128], path[512];
                snprintf(fname, sizeof(fname), "p6_ff_pipe_%s.step", is_242 ? "ap242" : "ap214");
                snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
                u64 gexp0 = 0, gver0 = 0, gexp1 = 0, gver1 = 0;
                brep_step_v2_global_stats(&gexp0, &gver0);
                u64 erc = is_242
                    ? brep_freeform_solid_export_step_ap242(&sol, path, "p6_ff_pipe")
                    : brep_freeform_solid_export_step_ap214(&sol, path, "p6_ff_pipe");
                brep_step_v2_global_stats(&gexp1, &gver1);
                check(erc == BREP_OK && (g_weak_fallback_mode || gver1 > gver0),
                      is_242 ? "P03 pipe AP242 post-export strict gate" : "P03 pipe AP214 Ed.3 post-export strict gate");
                verify_and_check_schema(ctx, path, NULL, is_242, "p6_ff_pipe");
                record_manifest(fname, fname, rep.volume, 2e-2, 1, 1);
            }
            brep_freeform_solid_free(&sol);
        }
    }
}

/* ============================================================================
 * Part 6: Adversarial On-Disk Byte-Tamper Suite (MUST FAIL CLOSED!)
 * ============================================================================ */

static void assert_tamper_fails(BrepCtx *ctx, const char *base_text,
                                const char *needle, const char *repl,
                                u64 expect_err, const char *label) {
    char *tampered = replace_once_str(base_text, needle, repl);
    if (!tampered) {
        fprintf(stderr, "  [FAIL] tamper setup failed (needle not found) for %s\n", label);
        g_fail++;
        return;
    }
    char tpath[512];
    snprintf(tpath, sizeof(tpath), "%s/_tamper_tmp.step", g_step_dir);
    bool wok = write_file_text(tpath, tampered, strlen(tampered));
    free(tampered);
    if (!wok) {
        fprintf(stderr, "  [FAIL] cannot write tamper temp file for %s\n", label);
        g_fail++;
        return;
    }
    BrepStepVerifyReport rep;
    u64 rc = brep_verify_step_file_x64(ctx, tpath, BREP_STEPV_FLAG_STRICT, &rep);
    remove(tpath);

    char msg[256];
    snprintf(msg, sizeof(msg), "tamper '%s' -> fail-closed (rc=%" PRIu64 " err=%" PRIu64 " exp_err=%" PRIu64 ")",
             label, rc, rep.x64_err_code, expect_err);
    check(rc != BREP_OK && !rep.ok && rep.x64_err_code == expect_err, msg);
}

static void test_adversarial_tampers(BrepCtx *ctx, const char *m12a_path) {
    printf("\n=== [6/6] Adversarial On-Disk Byte-Tamper Suite ===\n");
    if (g_weak_fallback_mode) {
        printf("  [SKIP] weak-fallback mode (step_verify x64 intentionally unlinked)\n");
        return;
    }
    char box_path[512];
    snprintf(box_path, sizeof(box_path), "%s/p6_box_ap214.step", g_step_dir);
    size_t blen = 0u, mlen = 0u;
    char *box_txt = read_file_text(box_path, &blen);
    char *m12a_txt = read_file_text(m12a_path, &mlen);
    check(box_txt != NULL && m12a_txt != NULL, "read clean AP214 box & M12a files for tamper tests");
    if (!box_txt || !m12a_txt) {
        free(box_txt);
        free(m12a_txt);
        return;
    }

    /* 1. Flip WR5 .F. -> .T. on M12a hollow cavity ORIENTED_CLOSED_SHELL -> err 603 */
    {
        const char *ocs = strstr(m12a_txt, "ORIENTED_CLOSED_SHELL(");
        const char *fdot = ocs ? strstr(ocs, ",.F.);") : NULL;
        check(ocs != NULL && fdot != NULL, "locate ORIENTED_CLOSED_SHELL .F. in M12a STEP");
        if (ocs && fdot) {
            size_t tlen = strlen(m12a_txt);
            char *bad = (char *)malloc(tlen + 1u);
            if (bad) {
                memcpy(bad, m12a_txt, tlen + 1u);
                bad[(size_t)(fdot - m12a_txt) + 2u] = 'T';
                char tpath[512];
                snprintf(tpath, sizeof(tpath), "%s/_tamper_wr5.step", g_step_dir);
                bool wok = write_file_text(tpath, bad, tlen);
                free(bad);
                BrepStepVerifyReport wrep;
                u64 wrc = wok ? brep_verify_step_file_x64(ctx, tpath, BREP_STEPV_FLAG_STRICT, &wrep)
                              : BREP_ERR_OOM;
                remove(tpath);
                check(wrc != BREP_OK && !wrep.ok && wrep.x64_err_code == 603ULL,
                      "tamper 'M12a WR5 ORIENTED_CLOSED_SHELL .F. -> .T.' -> fail-closed (err=603)");
            }
        }
    }

    /* 2. Delete END-ISO-10303-21; footer -> err 103 */
    assert_tamper_fails(ctx, box_txt, "END-ISO-10303-21;\n", "", 103ULL,
                        "delete END-ISO-10303-21; footer");

    /* 3. Corrupt #ref to dangling #500 (< max_slots, undefined entity ID) -> err 204 */
    assert_tamper_fails(ctx, box_txt, "#21=VERTEX_POINT('vp_0',#20);",
                        "#21=VERTEX_POINT('vp_0',#500);", 204ULL,
                        "corrupt #ref -> dangling #500");

    /* 4. Break complex entity ASCII keyword sort order -> err 108 */
    assert_tamper_fails(ctx, box_txt,
                        "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));",
                        "#9=(SI_UNIT(.MILLI.,.METRE.)LENGTH_UNIT()NAMED_UNIT(*));", 108ULL,
                        "unsorted complex entity keywords");

    /* 5. Inject bare integer '0' (missing '.') into CARTESIAN_POINT -> err 111 */
    assert_tamper_fails(ctx, box_txt, "#20=CARTESIAN_POINT('gv_0',(0.000000,",
                        "#20=CARTESIAN_POINT('gv_0',(0,", 111ULL,
                        "bare integer '0' without '.' in strict mode");

    /* 6. Inject lowercase exponent '1.0e+0' into CARTESIAN_POINT -> err 111 */
    assert_tamper_fails(ctx, box_txt, "#20=CARTESIAN_POINT('gv_0',(0.000000,",
                        "#20=CARTESIAN_POINT('gv_0',(1.0e+0,", 111ULL,
                        "lowercase '1.0e+0' exponent in strict mode");

    /* 7. Confirm brep_verify_step_watertight ALSO fails closed on tampered STEP */
    {
        char *bad = replace_once_str(box_txt,
                                     "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));",
                                     "#9=(SI_UNIT(.MILLI.,.METRE.)LENGTH_UNIT()NAMED_UNIT(*));");
        char tpath[512];
        snprintf(tpath, sizeof(tpath), "%s/_tamper_wt.step", g_step_dir);
        check(bad != NULL && write_file_text(tpath, bad, strlen(bad)), "write tamper file for watertight gate");
        free(bad);
        BrepStepVerifyReport wrep;
        u64 wrc = brep_verify_step_watertight(tpath, NULL, &wrep);
        remove(tpath);
        check(wrc != BREP_OK && !wrep.ok && wrep.x64_err_code == 108ULL,
              "brep_verify_step_watertight fails closed on tampered STEP (err=108)");
    }

    free(box_txt);
    free(m12a_txt);
}

/* ============================================================================
 * Part 7: R2 Adversarial Review Regressions (P1-1..P1-4 + P2-6)
 * ============================================================================ */

static void test_r2_regressions(BrepCtx *ctx) {
    printf("\n=== [7/7] R2 Adversarial Review Regressions (P1-1..P1-4 + P2-6) ===\n");

    /* P1-1: LC_NUMERIC=de_DE.utf8 decimal-comma locale safety on non-integer solids */
    {
        const char *applied = setlocale(LC_NUMERIC, "de_DE.utf8");
        if (!applied) applied = setlocale(LC_NUMERIC, "de_DE.UTF-8");
        if (!applied) applied = setlocale(LC_NUMERIC, "fr_FR.utf8");
        if (applied) {
            char b[64];
            bool fmt_ok = brep_fmt_step_real(b, sizeof(b), 5.5) && strcmp(b, "5.5") == 0;
            BrepShell cyl;
            BrepNfElem cx, cy, z0, z1, r, c1, s0;
            nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u);
            nfe_init(&r, 1u); nfe_init(&c1, 1u); nfe_init(&s0, 1u);
            nfe_set_i64(&cx, 1u, 5, 4);   /* 1.25 */
            nfe_set_i64(&cy, 1u, -11, 4); /* -2.75 */
            nfe_set_i64(&z0, 1u, 0, 1);
            nfe_set_i64(&z1, 1u, 21, 2);  /* 10.5 */
            nfe_set_i64(&r, 1u, 11, 2);   /* 5.5 */
            nfe_set_i64(&c1, 1u, 1, 1);
            nfe_set_i64(&s0, 1u, 0, 1);
            u64 crc = brep_make_cyl_z_nf(&cyl, BREP_NF_Q, cx, cy, z0, z1, r, c1, s0);
            char lpath[512];
            snprintf(lpath, sizeof(lpath), "%s/p6_p1_1_locale_cyl.step", g_step_dir);
            u64 erc = (crc == BREP_OK) ? brep_export_step_ap214(&cyl, lpath, "p1_1_locale_cyl") : crc;

            /* Also verify brep_minkowski_export_step_ap214 under de_DE.utf8 (non-integer r=1.5) */
            BrepShell rbox;
            u64 mrc1 = brep_minkowski_make_rounded_box_i64(&rbox, 0, 0, 0, 10, 10, 10, 3, 2);
            char mpath[512];
            snprintf(mpath, sizeof(mpath), "%s/p6_p1_1_locale_mink.step", g_step_dir);
            u64 merc = (mrc1 == BREP_OK) ? brep_minkowski_export_step_ap214(&rbox, mpath, "p1_1_locale_mink") : mrc1;

            /* Restore C locale before checking / printing */
            setlocale(LC_NUMERIC, "C");

            BrepStepVerifyReport vrep1, vrep2;
            u64 vrc1 = (erc == BREP_OK)
                ? brep_verify_step_file_x64(ctx, lpath, BREP_STEPV_FLAG_STRICT, &vrep1)
                : BREP_ERR_CERT_FAIL;
            u64 vrc2 = (merc == BREP_OK)
                ? brep_verify_step_file_x64(ctx, mpath, BREP_STEPV_FLAG_STRICT, &vrep2)
                : BREP_ERR_CERT_FAIL;
            check(fmt_ok && crc == BREP_OK && erc == BREP_OK && vrc1 == BREP_OK && vrep1.ok &&
                  vrep1.x64_err_code == 0ULL,
                  "P1-1 LC_NUMERIC=de_DE.utf8 cylinder (r=5.5, h=10.5) passes NativeBRepStepVerify --strict");
            check(mrc1 == BREP_OK && merc == BREP_OK && vrc2 == BREP_OK && vrep2.ok &&
                  vrep2.x64_err_code == 0ULL,
                  "P1-1 LC_NUMERIC=de_DE.utf8 Minkowski rounded box (r=1.5) passes NativeBRepStepVerify --strict");

            remove(lpath);
            remove(mpath);
            if (crc == BREP_OK) brep_shell_free(&cyl);
            if (mrc1 == BREP_OK) brep_shell_free(&rbox);
            nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
            nfe_clear(&r); nfe_clear(&c1); nfe_clear(&s0);
        } else {
            check(false, "P1-1 comma decimal locale (de_DE.utf8) unavailable");
        }
    }

    /* P1-2: Corrupted half-edge loop in v2-eligible box MUST fail closed with BREP_ERR_CERT_FAIL
     * and leave NO .step file on disk! */
    {
        BrepShell bad_box;
        check(brep_make_box_i64(&bad_box, 0, 0, 0, 10, 10, 10) == BREP_OK, "P1-2 build box for loop corruption");
        bad_box.hes[0].dst_geom_vert = bad_box.hes[0].src_geom_vert;
        char bpath[512];
        snprintf(bpath, sizeof(bpath), "%s/_p1_2_corrupt_loop.step", g_step_dir);
        remove(bpath);
        u64 rc = brep_export_step_ap214(&bad_box, bpath, "p1_2_bad_box");
        FILE *chk = fopen(bpath, "rb");
        bool no_file = (chk == NULL);
        if (chk) { fclose(chk); remove(bpath); }
        if (!g_weak_fallback_mode) {
            check(rc == BREP_ERR_CERT_FAIL && no_file,
                  "P1-2 corrupted half-edge loop fails closed (BREP_ERR_CERT_FAIL) with no .step on disk");
        } else {
            check(rc == BREP_OK || no_file,
                  "P1-2 weak-fallback corrupted loop leaves no partial file on failure");
        }
        brep_shell_free(&bad_box);
    }

    /* P1-3: Atomic temp-file write preserves pre-existing valid file when export fails closed
     * (both pre-write degenerate rejection AND post-write NativeBRepStepVerify --strict failure!) */
    {
        char spath[512];
        snprintf(spath, sizeof(spath), "%s/_p1_3_sentinel.step", g_step_dir);
        const char *sentinel = "PRE_EXISTING_VALID_STEP_SENTINEL\n";
        check(write_file_text(spath, sentinel, strlen(sentinel)), "P1-3 create pre-existing sentinel file");
        BrepShell empty_sh;
        brep_shell_init(&empty_sh, BREP_NF_Q);
        u64 rc_m = brep_minkowski_export_step_ap214(&empty_sh, spath, "empty");
        BrepFreeformSolid empty_ff;
        brep_freeform_solid_init(&empty_ff, BREP_NF_Q);
        u64 rc_f = brep_freeform_solid_export_step_ap214(&empty_ff, spath, "empty");
        /* Post-write strict gate rejection on Minkowski temp file (corrupted half-edge -> err 309) */
        u64 rc_m_bad = BREP_ERR_CERT_FAIL;
        if (!g_weak_fallback_mode) {
            BrepShell bad_mink;
            if (brep_make_box_i64(&bad_mink, 0, 0, 0, 10, 10, 10) == BREP_OK) {
                bad_mink.hes[0].dst_geom_vert = bad_mink.hes[0].src_geom_vert;
                rc_m_bad = brep_minkowski_export_step_ap214(&bad_mink, spath, "bad_mink");
                brep_shell_free(&bad_mink);
            }
        }
        size_t slen = 0u;
        char *after = read_file_text(spath, &slen);
        bool preserved = (after != NULL && strcmp(after, sentinel) == 0);
        free(after);
        remove(spath);
        brep_shell_free(&empty_sh);
        brep_freeform_solid_free(&empty_ff);
        check(rc_m != BREP_OK && rc_f != BREP_OK && rc_m_bad != BREP_OK && preserved,
              "P1-3 failed exports (incl. post-write strict reject) preserve pre-existing target file");
    }

    /* P1-4: Out-of-bounds next_he in step_emit_c11_mem fails closed with zero OOB reads */
    {
        BrepShell cyl;
        BrepNfElem cx, cy, z0, z1, r, c1, s0;
        nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u);
        nfe_init(&r, 1u); nfe_init(&c1, 1u); nfe_init(&s0, 1u);
        nfe_set_i64(&cx, 1u, 0, 1); nfe_set_i64(&cy, 1u, 0, 1);
        nfe_set_i64(&z0, 1u, 0, 1); nfe_set_i64(&z1, 1u, 10, 1);
        nfe_set_i64(&r, 1u, 5, 1);  nfe_set_i64(&c1, 1u, 1, 1); nfe_set_i64(&s0, 1u, 0, 1);
        check(brep_make_cyl_z_nf(&cyl, BREP_NF_Q, cx, cy, z0, z1, r, c1, s0) == BREP_OK,
              "P1-4 build cylinder for OOB next_he guard test");
        u32 saved_next = cyl.hes[0].next_he;
        cyl.hes[0].next_he = cyl.n_hes + 99u;
        char opath[512];
        snprintf(opath, sizeof(opath), "%s/_p1_4_oob_next_he.step", g_step_dir);
        remove(opath);
        u64 orc = brep_export_step_ap214(&cyl, opath, "p1_4_oob");
        FILE *ochk = fopen(opath, "rb");
        bool no_ofile = (ochk == NULL);
        if (ochk) { fclose(ochk); remove(opath); }
        check(orc != BREP_OK && no_ofile,
              "P1-4 OOB next_he in step_emit_c11_mem fails closed safely with no .step on disk");
        cyl.hes[0].next_he = saved_next;
        brep_shell_free(&cyl);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
        nfe_clear(&r); nfe_clear(&c1); nfe_clear(&s0);
    }

    /* P2-6: Weak-link envelope fallback accepts CRLF and no-trailing-LF STEP endings */
    if (g_weak_fallback_mode) {
        const char *crlf = "ISO-10303-21;\r\nHEADER;\r\nDATA;\r\nENDSEC;\r\nEND-ISO-10303-21;\r\n";
        const char *nolf = "ISO-10303-21;\nHEADER;\nDATA;\nENDSEC;\nEND-ISO-10303-21;";
        BrepStepVerifyReport r1, r2;
        u64 rc1 = brep_verify_step_bytes_x64(ctx, (const u8 *)crlf, strlen(crlf), 1ULL, &r1);
        u64 rc2 = brep_verify_step_bytes_x64(ctx, (const u8 *)nolf, strlen(nolf), 1ULL, &r2);
        check(rc1 == BREP_OK && r1.ok && rc2 == BREP_OK && r2.ok,
              "P2-6 weak-link fallback accepts CRLF and no-trailing-LF STEP files");
    }
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            g_step_dir = argv[++i];
        } else if (strcmp(argv[i], "--weak-fallback") == 0) {
            g_weak_fallback_mode = true;
        }
    }

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);
    brep_step_v2_global_stats_reset();

    if (g_weak_fallback_mode) {
        check(!brep_step_v2_export_x64_available() && !brep_step_v2_verify_x64_available(),
              "weak-link mode: STEP v2 x64 symbols gracefully NULL/unlinked");
    } else {
        check(brep_step_v2_export_x64_available() && brep_step_v2_verify_x64_available(),
              "live silicon mode: NativeBRepStepExport v2 + NativeBRepStepVerify linked");
    }

    test_fmt_step_real();
    test_polyhedral_and_csg(&ctx);
    test_profiles_strict(&ctx);

    char m12a_path[512] = {0};
    test_minkowski_hollow(&ctx, m12a_path, sizeof(m12a_path));
    test_freeform_loft_pipe(&ctx);
    test_adversarial_tampers(&ctx, m12a_path);
    test_r2_regressions(&ctx);

    if (!g_weak_fallback_mode) {
        u64 g_exp = 0ULL, g_ver = 0ULL;
        brep_step_v2_global_stats(&g_exp, &g_ver);
        check(ctx.x64_stats.step_export_v2_calls > 0ULL && g_exp > 0ULL,
              "x64_stats.step_export_v2_calls > 0 on polyhedral/CSG exports");
        check(ctx.x64_stats.step_verify_x64_calls > 0ULL && g_ver >= 18ULL,
              "x64_stats.step_verify_x64_calls > 0 across all 18 exported STEP files");
        char sbuf[512];
        brep_x64_stats_snprint(&ctx.x64_stats, sbuf, sizeof(sbuf));
        printf("\nLive x86-64 telemetry: %s (global step_export_v2=%" PRIu64 ", step_verify=%" PRIu64 ")\n",
               sbuf, g_exp, g_ver);
    }

    write_manifest();
    printf("\n=== VERIFIED STEP v2 E2E SUMMARY: %d PASSED, %d FAILED ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
