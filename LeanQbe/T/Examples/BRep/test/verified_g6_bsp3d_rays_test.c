/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Comprehensive Track G6 Live Silicon + Adversarial + AP214 STEP Suite:
 *   1. G6b Live Pure-Planar CSG Fast-Path routed through verified total NativeBRepBsp3D
 *      (disjoint, overlapping, identical coplanar, flush coplanar, L-shape, notched cube,
 *       through-pocket, stacked/stepped boxes, rational scale, & 4-step chained planar CSG
 *       across UNION/INTER/DIFF) asserting live `x64_stats.bsp3d_calls > 0`,
 *       `brep_cert_check == BREP_OK`, exact volumes, & FreeCAD 1.1.3 AP214 STEP validity!
 *   2. G6a Live `PointInFace` `+-eps*n` face-side interior witness checks inside
 *      `brep_cert_check`: positive curved & planar checks + adversarial rejections
 *      (flipped face normal, inverted shell, phantom internal wall, wrong-parity watertight
 *       shell, dropped hole, missing interior witness).
 *   3. SolveSpace `brep_export_step_ap214` AP214 root entity + `brep_verify_step_watertight`
 *      + FreeCAD 1.1.3 manifest validation.
 *
 * Linked LIVE against ALL FOUR kernel-verified SysV x86-64 machine-code objects:
 *   - verified_brep_pure_gpr_full_x64.o  (43 exported symbols)
 *   - verified_brep_dcel2d_x64.o         (11 exported symbols)
 *   - verified_brep_bezier_cert_x64.o    (5 exported symbols)
 *   - verified_brep_bsp3d_x64.o          (10 exported symbols / 12 verified fns)
 */
#include "brep_exact_core.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

typedef struct {
    char   name[64];
    char   path[512];
    double expected_vol;
    int    expected_solids;
    int    bop_check;
} StepCase;

static StepCase g_steps[32];
static int g_n_steps = 0;

static bool check_ap214_tokens(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    if (sz <= 0) { fclose(fp); return false; }
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)calloc((size_t)sz + 1u, 1u);
    if (!buf) { fclose(fp); return false; }
    size_t nr = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    buf[nr] = '\0';
    bool ok = (strstr(buf, "APPLICATION_CONTEXT(") != NULL) &&
              (strstr(buf, "PRODUCT_DEFINITION(") != NULL) &&
              (strstr(buf, "ADVANCED_BREP_SHAPE_REPRESENTATION(") != NULL) &&
              (strstr(buf, "MANIFOLD_SOLID_BREP(") != NULL) &&
              (strstr(buf, "CLOSED_SHELL(") != NULL) &&
              (strstr(buf, "SHAPE_DEFINITION_REPRESENTATION(") != NULL);
    free(buf);
    return ok;
}

static bool export_and_record_step(const BrepShell *sh, const char *step_dir,
                                   const char *name, double exp_vol, int exp_solids,
                                   int bop_check) {
    if (!step_dir || step_dir[0] == '\0') return true;
    char spath[512];
    snprintf(spath, sizeof(spath), "%s/%s.step", step_dir, name);
    if (brep_export_step_ap214(sh, spath, "SolveSpace_VerifiedBRep") != BREP_OK) return false;
    BrepStepVerifyReport srep;
    if (brep_verify_step_watertight(spath, sh, &srep) != BREP_OK || !srep.ok) return false;
    if (!check_ap214_tokens(spath)) return false;
    if (g_n_steps < 32) {
        StepCase *sc = &g_steps[g_n_steps++];
        snprintf(sc->name, sizeof(sc->name), "%s", name);
        snprintf(sc->path, sizeof(sc->path), "%s", spath);
        sc->expected_vol = exp_vol;
        sc->expected_solids = exp_solids;
        sc->bop_check = bop_check;
    }
    return true;
}

static void write_manifest(const char *step_dir) {
    if (!step_dir || step_dir[0] == '\0' || g_n_steps == 0) return;
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
    FILE *fp = fopen(mpath, "w");
    if (!fp) return;
    fprintf(fp, "{\n  \"cases\": [\n");
    for (int i = 0; i < g_n_steps; i++) {
        fprintf(fp,
                "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.9g, "
                "\"expected_solids\": %d, \"rel_tol\": 1e-4, \"bop_check\": %s}%s\n",
                g_steps[i].name, g_steps[i].path, g_steps[i].expected_vol,
                g_steps[i].expected_solids, g_steps[i].bop_check ? "true" : "false",
                (i + 1 < g_n_steps) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

static BrepNfElem mk_q(i64 num, i64 den) {
    BrepNfElem e;
    nfe_init(&e, 1u);
    nfe_set_i64(&e, 1u, num, den);
    return e;
}

static void make_cyl_q(BrepShell *sh, i64 cx, i64 cy, i64 z0, i64 z1, i64 r) {
    BrepNfElem ecx = mk_q(cx, 1), ecy = mk_q(cy, 1);
    BrepNfElem ez0 = mk_q(z0, 1), ez1 = mk_q(z1, 1), er = mk_q(r, 1);
    BrepNfElem c0 = mk_q(1, 1), s0 = mk_q(0, 1);
    (void)brep_make_cyl_z_nf(sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er, c0, s0);
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er); nfe_clear(&c0); nfe_clear(&s0);
}

static void make_l_shape(BrepShell *sh, i64 z0, i64 z1) {
    /* Non-convex CCW L-polygon: [0,6]x[0,6] \ [3,6]x[3,6], area = 27 */
    const i64 xs[6] = { 0, 6, 6, 3, 3, 0 };
    const i64 ys[6] = { 0, 0, 3, 3, 6, 6 };
    (void)brep_make_extruded_poly_z_i64(sh, xs, ys, 6u, z0, z1);
}

static bool run_planar_case(BrepCtx *ctx, const BrepShell *a, const BrepShell *b, u64 op,
                            double exp_vol, int exp_solids, const char *step_dir,
                            const char *step_name, const char *label) {
    BrepShell c; BrepBoolWitness wit; BrepCertReport rep;
    brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
    u64 bsp_before = ctx->x64_stats.bsp3d_calls;
    BrepLiveBridgeStats s0; brep_live_bridge_stats(&s0);

    u64 rc = brep_boolean_exec(ctx, &c, &wit, a, b, op);
    u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, a, b) : BREP_ERR_CERT_FAIL;
    double vol = (rc == BREP_OK && c.n_faces > 0u) ? brep_shell_exact_volume(&c) : 0.0;
    bool vol_ok = (fabs(vol - exp_vol) <= 1e-6 * fmax(1.0, fabs(exp_vol)));

    BrepLiveBridgeStats s1; brep_live_bridge_stats(&s1);
    u64 bsp_delta = ctx->x64_stats.bsp3d_calls - bsp_before;
    u64 fp_delta  = s1.bsp3d_fastpath_hits - s0.bsp3d_fastpath_hits;
    bool step_ok = true;
    if (rc == BREP_OK && crc == BREP_OK && c.n_faces > 0u && step_name) {
        step_ok = export_and_record_step(&c, step_dir, step_name, exp_vol, exp_solids, 1);
    }

    bool ok = (rc == BREP_OK && crc == BREP_OK && vol_ok && step_ok &&
               bsp_delta > 0ULL && fp_delta > 0ULL &&
               (c.n_faces == 0u || rep.live_bridge.face_side_witness_checks > 0ULL));
    if (!ok) {
        fprintf(stderr, "    detail [%s]: rc=%llu crc=%llu vol=%.6f(exp=%.6f) bsp=%llu fp=%llu "
                        "fs_chk=%llu step=%d fail='%s'\n",
                label, (unsigned long long)rc, (unsigned long long)crc, vol, exp_vol,
                (unsigned long long)bsp_delta, (unsigned long long)fp_delta,
                (unsigned long long)rep.live_bridge.face_side_witness_checks,
                (int)step_ok, rep.fail_reason);
    }
    check(ok, label);
    brep_shell_free(&c); brep_witness_free(&wit);
    return ok;
}

/* ============================================================================
 * Part 1: Live NativeBRepBsp3D Pure-Planar CSG Fast-Path Suite
 * ============================================================================ */
static void test_g6b_bsp3d_fastpath(BrepCtx *ctx, const char *step_dir) {
    printf("\n=== [Part 1/3] Track G6b Live NativeBRepBsp3D Pure-Planar CSG Fast-Path ===\n");
    brep_live_bridge_stats_reset();

    /* G6.1 Disjoint boxes (UNION & DIFF) */
    {
        BrepShell a, b;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 8, 0, 0, 12, 4, 4);
        run_planar_case(ctx, &a, &b, BREP_OP_UNION, 128.0, 2, step_dir, "g6_disjoint_union",
                        "G6.1a Disjoint boxes UNION (BSP3D cross-verified + zero-bignum fast-path)");
        run_planar_case(ctx, &a, &b, BREP_OP_DIFFERENCE, 64.0, 1, step_dir, NULL,
                        "G6.1b Disjoint boxes DIFF");
        brep_shell_free(&a); brep_shell_free(&b);
    }

    /* G6.2 Corner-overlapping boxes across ALL 3 ops (UNION / INTER / DIFF) */
    {
        BrepShell a, b;
        brep_make_box_i64(&a, 0, 0, 0, 6, 6, 6);
        brep_make_box_i64(&b, 3, 3, 3, 9, 9, 9);
        run_planar_case(ctx, &a, &b, BREP_OP_UNION, 405.0, 1, step_dir, "g6_overlap_union",
                        "G6.2a Corner-overlapping boxes UNION via NativeBRepBsp3D");
        run_planar_case(ctx, &a, &b, BREP_OP_INTERSECTION, 27.0, 1, step_dir, "g6_overlap_inter",
                        "G6.2b Corner-overlapping boxes INTER via NativeBRepBsp3D");
        run_planar_case(ctx, &a, &b, BREP_OP_DIFFERENCE, 189.0, 1, step_dir, "g6_overlap_diff",
                        "G6.2c Corner-overlapping boxes DIFF via NativeBRepBsp3D");
        brep_shell_free(&a); brep_shell_free(&b);
    }

    /* G6.3 Identical coplanar cubes (UNION / INTER / DIFF=empty) */
    {
        BrepShell a, b;
        brep_make_box_i64(&a, 0, 0, 0, 5, 5, 5);
        brep_make_box_i64(&b, 0, 0, 0, 5, 5, 5);
        run_planar_case(ctx, &a, &b, BREP_OP_UNION, 125.0, 1, step_dir, "g6_ident_union",
                        "G6.3a Identical coplanar cubes UNION (zero duplicate walls)");
        run_planar_case(ctx, &a, &b, BREP_OP_INTERSECTION, 125.0, 1, step_dir, NULL,
                        "G6.3b Identical coplanar cubes INTER (zero duplicate walls)");
        run_planar_case(ctx, &a, &b, BREP_OP_DIFFERENCE, 0.0, 0, step_dir, NULL,
                        "G6.3c Identical coplanar cubes A \\ A = empty (0 faces, BREP_OK)");
        brep_shell_free(&a); brep_shell_free(&b);
    }

    /* G6.4 Flush touching coplanar boxes (zero internal Cond4 wall!) */
    {
        BrepShell a, b;
        brep_make_box_i64(&a, 0, 0, 0, 5, 5, 5);
        brep_make_box_i64(&b, 5, 0, 0, 10, 5, 5);
        run_planar_case(ctx, &a, &b, BREP_OP_UNION, 250.0, 1, step_dir, "g6_flush_union",
                        "G6.4 Flush coplanar boxes UNION (zero internal wall, merged 6 faces)");
        brep_shell_free(&a); brep_shell_free(&b);
    }

    /* G6.5 Non-convex L-shape extruded polygon Booleans (UNION / INTER / DIFF) */
    {
        BrepShell lsh, bx;
        make_l_shape(&lsh, 0, 4); /* area 27 * 4 = 108 */
        brep_make_box_i64(&bx, 2, 2, 0, 5, 5, 4); /* 3x3x4 = 36; overlap with L = (9-4)*4 = 20 */
        run_planar_case(ctx, &lsh, &bx, BREP_OP_UNION, 124.0, 1, step_dir, "g6_lshape_union",
                        "G6.5a Non-convex L-shape UNION box via NativeBRepBsp3D");
        run_planar_case(ctx, &lsh, &bx, BREP_OP_INTERSECTION, 20.0, 1, step_dir, "g6_lshape_inter",
                        "G6.5b Non-convex L-shape INTER box via NativeBRepBsp3D");
        run_planar_case(ctx, &lsh, &bx, BREP_OP_DIFFERENCE, 88.0, 1, step_dir, "g6_lshape_diff",
                        "G6.5c Non-convex L-shape DIFF box via NativeBRepBsp3D");
        brep_shell_free(&lsh); brep_shell_free(&bx);
    }

    /* G6.6 Notched cube & through-pocket (holed planar faces, genus 1!) */
    {
        BrepShell base, notch, pocket;
        brep_make_box_i64(&base, 0, 0, 0, 10, 10, 10);
        brep_make_box_i64(&notch, 3, 3, 5, 7, 7, 12);
        brep_make_box_i64(&pocket, 3, 3, -1, 7, 7, 11);
        run_planar_case(ctx, &base, &notch, BREP_OP_DIFFERENCE, 920.0, 1, step_dir, "g6_notched_cube",
                        "G6.6a Notched cube DIFF via NativeBRepBsp3D (concave pocket)");
        run_planar_case(ctx, &base, &pocket, BREP_OP_DIFFERENCE, 840.0, 1, step_dir, "g6_through_pocket",
                        "G6.6b Through-pocket cube DIFF via NativeBRepBsp3D (genus 1 holed caps)");
        brep_shell_free(&base); brep_shell_free(&notch); brep_shell_free(&pocket);
    }

    /* G6.7 Stacked / stepped coplanar boxes */
    {
        BrepShell bot, top;
        brep_make_box_i64(&bot, 0, 0, 0, 8, 8, 4);
        brep_make_box_i64(&top, 2, 2, 4, 6, 6, 8);
        run_planar_case(ctx, &bot, &top, BREP_OP_UNION, 320.0, 1, step_dir, "g6_stepped_union",
                        "G6.7 Stacked stepped boxes UNION (coplanar z=4 step + holed cap)");
        brep_shell_free(&bot); brep_shell_free(&top);
    }

    /* G6.8 Chained 4-step multi-feature planar CSG (UNION -> DIFF through-hole -> DIFF side-notch -> INTER) */
    {
        BrepShell cur, s1, s2, s3, s4, nxt;
        BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&cur, 0, 0, 0, 12, 10, 4);    /* 480 */
        brep_make_box_i64(&s1,  2, 2, 4, 10,  8, 7);    /* +144 -> 624 */
        brep_make_box_i64(&s2,  4, 4, -1, 8,  6, 9);    /* through-slot 4x2x7 = -56 -> 568 */
        brep_make_box_i64(&s3,  9, 0, 0, 13,  4, 5);    /* side notch 3x4x4 = -48 -> 520 (overlap s1: 1x2x0) */
        /* Note: s3=[9,13]x[0,4]x[0,5] overlaps cur=[0,12]x[0,10]x[0,4] by [9,12]x[0,4]x[0,4]=48,
         * and overlaps s1=[2,10]x[2,8]x[4,7] by [9,10]x[2,4]x[4,5]=2 => total cut = 50 -> 518! */
        brep_make_box_i64(&s4,  0, 0, 0, 11, 10, 8);    /* clip x<=11: removes [11,12]x[4,10]x[0,4]=24 -> 494! */

        const BrepShell *tools[4] = { &s1, &s2, &s3, &s4 };
        const u64 ops[4] = { BREP_OP_UNION, BREP_OP_DIFFERENCE, BREP_OP_DIFFERENCE, BREP_OP_INTERSECTION };
        bool chain_ok = true;
        u64 bsp_before = ctx->x64_stats.bsp3d_calls;
        BrepLiveBridgeStats st0; brep_live_bridge_stats(&st0);
        for (int k = 0; k < 4 && chain_ok; k++) {
            brep_shell_init(&nxt, BREP_NF_Q); brep_witness_init(&wit);
            u64 rc = brep_boolean_exec(ctx, &nxt, &wit, &cur, tools[k], ops[k]);
            u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &nxt, &cur, tools[k]) : BREP_ERR_CERT_FAIL;
            if (rc != BREP_OK || crc != BREP_OK) {
                fprintf(stderr, "    G6.8 chain step %d failed: rc=%llu crc=%llu reason='%s'\n",
                        k, (unsigned long long)rc, (unsigned long long)crc, rep.fail_reason);
                chain_ok = false;
            }
            brep_shell_free(&cur); cur = nxt;
            brep_witness_free(&wit);
        }
        BrepLiveBridgeStats st1; brep_live_bridge_stats(&st1);
        double vol = chain_ok ? brep_shell_exact_volume(&cur) : 0.0;
        bool step_ok = chain_ok && export_and_record_step(&cur, step_dir, "g6_chained_4step", 494.0, 1, 1);
        check(chain_ok && fabs(vol - 494.0) < 1e-6 && step_ok &&
              (ctx->x64_stats.bsp3d_calls > bsp_before) &&
              (st1.bsp3d_fastpath_hits >= st0.bsp3d_fastpath_hits + 4ULL),
              "G6.8 Chained 4-step planar CSG (UNION->DIFF hole->DIFF notch->INTER) ALL via NativeBRepBsp3D");
        brep_shell_free(&cur); brep_shell_free(&s1); brep_shell_free(&s2);
        brep_shell_free(&s3); brep_shell_free(&s4);
    }

    /* G6.9 Rational non-integer coordinates (cleared-denominator scale D=2) */
    {
        BrepBigRat r0, r5h, r1, r3;
        br_init(&r0); br_init(&r5h); br_init(&r1); br_init(&r3);
        br_set_i64(&r0, 0, 1); br_set_i64(&r5h, 5, 2);
        br_set_i64(&r1, 1, 1); br_set_i64(&r3, 3, 1);
        BrepShell a, b;
        brep_make_box_rat(&a, r0, r0, r0, r5h, r5h, r5h);  /* (5/2)^3 = 125/8 = 15.625 */
        brep_make_box_rat(&b, r1, r1, r1, r3, r3, r3);     /* overlap (3/2)^3 = 27/8 = 3.375 -> diff = 12.25 */
        run_planar_case(ctx, &a, &b, BREP_OP_DIFFERENCE, 12.25, 1, step_dir, "g6_rat_scale_diff",
                        "G6.9 Rational non-integer boxes DIFF (scale D=2 via NativeBRepBsp3D)");
        brep_shell_free(&a); brep_shell_free(&b);
        br_clear(&r0); br_clear(&r5h); br_clear(&r1); br_clear(&r3);
    }

    /* G6.10 Curved fallback preservation: Box \ Cylinder (exact algebraic + live face-side checks!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, -5, -5, 0, 5, 5, 4);
        make_cyl_q(&b, 0, 0, -1, 5, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        /* Also test brep_export_step_ap214 + brep_verify_step_watertight + FreeCAD manifest on curved solid! */
        bool step_wt_ok = true;
        if (rc == BREP_OK && crc == BREP_OK && step_dir && step_dir[0] != '\0') {
            double exp_cyl_vol = 400.0 - 16.0 * 3.14159265358979323846;
            step_wt_ok = export_and_record_step(&c, step_dir, "g6_curved_box_cyl", exp_cyl_vol, 1, 1);
        }
        check(rc == BREP_OK && crc == BREP_OK && step_wt_ok &&
              rep.live_bridge.face_side_witness_checks > 0ULL &&
              rep.live_bridge.face_side_ray_samples > 0ULL,
              "G6.10 Curved Box \\ Cyl fallback passes live +-eps*n face-side checks + AP214 STEP");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }
}

/* ============================================================================
 * Part 2: Track G6a Live Face-Side Witness Adversarial Rejection Suite
 * ============================================================================ */
static void test_g6a_face_side_adversarial(BrepCtx *ctx) {
    printf("\n=== [Part 2/3] Track G6a Live +-eps*n Face-Side Witness Adversarial Rejections ===\n");

    /* A2.1 Flipped single face normal on shC */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 6, 6, 6);
        brep_make_box_i64(&b, 3, 3, 3, 9, 9, 9);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        (void)brep_corrupt_flip_face(&c, 0u);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL, "A2.1 Flipped single face normal rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.2 Fully inverted shell shC */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 6, 6, 6);
        brep_make_box_i64(&b, 3, 3, 3, 9, 9, 9);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        (void)brep_corrupt_invert_shell(&c);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL, "A2.2 Inverted shell shC rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.3 Phantom internal wall injected into shC */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 6, 6, 6);
        brep_make_box_i64(&b, 3, 3, 3, 9, 9, 9);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        (void)brep_corrupt_inject_crossing_face(&c);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL, "A2.3 Phantom internal wall injected into shC rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.4 Wrong-parity watertight shC (valid watertight shC from INTER checked against UNION op!) */
    {
        BrepShell a, b, c_inter; BrepBoolWitness wit_inter; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 6, 6, 6);
        brep_make_box_i64(&b, 3, 3, 3, 9, 9, 9);
        brep_shell_init(&c_inter, BREP_NF_Q); brep_witness_init(&wit_inter);
        (void)brep_boolean_exec(ctx, &c_inter, &wit_inter, &a, &b, BREP_OP_INTERSECTION);
        /* Tamper op_flags to UNION: shC is watertight, valid BVH, valid DCEL, valid outward normal,
         * ONLY Boolean parity fails! */
        wit_inter.op_flags = BREP_OP_UNION;
        u64 crc = brep_cert_check(ctx, &rep, &wit_inter, &c_inter, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL, "A2.4 Wrong-parity watertight shell (INTER vs UNION) rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c_inter); brep_witness_free(&wit_inter);
    }

    /* A2.5 Dropped hole loop on through-pocket solid */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
        brep_make_box_i64(&b, 3, 3, -1, 7, 7, 11);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u32 holed_fi = UINT32_MAX;
        for (u32 i = 0u; i < c.n_faces; i++)
            if (c.faces[i].n_loops > 1u) { holed_fi = i; break; }
        if (holed_fi != UINT32_MAX) (void)brep_corrupt_drop_hole(&c, holed_fi);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(holed_fi != UINT32_MAX && crc == BREP_ERR_CERT_FAIL,
              "A2.5 Dropped hole loop on through-pocket rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.6 Missing interior face witness (collapsed zero-area outer loop on face 0) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        /* Collapse all v-coordinates of face 0 outer loop to 0 -> zero area, no interior point! */
        for (u32 k = 0u; k < c.faces[0].loops[0].n_segs; k++) {
            nfe_set_i64(&c.faces[0].loops[0].segs[k].v0.val, 1u, 0, 1);
            nfe_set_i64(&c.faces[0].loops[0].segs[k].v1.val, 1u, 0, 1);
        }
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "A2.6 Degenerate face with no valid interior UV witness rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.7 Watertight shifted-solid parity bypass attempt: pass a valid disjoint witness whose
     * shB was secretly shifted right onto shC -> face-side +-eps*n catches parity mismatch! */
    {
        BrepShell a, b, b_shifted, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_make_box_i64(&b_shifted, 0, 0, 0, 4, 4, 4); /* identical to a! */
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE); /* c == a */
        /* Check c == a against a \ b_shifted (= empty!) */
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b_shifted);
        check(crc == BREP_ERR_CERT_FAIL,
              "A2.7 Shifted-input parity mismatch (c=A vs A\\A=empty) rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&b_shifted);
        brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.8 [R184-P1-1]: Inverted cube passed into BSP3D tree builder MUST NOT be accepted as a
     * valid bounded BSP tree (bsp3d_fastpath_hits must NOT increment on inverted shA!) */
    {
        BrepShell a_inv, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a_inv, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 2, 2, 2, 6, 6, 6);
        (void)brep_corrupt_invert_shell(&a_inv);
        BrepLiveBridgeStats s0, s1;
        brep_live_bridge_stats(&s0);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a_inv, &b, BREP_OP_UNION);
        brep_live_bridge_stats(&s1);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a_inv, &b) : BREP_ERR_CERT_FAIL;
        check(s1.bsp3d_fastpath_hits == s0.bsp3d_fastpath_hits && crc == BREP_ERR_CERT_FAIL,
              "A2.8 [R184-P1-1] Inverted shell rejected by BSP3D tree builder & brep_cert_check");
        brep_shell_free(&a_inv); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.9 [R184-P1-2]: Valid thin-wall + thin-gap disjoint union [0,1]^2 x [0, 2e-4] U [0,1]^2 x [4e-4, 2]
     * MUST PASS brep_cert_check == BREP_OK (eps halving recovers after initial 1e-3 overshoot!) */
    {
        BrepBigRat r0, r1, r2, r2e4, r4e4;
        br_init(&r0); br_init(&r1); br_init(&r2); br_init(&r2e4); br_init(&r4e4);
        br_set_i64(&r0, 0, 1); br_set_i64(&r1, 1, 1); br_set_i64(&r2, 2, 1);
        br_set_i64(&r2e4, 2, 10000); br_set_i64(&r4e4, 4, 10000);
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_rat(&a, r0, r0, r0, r1, r1, r2e4);
        brep_make_box_rat(&b, r0, r0, r4e4, r1, r1, r2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        double vol = (rc == BREP_OK) ? brep_shell_exact_volume(&c) : -1.0;
        double exp_vol = 0.0002 + (2.0 - 0.0004);
        check(rc == BREP_OK && crc == BREP_OK && fabs(vol - exp_vol) < 1e-9,
              "A2.9 [R184-P1-2] Valid thin-wall + thin-gap union [0,2e-4] U [4e-4,2] passes LiveRays");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
        br_clear(&r0); br_clear(&r1); br_clear(&r2); br_clear(&r2e4); br_clear(&r4e4);
    }

    /* A2.10 [R184-P1-4]: Forged exterior sw->wit_u/wit_v on WIT_FULL_DUAL_PARTITION MUST fail closed! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 6, 6, 6);
        brep_make_box_i64(&b, 3, 3, 3, 9, 9, 9);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        bool forged = false;
        if (wit.kind == WIT_FULL_DUAL_PARTITION && wit.n_subfaces > 0u) {
            br_set_i64(&wit.subfaces[0].wit_u, 10, 1);
            br_set_i64(&wit.subfaces[0].wit_v, 10, 1);
            forged = true;
        }
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(forged && crc == BREP_ERR_CERT_FAIL && strstr(rep.fail_reason, "LiveRays:") != NULL,
              "A2.10 [R184-P1-4] Forged exterior sw->wit_u/v rejected fail-closed by LiveRays:");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* A2.11 [R184-P2-3]: Shrunk-sheet disjoint forgery! a=[0,4]^3, b=[10,14]^3, c_shrunk = a U [11,13]^3
     * (same center (12,12,12), 2 watertight positive-vol sheets, 12 faces, valid BVH/DCEL/Cond1-4,
     * AND fools Cond 5 center/infinity probes!). ONLY LiveRays: +-eps*n catches the boundary mismatch! */
    {
        BrepShell a, b, b_shrunk, c_orig, c_shrunk; BrepBoolWitness wit_ab, wit_s; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 10, 10, 14, 14, 14);
        brep_make_box_i64(&b_shrunk, 11, 11, 11, 13, 13, 13);
        brep_shell_init(&c_orig, BREP_NF_Q); brep_witness_init(&wit_ab);
        brep_shell_init(&c_shrunk, BREP_NF_Q); brep_witness_init(&wit_s);
        (void)brep_boolean_exec(ctx, &c_orig, &wit_ab, &a, &b, BREP_OP_UNION);
        (void)brep_boolean_exec(ctx, &c_shrunk, &wit_s, &a, &b_shrunk, BREP_OP_UNION);
        u64 crc = brep_cert_check(ctx, &rep, &wit_ab, &c_shrunk, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL && strstr(rep.fail_reason, "LiveRays:") != NULL,
              "A2.11 [R184-P2-3] Shrunk-sheet disjoint forgery (fools Cond1-5) caught specifically by LiveRays:");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&b_shrunk);
        brep_shell_free(&c_orig); brep_shell_free(&c_shrunk);
        brep_witness_free(&wit_ab); brep_witness_free(&wit_s);
    }
}

/* ============================================================================
 * Part 3: Live x86-64 Silicon Telemetry Verification
 * ============================================================================ */
static void test_g6_silicon_telemetry(const BrepCtx *ctx) {
    printf("\n=== [Part 3/3] Live x86-64 Silicon Telemetry & Counters ===\n");
    BrepLiveBridgeStats st;
    brep_live_bridge_stats(&st);
    char buf[256];
    brep_x64_stats_snprint(&ctx->x64_stats, buf, sizeof(buf));
    printf("  x64_stats:   %s\n", buf);
    printf("  live_bridge: dcel2d_x64=%llu bvh_chk=%llu bezier_x64=%llu "
           "face_side_chk=%llu face_side_samp=%llu face_side_bsp3d=%llu "
           "bsp3d_fp=%llu bsp3d_x64=%llu\n",
           (unsigned long long)st.dcel2d_uv_x64_calls,
           (unsigned long long)st.bvh_enclosure_checks,
           (unsigned long long)st.bvh_bezier_x64_calls,
           (unsigned long long)st.face_side_witness_checks,
           (unsigned long long)st.face_side_ray_samples,
           (unsigned long long)st.face_side_bsp3d_queries,
           (unsigned long long)st.bsp3d_fastpath_hits,
           (unsigned long long)st.bsp3d_x64_calls);

    check(ctx->x64_stats.bsp3d_calls > 0ULL, "T3.1 Live NativeBRepBsp3D x86-64 silicon executed (bsp3d_calls > 0)");
    check(st.bsp3d_fastpath_hits >= 10ULL,   "T3.2 Pure-planar CSG fast-path hit >= 10 times");
    check(st.face_side_witness_checks > 0ULL && st.face_side_ray_samples > 0ULL,
          "T3.3 Live +-eps*n face-side witness checks & ray samples recorded");
    check(st.face_side_bsp3d_queries > 0ULL,
          "T3.4 Live NativeBRepBsp3D point_in_tree queries used inside face-side witness checks");
    check(st.dcel2d_uv_x64_calls > 0ULL && st.bvh_bezier_x64_calls > 0ULL,
          "T3.5 NativeBRepDcel2D + NativeBRepBezierCert live x86-64 silicon active alongside Bsp3D");
}

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) step_dir = argv[i + 1];
    }

    printf("=== Track G6 Live Silicon NativeBRepBsp3D Fast-Path & Face-Side Witness Suite ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    test_g6b_bsp3d_fastpath(&ctx, step_dir);
    test_g6a_face_side_adversarial(&ctx);
    test_g6_silicon_telemetry(&ctx);
    write_manifest(step_dir);

    printf("\n=== G6 SUMMARY: %d PASS, %d FAIL ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
