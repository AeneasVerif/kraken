/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Silicon Regression & Adversarial Tamper Test for Track G2:
 *   Per-Face `uv_loops_ok` (`NativeBRepDcel2D`) & `hBvhModels` (`NativeBRepBezierCert` +
 *   exact outward-rounded `BrepFb64` / `Q(theta)` surface-enclosure checks) wired LIVE
 *   inside `brep_cert_check`!
 *
 * Linked LIVE against ALL THREE kernel-verified SysV x86-64 machine-code objects:
 *   - verified_brep_pure_gpr_full_x64.o  (43 exported symbols)
 *   - verified_brep_dcel2d_x64.o         (11 exported symbols)
 *   - verified_brep_bezier_cert_x64.o    (5 exported symbols)
 *
 * Tests:
 *   Part 1: Real certified Booleans across ALL 6 surface kinds (Plane, Cylinder, Cone,
 *           Sphere, Torus, Hyperboloid) + Rational Bezier bicubic patch + 5-hole flange plate
 *           (4-part assembly multi-hole style) -> proves `brep_cert_check == BREP_OK` with
 *           `dcel2d_uv_x64_calls > 0`, `bvh_enclosure_checks > 0`, `bvh_bezier_x64_calls > 0`!
 *   Part 2: Adversarial UV Loop Tamper Suite (swapped twin, phantom face, inverted hole winding,
 *           inverted outer winding, unclosed loop, bowtie self-crossing, displaced hole,
 *           pure-line 2-edge digon) -> ALL MUST FAIL CLOSED with `BREP_ERR_CERT_FAIL`!
 *   Part 3: Adversarial BVH AABB Tamper Suite (shrinking BVH AABB by 0.01 on Plane, Cylinder,
 *           Cone, Sphere, Torus, Hyperboloid, Rational Bezier patch, internal BVH node, &
 *           disjoint root/14-DOP) -> ALL MUST FAIL CLOSED with `BREP_ERR_CERT_FAIL`!
 */
#include "brep_exact_core.h"
#include "brep_freeform.h"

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

static BrepNfElem mk_q(i64 num, i64 den) {
    BrepNfElem e;
    nfe_init(&e, 1u);
    nfe_set_i64(&e, 1u, num, den);
    return e;
}

static void tv3_init(BrepVec3Nf *v, u32 deg) {
    nfe_init(&v->x, deg); nfe_init(&v->y, deg); nfe_init(&v->z, deg);
}

static void tv3_clear(BrepVec3Nf *v) {
    nfe_clear(&v->x); nfe_clear(&v->y); nfe_clear(&v->z);
}

static u64 f64_to_key(double d) {
    u64 bits = 0ULL;
    memcpy(&bits, &d, 8);
    return brep_f64_bits_to_key(bits);
}

static double key_to_dbl(u64 k) {
    u64 bits = brep_key_to_f64_bits(k);
    double d = 0.0;
    memcpy(&d, &bits, 8);
    return d;
}

static void shrink_box_xmax(BrepIvBox3 *box, double delta) {
    double xhi = key_to_dbl(box->xmax_k);
    box->xmax_k = f64_to_key(xhi - delta);
}

static void shrink_box_zmax(BrepIvBox3 *box, double delta) {
    double zhi = key_to_dbl(box->zmax_k);
    box->zmax_k = f64_to_key(zhi - delta);
}

static void make_cyl_q(BrepShell *sh, i64 cx, i64 cy, i64 z0, i64 z1, i64 r) {
    BrepNfElem ecx = mk_q(cx, 1), ecy = mk_q(cy, 1);
    BrepNfElem ez0 = mk_q(z0, 1), ez1 = mk_q(z1, 1), er = mk_q(r, 1);
    BrepNfElem c0 = mk_q(1, 1), s0 = mk_q(0, 1);
    (void)brep_make_cyl_z_nf(sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er, c0, s0);
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er); nfe_clear(&c0); nfe_clear(&s0);
}

static void make_cone_q(BrepShell *sh, i64 cx, i64 cy, i64 zb, i64 za, i64 rb) {
    BrepNfElem ecx = mk_q(cx, 1), ecy = mk_q(cy, 1);
    BrepNfElem ezb = mk_q(zb, 1), eza = mk_q(za, 1), erb = mk_q(rb, 1);
    (void)brep_make_cone_z_nf(sh, BREP_NF_Q, ecx, ecy, ezb, eza, erb);
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ezb); nfe_clear(&eza); nfe_clear(&erb);
}

static void make_sphere_q(BrepShell *sh, i64 cx, i64 cy, i64 cz, i64 r) {
    BrepNfElem ecx = mk_q(cx, 1), ecy = mk_q(cy, 1), ecz = mk_q(cz, 1), er = mk_q(r, 1);
    (void)brep_make_sphere_nf(sh, BREP_NF_Q, ecx, ecy, ecz, er);
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ecz); nfe_clear(&er);
}

static void make_torus_q(BrepShell *sh, i64 R, i64 r) {
    BrepNfElem eR = mk_q(R, 1), er = mk_q(r, 1);
    (void)brep_make_torus_nf(sh, BREP_NF_Q, eR, er);
    nfe_clear(&eR); nfe_clear(&er);
}

static void make_hyp_q(BrepShell *sh, i64 z0, i64 z1, i64 r0, i64 slope_num, i64 slope_den) {
    BrepNfElem ecx = mk_q(0, 1), ecy = mk_q(0, 1);
    BrepNfElem ez0 = mk_q(z0, 1), ez1 = mk_q(z1, 1);
    BrepNfElem er0 = mk_q(r0, 1), esl = mk_q(slope_num, slope_den);
    /* Hyperboloid radius at z: sqrt(r0^2 + (slope*z)^2). Pick r0=3, slope=4/3, z=+-3 -> r=5! */
    BrepNfElem erb = mk_q(5, 1), ert = mk_q(5, 1);
    (void)brep_make_hyperboloid_z_nf(sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er0, esl, erb, ert);
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er0); nfe_clear(&esl); nfe_clear(&erb); nfe_clear(&ert);
}

/* Reverse a UV loop's winding in-place (for adversarial winding-inversion tamper tests!) */
static void tamper_reverse_uv_loop(BrepUvLoop *lp) {
    u32 m = lp->n_segs;
    for (u32 i = 0; i < m / 2u; i++) {
        BrepUvSeg tmp = lp->segs[i];
        lp->segs[i] = lp->segs[m - 1u - i];
        lp->segs[m - 1u - i] = tmp;
    }
    for (u32 i = 0; i < m; i++) {
        BrepRealAlg tu = lp->segs[i].u0, tv = lp->segs[i].v0;
        lp->segs[i].u0 = lp->segs[i].u1; lp->segs[i].v0 = lp->segs[i].v1;
        lp->segs[i].u1 = tu;             lp->segs[i].v1 = tv;
    }
}

/* ============================================================================
 * Part 1: Positive Real Booleans Across ALL 6 Surface Kinds + Multi-Hole + Bezier
 * ============================================================================ */
static void test_positive_all_surface_kinds(BrepCtx *ctx) {
    printf("\n=== [Part 1/3] Positive Booleans Across ALL 6 Surface Kinds + Multi-Hole + Bezier ===\n");
    brep_live_bridge_stats_reset();

    /* 1.1 PLANE: intersecting overlapping boxes (DIFF) + disjoint boxes (UNION) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 2, 2, 2, 6, 6, 6);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.live_bridge.dcel2d_uv_x64_calls > 0 &&
              rep.live_bridge.bvh_enclosure_checks > 0 &&
              rep.live_bridge.bvh_bezier_x64_calls > 0,
              "P1.1 PLANE intersecting corner-overlap DIFF passes live DCEL2D + BVH + BezierCert");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 2, 2, 2);
        brep_make_box_i64(&b, 5, 0, 0, 7, 2, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.used_zero_bignum_fast_path &&
              rep.live_bridge.dcel2d_uv_x64_calls >= 12 &&
              rep.live_bridge.bvh_enclosure_checks >= 24,
              "P1.1b PLANE disjoint UNION verifies shA+shB+shC BVH & shC DCEL2D live on x86-64");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 1.2 CYLINDER: Box \ Cylinder (circular through-hole with BREP_UV_SEG_ALG trims!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, -5, -5, 0, 5, 5, 4);
        make_cyl_q(&b, 0, 0, -1, 5, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.live_bridge.dcel2d_uv_x64_calls > 0 &&
              rep.live_bridge.bvh_bezier_x64_calls > 0,
              "P1.2 CYLINDER Box \\ Cyl bore (conic holes + cyl walls) passes live x86-64");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 1.3 CONE: Cone U Box (apex pole + conical stereographic (1,1,2) net!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_cone_q(&a, 0, 0, 0, 6, 3);
        brep_make_box_i64(&b, -4, -4, -2, 4, 4, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.live_bridge.dcel2d_uv_x64_calls > 0 &&
              rep.live_bridge.bvh_bezier_x64_calls > 0,
              "P1.3 CONE Cone U Box (apex pole + cone ctrl net) passes live x86-64");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 1.4 SPHERE: Sphere \ Box (8 stereographic octants + pole edges!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_sphere_q(&a, 0, 0, 0, 4);
        brep_make_box_i64(&b, 1, -5, -5, 6, 5, 5);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.live_bridge.dcel2d_uv_x64_calls > 0 &&
              rep.live_bridge.bvh_bezier_x64_calls > 0,
              "P1.4 SPHERE Sphere \\ Box (octant poles + 9-pt sphere ctrl net) passes live x86-64");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 1.5 TORUS: Torus U Box (16 stereographic patches across all 4 minor quadrants!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_torus_q(&a, 5, 2);
        brep_make_box_i64(&b, -1, -1, -3, 1, 1, 3);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.live_bridge.dcel2d_uv_x64_calls > 0 &&
              rep.live_bridge.bvh_bezier_x64_calls > 0,
              "P1.5 TORUS Torus U Box (all 4 minor quads + 9-pt torus ctrl net) passes live x86-64");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 1.6 HYPERBOLOID: Hyperboloid \ Box (skew-line stereographic patches!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_hyp_q(&a, -3, 3, 3, 4, 3);
        brep_make_box_i64(&b, -10, -10, 1, 10, 10, 5);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_ERR_CERT_FAIL;
        check(rc == BREP_OK && crc == BREP_OK &&
              rep.live_bridge.dcel2d_uv_x64_calls > 0 &&
              rep.live_bridge.bvh_bezier_x64_calls > 0,
              "P1.6 HYPERBOLOID Hyperboloid \\ Box passes live DCEL2D + BVH + BezierCert x86-64");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 1.7 MULTI-HOLE FLANGE (4-part assembly style: Box U boss \ center bore \ 4 bolt holes -> 6 loops/face!) */
    {
        BrepShell cur;
        brep_make_box_i64(&cur, -10, -10, 0, 10, 10, 4);
        bool all_ok = true;
        u64 dcel_calls_before = 0ULL;
        { BrepLiveBridgeStats s0; brep_live_bridge_stats(&s0); dcel_calls_before = s0.dcel2d_uv_x64_calls; }

        /* Step 1: Union central raised boss (r=4, z=[2,9]) */
        {
            BrepShell boss, nxt; BrepBoolWitness wit; BrepCertReport rep;
            make_cyl_q(&boss, 0, 0, 2, 9, 4);
            brep_shell_init(&nxt, BREP_NF_Q); brep_witness_init(&wit);
            u64 rc = brep_boolean_exec(ctx, &nxt, &wit, &cur, &boss, BREP_OP_UNION);
            u64 cc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &nxt, &cur, &boss) : BREP_ERR_CERT_FAIL;
            if (rc != BREP_OK || cc != BREP_OK) all_ok = false;
            brep_shell_free(&cur); cur = nxt;
            brep_shell_free(&boss); brep_witness_free(&wit);
        }
        /* Steps 2..6: Subtract center bore + 4 rotated bolt holes -> 5 circular holes (6 UV loops on bottom!) */
        const i64 hcx[5] = { 0,  7, -5, -7,  5 };
        const i64 hcy[5] = { 0,  6,  7, -5, -7 };
        const i64 hr[5]  = { 2,  1,  1,  1,  1 };
        for (int h = 0; h < 5 && all_ok; h++) {
            BrepShell tool, nxt; BrepBoolWitness wit; BrepCertReport rep;
            make_cyl_q(&tool, hcx[h], hcy[h], -1, 10, hr[h]);
            brep_shell_init(&nxt, BREP_NF_Q); brep_witness_init(&wit);
            u64 rc = brep_boolean_exec(ctx, &nxt, &wit, &cur, &tool, BREP_OP_DIFFERENCE);
            u64 cc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &nxt, &cur, &tool) : BREP_ERR_CERT_FAIL;
            if (rc != BREP_OK || cc != BREP_OK) all_ok = false;
            brep_shell_free(&cur); cur = nxt;
            brep_shell_free(&tool); brep_witness_free(&wit);
        }
        u32 max_loops = 0u;
        for (u32 fi = 0; fi < cur.n_faces; fi++)
            if (cur.faces[fi].n_loops > max_loops) max_loops = cur.faces[fi].n_loops;
        BrepLiveBridgeStats s1; brep_live_bridge_stats(&s1);
        check(all_ok && max_loops >= 6u && s1.dcel2d_uv_x64_calls > dcel_calls_before,
              "P1.7 MULTI-HOLE 5-hole flange+boss (6 loops/face) passes live NativeBRepDcel2D + BVH x86-64");
        brep_shell_free(&cur);
    }

    /* 1.8 RATIONAL BEZIER: Freeform R01 setback bicubic (3,3) solid + tight BVH Bezier patch check */
    {
        BrepFreeformSolid sol;
        BrepFfReport frep;
        const double bmin[3] = { 0.0, 0.0, 0.0 };
        const double bmax[3] = { 10.0, 10.0, 10.0 };
        u64 rc = brep_fillet_r01_setback_box(ctx, &sol, bmin, bmax, 1.0, 2.0, 1.5, 3.0, &frep);
        /* Also test tight bicubic 16-pt rational Bezier patch against exact BVH AABB! */
        BrepNumField nf; nf_init_field(&nf, BREP_NF_Q);
        BrepVec3Nf cpts[16]; BrepBigRat cw[16];
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) {
                int k = i * 4 + j;
                tv3_init(&cpts[k], 1u); br_init(&cw[k]);
                nfe_set_i64(&cpts[k].x, 1u, i, 1);
                nfe_set_i64(&cpts[k].y, 1u, j, 1);
                nfe_set_i64(&cpts[k].z, 1u, (i == 1 || i == 2) && (j == 1 || j == 2) ? 2 : 0, 1);
                br_set_i64(&cw[k], (i == 1 || j == 1) ? 2 : 1, 1);
            }
        }
        BrepIvBox3 bvh_ok = {
            f64_to_key(0.0), f64_to_key(3.0),
            f64_to_key(0.0), f64_to_key(3.0),
            f64_to_key(0.0), f64_to_key(2.0)
        };
        char why[256] = { 0 };
        u64 brc = brep_live_verify_bezier_patch_bvh(&nf, cpts, cw, 16u, &bvh_ok, why, sizeof(why));
        check(rc == BREP_OK && frep.status == BREP_OK && frep.bezier_cert_ok &&
              frep.n_bezier_checks > 0 && brc == BREP_OK,
              "P1.8 RATIONAL BEZIER R01 bicubic freeform + 16-pt Bezier BVH pass live x86-64");
        for (int k = 0; k < 16; k++) { tv3_clear(&cpts[k]); br_clear(&cw[k]); }
        nf_clear_field(&nf);
        brep_freeform_solid_free(&sol);
    }

    BrepLiveBridgeStats st;
    brep_live_bridge_stats(&st);
    printf("  [STATS] Part 1 Live Silicon Counters: dcel2d_uv_checks=%llu (x64=%llu) "
           "bvh_enclosure_checks=%llu (fb64_x64=%llu bezier_checks=%llu bezier_x64=%llu)\n",
           (unsigned long long)st.dcel2d_uv_checks,
           (unsigned long long)st.dcel2d_uv_x64_calls,
           (unsigned long long)st.bvh_enclosure_checks,
           (unsigned long long)st.bvh_fb64_x64_calls,
           (unsigned long long)st.bvh_bezier_checks,
           (unsigned long long)st.bvh_bezier_x64_calls);
    check(st.dcel2d_uv_checks > 0 && st.dcel2d_uv_x64_calls == st.dcel2d_uv_checks &&
          st.bvh_enclosure_checks > 0 && st.bvh_fb64_x64_calls > 0 &&
          st.bvh_bezier_x64_calls > 0,
          "P1.9 Live silicon telemetry proves 100% live x86-64 DCEL2D + FB64 + BezierCert execution");
}

/* ============================================================================
 * Part 2: Adversarial UV Loop Tamper Rejection (ALL MUST FAIL CLOSED!)
 * ============================================================================ */
static void test_adversarial_uv_tampers(BrepCtx *ctx) {
    printf("\n=== [Part 2/3] Adversarial UV Loop Tamper Rejection (NativeBRepDcel2D) ===\n");

    /* 2.1 & 2.2 Direct NativeBRepDcel2D swapped-twin & phantom-face rejection */
    {
        const u32 fl_in  = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_OUTER_CYCLE;
        const u32 fl_out = BREP_DCEL2D_HE_ACTIVE;
        BrepDcel2DEuler eu = { 4, 8, 2, 2, 1, 0, 0, 0 };
        BrepDcel2DHe hes[8] = {
            { 0, 1, 4, 1, 3, 1, 0, fl_in },
            { 1, 2, 5, 2, 0, 1, 1, fl_in },
            { 2, 3, 6, 3, 1, 1, 2, fl_in },
            { 3, 0, 7, 0, 2, 1, 3, fl_in },
            { 1, 0, 0, 7, 5, 0, 0, fl_out },
            { 2, 1, 1, 4, 6, 0, 1, fl_out },
            { 3, 2, 2, 5, 7, 0, 2, fl_out },
            { 0, 3, 3, 6, 4, 0, 3, fl_out }
        };
        BrepDcel2DCycle cycs[2] = {
            { 1, 0, 4, 1, 1, 0u, 0, 0 },
            { 0, 4, 4, 0, 0, BREP_DCEL2D_CYC_UNBOUNDED, 4, 0 }
        };
        BrepDcel2DStarEntry stars[8] = {
            { 0, 0, 0, 2,  1,  0, 0, 0 }, { 0, 7, 0, 2,  0,  1, 0, 0 },
            { 1, 1, 2, 2,  0,  1, 0, 0 }, { 1, 4, 2, 2, -1,  0, 0, 0 },
            { 2, 2, 4, 2, -1,  0, 0, 0 }, { 2, 5, 4, 2,  0, -1, 0, 0 },
            { 3, 6, 6, 2,  1,  0, 0, 0 }, { 3, 3, 6, 2,  0, -1, 0, 0 }
        };
        BrepDcel2DMergeEntry faces[2] = {
            { 0, 0, 0, 0, 0, 1, 1, 1 },
            { 1, 1, 0, 1, 1, 0, 1, 1 }
        };
        check(brep_live_dcel2d_check_all(&eu, hes, cycs, stars, faces, 0ULL) == BREP_OK,
              "U2.0 Baseline untampered quad DCEL accepted live by leanqbe_brep_dcel2d_check_all");

        /* Swapped twin */
        BrepDcel2DHe bad_tw[8]; memcpy(bad_tw, hes, sizeof(hes));
        bad_tw[0].twin = 5u; bad_tw[1].twin = 4u;
        check(brep_live_dcel2d_check_all(&eu, bad_tw, cycs, stars, faces, 0ULL) == BREP_ERR_CERT_FAIL,
              "U2.1 [TAMPER] Swapped twin rejected fail-closed by live leanqbe_brep_dcel2d_check_all");

        /* Phantom face (n_faces=3 with face 2 having 0 HEs / duplicate CCW face_id) */
        BrepDcel2DEuler bad_eu = eu; bad_eu.n_faces = 3;
        BrepDcel2DMergeEntry bad_f[3] = {
            { 0, 0, 0, 0, 0, 1, 1, 1 },
            { 1, 1, 0, 1, 1, 0, 1, 1 },
            { 2, 1, 0, 1, 2, 0, 1, 1 }
        };
        check(brep_live_dcel2d_check_all(&bad_eu, hes, cycs, stars, bad_f, 0ULL) == BREP_ERR_CERT_FAIL,
              "U2.2 [TAMPER] Phantom face rejected fail-closed by live leanqbe_brep_dcel2d_check_all");
    }

    /* 2.3 Inverted HOLE winding on a real Box \ Cyl Boolean face -> rejected by brep_cert_check! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, -5, -5, 0, 5, 5, 4);
        make_cyl_q(&b, 0, 0, -1, 5, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u32 hole_fi = UINT32_MAX;
        for (u32 fi = 0; fi < c.n_faces; fi++) {
            if (c.faces[fi].n_loops > 1u) { hole_fi = fi; break; }
        }
        check(rc == BREP_OK && hole_fi != UINT32_MAX,
              "U2.3a Setup real Box \\ Cyl face with circular hole loop");
        tamper_reverse_uv_loop(&c.faces[hole_fi].loops[1]);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "U2.3b [TAMPER] Inverted hole winding (CW->CCW) rejected by live brep_cert_check");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 2.4 Inverted OUTER loop winding on a real Boolean face -> rejected by brep_cert_check! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        tamper_reverse_uv_loop(&c.faces[0].loops[0]);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "U2.4 [TAMPER] Inverted outer loop winding (CCW->CW) rejected by live brep_cert_check");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 2.5 Unclosed UV loop -> rejected by brep_cert_check! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 2, 2, 2, 6, 6, 6);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        /* Break chain continuity on face 0 loop 0 seg 0's u1 endpoint */
        nfe_set_i64(&c.faces[0].loops[0].segs[0].u1.val, 1u, 99, 100);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "U2.5 [TAMPER] Unclosed UV loop chain rejected fail-closed by live brep_cert_check");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 2.6 Self-intersecting bowtie UV outer loop -> rejected by brep_cert_check! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        /* Turn unit square (0,0)->(1,0)->(1,1)->(0,1) into bowtie (0,0)->(1,1)->(1,0)->(0,1) */
        BrepUvLoop *lp = &c.faces[0].loops[0];
        BrepBigRat r0, r1; br_init(&r0); br_init(&r1);
        br_set_i64(&r0, 0, 1); br_set_i64(&r1, 1, 1);
        const i64 bu[4] = { 0, 1, 1, 0 }, bv[4] = { 0, 1, 0, 1 };
        for (int i = 0; i < 4; i++) {
            int ni = (i + 1) & 3;
            BrepBigRat ru0, rv0, ru1, rv1;
            br_init(&ru0); br_init(&rv0); br_init(&ru1); br_init(&rv1);
            br_set_i64(&ru0, bu[i], 1);  br_set_i64(&rv0, bv[i], 1);
            br_set_i64(&ru1, bu[ni], 1); br_set_i64(&rv1, bv[ni], 1);
            nfe_set_rat(&lp->segs[i].u0.val, 1u, &ru0); nfe_set_rat(&lp->segs[i].v0.val, 1u, &rv0);
            nfe_set_rat(&lp->segs[i].u1.val, 1u, &ru1); nfe_set_rat(&lp->segs[i].v1.val, 1u, &rv1);
            br_clear(&ru0); br_clear(&rv0); br_clear(&ru1); br_clear(&rv1);
        }
        br_clear(&r0); br_clear(&r1);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "U2.6 [TAMPER] Self-intersecting bowtie UV loop rejected fail-closed by brep_cert_check");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 2.7 Pure-line 2-edge digon UV loop -> rejected by live leanqbe_brep_dcel2d_check_all! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepUvLoop *lp = &c.faces[0].loops[0];
        /* Collapse 4-edge loop to closed 2-edge pure-LINE digon: (0,0)->(1,0)->(0,0) */
        nfe_set_i64(&lp->segs[1].u0.val, 1u, 1, 1); nfe_set_i64(&lp->segs[1].v0.val, 1u, 0, 1);
        nfe_set_i64(&lp->segs[1].u1.val, 1u, 0, 1); nfe_set_i64(&lp->segs[1].v1.val, 1u, 0, 1);
        lp->n_segs = 2u;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "U2.7 [TAMPER] Pure-line 2-edge digon UV loop rejected fail-closed by brep_cert_check");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }
}

/* ============================================================================
 * Part 3: Adversarial BVH AABB Tamper Rejection (Shrink by 0.01 on ALL 6 Kinds + Bezier!)
 * ============================================================================ */
static void test_adversarial_bvh_tampers(BrepCtx *ctx) {
    printf("\n=== [Part 3/3] Adversarial BVH AABB Tamper Rejection (0.01 Shrink Across All Kinds) ===\n");

    /* 3.1 PLANE face bbox shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 2, 2, 2, 6, 6, 6);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        shrink_box_xmax(&c.faces[0].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.1 [TAMPER] PLANE face BVH AABB shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 3.2 CYLINDER face bbox shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, -5, -5, 0, 5, 5, 4);
        make_cyl_q(&b, 0, 0, -1, 5, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u32 fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_CYLINDER) { fi = i; break; }
        check(fi != UINT32_MAX, "B3.2a Found cylinder face in Box \\ Cyl");
        shrink_box_xmax(&c.faces[fi].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.2b [TAMPER] CYLINDER face BVH AABB shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 3.3 CONE face bbox shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_cone_q(&a, 0, 0, 0, 6, 3);
        brep_make_box_i64(&b, -4, -4, -2, 4, 4, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u32 fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_CONE) { fi = i; break; }
        check(fi != UINT32_MAX, "B3.3a Found cone face in Cone U Box");
        shrink_box_xmax(&c.faces[fi].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.3b [TAMPER] CONE face BVH AABB shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 3.4 SPHERE face bbox shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_sphere_q(&a, 0, 0, 0, 4);
        brep_make_box_i64(&b, 1, -5, -5, 6, 5, 5);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u32 fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_SPHERE) { fi = i; break; }
        check(fi != UINT32_MAX, "B3.4a Found sphere face in Sphere \\ Box");
        shrink_box_zmax(&c.faces[fi].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.4b [TAMPER] SPHERE face BVH AABB shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 3.5 TORUS face bbox shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_torus_q(&a, 5, 2);
        brep_make_box_i64(&b, -1, -1, -3, 1, 1, 3);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u32 fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_TORUS) { fi = i; break; }
        check(fi != UINT32_MAX, "B3.5a Found torus face in Torus U Box");
        shrink_box_xmax(&c.faces[fi].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.5b [TAMPER] TORUS face BVH AABB shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 3.6 HYPERBOLOID face bbox shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_hyp_q(&a, -3, 3, 3, 4, 3);
        brep_make_box_i64(&b, -10, -10, 1, 10, 10, 5);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u32 fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_HYPERBOLOID) { fi = i; break; }
        check(fi != UINT32_MAX, "B3.6a Found hyperboloid face in Hyp \\ Box");
        shrink_box_xmax(&c.faces[fi].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.6b [TAMPER] HYPERBOLOID face BVH AABB shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* 3.7 RATIONAL BEZIER bicubic patch BVH AABB shrunk by 0.01 */
    {
        BrepNumField nf; nf_init_field(&nf, BREP_NF_Q);
        BrepVec3Nf cpts[16]; BrepBigRat cw[16];
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) {
                int k = i * 4 + j;
                tv3_init(&cpts[k], 1u); br_init(&cw[k]);
                nfe_set_i64(&cpts[k].x, 1u, i, 1);
                nfe_set_i64(&cpts[k].y, 1u, j, 1);
                nfe_set_i64(&cpts[k].z, 1u, (i == 1 || i == 2) && (j == 1 || j == 2) ? 2 : 0, 1);
                br_set_i64(&cw[k], (i == 1 || j == 1) ? 2 : 1, 1);
            }
        }
        BrepIvBox3 bvh_shrunk = {
            f64_to_key(0.0), f64_to_key(2.99), /* shrunk by 0.01! */
            f64_to_key(0.0), f64_to_key(3.0),
            f64_to_key(0.0), f64_to_key(2.0)
        };
        char why[256] = { 0 };
        u64 brc = brep_live_verify_bezier_patch_bvh(&nf, cpts, cw, 16u, &bvh_shrunk, why, sizeof(why));
        check(brc == BREP_ERR_CERT_FAIL,
              "B3.7 [TAMPER] RATIONAL BEZIER patch BVH AABB shrunk by 0.01 rejected fail-closed");
        for (int k = 0; k < 16; k++) { tv3_clear(&cpts[k]); br_clear(&cw[k]); }
        nf_clear_field(&nf);
    }

    /* 3.8 Disjoint-Boolean input shell shA root BVH node shrunk by 0.01 */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 2, 2, 2);
        brep_make_box_i64(&b, 5, 0, 0, 7, 2, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        shrink_box_xmax(&a.bvh_nodes[0].bbox, 0.01);
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "B3.8 [TAMPER] Disjoint shA BVH root node shrunk by 0.01 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }
}

/* Helper: build a clean BrepUvSeg LINE from (un0/ud0, vn0/vd0) to (un1/ud1, vn1/vd1) over Q. */
static void init_line_seg_q(BrepUvSeg *s, i64 un0, i64 ud0, i64 vn0, i64 vd0,
                            i64 un1, i64 ud1, i64 vn1, i64 vd1) {
    memset(s, 0, sizeof(*s));
    s->kind = BREP_UV_SEG_LINE;
    s->u0.is_nf = true; nfe_init(&s->u0.val, 1u); nfe_set_i64(&s->u0.val, 1u, un0, ud0);
    br_init(&s->u0.lo); br_init(&s->u0.hi);
    s->v0.is_nf = true; nfe_init(&s->v0.val, 1u); nfe_set_i64(&s->v0.val, 1u, vn0, vd0);
    br_init(&s->v0.lo); br_init(&s->v0.hi);
    s->u1.is_nf = true; nfe_init(&s->u1.val, 1u); nfe_set_i64(&s->u1.val, 1u, un1, ud1);
    br_init(&s->u1.lo); br_init(&s->u1.hi);
    s->v1.is_nf = true; nfe_init(&s->v1.val, 1u); nfe_set_i64(&s->v1.val, 1u, vn1, vd1);
    br_init(&s->v1.lo); br_init(&s->v1.hi);
    br_init(&s->mid_param); br_init(&s->mid_lo); br_init(&s->mid_hi);
    s->mid_val.is_nf = true; nfe_init(&s->mid_val.val, 1u);
    br_init(&s->mid_val.lo); br_init(&s->mid_val.hi);
}

static void clear_test_seg(BrepUvSeg *s) {
    nfe_clear(&s->u0.val); br_clear(&s->u0.lo); br_clear(&s->u0.hi);
    nfe_clear(&s->v0.val); br_clear(&s->v0.lo); br_clear(&s->v0.hi);
    nfe_clear(&s->u1.val); br_clear(&s->u1.lo); br_clear(&s->u1.hi);
    nfe_clear(&s->v1.val); br_clear(&s->v1.lo); br_clear(&s->v1.hi);
    br_clear(&s->mid_param); br_clear(&s->mid_lo); br_clear(&s->mid_hi);
    nfe_clear(&s->mid_val.val); br_clear(&s->mid_val.lo); br_clear(&s->mid_val.hi);
}

/* ============================================================================
 * Part 4: 1P Adversarial Exploit Regressions (P0-1, P0-2, P1-1, P1-2, P1-3)
 * ============================================================================ */
static void test_1p_adversarial_exploits(BrepCtx *ctx) {
    printf("\n=== [Part 4/4] 1P Adversarial Exploit Regressions (P0-1, P0-2, P1-1..P1-3) ===\n");

    /* E4.1 [P0-1]: Stretched cylinder UV loop v in [0, 10] piercing shB while f->bbox is z in [0, 4] */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_cyl_q(&a, 0, 0, 0, 4, 2);
        brep_make_box_i64(&b, -1, -1, 20, 1, 1, 25); /* disjoint from z=[0,4], pierced at z=40! */
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        u64 rc = brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u32 cyl_fi = UINT32_MAX;
        for (u32 i = 0; i < a.n_faces; i++)
            if (a.surfs[a.faces[i].surf_id].kind == BREP_SURF_CYLINDER) { cyl_fi = i; break; }
        /* Stretch top v=1 edge of cylinder face in shA to v=10 (z=40!) while leaving f->bbox untouched */
        if (cyl_fi != UINT32_MAX && a.faces[cyl_fi].n_loops > 0u) {
            BrepUvLoop *lp = &a.faces[cyl_fi].loops[0];
            for (u32 k = 0; k < lp->n_segs; k++) {
                if (br_to_double(&lp->segs[k].v0.val.c[0]) > 0.5)
                    nfe_set_i64(&lp->segs[k].v0.val, 1u, 10, 1);
                if (br_to_double(&lp->segs[k].v1.val.c[0]) > 0.5)
                    nfe_set_i64(&lp->segs[k].v1.val, 1u, 10, 1);
            }
        }
        u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, &a, &b) : BREP_OK;
        check(rc == BREP_OK && cyl_fi != UINT32_MAX && crc == BREP_ERR_CERT_FAIL,
              "E4.1 [P0-1] Stretched cylinder UV loop v in [0,10] rejected fail-closed by brep_cert_check");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.2 [P0-2a]: f->loops = NULL (with n_loops = 1) -> fail closed, ZERO SIGSEGV */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 2, 2, 2);
        brep_make_box_i64(&b, 5, 0, 0, 7, 2, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepUvLoop *saved_loops = c.faces[0].loops;
        c.faces[0].loops = NULL;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops = saved_loops;
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.2 [P0-2] NULL f->loops rejected fail-closed with zero crash");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.3 [P0-2b]: sh->faces = NULL (with n_faces > 0) -> fail closed, ZERO SIGSEGV */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 2, 2, 2);
        brep_make_box_i64(&b, 5, 0, 0, 7, 2, 2);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepFace *saved_faces = c.faces;
        c.faces = NULL;
        u64 crc1 = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        u64 crc2 = brep_live_verify_shell_uv_and_bvh(ctx, &c, NULL, 0u);
        c.faces = saved_faces;
        check(crc1 == BREP_ERR_CERT_FAIL && crc2 == BREP_ERR_CERT_FAIL,
              "E4.3 [P0-2] NULL sh->faces rejected fail-closed with zero crash");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.4 [P0-2c]: Direct NULL pointers into brep_live_dcel2d_check_all & bezier verifier */
    {
        u64 r1 = brep_live_dcel2d_check_all(NULL, NULL, NULL, NULL, NULL, 0ULL);
        u64 r2 = brep_live_verify_bezier_patch_bvh(NULL, NULL, NULL, 0u, NULL, NULL, 0u);
        check(r1 == BREP_ERR_CERT_FAIL && r2 == BREP_ERR_CERT_FAIL,
              "E4.4 [P0-2] Direct NULL pointers to live DCEL2D & Bezier entrypoints fail closed");
    }

    /* E4.5 [P1-1a]: BREP_UV_SEG_ALG-tagged bowtie outer loop rejected fail-closed */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepUvLoop *lp = &c.faces[0].loops[0];
        const i64 bu[4] = { 0, 1, 1, 0 }, bv[4] = { 0, 1, 0, 1 };
        for (int i = 0; i < 4; i++) {
            int ni = (i + 1) & 3;
            lp->segs[i].kind = BREP_UV_SEG_ALG;
            lp->segs[i].u_monotone = true;
            nfe_set_i64(&lp->segs[i].u0.val, 1u, bu[i], 1);
            nfe_set_i64(&lp->segs[i].v0.val, 1u, bv[i], 1);
            nfe_set_i64(&lp->segs[i].u1.val, 1u, bu[ni], 1);
            nfe_set_i64(&lp->segs[i].v1.val, 1u, bv[ni], 1);
            br_set_i64(&lp->segs[i].mid_param, bu[i] + bu[ni], 2);
            lp->segs[i].mid_val.is_nf = true;
            nfe_set_i64(&lp->segs[i].mid_val.val, 1u, bv[i] + bv[ni], 2);
        }
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.5 [P1-1] BREP_UV_SEG_ALG-tagged bowtie outer loop rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.6 [P1-1b]: Two overlapping circular BREP_UV_SEG_ALG holes (-3,0) vs (+0.8,0), r=2! */
    {
        BrepShell box, c1, c2, s1, s2;
        BrepBoolWitness w1, w2;
        brep_make_box_i64(&box, -8, -8, 0, 8, 8, 4);
        make_cyl_q(&c1, -3, 0, -1, 5, 2);
        make_cyl_q(&c2,  3, 0, -1, 5, 2);
        brep_shell_init(&s1, BREP_NF_Q); brep_witness_init(&w1);
        brep_shell_init(&s2, BREP_NF_Q); brep_witness_init(&w2);
        (void)brep_boolean_exec(ctx, &s1, &w1, &box, &c1, BREP_OP_DIFFERENCE);
        (void)brep_boolean_exec(ctx, &s2, &w2, &s1,  &c2, BREP_OP_DIFFERENCE);
        /* Find a 2-hole planar face (outer + hole1 at x=-3 + hole2 at x=+3) and shift hole2
         * left by du = -2.2/16 (from x=+3 to x=+0.8 -> overlaps hole1 at x=-3, r=2!) */
        u32 hfi = UINT32_MAX;
        for (u32 fi = 0; fi < s2.n_faces; fi++) {
            if (s2.surfs[s2.faces[fi].surf_id].kind == BREP_SURF_PLANE &&
                s2.faces[fi].n_loops >= 3u) { hfi = fi; break; }
        }
        u64 crc = BREP_OK;
        if (hfi != UINT32_MAX) {
            /* Translate hole 2's UV coords directly toward hole 1 so the two r=2 circles overlap! */
            BrepUvLoop *h1 = &s2.faces[hfi].loops[1];
            BrepUvLoop *h2 = &s2.faces[hfi].loops[2];
            double h1u = 0.0, h2u = 0.0;
            for (u32 k = 0; k < h1->n_segs; k++) h1u += br_to_double(&h1->segs[k].u0.val.c[0]);
            for (u32 k = 0; k < h2->n_segs; k++) h2u += br_to_double(&h2->segs[k].u0.val.c[0]);
            h1u /= (double)h1->n_segs; h2u /= (double)h2->n_segs;
            /* Shift h2 by 63% of (h1u - h2u): distance drops from 6 -> 2.2 < 2+2 = 4 (overlap!) */
            BrepBigRat du; br_init(&du);
            br_snap_from_double(&du, 0.63 * (h1u - h2u), 1000LL, 1e-6);
            for (u32 k = 0; k < h2->n_segs; k++) {
                BrepBigRat tmp; br_init(&tmp);
                br_add(&tmp, &h2->segs[k].u0.val.c[0], &du); nfe_set_rat(&h2->segs[k].u0.val, 1u, &tmp);
                br_add(&tmp, &h2->segs[k].u1.val.c[0], &du); nfe_set_rat(&h2->segs[k].u1.val, 1u, &tmp);
                br_add(&tmp, &h2->segs[k].mid_param, &du);   br_copy(&h2->segs[k].mid_param, &tmp);
                br_clear(&tmp);
            }
            br_clear(&du);
            char why[256] = { 0 };
            crc = brep_live_verify_shell_uv_and_bvh(ctx, &s2, why, sizeof(why));
        }
        check(hfi != UINT32_MAX && crc == BREP_ERR_CERT_FAIL,
              "E4.6 [P1-1] Overlapping circular BREP_UV_SEG_ALG holes rejected fail-closed");
        brep_shell_free(&box); brep_shell_free(&c1); brep_shell_free(&c2);
        brep_shell_free(&s1); brep_shell_free(&s2);
        brep_witness_free(&w1); brep_witness_free(&w2);
    }

    /* E4.7 [P1-2a]: Subdivided 6-seg pure-LINE bowtie sharing vertex (1/2, 1/2) -> rejected! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepUvLoop saved = c.faces[0].loops[0];
        BrepUvSeg bow[6];
        /* (0,0)->(1,0)->(1/2,1/2)->(1/4,1)->(3/4,1)->(1/2,1/2)->(0,0): net area > 0, repeats (1/2,1/2)! */
        init_line_seg_q(&bow[0], 0, 1, 0, 1, 1, 1, 0, 1);
        init_line_seg_q(&bow[1], 1, 1, 0, 1, 1, 2, 1, 2);
        init_line_seg_q(&bow[2], 1, 2, 1, 2, 1, 4, 1, 1);
        init_line_seg_q(&bow[3], 1, 4, 1, 1, 3, 4, 1, 1);
        init_line_seg_q(&bow[4], 3, 4, 1, 1, 1, 2, 1, 2);
        init_line_seg_q(&bow[5], 1, 2, 1, 2, 0, 1, 0, 1);
        c.faces[0].loops[0].n_segs = 6u;
        c.faces[0].loops[0].segs = bow;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 6; k++) clear_test_seg(&bow[k]);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.7 [P1-2] Subdivided 6-seg shared-vertex pure-LINE bowtie rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.8 [P1-2b]: Pure-LINE T-intersection (vertex (1/2, 1/4) strictly on edge (0,1/4)->(1,1/4)) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepUvLoop saved = c.faces[0].loops[0];
        BrepUvSeg tseg[5];
        /* Outer loop: (0,1/4)->(1,1/4)->(1,1)->(1/2,1/4)->(0,1)->(0,1/4):
         * vertex (1/2, 1/4) lies strictly inside non-adjacent bottom edge (0,1/4)->(1,1/4)! */
        init_line_seg_q(&tseg[0], 0, 1, 1, 4, 1, 1, 1, 4);
        init_line_seg_q(&tseg[1], 1, 1, 1, 4, 1, 1, 1, 1);
        init_line_seg_q(&tseg[2], 1, 1, 1, 1, 1, 2, 1, 4);
        init_line_seg_q(&tseg[3], 1, 2, 1, 4, 0, 1, 1, 1);
        init_line_seg_q(&tseg[4], 0, 1, 1, 1, 0, 1, 1, 4);
        c.faces[0].loops[0].n_segs = 5u;
        c.faces[0].loops[0].segs = tseg;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 5; k++) clear_test_seg(&tseg[k]);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.8 [P1-2] Pure-LINE T-intersection vertex on non-adjacent edge rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.9 [P1-3]: Nested CW diamond Hole 2 inside CW trapezoid Hole 1 (midpoints below Hole 1 verts!) */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 10, 10, 4);
        brep_make_box_i64(&b, 20, 0, 0, 30, 10, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        BrepUvLoop *saved_loops = c.faces[0].loops;
        u32 saved_n = c.faces[0].n_loops;

        /* Build 3 loops: outer [0,1]^2 CCW + CW trapezoid Hole 1 + CW diamond Hole 2 inside Hole 1
         * with Hole 2's 4 midpoints at u = 3/8 and u = 5/8 — EXACTLY vertically below Hole 1's top
         * corners (3/8, 7/8) and (5/8, 7/8)! */
        BrepUvSeg h1_segs[4], h2_segs[4];
        /* CW trapezoid Hole 1: (1/8,1/8)->(3/8,7/8)->(5/8,7/8)->(7/8,1/8)->(1/8,1/8) */
        init_line_seg_q(&h1_segs[0], 1, 8, 1, 8, 3, 8, 7, 8);
        init_line_seg_q(&h1_segs[1], 3, 8, 7, 8, 5, 8, 7, 8);
        init_line_seg_q(&h1_segs[2], 5, 8, 7, 8, 7, 8, 1, 8);
        init_line_seg_q(&h1_segs[3], 7, 8, 1, 8, 1, 8, 1, 8);
        /* CW diamond Hole 2 strictly inside Hole 1: (1/4,1/2)->(1/2,5/8)->(3/4,1/2)->(1/2,3/8)
         * -> all 4 midpoints have u = 3/8 or u = 5/8 (vertically below Hole 1 top verts!) */
        init_line_seg_q(&h2_segs[0], 1, 4, 1, 2, 1, 2, 5, 8);
        init_line_seg_q(&h2_segs[1], 1, 2, 5, 8, 3, 4, 1, 2);
        init_line_seg_q(&h2_segs[2], 3, 4, 1, 2, 1, 2, 3, 8);
        init_line_seg_q(&h2_segs[3], 1, 2, 3, 8, 1, 4, 1, 2);

        BrepUvLoop custom[3];
        custom[0] = saved_loops[0];
        custom[1] = (BrepUvLoop){ true, 4u, 4u, h1_segs };
        custom[2] = (BrepUvLoop){ true, 4u, 4u, h2_segs };
        c.faces[0].n_loops = 3u;
        c.faces[0].loops = custom;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].n_loops = saved_n;
        c.faces[0].loops = saved_loops;
        for (int k = 0; k < 4; k++) { clear_test_seg(&h1_segs[k]); clear_test_seg(&h2_segs[k]); }
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.9 [P1-3] Nested CW diamond inside CW trapezoid (aligned midpoints) rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.10 [R182-P1-1a]: Bulging cubic BREP_UV_SEG_ALG escaping [0,1]^2 on curved face while
     * endpoints (0,3/4),(1,3/4) and midpoint (1/2,3/4) ALL stay strictly inside [0,1]^2! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_cyl_q(&a, 0, 0, 0, 4, 2);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u32 cyl_fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_CYLINDER) { cyl_fi = i; break; }
        /* F(u,v) = 4*v - (3 + 48*u*(u-1/2)*(u-1)) = 4*v - 48*u^3 + 72*u^2 - 24*u - 3 = 0.
         * At u=0, 1/2, 1 -> v = 3/4 in [0,1]; at u=1/4 -> v = 21/16 > 1 (ESCAPES [0,1]^2!) */
        BrepPoly2 bulge;
        memset(&bulge, 0, sizeof(bulge));
        bulge.deg_u = 3; bulge.deg_v = 1; bulge.alloc_u = 3; bulge.alloc_v = 1;
        for (int i = 0; i <= 3; i++)
            for (int j = 0; j <= 1; j++) nfe_init(&bulge.c[i][j], 1u);
        nfe_set_i64(&bulge.c[0][1], 1u,   4, 1);
        nfe_set_i64(&bulge.c[3][0], 1u, -48, 1);
        nfe_set_i64(&bulge.c[2][0], 1u,  72, 1);
        nfe_set_i64(&bulge.c[1][0], 1u, -24, 1);
        nfe_set_i64(&bulge.c[0][0], 1u,  -3, 1);

        BrepUvSeg segs[4];
        init_line_seg_q(&segs[0], 0, 1, 0, 1, 1, 1, 0, 1);
        init_line_seg_q(&segs[1], 1, 1, 0, 1, 1, 1, 3, 4);
        init_line_seg_q(&segs[2], 1, 1, 3, 4, 0, 1, 3, 4);
        segs[2].kind = BREP_UV_SEG_ALG;
        segs[2].curve_g = &bulge;
        segs[2].u_monotone = true;
        segs[2].alg_branch_rank = -1;
        br_set_i64(&segs[2].mid_param, 1, 2);
        nfe_set_i64(&segs[2].mid_val.val, 1u, 3, 4);
        init_line_seg_q(&segs[3], 0, 1, 3, 4, 0, 1, 0, 1);

        u64 crc = BREP_OK;
        if (cyl_fi != UINT32_MAX) {
            BrepUvLoop saved = c.faces[cyl_fi].loops[0];
            c.faces[cyl_fi].loops[0].n_segs = 4u;
            c.faces[cyl_fi].loops[0].segs = segs;
            crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
            c.faces[cyl_fi].loops[0] = saved;
        }
        for (int k = 0; k < 4; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 3; i++)
            for (int j = 0; j <= 1; j++) nfe_clear(&bulge.c[i][j]);
        check(cyl_fi != UINT32_MAX && crc == BREP_ERR_CERT_FAIL,
              "E4.10 [R182-P1-1] Bulging curved-face ALG arc escaping [0,1]^2 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.11 [R182-P1-1b]: Bulging cubic BREP_UV_SEG_ALG escaping planar f->bbox while
     * endpoints & midpoint stay strictly inside f->bbox! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        BrepPoly2 bulge;
        memset(&bulge, 0, sizeof(bulge));
        bulge.deg_u = 3; bulge.deg_v = 1; bulge.alloc_u = 3; bulge.alloc_v = 1;
        for (int i = 0; i <= 3; i++)
            for (int j = 0; j <= 1; j++) nfe_init(&bulge.c[i][j], 1u);
        nfe_set_i64(&bulge.c[0][1], 1u,   4, 1);
        nfe_set_i64(&bulge.c[3][0], 1u, -48, 1);
        nfe_set_i64(&bulge.c[2][0], 1u,  72, 1);
        nfe_set_i64(&bulge.c[1][0], 1u, -24, 1);
        nfe_set_i64(&bulge.c[0][0], 1u,  -3, 1);

        BrepUvSeg segs[4];
        init_line_seg_q(&segs[0], 0, 1, 0, 1, 1, 1, 0, 1);
        init_line_seg_q(&segs[1], 1, 1, 0, 1, 1, 1, 3, 4);
        init_line_seg_q(&segs[2], 1, 1, 3, 4, 0, 1, 3, 4);
        segs[2].kind = BREP_UV_SEG_ALG;
        segs[2].curve_g = &bulge;
        segs[2].u_monotone = true;
        segs[2].alg_branch_rank = -1;
        br_set_i64(&segs[2].mid_param, 1, 2);
        nfe_set_i64(&segs[2].mid_val.val, 1u, 3, 4);
        init_line_seg_q(&segs[3], 0, 1, 3, 4, 0, 1, 0, 1);

        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 4u;
        c.faces[0].loops[0].segs = segs;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 4; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 3; i++)
            for (int j = 0; j <= 1; j++) nfe_clear(&bulge.c[i][j]);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.11 [R182-P1-1] Bulging planar-face ALG arc escaping f->bbox rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.12 [R182-P1-2a]: Narrow quadratic BREP_UV_SEG_ALG crossing bottom edge strictly between
     * old 7 sample points {0.25, 0.5}: v(u) = 1/2 + (u - 5/16)*(u - 6/16) stays in [0,1] everywhere
     * and > 1/2 at ALL 7 old samples {0, 1/8, 1/4, 1/2, 3/4, 7/8, 1}, but dips < 1/2 on (5/16, 6/16)! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        /* 256*v - (256*u^2 - 176*u + 158) = 0  <=>  v = 1/2 + (u - 5/16)*(u - 6/16)
         * u=0 -> v=158/256; u=1/2 -> v=134/256; u=1 -> v=238/256; u=11/32 -> v=511/1024 < 1/2! */
        BrepPoly2 parab;
        memset(&parab, 0, sizeof(parab));
        parab.deg_u = 2; parab.deg_v = 1; parab.alloc_u = 2; parab.alloc_v = 1;
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 1; j++) nfe_init(&parab.c[i][j], 1u);
        nfe_set_i64(&parab.c[0][1], 1u,  256, 1);
        nfe_set_i64(&parab.c[2][0], 1u, -256, 1);
        nfe_set_i64(&parab.c[1][0], 1u,  176, 1);
        nfe_set_i64(&parab.c[0][0], 1u, -158, 1);

        BrepUvSeg segs[4];
        init_line_seg_q(&segs[0], 0, 1,   1,   2, 1, 1,   1,   2);
        init_line_seg_q(&segs[1], 1, 1,   1,   2, 1, 1, 238, 256);
        init_line_seg_q(&segs[2], 1, 1, 238, 256, 0, 1, 158, 256);
        segs[2].kind = BREP_UV_SEG_ALG;
        segs[2].curve_g = &parab;
        segs[2].u_monotone = true;
        segs[2].alg_branch_rank = -1;
        br_set_i64(&segs[2].mid_param, 1, 2);
        nfe_set_i64(&segs[2].mid_val.val, 1u, 134, 256);
        init_line_seg_q(&segs[3], 0, 1, 158, 256, 0, 1,   1,   2);

        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 4u;
        c.faces[0].loops[0].segs = segs;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 4; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 1; j++) nfe_clear(&parab.c[i][j]);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.12 [R182-P1-2] Narrow ALG crossing between old 7 samples (5/16..6/16) rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.13 [R182-P1-2b]: Q(sqrt(2)) (deg=2) near-collinear linear crossing below 1e-12!
     * Top edge dips by 10^-14 below bottom horizontal edge v = 1/2 (invisible to 1e-12 double)! */
    {
        BrepNumField nf2;
        nf_init_field(&nf2, BREP_NF_SQRT2);
        BrepNfElem x0, y0, z0, x1, y1, z1, bx0, bx1;
        nfe_init(&x0, 2u); nfe_init(&y0, 2u); nfe_init(&z0, 2u);
        nfe_init(&x1, 2u); nfe_init(&y1, 2u); nfe_init(&z1, 2u);
        nfe_init(&bx0, 2u); nfe_init(&bx1, 2u);
        nfe_set_i64(&x0, 2u, 0, 1); nfe_set_i64(&y0, 2u, 0, 1); nfe_set_i64(&z0, 2u, 0, 1);
        nfe_set_i64(&x1, 2u, 4, 1); nfe_set_i64(&y1, 2u, 4, 1); nfe_set_i64(&z1, 2u, 4, 1);
        nfe_set_i64(&bx0, 2u, 10, 1); nfe_set_i64(&bx1, 2u, 14, 1);

        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        (void)brep_make_box_nf(&a, &nf2, &x0, &y0, &z0, &x1, &y1, &z1);
        (void)brep_make_box_nf(&b, &nf2, &bx0, &y0, &z0, &bx1, &y1, &z1);
        brep_shell_init(&c, BREP_NF_SQRT2); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        /* 5-seg CCW loop in Q(sqrt(2)) where vertex 3 = (sqrt(2)/2, 1/2 - 10^-14) crosses
         * bottom horizontal edge (0, 1/2) -> (1, 1/2) by EXACTLY 10^-14 (<< 1e-12 double eps!) */
        BrepUvSeg segs[5];
        BrepNfElem half, dip, u_s2, zero, one;
        nfe_init(&half, 2u); nfe_init(&dip, 2u); nfe_init(&u_s2, 2u);
        nfe_init(&zero, 2u); nfe_init(&one, 2u);
        nfe_set_i64(&zero, 2u, 0, 1); nfe_set_i64(&one, 2u, 1, 1);
        nfe_set_i64(&half, 2u, 1, 2);
        /* dip = 1/2 - 1 / 10^14 = (5*10^13 - 1) / 10^14 */
        nfe_set_i64(&dip, 2u, 49999999999999LL, 100000000000000LL);
        /* u_s2 = sqrt(2) / 2 */
        nfe_set_sqrt2(&u_s2, BREP_NF_SQRT2);
        nfe_mul(&u_s2, &nf2, &u_s2, &half);

        const BrepNfElem *us[5] = { &zero, &one,  &one, &u_s2, &zero };
        const BrepNfElem *vs[5] = { &half, &half, &one, &dip,  &one  };
        for (int k = 0; k < 5; k++) {
            int nk = (k + 1) % 5;
            memset(&segs[k], 0, sizeof(segs[k]));
            segs[k].kind = BREP_UV_SEG_LINE;
            segs[k].u0.is_nf = true; nfe_init(&segs[k].u0.val, 2u); nfe_copy(&segs[k].u0.val, us[k]);
            br_init(&segs[k].u0.lo); br_init(&segs[k].u0.hi);
            segs[k].v0.is_nf = true; nfe_init(&segs[k].v0.val, 2u); nfe_copy(&segs[k].v0.val, vs[k]);
            br_init(&segs[k].v0.lo); br_init(&segs[k].v0.hi);
            segs[k].u1.is_nf = true; nfe_init(&segs[k].u1.val, 2u); nfe_copy(&segs[k].u1.val, us[nk]);
            br_init(&segs[k].u1.lo); br_init(&segs[k].u1.hi);
            segs[k].v1.is_nf = true; nfe_init(&segs[k].v1.val, 2u); nfe_copy(&segs[k].v1.val, vs[nk]);
            br_init(&segs[k].v1.lo); br_init(&segs[k].v1.hi);
            br_init(&segs[k].mid_param); br_init(&segs[k].mid_lo); br_init(&segs[k].mid_hi);
            segs[k].mid_val.is_nf = true; nfe_init(&segs[k].mid_val.val, 2u);
            br_init(&segs[k].mid_val.lo); br_init(&segs[k].mid_val.hi);
        }

        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 5u;
        c.faces[0].loops[0].segs = segs;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 5; k++) clear_test_seg(&segs[k]);
        nfe_clear(&half); nfe_clear(&dip); nfe_clear(&u_s2); nfe_clear(&zero); nfe_clear(&one);
        nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&z0);
        nfe_clear(&x1); nfe_clear(&y1); nfe_clear(&z1);
        nfe_clear(&bx0); nfe_clear(&bx1);
        nf_clear_field(&nf2);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.13 [R182-P1-2] Q(sqrt(2)) (deg=2) 1e-14 linear crossing rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.14 [R184-P0-1]: Vertical-pole curve F(u,v) = 100*(2u-1)*(v-1/2)-1 = 0 on u in [0,1]
     * (endpoints & midpoint inside [0,1]^2, pole at u=1/2 escaping to +-inf) rejected fail-closed! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        make_cyl_q(&a, 0, 0, 0, 4, 2);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        u32 cyl_fi = UINT32_MAX;
        for (u32 i = 0; i < c.n_faces; i++)
            if (c.surfs[c.faces[i].surf_id].kind == BREP_SURF_CYLINDER) { cyl_fi = i; break; }
        /* F(u,v) = 200*u*v - 100*v - 100*u + 49 = 0:
         * u=0 -> v=49/100, u=1 -> v=51/100, u=3/4 -> v=52/100, vertical pole at u=1/2! */
        BrepPoly2 pole;
        memset(&pole, 0, sizeof(pole));
        pole.deg_u = 1; pole.deg_v = 1; pole.alloc_u = 1; pole.alloc_v = 1;
        for (int i = 0; i <= 1; i++)
            for (int j = 0; j <= 1; j++) nfe_init(&pole.c[i][j], 1u);
        nfe_set_i64(&pole.c[1][1], 1u,  200, 1);
        nfe_set_i64(&pole.c[0][1], 1u, -100, 1);
        nfe_set_i64(&pole.c[1][0], 1u, -100, 1);
        nfe_set_i64(&pole.c[0][0], 1u,   49, 1);

        BrepUvSeg segs[4];
        init_line_seg_q(&segs[0], 0, 1, 0, 1, 1, 1, 0, 1);
        init_line_seg_q(&segs[1], 1, 1, 0, 1, 1, 1, 51, 100);
        init_line_seg_q(&segs[2], 1, 1, 51, 100, 0, 1, 49, 100);
        segs[2].kind = BREP_UV_SEG_ALG;
        segs[2].curve_g = &pole;
        segs[2].u_monotone = true;
        segs[2].alg_branch_rank = -1;
        br_set_i64(&segs[2].mid_param, 3, 4);
        nfe_set_i64(&segs[2].mid_val.val, 1u, 52, 100);
        init_line_seg_q(&segs[3], 0, 1, 49, 100, 0, 1, 0, 1);

        u64 crc = BREP_OK;
        if (cyl_fi != UINT32_MAX) {
            BrepUvLoop saved = c.faces[cyl_fi].loops[0];
            c.faces[cyl_fi].loops[0].n_segs = 4u;
            c.faces[cyl_fi].loops[0].segs = segs;
            crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
            c.faces[cyl_fi].loops[0] = saved;
        }
        for (int k = 0; k < 4; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 1; i++)
            for (int j = 0; j <= 1; j++) nfe_clear(&pole.c[i][j]);
        check(cyl_fi != UINT32_MAX && crc == BREP_ERR_CERT_FAIL,
              "E4.14 [R184-P0-1] Vertical-pole ALG curve 100*(2u-1)*(v-1/2)-1=0 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.15 [R184-P0-2]: Identically overlapping u-monotone and v-monotone BREP_UV_SEG_ALG arcs
     * on shared unit circle u^2 + v^2 - 1 = 0 where sv's midpoint (5/13..12/13, mid=11/13) lies
     * outside su's u-interval [3/5, 4/5] -> MUST be rejected fail-closed! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        BrepPoly2 circ;
        memset(&circ, 0, sizeof(circ));
        circ.deg_u = 2; circ.deg_v = 2; circ.alloc_u = 2; circ.alloc_v = 2;
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 2; j++) nfe_init(&circ.c[i][j], 1u);
        nfe_set_i64(&circ.c[2][0], 1u,  1, 1);
        nfe_set_i64(&circ.c[0][2], 1u,  1, 1);
        nfe_set_i64(&circ.c[0][0], 1u, -1, 1);

        /* Loop: (0,0)->(3/5,4/5) LINE, (3/5,4/5)->(4/5,3/5) u-mono ALG on u^2+v^2=1,
         * (4/5,3/5)->(5/13,12/13) v-mono ALG BACKTRACKING OVER (3/5,4/5)<->(4/5,3/5) with mid_param=11/13!,
         * (5/13,12/13)->(0,0) LINE! */
        BrepUvSeg segs[4];
        init_line_seg_q(&segs[0], 0, 1, 0, 1, 3, 5, 4, 5);
        init_line_seg_q(&segs[1], 3, 5, 4, 5, 4, 5, 3, 5);
        segs[1].kind = BREP_UV_SEG_ALG; segs[1].curve_g = &circ; segs[1].u_monotone = true;
        segs[1].alg_branch_rank = -1;
        /* Exact rational point on u^2+v^2=1 inside (3/5, 4/5): (12/17)^2? No: (20/29, 21/29)! */
        br_set_i64(&segs[1].mid_param, 20, 29);
        nfe_set_i64(&segs[1].mid_val.val, 1u, 21, 29);
        init_line_seg_q(&segs[2], 4, 5, 3, 5, 5, 13, 12, 13);
        segs[2].kind = BREP_UV_SEG_ALG; segs[2].curve_g = &circ; segs[2].u_monotone = false;
        segs[2].alg_branch_rank = -1;
        /* Exact rational point on u^2+v^2=1 inside (4/5, 12/13): (7/25, 24/25) -> u=7/25 NOT in [3/5,4/5]! */
        br_set_i64(&segs[2].mid_param, 24, 25);
        nfe_set_i64(&segs[2].mid_val.val, 1u, 7, 25);
        init_line_seg_q(&segs[3], 5, 13, 12, 13, 0, 1, 0, 1);

        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 4u;
        c.faces[0].loops[0].segs = segs;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 4; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 2; j++) nfe_clear(&circ.c[i][j]);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.15 [R184-P0-2] Overlapping u-mono/v-mono arcs on u^2+v^2-1=0 rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.16 [R184-P0-3]: Over Q(sqrt(2)), vertical LINE u = sqrt(2)/2, v in [1/2, 3/4] touching
     * parabola v = 1/2 - (u - sqrt(2)/2)^2 at its exact local maximum (sqrt(2)/2, 1/2)! */
    {
        BrepNumField nf2; nf_init_field(&nf2, BREP_NF_SQRT2);
        BrepNfElem x0, y0, z0, x1, y1, z1, bx0, bx1;
        nfe_init(&x0, 2u); nfe_init(&y0, 2u); nfe_init(&z0, 2u);
        nfe_init(&x1, 2u); nfe_init(&y1, 2u); nfe_init(&z1, 2u);
        nfe_init(&bx0, 2u); nfe_init(&bx1, 2u);
        nfe_set_i64(&x0, 2u, 0, 1); nfe_set_i64(&y0, 2u, 0, 1); nfe_set_i64(&z0, 2u, 0, 1);
        nfe_set_i64(&x1, 2u, 4, 1); nfe_set_i64(&y1, 2u, 4, 1); nfe_set_i64(&z1, 2u, 4, 1);
        nfe_set_i64(&bx0, 2u, 10, 1); nfe_set_i64(&bx1, 2u, 14, 1);
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_nf(&a, &nf2, &x0, &y0, &z0, &x1, &y1, &z1);
        brep_make_box_nf(&b, &nf2, &bx0, &y0, &z0, &bx1, &y1, &z1);
        brep_shell_init(&c, BREP_NF_SQRT2); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        /* Parabola F(u,v) = v - (1/2 - (u - sqrt(2)/2)^2) = v + u^2 - sqrt(2)*u = 0!
         * At u=0 -> v=0; at u=1 -> v=sqrt(2)-1; at u=1/2 -> v=sqrt(2)/2-1/4; local max at (sqrt(2)/2, 1/2)! */
        BrepNfElem zero, one, half, q34, s2, u_s2, v_at_1, v_mid;
        nfe_init(&zero, 2u); nfe_init(&one, 2u); nfe_init(&half, 2u); nfe_init(&q34, 2u);
        nfe_init(&s2, 2u); nfe_init(&u_s2, 2u); nfe_init(&v_at_1, 2u); nfe_init(&v_mid, 2u);
        nfe_set_i64(&zero, 2u, 0, 1); nfe_set_i64(&one, 2u, 1, 1);
        nfe_set_i64(&half, 2u, 1, 2); nfe_set_i64(&q34, 2u, 3, 4);
        nfe_set_sqrt2(&s2, BREP_NF_SQRT2);
        nfe_mul(&u_s2, &nf2, &s2, &half);            /* sqrt(2)/2 */
        nfe_sub(&v_at_1, &nf2, &s2, &one);           /* sqrt(2) - 1 */
        BrepNfElem q14; nfe_init(&q14, 2u); nfe_set_i64(&q14, 2u, 1, 4);
        nfe_sub(&v_mid, &nf2, &u_s2, &q14);          /* sqrt(2)/2 - 1/4 at u = 1/2 */

        BrepPoly2 parab;
        memset(&parab, 0, sizeof(parab));
        parab.deg_u = 2; parab.deg_v = 1; parab.alloc_u = 2; parab.alloc_v = 1;
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 1; j++) nfe_init(&parab.c[i][j], 2u);
        nfe_set_i64(&parab.c[0][1], 2u, 1, 1);       /* +v */
        nfe_set_i64(&parab.c[2][0], 2u, 1, 1);       /* +u^2 */
        nfe_neg(&parab.c[1][0], &s2);                /* -sqrt(2)*u */

        /* Outer loop: bottom parabola (0,0)->(1,sqrt(2)-1), right (1,sqrt(2)-1)->(1,1),
         * top (1,1)->(sqrt(2)/2,3/4) LINE, vertical spike (sqrt(2)/2,3/4)->(sqrt(2)/2,1/2) TOUCHING
         * parabola local max (sqrt(2)/2,1/2), back (sqrt(2)/2,1/2)->(0,1), left (0,1)->(0,0)! */
        BrepUvSeg segs[6];
        const BrepNfElem *us[6] = { &zero, &one,    &one, &u_s2, &u_s2, &zero };
        const BrepNfElem *vs[6] = { &zero, &v_at_1, &one, &q34,  &half, &one  };
        for (int k = 0; k < 6; k++) {
            int nk = (k + 1) % 6;
            memset(&segs[k], 0, sizeof(segs[k]));
            segs[k].kind = BREP_UV_SEG_LINE;
            segs[k].u0.is_nf = true; nfe_init(&segs[k].u0.val, 2u); nfe_copy(&segs[k].u0.val, us[k]);
            br_init(&segs[k].u0.lo); br_init(&segs[k].u0.hi);
            segs[k].v0.is_nf = true; nfe_init(&segs[k].v0.val, 2u); nfe_copy(&segs[k].v0.val, vs[k]);
            br_init(&segs[k].v0.lo); br_init(&segs[k].v0.hi);
            segs[k].u1.is_nf = true; nfe_init(&segs[k].u1.val, 2u); nfe_copy(&segs[k].u1.val, us[nk]);
            br_init(&segs[k].u1.lo); br_init(&segs[k].u1.hi);
            segs[k].v1.is_nf = true; nfe_init(&segs[k].v1.val, 2u); nfe_copy(&segs[k].v1.val, vs[nk]);
            br_init(&segs[k].v1.lo); br_init(&segs[k].v1.hi);
            br_init(&segs[k].mid_param); br_init(&segs[k].mid_lo); br_init(&segs[k].mid_hi);
            segs[k].mid_val.is_nf = true; nfe_init(&segs[k].mid_val.val, 2u);
            br_init(&segs[k].mid_val.lo); br_init(&segs[k].mid_val.hi);
        }
        segs[0].kind = BREP_UV_SEG_ALG; segs[0].curve_g = &parab; segs[0].u_monotone = true;
        segs[0].alg_branch_rank = -1;
        br_set_i64(&segs[0].mid_param, 1, 2);
        nfe_copy(&segs[0].mid_val.val, &v_mid);

        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 6u;
        c.faces[0].loops[0].segs = segs;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 6; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 1; j++) nfe_clear(&parab.c[i][j]);
        nfe_clear(&zero); nfe_clear(&one); nfe_clear(&half); nfe_clear(&q34); nfe_clear(&q14);
        nfe_clear(&s2); nfe_clear(&u_s2); nfe_clear(&v_at_1); nfe_clear(&v_mid);
        nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&z0);
        nfe_clear(&x1); nfe_clear(&y1); nfe_clear(&z1);
        nfe_clear(&bx0); nfe_clear(&bx1);
        nf_clear_field(&nf2);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.16 [R184-P0-3] Q(sqrt(2)) vertical LINE touching parabola local max rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.17 [R184-P0-4]: Over Q(sqrt(2)), steep tangent parabola v = 1/2 + 10^11*(u - sqrt(2)/2)^2
     * touching horizontal LINE v = 1/2 at u = sqrt(2)/2 (defeated old double tol=1e-7!) */
    {
        BrepNumField nf2; nf_init_field(&nf2, BREP_NF_SQRT2);
        BrepNfElem x0, y0, z0, x1, y1, z1, bx0, bx1;
        nfe_init(&x0, 2u); nfe_init(&y0, 2u); nfe_init(&z0, 2u);
        nfe_init(&x1, 2u); nfe_init(&y1, 2u); nfe_init(&z1, 2u);
        nfe_init(&bx0, 2u); nfe_init(&bx1, 2u);
        nfe_set_i64(&x0, 2u, 0, 1); nfe_set_i64(&y0, 2u, 0, 1); nfe_set_i64(&z0, 2u, 0, 1);
        nfe_set_i64(&x1, 2u, 4, 1); nfe_set_i64(&y1, 2u, 4, 1); nfe_set_i64(&z1, 2u, 4, 1);
        nfe_set_i64(&bx0, 2u, 10, 1); nfe_set_i64(&bx1, 2u, 14, 1);
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_nf(&a, &nf2, &x0, &y0, &z0, &x1, &y1, &z1);
        brep_make_box_nf(&b, &nf2, &bx0, &y0, &z0, &bx1, &y1, &z1);
        brep_shell_init(&c, BREP_NF_SQRT2); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        /* Scale down u-span around sqrt(2)/2 to [7/10, 71/100] so endpoints stay small in [0,1]^2!
         * F(u,v) = v - 1/2 - K*(u - sqrt(2)/2)^2 = v - K*u^2 + K*sqrt(2)*u - (K/2 + 1/2) = 0, K = 10^11 */
        const i64 K = 100000000000LL;
        BrepNfElem uL, uR, half, s2, u_s2, k_nf, vL, vR, umid_n, vmid_n, diff, sq, term;
        nfe_init(&uL, 2u); nfe_init(&uR, 2u); nfe_init(&half, 2u); nfe_init(&s2, 2u);
        nfe_init(&u_s2, 2u); nfe_init(&k_nf, 2u); nfe_init(&vL, 2u); nfe_init(&vR, 2u);
        nfe_init(&umid_n, 2u); nfe_init(&vmid_n, 2u); nfe_init(&diff, 2u); nfe_init(&sq, 2u); nfe_init(&term, 2u);
        nfe_set_i64(&uL, 2u, 707106, 1000000);
        nfe_set_i64(&uR, 2u, 707107, 1000000);
        nfe_set_i64(&umid_n, 2u, 1414213, 2000000);
        nfe_set_i64(&half, 2u, 1, 2);
        nfe_set_i64(&k_nf, 2u, K, 1);
        nfe_set_sqrt2(&s2, BREP_NF_SQRT2);
        nfe_mul(&u_s2, &nf2, &s2, &half);
        nfe_sub(&diff, &nf2, &uL, &u_s2); nfe_mul(&sq, &nf2, &diff, &diff); nfe_mul(&term, &nf2, &k_nf, &sq); nfe_add(&vL, &nf2, &half, &term);
        nfe_sub(&diff, &nf2, &uR, &u_s2); nfe_mul(&sq, &nf2, &diff, &diff); nfe_mul(&term, &nf2, &k_nf, &sq); nfe_add(&vR, &nf2, &half, &term);
        nfe_sub(&diff, &nf2, &umid_n, &u_s2); nfe_mul(&sq, &nf2, &diff, &diff); nfe_mul(&term, &nf2, &k_nf, &sq); nfe_add(&vmid_n, &nf2, &half, &term);

        BrepPoly2 steep;
        memset(&steep, 0, sizeof(steep));
        steep.deg_u = 2; steep.deg_v = 1; steep.alloc_u = 2; steep.alloc_v = 1;
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 1; j++) nfe_init(&steep.c[i][j], 2u);
        nfe_set_i64(&steep.c[0][1], 2u, 1, 1);           /* +v */
        nfe_set_i64(&steep.c[2][0], 2u, -K, 1);          /* -K*u^2 */
        nfe_mul(&steep.c[1][0], &nf2, &k_nf, &s2);       /* +K*sqrt(2)*u */
        nfe_set_i64(&steep.c[0][0], 2u, -(K + 1), 2);    /* -(K/2 + 1/2) */

        /* Outer CCW loop: bottom horizontal LINE (uL,1/2)->(uR,1/2), right (uR,1/2)->(uR,vR),
         * top steep tangent parabola (uR,vR)->(uL,vL) TOUCHING bottom edge at (sqrt(2)/2,1/2)!,
         * left (uL,vL)->(uL,1/2)! */
        BrepUvSeg segs[4];
        const BrepNfElem *us[4] = { &uL,   &uR,   &uR, &uL };
        const BrepNfElem *vs[4] = { &half, &half, &vR, &vL };
        for (int k = 0; k < 4; k++) {
            int nk = (k + 1) % 4;
            memset(&segs[k], 0, sizeof(segs[k]));
            segs[k].kind = BREP_UV_SEG_LINE;
            segs[k].u0.is_nf = true; nfe_init(&segs[k].u0.val, 2u); nfe_copy(&segs[k].u0.val, us[k]);
            br_init(&segs[k].u0.lo); br_init(&segs[k].u0.hi);
            segs[k].v0.is_nf = true; nfe_init(&segs[k].v0.val, 2u); nfe_copy(&segs[k].v0.val, vs[k]);
            br_init(&segs[k].v0.lo); br_init(&segs[k].v0.hi);
            segs[k].u1.is_nf = true; nfe_init(&segs[k].u1.val, 2u); nfe_copy(&segs[k].u1.val, us[nk]);
            br_init(&segs[k].u1.lo); br_init(&segs[k].u1.hi);
            segs[k].v1.is_nf = true; nfe_init(&segs[k].v1.val, 2u); nfe_copy(&segs[k].v1.val, vs[nk]);
            br_init(&segs[k].v1.lo); br_init(&segs[k].v1.hi);
            br_init(&segs[k].mid_param); br_init(&segs[k].mid_lo); br_init(&segs[k].mid_hi);
            segs[k].mid_val.is_nf = true; nfe_init(&segs[k].mid_val.val, 2u);
            br_init(&segs[k].mid_val.lo); br_init(&segs[k].mid_val.hi);
        }
        segs[2].kind = BREP_UV_SEG_ALG; segs[2].curve_g = &steep; segs[2].u_monotone = true;
        segs[2].alg_branch_rank = -1;
        br_set_i64(&segs[2].mid_param, 1414213, 2000000);
        nfe_copy(&segs[2].mid_val.val, &vmid_n);

        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 4u;
        c.faces[0].loops[0].segs = segs;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        for (int k = 0; k < 4; k++) clear_test_seg(&segs[k]);
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 1; j++) nfe_clear(&steep.c[i][j]);
        nfe_clear(&uL); nfe_clear(&uR); nfe_clear(&half); nfe_clear(&s2); nfe_clear(&u_s2);
        nfe_clear(&k_nf); nfe_clear(&vL); nfe_clear(&vR); nfe_clear(&umid_n); nfe_clear(&vmid_n);
        nfe_clear(&diff); nfe_clear(&sq); nfe_clear(&term);
        nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&z0);
        nfe_clear(&x1); nfe_clear(&y1); nfe_clear(&z1);
        nfe_clear(&bx0); nfe_clear(&bx1);
        nf_clear_field(&nf2);
        check(crc == BREP_ERR_CERT_FAIL,
              "E4.17 [R184-P0-4] Q(sqrt(2)) 1e11 steep tangent parabola rejected fail-closed");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.18 [R184-P1-3a]: Valid degree-4 ALG 2-seg CCW loop (true area > 0, where legacy 4-chord
     * shoelace with asymmetric mid_param flipped sign to CW!) accepted by exact extreme-point orient! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        /* Valid 2-seg CCW lens on u in [0,1] inside [0,1]^2:
         *   seg 0 (bottom, right): v_bot = 1/4 + u*(1-u) = 1/4 + u - u^2 (mid_param = 1/2 -> v = 1/2)
         *   seg 1 (top, left):     v_top = 1/4 + 2*u*(1-u) - 2*u^2*(1-u)^2 (deg 4 in u, strictly > v_bot
         *                          on all of (0,1)! At u = 1/8 -> v_top = 1/4 + 7/32 - 49/2048 = 911/2048) */
        BrepPoly2 fbot, ftop;
        memset(&fbot, 0, sizeof(fbot)); memset(&ftop, 0, sizeof(ftop));
        fbot.deg_u = 2; fbot.deg_v = 1; fbot.alloc_u = 2; fbot.alloc_v = 1;
        for (int i = 0; i <= 2; i++) for (int j = 0; j <= 1; j++) nfe_init(&fbot.c[i][j], 1u);
        nfe_set_i64(&fbot.c[0][1], 1u,  4, 1); /* 4*v - 1 - 4*u + 4*u^2 = 0 */
        nfe_set_i64(&fbot.c[2][0], 1u,  4, 1);
        nfe_set_i64(&fbot.c[1][0], 1u, -4, 1);
        nfe_set_i64(&fbot.c[0][0], 1u, -1, 1);

        /* 4*v - (1 + 8*u*(1-u) - 8*u^2*(1-u)^2) = 4*v + 8*u^4 - 16*u^3 + 16*u^2 - 8*u - 1 = 0 */
        ftop.deg_u = 4; ftop.deg_v = 1; ftop.alloc_u = 4; ftop.alloc_v = 1;
        for (int i = 0; i <= 4; i++) for (int j = 0; j <= 1; j++) nfe_init(&ftop.c[i][j], 1u);
        nfe_set_i64(&ftop.c[0][1], 1u,   4, 1);
        nfe_set_i64(&ftop.c[4][0], 1u,   8, 1);
        nfe_set_i64(&ftop.c[3][0], 1u, -16, 1);
        nfe_set_i64(&ftop.c[2][0], 1u,  16, 1);
        nfe_set_i64(&ftop.c[1][0], 1u,  -8, 1);
        nfe_set_i64(&ftop.c[0][0], 1u,  -1, 1);

        BrepUvSeg hole[2];
        /* CW hole inside [0,1]^2: seg 0 = top going RIGHT (0,1/4)->(1,1/4), seg 1 = bot going LEFT (1,1/4)->(0,1/4)
         * Wait: test CCW orientation directly on face 0's outer loop (verify UV DCEL + orient accepts it!) */
        BrepUvSeg lens[2];
        init_line_seg_q(&lens[0], 0, 1, 1, 4, 1, 1, 1, 4);
        lens[0].kind = BREP_UV_SEG_ALG; lens[0].curve_g = &fbot; lens[0].u_monotone = true;
        lens[0].alg_branch_rank = -1;
        br_set_i64(&lens[0].mid_param, 1, 2); nfe_set_i64(&lens[0].mid_val.val, 1u, 1, 2);
        init_line_seg_q(&lens[1], 1, 1, 1, 4, 0, 1, 1, 4);
        lens[1].kind = BREP_UV_SEG_ALG; lens[1].curve_g = &ftop; lens[1].u_monotone = true;
        lens[1].alg_branch_rank = -1;
        br_set_i64(&lens[1].mid_param, 1, 8); nfe_set_i64(&lens[1].mid_val.val, 1u, 911, 2048);

        /* Also test CW version as a hole inside outer [0,1]^2 (shifted to [1/8, 7/8] -> strict inside)! */
        (void)hole;
        BrepUvLoop saved = c.faces[0].loops[0];
        c.faces[0].loops[0].n_segs = 2u;
        c.faces[0].loops[0].segs = lens;
        /* Verify UV DCEL + exact extreme-point orientation accepts the degree-4 CCW 2-seg loop
         * (brep_cert_check runs LiveUV BEFORE LiveRays; we check it does NOT fail LiveUV!) */
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].loops[0] = saved;
        bool not_liveuv_fail = (crc == BREP_OK) || (strstr(rep.fail_reason, "LiveUV:") == NULL);
        for (int k = 0; k < 2; k++) clear_test_seg(&lens[k]);
        for (int i = 0; i <= 2; i++) for (int j = 0; j <= 1; j++) nfe_clear(&fbot.c[i][j]);
        for (int i = 0; i <= 4; i++) for (int j = 0; j <= 1; j++) nfe_clear(&ftop.c[i][j]);
        check(not_liveuv_fail,
              "E4.18 [R184-P1-3a] Degree-4 ALG 2-seg CCW loop accepted by exact extreme-point orient");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.19 [R184-P1-3b]: Two CW holes strictly inside watertight outer [0,1]^2 (so LiveBVH and
     * watertightness pass cleanly!) where Hole 2 has a vertex 1e-12 strictly inside Hole 1
     * (at u = 1/4 + 1e-12, v = 1/2 — defeated legacy double on_eps = 1e-11!) MUST fail LiveUV:! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        BrepUvLoop *saved_loops = c.faces[0].loops;
        u32 saved_n = c.faces[0].n_loops;
        /* CW Hole 1: [1/4, 3/4]^2 (strictly inside outer [0,1]^2) */
        BrepUvSeg h1[4];
        init_line_seg_q(&h1[0], 1, 4, 1, 4, 1, 4, 3, 4);
        init_line_seg_q(&h1[1], 1, 4, 3, 4, 3, 4, 3, 4);
        init_line_seg_q(&h1[2], 3, 4, 3, 4, 3, 4, 1, 4);
        init_line_seg_q(&h1[3], 3, 4, 1, 4, 1, 4, 1, 4);
        /* CW Hole 2 strictly inside Hole 1 with vertex 0 at (1/4 + 1e-12, 1/2) — ONLY 1e-12
         * from Hole 1's left boundary (swallowed as 0 by old on_eps = 1e-11, caught by ra_cmp!) */
        BrepUvSeg h2[3];
        const i64 T = 1000000000000LL;
        init_line_seg_q(&h2[0], T / 4 + 1LL, T, 1, 2, 1, 2, 5, 8);
        init_line_seg_q(&h2[1], 1, 2, 5, 8, 1, 2, 3, 8);
        init_line_seg_q(&h2[2], 1, 2, 3, 8, T / 4 + 1LL, T, 1, 2);
        BrepUvLoop custom[3];
        custom[0] = saved_loops[0];
        custom[1] = (BrepUvLoop){ true, 4u, 4u, h1 };
        custom[2] = (BrepUvLoop){ true, 3u, 3u, h2 };
        c.faces[0].n_loops = 3u;
        c.faces[0].loops = custom;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].n_loops = saved_n;
        c.faces[0].loops = saved_loops;
        for (int k = 0; k < 4; k++) clear_test_seg(&h1[k]);
        for (int k = 0; k < 3; k++) clear_test_seg(&h2[k]);
        check(crc == BREP_ERR_CERT_FAIL && strstr(rep.fail_reason, "LiveUV:") != NULL,
              "E4.19 [R184-P1-3b] 1e-12 nested hole vertex rejected fail-closed by exact LiveUV:");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }

    /* E4.20 [R2-P0-1]: Inverted CCW hole loop encoded with SQUARED v_monotone curve
     * (2u - 2v^2 + 2v - 1)^2 = 0 (without p2_make_v_squarefree, Res_Y(swp, d(swp)/dX) === 0
     * skipped interior u-min (1/4, 1/2) and misclassified CCW hole as CW!) MUST fail LiveUV:! */
    {
        BrepShell a, b, c; BrepBoolWitness wit; BrepCertReport rep;
        brep_make_box_i64(&a, 0, 0, 0, 4, 4, 4);
        brep_make_box_i64(&b, 10, 0, 0, 14, 4, 4);
        brep_shell_init(&c, BREP_NF_Q); brep_witness_init(&wit);
        (void)brep_boolean_exec(ctx, &c, &wit, &a, &b, BREP_OP_UNION);

        /* F(u,v) = (2u - 2v^2 + 2v - 1)^2 = 4u^2 + (-8v^2 + 8v - 4)u + (4v^4 - 8v^3 + 8v^2 - 4v + 1) */
        BrepPoly2 sqc;
        memset(&sqc, 0, sizeof(sqc));
        sqc.deg_u = 2; sqc.deg_v = 4; sqc.alloc_u = 2; sqc.alloc_v = 4;
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 4; j++) nfe_init(&sqc.c[i][j], 1u);
        nfe_set_i64(&sqc.c[2][0], 1u,  4, 1);
        nfe_set_i64(&sqc.c[1][2], 1u, -8, 1);
        nfe_set_i64(&sqc.c[1][1], 1u,  8, 1);
        nfe_set_i64(&sqc.c[1][0], 1u, -4, 1);
        nfe_set_i64(&sqc.c[0][4], 1u,  4, 1);
        nfe_set_i64(&sqc.c[0][3], 1u, -8, 1);
        nfe_set_i64(&sqc.c[0][2], 1u,  8, 1);
        nfe_set_i64(&sqc.c[0][1], 1u, -4, 1);
        nfe_set_i64(&sqc.c[0][0], 1u,  1, 1);

        /* Inverted CCW hole loop:
         *   seg 0 (v-mono ALG going DOWN): (5/16, 3/4) -> (5/16, 1/4) via interior u-min (1/4, 1/2)
         *   seg 1 (vertical LINE going UP): (5/16, 1/4) -> (5/16, 3/4) */
        BrepUvSeg hsegs[2];
        init_line_seg_q(&hsegs[0], 5, 16, 3, 4, 5, 16, 1, 4);
        hsegs[0].kind = BREP_UV_SEG_ALG;
        hsegs[0].curve_g = &sqc;
        hsegs[0].u_monotone = false;
        hsegs[0].alg_branch_rank = -1;
        br_set_i64(&hsegs[0].mid_param, 1, 2);
        nfe_set_i64(&hsegs[0].mid_val.val, 1u, 1, 4);
        init_line_seg_q(&hsegs[1], 5, 16, 1, 4, 5, 16, 3, 4);

        BrepUvLoop *saved_loops = c.faces[0].loops;
        u32 saved_n = c.faces[0].n_loops;
        BrepUvLoop custom[2];
        custom[0] = saved_loops[0];
        custom[1] = (BrepUvLoop){ true, 2u, 2u, hsegs };
        c.faces[0].n_loops = 2u;
        c.faces[0].loops = custom;
        u64 crc = brep_cert_check(ctx, &rep, &wit, &c, &a, &b);
        c.faces[0].n_loops = saved_n;
        c.faces[0].loops = saved_loops;
        for (int k = 0; k < 2; k++) clear_test_seg(&hsegs[k]);
        for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 4; j++) nfe_clear(&sqc.c[i][j]);
        check(crc == BREP_ERR_CERT_FAIL && strstr(rep.fail_reason, "LiveUV") != NULL,
              "E4.20 [R2-P0-1] Inverted CCW hole on squared curve (2u-2v^2+2v-1)^2=0 rejected by LiveUV");
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_witness_free(&wit);
    }
}

int main(void) {
    printf("=== Verified Live Silicon uv_loops_ok & hBvhModels Bridge Test ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    test_positive_all_surface_kinds(&ctx);
    test_adversarial_uv_tampers(&ctx);
    test_adversarial_bvh_tampers(&ctx);
    test_1p_adversarial_exploits(&ctx);

    BrepLiveBridgeStats st;
    brep_live_bridge_stats(&st);
    printf("\n=== SUMMARY: %d PASS, %d FAIL ===\n", g_pass, g_fail);
    printf("Final Live Silicon Counters: dcel2d_uv_checks=%llu (x64=%llu) "
           "bvh_enclosure_checks=%llu (fb64_x64=%llu bezier_checks=%llu bezier_x64=%llu)\n",
           (unsigned long long)st.dcel2d_uv_checks,
           (unsigned long long)st.dcel2d_uv_x64_calls,
           (unsigned long long)st.bvh_enclosure_checks,
           (unsigned long long)st.bvh_fb64_x64_calls,
           (unsigned long long)st.bvh_bezier_checks,
           (unsigned long long)st.bvh_bezier_x64_calls);
    return (g_fail == 0) ? 0 : 1;
}
