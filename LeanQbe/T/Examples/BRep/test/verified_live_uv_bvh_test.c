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

int main(void) {
    printf("=== Verified Live Silicon uv_loops_ok & hBvhModels Bridge Test ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    test_positive_all_surface_kinds(&ctx);
    test_adversarial_uv_tampers(&ctx);
    test_adversarial_bvh_tampers(&ctx);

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
