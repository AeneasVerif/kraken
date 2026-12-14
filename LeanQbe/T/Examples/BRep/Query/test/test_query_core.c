/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 */
#include "../../runtime/brep_exact_core.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg)                                                       \
    do {                                                                       \
        if (cond) {                                                            \
            g_pass++;                                                          \
        } else {                                                               \
            g_fail++;                                                          \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));  \
        }                                                                      \
    } while (0)

static bool nfe_eq_i64(const BrepNumField *nf, const BrepNfElem *a, i64 num, i64 den) {
    BrepNfElem b, diff;
    nfe_init(&b, nf->deg);
    nfe_init(&diff, nf->deg);
    nfe_set_i64(&b, nf->deg, num, den);
    nfe_sub(&diff, nf, a, &b);
    bool eq = nfe_is_zero(&diff);
    nfe_clear(&b);
    nfe_clear(&diff);
    return eq;
}

static bool nfe_eq(const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b) {
    BrepNfElem diff;
    nfe_init(&diff, nf->deg);
    nfe_sub(&diff, nf, a, b);
    bool eq = nfe_is_zero(&diff);
    nfe_clear(&diff);
    return eq;
}

static bool v3_eq_i64(const BrepNumField *nf, const BrepVec3Nf *v, i64 x, i64 y, i64 z) {
    return nfe_eq_i64(nf, &v->x, x, 1) &&
           nfe_eq_i64(nf, &v->y, y, 1) &&
           nfe_eq_i64(nf, &v->z, z, 1);
}

static void check_minpoly_bracket_quad(const BrepNumField *nf, u64 d_val) {
    BrepBigRat lo2, hi2, dr;
    br_init(&lo2); br_init(&hi2); br_init(&dr);
    br_mul(&lo2, &nf->theta_lo, &nf->theta_lo);
    br_mul(&hi2, &nf->theta_hi, &nf->theta_hi);
    br_set_i64(&dr, (i64)d_val, 1);
    CHECK(br_cmp(&lo2, &dr) < 0, "quad theta_lo^2 < d");
    CHECK(br_cmp(&hi2, &dr) > 0, "quad theta_hi^2 > d");
    br_clear(&lo2); br_clear(&hi2); br_clear(&dr);
}

static i32 eval_minpoly_rat_sgn(const BrepNumField *nf, const BrepBigRat *q) {
    BrepBigRat acc, tmp;
    br_init(&acc); br_init(&tmp);
    br_set_i64(&acc, nf->minpoly[nf->deg], 1);
    for (i32 i = (i32)nf->deg - 1; i >= 0; i--) {
        br_mul(&acc, &acc, q);
        br_set_i64(&tmp, nf->minpoly[i], 1);
        br_add(&acc, &acc, &tmp);
    }
    i32 s = acc.num.sign;
    br_clear(&acc); br_clear(&tmp);
    return s;
}

/* ============================================================================
 * TEST 1: Square-free factorization & Dynamic Q(sqrt(d)) (d = 5, 7, 13, 20->5)
 * ============================================================================ */
static void test_quad_d(void) {
    printf("=== Test 1: brep_squarefree_part & BREP_NF_QUAD_D ===\n");
    u64 sq = 0;
    CHECK(brep_squarefree_part(20ULL, &sq) == 5ULL && sq == 2ULL, "sf(20) == 5, sq == 2");
    CHECK(brep_squarefree_part(72ULL, &sq) == 2ULL && sq == 6ULL, "sf(72) == 2, sq == 6");
    CHECK(brep_squarefree_part(500ULL, &sq) == 5ULL && sq == 10ULL, "sf(500) == 5, sq == 10");
    CHECK(brep_squarefree_part(1ULL, &sq) == 1ULL && sq == 1ULL, "sf(1) == 1, sq == 1");
    CHECK(brep_squarefree_part(9ULL, &sq) == 1ULL && sq == 3ULL, "sf(9) == 1, sq == 3");
    CHECK(brep_squarefree_part(999983ULL * 999983ULL, &sq) == 1ULL && sq == 999983ULL,
          "sf(p^2) for large prime");

    /* Canonical mapping checks */
    BrepNumField nf_q, nf_2, nf_3, nf_20;
    nf_init_quad_d(&nf_q, 9ULL);
    nf_init_quad_d(&nf_2, 8ULL);
    nf_init_quad_d(&nf_3, 12ULL);
    nf_init_quad_d(&nf_20, 20ULL);
    CHECK(nf_q.kind == BREP_NF_Q && nf_q.deg == 1u && nf_q.quad_d == 0ULL, "quad_d(9) -> Q");
    CHECK(nf_2.kind == BREP_NF_SQRT2 && nf_2.deg == 2u && nf_2.quad_d == 2ULL, "quad_d(8) -> SQRT2");
    CHECK(nf_3.kind == BREP_NF_SQRT3 && nf_3.deg == 2u && nf_3.quad_d == 3ULL, "quad_d(12) -> SQRT3");
    CHECK(nf_20.kind == BREP_NF_QUAD_D && nf_20.deg == 2u && nf_20.quad_d == 5ULL, "quad_d(20) -> QUAD_D(5)");
    nf_clear_field(&nf_q); nf_clear_field(&nf_2); nf_clear_field(&nf_3); nf_clear_field(&nf_20);

    const u64 ds[3] = { 5ULL, 7ULL, 13ULL };
    for (int idx = 0; idx < 3; idx++) {
        u64 dv = ds[idx];
        BrepNumField nf;
        nf_init_quad_d(&nf, dv);
        CHECK(nf.kind == BREP_NF_QUAD_D && nf.deg == 2u && nf.quad_d == dv && nf.quad_d2 == 0ULL,
              "quad_d metadata");
        CHECK(nf.minpoly[0] == -(i64)dv && nf.minpoly[1] == 0 && nf.minpoly[2] == 1,
              "quad_d minpoly");
        check_minpoly_bracket_quad(&nf, dv);

        BrepNfElem a, b, sum, diff, prod, inv_a, check1, sd, sd2;
        nfe_init(&a, 2); nfe_init(&b, 2); nfe_init(&sum, 2); nfe_init(&diff, 2);
        nfe_init(&prod, 2); nfe_init(&inv_a, 2); nfe_init(&check1, 2);
        nfe_init(&sd, 2); nfe_init(&sd2, 2);

        nfe_set_sqrt_d(&sd, &nf, dv);
        nfe_mul(&sd2, &nf, &sd, &sd);
        CHECK(nfe_eq_i64(&nf, &sd2, (i64)dv, 1), "sqrt(d)^2 == d");

        /* a = 3/2 - (5/7)*sqrt(d), b = -4 + 3*sqrt(d) */
        br_set_i64(&a.c[0], 3, 2); br_set_i64(&a.c[1], -5, 7);
        br_set_i64(&b.c[0], -4, 1); br_set_i64(&b.c[1], 3, 1);
        nfe_add(&sum, &nf, &a, &b);
        nfe_sub(&diff, &nf, &sum, &b);
        CHECK(nfe_eq(&nf, &diff, &a), "(a + b) - b == a");

        nfe_inv(&inv_a, &nf, &a);
        nfe_mul(&check1, &nf, &a, &inv_a);
        CHECK(nfe_eq_i64(&nf, &check1, 1, 1), "a * inv(a) == 1 in QUAD_D");

        nfe_div(&prod, &nf, &b, &a);
        nfe_mul(&check1, &nf, &prod, &a);
        CHECK(nfe_eq(&nf, &check1, &b), "(b / a) * a == b in QUAD_D");

        /* Check sqrt(4*d) = 2*sqrt(d) inside QUAD_D(d) */
        nfe_set_sqrt_d(&sd, &nf, 4ULL * dv);
        nfe_mul(&sd2, &nf, &sd, &sd);
        CHECK(nfe_eq_i64(&nf, &sd2, (i64)(4ULL * dv), 1), "sqrt(4*d)^2 == 4*d");

        nfe_clear(&a); nfe_clear(&b); nfe_clear(&sum); nfe_clear(&diff);
        nfe_clear(&prod); nfe_clear(&inv_a); nfe_clear(&check1);
        nfe_clear(&sd); nfe_clear(&sd2);
        nf_clear_field(&nf);
    }

    /* High-cancellation exact sign test in Q(sqrt(5)): Lucas/Fibonacci L_60^2 - 5*F_60^2 = +4,
     * L_59^2 - 5*F_59^2 = -4 (relative gap ~3e-13, forces exact closed-form nfe_sgn!) */
    BrepNumField nf5;
    nf_init_quad_d(&nf5, 5ULL);
    BrepNfElem e_pos, e_neg;
    nfe_init(&e_pos, 2); nfe_init(&e_neg, 2);
    /* L_60 = 3461452808002, F_60 = 1548008755920 */
    br_set_i64(&e_pos.c[0], 3461452808002LL, 1);
    br_set_i64(&e_pos.c[1], -1548008755920LL, 1);
    CHECK(nfe_sgn(&nf5, &e_pos) == +1, "exact nfe_sgn(L_60 - F_60*sqrt(5)) == +1");
    /* L_59 = 2139295485798, F_59 = 956722026041 */
    br_set_i64(&e_neg.c[0], 2139295485798LL, 1);
    br_set_i64(&e_neg.c[1], -956722026041LL, 1);
    CHECK(nfe_sgn(&nf5, &e_neg) == -1, "exact nfe_sgn(L_59 - F_59*sqrt(5)) == -1");
    nfe_clear(&e_pos); nfe_clear(&e_neg);
    nf_clear_field(&nf5);
}

/* ============================================================================
 * TEST 2: BREP_NF_BIQUAD ((2,5), (3,7)) + Live Boolean UNION/DIFF + STEP
 * ============================================================================ */
static void test_biquad_and_live_boolean(void) {
    printf("=== Test 2: BREP_NF_BIQUAD & Live Boolean UNION/DIFF ===\n");

    /* Canonical sort & SQRT2_SQRT3 mapping */
    BrepNumField nf23;
    nf_init_biquad(&nf23, 3ULL, 2ULL);
    CHECK(nf23.kind == BREP_NF_SQRT2_SQRT3 && nf23.quad_d == 2ULL && nf23.quad_d2 == 3ULL,
          "biquad(3,2) -> SQRT2_SQRT3");
    nf_clear_field(&nf23);

    const u64 pairs[2][2] = { { 2ULL, 5ULL }, { 3ULL, 7ULL } };
    for (int pi = 0; pi < 2; pi++) {
        u64 d1 = pairs[pi][0], d2 = pairs[pi][1];
        BrepNumField nf, nf1, nf2;
        nf_init_biquad(&nf, d2, d1); /* reversed order tests canonical sort! */
        nf_init_quad_d(&nf1, d1);
        nf_init_quad_d(&nf2, d2);

        CHECK(nf.kind == BREP_NF_BIQUAD && nf.deg == 4u && nf.quad_d == d1 && nf.quad_d2 == d2,
              "biquad canonical sort & metadata");
        CHECK(eval_minpoly_rat_sgn(&nf, &nf.theta_lo) < 0 &&
              eval_minpoly_rat_sgn(&nf, &nf.theta_hi) > 0,
              "biquad certified isolating bracket");

        BrepNfElem s1, s2, s3, sq, sum_th, th, prod12;
        nfe_init(&s1, 4); nfe_init(&s2, 4); nfe_init(&s3, 4);
        nfe_init(&sq, 4); nfe_init(&sum_th, 4); nfe_init(&th, 4); nfe_init(&prod12, 4);

        nfe_set_sqrt_d(&s1, &nf, d1);
        nfe_set_sqrt_d(&s2, &nf, d2);
        nfe_set_sqrt_d(&s3, &nf, d1 * d2);
        nfe_set_i64(&th, 4, 0, 1); br_set_i64(&th.c[1], 1, 1);

        nfe_mul(&sq, &nf, &s1, &s1); CHECK(nfe_eq_i64(&nf, &sq, (i64)d1, 1), "biquad s1^2 == d1");
        nfe_mul(&sq, &nf, &s2, &s2); CHECK(nfe_eq_i64(&nf, &sq, (i64)d2, 1), "biquad s2^2 == d2");
        nfe_mul(&sq, &nf, &s3, &s3); CHECK(nfe_eq_i64(&nf, &sq, (i64)(d1 * d2), 1), "biquad s3^2 == d1*d2");
        nfe_add(&sum_th, &nf, &s1, &s2); CHECK(nfe_eq(&nf, &sum_th, &th), "s1 + s2 == theta");
        nfe_mul(&prod12, &nf, &s1, &s2); CHECK(nfe_eq(&nf, &prod12, &s3), "s1 * s2 == sqrt(d1*d2)");
        CHECK(nfe_sgn(&nf, &s1) == +1 && nfe_sgn(&nf, &s2) == +1 && nfe_sgn(&nf, &s3) == +1,
              "biquad positive radicals");

        /* Embedding from Q(sqrt(d1)) and Q(sqrt(d2)) into BIQUAD(d1, d2) */
        BrepNfElem q1, q2, e1, e2, prod_e, expected;
        nfe_init(&q1, 2); nfe_init(&q2, 2);
        nfe_init(&e1, 4); nfe_init(&e2, 4); nfe_init(&prod_e, 4); nfe_init(&expected, 4);
        br_set_i64(&q1.c[0], 3, 2); br_set_i64(&q1.c[1], -5, 3);
        br_set_i64(&q2.c[0], -7, 4); br_set_i64(&q2.c[1], 2, 5);
        CHECK(nfe_embed_field(&e1, &nf, &q1, &nf1), "embed Q(sqrt(d1)) -> BIQUAD");
        CHECK(nfe_embed_field(&e2, &nf, &q2, &nf2), "embed Q(sqrt(d2)) -> BIQUAD");
        CHECK(fabs(nfe_to_double(&nf, &e1) - nfe_to_double(&nf1, &q1)) < 1e-13, "embed1 value");
        CHECK(fabs(nfe_to_double(&nf, &e2) - nfe_to_double(&nf2, &q2)) < 1e-13, "embed2 value");

        /* Inverse check on dense degree-4 element */
        BrepNfElem a, inv_a, one_chk;
        nfe_init(&a, 4); nfe_init(&inv_a, 4); nfe_init(&one_chk, 4);
        br_set_i64(&a.c[0], 5, 3);
        br_set_i64(&a.c[1], -2, 7);
        br_set_i64(&a.c[2], 11, 5);
        br_set_i64(&a.c[3], -3, 2);
        nfe_inv(&inv_a, &nf, &a);
        nfe_mul(&one_chk, &nf, &a, &inv_a);
        CHECK(nfe_eq_i64(&nf, &one_chk, 1, 1), "dense BIQUAD a * inv(a) == 1");

        /* Near-zero sign test forcing exact two-level squaring in BIQUAD!
         * Construct rational q within ~1e-14 of theta = sqrt(d1) + sqrt(d2). */
        double th_d = sqrt((double)d1) + sqrt((double)d2);
        i64 num_lo = (i64)floor(th_d * 1e14);
        BrepNfElem tiny_pos, tiny_neg, r_lo, r_hi;
        nfe_init(&tiny_pos, 4); nfe_init(&tiny_neg, 4);
        nfe_init(&r_lo, 4); nfe_init(&r_hi, 4);
        nfe_set_i64(&r_lo, 4, num_lo, 100000000000000LL);
        nfe_set_i64(&r_hi, 4, num_lo + 1, 100000000000000LL);
        nfe_sub(&tiny_pos, &nf, &th, &r_lo);
        nfe_sub(&tiny_neg, &nf, &th, &r_hi);
        CHECK(nfe_sgn(&nf, &tiny_pos) == +1, "BIQUAD exact nfe_sgn(theta - floor_1e14) == +1");
        CHECK(nfe_sgn(&nf, &tiny_neg) == -1, "BIQUAD exact nfe_sgn(theta - ceil_1e14) == -1");

        nfe_clear(&tiny_pos); nfe_clear(&tiny_neg); nfe_clear(&r_lo); nfe_clear(&r_hi);
        nfe_clear(&a); nfe_clear(&inv_a); nfe_clear(&one_chk);
        nfe_clear(&q1); nfe_clear(&q2); nfe_clear(&e1); nfe_clear(&e2);
        nfe_clear(&prod_e); nfe_clear(&expected);
        nfe_clear(&s1); nfe_clear(&s2); nfe_clear(&s3); nfe_clear(&sq);
        nfe_clear(&sum_th); nfe_clear(&th); nfe_clear(&prod12);
        nf_clear_field(&nf); nf_clear_field(&nf1); nf_clear_field(&nf2);
    }

    /* Field join tests (success + fail-closed degree > 4) */
    BrepNumField nf2, nf5, nf7, nf10, nf25, nf37, joined;
    nf_init_quad_d(&nf2, 2ULL);
    nf_init_quad_d(&nf5, 5ULL);
    nf_init_quad_d(&nf7, 7ULL);
    nf_init_quad_d(&nf10, 10ULL);
    nf_init_biquad(&nf25, 2ULL, 5ULL);
    nf_init_biquad(&nf37, 3ULL, 7ULL);

    CHECK(nf_join_fields(&joined, &nf2, &nf5) && nf_fields_equal(&joined, &nf25),
          "join(Q(sqrt2), Q(sqrt5)) == BIQUAD(2,5)");
    nf_clear_field(&joined);
    CHECK(nf_join_fields(&joined, &nf10, &nf25) && nf_fields_equal(&joined, &nf25),
          "join(Q(sqrt10), BIQUAD(2,5)) == BIQUAD(2,5)");
    nf_clear_field(&joined);
    CHECK(!nf_join_fields(&joined, &nf7, &nf25),
          "join(Q(sqrt7), BIQUAD(2,5)) fails closed (deg 8)");
    CHECK(!nf_join_fields(&joined, &nf25, &nf37),
          "join(BIQUAD(2,5), BIQUAD(3,7)) fails closed (deg 16)");

    /* LIVE BOOLEAN UNION & DIFF: Q(sqrt(2)) cylinder + Q(sqrt(5)) extruded polygon -> BIQUAD(2, 5)! */
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);

    BrepShell sh_cyl, sh_poly, sh_union, sh_diff;
    BrepNfElem cx, cy, z0, z1, r;
    nfe_init(&cx, 2); nfe_init(&cy, 2); nfe_init(&z0, 2); nfe_init(&z1, 2); nfe_init(&r, 2);
    nfe_set_sqrt_d(&cx, &nf2, 2ULL); /* cx = sqrt(2) */
    nfe_set_i64(&cy, 2, 0, 1);
    nfe_set_i64(&z0, 2, 0, 1);
    nfe_set_i64(&z1, 2, 10, 1);
    /* r = 2*sqrt(2) ~ 2.828 */
    nfe_set_sqrt_d(&r, &nf2, 8ULL);
    CHECK(brep_make_cyl_z_nf_elem(&sh_cyl, &nf2, &cx, &cy, &z0, &z1, &r) == BREP_OK,
          "make_cyl_z_nf_elem in Q(sqrt(2))");
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);

    /* Extruded polygon in Q(sqrt(5)): pentagon overlapping cylinder, z in [0, 6] */
    BrepNfElem px[4], py[4], pz0, pz1, s5, two, neg_s5, three_s5;
    nfe_init(&s5, 2); nfe_init(&two, 2); nfe_init(&neg_s5, 2); nfe_init(&three_s5, 2);
    nfe_init(&pz0, 2); nfe_init(&pz1, 2);
    nfe_set_sqrt_d(&s5, &nf5, 5ULL);
    nfe_set_i64(&two, 2, 2, 1);
    nfe_neg(&neg_s5, &s5);
    nfe_set_sqrt_d(&three_s5, &nf5, 45ULL); /* 3*sqrt(5) ~ 6.708 */
    for (int i = 0; i < 4; i++) { nfe_init(&px[i], 2); nfe_init(&py[i], 2); }
    /* CCW trapezoid: (0, -sqrt(5)) -> (3*sqrt(5), -sqrt(5)) -> (2*sqrt(5), sqrt(5)) -> (0, sqrt(5)) */
    nfe_set_i64(&px[0], 2, 0, 1);       nfe_copy(&py[0], &neg_s5);
    nfe_copy(&px[1], &three_s5);        nfe_copy(&py[1], &neg_s5);
    nfe_set_sqrt_d(&px[2], &nf5, 20ULL); nfe_copy(&py[2], &s5);
    nfe_set_i64(&px[3], 2, 0, 1);       nfe_copy(&py[3], &s5);
    nfe_set_i64(&pz0, 2, 0, 1);
    nfe_set_i64(&pz1, 2, 6, 1);
    CHECK(brep_make_extruded_poly_z_nf(&sh_poly, &nf5, px, py, 4u, &pz0, &pz1) == BREP_OK,
          "make_extruded_poly_z_nf in Q(sqrt(5))");
    for (int i = 0; i < 4; i++) { nfe_clear(&px[i]); nfe_clear(&py[i]); }
    nfe_clear(&pz0); nfe_clear(&pz1); nfe_clear(&s5); nfe_clear(&two);
    nfe_clear(&neg_s5); nfe_clear(&three_s5);

    /* UNION */
    BrepBoolWitness wit_u;
    BrepCertReport rep_u;
    CHECK(brep_boolean_exec(&ctx, &sh_union, &wit_u, &sh_cyl, &sh_poly, BREP_OP_UNION) == BREP_OK,
          "BIQUAD(2,5) UNION exec");
    CHECK(sh_union.nf.kind == BREP_NF_BIQUAD && sh_union.nf.quad_d == 2ULL && sh_union.nf.quad_d2 == 5ULL,
          "UNION output promoted to BIQUAD(2,5)");
    CHECK(brep_cert_check(&ctx, &rep_u, &wit_u, &sh_union, &sh_cyl, &sh_poly) == BREP_OK,
          "BIQUAD(2,5) UNION brep_cert_check == BREP_OK");
    if (rep_u.status != BREP_OK) fprintf(stderr, "  UNION cert fail: %s\n", rep_u.fail_reason);

    const char *step_u = "/tmp/track2_biquad_union.step";
    BrepStepVerifyReport srep_u;
    CHECK(brep_export_step(&sh_union, step_u) == BREP_OK, "BIQUAD(2,5) UNION STEP export");
    CHECK(brep_verify_step_watertight(step_u, &sh_union, &srep_u) == BREP_OK,
          "BIQUAD(2,5) UNION STEP watertight");
    if (!srep_u.ok) fprintf(stderr, "  UNION STEP fail: %s\n", srep_u.fail_reason);
    unlink(step_u);

    /* DIFF */
    BrepBoolWitness wit_d;
    BrepCertReport rep_d;
    CHECK(brep_boolean_exec(&ctx, &sh_diff, &wit_d, &sh_cyl, &sh_poly, BREP_OP_DIFFERENCE) == BREP_OK,
          "BIQUAD(2,5) DIFF exec");
    CHECK(brep_cert_check(&ctx, &rep_d, &wit_d, &sh_diff, &sh_cyl, &sh_poly) == BREP_OK,
          "BIQUAD(2,5) DIFF brep_cert_check == BREP_OK");
    if (rep_d.status != BREP_OK) fprintf(stderr, "  DIFF cert fail: %s\n", rep_d.fail_reason);

    const char *step_d = "/tmp/track2_biquad_diff.step";
    BrepStepVerifyReport srep_d;
    CHECK(brep_export_step(&sh_diff, step_d) == BREP_OK, "BIQUAD(2,5) DIFF STEP export");
    CHECK(brep_verify_step_watertight(step_d, &sh_diff, &srep_d) == BREP_OK,
          "BIQUAD(2,5) DIFF STEP watertight");
    if (!srep_d.ok) fprintf(stderr, "  DIFF STEP fail: %s\n", srep_d.fail_reason);
    unlink(step_d);

    /* Volume conservation identity: Vol(A U B) - Vol(B) == Vol(A \ B) */
    double vol_b = brep_shell_exact_volume(&sh_poly);
    double vol_u = brep_shell_exact_volume(&sh_union);
    double vol_d = brep_shell_exact_volume(&sh_diff);
    CHECK(fabs((vol_u - vol_b) - vol_d) < 1e-2, "BIQUAD(2,5) volume identity Vol(A U B) - Vol(B) == Vol(A \\ B)");

    /* Fail-closed degree > 4 Boolean: BIQUAD(2,5) + QUAD_D(7) -> BREP_ERR_UNSUPPORTED */
    BrepShell sh_box7, sh_bad;
    BrepNfElem bx0, by0, bz0, bx1, by1, bz1;
    nfe_init(&bx0, 2); nfe_init(&by0, 2); nfe_init(&bz0, 2);
    nfe_init(&bx1, 2); nfe_init(&by1, 2); nfe_init(&bz1, 2);
    nfe_set_i64(&bx0, 2, 0, 1); nfe_set_i64(&by0, 2, 0, 1); nfe_set_i64(&bz0, 2, 0, 1);
    nfe_set_sqrt_d(&bx1, &nf7, 7ULL); nfe_set_i64(&by1, 2, 2, 1); nfe_set_i64(&bz1, 2, 2, 1);
    CHECK(brep_make_box_nf(&sh_box7, &nf7, &bx0, &by0, &bz0, &bx1, &by1, &bz1) == BREP_OK,
          "make_box_nf in Q(sqrt(7))");
    CHECK(brep_boolean_exec(&ctx, &sh_bad, NULL, &sh_union, &sh_box7, BREP_OP_UNION) == BREP_ERR_UNSUPPORTED,
          "degree > 4 Boolean fails closed with BREP_ERR_UNSUPPORTED");
    brep_shell_free(&sh_bad);
    brep_shell_free(&sh_box7);
    nfe_clear(&bx0); nfe_clear(&by0); nfe_clear(&bz0);
    nfe_clear(&bx1); nfe_clear(&by1); nfe_clear(&bz1);

    brep_witness_free(&wit_u); brep_witness_free(&wit_d);
    brep_shell_free(&sh_cyl); brep_shell_free(&sh_poly);
    brep_shell_free(&sh_union); brep_shell_free(&sh_diff);
    nf_clear_field(&nf2); nf_clear_field(&nf5); nf_clear_field(&nf7);
    nf_clear_field(&nf10); nf_clear_field(&nf25); nf_clear_field(&nf37);
}

/* ============================================================================
 * TEST 3: Dynamic-Field Primitives (Box, Poly, Cyl, Countersink Frustum Cone)
 * ============================================================================ */
static void test_dynamic_primitives(void) {
    printf("=== Test 3: Dynamic-Field Primitives over Q(sqrt(5)) ===\n");
    BrepNumField nf5;
    nf_init_quad_d(&nf5, 5ULL);

    /* 3a. Box over Q(sqrt(5)): [0, sqrt(5)] x [0, 2*sqrt(5)] x [0, 3] => Vol = 30 */
    BrepShell sh_box;
    BrepNfElem x0, y0, z0, x1, y1, z1;
    nfe_init(&x0, 2); nfe_init(&y0, 2); nfe_init(&z0, 2);
    nfe_init(&x1, 2); nfe_init(&y1, 2); nfe_init(&z1, 2);
    nfe_set_i64(&x0, 2, 0, 1); nfe_set_i64(&y0, 2, 0, 1); nfe_set_i64(&z0, 2, 0, 1);
    nfe_set_sqrt_d(&x1, &nf5, 5ULL);
    nfe_set_sqrt_d(&y1, &nf5, 20ULL);
    nfe_set_i64(&z1, 2, 3, 1);
    CHECK(brep_make_box_nf(&sh_box, &nf5, &x0, &y0, &z0, &x1, &y1, &z1) == BREP_OK, "make_box_nf Q(sqrt5)");
    CHECK(fabs(brep_shell_exact_volume(&sh_box) - 30.0) < 1e-6, "box_nf Q(sqrt5) exact volume == 30");
    brep_shell_free(&sh_box);
    nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&z0);
    nfe_clear(&x1); nfe_clear(&y1); nfe_clear(&z1);

    /* 3b. Countersink Frustum Cone over Q(sqrt(5)): r0 = sqrt(5), r1 = 2*sqrt(5), z0 = 0, z1 = 6
     * Exact volume = (pi / 3) * 6 * (5 + 10 + 20) = 70 * pi */
    BrepShell sh_frustum;
    BrepNfElem cx, cy, cz0, cz1, r0, r1;
    nfe_init(&cx, 2); nfe_init(&cy, 2); nfe_init(&cz0, 2); nfe_init(&cz1, 2);
    nfe_init(&r0, 2); nfe_init(&r1, 2);
    nfe_set_sqrt_d(&cx, &nf5, 5ULL);
    nfe_set_i64(&cy, 2, 0, 1);
    nfe_set_i64(&cz0, 2, 0, 1);
    nfe_set_i64(&cz1, 2, 6, 1);
    nfe_set_sqrt_d(&r0, &nf5, 5ULL);
    nfe_set_sqrt_d(&r1, &nf5, 20ULL);
    CHECK(brep_make_cone_z_nf_elem(&sh_frustum, &nf5, &cx, &cy, &cz0, &cz1, &r0, &r1) == BREP_OK,
          "make_cone_z_nf_elem countersink frustum Q(sqrt5)");
    CHECK(sh_frustum.n_faces == 6u && sh_frustum.n_sheets == 1u && sh_frustum.sheets[0].genus == 0,
          "countersink frustum topology (6 faces, 1 sheet, genus 0)");
    double exp_vol = 70.0 * 3.14159265358979323846;
    double got_vol = brep_shell_exact_volume(&sh_frustum);
    CHECK(fabs(got_vol - exp_vol) < 1e-2, "countersink frustum volume == 70*pi");

    const char *step_f = "/tmp/track2_frustum.step";
    BrepStepVerifyReport srep;
    CHECK(brep_export_step(&sh_frustum, step_f) == BREP_OK, "countersink frustum STEP export");
    CHECK(brep_verify_step_watertight(step_f, &sh_frustum, &srep) == BREP_OK,
          "countersink frustum STEP watertight");
    unlink(step_f);
    brep_shell_free(&sh_frustum);

    /* 3c. Narrowing frustum (r0 > r1 > 0) and pointed cone (r0 > 0, r1 == 0) */
    BrepShell sh_narrow, sh_pointed;
    CHECK(brep_make_cone_z_nf_elem(&sh_narrow, &nf5, &cx, &cy, &cz0, &cz1, &r1, &r0) == BREP_OK,
          "narrowing frustum Q(sqrt5)");
    CHECK(fabs(brep_shell_exact_volume(&sh_narrow) - exp_vol) < 1e-2,
          "narrowing frustum volume == 70*pi");
    nfe_set_i64(&r1, 2, 0, 1);
    CHECK(brep_make_cone_z_nf_elem(&sh_pointed, &nf5, &cx, &cy, &cz0, &cz1, &r0, &r1) == BREP_OK,
          "pointed cone Q(sqrt5)");
    CHECK(sh_pointed.n_faces == 5u && sh_pointed.n_sheets == 1u && sh_pointed.sheets[0].genus == 0,
          "pointed cone topology (5 faces, 1 sheet, genus 0)");
    double exp_cone_vol = (3.14159265358979323846 / 3.0) * 6.0 * 5.0; /* 10*pi */
    CHECK(fabs(brep_shell_exact_volume(&sh_pointed) - exp_cone_vol) < 1e-2,
          "pointed cone volume == 10*pi");

    brep_shell_free(&sh_narrow);
    brep_shell_free(&sh_pointed);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz0); nfe_clear(&cz1);
    nfe_clear(&r0); nfe_clear(&r1);
    nf_clear_field(&nf5);
}

/* ============================================================================
 * TEST 4: brep_query_extreme_planar_face (topFace(">Z") positive & tie reject)
 * ============================================================================ */
static void test_query_extreme_planar_face(void) {
    printf("=== Test 4: brep_query_extreme_planar_face ===\n");
    BrepShell b1, b2, twin;
    CHECK(brep_make_box_i64(&b1, 0, 0, 0, 10, 10, 20) == BREP_OK, "box1");
    CHECK(brep_make_box_i64(&b2, 20, 0, 0, 30, 10, 20) == BREP_OK, "box2");
    CHECK(brep_shell_assemble(&twin, &b1, &b2) == BREP_OK, "assemble twin boxes");

    BrepQueryFaceResult res;
    brep_query_face_result_init(&res, 1);
    CHECK(brep_query_extreme_planar_face(&b1, 0, 0, 1, true, &res) == BREP_OK,
          "topFace(>Z) single box == BREP_OK");
    CHECK(res.valid && v3_eq_i64(&b1.nf, &res.normal, 0, 0, 1) &&
          nfe_eq_i64(&b1.nf, &res.plane_d, 20, 1) && fabs(res.z_approx - 20.0) < 1e-12,
          "topFace(>Z) exact frame & z=20");

    /* Negative tie-rejection test: two equal-height boxes at z=20 */
    CHECK(brep_query_extreme_planar_face(&twin, 0, 0, 1, true, &res) == BREP_ERR_DEGENERATE,
          "topFace(>Z) tie-rejection (require_unique=true) fails closed");
    CHECK(!res.valid, "tie-rejected result has valid == false");
    /* With require_unique == false, tie succeeds */
    CHECK(brep_query_extreme_planar_face(&twin, 0, 0, 1, false, &res) == BREP_OK && res.valid,
          "topFace(>Z) tie allowed when require_unique=false");

    /* Sphere has no planar faces -> BREP_ERR_DEGENERATE */
    BrepShell sph;
    BrepNfElem s0, sr;
    nfe_init(&s0, 1); nfe_init(&sr, 1);
    nfe_set_i64(&s0, 1, 0, 1); nfe_set_i64(&sr, 1, 5, 1);
    CHECK(brep_make_sphere_nf(&sph, BREP_NF_Q, s0, s0, s0, sr) == BREP_OK, "sphere");
    CHECK(brep_query_extreme_planar_face(&sph, 0, 0, 1, true, &res) == BREP_ERR_DEGENERATE,
          "topFace(>Z) on sphere fails closed");
    nfe_clear(&s0); nfe_clear(&sr);
    brep_shell_free(&sph);

    /* Exact Q(sqrt(5)) top face test */
    BrepNumField nf5;
    nf_init_quad_d(&nf5, 5ULL);
    BrepShell b5;
    BrepNfElem x0, y0, z0, x1, y1, z1;
    nfe_init(&x0, 2); nfe_init(&y0, 2); nfe_init(&z0, 2);
    nfe_init(&x1, 2); nfe_init(&y1, 2); nfe_init(&z1, 2);
    nfe_set_i64(&x0, 2, 0, 1); nfe_set_i64(&y0, 2, 0, 1); nfe_set_i64(&z0, 2, 0, 1);
    nfe_set_i64(&x1, 2, 5, 1); nfe_set_i64(&y1, 2, 5, 1); nfe_set_sqrt_d(&z1, &nf5, 45ULL); /* 3*sqrt(5) */
    CHECK(brep_make_box_nf(&b5, &nf5, &x0, &y0, &z0, &x1, &y1, &z1) == BREP_OK, "box Q(sqrt5)");
    CHECK(brep_query_extreme_planar_face(&b5, 0, 0, 1, true, &res) == BREP_OK &&
          res.valid && nfe_eq(&nf5, &res.plane_d, &z1),
          "topFace(>Z) exact Q(sqrt5) plane_d == 3*sqrt(5)");
    nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&z0);
    nfe_clear(&x1); nfe_clear(&y1); nfe_clear(&z1);
    brep_shell_free(&b5);
    nf_clear_field(&nf5);

    brep_query_face_result_clear(&res);
    brep_shell_free(&b1); brep_shell_free(&b2); brep_shell_free(&twin);
}

/* ============================================================================
 * TEST 5: brep_query_touch_line (KissingPipes + Plane-Cyl + Plane-Cone + Edge + Neg)
 * ============================================================================ */
static void test_query_touch_line(void) {
    printf("=== Test 5: brep_query_touch_line ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);
    BrepNumField nfq;
    nf_init_field(&nfq, BREP_NF_Q);

    /* 5a. KissingPipes: CylZ((0,0), r=10, z=[0,20]) & CylZ((20,0), r=10, z=[0,20]) */
    BrepShell pipe1, pipe2, pipe_far;
    BrepNfElem c0, c20, c21, z0, z20, r10;
    nfe_init(&c0, 1); nfe_init(&c20, 1); nfe_init(&c21, 1);
    nfe_init(&z0, 1); nfe_init(&z20, 1); nfe_init(&r10, 1);
    nfe_set_i64(&c0, 1, 0, 1); nfe_set_i64(&c20, 1, 20, 1); nfe_set_i64(&c21, 1, 21, 1);
    nfe_set_i64(&z0, 1, 0, 1); nfe_set_i64(&z20, 1, 20, 1); nfe_set_i64(&r10, 1, 10, 1);
    CHECK(brep_make_cyl_z_nf_elem(&pipe1, &nfq, &c0, &c0, &z0, &z20, &r10) == BREP_OK, "pipe1");
    CHECK(brep_make_cyl_z_nf_elem(&pipe2, &nfq, &c20, &c0, &z0, &z20, &r10) == BREP_OK, "pipe2");
    CHECK(brep_make_cyl_z_nf_elem(&pipe_far, &nfq, &c21, &c0, &z0, &z20, &r10) == BREP_OK, "pipe_far");

    BrepQueryLineResult lres;
    brep_query_line_result_init(&lres, 1);
    CHECK(brep_query_touch_line(&ctx, &pipe1, &pipe2, &lres) == BREP_OK,
          "KissingPipes touch_line == BREP_OK");
    CHECK(lres.valid && lres.unique &&
          v3_eq_i64(&nfq, &lres.p0, 10, 0, 0) &&
          v3_eq_i64(&nfq, &lres.p1, 10, 0, 20) &&
          v3_eq_i64(&nfq, &lres.dir, 0, 0, 20),
          "KissingPipes exact contact line (10,0,0)..(10,0,20)");

    /* Negative test: disjoint pipes */
    CHECK(brep_query_touch_line(&ctx, &pipe1, &pipe_far, &lres) == BREP_ERR_DEGENERATE,
          "Disjoint pipes touch_line fails closed");
    CHECK(!lres.valid && !lres.unique, "Disjoint pipes valid==false, unique==false");

    /* 5b. Cross-field BIQUAD(2,5) kissing cylinders! */
    BrepNumField nf2, nf5, nf25;
    nf_init_quad_d(&nf2, 2ULL); nf_init_quad_d(&nf5, 5ULL); nf_init_biquad(&nf25, 2ULL, 5ULL);
    BrepShell c_a, c_b;
    BrepNfElem a0, az0, az1, ar, bx, b0, bz0, bz1, br;
    nfe_init(&a0, 2); nfe_init(&az0, 2); nfe_init(&az1, 2); nfe_init(&ar, 2);
    nfe_set_i64(&a0, 2, 0, 1); nfe_set_i64(&az0, 2, 0, 1); nfe_set_i64(&az1, 2, 10, 1);
    nfe_set_sqrt_d(&ar, &nf2, 2ULL);
    CHECK(brep_make_cyl_z_nf_elem(&c_a, &nf2, &a0, &a0, &az0, &az1, &ar) == BREP_OK, "cyl Q(sqrt2)");

    /* Second cylinder in BIQUAD(2,5) at cx = sqrt(2) + sqrt(5), r = sqrt(5), z in [2, 12] */
    nfe_init(&bx, 4); nfe_init(&b0, 4); nfe_init(&bz0, 4); nfe_init(&bz1, 4); nfe_init(&br, 4);
    nfe_set_i64(&bx, 4, 0, 1); br_set_i64(&bx.c[1], 1, 1); /* theta = sqrt(2) + sqrt(5) */
    nfe_set_i64(&b0, 4, 0, 1); nfe_set_i64(&bz0, 4, 2, 1); nfe_set_i64(&bz1, 4, 12, 1);
    nfe_set_sqrt_d(&br, &nf25, 5ULL);
    CHECK(brep_make_cyl_z_nf_elem(&c_b, &nf25, &bx, &b0, &bz0, &bz1, &br) == BREP_OK, "cyl BIQUAD(2,5)");

    CHECK(brep_query_touch_line(&ctx, &c_a, &c_b, &lres) == BREP_OK,
          "Cross-field Q(sqrt2)/BIQUAD(2,5) tangent cylinders == BREP_OK");
    BrepNfElem exp_s2; nfe_init(&exp_s2, 4); nfe_set_sqrt_d(&exp_s2, &nf25, 2ULL);
    CHECK(lres.valid && lres.unique &&
          nfe_eq(&nf25, &lres.p0.x, &exp_s2) && nfe_eq_i64(&nf25, &lres.p0.y, 0, 1) && nfe_eq_i64(&nf25, &lres.p0.z, 2, 1) &&
          nfe_eq(&nf25, &lres.p1.x, &exp_s2) && nfe_eq_i64(&nf25, &lres.p1.y, 0, 1) && nfe_eq_i64(&nf25, &lres.p1.z, 10, 1),
          "Cross-field tangent cylinders exact segment (sqrt2,0,2)..(sqrt2,0,10)");
    nfe_clear(&exp_s2);
    nfe_clear(&a0); nfe_clear(&az0); nfe_clear(&az1); nfe_clear(&ar);
    nfe_clear(&bx); nfe_clear(&b0); nfe_clear(&bz0); nfe_clear(&bz1); nfe_clear(&br);
    brep_shell_free(&c_a); brep_shell_free(&c_b);
    nf_clear_field(&nf2); nf_clear_field(&nf5); nf_clear_field(&nf25);

    /* 5c. Plane-Cylinder tangency: Box [0,10]^3 & CylZ((15,5), r=5, z=[2,8]) -> (10,5,2)..(10,5,8) */
    BrepShell box_t, cyl_t;
    CHECK(brep_make_box_i64(&box_t, 0, 0, 0, 10, 10, 10) == BREP_OK, "box_t");
    BrepNfElem tcx, tcy, tz0, tz1, tr5;
    nfe_init(&tcx, 1); nfe_init(&tcy, 1); nfe_init(&tz0, 1); nfe_init(&tz1, 1); nfe_init(&tr5, 1);
    nfe_set_i64(&tcx, 1, 15, 1); nfe_set_i64(&tcy, 1, 5, 1);
    nfe_set_i64(&tz0, 1, 2, 1); nfe_set_i64(&tz1, 1, 8, 1); nfe_set_i64(&tr5, 1, 5, 1);
    CHECK(brep_make_cyl_z_nf_elem(&cyl_t, &nfq, &tcx, &tcy, &tz0, &tz1, &tr5) == BREP_OK, "cyl_t");
    CHECK(brep_query_touch_line(&ctx, &box_t, &cyl_t, &lres) == BREP_OK && lres.valid && lres.unique &&
          v3_eq_i64(&nfq, &lres.p0, 10, 5, 2) && v3_eq_i64(&nfq, &lres.p1, 10, 5, 8),
          "Plane-Cylinder tangent exact segment (10,5,2)..(10,5,8)");
    nfe_clear(&tcx); nfe_clear(&tcy); nfe_clear(&tz0); nfe_clear(&tz1); nfe_clear(&tr5);
    brep_shell_free(&box_t); brep_shell_free(&cyl_t);

    /* 5d. Plane-Cone tangency: frustum apex (0,0,0), slope k=3/4, z in [4,8], r0=3, r1=6,
     * and rotated box with face plane 4x - 3z = 0 (outward normal (-4/5, 0, 3/5))! */
    BrepShell cone_t, slab_raw, slab_rot;
    BrepNfElem kz0, kz1, kr0, kr1;
    nfe_init(&kz0, 1); nfe_init(&kz1, 1); nfe_init(&kr0, 1); nfe_init(&kr1, 1);
    nfe_set_i64(&kz0, 1, 4, 1); nfe_set_i64(&kz1, 1, 8, 1);
    nfe_set_i64(&kr0, 1, 3, 1); nfe_set_i64(&kr1, 1, 6, 1);
    CHECK(brep_make_cone_z_nf_elem(&cone_t, &nfq, &c0, &c0, &kz0, &kz1, &kr0, &kr1) == BREP_OK, "cone_t");
    /* Slab [0, 2] x [-5, 5] x [0, 15], rotated in XZ by (cos=4/5, sin=3/5):
     * (x', y', z') = (4/5 x + 3/5 z, y, -3/5 x + 4/5 z).
     * At x = 0: (3/5 z, y, 4/5 z) -> lies on 4x' - 3z' = 0! And z in [0, 15] covers z' in [0, 12]! */
    CHECK(brep_make_box_i64(&slab_raw, 0, -5, 0, 2, 5, 15) == BREP_OK, "slab_raw");
    BrepNfElem R[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) { nfe_init(&R[i][j], 1); nfe_set_i64(&R[i][j], 1, 0, 1); }
    nfe_set_i64(&R[0][0], 1, 4, 5);  nfe_set_i64(&R[0][2], 1, 3, 5);
    nfe_set_i64(&R[1][1], 1, 1, 1);
    nfe_set_i64(&R[2][0], 1, -3, 5); nfe_set_i64(&R[2][2], 1, 4, 5);
    BrepVec3Nf tr0;
    nfe_init(&tr0.x, 1); nfe_init(&tr0.y, 1); nfe_init(&tr0.z, 1);
    CHECK(brep_shell_transform_nf(&slab_rot, &slab_raw, BREP_NF_Q, R, &tr0) == BREP_OK, "slab_rot");
    CHECK(brep_query_touch_line(&ctx, &cone_t, &slab_rot, &lres) == BREP_OK && lres.valid && lres.unique &&
          v3_eq_i64(&nfq, &lres.p0, 3, 0, 4) && v3_eq_i64(&nfq, &lres.p1, 6, 0, 8),
          "Plane-Cone tangent exact generator (3,0,4)..(6,0,8)");
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) nfe_clear(&R[i][j]);
    nfe_clear(&tr0.x); nfe_clear(&tr0.y); nfe_clear(&tr0.z);
    nfe_clear(&kz0); nfe_clear(&kz1); nfe_clear(&kr0); nfe_clear(&kr1);
    brep_shell_free(&cone_t); brep_shell_free(&slab_raw); brep_shell_free(&slab_rot);

    /* 5e. Shared-edge boxes: [0,10]^3 & [10,20]x[10,20]x[0,10] -> (10,10,0)..(10,10,10) */
    BrepShell ea, eb;
    CHECK(brep_make_box_i64(&ea, 0, 0, 0, 10, 10, 10) == BREP_OK, "ea");
    CHECK(brep_make_box_i64(&eb, 10, 10, 0, 20, 20, 10) == BREP_OK, "eb");
    CHECK(brep_query_touch_line(&ctx, &ea, &eb, &lres) == BREP_OK && lres.valid && lres.unique &&
          v3_eq_i64(&nfq, &lres.p0, 10, 10, 0) && v3_eq_i64(&nfq, &lres.p1, 10, 10, 10),
          "Shared-edge boxes exact line (10,10,0)..(10,10,10)");
    brep_shell_free(&ea); brep_shell_free(&eb);

    brep_query_line_result_clear(&lres);
    nfe_clear(&c0); nfe_clear(&c20); nfe_clear(&c21);
    nfe_clear(&z0); nfe_clear(&z20); nfe_clear(&r10);
    brep_shell_free(&pipe1); brep_shell_free(&pipe2); brep_shell_free(&pipe_far);
    nf_clear_field(&nfq);
}

/* ============================================================================
 * TEST 6: brep_query_touch_face (Pipes on Base Plate at z = 0 + Negative tests)
 * ============================================================================ */
static void test_query_touch_face(void) {
    printf("=== Test 6: brep_query_touch_face ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);
    BrepNumField nfq;
    nf_init_field(&nfq, BREP_NF_Q);

    /* Base plate [-20, 40] x [-20, 20] x [-5, 0], Pipes resting on z = 0 */
    BrepShell plate, pipe1, pipe2, pipes_both, pipe_hover;
    CHECK(brep_make_box_i64(&plate, -20, -20, -5, 40, 20, 0) == BREP_OK, "base plate");
    BrepNfElem c0, c20, z0, z1, z20, r10;
    nfe_init(&c0, 1); nfe_init(&c20, 1); nfe_init(&z0, 1); nfe_init(&z1, 1); nfe_init(&z20, 1); nfe_init(&r10, 1);
    nfe_set_i64(&c0, 1, 0, 1); nfe_set_i64(&c20, 1, 20, 1);
    nfe_set_i64(&z0, 1, 0, 1); nfe_set_i64(&z1, 1, 1, 1); nfe_set_i64(&z20, 1, 20, 1); nfe_set_i64(&r10, 1, 10, 1);
    CHECK(brep_make_cyl_z_nf_elem(&pipe1, &nfq, &c0, &c0, &z0, &z20, &r10) == BREP_OK, "pipe1");
    CHECK(brep_make_cyl_z_nf_elem(&pipe2, &nfq, &c20, &c0, &z0, &z20, &r10) == BREP_OK, "pipe2");
    CHECK(brep_shell_assemble(&pipes_both, &pipe1, &pipe2) == BREP_OK, "assemble two pipes");
    CHECK(brep_make_cyl_z_nf_elem(&pipe_hover, &nfq, &c0, &c0, &z1, &z20, &r10) == BREP_OK, "pipe_hover");

    BrepQueryFaceResult fres;
    brep_query_face_result_init(&fres, 1);
    BrepShell patch;

    /* 6a. Single pipe resting on base plate at z = 0 */
    CHECK(brep_query_touch_face(&ctx, &plate, &pipe1, &fres, &patch) == BREP_OK,
          "plate vs pipe1 touch_face == BREP_OK");
    CHECK(fres.valid && v3_eq_i64(&nfq, &fres.normal, 0, 0, 1) &&
          nfe_eq_i64(&nfq, &fres.plane_d, 0, 1) && fabs(fres.z_approx) < 1e-12 &&
          patch.n_faces == 1u,
          "plate vs pipe1 exact plane z=0 + 1 contact patch face");
    brep_shell_free(&patch);

    /* 6b. Two kissing pipes resting on base plate at z = 0 (reverse argument order!) */
    CHECK(brep_query_touch_face(&ctx, &pipes_both, &plate, &fres, &patch) == BREP_OK,
          "two pipes vs plate touch_face == BREP_OK");
    CHECK(fres.valid && v3_eq_i64(&nfq, &fres.normal, 0, 0, -1) &&
          nfe_eq_i64(&nfq, &fres.plane_d, 0, 1) && fabs(fres.z_approx) < 1e-12 &&
          patch.n_faces == 2u,
          "two pipes vs plate exact plane z=0 + 2 disk contact patches");
    brep_shell_free(&patch);

    /* 6c. Negative test: hovering pipe (disjoint) -> BREP_ERR_DEGENERATE */
    CHECK(brep_query_touch_face(&ctx, &plate, &pipe_hover, &fres, NULL) == BREP_ERR_DEGENERATE && !fres.valid,
          "hovering pipe touch_face fails closed");

    /* 6d. Negative test: coplanar opposite-normal faces touching ONLY along an edge (0 2D area!) */
    BrepShell edge_box;
    CHECK(brep_make_box_i64(&edge_box, 40, -20, 0, 50, 20, 10) == BREP_OK, "edge_box");
    CHECK(brep_query_touch_face(&ctx, &plate, &edge_box, &fres, NULL) == BREP_ERR_DEGENERATE && !fres.valid,
          "edge-only coplanar touch (0 area) fails closed");
    brep_shell_free(&edge_box);

    /* 6e. Negative test: two distinct contact planes (L-corner touching a box on z=0 AND x=0) */
    BrepShell l_horiz, l_vert, l_brack, inner_box;
    CHECK(brep_make_box_i64(&l_horiz, -5, 0, -5, 10, 10, 0) == BREP_OK, "l_horiz");
    CHECK(brep_make_box_i64(&l_vert, -5, 0, 0, 0, 10, 10) == BREP_OK, "l_vert");
    CHECK(brep_boolean_exec(&ctx, &l_brack, NULL, &l_horiz, &l_vert, BREP_OP_UNION) == BREP_OK, "l_brack");
    CHECK(brep_make_box_i64(&inner_box, 0, 0, 0, 8, 8, 8) == BREP_OK, "inner_box");
    CHECK(brep_query_touch_face(&ctx, &l_brack, &inner_box, &fres, NULL) == BREP_ERR_DEGENERATE && !fres.valid,
          "two distinct contact planes fails closed");
    brep_shell_free(&l_horiz); brep_shell_free(&l_vert);
    brep_shell_free(&l_brack); brep_shell_free(&inner_box);

    brep_query_face_result_clear(&fres);
    nfe_clear(&c0); nfe_clear(&c20); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&z20); nfe_clear(&r10);
    brep_shell_free(&plate); brep_shell_free(&pipe1); brep_shell_free(&pipe2);
    brep_shell_free(&pipes_both); brep_shell_free(&pipe_hover);
    nf_clear_field(&nfq);
}

int main(void) {
    test_quad_d();
    test_biquad_and_live_boolean();
    test_dynamic_primitives();
    test_query_extreme_planar_face();
    test_query_touch_line();
    test_query_touch_face();

    printf("\n=== SUMMARY: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
