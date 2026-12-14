/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Unit & integration tests for BREP_NF_PRIMITIVE (deg 1..16, inline c[4] +
 * heap c_ext, arbitrary-precision minpoly_bi) and D5 dynamic splitting in
 * brep_exact_core.{h,c}.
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

static void init_prim_i64(BrepNumField *nf, u32 deg, const i64 *coeffs,
                          i64 lo_num, i64 lo_den, i64 hi_num, i64 hi_den) {
    BrepBigInt bi[BREP_NF_MAX_DEG + 1];
    for (u32 i = 0; i <= deg; i++) {
        brep_bi_init(&bi[i]);
        brep_bi_set_i64(&bi[i], coeffs[i]);
    }
    BrepBigRat lo, hi;
    br_init(&lo); br_init(&hi);
    br_set_i64(&lo, lo_num, lo_den);
    br_set_i64(&hi, hi_num, hi_den);
    nf_init_primitive(nf, deg, bi, &lo, &hi);
    br_clear(&lo); br_clear(&hi);
    for (u32 i = 0; i <= deg; i++) brep_bi_clear(&bi[i]);
}

static bool nfe_eq_i64(const BrepNumField *nf, const BrepNfElem *a, i64 num, i64 den) {
    BrepNfElem b, diff;
    nfe_init(&b, nf->deg);
    nfe_init(&diff, nf->deg);
    nfe_set_i64(&b, nf->deg, num, den);
    nfe_sub(&diff, nf, a, &b);
    bool eq = (nfe_sgn(nf, &diff) == 0);
    nfe_clear(&b);
    nfe_clear(&diff);
    return eq;
}

static bool nfe_eq_exact_poly(const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b) {
    BrepNfElem diff;
    nfe_init(&diff, nf->deg);
    nfe_sub(&diff, nf, a, b);
    bool eq = nfe_is_zero(&diff);
    nfe_clear(&diff);
    return eq;
}

static void nfe_set_coeffs_rat(BrepNfElem *e, u32 deg, const i64 *nums, const i64 *dens) {
    nfe_set_i64(e, deg, 0, 1);
    for (u32 i = 0; i < deg; i++) {
        br_set_i64(nfe_at(e, i), nums[i], dens[i]);
    }
}

/* ============================================================================
 * TEST 1: Deg-4 Non-Monic Regular Pentagon Field (16 z^4 - 20 z^2 + 5 = 0)
 *         + Negative Root & Root Discrimination
 * ============================================================================ */
static void test_deg4_pentagon_field(void) {
    printf("=== Test 1: Deg-4 Regular Pentagon Field (16 z^4 - 20 z^2 + 5) ===\n");
    const i64 mp[5] = { 5, 0, -20, 0, 16 };
    BrepNumField nf_pos, nf_neg, nf_copy;
    /* Coarse bracket [9/10, 1] isolates +sin(2*pi/5) ~ 0.9510565162951535 */
    init_prim_i64(&nf_pos, 4u, mp, 9, 10, 1, 1);
    /* Negative root -sin(2*pi/5) in [-1, -9/10] */
    init_prim_i64(&nf_neg, 4u, mp, -1, 1, -9, 10);
    nf_copy_field(&nf_copy, &nf_pos);

    double sin72 = sin(2.0 * 3.14159265358979323846 / 5.0);
    double cos72 = cos(2.0 * 3.14159265358979323846 / 5.0);

    CHECK(nf_pos.kind == BREP_NF_PRIMITIVE && nf_pos.deg == 4u && nf_pos.has_minpoly_bi,
          "pentagon field metadata");
    CHECK(nf_pos.minpoly[0] == 5 && nf_pos.minpoly[1] == 0 && nf_pos.minpoly[2] == -20 &&
          nf_pos.minpoly[3] == 0 && nf_pos.minpoly[4] == 16,
          "pentagon legacy i64 minpoly[0..4] populated");
    CHECK(fabs(nf_pos.theta_approx - sin72) < 1e-14,
          "pentagon theta_approx refined to full double precision from coarse bracket");
    CHECK(fabs(nf_neg.theta_approx - (-sin72)) < 1e-14,
          "pentagon negative root theta_approx accurate");
    CHECK(nf_fields_equal(&nf_pos, &nf_copy), "nf_fields_equal true for copied primitive field");
    CHECK(!nf_fields_equal(&nf_pos, &nf_neg), "nf_fields_equal distinguishes +sin72 vs -sin72");

    /* Exact cos(2*pi/5) = 2*s^2 - 3/2, sin(2*pi/5) = s; check c^2 + s^2 == 1 and w^5 == 1 */
    BrepNfElem s1, c1, s2, c2, sum, ck, sk, nck, nsk, t1, t2;
    nfe_init(&s1, 4u); nfe_init(&c1, 4u); nfe_init(&s2, 4u); nfe_init(&c2, 4u);
    nfe_init(&sum, 4u); nfe_init(&ck, 4u); nfe_init(&sk, 4u);
    nfe_init(&nck, 4u); nfe_init(&nsk, 4u); nfe_init(&t1, 4u); nfe_init(&t2, 4u);
    CHECK(s1.c_ext == NULL, "deg <= 4 keeps c_ext == NULL (zero heap overhead)");

    br_set_i64(nfe_at(&s1, 1), 1, 1);
    br_set_i64(nfe_at(&c1, 0), -3, 2);
    br_set_i64(nfe_at(&c1, 2), 2, 1);
    CHECK(fabs(nfe_to_double(&nf_pos, &c1) - cos72) < 1e-14, "cos(2*pi/5) double accuracy");

    nfe_mul(&s2, &nf_pos, &s1, &s1);
    nfe_mul(&c2, &nf_pos, &c1, &c1);
    nfe_add(&sum, &nf_pos, &s2, &c2);
    CHECK(nfe_eq_i64(&nf_pos, &sum, 1, 1), "cos^2(2pi/5) + sin^2(2pi/5) == 1 exact");

    /* Verify (cos(2pi/5) + i*sin(2pi/5))^5 == 1 + 0i */
    nfe_set_i64(&ck, 4u, 1, 1);
    nfe_set_i64(&sk, 4u, 0, 1);
    for (int k = 0; k < 5; k++) {
        nfe_mul(&t1, &nf_pos, &ck, &c1); nfe_mul(&t2, &nf_pos, &sk, &s1);
        nfe_sub(&nck, &nf_pos, &t1, &t2);
        nfe_mul(&t1, &nf_pos, &sk, &c1); nfe_mul(&t2, &nf_pos, &ck, &s1);
        nfe_add(&nsk, &nf_pos, &t1, &t2);
        nfe_copy(&ck, &nck); nfe_copy(&sk, &nsk);
    }
    CHECK(nfe_eq_i64(&nf_pos, &ck, 1, 1) && nfe_eq_i64(&nf_pos, &sk, 0, 1),
          "(cos(2pi/5) + i*sin(2pi/5))^5 == 1 exact");

    /* Dense deg-4 inv, div, and near-zero high-cancellation nfe_sgn */
    BrepNfElem a, b, inv_a, quot, prod;
    nfe_init(&a, 4u); nfe_init(&b, 4u); nfe_init(&inv_a, 4u);
    nfe_init(&quot, 4u); nfe_init(&prod, 4u);
    const i64 an[4] = { 3, -5, 7, -11 }, ad[4] = { 2, 3, 4, 5 };
    const i64 bn[4] = { -1, 4, -3, 2 },  bd[4] = { 3, 5, 7, 1 };
    nfe_set_coeffs_rat(&a, 4u, an, ad);
    nfe_set_coeffs_rat(&b, 4u, bn, bd);
    CHECK(nfe_inv(&inv_a, &nf_pos, &a), "pentagon dense inv succeeds");
    nfe_mul(&prod, &nf_pos, &a, &inv_a);
    CHECK(nfe_eq_i64(&nf_pos, &prod, 1, 1), "pentagon a * inv(a) == 1");
    CHECK(nfe_div(&quot, &nf_pos, &b, &a), "pentagon dense div succeeds");
    nfe_mul(&prod, &nf_pos, &quot, &a);
    CHECK(nfe_eq_exact_poly(&nf_pos, &prod, &b), "pentagon (b / a) * a == b");

    /* Negative root inverse & sign checks (exercises negative theta_approx & negative Horner iv!) */
    CHECK(nfe_inv(&inv_a, &nf_neg, &a), "pentagon negative root inv succeeds");
    nfe_mul(&prod, &nf_neg, &a, &inv_a);
    CHECK(nfe_eq_i64(&nf_neg, &prod, 1, 1), "pentagon negative root a * inv(a) == 1");
    CHECK(nfe_sgn(&nf_neg, &s1) == -1, "negative root theta < 0");

    /* High-cancellation sign forcing exact nfe_sgn_general bisection (gap ~1e-14) */
    i64 fl14 = (i64)floor(sin72 * 1e14);
    BrepNfElem rlo, rhi, dpos, dneg;
    nfe_init(&rlo, 4u); nfe_init(&rhi, 4u); nfe_init(&dpos, 4u); nfe_init(&dneg, 4u);
    nfe_set_i64(&rlo, 4u, fl14, 100000000000000LL);
    nfe_set_i64(&rhi, 4u, fl14 + 1, 100000000000000LL);
    nfe_sub(&dpos, &nf_pos, &s1, &rlo);
    nfe_sub(&dneg, &nf_pos, &s1, &rhi);
    CHECK(nfe_sgn(&nf_pos, &dpos) == +1, "pentagon exact nfe_sgn(sin72 - floor_1e14) == +1");
    CHECK(nfe_sgn(&nf_pos, &dneg) == -1, "pentagon exact nfe_sgn(sin72 - ceil_1e14) == -1");
    CHECK(nfe_cmp(&nf_pos, &s1, &rlo) > 0 && nfe_cmp(&nf_pos, &s1, &rhi) < 0,
          "pentagon nfe_cmp agrees with exact sign");

    /* Same near-zero check on negative root */
    nfe_set_i64(&rlo, 4u, -(fl14 + 1), 100000000000000LL);
    nfe_set_i64(&rhi, 4u, -fl14, 100000000000000LL);
    CHECK(nfe_cmp(&nf_neg, &s1, &rlo) > 0 && nfe_cmp(&nf_neg, &s1, &rhi) < 0,
          "pentagon negative root exact nfe_cmp at 1e-14 gap");

    nfe_clear(&rlo); nfe_clear(&rhi); nfe_clear(&dpos); nfe_clear(&dneg);
    nfe_clear(&a); nfe_clear(&b); nfe_clear(&inv_a); nfe_clear(&quot); nfe_clear(&prod);
    nfe_clear(&s1); nfe_clear(&c1); nfe_clear(&s2); nfe_clear(&c2);
    nfe_clear(&sum); nfe_clear(&ck); nfe_clear(&sk); nfe_clear(&nck);
    nfe_clear(&nsk); nfe_clear(&t1); nfe_clear(&t2);
    nf_clear(&nf_pos); nf_clear(&nf_neg); nf_clear(&nf_copy);
}

/* Helper: initialize deg-8 field Q(sqrt(2)+sqrt(3)+sqrt(5)) and basis elements s2, s3, s5 */
static void init_deg8_s2_s3_s5(BrepNumField *nf, BrepNfElem *s2, BrepNfElem *s3, BrepNfElem *s5) {
    /* M(z) = z^8 - 40 z^6 + 352 z^4 - 960 z^2 + 576, theta = sqrt(2)+sqrt(3)+sqrt(5) ~ 5.382332347441762 */
    const i64 mp8[9] = { 576, 0, -960, 0, 352, 0, -40, 0, 1 };
    init_prim_i64(nf, 8u, mp8, 5, 1, 6, 1);

    /* Exact algebraic expressions in Q(theta):
     * sqrt(2) = (5/3)*t - (7/72)*t^3 - (7/144)*t^5 + (1/576)*t^7
     * sqrt(3) = (15/4)*t - (61/24)*t^3 + (37/96)*t^5 - (1/96)*t^7
     * sqrt(5) = (-53/12)*t + (95/36)*t^3 - (97/288)*t^5 + (5/576)*t^7 */
    const i64 s2n[8] = { 0, 5, 0, -7, 0, -7, 0, 1 };
    const i64 s2d[8] = { 1, 3, 1, 72, 1, 144, 1, 576 };
    const i64 s3n[8] = { 0, 15, 0, -61, 0, 37, 0, -1 };
    const i64 s3d[8] = { 1, 4, 1, 24, 1, 96, 1, 96 };
    const i64 s5n[8] = { 0, -53, 0, 95, 0, -97, 0, 5 };
    const i64 s5d[8] = { 1, 12, 1, 36, 1, 288, 1, 576 };

    if (s2) { nfe_init(s2, 8u); nfe_set_coeffs_rat(s2, 8u, s2n, s2d); }
    if (s3) { nfe_init(s3, 8u); nfe_set_coeffs_rat(s3, 8u, s3n, s3d); }
    if (s5) { nfe_init(s5, 8u); nfe_set_coeffs_rat(s5, 8u, s5n, s5d); }
}

/* ============================================================================
 * TEST 2: Deg-8 3-Radical Field Q(sqrt(2), sqrt(3), sqrt(5))
 * ============================================================================ */
static void test_deg8_three_radical_field(void) {
    printf("=== Test 2: Deg-8 3-Radical Field Q(sqrt(2)+sqrt(3)+sqrt(5)) ===\n");
    BrepNumField nf;
    BrepNfElem s2, s3, s5;
    init_deg8_s2_s3_s5(&nf, &s2, &s3, &s5);

    double th_ref = sqrt(2.0) + sqrt(3.0) + sqrt(5.0);
    CHECK(nf.kind == BREP_NF_PRIMITIVE && nf.deg == 8u && nf.has_minpoly_bi, "deg8 metadata");
    CHECK(fabs(nf.theta_approx - th_ref) < 1e-13, "deg8 theta_approx accurate from [5, 6]");
    CHECK(s2.c_ext != NULL && s3.c_ext != NULL && s5.c_ext != NULL, "deg 8 allocates c_ext");

    BrepNfElem sq, sum, th, s6, s30;
    nfe_init(&sq, 8u); nfe_init(&sum, 8u); nfe_init(&th, 8u);
    nfe_init(&s6, 8u); nfe_init(&s30, 8u);
    br_set_i64(nfe_at(&th, 1), 1, 1);

    nfe_mul(&sq, &nf, &s2, &s2); CHECK(nfe_eq_i64(&nf, &sq, 2, 1), "deg8 s2^2 == 2");
    nfe_mul(&sq, &nf, &s3, &s3); CHECK(nfe_eq_i64(&nf, &sq, 3, 1), "deg8 s3^2 == 3");
    nfe_mul(&sq, &nf, &s5, &s5); CHECK(nfe_eq_i64(&nf, &sq, 5, 1), "deg8 s5^2 == 5");
    nfe_add(&sum, &nf, &s2, &s3);
    nfe_add(&sum, &nf, &sum, &s5);
    CHECK(nfe_eq_exact_poly(&nf, &sum, &th), "deg8 s2 + s3 + s5 == theta exact");

    nfe_mul(&s6, &nf, &s2, &s3);
    nfe_mul(&s30, &nf, &s6, &s5);
    nfe_mul(&sq, &nf, &s30, &s30);
    CHECK(nfe_eq_i64(&nf, &sq, 30, 1), "deg8 (s2*s3*s5)^2 == 30");

    CHECK(nfe_sgn(&nf, &s2) == +1 && nfe_sgn(&nf, &s3) == +1 && nfe_sgn(&nf, &s5) == +1,
          "deg8 positive radicals");
    CHECK(nfe_cmp(&nf, &s2, &s3) < 0 && nfe_cmp(&nf, &s3, &s5) < 0,
          "deg8 ordering sqrt(2) < sqrt(3) < sqrt(5)");
    CHECK(fabs(nfe_to_double(&nf, &s2) - sqrt(2.0)) < 1e-12 &&
          fabs(nfe_to_double(&nf, &s3) - sqrt(3.0)) < 1e-12 &&
          fabs(nfe_to_double(&nf, &s5) - sqrt(5.0)) < 1e-12,
          "deg8 to_double matches sqrt(2), sqrt(3), sqrt(5)");

    /* Dense deg-8 inverse & division (including in-place aliasing!) */
    BrepNfElem a, b, inv_a, quot, prod;
    nfe_init(&a, 8u); nfe_init(&b, 8u); nfe_init(&inv_a, 8u);
    nfe_init(&quot, 8u); nfe_init(&prod, 8u);
    const i64 an[8] = { 1, -2, 3, -1, 2, -1, 1, -1 };
    const i64 ad[8] = { 2, 3, 5, 7, 3, 4, 5, 6 };
    const i64 bn[8] = { -3, 1, -2, 4, -1, 2, -3, 1 };
    const i64 bd[8] = { 1, 2, 3, 5, 2, 7, 4, 3 };
    nfe_set_coeffs_rat(&a, 8u, an, ad);
    nfe_set_coeffs_rat(&b, 8u, bn, bd);

    CHECK(nfe_inv(&inv_a, &nf, &a), "deg8 dense inv succeeds");
    nfe_mul(&prod, &nf, &a, &inv_a);
    CHECK(nfe_eq_i64(&nf, &prod, 1, 1), "deg8 a * inv(a) == 1");
    CHECK(fabs(nfe_to_double(&nf, &inv_a) * nfe_to_double(&nf, &a) - 1.0) < 1e-12,
          "deg8 to_double(inv(a)) * to_double(a) ~ 1");

    CHECK(nfe_div(&quot, &nf, &b, &a), "deg8 dense div succeeds");
    nfe_mul(&prod, &nf, &quot, &a);
    CHECK(nfe_eq_exact_poly(&nf, &prod, &b), "deg8 (b / a) * a == b");

    /* Aliasing test: nfe_div(&b, &nf, &b, &a), nfe_inv(&inv_a, &nf, &inv_a) */
    BrepNfElem b_orig; nfe_init(&b_orig, 8u); nfe_copy(&b_orig, &b);
    CHECK(nfe_div(&b, &nf, &b, &a), "deg8 aliased nfe_div(&b, nf, &b, &a)");
    CHECK(nfe_eq_exact_poly(&nf, &b, &quot), "deg8 aliased div matches non-aliased");
    CHECK(nfe_inv(&inv_a, &nf, &inv_a), "deg8 aliased nfe_inv(&inv_a, nf, &inv_a)");
    CHECK(nfe_eq_exact_poly(&nf, &inv_a, &a), "deg8 inv(inv(a)) == a");
    nfe_copy(&b, &b_orig);
    nfe_clear(&b_orig);

    /* High-cancellation near-zero exact sign in deg-8 field (gap ~1e-14) */
    i64 fl14 = (i64)floor(th_ref * 1e14);
    BrepNfElem rlo, rhi, dpos, dneg;
    nfe_init(&rlo, 8u); nfe_init(&rhi, 8u); nfe_init(&dpos, 8u); nfe_init(&dneg, 8u);
    nfe_set_i64(&rlo, 8u, fl14, 100000000000000LL);
    nfe_set_i64(&rhi, 8u, fl14 + 1, 100000000000000LL);
    nfe_sub(&dpos, &nf, &th, &rlo);
    nfe_sub(&dneg, &nf, &th, &rhi);
    CHECK(nfe_sgn(&nf, &dpos) == +1, "deg8 exact nfe_sgn(theta - floor_1e14) == +1");
    CHECK(nfe_sgn(&nf, &dneg) == -1, "deg8 exact nfe_sgn(theta - ceil_1e14) == -1");

    /* Resize & lifecycle stress across inline <-> heap degrees (1 <-> 4 <-> 8 <-> 16 <-> 2) */
    BrepNfElem rz;
    nfe_init(&rz, 1u);
    CHECK(rz.c_ext == NULL, "rz deg 1 c_ext NULL");
    nfe_copy(&rz, &a);
    CHECK(rz.deg == 8u && rz.c_ext != NULL && nfe_eq_exact_poly(&nf, &rz, &a), "rz 1->8 copy");
    nfe_set_i64(&rz, 16u, 7, 3);
    CHECK(rz.deg == 16u && rz.c_ext != NULL, "rz 8->16 grow");
    nfe_set_i64(&rz, 4u, 5, 2);
    CHECK(rz.deg == 4u && rz.c_ext == NULL, "rz 16->4 shrink frees c_ext");
    nfe_set_i64(&rz, 12u, -3, 7);
    CHECK(rz.deg == 12u && rz.c_ext != NULL, "rz 4->12 re-alloc");
    nfe_clear(&rz);
    CHECK(rz.deg == 0u && rz.c_ext == NULL, "rz clear zeroes state");

    nfe_clear(&rlo); nfe_clear(&rhi); nfe_clear(&dpos); nfe_clear(&dneg);
    nfe_clear(&a); nfe_clear(&b); nfe_clear(&inv_a); nfe_clear(&quot); nfe_clear(&prod);
    nfe_clear(&sq); nfe_clear(&sum); nfe_clear(&th); nfe_clear(&s6); nfe_clear(&s30);
    nfe_clear(&s2); nfe_clear(&s3); nfe_clear(&s5);
    nf_clear(&nf);
}

/* ============================================================================
 * TEST 3: Max Degree 16 (z^16 - 2 = 0) & >64-bit minpoly_bi Coefficients
 * ============================================================================ */
static void test_deg16_and_bigint_minpoly(void) {
    printf("=== Test 3: Deg-16 Field (z^16 - 2) & >64-bit minpoly_bi ===\n");
    i64 mp16[17];
    memset(mp16, 0, sizeof(mp16));
    mp16[0] = -2;
    mp16[16] = 1;
    BrepNumField nf16;
    init_prim_i64(&nf16, 16u, mp16, 1, 1, 2, 1);

    double root16 = pow(2.0, 1.0 / 16.0);
    CHECK(nf16.deg == 16u && fabs(nf16.theta_approx - root16) < 1e-14, "deg16 theta_approx accurate");

    BrepNfElem th, p, a, inv_a, prod;
    nfe_init(&th, 16u); nfe_init(&p, 16u); nfe_init(&a, 16u);
    nfe_init(&inv_a, 16u); nfe_init(&prod, 16u);
    br_set_i64(nfe_at(&th, 1), 1, 1);
    nfe_copy(&p, &th);
    for (int k = 0; k < 4; k++) nfe_mul(&p, &nf16, &p, &p); /* th^16 */
    CHECK(nfe_eq_i64(&nf16, &p, 2, 1), "deg16 theta^16 == 2 exact");

    /* Invert 1 + theta + theta^5 - theta^15 in Q(2^(1/16)) */
    br_set_i64(nfe_at(&a, 0), 1, 1);
    br_set_i64(nfe_at(&a, 1), 1, 1);
    br_set_i64(nfe_at(&a, 5), 1, 1);
    br_set_i64(nfe_at(&a, 15), -1, 1);
    CHECK(nfe_inv(&inv_a, &nf16, &a), "deg16 inv succeeds");
    nfe_mul(&prod, &nf16, &a, &inv_a);
    CHECK(nfe_eq_i64(&nf16, &prod, 1, 1), "deg16 a * inv(a) == 1 exact");
    CHECK(nfe_sgn(&nf16, &a) == +1, "deg16 nfe_sgn accurate");

    nfe_clear(&th); nfe_clear(&p); nfe_clear(&a); nfe_clear(&inv_a); nfe_clear(&prod);
    nf_clear(&nf16);

    /* >64-bit minpoly_bi: 10^25 * z^2 - (2*10^25 + 1) = 0, root ~ sqrt(2) in [1, 2] */
    BrepBigInt cbi[3];
    for (int i = 0; i < 3; i++) brep_bi_init(&cbi[i]);
    CHECK(brep_bi_set_dec_str(&cbi[0], "-20000000000000000000000001"), "parse >64-bit c0");
    brep_bi_set_i64(&cbi[1], 0);
    CHECK(brep_bi_set_dec_str(&cbi[2], "10000000000000000000000000"), "parse >64-bit c2");

    BrepBigRat lo, hi;
    br_init(&lo); br_init(&hi);
    br_set_i64(&lo, 1, 1); br_set_i64(&hi, 2, 1);
    BrepNumField nf_big;
    nf_init_primitive(&nf_big, 2u, cbi, &lo, &hi);
    CHECK(nf_big.deg == 2u && nf_big.has_minpoly_bi && nf_big.minpoly[2] == 0,
          ">64-bit minpoly leaves legacy i64 minpoly zeroed");
    CHECK(fabs(nf_big.theta_approx - sqrt(2.0)) < 1e-14, ">64-bit theta_approx accurate");

    BrepNfElem t, t2, two, diff;
    nfe_init(&t, 2u); nfe_init(&t2, 2u); nfe_init(&two, 2u); nfe_init(&diff, 2u);
    br_set_i64(nfe_at(&t, 1), 1, 1);
    nfe_mul(&t2, &nf_big, &t, &t); /* exact: 2 + 10^-25 */
    nfe_set_i64(&two, 2u, 2, 1);
    nfe_sub(&diff, &nf_big, &t2, &two); /* exact: +10^-25 > 0 */
    CHECK(nfe_sgn(&nf_big, &diff) == +1, ">64-bit exact sign detects +10^-25 > 0");
    BrepNfElem inv_t, check1;
    nfe_init(&inv_t, 2u); nfe_init(&check1, 2u);
    CHECK(nfe_inv(&inv_t, &nf_big, &t), ">64-bit inv succeeds");
    nfe_mul(&check1, &nf_big, &t, &inv_t);
    CHECK(nfe_eq_i64(&nf_big, &check1, 1, 1), ">64-bit t * inv(t) == 1");

    nfe_clear(&t); nfe_clear(&t2); nfe_clear(&two); nfe_clear(&diff);
    nfe_clear(&inv_t); nfe_clear(&check1);
    nf_clear(&nf_big);
    br_clear(&lo); br_clear(&hi);
    for (int i = 0; i < 3; i++) brep_bi_clear(&cbi[i]);
}

/* ============================================================================
 * TEST 4: D5 Dynamic Splitting (nfe_inv, nfe_div, nfe_sgn, nf_d5_reduce_factor)
 * ============================================================================ */
static void test_d5_dynamic_splitting(void) {
    printf("=== Test 4: D5 Dynamic Splitting on Reducible Squarefree M(z) ===\n");
    /* 4a. M(z) = (z^2 - 2)(z^2 - 3) = z^4 - 5 z^2 + 6, root theta = sqrt(2) in [1, 3/2] */
    const i64 mp23[5] = { 6, 0, -5, 0, 1 };
    BrepNumField nf_s2, nf_s3;
    init_prim_i64(&nf_s2, 4u, mp23, 1, 1, 3, 2); /* theta = sqrt(2) */
    init_prim_i64(&nf_s3, 4u, mp23, 3, 2, 2, 1); /* theta = sqrt(3) */

    BrepNfElem f2, f3, f2_mul, f3_mul, a, inv_out, div_out, prod, one;
    nfe_init(&f2, 4u); nfe_init(&f3, 4u); nfe_init(&f2_mul, 4u); nfe_init(&f3_mul, 4u);
    nfe_init(&a, 4u); nfe_init(&inv_out, 4u); nfe_init(&div_out, 4u);
    nfe_init(&prod, 4u); nfe_init(&one, 4u);
    nfe_set_i64(&one, 4u, 1, 1);

    /* f2 = z^2 - 2; f3 = z^2 - 3 */
    br_set_i64(nfe_at(&f2, 0), -2, 1); br_set_i64(nfe_at(&f2, 2), 1, 1);
    br_set_i64(nfe_at(&f3, 0), -3, 1); br_set_i64(nfe_at(&f3, 2), 1, 1);
    /* f2_mul = (z + 3)(z^2 - 2) = z^3 + 3 z^2 - 2 z - 6 */
    br_set_i64(nfe_at(&f2_mul, 0), -6, 1); br_set_i64(nfe_at(&f2_mul, 1), -2, 1);
    br_set_i64(nfe_at(&f2_mul, 2), 3, 1);  br_set_i64(nfe_at(&f2_mul, 3), 1, 1);
    /* f3_mul = (2 z + 1)(z^2 - 3) = 2 z^3 + z^2 - 6 z - 3 */
    br_set_i64(nfe_at(&f3_mul, 0), -3, 1); br_set_i64(nfe_at(&f3_mul, 1), -6, 1);
    br_set_i64(nfe_at(&f3_mul, 2), 1, 1);  br_set_i64(nfe_at(&f3_mul, 3), 2, 1);
    /* a = 5 + 3*z */
    br_set_i64(nfe_at(&a, 0), 5, 1); br_set_i64(nfe_at(&a, 1), 3, 1);

    /* On nf_s2 (theta = sqrt(2)):
     * Branch A: g = z^2 - 2 has g(theta) == 0 => f2 and f2_mul are ZERO! */
    CHECK(nfe_sgn(&nf_s2, &f2) == 0, "D5 Branch A: nfe_sgn(z^2 - 2) == 0 at sqrt(2)");
    CHECK(!nfe_inv(&inv_out, &nf_s2, &f2) && nfe_is_zero(&inv_out),
          "D5 Branch A: nfe_inv(z^2 - 2) fails cleanly at sqrt(2)");
    CHECK(!nfe_div(&div_out, &nf_s2, &a, &f2) && nfe_is_zero(&div_out),
          "D5 Branch A: nfe_div(a, z^2 - 2) fails cleanly at sqrt(2)");
    CHECK(nfe_sgn(&nf_s2, &f2_mul) == 0, "D5 Branch A: nfe_sgn((z+3)(z^2-2)) == 0 at sqrt(2)");
    CHECK(!nfe_inv(&inv_out, &nf_s2, &f2_mul), "D5 Branch A: nfe_inv((z+3)(z^2-2)) fails cleanly");
    CHECK(!nfe_div(&div_out, &nf_s2, &a, &f2_mul), "D5 Branch A: nfe_div(a, (z+3)(z^2-2)) fails cleanly");

    /* Branch B: g = z^2 - 3 has (M/g)(theta) == 0 => f3 and f3_mul are NONZERO! */
    CHECK(nfe_sgn(&nf_s2, &f3) == -1, "D5 Branch B: nfe_sgn(z^2 - 3) == -1 at sqrt(2)");
    CHECK(nfe_inv(&inv_out, &nf_s2, &f3), "D5 Branch B: nfe_inv(z^2 - 3) succeeds at sqrt(2)");
    nfe_mul(&prod, &nf_s2, &f3, &inv_out);
    CHECK(nfe_cmp(&nf_s2, &prod, &one) == 0 && fabs(nfe_to_double(&nf_s2, &inv_out) - (-1.0)) < 1e-13,
          "D5 Branch B: (z^2 - 3) * inv == 1 in Q(sqrt(2))");
    CHECK(nfe_div(&div_out, &nf_s2, &a, &f3), "D5 Branch B: nfe_div(a, z^2 - 3) succeeds");
    nfe_mul(&prod, &nf_s2, &div_out, &f3);
    CHECK(nfe_cmp(&nf_s2, &prod, &a) == 0, "D5 Branch B: (a / (z^2-3)) * (z^2-3) == a");

    CHECK(nfe_sgn(&nf_s2, &f3_mul) == -1, "D5 Branch B: nfe_sgn((2z+1)(z^2-3)) == -1 at sqrt(2)");
    CHECK(nfe_inv(&inv_out, &nf_s2, &f3_mul), "D5 Branch B: nfe_inv((2z+1)(z^2-3)) succeeds");
    nfe_mul(&prod, &nf_s2, &f3_mul, &inv_out);
    CHECK(nfe_cmp(&nf_s2, &prod, &one) == 0, "D5 Branch B: (2z+1)(z^2-3) * inv == 1 in Q(sqrt(2))");
    CHECK(nfe_div(&div_out, &nf_s2, &a, &f3_mul), "D5 Branch B: nfe_div(a, (2z+1)(z^2-3)) succeeds");
    nfe_mul(&prod, &nf_s2, &div_out, &f3_mul);
    CHECK(nfe_cmp(&nf_s2, &prod, &a) == 0, "D5 Branch B: quotient*divisor == dividend");

    /* 4b. Flip root to theta = sqrt(3): now f3 is Branch A (ZERO) and f2 is Branch B (+1, INVERTIBLE)! */
    CHECK(nfe_sgn(&nf_s3, &f3) == 0 && !nfe_inv(&inv_out, &nf_s3, &f3) && !nfe_div(&div_out, &nf_s3, &a, &f3),
          "D5 at sqrt(3): z^2 - 3 is zero");
    CHECK(nfe_sgn(&nf_s3, &f2) == +1 && nfe_inv(&inv_out, &nf_s3, &f2),
          "D5 at sqrt(3): z^2 - 2 is +1 and invertible");
    nfe_mul(&prod, &nf_s3, &f2, &inv_out);
    CHECK(nfe_cmp(&nf_s3, &prod, &one) == 0, "D5 at sqrt(3): (z^2 - 2) * inv == 1");

    /* 4c. Deg-6 3-factor reducible M(z) = (z^2 - 2)(z^2 - 3)(z^2 - 5) = z^6 - 10 z^4 + 31 z^2 - 30,
     * root theta = sqrt(5) in [2, 5/2] (exercises c_ext + D5 together!) */
    const i64 mp6[7] = { -30, 0, 31, 0, -10, 0, 1 };
    BrepNumField nf6;
    init_prim_i64(&nf6, 6u, mp6, 2, 1, 5, 2);
    BrepNfElem g5, g2, g23, a6, inv6, div6, p6, one6;
    nfe_init(&g5, 6u); nfe_init(&g2, 6u); nfe_init(&g23, 6u); nfe_init(&a6, 6u);
    nfe_init(&inv6, 6u); nfe_init(&div6, 6u); nfe_init(&p6, 6u); nfe_init(&one6, 6u);
    nfe_set_i64(&one6, 6u, 1, 1);
    br_set_i64(nfe_at(&g5, 0), -5, 1); br_set_i64(nfe_at(&g5, 2), 1, 1);
    br_set_i64(nfe_at(&g2, 0), -2, 1); br_set_i64(nfe_at(&g2, 2), 1, 1);
    /* g23 = (z^2 - 2)(z^2 - 3) = z^4 - 5 z^2 + 6 */
    br_set_i64(nfe_at(&g23, 0), 6, 1); br_set_i64(nfe_at(&g23, 2), -5, 1); br_set_i64(nfe_at(&g23, 4), 1, 1);
    br_set_i64(nfe_at(&a6, 0), 1, 1);  br_set_i64(nfe_at(&a6, 5), 2, 1);

    CHECK(nfe_sgn(&nf6, &g5) == 0 && !nfe_inv(&inv6, &nf6, &g5) && !nfe_div(&div6, &nf6, &a6, &g5),
          "deg6 D5 Branch A: z^2 - 5 is zero at sqrt(5)");
    CHECK(nfe_sgn(&nf6, &g2) == +1 && nfe_inv(&inv6, &nf6, &g2),
          "deg6 D5 Branch B (partial split): z^2 - 2 invertible at sqrt(5)");
    nfe_mul(&p6, &nf6, &g2, &inv6);
    CHECK(nfe_cmp(&nf6, &p6, &one6) == 0 && fabs(nfe_to_double(&nf6, &inv6) - (1.0 / 3.0)) < 1e-13,
          "deg6 D5 partial split: (z^2 - 2)^(-1) == 1/3 at sqrt(5)");
    CHECK(nfe_div(&div6, &nf6, &a6, &g23), "deg6 D5 full split: div by (z^2-2)(z^2-3) succeeds");
    nfe_mul(&p6, &nf6, &div6, &g23);
    CHECK(nfe_cmp(&nf6, &p6, &a6) == 0, "deg6 D5 full split: (a6 / g23) * g23 == a6");

    /* 4d. Explicit nf_d5_reduce_factor API tests (returns 1, returns 0, error <0, shrink to deg 1) */
    BrepNumField nf_r1, nf_r0;
    nf_copy_field(&nf_r1, &nf_s2);
    nf_copy_field(&nf_r0, &nf_s2);
    BrepBigRat fac2[3], fac3[3], fac_bad[3];
    for (int i = 0; i < 3; i++) { br_init(&fac2[i]); br_init(&fac3[i]); br_init(&fac_bad[i]); }
    /* Scaled rational factor (1/2)z^2 - 1 tests primitive normalization too */
    br_set_i64(&fac2[0], -1, 1); br_set_i64(&fac2[1], 0, 1); br_set_i64(&fac2[2], 1, 2);
    br_set_i64(&fac3[0], -3, 1); br_set_i64(&fac3[1], 0, 1); br_set_i64(&fac3[2], 1, 1);
    br_set_i64(&fac_bad[0], -5, 1); br_set_i64(&fac_bad[1], 0, 1); br_set_i64(&fac_bad[2], 1, 1);

    CHECK(nf_d5_reduce_factor(&nf_r1, fac_bad, 2u) < 0 && nf_r1.deg == 4u,
          "nf_d5_reduce_factor rejects non-divisor cleanly");
    CHECK(nf_d5_reduce_factor(&nf_r1, fac2, 2u) == 1 && nf_r1.deg == 2u &&
          nf_r1.minpoly[0] == -2 && nf_r1.minpoly[1] == 0 && nf_r1.minpoly[2] == 1,
          "nf_d5_reduce_factor returns 1 and shrinks to primitive z^2 - 2");
    CHECK(nf_d5_reduce_factor(&nf_r0, fac3, 2u) == 0 && nf_r0.deg == 2u &&
          nf_r0.minpoly[0] == -2 && nf_r0.minpoly[1] == 0 && nf_r0.minpoly[2] == 1,
          "nf_d5_reduce_factor returns 0 and shrinks to M/factor = z^2 - 2");

    /* Shrink deg-3 (2z - 3)(z^2 - 2) = 2z^3 - 3z^2 - 4z + 6 at theta = 3/2 to deg-1,
     * and verify pre-existing deg-3 element e(z) = 1 + 2z + 4z^2 works cleanly after shrink! */
    const i64 mp_lin[4] = { 6, -4, -3, 2 };
    BrepNumField nf_lin;
    init_prim_i64(&nf_lin, 3u, mp_lin, 145, 100, 155, 100);
    BrepNfElem e_old, e_one, e_sum, e_inv, e_chk;
    nfe_init(&e_old, 3u); nfe_init(&e_one, 1u); nfe_init(&e_sum, 1u);
    nfe_init(&e_inv, 1u); nfe_init(&e_chk, 1u);
    br_set_i64(nfe_at(&e_old, 0), 1, 1);
    br_set_i64(nfe_at(&e_old, 1), 2, 1);
    br_set_i64(nfe_at(&e_old, 2), 4, 1); /* at z=3/2: 1 + 3 + 9 = 13 */
    CHECK(nf_d5_reduce_factor(&nf_lin, fac2, 2u) == 0 && nf_lin.deg == 1u &&
          nf_lin.minpoly[0] == -3 && nf_lin.minpoly[1] == 2,
          "nf_d5_reduce_factor shrinks deg-3 to deg-1 (2z - 3)");
    nfe_set_i64(&e_one, 1u, 1, 1);
    nfe_add(&e_sum, &nf_lin, &e_old, &e_one);
    CHECK(nfe_eq_i64(&nf_lin, &e_sum, 14, 1), "post-shrink deg-3 element add == 14");
    CHECK(nfe_inv(&e_inv, &nf_lin, &e_old) && nfe_eq_i64(&nf_lin, &e_inv, 1, 13),
          "post-shrink deg-3 element inv == 1/13");
    CHECK(nfe_sgn(&nf_lin, &e_old) == +1 && fabs(nfe_to_double(&nf_lin, &e_old) - 13.0) < 1e-13,
          "post-shrink deg-3 element sgn & to_double == 13");

    nfe_clear(&e_old); nfe_clear(&e_one); nfe_clear(&e_sum); nfe_clear(&e_inv); nfe_clear(&e_chk);
    nf_clear(&nf_lin);
    for (int i = 0; i < 3; i++) { br_clear(&fac2[i]); br_clear(&fac3[i]); br_clear(&fac_bad[i]); }
    nf_clear(&nf_r1); nf_clear(&nf_r0);
    nfe_clear(&g5); nfe_clear(&g2); nfe_clear(&g23); nfe_clear(&a6);
    nfe_clear(&inv6); nfe_clear(&div6); nfe_clear(&p6); nfe_clear(&one6);
    nf_clear(&nf6);
    nfe_clear(&f2); nfe_clear(&f3); nfe_clear(&f2_mul); nfe_clear(&f3_mul);
    nfe_clear(&a); nfe_clear(&inv_out); nfe_clear(&div_out); nfe_clear(&prod); nfe_clear(&one);
    nf_clear(&nf_s2); nf_clear(&nf_s3);
}

/* ============================================================================
 * TEST 5: Exact 2D Polygon Extrusion & 3D Solid Booleans over Deg-4 & Deg-8 Fields
 * ============================================================================ */
static void test_brep_solids_deg4_and_deg8(void) {
    printf("=== Test 5: B-Rep 2D/3D Solids & Booleans over Deg-4 & Deg-8 Primitive Fields ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);

    /* 5a. Deg-4 Regular Pentagon Prism (R = 10, z in [0, 5]) DIFF with Q-rational Box [-3, 3]x[-3, 3]x[-1, 6] */
    const i64 mp5[5] = { 5, 0, -20, 0, 16 };
    BrepNumField nf5;
    init_prim_i64(&nf5, 4u, mp5, 9, 10, 1, 1);

    BrepNfElem s1, c1, R, px[5], py[5], ck, sk, nck, nsk, t1, t2, z0, z1;
    nfe_init(&s1, 4u); nfe_init(&c1, 4u); nfe_init(&R, 4u);
    nfe_init(&ck, 4u); nfe_init(&sk, 4u); nfe_init(&nck, 4u); nfe_init(&nsk, 4u);
    nfe_init(&t1, 4u); nfe_init(&t2, 4u); nfe_init(&z0, 4u); nfe_init(&z1, 4u);
    br_set_i64(nfe_at(&s1, 1), 1, 1);
    br_set_i64(nfe_at(&c1, 0), -3, 2); br_set_i64(nfe_at(&c1, 2), 2, 1);
    nfe_set_i64(&R, 4u, 10, 1);
    nfe_set_i64(&ck, 4u, 1, 1); nfe_set_i64(&sk, 4u, 0, 1);
    for (int k = 0; k < 5; k++) {
        nfe_init(&px[k], 4u); nfe_init(&py[k], 4u);
        nfe_mul(&px[k], &nf5, &R, &ck);
        nfe_mul(&py[k], &nf5, &R, &sk);
        nfe_mul(&t1, &nf5, &ck, &c1); nfe_mul(&t2, &nf5, &sk, &s1); nfe_sub(&nck, &nf5, &t1, &t2);
        nfe_mul(&t1, &nf5, &sk, &c1); nfe_mul(&t2, &nf5, &ck, &s1); nfe_add(&nsk, &nf5, &t1, &t2);
        nfe_copy(&ck, &nck); nfe_copy(&sk, &nsk);
    }
    nfe_set_i64(&z0, 4u, 0, 1);
    nfe_set_i64(&z1, 4u, 5, 1);

    BrepShell sh_pent, sh_hole, sh_diff5;
    CHECK(brep_make_extruded_poly_z_nf(&sh_pent, &nf5, px, py, 5u, &z0, &z1) == BREP_OK,
          "deg4 regular pentagon prism constructed");
    CHECK(sh_pent.n_faces == 7u && sh_pent.n_sheets == 1u && sh_pent.sheets[0].genus == 0,
          "deg4 pentagon prism topology (7 faces, 1 sheet, genus 0)");
    double exp_pent_vol = 5.0 * 2.5 * 100.0 * sin(2.0 * 3.14159265358979323846 / 5.0);
    CHECK(fabs(brep_shell_exact_volume(&sh_pent) - exp_pent_vol) < 1e-4,
          "deg4 pentagon prism exact volume matches 1250*sin(2pi/5)");

    /* Rational Q box punching a central through-hole in the deg-4 pentagon prism -> genus 1! */
    CHECK(brep_make_box_i64(&sh_hole, -3, -3, -1, 3, 3, 6) == BREP_OK, "rational hole box");
    BrepBoolWitness wit5;
    BrepCertReport rep5;
    CHECK(brep_boolean_exec(&ctx, &sh_diff5, &wit5, &sh_pent, &sh_hole, BREP_OP_DIFFERENCE) == BREP_OK,
          "deg4 pentagon DIFF rational through-box exec");
    CHECK(sh_diff5.nf.kind == BREP_NF_PRIMITIVE && sh_diff5.nf.deg == 4u &&
          sh_diff5.n_sheets == 1u && sh_diff5.sheets[0].genus == 1,
          "deg4 pentagon DIFF result is genus-1 primitive field solid");
    CHECK(brep_cert_check(&ctx, &rep5, &wit5, &sh_diff5, &sh_pent, &sh_hole) == BREP_OK,
          "deg4 pentagon DIFF brep_cert_check == BREP_OK");
    if (rep5.status != BREP_OK) fprintf(stderr, "  deg4 DIFF cert fail: %s\n", rep5.fail_reason);
    CHECK(fabs(brep_shell_exact_volume(&sh_diff5) - (exp_pent_vol - 180.0)) < 1e-3,
          "deg4 pentagon DIFF exact volume == Vol(pent) - 180");

    BrepMeshOut mesh5; brep_mesh_init(&mesh5);
    CHECK(brep_export_mesh(&ctx, &mesh5, &sh_diff5, 8u, 0ULL) == BREP_OK &&
          brep_x64_verify_mesh_out_watertight(&ctx, &mesh5) == BREP_OK,
          "deg4 pentagon DIFF watertight mesh");
    brep_mesh_free(&mesh5);

    const char *step5 = "/tmp/test_nf_prim_deg4_pentagon.step";
    BrepStepVerifyReport srep5;
    CHECK(brep_export_step(&sh_diff5, step5) == BREP_OK &&
          brep_verify_step_watertight(step5, &sh_diff5, &srep5) == BREP_OK,
          "deg4 pentagon DIFF watertight STEP");
    unlink(step5);

    brep_witness_free(&wit5);
    brep_shell_free(&sh_pent); brep_shell_free(&sh_hole); brep_shell_free(&sh_diff5);
    for (int k = 0; k < 5; k++) { nfe_clear(&px[k]); nfe_clear(&py[k]); }
    nfe_clear(&s1); nfe_clear(&c1); nfe_clear(&R);
    nfe_clear(&ck); nfe_clear(&sk); nfe_clear(&nck); nfe_clear(&nsk);
    nfe_clear(&t1); nfe_clear(&t2); nfe_clear(&z0); nfe_clear(&z1);
    nf_clear(&nf5);

    /* 5b. Deg-8 Q(sqrt(2)+sqrt(3)+sqrt(5)) 2D Polygon Prism + Deg-8 Box + UNION & DIFF! */
    BrepNumField nf8;
    BrepNfElem s2, s3, s5;
    init_deg8_s2_s3_s5(&nf8, &s2, &s3, &s5);

    BrepNfElem zero8, s2p3, s3p5, half, bx0, by0, bz0, bx1, by1, bz1;
    nfe_init(&zero8, 8u); nfe_init(&s2p3, 8u); nfe_init(&s3p5, 8u); nfe_init(&half, 8u);
    nfe_init(&bx0, 8u); nfe_init(&by0, 8u); nfe_init(&bz0, 8u);
    nfe_init(&bx1, 8u); nfe_init(&by1, 8u); nfe_init(&bz1, 8u);
    nfe_set_i64(&zero8, 8u, 0, 1);
    nfe_set_i64(&half, 8u, 1, 2);
    nfe_add(&s2p3, &nf8, &s2, &s3); /* sqrt(2)+sqrt(3) ~ 3.146 */
    nfe_add(&s3p5, &nf8, &s3, &s5); /* sqrt(3)+sqrt(5) ~ 3.968 */

    /* CCW trapezoid in Q(sqrt(2)+sqrt(3)+sqrt(5)):
     * (0, 0) -> (sqrt(2)+sqrt(3), 0) -> (sqrt(5), sqrt(3)+sqrt(5)) -> (0, sqrt(3)), z in [0, sqrt(5)] */
    BrepNfElem vx[4], vy[4];
    for (int i = 0; i < 4; i++) { nfe_init(&vx[i], 8u); nfe_init(&vy[i], 8u); }
    nfe_copy(&vx[0], &zero8); nfe_copy(&vy[0], &zero8);
    nfe_copy(&vx[1], &s2p3);  nfe_copy(&vy[1], &zero8);
    nfe_copy(&vx[2], &s5);    nfe_copy(&vy[2], &s3p5);
    nfe_copy(&vx[3], &zero8); nfe_copy(&vy[3], &s3);

    BrepShell sh_poly8, sh_box8, sh_union8, sh_diff8;
    CHECK(brep_make_extruded_poly_z_nf(&sh_poly8, &nf8, vx, vy, 4u, &zero8, &s5) == BREP_OK,
          "deg8 extruded polygon prism constructed");
    CHECK(sh_poly8.n_faces == 6u && sh_poly8.n_sheets == 1u && sh_poly8.sheets[0].genus == 0,
          "deg8 polygon prism topology (6 faces, 1 sheet, genus 0)");

    /* Overlapping deg-8 box: [1/2, 1/2 + sqrt(2)] x [1/2, 1/2 + sqrt(3)] x [0, sqrt(5)]
     * Exact box volume = sqrt(2) * sqrt(3) * sqrt(5) = sqrt(30) ~ 5.477225575 */
    nfe_copy(&bx0, &half); nfe_add(&bx1, &nf8, &half, &s2);
    nfe_copy(&by0, &half); nfe_add(&by1, &nf8, &half, &s3);
    nfe_copy(&bz0, &zero8); nfe_copy(&bz1, &s5);
    CHECK(brep_make_box_nf(&sh_box8, &nf8, &bx0, &by0, &bz0, &bx1, &by1, &bz1) == BREP_OK,
          "deg8 box constructed");
    CHECK(fabs(brep_shell_exact_volume(&sh_box8) - sqrt(30.0)) < 1e-6,
          "deg8 box exact volume == sqrt(30)");

    /* Query top planar face (>Z) on deg-8 box -> plane_d == sqrt(5)! */
    BrepQueryFaceResult qf8;
    brep_query_face_result_init(&qf8, 8u);
    CHECK(brep_query_extreme_planar_face(&sh_box8, 0, 0, 1, true, &qf8) == BREP_OK &&
          qf8.valid && nfe_eq_exact_poly(&nf8, &qf8.plane_d, &s5),
          "deg8 topFace(>Z) exact plane_d == sqrt(5)");
    brep_query_face_result_clear(&qf8);

    /* UNION and DIFFERENCE in deg-8 field */
    BrepBoolWitness wit_u8, wit_d8;
    BrepCertReport rep_u8, rep_d8;
    CHECK(brep_boolean_exec(&ctx, &sh_union8, &wit_u8, &sh_poly8, &sh_box8, BREP_OP_UNION) == BREP_OK,
          "deg8 UNION exec");
    CHECK(brep_cert_check(&ctx, &rep_u8, &wit_u8, &sh_union8, &sh_poly8, &sh_box8) == BREP_OK,
          "deg8 UNION brep_cert_check == BREP_OK");
    if (rep_u8.status != BREP_OK) fprintf(stderr, "  deg8 UNION cert fail: %s\n", rep_u8.fail_reason);

    CHECK(brep_boolean_exec(&ctx, &sh_diff8, &wit_d8, &sh_poly8, &sh_box8, BREP_OP_DIFFERENCE) == BREP_OK,
          "deg8 DIFF exec");
    CHECK(brep_cert_check(&ctx, &rep_d8, &wit_d8, &sh_diff8, &sh_poly8, &sh_box8) == BREP_OK,
          "deg8 DIFF brep_cert_check == BREP_OK");
    if (rep_d8.status != BREP_OK) fprintf(stderr, "  deg8 DIFF cert fail: %s\n", rep_d8.fail_reason);

    double vol_b8 = brep_shell_exact_volume(&sh_box8);
    double vol_u8 = brep_shell_exact_volume(&sh_union8);
    double vol_d8 = brep_shell_exact_volume(&sh_diff8);
    CHECK(fabs((vol_u8 - vol_b8) - vol_d8) < 1e-4,
          "deg8 volume conservation Vol(A U B) - Vol(B) == Vol(A \\ B)");

    BrepMeshOut mesh8; brep_mesh_init(&mesh8);
    CHECK(brep_export_mesh(&ctx, &mesh8, &sh_union8, 8u, 0ULL) == BREP_OK &&
          brep_x64_verify_mesh_out_watertight(&ctx, &mesh8) == BREP_OK,
          "deg8 UNION watertight mesh");
    brep_mesh_free(&mesh8);

    const char *step8 = "/tmp/test_nf_prim_deg8_union.step";
    BrepStepVerifyReport srep8;
    CHECK(brep_export_step(&sh_union8, step8) == BREP_OK &&
          brep_verify_step_watertight(step8, &sh_union8, &srep8) == BREP_OK,
          "deg8 UNION watertight STEP");
    unlink(step8);

    brep_witness_free(&wit_u8); brep_witness_free(&wit_d8);
    brep_shell_free(&sh_poly8); brep_shell_free(&sh_box8);
    brep_shell_free(&sh_union8); brep_shell_free(&sh_diff8);
    for (int i = 0; i < 4; i++) { nfe_clear(&vx[i]); nfe_clear(&vy[i]); }
    nfe_clear(&zero8); nfe_clear(&s2p3); nfe_clear(&s3p5); nfe_clear(&half);
    nfe_clear(&bx0); nfe_clear(&by0); nfe_clear(&bz0);
    nfe_clear(&bx1); nfe_clear(&by1); nfe_clear(&bz1);
    nfe_clear(&s2); nfe_clear(&s3); nfe_clear(&s5);
    nf_clear(&nf8);
}

static void make_pow10_str(char *buf, size_t sz, int sign, u32 exp10) {
    size_t pos = 0;
    if (sign < 0 && pos + 1 < sz) buf[pos++] = '-';
    if (pos + 1 < sz) buf[pos++] = '1';
    for (u32 i = 0; i < exp10 && pos + 1 < sz; i++) buf[pos++] = '0';
    buf[pos] = '\0';
}

/* ============================================================================
 * TEST 6: Adversarial IEEE-754 Filter & Tier-3 Regressions (P0-1, P0-2, P1-3)
 * ============================================================================ */
static void test_adversarial_fp_filters_and_tier3(void) {
    printf("=== Test 6: Adversarial FP Filter Soundness (P0-1, P0-2) & Tier-3 (P1-3) ===\n");
    char sbuf[512];

    /* 6a. P0-1: M(z) = 10^108 * z^2 - 1 on [0, 1] (root theta = 10^-54), e = z - 10^-51 < 0 */
    {
        BrepBigInt mp[3];
        for (int i = 0; i < 3; i++) brep_bi_init(&mp[i]);
        brep_bi_set_i64(&mp[0], -1);
        brep_bi_set_i64(&mp[1], 0);
        make_pow10_str(sbuf, sizeof(sbuf), +1, 108u);
        CHECK(brep_bi_set_dec_str(&mp[2], sbuf), "P0-1 parse 10^108");

        BrepBigRat lo, hi;
        br_init(&lo); br_init(&hi);
        br_set_i64(&lo, 0, 1); br_set_i64(&hi, 1, 1);
        BrepNumField nf;
        nf_init_primitive(&nf, 2u, mp, &lo, &hi);
        CHECK(isnan(nf.theta_approx), "P0-1 uncertified wide/tiny root sets theta_approx = NAN");

        /* e = -10^-51 + z (exact value = 10^-54 - 10^-51 = -9.99e-52 < 0) */
        BrepNfElem e, x1, y0, y1, z0, z1;
        nfe_init(&e, 2u); nfe_init(&x1, 2u); nfe_init(&y0, 2u);
        nfe_init(&y1, 2u); nfe_init(&z0, 2u); nfe_init(&z1, 2u);
        BrepBigRat m_eps; br_init(&m_eps);
        brep_bi_set_i64(&m_eps.num, -1);
        make_pow10_str(sbuf, sizeof(sbuf), +1, 51u);
        CHECK(brep_bi_set_dec_str(&m_eps.den, sbuf), "P0-1 parse 10^51");
        br_copy(nfe_at(&e, 0), &m_eps);
        br_set_i64(nfe_at(&e, 1), 1, 1);

        CHECK(nfe_sgn(&nf, &e) == -1, "P0-1 exact nfe_sgn(10^-54 - 10^-51) == -1");
        double ev = nfe_to_double(&nf, &e);
        double exp_ev = -9.99e-52;
        CHECK(isfinite(ev) && fabs(ev - exp_ev) <= 1e-12 * fabs(exp_ev),
              "P0-1 nfe_to_double(10^-54 - 10^-51) ~ -9.99e-52");

        /* Verify fb64_from_nfe (via box surface proxy.center[0]) does NOT give false positive interval! */
        nfe_set_i64(&x1, 2u, 1, 1);
        nfe_set_i64(&y0, 2u, 0, 1); nfe_set_i64(&y1, 2u, 1, 1);
        nfe_set_i64(&z0, 2u, 0, 1); nfe_set_i64(&z1, 2u, 1, 1);
        BrepShell bx;
        CHECK(brep_make_box_nf(&bx, &nf, &e, &y0, &z0, &x1, &y1, &z1) == BREP_OK, "P0-1 box");
        bool checked_proxy = false;
        for (u32 si = 0; si < bx.n_surfs; si++) {
            if (nfe_eq_exact_poly(&nf, &bx.surfs[si].origin.x, &e)) {
                CHECK(fb64_sgn(bx.surfs[si].proxy.center[0]) <= 0,
                      "P0-1 fb64_from_nfe does not produce false positive interval");
                checked_proxy = true;
            }
        }
        CHECK(checked_proxy, "P0-1 checked at least one surface proxy with origin.x == e");

        brep_shell_free(&bx);
        br_clear(&m_eps);
        nfe_clear(&e); nfe_clear(&x1); nfe_clear(&y0);
        nfe_clear(&y1); nfe_clear(&z0); nfe_clear(&z1);
        nf_clear(&nf);
        br_clear(&lo); br_clear(&hi);
        for (int i = 0; i < 3; i++) brep_bi_clear(&mp[i]);
    }

    /* 6b. P0-2: M(z) = 10^360 * z^12 - 2 on [0, 1] (theta = 2^(1/12)*10^-30 ~ 1.059e-30),
     *     e = 10^-40 - 10^300 * z^11 (th^11 ~ 1.88e-330 underflows double to 0!) */
    {
        BrepBigInt mp[13];
        for (int i = 0; i < 13; i++) brep_bi_init(&mp[i]);
        brep_bi_set_i64(&mp[0], -2);
        make_pow10_str(sbuf, sizeof(sbuf), +1, 360u);
        CHECK(brep_bi_set_dec_str(&mp[12], sbuf), "P0-2 parse 10^360");

        BrepBigRat lo, hi;
        br_init(&lo); br_init(&hi);
        br_set_i64(&lo, 0, 1); br_set_i64(&hi, 1, 1);
        BrepNumField nf;
        nf_init_primitive(&nf, 12u, mp, &lo, &hi);
        double th_ref = pow(2.0, 1.0 / 12.0) * 1e-30;
        CHECK(isfinite(nf.theta_approx) && fabs(nf.theta_approx - th_ref) <= 1e-13 * th_ref,
              "P0-2 theta_approx certified at ~1.059e-30");

        /* e = 10^-40 - 10^300 * z^11 (exact value ~ -1.88774862536e-30 < 0) */
        BrepNfElem e, x1, y0, y1, z0, z1;
        nfe_init(&e, 12u); nfe_init(&x1, 12u); nfe_init(&y0, 12u);
        nfe_init(&y1, 12u); nfe_init(&z0, 12u); nfe_init(&z1, 12u);
        BrepBigRat c0, c11;
        br_init(&c0); br_init(&c11);
        brep_bi_set_i64(&c0.num, 1);
        make_pow10_str(sbuf, sizeof(sbuf), +1, 40u);
        CHECK(brep_bi_set_dec_str(&c0.den, sbuf), "P0-2 parse 10^40");
        make_pow10_str(sbuf, sizeof(sbuf), -1, 300u);
        CHECK(brep_bi_set_dec_str(&c11.num, sbuf), "P0-2 parse -10^300");
        brep_bi_set_i64(&c11.den, 1);
        br_copy(nfe_at(&e, 0), &c0);
        br_copy(nfe_at(&e, 11), &c11);

        CHECK(nfe_sgn(&nf, &e) == -1, "P0-2 exact nfe_sgn(10^-40 - 10^300*th^11) == -1 (no underflow!)");
        double ev = nfe_to_double(&nf, &e);
        double exp_ev = 1e-40 - pow(2.0, 11.0 / 12.0) * 1e-30;
        CHECK(isfinite(ev) && fabs(ev - exp_ev) <= 1e-12 * fabs(exp_ev),
              "P0-2 nfe_to_double matches -2^(11/12)*10^-30");

        /* Verify fb64_from_nfe (via box proxy) does NOT produce a false positive interval! */
        nfe_set_i64(&x1, 12u, 1, 1);
        nfe_set_i64(&y0, 12u, 0, 1); nfe_set_i64(&y1, 12u, 1, 1);
        nfe_set_i64(&z0, 12u, 0, 1); nfe_set_i64(&z1, 12u, 1, 1);
        BrepShell bx;
        CHECK(brep_make_box_nf(&bx, &nf, &e, &y0, &z0, &x1, &y1, &z1) == BREP_OK, "P0-2 box");
        bool checked_proxy = false;
        for (u32 si = 0; si < bx.n_surfs; si++) {
            if (nfe_eq_exact_poly(&nf, &bx.surfs[si].origin.x, &e)) {
                CHECK(fb64_sgn(bx.surfs[si].proxy.center[0]) <= 0,
                      "P0-2 fb64_from_nfe does not produce false positive interval");
                checked_proxy = true;
            }
        }
        CHECK(checked_proxy, "P0-2 checked at least one surface proxy with origin.x == e");

        /* Also test nonzero coefficient underflow (c0 = -10^-350, c1 = 0 -> sgn == -1) */
        BrepNfElem e_tiny;
        nfe_init(&e_tiny, 12u);
        brep_bi_set_i64(&nfe_at(&e_tiny, 0)->num, -1);
        make_pow10_str(sbuf, sizeof(sbuf), +1, 350u);
        CHECK(brep_bi_set_dec_str(&nfe_at(&e_tiny, 0)->den, sbuf), "P0-2 parse 10^350");
        CHECK(nfe_sgn(&nf, &e_tiny) == -1, "P0-2 nonzero subnormal/underflow coeff c0=-10^-350 -> sgn -1");
        nfe_clear(&e_tiny);

        brep_shell_free(&bx);
        br_clear(&c0); br_clear(&c11);
        nfe_clear(&e); nfe_clear(&x1); nfe_clear(&y0);
        nfe_clear(&y1); nfe_clear(&z0); nfe_clear(&z1);
        nf_clear(&nf);
        br_clear(&lo); br_clear(&hi);
        for (int i = 0; i < 13; i++) brep_bi_clear(&mp[i]);
    }

    /* 6c. P1-3a: Endpoint roots (m_slo == 0 on [2, 3] and m_shi == 0 on [1, 2]) for M(z) = z^2 - 4,
     *     with extreme cancellation e = 10^25 * z - (2*10^25 - 7) == 7.0 (defeats double & long double!) */
    {
        const i64 mp[3] = { -4, 0, 1 };
        BrepNumField nf_lo_rt, nf_hi_rt;
        init_prim_i64(&nf_lo_rt, 2u, mp, 2, 1, 3, 1); /* m_slo == 0 */
        init_prim_i64(&nf_hi_rt, 2u, mp, 1, 1, 2, 1); /* m_shi == 0 */

        BrepNfElem e;
        nfe_init(&e, 2u);
        CHECK(brep_bi_set_dec_str(&nfe_at(&e, 0)->num, "-19999999999999999999999993"), "P1-3a parse c0");
        brep_bi_set_i64(&nfe_at(&e, 0)->den, 1);
        CHECK(brep_bi_set_dec_str(&nfe_at(&e, 1)->num, "10000000000000000000000000"), "P1-3a parse c1");
        brep_bi_set_i64(&nfe_at(&e, 1)->den, 1);

        CHECK(nfe_sgn(&nf_lo_rt, &e) == +1 && fabs(nfe_to_double(&nf_lo_rt, &e) - 7.0) < 1e-12,
              "P1-3a endpoint root m_slo==0 Tier-3 nfe_to_double == 7.0 exact");
        CHECK(nfe_sgn(&nf_hi_rt, &e) == +1 && fabs(nfe_to_double(&nf_hi_rt, &e) - 7.0) < 1e-12,
              "P1-3a endpoint root m_shi==0 Tier-3 nfe_to_double == 7.0 exact");

        nfe_clear(&e);
        nf_clear(&nf_lo_rt); nf_clear(&nf_hi_rt);
    }

    /* 6d. P1-3b: < 8 ULP bracket around sqrt(2) (2 ULPs wide) with high-cancellation elements
     *     forcing Tier-3 exact BrepBigRat Horner-interval bisection! */
    {
        BrepBigInt mp[3];
        for (int i = 0; i < 3; i++) brep_bi_init(&mp[i]);
        brep_bi_set_i64(&mp[0], -2); brep_bi_set_i64(&mp[1], 0); brep_bi_set_i64(&mp[2], 1);

        double s2d = sqrt(2.0);
        double d_lo = nextafter(s2d, -INFINITY);
        double d_hi = nextafter(s2d, INFINITY);
        BrepBigRat lo, hi;
        br_init(&lo); br_init(&hi);
        br_set_double_exact(&lo, d_lo);
        br_set_double_exact(&hi, d_hi);
        BrepNumField nf_tight;
        nf_init_primitive(&nf_tight, 2u, mp, &lo, &hi);

        /* Case 1: e12 = 10^12 * z - 1414213562373 (~0.0950488016887242) */
        BrepNfElem e12, e20;
        nfe_init(&e12, 2u); nfe_init(&e20, 2u);
        br_set_i64(nfe_at(&e12, 0), -1414213562373LL, 1);
        br_set_i64(nfe_at(&e12, 1), 1000000000000LL, 1);
        double v12 = nfe_to_double(&nf_tight, &e12);
        CHECK(nfe_sgn(&nf_tight, &e12) == +1 && fabs(v12 - 0.0950488016887242) < 1e-12,
              "P1-3b <8 ULP bracket 10^12*sqrt(2) - floor accurate to 1e-12");

        /* Case 2: e20 = 10^20 * z - 141421356237309504880 (~0.16887242096980787; defeats both double & long double!) */
        CHECK(brep_bi_set_dec_str(&nfe_at(&e20, 0)->num, "-141421356237309504880"), "P1-3b parse fl20");
        brep_bi_set_i64(&nfe_at(&e20, 0)->den, 1);
        CHECK(brep_bi_set_dec_str(&nfe_at(&e20, 1)->num, "100000000000000000000"), "P1-3b parse 10^20");
        brep_bi_set_i64(&nfe_at(&e20, 1)->den, 1);
        double v20 = nfe_to_double(&nf_tight, &e20);
        CHECK(nfe_sgn(&nf_tight, &e20) == +1 && fabs(v20 - 0.16887242096980787) < 1e-12,
              "P1-3b <8 ULP bracket Tier-3 exact Horner bisection on 10^20*sqrt(2) - floor");

        nfe_clear(&e12); nfe_clear(&e20);
        nf_clear(&nf_tight);
        br_clear(&lo); br_clear(&hi);
        for (int i = 0; i < 3; i++) brep_bi_clear(&mp[i]);
    }
}

int main(void) {
    test_deg4_pentagon_field();
    test_deg8_three_radical_field();
    test_deg16_and_bigint_minpoly();
    test_d5_dynamic_splitting();
    test_brep_solids_deg4_and_deg8();
    test_adversarial_fp_filters_and_tier3();

    printf("\n=== TEST_NF_PRIMITIVE SUMMARY: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
