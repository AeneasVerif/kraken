/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Standalone Zero-Unverified-C11 Live SysV x86-64 Silicon E2E & Exploit Regression Test
 * for ALL 24 Exported Kernel-Verified Stage-V2 Exact Algebraic Runtime Functions emitted by
 * `scripts/EmitVKernelAlgAsm.lean` (from `NativeBRepVKernelAlg.brepVKernelAlgReal`,
 * `<= std3`, `0 sorry`, `0` relocations, ZERO `brep_exact_core.c` linked!).
 */
#define BREP_LINK_VERIFIED_X64_VKERNEL_ALG 1
#include "brep_vkernel_alg_proto.h"

#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BREP_ERR_OOM         0ULL
#define BREP_OK              1ULL
#define BREP_ERR_BUDGET      2ULL
#define BREP_ERR_DEGENERATE  3ULL
#define BREP_ERR_UNSUPPORTED 4ULL
#define BREP_ERR_CAPACITY    5ULL
#define BREP_ERR_CERT_FAIL   6ULL

static int g_checks = 0;

#define CHECK(cond) do {                                                        \
    g_checks++;                                                                 \
    if (!(cond)) {                                                              \
        fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond);      \
        exit(1);                                                                \
    }                                                                           \
} while (0)

typedef struct {
    uint64_t       *limbs;
    BrepVkAlgNum    tmp[16];
    BrepVkAlgArena  arena;
    BrepVkAlgNum   *scr_nums;
    BrepVkAlgPoly1  scr_polys[32];
    BrepVkAlgPoly2  scr_bivs[8];
    BrepVkAlgRat    scr_rats[16];
    BrepVkAlgScratch scr;
} TestEnv;

static void env_init(TestEnv *e, uint64_t limb_cap) {
    memset(e, 0, sizeof(*e));
    e->limbs = (uint64_t *)calloc((size_t)limb_cap, sizeof(uint64_t));
    e->scr_nums = (BrepVkAlgNum *)calloc(4096, sizeof(BrepVkAlgNum));
    CHECK(e->limbs != NULL && e->scr_nums != NULL);
    e->arena.limbs = e->limbs;
    e->arena.len = 0ULL;
    e->arena.cap = limb_cap;
    e->arena.tmp = e->tmp;
    e->scr.poly_nums = e->scr_nums;
    e->scr.poly_cap = 4096ULL;
    e->scr.polys = e->scr_polys;
    e->scr.polys_cap = 32ULL;
    e->scr.bivs = e->scr_bivs;
    e->scr.bivs_cap = 8ULL;
    e->scr.rats = e->scr_rats;
    e->scr.rats_cap = 16ULL;
}

static void env_reset(TestEnv *e) {
    e->arena.len = 0ULL;
}

static void env_free(TestEnv *e) {
    free(e->limbs);
    free(e->scr_nums);
}

static BrepVkAlgNum push_i64(BrepVkAlgArena *a, int64_t v) {
    BrepVkAlgNum n = { a->len, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return n;
    uint64_t mag = (v < 0LL) ? (uint64_t)(-(v + 1LL)) + 1ULL : (uint64_t)v;
    n.neg = (v < 0LL) ? 1ULL : 0ULL;
    while (mag != 0ULL) {
        CHECK(a->len < a->cap);
        a->limbs[a->len++] = mag & BREP_VKALG_LIMB_MASK;
        mag >>= 32;
        n.len++;
    }
    return n;
}

static BrepVkAlgNum push_limbs(BrepVkAlgArena *a, const uint32_t *ls, size_t cnt, uint64_t neg) {
    while (cnt > 0 && ls[cnt - 1] == 0u) cnt--;
    BrepVkAlgNum n = { a->len, (uint64_t)cnt, cnt ? neg : 0ULL, 0ULL };
    for (size_t i = 0; i < cnt; i++) {
        CHECK(a->len < a->cap);
        a->limbs[a->len++] = (uint64_t)ls[i];
    }
    return n;
}

static BrepVkAlgRat push_rat(BrepVkAlgArena *a, int64_t p, int64_t q) {
    CHECK(q > 0LL);
    BrepVkAlgRat r;
    r.num = push_i64(a, p);
    r.den = push_i64(a, q);
    return r;
}

static int num_eq_i64(const BrepVkAlgArena *a, const BrepVkAlgNum *n, int64_t exp) {
    if (exp == 0LL) return (n->len == 0ULL && n->neg == 0ULL);
    uint64_t mag = (exp < 0LL) ? (uint64_t)(-(exp + 1LL)) + 1ULL : (uint64_t)exp;
    uint64_t eneg = (exp < 0LL) ? 1ULL : 0ULL;
    if (n->neg != eneg) return 0;
    uint64_t lo = mag & BREP_VKALG_LIMB_MASK;
    uint64_t hi = mag >> 32;
    if (hi == 0ULL) return n->len == 1ULL && a->limbs[n->off] == lo;
    return n->len == 2ULL && a->limbs[n->off] == lo && a->limbs[n->off + 1ULL] == hi;
}

static double num_to_double(const BrepVkAlgArena *a, const BrepVkAlgNum *n) {
    double acc = 0.0, base = 1.0;
    for (uint64_t i = 0; i < n->len; i++) {
        acc += (double)a->limbs[n->off + i] * base;
        base *= 4294967296.0;
    }
    return n->neg ? -acc : acc;
}

static double rat_to_double(const BrepVkAlgArena *a, const BrepVkAlgRat *r) {
    return num_to_double(a, &r->num) / num_to_double(a, &r->den);
}

static BrepVkAlgPoly1 make_poly1(BrepVkAlgArena *a, BrepVkAlgNum *buf, size_t cap,
                                 const int64_t *cs, size_t len) {
    while (len > 0 && cs[len - 1] == 0LL) len--;
    CHECK(len <= cap);
    BrepVkAlgPoly1 p = { buf, (uint64_t)len, (uint64_t)cap, 0ULL };
    for (size_t i = 0; i < len; i++) buf[i] = push_i64(a, cs[i]);
    return p;
}

static BrepVkAlgPoly2 make_poly2(BrepVkAlgArena *a, BrepVkAlgNum *buf,
                                 size_t len_u, size_t len_v, const int64_t *grid_v_major) {
    BrepVkAlgPoly2 f = { buf, (uint64_t)len_u, (uint64_t)len_v, (uint64_t)len_u };
    for (size_t j = 0; j < len_v; j++) {
        for (size_t i = 0; i < len_u; i++) {
            buf[j * len_u + i] = push_i64(a, grid_v_major[j * len_u + i]);
        }
    }
    return f;
}

/* ============================================================================
 * 1. Exact Multi-Limb VkBigInt (> 2^128) & Certified Dyadic Ball Filter
 * ============================================================================ */

static void test_bigint_and_ball(TestEnv *e) {
    env_reset(e);
    /* 1a. Multi-limb (> 2^128) add, sub, mul, div_exact, gcd, cmp */
    uint32_t a_ls[5] = { 0x12345678u, 0x9ABCDEF0u, 0xFEDCBA98u, 0x76543210u, 0x00000005u };
    uint32_t b_ls[4] = { 0x00000007u, 0x11111111u, 0x22222222u, 0x33333333u };
    BrepVkAlgNum a = push_limbs(&e->arena, a_ls, 5, 0ULL);
    BrepVkAlgNum b = push_limbs(&e->arena, b_ls, 4, 1ULL);
    BrepVkAlgNum prod, quot, sum, diff, g;
    CHECK(leanqbe_brep_vkalg_bi_cmp_mag(e->arena.limbs, a.off, a.len, b.off, b.len) == 1LL);
    CHECK(leanqbe_brep_vkalg_bi_cmp(e->arena.limbs, &a, &b) == 1LL);
    CHECK(leanqbe_brep_vkalg_bi_mul(&e->arena, &a, &b, &prod) == BREP_OK);
    CHECK(prod.neg == 1ULL && prod.len >= 8ULL);
    CHECK(leanqbe_brep_vkalg_bi_div_exact(&e->arena, &prod, &b, &quot) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_cmp(e->arena.limbs, &quot, &a) == 0LL);
    CHECK(leanqbe_brep_vkalg_bi_div_exact(&e->arena, &prod, &a, &quot) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_cmp(e->arena.limbs, &quot, &b) == 0LL);
    /* Non-divisible fails closed with BREP_ERR_CERT_FAIL */
    BrepVkAlgNum one = push_i64(&e->arena, 1LL);
    BrepVkAlgNum prod_p1;
    CHECK(leanqbe_brep_vkalg_bi_add_sub(&e->arena, &prod, &one, 0ULL, &prod_p1) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_div_exact(&e->arena, &prod_p1, &b, &quot) == BREP_ERR_CERT_FAIL);
    /* a + b - b == a */
    CHECK(leanqbe_brep_vkalg_bi_add_sub(&e->arena, &a, &b, 0ULL, &sum) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_add_sub(&e->arena, &sum, &b, 1ULL, &diff) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_cmp(e->arena.limbs, &diff, &a) == 0LL);
    /* Multi-limb GCD: gcd(k*a, k*b) = k * gcd(a, b) */
    BrepVkAlgNum k3 = push_i64(&e->arena, 999983LL);
    BrepVkAlgNum ka, kb, g1, g2, g2_exp;
    CHECK(leanqbe_brep_vkalg_bi_mul(&e->arena, &a, &k3, &ka) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_mul(&e->arena, &b, &k3, &kb) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_gcd(&e->arena, &a, &b, &g1) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_gcd(&e->arena, &ka, &kb, &g2) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_mul(&e->arena, &g1, &k3, &g2_exp) == BREP_OK);
    CHECK(leanqbe_brep_vkalg_bi_cmp(e->arena.limbs, &g2, &g2_exp) == 0LL);
    CHECK(leanqbe_brep_vkalg_bi_gcd_u64(1071ULL, 462ULL) == 21ULL);
    CHECK(leanqbe_brep_vkalg_bi_gcd_u64(0ULL, 0ULL) == 0ULL);
    CHECK(leanqbe_brep_vkalg_bi_gcd_u64(UINT64_MAX, 0ULL) == UINT64_MAX);
    (void)g;

    /* 1b. Certified Dyadic Ball Filter: P(x) = x^2 - 2 */
    BrepVkAlgNum pbuf[8];
    int64_t p_cs[3] = { -2LL, 0LL, 1LL };
    BrepVkAlgPoly1 p = make_poly1(&e->arena, pbuf, 8, p_cs, 3);
    int64_t sgn = 99LL;
    /* Ball [1.45, 1.55] -> [1485 - 52, 1485 + 52] * 2^-10 strictly > sqrt(2) => +1! */
    BrepVkAlgBall b_hi = { 1536LL, 32ULL, -10LL, 0ULL }; /* [1.46875, 1.53125] */
    CHECK(leanqbe_brep_vkalg_ball_eval_poly1(e->arena.limbs, &p, &b_hi, &sgn) == BREP_OK);
    CHECK(sgn == 1LL);
    /* Ball [1.34375, 1.40625] strictly < sqrt(2) => -1! */
    BrepVkAlgBall b_lo = { 1408LL, 32ULL, -10LL, 0ULL };
    CHECK(leanqbe_brep_vkalg_ball_eval_poly1(e->arena.limbs, &p, &b_lo, &sgn) == BREP_OK);
    CHECK(sgn == -1LL);
    /* Ball [1.40625, 1.421875] straddles sqrt(2) => 0 (escalate)! */
    BrepVkAlgBall b_str = { 1448LL, 8ULL, -10LL, 0ULL };
    CHECK(leanqbe_brep_vkalg_ball_eval_poly1(e->arena.limbs, &p, &b_str, &sgn) == BREP_OK);
    CHECK(sgn == 0LL);
}

/* ============================================================================
 * 2. Univariate Polynomials, Square-Free, Sturm (Wilkinson/Mignotte), & AlgReal
 * ============================================================================ */

static void test_poly1_sturm_and_algreal(TestEnv *e) {
    env_reset(e);
    BrepVkAlgNum b0[33], b1[33], b2[33], b3[33], b4[33];
    /* 2a. Square-free stripping on (x^2 - 2)^2 = x^4 - 4x^2 + 4 */
    int64_t sq_cs[5] = { 4LL, 0LL, -4LL, 0LL, 1LL };
    BrepVkAlgPoly1 psq = make_poly1(&e->arena, b0, 33, sq_cs, 5);
    BrepVkAlgPoly1 psf = { b2, 0ULL, 33ULL, 0ULL };
    CHECK(leanqbe_brep_vkalg_poly1_squarefree(&e->arena, &psq, &psf, &e->scr) == BREP_OK);
    CHECK(psf.len == 3ULL);
    CHECK(num_eq_i64(&e->arena, &psf.c[0], -2LL) && num_eq_i64(&e->arena, &psf.c[1], 0LL) &&
          num_eq_i64(&e->arena, &psf.c[2], 1LL));

    /* 2b. Sturm count on (x^2 - 2)^2 over (-inf, +inf) = 2, over (0, 2] = 1, over (1, 2] = 1 */
    uint64_t cnt = 99ULL;
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &psq, NULL, NULL, &cnt, &e->scr)
          == BREP_OK);
    CHECK(cnt == 2ULL);
    BrepVkAlgRat r0 = push_rat(&e->arena, 0LL, 1LL);
    BrepVkAlgRat r2 = push_rat(&e->arena, 2LL, 1LL);
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &psq, &r0, &r2, &cnt, &e->scr) == BREP_OK);
    CHECK(cnt == 1ULL);

    /* 2c. Wilkinson degree-6 polynomial (x-1)(x-2)(x-3)(x-4)(x-5)(x-6) =
     *     x^6 - 21 x^5 + 175 x^4 - 735 x^3 + 1624 x^2 - 1764 x + 720 */
    int64_t wilk_cs[7] = { 720LL, -1764LL, 1624LL, -735LL, 175LL, -21LL, 1LL };
    BrepVkAlgPoly1 wilk = make_poly1(&e->arena, b1, 33, wilk_cs, 7);
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &wilk, NULL, NULL, &cnt, &e->scr)
          == BREP_OK);
    CHECK(cnt == 6ULL);
    /* Exact endpoint root test: (1, 4] must contain {2, 3, 4} = 3 roots! */
    BrepVkAlgRat r1 = push_rat(&e->arena, 1LL, 1LL);
    BrepVkAlgRat r4 = push_rat(&e->arena, 4LL, 1LL);
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &wilk, &r1, &r4, &cnt, &e->scr)
          == BREP_OK);
    CHECK(cnt == 3ULL);

    /* 2d. Mignotte polynomial x^5 - (100x - 1)^2 = x^5 - 10000 x^2 + 200 x - 1:
     *     Has two ultra-close positive roots near 1/100 separated by ~10^-5 + one root near 21.5! */
    int64_t mig_cs[6] = { -1LL, 200LL, -10000LL, 0LL, 0LL, 1LL };
    BrepVkAlgPoly1 mig = make_poly1(&e->arena, b1, 33, mig_cs, 6);
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &mig, NULL, NULL, &cnt, &e->scr)
          == BREP_OK);
    CHECK(cnt == 3ULL);
    BrepVkAlgRat m_lo = push_rat(&e->arena, 9LL, 1000LL);
    BrepVkAlgRat m_hi = push_rat(&e->arena, 11LL, 1000LL);
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &mig, &m_lo, &m_hi, &cnt, &e->scr)
          == BREP_OK);
    CHECK(cnt == 2ULL);

    /* 2e. Exact VkAlgReal refine & comparison: sqrt(2) < phi = (1+sqrt(5))/2 < sqrt(3),
     *     plus exact equality between sqrt(2) on [1, 2] and sqrt(2) on [7/5, 3/2]! */
    int64_t s2_cs[3] = { -2LL, 0LL, 1LL };
    int64_t s3_cs[3] = { -3LL, 0LL, 1LL };
    int64_t phi_cs[3] = { -1LL, -1LL, 1LL };
    BrepVkAlgReal a_s2 = { make_poly1(&e->arena, b1, 33, s2_cs, 3),
                           push_rat(&e->arena, 1LL, 1LL), push_rat(&e->arena, 2LL, 1LL) };
    BrepVkAlgReal a_s2b = { make_poly1(&e->arena, b2, 33, s2_cs, 3),
                            push_rat(&e->arena, 7LL, 5LL), push_rat(&e->arena, 3LL, 2LL) };
    BrepVkAlgReal a_phi = { make_poly1(&e->arena, b3, 33, phi_cs, 3),
                            push_rat(&e->arena, 1LL, 1LL), push_rat(&e->arena, 2LL, 1LL) };
    BrepVkAlgReal a_s3 = { make_poly1(&e->arena, b4, 33, s3_cs, 3),
                           push_rat(&e->arena, 1LL, 1LL), push_rat(&e->arena, 2LL, 1LL) };
    int64_t cmp = 99LL;
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_s2, &a_s2b, &cmp, &e->scr) == BREP_OK);
    CHECK(cmp == 0LL);
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_s2, &a_phi, &cmp, &e->scr) == BREP_OK);
    CHECK(cmp == -1LL);
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_phi, &a_s3, &cmp, &e->scr) == BREP_OK);
    CHECK(cmp == -1LL);
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_s3, &a_s2, &cmp, &e->scr) == BREP_OK);
    CHECK(cmp == 1LL);
    /* Reducible equal VkAlgReal: sqrt(2) from (x^2-2)(x^2-3) = x^4 - 5x^2 + 6 on [1, 3/2]
     * vs sqrt(2) from x^2 - 2 on [7/5, 3/2], and vs sqrt(3) on [3/2, 2]! */
    BrepVkAlgNum b5[33];
    int64_t red_cs[5] = { 6LL, 0LL, -5LL, 0LL, 1LL };
    BrepVkAlgReal a_red_s2 = { make_poly1(&e->arena, b5, 33, red_cs, 5),
                               push_rat(&e->arena, 1LL, 1LL), push_rat(&e->arena, 3LL, 2LL) };
    BrepVkAlgReal a_red_s3 = { a_red_s2.poly,
                               push_rat(&e->arena, 3LL, 2LL), push_rat(&e->arena, 2LL, 1LL) };
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_red_s2, &a_s2b, &cmp, &e->scr) == BREP_OK);
    CHECK(cmp == 0LL);
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_red_s2, &a_red_s3, &cmp, &e->scr)
          == BREP_OK);
    CHECK(cmp == -1LL);
    CHECK(leanqbe_brep_vkalg_algreal_cmp(&e->arena, &a_red_s3, &a_s3, &cmp, &e->scr) == BREP_OK);
    CHECK(cmp == 0LL);
    /* Refine sqrt(2) by 32 steps and check tight precision < 10^-9 */
    CHECK(leanqbe_brep_vkalg_algreal_refine(&e->arena, &a_s2, 32ULL, &e->scr) == BREP_OK);
    double lo_d = rat_to_double(&e->arena, &a_s2.lo);
    double hi_d = rat_to_double(&e->arena, &a_s2.hi);
    CHECK(lo_d < sqrt(2.0) && sqrt(2.0) < hi_d && (hi_d - lo_d) < 1e-9);

    /* 2f. poly1_deriv, poly1_pseudo_rem, poly1_gcd_prs explicit checks */
    BrepVkAlgNum dp_buf[33], pr_buf[33], gcd_buf[33];
    BrepVkAlgPoly1 dp = { dp_buf, 0ULL, 33ULL, 0ULL };
    BrepVkAlgPoly1 pr = { pr_buf, 0ULL, 33ULL, 0ULL };
    BrepVkAlgPoly1 gg = { gcd_buf, 0ULL, 33ULL, 0ULL };
    CHECK(leanqbe_brep_vkalg_poly1_deriv(&e->arena, &psq, &dp) == BREP_OK);
    CHECK(dp.len == 4ULL && num_eq_i64(&e->arena, &dp.c[1], -8LL) &&
          num_eq_i64(&e->arena, &dp.c[3], 4LL));
    CHECK(leanqbe_brep_vkalg_poly1_pseudo_rem(&e->arena, &psq, &dp, &pr, &e->scr) == BREP_OK);
    CHECK(pr.len == 3ULL);
    CHECK(leanqbe_brep_vkalg_poly1_gcd_prs(&e->arena, &psq, &dp, &gg, &e->scr) == BREP_OK);
    CHECK(gg.len == 3ULL && num_eq_i64(&e->arena, &gg.c[0], -2LL) &&
          num_eq_i64(&e->arena, &gg.c[2], 1LL));
}

/* ============================================================================
 * 3. Bivariate Res_v, Disc_v, & ALL 4 Track G6 / Audit R182 Exploit Curves!
 * ============================================================================ */

static void test_bivariate_and_exploits(TestEnv *e) {
    env_reset(e);
    BrepVkAlgNum fbuf[169], gbuf[169], rbuf[33], dbuf[33], lbuf[33], ebuf[33];
    /* 3a. Intersecting circles:
     *   F(u, v) = u^2 + v^2 - 1  (v-major: v^0 -> -1 + u^2, v^1 -> 0, v^2 -> 1)
     *   G(u, v) = (u - 1)^2 + v^2 - 1 = u^2 - 2u + v^2
     *   Common roots at u = 1/2 (v = +-sqrt(3)/2), so Res_v(F, G) = (2u - 1)^2! */
    int64_t f_circ[9] = { -1, 0, 1,   0, 0, 0,   1, 0, 0 };
    int64_t g_circ[9] = {  0,-2, 1,   0, 0, 0,   1, 0, 0 };
    BrepVkAlgPoly2 F = make_poly2(&e->arena, fbuf, 3, 3, f_circ);
    BrepVkAlgPoly2 G = make_poly2(&e->arena, gbuf, 3, 3, g_circ);
    BrepVkAlgPoly1 R = { rbuf, 0ULL, 33ULL, 0ULL };
    BrepVkAlgPoly1 D = { dbuf, 0ULL, 33ULL, 0ULL };
    BrepVkAlgPoly1 LC = { lbuf, 0ULL, 33ULL, 0ULL };
    BrepVkAlgPoly1 EV = { ebuf, 0ULL, 33ULL, 0ULL };
    CHECK(leanqbe_brep_vkalg_poly2_lc_v(&F, &LC) == BREP_OK);
    CHECK(LC.len == 1ULL && num_eq_i64(&e->arena, &LC.c[0], 1LL));
    CHECK(leanqbe_brep_vkalg_poly2_resultant_v(&e->arena, &F, &G, &R, &e->scr) == BREP_OK);
    CHECK(R.len == 3ULL && num_eq_i64(&e->arena, &R.c[0], 1LL) &&
          num_eq_i64(&e->arena, &R.c[1], -4LL) && num_eq_i64(&e->arena, &R.c[2], 4LL));
    /* Disc_v(u^2 + v^2 - 1) = Res_v(u^2 + v^2 - 1, 2v) = 4*(u^2 - 1) */
    CHECK(leanqbe_brep_vkalg_poly2_disc_v(&e->arena, &F, &D, &e->scr) == BREP_OK);
    CHECK(D.len == 3ULL && num_eq_i64(&e->arena, &D.c[0], -4LL) &&
          num_eq_i64(&e->arena, &D.c[1], 0LL) && num_eq_i64(&e->arena, &D.c[2], 4LL));
    /* Partial derivatives dF/du = 2u, dF/dv = 2v */
    BrepVkAlgNum dfbuf[169];
    BrepVkAlgPoly2 dF = { dfbuf, 0ULL, 0ULL, 13ULL };
    CHECK(leanqbe_brep_vkalg_poly2_deriv_uv(&e->arena, &F, 0ULL, &dF) == BREP_OK);
    CHECK(dF.len_u == 2ULL && dF.len_v == 1ULL && num_eq_i64(&e->arena, &dF.c[1], 2LL));
    CHECK(leanqbe_brep_vkalg_poly2_deriv_uv(&e->arena, &F, 1ULL, &dF) == BREP_OK);
    CHECK(dF.len_u == 1ULL && dF.len_v == 2ULL && num_eq_i64(&e->arena, &dF.c[13], 2LL));
    /* Eval F at u = 1/2: 4 * F(1/2, v) = 4v^2 - 3 */
    BrepVkAlgRat half = push_rat(&e->arena, 1LL, 2LL);
    CHECK(leanqbe_brep_vkalg_poly2_eval_u_rat(&e->arena, &F, &half, &EV, &e->scr) == BREP_OK);
    CHECK(EV.len == 3ULL && num_eq_i64(&e->arena, &EV.c[0], -3LL) &&
          num_eq_i64(&e->arena, &EV.c[2], 4LL));

    /* Disjoint circles on (0, 1): x^2 + y^2 = 1 vs (x - 3)^2 + y^2 = 1 -> DISJOINT (1)! */
    BrepVkAlgNum gfar_buf[169];
    int64_t g_far[9] = { 8, -6, 1,   0, 0, 0,   1, 0, 0 };
    BrepVkAlgPoly2 Gfar = make_poly2(&e->arena, gfar_buf, 3, 3, g_far);
    BrepVkAlgRatRange rng01 = { push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL) };
    uint64_t disj = 99ULL;
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &F, &Gfar, &rng01, &disj, &e->scr)
          == BREP_OK);
    CHECK(disj == 1ULL);
    /* Intersecting circles F & G on (0, 1) -> NOT disjoint (0)! */
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &F, &G, &rng01, &disj, &e->scr)
          == BREP_OK);
    CHECK(disj == 0ULL);

    /* EXPLOIT 1: Vertical pole 100*(2u - 1)*(v - 1/2) - 1 = 0 =>
     *   (100*(2u - 1))*v + (-50*(2u - 1) - 1) = (-100u + 49) + (200u - 100)*v = 0 on [0, 1] */
    env_reset(e);
    int64_t pole_g[4] = { 49, -100,   -100, 200 };
    BrepVkAlgCurveSeg seg_pole = {
        make_poly2(&e->arena, fbuf, 2, 2, pole_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    BrepVkAlgLinHalf lin_v_ge0 = { push_i64(&e->arena, 0), push_i64(&e->arena, 1),
                                   push_i64(&e->arena, 0) };
    uint64_t cert = 99ULL;
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_pole, &lin_v_ge0, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL); /* REJECTED fail-closed by lc_v Sturm check! */

    /* EXPLOIT 2: Bulging algebraic arc escaping [0, 1]^2 while endpoints & midpoint stay inside!
     *   v = 1/2 + 40*u*(1-u)*(2u-1) => 2v - 1 + 160u^3 - 240u^2 + 80u = 0 on [0, 1]
     *   Endpoints (0, 1/2), (1, 1/2) & midpoint (1/2, 1/2) all satisfy v <= 1,
     *   but at u = 0.788, v ≈ 4.35 > 1! Check against 1 - v >= 0 => MUST REJECT! */
    env_reset(e);
    int64_t bulge_g[8] = { -1, 80, -240, 160,   2, 0, 0, 0 };
    BrepVkAlgCurveSeg seg_bulge = {
        make_poly2(&e->arena, fbuf, 4, 2, bulge_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    BrepVkAlgLinHalf lin_v_le1 = { push_i64(&e->arena, 0), push_i64(&e->arena, -1),
                                   push_i64(&e->arena, 1) };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_bulge, &lin_v_le1, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL); /* REJECTED fail-closed by Res_v Sturm check! */

    /* Positive control: benign parabola v = 1/4 + u*(1 - u) => 4v - 1 - 4u + 4u^2 = 0 on [0, 1]
     * lies strictly inside [0, 1]^2 (v in [1/4, 1/2]) => MUST CERTIFY 1 for both v>=0 & 1-v>=0! */
    int64_t good_g[6] = { -1, -4, 4,   4, 0, 0 };
    BrepVkAlgCurveSeg seg_good = {
        make_poly2(&e->arena, fbuf, 3, 2, good_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    BrepVkAlgLinHalf lin_v0 = { push_i64(&e->arena, 0), push_i64(&e->arena, 1),
                                push_i64(&e->arena, 0) };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_good, &lin_v0, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 1ULL);
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_good, &lin_v_le1, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 1ULL);

    /* EXPLOIT 3: Squared curve (2u - 2v^2 + 2v - 1)^2 = 0!
     *   = (4u^2 - 4u + 1) + (8u - 4)*v + (8 - 8u)*v^2 - 8*v^3 + 4*v^4
     *   v-squarefree strips to 2v^2 - 2v + (1 - 2u), so Disc_v != 0 & cert works on [3/8, 1/2]! */
    env_reset(e);
    int64_t sq_curve[15] = {
        1, -4, 4,
       -4,  8, 0,
        8, -8, 0,
       -8,  0, 0,
        4,  0, 0
    };
    BrepVkAlgPoly2 Fsq = make_poly2(&e->arena, fbuf, 3, 5, sq_curve);
    BrepVkAlgPoly1 Dsq = { dbuf, 0ULL, 33ULL, 0ULL };
    CHECK(leanqbe_brep_vkalg_poly2_disc_v(&e->arena, &Fsq, &Dsq, &e->scr) == BREP_OK);
    CHECK(Dsq.len == 2ULL); /* Non-zero linear discriminant! */
    BrepVkAlgCurveSeg seg_sq = {
        Fsq, push_rat(&e->arena, 3LL, 8LL), push_rat(&e->arena, 1LL, 2LL)
    };
    BrepVkAlgLinHalf lin_sq_v0 = { push_i64(&e->arena, 0), push_i64(&e->arena, 1),
                                   push_i64(&e->arena, 0) };
    BrepVkAlgLinHalf lin_sq_v1 = { push_i64(&e->arena, 0), push_i64(&e->arena, -1),
                                   push_i64(&e->arena, 1) };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_sq, &lin_sq_v0, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 1ULL);
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_sq, &lin_sq_v1, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 1ULL);

    /* EXPLOIT 4: Steep tangent parabola 2v - 1 = 10^11 * (2u^2 - 1)^2 touching v = 1/2
     *   at irrational u = sqrt(2)/2 in (0, 1)!
     *   F(u, v) = (-1 - 10^11*(4u^4 - 4u^2 + 1)) + 2v = 0 vs G(u, v) = -1 + 2v = 0!
     *   Res_v(F, G) = +-2 * 10^11 * (2u^2 - 1)^2 -> Sturm finds root sqrt(2)/2 -> CAUGHT (0)! */
    env_reset(e);
    int64_t K = 100000000000LL; /* 10^11 */
    int64_t steep_f[10] = { -1LL - K, 0LL, 4LL * K, 0LL, -4LL * K,   2LL, 0LL, 0LL, 0LL, 0LL };
    int64_t flat_g[2]   = { -1LL,   2LL };
    BrepVkAlgPoly2 Fsteep = make_poly2(&e->arena, fbuf, 5, 2, steep_f);
    BrepVkAlgPoly2 Gflat  = make_poly2(&e->arena, gbuf, 1, 2, flat_g);
    BrepVkAlgRatRange rng_st = { push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL) };
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &Fsteep, &Gflat, &rng_st,
                                                       &disj, &e->scr) == BREP_OK);
    CHECK(disj == 0ULL); /* CAUGHT exact irrational tangency at u = sqrt(2)/2! */

    /* P0-1 REGRESSIONS: Vertical-line u-content stripping exploits!
     *   (2u - 1)(v - 1)^2 = (-1 + 2u) + (2 - 4u)v + (-1 + 2u)v^2
     *   (2u - 1)(v - 2)^2 = (-4 + 8u) + (4 - 8u)v + (-1 + 2u)v^2
     *   v - 2 = -2 + v */
    env_reset(e);
    int64_t vert_sq1[6] = { -1, 2,   2, -4,   -1, 2 };
    int64_t vert_sq2[6] = { -4, 8,   4, -8,   -1, 2 };
    int64_t line_v2[2]  = { -2,  1 };
    BrepVkAlgPoly2 Fvs1 = make_poly2(&e->arena, fbuf, 2, 3, vert_sq1);
    BrepVkAlgPoly2 Gvs2 = make_poly2(&e->arena, gbuf, 2, 3, vert_sq2);
    BrepVkAlgPoly2 Gv2  = make_poly2(&e->arena, gfar_buf, 1, 2, line_v2);
    BrepVkAlgRatRange rng_u01 = { push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL) };
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &Fvs1, &Gv2, &rng_u01,
                                                       &disj, &e->scr) == BREP_OK);
    CHECK(disj == 0ULL); /* (2u-1)(v-1)^2 vs v-2 share (1/2, 2)! */
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &Gv2, &Fvs1, &rng_u01,
                                                       &disj, &e->scr) == BREP_OK);
    CHECK(disj == 0ULL); /* Symmetric order! */
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &Fvs1, &Gvs2, &rng_u01,
                                                       &disj, &e->scr) == BREP_OK);
    CHECK(disj == 0ULL); /* (2u-1)(v-1)^2 vs (2u-1)(v-2)^2 share vertical line u = 1/2! */
    BrepVkAlgCurveSeg seg_vs1 = {
        Fvs1, push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    BrepVkAlgLinHalf lin_vge0 = { push_i64(&e->arena, 0), push_i64(&e->arena, 1),
                                  push_i64(&e->arena, 0) };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_vs1, &lin_vge0, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL); /* Vertical line u = 1/2 violates v >= 0! */

    /* Shared curve Res_v == 0 must return disj == 0! */
    env_reset(e);
    int64_t circ_s[9] = { -1, 0, 1,   0, 0, 0,   1, 0, 0 };
    BrepVkAlgPoly2 Fsh = make_poly2(&e->arena, fbuf, 3, 3, circ_s);
    BrepVkAlgPoly2 Gsh = make_poly2(&e->arena, gbuf, 3, 3, circ_s);
    BrepVkAlgRatRange rng_sh = { push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL) };
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(&e->arena, &Fsh, &Gsh, &rng_sh,
                                                       &disj, &e->scr) == BREP_OK);
    CHECK(disj == 0ULL);

    /* Endpoint poles 10*u*v - 1 = 0 & 10*(u-1)*v - 1 = 0 on [0, 1] vs v >= 0 -> REJECTED! */
    env_reset(e);
    int64_t ep_lo[4] = { -1, 0,    0, 10 };
    int64_t ep_hi[4] = { -1, 0,  -10, 10 };
    BrepVkAlgLinHalf lin_ep = { push_i64(&e->arena, 0), push_i64(&e->arena, 1),
                                push_i64(&e->arena, 0) };
    BrepVkAlgCurveSeg seg_ep0 = {
        make_poly2(&e->arena, fbuf, 2, 2, ep_lo),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    BrepVkAlgCurveSeg seg_ep1 = {
        make_poly2(&e->arena, gbuf, 2, 2, ep_hi),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_ep0, &lin_ep, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL);
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_ep1, &lin_ep, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL);

    /* Interior tangency 4v - (2u - 1)^2 = (-1 + 4u - 4u^2) + 4v = 0 on [0, 1] vs v >= 0 -> 0! */
    int64_t tang_g[6] = { -1, 4, -4,   4, 0, 0 };
    BrepVkAlgCurveSeg seg_tang = {
        make_poly2(&e->arena, fbuf, 3, 2, tang_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 1LL, 1LL)
    };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_tang, &lin_ep, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL);

    /* P0-2 REGRESSIONS: Hidden forbidden ovals, folds, & spanning+oval products inside (u0, u1)! */
    /* (a) Forbidden oval 4(u-3)^2 + 4(v+5)^2 - 1 = (135 - 24u + 4u^2) + 40v + 4v^2 on [0, 4] */
    env_reset(e);
    int64_t oval_g[9] = { 135, -24, 4,   40, 0, 0,   4, 0, 0 };
    BrepVkAlgLinHalf lin_ov = { push_i64(&e->arena, 0), push_i64(&e->arena, 1),
                                push_i64(&e->arena, 0) };
    BrepVkAlgCurveSeg seg_oval = {
        make_poly2(&e->arena, fbuf, 3, 3, oval_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 4LL, 1LL)
    };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_oval, &lin_ov, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL); /* CAUGHT by Disc_v(fsf) Sturm check on (0, 4)! */

    /* (b) Forbidden cubic fold v^3 - 3v - 4(u-3)^2 - 1 = 0 on [0, 4] vs v >= 0 */
    int64_t fold_g[12] = { -37, 24, -4,   -3, 0, 0,   0, 0, 0,   1, 0, 0 };
    BrepVkAlgCurveSeg seg_fold = {
        make_poly2(&e->arena, fbuf, 3, 4, fold_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 4LL, 1LL)
    };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_fold, &lin_ov, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL); /* CAUGHT by Disc_v(fsf) Sturm check on (0, 4)! */

    /* (c) Spanning + oval product (v - 1)*(4(u-3)^2 + 4(v+5)^2 - 1) = 0 on [0, 4] vs v >= 0 */
    int64_t spov_g[12] = { -135, 24, -4,   95, -24, 4,   36, 0, 0,   4, 0, 0 };
    BrepVkAlgCurveSeg seg_spov = {
        make_poly2(&e->arena, fbuf, 3, 4, spov_g),
        push_rat(&e->arena, 0LL, 1LL), push_rat(&e->arena, 4LL, 1LL)
    };
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(&e->arena, &seg_spov, &lin_ov, &cert,
                                                     &e->scr) == BREP_OK);
    CHECK(cert == 0ULL); /* CAUGHT by Disc_v(fsf) Sturm check on (0, 4)! */
}

/* ============================================================================
 * 4. Exact Cyclotomic Q(cos 2pi/n) Minimal Polynomial & Polar Frame (n = 3..32)
 * ============================================================================ */

static uint64_t euler_phi(uint64_t n) {
    uint64_t res = n, x = n;
    for (uint64_t p = 2; p * p <= x; p++) {
        if (x % p == 0) {
            while (x % p == 0) x /= p;
            res -= res / p;
        }
    }
    if (x > 1) res -= res / x;
    return res;
}

static void test_cyclotomic_polar(TestEnv *e) {
    BrepVkAlgNum pbuf[33];
    for (uint64_t n = 3ULL; n <= 32ULL; n++) {
        env_reset(e);
        BrepVkAlgCycloFrame fr;
        memset(&fr, 0, sizeof(fr));
        fr.psi_2cos.c = pbuf;
        fr.psi_2cos.cap = 33ULL;
        CHECK(leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&e->arena, n, &fr, &e->scr) == BREP_OK);
        uint64_t want_deg = euler_phi(n) / 2ULL;
        CHECK(fr.psi_2cos.len == want_deg + 1ULL);
        /* Monic check */
        CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[want_deg], 1LL));
        /* Check exact cos(2pi/n) and sin(2pi/n) enclosures! */
        double theta = 2.0 * 3.14159265358979323846 / (double)n;
        double c_ref = cos(theta), s_ref = sin(theta);
        double clo = rat_to_double(&e->arena, &fr.cos_lo);
        double chi = rat_to_double(&e->arena, &fr.cos_hi);
        double slo = rat_to_double(&e->arena, &fr.sin_lo);
        double shi = rat_to_double(&e->arena, &fr.sin_hi);
        CHECK(clo <= c_ref + 1e-12 && c_ref <= chi + 1e-12 && (chi - clo) <= 1e-4);
        CHECK(slo <= s_ref + 1e-12 && s_ref <= shi + 1e-12 && (shi - slo) <= 1e-3);
        /* Conjugate-exclusion check: exact unique root in [2*cos_lo, 2*cos_hi] & all other
         * primitive conjugates cos(2pi*k/n) (2 <= k <= n/2, gcd(k, n) == 1) strictly < cos_lo! */
        BrepVkAlgRat two_lo, two_hi;
        CHECK(leanqbe_brep_vkalg_bi_add_sub(&e->arena, &fr.cos_lo.num, &fr.cos_lo.num, 0ULL,
                                            &two_lo.num) == BREP_OK);
        two_lo.den = fr.cos_lo.den;
        CHECK(leanqbe_brep_vkalg_bi_add_sub(&e->arena, &fr.cos_hi.num, &fr.cos_hi.num, 0ULL,
                                            &two_hi.num) == BREP_OK);
        two_hi.den = fr.cos_hi.den;
        int64_t s_lo = 99LL;
        uint64_t rcnt = 99ULL;
        CHECK(leanqbe_brep_vkalg_poly1_eval_rat_sgn(&e->arena, &fr.psi_2cos, &two_lo, &s_lo)
              == BREP_OK);
        CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &fr.psi_2cos, &two_lo, &two_hi,
                                                   &rcnt, &e->scr) == BREP_OK);
        CHECK((s_lo == 0LL ? rcnt + 1ULL : rcnt) == 1ULL);
        for (uint64_t k = 2ULL; k * 2ULL <= n; k++) {
            if (leanqbe_brep_vkalg_bi_gcd_u64(k, n) == 1ULL) {
                double conj = cos(2.0 * 3.14159265358979323846 * (double)k / (double)n);
                CHECK(conj < clo - 1e-9);
            }
        }
        /* Spot-check exact minimal polynomials for 5-gon, 7-gon, 8-gon, 12-gon */
        if (n == 5ULL) {
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[0], -1LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[1], 1LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[2], 1LL));
        } else if (n == 7ULL) {
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[0], -1LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[1], -2LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[2], 1LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[3], 1LL));
        } else if (n == 8ULL) {
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[0], -2LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[1], 0LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[2], 1LL));
        } else if (n == 12ULL) {
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[0], -3LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[1], 0LL));
            CHECK(num_eq_i64(&e->arena, &fr.psi_2cos.c[2], 1LL));
        }
    }
}

/* ============================================================================
 * 5. Adversarial Fail-Closed Tests (NULL, deg > MAX, cap - 1, q <= 0, INT64_MIN)
 * ============================================================================ */

static void test_adversarial_fail_closed(TestEnv *e) {
    env_reset(e);
    int64_t sgn = 0LL;
    uint64_t cnt = 0ULL;
    BrepVkAlgNum zero = push_i64(&e->arena, 0LL);
    BrepVkAlgNum five = push_i64(&e->arena, 5LL);
    BrepVkAlgNum out;
    /* Division by zero -> BREP_ERR_DEGENERATE */
    CHECK(leanqbe_brep_vkalg_bi_div_exact(&e->arena, &five, &zero, &out) == BREP_ERR_DEGENERATE);
    /* NULL pointers -> BREP_ERR_DEGENERATE */
    CHECK(leanqbe_brep_vkalg_ball_eval_poly1(NULL, NULL, NULL, NULL) == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_poly1_eval_rat_sgn(NULL, NULL, NULL, NULL) == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(NULL, NULL, NULL, NULL, NULL, NULL)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_poly2_resultant_v(NULL, NULL, NULL, NULL, NULL)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_cert_curve_in_halfspace(NULL, NULL, NULL, NULL, NULL)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_check_alg_curves_disjoint(NULL, NULL, NULL, NULL, NULL, NULL)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_cyclotomic_cos_minpoly(NULL, 5ULL, NULL, NULL)
          == BREP_ERR_DEGENERATE);
    /* Cyclotomic out-of-range n = 0, 2, 33, UINT64_MAX -> BREP_ERR_DEGENERATE */
    BrepVkAlgCycloFrame fr;
    memset(&fr, 0, sizeof(fr));
    BrepVkAlgNum pbuf[33];
    fr.psi_2cos.c = pbuf; fr.psi_2cos.cap = 33ULL;
    CHECK(leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&e->arena, 0ULL, &fr, &e->scr)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&e->arena, 2ULL, &fr, &e->scr)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&e->arena, 33ULL, &fr, &e->scr)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&e->arena, UINT64_MAX, &fr, &e->scr)
          == BREP_ERR_DEGENERATE);
    /* Bad rational q == 0 or q < 0 -> BREP_ERR_DEGENERATE */
    BrepVkAlgPoly1 p_ok = make_poly1(&e->arena, pbuf, 33, (const int64_t[]){ -2, 0, 1 }, 3);
    BrepVkAlgRat bad_q0 = { five, zero };
    BrepVkAlgRat bad_qn = { five, push_i64(&e->arena, -3LL) };
    CHECK(leanqbe_brep_vkalg_poly1_eval_rat_sgn(&e->arena, &p_ok, &bad_q0, &sgn)
          == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkalg_poly1_eval_rat_sgn(&e->arena, &p_ok, &bad_qn, &sgn)
          == BREP_ERR_DEGENERATE);
    /* deg > MAX -> BREP_ERR_CERT_FAIL */
    BrepVkAlgPoly1 p_big = { pbuf, 40ULL, 40ULL, 0ULL };
    BrepVkAlgRat r1 = push_rat(&e->arena, 1LL, 1LL);
    CHECK(leanqbe_brep_vkalg_poly1_eval_rat_sgn(&e->arena, &p_big, &r1, &sgn)
          == BREP_ERR_CERT_FAIL);
    /* Zero polynomial Sturm count == 0 */
    BrepVkAlgPoly1 p_zero = { pbuf, 0ULL, 33ULL, 0ULL };
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &p_zero, NULL, NULL, &cnt, &e->scr)
          == BREP_OK && cnt == 0ULL);
    /* INT64_MIN in dyadic ball -> safe escalation sgn == 0 */
    BrepVkAlgBall b_min = { INT64_MIN, UINT64_MAX, INT64_MIN, 0ULL };
    CHECK(leanqbe_brep_vkalg_ball_eval_poly1(e->arena.limbs, &p_ok, &b_min, &sgn) == BREP_OK);
    CHECK(sgn == 0LL);
    /* Arena capacity exhaustion (cap - 1) -> BREP_ERR_CAPACITY */
    BrepVkAlgArena tiny = e->arena;
    tiny.cap = tiny.len; /* 0 remaining */
    CHECK(leanqbe_brep_vkalg_bi_mul(&tiny, &five, &five, &out) == BREP_ERR_CAPACITY);
    /* Scratch capacity exhaustion -> BREP_ERR_CAPACITY */
    BrepVkAlgScratch bad_scr = e->scr;
    bad_scr.poly_cap = 100ULL;
    CHECK(leanqbe_brep_vkalg_poly1_sturm_count(&e->arena, &p_ok, NULL, NULL, &cnt, &bad_scr)
          == BREP_ERR_CAPACITY);
}

int main(void) {
    TestEnv env;
    env_init(&env, 1048576ULL);
    test_bigint_and_ball(&env);
    test_poly1_sturm_and_algreal(&env);
    test_bivariate_and_exploits(&env);
    test_cyclotomic_polar(&env);
    test_adversarial_fail_closed(&env);
    env_free(&env);
    printf("verified_vkernel_alg_e2e_test: ALL %d CHECKS PASSED\n", g_checks);
    return 0;
}
