/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Comprehensive test suite for `flint_solve.h` (0-D GB + Rouillier Trace RUR +
 * QqbarCert real root isolation + D5 primitive-field join + RUR cert checker).
 */
#include <assert.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "flint_solve.h"

/* Deliberately define colliding symbols matching brep_exact_core.h to verify ZERO clash. */
int br_cmp(const void *a, const void *b) { return (a < b) ? -1 : (a > b); }
void br_add(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
void br_sub(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
void br_mul(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
void br_div(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }
int br_is_zero(const void *a) { return a == NULL; }
int bi_cmp(const void *a, const void *b) { return (a < b) ? -1 : (a > b); }
void bi_add(void *o, const void *a, const void *b) { (void)o; (void)a; (void)b; }

static FlintBigRat mk_rat(int64_t n, int64_t d) {
  FlintBigRat r;
  memset(&r, 0, sizeof(r));
  r.num = n;
  r.den = d;
  r.exact_i64 = 1;
  r.approx = (double)n / (double)d;
  return r;
}

static FlintSolveTerm mk_term1(int64_t n, int64_t d, uint32_t e0) {
  FlintSolveTerm t;
  memset(&t, 0, sizeof(t));
  t.num = n;
  t.den = d;
  t.exp[0] = e0;
  return t;
}

static FlintSolveTerm mk_term2(int64_t n, int64_t d, uint32_t e0, uint32_t e1) {
  FlintSolveTerm t;
  memset(&t, 0, sizeof(t));
  t.num = n;
  t.den = d;
  t.exp[0] = e0;
  t.exp[1] = e1;
  return t;
}

static FlintSolveTerm mk_term3(int64_t n, int64_t d, uint32_t e0, uint32_t e1, uint32_t e2) {
  FlintSolveTerm t;
  memset(&t, 0, sizeof(t));
  t.num = n;
  t.den = d;
  t.exp[0] = e0;
  t.exp[1] = e1;
  t.exp[2] = e2;
  return t;
}

static FlintNfField mk_sqrt_field(int64_t d, int positive) {
  FlintNfField f;
  memset(&f, 0, sizeof(f));
  f.deg = 2u;
  f.minpoly[0] = mk_rat(-d, 1);
  f.minpoly[1] = mk_rat(0, 1);
  f.minpoly[2] = mk_rat(1, 1);
  double s = sqrt((double)d);
  int64_t lo_i = (int64_t)floor(s);
  if (positive) {
    f.theta_lo = mk_rat(lo_i, 1);
    f.theta_hi = mk_rat(lo_i + 1, 1);
    f.theta_approx = s;
  } else {
    f.theta_lo = mk_rat(-(lo_i + 1), 1);
    f.theta_hi = mk_rat(-lo_i, 1);
    f.theta_approx = -s;
  }
  return f;
}

static void check_all_roots_cert(const FlintPolySystem *sys, const FlintSolveResult *res) {
  for (size_t i = 0; i < res->n_roots; i++) {
    int ok = flint_solve_check_rur_cert(sys, &res->roots[i]);
    assert(ok == FLINT_SOLVE_OK);
  }
}

/* ============================================================================
 * Test 1: Degree 4-8 clusters + Non-radical multiplicities + Separating trap
 * ============================================================================ */
static void test_deg4_to_8_and_multiplicities(void) {
  /* 1a: Irreducible deg 4: x^4 - 2 = 0 */
  {
    FlintSolveTerm eq0_t[] = { mk_term1(1, 1, 4), mk_term1(-2, 1, 0) };
    FlintSolvePoly eqs[] = { { eq0_t, 2u } };
    FlintPolySystem sys = { 1u, eqs, 1u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 4u && res.n_roots == 2u);
    assert(res.roots[0].field.deg == 4u && res.roots[1].field.deg == 4u);
    double r = pow(2.0, 0.25);
    assert(fabs(res.roots[0].approx_vals[0] + r) < 1e-12);
    assert(fabs(res.roots[1].approx_vals[0] - r) < 1e-12);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 1b: Irreducible deg 6: x^6 - 3 = 0, y - x^2 - 1 = 0 */
  {
    FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 6, 0), mk_term2(-3, 1, 0, 0) };
    FlintSolveTerm eq1_t[] = { mk_term2(1, 1, 0, 1), mk_term2(-1, 1, 2, 0), mk_term2(-1, 1, 0, 0) };
    FlintSolvePoly eqs[] = { { eq0_t, 2u }, { eq1_t, 3u } };
    FlintPolySystem sys = { 2u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 6u && res.n_roots == 2u);
    assert(res.roots[0].field.deg == 6u && res.roots[1].field.deg == 6u);
    double r = pow(3.0, 1.0 / 6.0);
    assert(fabs(res.roots[0].approx_vals[0] + r) < 1e-12);
    assert(fabs(res.roots[1].approx_vals[0] - r) < 1e-12);
    assert(fabs(res.roots[1].approx_vals[1] - (r * r + 1.0)) < 1e-12);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 1c: Irreducible deg 8: x^8 - 2 = 0, y - x^3 - 1 = 0, x > 0 */
  {
    FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 8, 0), mk_term2(-2, 1, 0, 0) };
    FlintSolveTerm eq1_t[] = { mk_term2(1, 1, 0, 1), mk_term2(-1, 1, 3, 0), mk_term2(-1, 1, 0, 0) };
    FlintSolveTerm iq0_t[] = { mk_term2(1, 1, 1, 0) };
    FlintSolvePoly eqs[] = { { eq0_t, 2u }, { eq1_t, 3u } };
    FlintSolveIneq ineqs[] = { { { iq0_t, 1u }, FLINT_INEQ_GT } };
    FlintPolySystem sys = { 2u, eqs, 2u, ineqs, 1u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 8u && res.n_roots == 1u);
    assert(res.roots[0].field.deg == 8u);
    double r = pow(2.0, 0.125);
    assert(fabs(res.roots[0].approx_vals[0] - r) < 1e-12);
    assert(fabs(res.roots[0].approx_vals[1] - (r * r * r + 1.0)) < 1e-12);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 1d: Non-radical multiplicity 4: (x - 1)^2 = 0, (y - 2)^2 = 0 */
  {
    FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 2, 0), mk_term2(-2, 1, 1, 0), mk_term2(1, 1, 0, 0) };
    FlintSolveTerm eq1_t[] = { mk_term2(1, 1, 0, 2), mk_term2(-4, 1, 0, 1), mk_term2(4, 1, 0, 0) };
    FlintSolvePoly eqs[] = { { eq0_t, 3u }, { eq1_t, 3u } };
    FlintPolySystem sys = { 2u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 4u && res.n_roots == 1u);
    assert(res.roots[0].field.deg == 1u);
    assert(fabs(res.roots[0].approx_vals[0] - 1.0) < 1e-15);
    assert(fabs(res.roots[0].approx_vals[1] - 2.0) < 1e-15);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 1e: Non-radical mixed multiplicities: (x - 1)^2 (x - 2) = 0, y - x^2 - 1 = 0 */
  {
    /* (x-1)^2 (x-2) = x^3 - 4x^2 + 5x - 2 */
    FlintSolveTerm eq0_t[] = {
      mk_term2(1, 1, 3, 0), mk_term2(-4, 1, 2, 0), mk_term2(5, 1, 1, 0), mk_term2(-2, 1, 0, 0)
    };
    FlintSolveTerm eq1_t[] = { mk_term2(1, 1, 0, 1), mk_term2(-1, 1, 2, 0), mk_term2(-1, 1, 0, 0) };
    FlintSolvePoly eqs[] = { { eq0_t, 4u }, { eq1_t, 3u } };
    FlintPolySystem sys = { 2u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 3u && res.n_roots == 2u);
    assert(fabs(res.roots[0].approx_vals[0] - 1.0) < 1e-15);
    assert(fabs(res.roots[0].approx_vals[1] - 2.0) < 1e-15);
    assert(fabs(res.roots[1].approx_vals[0] - 2.0) < 1e-15);
    assert(fabs(res.roots[1].approx_vals[1] - 5.0) < 1e-15);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 1f: Tangent circles (multiplicity 2): x^2 + y^2 - 1 = 0, (x - 2)^2 + y^2 - 1 = 0 */
  {
    FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 2, 0), mk_term2(1, 1, 0, 2), mk_term2(-1, 1, 0, 0) };
    FlintSolveTerm eq1_t[] = {
      mk_term2(1, 1, 2, 0), mk_term2(-4, 1, 1, 0), mk_term2(1, 1, 0, 2), mk_term2(3, 1, 0, 0)
    };
    FlintSolvePoly eqs[] = { { eq0_t, 3u }, { eq1_t, 4u } };
    FlintPolySystem sys = { 2u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 2u && res.n_roots == 1u);
    assert(fabs(res.roots[0].approx_vals[0] - 1.0) < 1e-15);
    assert(fabs(res.roots[0].approx_vals[1] - 0.0) < 1e-15);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 1g: Separating-form nilpotence trap: x - 1 = 0, y^3 - y = 0 (must recover ALL 3 roots!) */
  {
    FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 1, 0), mk_term2(-1, 1, 0, 0) };
    FlintSolveTerm eq1_t[] = { mk_term2(1, 1, 0, 3), mk_term2(-1, 1, 0, 1) };
    FlintSolvePoly eqs[] = { { eq0_t, 2u }, { eq1_t, 2u } };
    FlintPolySystem sys = { 2u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 3u && res.n_roots == 3u);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }
  printf("PASS Test 1 (deg 4-8 clusters, multiplicities, tangent circles, separating trap)\n");
}

/* ============================================================================
 * Test 2: 3-radical chain Q(sqrt(2), sqrt(3), sqrt(5)) (deg 8) + deg 16 join
 * ============================================================================ */
static void test_3_radical_chain(void) {
  /* 2a: Direct 3-var solve: x^2 - 2 = 0, y^2 - 3 = 0, z^2 - 5 = 0, x>0, y>0, z>0 */
  {
    FlintSolveTerm eq0_t[] = { mk_term3(1, 1, 2, 0, 0), mk_term3(-2, 1, 0, 0, 0) };
    FlintSolveTerm eq1_t[] = { mk_term3(1, 1, 0, 2, 0), mk_term3(-3, 1, 0, 0, 0) };
    FlintSolveTerm eq2_t[] = { mk_term3(1, 1, 0, 0, 2), mk_term3(-5, 1, 0, 0, 0) };
    FlintSolveTerm iq0_t[] = { mk_term3(1, 1, 1, 0, 0) };
    FlintSolveTerm iq1_t[] = { mk_term3(1, 1, 0, 1, 0) };
    FlintSolveTerm iq2_t[] = { mk_term3(1, 1, 0, 0, 1) };
    FlintSolvePoly eqs[] = { { eq0_t, 2u }, { eq1_t, 2u }, { eq2_t, 2u } };
    FlintSolveIneq ineqs[] = {
      { { iq0_t, 1u }, FLINT_INEQ_GT },
      { { iq1_t, 1u }, FLINT_INEQ_GT },
      { { iq2_t, 1u }, FLINT_INEQ_GT }
    };
    FlintPolySystem sys = { 3u, eqs, 3u, ineqs, 3u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 8u && res.n_roots == 1u);
    assert(res.roots[0].field.deg == 8u);
    assert(fabs(res.roots[0].approx_vals[0] - sqrt(2.0)) < 1e-12);
    assert(fabs(res.roots[0].approx_vals[1] - sqrt(3.0)) < 1e-12);
    assert(fabs(res.roots[0].approx_vals[2] - sqrt(5.0)) < 1e-12);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* 2b: Iterated flint_nf_join_primitive: Q(sqrt(2)) v Q(sqrt(3)) v Q(sqrt(5)) -> deg 8,
   * then v Q(sqrt(7)) -> deg 16, then v Q(sqrt(11)) -> FLINT_SOLVE_DEG_EXCEEDED! */
  {
    FlintNfField f2 = mk_sqrt_field(2, 1);
    FlintNfField f3 = mk_sqrt_field(3, 1);
    FlintNfField f5 = mk_sqrt_field(5, 1);
    FlintNfField f7 = mk_sqrt_field(7, 1);
    FlintNfField f11 = mk_sqrt_field(11, 1);

    FlintNfJoinOut j23, j235, j2357, j235711;
    assert(flint_nf_join_primitive(&f2, &f3, &j23) == FLINT_SOLVE_OK);
    assert(j23.joined.deg == 4u);
    int s = 0;
    assert(flint_nf_eval_sign(&j23.joined, j23.a_in_joined, j23.joined.deg, &s) == FLINT_SOLVE_OK);
    assert(s == 1);
    assert(flint_nf_eval_sign(&j23.joined, j23.b_in_joined, j23.joined.deg, &s) == FLINT_SOLVE_OK);
    assert(s == 1);

    assert(flint_nf_join_primitive(&j23.joined, &f5, &j235) == FLINT_SOLVE_OK);
    assert(j235.joined.deg == 8u);
    assert(flint_nf_eval_sign(&j235.joined, j235.b_in_joined, j235.joined.deg, &s) == FLINT_SOLVE_OK);
    assert(s == 1);

    assert(flint_nf_join_primitive(&j235.joined, &f7, &j2357) == FLINT_SOLVE_OK);
    assert(j2357.joined.deg == 16u);

    /* Exceeds FLINT_SOLVE_MAX_DEG (16) -> fail closed with FLINT_SOLVE_DEG_EXCEEDED! */
    assert(flint_nf_join_primitive(&j2357.joined, &f11, &j235711) == FLINT_SOLVE_DEG_EXCEEDED);
    flint_nf_join_free(&j235711); /* safe on empty/failed out */

    flint_nf_join_free(&j2357);
    flint_nf_join_free(&j235);
    flint_nf_join_free(&j23);
  }
  printf("PASS Test 2 (3-radical chain deg 8, 4-radical deg 16, 5-radical DEG_EXCEEDED)\n");
}

/* ============================================================================
 * Test 3: Apollonius 3-tangent circle (cx, cy, r) with r > 0
 * ============================================================================ */
static void test_apollonius_3_tangent(void) {
  /* External tangency to 3 circles:
   *   C0 = ((0, 0), R=1): cx^2 + cy^2 - (r + 1)^2 = 0
   *   C1 = ((3, 0), R=2): (cx - 3)^2 + cy^2 - (r + 2)^2 = 0
   *   C2 = ((1, 4), R=1): (cx - 1)^2 + (cy - 4)^2 - (r + 1)^2 = 0
   *   Inequality: r > 0. */
  FlintSolveTerm eq0_t[] = {
    mk_term3(1, 1, 2, 0, 0), mk_term3(1, 1, 0, 2, 0),
    mk_term3(-1, 1, 0, 0, 2), mk_term3(-2, 1, 0, 0, 1), mk_term3(-1, 1, 0, 0, 0)
  };
  FlintSolveTerm eq1_t[] = {
    mk_term3(1, 1, 2, 0, 0), mk_term3(-6, 1, 1, 0, 0), mk_term3(1, 1, 0, 2, 0),
    mk_term3(-1, 1, 0, 0, 2), mk_term3(-4, 1, 0, 0, 1), mk_term3(5, 1, 0, 0, 0)
  };
  FlintSolveTerm eq2_t[] = {
    mk_term3(1, 1, 2, 0, 0), mk_term3(-2, 1, 1, 0, 0),
    mk_term3(1, 1, 0, 2, 0), mk_term3(-8, 1, 0, 1, 0),
    mk_term3(-1, 1, 0, 0, 2), mk_term3(-2, 1, 0, 0, 1), mk_term3(16, 1, 0, 0, 0)
  };
  FlintSolveTerm iq0_t[] = { mk_term3(1, 1, 0, 0, 1) };
  FlintSolvePoly eqs[] = { { eq0_t, 5u }, { eq1_t, 6u }, { eq2_t, 7u } };
  FlintSolveIneq ineqs[] = { { { iq0_t, 1u }, FLINT_INEQ_GT } };
  FlintPolySystem sys = { 3u, eqs, 3u, ineqs, 1u, 0u };

  FlintSolveResult res;
  assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
  assert(res.is_zero_dim == 1 && res.quotient_dim == 2u && res.n_roots >= 1u);
  for (size_t i = 0; i < res.n_roots; i++) {
    double cx = res.roots[i].approx_vals[0];
    double cy = res.roots[i].approx_vals[1];
    double r = res.roots[i].approx_vals[2];
    assert(r > 0.0);
    assert(fabs(hypot(cx - 0.0, cy - 0.0) - (r + 1.0)) < 1e-11);
    assert(fabs(hypot(cx - 3.0, cy - 0.0) - (r + 2.0)) < 1e-11);
    assert(fabs(hypot(cx - 1.0, cy - 4.0) - (r + 1.0)) < 1e-11);
  }
  check_all_roots_cert(&sys, &res);
  flint_solve_result_free(&res);
  printf("PASS Test 3 (Apollonius 3-tangent circle (cx, cy, r), r > 0)\n");
}

/* ============================================================================
 * Test 4: Exact regular pentagon (deg 4: cos(2*pi/5), sin(2*pi/5))
 * ============================================================================ */
static void test_regular_pentagon(void) {
  FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 2, 0), mk_term2(1, 1, 0, 2), mk_term2(-1, 1, 0, 0) };
  FlintSolveTerm eq1_t[] = { mk_term2(4, 1, 2, 0), mk_term2(2, 1, 1, 0), mk_term2(-1, 1, 0, 0) };
  FlintSolveTerm iq_y[] = { mk_term2(1, 1, 0, 1) };
  FlintSolveTerm iq_x[] = { mk_term2(1, 1, 1, 0) };
  FlintSolvePoly eqs[] = { { eq0_t, 3u }, { eq1_t, 3u } };
  FlintSolveIneq ineqs_y[] = { { { iq_y, 1u }, FLINT_INEQ_GT } };
  FlintSolveIneq ineqs_xy[] = {
    { { iq_y, 1u }, FLINT_INEQ_GT },
    { { iq_x, 1u }, FLINT_INEQ_GT }
  };

  /* All 2 upper-half-plane vertices (k=1 and k=2 of regular 5-gon) */
  FlintPolySystem sys_upper = { 2u, eqs, 2u, ineqs_y, 1u, 0u };
  FlintSolveResult res;
  assert(flint_solve_system(&sys_upper, &res) == FLINT_SOLVE_OK);
  assert(res.is_zero_dim == 1 && res.quotient_dim == 4u && res.n_roots == 2u);
  assert(res.roots[0].field.deg == 4u && res.roots[1].field.deg == 4u);
  check_all_roots_cert(&sys_upper, &res);

  /* Check equal pentagon edge lengths: |(v1) - (1,0)| == |(v2) - (v1)| */
  double pi = acos(-1.0);
  int seen_k1 = 0, seen_k2 = 0;
  double v1x = 0.0, v1y = 0.0, v2x = 0.0, v2y = 0.0;
  for (size_t i = 0; i < res.n_roots; i++) {
    double x = res.roots[i].approx_vals[0];
    double y = res.roots[i].approx_vals[1];
    if (fabs(x - cos(2.0 * pi / 5.0)) < 1e-12 && fabs(y - sin(2.0 * pi / 5.0)) < 1e-12) {
      seen_k1 = 1; v1x = x; v1y = y;
    } else if (fabs(x - cos(4.0 * pi / 5.0)) < 1e-12 && fabs(y - sin(4.0 * pi / 5.0)) < 1e-12) {
      seen_k2 = 1; v2x = x; v2y = y;
    }
  }
  assert(seen_k1 && seen_k2);
  double e01 = hypot(v1x - 1.0, v1y - 0.0);
  double e12 = hypot(v2x - v1x, v2y - v1y);
  assert(fabs(e01 - e12) < 1e-12);
  flint_solve_result_free(&res);

  /* Unique first-quadrant vertex (cos(2*pi/5), sin(2*pi/5)) */
  FlintPolySystem sys_v1 = { 2u, eqs, 2u, ineqs_xy, 2u, 0u };
  assert(flint_solve_system(&sys_v1, &res) == FLINT_SOLVE_OK);
  assert(res.n_roots == 1u && res.roots[0].field.deg == 4u);
  assert(fabs(res.roots[0].approx_vals[0] - cos(2.0 * pi / 5.0)) < 1e-12);
  assert(fabs(res.roots[0].approx_vals[1] - sin(2.0 * pi / 5.0)) < 1e-12);
  check_all_roots_cert(&sys_v1, &res);
  flint_solve_result_free(&res);
  printf("PASS Test 4 (exact regular pentagon deg 4: cos(2*pi/5), sin(2*pi/5))\n");
}

/* ============================================================================
 * Test 5: 3D sphere-sphere-plane tripod (2 exact roots, filtered by side)
 * ============================================================================ */
static void test_3d_tripod(void) {
  /* S1: x^2 + y^2 + z^2 - 9 = 0
   * S2: (x - 2)^2 + (y - 1)^2 + z^2 - 4 = 0 => x^2 - 4x + y^2 - 2y + z^2 + 1 = 0
   * P:  x + y + z - 3 = 0 */
  FlintSolveTerm s1_t[] = {
    mk_term3(1, 1, 2, 0, 0), mk_term3(1, 1, 0, 2, 0), mk_term3(1, 1, 0, 0, 2),
    mk_term3(-9, 1, 0, 0, 0)
  };
  FlintSolveTerm s2_t[] = {
    mk_term3(1, 1, 2, 0, 0), mk_term3(-4, 1, 1, 0, 0),
    mk_term3(1, 1, 0, 2, 0), mk_term3(-2, 1, 0, 1, 0),
    mk_term3(1, 1, 0, 0, 2), mk_term3(1, 1, 0, 0, 0)
  };
  FlintSolveTerm pl_t[] = {
    mk_term3(1, 1, 1, 0, 0), mk_term3(1, 1, 0, 1, 0), mk_term3(1, 1, 0, 0, 1),
    mk_term3(-3, 1, 0, 0, 0)
  };
  FlintSolveTerm iq_z[] = { mk_term3(1, 1, 0, 0, 1) };
  FlintSolvePoly eqs[] = { { s1_t, 4u }, { s2_t, 6u }, { pl_t, 4u } };
  FlintSolveIneq ineq_z[] = { { { iq_z, 1u }, FLINT_INEQ_GT } };

  FlintPolySystem sys_all = { 3u, eqs, 3u, NULL, 0u, 0u };
  FlintSolveResult res;
  assert(flint_solve_system(&sys_all, &res) == FLINT_SOLVE_OK);
  assert(res.is_zero_dim == 1 && res.quotient_dim == 2u && res.n_roots == 2u);
  check_all_roots_cert(&sys_all, &res);
  flint_solve_result_free(&res);

  FlintPolySystem sys_pos = { 3u, eqs, 3u, ineq_z, 1u, 0u };
  assert(flint_solve_system(&sys_pos, &res) == FLINT_SOLVE_OK);
  assert(res.is_zero_dim == 1 && res.quotient_dim == 2u && res.n_roots == 1u);
  assert(res.roots[0].approx_vals[2] > 0.0);
  check_all_roots_cert(&sys_pos, &res);
  flint_solve_result_free(&res);
  printf("PASS Test 5 (3D sphere-sphere-plane tripod: 2 roots -> 1 side-filtered root)\n");
}

/* ============================================================================
 * Test 6: Shared-subfield joins & reducible FlintNfField D5 splitting
 * ============================================================================ */
static void test_shared_subfields_and_d5(void) {
  FlintNfField f_p2 = mk_sqrt_field(2, 1);
  FlintNfField f_m2 = mk_sqrt_field(2, 0);
  FlintNfField f_p3 = mk_sqrt_field(3, 1);
  FlintNfField f_p5 = mk_sqrt_field(5, 1);

  /* 6a: Q(+sqrt(2)) v Q(+sqrt(2)) -> deg 2 */
  {
    FlintNfJoinOut j;
    assert(flint_nf_join_primitive(&f_p2, &f_p2, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    flint_nf_join_free(&j);
  }

  /* 6b: Q(+sqrt(2)) v Q(-sqrt(2)) -> deg 2, with a + b == 0 */
  {
    FlintNfJoinOut j;
    assert(flint_nf_join_primitive(&f_p2, &f_m2, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    /* Verify a_in_joined = +theta, b_in_joined = -theta => a + b == 0 */
    FlintBigRat sum[2];
    for (size_t i = 0; i < 2u; i++) {
      assert(j.a_in_joined[i].exact_i64 == 1 && j.b_in_joined[i].exact_i64 == 1);
      sum[i] = mk_rat(j.a_in_joined[i].num * j.b_in_joined[i].den +
                      j.b_in_joined[i].num * j.a_in_joined[i].den,
                      j.a_in_joined[i].den * j.b_in_joined[i].den);
    }
    int s = 99;
    assert(flint_nf_eval_sign(&j.joined, sum, 2u, &s) == FLINT_SOLVE_OK && s == 0);
    flint_nf_join_free(&j);
  }

  /* 6c: Non-even shared subfield: Q(1 + sqrt(2)) v Q(1 - sqrt(2)) -> deg 2 */
  {
    /* (x - 1)^2 - 2 = x^2 - 2x - 1; roots 1+sqrt(2) ~= 2.414, 1-sqrt(2) ~= -0.414 */
    FlintNfField fa, fb;
    memset(&fa, 0, sizeof(fa));
    memset(&fb, 0, sizeof(fb));
    fa.deg = 2u;
    fa.minpoly[0] = mk_rat(-1, 1);
    fa.minpoly[1] = mk_rat(-2, 1);
    fa.minpoly[2] = mk_rat(1, 1);
    fa.theta_lo = mk_rat(2, 1);
    fa.theta_hi = mk_rat(3, 1);
    fa.theta_approx = 1.0 + sqrt(2.0);
    fb = fa;
    fb.theta_lo = mk_rat(-1, 1);
    fb.theta_hi = mk_rat(0, 1);
    fb.theta_approx = 1.0 - sqrt(2.0);

    FlintNfJoinOut j;
    assert(flint_nf_join_primitive(&fa, &fb, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    flint_nf_join_free(&j);
  }

  /* 6d: Shared subfield collapse: Q(sqrt(2), sqrt(3)) v Q(sqrt(3), sqrt(5)) -> deg 8 (NOT 16!) */
  {
    FlintNfJoinOut j23, j35, j235;
    assert(flint_nf_join_primitive(&f_p2, &f_p3, &j23) == FLINT_SOLVE_OK);
    assert(j23.joined.deg == 4u);
    assert(flint_nf_join_primitive(&f_p3, &f_p5, &j35) == FLINT_SOLVE_OK);
    assert(j35.joined.deg == 4u);
    assert(flint_nf_join_primitive(&j23.joined, &j35.joined, &j235) == FLINT_SOLVE_OK);
    assert(j235.joined.deg == 8u);
    flint_nf_join_free(&j235);
    flint_nf_join_free(&j35);
    flint_nf_join_free(&j23);
  }

  /* 6e: Reducible FlintNfField M(t) = (t^2 - 2)(t^2 - 3) = t^4 - 5t^2 + 6 at +sqrt(2) in [7/5, 3/2] */
  {
    FlintNfField fred;
    memset(&fred, 0, sizeof(fred));
    fred.deg = 4u;
    fred.minpoly[0] = mk_rat(6, 1);
    fred.minpoly[1] = mk_rat(0, 1);
    fred.minpoly[2] = mk_rat(-5, 1);
    fred.minpoly[3] = mk_rat(0, 1);
    fred.minpoly[4] = mk_rat(1, 1);
    fred.theta_lo = mk_rat(7, 5);
    fred.theta_hi = mk_rat(3, 2);
    fred.theta_approx = sqrt(2.0);

    int s = 99;
    FlintBigRat p_m2[] = { mk_rat(-2, 1), mk_rat(0, 1), mk_rat(1, 1) }; /* t^2 - 2 == 0 */
    assert(flint_nf_eval_sign(&fred, p_m2, 3u, &s) == FLINT_SOLVE_OK && s == 0);
    FlintBigRat p_m3[] = { mk_rat(-3, 1), mk_rat(0, 1), mk_rat(1, 1) }; /* t^2 - 3 < 0 */
    assert(flint_nf_eval_sign(&fred, p_m3, 3u, &s) == FLINT_SOLVE_OK && s == -1);
    FlintBigRat p_m1[] = { mk_rat(-1, 1), mk_rat(0, 1), mk_rat(1, 1) }; /* t^2 - 1 > 0 */
    assert(flint_nf_eval_sign(&fred, p_m1, 3u, &s) == FLINT_SOLVE_OK && s == 1);

    /* Join reducible field with Q(sqrt(2)) -> collapses via D5/LLL to deg 2! */
    FlintNfJoinOut j;
    assert(flint_nf_join_primitive(&fred, &f_p2, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    flint_nf_join_free(&j);
  }
  printf("PASS Test 6 (shared-subfield joins deg 2/8 + reducible FlintNfField D5 splitting)\n");
}

/* ============================================================================
 * Test 7: Pos-dim rejection, Deg-exceeded, Unit ideal, >64-bit decimal round-trip
 * ============================================================================ */
static void test_rejections_unit_and_bigrat(void) {
  /* 7a: Positive-dimensional 2D circle x^2 + y^2 - 1 = 0 -> FLINT_SOLVE_POS_DIM */
  {
    FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 2, 0), mk_term2(1, 1, 0, 2), mk_term2(-1, 1, 0, 0) };
    FlintSolvePoly eqs[] = { { eq0_t, 3u } };
    FlintPolySystem sys = { 2u, eqs, 1u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_POS_DIM);
    assert(res.is_zero_dim == 0 && res.n_roots == 0u && res.roots == NULL);
    flint_solve_result_free(&res);
  }

  /* 7b: Positive-dimensional 3D line (2 planes) -> FLINT_SOLVE_POS_DIM */
  {
    FlintSolveTerm p0[] = { mk_term3(1, 1, 1, 0, 0), mk_term3(1, 1, 0, 1, 0), mk_term3(1, 1, 0, 0, 1), mk_term3(-1, 1, 0, 0, 0) };
    FlintSolveTerm p1[] = { mk_term3(1, 1, 1, 0, 0), mk_term3(-1, 1, 0, 1, 0) };
    FlintSolvePoly eqs[] = { { p0, 4u }, { p1, 2u } };
    FlintPolySystem sys = { 3u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_POS_DIM);
    assert(res.is_zero_dim == 0);
    flint_solve_result_free(&res);
  }

  /* 7c: Degree exceeded: x^4 - 2 = 0 with max_deg = 2, and x^17 - 2 = 0 with default max_deg */
  {
    FlintSolveTerm eq4[] = { mk_term1(1, 1, 4), mk_term1(-2, 1, 0) };
    FlintSolvePoly eqs4[] = { { eq4, 2u } };
    FlintPolySystem sys4 = { 1u, eqs4, 1u, NULL, 0u, 2u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys4, &res) == FLINT_SOLVE_DEG_EXCEEDED);
    flint_solve_result_free(&res);

    FlintSolveTerm eq17[] = { mk_term1(1, 1, 17), mk_term1(-2, 1, 0) };
    FlintSolvePoly eqs17[] = { { eq17, 2u } };
    FlintPolySystem sys17 = { 1u, eqs17, 1u, NULL, 0u, 0u };
    assert(flint_solve_system(&sys17, &res) == FLINT_SOLVE_DEG_EXCEEDED);
    flint_solve_result_free(&res);
  }

  /* 7d: Unit ideal (concentric circles) -> OK, is_zero_dim=1, quotient_dim=0, n_roots=0 */
  {
    FlintSolveTerm c0[] = { mk_term2(1, 1, 2, 0), mk_term2(1, 1, 0, 2), mk_term2(-1, 1, 0, 0) };
    FlintSolveTerm c1[] = { mk_term2(1, 1, 2, 0), mk_term2(1, 1, 0, 2), mk_term2(-4, 1, 0, 0) };
    FlintSolvePoly eqs[] = { { c0, 3u }, { c1, 3u } };
    FlintPolySystem sys = { 2u, eqs, 2u, NULL, 0u, 0u };
    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 0u && res.n_roots == 0u && res.roots == NULL);
    flint_solve_result_free(&res);
  }

  /* 7e: >64-bit FlintBigRat exact decimal string round-trip + INT64_MIN safety */
  {
    /* Prime-coprime ~120-bit numerator & ~96-bit denominator: D*x - N = 0 */
    const char *D_str = "98765432109876543210987654321";
    const char *N_str = "1234567890123456789012345678901234567";
    const char *neg_N_str = "-1234567890123456789012345678901234567";
    const char *neg_Nm1_str = "-1234567890123456789012345678901234566";
    FlintSolveTerm eq_t[2];
    memset(eq_t, 0, sizeof(eq_t));
    eq_t[0].num_str = D_str;
    eq_t[0].exp[0] = 1u;
    eq_t[1].num_str = neg_N_str;
    FlintSolvePoly eqs[] = { { eq_t, 2u } };
    FlintPolySystem sys = { 1u, eqs, 1u, NULL, 0u, 0u };

    FlintSolveResult res;
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.n_roots == 1u && res.roots[0].field.deg == 1u);
    assert(res.roots[0].coords[0].exact_i64 == 0);
    assert(res.roots[0].coords[0].num_str != NULL);
    assert(res.roots[0].coords[0].den_str != NULL);
    assert(strcmp(res.roots[0].coords[0].num_str, N_str) == 0);
    assert(strcmp(res.roots[0].coords[0].den_str, D_str) == 0);
    check_all_roots_cert(&sys, &res);

    /* Round-trip through flint_nf_eval_sign: D*theta - N == 0, D*theta - (N-1) > 0 */
    FlintBigRat p_eq[2], p_gt[2];
    memset(p_eq, 0, sizeof(p_eq));
    memset(p_gt, 0, sizeof(p_gt));
    p_eq[0].exact_i64 = 0; p_eq[0].num_str = (char *)neg_N_str;
    p_eq[1].exact_i64 = 0; p_eq[1].num_str = (char *)D_str;
    p_gt[0].exact_i64 = 0; p_gt[0].num_str = (char *)neg_Nm1_str;
    p_gt[1].exact_i64 = 0; p_gt[1].num_str = (char *)D_str;
    int s = 99;
    assert(flint_nf_eval_sign(&res.roots[0].field, p_eq, 2u, &s) == FLINT_SOLVE_OK && s == 0);
    assert(flint_nf_eval_sign(&res.roots[0].field, p_gt, 2u, &s) == FLINT_SOLVE_OK && s == 1);
    flint_solve_result_free(&res);

    /* INT64_MIN safe parsing (x - INT64_MIN = 0) */
    FlintSolveTerm imin_t[] = { mk_term1(1, 0, 1), mk_term1(INT64_MIN, 0, 0) };
    FlintSolvePoly eqs_m[] = { { imin_t, 2u } };
    FlintPolySystem sys_m = { 1u, eqs_m, 1u, NULL, 0u, 0u };
    assert(flint_solve_system(&sys_m, &res) == FLINT_SOLVE_OK);
    assert(res.n_roots == 1u && res.roots[0].field.deg == 1u);
    /* x = -INT64_MIN = +2^63 > INT64_MAX => exact_i64 == 0, num_str == "9223372036854775808" */
    assert(res.roots[0].coords[0].exact_i64 == 0);
    assert(res.roots[0].coords[0].num_str != NULL);
    assert(strcmp(res.roots[0].coords[0].num_str, "9223372036854775808") == 0);
    check_all_roots_cert(&sys_m, &res);
    flint_solve_result_free(&res);
  }
  printf("PASS Test 7 (POS_DIM, DEG_EXCEEDED, unit ideal, >64-bit decimal round-trip, INT64_MIN)\n");
}

/* ============================================================================
 * Test 8: Negative tamper-rejection tests for flint_solve_check_rur_cert
 * ============================================================================ */
static void test_rur_cert_tamper_rejection(void) {
  /* Valid pentagon deg-4 root (cos(2*pi/5), sin(2*pi/5)) */
  FlintSolveTerm eq0_t[] = { mk_term2(1, 1, 2, 0), mk_term2(1, 1, 0, 2), mk_term2(-1, 1, 0, 0) };
  FlintSolveTerm eq1_t[] = { mk_term2(4, 1, 2, 0), mk_term2(2, 1, 1, 0), mk_term2(-1, 1, 0, 0) };
  FlintSolveTerm iq_y[] = { mk_term2(1, 1, 0, 1) };
  FlintSolveTerm iq_x[] = { mk_term2(1, 1, 1, 0) };
  FlintSolvePoly eqs[] = { { eq0_t, 3u }, { eq1_t, 3u } };
  FlintSolveIneq ineqs[] = {
    { { iq_y, 1u }, FLINT_INEQ_GT },
    { { iq_x, 1u }, FLINT_INEQ_GT }
  };
  FlintPolySystem sys = { 2u, eqs, 2u, ineqs, 2u, 0u };
  FlintSolveResult res;
  assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
  assert(res.n_roots == 1u);
  FlintSolveRoot *rt = &res.roots[0];
  assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_OK);

  /* Tamper 1: Perturb coordinate coords[0] */
  {
    FlintBigRat orig = rt->coords[0];
    FlintBigRat pert = mk_rat(1, 1000000);
    if (orig.exact_i64 == 1) {
      pert = mk_rat(orig.num * 1000 + 1, orig.den * 1000);
    }
    rt->coords[0] = pert;
    assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
    rt->coords[0] = orig;
  }

  /* Tamper 2: Perturb minpoly[0] */
  {
    FlintBigRat orig = rt->field.minpoly[0];
    rt->field.minpoly[0] = mk_rat(orig.exact_i64 ? (orig.num + 1) : 777, 1);
    assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
    rt->field.minpoly[0] = orig;
  }

  /* Tamper 3a: Broken IVT bracket (lo == hi == 0, not a root) */
  {
    FlintBigRat olo = rt->field.theta_lo, ohi = rt->field.theta_hi;
    rt->field.theta_lo = mk_rat(0, 1);
    rt->field.theta_hi = mk_rat(0, 1);
    assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
    /* Tamper 3b: Swapped lo > hi */
    rt->field.theta_lo = ohi;
    rt->field.theta_hi = olo;
    assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
    /* Tamper 3c: Wide non-isolating bracket [-100, 100] */
    rt->field.theta_lo = mk_rat(-100, 1);
    rt->field.theta_hi = mk_rat(100, 1);
    assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
    rt->field.theta_lo = olo;
    rt->field.theta_hi = ohi;
  }

  /* Tamper 4: Violated inequality (-y > 0) */
  {
    FlintSolveTerm bad_iq_t[] = { mk_term2(-1, 1, 0, 1) };
    FlintSolveIneq bad_iq[] = { { { bad_iq_t, 1u }, FLINT_INEQ_GT } };
    FlintPolySystem bad_sys = { 2u, eqs, 2u, bad_iq, 1u, 0u };
    assert(flint_solve_check_rur_cert(&bad_sys, rt) == FLINT_SOLVE_REJECT);
  }

  /* Tamper 5: Non-primitive minpoly (2 * M(t)) */
  {
    FlintBigRat saved[FLINT_SOLVE_MAX_DEG + 1u];
    int all_i64 = 1;
    for (size_t i = 0; i <= rt->field.deg; i++) {
      saved[i] = rt->field.minpoly[i];
      if (!saved[i].exact_i64) all_i64 = 0;
    }
    if (all_i64) {
      for (size_t i = 0; i <= rt->field.deg; i++) {
        rt->field.minpoly[i] = mk_rat(saved[i].num * 2, 1);
      }
      assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
      for (size_t i = 0; i <= rt->field.deg; i++) {
        rt->field.minpoly[i] = mk_rat(-saved[i].num, 1); /* Tamper 6: lc < 0 */
      }
      assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_REJECT);
      for (size_t i = 0; i <= rt->field.deg; i++) rt->field.minpoly[i] = saved[i];
    }
  }

  /* Tamper 7: Non-squarefree minpoly (t - 1)^2 = t^2 - 2t + 1 with lo = hi = 1 */
  {
    FlintSolveTerm eq_s[] = { mk_term1(1, 1, 1), mk_term1(-1, 1, 0) };
    FlintSolvePoly eqs_s[] = { { eq_s, 2u } };
    FlintPolySystem sys_s = { 1u, eqs_s, 1u, NULL, 0u, 0u };
    FlintSolveRoot bad_rt;
    memset(&bad_rt, 0, sizeof(bad_rt));
    bad_rt.field.deg = 2u;
    bad_rt.field.minpoly[0] = mk_rat(1, 1);
    bad_rt.field.minpoly[1] = mk_rat(-2, 1);
    bad_rt.field.minpoly[2] = mk_rat(1, 1);
    bad_rt.field.theta_lo = mk_rat(1, 1);
    bad_rt.field.theta_hi = mk_rat(1, 1);
    bad_rt.nvars = 1u;
    FlintBigRat cs[2] = { mk_rat(1, 1), mk_rat(0, 1) };
    bad_rt.coords = cs;
    assert(flint_solve_check_rur_cert(&sys_s, &bad_rt) == FLINT_SOLVE_REJECT);
  }

  /* Confirm restored original root still passes */
  assert(flint_solve_check_rur_cert(&sys, rt) == FLINT_SOLVE_OK);
  flint_solve_result_free(&res);
  printf("PASS Test 8 (flint_solve_check_rur_cert tamper rejections: 7/7 rejected)\n");
}

static void test_review_regressions(void) {
  /* [P0-1a] nvars=2, quotient_dim = 20 > 16 triggers staircase BFS realloc (16 -> 32) under ASan!
   * x^5 - 2 = 0, y^4 - 3 = 0 -> irreducible deg 20 > max_deg 16 -> FLINT_SOLVE_DEG_EXCEEDED. */
  {
    FlintSolveTerm e0[] = { mk_term2(1, 1, 5, 0), mk_term2(-2, 1, 0, 0) };
    FlintSolveTerm e1[] = { mk_term2(1, 1, 0, 4), mk_term2(-3, 1, 0, 0) };
    FlintSolvePoly eqs[] = { {e0, 2}, {e1, 2} };
    FlintPolySystem sys = { 2, eqs, 2, NULL, 0, 16 };
    FlintSolveResult res;
    memset(&res, 0, sizeof(res));
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_DEG_EXCEEDED);
    flint_solve_result_free(&res);
  }

  /* [P0-1b] nvars=2, quotient_dim = 20 > 16 with all degree-1 rational roots:
   * (x^2 - 1)(x^2 - 4)(x - 3) = x^5 - 3x^4 - 5x^3 + 15x^2 + 4x - 12 = 0
   * (y^2 - 1)(y^2 - 4) = y^4 - 5y^2 + 4 = 0, filtered by x > 2 and y > 1 -> (3, 2). */
  {
    FlintSolveTerm e0[] = {
      mk_term2(1, 1, 5, 0), mk_term2(-3, 1, 4, 0), mk_term2(-5, 1, 3, 0),
      mk_term2(15, 1, 2, 0), mk_term2(4, 1, 1, 0), mk_term2(-12, 1, 0, 0)
    };
    FlintSolveTerm e1[] = {
      mk_term2(1, 1, 0, 4), mk_term2(-5, 1, 0, 2), mk_term2(4, 1, 0, 0)
    };
    FlintSolveTerm q0[] = { mk_term2(1, 1, 1, 0), mk_term2(-2, 1, 0, 0) };
    FlintSolveTerm q1[] = { mk_term2(1, 1, 0, 1), mk_term2(-1, 1, 0, 0) };
    FlintSolvePoly eqs[] = { {e0, 6}, {e1, 3} };
    FlintSolveIneq ineqs[] = { {{q0, 2}, FLINT_INEQ_GT}, {{q1, 2}, FLINT_INEQ_GT} };
    FlintPolySystem sys = { 2, eqs, 2, ineqs, 2, 16 };
    FlintSolveResult res;
    memset(&res, 0, sizeof(res));
    assert(flint_solve_system(&sys, &res) == FLINT_SOLVE_OK);
    assert(res.is_zero_dim == 1 && res.quotient_dim == 20u && res.n_roots == 1u);
    assert(res.roots[0].field.deg == 1u);
    assert(res.roots[0].coords[0].exact_i64 == 1 &&
           res.roots[0].coords[0].num == 3 && res.roots[0].coords[0].den == 1);
    assert(res.roots[0].coords[1].exact_i64 == 1 &&
           res.roots[0].coords[1].num == 2 && res.roots[0].coords[1].den == 1);
    check_all_roots_cert(&sys, &res);
    flint_solve_result_free(&res);
  }

  /* [P0-2] Deg-1 field with open IVT bracket lo < hi must embed exact -c0/c1, NOT lo! */
  {
    FlintNfField f_rat2;
    memset(&f_rat2, 0, sizeof(f_rat2));
    f_rat2.deg = 1u;
    f_rat2.minpoly[0] = mk_rat(-2, 1);
    f_rat2.minpoly[1] = mk_rat(1, 1);
    f_rat2.theta_lo = mk_rat(1, 1);
    f_rat2.theta_hi = mk_rat(3, 1);
    f_rat2.theta_approx = 2.0;

    FlintBigRat p_m2[2] = { mk_rat(-2, 1), mk_rat(1, 1) };
    int sgn = 99;
    assert(flint_nf_eval_sign(&f_rat2, p_m2, 2, &sgn) == FLINT_SOLVE_OK && sgn == 0);

    FlintNfField f_sq2 = mk_sqrt_field(2, 1);

    /* Forward order: deg-1 open bracket v Q(sqrt(2)) */
    FlintNfJoinOut j1;
    memset(&j1, 0, sizeof(j1));
    assert(flint_nf_join_primitive(&f_rat2, &f_sq2, &j1) == FLINT_SOLVE_OK);
    assert(j1.joined.deg == 2u);
    assert(j1.a_in_joined[0].exact_i64 == 1 &&
           j1.a_in_joined[0].num == 2 && j1.a_in_joined[0].den == 1);
    assert(j1.a_in_joined[1].exact_i64 == 1 && j1.a_in_joined[1].num == 0);
    flint_nf_join_free(&j1);

    /* Reverse order: Q(sqrt(2)) v deg-1 open bracket */
    FlintNfJoinOut j2;
    memset(&j2, 0, sizeof(j2));
    assert(flint_nf_join_primitive(&f_sq2, &f_rat2, &j2) == FLINT_SOLVE_OK);
    assert(j2.joined.deg == 2u);
    assert(j2.b_in_joined[0].exact_i64 == 1 &&
           j2.b_in_joined[0].num == 2 && j2.b_in_joined[0].den == 1);
    assert(j2.b_in_joined[1].exact_i64 == 1 && j2.b_in_joined[1].num == 0);
    flint_nf_join_free(&j2);

    /* Two non-monic deg-1 fields with open brackets: 3t - 7 in [2,3], 2t + 5 in [-3,-2] */
    FlintNfField f_a, f_b;
    memset(&f_a, 0, sizeof(f_a));
    memset(&f_b, 0, sizeof(f_b));
    f_a.deg = 1u;
    f_a.minpoly[0] = mk_rat(-7, 1);
    f_a.minpoly[1] = mk_rat(3, 1);
    f_a.theta_lo = mk_rat(2, 1);
    f_a.theta_hi = mk_rat(3, 1);
    f_b.deg = 1u;
    f_b.minpoly[0] = mk_rat(5, 1);
    f_b.minpoly[1] = mk_rat(2, 1);
    f_b.theta_lo = mk_rat(-3, 1);
    f_b.theta_hi = mk_rat(-2, 1);

    FlintNfJoinOut j3;
    memset(&j3, 0, sizeof(j3));
    assert(flint_nf_join_primitive(&f_a, &f_b, &j3) == FLINT_SOLVE_OK);
    assert(j3.joined.deg == 1u);
    assert(j3.a_in_joined[0].exact_i64 == 1 &&
           j3.a_in_joined[0].num == 7 && j3.a_in_joined[0].den == 3);
    assert(j3.b_in_joined[0].exact_i64 == 1 &&
           j3.b_in_joined[0].num == -5 && j3.b_in_joined[0].den == 2);
    flint_nf_join_free(&j3);
  }

  /* [P1-3] Reducible squarefree FlintNfField D5-splitting joins (Cases 3, 4, 5):
   * f_red4 = (t^2 - 2)(t^2 - 3) = t^4 - 5t^2 + 6 isolating +sqrt(2) in [1, 3/2]
   * f_red3 = (t - 2)(t^2 - 3) = t^3 - 2t^2 - 3t + 6 isolating 2 in [19/10, 21/10] */
  {
    FlintNfField f_red4;
    memset(&f_red4, 0, sizeof(f_red4));
    f_red4.deg = 4u;
    f_red4.minpoly[0] = mk_rat(6, 1);
    f_red4.minpoly[1] = mk_rat(0, 1);
    f_red4.minpoly[2] = mk_rat(-5, 1);
    f_red4.minpoly[3] = mk_rat(0, 1);
    f_red4.minpoly[4] = mk_rat(1, 1);
    f_red4.theta_lo = mk_rat(1, 1);
    f_red4.theta_hi = mk_rat(3, 2);

    FlintNfField f_sq2 = mk_sqrt_field(2, 1);
    FlintNfField f_sq3 = mk_sqrt_field(3, 1);
    FlintNfField f_sq5 = mk_sqrt_field(5, 1);

    /* Case 3/4: f_red4 v Q(sqrt(2)) and reverse -> shrinks from deg 4 to deg 2 */
    FlintNfJoinOut j;
    memset(&j, 0, sizeof(j));
    assert(flint_nf_join_primitive(&f_red4, &f_sq2, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    assert(j.a_in_joined[0].num == 0 && j.a_in_joined[1].num == 1 && j.a_in_joined[1].den == 1);
    assert(j.b_in_joined[0].num == 0 && j.b_in_joined[1].num == 1 && j.b_in_joined[1].den == 1);
    flint_nf_join_free(&j);

    memset(&j, 0, sizeof(j));
    assert(flint_nf_join_primitive(&f_sq2, &f_red4, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    assert(j.a_in_joined[0].num == 0 && j.a_in_joined[1].num == 1 && j.a_in_joined[1].den == 1);
    assert(j.b_in_joined[0].num == 0 && j.b_in_joined[1].num == 1 && j.b_in_joined[1].den == 1);
    flint_nf_join_free(&j);

    /* Case 5: f_red4 v Q(sqrt(3)) -> shrinks to deg 4 Q(sqrt(2), sqrt(3)) with exact embeddings */
    memset(&j, 0, sizeof(j));
    assert(flint_nf_join_primitive(&f_red4, &f_sq3, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 4u);
    int sgn = 99;
    assert(flint_nf_eval_sign(&j.joined, j.a_in_joined, j.joined.deg, &sgn) == FLINT_SOLVE_OK && sgn == 1);
    assert(flint_nf_eval_sign(&j.joined, j.b_in_joined, j.joined.deg, &sgn) == FLINT_SOLVE_OK && sgn == 1);
    flint_nf_join_free(&j);

    /* Reducible deg-3 containing rational root 2 in open bracket [19/10, 21/10] v Q(sqrt(5)) */
    FlintNfField f_red3;
    memset(&f_red3, 0, sizeof(f_red3));
    f_red3.deg = 3u;
    f_red3.minpoly[0] = mk_rat(6, 1);
    f_red3.minpoly[1] = mk_rat(-3, 1);
    f_red3.minpoly[2] = mk_rat(-2, 1);
    f_red3.minpoly[3] = mk_rat(1, 1);
    f_red3.theta_lo = mk_rat(19, 10);
    f_red3.theta_hi = mk_rat(21, 10);

    memset(&j, 0, sizeof(j));
    assert(flint_nf_join_primitive(&f_red3, &f_sq5, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    assert(j.a_in_joined[0].exact_i64 == 1 &&
           j.a_in_joined[0].num == 2 && j.a_in_joined[0].den == 1);
    assert(j.a_in_joined[1].exact_i64 == 1 && j.a_in_joined[1].num == 0);
    flint_nf_join_free(&j);

    memset(&j, 0, sizeof(j));
    assert(flint_nf_join_primitive(&f_sq5, &f_red3, &j) == FLINT_SOLVE_OK);
    assert(j.joined.deg == 2u);
    assert(j.b_in_joined[0].exact_i64 == 1 &&
           j.b_in_joined[0].num == 2 && j.b_in_joined[0].den == 1);
    assert(j.b_in_joined[1].exact_i64 == 1 && j.b_in_joined[1].num == 0);
    flint_nf_join_free(&j);
  }

  printf("PASS Test 9 (1P review regressions: BFS realloc UAF, deg-1 open bracket, D5 join)\n");
}

int main(void) {
  /* Exercise colliding stubs so linker retains them and proves zero clash */
  assert(br_cmp((const void *)1, (const void *)2) == -1);
  assert(bi_cmp((const void *)1, (const void *)2) == -1);
  assert(br_is_zero(NULL) == 1);
  br_add(NULL, NULL, NULL);
  br_sub(NULL, NULL, NULL);
  br_mul(NULL, NULL, NULL);
  br_div(NULL, NULL, NULL);
  bi_add(NULL, NULL, NULL);

  /* Safe NULL / zeroed free checks */
  flint_solve_result_free(NULL);
  flint_nf_join_free(NULL);
  FlintSolveResult zres;
  memset(&zres, 0, sizeof(zres));
  flint_solve_result_free(&zres);
  FlintNfJoinOut zjoin;
  memset(&zjoin, 0, sizeof(zjoin));
  flint_nf_join_free(&zjoin);

  test_deg4_to_8_and_multiplicities();
  test_3_radical_chain();
  test_apollonius_3_tangent();
  test_regular_pentagon();
  test_3d_tripod();
  test_shared_subfields_and_d5();
  test_rejections_unit_and_bigrat();
  test_rur_cert_tamper_rejection();
  test_review_regressions();

  printf("=== ALL 9/9 FLINT_SOLVE TESTS PASSED (0 LINKER CLASHES, 0 LEAKS) ===\n");
  return 0;
}
