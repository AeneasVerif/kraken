/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 execution test linking the LeanQbe kernel-verified
 * `Realization byteSem` object (`bqSolveReal`, 49 functions, 26 exported
 * symbols) for `BRep/Query/Src/ConstraintsSolve.lean`.
 *
 * Exercises all 9 verified exact constraint-solve & Sturm isolation kernels
 * on real hardware under strict `-Wall -Wextra -Werror -fsanitize=address,undefined`.
 */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef int64_t  i64;

#define BREP_ERR_OOM        0ULL
#define BREP_OK             1ULL
#define BQ_ISO_EXACT_ROOT   2ULL
#define BREP_ERR_DEGENERATE 3ULL
#define BREP_ERR_CERT_FAIL  6ULL

typedef struct {
  u64 limbs;
  u64 len;
  u64 cap;
  u64 scratch;
  u64 scratch_cap;
} BiPool;

typedef struct {
  u64 num;
  u64 den;
} BigRat;

typedef struct {
  BigRat a;
  BigRat b;
  BigRat c;
} BqLineRat;

typedef struct {
  BigRat cx;
  BigRat cy;
  BigRat r2;
} BqCircleRat;

typedef struct {
  BigRat x;
  BigRat y;
} BqPt2Rat;

typedef struct {
  BigRat x0;
  BigRat x1;
  BigRat y0;
  BigRat y1;
  BigRat rad;
} BqQuadPt2Rat;

typedef struct {
  u64          count;
  BqQuadPt2Rat base;
} BqQuadPairOut;

typedef struct {
  const BigRat *coeffs;
  const u64    *lens;
  u64           n_polys;
  u64           stride;
} BqSturmChainView;

_Static_assert(sizeof(BiPool) == 40, "BiPool layout");
_Static_assert(sizeof(BigRat) == 16, "BigRat layout");
_Static_assert(sizeof(BqLineRat) == 48, "BqLineRat layout");
_Static_assert(sizeof(BqCircleRat) == 48, "BqCircleRat layout");
_Static_assert(sizeof(BqPt2Rat) == 32, "BqPt2Rat layout");
_Static_assert(sizeof(BqQuadPt2Rat) == 80, "BqQuadPt2Rat layout");
_Static_assert(sizeof(BqQuadPairOut) == 88, "BqQuadPairOut layout");
_Static_assert(sizeof(BqSturmChainView) == 32, "BqSturmChainView layout");

/* LeanQbe-verified SysV x86-64 machine-code symbols (`bqSolveImg`) */
extern u64 leanqbe_bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 leanqbe_br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern i64 leanqbe_br_cmp(BiPool *pool, const BigRat *a, const BigRat *b);
extern u64 leanqbe_br_sub(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);

extern u64 leanqbe_bq_quad_sgn_rat(BiPool *pool, i64 *sgn_out,
                                   const BigRat *a, const BigRat *b,
                                   const BigRat *d, BigRat *scr);
extern u64 leanqbe_bq_solve_line_line_rat(BiPool *pool, BqPt2Rat *out,
                                          const BqLineRat *l1, const BqLineRat *l2,
                                          BigRat *scr);
extern u64 leanqbe_bq_solve_line_circle_rat(BiPool *pool, BqQuadPairOut *out,
                                            const BqLineRat *line, const BqCircleRat *circ,
                                            BigRat *scr);
extern u64 leanqbe_bq_solve_circle_circle_rat(BiPool *pool, BqQuadPairOut *out,
                                              const BqCircleRat *c1, const BqCircleRat *c2,
                                              BigRat *scr);
extern u64 leanqbe_bq_eval_line_sgn_quad_rat(BiPool *pool, i64 *sgn_out,
                                             const BqQuadPt2Rat *pt, const BqLineRat *line,
                                             BigRat *scr);
extern u64 leanqbe_bq_poly_eval_rat(BiPool *pool, BigRat *out,
                                    const BigRat *coeffs, u64 len,
                                    const BigRat *x, BigRat *scr);
extern u64 leanqbe_bq_poly_neg_rem_rat(BiPool *pool, BigRat *r_buf, u64 *r_len_io,
                                       const BigRat *b_buf, u64 b_len, BigRat *scr);
extern u64 leanqbe_bq_sturm_variations_rat(BiPool *pool, u64 *var_out,
                                           const BqSturmChainView *chain,
                                           const BigRat *x, BigRat *scr);
extern u64 leanqbe_bq_iso_bisect_step_rat(BiPool *pool, BigRat *lo_io, BigRat *hi_io,
                                          const BigRat *coeffs, u64 len, BigRat *scr);

static BigRat mk_rat(BiPool *pool, i64 n, i64 d) {
  BigRat r = {0, 0};
  u64 ok = leanqbe_br_from_i64_pair(pool, &r, n, d);
  assert(ok == 1ULL);
  return r;
}

static int rat_eq_pair(BiPool *pool, const BigRat *r, i64 n, i64 d) {
  BigRat want = mk_rat(pool, n, d);
  return leanqbe_br_cmp(pool, r, &want) == 0;
}

static void test_quad_sgn(BiPool *pool) {
  BigRat scr[4];
  i64 sgn = 99;

  /* 3 - 2*sqrt(2) > 0 since 9 > 8 */
  BigRat a = mk_rat(pool, 3, 1);
  BigRat b = mk_rat(pool, -2, 1);
  BigRat d = mk_rat(pool, 2, 1);
  assert(leanqbe_bq_quad_sgn_rat(pool, &sgn, &a, &b, &d, scr) == BREP_OK);
  assert(sgn == 1);

  /* 141421356/100000000 - sqrt(2) < 0 (high-precision exact BigInt comparison!) */
  a = mk_rat(pool, 141421356LL, 100000000LL);
  b = mk_rat(pool, -1, 1);
  d = mk_rat(pool, 2, 1);
  assert(leanqbe_bq_quad_sgn_rat(pool, &sgn, &a, &b, &d, scr) == BREP_OK);
  assert(sgn == -1);

  /* 3 - 2*sqrt(9/4) == 0 */
  a = mk_rat(pool, 3, 1);
  b = mk_rat(pool, -2, 1);
  d = mk_rat(pool, 9, 4);
  assert(leanqbe_bq_quad_sgn_rat(pool, &sgn, &a, &b, &d, scr) == BREP_OK);
  assert(sgn == 0);

  /* Negative radicand rejected with BREP_ERR_DEGENERATE */
  BigRat neg = mk_rat(pool, -1, 1);
  assert(leanqbe_bq_quad_sgn_rat(pool, &sgn, &a, &b, &neg, scr) == BREP_ERR_DEGENERATE);
  printf("  [PASS] bq_quad_sgn_rat (4 cases)\n");
}

static void test_line_line(BiPool *pool) {
  BigRat scr[4];
  BqPt2Rat pt;
  /* 2x + 3y - 7 = 0 and x - y - 1 = 0 => (x, y) = (2, 1) */
  BqLineRat l1 = { mk_rat(pool, 2, 1), mk_rat(pool, 3, 1), mk_rat(pool, -7, 1) };
  BqLineRat l2 = { mk_rat(pool, 1, 1), mk_rat(pool, -1, 1), mk_rat(pool, -1, 1) };
  assert(leanqbe_bq_solve_line_line_rat(pool, &pt, &l1, &l2, scr) == BREP_OK);
  assert(rat_eq_pair(pool, &pt.x, 2, 1));
  assert(rat_eq_pair(pool, &pt.y, 1, 1));

  /* Parallel lines => BREP_ERR_DEGENERATE */
  BqLineRat l3 = { mk_rat(pool, 4, 1), mk_rat(pool, 6, 1), mk_rat(pool, 1, 1) };
  assert(leanqbe_bq_solve_line_line_rat(pool, &pt, &l1, &l3, scr) == BREP_ERR_DEGENERATE);
  printf("  [PASS] bq_solve_line_line_rat (2 cases)\n");
}

static void test_line_circle_and_eval_sgn(BiPool *pool) {
  BigRat scr[8];
  BqQuadPairOut out;
  memset(&out, 0, sizeof(out));

  /* Line y = x (x - y = 0) with unit circle x^2 + y^2 = 1 => (+-sqrt(2)/2, +-sqrt(2)/2) */
  BqLineRat diag = { mk_rat(pool, 1, 1), mk_rat(pool, -1, 1), mk_rat(pool, 0, 1) };
  BqCircleRat unit_c = { mk_rat(pool, 0, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1) };
  assert(leanqbe_bq_solve_line_circle_rat(pool, &out, &diag, &unit_c, scr) == BREP_OK);
  assert(out.count == 2ULL);
  /* N = 2, C = 0, delta = 2 => x0 = 0, x1 = 1/2, y0 = 0, y1 = 1/2, rad = 2 */
  assert(rat_eq_pair(pool, &out.base.x0, 0, 1));
  assert(rat_eq_pair(pool, &out.base.x1, 1, 2));
  assert(rat_eq_pair(pool, &out.base.y0, 0, 1));
  assert(rat_eq_pair(pool, &out.base.y1, 1, 2));
  assert(rat_eq_pair(pool, &out.base.rad, 2, 1));

  /* Verify point lies on diag (sign == 0) and strictly left of x-axis y > 0 (sign == +1) */
  i64 sgn = 99;
  assert(leanqbe_bq_eval_line_sgn_quad_rat(pool, &sgn, &out.base, &diag, scr) == BREP_OK);
  assert(sgn == 0);
  BqLineRat y_pos = { mk_rat(pool, 0, 1), mk_rat(pool, 1, 1), mk_rat(pool, 0, 1) };
  assert(leanqbe_bq_eval_line_sgn_quad_rat(pool, &sgn, &out.base, &y_pos, scr) == BREP_OK);
  assert(sgn == 1);

  /* orient2d((0,0), (1,0), p_+) = y > 0, and halfspace x - 7/10 > 0 since sqrt(2)/2 > 0.7 */
  BqLineRat hs = { mk_rat(pool, 1, 1), mk_rat(pool, 0, 1), mk_rat(pool, -7, 10) };
  assert(leanqbe_bq_eval_line_sgn_quad_rat(pool, &sgn, &out.base, &hs, scr) == BREP_OK);
  assert(sgn == 1);

  /* Tangent line x = 1 => unique point (1, 0) */
  BqLineRat tan_l = { mk_rat(pool, 1, 1), mk_rat(pool, 0, 1), mk_rat(pool, -1, 1) };
  assert(leanqbe_bq_solve_line_circle_rat(pool, &out, &tan_l, &unit_c, scr) == BREP_OK);
  assert(out.count == 1ULL);
  assert(rat_eq_pair(pool, &out.base.x0, 1, 1));
  assert(rat_eq_pair(pool, &out.base.y0, 0, 1));

  /* Disjoint line x = 2 => count == 0 */
  BqLineRat far_l = { mk_rat(pool, 1, 1), mk_rat(pool, 0, 1), mk_rat(pool, -2, 1) };
  assert(leanqbe_bq_solve_line_circle_rat(pool, &out, &far_l, &unit_c, scr) == BREP_OK);
  assert(out.count == 0ULL);

  /* Degenerate line 0*x + 0*y + 1 = 0 => BREP_ERR_DEGENERATE */
  BqLineRat bad_l = { mk_rat(pool, 0, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1) };
  assert(leanqbe_bq_solve_line_circle_rat(pool, &out, &bad_l, &unit_c, scr) == BREP_ERR_DEGENERATE);
  printf("  [PASS] bq_solve_line_circle_rat & bq_eval_line_sgn_quad_rat (7 cases)\n");
}

static void test_circle_circle(BiPool *pool) {
  BigRat scr[14];
  BqQuadPairOut out;
  memset(&out, 0, sizeof(out));

  /* Kissing circles: (0,0,r^2=1) and (2,0,r^2=1) => unique tangent (1, 0) */
  BqCircleRat c1 = { mk_rat(pool, 0, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1) };
  BqCircleRat c2 = { mk_rat(pool, 2, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1) };
  assert(leanqbe_bq_solve_circle_circle_rat(pool, &out, &c1, &c2, scr) == BREP_OK);
  assert(out.count == 1ULL);
  assert(rat_eq_pair(pool, &out.base.x0, 1, 1));
  assert(rat_eq_pair(pool, &out.base.y0, 0, 1));

  /* Two-point intersection: (0,0,r^2=1) and (1,0,r^2=1) => (1/2, +-sqrt(3)/2) */
  BqCircleRat c3 = { mk_rat(pool, 1, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1) };
  assert(leanqbe_bq_solve_circle_circle_rat(pool, &out, &c1, &c3, scr) == BREP_OK);
  assert(out.count == 2ULL);
  assert(rat_eq_pair(pool, &out.base.x0, 1, 2));
  assert(rat_eq_pair(pool, &out.base.x1, 0, 1));
  assert(rat_eq_pair(pool, &out.base.y0, 0, 1));
  /* Check y^2 = y1^2 * rad == 3/4 via sign of (y - 3/4) > 0 since sqrt(3)/2 ~ 0.866 > 0.75 */
  i64 sgn = 99;
  BqLineRat y_gt = { mk_rat(pool, 0, 1), mk_rat(pool, 1, 1), mk_rat(pool, -3, 4) };
  assert(leanqbe_bq_eval_line_sgn_quad_rat(pool, &sgn, &out.base, &y_gt, scr) == BREP_OK);
  assert(sgn == 1);

  /* Concentric circles => BREP_ERR_DEGENERATE */
  BqCircleRat c4 = { mk_rat(pool, 0, 1), mk_rat(pool, 0, 1), mk_rat(pool, 4, 1) };
  assert(leanqbe_bq_solve_circle_circle_rat(pool, &out, &c1, &c4, scr) == BREP_ERR_DEGENERATE);
  printf("  [PASS] bq_solve_circle_circle_rat (3 cases)\n");
}

static void test_sturm_and_bisect(BiPool *pool) {
  BigRat scr[6];
  /* P(x) = x^3 - 3x + 1 = [1, -3, 0, 1] (3 irrational roots in (-2, 2): ~-1.879, 0.347, 1.532) */
  BigRat p0[4] = {
    mk_rat(pool, 1, 1), mk_rat(pool, -3, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1)
  };
  BigRat p1[4] = {
    mk_rat(pool, -3, 1), mk_rat(pool, 0, 1), mk_rat(pool, 3, 1), mk_rat(pool, 0, 1)
  };

  /* 1. Horner evaluation: P(2) = 8 - 6 + 1 = 3 */
  BigRat x = mk_rat(pool, 2, 1), ev = {0, 0};
  assert(leanqbe_bq_poly_eval_rat(pool, &ev, p0, 4ULL, &x, scr) == BREP_OK);
  assert(rat_eq_pair(pool, &ev, 3, 1));

  /* 2. Build Sturm chain via bq_poly_neg_rem_rat:
   * p2 = -rem(p0, p1) = 2x - 1 = [-1, 2]
   * p3 = -rem(p1, p2) = 9/4    = [9/4] */
  BigRat p2[4];
  memcpy(p2, p0, sizeof(p0));
  u64 l2 = 4ULL;
  assert(leanqbe_bq_poly_neg_rem_rat(pool, p2, &l2, p1, 3ULL, scr) == BREP_OK);
  assert(l2 == 2ULL);
  assert(rat_eq_pair(pool, &p2[0], -1, 1));
  assert(rat_eq_pair(pool, &p2[1], 2, 1));

  BigRat p3[4];
  memcpy(p3, p1, sizeof(p1));
  u64 l3 = 3ULL;
  assert(leanqbe_bq_poly_neg_rem_rat(pool, p3, &l3, p2, l2, scr) == BREP_OK);
  assert(l3 == 1ULL);
  assert(rat_eq_pair(pool, &p3[0], 9, 4));

  /* 3. Sturm variations on (-2, 2): V(-2) - V(2) == 3 roots! */
  BigRat rows[16];
  memset(rows, 0, sizeof(rows));
  memcpy(rows + 0, p0, 4 * sizeof(BigRat));
  memcpy(rows + 4, p1, 3 * sizeof(BigRat));
  memcpy(rows + 8, p2, 2 * sizeof(BigRat));
  memcpy(rows + 12, p3, 1 * sizeof(BigRat));
  u64 lens[4] = { 4ULL, 3ULL, 2ULL, 1ULL };
  BqSturmChainView view = { rows, lens, 4ULL, 4ULL };

  u64 v_neg2 = 99, v_zero = 99, v_one = 99, v_two = 99;
  BigRat x_neg2 = mk_rat(pool, -2, 1);
  BigRat x_zero = mk_rat(pool, 0, 1);
  BigRat x_one  = mk_rat(pool, 1, 1);
  BigRat x_two  = mk_rat(pool, 2, 1);
  assert(leanqbe_bq_sturm_variations_rat(pool, &v_neg2, &view, &x_neg2, scr) == BREP_OK);
  assert(leanqbe_bq_sturm_variations_rat(pool, &v_zero, &view, &x_zero, scr) == BREP_OK);
  assert(leanqbe_bq_sturm_variations_rat(pool, &v_one,  &view, &x_one,  scr) == BREP_OK);
  assert(leanqbe_bq_sturm_variations_rat(pool, &v_two,  &view, &x_two,  scr) == BREP_OK);
  assert(v_neg2 - v_two == 3ULL);  /* 3 real roots in (-2, 2) */
  assert(v_neg2 - v_zero == 1ULL); /* 1 root in (-2, 0) */
  assert(v_zero - v_one == 1ULL);  /* 1 root in (0, 1) */
  assert(v_one  - v_two == 1ULL);  /* 1 root in (1, 2) */

  /* Malformed lens[k] > stride rejected with BREP_ERR_CERT_FAIL (6) */
  u64 bad_lens[4] = { 4ULL, 5ULL, 2ULL, 1ULL };
  BqSturmChainView bad_view = { rows, bad_lens, 4ULL, 4ULL };
  u64 v_bad = 99;
  assert(leanqbe_bq_sturm_variations_rat(pool, &v_bad, &bad_view, &x_zero, scr) ==
         BREP_ERR_CERT_FAIL);

  /* 4. Bisection on Q(x) = x^2 - 2 over [1, 2] for 20 steps: width = 1/2^20 */
  BigRat q_poly[3] = { mk_rat(pool, -2, 1), mk_rat(pool, 0, 1), mk_rat(pool, 1, 1) };
  BigRat lo = mk_rat(pool, 1, 1), hi = mk_rat(pool, 2, 1);
  for (int it = 0; it < 20; it++) {
    assert(leanqbe_bq_iso_bisect_step_rat(pool, &lo, &hi, q_poly, 3ULL, scr) == BREP_OK);
  }
  BigRat width = {0, 0};
  assert(leanqbe_br_sub(pool, &width, &hi, &lo) == 1ULL);
  assert(rat_eq_pair(pool, &width, 1, 1048576)); /* 1 / 2^20 */

  /* Exact rational root snap: R(x) = 2x - 3 over [1, 2] snaps directly to 3/2! */
  BigRat r_poly[2] = { mk_rat(pool, -3, 1), mk_rat(pool, 2, 1) };
  lo = mk_rat(pool, 1, 1);
  hi = mk_rat(pool, 2, 1);
  assert(leanqbe_bq_iso_bisect_step_rat(pool, &lo, &hi, r_poly, 2ULL, scr) == BQ_ISO_EXACT_ROOT);
  assert(rat_eq_pair(pool, &lo, 3, 2));
  assert(rat_eq_pair(pool, &hi, 3, 2));

  /* Same-sign endpoints rejected with BREP_ERR_DEGENERATE */
  lo = mk_rat(pool, 2, 1);
  hi = mk_rat(pool, 3, 1);
  assert(leanqbe_bq_iso_bisect_step_rat(pool, &lo, &hi, q_poly, 3ULL, scr) ==
         BREP_ERR_DEGENERATE);

  /* Multi-limb BigInt promotion stress: 80 bisection steps on x^2 - 2 over [1, 2]
   * (exact denominators reach 2^80 >> 2^62, exercising promoted BiPool limbs!) */
  lo = mk_rat(pool, 1, 1);
  hi = mk_rat(pool, 2, 1);
  for (int it = 0; it < 80; it++) {
    assert(leanqbe_bq_iso_bisect_step_rat(pool, &lo, &hi, q_poly, 3ULL, scr) == BREP_OK);
  }
  assert(pool->len > 0ULL);
  /* Exact 80-bit bracket check: lo < sqrt(2) < hi via bq_quad_sgn_rat! */
  BigRat neg_one = mk_rat(pool, -1, 1);
  BigRat two_r = mk_rat(pool, 2, 1);
  i64 s_lo = 99, s_hi = 99;
  assert(leanqbe_bq_quad_sgn_rat(pool, &s_lo, &lo, &neg_one, &two_r, scr) == BREP_OK);
  assert(leanqbe_bq_quad_sgn_rat(pool, &s_hi, &hi, &neg_one, &two_r, scr) == BREP_OK);
  assert(s_lo == -1);
  assert(s_hi == 1);

  printf("  [PASS] bq_poly_eval_rat, bq_poly_neg_rem_rat, bq_sturm_variations_rat, "
         "bq_iso_bisect_step_rat (incl. 80-bit BigInt promotion!)\n");
}

int main(void) {
  const u64 total_words = 1024ULL * 1024ULL;
  const u64 scratch_words = 16384ULL;
  u64 *buf = (u64 *)calloc((size_t)total_words, sizeof(u64));
  assert(buf != NULL);

  BiPool pool;
  assert(leanqbe_bi_pool_init(&pool, buf, total_words, scratch_words) == 1ULL);

  printf("Running live SysV x86-64 verified ConstraintsSolve tests (49-fn byteSem object)...\n");
  test_quad_sgn(&pool);
  test_line_line(&pool);
  test_line_circle_and_eval_sgn(&pool);
  test_circle_circle(&pool);
  test_sturm_and_bisect(&pool);
  printf("ALL VERIFIED X86-64 CONSTRAINTS_SOLVE TESTS PASSED! (pool words used: %" PRIu64 ")\n",
         pool.len);

  free(buf);
  return 0;
}
