/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact algebraic curve-curve intersection (`cci`), parametric curve intersection,
 * Comprehensive Groebner Systems (`cgs`), and exact real bifurcation cell
 * decomposition (`cad`) built directly on LeanQbe's verified FLINT 3 / Arb /
 * QQbar / FmpzMpoly C0 stack.
 */
#ifndef LEANQBE_FLINT_CCI_H
#define LEANQBE_FLINT_CCI_H

#include "c0.h"
#include "flint_types.h"
#include "flint_poly_types.h"
#include "flint_arb_types.h"
#include "flint_qqbar_types.h"
#include <stdio.h>

#define CCI_MAX_DEG_Y    20
#define CCI_MAX_PTS      32
#define CGS_MAX_TERMS    32
#define CGS_MAX_BASIS    10
#define CGS_MAX_CONSTR   12
#define CGS_MAX_STRATA   16
#define CGS_MAX_CELLS    24

/* --- Verified FLINT C0 extern declarations (extracted from LeanQbe Flint/Src) --- */
extern u64  bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64  bi_from_i64(BiPool *pool, i64 v);
extern u64  bi_neg(BiPool *pool, u64 a);
extern u64  bi_add(BiPool *pool, u64 a, u64 b);
extern u64  bi_sub(BiPool *pool, u64 a, u64 b);
extern u64  bi_mul(BiPool *pool, u64 a, u64 b);
extern u64  bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64  bi_gcd(BiPool *pool, u64 a, u64 b);
extern i64  bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64  bi_is_neg(BiPool *pool, u64 a);
extern u64  bi_limb_len(BiPool *pool, u64 a);
extern u64  bi_unpack_mag(BiPool *pool, u64 a, u64 *buf);

extern u64  br_from_i64_pair(BiPool *pool, BigRat *out, i64 n, i64 d);
extern u64  br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64  br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64  br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64  br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64  br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern i64  br_cmp(BiPool *pool, BigRat *a, BigRat *b);

extern u64  fmpz_poly_fit_length(FlintArena *arena, fmpz_poly_t *p, u64 len);
extern void fmpz_poly_zero(fmpz_poly_t *p);
extern u64  fmpz_poly_one(FlintArena *arena, fmpz_poly_t *p);
extern u64  fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64  fmpz_poly_set_si(FlintPolyCtx *ctx, fmpz_poly_t *p, slong v);
extern void fmpz_poly_normalise(fmpz_poly_t *p);
extern u64  fmpz_poly_is_zero(const fmpz_poly_t *p);
extern u64  fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_neg(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64  fmpz_poly_add(FlintPolyCtx *ctx, fmpz_poly_t *res,
                          const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_sub(FlintPolyCtx *ctx, fmpz_poly_t *res,
                          const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res,
                          const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                      const fmpz_poly_t *a, u64 c);
extern u64  fmpz_poly_scalar_divexact_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                           const fmpz_poly_t *a, u64 c);
extern u64  fmpz_poly_content(BiPool *pool, const fmpz_poly_t *p);
extern u64  fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64  fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64  fmpz_poly_pseudo_rem(FlintPolyCtx *ctx, fmpz_poly_t *r,
                                 const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                               const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                          const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_resultant(FlintPolyCtx *ctx, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64  fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                    const fmpz_poly_t *p, const BigRat *x);

extern u64  fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p);

extern u64  fmpz_mpoly_fit_length(FlintArena *arena, fmpz_mpoly_t *p, u64 len);
extern u64  fmpz_mpoly_push_term(FlintArena *arena, fmpz_mpoly_t *p, u64 coeff, const u32 *exp);
extern void fmpz_mpoly_zero(fmpz_mpoly_t *p);
extern u64  fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64  fmpz_mpoly_set_si(FlintPolyCtx *ctx, fmpz_mpoly_t *p, slong v);
extern u64  fmpz_mpoly_set(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64  fmpz_mpoly_is_zero(const fmpz_mpoly_t *p);
extern u64  fmpz_mpoly_is_one(BiPool *pool, const fmpz_mpoly_t *p);
extern u64  fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64  fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p);
extern u64  fmpz_mpoly_neg(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64  fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                           const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64  fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                           const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64  fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                           const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64  fmpz_mpoly_primitive_part_inplace(BiPool *pool, fmpz_mpoly_t *p);

extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern u64  arb_set_fmpz(arb_t *res, u64 z);
extern u64  arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64  arb_neg(BiPool *pool, arb_t *res, const arb_t *x);
extern u64  arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64  arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64  arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64  arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64  arb_pow_ui(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong e, ulong prec);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);

extern void  qqbar_init(qqbar_t *x);
extern u64   qqbar_arb_hull(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64   qqbar_zero(QqbarCtx *ctx, qqbar_t *res);
extern u64   qqbar_one(QqbarCtx *ctx, qqbar_t *res);
extern u64   qqbar_set(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern u64   qqbar_set_si(QqbarCtx *ctx, qqbar_t *res, slong v);
extern u64   qqbar_set_fmpz(QqbarCtx *ctx, qqbar_t *res, u64 z);
extern u64   qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q);
extern u64   qqbar_get_fmpq(QqbarCtx *ctx, BigRat *res, const qqbar_t *x);
extern u64   qqbar_get_arb_re(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec);
extern u64   qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64   qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64   qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64   qqbar_div(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y);
extern u64   qqbar_pow_ui(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, ulong e);
extern ulong qqbar_degree(const qqbar_t *x);
extern ulong qqbar_is_zero(const qqbar_t *x);
extern ulong qqbar_is_real(QqbarCtx *ctx, const qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64   qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                             QqbarIsoInterval *iv_out, const fmpq_poly_t *p);
extern ulong qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out, const fmpq_poly_t *p);

/* ============================================================================
 * Part 1: Exact Bivariate Polynomials in Z[x][y] & Curve-Curve Intersection
 * ============================================================================ */

/* Bivariate polynomial f(x, y) = sum_{j=0}^{len_y - 1} coeffs_y[j](x) * y^j in Z[x][y]. */
typedef struct {
  fmpz_poly_t c[CCI_MAX_DEG_Y];
  u64 len_y; /* 0 for zero polynomial; otherwise c[len_y - 1] != 0 */
} cci_biv_t;

typedef struct {
  qqbar_t x;
  qqbar_t y;
  QqbarIsoInterval x_iv;
  QqbarIsoInterval y_iv;
  u64 mult;       /* exact algebraic intersection multiplicity I_P(f, g) */
  double x_approx;
  double y_approx;
} cci_point_t;

typedef struct {
  u64 has_common_component;
  cci_biv_t common_gcd;
  fmpz_poly_t res_x;       /* Res_y(f/gcd, g/gcd) in Z[x] */
  fmpz_poly_t res_y;       /* Res_x(f/gcd, g/gcd) in Z[y] */
  u64 n_real;
  cci_point_t pts[CCI_MAX_PTS];
  u64 n_complex_roots_x;   /* distinct complex roots of Res_x (for Bezout cross-check) */
  u64 bezout_finite_sum;   /* sum of multiplicities of all finite real intersections */
  u64 shear_k;             /* generic shear x -> x + k*y used to certify multiplicities */
} cci_result_t;

/* Univariate polynomial helper wrappers */
void cci_zpoly_init(fmpz_poly_t *p);
u64  cci_zpoly_from_i64(FlintPolyCtx *ctx, fmpz_poly_t *p, const i64 *c, u64 len);
u64  cci_zpoly_sqfree(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpz_poly_t *p);
u64  cci_zpoly_pow_u64(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpz_poly_t *base, u64 e);
u64  cci_zpoly_root_mult(FlintPolyCtx *ctx, const fmpz_poly_t *p, const fmpz_poly_t *minpoly);
u64  cci_zpoly_is_zero_at_qqbar(QqbarCtx *ctx, const fmpz_poly_t *h, const qqbar_t *alpha);
u64  cci_zpoly_root_mult_exact(QqbarCtx *ctx, const fmpz_poly_t *p, const qqbar_t *alpha);
u64  cci_zpoly_eval_qqbar(QqbarCtx *ctx, qqbar_t *out, const fmpz_poly_t *p, const qqbar_t *alpha);
u64  cci_zpoly_real_roots(QqbarCtx *ctx, qqbar_t *roots, QqbarIsoInterval *ivs,
                          const fmpz_poly_t *p);
u64  cci_zpoly_real_roots_sqfree(QqbarCtx *ctx, qqbar_t *roots, QqbarIsoInterval *ivs,
                                 u64 *mults_out, const fmpz_poly_t *p);
double cci_bi_to_double(BiPool *pool, u64 h);
double cci_br_to_double(BiPool *pool, const BigRat *q);
double cci_qqbar_re_to_double(QqbarCtx *ctx, const qqbar_t *x);
void   cci_print_bi(FILE *fp, BiPool *pool, u64 h);
void   cci_print_zpoly(FILE *fp, BiPool *pool, const fmpz_poly_t *p, const char *var);
void   cci_print_biv(FILE *fp, BiPool *pool, const cci_biv_t *f,
                     const char *vx, const char *vy);
void   cci_print_qqbar(FILE *fp, QqbarCtx *ctx, const qqbar_t *x);

/* Bivariate polynomial operations */
void cci_biv_zero(cci_biv_t *f);
void cci_biv_normalise(cci_biv_t *f);
u64  cci_biv_copy(FlintPolyCtx *ctx, cci_biv_t *dst, const cci_biv_t *src);
u64  cci_biv_add_term_i64(FlintPolyCtx *ctx, cci_biv_t *f, i64 coeff, u64 ex, u64 ey);
u64  cci_biv_add_term_bi(FlintPolyCtx *ctx, cci_biv_t *f, u64 coeff, u64 ex, u64 ey);
u64  cci_biv_swap_xy(FlintPolyCtx *ctx, cci_biv_t *dst, const cci_biv_t *src);
u64  cci_biv_add(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *a, const cci_biv_t *b);
u64  cci_biv_sub(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *a, const cci_biv_t *b);
u64  cci_biv_mul(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *a, const cci_biv_t *b);
u64  cci_biv_deriv_x(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f);
u64  cci_biv_deriv_y(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f);
u64  cci_biv_shear(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f, i64 k);
u64  cci_biv_content_x(FlintPolyCtx *ctx, fmpz_poly_t *cont, const cci_biv_t *f);
u64  cci_biv_primitive_part(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f);
u64  cci_biv_divexact(FlintPolyCtx *ctx, cci_biv_t *q, const cci_biv_t *a, const cci_biv_t *b);
u64  cci_biv_subresultant(FlintPolyCtx *ctx, fmpz_poly_t *res_x, cci_biv_t *gcd_out,
                          const cci_biv_t *f, const cci_biv_t *g);
u64  cci_biv_discriminant_y(FlintPolyCtx *ctx, fmpz_poly_t *disc_x, const cci_biv_t *f);
u64  cci_biv_eval_arb(ArbCtx *ac, arb_t *out, const cci_biv_t *f,
                      const arb_t *x, const arb_t *y, ulong prec);
u64  cci_biv_eval_qqbar(QqbarCtx *ctx, qqbar_t *out, const cci_biv_t *f,
                        const qqbar_t *x, const qqbar_t *y);
u64  cci_biv_to_mpoly(FlintPolyCtx *ctx, fmpz_mpoly_t *out, const cci_biv_t *f);

/* Exact implicit and parametric curve-curve intersection */
u64  cci_intersect(QqbarCtx *ctx, cci_result_t *res, const cci_biv_t *f, const cci_biv_t *g);
u64  cci_intersect_parametric(QqbarCtx *ctx, cci_result_t *res_xy, cci_result_t *res_ts,
                              const fmpz_poly_t *xt, const fmpz_poly_t *yt,
                              const fmpz_poly_t *us, const fmpz_poly_t *vs,
                              int restrict_unit_interval);
void cci_print_desmos(FILE *fp, QqbarCtx *ctx, const cci_biv_t *f, const cci_biv_t *g,
                      const cci_result_t *res);

/* ============================================================================
 * Part 2: Parametric Computational Algebraic Geometry (CGS & Bifurcation CAD)
 * ============================================================================ */

/* Polynomial in Z[a_0, ..., a_{nparams-1}][y, x] (lex order y > x; coeffs in fmpz_mpoly_t). */
typedef struct {
  u64 ey;
  u64 ex;
  fmpz_mpoly_t coeff; /* nvars = nparams */
} cgs_term_t;

typedef struct {
  u64 nparams; /* 1 for Z[a], 2 for Z[a, b] */
  u64 length;
  cgs_term_t terms[CGS_MAX_TERMS]; /* strictly descending lex (ey, ex) */
} cgs_ppoly_t;

typedef struct {
  u64 nparams;
  u64 n_E;
  fmpz_mpoly_t E[CGS_MAX_CONSTR]; /* vanishing equations in Z[params] */
  u64 n_N;
  fmpz_mpoly_t N[CGS_MAX_CONSTR]; /* non-vanishing inequations in Z[params] */
  u64 n_G;
  cgs_ppoly_t G[CGS_MAX_BASIS];   /* reduced Groebner basis on this stratum */
  i64 dim;                        /* -1 = empty (<1>), 0 = finite pts, 1 = 1D curve */
  u64 deg_x;                      /* elimination degree in x on 0D stratum */
} cgs_stratum_t;

typedef struct {
  u64 nparams;
  u64 n_strata;
  cgs_stratum_t strata[CGS_MAX_STRATA];
} cgs_system_t;

/* 1D Real Bifurcation Cell in parameter a in R */
typedef struct {
  u64 is_critical;   /* 1 = exact algebraic critical point a*, 0 = open interval */
  qqbar_t a_val;     /* exact parameter value (critical a* or rational sample q) */
  double a_approx;
  int has_lo;
  double lo_approx;
  int has_hi;
  double hi_approx;
  u64 has_common_component;
  u64 n_real_pts;
  cci_point_t pts[CCI_MAX_PTS];
  u64 total_mult;
} cgs_cad_cell_t;

typedef struct {
  fmpz_poly_t crit_poly; /* squarefree projection polynomial P_crit(a) in Z[a] */
  u64 n_crit;
  qqbar_t crit_vals[CCI_MAX_PTS];
  u64 n_cells;           /* 2 * n_crit + 1 cells partitioning R */
  cgs_cad_cell_t cells[CGS_MAX_CELLS];
} cgs_cad_result_t;

/* Parametric polynomial constructors & CGS/CAD entrypoints */
void cgs_ppoly_zero(cgs_ppoly_t *p, u64 nparams);
u64  cgs_ppoly_add_term_1p(FlintPolyCtx *ctx, cgs_ppoly_t *p,
                           i64 coeff, u64 ey, u64 ex, u64 ea);
u64  cgs_ppoly_add_term_2p(FlintPolyCtx *ctx, cgs_ppoly_t *p,
                           i64 coeff, u64 ey, u64 ex, u64 ea, u64 eb);
u64  cgs_compute(FlintPolyCtx *ctx, cgs_system_t *out,
                 const cgs_ppoly_t *gens, u64 n_gens);
u64  cgs_real_bifurcation_cad(QqbarCtx *ctx, cgs_cad_result_t *out,
                              const cgs_ppoly_t *f, const cgs_ppoly_t *g,
                              const cgs_system_t *cgs);
void cgs_print_mpoly(FILE *fp, BiPool *pool, const fmpz_mpoly_t *p, u64 nparams);
void cgs_print_ppoly(FILE *fp, BiPool *pool, const cgs_ppoly_t *p);
void cgs_print_system(FILE *fp, BiPool *pool, const cgs_system_t *sys);
void cgs_print_cad(FILE *fp, QqbarCtx *ctx, const cgs_cad_result_t *cad);

#endif
