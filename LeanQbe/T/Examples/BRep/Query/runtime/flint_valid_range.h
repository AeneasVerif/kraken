/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 */
#ifndef LEANQBE_BREP_QUERY_FLINT_VALID_RANGE_H
#define LEANQBE_BREP_QUERY_FLINT_VALID_RANGE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Return codes for all flint_vr_* entrypoints. */
#define FLINT_VR_OK          1
#define FLINT_VR_REJECT      0
#define FLINT_VR_ERR_INPUT  -1
#define FLINT_VR_ERR_OOM    -2
#define FLINT_VR_ERR_CAP    -3

/* Exact rational representation:
 * - When exact_i64 == 1, value is exactly num / den (with den > 0, gcd(|num|, den) == 1).
 * - approx always holds a double approximation of the exact rational. */
typedef struct {
  int64_t num;
  int64_t den;
  int     exact_i64;
  double  approx;
} FlintVrRat;

/* One isolated real algebraic root r in Rbar of the 1D border polynomial B(p) = prod_m B_m(p):
 * - lo <= r <= hi with exact IVT opposite-sign rational endpoints (or lo == hi if rational).
 * - Adjacent roots across ALL merged factors are strictly separated: roots[i-1].hi < roots[i].lo.
 * - factor_mask has bit m set (for m < 64) iff B_m(r) == 0. */
typedef struct {
  FlintVrRat lo;
  FlintVrRat hi;
  double     mid_f64;
  int        is_exact_rat;
  uint64_t   factor_mask;
} FlintVrRoot;

/* Input integer polynomial factor B_m(p) = sum_{k=0}^{deg} coeffs[k] * p^k in Z[p]. */
typedef struct {
  const int64_t *coeffs; /* length deg + 1; coeffs[0] is constant term */
  size_t         deg;
} FlintVrPolyI64;

/* Output buffer for 1D #validRange root isolation & sample-point generation:
 * - n_roots strictly ascending real roots r_0 < r_1 < ... < r_{K-1}
 * - n_samples = n_roots + 1 exact rational sample points:
 *     samples[0] < r_0 < samples[1] < r_1 < ... < r_{K-1} < samples[K]
 *   (when n_roots == 0, n_samples == 1 with samples[0] = 0/1). */
typedef struct {
  FlintVrRoot *roots;     /* caller-allocated, capacity max_roots */
  size_t       max_roots;
  size_t       n_roots;
  FlintVrRat  *samples;   /* caller-allocated, capacity >= max_roots + 1 */
  size_t       n_samples;
} FlintVrResult;

/* Isolate, merge, deduplicate, and strictly bracket ALL real roots of `n_factors` integer
 * polynomials B_0(p), ..., B_{n_factors-1}(p) in Z[p] via LeanQbe-verified
 * `qqbar_roots_fmpz_poly_real_cert`, `qqbar_cmp_re_cert`, and `qqbar_equal_cert`.
 * Constant nonzero factors contribute 0 roots; a identically-zero factor returns FLINT_VR_ERR_INPUT.
 * Returns FLINT_VR_OK (1) on success, or FLINT_VR_ERR_* (< 0) on error. */
int flint_vr_isolate_factors_i64(const FlintVrPolyI64 *factors, size_t n_factors,
                                 FlintVrResult *out);

/* Convenience single-polynomial wrapper (`n_factors = 1`). */
int flint_vr_isolate_poly_i64(const int64_t *coeffs, size_t deg, FlintVrResult *out);

/* Sparse multivariate term coeff * x_0^{exp[0]} * ... * x_{nvars-1}^{exp[nvars-1]} (nvars <= 4). */
typedef struct {
  int64_t  coeff;
  uint32_t exp[4];
} FlintVrTerm;

typedef struct {
  const FlintVrTerm *terms;
  size_t             n_terms;
} FlintVrMpolyI64;

/* Certify exact ideal membership `scale * target == sum_i qs[i] * gens[i]` (scale > 0)
 * via LeanQbe-verified `gb_check_ideal_mem` (L3 disjointness & tangency certificates).
 * Returns FLINT_VR_OK (1) if certified, FLINT_VR_REJECT (0) if rejected, <0 on input/OOM error. */
int flint_vr_check_ideal_mem_i64(uint32_t nvars,
                                 const FlintVrMpolyI64 *target,
                                 const FlintVrMpolyI64 *gens,
                                 const FlintVrMpolyI64 *qs,
                                 size_t ngens,
                                 int64_t scale);

typedef struct {
  int    is_unit_ideal;  /* 1 iff 1 in <in_gens> (empty common zero locus) */
  int    probe_in_ideal; /* 1 iff probe != NULL and probe reduces to 0 mod lex GB */
  size_t gb_len;
  int    has_uni_poly;   /* 1 iff a univariate polynomial in last var x_{nvars-1} was extracted */
  size_t uni_deg;        /* degree of extracted univariate poly in last var (fits in max_uni_deg) */
} FlintVrGbInfo;

/* Compute verified lex Groebner basis via `fmpz_mpoly_buchberger` (nvars in 1..4; put spatial
 * variables first and 1D parameter p LAST at index nvars - 1).
 * - Sets info_out->is_unit_ideal = 1 if constant 1 reduces to 0 mod GB.
 * - If probe != NULL, sets info_out->probe_in_ideal = 1 iff probe reduces to 0 mod GB.
 * - If uni_coeffs_out != NULL, extracts the lowest-degree nonzero polynomial depending only on
 *   the last variable x_{nvars-1} (if its degree <= max_uni_deg and all coefficients fit int64_t).
 * Returns FLINT_VR_OK (1) on success, or FLINT_VR_ERR_* (< 0) on error. */
int flint_vr_buchberger_elim_i64(uint32_t nvars,
                                 const FlintVrMpolyI64 *in_gens, size_t in_len,
                                 const FlintVrMpolyI64 *probe,
                                 int64_t *uni_coeffs_out, size_t max_uni_deg,
                                 FlintVrGbInfo *info_out);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_QUERY_FLINT_VALID_RANGE_H */
