/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * FROZEN S0 CONTRACT — `LeanQbe/T/Examples/BRep/Query/runtime/flint_solve.h`
 * Extends `flint_valid_range.h` inside the SAME symbol-isolated static archive
 * (`ld -r` + `objcopy --keep-global-symbols`, zero `bi_*`/`br_*` linker clashes
 * with `brep_exact_core.o`).
 */
#ifndef LEANQBE_BREP_QUERY_FLINT_SOLVE_H
#define LEANQBE_BREP_QUERY_FLINT_SOLVE_H

#include <stddef.h>
#include <stdint.h>
#include "flint_valid_range.h"

#ifdef __cplusplus
extern "C" {
#endif

#define FLINT_SOLVE_OK            1
#define FLINT_SOLVE_REJECT        0
#define FLINT_SOLVE_ERR_INPUT    -1
#define FLINT_SOLVE_ERR_OOM      -2
#define FLINT_SOLVE_ERR_CAP      -3
#define FLINT_SOLVE_POS_DIM      -4  /* fail-closed: underconstrained / positive-dimensional */
#define FLINT_SOLVE_DEG_EXCEEDED -5  /* fail-closed: primitive degree > FLINT_SOLVE_MAX_DEG */

#define FLINT_SOLVE_MAX_DEG      16u
#define FLINT_SOLVE_MAX_VARS     16u

/* Exact arbitrary-precision rational crossing the ABI cleanly with zero >64-bit truncation:
 * - If exact_i64 == 1: exact value is num / den (den > 0, reduced).
 * - If exact_i64 == 0: exact value is decimal string num_str / den_str (den_str == NULL => 1).
 * - approx always holds a double approximation for display/logging. */
typedef struct {
  int64_t num;
  int64_t den;
  int     exact_i64;
  char   *num_str;   /* heap-owned by FlintSolveResult / FlintNfJoinOut when non-NULL */
  char   *den_str;   /* heap-owned (>0), or NULL if den == 1 */
  double  approx;
} FlintBigRat;

/* Canonical real primitive number field Q(theta) = Q[z]/(M(z)), deg in 1..FLINT_SOLVE_MAX_DEG:
 * - minpoly[0..deg] is a primitive squarefree integer polynomial with lc = minpoly[deg] > 0.
 *   (May be reducible over Q before D5 splitting; all consumers MUST support D5 splitting
 *   when gcd(b, M) is nontrivial, refining theta onto the unique factor containing [theta_lo, theta_hi].)
 * - theta_lo <= theta <= theta_hi is an IVT-certified rational isolating bracket (or exact lo == hi). */
typedef struct {
  size_t      deg;
  FlintBigRat minpoly[FLINT_SOLVE_MAX_DEG + 1u];
  FlintBigRat theta_lo;
  FlintBigRat theta_hi;
  double      theta_approx;
} FlintNfField;

/* Sparse multivariate polynomial term over Q (nvars <= FLINT_SOLVE_MAX_VARS):
 * coeff * prod_{v=0}^{nvars-1} x_v^{exp[v]}.
 * Input coeffs use exact int64_t num/den (den > 0; if num_str != NULL, parsed as decimal BigInt). */
typedef struct {
  int64_t     num;
  int64_t     den;           /* 0 treated as 1 */
  const char *num_str;       /* optional exact decimal override for >64-bit inputs */
  const char *den_str;       /* optional exact decimal override */
  uint32_t    exp[FLINT_SOLVE_MAX_VARS];
} FlintSolveTerm;

typedef struct {
  const FlintSolveTerm *terms;
  size_t                n_terms;
} FlintSolvePoly;

typedef enum {
  FLINT_INEQ_GT = 0, /* P(x) > 0 */
  FLINT_INEQ_GE = 1, /* P(x) >= 0 */
  FLINT_INEQ_NE = 2  /* P(x) != 0 */
} FlintIneqKind;

typedef struct {
  FlintSolvePoly poly;
  FlintIneqKind  kind;
} FlintSolveIneq;

/* Semi-algebraic 0-D polynomial system over k = nvars unknowns x_0..x_{nvars-1}.
 * Outer algebraic scalars in Q(theta_0) are chained by adjoining M_0(z)=0 + (z_lo < z < z_hi)
 * as the last variable (merging multiple outer scalars via flint_nf_join_primitive first). */
typedef struct {
  uint32_t              nvars;
  const FlintSolvePoly *eqs;
  size_t                n_eqs;
  const FlintSolveIneq *ineqs;
  size_t                n_ineqs;
  size_t                max_deg; /* 0 => default FLINT_SOLVE_MAX_DEG (16) */
} FlintPolySystem;

/* One real algebraic solution x_i = sum_{j=0}^{field.deg-1} coords[i*field.deg + j] * theta^j. */
typedef struct {
  FlintNfField field;
  size_t       nvars;
  FlintBigRat *coords;       /* length nvars * field.deg */
  double      *approx_vals;  /* length nvars */
} FlintSolveRoot;

typedef struct {
  FlintSolveRoot *roots;
  size_t          n_roots;
  int             is_zero_dim; /* 1 iff certified 0-D (pure-power LMs / univariate elim) */
  size_t          quotient_dim;/* dim_Q Q[x]/I when 0-D */
} FlintSolveResult;

typedef struct {
  FlintNfField joined;
  FlintBigRat *a_in_joined; /* length joined.deg: alpha = sum a_in_joined[j] * theta^j */
  FlintBigRat *b_in_joined; /* length joined.deg: beta  = sum b_in_joined[j] * theta^j */
} FlintNfJoinOut;

/* 1. Solve a 0-D semi-algebraic system via ORD_DEGREVLEX GB + 0-D check + Rouillier trace RUR
 *    + verified QqbarCert real root isolation + exact inequality filtering in Q(theta).
 *    Fails closed with FLINT_SOLVE_POS_DIM on positive-dimensional/underconstrained systems. */
int flint_solve_system(const FlintPolySystem *sys, FlintSolveResult *out);

/* 2. Free all heap memory owned by a FlintSolveResult (safe on zeroed structs). */
void flint_solve_result_free(FlintSolveResult *res);

/* 3. Join two real primitive fields Q(alpha) and Q(beta) into a single real primitive field
 *    Q(theta) = Q(alpha + k*beta) with D5 dynamic splitting (collapsing shared subfields!)
 *    and exact rational embeddings alpha = A(theta), beta = B(theta). */
int flint_nf_join_primitive(const FlintNfField *a, const FlintNfField *b, FlintNfJoinOut *out);

/* Free all heap memory owned by a FlintNfJoinOut (safe on zeroed structs). */
void flint_nf_join_free(FlintNfJoinOut *out);

/* 4. Certify the exact sign {-1, 0, +1} of g(theta) = sum_{j=0}^{len-1} poly[j]*theta^j
 *    in Q(theta) via fmpq_poly_rem + D5 splitting + IVT/Arb refinement. */
int flint_nf_eval_sign(const FlintNfField *nf, const FlintBigRat *poly, size_t len, int *sgn_out);

/* 5. Independent proof-carrying RUR root verifier: checks
 *    (i)  IVT root enclosure M(lo)*M(hi) < 0 (or exact M(lo) == 0 when lo == hi),
 *    (ii) every equation F_j(h_0(t),...,h_{k-1}(t)) == 0 (mod M(t)), and
 *    (iii) every inequality Q_m(h(theta)) {>, >=, !=} 0.
 *    Returns FLINT_SOLVE_OK (1) if certified, FLINT_SOLVE_REJECT (0) if invalid, <0 on error. */
int flint_solve_check_rur_cert(const FlintPolySystem *sys, const FlintSolveRoot *root);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_QUERY_FLINT_SOLVE_H */
