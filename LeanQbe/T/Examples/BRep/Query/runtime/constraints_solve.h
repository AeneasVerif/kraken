/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

#ifndef BQ_CONSTRAINTS_SOLVE_H
#define BQ_CONSTRAINTS_SOLVE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Exact Rational & Quadratic Algebraic Point Types
 * ============================================================================ */

/* Canonical exact rational num / den with den > 0 and gcd(|num|, den) == 1.
 * An invalid/overflowed rational is signaled by den == 0. */
typedef struct {
    int64_t num;
    int64_t den;
} BqRat;

/* Exact 2D point in Q(sqrt(d)): x = x0 + x1*sqrt(d), y = y0 + y1*sqrt(d).
 * d >= 1 is square-free (d == 1 for pure rational points, with x1 = y1 = 0).
 * dx, dy hold IEEE-754 double approximations for display/preview only; all
 * predicates and comparisons are 100% exact and never read dx/dy. */
typedef struct {
    uint64_t d;
    BqRat x0, x1;
    BqRat y0, y1;
    double dx, dy;
} BqPt2;

/* Rational helpers */
BqRat bq_rat_make(int64_t num, int64_t den);
BqRat bq_rat_from_i64(int64_t n);
int bq_rat_cmp(BqRat a, BqRat b);
int bq_rat_eq(BqRat a, BqRat b);
double bq_rat_to_double(BqRat r);

/* Exact square-free factorization for all 64-bit unsigned integers:
 * returns square-free d such that n == d * (*sq_out)^2 (for n == 0, returns 0
 * and sets *sq_out = 0). sq_out may be NULL. */
uint64_t bq_squarefree_u64(uint64_t n, uint64_t *sq_out);

/* Exact sign of a + b*sqrt(d) in {-1, 0, +1} with zero floating-point error. */
int bq_quad_sgn(BqRat a, BqRat b, uint64_t d);

/* Exact lexicographic comparison (-1, 0, +1) and equality (1 or 0) of two
 * quadratic points, across either identical or distinct radicals d. */
int bq_pt2_cmp(const BqPt2 *a, const BqPt2 *b);
int bq_pt2_eq(const BqPt2 *a, const BqPt2 *b);

/* ============================================================================
 * 2. 2D Algebraic Constraint Solver (thePoint & forEachPoint)
 * ============================================================================ */

typedef enum {
    BQ_C_LINE_EQ = 0,      /* a*x + b*y + c == 0 */
    BQ_C_CIRCLE_EQ = 1,    /* (x - cx)^2 + (y - cy)^2 == r2 (exact rational r^2) */
    BQ_C_LEFT_OF = 2,      /* orient2d(p, a, b) > 0: (bx-ax)*(y-ay) - (by-ay)*(x-ax) > 0 */
    BQ_C_RIGHT_OF = 3,     /* orient2d(p, a, b) < 0 */
    BQ_C_BETWEEN = 4,      /* collinear on segment (a, b) strictly between a and b */
    BQ_C_SAME_SIDE = 5,    /* orient2d(p, a, b) * orient2d(ref, a, b) > 0 */
    BQ_C_HALFSPACE_GT = 6, /* a*x + b*y + c > 0 */
    BQ_C_HALFSPACE_GE = 7, /* a*x + b*y + c >= 0 */
    BQ_C_HALFSPACE_LT = 8, /* a*x + b*y + c < 0 */
    BQ_C_HALFSPACE_LE = 9  /* a*x + b*y + c <= 0 */
} BqConstraintKind;

typedef struct {
    BqConstraintKind kind;
    union {
        struct { BqRat a, b, c; } line;
        struct { BqRat cx, cy, r2; } circle;
        struct { BqRat ax, ay, bx, by; } seg;
        struct { BqRat ax, ay, bx, by, rx, ry; } same_side;
    } u;
} BqConstraint;

/* Convenience constraint constructors */
BqConstraint bq_c_line_eq(BqRat a, BqRat b, BqRat c);
BqConstraint bq_c_circle_eq(BqRat cx, BqRat cy, BqRat r2);
BqConstraint bq_c_left_of(BqRat ax, BqRat ay, BqRat bx, BqRat by);
BqConstraint bq_c_right_of(BqRat ax, BqRat ay, BqRat bx, BqRat by);
BqConstraint bq_c_between(BqRat ax, BqRat ay, BqRat bx, BqRat by);
BqConstraint bq_c_same_side(BqRat ax, BqRat ay, BqRat bx, BqRat by, BqRat rx, BqRat ry);
BqConstraint bq_c_halfspace(BqConstraintKind kind, BqRat a, BqRat b, BqRat c);

/* Solve a 2D algebraic constraint system exactly (Line-Line, Line-Circle,
 * Circle-Circle, filtered against all remaining equalities and inequalities).
 * Results are deduplicated and sorted lexicographically via bq_pt2_cmp.
 * Returns 1 on a well-posed finite solution set (even if *n_out == 0), and
 * returns 0 on underconstrained, infinite, or degenerate systems. */
int bq_solve_2d(const BqConstraint *cs, size_t n_cs,
                BqPt2 *pts_out, size_t max_pts, size_t *n_out);

/* Return 1 iff the system is well-posed and admits a UNIQUE exact solution,
 * writing it to *pt_out; returns 0 otherwise. */
int bq_the_point_2d(const BqConstraint *cs, size_t n_cs, BqPt2 *pt_out);

/* ============================================================================
 * 3. Exact 1D #validRange Critical-Value Solver
 * ============================================================================ */

/* Integer polynomial coeffs[0] + coeffs[1]*p + ... + coeffs[deg]*p^deg. */
typedef struct {
    const int64_t *coeffs;
    size_t deg;
} BqPolyI64;

/* Predicate evaluated at exact rational parameter p = p_num / p_den (den > 0).
 * Returns nonzero if valid, 0 if invalid. */
typedef int (*BqParamPredFn)(int64_t p_num, int64_t p_den, void *user);

/* Exact isolated real algebraic root / interval endpoint descriptor.
 * - Rational root: is_rational == 1, lo == hi == exact rational value.
 * - Irrational root: is_rational == 0, lo < root < hi is an exact isolating
 *   bracket; if originating factor is quadratic, is_quad == 1 and the exact
 *   value is quad_r0 + quad_r1 * sqrt(quad_d) with square-free quad_d >= 2. */
typedef struct {
    BqRat lo, hi;
    int is_rational;
    int is_quad;
    uint64_t quad_d;
    BqRat quad_r0, quad_r1;
    size_t barrier_idx;
} BqRoot;

/* Canonical valid-range interval over [dom_lo, dom_hi].
 * For rational endpoints, lo / hi equal the exact endpoint value and
 * lo_root.is_rational / hi_root.is_rational == 1.
 * For irrational endpoints, lo / hi hold rational representatives inside the
 * disjoint isolating brackets stored in lo_root / hi_root (with exact quadratic
 * Q(sqrt(d)) closed form when is_quad == 1). */
typedef struct {
    BqRat lo, hi;
    int lo_closed, hi_closed;
    BqRoot lo_root;
    BqRoot hi_root;
} BqInterval;

/* Optional FLINT real-root isolation hook:
 * Define BREP_QUERY_USE_FLINT_VR when compiling constraints_solve.c to route
 * 1D barrier root isolation through flint_valid_range.h's
 * flint_vr_isolate_factors_i64(const FlintVrPolyI64 *, size_t, FlintVrResult *)
 * with automatic fallback to the built-in exact square-free Sturm isolator. */

/* Compute the exact canonical #validRange intervals over [dom_lo, dom_hi].
 * Returns 1 on success (setting *n_ivs_out and writing up to max_ivs intervals),
 * or 0 on invalid arguments (e.g. dom_lo > dom_hi or invalid rationals). */
int bq_valid_range_1d(const BqPolyI64 *barriers, size_t n_barriers,
                      BqRat dom_lo, BqRat dom_hi,
                      BqParamPredFn pred, void *user,
                      BqInterval *ivs_out, size_t max_ivs, size_t *n_ivs_out);

/* Format canonical intervals as e.g. "(0, 20)", "(0, 5) U (5, 20)", "[0, 20]",
 * or "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))". Always NUL-terminates when
 * sz > 0. */
void bq_intervals_snprint(const BqInterval *ivs, size_t n, char *buf, size_t sz);

/* ============================================================================
 * 4. Live Verified x86-64 Machine-Code Call Statistics (NativeConstraintsSolve)
 * ============================================================================ */

/* Per-symbol bit positions in BqX64CallStats.fn_mask (26 exported symbols in
 * NativeConstraintsSolve: 9 bq_* kernels + 17 BigInt/BigRat helpers). */
#define BQ_X64_FN_QUAD_SGN          0u
#define BQ_X64_FN_SOLVE_LINE_LINE   1u
#define BQ_X64_FN_SOLVE_LINE_CIRCLE 2u
#define BQ_X64_FN_SOLVE_CIRC_CIRC   3u
#define BQ_X64_FN_EVAL_LINE_SGN     4u
#define BQ_X64_FN_POLY_EVAL         5u
#define BQ_X64_FN_POLY_NEG_REM      6u
#define BQ_X64_FN_STURM_VAR         7u
#define BQ_X64_FN_ISO_BISECT        8u
#define BQ_X64_FN_BI_POOL_INIT      9u
#define BQ_X64_FN_BI_FROM_I64       10u
#define BQ_X64_FN_BI_IS_NEG         11u
#define BQ_X64_FN_BI_LIMB_LEN       12u
#define BQ_X64_FN_BI_UNPACK_MAG     13u
#define BQ_X64_FN_BI_ADD            14u
#define BQ_X64_FN_BI_SUB            15u
#define BQ_X64_FN_BI_MUL            16u
#define BQ_X64_FN_BR_NORMALIZE      17u
#define BQ_X64_FN_BR_FROM_I64_PAIR  18u

typedef struct {
    int      verified_x64_active;
    uint32_t distinct_fns;
    uint64_t fn_mask;
    uint64_t total_calls;
    uint64_t quad_sgn_calls;
    uint64_t line_line_calls;
    uint64_t line_circle_calls;
    uint64_t circle_circle_calls;
    uint64_t eval_line_sgn_calls;
    uint64_t poly_eval_calls;
    uint64_t poly_neg_rem_calls;
    uint64_t sturm_var_calls;
    uint64_t bisect_step_calls;
    uint64_t fallback_calls;
} BqX64CallStats;

void bq_x64_stats_get(BqX64CallStats *out);
void bq_x64_stats_reset(void);

#ifdef __cplusplus
}
#endif

#endif /* BQ_CONSTRAINTS_SOLVE_H */
