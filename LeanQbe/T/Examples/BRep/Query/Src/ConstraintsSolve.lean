/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Verified Exact 2D Geometric Constraint & Sturm Root-Isolation Kernels
  (`BRep/Query/Src/ConstraintsSolve.lean`)

100% pure-GPR (`i64`/`u64` + `BigRat` over `BiPool`), `<= 6` args/fn, zero recursion, zero
`malloc`, zero `&local`/local arrays, strictly acyclic Extended C0 module calling only `5`
verified `Std.BigNum.Src.BigRat.bigNumMod` primitives (`bi_is_neg`, `br_add`, `br_sub`,
`br_mul`, `br_div`):
1. `bq_quad_sgn_rat`: exact sign `{-1, 0, +1}` of `a + b * sqrt(d)`.
2. `bq_solve_line_line_rat`: exact Cramer intersection of two rational 2D lines.
3. `bq_solve_line_circle_rat`: exact rational-quadratic line-circle intersection (`0/1/2` pts).
4. `bq_solve_circle_circle_rat`: exact circle-circle intersection via radical axis reduction.
5. `bq_eval_line_sgn_quad_rat`: exact sign of `a*x + b*y + c` at a quadratic-extension 2D point.
6. `bq_poly_eval_rat`: exact Horner evaluation in `Q[x]`.
7. `bq_poly_neg_rem_rat`: in-place exact negated Euclidean remainder `-rem(A, B)` in `Q[x]`.
8. `bq_sturm_variations_rat`: exact Sturm sign-variation count `V(x)` over a strided chain view.
9. `bq_iso_bisect_step_rat`: exact certified midpoint bisection step with exact-root snap.

Closed self-contained `49`-function module `bqConstraintsSolveMod` (`bigNumMod.fns ++`
`bqConstraintsSolveLocal_fns`, `0` externs, `0` exits).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "bq_constraints_solve_types.h" "
#ifndef LEANQBE_BQ_CONSTRAINTS_SOLVE_TYPES_H
#define LEANQBE_BQ_CONSTRAINTS_SOLVE_TYPES_H

#include \"c0_std_bignum.h\"
#include \"brep_types.h\"

#ifndef BI_TWO
#define BI_TWO 5ULL
#endif

#define BQ_ISO_EXACT_ROOT 2ULL

/* Exact rational 2D line: a*x + b*y + c = 0 (48 bytes). */
typedef struct {
  BigRat a; /* offset 0  */
  BigRat b; /* offset 16 */
  BigRat c; /* offset 32 */
} BqLineRat;

_Static_assert(sizeof(BqLineRat) == 48, \"BqLineRat must be 48 bytes\");
_Static_assert(offsetof(BqLineRat, a) == 0, \"BqLineRat.a offset\");
_Static_assert(offsetof(BqLineRat, b) == 16, \"BqLineRat.b offset\");
_Static_assert(offsetof(BqLineRat, c) == 32, \"BqLineRat.c offset\");

/* Exact rational 2D circle: (x - cx)^2 + (y - cy)^2 = r2 (48 bytes). */
typedef struct {
  BigRat cx; /* offset 0  */
  BigRat cy; /* offset 16 */
  BigRat r2; /* offset 32 */
} BqCircleRat;

_Static_assert(sizeof(BqCircleRat) == 48, \"BqCircleRat must be 48 bytes\");
_Static_assert(offsetof(BqCircleRat, cx) == 0, \"BqCircleRat.cx offset\");
_Static_assert(offsetof(BqCircleRat, cy) == 16, \"BqCircleRat.cy offset\");
_Static_assert(offsetof(BqCircleRat, r2) == 32, \"BqCircleRat.r2 offset\");

/* Exact rational 2D point (x, y) (32 bytes). */
typedef struct {
  BigRat x; /* offset 0  */
  BigRat y; /* offset 16 */
} BqPt2Rat;

_Static_assert(sizeof(BqPt2Rat) == 32, \"BqPt2Rat must be 32 bytes\");
_Static_assert(offsetof(BqPt2Rat, x) == 0, \"BqPt2Rat.x offset\");
_Static_assert(offsetof(BqPt2Rat, y) == 16, \"BqPt2Rat.y offset\");

/* Quadratic-extension 2D point (x0 + x1*sqrt(rad), y0 + y1*sqrt(rad)) (80 bytes). */
typedef struct {
  BigRat x0;  /* offset 0  */
  BigRat x1;  /* offset 16 */
  BigRat y0;  /* offset 32 */
  BigRat y1;  /* offset 48 */
  BigRat rad; /* offset 64 */
} BqQuadPt2Rat;

_Static_assert(sizeof(BqQuadPt2Rat) == 80, \"BqQuadPt2Rat must be 80 bytes\");
_Static_assert(offsetof(BqQuadPt2Rat, x0) == 0, \"BqQuadPt2Rat.x0 offset\");
_Static_assert(offsetof(BqQuadPt2Rat, x1) == 16, \"BqQuadPt2Rat.x1 offset\");
_Static_assert(offsetof(BqQuadPt2Rat, y0) == 32, \"BqQuadPt2Rat.y0 offset\");
_Static_assert(offsetof(BqQuadPt2Rat, y1) == 48, \"BqQuadPt2Rat.y1 offset\");
_Static_assert(offsetof(BqQuadPt2Rat, rad) == 64, \"BqQuadPt2Rat.rad offset\");

/* Line-circle or circle-circle intersection output (88 bytes). */
typedef struct {
  u64          count; /* offset 0 */
  BqQuadPt2Rat base;  /* offset 8 */
} BqQuadPairOut;

_Static_assert(sizeof(BqQuadPairOut) == 88, \"BqQuadPairOut must be 88 bytes\");
_Static_assert(offsetof(BqQuadPairOut, count) == 0, \"BqQuadPairOut.count offset\");
_Static_assert(offsetof(BqQuadPairOut, base) == 8, \"BqQuadPairOut.base offset\");

/* Contiguous strided view of a Sturm chain of rational polynomials (32 bytes). */
typedef struct {
  const BigRat *coeffs;  /* offset 0  */
  const u64    *lens;    /* offset 8  */
  u64           n_polys; /* offset 16 */
  u64           stride;  /* offset 24 */
} BqSturmChainView;

_Static_assert(sizeof(BqSturmChainView) == 32, \"BqSturmChainView must be 32 bytes\");
_Static_assert(offsetof(BqSturmChainView, coeffs) == 0, \"BqSturmChainView.coeffs offset\");
_Static_assert(offsetof(BqSturmChainView, lens) == 8, \"BqSturmChainView.lens offset\");
_Static_assert(offsetof(BqSturmChainView, n_polys) == 16, \"BqSturmChainView.n_polys offset\");
_Static_assert(offsetof(BqSturmChainView, stride) == 24, \"BqSturmChainView.stride offset\");

#endif
"

brep_c0! bqConstraintsSolve "
#include \"bq_constraints_solve_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 br_add(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);

/* 1. Exact sign {-1, 0, +1} of a + b * sqrt(d).
 * scr must hold >= 4 BigRat slots.
 * Returns BREP_ERR_DEGENERATE (3) if d < 0, BREP_ERR_OOM (0), or BREP_OK (1). */
u64 bq_quad_sgn_rat(BiPool *pool, i64 *sgn_out, const BigRat *a, const BigRat *b,
                    const BigRat *d, BigRat *scr) {
  if (bi_is_neg(pool, d->num) != 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  i64 sa = 0;
  if (a->num != BI_ZERO) {
    sa = (bi_is_neg(pool, a->num) != 0ULL) ? -1 : 1;
  }
  if (d->num == BI_ZERO || b->num == BI_ZERO) {
    *sgn_out = sa;
    return BREP_OK;
  }
  i64 sb = (bi_is_neg(pool, b->num) != 0ULL) ? -1 : 1;
  if (sa == 0 || sa == sb) {
    *sgn_out = sb;
    return BREP_OK;
  }
  /* Opposite nonzero signs with d > 0: compare a^2 vs b^2 * d. */
  if (br_mul(pool, scr, a, a) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, b, b) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 2, scr + 1, d) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 3, scr, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (scr[3].num == BI_ZERO) {
    *sgn_out = 0;
  } else if (bi_is_neg(pool, scr[3].num) != 0ULL) {
    *sgn_out = sb;
  } else {
    *sgn_out = sa;
  }
  return BREP_OK;
}

/* 2. Exact line-line intersection: a1*x + b1*y + c1 = 0, a2*x + b2*y + c2 = 0.
 * scr must hold >= 4 BigRat slots.
 * Returns BREP_ERR_DEGENERATE (3) iff det = a1*b2 - a2*b1 == 0, else BREP_OK (1) or OOM (0). */
u64 bq_solve_line_line_rat(BiPool *pool, BqPt2Rat *out, const BqLineRat *l1,
                           const BqLineRat *l2, BigRat *scr) {
  if (br_mul(pool, scr, &l1->a, &l2->b) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, &l2->a, &l1->b) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 2, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (scr[2].num == BI_ZERO) {
    return BREP_ERR_DEGENERATE;
  }
  /* out->x = (b1*c2 - b2*c1) / det */
  if (br_mul(pool, scr, &l1->b, &l2->c) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, &l2->b, &l1->c) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 3, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, &out->x, scr + 3, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  /* out->y = (c1*a2 - c2*a1) / det */
  if (br_mul(pool, scr, &l1->c, &l2->a) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, &l2->c, &l1->a) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 3, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, &out->y, scr + 3, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  return BREP_OK;
}

/* 3. Exact line-circle intersection: a*x + b*y + c = 0, (x - cx)^2 + (y - cy)^2 = r2.
 * scr must hold >= 8 BigRat slots.
 * Returns BREP_ERR_DEGENERATE (3) if a == 0 && b == 0, else BREP_OK (1) or OOM (0). */
u64 bq_solve_line_circle_rat(BiPool *pool, BqQuadPairOut *out, const BqLineRat *line,
                             const BqCircleRat *circ, BigRat *scr) {
  if (line->a.num == BI_ZERO && line->b.num == BI_ZERO) {
    return BREP_ERR_DEGENERATE;
  }
  if (bi_is_neg(pool, circ->r2.num) != 0ULL) {
    out->count = 0ULL;
    return BREP_OK;
  }
  /* scr[2] = N = a^2 + b^2 > 0 */
  if (br_mul(pool, scr, &line->a, &line->a) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, &line->b, &line->b) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 2, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[4] = C = a*cx + b*cy + c */
  if (br_mul(pool, scr, &line->a, &circ->cx) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, &line->b, &circ->cy) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 3, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 4, scr + 3, &line->c) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[5] = delta = N*r2 - C^2 */
  if (br_mul(pool, scr, scr + 2, &circ->r2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, scr + 4, scr + 4) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 5, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (bi_is_neg(pool, scr[5].num) != 0ULL) {
    out->count = 0ULL;
    return BREP_OK;
  }
  /* Foot of perpendicular: xf = cx - a*C/N, yf = cy - b*C/N */
  if (br_mul(pool, scr, &line->a, scr + 4) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, scr + 1, scr, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, &out->base.x0, &circ->cx, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr, &line->b, scr + 4) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, scr + 1, scr, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, &out->base.y0, &circ->cy, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (scr[5].num == BI_ZERO) {
    out->base.x1.num = BI_ZERO;
    out->base.x1.den = BI_ONE;
    out->base.y1.num = BI_ZERO;
    out->base.y1.den = BI_ONE;
    out->base.rad.num = BI_ZERO;
    out->base.rad.den = BI_ONE;
    out->count = 1ULL;
    return BREP_OK;
  }
  /* delta > 0: x1 = -b / N, y1 = a / N, rad = delta */
  scr[6].num = BI_ZERO;
  scr[6].den = BI_ONE;
  if (br_sub(pool, scr + 7, scr + 6, &line->b) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, &out->base.x1, scr + 7, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, &out->base.y1, &line->a, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  out->base.rad.num = scr[5].num;
  out->base.rad.den = scr[5].den;
  out->count = 2ULL;
  return BREP_OK;
}

/* 4. Exact circle-circle intersection via radical axis reduction.
 * scr must hold >= 14 BigRat slots (scr[0..7] callee scratch, scr[8..10] radical axis,
 * scr[11..13] temporaries).
 * Returns BREP_ERR_DEGENERATE (3) if concentric, else BREP_OK (1) or OOM (0). */
u64 bq_solve_circle_circle_rat(BiPool *pool, BqQuadPairOut *out, const BqCircleRat *c1,
                               const BqCircleRat *c2, BigRat *scr) {
  scr[11].num = BI_TWO;
  scr[11].den = BI_ONE;
  /* scr[8] = ra = 2*(cx2 - cx1), scr[9] = rb = 2*(cy2 - cy1) */
  if (br_sub(pool, scr + 12, &c2->cx, &c1->cx) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 8, scr + 11, scr + 12) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 12, &c2->cy, &c1->cy) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 9, scr + 11, scr + 12) == 0ULL) { return BREP_ERR_OOM; }
  if (scr[8].num == BI_ZERO && scr[9].num == BI_ZERO) {
    return BREP_ERR_DEGENERATE;
  }
  if (bi_is_neg(pool, c1->r2.num) != 0ULL || bi_is_neg(pool, c2->r2.num) != 0ULL) {
    out->count = 0ULL;
    return BREP_OK;
  }
  /* scr[11] = cx1^2 + cy1^2 - r2_1 */
  if (br_mul(pool, scr + 12, &c1->cx, &c1->cx) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 13, &c1->cy, &c1->cy) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr, scr + 12, scr + 13) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 11, scr, &c1->r2) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[12] = cx2^2 + cy2^2 - r2_2 */
  if (br_mul(pool, scr, &c2->cx, &c2->cx) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 13, &c2->cy, &c2->cy) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 1, scr, scr + 13) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 12, scr + 1, &c2->r2) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[10] = rc = (cx1^2 + cy1^2 - r2_1) - (cx2^2 + cy2^2 - r2_2) */
  if (br_sub(pool, scr + 10, scr + 11, scr + 12) == 0ULL) { return BREP_ERR_OOM; }
  return bq_solve_line_circle_rat(pool, out, (const BqLineRat *)(scr + 8), c1, scr);
}

/* 5. Exact sign of a*x + b*y + c at quadratic-extension point (x0 + x1*sqrt(rad),
 * y0 + y1*sqrt(rad)). scr must hold >= 8 BigRat slots. */
u64 bq_eval_line_sgn_quad_rat(BiPool *pool, i64 *sgn_out, const BqQuadPt2Rat *pt,
                              const BqLineRat *line, BigRat *scr) {
  if (bi_is_neg(pool, pt->rad.num) != 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  /* scr[4] = a*x0 + b*y0 + c */
  if (br_mul(pool, scr + 6, &line->a, &pt->x0) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 7, &line->b, &pt->y0) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr, scr + 6, scr + 7) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 4, scr, &line->c) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[5] = a*x1 + b*y1 */
  if (br_mul(pool, scr + 6, &line->a, &pt->x1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 7, &line->b, &pt->y1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 5, scr + 6, scr + 7) == 0ULL) { return BREP_ERR_OOM; }
  return bq_quad_sgn_rat(pool, sgn_out, scr + 4, scr + 5, &pt->rad, scr);
}

/* 6. Exact Horner polynomial evaluation sum_{i=0}^{len-1} coeffs[i] * x^i.
 * scr must hold >= 2 BigRat slots. */
u64 bq_poly_eval_rat(BiPool *pool, BigRat *out, const BigRat *coeffs, u64 len,
                     const BigRat *x, BigRat *scr) {
  if (len == 0ULL) {
    out->num = BI_ZERO;
    out->den = BI_ONE;
    return BREP_OK;
  }
  u64 i = len - 1ULL;
  scr[0].num = coeffs[i].num;
  scr[0].den = coeffs[i].den;
  while (i > 0ULL) {
    i = i - 1ULL;
    if (br_mul(pool, scr + 1, scr, x) == 0ULL) { return BREP_ERR_OOM; }
    if (br_add(pool, scr, scr + 1, coeffs + i) == 0ULL) { return BREP_ERR_OOM; }
  }
  out->num = scr[0].num;
  out->den = scr[0].den;
  return BREP_OK;
}

/* 7. In-place exact negated Euclidean remainder -rem(R, B) in Q[x].
 * scr must hold >= 4 BigRat slots.
 * Returns BREP_ERR_DEGENERATE (3) if b_len == 0 || b_buf[b_len - 1] == 0. */
u64 bq_poly_neg_rem_rat(BiPool *pool, BigRat *r_buf, u64 *r_len_io, const BigRat *b_buf,
                        u64 b_len, BigRat *scr) {
  if (b_len == 0ULL || b_buf[b_len - 1ULL].num == BI_ZERO) {
    return BREP_ERR_DEGENERATE;
  }
  u64 r_len = *r_len_io;
  while (r_len > 0ULL && r_buf[r_len - 1ULL].num == BI_ZERO) {
    r_len = r_len - 1ULL;
  }
  u64 b_top = b_len - 1ULL;
  while (r_len >= b_len) {
    u64 shift = r_len - b_len;
    if (br_div(pool, scr, r_buf + (r_len - 1ULL), b_buf + b_top) == 0ULL) {
      return BREP_ERR_OOM;
    }
    u64 k = 0ULL;
    while (k < b_top) {
      if (br_mul(pool, scr + 1, scr, b_buf + k) == 0ULL) { return BREP_ERR_OOM; }
      if (br_sub(pool, scr + 2, r_buf + (shift + k), scr + 1) == 0ULL) { return BREP_ERR_OOM; }
      r_buf[shift + k].num = scr[2].num;
      r_buf[shift + k].den = scr[2].den;
      k = k + 1ULL;
    }
    r_buf[r_len - 1ULL].num = BI_ZERO;
    r_buf[r_len - 1ULL].den = BI_ONE;
    r_len = r_len - 1ULL;
    while (r_len > 0ULL && r_buf[r_len - 1ULL].num == BI_ZERO) {
      r_len = r_len - 1ULL;
    }
  }
  /* Negate remaining normalized coefficients r[j] := 0 - r[j]. */
  scr[3].num = BI_ZERO;
  scr[3].den = BI_ONE;
  u64 j = 0ULL;
  while (j < r_len) {
    if (br_sub(pool, scr + 2, scr + 3, r_buf + j) == 0ULL) { return BREP_ERR_OOM; }
    r_buf[j].num = scr[2].num;
    r_buf[j].den = scr[2].den;
    j = j + 1ULL;
  }
  *r_len_io = r_len;
  return BREP_OK;
}

/* 8. Exact Sturm sign-variation count V(x) over a strided rational polynomial chain view.
 * scr must hold >= 4 BigRat slots (scr[0] receives eval output, scr + 1 is eval scratch).
 * Returns BREP_ERR_CERT_FAIL (6) if any lens[k] > stride, BREP_ERR_OOM (0), or BREP_OK (1). */
u64 bq_sturm_variations_rat(BiPool *pool, u64 *var_out, const BqSturmChainView *chain,
                            const BigRat *x, BigRat *scr) {
  const BigRat *coeffs = chain->coeffs;
  const u64 *lens = chain->lens;
  u64 n_polys = chain->n_polys;
  u64 stride = chain->stride;
  u64 j = 0ULL;
  while (j < n_polys) {
    if (lens[j] > stride) {
      return BREP_ERR_CERT_FAIL;
    }
    j = j + 1ULL;
  }
  u64 vars = 0ULL;
  i64 last_sgn = 0;
  u64 k = 0ULL;
  while (k < n_polys) {
    u64 lk = lens[k];
    if (bq_poly_eval_rat(pool, scr, coeffs + k * stride, lk, x, scr + 1) == BREP_ERR_OOM) {
      return BREP_ERR_OOM;
    }
    if (scr[0].num != BI_ZERO) {
      i64 s = (bi_is_neg(pool, scr[0].num) != 0ULL) ? -1 : 1;
      if (last_sgn != 0 && s != last_sgn) {
        vars = vars + 1ULL;
      }
      last_sgn = s;
    }
    k = k + 1ULL;
  }
  *var_out = vars;
  return BREP_OK;
}

/* 9. Exact midpoint bisection step on isolating bracket [lo, hi] for rational polynomial coeffs.
 * scr must hold >= 6 BigRat slots (scr[0..2] values/2/mid, scr + 3 eval scratch).
 * Returns BREP_ERR_DEGENERATE (3) if lo >= hi or same nonzero endpoint signs,
 * BQ_ISO_EXACT_ROOT (2) if P(lo)==0, P(hi)==0, or P(mid)==0 (snapping both endpoints to root),
 * BREP_OK (1) on normal halving step, or BREP_ERR_OOM (0). */
u64 bq_iso_bisect_step_rat(BiPool *pool, BigRat *lo_io, BigRat *hi_io, const BigRat *coeffs,
                           u64 len, BigRat *scr) {
  if (br_sub(pool, scr, hi_io, lo_io) == 0ULL) { return BREP_ERR_OOM; }
  if (scr[0].num == BI_ZERO || bi_is_neg(pool, scr[0].num) != 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (bq_poly_eval_rat(pool, scr, coeffs, len, lo_io, scr + 3) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  if (scr[0].num == BI_ZERO) {
    hi_io->num = lo_io->num;
    hi_io->den = lo_io->den;
    return BQ_ISO_EXACT_ROOT;
  }
  u64 slo_neg = bi_is_neg(pool, scr[0].num);
  if (bq_poly_eval_rat(pool, scr + 1, coeffs, len, hi_io, scr + 3) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  if (scr[1].num == BI_ZERO) {
    lo_io->num = hi_io->num;
    lo_io->den = hi_io->den;
    return BQ_ISO_EXACT_ROOT;
  }
  u64 shi_neg = bi_is_neg(pool, scr[1].num);
  if (slo_neg == shi_neg) {
    return BREP_ERR_DEGENERATE;
  }
  /* Compute mid = (lo + hi) / 2 into scr[2]. */
  if (br_add(pool, scr, lo_io, hi_io) == 0ULL) { return BREP_ERR_OOM; }
  scr[1].num = BI_TWO;
  scr[1].den = BI_ONE;
  if (br_div(pool, scr + 2, scr, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (bq_poly_eval_rat(pool, scr, coeffs, len, scr + 2, scr + 3) == BREP_ERR_OOM) {
    return BREP_ERR_OOM;
  }
  if (scr[0].num == BI_ZERO) {
    lo_io->num = scr[2].num;
    lo_io->den = scr[2].den;
    hi_io->num = scr[2].num;
    hi_io->den = scr[2].den;
    return BQ_ISO_EXACT_ROOT;
  }
  u64 smid_neg = bi_is_neg(pool, scr[0].num);
  if (smid_neg == slo_neg) {
    lo_io->num = scr[2].num;
    lo_io->den = scr[2].den;
  } else {
    hi_io->num = scr[2].num;
    hi_io->den = scr[2].den;
  }
  return BREP_OK;
}
"

/-- The `9` verified exact constraint-solve & Sturm isolation functions in declaration order. -/
def bqConstraintsSolveLocal_fns : List Fn :=
  [ bq_quad_sgn_rat
  , bq_solve_line_line_rat
  , bq_solve_line_circle_rat
  , bq_solve_circle_circle_rat
  , bq_eval_line_sgn_quad_rat
  , bq_poly_eval_rat
  , bq_poly_neg_rem_rat
  , bq_sturm_variations_rat
  , bq_iso_bisect_step_rat
  ]

/-- Closed `49`-function self-contained `BigInt`/`BigRat` + constraint-solve QBE module
(`0` externs, `0` exits). -/
def bqConstraintsSolveMod : Module :=
  { fns := bigNumMod.fns ++ bqConstraintsSolveLocal_fns
  , externs := []
  , exits := [] }

end

end LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
