/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Proof-Carrying RUR Root & D5 Number-Field Sign Verifier (`BRep/Query/Src/RurCheck.lean`)

100% pure-GPR (`<= 6` GPR args/fn, zero recursion, zero `malloc`, dual-arch `Amd64` + `Arm64`
`byteSem` ready) Extended C0 module verifying Rational Univariate Representation (RUR) real
semi-algebraic root certificates over squarefree possibly reducible real primitive number fields
`ℚ(θ) = ℚ[z] / (M(z))`:

* **LP64 ABI-locked structs** (`brep_rur_check_types.h`):
  - `BrepRurField` (`176 B`): `min_poly` (`fmpq_poly_t`), `theta` (`qqbar_t`), `lo`/`hi` (`BigRat`),
    `deg` (`u64`).
  - `BrepRurVarPow` (`16 B`), `BrepRurTerm` (`32 B`), `BrepRurPoly` (`16 B`),
    `BrepRurIneq` (`24 B`), `BrepRurCert` (`48 B`).
* **13 modular verified C0 functions**:
  1. `brep_rur_br_cmp`: unbudgeted exact `BigRat` comparison returning `{0=LT, 1=EQ, 2=GT, 3=OOM}`.
  2. `brep_rur_eval_fmpq_poly_rat`: exact rational evaluation `p(x) ∈ ℚ` via
     `fmpz_poly_evaluate_fmpq` + denominator scaling + `br_normalize`.
  3. `brep_rur_check_ivt`: exact IVT bracket verifier (`lo < hi ∧ M(lo)*M(hi) < 0` or
     `lo == hi ∧ M(lo) == 0`, with `deg(M) ≥ 1`).
  4. `brep_rur_d5_decide`: adaptive Arb/Acb D5 dynamic-splitting factor decision on `M = Q * D`.
  5. `brep_rur_eval_sgn`: exact adaptive Arb/Acb sign certification for `a(θ) ∈ {-1, 0, +1}`.
  6. `brep_nf_prim_sgn`: exact `ℚ(θ)` sign with modular reduction (`fmpq_poly_rem`) and D5 dynamic
     splitting (`fmpq_poly_gcd` + `fmpq_poly_divrem` + `brep_rur_d5_decide`), exact even when `M`
     is squarefree reducible.
  7. `brep_rur_mul_mod` / `brep_rur_pow_mod`: modular univariate multiplication and exponentiation.
  8. `brep_rur_compose_term_mod` / `brep_rur_compose_poly_mod`: modular sparse multivariate
     substitution `P(h_0(t), ..., h_{n-1}(t)) mod M(t)`.
  9. `brep_rur_check_eqs` / `brep_rur_check_ineqs` / `brep_rur_check_root`: full proof-carrying
     RUR root verifier returning `1` (`BREP_RUR_OK`) ONLY when IVT bracket, all modular equations,
     and all semi-algebraic inequalities hold.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Src.RurCheck

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_rur_check_types.h" "
#ifndef LEANQBE_BREP_RUR_CHECK_TYPES_H
#define LEANQBE_BREP_RUR_CHECK_TYPES_H

#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

/* Top-level RUR certificate verifier status codes. */
#define BREP_RUR_REJECT       0ULL
#define BREP_RUR_OK           1ULL
#define BREP_RUR_ERR_OOM      2ULL
#define BREP_RUR_ERR_BUDGET   3ULL

/* Semi-algebraic inequality constraint kinds (aligned with FlintIneqKind / RurIneqKind). */
#define BREP_RUR_INEQ_GT      0ULL  /* Q(h(theta)) >  0 */
#define BREP_RUR_INEQ_GE      1ULL  /* Q(h(theta)) >= 0 */
#define BREP_RUR_INEQ_NE      2ULL  /* Q(h(theta)) != 0 */

/* D5 dynamic-splitting factor decision return codes. */
#define BREP_RUR_D5_COFACTOR_ZERO 0ULL  /* factor(theta) != 0 => cofactor(theta) == 0 */
#define BREP_RUR_D5_FACTOR_ZERO   1ULL  /* cofactor(theta) != 0 => factor(theta) == 0 */
#define BREP_RUR_D5_BUDGET        2ULL  /* max_prec exhausted */
#define BREP_RUR_D5_OOM           3ULL  /* arena or BiPool OOM */

/* Rational comparison return codes for brep_rur_br_cmp. */
#define BREP_RUR_CMP_LT       0ULL
#define BREP_RUR_CMP_EQ       1ULL
#define BREP_RUR_CMP_GT       2ULL
#define BREP_RUR_CMP_OOM      3ULL

/* Primitive/squarefree real number field Q(theta) = Q[z]/(M(z)) with rational IVT bracket
 * [lo, hi] (176 bytes, LP64-locked). */
typedef struct {
  fmpq_poly_t min_poly;  /* offset 0,   32 B: monic squarefree M(z), deg >= 1 */
  qqbar_t     theta;     /* offset 32, 104 B: primitive int poly + isolating acb_t */
  BigRat      lo;        /* offset 136, 16 B: rational IVT lower endpoint */
  BigRat      hi;        /* offset 152, 16 B: rational IVT upper endpoint */
  u64         deg;       /* offset 168,  8 B: deg(M) >= 1 (min_poly.length == deg + 1) */
} BrepRurField;

_Static_assert(sizeof(BrepRurField) == 176, \"BrepRurField must be 176 bytes\");
_Static_assert(offsetof(BrepRurField, min_poly) == 0, \"BrepRurField.min_poly offset\");
_Static_assert(offsetof(BrepRurField, theta) == 32, \"BrepRurField.theta offset\");
_Static_assert(offsetof(BrepRurField, lo) == 136, \"BrepRurField.lo offset\");
_Static_assert(offsetof(BrepRurField, hi) == 152, \"BrepRurField.hi offset\");
_Static_assert(offsetof(BrepRurField, deg) == 168, \"BrepRurField.deg offset\");

/* Sparse monomial factor x_{var_idx}^exp (16 bytes, LP64-locked). */
typedef struct {
  u64 var_idx;  /* offset 0, 8 B: variable index < nvars */
  u64 exp;      /* offset 8, 8 B: natural exponent */
} BrepRurVarPow;

_Static_assert(sizeof(BrepRurVarPow) == 16, \"BrepRurVarPow must be 16 bytes\");
_Static_assert(offsetof(BrepRurVarPow, var_idx) == 0, \"BrepRurVarPow.var_idx offset\");
_Static_assert(offsetof(BrepRurVarPow, exp) == 8, \"BrepRurVarPow.exp offset\");

/* Sparse rational multivariate term coeff * prod x_{var_idx}^exp (32 bytes, LP64-locked). */
typedef struct {
  BigRat               coeff;   /* offset 0,  16 B: exact rational coefficient */
  const BrepRurVarPow *exps;    /* offset 16,  8 B: array of n_exps variable powers */
  u64                  n_exps;  /* offset 24,  8 B: number of variable powers */
} BrepRurTerm;

_Static_assert(sizeof(BrepRurTerm) == 32, \"BrepRurTerm must be 32 bytes\");
_Static_assert(offsetof(BrepRurTerm, coeff) == 0, \"BrepRurTerm.coeff offset\");
_Static_assert(offsetof(BrepRurTerm, exps) == 16, \"BrepRurTerm.exps offset\");
_Static_assert(offsetof(BrepRurTerm, n_exps) == 24, \"BrepRurTerm.n_exps offset\");

/* Sparse multivariate polynomial over Q (16 bytes, LP64-locked). */
typedef struct {
  const BrepRurTerm *terms;    /* offset 0, 8 B: array of n_terms terms */
  u64                n_terms;  /* offset 8, 8 B: number of terms */
} BrepRurPoly;

_Static_assert(sizeof(BrepRurPoly) == 16, \"BrepRurPoly must be 16 bytes\");
_Static_assert(offsetof(BrepRurPoly, terms) == 0, \"BrepRurPoly.terms offset\");
_Static_assert(offsetof(BrepRurPoly, n_terms) == 8, \"BrepRurPoly.n_terms offset\");

/* Semi-algebraic inequality constraint (poly, kind) (24 bytes, LP64-locked). */
typedef struct {
  BrepRurPoly poly;  /* offset 0,  16 B: multivariate polynomial Q_m */
  u64         kind;  /* offset 16,  8 B: BREP_RUR_INEQ_{GT,GE,NE} */
} BrepRurIneq;

_Static_assert(sizeof(BrepRurIneq) == 24, \"BrepRurIneq must be 24 bytes\");
_Static_assert(offsetof(BrepRurIneq, poly) == 0, \"BrepRurIneq.poly offset\");
_Static_assert(offsetof(BrepRurIneq, kind) == 16, \"BrepRurIneq.kind offset\");

/* Proof-carrying RUR root certificate bundle (48 bytes, LP64-locked). */
typedef struct {
  const BrepRurPoly *eqs;     /* offset 0,  8 B: equation polynomials F_0..F_{n_eqs-1} */
  u64                n_eqs;   /* offset 8,  8 B: number of equations */
  const BrepRurIneq *ineqs;   /* offset 16, 8 B: inequalities (Q_m, kind) */
  u64                n_ineqs; /* offset 24, 8 B: number of inequalities */
  const fmpq_poly_t *coords;  /* offset 32, 8 B: RUR coordinates h_0..h_{nvars-1} */
  u64                nvars;   /* offset 40, 8 B: number of variables */
} BrepRurCert;

_Static_assert(sizeof(BrepRurCert) == 48, \"BrepRurCert must be 48 bytes\");
_Static_assert(offsetof(BrepRurCert, eqs) == 0, \"BrepRurCert.eqs offset\");
_Static_assert(offsetof(BrepRurCert, n_eqs) == 8, \"BrepRurCert.n_eqs offset\");
_Static_assert(offsetof(BrepRurCert, ineqs) == 16, \"BrepRurCert.ineqs offset\");
_Static_assert(offsetof(BrepRurCert, n_ineqs) == 24, \"BrepRurCert.n_ineqs offset\");
_Static_assert(offsetof(BrepRurCert, coords) == 32, \"BrepRurCert.coords offset\");
_Static_assert(offsetof(BrepRurCert, nvars) == 40, \"BrepRurCert.nvars offset\");

#endif
"

brep_c0! brepRurCheck "
#include \"brep_rur_check_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 h);
extern u64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 br_from_i64(BiPool *pool, BigRat *out, i64 x);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                   const fmpz_poly_t *p, const BigRat *x);
extern fmpq_poly_t *fmpq_poly_alloc_temp(FlintArena *arena, u64 cap);
extern void fmpq_poly_zero(fmpq_poly_t *p);
extern u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p);
extern u64 fmpq_poly_is_zero(const fmpq_poly_t *p);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_divrem(FlintPolyCtx *ctx, fmpq_poly_t *q, fmpq_poly_t *r,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_xgcd(FlintPolyCtx *ctx, fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t,
                          const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_scale_frac(BiPool *pool, fmpq_poly_t *p, u64 num, u64 den);
extern void acb_set(acb_t *res, const acb_t *z);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);

/* 1. Unbudgeted exact rational comparison returning LT(0), EQ(1), GT(2), or OOM(3). */
u64 brep_rur_br_cmp(BiPool *pool, const BigRat *a, const BigRat *b) {
  u64 lhs = bi_mul(pool, a->num, b->den);
  if (lhs == 0ULL) {
    return BREP_RUR_CMP_OOM;
  }
  u64 rhs = bi_mul(pool, b->num, a->den);
  if (rhs == 0ULL) {
    return BREP_RUR_CMP_OOM;
  }
  i64 c = (i64)bi_cmp(pool, lhs, rhs);
  if (c < 0) {
    return BREP_RUR_CMP_LT;
  }
  if (c == 0) {
    return BREP_RUR_CMP_EQ;
  }
  return BREP_RUR_CMP_GT;
}

/* 2. Exact rational evaluation out = p(x) for canonical fmpq_poly_t p and BigRat x.
 * Returns 1ULL on success, 0ULL on OOM. */
u64 brep_rur_eval_fmpq_poly_rat(FlintPolyCtx *ctx, BigRat *out,
                                const fmpq_poly_t *p, const BigRat *x) {
  BiPool *pool = ctx->pool;
  u64 len = p->length;
  if (len == 0ULL) {
    return br_from_i64(pool, out, 0);
  }
  fmpz_poly_t *view = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  if ((u64)view == 0ULL) {
    return 0ULL;
  }
  view->coeffs = p->coeffs;
  view->length = len;
  view->alloc = p->alloc;
  if (fmpz_poly_evaluate_fmpq(pool, out, view, x) == 0ULL) {
    return 0ULL;
  }
  u64 num = out->num;
  u64 d0 = out->den;
  u64 den = bi_mul(pool, d0, p->den);
  if (den == 0ULL) {
    return 0ULL;
  }
  return br_normalize(pool, out, num, den);
}

/* 3. Exact IVT bracket check for BrepRurField:
 * validates deg >= 1, min_poly.length == deg + 1, and either
 * (lo == hi && M(lo) == 0) or (lo < hi && M(lo) * M(hi) < 0).
 * Returns BREP_RUR_OK (1), BREP_RUR_REJECT (0), or BREP_RUR_ERR_OOM (2). */
u64 brep_rur_check_ivt(FlintPolyCtx *ctx, const BrepRurField *nf) {
  u64 d = nf->deg;
  u64 mlen = nf->min_poly.length;
  if (d < 1ULL || mlen < 2ULL || mlen != d + 1ULL) {
    return BREP_RUR_REJECT;
  }
  u64 cmp = brep_rur_br_cmp(ctx->pool, &nf->lo, &nf->hi);
  if (cmp == BREP_RUR_CMP_OOM) {
    return BREP_RUR_ERR_OOM;
  }
  if (cmp == BREP_RUR_CMP_GT) {
    return BREP_RUR_REJECT;
  }
  BigRat *v_lo = (BigRat *)fmpz_poly_arena_alloc(ctx->arena, sizeof(BigRat));
  if ((u64)v_lo == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  if (brep_rur_eval_fmpq_poly_rat(ctx, v_lo, &nf->min_poly, &nf->lo) == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  if (cmp == BREP_RUR_CMP_EQ) {
    if (v_lo->num == BI_ZERO) {
      return BREP_RUR_OK;
    }
    return BREP_RUR_REJECT;
  }
  if (v_lo->num == BI_ZERO) {
    return BREP_RUR_REJECT;
  }
  BigRat *v_hi = (BigRat *)fmpz_poly_arena_alloc(ctx->arena, sizeof(BigRat));
  if ((u64)v_hi == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  if (brep_rur_eval_fmpq_poly_rat(ctx, v_hi, &nf->min_poly, &nf->hi) == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  if (v_hi->num == BI_ZERO) {
    return BREP_RUR_REJECT;
  }
  BiPool *pool = ctx->pool;
  u64 neg_lo = bi_is_neg(pool, v_lo->num);
  u64 neg_hi = bi_is_neg(pool, v_hi->num);
  if (neg_lo != neg_hi) {
    return BREP_RUR_OK;
  }
  return BREP_RUR_REJECT;
}

/* 4. Adaptive Arb/Acb D5 dynamic-splitting factor decision on M = cofactor * factor:
 * Returns COFACTOR_ZERO (0) if factor(theta) != 0, FACTOR_ZERO (1) if cofactor(theta) != 0,
 * BUDGET (2) if max_prec exhausted, or OOM (3). */
u64 brep_rur_d5_decide(QqbarCtx *qctx, const BrepRurField *nf,
                       const fmpq_poly_t *factor, const fmpq_poly_t *cofactor,
                       u64 max_prec) {
  FlintPolyCtx *pctx = qctx->poly;
  BiPool *pool = pctx->pool;
  FlintArena *arena = pctx->arena;
  fmpz_poly_t *g_view = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *q_view = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  acb_t *enc = (acb_t *)fmpz_poly_arena_alloc(arena, sizeof(acb_t));
  acb_t *ev = (acb_t *)fmpz_poly_arena_alloc(arena, sizeof(acb_t));
  if ((u64)g_view == 0ULL || (u64)q_view == 0ULL ||
      (u64)enc == 0ULL || (u64)ev == 0ULL) {
    return BREP_RUR_D5_OOM;
  }
  g_view->coeffs = factor->coeffs;
  g_view->length = factor->length;
  g_view->alloc = factor->alloc;
  q_view->coeffs = cofactor->coeffs;
  q_view->length = cofactor->length;
  q_view->alloc = cofactor->alloc;
  acb_set(enc, &nf->theta.enclosure);
  u64 prec = 64ULL;
  u64 lim = (max_prec < 64ULL) ? 64ULL : max_prec;
  if (lim > 0x4000000000000000ULL) {
    lim = 0x4000000000000000ULL;
  }
  while (prec <= lim) {
    if (qqbar_eval_poly_acb(qctx->arb, ev, g_view, enc, prec) == 0ULL) {
      return BREP_RUR_D5_OOM;
    }
    if (arb_is_positive(pool, &ev->real) != 0ULL) {
      return BREP_RUR_D5_COFACTOR_ZERO;
    }
    if (arb_is_negative(pool, &ev->real) != 0ULL) {
      return BREP_RUR_D5_COFACTOR_ZERO;
    }
    if (qqbar_eval_poly_acb(qctx->arb, ev, q_view, enc, prec) == 0ULL) {
      return BREP_RUR_D5_OOM;
    }
    if (arb_is_positive(pool, &ev->real) != 0ULL) {
      return BREP_RUR_D5_FACTOR_ZERO;
    }
    if (arb_is_negative(pool, &ev->real) != 0ULL) {
      return BREP_RUR_D5_FACTOR_ZERO;
    }
    if (prec > (lim >> 1ULL)) {
      return BREP_RUR_D5_BUDGET;
    }
    prec = prec << 1ULL;
    if (qqbar_refine_enclosure(qctx->arb, enc, &nf->theta.poly, prec) == 0ULL) {
      return BREP_RUR_D5_OOM;
    }
  }
  return BREP_RUR_D5_BUDGET;
}

/* 5. Certified adaptive Arb/Acb sign evaluator for a(theta) in {-1, 0, +1}.
 * Returns BREP_OK (1) on certified sign, BREP_ERR_OOM (0), or BREP_ERR_BUDGET (2). */
u64 brep_rur_eval_sgn(QqbarCtx *qctx, const BrepRurField *nf, i64 *sgn_out,
                      const fmpq_poly_t *a, u64 max_prec) {
  u64 len = a->length;
  if (len == 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  FlintPolyCtx *pctx = qctx->poly;
  BiPool *pool = pctx->pool;
  if (len == 1ULL) {
    u64 c0 = a->coeffs[0];
    *sgn_out = (bi_is_neg(pool, c0) != 0ULL) ? -1 : 1;
    return BREP_OK;
  }
  FlintArena *arena = pctx->arena;
  fmpz_poly_t *num_view = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  acb_t *enc = (acb_t *)fmpz_poly_arena_alloc(arena, sizeof(acb_t));
  acb_t *ev = (acb_t *)fmpz_poly_arena_alloc(arena, sizeof(acb_t));
  if ((u64)num_view == 0ULL || (u64)enc == 0ULL || (u64)ev == 0ULL) {
    return BREP_ERR_OOM;
  }
  num_view->coeffs = a->coeffs;
  num_view->length = len;
  num_view->alloc = a->alloc;
  acb_set(enc, &nf->theta.enclosure);
  u64 prec = 64ULL;
  u64 lim = (max_prec < 64ULL) ? 64ULL : max_prec;
  if (lim > 0x4000000000000000ULL) {
    lim = 0x4000000000000000ULL;
  }
  while (prec <= lim) {
    if (qqbar_eval_poly_acb(qctx->arb, ev, num_view, enc, prec) == 0ULL) {
      return BREP_ERR_OOM;
    }
    if (arb_is_positive(pool, &ev->real) != 0ULL) {
      *sgn_out = 1;
      return BREP_OK;
    }
    if (arb_is_negative(pool, &ev->real) != 0ULL) {
      *sgn_out = -1;
      return BREP_OK;
    }
    if (prec > (lim >> 1ULL)) {
      return BREP_ERR_BUDGET;
    }
    prec = prec << 1ULL;
    if (qqbar_refine_enclosure(qctx->arb, enc, &nf->theta.poly, prec) == 0ULL) {
      return BREP_ERR_OOM;
    }
  }
  return BREP_ERR_BUDGET;
}

/* 6. Exact Q(theta) sign with modular reduction and D5 dynamic splitting over squarefree
 * (possibly reducible) M(z). Returns BREP_OK (1), BREP_ERR_OOM (0), or BREP_ERR_BUDGET (2). */
u64 brep_nf_prim_sgn(QqbarCtx *qctx, const BrepRurField *nf, i64 *sgn_out,
                     const fmpq_poly_t *g, u64 max_prec) {
  FlintPolyCtx *pctx = qctx->poly;
  FlintArena *arena = pctx->arena;
  u64 mlen = nf->min_poly.length;
  fmpq_poly_t *r = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)r == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_rem(pctx, r, g, &nf->min_poly) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_is_zero(r) != 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  if (r->length <= 1ULL) {
    return brep_rur_eval_sgn(qctx, nf, sgn_out, r, max_prec);
  }
  fmpq_poly_t *d = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)d == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_xgcd(pctx, d, (fmpq_poly_t *)0ULL, (fmpq_poly_t *)0ULL,
                     r, &nf->min_poly) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (d->length >= mlen) {
    *sgn_out = 0;
    return BREP_OK;
  }
  if (d->length <= 1ULL) {
    return brep_rur_eval_sgn(qctx, nf, sgn_out, r, max_prec);
  }
  fmpq_poly_t *q = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)q == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_divrem(pctx, q, (fmpq_poly_t *)0ULL, &nf->min_poly, d) == 0ULL) {
    return BREP_ERR_OOM;
  }
  u64 d5 = brep_rur_d5_decide(qctx, nf, d, q, max_prec);
  if (d5 == BREP_RUR_D5_FACTOR_ZERO) {
    *sgn_out = 0;
    return BREP_OK;
  }
  if (d5 == BREP_RUR_D5_BUDGET) {
    return BREP_ERR_BUDGET;
  }
  if (d5 != BREP_RUR_D5_COFACTOR_ZERO) {
    return BREP_ERR_OOM;
  }
  return brep_rur_eval_sgn(qctx, nf, sgn_out, r, max_prec);
}

/* 7. Modular univariate polynomial multiplication: res = (a * b) mod mod.
 * Returns 1ULL on success, 0ULL on OOM. */
u64 brep_rur_mul_mod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                     const fmpq_poly_t *a, const fmpq_poly_t *b,
                     const fmpq_poly_t *mod) {
  u64 cap = a->length + b->length + 1ULL;
  fmpq_poly_t *prod = fmpq_poly_alloc_temp(ctx->arena, cap);
  if ((u64)prod == 0ULL) {
    return 0ULL;
  }
  if (fmpq_poly_mul(ctx, prod, a, b) == 0ULL) {
    return 0ULL;
  }
  return fmpq_poly_rem(ctx, res, prod, mod);
}

/* 8. Modular univariate polynomial exponentiation: res = base^exp mod mod (deg(mod) >= 1).
 * Returns 1ULL on success, 0ULL on OOM. */
u64 brep_rur_pow_mod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                     const fmpq_poly_t *base, u64 exp,
                     const fmpq_poly_t *mod) {
  FlintArena *arena = ctx->arena;
  if (fmpq_poly_one(arena, res) == 0ULL) {
    return 0ULL;
  }
  fmpq_poly_t *tmp = fmpq_poly_alloc_temp(arena, mod->length);
  if ((u64)tmp == 0ULL) {
    return 0ULL;
  }
  u64 k = 0ULL;
  while (k < exp) {
    if (brep_rur_mul_mod(ctx, tmp, res, base, mod) == 0ULL) {
      return 0ULL;
    }
    if (fmpq_poly_set(arena, res, tmp) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  return 1ULL;
}

/* 9. Evaluate one sparse term coeff * prod_k coords[v_k]^{e_k} mod mod.
 * Returns 1ULL on success, 0ULL on OOM, 2ULL if a var_idx >= nvars. */
u64 brep_rur_compose_term_mod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                              const BrepRurTerm *term, const fmpq_poly_t *coords,
                              u64 nvars, const fmpq_poly_t *mod) {
  FlintArena *arena = ctx->arena;
  if (fmpq_poly_one(arena, res) == 0ULL) {
    return 0ULL;
  }
  u64 mlen = mod->length;
  fmpq_poly_t *pw = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)pw == 0ULL) {
    return 0ULL;
  }
  fmpq_poly_t *prod = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)prod == 0ULL) {
    return 0ULL;
  }
  const BrepRurVarPow *exps = term->exps;
  u64 n_exps = term->n_exps;
  u64 k = 0ULL;
  while (k < n_exps) {
    u64 v = exps[k].var_idx;
    u64 e = exps[k].exp;
    if (v >= nvars) {
      return 2ULL;
    }
    if (brep_rur_pow_mod(ctx, pw, coords + v, e, mod) == 0ULL) {
      return 0ULL;
    }
    if (brep_rur_mul_mod(ctx, prod, res, pw, mod) == 0ULL) {
      return 0ULL;
    }
    if (fmpq_poly_set(arena, res, prod) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  if (fmpq_poly_scale_frac(ctx->pool, res, term->coeff.num, term->coeff.den) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* 10. Evaluate sparse multivariate polynomial poly(coords[0..nvars-1]) mod mod.
 * Returns 1ULL on success, 0ULL on OOM, 2ULL if a var_idx >= nvars. */
u64 brep_rur_compose_poly_mod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                              const BrepRurPoly *poly, const fmpq_poly_t *coords,
                              u64 nvars, const fmpq_poly_t *mod) {
  FlintArena *arena = ctx->arena;
  fmpq_poly_zero(res);
  u64 mlen = mod->length;
  fmpq_poly_t *term_val = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)term_val == 0ULL) {
    return 0ULL;
  }
  fmpq_poly_t *sum = fmpq_poly_alloc_temp(arena, mlen);
  if ((u64)sum == 0ULL) {
    return 0ULL;
  }
  const BrepRurTerm *terms = poly->terms;
  u64 n_terms = poly->n_terms;
  u64 k = 0ULL;
  while (k < n_terms) {
    u64 trc = brep_rur_compose_term_mod(ctx, term_val, terms + k, coords, nvars, mod);
    if (trc != 1ULL) {
      return trc;
    }
    if (fmpq_poly_add(ctx, sum, res, term_val) == 0ULL) {
      return 0ULL;
    }
    if (fmpq_poly_set(arena, res, sum) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  return 1ULL;
}

/* 11. Check all multivariate polynomial equations F_j(h(t)) == 0 (mod M(t)).
 * Returns BREP_RUR_OK (1), BREP_RUR_REJECT (0), or BREP_RUR_ERR_OOM (2). */
u64 brep_rur_check_eqs(FlintPolyCtx *ctx, const BrepRurField *nf, const BrepRurCert *cert) {
  fmpq_poly_t *rem = fmpq_poly_alloc_temp(ctx->arena, nf->min_poly.length);
  if ((u64)rem == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  const BrepRurPoly *eqs = cert->eqs;
  u64 n_eqs = cert->n_eqs;
  const fmpq_poly_t *coords = cert->coords;
  u64 nvars = cert->nvars;
  u64 j = 0ULL;
  while (j < n_eqs) {
    u64 crc = brep_rur_compose_poly_mod(ctx, rem, eqs + j, coords, nvars, &nf->min_poly);
    if (crc == 0ULL) {
      return BREP_RUR_ERR_OOM;
    }
    if (crc != 1ULL) {
      return BREP_RUR_REJECT;
    }
    if (fmpq_poly_is_zero(rem) == 0ULL) {
      return BREP_RUR_REJECT;
    }
    j = j + 1ULL;
  }
  return BREP_RUR_OK;
}

/* 12. Check all semi-algebraic inequalities Q_m(h(theta)) {>, >=, !=} 0 via brep_nf_prim_sgn.
 * Returns BREP_RUR_OK (1), BREP_RUR_REJECT (0), BREP_RUR_ERR_OOM (2), or BREP_RUR_ERR_BUDGET (3).
 */
u64 brep_rur_check_ineqs(QqbarCtx *qctx, const BrepRurField *nf,
                         const BrepRurCert *cert, u64 max_prec) {
  FlintArena *arena = qctx->poly->arena;
  fmpq_poly_t *rem = fmpq_poly_alloc_temp(arena, nf->min_poly.length);
  if ((u64)rem == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  i64 *sgn_box = (i64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  if ((u64)sgn_box == 0ULL) {
    return BREP_RUR_ERR_OOM;
  }
  const BrepRurIneq *ineqs = cert->ineqs;
  u64 n_ineqs = cert->n_ineqs;
  const fmpq_poly_t *coords = cert->coords;
  u64 nvars = cert->nvars;
  u64 k = 0ULL;
  while (k < n_ineqs) {
    u64 crc = brep_rur_compose_poly_mod(qctx->poly, rem, &ineqs[k].poly,
                                        coords, nvars, &nf->min_poly);
    if (crc == 0ULL) {
      return BREP_RUR_ERR_OOM;
    }
    if (crc != 1ULL) {
      return BREP_RUR_REJECT;
    }
    u64 src = brep_nf_prim_sgn(qctx, nf, sgn_box, rem, max_prec);
    if (src == BREP_ERR_OOM) {
      return BREP_RUR_ERR_OOM;
    }
    if (src != BREP_OK) {
      return BREP_RUR_ERR_BUDGET;
    }
    i64 sgn = *sgn_box;
    u64 kind = ineqs[k].kind;
    if (kind == BREP_RUR_INEQ_GT) {
      if (sgn != 1) {
        return BREP_RUR_REJECT;
      }
    } else if (kind == BREP_RUR_INEQ_GE) {
      if (sgn < 0) {
        return BREP_RUR_REJECT;
      }
    } else if (kind == BREP_RUR_INEQ_NE) {
      if (sgn == 0) {
        return BREP_RUR_REJECT;
      }
    } else {
      return BREP_RUR_REJECT;
    }
    k = k + 1ULL;
  }
  return BREP_RUR_OK;
}

/* 13. Top-level proof-carrying RUR root verifier:
 * (i)   exact IVT root bracket check via brep_rur_check_ivt,
 * (ii)  every equation F_j(h(t)) == 0 (mod M(t)) via brep_rur_check_eqs,
 * (iii) every inequality Q_m(h(theta)) {>, >=, !=} 0 via brep_rur_check_ineqs.
 * Returns BREP_RUR_OK (1) ONLY when all checks succeed, BREP_RUR_REJECT (0) on failure,
 * BREP_RUR_ERR_OOM (2), or BREP_RUR_ERR_BUDGET (3). */
u64 brep_rur_check_root(QqbarCtx *qctx, const BrepRurField *nf,
                        const BrepRurCert *cert, u64 max_prec) {
  FlintPolyCtx *pctx = qctx->poly;
  u64 ivt_rc = brep_rur_check_ivt(pctx, nf);
  if (ivt_rc != BREP_RUR_OK) {
    return ivt_rc;
  }
  u64 eq_rc = brep_rur_check_eqs(pctx, nf, cert);
  if (eq_rc != BREP_RUR_OK) {
    return eq_rc;
  }
  return brep_rur_check_ineqs(qctx, nf, cert, max_prec);
}
"

end

end LeanQbe.T.Examples.BRep.Query.Src.RurCheck
