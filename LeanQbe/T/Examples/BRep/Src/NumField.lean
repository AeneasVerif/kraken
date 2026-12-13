/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Canonical Single Real Primitive Number Field `ℚ(θ)` (`BRep/Src/NumField.lean`)

Replaces multi-extension `ca_ctx_t` for irrational CAD models (`T08` `ℚ(√2)`, `T14`
`ℚ(√2 + √3)`, `T20` `ℚ(√3)`) with a canonical single real primitive number field `ℚ(θ)` defined
by monic irreducible `min_poly ∈ ℚ[z]` + real root `theta : qqbar_t`.

* Elements are canonical reduced `fmpq_poly_t` with `deg < nf->deg` (`0` iff `length == 0` —
  **NEVER `T_UNKNOWN`**!).
* Arithmetic composes over `Flint`'s verified `fmpq_poly_{add,sub,neg,mul,rem,invmod}`.
* Exact sign `brep_nf_sgn` uses O(1) `bi_is_neg` for pure `ℚ` (`length == 1`), and adaptive
  `qqbar_refine_enclosure` + `qqbar_eval_poly_acb` + `arb_is_{positive,negative}` for `deg ≥ 1`,
  returning `BREP_ERR_BUDGET` (`2`) if `max_prec` is exhausted before separating the sign.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.NumField

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_numfield_types.h" "
#ifndef LEANQBE_BREP_NUMFIELD_TYPES_H
#define LEANQBE_BREP_NUMFIELD_TYPES_H

#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

/* Canonical single real primitive number field Q(theta) (144 bytes).
 * For pure Q: deg == 1, min_poly == z (length 2), theta == 0. */
typedef struct {
  fmpq_poly_t min_poly;  /* offset 0,   32 B: monic irreducible M_theta(z) */
  qqbar_t     theta;     /* offset 32, 104 B: primitive int poly + isolating acb_t */
  u64         deg;       /* offset 136,  8 B: [Q(theta) : Q] >= 1 */
} BrepNumField;

_Static_assert(sizeof(BrepNumField) == 144, \"BrepNumField must be 144 bytes\");
_Static_assert(offsetof(BrepNumField, min_poly) == 0, \"BrepNumField.min_poly offset\");
_Static_assert(offsetof(BrepNumField, theta) == 32, \"BrepNumField.theta offset\");
_Static_assert(offsetof(BrepNumField, deg) == 136, \"BrepNumField.deg offset\");

#endif
"

brep_c0! brepNumField "
#include \"brep_numfield_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 h);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpq_poly_is_zero(const fmpq_poly_t *p);
extern u64 fmpq_poly_equal(BiPool *pool, const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_invmod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);
extern void acb_set(acb_t *res, const acb_t *z);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);

/* 1. Exact zero predicate: reduced mod irreducible M_theta => zero iff length == 0. */
u64 brep_nf_is_zero(const fmpq_poly_t *a) {
  return fmpq_poly_is_zero(a);
}

/* 2. Exact equality predicate on canonical reduced Q(theta) elements. */
u64 brep_nf_equal(BiPool *pool, const fmpq_poly_t *a, const fmpq_poly_t *b) {
  return fmpq_poly_equal(pool, a, b);
}

/* 3. Field addition/subtraction/negation (degree strictly < nf->deg preserved!). */
u64 brep_nf_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                const fmpq_poly_t *a, const fmpq_poly_t *b) {
  return fmpq_poly_add(ctx, res, a, b);
}

u64 brep_nf_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                const fmpq_poly_t *a, const fmpq_poly_t *b) {
  return fmpq_poly_sub(ctx, res, a, b);
}

u64 brep_nf_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a) {
  return fmpq_poly_neg(ctx, res, a);
}

/* 4. Field multiplication: (a * b) mod nf->min_poly. */
u64 brep_nf_mul(FlintPolyCtx *ctx, const BrepNumField *nf, fmpq_poly_t *res,
                const fmpq_poly_t *a, const fmpq_poly_t *b) {
  if (nf->deg <= 1ULL) {
    return fmpq_poly_mul(ctx, res, a, b);
  }
  fmpq_poly_t *prod = (fmpq_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpq_poly_t));
  if ((u64)prod == 0ULL) {
    return BREP_ERR_OOM;
  }
  prod->coeffs = (u64 *)0ULL;
  prod->den = BI_ONE;
  prod->length = 0ULL;
  prod->alloc = 0ULL;
  if (fmpq_poly_mul(ctx, prod, a, b) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (prod->length <= nf->deg) {
    return fmpq_poly_set(ctx->arena, res, prod);
  }
  return fmpq_poly_rem(ctx, res, prod, &nf->min_poly);
}

/* 5. Exact field inversion: a^{-1} mod nf->min_poly (fails with DEGENERATE if a == 0). */
u64 brep_nf_inv(FlintPolyCtx *ctx, const BrepNumField *nf, fmpq_poly_t *res,
                const fmpq_poly_t *a) {
  if (fmpq_poly_is_zero(a) != 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  return fmpq_poly_invmod(ctx, res, a, &nf->min_poly);
}

/* 6. Exact certified sign of a(theta) in {-1, 0, +1}, written to *sgn_out.
 * Returns BREP_OK (1) on certified sign, BREP_ERR_OOM (0), or BREP_ERR_BUDGET (2). */
u64 brep_nf_sgn(QqbarCtx *qctx, const BrepNumField *nf, i64 *sgn_out,
                const fmpq_poly_t *a, u64 max_prec) {
  u64 len = a->length;
  if (len == 0ULL) {
    *sgn_out = 0;
    return BREP_OK;
  }
  BiPool *pool = qctx->poly->pool;
  if (len == 1ULL) {
    u64 c0 = a->coeffs[0];
    *sgn_out = (bi_is_neg(pool, c0) != 0ULL) ? -1 : 1;
    return BREP_OK;
  }
  FlintArena *arena = qctx->poly->arena;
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
"

end

end LeanQbe.T.Examples.BRep.Src.NumField
