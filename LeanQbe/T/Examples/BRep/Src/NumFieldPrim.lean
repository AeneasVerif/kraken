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
# Generalized Real Primitive Number Field `BREP_NF_PRIMITIVE` + D5 Dynamic Splitting
  (`BRep/Src/NumFieldPrim.lean`)

Generalizes `BRep/Src/NumField.lean` from irreducible `M_θ(z)` to arbitrary-degree
(`1 <= deg <= 16`) squarefree **possibly reducible** `M(z) ∈ ℚ[z]` with distinguished real root
`theta : qqbar_t` and **D5 dynamic splitting** (`BREP_NF_PRIMITIVE` v0.2):

1. `brep_nfp_check_deg`: validates `1 <= nf->deg <= 16` and `nf->min_poly.length == nf->deg + 1`.
2. `brep_nfp_reduce`: exact modular reduction `a mod M` preserving `evalNumFieldElem F`.
3. `brep_nfp_add` / `brep_nfp_sub` / `brep_nfp_neg` / `brep_nfp_mul`: arbitrary-degree `1..16`
   ring operations modulo `nf->min_poly` (valid even when `M` is reducible!).
4. `brep_nfp_d5_decide_factor`: certified Arb/Acb adaptive factor decision on `M = G * Q`
   returning `0` (`BREP_D5_COFACTOR_ZERO`: `Q(θ) = 0`), `1` (`BREP_D5_FACTOR_ZERO`: `G(θ) = 0`),
   `2` (`BREP_D5_BUDGET`), or `3` (`BREP_D5_OOM`).
5. `brep_nfp_eval_sgn`: adaptive Arb/Acb certified sign evaluation (`0` for `len = 0`, O(1)
   `bi_is_neg` for `len = 1`, adaptive ball refinement for `len >= 2`).
6. `brep_nfp_d5_inv`: **D5 Dynamic-Splitting Inverse** using `fmpq_poly_xgcd`, exact cofactor
   `Q = M / G` (`fmpq_poly_divrem`), `brep_nfp_d5_decide_factor`, and cofactor modular inversion.
7. `brep_nfp_d5_sgn`: **D5 Dynamic-Splitting Exact Sign** certifying `a(θ) = 0` via `gcd(a, M)` +
   D5 factor decision even when `a ≠ 0 mod M`, then separating nonzero `±1` via `brep_nfp_eval_sgn`.

All `10` functions have `<= 5` GPR arguments, zero recursion, zero exits, and call only verified
FLINT `BigNum` / `fmpq_poly` / `Arb` / `Acb` / `qqbar` primitives.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.NumFieldPrim

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_numfield_prim_types.h" "
#ifndef LEANQBE_BREP_NUMFIELD_PRIM_TYPES_H
#define LEANQBE_BREP_NUMFIELD_PRIM_TYPES_H

#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

/* Maximum supported primitive field degree for BREP_NF_PRIMITIVE (v0.2). */
#define BREP_NF_PRIM_MAX_DEG   16ULL

/* D5 dynamic-splitting factor decision return codes. */
#define BREP_D5_COFACTOR_ZERO  0ULL  /* G(theta) != 0 => Q(theta) == 0 (split onto Q = M/G) */
#define BREP_D5_FACTOR_ZERO    1ULL  /* Q(theta) != 0 => G(theta) == 0 (split onto G)       */
#define BREP_D5_BUDGET         2ULL  /* max_prec exhausted before separating G or Q from 0  */
#define BREP_D5_OOM            3ULL  /* arena or BigInt pool OOM                            */

/* Zero-division error code (aligned with BREP_ERR_DEGENERATE). */
#define BREP_ERR_ZERO_DIV      BREP_ERR_DEGENERATE

/* Generalized single real primitive number field Q(theta) = Q[z]/(M(z))
 * where M(z) is monic, squarefree (possibly reducible), 1 <= deg <= 16,
 * and theta is a distinguished real root of M(z) (144 bytes, LP64-locked). */
typedef struct {
  fmpq_poly_t min_poly;  /* offset 0,   32 B: monic squarefree M(z), 1 <= deg <= 16 */
  qqbar_t     theta;     /* offset 32, 104 B: primitive int poly + isolating acb_t */
  u64         deg;       /* offset 136,  8 B: deg(M) in [1, 16] */
} BrepNumFieldPrim;

_Static_assert(sizeof(BrepNumFieldPrim) == 144, \"BrepNumFieldPrim must be 144 bytes\");
_Static_assert(offsetof(BrepNumFieldPrim, min_poly) == 0, \"BrepNumFieldPrim.min_poly offset\");
_Static_assert(offsetof(BrepNumFieldPrim, theta) == 32, \"BrepNumFieldPrim.theta offset\");
_Static_assert(offsetof(BrepNumFieldPrim, deg) == 136, \"BrepNumFieldPrim.deg offset\");

#endif
"

brep_c0! brepNumFieldPrim "
#include \"brep_numfield_prim_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 h);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern fmpq_poly_t *fmpq_poly_alloc_temp(FlintArena *arena, u64 cap);
extern u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_divrem(FlintPolyCtx *ctx, fmpq_poly_t *q, fmpq_poly_t *r,
                            const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);
extern u64 fmpq_poly_xgcd(FlintPolyCtx *ctx, fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t,
                          const fmpq_poly_t *a, const fmpq_poly_t *b);
extern void acb_set(acb_t *res, const acb_t *z);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);

/* 1. Validate 1 <= nf->deg <= 16 and nf->min_poly.length == nf->deg + 1. */
u64 brep_nfp_check_deg(const BrepNumFieldPrim *nf) {
  u64 d = nf->deg;
  if (d < 1ULL || d > BREP_NF_PRIM_MAX_DEG) {
    return 0ULL;
  }
  if (nf->min_poly.length != d + 1ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* 2. Exact modular reduction: a mod nf->min_poly, preserving evalNumFieldElem F. */
u64 brep_nfp_reduce(FlintPolyCtx *ctx, fmpq_poly_t *res,
                    const fmpq_poly_t *a, const BrepNumFieldPrim *nf) {
  if (a->length <= nf->deg) {
    return fmpq_poly_set(ctx->arena, res, a);
  }
  return fmpq_poly_rem(ctx, res, a, &nf->min_poly);
}

/* 3. Ring addition (preserves deg < nf->deg and evalNumFieldElem F). */
u64 brep_nfp_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                 const fmpq_poly_t *a, const fmpq_poly_t *b) {
  return fmpq_poly_add(ctx, res, a, b);
}

/* 4. Ring subtraction (preserves deg < nf->deg and evalNumFieldElem F). */
u64 brep_nfp_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                 const fmpq_poly_t *a, const fmpq_poly_t *b) {
  return fmpq_poly_sub(ctx, res, a, b);
}

/* 5. Ring negation (preserves deg < nf->deg and evalNumFieldElem F). */
u64 brep_nfp_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a) {
  return fmpq_poly_neg(ctx, res, a);
}

/* 6. Arbitrary-degree (1 <= deg <= 16) modular multiplication: (a * b) mod nf->min_poly. */
u64 brep_nfp_mul(FlintPolyCtx *ctx, const BrepNumFieldPrim *nf, fmpq_poly_t *res,
                 const fmpq_poly_t *a, const fmpq_poly_t *b) {
  u64 d = nf->deg;
  if (d <= 1ULL) {
    return fmpq_poly_mul(ctx, res, a, b);
  }
  fmpq_poly_t *prod = fmpq_poly_alloc_temp(ctx->arena, d + d);
  if ((u64)prod == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_mul(ctx, prod, a, b) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (prod->length <= d) {
    return fmpq_poly_set(ctx->arena, res, prod);
  }
  return fmpq_poly_rem(ctx, res, prod, &nf->min_poly);
}

/* 7. D5 dynamic-splitting factor decision for M = factor * cofactor (M(theta) = 0).
 *   Returns BREP_D5_COFACTOR_ZERO (0) when factor(theta) != 0  (=> cofactor(theta) == 0),
 *           BREP_D5_FACTOR_ZERO   (1) when cofactor(theta) != 0 (=> factor(theta) == 0),
 *           BREP_D5_BUDGET        (2) if max_prec is exhausted,
 *           BREP_D5_OOM           (3) on arena or BigInt pool OOM. */
u64 brep_nfp_d5_decide_factor(QqbarCtx *qctx, const BrepNumFieldPrim *nf,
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
    return BREP_D5_OOM;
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
      return BREP_D5_OOM;
    }
    if (arb_is_positive(pool, &ev->real) != 0ULL) {
      return BREP_D5_COFACTOR_ZERO;
    }
    if (arb_is_negative(pool, &ev->real) != 0ULL) {
      return BREP_D5_COFACTOR_ZERO;
    }
    if (qqbar_eval_poly_acb(qctx->arb, ev, q_view, enc, prec) == 0ULL) {
      return BREP_D5_OOM;
    }
    if (arb_is_positive(pool, &ev->real) != 0ULL) {
      return BREP_D5_FACTOR_ZERO;
    }
    if (arb_is_negative(pool, &ev->real) != 0ULL) {
      return BREP_D5_FACTOR_ZERO;
    }
    if (prec > (lim >> 1ULL)) {
      return BREP_D5_BUDGET;
    }
    prec = prec << 1ULL;
    if (qqbar_refine_enclosure(qctx->arb, enc, &nf->theta.poly, prec) == 0ULL) {
      return BREP_D5_OOM;
    }
  }
  return BREP_D5_BUDGET;
}

/* 8. Certified adaptive Arb/Acb sign evaluator for a(theta) in {-1, 0, +1}.
 * Returns BREP_OK (1) on certified sign, BREP_ERR_OOM (0), or BREP_ERR_BUDGET (2). */
u64 brep_nfp_eval_sgn(QqbarCtx *qctx, const BrepNumFieldPrim *nf, i64 *sgn_out,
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

/* 9. D5 Dynamic-Splitting Inverse for squarefree possibly reducible M(z).
 * Returns BREP_OK (1) with a(theta)*res(theta) == 1, BREP_ERR_ZERO_DIV (3) certifying
 * a(theta) == 0, BREP_ERR_BUDGET (2), or BREP_ERR_OOM (0). */
u64 brep_nfp_d5_inv(QqbarCtx *qctx, const BrepNumFieldPrim *nf, fmpq_poly_t *res,
                    const fmpq_poly_t *a, u64 max_prec) {
  if (a->length == 0ULL) {
    return BREP_ERR_ZERO_DIV;
  }
  FlintPolyCtx *pctx = qctx->poly;
  FlintArena *arena = pctx->arena;
  u64 deg = nf->deg;
  u64 cap = deg + 1ULL;
  fmpq_poly_t *g = fmpq_poly_alloc_temp(arena, cap);
  if ((u64)g == 0ULL) {
    return BREP_ERR_OOM;
  }
  fmpq_poly_t *s = fmpq_poly_alloc_temp(arena, cap + 1ULL);
  if ((u64)s == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_xgcd(pctx, g, s, (fmpq_poly_t *)0ULL, a, &nf->min_poly) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (g->length <= 1ULL) {
    return fmpq_poly_rem(pctx, res, s, &nf->min_poly);
  }
  if (g->length > deg) {
    return BREP_ERR_ZERO_DIV;
  }
  fmpq_poly_t *q = fmpq_poly_alloc_temp(arena, cap);
  if ((u64)q == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_divrem(pctx, q, (fmpq_poly_t *)0ULL, &nf->min_poly, g) == 0ULL) {
    return BREP_ERR_OOM;
  }
  u64 d5 = brep_nfp_d5_decide_factor(qctx, nf, g, q, max_prec);
  if (d5 == BREP_D5_FACTOR_ZERO) {
    return BREP_ERR_ZERO_DIV;
  }
  if (d5 == BREP_D5_BUDGET) {
    return BREP_ERR_BUDGET;
  }
  if (d5 != BREP_D5_COFACTOR_ZERO) {
    return BREP_ERR_OOM;
  }
  FlintPolyCtx *pctx2 = qctx->poly;
  if (fmpq_poly_xgcd(pctx2, g, s, (fmpq_poly_t *)0ULL, a, q) == 0ULL) {
    return BREP_ERR_OOM;
  }
  return fmpq_poly_rem(pctx2, res, s, q);
}

/* 10. D5 Dynamic-Splitting Exact Sign for squarefree possibly reducible M(z).
 * Certifies a(theta) == 0 via gcd(a, M) + D5 factor decision even when a != 0 mod M,
 * and separates exact sign in {-1, +1} via brep_nfp_eval_sgn when a(theta) != 0. */
u64 brep_nfp_d5_sgn(QqbarCtx *qctx, const BrepNumFieldPrim *nf, i64 *sgn_out,
                    const fmpq_poly_t *a, u64 max_prec) {
  if (a->length <= 1ULL) {
    return brep_nfp_eval_sgn(qctx, nf, sgn_out, a, max_prec);
  }
  FlintPolyCtx *pctx = qctx->poly;
  FlintArena *arena = pctx->arena;
  u64 deg = nf->deg;
  u64 cap = deg + 1ULL;
  fmpq_poly_t *g = fmpq_poly_alloc_temp(arena, cap);
  if ((u64)g == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_xgcd(pctx, g, (fmpq_poly_t *)0ULL, (fmpq_poly_t *)0ULL,
                     a, &nf->min_poly) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (g->length > deg) {
    *sgn_out = 0;
    return BREP_OK;
  }
  if (g->length <= 1ULL) {
    return brep_nfp_eval_sgn(qctx, nf, sgn_out, a, max_prec);
  }
  fmpq_poly_t *q = fmpq_poly_alloc_temp(arena, cap);
  if ((u64)q == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpq_poly_divrem(pctx, q, (fmpq_poly_t *)0ULL, &nf->min_poly, g) == 0ULL) {
    return BREP_ERR_OOM;
  }
  u64 d5 = brep_nfp_d5_decide_factor(qctx, nf, g, q, max_prec);
  if (d5 == BREP_D5_FACTOR_ZERO) {
    *sgn_out = 0;
    return BREP_OK;
  }
  if (d5 == BREP_D5_BUDGET) {
    return BREP_ERR_BUDGET;
  }
  if (d5 != BREP_D5_COFACTOR_ZERO) {
    return BREP_ERR_OOM;
  }
  return brep_nfp_eval_sgn(qctx, nf, sgn_out, a, max_prec);
}
"

end

end LeanQbe.T.Examples.BRep.Src.NumFieldPrim
