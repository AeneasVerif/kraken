/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT Multivariate Gröbner Bases & Ideal Membership in Extended C0 (`Flint/Src/Groebner.lean`)

Zero-malloc, strictly acyclic (`<= 6` args/fn) C0 implementation layered over `Flint/Src/FmpzMpoly`:
* Exponent helpers: `mpoly_exp_lcm`, `mpoly_exp_disjoint` (Buchberger's 1st criterion)
* Scaling & linear combination: `fmpz_mpoly_scalar_mul_fmpz`, `gb_linear_comb`
* Layer 2A (proof-carrying checkers): `gb_check_ideal_mem`, `fmpz_mpoly_lift_var`,
  `gb_build_rabinowitsch`, `gb_check_nullstellensatz`
* Layer 2B (verified engine): `fmpz_mpoly_spoly`, `fmpz_mpoly_divrem_ideal_q` (arbitrary non-monic
  pseudo-division with positive integer scale output `scale_out`, ready for `ca_reduce_in_field`),
  and `fmpz_mpoly_buchberger` (bounded Buchberger's algorithm with coprime-LM skip).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Groebner

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly

@[expose] public section

flint_c0! flintGroebner "
#include \"flint_poly_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);

extern u8 *fmpz_mpoly_arena_alloc(FlintArena *arena, u64 bytes);
extern void mpoly_exp_copy(u32 *dst, const u32 *src, ulong nvars);
extern void mpoly_exp_zero(u32 *dst, ulong nvars);
extern u64 mpoly_exp_divides(const u32 *a, const u32 *b, ulong nvars);
extern void mpoly_exp_sub(u32 *dst, const u32 *a, const u32 *b, ulong nvars);
extern u64 fmpz_mpoly_fit_length(FlintArena *arena, fmpz_mpoly_t *p, u64 len);
extern u64 fmpz_mpoly_push_term(FlintArena *arena, fmpz_mpoly_t *p, u64 coeff, const u32 *exp);
extern void fmpz_mpoly_zero(fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p);
extern u64 fmpz_mpoly_set(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a);
extern u64 fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b);
extern u64 fmpz_mpoly_mul_term(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                               const fmpz_mpoly_t *a, u64 coeff, const u32 *exp);
extern u64 fmpz_mpoly_primitive_part_inplace(BiPool *pool, fmpz_mpoly_t *p);

/* Componentwise LCM of exponent vectors: dst[i] = max(a[i], b[i]). */
void mpoly_exp_lcm(u32 *dst, const u32 *a, const u32 *b, ulong nvars) {
  ulong i = 0ULL;
  while (i < nvars) {
    u32 ai = a[i];
    u32 bi = b[i];
    dst[i] = (ai >= bi) ? ai : bi;
    i = i + 1ULL;
  }
}

/* Buchberger 1st criterion: returns 1 iff gcd(x^a, x^b) = 1 (no shared variable). */
u64 mpoly_exp_disjoint(const u32 *a, const u32 *b, ulong nvars) {
  ulong i = 0ULL;
  while (i < nvars) {
    if (a[i] != 0u && b[i] != 0u) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Exact scalar multiplication res = c * a (canonical, aliasing-safe via fmpz_mpoly_mul_term). */
u64 fmpz_mpoly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                               const fmpz_mpoly_t *a, u64 c) {
  u64 nv = a->nvars;
  FlintArena *arena = ctx->arena;
  u32 *zexp = (nv > 0ULL) ? (u32 *)fmpz_mpoly_arena_alloc(arena, nv * 4ULL) : (u32 *)0ULL;
  if (nv > 0ULL && (u64)zexp == 0ULL) {
    return 0ULL;
  }
  if (nv > 0ULL) {
    mpoly_exp_zero(zexp, nv);
  }
  if (res != a) {
    return fmpz_mpoly_mul_term(ctx, res, a, c, zexp);
  }
  fmpz_mpoly_t *tmp = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)tmp == 0ULL) {
    return 0ULL;
  }
  tmp->coeffs = (u64 *)0ULL;
  tmp->exps = (u32 *)0ULL;
  tmp->length = 0ULL;
  tmp->alloc = 0ULL;
  tmp->nvars = nv;
  if (fmpz_mpoly_mul_term(ctx, tmp, a, c, zexp) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_set(arena, res, tmp);
}

/* Exact polynomial linear combination: res = sum_{k < ngens} qs[k] * gs[k]. */
u64 gb_linear_comb(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                   const fmpz_mpoly_t *qs, const fmpz_mpoly_t *gs, ulong ngens) {
  u64 nv = res->nvars;
  FlintArena *arena = ctx->arena;
  fmpz_mpoly_t *acc = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *prod = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)acc == 0ULL || (u64)prod == 0ULL) {
    return 0ULL;
  }
  acc->coeffs = (u64 *)0ULL;
  acc->exps = (u32 *)0ULL;
  acc->length = 0ULL;
  acc->alloc = 0ULL;
  acc->nvars = nv;
  prod->coeffs = (u64 *)0ULL;
  prod->exps = (u32 *)0ULL;
  prod->length = 0ULL;
  prod->alloc = 0ULL;
  prod->nvars = nv;
  ulong k = 0ULL;
  while (k < ngens) {
    if (qs[k].nvars != nv || gs[k].nvars != nv) {
      return 0ULL;
    }
    if (qs[k].length > 0ULL && gs[k].length > 0ULL) {
      if (fmpz_mpoly_mul(ctx, prod, &qs[k], &gs[k]) == 0ULL) {
        return 0ULL;
      }
      if (fmpz_mpoly_add(ctx, acc, acc, prod) == 0ULL) {
        return 0ULL;
      }
    }
    k = k + 1ULL;
  }
  return fmpz_mpoly_set(arena, res, acc);
}

/* Layer 2A: Proof-carrying ideal-membership checker.
   Returns 1 iff scale > 0 and scale * f == sum_{k < ngens} qs[k] * gens[k]. */
u64 gb_check_ideal_mem(FlintPolyCtx *ctx, const fmpz_mpoly_t *f,
                       const fmpz_mpoly_t *gens, const fmpz_mpoly_t *qs,
                       ulong ngens, u64 scale) {
  BiPool *pool = ctx->pool;
  if (bi_cmp(pool, scale, BI_ZERO) <= 0) {
    return 0ULL;
  }
  u64 nv = f->nvars;
  FlintArena *arena = ctx->arena;
  fmpz_mpoly_t *lhs = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *rhs = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)lhs == 0ULL || (u64)rhs == 0ULL) {
    return 0ULL;
  }
  lhs->coeffs = (u64 *)0ULL;
  lhs->exps = (u32 *)0ULL;
  lhs->length = 0ULL;
  lhs->alloc = 0ULL;
  lhs->nvars = nv;
  rhs->coeffs = (u64 *)0ULL;
  rhs->exps = (u32 *)0ULL;
  rhs->length = 0ULL;
  rhs->alloc = 0ULL;
  rhs->nvars = nv;
  if (fmpz_mpoly_scalar_mul_fmpz(ctx, lhs, f, scale) == 0ULL) {
    return 0ULL;
  }
  if (gb_linear_comb(ctx, rhs, qs, gens, ngens) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_equal(pool, lhs, rhs);
}

/* Embed a in Z[x_0, ..., x_{n-1}] into Z[x_0, ..., x_n] by appending exponent 0. */
u64 fmpz_mpoly_lift_var(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a) {
  u64 nv = a->nvars;
  u64 nv1 = nv + 1ULL;
  u64 len = a->length;
  res->nvars = nv1;
  res->alloc = 0ULL;
  res->length = 0ULL;
  if (len == 0ULL) {
    return 1ULL;
  }
  if (fmpz_mpoly_fit_length(arena, res, len) == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    res->coeffs[i] = a->coeffs[i];
    if (nv > 0ULL) {
      mpoly_exp_copy(&res->exps[i * nv1], &a->exps[i * nv], nv);
    }
    res->exps[i * nv1 + nv] = 0u;
    i = i + 1ULL;
  }
  res->length = len;
  return 1ULL;
}

/* Build Rabinowitsch polynomial 1 - x_n * lift(f) in Z[x_0, ..., x_n]. */
u64 gb_build_rabinowitsch(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *f) {
  u64 nv = f->nvars;
  u64 nv1 = nv + 1ULL;
  FlintArena *arena = ctx->arena;
  fmpz_mpoly_t *lifted = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)lifted == 0ULL) {
    return 0ULL;
  }
  lifted->coeffs = (u64 *)0ULL;
  lifted->exps = (u32 *)0ULL;
  lifted->length = 0ULL;
  lifted->alloc = 0ULL;
  lifted->nvars = nv1;
  if (fmpz_mpoly_lift_var(arena, lifted, f) == 0ULL) {
    return 0ULL;
  }
  fmpz_mpoly_t *ymulf = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)ymulf == 0ULL) {
    return 0ULL;
  }
  ymulf->coeffs = (u64 *)0ULL;
  ymulf->exps = (u32 *)0ULL;
  ymulf->length = 0ULL;
  ymulf->alloc = 0ULL;
  ymulf->nvars = nv1;
  u32 *yexp = (u32 *)fmpz_mpoly_arena_alloc(arena, nv1 * 4ULL);
  if ((u64)yexp == 0ULL) {
    return 0ULL;
  }
  mpoly_exp_zero(yexp, nv1);
  yexp[nv] = 1u;
  if (fmpz_mpoly_mul_term(ctx, ymulf, lifted, BI_ONE, yexp) == 0ULL) {
    return 0ULL;
  }
  fmpz_mpoly_t *onep = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)onep == 0ULL) {
    return 0ULL;
  }
  onep->coeffs = (u64 *)0ULL;
  onep->exps = (u32 *)0ULL;
  onep->length = 0ULL;
  onep->alloc = 0ULL;
  onep->nvars = nv1;
  if (fmpz_mpoly_one(arena, onep) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_sub(ctx, res, onep, ymulf);
}

/* Layer 2A: Proof-carrying Hilbert Nullstellensatz / radical-membership checker.
   qs_all has length ngens + 1: qs_all[0] is q_rab, qs_all[1..ngens] are cofactors for gens.
   Returns 1 iff scale > 0 and scale * 1 == q_rab * (1 - x_n * f) + sum qs[k] * lift(gens[k]). */
u64 gb_check_nullstellensatz(FlintPolyCtx *ctx, const fmpz_mpoly_t *f,
                             const fmpz_mpoly_t *gens, const fmpz_mpoly_t *qs_all,
                             ulong ngens, u64 scale) {
  BiPool *pool = ctx->pool;
  if (bi_cmp(pool, scale, BI_ZERO) <= 0) {
    return 0ULL;
  }
  u64 nv = f->nvars;
  u64 nv1 = nv + 1ULL;
  FlintArena *arena = ctx->arena;
  fmpz_mpoly_t *g_all = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(
    arena, (ngens + 1ULL) * sizeof(fmpz_mpoly_t));
  if ((u64)g_all == 0ULL) {
    return 0ULL;
  }
  g_all[0ULL].coeffs = (u64 *)0ULL;
  g_all[0ULL].exps = (u32 *)0ULL;
  g_all[0ULL].length = 0ULL;
  g_all[0ULL].alloc = 0ULL;
  g_all[0ULL].nvars = nv1;
  if (gb_build_rabinowitsch(ctx, &g_all[0ULL], f) == 0ULL) {
    return 0ULL;
  }
  ulong k = 0ULL;
  while (k < ngens) {
    if (gens[k].nvars != nv) {
      return 0ULL;
    }
    g_all[k + 1ULL].coeffs = (u64 *)0ULL;
    g_all[k + 1ULL].exps = (u32 *)0ULL;
    g_all[k + 1ULL].length = 0ULL;
    g_all[k + 1ULL].alloc = 0ULL;
    g_all[k + 1ULL].nvars = nv1;
    if (fmpz_mpoly_lift_var(arena, &g_all[k + 1ULL], &gens[k]) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  fmpz_mpoly_t *onep = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)onep == 0ULL) {
    return 0ULL;
  }
  onep->coeffs = (u64 *)0ULL;
  onep->exps = (u32 *)0ULL;
  onep->length = 0ULL;
  onep->alloc = 0ULL;
  onep->nvars = nv1;
  if (fmpz_mpoly_one(arena, onep) == 0ULL) {
    return 0ULL;
  }
  return gb_check_ideal_mem(ctx, onep, g_all, qs_all, ngens + 1ULL, scale);
}

/* Layer 2B: Exact integer S-polynomial:
   S(g, h) = lc(h) * x^{lcm - lm(g)} * g - lc(g) * x^{lcm - lm(h)} * h. */
u64 fmpz_mpoly_spoly(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                     const fmpz_mpoly_t *g, const fmpz_mpoly_t *h) {
  if (g->nvars != h->nvars) {
    return 0ULL;
  }
  u64 nv = g->nvars;
  if (g->length == 0ULL) {
    return fmpz_mpoly_set(ctx->arena, res, g);
  }
  if (h->length == 0ULL) {
    return fmpz_mpoly_set(ctx->arena, res, h);
  }
  FlintArena *arena = ctx->arena;
  fmpz_mpoly_t *t1 = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)t1 == 0ULL) {
    return 0ULL;
  }
  fmpz_mpoly_t *t2 = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)t2 == 0ULL) {
    return 0ULL;
  }
  t1->coeffs = (u64 *)0ULL;
  t1->exps = (u32 *)0ULL;
  t1->length = 0ULL;
  t1->alloc = 0ULL;
  t1->nvars = nv;
  t2->coeffs = (u64 *)0ULL;
  t2->exps = (u32 *)0ULL;
  t2->length = 0ULL;
  t2->alloc = 0ULL;
  t2->nvars = nv;
  if (nv == 0ULL) {
    if (fmpz_mpoly_mul_term(ctx, t1, g, h->coeffs[0ULL], (u32 *)0ULL) == 0ULL) {
      return 0ULL;
    }
    if (fmpz_mpoly_mul_term(ctx, t2, h, g->coeffs[0ULL], (u32 *)0ULL) == 0ULL) {
      return 0ULL;
    }
    return fmpz_mpoly_sub(ctx, res, t1, t2);
  }
  u32 *lcm_e = (u32 *)fmpz_mpoly_arena_alloc(arena, nv * 4ULL);
  if ((u64)lcm_e == 0ULL) {
    return 0ULL;
  }
  u32 *diff_e = (u32 *)fmpz_mpoly_arena_alloc(arena, nv * 4ULL);
  if ((u64)diff_e == 0ULL) {
    return 0ULL;
  }
  mpoly_exp_lcm(lcm_e, g->exps, h->exps, nv);
  mpoly_exp_sub(diff_e, lcm_e, g->exps, nv);
  if (fmpz_mpoly_mul_term(ctx, t1, g, h->coeffs[0ULL], diff_e) == 0ULL) {
    return 0ULL;
  }
  mpoly_exp_sub(diff_e, lcm_e, h->exps, nv);
  if (fmpz_mpoly_mul_term(ctx, t2, h, g->coeffs[0ULL], diff_e) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_sub(ctx, res, t1, t2);
}

/* Layer 2B: Non-monic multivariate pseudo-division modulo arbitrary nonzero gens[0..ngens-1].
   Produces scale_out = d > 0 and reduced remainder r such that d * f = sum q_k * gens[k] + r,
   with no term of r divisible by any lt(gens[k]). Ready for direct CaField integration. */
u64 fmpz_mpoly_divrem_ideal_q(FlintPolyCtx *ctx, u64 *scale_out, fmpz_mpoly_t *r,
                              const fmpz_mpoly_t *f, const fmpz_mpoly_t *gens, ulong ngens) {
  u64 nv = f->nvars;
  BiPool *pool = ctx->pool;
  FlintArena *arena = ctx->arena;
  ulong k = 0ULL;
  while (k < ngens) {
    if (gens[k].nvars != nv) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  if (f->length == 0ULL) {
    if (r->nvars != nv) {
      r->nvars = nv;
      r->alloc = 0ULL;
    }
    r->length = 0ULL;
    if ((u64)scale_out != 0ULL) {
      *scale_out = BI_ONE;
    }
    return 1ULL;
  }
  fmpz_mpoly_t *p = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *rem = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *prod = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  u32 *qexp = (nv > 0ULL) ? (u32 *)fmpz_mpoly_arena_alloc(arena, nv * 4ULL) : (u32 *)0ULL;
  if ((u64)p == 0ULL || (u64)rem == 0ULL || (u64)prod == 0ULL ||
      (nv > 0ULL && (u64)qexp == 0ULL)) {
    return 0ULL;
  }
  p->coeffs = (u64 *)0ULL;
  p->exps = (u32 *)0ULL;
  p->length = 0ULL;
  p->alloc = 0ULL;
  p->nvars = nv;
  rem->coeffs = (u64 *)0ULL;
  rem->exps = (u32 *)0ULL;
  rem->length = 0ULL;
  rem->alloc = 0ULL;
  rem->nvars = nv;
  prod->coeffs = (u64 *)0ULL;
  prod->exps = (u32 *)0ULL;
  prod->length = 0ULL;
  prod->alloc = 0ULL;
  prod->nvars = nv;
  if (fmpz_mpoly_set(arena, p, f) == 0ULL) {
    return 0ULL;
  }
  u64 scale = BI_ONE;
  while (p->length > 0ULL) {
    u64 divided = 0ULL;
    k = 0ULL;
    while (k < ngens) {
      if (gens[k].length > 0ULL && mpoly_exp_divides(p->exps, gens[k].exps, nv) != 0ULL) {
        u64 cg = gens[k].coeffs[0ULL];
        u64 cp = p->coeffs[0ULL];
        u64 abs_cg = cg;
        u64 qcoeff = cp;
        if (bi_is_neg(pool, cg) != 0ULL) {
          abs_cg = bi_neg(pool, cg);
          qcoeff = bi_neg(pool, cp);
          if (abs_cg == BI_OOM || qcoeff == BI_OOM) {
            return 0ULL;
          }
        }
        if (nv > 0ULL) {
          mpoly_exp_sub(qexp, p->exps, gens[k].exps, nv);
        }
        if (bi_cmp(pool, abs_cg, BI_ONE) != 0) {
          u64 new_sc = bi_mul(pool, scale, abs_cg);
          if (new_sc == BI_OOM) {
            return 0ULL;
          }
          scale = new_sc;
          if (fmpz_mpoly_scalar_mul_fmpz(ctx, p, p, abs_cg) == 0ULL ||
              fmpz_mpoly_scalar_mul_fmpz(ctx, rem, rem, abs_cg) == 0ULL) {
            return 0ULL;
          }
        }
        if (fmpz_mpoly_mul_term(ctx, prod, &gens[k], qcoeff, qexp) == 0ULL ||
            fmpz_mpoly_sub(ctx, p, p, prod) == 0ULL) {
          return 0ULL;
        }
        divided = 1ULL;
        k = ngens;
      } else {
        k = k + 1ULL;
      }
    }
    if (divided == 0ULL) {
      if (fmpz_mpoly_push_term(arena, rem, p->coeffs[0ULL], p->exps) == 0ULL) {
        return 0ULL;
      }
      u64 new_len = p->length - 1ULL;
      u64 i = 0ULL;
      while (i < new_len) {
        p->coeffs[i] = p->coeffs[i + 1ULL];
        if (nv > 0ULL) {
          mpoly_exp_copy(&p->exps[i * nv], &p->exps[(i + 1ULL) * nv], nv);
        }
        i = i + 1ULL;
      }
      p->length = new_len;
    }
  }
  if (fmpz_mpoly_set(arena, r, rem) == 0ULL) {
    return 0ULL;
  }
  if ((u64)scale_out != 0ULL) {
    *scale_out = scale;
  }
  return 1ULL;
}

/* Layer 2B: Bounded Buchberger's algorithm over Q[x_0, ..., x_{n-1}] (primitive Z[x] basis).
   Returns: 1 = complete Groebner basis, 2 = hit max_gens budget (still ideal-equivalent),
            0 = OOM / invalid input. */
u64 fmpz_mpoly_buchberger(FlintPolyCtx *ctx, fmpz_mpoly_t *out_gens, ulong *out_len,
                          const fmpz_mpoly_t *in_gens, ulong in_len, ulong max_gens) {
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  if (in_len == 0ULL) {
    *out_len = 0ULL;
    return 1ULL;
  }
  u64 nv = in_gens[0ULL].nvars;
  ulong count = 0ULL;
  ulong k = 0ULL;
  while (k < in_len) {
    if (in_gens[k].nvars != nv) {
      return 0ULL;
    }
    if (in_gens[k].length > 0ULL) {
      if (count >= max_gens) {
        return 0ULL;
      }
      out_gens[count].nvars = nv;
      out_gens[count].alloc = 0ULL;
      out_gens[count].length = 0ULL;
      if (fmpz_mpoly_set(arena, &out_gens[count], &in_gens[k]) == 0ULL) {
        return 0ULL;
      }
      if (fmpz_mpoly_primitive_part_inplace(pool, &out_gens[count]) == 0ULL) {
        return 0ULL;
      }
      count = count + 1ULL;
    }
    k = k + 1ULL;
  }
  fmpz_mpoly_t *sp = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  fmpz_mpoly_t *rem = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)sp == 0ULL || (u64)rem == 0ULL) {
    return 0ULL;
  }
  sp->coeffs = (u64 *)0ULL;
  sp->exps = (u32 *)0ULL;
  sp->length = 0ULL;
  sp->alloc = 0ULL;
  sp->nvars = nv;
  rem->coeffs = (u64 *)0ULL;
  rem->exps = (u32 *)0ULL;
  rem->length = 0ULL;
  rem->alloc = 0ULL;
  rem->nvars = nv;
  ulong i = 0ULL;
  while (i < count) {
    ulong j = i + 1ULL;
    while (j < count) {
      if (mpoly_exp_disjoint(out_gens[i].exps, out_gens[j].exps, nv) == 0ULL) {
        if (fmpz_mpoly_spoly(ctx, sp, &out_gens[i], &out_gens[j]) == 0ULL) {
          return 0ULL;
        }
        if (sp->length > 0ULL) {
          if (fmpz_mpoly_divrem_ideal_q(ctx, (u64 *)0ULL, rem, sp, out_gens, count) == 0ULL) {
            return 0ULL;
          }
          if (rem->length > 0ULL) {
            if (count >= max_gens) {
              *out_len = count;
              return 2ULL;
            }
            out_gens[count].nvars = nv;
            out_gens[count].alloc = 0ULL;
            out_gens[count].length = 0ULL;
            if (fmpz_mpoly_set(ctx->arena, &out_gens[count], rem) == 0ULL) {
              return 0ULL;
            }
            if (fmpz_mpoly_primitive_part_inplace(ctx->pool, &out_gens[count]) == 0ULL) {
              return 0ULL;
            }
            count = count + 1ULL;
          }
        }
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  *out_len = count;
  return 1ULL;
}
"

/-- Self-contained `Groebner` + `FmpzMpoly` + `Std.BigNum` QBE module (`0` externs). -/
def flintGroebnerMod : Module := ⟨flintFmpzMpolyMod.fns ++ flintGroebner_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.Groebner
