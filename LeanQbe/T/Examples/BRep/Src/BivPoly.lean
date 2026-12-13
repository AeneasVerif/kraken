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
# Clean-Room Extended-C0 Bivariate Polynomials, Subresultant PRS, & BKS Walls
  (`BRep/Src/BivPoly.lean`)

Zero-`malloc`, zero-`&local`, dynamic-arena Extended C0 implementation of $\mathbb{Z}[s][t]$
algebra powering Stage 1 `CciUv` and Stage 2 `AlgCurve2D` / BKS Box-Wall Isolation:
* Dynamic arena-allocated `BrepBivPoly` (`24` B) — replaces `flint_cci.h`'s fixed
  `CCI_MAX_DEG_Y = 20` and eliminates silent truncation!
* Step-0 vertical content extraction (`brep_biv_content_s`, `brep_biv_primitive_part_s`) — fixes
  vertical line components (`T03a`)!
* Exact $\partial_t$ derivative, exact rational specialization at $s = q_k$ (midpoint fibers) and
  $t = c_j$ (BKS horizontal separator walls), pseudo-remainder in $t$, and exact fraction-free
  subresultant resultant $\operatorname{Res}_t(f, g) \in \mathbb{Z}[s]$
  (`brep_biv_subresultant_res_t`, guarded by a `256`-iteration PRS budget returning
  `BREP_ERR_BUDGET` = `2` if exceeded)!
* Certified BKS horizontal box-wall non-vanishing check (`brep_biv_bks_wall_nonzero`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.BivPoly

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_biv_types.h" "
#ifndef LEANQBE_BREP_BIV_TYPES_H
#define LEANQBE_BREP_BIV_TYPES_H

#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

/* Dynamic arena-backed bivariate polynomial in Z[s][t]:
 * sum_{j=0}^{len_t - 1} c[j](s) * t^j, normalized so len_t == 0 or c[len_t - 1] != 0. */
typedef struct {
  fmpz_poly_t *c;       /* offset 0,  8 B */
  u64          len_t;   /* offset 8,  8 B */
  u64          alloc_t; /* offset 16, 8 B */
} BrepBivPoly;

_Static_assert(sizeof(BrepBivPoly) == 24, \"BrepBivPoly must be 24 bytes\");
_Static_assert(offsetof(BrepBivPoly, c) == 0, \"BrepBivPoly.c offset\");
_Static_assert(offsetof(BrepBivPoly, len_t) == 8, \"BrepBivPoly.len_t offset\");
_Static_assert(offsetof(BrepBivPoly, alloc_t) == 16, \"BrepBivPoly.alloc_t offset\");

#endif
"

brep_c0! brepBivPoly "
#include \"brep_biv_types.h\"

extern u64 bi_from_i64(BiPool *pool, i64 x);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern void fmpz_poly_zero(fmpz_poly_t *p);
extern u64 fmpz_poly_one(FlintArena *arena, fmpz_poly_t *p);
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_is_zero(const fmpz_poly_t *p);
extern u64 fmpz_poly_neg(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_add(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_sub(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                     const fmpz_poly_t *a, u64 c);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                              const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_pow_bi(BiPool *pool, u64 base, ulong exp);
extern u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                   const fmpz_poly_t *p, const BigRat *x);
extern void acb_set_arb(acb_t *res, const arb_t *x);
extern ulong arb_is_nonzero(BiPool *pool, const arb_t *x);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);

/* 1. Initialize empty BrepBivPoly with alloc_t slots in arena. */
u64 brep_biv_init(FlintArena *arena, BrepBivPoly *p, u64 alloc_t) {
  if (alloc_t == 0ULL) {
    p->c = (fmpz_poly_t *)0ULL;
    p->len_t = 0ULL;
    p->alloc_t = 0ULL;
    return BREP_OK;
  }
  if (alloc_t > 0x0FFFFFFFULL) {
    return BREP_ERR_CAPACITY;
  }
  fmpz_poly_t *arr = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, alloc_t * sizeof(fmpz_poly_t));
  if ((u64)arr == 0ULL) {
    return BREP_ERR_OOM;
  }
  u64 i = 0ULL;
  while (i < alloc_t) {
    arr[i].coeffs = (u64 *)0ULL;
    arr[i].length = 0ULL;
    arr[i].alloc = 0ULL;
    i = i + 1ULL;
  }
  p->c = arr;
  p->len_t = 0ULL;
  p->alloc_t = alloc_t;
  return BREP_OK;
}

/* 2. Strip trailing zero t-coefficients. */
void brep_biv_normalise(BrepBivPoly *p) {
  u64 l = p->len_t;
  while (l > 0ULL) {
    if (fmpz_poly_is_zero(&p->c[l - 1ULL]) == 0ULL) {
      break;
    }
    l = l - 1ULL;
  }
  p->len_t = l;
}

u64 brep_biv_is_zero(const BrepBivPoly *p) {
  return (p->len_t == 0ULL) ? 1ULL : 0ULL;
}

/* 3. Deep copy BrepBivPoly inside the same arena. */
u64 brep_biv_set(FlintArena *arena, BrepBivPoly *dst, const BrepBivPoly *src) {
  u64 l = src->len_t;
  if (brep_biv_init(arena, dst, l) != BREP_OK) {
    return BREP_ERR_OOM;
  }
  u64 i = 0ULL;
  while (i < l) {
    if (fmpz_poly_set(arena, &dst->c[i], &src->c[i]) == 0ULL) {
      return BREP_ERR_OOM;
    }
    i = i + 1ULL;
  }
  dst->len_t = l;
  return BREP_OK;
}

/* 4. Vertical content cont_t(f) = gcd_j c_j(s) in Z[s] (Step 0 vertical line extraction!). */
u64 brep_biv_content_s(FlintPolyCtx *ctx, fmpz_poly_t *cont, const BrepBivPoly *f) {
  u64 l = f->len_t;
  fmpz_poly_zero(cont);
  if (l == 0ULL) {
    return BREP_OK;
  }
  fmpz_poly_t *tmp = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  if ((u64)tmp == 0ULL) {
    return BREP_ERR_OOM;
  }
  tmp->coeffs = (u64 *)0ULL; tmp->length = 0ULL; tmp->alloc = 0ULL;
  u64 i = 0ULL;
  while (i < l) {
    if (fmpz_poly_is_zero(&f->c[i]) == 0ULL) {
      if (fmpz_poly_is_zero(cont) != 0ULL) {
        if (fmpz_poly_set(ctx->arena, cont, &f->c[i]) == 0ULL) {
          return BREP_ERR_OOM;
        }
      } else {
        if (fmpz_poly_gcd(ctx, tmp, cont, &f->c[i]) == 0ULL) {
          return BREP_ERR_OOM;
        }
        if (fmpz_poly_set(ctx->arena, cont, tmp) == 0ULL) {
          return BREP_ERR_OOM;
        }
      }
      if (cont->length == 1ULL && cont->coeffs[0] == BI_ONE) {
        return BREP_OK;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 5. Split f(s, t) = cont(s) * prim(s, t) with prim primitive in t. */
u64 brep_biv_primitive_part_s(FlintPolyCtx *ctx, BrepBivPoly *prim,
                              fmpz_poly_t *cont, const BrepBivPoly *f) {
  if (brep_biv_content_s(ctx, cont, f) != BREP_OK) {
    return BREP_ERR_OOM;
  }
  u64 l = f->len_t;
  if (l == 0ULL || fmpz_poly_is_zero(cont) != 0ULL) {
    return brep_biv_init(ctx->arena, prim, 0ULL);
  }
  if (brep_biv_init(ctx->arena, prim, l) != BREP_OK) {
    return BREP_ERR_OOM;
  }
  u64 i = 0ULL;
  while (i < l) {
    if (fmpz_poly_is_zero(&f->c[i]) == 0ULL) {
      if (fmpz_poly_divexact(ctx, &prim->c[i], &f->c[i], cont) == 0ULL) {
        return BREP_ERR_OOM;
      }
    }
    i = i + 1ULL;
  }
  prim->len_t = l;
  brep_biv_normalise(prim);
  return BREP_OK;
}

/* 6. Partial derivative df/dt in Z[s][t]. */
u64 brep_biv_deriv_t(FlintPolyCtx *ctx, BrepBivPoly *df, const BrepBivPoly *f) {
  u64 l = f->len_t;
  if (l <= 1ULL) {
    return brep_biv_init(ctx->arena, df, 0ULL);
  }
  if (brep_biv_init(ctx->arena, df, l - 1ULL) != BREP_OK) {
    return BREP_ERR_OOM;
  }
  u64 j = 1ULL;
  while (j < l) {
    if (fmpz_poly_is_zero(&f->c[j]) == 0ULL) {
      u64 jh = bi_from_i64(ctx->pool, (i64)j);
      if (jh == BI_OOM) {
        return BREP_ERR_OOM;
      }
      if (fmpz_poly_scalar_mul_fmpz(ctx, &df->c[j - 1ULL], &f->c[j], jh) == 0ULL) {
        return BREP_ERR_OOM;
      }
    }
    j = j + 1ULL;
  }
  df->len_t = l - 1ULL;
  brep_biv_normalise(df);
  return BREP_OK;
}

/* 7. Exact rational specialization f(s, num/den) * den^{deg_t(f)} in Z[s] (BKS walls!). */
u64 brep_biv_eval_t_rat(FlintPolyCtx *ctx, fmpz_poly_t *out_s,
                        const BrepBivPoly *f, const BigRat *t0) {
  u64 l = f->len_t;
  fmpz_poly_zero(out_s);
  if (l == 0ULL) {
    return BREP_OK;
  }
  u64 d = l - 1ULL;
  fmpz_poly_t *term = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *sum = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  if ((u64)term == 0ULL || (u64)sum == 0ULL) {
    return BREP_ERR_OOM;
  }
  term->coeffs = (u64 *)0ULL; term->length = 0ULL; term->alloc = 0ULL;
  sum->coeffs = (u64 *)0ULL; sum->length = 0ULL; sum->alloc = 0ULL;
  u64 j = 0ULL;
  while (j < l) {
    if (fmpz_poly_is_zero(&f->c[j]) == 0ULL) {
      u64 pn = fmpz_poly_pow_bi(ctx->pool, t0->num, j);
      u64 pd = fmpz_poly_pow_bi(ctx->pool, t0->den, d - j);
      if (pn == BI_OOM || pd == BI_OOM) {
        return BREP_ERR_OOM;
      }
      u64 sc = bi_mul(ctx->pool, pn, pd);
      if (sc == BI_OOM) {
        return BREP_ERR_OOM;
      }
      if (fmpz_poly_scalar_mul_fmpz(ctx, term, &f->c[j], sc) == 0ULL) {
        return BREP_ERR_OOM;
      }
      if (fmpz_poly_add(ctx, sum, out_s, term) == 0ULL) {
        return BREP_ERR_OOM;
      }
      if (fmpz_poly_set(ctx->arena, out_s, sum) == 0ULL) {
        return BREP_ERR_OOM;
      }
    }
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 8. Exact rational specialization f(s0, t) * den^{max_deg_s} in Z[t] (midpoint fibers!). */
u64 brep_biv_eval_s_rat(FlintPolyCtx *ctx, fmpz_poly_t *out_t,
                        const BrepBivPoly *f, const BigRat *s0) {
  u64 l = f->len_t;
  fmpz_poly_zero(out_t);
  if (l == 0ULL) {
    return BREP_OK;
  }
  if (l > 0x0FFFFFFFFFFFFFFFULL) {
    return BREP_ERR_OOM;
  }
  u64 max_ds = 0ULL;
  u64 j = 0ULL;
  while (j < l) {
    if (f->c[j].length > 0ULL) {
      u64 dj = f->c[j].length - 1ULL;
      if (dj > max_ds) {
        max_ds = dj;
      }
    }
    j = j + 1ULL;
  }
  u64 *cbuf = (u64 *)fmpz_poly_arena_alloc(ctx->arena, l * 8ULL);
  if ((u64)cbuf == 0ULL) {
    return BREP_ERR_OOM;
  }
  j = 0ULL;
  while (j < l) {
    if (fmpz_poly_is_zero(&f->c[j]) != 0ULL) {
      cbuf[j] = BI_ZERO;
    } else {
      u64 acc = BI_ZERO;
      u64 k = f->c[j].length;
      u64 deg_j = k - 1ULL;
      u64 pow_d = BI_ONE;
      while (k > 0ULL) {
        k = k - 1ULL;
        u64 t1 = bi_mul(ctx->pool, acc, s0->num);
        u64 t2 = bi_mul(ctx->pool, f->c[j].coeffs[k], pow_d);
        if (t1 == BI_OOM || t2 == BI_OOM) {
          return BREP_ERR_OOM;
        }
        acc = bi_add(ctx->pool, t1, t2);
        if (acc == BI_OOM) {
          return BREP_ERR_OOM;
        }
        if (k > 0ULL) {
          pow_d = bi_mul(ctx->pool, pow_d, s0->den);
          if (pow_d == BI_OOM) {
            return BREP_ERR_OOM;
          }
        }
      }
      if (max_ds > deg_j) {
        u64 extra = fmpz_poly_pow_bi(ctx->pool, s0->den, max_ds - deg_j);
        if (extra == BI_OOM) {
          return BREP_ERR_OOM;
        }
        acc = bi_mul(ctx->pool, acc, extra);
        if (acc == BI_OOM) {
          return BREP_ERR_OOM;
        }
      }
      cbuf[j] = acc;
    }
    j = j + 1ULL;
  }
  out_t->coeffs = cbuf;
  out_t->length = l;
  out_t->alloc = l;
  while (out_t->length > 0ULL && out_t->coeffs[out_t->length - 1ULL] == BI_ZERO) {
    out_t->length = out_t->length - 1ULL;
  }
  return BREP_OK;
}

/* 9. Exact pseudo-remainder in t: lc_t(b)^{deg_t(a) - deg_t(b) + 1} * a = q * b + r in Z[s][t]. */
u64 brep_biv_pseudo_rem_t(FlintPolyCtx *ctx, BrepBivPoly *r,
                          const BrepBivPoly *a, const BrepBivPoly *b) {
  if (b->len_t == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_biv_set(ctx->arena, r, a) != BREP_OK) {
    return BREP_ERR_OOM;
  }
  u64 db = b->len_t - 1ULL;
  if (r->len_t == 0ULL || r->len_t - 1ULL < db) {
    return BREP_OK;
  }
  fmpz_poly_t *lcb = &b->c[db];
  fmpz_poly_t *lcr = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *p1 = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *p2 = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *diff = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  if ((u64)lcr == 0ULL || (u64)p1 == 0ULL || (u64)p2 == 0ULL || (u64)diff == 0ULL) {
    return BREP_ERR_OOM;
  }
  lcr->coeffs = (u64 *)0ULL; lcr->length = 0ULL; lcr->alloc = 0ULL;
  p1->coeffs = (u64 *)0ULL; p1->length = 0ULL; p1->alloc = 0ULL;
  p2->coeffs = (u64 *)0ULL; p2->length = 0ULL; p2->alloc = 0ULL;
  diff->coeffs = (u64 *)0ULL; diff->length = 0ULL; diff->alloc = 0ULL;
  u64 steps = (r->len_t - 1ULL) - db + 1ULL;
  u64 step = 0ULL;
  while (step < steps) {
    if (r->len_t == 0ULL || r->len_t - 1ULL < db) {
      /* Multiply remaining r by lcb to maintain exact pseudo-remainder factor! */
      u64 k = 0ULL;
      while (k < r->len_t) {
        if (fmpz_poly_mul(ctx, p1, &r->c[k], lcb) == 0ULL) {
          return BREP_ERR_OOM;
        }
        if (fmpz_poly_set(ctx->arena, &r->c[k], p1) == 0ULL) {
          return BREP_ERR_OOM;
        }
        k = k + 1ULL;
      }
    } else {
      u64 dr = r->len_t - 1ULL;
      u64 shift = dr - db;
      if (fmpz_poly_set(ctx->arena, lcr, &r->c[dr]) == 0ULL) {
        return BREP_ERR_OOM;
      }
      u64 k = 0ULL;
      while (k <= dr) {
        if (fmpz_poly_mul(ctx, p1, &r->c[k], lcb) == 0ULL) {
          return BREP_ERR_OOM;
        }
        if (k >= shift && (k - shift) <= db) {
          if (fmpz_poly_mul(ctx, p2, lcr, &b->c[k - shift]) == 0ULL) {
            return BREP_ERR_OOM;
          }
          if (fmpz_poly_sub(ctx, diff, p1, p2) == 0ULL) {
            return BREP_ERR_OOM;
          }
          if (fmpz_poly_set(ctx->arena, &r->c[k], diff) == 0ULL) {
            return BREP_ERR_OOM;
          }
        } else {
          if (fmpz_poly_set(ctx->arena, &r->c[k], p1) == 0ULL) {
            return BREP_ERR_OOM;
          }
        }
        k = k + 1ULL;
      }
      brep_biv_normalise(r);
    }
    step = step + 1ULL;
  }
  return BREP_OK;
}

/* 10. Exact Collins-Brown Subresultant PRS computing Res_t(f, g) in Z[s] (zero swell!).
 * Enforces a 256-iteration PRS loop budget guard (returning BREP_ERR_BUDGET = 2 if exceeded). */
u64 brep_biv_subresultant_res_t(FlintPolyCtx *ctx, fmpz_poly_t *res_s,
                                const BrepBivPoly *f, const BrepBivPoly *g) {
  fmpz_poly_zero(res_s);
  if (f->len_t == 0ULL || g->len_t == 0ULL) {
    return BREP_OK;
  }
  BrepBivPoly *a = (BrepBivPoly *)fmpz_poly_arena_alloc(ctx->arena, sizeof(BrepBivPoly));
  BrepBivPoly *b = (BrepBivPoly *)fmpz_poly_arena_alloc(ctx->arena, sizeof(BrepBivPoly));
  BrepBivPoly *r = (BrepBivPoly *)fmpz_poly_arena_alloc(ctx->arena, sizeof(BrepBivPoly));
  fmpz_poly_t *g_p = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *h_p = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *tmp = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *div = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  if ((u64)a == 0ULL || (u64)b == 0ULL || (u64)r == 0ULL ||
      (u64)g_p == 0ULL || (u64)h_p == 0ULL || (u64)tmp == 0ULL || (u64)div == 0ULL) {
    return BREP_ERR_OOM;
  }
  g_p->coeffs = (u64 *)0ULL; g_p->length = 0ULL; g_p->alloc = 0ULL;
  h_p->coeffs = (u64 *)0ULL; h_p->length = 0ULL; h_p->alloc = 0ULL;
  tmp->coeffs = (u64 *)0ULL; tmp->length = 0ULL; tmp->alloc = 0ULL;
  div->coeffs = (u64 *)0ULL; div->length = 0ULL; div->alloc = 0ULL;
  u64 swapped = 0ULL;
  if (f->len_t >= g->len_t) {
    if (brep_biv_set(ctx->arena, a, f) != BREP_OK) { return BREP_ERR_OOM; }
    if (brep_biv_set(ctx->arena, b, g) != BREP_OK) { return BREP_ERR_OOM; }
  } else {
    if (brep_biv_set(ctx->arena, a, g) != BREP_OK) { return BREP_ERR_OOM; }
    if (brep_biv_set(ctx->arena, b, f) != BREP_OK) { return BREP_ERR_OOM; }
    swapped = 1ULL;
  }
  u64 sign = 0ULL;
  if (swapped != 0ULL && (((f->len_t - 1ULL) & (g->len_t - 1ULL) & 1ULL) != 0ULL)) {
    sign = 1ULL;
  }
  if (b->len_t == 1ULL) {
    /* Res_t(a, c0) = c0^{deg_t(a)} */
    if (fmpz_poly_one(ctx->arena, res_s) == 0ULL) { return BREP_ERR_OOM; }
    u64 p = 0ULL;
    while (p < a->len_t - 1ULL) {
      if (fmpz_poly_mul(ctx, tmp, res_s, &b->c[0]) == 0ULL) { return BREP_ERR_OOM; }
      if (fmpz_poly_set(ctx->arena, res_s, tmp) == 0ULL) { return BREP_ERR_OOM; }
      p = p + 1ULL;
    }
    if (sign != 0ULL) {
      if (fmpz_poly_neg(ctx, tmp, res_s) == 0ULL) { return BREP_ERR_OOM; }
      if (fmpz_poly_set(ctx->arena, res_s, tmp) == 0ULL) { return BREP_ERR_OOM; }
    }
    return BREP_OK;
  }
  if (fmpz_poly_one(ctx->arena, g_p) == 0ULL) { return BREP_ERR_OOM; }
  if (fmpz_poly_one(ctx->arena, h_p) == 0ULL) { return BREP_ERR_OOM; }
  u64 iter = 0ULL;
  while (b->len_t > 1ULL) {
    if (iter > 256ULL) { return BREP_ERR_BUDGET; }
    iter = iter + 1ULL;
    u64 da = a->len_t - 1ULL;
    u64 db = b->len_t - 1ULL;
    u64 delta = da - db;
    if (((da & db & 1ULL) != 0ULL)) {
      sign = sign ^ 1ULL;
    }
    if (brep_biv_pseudo_rem_t(ctx, r, a, b) != BREP_OK) { return BREP_ERR_OOM; }
    if (r->len_t == 0ULL) {
      fmpz_poly_zero(res_s);
      return BREP_OK;
    }
    /* Exact subresultant divisor: div = g_p * h_p^delta */
    if (fmpz_poly_set(ctx->arena, div, g_p) == 0ULL) { return BREP_ERR_OOM; }
    u64 k = 0ULL;
    while (k < delta) {
      if (fmpz_poly_mul(ctx, tmp, div, h_p) == 0ULL) { return BREP_ERR_OOM; }
      if (fmpz_poly_set(ctx->arena, div, tmp) == 0ULL) { return BREP_ERR_OOM; }
      k = k + 1ULL;
    }
    /* Divide every coefficient of r by div exactly! */
    u64 j = 0ULL;
    while (j < r->len_t) {
      if (fmpz_poly_is_zero(&r->c[j]) == 0ULL) {
        if (fmpz_poly_divexact(ctx, tmp, &r->c[j], div) == 0ULL) { return BREP_ERR_OOM; }
        if (fmpz_poly_set(ctx->arena, &r->c[j], tmp) == 0ULL) { return BREP_ERR_OOM; }
      }
      j = j + 1ULL;
    }
    brep_biv_normalise(r);
    /* Update g_p = lc_t(b), h_p = g_p^delta / h_p^{delta - 1} (for delta >= 1) */
    if (fmpz_poly_set(ctx->arena, g_p, &b->c[db]) == 0ULL) { return BREP_ERR_OOM; }
    if (delta == 1ULL) {
      if (fmpz_poly_set(ctx->arena, h_p, g_p) == 0ULL) { return BREP_ERR_OOM; }
    } else {
      if (delta > 1ULL) {
        if (fmpz_poly_one(ctx->arena, div) == 0ULL) { return BREP_ERR_OOM; }
        u64 p1 = 0ULL;
        while (p1 < delta) {
          if (fmpz_poly_mul(ctx, tmp, div, g_p) == 0ULL) { return BREP_ERR_OOM; }
          if (fmpz_poly_set(ctx->arena, div, tmp) == 0ULL) { return BREP_ERR_OOM; }
          p1 = p1 + 1ULL;
        }
        u64 p2 = 0ULL;
        while (p2 + 1ULL < delta) {
          if (fmpz_poly_divexact(ctx, tmp, div, h_p) == 0ULL) { return BREP_ERR_OOM; }
          if (fmpz_poly_set(ctx->arena, div, tmp) == 0ULL) { return BREP_ERR_OOM; }
          p2 = p2 + 1ULL;
        }
        if (fmpz_poly_set(ctx->arena, h_p, div) == 0ULL) { return BREP_ERR_OOM; }
      }
    }
    if (brep_biv_set(ctx->arena, a, b) != BREP_OK) { return BREP_ERR_OOM; }
    if (brep_biv_set(ctx->arena, b, r) != BREP_OK) { return BREP_ERR_OOM; }
  }
  if (b->len_t == 0ULL) {
    fmpz_poly_zero(res_s);
    return BREP_OK;
  }
  /* Final resultant = b->c[0]^{deg_t(a)} / h_p^{deg_t(a) - 1} */
  u64 da_fin = a->len_t - 1ULL;
  if (fmpz_poly_one(ctx->arena, res_s) == 0ULL) { return BREP_ERR_OOM; }
  u64 pf = 0ULL;
  while (pf < da_fin) {
    if (fmpz_poly_mul(ctx, tmp, res_s, &b->c[0]) == 0ULL) { return BREP_ERR_OOM; }
    if (fmpz_poly_set(ctx->arena, res_s, tmp) == 0ULL) { return BREP_ERR_OOM; }
    pf = pf + 1ULL;
  }
  u64 ph = 0ULL;
  while (ph + 1ULL < da_fin) {
    if (fmpz_poly_divexact(ctx, tmp, res_s, h_p) == 0ULL) { return BREP_ERR_OOM; }
    if (fmpz_poly_set(ctx->arena, res_s, tmp) == 0ULL) { return BREP_ERR_OOM; }
    ph = ph + 1ULL;
  }
  if (sign != 0ULL) {
    if (fmpz_poly_neg(ctx, tmp, res_s) == 0ULL) { return BREP_ERR_OOM; }
    if (fmpz_poly_set(ctx->arena, res_s, tmp) == 0ULL) { return BREP_ERR_OOM; }
  }
  return BREP_OK;
}

/* 11. Certified BKS horizontal box-wall non-vanishing check:
 * Sets *nz_out = 1 iff 0 NOT in p_s(s_box) (certifying no curve crossing on horizontal wall). */
u64 brep_biv_bks_wall_nonzero(QqbarCtx *qctx, u64 *nz_out,
                              const fmpz_poly_t *p_s, const arb_t *s_box, u64 prec) {
  *nz_out = 0ULL;
  if (fmpz_poly_is_zero(p_s) != 0ULL) {
    return BREP_OK;
  }
  FlintArena *arena = qctx->poly->arena;
  acb_t *zbox = (acb_t *)fmpz_poly_arena_alloc(arena, sizeof(acb_t));
  acb_t *ev = (acb_t *)fmpz_poly_arena_alloc(arena, sizeof(acb_t));
  if ((u64)zbox == 0ULL || (u64)ev == 0ULL) {
    return BREP_ERR_OOM;
  }
  acb_set_arb(zbox, s_box);
  if (qqbar_eval_poly_acb(qctx->arb, ev, p_s, zbox, prec) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (arb_is_nonzero(qctx->poly->pool, &ev->real) != 0ULL) {
    *nz_out = 1ULL;
  }
  return BREP_OK;
}
"

end

end LeanQbe.T.Examples.BRep.Src.BivPoly
