/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT `fmpz_poly` Core in Extended C0 (`Flint/Src/FmpzPoly.lean`)

High-fidelity port of upstream FLINT 3 `src/fmpz_poly/` over `Std.BigNum` (`BiPool`, `BigRat`)
and caller-supplied `FlintArena`:
* Normalization & predicates: `fmpz_poly_normalise`, `fmpz_poly_zero`, `fmpz_poly_one`,
  `fmpz_poly_set_si`, `fmpz_poly_set`, `fmpz_poly_is_zero`, `fmpz_poly_equal`
* Ring operations: `fmpz_poly_neg`, `fmpz_poly_add`, `fmpz_poly_sub`,
  `fmpz_poly_scalar_mul_fmpz`, `fmpz_poly_scalar_divexact_fmpz`, `fmpz_poly_mul`,
  `fmpz_poly_derivative`, `fmpz_poly_inflate`
* Content, division, GCD, cyclotomic, evaluation, & resultant: `fmpz_poly_content`,
  `fmpz_poly_primitive_part`, `fmpz_poly_pseudo_rem`, `fmpz_poly_gcd` (primitive Euclidean PRS),
  `fmpz_poly_divexact`, `fmpz_poly_cyclotomic`, `fmpz_poly_evaluate_fmpq` (homogeneous Horner),
  `fmpz_poly_resultant` (Cohen Algorithm 3.3.7 subresultant PRS).

Strictly acyclic, `0` externs other than `bi_*`/`br_*`, `0` exits, `0` `malloc`, `<= 4` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.FmpzPoly

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintFmpzPoly "
#include \"flint_poly_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);
extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);

/* Bump allocator (8-byte aligned) in caller-supplied FlintArena. */
// -- intentional deviation: replaces flint_malloc/flint_realloc in zero-malloc C0.
u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes) {
  if (bytes == 0ULL) {
    bytes = 8ULL;
  }
  u64 rem = arena->cap - arena->top;
  if (bytes > rem) {
    return (u8 *)0ULL;
  }
  u64 aligned = (bytes + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (aligned < bytes || aligned > rem) {
    return (u8 *)0ULL;
  }
  u8 *ptr = arena->buf + arena->top;
  arena->top = arena->top + aligned;
  return ptr;
}

/* Upstream src/fmpz_poly/fit_length.c: ensure p->alloc >= len, preserving p->coeffs[0..len). */
u64 fmpz_poly_fit_length(FlintArena *arena, fmpz_poly_t *p, u64 len) {
  if (p->alloc >= len) {
    return 1ULL;
  }
  if (len > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 *nbuf = (u64 *)fmpz_poly_arena_alloc(arena, len * 8ULL);
  if ((u64)nbuf == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < p->length) {
    nbuf[i] = p->coeffs[i];
    i = i + 1ULL;
  }
  p->coeffs = nbuf;
  p->alloc = len;
  return 1ULL;
}

/* Exact binary exponentiation of a BiPool BigInt handle: base^exp. */
u64 fmpz_poly_pow_bi(BiPool *pool, u64 base, ulong exp) {
  if (exp == 0ULL) {
    return BI_ONE;
  }
  if (base == BI_ZERO) {
    return BI_ZERO;
  }
  if (base == BI_ONE) {
    return BI_ONE;
  }
  u64 acc = BI_ONE;
  u64 b = base;
  ulong e = exp;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      acc = bi_mul(pool, acc, b);
      if (acc == BI_OOM) {
        return BI_OOM;
      }
    }
    e = e >> 1ULL;
    if (e != 0ULL) {
      b = bi_mul(pool, b, b);
      if (b == BI_OOM) {
        return BI_OOM;
      }
    }
  }
  return acc;
}

/* Upstream src/fmpz_poly/normalise.c: strip trailing BI_ZERO coefficients. */
void fmpz_poly_normalise(fmpz_poly_t *p) {
  u64 len = p->length;
  while (len > 0ULL && p->coeffs[len - 1ULL] == BI_ZERO) {
    len = len - 1ULL;
  }
  p->length = len;
}

/* Upstream src/fmpz_poly.h fmpz_poly_zero. */
void fmpz_poly_zero(fmpz_poly_t *p) {
  p->length = 0ULL;
}

/* Upstream src/fmpz_poly.h fmpz_poly_one. */
u64 fmpz_poly_one(FlintArena *arena, fmpz_poly_t *p) {
  if (fmpz_poly_fit_length(arena, p, 1ULL) == 0ULL) {
    return 0ULL;
  }
  p->coeffs[0ULL] = BI_ONE;
  p->length = 1ULL;
  return 1ULL;
}

/* Upstream src/fmpz_poly/set_si.c: set polynomial to constant signed integer v. */
u64 fmpz_poly_set_si(FlintPolyCtx *ctx, fmpz_poly_t *p, slong v) {
  if (v == 0) {
    p->length = 0ULL;
    return 1ULL;
  }
  u64 h = bi_from_i64(ctx->pool, v);
  if (h == BI_OOM) {
    return 0ULL;
  }
  if (fmpz_poly_fit_length(ctx->arena, p, 1ULL) == 0ULL) {
    return 0ULL;
  }
  p->coeffs[0ULL] = h;
  p->length = 1ULL;
  return 1ULL;
}

/* Upstream src/fmpz_poly/set.c: copy polynomial a into res. */
u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a) {
  if (res == a) {
    return 1ULL;
  }
  u64 len = a->length;
  if (len == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (fmpz_poly_fit_length(arena, res, len) == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    res->coeffs[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  res->length = len;
  return 1ULL;
}

/* Upstream src/fmpz_poly.h fmpz_poly_is_zero. */
u64 fmpz_poly_is_zero(const fmpz_poly_t *p) {
  return (p->length == 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/fmpz_poly/equal.c: exact coefficient-wise equality on normalized polys. */
u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b) {
  if (a->length != b->length) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < a->length) {
    if (bi_cmp(pool, a->coeffs[i], b->coeffs[i]) != 0) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpz_poly/neg.c: res = -a (aliasing-safe). */
u64 fmpz_poly_neg(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *a) {
  u64 len = a->length;
  if (len == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (fmpz_poly_fit_length(ctx->arena, res, len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < len) {
    u64 c = bi_neg(pool, a->coeffs[i]);
    if (c == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = c;
    i = i + 1ULL;
  }
  res->length = len;
  fmpz_poly_normalise(res);
  return 1ULL;
}

/* Upstream src/fmpz_poly/add.c: res = a + b (aliasing-safe). */
u64 fmpz_poly_add(FlintPolyCtx *ctx, fmpz_poly_t *res,
                  const fmpz_poly_t *a, const fmpz_poly_t *b) {
  u64 la = a->length;
  u64 lb = b->length;
  u64 maxl = (la > lb) ? la : lb;
  if (maxl == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (fmpz_poly_fit_length(ctx->arena, res, maxl) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 minl = (la < lb) ? la : lb;
  u64 i = 0ULL;
  while (i < minl) {
    u64 s = bi_add(pool, a->coeffs[i], b->coeffs[i]);
    if (s == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = s;
    i = i + 1ULL;
  }
  while (i < la) {
    res->coeffs[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  while (i < lb) {
    res->coeffs[i] = b->coeffs[i];
    i = i + 1ULL;
  }
  res->length = maxl;
  fmpz_poly_normalise(res);
  return 1ULL;
}

/* Upstream src/fmpz_poly/sub.c: res = a - b (aliasing-safe). */
u64 fmpz_poly_sub(FlintPolyCtx *ctx, fmpz_poly_t *res,
                  const fmpz_poly_t *a, const fmpz_poly_t *b) {
  u64 la = a->length;
  u64 lb = b->length;
  u64 maxl = (la > lb) ? la : lb;
  if (maxl == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (fmpz_poly_fit_length(ctx->arena, res, maxl) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 minl = (la < lb) ? la : lb;
  u64 i = 0ULL;
  while (i < minl) {
    u64 d = bi_sub(pool, a->coeffs[i], b->coeffs[i]);
    if (d == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = d;
    i = i + 1ULL;
  }
  while (i < la) {
    res->coeffs[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  while (i < lb) {
    u64 d = bi_neg(pool, b->coeffs[i]);
    if (d == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = d;
    i = i + 1ULL;
  }
  res->length = maxl;
  fmpz_poly_normalise(res);
  return 1ULL;
}

/* Upstream src/fmpz_poly/scalar_mul_fmpz.c: res = c * a (aliasing-safe). */
u64 fmpz_poly_scalar_mul_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                              const fmpz_poly_t *a, u64 c) {
  u64 len = a->length;
  if (len == 0ULL || c == BI_ZERO) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (c == BI_ONE) {
    return fmpz_poly_set(ctx->arena, res, a);
  }
  if (c == BI_NEG_ONE) {
    return fmpz_poly_neg(ctx, res, a);
  }
  if (fmpz_poly_fit_length(ctx->arena, res, len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < len) {
    u64 p = bi_mul(pool, a->coeffs[i], c);
    if (p == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = p;
    i = i + 1ULL;
  }
  res->length = len;
  fmpz_poly_normalise(res);
  return 1ULL;
}

/* Upstream src/fmpz_poly/scalar_divexact_fmpz.c: res = a / c (exact scalar division). */
u64 fmpz_poly_scalar_divexact_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                   const fmpz_poly_t *a, u64 c) {
  if (c == BI_ZERO) {
    return 0ULL;
  }
  u64 len = a->length;
  if (len == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (c == BI_ONE) {
    return fmpz_poly_set(ctx->arena, res, a);
  }
  if (c == BI_NEG_ONE) {
    return fmpz_poly_neg(ctx, res, a);
  }
  if (fmpz_poly_fit_length(ctx->arena, res, len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < len) {
    u64 q = bi_divmod(pool, a->coeffs[i], c, (u64 *)0ULL);
    if (q == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = q;
    i = i + 1ULL;
  }
  res->length = len;
  fmpz_poly_normalise(res);
  return 1ULL;
}

/* Upstream src/fmpz_poly/mul_classical.c: schoolbook product res = a * b (aliasing-safe). */
u64 fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res,
                  const fmpz_poly_t *a, const fmpz_poly_t *b) {
  u64 la = a->length;
  u64 lb = b->length;
  if (la == 0ULL || lb == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (la > 0x0FFFFFFFULL || lb > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 out_len = la + lb - 1ULL;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  u64 *tmp = (u64 *)fmpz_poly_arena_alloc(arena, out_len * 8ULL);
  if ((u64)tmp == 0ULL) {
    return 0ULL;
  }
  u64 k = 0ULL;
  while (k < out_len) {
    tmp[k] = BI_ZERO;
    k = k + 1ULL;
  }
  u64 i = 0ULL;
  while (i < la) {
    u64 ai = a->coeffs[i];
    if (ai != BI_ZERO) {
      u64 j = 0ULL;
      while (j < lb) {
        u64 bj = b->coeffs[j];
        if (bj != BI_ZERO) {
          u64 prod = bi_mul(pool, ai, bj);
          if (prod == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          u64 sum = bi_add(pool, tmp[i + j], prod);
          if (sum == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          tmp[i + j] = sum;
        }
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  while (out_len > 0ULL && tmp[out_len - 1ULL] == BI_ZERO) {
    out_len = out_len - 1ULL;
  }
  if (res->alloc >= out_len) {
    k = 0ULL;
    while (k < out_len) {
      res->coeffs[k] = tmp[k];
      k = k + 1ULL;
    }
    res->length = out_len;
    arena->top = saved_top;
    return 1ULL;
  }
  res->coeffs = tmp;
  res->alloc = la + lb - 1ULL;
  res->length = out_len;
  return 1ULL;
}

/* Upstream src/fmpz_poly/content.c: non-negative gcd of all coefficients (0 if p == 0). */
u64 fmpz_poly_content(BiPool *pool, const fmpz_poly_t *p) {
  u64 g = BI_ZERO;
  u64 i = 0ULL;
  while (i < p->length) {
    u64 ci = p->coeffs[i];
    if (ci != BI_ZERO) {
      if (g == BI_ZERO) {
        g = (bi_is_neg(pool, ci) != 0ULL) ? bi_neg(pool, ci) : ci;
      } else {
        g = bi_gcd(pool, g, ci);
      }
      if (g == BI_OOM) {
        return BI_OOM;
      }
      if (g == BI_ONE) {
        return BI_ONE;
      }
    }
    i = i + 1ULL;
  }
  return g;
}

/* Upstream src/fmpz_poly/primitive_part.c: divide by content with positive leading coeff. */
u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p) {
  if (p->length == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  BiPool *pool = ctx->pool;
  u64 c = fmpz_poly_content(pool, p);
  if (c == BI_OOM) {
    return 0ULL;
  }
  u64 d = c;
  if (bi_is_neg(pool, p->coeffs[p->length - 1ULL]) != 0ULL) {
    d = bi_neg(pool, c);
    if (d == BI_OOM) {
      return 0ULL;
    }
  }
  return fmpz_poly_scalar_divexact_fmpz(ctx, res, p, d);
}

/* Upstream src/fmpz_poly/derivative.c: res = p'(x) (aliasing-safe). */
u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p) {
  if (p->length <= 1ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  u64 out_len = p->length - 1ULL;
  if (fmpz_poly_fit_length(ctx->arena, res, out_len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 1ULL;
  while (i < p->length) {
    u64 ci = p->coeffs[i];
    if (ci == BI_ZERO) {
      res->coeffs[i - 1ULL] = BI_ZERO;
    } else {
      u64 ih = bi_from_i64(pool, (i64)i);
      if (ih == BI_OOM) {
        return 0ULL;
      }
      u64 prod = bi_mul(pool, ci, ih);
      if (prod == BI_OOM) {
        return 0ULL;
      }
      res->coeffs[i - 1ULL] = prod;
    }
    i = i + 1ULL;
  }
  res->length = out_len;
  fmpz_poly_normalise(res);
  return 1ULL;
}

/* Upstream src/fmpz_poly/pseudo_rem_cohen.c: exact lc(b)^(deg a - deg b + 1) * a = q*b + r. */
u64 fmpz_poly_pseudo_rem(FlintPolyCtx *ctx, fmpz_poly_t *r,
                         const fmpz_poly_t *a, const fmpz_poly_t *b) {
  u64 lenB = b->length;
  if (lenB == 0ULL) {
    return 0ULL;
  }
  u64 lenA = a->length;
  if (lenA < lenB) {
    return fmpz_poly_set(ctx->arena, r, a);
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  u64 *w = (u64 *)fmpz_poly_arena_alloc(arena, lenA * 8ULL);
  if ((u64)w == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < lenA) {
    w[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  u64 lb = b->coeffs[lenB - 1ULL];
  u64 total_steps = lenA - lenB + 1ULL;
  u64 steps = 0ULL;
  u64 cur = lenA;
  while (cur >= lenB) {
    u64 c = w[cur - 1ULL];
    if (c != BI_ZERO) {
      u64 shift = cur - lenB;
      i = 0ULL;
      while (i < shift) {
        if (w[i] != BI_ZERO) {
          u64 t = bi_mul(pool, w[i], lb);
          if (t == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          w[i] = t;
        }
        i = i + 1ULL;
      }
      while (i + 1ULL < cur) {
        u64 t1 = (w[i] == BI_ZERO) ? BI_ZERO : bi_mul(pool, w[i], lb);
        if (t1 == BI_OOM) {
          arena->top = saved_top;
          return 0ULL;
        }
        u64 bi = b->coeffs[i - shift];
        u64 t2 = (bi == BI_ZERO) ? BI_ZERO : bi_mul(pool, c, bi);
        if (t2 == BI_OOM) {
          arena->top = saved_top;
          return 0ULL;
        }
        u64 diff = bi_sub(pool, t1, t2);
        if (diff == BI_OOM) {
          arena->top = saved_top;
          return 0ULL;
        }
        w[i] = diff;
        i = i + 1ULL;
      }
      w[cur - 1ULL] = BI_ZERO;
      steps = steps + 1ULL;
    }
    cur = cur - 1ULL;
  }
  u64 rlen = lenB - 1ULL;
  while (rlen > 0ULL && w[rlen - 1ULL] == BI_ZERO) {
    rlen = rlen - 1ULL;
  }
  if (rlen > 0ULL && steps < total_steps) {
    u64 mult = fmpz_poly_pow_bi(pool, lb, total_steps - steps);
    if (mult == BI_OOM) {
      arena->top = saved_top;
      return 0ULL;
    }
    i = 0ULL;
    while (i < rlen) {
      if (w[i] != BI_ZERO) {
        u64 scaled = bi_mul(pool, w[i], mult);
        if (scaled == BI_OOM) {
          arena->top = saved_top;
          return 0ULL;
        }
        w[i] = scaled;
      }
      i = i + 1ULL;
    }
  }
  if (r->alloc >= rlen) {
    i = 0ULL;
    while (i < rlen) {
      r->coeffs[i] = w[i];
      i = i + 1ULL;
    }
    r->length = rlen;
    arena->top = saved_top;
    return 1ULL;
  }
  r->coeffs = w;
  r->alloc = lenA;
  r->length = rlen;
  return 1ULL;
}

/* Upstream src/fmpz_poly/gcd.c: primitive Euclidean PRS exact GCD over Z[x]. */
u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                  const fmpz_poly_t *a, const fmpz_poly_t *b) {
  BiPool *pool = ctx->pool;
  FlintArena *arena = ctx->arena;
  if (a->length == 0ULL && b->length == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (a->length == 0ULL) {
    if (bi_is_neg(pool, b->coeffs[b->length - 1ULL]) != 0ULL) {
      return fmpz_poly_neg(ctx, res, b);
    }
    return fmpz_poly_set(arena, res, b);
  }
  if (b->length == 0ULL) {
    if (bi_is_neg(pool, a->coeffs[a->length - 1ULL]) != 0ULL) {
      return fmpz_poly_neg(ctx, res, a);
    }
    return fmpz_poly_set(arena, res, a);
  }
  u64 ca = fmpz_poly_content(pool, a);
  u64 cb = fmpz_poly_content(pool, b);
  if (ca == BI_OOM || cb == BI_OOM) {
    return 0ULL;
  }
  u64 cg = bi_gcd(pool, ca, cb);
  if (cg == BI_OOM) {
    return 0ULL;
  }
  u64 maxl = (a->length > b->length) ? a->length : b->length;
  u64 minl = (a->length < b->length) ? a->length : b->length;
  if (fmpz_poly_fit_length(arena, res, minl) == 0ULL) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  fmpz_poly_t *u = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *v = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *r = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  u64 *ub = (u64 *)fmpz_poly_arena_alloc(arena, maxl * 8ULL);
  u64 *vb = (u64 *)fmpz_poly_arena_alloc(arena, maxl * 8ULL);
  u64 *rb = (u64 *)fmpz_poly_arena_alloc(arena, maxl * 8ULL);
  if ((u64)u == 0ULL || (u64)v == 0ULL || (u64)r == 0ULL ||
      (u64)ub == 0ULL || (u64)vb == 0ULL || (u64)rb == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u->coeffs = ub;
  u->length = 0ULL;
  u->alloc = maxl;
  v->coeffs = vb;
  v->length = 0ULL;
  v->alloc = maxl;
  r->coeffs = rb;
  r->length = 0ULL;
  r->alloc = maxl;
  if (a->length >= b->length) {
    if (fmpz_poly_primitive_part(ctx, u, a) == 0ULL ||
        fmpz_poly_primitive_part(ctx, v, b) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
  } else {
    if (fmpz_poly_primitive_part(ctx, u, b) == 0ULL ||
        fmpz_poly_primitive_part(ctx, v, a) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
  }
  u64 loop_top = arena->top;
  while (v->length > 0ULL) {
    if (v->length == 1ULL) {
      u->coeffs[0ULL] = BI_ONE;
      u->length = 1ULL;
      break;
    }
    if (fmpz_poly_pseudo_rem(ctx, r, u, v) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (r->length == 0ULL) {
      if (fmpz_poly_set(arena, u, v) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
      break;
    }
    if (fmpz_poly_primitive_part(ctx, r, r) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (fmpz_poly_set(arena, u, v) == 0ULL || fmpz_poly_set(arena, v, r) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    arena->top = loop_top;
  }
  u64 ok = fmpz_poly_scalar_mul_fmpz(ctx, res, u, cg);
  arena->top = saved_top;
  return ok;
}

/* Upstream src/fmpz_poly/divexact.c: exact division over Z[x]; returns 1 iff b | a. */
u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                       const fmpz_poly_t *a, const fmpz_poly_t *b) {
  u64 lenB = b->length;
  if (lenB == 0ULL) {
    return 0ULL;
  }
  u64 lenA = a->length;
  if (lenA == 0ULL) {
    q->length = 0ULL;
    return 1ULL;
  }
  if (lenA < lenB) {
    return 0ULL;
  }
  u64 lenQ = lenA - lenB + 1ULL;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  u64 *w = (u64 *)fmpz_poly_arena_alloc(arena, lenA * 8ULL);
  u64 *qbuf = (u64 *)fmpz_poly_arena_alloc(arena, lenQ * 8ULL);
  u64 *rem_slot = (u64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  if ((u64)w == 0ULL || (u64)qbuf == 0ULL || (u64)rem_slot == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < lenA) {
    w[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  u64 lb = b->coeffs[lenB - 1ULL];
  u64 k = lenQ;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 c = w[k + lenB - 1ULL];
    if (c == BI_ZERO) {
      qbuf[k] = BI_ZERO;
    } else {
      u64 qv = bi_divmod(pool, c, lb, rem_slot);
      if (qv == BI_OOM || *rem_slot != BI_ZERO) {
        arena->top = saved_top;
        return 0ULL;
      }
      qbuf[k] = qv;
      u64 j = 0ULL;
      while (j < lenB) {
        u64 bj = b->coeffs[j];
        if (bj != BI_ZERO) {
          u64 prod = bi_mul(pool, qv, bj);
          if (prod == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          u64 diff = bi_sub(pool, w[k + j], prod);
          if (diff == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          w[k + j] = diff;
        }
        j = j + 1ULL;
      }
    }
  }
  i = 0ULL;
  while (i + 1ULL < lenB) {
    if (w[i] != BI_ZERO) {
      arena->top = saved_top;
      return 0ULL;
    }
    i = i + 1ULL;
  }
  u64 qlen = lenQ;
  while (qlen > 0ULL && qbuf[qlen - 1ULL] == BI_ZERO) {
    qlen = qlen - 1ULL;
  }
  if (q->alloc >= qlen) {
    i = 0ULL;
    while (i < qlen) {
      q->coeffs[i] = qbuf[i];
      i = i + 1ULL;
    }
    q->length = qlen;
    arena->top = saved_top;
    return 1ULL;
  }
  q->coeffs = qbuf;
  q->alloc = lenQ;
  q->length = qlen;
  return 1ULL;
}

/* Upstream src/fmpz_poly/inflate.c: compute res(x) = a(x^n) for n >= 1 (aliasing-safe). */
u64 fmpz_poly_inflate(FlintArena *arena, fmpz_poly_t *res,
                      const fmpz_poly_t *a, ulong n) {
  if (a->length == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (n == 1ULL || a->length == 1ULL) {
    return fmpz_poly_set(arena, res, a);
  }
  if (n == 0ULL || n > 0x0FFFFFFFULL || a->length > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 deg = a->length - 1ULL;
  if (deg > 0x0FFFFFFFULL / n) {
    return 0ULL;
  }
  u64 out_len = deg * n + 1ULL;
  u64 saved_top = arena->top;
  u64 *tmp = (u64 *)fmpz_poly_arena_alloc(arena, out_len * 8ULL);
  if ((u64)tmp == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < out_len) {
    tmp[i] = BI_ZERO;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < a->length) {
    tmp[i * n] = a->coeffs[i];
    i = i + 1ULL;
  }
  if (res->alloc >= out_len) {
    i = 0ULL;
    while (i < out_len) {
      res->coeffs[i] = tmp[i];
      i = i + 1ULL;
    }
    res->length = out_len;
    arena->top = saved_top;
    return 1ULL;
  }
  res->coeffs = tmp;
  res->alloc = out_len;
  res->length = out_len;
  return 1ULL;
}

/* Upstream src/fmpz_poly/cyclotomic.c: exact n-th cyclotomic polynomial Phi_n(x). */
u64 fmpz_poly_cyclotomic(FlintPolyCtx *ctx, fmpz_poly_t *res, ulong n) {
  FlintArena *arena = ctx->arena;
  if (n == 0ULL) {
    return fmpz_poly_one(arena, res);
  }
  if (n > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 cap = n + 1ULL;
  if (fmpz_poly_fit_length(arena, res, cap) == 0ULL) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  fmpz_poly_t *cur = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *exp_p = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *nxt = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  u64 *cb = (u64 *)fmpz_poly_arena_alloc(arena, cap * 8ULL);
  u64 *eb = (u64 *)fmpz_poly_arena_alloc(arena, cap * 8ULL);
  u64 *nb = (u64 *)fmpz_poly_arena_alloc(arena, cap * 8ULL);
  if ((u64)cur == 0ULL || (u64)exp_p == 0ULL || (u64)nxt == 0ULL ||
      (u64)cb == 0ULL || (u64)eb == 0ULL || (u64)nb == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  cur->coeffs = cb;
  cur->alloc = cap;
  cur->coeffs[0ULL] = BI_NEG_ONE;
  cur->coeffs[1ULL] = BI_ONE;
  cur->length = 2ULL;
  exp_p->coeffs = eb;
  exp_p->alloc = cap;
  exp_p->length = 0ULL;
  nxt->coeffs = nb;
  nxt->alloc = cap;
  nxt->length = 0ULL;
  u64 loop_top = arena->top;
  ulong m = n;
  ulong rad = 1ULL;
  ulong p = 2ULL;
  while (p <= m / p) {
    if ((m % p) == 0ULL) {
      rad = rad * p;
      while ((m % p) == 0ULL) {
        m = m / p;
      }
      if (fmpz_poly_inflate(arena, exp_p, cur, p) == 0ULL ||
          fmpz_poly_divexact(ctx, nxt, exp_p, cur) == 0ULL ||
          fmpz_poly_set(arena, cur, nxt) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
      arena->top = loop_top;
    }
    p = (p == 2ULL) ? 3ULL : (p + 2ULL);
  }
  if (m > 1ULL) {
    rad = rad * m;
    if (fmpz_poly_inflate(arena, exp_p, cur, m) == 0ULL ||
        fmpz_poly_divexact(ctx, nxt, exp_p, cur) == 0ULL ||
        fmpz_poly_set(arena, cur, nxt) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    arena->top = loop_top;
  }
  ulong mult = n / rad;
  u64 ok = fmpz_poly_inflate(arena, res, cur, mult);
  arena->top = saved_top;
  return ok;
}

/* Upstream src/fmpz_poly/evaluate_fmpq.c: exact homogeneous Horner evaluation P(x). */
u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                            const fmpz_poly_t *p, const BigRat *x) {
  if (p->length == 0ULL) {
    res->num = BI_ZERO;
    res->den = BI_ONE;
    return 1ULL;
  }
  if (p->length == 1ULL || x->num == BI_ZERO) {
    res->num = p->coeffs[0ULL];
    res->den = BI_ONE;
    return 1ULL;
  }
  u64 xnum = x->num;
  u64 xden = x->den;
  u64 num = p->coeffs[p->length - 1ULL];
  u64 qpow = BI_ONE;
  u64 i = p->length - 1ULL;
  while (i > 0ULL) {
    i = i - 1ULL;
    num = bi_mul(pool, num, xnum);
    if (num == BI_OOM) {
      return 0ULL;
    }
    qpow = bi_mul(pool, qpow, xden);
    if (qpow == BI_OOM) {
      return 0ULL;
    }
    u64 ci = p->coeffs[i];
    if (ci != BI_ZERO) {
      u64 term = bi_mul(pool, ci, qpow);
      if (term == BI_OOM) {
        return 0ULL;
      }
      num = bi_add(pool, num, term);
      if (num == BI_OOM) {
        return 0ULL;
      }
    }
  }
  return br_normalize(pool, res, num, qpow);
}

/* Upstream src/fmpz_poly/resultant_euclidean.c: Cohen Alg. 3.3.7 subresultant PRS resultant. */
u64 fmpz_poly_resultant(FlintPolyCtx *ctx, const fmpz_poly_t *a, const fmpz_poly_t *b) {
  BiPool *pool = ctx->pool;
  FlintArena *arena = ctx->arena;
  if (a->length == 0ULL || b->length == 0ULL) {
    return BI_ZERO;
  }
  if (a->length == 1ULL && b->length == 1ULL) {
    return BI_ONE;
  }
  if (a->length == 1ULL) {
    return fmpz_poly_pow_bi(pool, a->coeffs[0ULL], b->length - 1ULL);
  }
  if (b->length == 1ULL) {
    return fmpz_poly_pow_bi(pool, b->coeffs[0ULL], a->length - 1ULL);
  }
  u64 ca = fmpz_poly_content(pool, a);
  u64 cb = fmpz_poly_content(pool, b);
  if (ca == BI_OOM || cb == BI_OOM) {
    return BI_OOM;
  }
  u64 t1 = fmpz_poly_pow_bi(pool, ca, b->length - 1ULL);
  u64 t2 = fmpz_poly_pow_bi(pool, cb, a->length - 1ULL);
  if (t1 == BI_OOM || t2 == BI_OOM) {
    return BI_OOM;
  }
  u64 t = bi_mul(pool, t1, t2);
  if (t == BI_OOM) {
    return BI_OOM;
  }
  u64 maxl = (a->length > b->length) ? a->length : b->length;
  u64 saved_top = arena->top;
  fmpz_poly_t *u = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *v = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *r = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  u64 *ub = (u64 *)fmpz_poly_arena_alloc(arena, maxl * 8ULL);
  u64 *vb = (u64 *)fmpz_poly_arena_alloc(arena, maxl * 8ULL);
  u64 *rb = (u64 *)fmpz_poly_arena_alloc(arena, maxl * 8ULL);
  if ((u64)u == 0ULL || (u64)v == 0ULL || (u64)r == 0ULL ||
      (u64)ub == 0ULL || (u64)vb == 0ULL || (u64)rb == 0ULL) {
    arena->top = saved_top;
    return BI_OOM;
  }
  u->coeffs = ub;
  u->length = 0ULL;
  u->alloc = maxl;
  v->coeffs = vb;
  v->length = 0ULL;
  v->alloc = maxl;
  r->coeffs = rb;
  r->length = 0ULL;
  r->alloc = maxl;
  u64 neg_sign = 0ULL;
  if (a->length >= b->length) {
    if (fmpz_poly_scalar_divexact_fmpz(ctx, u, a, ca) == 0ULL ||
        fmpz_poly_scalar_divexact_fmpz(ctx, v, b, cb) == 0ULL) {
      arena->top = saved_top;
      return BI_OOM;
    }
  } else {
    if ((((a->length - 1ULL) & 1ULL) != 0ULL) && (((b->length - 1ULL) & 1ULL) != 0ULL)) {
      neg_sign = 1ULL;
    }
    if (fmpz_poly_scalar_divexact_fmpz(ctx, u, b, cb) == 0ULL ||
        fmpz_poly_scalar_divexact_fmpz(ctx, v, a, ca) == 0ULL) {
      arena->top = saved_top;
      return BI_OOM;
    }
  }
  u64 g = BI_ONE;
  u64 h = BI_ONE;
  u64 loop_top = arena->top;
  while (v->length > 1ULL) {
    u64 degU = u->length - 1ULL;
    u64 degV = v->length - 1ULL;
    u64 d = degU - degV;
    if ((degU & 1ULL) != 0ULL && (degV & 1ULL) != 0ULL) {
      neg_sign = neg_sign ^ 1ULL;
    }
    if (fmpz_poly_pseudo_rem(ctx, r, u, v) == 0ULL) {
      arena->top = saved_top;
      return BI_OOM;
    }
    if (r->length == 0ULL) {
      arena->top = saved_top;
      return BI_ZERO;
    }
    if (fmpz_poly_set(arena, u, v) == 0ULL) {
      arena->top = saved_top;
      return BI_OOM;
    }
    u64 hd = fmpz_poly_pow_bi(pool, h, d);
    if (hd == BI_OOM) {
      arena->top = saved_top;
      return BI_OOM;
    }
    u64 div_gh = bi_mul(pool, g, hd);
    if (div_gh == BI_OOM) {
      arena->top = saved_top;
      return BI_OOM;
    }
    if (fmpz_poly_scalar_divexact_fmpz(ctx, v, r, div_gh) == 0ULL) {
      arena->top = saved_top;
      return BI_OOM;
    }
    g = u->coeffs[u->length - 1ULL];
    if (d == 1ULL) {
      h = g;
    } else if (d > 1ULL) {
      u64 gd = fmpz_poly_pow_bi(pool, g, d);
      u64 hm1 = fmpz_poly_pow_bi(pool, h, d - 1ULL);
      if (gd == BI_OOM || hm1 == BI_OOM) {
        arena->top = saved_top;
        return BI_OOM;
      }
      h = bi_divmod(pool, gd, hm1, (u64 *)0ULL);
      if (h == BI_OOM) {
        arena->top = saved_top;
        return BI_OOM;
      }
    }
    arena->top = loop_top;
  }
  u64 degU = u->length - 1ULL;
  u64 num = fmpz_poly_pow_bi(pool, v->coeffs[0ULL], degU);
  u64 den = fmpz_poly_pow_bi(pool, h, degU - 1ULL);
  if (num == BI_OOM || den == BI_OOM) {
    arena->top = saved_top;
    return BI_OOM;
  }
  u64 rv = bi_divmod(pool, num, den, (u64 *)0ULL);
  if (rv == BI_OOM) {
    arena->top = saved_top;
    return BI_OOM;
  }
  rv = bi_mul(pool, rv, t);
  if (rv == BI_OOM) {
    arena->top = saved_top;
    return BI_OOM;
  }
  if (neg_sign != 0ULL) {
    rv = bi_neg(pool, rv);
  }
  arena->top = saved_top;
  return rv;
}
"

/-- Self-contained `fmpz_poly` + `Std.BigNum` QBE module (`0` externs, `0` exits, acyclic). -/
def flintFmpzPolyMod : Module := ⟨bigNumMod.fns ++ flintFmpzPoly_fns, [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.FmpzPoly
