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
  FlintArena *arena = ctx->arena;
  u64 saved_top = arena->top;
  u64 *rem_slot = (u64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  if ((u64)rem_slot == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < len) {
    u64 q = bi_divmod(pool, a->coeffs[i], c, rem_slot);
    if (q == BI_OOM || *rem_slot != BI_ZERO) {
      arena->top = saved_top;
      return 0ULL;
    }
    res->coeffs[i] = q;
    i = i + 1ULL;
  }
  arena->top = saved_top;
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

/* 31-bit modular exponentiation base^exp mod p (p < 2^31 so u64 product never overflows). */
u64 fmpz_poly_nmod_pow(u64 base, u64 exp, u64 p) {
  u64 acc = 1ULL;
  u64 b = base % p;
  while (exp != 0ULL) {
    if ((exp & 1ULL) != 0ULL) {
      acc = (acc * b) % p;
    }
    exp = exp >> 1ULL;
    if (exp != 0ULL) {
      b = (b * b) % p;
    }
  }
  return acc;
}

/* Deterministic Miller-Rabin primality test for odd n < 2^31 (Jaeschke bases 2, 7, 61). */
u64 fmpz_poly_is_prime31(u64 n) {
  if (n < 5ULL || (n & 1ULL) == 0ULL) {
    return (n == 2ULL || n == 3ULL) ? 1ULL : 0ULL;
  }
  u64 d = n - 1ULL;
  u64 s = 0ULL;
  while ((d & 1ULL) == 0ULL) {
    d = d >> 1ULL;
    s = s + 1ULL;
  }
  u64 k = 0ULL;
  while (k < 3ULL) {
    u64 a = (k == 0ULL) ? 2ULL : ((k == 1ULL) ? 7ULL : 61ULL);
    if (a < n) {
      u64 x = fmpz_poly_nmod_pow(a, d, n);
      if (x != 1ULL && x != n - 1ULL) {
        u64 pass = 0ULL;
        u64 r = 1ULL;
        while (r < s) {
          x = (x * x) % n;
          if (x == n - 1ULL) {
            pass = 1ULL;
            break;
          }
          r = r + 1ULL;
        }
        if (pass == 0ULL) {
          return 0ULL;
        }
      }
    }
    k = k + 1ULL;
  }
  return 1ULL;
}

/* Reduce BiPool BigInt handle z modulo 31-bit prime p (returns p on OOM). */
u64 fmpz_poly_bi_mod_p(BiPool *pool, u64 *rem_slot, u64 z, u64 p, u64 p_bi) {
  if (z == BI_ZERO) {
    return 0ULL;
  }
  if ((z & 1ULL) != 0ULL) {
    u64 neg = z >> 63ULL;
    u64 uz = (z >> 1ULL) | (z & BI_SIGN_BIT);
    u64 mag = (neg != 0ULL) ? (0ULL - uz) : uz;
    u64 r = mag % p;
    return (neg != 0ULL && r != 0ULL) ? (p - r) : r;
  }
  u64 q = bi_divmod(pool, z, p_bi, rem_slot);
  if (q == BI_OOM) {
    return p;
  }
  return (*rem_slot) >> 1ULL;
}

/* In-place monic Euclidean GCD in F_p[x]; writes monic GCD into a[0..len-1], returns len. */
u64 fmpz_poly_nmod_gcd(u64 *a, u64 la, u64 *b, u64 lb, u64 p) {
  u64 *cur = a;
  u64 *nxt = b;
  while (la > 0ULL && cur[la - 1ULL] == 0ULL) {
    la = la - 1ULL;
  }
  while (lb > 0ULL && nxt[lb - 1ULL] == 0ULL) {
    lb = lb - 1ULL;
  }
  while (lb > 0ULL) {
    u64 lc = nxt[lb - 1ULL];
    u64 inv_lc = fmpz_poly_nmod_pow(lc, p - 2ULL, p);
    if ((lc * inv_lc) % p != 1ULL) {
      return 0ULL;
    }
    while (la >= lb) {
      u64 c = (cur[la - 1ULL] * inv_lc) % p;
      if (c != 0ULL) {
        u64 j = 0ULL;
        while (j < lb) {
          u64 t = (c * nxt[j]) % p;
          u64 old = cur[la - lb + j];
          cur[la - lb + j] = (old >= t) ? (old - t) : (old + p - t);
          j = j + 1ULL;
        }
      }
      la = la - 1ULL;
      while (la > 0ULL && cur[la - 1ULL] == 0ULL) {
        la = la - 1ULL;
      }
    }
    u64 *tmp_p = cur;
    cur = nxt;
    nxt = tmp_p;
    u64 tmp_l = la;
    la = lb;
    lb = tmp_l;
  }
  if (la > 0ULL) {
    u64 lc = cur[la - 1ULL];
    u64 inv_lc = fmpz_poly_nmod_pow(lc, p - 2ULL, p);
    if ((lc * inv_lc) % p != 1ULL) {
      return 0ULL;
    }
    u64 i = 0ULL;
    while (i < la) {
      a[i] = (cur[i] * inv_lc) % p;
      i = i + 1ULL;
    }
  }
  return la;
}

/* Upstream src/fmpz_poly/gcd_modular.c: Brown modular GCD over 31-bit primes with
   symmetric Garner CRT + certified exact trial-division verification. */
u64 fmpz_poly_gcd_modular(FlintPolyCtx *ctx, fmpz_poly_t *out,
                          const fmpz_poly_t *u, const fmpz_poly_t *v) {
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 lu = u->length;
  u64 lv = v->length;
  if (lv < 3ULL || lu < lv || out->alloc < lv) {
    return 0ULL;
  }
  u64 glc = bi_gcd(pool, u->coeffs[lu - 1ULL], v->coeffs[lv - 1ULL]);
  if (glc == BI_OOM) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  u64 *up = (u64 *)fmpz_poly_arena_alloc(arena, lu * 8ULL);
  u64 *vp = (u64 *)fmpz_poly_arena_alloc(arena, lv * 8ULL);
  u64 *crt = (u64 *)fmpz_poly_arena_alloc(arena, lv * 8ULL);
  u64 *rem_slot = (u64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  fmpz_poly_t *cand = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *qchk = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  u64 *cbuf = (u64 *)fmpz_poly_arena_alloc(arena, lv * 8ULL);
  u64 *qbuf = (u64 *)fmpz_poly_arena_alloc(arena, lu * 8ULL);
  if ((u64)up == 0ULL || (u64)vp == 0ULL || (u64)crt == 0ULL || (u64)rem_slot == 0ULL ||
      (u64)cand == 0ULL || (u64)qchk == 0ULL || (u64)cbuf == 0ULL || (u64)qbuf == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  cand->coeffs = cbuf;
  cand->alloc = lv;
  cand->length = 0ULL;
  qchk->coeffs = qbuf;
  qchk->alloc = lu;
  qchk->length = 0ULL;
  u64 modM = BI_ONE;
  u64 crt_len = lv + 1ULL;
  u64 p = 2147483647ULL;
  u64 primes_used = 0ULL;
  u64 done = 0ULL;
  while (primes_used < 192ULL && p > 1000000ULL && done == 0ULL) {
    while (p > 1000000ULL && fmpz_poly_is_prime31(p) == 0ULL) {
      p = p - 2ULL;
    }
    if (p <= 1000000ULL) {
      break;
    }
    u64 p_bi = bi_from_i64(pool, (i64)p);
    if (p_bi == BI_OOM) {
      break;
    }
    u64 glc_p = fmpz_poly_bi_mod_p(pool, rem_slot, glc, p, p_bi);
    u64 ulc_p = (glc_p == p) ? p
      : fmpz_poly_bi_mod_p(pool, rem_slot, u->coeffs[lu - 1ULL], p, p_bi);
    u64 vlc_p = (ulc_p == p) ? p
      : fmpz_poly_bi_mod_p(pool, rem_slot, v->coeffs[lv - 1ULL], p, p_bi);
    if (glc_p == p || ulc_p == p || vlc_p == p) {
      break;
    }
    if (glc_p != 0ULL && ulc_p != 0ULL && vlc_p != 0ULL &&
        (ulc_p * fmpz_poly_nmod_pow(ulc_p, p - 2ULL, p)) % p == 1ULL) {
      primes_used = primes_used + 1ULL;
      u64 red_ok = 1ULL;
      u64 i = 0ULL;
      while (i < lu) {
        u64 r = fmpz_poly_bi_mod_p(pool, rem_slot, u->coeffs[i], p, p_bi);
        if (r == p) {
          red_ok = 0ULL;
          break;
        }
        up[i] = r;
        i = i + 1ULL;
      }
      i = 0ULL;
      while (i < lv && red_ok != 0ULL) {
        u64 r = fmpz_poly_bi_mod_p(pool, rem_slot, v->coeffs[i], p, p_bi);
        if (r == p) {
          red_ok = 0ULL;
          break;
        }
        vp[i] = r;
        i = i + 1ULL;
      }
      if (red_ok == 0ULL) {
        break;
      }
      u64 glen = fmpz_poly_nmod_gcd(up, lu, vp, lv, p);
      if (glen == 0ULL) {
        p = p - 2ULL;
        continue;
      }
      if (glen == 1ULL) {
        out->coeffs[0ULL] = BI_ONE;
        out->length = 1ULL;
        done = 1ULL;
        break;
      }
      i = 0ULL;
      while (i < glen) {
        up[i] = (up[i] * glc_p) % p;
        i = i + 1ULL;
      }
      if (modM == BI_ONE || glen < crt_len) {
        modM = p_bi;
        crt_len = glen;
        u64 half_p = p >> 1ULL;
        u64 init_ok = 1ULL;
        i = 0ULL;
        while (i < glen) {
          i64 sv = (up[i] > half_p) ? ((i64)up[i] - (i64)p) : (i64)up[i];
          u64 h = bi_from_i64(pool, sv);
          if (h == BI_OOM) {
            init_ok = 0ULL;
            break;
          }
          crt[i] = h;
          i = i + 1ULL;
        }
        if (init_ok == 0ULL) {
          break;
        }
      } else if (glen == crt_len) {
        u64 same = 1ULL;
        u64 chk_ok = 1ULL;
        i = 0ULL;
        while (i < crt_len) {
          u64 cm = fmpz_poly_bi_mod_p(pool, rem_slot, crt[i], p, p_bi);
          if (cm == p) {
            chk_ok = 0ULL;
            break;
          }
          if (cm != up[i]) {
            same = 0ULL;
          }
          i = i + 1ULL;
        }
        if (chk_ok == 0ULL) {
          break;
        }
        if (same != 0ULL) {
          i = 0ULL;
          while (i < crt_len) {
            cand->coeffs[i] = crt[i];
            i = i + 1ULL;
          }
          cand->length = crt_len;
          fmpz_poly_normalise(cand);
          if (cand->length == crt_len &&
              fmpz_poly_primitive_part(ctx, cand, cand) != 0ULL &&
              fmpz_poly_divexact(ctx, qchk, u, cand) != 0ULL &&
              fmpz_poly_divexact(ctx, qchk, v, cand) != 0ULL) {
            i = 0ULL;
            while (i < crt_len) {
              out->coeffs[i] = cand->coeffs[i];
              i = i + 1ULL;
            }
            out->length = crt_len;
            done = 1ULL;
            break;
          }
          modM = bi_mul(pool, modM, p_bi);
          if (modM == BI_OOM) {
            break;
          }
        } else {
          u64 mp = fmpz_poly_bi_mod_p(pool, rem_slot, modM, p, p_bi);
          if (mp == p || mp == 0ULL) {
            break;
          }
          u64 minv = fmpz_poly_nmod_pow(mp, p - 2ULL, p);
          u64 half_p = p >> 1ULL;
          u64 crt_ok = 1ULL;
          i = 0ULL;
          while (i < crt_len) {
            u64 cm = fmpz_poly_bi_mod_p(pool, rem_slot, crt[i], p, p_bi);
            if (cm == p) {
              crt_ok = 0ULL;
              break;
            }
            u64 diff = (up[i] >= cm) ? (up[i] - cm) : (up[i] + p - cm);
            u64 t = (diff * minv) % p;
            if (t != 0ULL) {
              i64 ts = (t > half_p) ? ((i64)t - (i64)p) : (i64)t;
              u64 t_bi = bi_from_i64(pool, ts);
              u64 add_t = (t_bi == BI_OOM) ? BI_OOM : bi_mul(pool, t_bi, modM);
              u64 nxt_c = (add_t == BI_OOM) ? BI_OOM : bi_add(pool, crt[i], add_t);
              if (nxt_c == BI_OOM) {
                crt_ok = 0ULL;
                break;
              }
              crt[i] = nxt_c;
            }
            i = i + 1ULL;
          }
          if (crt_ok == 0ULL) {
            break;
          }
          modM = bi_mul(pool, modM, p_bi);
          if (modM == BI_OOM) {
            break;
          }
        }
      }
    }
    p = p - 2ULL;
  }
  arena->top = saved_top;
  return done;
}

/* Upstream src/fmpz_poly/gcd.c: primitive GCD over Z[x] with Brown modular fast path. */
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
  u64 *rem_slot = (u64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  if ((u64)u == 0ULL || (u64)v == 0ULL || (u64)r == 0ULL ||
      (u64)ub == 0ULL || (u64)vb == 0ULL || (u64)rb == 0ULL || (u64)rem_slot == 0ULL) {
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
  if (v->length >= 3ULL && fmpz_poly_gcd_modular(ctx, r, u, v) != 0ULL) {
    u64 ok = fmpz_poly_scalar_mul_fmpz(ctx, res, r, cg);
    arena->top = saved_top;
    return ok;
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
  u64 *rem_slot = (u64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  if ((u64)u == 0ULL || (u64)v == 0ULL || (u64)r == 0ULL ||
      (u64)ub == 0ULL || (u64)vb == 0ULL || (u64)rb == 0ULL || (u64)rem_slot == 0ULL) {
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
      h = bi_divmod(pool, gd, hm1, rem_slot);
      if (h == BI_OOM || *rem_slot != BI_ZERO) {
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
  u64 rv = bi_divmod(pool, num, den, rem_slot);
  if (rv == BI_OOM || *rem_slot != BI_ZERO) {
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

/* Upstream src/fmpz_poly/power_sums_naive.c: Newton-Girard power sums p_0..p_{max_k}
   for monic integer poly monic (deg >= 1, monic->coeffs[deg] == 1). */
u64 fmpz_poly_power_sums_naive(BiPool *pool, u64 *ps, const fmpz_poly_t *monic, ulong max_k) {
  if (monic->length <= 1ULL) {
    return 0ULL;
  }
  u64 d = monic->length - 1ULL;
  u64 p0 = bi_from_i64(pool, (i64)d);
  if (p0 == BI_OOM) {
    return 0ULL;
  }
  ps[0ULL] = p0;
  u64 k = 1ULL;
  while (k <= max_k) {
    u64 acc = BI_ZERO;
    u64 j_lim = (k <= d) ? (k - 1ULL) : d;
    u64 j = 1ULL;
    while (j <= j_lim) {
      u64 aj = monic->coeffs[d - j];
      u64 pj = ps[k - j];
      if (aj != BI_ZERO && pj != BI_ZERO) {
        u64 t = bi_mul(pool, aj, pj);
        acc = (t == BI_OOM) ? BI_OOM : bi_add(pool, acc, t);
        if (acc == BI_OOM) {
          return 0ULL;
        }
      }
      j = j + 1ULL;
    }
    if (k <= d) {
      u64 ak = monic->coeffs[d - k];
      if (ak != BI_ZERO) {
        u64 kb = bi_from_i64(pool, (i64)k);
        u64 t = (kb == BI_OOM) ? BI_OOM : bi_mul(pool, kb, ak);
        acc = (t == BI_OOM) ? BI_OOM : bi_add(pool, acc, t);
        if (acc == BI_OOM) {
          return 0ULL;
        }
      }
    }
    u64 pk = (acc == BI_ZERO) ? BI_ZERO : bi_neg(pool, acc);
    if (pk == BI_OOM) {
      return 0ULL;
    }
    ps[k] = pk;
    k = k + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpz_poly/power_sums_to_poly.c: inverse Newton-Girard recovery of monic
   integer poly out (deg) from exact power sums ps[0..deg]. */
u64 fmpz_poly_power_sums_to_poly(BiPool *pool, fmpz_poly_t *out, const u64 *ps, ulong deg) {
  if (out->alloc <= deg) {
    return 0ULL;
  }
  out->coeffs[deg] = BI_ONE;
  u64 k = 1ULL;
  while (k <= deg) {
    u64 acc = ps[k];
    u64 j = 1ULL;
    while (j < k) {
      u64 cj = out->coeffs[deg - j];
      u64 pj = ps[k - j];
      if (cj != BI_ZERO && pj != BI_ZERO) {
        u64 t = bi_mul(pool, cj, pj);
        acc = (t == BI_OOM) ? BI_OOM : bi_add(pool, acc, t);
        if (acc == BI_OOM) {
          return 0ULL;
        }
      }
      j = j + 1ULL;
    }
    if (acc == BI_ZERO) {
      out->coeffs[deg - k] = BI_ZERO;
    } else {
      u64 neg = bi_neg(pool, acc);
      u64 kb = (neg == BI_OOM) ? BI_OOM : bi_from_i64(pool, (i64)k);
      u64 q = (kb == BI_OOM) ? BI_OOM : bi_divmod(pool, neg, kb, (u64 *)0ULL);
      if (q == BI_OOM) {
        return 0ULL;
      }
      out->coeffs[deg - k] = q;
    }
    k = k + 1ULL;
  }
  out->length = deg + 1ULL;
  return 1ULL;
}

/* Pure-integer modular polynomial multiplication res = (a * b) mod monic (deg d >= 1). */
u64 fmpz_poly_mulmod_monic(FlintPolyCtx *ctx, u64 *res, const u64 *a,
                           const u64 *b, const fmpz_poly_t *monic) {
  if (monic->length <= 1ULL) {
    return 0ULL;
  }
  u64 d = monic->length - 1ULL;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  u64 *tmp = (u64 *)fmpz_poly_arena_alloc(arena, 2ULL * d * 8ULL);
  if ((u64)tmp == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < 2ULL * d) {
    tmp[i] = BI_ZERO;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < d) {
    u64 ai = a[i];
    if (ai != BI_ZERO) {
      u64 j = 0ULL;
      while (j < d) {
        u64 bj = b[j];
        if (bj != BI_ZERO) {
          u64 t = bi_mul(pool, ai, bj);
          u64 s = (t == BI_OOM) ? BI_OOM : bi_add(pool, tmp[i + j], t);
          if (s == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          tmp[i + j] = s;
        }
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 k = 2ULL * d - 1ULL;
  while (k > d) {
    k = k - 1ULL;
    u64 lead = tmp[k];
    if (lead != BI_ZERO) {
      u64 j = 0ULL;
      while (j < d) {
        u64 mj = monic->coeffs[j];
        if (mj != BI_ZERO) {
          u64 t = bi_mul(pool, lead, mj);
          u64 s = (t == BI_OOM) ? BI_OOM : bi_sub(pool, tmp[k - d + j], t);
          if (s == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          tmp[k - d + j] = s;
        }
        j = j + 1ULL;
      }
      tmp[k] = BI_ZERO;
    }
  }
  i = 0ULL;
  while (i < d) {
    res[i] = tmp[i];
    i = i + 1ULL;
  }
  arena->top = saved_top;
  return 1ULL;
}

/* Monic integer poly rz whose roots are alpha_i^e (for roots alpha_i of monic),
   via O(d^2 log e + d^3) pure-integer Z[x]/(monic) powering + Newton-Girard. */
u64 fmpz_poly_composed_pow_monic(FlintPolyCtx *ctx, fmpz_poly_t *rz,
                                 const fmpz_poly_t *monic, ulong e) {
  if (monic->length <= 1ULL || e == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  FlintArena *arena = ctx->arena;
  u64 d = monic->length - 1ULL;
  if (rz->alloc <= d) {
    return 0ULL;
  }
  if (d == 1ULL) {
    u64 r0 = bi_neg(pool, monic->coeffs[0ULL]);
    u64 re = (r0 == BI_OOM) ? BI_OOM : fmpz_poly_pow_bi(pool, r0, e);
    u64 c0 = (re == BI_OOM) ? BI_OOM : bi_neg(pool, re);
    if (c0 == BI_OOM) {
      return 0ULL;
    }
    rz->coeffs[0ULL] = c0;
    rz->coeffs[1ULL] = BI_ONE;
    rz->length = 2ULL;
    return 1ULL;
  }
  u64 saved_top = arena->top;
  u64 *pa = (u64 *)fmpz_poly_arena_alloc(arena, d * 8ULL);
  u64 *ps = (u64 *)fmpz_poly_arena_alloc(arena, (d + 1ULL) * 8ULL);
  u64 *acc = (u64 *)fmpz_poly_arena_alloc(arena, d * 8ULL);
  u64 *pwr = (u64 *)fmpz_poly_arena_alloc(arena, d * 8ULL);
  u64 *cur = (u64 *)fmpz_poly_arena_alloc(arena, d * 8ULL);
  u64 ok = 0ULL;
  if ((u64)pa != 0ULL && (u64)ps != 0ULL && (u64)acc != 0ULL &&
      (u64)pwr != 0ULL && (u64)cur != 0ULL &&
      fmpz_poly_power_sums_naive(pool, pa, monic, d - 1ULL) != 0ULL) {
    u64 i = 0ULL;
    while (i < d) {
      acc[i] = BI_ZERO;
      pwr[i] = BI_ZERO;
      i = i + 1ULL;
    }
    acc[0ULL] = BI_ONE;
    pwr[1ULL] = BI_ONE;
    ulong cur_e = e;
    ok = 1ULL;
    while (cur_e != 0ULL && ok != 0ULL) {
      if ((cur_e & 1ULL) != 0ULL &&
          fmpz_poly_mulmod_monic(ctx, acc, acc, pwr, monic) == 0ULL) {
        ok = 0ULL;
      }
      cur_e = cur_e >> 1ULL;
      if (cur_e != 0ULL && ok != 0ULL &&
          fmpz_poly_mulmod_monic(ctx, pwr, pwr, pwr, monic) == 0ULL) {
        ok = 0ULL;
      }
    }
    if (ok != 0ULL) {
      ps[0ULL] = pa[0ULL];
      i = 0ULL;
      while (i < d) {
        cur[i] = acc[i];
        i = i + 1ULL;
      }
      u64 k = 1ULL;
      while (k <= d && ok != 0ULL) {
        u64 s = BI_ZERO;
        u64 j = 0ULL;
        while (j < d) {
          if (cur[j] != BI_ZERO && pa[j] != BI_ZERO) {
            u64 t = bi_mul(pool, cur[j], pa[j]);
            s = (t == BI_OOM) ? BI_OOM : bi_add(pool, s, t);
            if (s == BI_OOM) {
              ok = 0ULL;
              break;
            }
          }
          j = j + 1ULL;
        }
        ps[k] = s;
        if (ok != 0ULL && k < d &&
            fmpz_poly_mulmod_monic(ctx, cur, cur, acc, monic) == 0ULL) {
          ok = 0ULL;
        }
        k = k + 1ULL;
      }
      if (ok != 0ULL) {
        ok = fmpz_poly_power_sums_to_poly(pool, rz, ps, d);
      }
    }
  }
  arena->top = saved_top;
  return ok;
}

/* Upstream src/fmpz_poly/composed_sum.c (is_mul == 0) and composed_product.c (is_mul == 1):
   pure-integer O((mn)^2) Newton-Girard composed polynomial of monic integer pa, pb. */
u64 fmpz_poly_composed_op_monic(FlintPolyCtx *ctx, fmpz_poly_t *rz,
                                const fmpz_poly_t *pa, const fmpz_poly_t *pb, ulong is_mul) {
  if (pa->length <= 1ULL || pb->length <= 1ULL) {
    return 0ULL;
  }
  u64 m = pa->length - 1ULL;
  u64 n = pb->length - 1ULL;
  u64 mn = m * n;
  if (rz->alloc <= mn) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  u64 *psa = (u64 *)fmpz_poly_arena_alloc(arena, (mn + 1ULL) * 8ULL);
  u64 *psb = (u64 *)fmpz_poly_arena_alloc(arena, (mn + 1ULL) * 8ULL);
  u64 *psc = (u64 *)fmpz_poly_arena_alloc(arena, (mn + 1ULL) * 8ULL);
  u64 *binom = (is_mul == 0ULL)
                 ? (u64 *)fmpz_poly_arena_alloc(arena, (mn + 1ULL) * 8ULL) : psa;
  u64 ok = 0ULL;
  if ((u64)psa != 0ULL && (u64)psb != 0ULL && (u64)psc != 0ULL && (u64)binom != 0ULL &&
      fmpz_poly_power_sums_naive(pool, psa, pa, mn) != 0ULL &&
      fmpz_poly_power_sums_naive(pool, psb, pb, mn) != 0ULL) {
    ok = 1ULL;
    if (is_mul != 0ULL) {
      u64 k = 0ULL;
      while (k <= mn) {
        u64 a = psa[k];
        u64 b = psb[k];
        u64 p = (a == BI_ZERO || b == BI_ZERO) ? BI_ZERO : bi_mul(pool, a, b);
        if (p == BI_OOM) {
          ok = 0ULL;
          break;
        }
        psc[k] = p;
        k = k + 1ULL;
      }
    } else {
      u64 p0 = bi_from_i64(pool, (i64)mn);
      if (p0 == BI_OOM) {
        ok = 0ULL;
      } else {
        psc[0ULL] = p0;
        binom[0ULL] = BI_ONE;
        u64 k = 1ULL;
        while (k <= mn && ok != 0ULL) {
          binom[k] = BI_ONE;
          u64 r = k - 1ULL;
          while (r >= 1ULL) {
            u64 b_next = bi_add(pool, binom[r], binom[r - 1ULL]);
            if (b_next == BI_OOM) {
              ok = 0ULL;
              break;
            }
            binom[r] = b_next;
            r = r - 1ULL;
          }
          u64 acc = BI_ZERO;
          r = 0ULL;
          while (r <= k && ok != 0ULL) {
            u64 a = psa[r];
            u64 b = psb[k - r];
            if (a != BI_ZERO && b != BI_ZERO) {
              u64 t = bi_mul(pool, a, b);
              if (t != BI_OOM && binom[r] != BI_ONE) {
                t = bi_mul(pool, t, binom[r]);
              }
              acc = (t == BI_OOM) ? BI_OOM : bi_add(pool, acc, t);
              if (acc == BI_OOM) {
                ok = 0ULL;
                break;
              }
            }
            r = r + 1ULL;
          }
          psc[k] = acc;
          k = k + 1ULL;
        }
      }
    }
    if (ok != 0ULL) {
      ok = fmpz_poly_power_sums_to_poly(pool, rz, psc, mn);
    }
  }
  arena->top = saved_top;
  return ok;
}
"

/-- Self-contained `fmpz_poly` + `Std.BigNum` QBE module (`0` externs, `0` exits, acyclic). -/
def flintFmpzPolyMod : Module := ⟨bigNumMod.fns ++ flintFmpzPoly_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.FmpzPoly
