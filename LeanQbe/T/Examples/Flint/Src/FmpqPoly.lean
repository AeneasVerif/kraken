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
# FLINT `fmpq_poly` Core in Extended C0 (`Flint/Src/FmpqPoly.lean`)

High-fidelity port of upstream FLINT 3 `src/fmpq_poly/` over `Std.BigNum` (`BiPool`)
and caller-supplied `FlintArena`:
* Canonical representation `P(x) / den` (`den > 0`, `gcd(content(coeffs), den) = 1`, `0 => den = 1`)
* Normalization & predicates: `fmpq_poly_normalise`, `fmpq_poly_canonicalise`,
  `fmpq_poly_zero`, `fmpq_poly_one`, `fmpq_poly_is_zero`, `fmpq_poly_equal`, `fmpq_poly_set`
* Field/polynomial arithmetic: `fmpq_poly_neg`, `fmpq_poly_make_monic`, `fmpq_poly_add`,
  `fmpq_poly_sub`, `fmpq_poly_mul`, `fmpq_poly_divrem`, `fmpq_poly_rem`
* Euclidean ideals & number-field inversion (`Q(alpha) = Q[x]/(P)`): `fmpq_poly_gcd`,
  `fmpq_poly_xgcd` (`g = s*a + t*b`), `fmpq_poly_invmod` (`a^{-1} mod b`).

Strictly acyclic, `0` externs other than `bi_*`, `0` exits, `0` `malloc`, `<= 6` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.FmpqPoly

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintFmpqPoly "
#include \"flint_poly_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);

/* Bump allocator (8-byte aligned) in caller-supplied FlintArena. */
// -- intentional deviation: replaces flint_malloc/flint_realloc in zero-malloc C0.
u8 *fmpq_poly_arena_alloc(FlintArena *arena, u64 bytes) {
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

/* Upstream src/fmpq_poly/fit_length.c: ensure p->alloc >= len, preserving coeffs. */
u64 fmpq_poly_fit_length(FlintArena *arena, fmpq_poly_t *p, u64 len) {
  if (p->alloc >= len) {
    return 1ULL;
  }
  if (len > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 *nbuf = (u64 *)fmpq_poly_arena_alloc(arena, len * 8ULL);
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
u64 fmpq_poly_pow_bi(BiPool *pool, u64 base, ulong exp) {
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

/* Upstream src/fmpq_poly/normalise.c: strip trailing zeros; set den = 1 if zero. */
void fmpq_poly_normalise(fmpq_poly_t *p) {
  u64 len = p->length;
  while (len > 0ULL && p->coeffs[len - 1ULL] == BI_ZERO) {
    len = len - 1ULL;
  }
  p->length = len;
  if (len == 0ULL) {
    p->den = BI_ONE;
  }
}

/* Upstream src/fmpq_poly/canonicalise.c: den > 0 and gcd(content(coeffs), den) == 1. */
u64 fmpq_poly_canonicalise(BiPool *pool, fmpq_poly_t *p) {
  fmpq_poly_normalise(p);
  if (p->den == BI_ZERO) {
    return 0ULL;
  }
  if (p->length == 0ULL) {
    p->den = BI_ONE;
    return 1ULL;
  }
  if (bi_is_neg(pool, p->den) != 0ULL) {
    u64 nd = bi_neg(pool, p->den);
    if (nd == BI_OOM) {
      return 0ULL;
    }
    p->den = nd;
    u64 i = 0ULL;
    while (i < p->length) {
      u64 ci = bi_neg(pool, p->coeffs[i]);
      if (ci == BI_OOM) {
        return 0ULL;
      }
      p->coeffs[i] = ci;
      i = i + 1ULL;
    }
  }
  if (p->den == BI_ONE) {
    return 1ULL;
  }
  u64 g = p->den;
  u64 i = 0ULL;
  while (i < p->length) {
    u64 ci = p->coeffs[i];
    if (ci != BI_ZERO) {
      g = bi_gcd(pool, g, ci);
      if (g == BI_OOM) {
        return 0ULL;
      }
      if (g == BI_ONE) {
        return 1ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 nd = bi_divmod(pool, p->den, g, (u64 *)0ULL);
  if (nd == BI_OOM) {
    return 0ULL;
  }
  p->den = nd;
  i = 0ULL;
  while (i < p->length) {
    u64 ci = p->coeffs[i];
    if (ci != BI_ZERO) {
      u64 q = bi_divmod(pool, ci, g, (u64 *)0ULL);
      if (q == BI_OOM) {
        return 0ULL;
      }
      p->coeffs[i] = q;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpq_poly.h fmpq_poly_zero. */
void fmpq_poly_zero(fmpq_poly_t *p) {
  p->length = 0ULL;
  p->den = BI_ONE;
}

/* Upstream src/fmpq_poly.h fmpq_poly_one. */
u64 fmpq_poly_one(FlintArena *arena, fmpq_poly_t *p) {
  if (fmpq_poly_fit_length(arena, p, 1ULL) == 0ULL) {
    return 0ULL;
  }
  p->coeffs[0ULL] = BI_ONE;
  p->den = BI_ONE;
  p->length = 1ULL;
  return 1ULL;
}

/* Upstream src/fmpq_poly.h fmpq_poly_is_zero. */
u64 fmpq_poly_is_zero(const fmpq_poly_t *p) {
  return (p->length == 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/fmpq_poly/equal.c: exact canonical equality. */
u64 fmpq_poly_equal(BiPool *pool, const fmpq_poly_t *a, const fmpq_poly_t *b) {
  if (a->length != b->length) {
    return 0ULL;
  }
  if (a->length == 0ULL) {
    return 1ULL;
  }
  if (bi_cmp(pool, a->den, b->den) != 0) {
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

/* Upstream src/fmpq_poly/set.c: copy canonical rational polynomial a into res. */
u64 fmpq_poly_set(FlintArena *arena, fmpq_poly_t *res, const fmpq_poly_t *a) {
  if (res == a) {
    return 1ULL;
  }
  u64 len = a->length;
  if (len == 0ULL) {
    fmpq_poly_zero(res);
    return 1ULL;
  }
  if (fmpq_poly_fit_length(arena, res, len) == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    res->coeffs[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  res->den = a->den;
  res->length = len;
  return 1ULL;
}

/* Upstream src/fmpq_poly/neg.c: res = -a (aliasing-safe). */
u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a) {
  u64 len = a->length;
  if (len == 0ULL) {
    fmpq_poly_zero(res);
    return 1ULL;
  }
  if (fmpq_poly_fit_length(ctx->arena, res, len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < len) {
    u64 ci = bi_neg(pool, a->coeffs[i]);
    if (ci == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = ci;
    i = i + 1ULL;
  }
  res->den = a->den;
  res->length = len;
  return 1ULL;
}

/* Upstream src/fmpq_poly/make_monic.c: divide nonzero a by its leading coefficient. */
u64 fmpq_poly_make_monic(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a) {
  if (a->length == 0ULL) {
    fmpq_poly_zero(res);
    return 1ULL;
  }
  if (fmpq_poly_set(ctx->arena, res, a) == 0ULL) {
    return 0ULL;
  }
  res->den = res->coeffs[res->length - 1ULL];
  return fmpq_poly_canonicalise(ctx->pool, res);
}

/* Upstream src/fmpq_poly/add.c: res = a + b (canonical, aliasing-safe). */
u64 fmpq_poly_add(FlintPolyCtx *ctx, fmpq_poly_t *res,
                  const fmpq_poly_t *a, const fmpq_poly_t *b) {
  u64 la = a->length;
  u64 lb = b->length;
  if (la == 0ULL) {
    return fmpq_poly_set(ctx->arena, res, b);
  }
  if (lb == 0ULL) {
    return fmpq_poly_set(ctx->arena, res, a);
  }
  u64 maxl = (la > lb) ? la : lb;
  u64 da = a->den;
  u64 db = b->den;
  if (fmpq_poly_fit_length(ctx->arena, res, maxl) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 g = bi_gcd(pool, da, db);
  if (g == BI_OOM) {
    return 0ULL;
  }
  u64 sa = (g == BI_ONE) ? db : bi_divmod(pool, db, g, (u64 *)0ULL);
  u64 sb = (g == BI_ONE) ? da : bi_divmod(pool, da, g, (u64 *)0ULL);
  if (sa == BI_OOM || sb == BI_OOM) {
    return 0ULL;
  }
  u64 new_den = bi_mul(pool, sb, db);
  if (new_den == BI_OOM) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < maxl) {
    u64 ta = (i < la) ? bi_mul(pool, a->coeffs[i], sa) : BI_ZERO;
    u64 tb = (i < lb) ? bi_mul(pool, b->coeffs[i], sb) : BI_ZERO;
    if (ta == BI_OOM || tb == BI_OOM) {
      return 0ULL;
    }
    u64 s = bi_add(pool, ta, tb);
    if (s == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = s;
    i = i + 1ULL;
  }
  res->den = new_den;
  res->length = maxl;
  return fmpq_poly_canonicalise(pool, res);
}

/* Upstream src/fmpq_poly/sub.c: res = a - b (canonical, aliasing-safe). */
u64 fmpq_poly_sub(FlintPolyCtx *ctx, fmpq_poly_t *res,
                  const fmpq_poly_t *a, const fmpq_poly_t *b) {
  u64 la = a->length;
  u64 lb = b->length;
  if (lb == 0ULL) {
    return fmpq_poly_set(ctx->arena, res, a);
  }
  if (la == 0ULL) {
    return fmpq_poly_neg(ctx, res, b);
  }
  u64 maxl = (la > lb) ? la : lb;
  u64 da = a->den;
  u64 db = b->den;
  if (fmpq_poly_fit_length(ctx->arena, res, maxl) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 g = bi_gcd(pool, da, db);
  if (g == BI_OOM) {
    return 0ULL;
  }
  u64 sa = (g == BI_ONE) ? db : bi_divmod(pool, db, g, (u64 *)0ULL);
  u64 sb = (g == BI_ONE) ? da : bi_divmod(pool, da, g, (u64 *)0ULL);
  if (sa == BI_OOM || sb == BI_OOM) {
    return 0ULL;
  }
  u64 new_den = bi_mul(pool, sb, db);
  if (new_den == BI_OOM) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < maxl) {
    u64 ta = (i < la) ? bi_mul(pool, a->coeffs[i], sa) : BI_ZERO;
    u64 tb = (i < lb) ? bi_mul(pool, b->coeffs[i], sb) : BI_ZERO;
    if (ta == BI_OOM || tb == BI_OOM) {
      return 0ULL;
    }
    u64 d = bi_sub(pool, ta, tb);
    if (d == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = d;
    i = i + 1ULL;
  }
  res->den = new_den;
  res->length = maxl;
  return fmpq_poly_canonicalise(pool, res);
}

/* Upstream src/fmpq_poly/mul.c: res = a * b (canonical, aliasing-safe). */
u64 fmpq_poly_mul(FlintPolyCtx *ctx, fmpq_poly_t *res,
                  const fmpq_poly_t *a, const fmpq_poly_t *b) {
  u64 la = a->length;
  u64 lb = b->length;
  if (la == 0ULL || lb == 0ULL) {
    fmpq_poly_zero(res);
    return 1ULL;
  }
  if (la > 0x0FFFFFFFULL || lb > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 out_len = la + lb - 1ULL;
  BiPool *pool = ctx->pool;
  FlintArena *arena = ctx->arena;
  u64 new_den = bi_mul(pool, a->den, b->den);
  if (new_den == BI_OOM) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  u64 *tmp = (u64 *)fmpq_poly_arena_alloc(arena, out_len * 8ULL);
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
  if (res->alloc >= out_len) {
    k = 0ULL;
    while (k < out_len) {
      res->coeffs[k] = tmp[k];
      k = k + 1ULL;
    }
    res->length = out_len;
    res->den = new_den;
    arena->top = saved_top;
    return fmpq_poly_canonicalise(pool, res);
  }
  res->coeffs = tmp;
  res->alloc = out_len;
  res->length = out_len;
  res->den = new_den;
  return fmpq_poly_canonicalise(pool, res);
}

/* Upstream src/fmpq_poly/divrem.c: a = q * b + r over Q[x] (q or r may be NULL). */
u64 fmpq_poly_divrem(FlintPolyCtx *ctx, fmpq_poly_t *q, fmpq_poly_t *r,
                     const fmpq_poly_t *a, const fmpq_poly_t *b) {
  u64 lenB = b->length;
  if (lenB == 0ULL) {
    return 0ULL;
  }
  u64 lenA = a->length;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  if (lenA < lenB) {
    if ((u64)r != 0ULL) {
      if (fmpq_poly_set(arena, r, a) == 0ULL) {
        return 0ULL;
      }
    }
    if ((u64)q != 0ULL) {
      fmpq_poly_zero(q);
    }
    return 1ULL;
  }
  u64 da = a->den;
  u64 db = b->den;
  u64 lb = b->coeffs[lenB - 1ULL];
  u64 lenQ = lenA - lenB + 1ULL;
  u64 saved_top = arena->top;
  u64 *w = (u64 *)fmpq_poly_arena_alloc(arena, lenA * 8ULL);
  u64 *qbuf = (u64 *)fmpq_poly_arena_alloc(arena, lenQ * 8ULL);
  if ((u64)w == 0ULL || (u64)qbuf == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < lenA) {
    w[i] = a->coeffs[i];
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < lenQ) {
    qbuf[i] = BI_ZERO;
    i = i + 1ULL;
  }
  u64 steps = 0ULL;
  u64 k = lenQ;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 c = w[k + lenB - 1ULL];
    if (c == BI_ZERO) {
      qbuf[k] = BI_ZERO;
    } else {
      u64 j = k + 1ULL;
      while (j < lenQ) {
        if (qbuf[j] != BI_ZERO) {
          u64 sc = bi_mul(pool, qbuf[j], lb);
          if (sc == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          qbuf[j] = sc;
        }
        j = j + 1ULL;
      }
      qbuf[k] = c;
      i = 0ULL;
      while (i < k) {
        if (w[i] != BI_ZERO) {
          u64 sc = bi_mul(pool, w[i], lb);
          if (sc == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          w[i] = sc;
        }
        i = i + 1ULL;
      }
      while (i < k + lenB - 1ULL) {
        u64 t1 = (w[i] == BI_ZERO) ? BI_ZERO : bi_mul(pool, w[i], lb);
        if (t1 == BI_OOM) {
          arena->top = saved_top;
          return 0ULL;
        }
        u64 bi = b->coeffs[i - k];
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
      w[k + lenB - 1ULL] = BI_ZERO;
      steps = steps + 1ULL;
    }
  }
  u64 lb_pow = fmpq_poly_pow_bi(pool, lb, steps);
  if (lb_pow == BI_OOM) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 scale_den = bi_mul(pool, lb_pow, da);
  if (scale_den == BI_OOM) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 kept_arena = 0ULL;
  if ((u64)q != 0ULL) {
    u64 qlen = lenQ;
    while (qlen > 0ULL && qbuf[qlen - 1ULL] == BI_ZERO) {
      qlen = qlen - 1ULL;
    }
    if (qlen == 0ULL) {
      fmpq_poly_zero(q);
    } else {
      i = 0ULL;
      while (i < qlen) {
        if (qbuf[i] != BI_ZERO && db != BI_ONE) {
          u64 sc = bi_mul(pool, qbuf[i], db);
          if (sc == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          qbuf[i] = sc;
        }
        i = i + 1ULL;
      }
      if (q->alloc >= qlen) {
        i = 0ULL;
        while (i < qlen) {
          q->coeffs[i] = qbuf[i];
          i = i + 1ULL;
        }
        q->length = qlen;
        q->den = scale_den;
      } else {
        q->coeffs = qbuf;
        q->alloc = lenQ;
        q->length = qlen;
        q->den = scale_den;
        kept_arena = 1ULL;
      }
      if (fmpq_poly_canonicalise(pool, q) == 0ULL) {
        if (kept_arena == 0ULL) {
          arena->top = saved_top;
        }
        return 0ULL;
      }
    }
  }
  if ((u64)r != 0ULL) {
    u64 rlen = lenB - 1ULL;
    while (rlen > 0ULL && w[rlen - 1ULL] == BI_ZERO) {
      rlen = rlen - 1ULL;
    }
    if (rlen == 0ULL) {
      fmpq_poly_zero(r);
    } else {
      if (r->alloc >= rlen) {
        i = 0ULL;
        while (i < rlen) {
          r->coeffs[i] = w[i];
          i = i + 1ULL;
        }
        r->length = rlen;
        r->den = scale_den;
      } else {
        r->coeffs = w;
        r->alloc = lenA;
        r->length = rlen;
        r->den = scale_den;
        kept_arena = 1ULL;
      }
      if (fmpq_poly_canonicalise(pool, r) == 0ULL) {
        if (kept_arena == 0ULL) {
          arena->top = saved_top;
        }
        return 0ULL;
      }
    }
  }
  if (kept_arena == 0ULL) {
    arena->top = saved_top;
  }
  return 1ULL;
}

/* Upstream src/fmpq_poly/rem.c: r = a mod b over Q[x]. */
u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                  const fmpq_poly_t *a, const fmpq_poly_t *b) {
  if ((u64)r == 0ULL) {
    return 0ULL;
  }
  return fmpq_poly_divrem(ctx, (fmpq_poly_t *)0ULL, r, a, b);
}

/* Helper: allocate a zero-initialized fmpq_poly_t struct + coeff array from arena. */
fmpq_poly_t *fmpq_poly_alloc_temp(FlintArena *arena, u64 cap) {
  fmpq_poly_t *p = (fmpq_poly_t *)fmpq_poly_arena_alloc(arena, sizeof(fmpq_poly_t));
  u64 *buf = (u64 *)fmpq_poly_arena_alloc(arena, cap * 8ULL);
  if ((u64)p == 0ULL || (u64)buf == 0ULL) {
    return (fmpq_poly_t *)0ULL;
  }
  p->coeffs = buf;
  p->den = BI_ONE;
  p->length = 0ULL;
  p->alloc = cap;
  return p;
}

/* Upstream src/fmpq_poly/gcd.c: monic GCD over Q[x] (0 if a == b == 0). */
u64 fmpq_poly_gcd(FlintPolyCtx *ctx, fmpq_poly_t *g,
                  const fmpq_poly_t *a, const fmpq_poly_t *b) {
  if (a->length == 0ULL && b->length == 0ULL) {
    fmpq_poly_zero(g);
    return 1ULL;
  }
  if (a->length == 0ULL) {
    return fmpq_poly_make_monic(ctx, g, b);
  }
  if (b->length == 0ULL) {
    return fmpq_poly_make_monic(ctx, g, a);
  }
  FlintArena *arena = ctx->arena;
  u64 maxl = (a->length > b->length) ? a->length : b->length;
  u64 minl = (a->length < b->length) ? a->length : b->length;
  if (fmpq_poly_fit_length(arena, g, minl) == 0ULL) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  fmpq_poly_t *r0 = fmpq_poly_alloc_temp(arena, maxl);
  fmpq_poly_t *r1 = fmpq_poly_alloc_temp(arena, maxl);
  fmpq_poly_t *r2 = fmpq_poly_alloc_temp(arena, maxl);
  if ((u64)r0 == 0ULL || (u64)r1 == 0ULL || (u64)r2 == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (fmpq_poly_make_monic(ctx, r0, a) == 0ULL ||
      fmpq_poly_make_monic(ctx, r1, b) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 loop_top = arena->top;
  while (r1->length > 0ULL) {
    if (r1->length == 1ULL) {
      r0->coeffs[0ULL] = BI_ONE;
      r0->den = BI_ONE;
      r0->length = 1ULL;
      break;
    }
    if (fmpq_poly_rem(ctx, r2, r0, r1) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (r2->length > 0ULL) {
      if (fmpq_poly_make_monic(ctx, r2, r2) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
    }
    if (fmpq_poly_set(arena, r0, r1) == 0ULL || fmpq_poly_set(arena, r1, r2) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    arena->top = loop_top;
  }
  u64 ok = fmpq_poly_make_monic(ctx, g, r0);
  arena->top = saved_top;
  return ok;
}

/* Helper: scale fmpq_poly_t p by rational num / den and canonicalise. */
u64 fmpq_poly_scale_frac(BiPool *pool, fmpq_poly_t *p, u64 num, u64 den) {
  if (den == BI_ZERO) {
    return 0ULL;
  }
  if (p->length == 0ULL || num == BI_ZERO) {
    fmpq_poly_zero(p);
    return 1ULL;
  }
  u64 i = 0ULL;
  while (i < p->length) {
    if (p->coeffs[i] != BI_ZERO) {
      u64 c = bi_mul(pool, p->coeffs[i], num);
      if (c == BI_OOM) {
        return 0ULL;
      }
      p->coeffs[i] = c;
    }
    i = i + 1ULL;
  }
  u64 nd = bi_mul(pool, p->den, den);
  if (nd == BI_OOM) {
    return 0ULL;
  }
  p->den = nd;
  return fmpq_poly_canonicalise(pool, p);
}

/* Upstream src/fmpq_poly/xgcd.c: monic g = gcd(a, b) with s*a + t*b = g over Q[x]. */
u64 fmpq_poly_xgcd(FlintPolyCtx *ctx, fmpq_poly_t *g, fmpq_poly_t *s, fmpq_poly_t *t,
                   const fmpq_poly_t *a, const fmpq_poly_t *b) {
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 la = a->length;
  u64 lb = b->length;
  if (la == 0ULL && lb == 0ULL) {
    if ((u64)g != 0ULL) {
      fmpq_poly_zero(g);
    }
    if ((u64)s != 0ULL) {
      fmpq_poly_zero(s);
    }
    if ((u64)t != 0ULL) {
      fmpq_poly_zero(t);
    }
    return 1ULL;
  }
  if (lb == 0ULL) {
    u64 lc_num = a->coeffs[la - 1ULL];
    u64 lc_den = a->den;
    if ((u64)g != 0ULL && fmpq_poly_make_monic(ctx, g, a) == 0ULL) {
      return 0ULL;
    }
    if ((u64)s != 0ULL) {
      if (fmpq_poly_fit_length(arena, s, 1ULL) == 0ULL) {
        return 0ULL;
      }
      s->coeffs[0ULL] = lc_den;
      s->den = lc_num;
      s->length = 1ULL;
      if (fmpq_poly_canonicalise(pool, s) == 0ULL) {
        return 0ULL;
      }
    }
    if ((u64)t != 0ULL) {
      fmpq_poly_zero(t);
    }
    return 1ULL;
  }
  if (la == 0ULL) {
    u64 lc_num = b->coeffs[lb - 1ULL];
    u64 lc_den = b->den;
    if ((u64)g != 0ULL && fmpq_poly_make_monic(ctx, g, b) == 0ULL) {
      return 0ULL;
    }
    if ((u64)s != 0ULL) {
      fmpq_poly_zero(s);
    }
    if ((u64)t != 0ULL) {
      if (fmpq_poly_fit_length(arena, t, 1ULL) == 0ULL) {
        return 0ULL;
      }
      t->coeffs[0ULL] = lc_den;
      t->den = lc_num;
      t->length = 1ULL;
      if (fmpq_poly_canonicalise(pool, t) == 0ULL) {
        return 0ULL;
      }
    }
    return 1ULL;
  }
  u64 minl = (la < lb) ? la : lb;
  if ((u64)g != 0ULL && fmpq_poly_fit_length(arena, g, minl) == 0ULL) {
    return 0ULL;
  }
  if ((u64)s != 0ULL && fmpq_poly_fit_length(arena, s, lb + 1ULL) == 0ULL) {
    return 0ULL;
  }
  if ((u64)t != 0ULL && fmpq_poly_fit_length(arena, t, la + 1ULL) == 0ULL) {
    return 0ULL;
  }
  u64 cap = la + lb + 2ULL;
  u64 saved_top = arena->top;
  fmpq_poly_t *r0 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *r1 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *r2 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *s0 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *s1 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *s2 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *t0 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *t1 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *t2 = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *q = fmpq_poly_alloc_temp(arena, cap);
  fmpq_poly_t *tmp = fmpq_poly_alloc_temp(arena, cap);
  if ((u64)r0 == 0ULL || (u64)r1 == 0ULL || (u64)r2 == 0ULL ||
      (u64)s0 == 0ULL || (u64)s1 == 0ULL || (u64)s2 == 0ULL ||
      (u64)t0 == 0ULL || (u64)t1 == 0ULL || (u64)t2 == 0ULL ||
      (u64)q == 0ULL || (u64)tmp == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (fmpq_poly_set(arena, r0, a) == 0ULL ||
      fmpq_poly_set(arena, r1, b) == 0ULL ||
      fmpq_poly_one(arena, s0) == 0ULL ||
      fmpq_poly_one(arena, t1) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  fmpq_poly_zero(s1);
  fmpq_poly_zero(t0);
  u64 loop_top = arena->top;
  while (r1->length > 0ULL) {
    if (fmpq_poly_divrem(ctx, q, r2, r0, r1) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (fmpq_poly_mul(ctx, tmp, q, s1) == 0ULL ||
        fmpq_poly_sub(ctx, s2, s0, tmp) == 0ULL ||
        fmpq_poly_mul(ctx, tmp, q, t1) == 0ULL ||
        fmpq_poly_sub(ctx, t2, t0, tmp) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (fmpq_poly_set(arena, r0, r1) == 0ULL ||
        fmpq_poly_set(arena, r1, r2) == 0ULL ||
        fmpq_poly_set(arena, s0, s1) == 0ULL ||
        fmpq_poly_set(arena, s1, s2) == 0ULL ||
        fmpq_poly_set(arena, t0, t1) == 0ULL ||
        fmpq_poly_set(arena, t1, t2) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    arena->top = loop_top;
  }
  u64 lc_num = r0->coeffs[r0->length - 1ULL];
  u64 lc_den = r0->den;
  r0->den = lc_num;
  if (fmpq_poly_canonicalise(pool, r0) == 0ULL ||
      fmpq_poly_scale_frac(pool, s0, lc_den, lc_num) == 0ULL ||
      fmpq_poly_scale_frac(pool, t0, lc_den, lc_num) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 ok = 1ULL;
  if ((u64)g != 0ULL && fmpq_poly_set(arena, g, r0) == 0ULL) {
    ok = 0ULL;
  }
  if (ok != 0ULL && (u64)s != 0ULL && fmpq_poly_set(arena, s, s0) == 0ULL) {
    ok = 0ULL;
  }
  if (ok != 0ULL && (u64)t != 0ULL && fmpq_poly_set(arena, t, t0) == 0ULL) {
    ok = 0ULL;
  }
  arena->top = saved_top;
  return ok;
}

/* Upstream src/fmpq_poly/invmod.c: res = a^{-1} mod b in Q[x]/(b); returns 1 iff invertible. */
u64 fmpq_poly_invmod(FlintPolyCtx *ctx, fmpq_poly_t *res,
                     const fmpq_poly_t *a, const fmpq_poly_t *b) {
  if (b->length == 0ULL) {
    return 0ULL;
  }
  if (b->length == 1ULL) {
    fmpq_poly_zero(res);
    return 1ULL;
  }
  if (a->length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  u64 lb = b->length;
  if (fmpq_poly_fit_length(arena, res, lb) == 0ULL) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  fmpq_poly_t *g = fmpq_poly_alloc_temp(arena, lb);
  fmpq_poly_t *s = fmpq_poly_alloc_temp(arena, lb + 1ULL);
  if ((u64)g == 0ULL || (u64)s == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (fmpq_poly_xgcd(ctx, g, s, (fmpq_poly_t *)0ULL, a, b) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (g->length != 1ULL || bi_cmp(ctx->pool, g->coeffs[0ULL], BI_ONE) != 0 ||
      bi_cmp(ctx->pool, g->den, BI_ONE) != 0) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 ok = fmpq_poly_rem(ctx, res, s, b);
  arena->top = saved_top;
  return ok;
}
"

/-- Self-contained `fmpq_poly` + `Std.BigNum` QBE module (`0` externs, `0` exits, acyclic). -/
def flintFmpqPolyMod : Module := ⟨bigNumMod.fns ++ flintFmpqPoly_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.FmpqPoly
