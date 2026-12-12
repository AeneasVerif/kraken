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
# FLINT `fmpz_mpoly` & `fmpz_mpoly_q` Core in Extended C0 (`Flint/Src/FmpzMpoly.lean`)

High-fidelity port of upstream FLINT 3 `src/fmpz_mpoly/` and `src/fmpz_mpoly_q/` (powering
Calcium multivariate extension fields `Q(a_1, ..., a_n)`):
* Monomial exponent operations (`u32[nvars]`, lex-descending `ORD_LEX`): `mpoly_exp_cmp`,
  `mpoly_exp_copy`, `mpoly_exp_zero`, `mpoly_exp_is_zero`, `mpoly_exp_divides`,
  `mpoly_exp_add`, `mpoly_exp_sub`
* Canonical sparse `fmpz_mpoly_t`: `fmpz_mpoly_zero`, `fmpz_mpoly_one`, `fmpz_mpoly_set_si`,
  `fmpz_mpoly_set`, `fmpz_mpoly_is_zero`, `fmpz_mpoly_is_one`, `fmpz_mpoly_equal`,
  `fmpz_mpoly_sort_combine` (iterative bottom-up merge sort + duplicate combine + zero strip),
  `fmpz_mpoly_neg`, `fmpz_mpoly_add`, `fmpz_mpoly_sub`, `fmpz_mpoly_mul`, `fmpz_mpoly_divexact`,
  `fmpz_mpoly_divrem_ideal_monic` (exact reduction modulo monic triangular/radical/Vieta ideals)
* Multivariate rational functions `fmpz_mpoly_q_t`: `fmpz_mpoly_q_is_zero`, `fmpz_mpoly_q_zero`,
  `fmpz_mpoly_q_one`, `fmpz_mpoly_q_set`, `fmpz_mpoly_q_canonicalise` (positive lead den,
  content/monomial/exact-factor/univariate-GCD cancellation), `fmpz_mpoly_q_add`,
  `fmpz_mpoly_q_sub`, `fmpz_mpoly_q_mul`, `fmpz_mpoly_q_inv`, `fmpz_mpoly_q_div`.

Strictly acyclic, `0` externs other than `bi_*`, `0` exits, `0` `malloc`, `<= 6` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.FmpzMpoly

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintFmpzMpoly "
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

/* Bump allocator (8-byte aligned) in caller-supplied FlintArena. */
// -- intentional deviation: replaces flint_malloc/flint_realloc in zero-malloc C0.
u8 *fmpz_mpoly_arena_alloc(FlintArena *arena, u64 bytes) {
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

/* Lexicographic comparison of two u32[nvars] exponent vectors (-1, 0, +1). */
i64 mpoly_exp_cmp(const u32 *a, const u32 *b, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    if (a[v] < b[v]) {
      return -1;
    }
    if (a[v] > b[v]) {
      return 1;
    }
    v = v + 1ULL;
  }
  return 0;
}

/* Copy u32[nvars] exponent vector dst <- src. */
void mpoly_exp_copy(u32 *dst, const u32 *src, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    dst[v] = src[v];
    v = v + 1ULL;
  }
}

/* Zero u32[nvars] exponent vector. */
void mpoly_exp_zero(u32 *dst, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    dst[v] = 0u;
    v = v + 1ULL;
  }
}

/* Return 1 iff all exponents e[0..nvars) are 0 (constant monomial). */
u64 mpoly_exp_is_zero(const u32 *e, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    if (e[v] != 0u) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  return 1ULL;
}

/* Return 1 iff monomial x^b divides x^a (i.e. b[v] <= a[v] for all v < nvars). */
u64 mpoly_exp_divides(const u32 *a, const u32 *b, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    if (b[v] > a[v]) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  return 1ULL;
}

/* Checked exponent vector addition dst[v] = a[v] + b[v]; returns 0 on u32 overflow. */
u64 mpoly_exp_add(u32 *dst, const u32 *a, const u32 *b, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    u64 s = (u64)a[v] + (u64)b[v];
    if (s > 0xFFFFFFFFULL) {
      return 0ULL;
    }
    dst[v] = (u32)s;
    v = v + 1ULL;
  }
  return 1ULL;
}

/* Exponent vector subtraction dst[v] = a[v] - b[v] (precondition: b divides a). */
void mpoly_exp_sub(u32 *dst, const u32 *a, const u32 *b, ulong nvars) {
  ulong v = 0ULL;
  while (v < nvars) {
    dst[v] = a[v] - b[v];
    v = v + 1ULL;
  }
}

/* Ensure p has capacity >= len terms, preserving existing length terms. */
u64 fmpz_mpoly_fit_length(FlintArena *arena, fmpz_mpoly_t *p, u64 len) {
  if (p->alloc >= len) {
    return 1ULL;
  }
  if (len > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 nv = p->nvars;
  if (nv > 0ULL && len > 0x0FFFFFFFULL / nv) {
    return 0ULL;
  }
  u64 *nc = (u64 *)fmpz_mpoly_arena_alloc(arena, len * 8ULL);
  if ((u64)nc == 0ULL) {
    return 0ULL;
  }
  u32 *ne = (u32 *)0ULL;
  if (nv > 0ULL) {
    ne = (u32 *)fmpz_mpoly_arena_alloc(arena, len * nv * 4ULL);
    if ((u64)ne == 0ULL) {
      return 0ULL;
    }
  }
  u64 i = 0ULL;
  while (i < p->length) {
    nc[i] = p->coeffs[i];
    if (nv > 0ULL) {
      mpoly_exp_copy(ne + i * nv, p->exps + i * nv, nv);
    }
    i = i + 1ULL;
  }
  p->coeffs = nc;
  p->exps = ne;
  p->alloc = len;
  return 1ULL;
}

/* Allocate a zero-length temporary fmpz_mpoly_t with capacity cap from arena. */
fmpz_mpoly_t *fmpz_mpoly_alloc_temp(FlintArena *arena, u64 cap, u64 nvars) {
  fmpz_mpoly_t *p = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_t));
  if ((u64)p == 0ULL) {
    return (fmpz_mpoly_t *)0ULL;
  }
  p->coeffs = (u64 *)0ULL;
  p->exps = (u32 *)0ULL;
  p->length = 0ULL;
  p->alloc = 0ULL;
  p->nvars = nvars;
  if (cap > 0ULL) {
    if (fmpz_mpoly_fit_length(arena, p, cap) == 0ULL) {
      return (fmpz_mpoly_t *)0ULL;
    }
  }
  return p;
}

/* Append one term (coeff, exp) to p with doubling arena growth. */
u64 fmpz_mpoly_push_term(FlintArena *arena, fmpz_mpoly_t *p, u64 coeff, const u32 *exp) {
  if (p->length >= p->alloc) {
    u64 ncap = (p->alloc < 8ULL) ? 8ULL : (p->alloc * 2ULL);
    if (fmpz_mpoly_fit_length(arena, p, ncap) == 0ULL) {
      return 0ULL;
    }
  }
  u64 idx = p->length;
  p->coeffs[idx] = coeff;
  if (p->nvars > 0ULL) {
    mpoly_exp_copy(p->exps + idx * p->nvars, exp, p->nvars);
  }
  p->length = idx + 1ULL;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly.h fmpz_mpoly_zero. */
void fmpz_mpoly_zero(fmpz_mpoly_t *p) {
  p->length = 0ULL;
}

/* Upstream src/fmpz_mpoly/one.c: set p = 1 (preserving p->nvars). */
u64 fmpz_mpoly_one(FlintArena *arena, fmpz_mpoly_t *p) {
  if (fmpz_mpoly_fit_length(arena, p, 1ULL) == 0ULL) {
    return 0ULL;
  }
  p->coeffs[0ULL] = BI_ONE;
  if (p->nvars > 0ULL) {
    mpoly_exp_zero(p->exps, p->nvars);
  }
  p->length = 1ULL;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/set_si.c: set p to constant integer v. */
u64 fmpz_mpoly_set_si(FlintPolyCtx *ctx, fmpz_mpoly_t *p, slong v) {
  if (v == 0) {
    p->length = 0ULL;
    return 1ULL;
  }
  u64 h = bi_from_i64(ctx->pool, v);
  if (h == BI_OOM) {
    return 0ULL;
  }
  if (fmpz_mpoly_fit_length(ctx->arena, p, 1ULL) == 0ULL) {
    return 0ULL;
  }
  p->coeffs[0ULL] = h;
  if (p->nvars > 0ULL) {
    mpoly_exp_zero(p->exps, p->nvars);
  }
  p->length = 1ULL;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/set.c: copy a into res. */
u64 fmpz_mpoly_set(FlintArena *arena, fmpz_mpoly_t *res, const fmpz_mpoly_t *a) {
  if (res == a) {
    return 1ULL;
  }
  u64 nv = a->nvars;
  if (res->nvars != nv) {
    res->nvars = nv;
    res->alloc = 0ULL;
    res->length = 0ULL;
  }
  u64 len = a->length;
  if (len == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (fmpz_mpoly_fit_length(arena, res, len) == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    res->coeffs[i] = a->coeffs[i];
    if (nv > 0ULL) {
      mpoly_exp_copy(res->exps + i * nv, a->exps + i * nv, nv);
    }
    i = i + 1ULL;
  }
  res->length = len;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/is_zero.c. */
u64 fmpz_mpoly_is_zero(const fmpz_mpoly_t *p) {
  return (p->length == 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/fmpz_mpoly/is_one.c. */
u64 fmpz_mpoly_is_one(BiPool *pool, const fmpz_mpoly_t *p) {
  if (p->length != 1ULL) {
    return 0ULL;
  }
  if (bi_cmp(pool, p->coeffs[0ULL], BI_ONE) != 0) {
    return 0ULL;
  }
  if (p->nvars > 0ULL && mpoly_exp_is_zero(p->exps, p->nvars) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/equal.c: exact canonical equality. */
u64 fmpz_mpoly_equal(BiPool *pool, const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  if (a->nvars != b->nvars || a->length != b->length) {
    return 0ULL;
  }
  u64 nv = a->nvars;
  u64 i = 0ULL;
  while (i < a->length) {
    if (bi_cmp(pool, a->coeffs[i], b->coeffs[i]) != 0) {
      return 0ULL;
    }
    if (nv > 0ULL && mpoly_exp_cmp(a->exps + i * nv, b->exps + i * nv, nv) != 0) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Non-negative integer content gcd of all term coefficients (0 if p == 0). */
u64 fmpz_mpoly_content(BiPool *pool, const fmpz_mpoly_t *p) {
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

/* In-place exact division of all coefficients of p by nonzero integer c. */
u64 fmpz_mpoly_scalar_divexact_fmpz(BiPool *pool, fmpz_mpoly_t *p, u64 c) {
  if (c == BI_ZERO) {
    return 0ULL;
  }
  if (c == BI_ONE || p->length == 0ULL) {
    return 1ULL;
  }
  u64 i = 0ULL;
  while (i < p->length) {
    u64 q = (c == BI_NEG_ONE) ? bi_neg(pool, p->coeffs[i])
                              : bi_divmod(pool, p->coeffs[i], c, (u64 *)0ULL);
    if (q == BI_OOM) {
      return 0ULL;
    }
    p->coeffs[i] = q;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/sort_terms.c + combine_like_terms.c:
   iterative bottom-up merge sort (lex-descending), sum duplicates, strip zeros. */
u64 fmpz_mpoly_sort_combine(FlintPolyCtx *ctx, fmpz_mpoly_t *p) {
  u64 len = p->length;
  if (len == 0ULL) {
    return 1ULL;
  }
  if (len == 1ULL) {
    if (p->coeffs[0ULL] == BI_ZERO) {
      p->length = 0ULL;
    }
    return 1ULL;
  }
  u64 nv = p->nvars;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  u64 *tc = (u64 *)fmpz_mpoly_arena_alloc(arena, len * 8ULL);
  if ((u64)tc == 0ULL) {
    return 0ULL;
  }
  u32 *te = (u32 *)0ULL;
  if (nv > 0ULL) {
    te = (u32 *)fmpz_mpoly_arena_alloc(arena, len * nv * 4ULL);
    if ((u64)te == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
  }
  u64 *src_c = p->coeffs;
  u32 *src_e = p->exps;
  u64 *dst_c = tc;
  u32 *dst_e = te;
  u64 width = 1ULL;
  while (width < len) {
    u64 left = 0ULL;
    while (left < len) {
      u64 mid = (left + width < len) ? (left + width) : len;
      u64 right = (mid + width < len) ? (mid + width) : len;
      u64 i = left;
      u64 j = mid;
      u64 k = left;
      while (i < mid && j < right) {
        i64 cmp = (nv == 0ULL) ? 0 : mpoly_exp_cmp(src_e + i * nv, src_e + j * nv, nv);
        if (cmp >= 0) {
          dst_c[k] = src_c[i];
          if (nv > 0ULL) {
            mpoly_exp_copy(dst_e + k * nv, src_e + i * nv, nv);
          }
          i = i + 1ULL;
        } else {
          dst_c[k] = src_c[j];
          if (nv > 0ULL) {
            mpoly_exp_copy(dst_e + k * nv, src_e + j * nv, nv);
          }
          j = j + 1ULL;
        }
        k = k + 1ULL;
      }
      while (i < mid) {
        dst_c[k] = src_c[i];
        if (nv > 0ULL) {
          mpoly_exp_copy(dst_e + k * nv, src_e + i * nv, nv);
        }
        i = i + 1ULL;
        k = k + 1ULL;
      }
      while (j < right) {
        dst_c[k] = src_c[j];
        if (nv > 0ULL) {
          mpoly_exp_copy(dst_e + k * nv, src_e + j * nv, nv);
        }
        j = j + 1ULL;
        k = k + 1ULL;
      }
      left = right;
    }
    u64 *sc_tmp = src_c;
    src_c = dst_c;
    dst_c = sc_tmp;
    u32 *se_tmp = src_e;
    src_e = dst_e;
    dst_e = se_tmp;
    width = width << 1ULL;
  }
  u64 out = 0ULL;
  u64 idx = 0ULL;
  while (idx < len) {
    u64 ci = src_c[idx];
    if (ci != BI_ZERO) {
      u64 same = 0ULL;
      if (out > 0ULL) {
        if (nv == 0ULL) {
          same = 1ULL;
        } else if (mpoly_exp_cmp(p->exps + (out - 1ULL) * nv, src_e + idx * nv, nv) == 0) {
          same = 1ULL;
        }
      }
      if (same != 0ULL) {
        u64 s = bi_add(pool, p->coeffs[out - 1ULL], ci);
        if (s == BI_OOM) {
          arena->top = saved_top;
          return 0ULL;
        }
        if (s == BI_ZERO) {
          out = out - 1ULL;
        } else {
          p->coeffs[out - 1ULL] = s;
        }
      } else {
        p->coeffs[out] = ci;
        if (nv > 0ULL) {
          mpoly_exp_copy(p->exps + out * nv, src_e + idx * nv, nv);
        }
        out = out + 1ULL;
      }
    }
    idx = idx + 1ULL;
  }
  p->length = out;
  arena->top = saved_top;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/neg.c: res = -a (aliasing-safe). */
u64 fmpz_mpoly_neg(FlintPolyCtx *ctx, fmpz_mpoly_t *res, const fmpz_mpoly_t *a) {
  if (fmpz_mpoly_set(ctx->arena, res, a) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < res->length) {
    u64 c = bi_neg(pool, res->coeffs[i]);
    if (c == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = c;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Shared 2-pointer lex-descending merge res = a +/- b (is_sub == 0 => add, 1 => sub). */
u64 fmpz_mpoly_addsub(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                      const fmpz_mpoly_t *a, const fmpz_mpoly_t *b, u64 is_sub) {
  if (a->nvars != b->nvars) {
    return 0ULL;
  }
  u64 nv = a->nvars;
  u64 la = a->length;
  u64 lb = b->length;
  if (lb == 0ULL) {
    return fmpz_mpoly_set(ctx->arena, res, a);
  }
  if (la == 0ULL) {
    return (is_sub != 0ULL) ? fmpz_mpoly_neg(ctx, res, b)
                            : fmpz_mpoly_set(ctx->arena, res, b);
  }
  u64 cap = la + lb;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  fmpz_mpoly_t *tmp = fmpz_mpoly_alloc_temp(arena, cap, nv);
  if ((u64)tmp == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 ia = 0ULL;
  u64 ib = 0ULL;
  u64 out = 0ULL;
  while (ia < la && ib < lb) {
    i64 cmp = (nv == 0ULL) ? 0 : mpoly_exp_cmp(a->exps + ia * nv, b->exps + ib * nv, nv);
    if (cmp > 0) {
      tmp->coeffs[out] = a->coeffs[ia];
      if (nv > 0ULL) {
        mpoly_exp_copy(tmp->exps + out * nv, a->exps + ia * nv, nv);
      }
      out = out + 1ULL;
      ia = ia + 1ULL;
    } else if (cmp < 0) {
      u64 bc = (is_sub != 0ULL) ? bi_neg(pool, b->coeffs[ib]) : b->coeffs[ib];
      if (bc == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      tmp->coeffs[out] = bc;
      if (nv > 0ULL) {
        mpoly_exp_copy(tmp->exps + out * nv, b->exps + ib * nv, nv);
      }
      out = out + 1ULL;
      ib = ib + 1ULL;
    } else {
      u64 c = (is_sub != 0ULL) ? bi_sub(pool, a->coeffs[ia], b->coeffs[ib])
                               : bi_add(pool, a->coeffs[ia], b->coeffs[ib]);
      if (c == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      if (c != BI_ZERO) {
        tmp->coeffs[out] = c;
        if (nv > 0ULL) {
          mpoly_exp_copy(tmp->exps + out * nv, a->exps + ia * nv, nv);
        }
        out = out + 1ULL;
      }
      ia = ia + 1ULL;
      ib = ib + 1ULL;
    }
  }
  while (ia < la) {
    tmp->coeffs[out] = a->coeffs[ia];
    if (nv > 0ULL) {
      mpoly_exp_copy(tmp->exps + out * nv, a->exps + ia * nv, nv);
    }
    out = out + 1ULL;
    ia = ia + 1ULL;
  }
  while (ib < lb) {
    u64 bc = (is_sub != 0ULL) ? bi_neg(pool, b->coeffs[ib]) : b->coeffs[ib];
    if (bc == BI_OOM) {
      arena->top = saved_top;
      return 0ULL;
    }
    tmp->coeffs[out] = bc;
    if (nv > 0ULL) {
      mpoly_exp_copy(tmp->exps + out * nv, b->exps + ib * nv, nv);
    }
    out = out + 1ULL;
    ib = ib + 1ULL;
  }
  tmp->length = out;
  if (res->nvars == nv && res->alloc >= out) {
    u64 ok = fmpz_mpoly_set(arena, res, tmp);
    arena->top = saved_top;
    return ok;
  }
  res->coeffs = tmp->coeffs;
  res->exps = tmp->exps;
  res->length = out;
  res->alloc = tmp->alloc;
  res->nvars = nv;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/add.c: 2-pointer lex-descending merge res = a + b (aliasing-safe). */
u64 fmpz_mpoly_add(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                   const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  return fmpz_mpoly_addsub(ctx, res, a, b, 0ULL);
}

/* Upstream src/fmpz_mpoly/sub.c: 2-pointer lex-descending merge res = a - b (aliasing-safe). */
u64 fmpz_mpoly_sub(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                   const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  return fmpz_mpoly_addsub(ctx, res, a, b, 1ULL);
}

/* Upstream src/fmpz_mpoly/mul.c: sparse product + sort_combine (aliasing-safe). */
u64 fmpz_mpoly_mul(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                   const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  if (a->nvars != b->nvars) {
    return 0ULL;
  }
  u64 nv = a->nvars;
  u64 la = a->length;
  u64 lb = b->length;
  if (la == 0ULL || lb == 0ULL) {
    if (res->nvars != nv) {
      res->nvars = nv;
      res->alloc = 0ULL;
    }
    res->length = 0ULL;
    return 1ULL;
  }
  if (la > 0x0FFFFFFFULL / lb) {
    return 0ULL;
  }
  u64 prod_len = la * lb;
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  fmpz_mpoly_t *tmp = fmpz_mpoly_alloc_temp(arena, prod_len, nv);
  if ((u64)tmp == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 out = 0ULL;
  u64 i = 0ULL;
  while (i < la) {
    u64 j = 0ULL;
    while (j < lb) {
      u64 c = bi_mul(pool, a->coeffs[i], b->coeffs[j]);
      if (c == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      if (c != BI_ZERO) {
        tmp->coeffs[out] = c;
        if (nv > 0ULL) {
          if (mpoly_exp_add(tmp->exps + out * nv, a->exps + i * nv,
                            b->exps + j * nv, nv) == 0ULL) {
            arena->top = saved_top;
            return 0ULL;
          }
        }
        out = out + 1ULL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  tmp->length = out;
  if (fmpz_mpoly_sort_combine(ctx, tmp) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (res->nvars == nv && res->alloc >= tmp->length) {
    u64 ok = fmpz_mpoly_set(arena, res, tmp);
    arena->top = saved_top;
    return ok;
  }
  res->coeffs = tmp->coeffs;
  res->exps = tmp->exps;
  res->length = tmp->length;
  res->alloc = tmp->alloc;
  res->nvars = nv;
  return 1ULL;
}

/* Helper: multiply sorted poly a by single term (coeff * x^exp), preserving lex order. */
u64 fmpz_mpoly_mul_term(FlintPolyCtx *ctx, fmpz_mpoly_t *res,
                        const fmpz_mpoly_t *a, u64 coeff, const u32 *exp) {
  u64 nv = a->nvars;
  if (a->length == 0ULL || coeff == BI_ZERO) {
    if (res->nvars != nv) {
      res->nvars = nv;
      res->alloc = 0ULL;
    }
    res->length = 0ULL;
    return 1ULL;
  }
  if (res->nvars != nv) {
    res->nvars = nv;
    res->alloc = 0ULL;
    res->length = 0ULL;
  }
  if (fmpz_mpoly_fit_length(ctx->arena, res, a->length) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 i = 0ULL;
  while (i < a->length) {
    u64 c = (coeff == BI_ONE) ? a->coeffs[i] : bi_mul(pool, a->coeffs[i], coeff);
    if (c == BI_OOM) {
      return 0ULL;
    }
    res->coeffs[i] = c;
    if (nv > 0ULL) {
      if (mpoly_exp_add(res->exps + i * nv, a->exps + i * nv, exp, nv) == 0ULL) {
        return 0ULL;
      }
    }
    i = i + 1ULL;
  }
  res->length = a->length;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/divides.c: exact multivariate division q = a / b over Z[x]. */
u64 fmpz_mpoly_divexact(FlintPolyCtx *ctx, fmpz_mpoly_t *q,
                        const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  if (a->nvars != b->nvars || b->length == 0ULL) {
    return 0ULL;
  }
  u64 nv = a->nvars;
  if (a->length == 0ULL) {
    if (q->nvars != nv) {
      q->nvars = nv;
      q->alloc = 0ULL;
    }
    q->length = 0ULL;
    return 1ULL;
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  fmpz_mpoly_t *rem = fmpz_mpoly_alloc_temp(arena, a->length, nv);
  fmpz_mpoly_t *qtmp = fmpz_mpoly_alloc_temp(arena, 8ULL, nv);
  fmpz_mpoly_t *prod = fmpz_mpoly_alloc_temp(arena, b->length, nv);
  u64 *rem_slot = (u64 *)fmpz_mpoly_arena_alloc(arena, 8ULL);
  u32 *qexp = (nv > 0ULL) ? (u32 *)fmpz_mpoly_arena_alloc(arena, nv * 4ULL) : (u32 *)0ULL;
  if ((u64)rem == 0ULL || (u64)qtmp == 0ULL || (u64)prod == 0ULL ||
      (u64)rem_slot == 0ULL || (nv > 0ULL && (u64)qexp == 0ULL)) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (fmpz_mpoly_set(arena, rem, a) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 b_lc = b->coeffs[0ULL];
  while (rem->length > 0ULL) {
    if (nv > 0ULL && mpoly_exp_divides(rem->exps, b->exps, nv) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    u64 qc = bi_divmod(pool, rem->coeffs[0ULL], b_lc, rem_slot);
    if (qc == BI_OOM || *rem_slot != BI_ZERO) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (nv > 0ULL) {
      mpoly_exp_sub(qexp, rem->exps, b->exps, nv);
    }
    if (fmpz_mpoly_push_term(arena, qtmp, qc, qexp) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (fmpz_mpoly_mul_term(ctx, prod, b, qc, qexp) == 0ULL ||
        fmpz_mpoly_sub(ctx, rem, rem, prod) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
  }
  if (q->nvars == nv && q->alloc >= qtmp->length) {
    u64 ok = fmpz_mpoly_set(arena, q, qtmp);
    arena->top = saved_top;
    return ok;
  }
  q->coeffs = qtmp->coeffs;
  q->exps = qtmp->exps;
  q->length = qtmp->length;
  q->alloc = qtmp->alloc;
  q->nvars = nv;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly/divrem_ideal.c (monic generators):
   reduce f modulo monic gens[0..ngens); q (optional, may be NULL) holds ngens quotients. */
u64 fmpz_mpoly_divrem_ideal_monic(FlintPolyCtx *ctx, fmpz_mpoly_t *q, fmpz_mpoly_t *r,
                                  const fmpz_mpoly_t *f, const fmpz_mpoly_t *gens,
                                  ulong ngens) {
  u64 nv = f->nvars;
  BiPool *pool = ctx->pool;
  FlintArena *arena = ctx->arena;
  ulong k = 0ULL;
  while (k < ngens) {
    if (gens[k].nvars != nv || gens[k].length == 0ULL ||
        bi_cmp(pool, gens[k].coeffs[0ULL], BI_ONE) != 0) {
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
    if ((u64)q != 0ULL) {
      k = 0ULL;
      while (k < ngens) {
        if (q[k].nvars != nv) {
          q[k].nvars = nv;
          q[k].alloc = 0ULL;
        }
        q[k].length = 0ULL;
        k = k + 1ULL;
      }
    }
    return 1ULL;
  }
  u64 saved_top = arena->top;
  fmpz_mpoly_t *p = fmpz_mpoly_alloc_temp(arena, f->length, nv);
  fmpz_mpoly_t *rem = fmpz_mpoly_alloc_temp(arena, 8ULL, nv);
  fmpz_mpoly_t *prod = fmpz_mpoly_alloc_temp(arena, 8ULL, nv);
  u32 *qexp = (nv > 0ULL) ? (u32 *)fmpz_mpoly_arena_alloc(arena, nv * 4ULL) : (u32 *)0ULL;
  if ((u64)p == 0ULL || (u64)rem == 0ULL || (u64)prod == 0ULL ||
      (nv > 0ULL && (u64)qexp == 0ULL)) {
    arena->top = saved_top;
    return 0ULL;
  }
  fmpz_mpoly_t *qtmp = (fmpz_mpoly_t *)0ULL;
  if ((u64)q != 0ULL && ngens > 0ULL) {
    qtmp = (fmpz_mpoly_t *)fmpz_mpoly_arena_alloc(arena, ngens * sizeof(fmpz_mpoly_t));
    if ((u64)qtmp == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    k = 0ULL;
    while (k < ngens) {
      qtmp[k].coeffs = (u64 *)0ULL;
      qtmp[k].exps = (u32 *)0ULL;
      qtmp[k].length = 0ULL;
      qtmp[k].alloc = 0ULL;
      qtmp[k].nvars = nv;
      k = k + 1ULL;
    }
  }
  if (fmpz_mpoly_set(arena, p, f) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  while (p->length > 0ULL) {
    ulong hit = ngens;
    k = 0ULL;
    while (k < ngens) {
      if (nv == 0ULL || mpoly_exp_divides(p->exps, gens[k].exps, nv) != 0ULL) {
        hit = k;
        break;
      }
      k = k + 1ULL;
    }
    if (hit < ngens) {
      u64 c = p->coeffs[0ULL];
      if (nv > 0ULL) {
        mpoly_exp_sub(qexp, p->exps, gens[hit].exps, nv);
      }
      if ((u64)qtmp != 0ULL) {
        if (fmpz_mpoly_push_term(arena, &qtmp[hit], c, qexp) == 0ULL) {
          arena->top = saved_top;
          return 0ULL;
        }
      }
      if (fmpz_mpoly_mul_term(ctx, prod, &gens[hit], c, qexp) == 0ULL ||
          fmpz_mpoly_sub(ctx, p, p, prod) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
    } else {
      if (fmpz_mpoly_push_term(arena, rem, p->coeffs[0ULL], p->exps) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
      u64 i = 1ULL;
      while (i < p->length) {
        p->coeffs[i - 1ULL] = p->coeffs[i];
        if (nv > 0ULL) {
          mpoly_exp_copy(p->exps + (i - 1ULL) * nv, p->exps + i * nv, nv);
        }
        i = i + 1ULL;
      }
      p->length = p->length - 1ULL;
    }
  }
  u64 kept_arena = 0ULL;
  if (r->nvars == nv && r->alloc >= rem->length) {
    if (fmpz_mpoly_set(arena, r, rem) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
  } else {
    r->coeffs = rem->coeffs;
    r->exps = rem->exps;
    r->length = rem->length;
    r->alloc = rem->alloc;
    r->nvars = nv;
    kept_arena = 1ULL;
  }
  if ((u64)q != 0ULL) {
    k = 0ULL;
    while (k < ngens) {
      if (q[k].nvars == nv && q[k].alloc >= qtmp[k].length) {
        if (fmpz_mpoly_set(arena, &q[k], &qtmp[k]) == 0ULL) {
          if (kept_arena == 0ULL) {
            arena->top = saved_top;
          }
          return 0ULL;
        }
      } else {
        q[k].coeffs = qtmp[k].coeffs;
        q[k].exps = qtmp[k].exps;
        q[k].length = qtmp[k].length;
        q[k].alloc = qtmp[k].alloc;
        q[k].nvars = nv;
        kept_arena = 1ULL;
      }
      k = k + 1ULL;
    }
  }
  if (kept_arena == 0ULL) {
    arena->top = saved_top;
  }
  return 1ULL;
}

/* Helper: in-place primitive part with positive leading coeff on nonzero fmpz_mpoly_t. */
u64 fmpz_mpoly_primitive_part_inplace(BiPool *pool, fmpz_mpoly_t *p) {
  if (p->length == 0ULL) {
    return 1ULL;
  }
  u64 c = fmpz_mpoly_content(pool, p);
  if (c == BI_OOM) {
    return 0ULL;
  }
  if (bi_is_neg(pool, p->coeffs[0ULL]) != 0ULL) {
    c = bi_neg(pool, c);
    if (c == BI_OOM) {
      return 0ULL;
    }
  }
  return fmpz_mpoly_scalar_divexact_fmpz(pool, p, c);
}

/* Helper: sparse univariate primitive PRS GCD for nvars == 1 (powers canonical Q(x)). */
u64 fmpz_mpoly_gcd_univar(FlintPolyCtx *ctx, fmpz_mpoly_t *g,
                          const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  if (a->nvars != 1ULL || b->nvars != 1ULL || a->length == 0ULL || b->length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 saved_top = arena->top;
  fmpz_mpoly_t *u = fmpz_mpoly_alloc_temp(arena, a->length, 1ULL);
  fmpz_mpoly_t *v = fmpz_mpoly_alloc_temp(arena, b->length, 1ULL);
  fmpz_mpoly_t *prod = fmpz_mpoly_alloc_temp(arena, 8ULL, 1ULL);
  u32 *shift_exp = (u32 *)fmpz_mpoly_arena_alloc(arena, 8ULL);
  if ((u64)u == 0ULL || (u64)v == 0ULL || (u64)prod == 0ULL || (u64)shift_exp == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (fmpz_mpoly_set(arena, u, a) == 0ULL || fmpz_mpoly_set(arena, v, b) == 0ULL ||
      fmpz_mpoly_primitive_part_inplace(pool, u) == 0ULL ||
      fmpz_mpoly_primitive_part_inplace(pool, v) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  while (v->length > 0ULL) {
    if (v->length == 1ULL && v->exps[0ULL] == 0u) {
      if (fmpz_mpoly_one(arena, u) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
      break;
    }
    if (u->exps[0ULL] < v->exps[0ULL]) {
      fmpz_mpoly_t *sw = u;
      u = v;
      v = sw;
    }
    while (u->length > 0ULL && u->exps[0ULL] >= v->exps[0ULL]) {
      u64 lv = v->coeffs[0ULL];
      u64 lu = u->coeffs[0ULL];
      shift_exp[0ULL] = u->exps[0ULL] - v->exps[0ULL];
      if (lv != BI_ONE) {
        u64 i = 0ULL;
        while (i < u->length) {
          u64 sc = bi_mul(pool, u->coeffs[i], lv);
          if (sc == BI_OOM) {
            arena->top = saved_top;
            return 0ULL;
          }
          u->coeffs[i] = sc;
          i = i + 1ULL;
        }
      }
      if (fmpz_mpoly_mul_term(ctx, prod, v, lu, shift_exp) == 0ULL ||
          fmpz_mpoly_sub(ctx, u, u, prod) == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
    }
    if (u->length == 0ULL) {
      u = v;
      break;
    }
    if (fmpz_mpoly_primitive_part_inplace(pool, u) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    fmpz_mpoly_t *sw = u;
    u = v;
    v = sw;
  }
  if (g->nvars == 1ULL && g->alloc >= u->length) {
    u64 ok = fmpz_mpoly_set(arena, g, u);
    arena->top = saved_top;
    return ok;
  }
  g->coeffs = u->coeffs;
  g->exps = u->exps;
  g->length = u->length;
  g->alloc = u->alloc;
  g->nvars = 1ULL;
  return 1ULL;
}

/* Upstream src/fmpz_mpoly_q.h fmpz_mpoly_q_is_zero. */
u64 fmpz_mpoly_q_is_zero(const fmpz_mpoly_q_t *x) {
  return (x->num.length == 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/fmpz_mpoly_q.h fmpz_mpoly_q_zero: set x = 0 / 1. */
u64 fmpz_mpoly_q_zero(FlintArena *arena, fmpz_mpoly_q_t *x) {
  x->num.length = 0ULL;
  if (x->den.nvars != x->num.nvars) {
    x->den.nvars = x->num.nvars;
    x->den.alloc = 0ULL;
    x->den.length = 0ULL;
  }
  return fmpz_mpoly_one(arena, &x->den);
}

/* Upstream src/fmpz_mpoly_q.h fmpz_mpoly_q_one: set x = 1 / 1. */
u64 fmpz_mpoly_q_one(FlintArena *arena, fmpz_mpoly_q_t *x) {
  if (x->den.nvars != x->num.nvars) {
    x->den.nvars = x->num.nvars;
    x->den.alloc = 0ULL;
    x->den.length = 0ULL;
  }
  if (fmpz_mpoly_one(arena, &x->num) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_one(arena, &x->den);
}

/* Upstream src/fmpz_mpoly_q/set.c: copy rational function a into res. */
u64 fmpz_mpoly_q_set(FlintArena *arena, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a) {
  if (res == a) {
    return 1ULL;
  }
  if (fmpz_mpoly_set(arena, &res->num, &a->num) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_set(arena, &res->den, &a->den);
}

/* Upstream src/fmpz_mpoly_q/canonicalise.c:
   den > 0 lead, gcd(content) = 1, common monomial & exact/univariate factor cancellation. */
u64 fmpz_mpoly_q_canonicalise(FlintPolyCtx *ctx, fmpz_mpoly_q_t *x) {
  if (x->den.length == 0ULL || x->num.nvars != x->den.nvars) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 nv = x->num.nvars;
  if (x->num.length == 0ULL) {
    return fmpz_mpoly_one(arena, &x->den);
  }
  if (bi_is_neg(pool, x->den.coeffs[0ULL]) != 0ULL) {
    if (fmpz_mpoly_neg(ctx, &x->num, &x->num) == 0ULL ||
        fmpz_mpoly_neg(ctx, &x->den, &x->den) == 0ULL) {
      return 0ULL;
    }
  }
  u64 cn = fmpz_mpoly_content(pool, &x->num);
  u64 cd = fmpz_mpoly_content(pool, &x->den);
  if (cn == BI_OOM || cd == BI_OOM) {
    return 0ULL;
  }
  u64 cg = bi_gcd(pool, cn, cd);
  if (cg == BI_OOM) {
    return 0ULL;
  }
  u64 rn = cn;
  u64 rd = cd;
  if (cg != BI_ONE) {
    if (fmpz_mpoly_scalar_divexact_fmpz(pool, &x->num, cg) == 0ULL ||
        fmpz_mpoly_scalar_divexact_fmpz(pool, &x->den, cg) == 0ULL) {
      return 0ULL;
    }
    rn = bi_divmod(pool, cn, cg, (u64 *)0ULL);
    rd = bi_divmod(pool, cd, cg, (u64 *)0ULL);
    if (rn == BI_OOM || rd == BI_OOM) {
      return 0ULL;
    }
  }
  if (nv > 0ULL) {
    u64 v = 0ULL;
    while (v < nv) {
      u32 min_e = x->num.exps[v];
      u64 i = 1ULL;
      while (i < x->num.length && min_e > 0u) {
        u32 ev = x->num.exps[i * nv + v];
        if (ev < min_e) {
          min_e = ev;
        }
        i = i + 1ULL;
      }
      i = 0ULL;
      while (i < x->den.length && min_e > 0u) {
        u32 ev = x->den.exps[i * nv + v];
        if (ev < min_e) {
          min_e = ev;
        }
        i = i + 1ULL;
      }
      if (min_e > 0u) {
        i = 0ULL;
        while (i < x->num.length) {
          x->num.exps[i * nv + v] = x->num.exps[i * nv + v] - min_e;
          i = i + 1ULL;
        }
        i = 0ULL;
        while (i < x->den.length) {
          x->den.exps[i * nv + v] = x->den.exps[i * nv + v] - min_e;
          i = i + 1ULL;
        }
      }
      v = v + 1ULL;
    }
  }
  if (fmpz_mpoly_is_one(pool, &x->den) != 0ULL) {
    return 1ULL;
  }
  if (x->den.length == 1ULL && (nv == 0ULL || mpoly_exp_is_zero(x->den.exps, nv) != 0ULL)) {
    return 1ULL;
  }
  u64 saved_top = arena->top;
  fmpz_mpoly_t *pn = fmpz_mpoly_alloc_temp(arena, x->num.length, nv);
  fmpz_mpoly_t *pd = fmpz_mpoly_alloc_temp(arena, x->den.length, nv);
  fmpz_mpoly_t *q = fmpz_mpoly_alloc_temp(arena, x->num.length + x->den.length, nv);
  if ((u64)pn == 0ULL || (u64)pd == 0ULL || (u64)q == 0ULL ||
      fmpz_mpoly_set(arena, pn, &x->num) == 0ULL ||
      fmpz_mpoly_set(arena, pd, &x->den) == 0ULL ||
      fmpz_mpoly_scalar_divexact_fmpz(pool, pn, rn) == 0ULL ||
      fmpz_mpoly_scalar_divexact_fmpz(pool, pd, rd) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (fmpz_mpoly_divexact(ctx, q, pn, pd) != 0ULL) {
    u64 i = 0ULL;
    while (i < q->length && rn != BI_ONE) {
      u64 sc = bi_mul(pool, q->coeffs[i], rn);
      if (sc == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      q->coeffs[i] = sc;
      i = i + 1ULL;
    }
    u64 had_room = (x->num.alloc >= q->length && x->den.alloc >= 1ULL) ? 1ULL : 0ULL;
    u64 ok = fmpz_mpoly_set(arena, &x->num, q);
    if (ok != 0ULL) {
      ok = fmpz_mpoly_fit_length(arena, &x->den, 1ULL);
    }
    if (ok != 0ULL) {
      x->den.coeffs[0ULL] = rd;
      if (nv > 0ULL) {
        mpoly_exp_zero(x->den.exps, nv);
      }
      x->den.length = 1ULL;
    }
    if (ok != 0ULL && had_room != 0ULL) {
      arena->top = saved_top;
    }
    return ok;
  }
  if (fmpz_mpoly_divexact(ctx, q, pd, pn) != 0ULL) {
    u64 i = 0ULL;
    while (i < q->length && rd != BI_ONE) {
      u64 sc = bi_mul(pool, q->coeffs[i], rd);
      if (sc == BI_OOM) {
        arena->top = saved_top;
        return 0ULL;
      }
      q->coeffs[i] = sc;
      i = i + 1ULL;
    }
    u64 had_room = (x->num.alloc >= 1ULL && x->den.alloc >= q->length) ? 1ULL : 0ULL;
    u64 ok = fmpz_mpoly_fit_length(arena, &x->num, 1ULL);
    if (ok != 0ULL) {
      x->num.coeffs[0ULL] = rn;
      if (nv > 0ULL) {
        mpoly_exp_zero(x->num.exps, nv);
      }
      x->num.length = 1ULL;
      ok = fmpz_mpoly_set(arena, &x->den, q);
    }
    if (ok != 0ULL && bi_is_neg(pool, x->den.coeffs[0ULL]) != 0ULL) {
      if (fmpz_mpoly_neg(ctx, &x->num, &x->num) == 0ULL ||
          fmpz_mpoly_neg(ctx, &x->den, &x->den) == 0ULL) {
        ok = 0ULL;
      }
    }
    if (ok != 0ULL && had_room != 0ULL) {
      arena->top = saved_top;
    }
    return ok;
  }
  if (nv == 1ULL) {
    fmpz_mpoly_t *g = fmpz_mpoly_alloc_temp(arena, x->den.length, 1ULL);
    fmpz_mpoly_t *qn = fmpz_mpoly_alloc_temp(arena, x->num.length, 1ULL);
    fmpz_mpoly_t *qd = fmpz_mpoly_alloc_temp(arena, x->den.length, 1ULL);
    if ((u64)g != 0ULL && (u64)qn != 0ULL && (u64)qd != 0ULL &&
        fmpz_mpoly_gcd_univar(ctx, g, &x->num, &x->den) != 0ULL) {
      if (fmpz_mpoly_is_one(pool, g) == 0ULL) {
        if (fmpz_mpoly_divexact(ctx, qn, &x->num, g) != 0ULL &&
            fmpz_mpoly_divexact(ctx, qd, &x->den, g) != 0ULL) {
          u64 had_room = (x->num.alloc >= qn->length && x->den.alloc >= qd->length) ? 1ULL : 0ULL;
          if (fmpz_mpoly_set(arena, &x->num, qn) == 0ULL ||
              fmpz_mpoly_set(arena, &x->den, qd) == 0ULL) {
            return 0ULL;
          }
          if (bi_is_neg(pool, x->den.coeffs[0ULL]) != 0ULL) {
            if (fmpz_mpoly_neg(ctx, &x->num, &x->num) == 0ULL ||
                fmpz_mpoly_neg(ctx, &x->den, &x->den) == 0ULL) {
              return 0ULL;
            }
          }
          if (had_room != 0ULL) {
            arena->top = saved_top;
          }
          return 1ULL;
        }
      }
    }
  }
  arena->top = saved_top;
  return 1ULL;
}

/* Helper: allocate a temporary fmpz_mpoly_q_t with nvars from arena. */
fmpz_mpoly_q_t *fmpz_mpoly_q_alloc_temp(FlintArena *arena, u64 nvars) {
  fmpz_mpoly_q_t *q = (fmpz_mpoly_q_t *)fmpz_mpoly_arena_alloc(arena, sizeof(fmpz_mpoly_q_t));
  if ((u64)q == 0ULL) {
    return (fmpz_mpoly_q_t *)0ULL;
  }
  q->num.coeffs = (u64 *)0ULL;
  q->num.exps = (u32 *)0ULL;
  q->num.length = 0ULL;
  q->num.alloc = 0ULL;
  q->num.nvars = nvars;
  q->den.coeffs = (u64 *)0ULL;
  q->den.exps = (u32 *)0ULL;
  q->den.length = 0ULL;
  q->den.alloc = 0ULL;
  q->den.nvars = nvars;
  return q;
}

/* Shared rational-function addition/subtraction (is_sub == 0 => add, 1 => sub). */
u64 fmpz_mpoly_q_addsub(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                        const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b, u64 is_sub) {
  if (a->num.nvars != b->num.nvars || a->den.length == 0ULL || b->den.length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 nv = a->num.nvars;
  if (b->num.length == 0ULL) {
    return fmpz_mpoly_q_set(arena, res, a);
  }
  if (a->num.length == 0ULL) {
    if (fmpz_mpoly_q_set(arena, res, b) == 0ULL) {
      return 0ULL;
    }
    return (is_sub != 0ULL) ? fmpz_mpoly_neg(ctx, &res->num, &res->num) : 1ULL;
  }
  fmpz_mpoly_q_t *out = fmpz_mpoly_q_alloc_temp(arena, nv);
  if ((u64)out == 0ULL) {
    return 0ULL;
  }
  if (fmpz_mpoly_equal(pool, &a->den, &b->den) != 0ULL) {
    if (fmpz_mpoly_addsub(ctx, &out->num, &a->num, &b->num, is_sub) == 0ULL ||
        fmpz_mpoly_set(arena, &out->den, &a->den) == 0ULL) {
      return 0ULL;
    }
  } else {
    fmpz_mpoly_t *t1 = fmpz_mpoly_alloc_temp(arena, 0ULL, nv);
    fmpz_mpoly_t *t2 = fmpz_mpoly_alloc_temp(arena, 0ULL, nv);
    if ((u64)t1 == 0ULL || (u64)t2 == 0ULL) {
      return 0ULL;
    }
    if (fmpz_mpoly_divexact(ctx, t1, &b->den, &a->den) != 0ULL) {
      if (fmpz_mpoly_mul(ctx, t2, &a->num, t1) == 0ULL ||
          fmpz_mpoly_addsub(ctx, &out->num, t2, &b->num, is_sub) == 0ULL ||
          fmpz_mpoly_set(arena, &out->den, &b->den) == 0ULL) {
        return 0ULL;
      }
    } else if (fmpz_mpoly_divexact(ctx, t1, &a->den, &b->den) != 0ULL) {
      if (fmpz_mpoly_mul(ctx, t2, &b->num, t1) == 0ULL ||
          fmpz_mpoly_addsub(ctx, &out->num, &a->num, t2, is_sub) == 0ULL ||
          fmpz_mpoly_set(arena, &out->den, &a->den) == 0ULL) {
        return 0ULL;
      }
    } else {
      if (fmpz_mpoly_mul(ctx, t1, &a->num, &b->den) == 0ULL ||
          fmpz_mpoly_mul(ctx, t2, &b->num, &a->den) == 0ULL ||
          fmpz_mpoly_addsub(ctx, &out->num, t1, t2, is_sub) == 0ULL ||
          fmpz_mpoly_mul(ctx, &out->den, &a->den, &b->den) == 0ULL) {
        return 0ULL;
      }
    }
  }
  if (fmpz_mpoly_q_canonicalise(ctx, out) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_q_set(arena, res, out);
}

/* Upstream src/fmpz_mpoly_q/add.c: res = a + b (canonical, aliasing-safe). */
u64 fmpz_mpoly_q_add(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                     const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b) {
  return fmpz_mpoly_q_addsub(ctx, res, a, b, 0ULL);
}

/* Upstream src/fmpz_mpoly_q/sub.c: res = a - b (canonical, aliasing-safe). */
u64 fmpz_mpoly_q_sub(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                     const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b) {
  return fmpz_mpoly_q_addsub(ctx, res, a, b, 1ULL);
}

/* Upstream src/fmpz_mpoly_q/mul.c: res = a * b (canonical, aliasing-safe). */
u64 fmpz_mpoly_q_mul(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                     const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b) {
  if (a->num.nvars != b->num.nvars || a->den.length == 0ULL || b->den.length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  u64 nv = a->num.nvars;
  if (a->num.length == 0ULL || b->num.length == 0ULL) {
    if (res->num.nvars != nv) {
      res->num.nvars = nv;
      res->num.alloc = 0ULL;
      res->num.length = 0ULL;
    }
    return fmpz_mpoly_q_zero(arena, res);
  }
  fmpz_mpoly_q_t *out = fmpz_mpoly_q_alloc_temp(arena, nv);
  if ((u64)out == 0ULL) {
    return 0ULL;
  }
  if (fmpz_mpoly_mul(ctx, &out->num, &a->num, &b->num) == 0ULL ||
      fmpz_mpoly_mul(ctx, &out->den, &a->den, &b->den) == 0ULL) {
    return 0ULL;
  }
  if (fmpz_mpoly_q_canonicalise(ctx, out) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_q_set(arena, res, out);
}

/* Upstream src/fmpz_mpoly_q/inv.c: res = 1 / a (canonical, aliasing-safe). */
u64 fmpz_mpoly_q_inv(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res, const fmpz_mpoly_q_t *a) {
  if (a->num.length == 0ULL || a->den.length == 0ULL) {
    return 0ULL;
  }
  if (res == a) {
    u64 *tc = res->num.coeffs;
    u32 *te = res->num.exps;
    u64 tl = res->num.length;
    u64 ta = res->num.alloc;
    u64 tn = res->num.nvars;
    res->num.coeffs = res->den.coeffs;
    res->num.exps = res->den.exps;
    res->num.length = res->den.length;
    res->num.alloc = res->den.alloc;
    res->num.nvars = res->den.nvars;
    res->den.coeffs = tc;
    res->den.exps = te;
    res->den.length = tl;
    res->den.alloc = ta;
    res->den.nvars = tn;
  } else {
    if (fmpz_mpoly_set(ctx->arena, &res->num, &a->den) == 0ULL ||
        fmpz_mpoly_set(ctx->arena, &res->den, &a->num) == 0ULL) {
      return 0ULL;
    }
  }
  if (bi_is_neg(ctx->pool, res->den.coeffs[0ULL]) != 0ULL) {
    if (fmpz_mpoly_neg(ctx, &res->num, &res->num) == 0ULL ||
        fmpz_mpoly_neg(ctx, &res->den, &res->den) == 0ULL) {
      return 0ULL;
    }
  }
  return 1ULL;
}

/* Upstream src/fmpz_mpoly_q/div.c: res = a / b (canonical, aliasing-safe). */
u64 fmpz_mpoly_q_div(FlintPolyCtx *ctx, fmpz_mpoly_q_t *res,
                     const fmpz_mpoly_q_t *a, const fmpz_mpoly_q_t *b) {
  if (a->num.nvars != b->num.nvars || a->den.length == 0ULL ||
      b->den.length == 0ULL || b->num.length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  u64 nv = a->num.nvars;
  if (a->num.length == 0ULL) {
    if (res->num.nvars != nv) {
      res->num.nvars = nv;
      res->num.alloc = 0ULL;
      res->num.length = 0ULL;
    }
    return fmpz_mpoly_q_zero(arena, res);
  }
  fmpz_mpoly_q_t *out = fmpz_mpoly_q_alloc_temp(arena, nv);
  if ((u64)out == 0ULL) {
    return 0ULL;
  }
  if (fmpz_mpoly_mul(ctx, &out->num, &a->num, &b->den) == 0ULL ||
      fmpz_mpoly_mul(ctx, &out->den, &a->den, &b->num) == 0ULL) {
    return 0ULL;
  }
  if (fmpz_mpoly_q_canonicalise(ctx, out) == 0ULL) {
    return 0ULL;
  }
  return fmpz_mpoly_q_set(arena, res, out);
}
"

/-- Self-contained `fmpz_mpoly` + `fmpz_mpoly_q` + `Std.BigNum` QBE module (`0` externs). -/
def flintFmpzMpolyMod : Module := ⟨bigNumMod.fns ++ flintFmpzMpoly_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.FmpzMpoly
