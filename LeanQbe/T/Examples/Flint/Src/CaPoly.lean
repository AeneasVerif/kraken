/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.Flint.Src.CaHeader
public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.Flint.Src.CaHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT / Calcium `ca_poly` Polynomial Engine in Extended C0 (`Flint/Src/CaPoly.lean`)

High-fidelity port of upstream FLINT 3 / Calcium `src/ca_poly/`:
* `ca_poly_fit_length`, `ca_poly_normalise`, `ca_poly_zero`, `ca_poly_one`, `ca_poly_set`
* `ca_poly_mul` (aliasing-safe schoolbook over `ca_t`)
* `ca_poly_set_roots` (iterative balanced product tree `∏ (x - r_i)`, powering
  `swinnerton_dyer_poly.c`)
* `ca_poly_evaluate` (exact Horner evaluation over `ca_t`).

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 4` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.CaPoly

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src

@[expose] public section

flint_c0! flintCaPoly "
#include \"flint_ca_types.h\"

extern u8 *ca_field_arena_alloc(FlintArena *arena, u64 bytes);
extern void ca_init(ca_t *x);
extern void ca_zero(ca_ctx_t *ctx, ca_t *res);
extern void ca_one(ca_ctx_t *ctx, ca_t *res);
extern u64 ca_set(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_neg(ca_ctx_t *ctx, ca_t *res, const ca_t *x);
extern u64 ca_add(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);
extern u64 ca_mul(ca_ctx_t *ctx, ca_t *res, const ca_t *x, const ca_t *y);

/* Ensure ca_poly_t p has capacity >= len coefficients, preserving existing coeffs. */
u64 ca_poly_fit_length(ca_ctx_t *ctx, ca_poly_t *p, ulong len) {
  if (p->alloc >= len) {
    return 1ULL;
  }
  if (len > 0x00FFFFFFULL) {
    return 0ULL;
  }
  ca_t *nbuf = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, len * sizeof(ca_t));
  if ((u64)nbuf == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < p->length) {
    ca_init(&nbuf[i]);
    if (ca_set(ctx, &nbuf[i], &p->coeffs[i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  while (i < len) {
    ca_init(&nbuf[i]);
    i = i + 1ULL;
  }
  p->coeffs = nbuf;
  p->alloc = len;
  return 1ULL;
}

/* Strip trailing canonical rational zero coefficients. */
void ca_poly_normalise(ca_ctx_t *ctx, ca_poly_t *p) {
  (void)ctx;
  ulong len = p->length;
  while (len > 0ULL) {
    ca_t *c = &p->coeffs[len - 1ULL];
    if (c->special == CA_SPECIAL_NONE && c->field_idx == 0ULL && c->q.num == BI_ZERO) {
      len = len - 1ULL;
    } else {
      break;
    }
  }
  p->length = len;
}

/* Upstream src/ca_poly.h ca_poly_zero. */
void ca_poly_zero(ca_ctx_t *ctx, ca_poly_t *p) {
  (void)ctx;
  p->length = 0ULL;
}

/* Upstream src/ca_poly.h ca_poly_one. */
u64 ca_poly_one(ca_ctx_t *ctx, ca_poly_t *p) {
  if (ca_poly_fit_length(ctx, p, 1ULL) == 0ULL) {
    return 0ULL;
  }
  ca_one(ctx, &p->coeffs[0ULL]);
  p->length = 1ULL;
  return 1ULL;
}

/* Upstream src/ca_poly/set.c: copy polynomial a into res. */
u64 ca_poly_set(ca_ctx_t *ctx, ca_poly_t *res, const ca_poly_t *a) {
  if (res == a) {
    return 1ULL;
  }
  if (a->length == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  if (ca_poly_fit_length(ctx, res, a->length) == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < a->length) {
    if (ca_set(ctx, &res->coeffs[i], &a->coeffs[i]) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  res->length = a->length;
  return 1ULL;
}

/* Upstream src/ca_poly/mul.c: exact schoolbook product res = a * b (aliasing-safe). */
u64 ca_poly_mul(ca_ctx_t *ctx, ca_poly_t *res, const ca_poly_t *a, const ca_poly_t *b) {
  ulong la = a->length;
  ulong lb = b->length;
  if (la == 0ULL || lb == 0ULL) {
    res->length = 0ULL;
    return 1ULL;
  }
  ulong out_len = la + lb - 1ULL;
  FlintArena *arena = ctx->poly->arena;
  ca_t *tmp = (ca_t *)ca_field_arena_alloc(arena, out_len * sizeof(ca_t));
  ca_t *prod = (ca_t *)ca_field_arena_alloc(arena, sizeof(ca_t));
  if ((u64)tmp == 0ULL || (u64)prod == 0ULL) {
    return 0ULL;
  }
  ulong k = 0ULL;
  while (k < out_len) {
    ca_zero(ctx, &tmp[k]);
    k = k + 1ULL;
  }
  ulong i = 0ULL;
  while (i < la) {
    const ca_t *ai = &a->coeffs[i];
    if (!(ai->special == CA_SPECIAL_NONE && ai->field_idx == 0ULL && ai->q.num == BI_ZERO)) {
      ulong j = 0ULL;
      while (j < lb) {
        const ca_t *bj = &b->coeffs[j];
        if (!(bj->special == CA_SPECIAL_NONE && bj->field_idx == 0ULL && bj->q.num == BI_ZERO)) {
          if (ca_mul(ctx, prod, ai, bj) == 0ULL ||
              ca_add(ctx, &tmp[i + j], &tmp[i + j], prod) == 0ULL) {
            return 0ULL;
          }
        }
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  if (ca_poly_fit_length(ctx, res, out_len) == 0ULL) {
    return 0ULL;
  }
  k = 0ULL;
  while (k < out_len) {
    if (ca_set(ctx, &res->coeffs[k], &tmp[k]) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  res->length = out_len;
  ca_poly_normalise(ctx, res);
  return 1ULL;
}

/* Upstream src/ca_poly/set_roots.c: iterative balanced product tree prod_{i < n} (x - roots[i]). */
u64 ca_poly_set_roots(ca_ctx_t *ctx, ca_poly_t *res, const ca_t *roots, ulong n) {
  if (n == 0ULL) {
    return ca_poly_one(ctx, res);
  }
  FlintArena *arena = ctx->poly->arena;
  ca_poly_t *cur = (ca_poly_t *)ca_field_arena_alloc(arena, n * sizeof(ca_poly_t));
  ca_poly_t *nxt = (ca_poly_t *)ca_field_arena_alloc(arena, n * sizeof(ca_poly_t));
  if ((u64)cur == 0ULL || (u64)nxt == 0ULL) {
    return 0ULL;
  }
  ulong i = 0ULL;
  while (i < n) {
    cur[i].coeffs = (ca_t *)0ULL;
    cur[i].length = 0ULL;
    cur[i].alloc = 0ULL;
    nxt[i].coeffs = (ca_t *)0ULL;
    nxt[i].length = 0ULL;
    nxt[i].alloc = 0ULL;
    if (ca_poly_fit_length(ctx, &cur[i], 2ULL) == 0ULL) {
      return 0ULL;
    }
    if (ca_neg(ctx, &cur[i].coeffs[0ULL], &roots[i]) == 0ULL) {
      return 0ULL;
    }
    ca_one(ctx, &cur[i].coeffs[1ULL]);
    cur[i].length = 2ULL;
    i = i + 1ULL;
  }
  ulong count = n;
  while (count > 1ULL) {
    ulong out_cnt = 0ULL;
    i = 0ULL;
    while (i + 1ULL < count) {
      if (ca_poly_mul(ctx, &nxt[out_cnt], &cur[i], &cur[i + 1ULL]) == 0ULL) {
        return 0ULL;
      }
      out_cnt = out_cnt + 1ULL;
      i = i + 2ULL;
    }
    if (i < count) {
      if (ca_poly_set(ctx, &nxt[out_cnt], &cur[i]) == 0ULL) {
        return 0ULL;
      }
      out_cnt = out_cnt + 1ULL;
    }
    ca_poly_t *sw = cur;
    cur = nxt;
    nxt = sw;
    count = out_cnt;
  }
  return ca_poly_set(ctx, res, &cur[0ULL]);
}

/* Upstream src/ca_poly/evaluate_horner.c: exact Horner evaluation res = p(x). */
u64 ca_poly_evaluate(ca_ctx_t *ctx, ca_t *res, const ca_poly_t *p, const ca_t *x) {
  if (p->length == 0ULL) {
    ca_zero(ctx, res);
    return 1ULL;
  }
  ca_t *acc = (ca_t *)ca_field_arena_alloc(ctx->poly->arena, sizeof(ca_t));
  if ((u64)acc == 0ULL) {
    return 0ULL;
  }
  ulong i = p->length - 1ULL;
  if (ca_set(ctx, acc, &p->coeffs[i]) == 0ULL) {
    return 0ULL;
  }
  while (i > 0ULL) {
    i = i - 1ULL;
    if (ca_mul(ctx, acc, acc, x) == 0ULL ||
        ca_add(ctx, acc, acc, &p->coeffs[i]) == 0ULL) {
      return 0ULL;
    }
  }
  return ca_set(ctx, res, acc);
}
"

end

end LeanQbe.T.Examples.Flint.Src.CaPoly
