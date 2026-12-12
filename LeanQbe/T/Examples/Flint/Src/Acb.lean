/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.Mag
public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT / Arb `acb` Rigorous Complex Ball Arithmetic in Extended C0 (`Flint/Src/Acb.lean`)

High-fidelity port of upstream FLINT 3 / Arb `src/acb/` over `Flint/Src/Arb`:
* Core & predicates: `acb_is_finite`, `acb_zero`, `acb_one`, `acb_onei`, `acb_indeterminate`,
  `acb_set`, `acb_set_arb`, `acb_set_si`, `acb_set_fmpq`, `acb_set_round`, `acb_neg`, `acb_conj`,
  `acb_contains_zero`, `acb_is_zero`, `acb_overlaps`, `acb_is_real`
* Complex ball arithmetic: `acb_add`, `acb_sub`, `acb_mul`, `acb_mul_arb`, `acb_div`, `acb_inv`,
  `acb_pow_ui`, `acb_abs`, `acb_arg`
* Principal elementary transcendentals: `acb_sqrt`, `acb_exp`, `acb_log`, `acb_sin`, `acb_cos`,
  `acb_atan`, `acb_atanh`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack locals/arrays, `<= 5` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Acb

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintAcb "
#include \"flint_arb_types.h\"

extern void mag_set(mag_t *res, const mag_t *x);
extern void mag_add(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_sqrt(mag_t *z, const mag_t *x);

extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern void arf_zero(arf_t *x);
extern i64 arf_sgn(BiPool *pool, const arf_t *x);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);

extern ulong arb_is_finite(const arb_t *x);
extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern void arb_indeterminate(arb_t *x);
extern void arb_set(arb_t *res, const arb_t *x);
extern u64 arb_set_si(BiPool *pool, arb_t *res, slong v);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64 arb_set_round(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_neg(BiPool *pool, arb_t *res, const arb_t *x);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_is_zero(const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sqr(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_inv(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_hypot(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_atan(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_exp(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_log(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sin_cos(ArbCtx *ctx, arb_t *s_out, arb_t *c_out, const arb_t *x, ulong prec);
extern u64 arb_atanh(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);

/* Upstream src/acb.h acb_is_finite. */
ulong acb_is_finite(const acb_t *z) {
  return (arb_is_finite(&z->real) != 0ULL && arb_is_finite(&z->imag) != 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/acb.h acb_zero. */
void acb_zero(acb_t *z) {
  arb_zero(&z->real);
  arb_zero(&z->imag);
}

/* Upstream src/acb.h acb_one. */
void acb_one(acb_t *z) {
  arb_one(&z->real);
  arb_zero(&z->imag);
}

/* Upstream src/acb.h acb_onei: exact imaginary unit i = 0 + 1*i. */
void acb_onei(acb_t *z) {
  arb_zero(&z->real);
  arb_one(&z->imag);
}

/* Upstream src/acb.h acb_indeterminate. */
void acb_indeterminate(acb_t *z) {
  arb_indeterminate(&z->real);
  arb_indeterminate(&z->imag);
}

/* Upstream src/acb.h acb_set. */
void acb_set(acb_t *res, const acb_t *z) {
  arb_set(&res->real, &z->real);
  arb_set(&res->imag, &z->imag);
}

/* Upstream src/acb.h acb_set_arb: embed real ball x as x + 0*i. */
void acb_set_arb(acb_t *res, const arb_t *x) {
  arb_set(&res->real, x);
  arb_zero(&res->imag);
}

/* Upstream src/acb.h acb_set_si. */
u64 acb_set_si(BiPool *pool, acb_t *res, slong v) {
  if (arb_set_si(pool, &res->real, v) == 0ULL) {
    return 0ULL;
  }
  arb_zero(&res->imag);
  return 1ULL;
}

/* Upstream src/acb.h acb_set_fmpq. */
u64 acb_set_fmpq(ArbCtx *ctx, acb_t *res, const BigRat *q, ulong prec) {
  if (arb_set_fmpq(ctx, &res->real, q, prec) == 0ULL) {
    return 0ULL;
  }
  arb_zero(&res->imag);
  return 1ULL;
}

/* Upstream src/acb.h acb_set_round. */
u64 acb_set_round(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (arb_set_round(ctx, &res->real, &z->real, prec) == 0ULL ||
      arb_set_round(ctx, &res->imag, &z->imag, prec) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* Upstream src/acb.h acb_neg. */
u64 acb_neg(BiPool *pool, acb_t *res, const acb_t *z) {
  if (arb_neg(pool, &res->real, &z->real) == 0ULL ||
      arb_neg(pool, &res->imag, &z->imag) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* Upstream src/acb.h acb_conj: complex conjugate a - b*i. */
u64 acb_conj(BiPool *pool, acb_t *res, const acb_t *z) {
  arb_set(&res->real, &z->real);
  return arb_neg(pool, &res->imag, &z->imag);
}

/* Upstream src/acb.h acb_contains_zero. */
ulong acb_contains_zero(BiPool *pool, const acb_t *z) {
  return (arb_contains_zero(pool, &z->real) != 0ULL &&
          arb_contains_zero(pool, &z->imag) != 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/acb.h acb_is_zero. */
ulong acb_is_zero(const acb_t *z) {
  return (arb_is_zero(&z->real) != 0ULL && arb_is_zero(&z->imag) != 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/acb.h acb_overlaps. */
ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y) {
  return (arb_overlaps(ctx, &x->real, &y->real) != 0ULL &&
          arb_overlaps(ctx, &x->imag, &y->imag) != 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/acb.h acb_is_real: 1 iff imag is exact zero [0 +/- 0]. */
ulong acb_is_real(const acb_t *z) {
  return arb_is_zero(&z->imag);
}

/* Upstream src/acb.h acb_add (aliasing-safe). */
u64 acb_add(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec) {
  if (arb_add(ctx, &res->real, &x->real, &y->real, prec) == 0ULL ||
      arb_add(ctx, &res->imag, &x->imag, &y->imag, prec) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* Upstream src/acb.h acb_sub (aliasing-safe). */
u64 acb_sub(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec) {
  if (arb_sub(ctx, &res->real, &x->real, &y->real, prec) == 0ULL ||
      arb_sub(ctx, &res->imag, &x->imag, &y->imag, prec) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* Upstream src/acb/mul.c: rigorous (a + bi)(c + di) = (ac - bd) + (ad + bc)i (aliasing-safe). */
u64 acb_mul(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec) {
  if (acb_is_finite(x) == 0ULL || acb_is_finite(y) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *t1 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *t2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *rr = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ri = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)t1 == 0ULL || (u64)t2 == 0ULL || (u64)rr == 0ULL || (u64)ri == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 8ULL;
  if (arb_mul(ctx, t1, &x->real, &y->real, wp) == 0ULL ||
      arb_mul(ctx, t2, &x->imag, &y->imag, wp) == 0ULL ||
      arb_sub(ctx, rr, t1, t2, prec) == 0ULL ||
      arb_mul(ctx, t1, &x->real, &y->imag, wp) == 0ULL ||
      arb_mul(ctx, t2, &x->imag, &y->real, wp) == 0ULL ||
      arb_add(ctx, ri, t1, t2, prec) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_set(&res->real, rr);
  arb_set(&res->imag, ri);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/acb.h acb_mul_arb (aliasing-safe even if c aliases &res->real or &res->imag). */
u64 acb_mul_arb(ArbCtx *ctx, acb_t *res, const acb_t *x, const arb_t *c, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *cc = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)cc == 0ULL) {
    return 0ULL;
  }
  arb_set(cc, c);
  u64 ok = 1ULL;
  if (arb_mul(ctx, &res->real, &x->real, cc, prec) == 0ULL ||
      arb_mul(ctx, &res->imag, &x->imag, cc, prec) == 0ULL) {
    ok = 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/acb/inv.c: 1 / (a + bi) = (a - bi) / (a^2 + b^2) (aliasing-safe). */
u64 acb_inv(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL || acb_contains_zero(ctx->pool, z) != 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(z) != 0ULL) {
    if (arb_inv(ctx, &res->real, &z->real, prec) == 0ULL) {
      return 0ULL;
    }
    arb_zero(&res->imag);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *a2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *b2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *den = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *nb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *rr = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ri = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)a2 == 0ULL || (u64)b2 == 0ULL || (u64)den == 0ULL ||
      (u64)nb == 0ULL || (u64)rr == 0ULL || (u64)ri == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 12ULL;
  if (arb_sqr(ctx, a2, &z->real, wp) == 0ULL ||
      arb_sqr(ctx, b2, &z->imag, wp) == 0ULL ||
      arb_add(ctx, den, a2, b2, wp) == 0ULL ||
      arb_neg(ctx->pool, nb, &z->imag) == 0ULL ||
      arb_div(ctx, rr, &z->real, den, prec) == 0ULL ||
      arb_div(ctx, ri, nb, den, prec) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_set(&res->real, rr);
  arb_set(&res->imag, ri);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/acb/div.c: (a + bi)/(c + di) = ((ac + bd) + (bc - ad)i) / (c^2 + d^2). */
u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec) {
  if (acb_is_finite(x) == 0ULL || acb_is_finite(y) == 0ULL ||
      acb_contains_zero(ctx->pool, y) != 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(y) != 0ULL) {
    u8 *s0 = ctx->scratch;
    u64 c0 = ctx->scratch_cap;
    arb_t *yr = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
    if ((u64)yr == 0ULL) {
      return 0ULL;
    }
    arb_set(yr, &y->real);
    u64 ok = 1ULL;
    if (arb_div(ctx, &res->real, &x->real, yr, prec) == 0ULL ||
        arb_div(ctx, &res->imag, &x->imag, yr, prec) == 0ULL) {
      ok = 0ULL;
    }
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return ok;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *c2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *d2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *den = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *t1 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *t2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *nr = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ni = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)c2 == 0ULL || (u64)d2 == 0ULL || (u64)den == 0ULL ||
      (u64)t1 == 0ULL || (u64)t2 == 0ULL || (u64)nr == 0ULL || (u64)ni == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 12ULL;
  if (arb_sqr(ctx, c2, &y->real, wp) == 0ULL ||
      arb_sqr(ctx, d2, &y->imag, wp) == 0ULL ||
      arb_add(ctx, den, c2, d2, wp) == 0ULL ||
      arb_mul(ctx, t1, &x->real, &y->real, wp) == 0ULL ||
      arb_mul(ctx, t2, &x->imag, &y->imag, wp) == 0ULL ||
      arb_add(ctx, nr, t1, t2, wp) == 0ULL ||
      arb_mul(ctx, t1, &x->imag, &y->real, wp) == 0ULL ||
      arb_mul(ctx, t2, &x->real, &y->imag, wp) == 0ULL ||
      arb_sub(ctx, ni, t1, t2, wp) == 0ULL ||
      arb_div(ctx, &res->real, nr, den, prec) == 0ULL ||
      arb_div(ctx, &res->imag, ni, den, prec) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/acb/pow_ui.c: binary exponentiation res = z^e (aliasing-safe). */
u64 acb_pow_ui(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong e, ulong prec) {
  if (e == 0ULL) {
    acb_one(res);
    return 1ULL;
  }
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *acc = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *base = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  if ((u64)acc == 0ULL || (u64)base == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 12ULL;
  acb_one(acc);
  acb_set(base, z);
  ulong cur = e;
  while (cur != 0ULL) {
    if ((cur & 1ULL) != 0ULL) {
      if (acb_mul(ctx, acc, acc, base, wp) == 0ULL) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
    }
    cur = cur >> 1ULL;
    if (cur != 0ULL) {
      if (acb_mul(ctx, base, base, base, wp) == 0ULL) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
    }
  }
  u64 ok = acb_set_round(ctx, res, acc, prec);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/acb/abs.c: Euclidean modulus |z| = sqrt(a^2 + b^2). */
u64 acb_abs(ArbCtx *ctx, arb_t *res, const acb_t *z, ulong prec) {
  return arb_hypot(ctx, res, &z->real, &z->imag, prec);
}

/* Upstream src/acb/arg.c: quadrant-aware principal argument in (-pi, pi]. */
u64 acb_arg(ArbCtx *ctx, arb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_zero(z) != 0ULL) {
    arb_zero(res);
    return 1ULL;
  }
  BiPool *pool = ctx->pool;
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *t = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *at = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *pih = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  mag_t *pi_up = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  if ((u64)t == 0ULL || (u64)at == 0ULL || (u64)pih == 0ULL || (u64)pi_up == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 20ULL;
  if (arb_is_positive(pool, &z->real) != 0ULL) {
    if (arb_is_zero(&z->imag) != 0ULL) {
      arb_zero(res);
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
    u64 ok = 1ULL;
    if (arb_div(ctx, t, &z->imag, &z->real, wp) == 0ULL ||
        arb_atan(ctx, res, t, prec) == 0ULL) {
      ok = 0ULL;
    }
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return ok;
  }
  if (arb_is_positive(pool, &z->imag) != 0ULL) {
    u64 ok = 1ULL;
    if (arb_div(ctx, t, &z->real, &z->imag, wp) == 0ULL ||
        arb_atan(ctx, at, t, wp) == 0ULL ||
        arb_const_pi(ctx, pih, wp) == 0ULL) {
      ok = 0ULL;
    } else {
      arb_mul_2exp_si(pih, pih, -1);
      ok = arb_sub(ctx, res, pih, at, prec);
    }
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return ok;
  }
  if (arb_is_negative(pool, &z->imag) != 0ULL) {
    u64 ok = 1ULL;
    if (arb_div(ctx, t, &z->real, &z->imag, wp) == 0ULL ||
        arb_atan(ctx, at, t, wp) == 0ULL ||
        arb_const_pi(ctx, pih, wp) == 0ULL) {
      ok = 0ULL;
    } else {
      arb_mul_2exp_si(pih, pih, -1);
      if (arb_add(ctx, t, pih, at, prec) == 0ULL || arb_neg(pool, res, t) == 0ULL) {
        ok = 0ULL;
      }
    }
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return ok;
  }
  if (arb_is_negative(pool, &z->real) != 0ULL && arb_is_zero(&z->imag) != 0ULL) {
    u64 ok = arb_const_pi(ctx, res, prec);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return ok;
  }
  /* Ball contains 0 or straddles the negative real branch cut: enclose in [-pi, +pi]. */
  if (arb_const_pi(ctx, pih, 32ULL) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arf_get_mag(pool, pi_up, &pih->mid);
  mag_add(pi_up, pi_up, &pih->rad);
  arf_zero(&res->mid);
  mag_set(&res->rad, pi_up);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/acb/sqrt.c: cancellation-free principal square root sqrt(a + bi). */
u64 acb_sqrt(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  BiPool *pool = ctx->pool;
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *r = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *s = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *u = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *v = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *d = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  mag_t *rhi = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  if ((u64)r == 0ULL || (u64)s == 0ULL || (u64)u == 0ULL ||
      (u64)v == 0ULL || (u64)d == 0ULL || (u64)rhi == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* Exact real-axis fast paths (critical for sqrt(-1) == i, sqrt(2), sqrt(0)). */
  if (arb_is_zero(&z->imag) != 0ULL) {
    if (arb_is_zero(&z->real) != 0ULL) {
      acb_zero(res);
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
    if (arb_is_positive(pool, &z->real) != 0ULL) {
      u64 ok = arb_sqrt(ctx, &res->real, &z->real, prec);
      arb_zero(&res->imag);
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return ok;
    }
    if (arb_is_negative(pool, &z->real) != 0ULL) {
      u64 ok = 1ULL;
      if (arb_neg(pool, s, &z->real) == 0ULL || arb_sqrt(ctx, v, s, prec) == 0ULL) {
        ok = 0ULL;
      } else {
        arb_zero(&res->real);
        arb_set(&res->imag, v);
      }
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return ok;
    }
  }
  ulong wp = prec + 20ULL;
  if (acb_abs(ctx, r, z, wp) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  if (arf_sgn(pool, &z->real.mid) >= 0) {
    if (arb_add(ctx, s, r, &z->real, wp) == 0ULL) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    arb_mul_2exp_si(s, s, -1);
    if (arb_is_positive(pool, s) != 0ULL) {
      if (arb_sqrt(ctx, u, s, wp) == 0ULL) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
      arb_mul_2exp_si(d, u, 1);
      if (arb_div(ctx, v, &z->imag, d, wp) == 0ULL ||
          arb_set_round(ctx, &res->real, u, prec) == 0ULL ||
          arb_set_round(ctx, &res->imag, v, prec) == 0ULL) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
  } else if (arb_is_positive(pool, &z->imag) != 0ULL ||
             arb_is_negative(pool, &z->imag) != 0ULL) {
    if (arb_sub(ctx, s, r, &z->real, wp) == 0ULL) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    arb_mul_2exp_si(s, s, -1);
    if (arb_is_positive(pool, s) != 0ULL) {
      if (arb_sqrt(ctx, v, s, wp) == 0ULL) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
      if (arb_is_negative(pool, &z->imag) != 0ULL) {
        if (arb_neg(pool, v, v) == 0ULL) {
          ctx->scratch = s0;
          ctx->scratch_cap = c0;
          return 0ULL;
        }
      }
      arb_mul_2exp_si(d, v, 1);
      if (arb_div(ctx, u, &z->imag, d, wp) == 0ULL ||
          arb_set_round(ctx, &res->real, u, prec) == 0ULL ||
          arb_set_round(ctx, &res->imag, v, prec) == 0ULL) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
  }
  /* Fallback for balls straddling 0 or the negative real branch cut: |sqrt(z)| <= sqrt(|z|). */
  arf_get_mag(pool, rhi, &r->mid);
  mag_add(rhi, rhi, &r->rad);
  mag_sqrt(rhi, rhi);
  arf_zero(&res->real.mid);
  mag_set(&res->real.rad, rhi);
  arf_zero(&res->imag.mid);
  mag_set(&res->imag.rad, rhi);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/acb/exp.c: exp(a + bi) = exp(a) * (cos(b) + i*sin(b)) (aliasing-safe). */
u64 acb_exp(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(z) != 0ULL) {
    if (arb_exp(ctx, &res->real, &z->real, prec) == 0ULL) {
      return 0ULL;
    }
    arb_zero(&res->imag);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *ea = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *sb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *cb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)ea == 0ULL || (u64)sb == 0ULL || (u64)cb == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 12ULL;
  if (arb_exp(ctx, ea, &z->real, wp) == 0ULL ||
      arb_sin_cos(ctx, sb, cb, &z->imag, wp) == 0ULL ||
      arb_mul(ctx, &res->real, ea, cb, prec) == 0ULL ||
      arb_mul(ctx, &res->imag, ea, sb, prec) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/acb/log.c: log(a + bi) = (1/2)*log(a^2 + b^2) + i*arg(a + bi). */
u64 acb_log(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL || acb_contains_zero(ctx->pool, z) != 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(z) != 0ULL && arb_is_positive(ctx->pool, &z->real) != 0ULL) {
    if (arb_log(ctx, &res->real, &z->real, prec) == 0ULL) {
      return 0ULL;
    }
    arb_zero(&res->imag);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *a2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *b2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *m2 = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *re = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *im = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)a2 == 0ULL || (u64)b2 == 0ULL || (u64)m2 == 0ULL ||
      (u64)re == 0ULL || (u64)im == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 16ULL;
  if (arb_sqr(ctx, a2, &z->real, wp) == 0ULL ||
      arb_sqr(ctx, b2, &z->imag, wp) == 0ULL ||
      arb_add(ctx, m2, a2, b2, wp) == 0ULL ||
      arb_log(ctx, re, m2, wp) == 0ULL ||
      acb_arg(ctx, im, z, wp) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_mul_2exp_si(re, re, -1);
  u64 ok = 1ULL;
  if (arb_set_round(ctx, &res->real, re, prec) == 0ULL ||
      arb_set_round(ctx, &res->imag, im, prec) == 0ULL) {
    ok = 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/acb/sin.c: sin(a + bi) = sin(a)*cosh(b) + i*cos(a)*sinh(b). */
u64 acb_sin(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(z) != 0ULL) {
    if (arb_sin_cos(ctx, &res->real, (arb_t *)0ULL, &z->real, prec) == 0ULL) {
      return 0ULL;
    }
    arb_zero(&res->imag);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *sa = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ca = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *eb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *emb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ch = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *sh = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)sa == 0ULL || (u64)ca == 0ULL || (u64)eb == 0ULL ||
      (u64)emb == 0ULL || (u64)ch == 0ULL || (u64)sh == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 16ULL;
  if (arb_sin_cos(ctx, sa, ca, &z->real, wp) == 0ULL ||
      arb_exp(ctx, eb, &z->imag, wp) == 0ULL ||
      arb_inv(ctx, emb, eb, wp) == 0ULL ||
      arb_add(ctx, ch, eb, emb, wp) == 0ULL ||
      arb_sub(ctx, sh, eb, emb, wp) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_mul_2exp_si(ch, ch, -1);
  arb_mul_2exp_si(sh, sh, -1);
  u64 ok = 1ULL;
  if (arb_mul(ctx, &res->real, sa, ch, prec) == 0ULL ||
      arb_mul(ctx, &res->imag, ca, sh, prec) == 0ULL) {
    ok = 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/acb/cos.c: cos(a + bi) = cos(a)*cosh(b) - i*sin(a)*sinh(b). */
u64 acb_cos(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(z) != 0ULL) {
    if (arb_sin_cos(ctx, (arb_t *)0ULL, &res->real, &z->real, prec) == 0ULL) {
      return 0ULL;
    }
    arb_zero(&res->imag);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *sa = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ca = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *eb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *emb = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *ch = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *sh = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  arb_t *im = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)sa == 0ULL || (u64)ca == 0ULL || (u64)eb == 0ULL ||
      (u64)emb == 0ULL || (u64)ch == 0ULL || (u64)sh == 0ULL || (u64)im == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 16ULL;
  if (arb_sin_cos(ctx, sa, ca, &z->real, wp) == 0ULL ||
      arb_exp(ctx, eb, &z->imag, wp) == 0ULL ||
      arb_inv(ctx, emb, eb, wp) == 0ULL ||
      arb_add(ctx, ch, eb, emb, wp) == 0ULL ||
      arb_sub(ctx, sh, eb, emb, wp) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_mul_2exp_si(ch, ch, -1);
  arb_mul_2exp_si(sh, sh, -1);
  u64 ok = 1ULL;
  if (arb_mul(ctx, &res->real, ca, ch, prec) == 0ULL ||
      arb_mul(ctx, im, sa, sh, prec) == 0ULL ||
      arb_neg(ctx->pool, &res->imag, im) == 0ULL) {
    ok = 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/acb/atan.c: atan(z) = (1/(2i)) * log((1 + i*z) / (1 - i*z)). */
u64 acb_atan(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  if (acb_is_real(z) != 0ULL) {
    if (arb_atan(ctx, &res->real, &z->real, prec) == 0ULL) {
      return 0ULL;
    }
    arb_zero(&res->imag);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *iz = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *one = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *num = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *den = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *q = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *lq = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  if ((u64)iz == 0ULL || (u64)one == 0ULL || (u64)num == 0ULL ||
      (u64)den == 0ULL || (u64)q == 0ULL || (u64)lq == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong wp = prec + 20ULL;
  if (arb_neg(ctx->pool, &iz->real, &z->imag) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_set(&iz->imag, &z->real);
  acb_one(one);
  if (acb_add(ctx, num, one, iz, wp) == 0ULL ||
      acb_sub(ctx, den, one, iz, wp) == 0ULL ||
      acb_div(ctx, q, num, den, wp) == 0ULL ||
      acb_log(ctx, lq, q, wp) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* (u + vi) / (2i) = (v/2) + (-u/2)i. */
  arb_mul_2exp_si(&lq->real, &lq->real, -1);
  arb_mul_2exp_si(&lq->imag, &lq->imag, -1);
  u64 ok = 1ULL;
  if (arb_set_round(ctx, &res->real, &lq->imag, prec) == 0ULL ||
      arb_neg(ctx->pool, &lq->real, &lq->real) == 0ULL ||
      arb_set_round(ctx, &res->imag, &lq->real, prec) == 0ULL) {
    ok = 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/acb/atanh.c: atanh(z) = (1/2) * log((1 + z) / (1 - z)). */
u64 acb_atanh(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec) {
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *one = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *num = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *den = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *q = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  acb_t *lq = (acb_t *)arb_ctx_alloc(ctx, sizeof(acb_t));
  if ((u64)one == 0ULL || (u64)num == 0ULL || (u64)den == 0ULL ||
      (u64)q == 0ULL || (u64)lq == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  if (acb_is_real(z) != 0ULL) {
    if (arb_atanh(ctx, &lq->real, &z->real, prec) == 0ULL) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    if (arb_is_finite(&lq->real) != 0ULL) {
      arb_set(&res->real, &lq->real);
      arb_zero(&res->imag);
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
  }
  ulong wp = prec + 20ULL;
  acb_one(one);
  if (acb_add(ctx, num, one, z, wp) == 0ULL ||
      acb_sub(ctx, den, one, z, wp) == 0ULL ||
      acb_div(ctx, q, num, den, wp) == 0ULL ||
      acb_log(ctx, lq, q, wp) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arb_mul_2exp_si(&lq->real, &lq->real, -1);
  arb_mul_2exp_si(&lq->imag, &lq->imag, -1);
  u64 ok = acb_set_round(ctx, res, lq, prec);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}
"

/-- Closed self-contained `mag`+`arf`+`arb`+`acb`+`Std.BigNum` QBE module (`0` externs). -/
def flintAcbMod : Module :=
  ⟨bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.Acb
