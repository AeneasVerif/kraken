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
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT / Arb `arb` Rigorous Real Ball Arithmetic in Extended C0 (`Flint/Src/Arb.lean`)

High-fidelity port of upstream FLINT 3 / Arb `src/arb/` with certified midpoint + radius error
propagation for every arithmetic and elementary transcendental operation:
* Core & predicates: `arb_zero`, `arb_one`, `arb_indeterminate`, `arb_set`, `arb_set_si`,
  `arb_set_fmpz`, `arb_set_fmpq`, `arb_set_round`, `arb_neg`, `arb_abs`, `arb_add_error_mag`,
  `arb_contains_zero`, `arb_is_zero`, `arb_is_nonzero`, `arb_is_positive`, `arb_is_negative`,
  `arb_overlaps`, `arb_gt`, `arb_lt`, `arb_get_unique_fmpz`
* Ball arithmetic: `arb_add`, `arb_sub`, `arb_mul`, `arb_sqr`, `arb_mul_si`, `arb_mul_2exp_si`,
  `arb_div`, `arb_div_si`, `arb_inv`, `arb_sqrt`, `arb_pow_ui`, `arb_hypot`
* Rigorous constants & transcendentals: `arb_atan_small`, `arb_atan`, `arb_const_pi`,
  `arb_atanh_small`, `arb_const_log2`, `arb_exp`, `arb_log`, `arb_sin_cos`, `arb_atanh`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack locals/arrays, `<= 6` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Arb

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintArb "
#include \"flint_arb_types.h\"

extern u64 bi_from_i64(BiPool *pool, i64 x);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);

extern void mag_zero(mag_t *x);
extern void mag_one(mag_t *x);
extern void mag_inf(mag_t *x);
extern ulong mag_is_zero(const mag_t *x);
extern ulong mag_is_finite(const mag_t *x);
extern void mag_set(mag_t *res, const mag_t *x);
extern void mag_set_ui(mag_t *res, ulong x);
extern void mag_set_ui_lower(mag_t *res, ulong x);
extern void mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e);
extern void mag_add(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_sub_lower(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_mul(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_div(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_sqrt(mag_t *z, const mag_t *x);
extern void mag_pow_ui(mag_t *z, const mag_t *x, ulong e);
extern void mag_geom_series(mag_t *res, const mag_t *x, ulong n);

extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern u64 arf_bi_bitlen(BiPool *pool, u64 a);
extern flint_u64_u64 arf_bi_top64(BiPool *pool, u64 a);
extern u64 arf_bi_shl(BiPool *pool, u64 a, u64 shift);
extern flint_u64_u64 arf_bi_shr_rnd(BiPool *pool, u64 a, u64 shift, u64 rnd);
extern void arf_zero(arf_t *x);
extern void arf_one(arf_t *x);
extern void arf_nan(arf_t *x);
extern ulong arf_is_zero(const arf_t *x);
extern ulong arf_is_finite(const arf_t *x);
extern i64 arf_sgn(BiPool *pool, const arf_t *x);
extern void arf_set(arf_t *res, const arf_t *x);
extern u64 arf_neg(BiPool *pool, arf_t *res, const arf_t *x);
extern u64 arf_abs(BiPool *pool, arf_t *res, const arf_t *x);
extern u64 arf_set_si(BiPool *pool, arf_t *res, slong v);
extern u64 arf_set_fmpz(arf_t *res, u64 z);
extern u64 arf_set_round_fmpz_err(BiPool *pool, arf_t *res, mag_t *err,
                                  u64 z, slong e, ulong prec);
extern u64 arf_set_fmpq_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                            const BigRat *q, ulong prec);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);
extern void arf_get_mag_lower(BiPool *pool, mag_t *res, const arf_t *x);
extern i64 arf_cmp_abs_mag(BiPool *pool, const arf_t *x, const mag_t *m);
extern slong arf_get_si_floor(BiPool *pool, const arf_t *x);
extern u64 arf_add_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sub_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_mul_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_div_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sqrt_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                        const arf_t *x, ulong prec);

/* Upstream src/arb.h arb_is_finite. */
ulong arb_is_finite(const arb_t *x) {
  return (arf_is_finite(&x->mid) != 0ULL && mag_is_finite(&x->rad) != 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/arb.h arb_zero. */
void arb_zero(arb_t *x) {
  arf_zero(&x->mid);
  mag_zero(&x->rad);
}

/* Upstream src/arb.h arb_one. */
void arb_one(arb_t *x) {
  arf_one(&x->mid);
  mag_zero(&x->rad);
}

/* Upstream src/arb.h arb_indeterminate: [NaN +/- +inf]. */
void arb_indeterminate(arb_t *x) {
  arf_nan(&x->mid);
  mag_inf(&x->rad);
}

/* Upstream src/arb.h arb_set. */
void arb_set(arb_t *res, const arb_t *x) {
  arf_set(&res->mid, &x->mid);
  mag_set(&res->rad, &x->rad);
}

/* Upstream src/arb.h arb_set_si. */
u64 arb_set_si(BiPool *pool, arb_t *res, slong v) {
  if (arf_set_si(pool, &res->mid, v) == 0ULL) {
    return 0ULL;
  }
  mag_zero(&res->rad);
  return 1ULL;
}

/* Upstream src/arb.h arb_set_fmpz. */
u64 arb_set_fmpz(arb_t *res, u64 z) {
  if (arf_set_fmpz(&res->mid, z) == 0ULL) {
    return 0ULL;
  }
  mag_zero(&res->rad);
  return 1ULL;
}

/* Upstream src/arb/set_fmpq.c: rigorous ball enclosing BigRat q to prec bits. */
u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec) {
  if (q->den == BI_ZERO) {
    arb_indeterminate(res);
    return 1ULL;
  }
  return arf_set_fmpq_err(ctx, &res->mid, &res->rad, q, prec);
}

/* Upstream src/arb/set_round.c: round midpoint to prec bits and absorb error into radius. */
u64 arb_set_round(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *err = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  if ((u64)err == 0ULL) {
    return 0ULL;
  }
  ulong rman = x->rad.man;
  slong rexp = x->rad.exp;
  u64 ok = arf_set_round_fmpz_err(ctx->pool, &res->mid, err, x->mid.mant, x->mid.exp, prec);
  if (ok != 0ULL) {
    res->rad.man = rman;
    res->rad.exp = rexp;
    mag_add(&res->rad, &res->rad, err);
    if (arb_is_finite(res) == 0ULL) {
      arb_indeterminate(res);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb.h arb_neg. */
u64 arb_neg(BiPool *pool, arb_t *res, const arb_t *x) {
  if (arf_neg(pool, &res->mid, &x->mid) == 0ULL) {
    return 0ULL;
  }
  mag_set(&res->rad, &x->rad);
  return 1ULL;
}

/* Upstream src/arb/abs.c: rigorous enclosure [|mid| - rad, |mid| + rad] of |x|. */
u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (arf_abs(pool, &res->mid, &x->mid) == 0ULL) {
    return 0ULL;
  }
  mag_set(&res->rad, &x->rad);
  return 1ULL;
}

/* Upstream src/arb.h arb_add_error_mag. */
void arb_add_error_mag(arb_t *x, const mag_t *err) {
  mag_add(&x->rad, &x->rad, err);
}

/* Upstream src/arb.h arb_contains_zero: 1 if 0 in [mid - rad, mid + rad], 0 if provably != 0. */
ulong arb_contains_zero(BiPool *pool, const arb_t *x) {
  if (arb_is_finite(x) == 0ULL) {
    return 1ULL;
  }
  return (arf_cmp_abs_mag(pool, &x->mid, &x->rad) <= 0) ? 1ULL : 0ULL;
}

/* Upstream src/arb.h arb_is_zero: 1 iff exact zero [0 +/- 0]. */
ulong arb_is_zero(const arb_t *x) {
  return (arf_is_zero(&x->mid) != 0ULL && mag_is_zero(&x->rad) != 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/arb.h arb_is_nonzero: 1 iff provably 0 not in x. */
ulong arb_is_nonzero(BiPool *pool, const arb_t *x) {
  return (arb_contains_zero(pool, x) == 0ULL) ? 1ULL : 0ULL;
}

/* Upstream src/arb.h arb_is_positive: 1 iff every point in x is strictly > 0. */
ulong arb_is_positive(BiPool *pool, const arb_t *x) {
  if (arb_is_finite(x) == 0ULL || arf_sgn(pool, &x->mid) <= 0) {
    return 0ULL;
  }
  return (arf_cmp_abs_mag(pool, &x->mid, &x->rad) > 0) ? 1ULL : 0ULL;
}

/* Upstream src/arb.h arb_is_negative: 1 iff every point in x is strictly < 0. */
ulong arb_is_negative(BiPool *pool, const arb_t *x) {
  if (arb_is_finite(x) == 0ULL || arf_sgn(pool, &x->mid) >= 0) {
    return 0ULL;
  }
  return (arf_cmp_abs_mag(pool, &x->mid, &x->rad) > 0) ? 1ULL : 0ULL;
}

/* Upstream src/arb.h arb_mul_2exp_si: exact power-of-two scaling (aliasing-safe). */
void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return;
  }
  slong emax = (slong)ARF_EXP_BOUND;
  slong emin = (slong)(0ULL - ARF_EXP_BOUND);
  if (x->mid.mant == BI_ZERO) {
    arf_zero(&res->mid);
    mag_mul_2exp_si(&res->rad, &x->rad, e);
    if (mag_is_finite(&res->rad) == 0ULL) {
      arb_indeterminate(res);
    }
    return;
  }
  slong xe = x->mid.exp;
  if ((e > 0 && e > emax - xe) || (e < 0 && e < emin - xe)) {
    arb_indeterminate(res);
    return;
  }
  res->mid.mant = x->mid.mant;
  res->mid.exp = xe + e;
  res->mid.special = ARF_SPECIAL_FINITE;
  mag_mul_2exp_si(&res->rad, &x->rad, e);
  if (mag_is_finite(&res->rad) == 0ULL) {
    arb_indeterminate(res);
  }
}

/* Upstream src/arb/add.c: rigorous ball addition res = x + y (aliasing-safe). */
u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(mag_t));
  if ((u64)mw == 0ULL) {
    return 0ULL;
  }
  mag_add(mw + 1, &x->rad, &y->rad);
  u64 ok = arf_add_err(ctx, &res->mid, mw, &x->mid, &y->mid, prec);
  if (ok != 0ULL) {
    mag_add(&res->rad, mw + 1, mw);
    if (arb_is_finite(res) == 0ULL) {
      arb_indeterminate(res);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/sub.c: rigorous ball subtraction res = x - y (aliasing-safe). */
u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(mag_t));
  if ((u64)mw == 0ULL) {
    return 0ULL;
  }
  mag_add(mw + 1, &x->rad, &y->rad);
  u64 ok = arf_sub_err(ctx, &res->mid, mw, &x->mid, &y->mid, prec);
  if (ok != 0ULL) {
    mag_add(&res->rad, mw + 1, mw);
    if (arb_is_finite(res) == 0ULL) {
      arb_indeterminate(res);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Helper: adaptive comparison precision in [64, 2048] for ball predicates. */
ulong arb_cmp_prec(BiPool *pool, const arb_t *x, const arb_t *y) {
  u64 bx = arf_bi_bitlen(pool, x->mid.mant);
  u64 by = arf_bi_bitlen(pool, y->mid.mant);
  ulong p = (bx > by) ? bx : by;
  if (p < 64ULL) {
    return 64ULL;
  }
  return (p > 2048ULL) ? 2048ULL : p;
}

/* Upstream src/arb/overlaps.c: 1 if balls overlap (or indeterminate), 0 if provably disjoint. */
ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *diff = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)diff == 0ULL) {
    return 1ULL;
  }
  ulong ov = 1ULL;
  if (arb_sub(ctx, diff, x, y, arb_cmp_prec(ctx->pool, x, y)) != 0ULL) {
    ov = arb_contains_zero(ctx->pool, diff);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ov;
}

/* Upstream src/arb/gt.c: 1 iff every a in x and b in y satisfies a > b. */
ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    return 0ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *diff = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)diff == 0ULL) {
    return 0ULL;
  }
  ulong pos = 0ULL;
  if (arb_sub(ctx, diff, x, y, arb_cmp_prec(ctx->pool, x, y)) != 0ULL) {
    pos = arb_is_positive(ctx->pool, diff);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return pos;
}

/* Upstream src/arb/lt.c: 1 iff every a in x and b in y satisfies a < b. */
ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y) {
  return arb_gt(ctx, y, x);
}

/* Upstream src/arb/get_unique_fmpz.c: extract unique integer in x (1 on success, 0 else). */
ulong arb_get_unique_fmpz(ArbCtx *ctx, u64 *z_out, const arb_t *x) {
  *z_out = BI_ZERO;
  if (arb_is_finite(x) == 0ULL) {
    return 0ULL;
  }
  if (x->rad.man != 0ULL && x->rad.exp >= 0) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  if (x->mid.mant == BI_ZERO) {
    return 1ULL;
  }
  if (x->mid.exp >= 0) {
    u64 sh = (u64)x->mid.exp;
    if (sh > ARB_PREC_MAX) {
      return 0ULL;
    }
    u64 n = arf_bi_shl(pool, x->mid.mant, sh);
    if (n == BI_OOM) {
      return 0ULL;
    }
    *z_out = n;
    return 1ULL;
  }
  u64 sh = (u64)(0 - x->mid.exp);
  u64 bl = arf_bi_bitlen(pool, x->mid.mant);
  if (sh > bl + 1ULL) {
    return (arf_cmp_abs_mag(pool, &x->mid, &x->rad) <= 0) ? 1ULL : 0ULL;
  }
  u64 n = BI_ZERO;
  u64 inx = 0ULL;
  C0_TIE2(n, inx, arf_bi_shr_rnd(pool, x->mid.mant, sh, ARF_RND_NEAR));
  if (n == BI_OOM) {
    return 0ULL;
  }
  u64 n_sh = arf_bi_shl(pool, n, sh);
  if (n_sh == BI_OOM) {
    return 0ULL;
  }
  u64 dm = bi_sub(pool, x->mid.mant, n_sh);
  if (dm == BI_OOM) {
    return 0ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *diff = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  if ((u64)diff == 0ULL) {
    return 0ULL;
  }
  if (dm == BI_ZERO) {
    arf_zero(diff);
  } else {
    diff->mant = dm;
    diff->exp = x->mid.exp;
    diff->special = ARF_SPECIAL_FINITE;
  }
  i64 cmp = arf_cmp_abs_mag(pool, diff, &x->rad);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  if (cmp <= 0) {
    *z_out = n;
    return 1ULL;
  }
  return 0ULL;
}

/* Upstream src/arb/mul.c: rigorous ball multiplication res = x * y (aliasing-safe). */
u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (arb_is_zero(x) != 0ULL || arb_is_zero(y) != 0ULL) {
    arb_zero(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 6ULL * sizeof(mag_t));
  if ((u64)mw == 0ULL) {
    return 0ULL;
  }
  /* mw: [0]=ax [1]=ay [2]=t1 [3]=t2 [4]=t3 [5]=err */
  arf_get_mag(ctx->pool, mw, &x->mid);
  arf_get_mag(ctx->pool, mw + 1, &y->mid);
  mag_mul(mw + 2, mw, &y->rad);
  mag_mul(mw + 3, mw + 1, &x->rad);
  mag_mul(mw + 4, &x->rad, &y->rad);
  mag_add(mw + 2, mw + 2, mw + 3);
  mag_add(mw + 2, mw + 2, mw + 4);
  u64 ok = arf_mul_err(ctx, &res->mid, mw + 5, &x->mid, &y->mid, prec);
  if (ok != 0ULL) {
    mag_add(&res->rad, mw + 2, mw + 5);
    if (arb_is_finite(res) == 0ULL) {
      arb_indeterminate(res);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Non-negative rigorous squaring res = x^2 (guarantees mid >= rad >= 0 when finite). */
u64 arb_sqr(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (arb_is_zero(x) != 0ULL) {
    arb_zero(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(mag_t));
  if ((u64)mw == 0ULL) {
    return 0ULL;
  }
  mag_t *b = mw;
  mag_t *b2 = mw + 1;
  arf_get_mag(ctx->pool, b, &x->mid);
  mag_add(b, b, &x->rad);
  u64 ok = 1ULL;
  if (arb_contains_zero(ctx->pool, x) == 0ULL) {
    ok = arb_mul(ctx, res, x, x, prec);
    if (ok != 0ULL && arb_is_finite(res) != 0ULL &&
        arf_sgn(ctx->pool, &res->mid) >= 0 &&
        arf_cmp_abs_mag(ctx->pool, &res->mid, &res->rad) >= 0) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
  }
  if (ok != 0ULL) {
    mag_mul(b2, b, b);
    mag_mul_2exp_si(b2, b2, -1);
    if (mag_is_finite(b2) == 0ULL) {
      arb_indeterminate(res);
    } else if (b2->man == 0ULL) {
      arb_zero(res);
    } else {
      slong emin_safe = (slong)(0ULL - ARF_EXP_BOUND) + 32;
      if (b2->exp < emin_safe) {
        b2->man = MAG_LIMB_MIN;
        b2->exp = emin_safe;
      }
      u64 mh = bi_from_i64(ctx->pool, (i64)b2->man);
      if (mh == BI_OOM) {
        ok = 0ULL;
      } else {
        res->mid.mant = mh;
        res->mid.exp = b2->exp - 30;
        res->mid.special = ARF_SPECIAL_FINITE;
        mag_set(&res->rad, b2);
      }
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/mul.c arb_mul_si: rigorous scalar multiplication res = x * c. */
u64 arb_mul_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *tc = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)tc == 0ULL) {
    return 0ULL;
  }
  u64 ok = arb_set_si(ctx->pool, tc, c);
  if (ok != 0ULL) {
    ok = arb_mul(ctx, res, x, tc, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/div.c: rigorous ball division res = x / y (aliasing-safe). */
u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL ||
      arb_contains_zero(ctx->pool, y) != 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (arb_is_zero(x) != 0ULL) {
    arb_zero(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 6ULL * sizeof(mag_t));
  if ((u64)mw == 0ULL) {
    return 0ULL;
  }
  /* mw: [0]=ay_lo [1]=den_lo [2]=ax_hi [3]=t1 [4]=t2 [5]=err */
  arf_get_mag_lower(ctx->pool, mw, &y->mid);
  mag_sub_lower(mw + 1, mw, &y->rad);
  u64 ok = 1ULL;
  if (mag_is_zero(mw + 1) != 0ULL) {
    arb_indeterminate(res);
  } else {
    arf_get_mag(ctx->pool, mw + 2, &x->mid);
    mag_div(mw + 3, &x->rad, mw + 1);
    mag_div(mw + 4, mw + 2, mw);
    mag_mul(mw + 4, mw + 4, &y->rad);
    mag_div(mw + 4, mw + 4, mw + 1);
    mag_add(mw + 3, mw + 3, mw + 4);
    ok = arf_div_err(ctx, &res->mid, mw + 5, &x->mid, &y->mid, prec);
    if (ok != 0ULL) {
      mag_add(&res->rad, mw + 3, mw + 5);
      if (arb_is_finite(res) == 0ULL) {
        arb_indeterminate(res);
      }
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/div.c arb_div_si: rigorous scalar division res = x / c. */
u64 arb_div_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec) {
  if (c == 0) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *tc = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)tc == 0ULL) {
    return 0ULL;
  }
  u64 ok = arb_set_si(ctx->pool, tc, c);
  if (ok != 0ULL) {
    ok = arb_div(ctx, res, x, tc, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb.h arb_inv: rigorous reciprocal res = 1 / x. */
u64 arb_inv(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *one = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  if ((u64)one == 0ULL) {
    return 0ULL;
  }
  arb_one(one);
  u64 ok = arb_div(ctx, res, one, x, prec);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/sqrt.c: rigorous square root res = sqrt(x) (aliasing-safe). */
u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (arb_is_zero(x) != 0ULL) {
    arb_zero(res);
    return 1ULL;
  }
  BiPool *pool = ctx->pool;
  if (arf_sgn(pool, &x->mid) <= 0 || arf_cmp_abs_mag(pool, &x->mid, &x->rad) < 0) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 5ULL * sizeof(mag_t));
  if ((u64)mw == 0ULL) {
    return 0ULL;
  }
  /* mw: [0]=err [1]=z_lo [2]=r_prop [3]=xrad [4]=xhi */
  mag_set(mw + 3, &x->rad);
  arf_get_mag(pool, mw + 4, &x->mid);
  mag_add(mw + 4, mw + 4, mw + 3);
  u64 ok = arf_sqrt_err(ctx, &res->mid, mw, &x->mid, prec);
  if (ok != 0ULL) {
    arf_get_mag_lower(pool, mw + 1, &res->mid);
    mag_sub_lower(mw + 1, mw + 1, mw);
    if (mag_is_zero(mw + 3) != 0ULL) {
      mag_zero(mw + 2);
    } else if (mag_is_zero(mw + 1) == 0ULL) {
      mag_div(mw + 2, mw + 3, mw + 1);
    } else {
      mag_sqrt(mw + 2, mw + 4);
    }
    mag_add(&res->rad, mw + 2, mw);
    if (arb_is_finite(res) == 0ULL) {
      arb_indeterminate(res);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/pow_ui.c: rigorous binary exponentiation res = x^e (aliasing-safe). */
u64 arb_pow_ui(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong e, ulong prec) {
  if (e == 0ULL) {
    arb_one(res);
    return 1ULL;
  }
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(arb_t));
  if ((u64)w == 0ULL) {
    return 0ULL;
  }
  arb_t *acc = w;
  arb_t *base = w + 1;
  ulong wp = prec + 12ULL;
  arb_one(acc);
  arb_set(base, x);
  ulong cur = e;
  u64 ok = 1ULL;
  while (cur != 0ULL && ok != 0ULL) {
    if ((cur & 1ULL) != 0ULL) {
      ok = arb_mul(ctx, acc, acc, base, wp);
    }
    cur = cur >> 1ULL;
    if (cur != 0ULL && ok != 0ULL) {
      ok = arb_mul(ctx, base, base, base, wp);
    }
  }
  if (ok != 0ULL) {
    ok = arb_set_round(ctx, res, acc, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/hypot.c: rigorous Euclidean norm res = sqrt(x^2 + y^2). */
u64 arb_hypot(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(arb_t));
  if ((u64)w == 0ULL) {
    return 0ULL;
  }
  ulong wp = prec + 12ULL;
  u64 ok = 1ULL;
  if (arb_sqr(ctx, w, x, wp) == 0ULL ||
      arb_sqr(ctx, w + 1, y, wp) == 0ULL ||
      arb_add(ctx, w + 2, w, w + 1, wp) == 0ULL ||
      arb_sqrt(ctx, res, w + 2, prec) == 0ULL) {
    ok = 0ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Alternating Taylor series for atan(x) when |x->mid| <= 1/2 + exact Leibniz remainder. */
u64 arb_atan_small(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 4ULL * sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 5ULL * sizeof(arb_t));
  if ((u64)mw == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* mw: [0]=am [1]=xrad [2]=tb [3]=den; w: [0]=xm [1]=x2 [2]=pwr [3]=term [4]=sum */
  arb_t *pwr = w + 2;
  arb_t *sum = w + 4;
  arf_get_mag(ctx->pool, mw, &x->mid);
  if (mw->man != 0ULL && (mw->exp > 0 || (mw->exp == 0 && mw->man > MAG_LIMB_MIN))) {
    arb_indeterminate(res);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  mag_set(mw + 1, &x->rad);
  if (arf_is_zero(&x->mid) != 0ULL) {
    arf_zero(&res->mid);
    mag_set(&res->rad, mw + 1);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  ulong wp = prec + 20ULL;
  arf_set(&w->mid, &x->mid);
  mag_zero(&w->rad);
  u64 ok = arb_mul(ctx, w + 1, w, w, wp);
  arb_set(sum, w);
  arb_set(pwr, w);
  slong stop_exp = 0 - (slong)(prec + 12ULL);
  ulong max_k = 2ULL * prec + 32ULL;
  ulong k = 1ULL;
  while (ok != 0ULL) {
    ok = arb_mul(ctx, pwr, pwr, w + 1, wp);
    if (ok == 0ULL) {
      break;
    }
    arf_get_mag(ctx->pool, mw + 2, &pwr->mid);
    mag_add(mw + 2, mw + 2, &pwr->rad);
    ulong d = 2ULL * k + 1ULL;
    if ((mw + 2)->man == 0ULL || (mw + 2)->exp <= stop_exp || k >= max_k) {
      mag_set_ui_lower(mw + 3, d);
      mag_div(mw + 2, mw + 2, mw + 3);
      mag_add(&sum->rad, &sum->rad, mw + 2);
      break;
    }
    ok = arb_div_si(ctx, w + 3, pwr, (slong)d, wp);
    if (ok != 0ULL) {
      ok = ((k & 1ULL) != 0ULL) ? arb_sub(ctx, sum, sum, w + 3, wp)
                                : arb_add(ctx, sum, sum, w + 3, wp);
    }
    k = k + 1ULL;
  }
  if (ok != 0ULL) {
    /* |atan'(t)| = 1 / (1 + t^2) <= 1 everywhere on R. */
    mag_add(&sum->rad, &sum->rad, mw + 1);
    ok = arb_set_round(ctx, res, sum, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/atan.c: half-angle reduction t -> t/(1+sqrt(1+t^2)) + arb_atan_small. */
u64 arb_atan(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 4ULL * sizeof(arb_t));
  if ((u64)mw == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* mw: [0]=xrad [1]=am; w: [0]=t [1]=t2 [2]=one [3]=s */
  mag_set(mw, &x->rad);
  if (arf_is_zero(&x->mid) != 0ULL) {
    arf_zero(&res->mid);
    mag_set(&res->rad, mw);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  ulong wp = prec + 24ULL;
  arf_set(&w->mid, &x->mid);
  mag_zero(&w->rad);
  arb_one(w + 2);
  ulong halvings = 0ULL;
  u64 ok = 1ULL;
  while (halvings < 8ULL && ok != 0ULL) {
    arf_get_mag(ctx->pool, mw + 1, &w->mid);
    mag_add(mw + 1, mw + 1, &w->rad);
    if ((mw + 1)->man == 0ULL || (mw + 1)->exp < -1 ||
        ((mw + 1)->exp == -1 && (mw + 1)->man <= MAG_LIMB_MIN)) {
      break;
    }
    if (arb_sqr(ctx, w + 1, w, wp) == 0ULL ||
        arb_add(ctx, w + 3, w + 2, w + 1, wp) == 0ULL ||
        arb_sqrt(ctx, w + 3, w + 3, wp) == 0ULL ||
        arb_add(ctx, w + 3, w + 2, w + 3, wp) == 0ULL ||
        arb_div(ctx, w, w, w + 3, wp) == 0ULL) {
      ok = 0ULL;
    }
    halvings = halvings + 1ULL;
  }
  if (ok != 0ULL) {
    ok = arb_atan_small(ctx, w + 3, w, wp);
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(w + 3, w + 3, (slong)halvings);
    mag_add(&(w + 3)->rad, &(w + 3)->rad, mw);
    ok = arb_set_round(ctx, res, w + 3, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/const_pi.c: Machin formula pi = 16*atan(1/5) - 4*atan(1/239). */
u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(arb_t));
  if ((u64)w == 0ULL) {
    return 0ULL;
  }
  /* w: [0]=a [1]=t1 [2]=t2 */
  ulong wp = prec + 24ULL;
  u64 ok = 1ULL;
  arb_one(w);
  if (arb_div_si(ctx, w, w, 5, wp) == 0ULL || arb_atan_small(ctx, w + 1, w, wp) == 0ULL) {
    ok = 0ULL;
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(w + 1, w + 1, 4);
    arb_one(w);
    if (arb_div_si(ctx, w, w, 239, wp) == 0ULL || arb_atan_small(ctx, w + 2, w, wp) == 0ULL) {
      ok = 0ULL;
    }
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(w + 2, w + 2, 2);
    ok = arb_sub(ctx, res, w + 1, w + 2, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Rigorous Taylor series for atanh(x) when |x->mid| <= 1/2 and |x| < 1 + geom_series bound. */
u64 arb_atanh_small(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 8ULL * sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 5ULL * sizeof(arb_t));
  if ((u64)mw == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* mw: [0]=am [1]=bhi [2]=b2 [3]=rprop [4]=m2 [5]=tb [6]=gs [7]=den; w: [0]=xm..[4]=sum */
  arb_t *pwr = w + 2;
  arb_t *sum = w + 4;
  arf_get_mag(ctx->pool, mw, &x->mid);
  if (mw->man != 0ULL && (mw->exp > 0 || (mw->exp == 0 && mw->man > MAG_LIMB_MIN))) {
    arb_indeterminate(res);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  mag_add(mw + 1, mw, &x->rad);
  mag_mul(mw + 2, mw + 1, mw + 1);
  if (((mw + 1)->man != 0ULL && (mw + 1)->exp >= 1) ||
      ((mw + 2)->man != 0ULL && (mw + 2)->exp >= 1)) {
    arb_indeterminate(res);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  /* |atanh'(t)| = 1/(1 - t^2) <= 1/(1 - b2) = mag_geom_series(b2, 0). */
  mag_geom_series(mw + 6, mw + 2, 0ULL);
  mag_mul(mw + 3, &x->rad, mw + 6);
  if (arf_is_zero(&x->mid) != 0ULL) {
    arf_zero(&res->mid);
    mag_set(&res->rad, mw + 3);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  ulong wp = prec + 20ULL;
  arf_set(&w->mid, &x->mid);
  mag_zero(&w->rad);
  u64 ok = arb_mul(ctx, w + 1, w, w, wp);
  mag_mul(mw + 4, mw, mw);
  arb_set(sum, w);
  arb_set(pwr, w);
  slong stop_exp = 0 - (slong)(prec + 12ULL);
  ulong max_k = 2ULL * prec + 32ULL;
  ulong k = 1ULL;
  while (ok != 0ULL) {
    ok = arb_mul(ctx, pwr, pwr, w + 1, wp);
    if (ok == 0ULL) {
      break;
    }
    arf_get_mag(ctx->pool, mw + 5, &pwr->mid);
    mag_add(mw + 5, mw + 5, &pwr->rad);
    ulong d = 2ULL * k + 1ULL;
    if ((mw + 5)->man == 0ULL || (mw + 5)->exp <= stop_exp || k >= max_k) {
      mag_geom_series(mw + 6, mw + 4, k);
      mag_mul(mw + 6, mw, mw + 6);
      mag_set_ui_lower(mw + 7, d);
      mag_div(mw + 6, mw + 6, mw + 7);
      mag_add(&sum->rad, &sum->rad, mw + 6);
      break;
    }
    if (arb_div_si(ctx, w + 3, pwr, (slong)d, wp) == 0ULL ||
        arb_add(ctx, sum, sum, w + 3, wp) == 0ULL) {
      ok = 0ULL;
    }
    k = k + 1ULL;
  }
  if (ok != 0ULL) {
    mag_add(&sum->rad, &sum->rad, mw + 3);
    ok = arb_set_round(ctx, res, sum, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/const_log2.c: ln(2) = 18*atanh(1/26) - 2*atanh(1/4801) + 8*atanh(1/8749). */
u64 arb_const_log2(ArbCtx *ctx, arb_t *res, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 4ULL * sizeof(arb_t));
  if ((u64)w == 0ULL) {
    return 0ULL;
  }
  arb_t *a = w;
  arb_t *t1 = w + 1;
  arb_t *t2 = w + 2;
  arb_t *t3 = w + 3;
  ulong wp = prec + 24ULL;
  u64 ok = 1ULL;
  arb_one(a);
  if (arb_div_si(ctx, a, a, 26, wp) == 0ULL ||
      arb_atanh_small(ctx, t1, a, wp) == 0ULL ||
      arb_mul_si(ctx, t1, t1, 18, wp) == 0ULL) {
    ok = 0ULL;
  }
  if (ok != 0ULL) {
    arb_one(a);
    if (arb_div_si(ctx, a, a, 4801, wp) == 0ULL ||
        arb_atanh_small(ctx, t2, a, wp) == 0ULL) {
      ok = 0ULL;
    }
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(t2, t2, 1);
    arb_one(a);
    if (arb_div_si(ctx, a, a, 8749, wp) == 0ULL ||
        arb_atanh_small(ctx, t3, a, wp) == 0ULL) {
      ok = 0ULL;
    }
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(t3, t3, 3);
    if (arb_sub(ctx, t1, t1, t2, wp) == 0ULL ||
        arb_add(ctx, res, t1, t3, prec) == 0ULL) {
      ok = 0ULL;
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Rigorous upper bound res >= exp(r) - 1 for finite mag_t r (geom_series or 3^ceil(r)). */
void arb_mag_expm1_upper(mag_t *res, const mag_t *r) {
  if (r->man == 0ULL) {
    mag_zero(res);
    return;
  }
  if (r->man == MAG_INF_MAN) {
    mag_inf(res);
    return;
  }
  if (r->exp <= 0) {
    mag_geom_series(res, r, 1ULL);
    return;
  }
  if (r->exp > 30) {
    mag_inf(res);
    return;
  }
  ulong sh = MAG_BITS - (ulong)r->exp;
  ulong c = (r->man >> sh) + 1ULL;
  mag_set_ui(res, 3ULL);
  mag_pow_ui(res, res, c);
}

/* Upstream src/arb/exp.c: argument reduction x = k*ln(2) + r, halving, Taylor + radius bound. */
u64 arb_exp(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  if (arb_is_zero(x) != 0ULL) {
    arb_one(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 5ULL * sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 8ULL * sizeof(arb_t));
  if ((u64)mw == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* mw: [0]=am [1]=xrad [2]=tb [3]=em_hi [4]=expm1; w: [0]=xm..[7]=sum */
  mag_t *am = mw;
  mag_t *xrad = mw + 1;
  mag_t *tb = mw + 2;
  arb_t *r = w + 4;
  arb_t *term = w + 6;
  arb_t *sum = w + 7;
  mag_set(xrad, &x->rad);
  arf_get_mag(ctx->pool, am, &x->mid);
  if (am->man != 0ULL && am->exp > 54) {
    arb_indeterminate(res);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  ulong wp = prec + 32ULL;
  arf_set(&w->mid, &x->mid);
  mag_zero(&w->rad);
  slong k = 0;
  u64 ok = 1ULL;
  if (am->man != 0ULL && am->exp > -2) {
    ulong ibits = (am->exp > 0) ? (ulong)am->exp : 0ULL;
    ulong lprec = wp + ibits + 20ULL;
    if (lprec > ARB_PREC_MAX) {
      lprec = ARB_PREC_MAX;
    }
    arb_one(w + 3);
    arb_mul_2exp_si(w + 3, w + 3, -1);
    if (arb_const_log2(ctx, w + 1, lprec) == 0ULL ||
        arb_div(ctx, w + 2, w, w + 1, ibits + 64ULL) == 0ULL ||
        arb_add(ctx, w + 2, w + 2, w + 3, ibits + 64ULL) == 0ULL) {
      ok = 0ULL;
    }
    if (ok != 0ULL) {
      k = arf_get_si_floor(ctx->pool, &(w + 2)->mid);
      if (arb_mul_si(ctx, w + 2, w + 1, k, lprec) == 0ULL ||
          arb_sub(ctx, r, w, w + 2, wp) == 0ULL) {
        ok = 0ULL;
      }
    }
  } else {
    arb_set(r, w);
  }
  ulong s_halves = 0ULL;
  if (ok != 0ULL) {
    arf_get_mag(ctx->pool, am, &r->mid);
    while (am->man != 0ULL && am->exp > -4 && s_halves < 16ULL) {
      arb_mul_2exp_si(r, r, -1);
      arf_get_mag(ctx->pool, am, &r->mid);
      s_halves = s_halves + 1ULL;
    }
    if (am->man != 0ULL && am->exp > 0) {
      arb_indeterminate(res);
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
    arf_set(&(w + 5)->mid, &r->mid);
    mag_zero(&(w + 5)->rad);
    arb_one(sum);
    arb_one(term);
    slong stop_exp = 0 - (slong)(wp + 8ULL);
    ulong max_j = wp + 64ULL;
    ulong j = 1ULL;
    while (ok != 0ULL) {
      if (arb_mul(ctx, term, term, w + 5, wp) == 0ULL ||
          arb_div_si(ctx, term, term, (slong)j, wp) == 0ULL) {
        ok = 0ULL;
        break;
      }
      arf_get_mag(ctx->pool, tb, &term->mid);
      mag_add(tb, tb, &term->rad);
      if (tb->man == 0ULL || tb->exp <= stop_exp || j >= max_j) {
        mag_mul_2exp_si(tb, tb, 1);
        mag_add(&sum->rad, &sum->rad, tb);
        break;
      }
      ok = arb_add(ctx, sum, sum, term, wp);
      j = j + 1ULL;
    }
  }
  if (ok != 0ULL && mag_is_zero(&r->rad) == 0ULL) {
    arf_get_mag(ctx->pool, mw + 3, &sum->mid);
    mag_add(mw + 3, mw + 3, &sum->rad);
    arb_mag_expm1_upper(mw + 4, &r->rad);
    mag_mul(tb, mw + 3, mw + 4);
    mag_add(&sum->rad, &sum->rad, tb);
  }
  ulong si = 0ULL;
  while (si < s_halves && ok != 0ULL) {
    ok = arb_mul(ctx, sum, sum, sum, wp);
    si = si + 1ULL;
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(sum, sum, k);
    if (arb_is_finite(sum) == 0ULL) {
      arb_indeterminate(res);
    } else {
      if (mag_is_zero(xrad) == 0ULL) {
        arf_get_mag(ctx->pool, mw + 3, &sum->mid);
        mag_add(mw + 3, mw + 3, &sum->rad);
        arb_mag_expm1_upper(mw + 4, xrad);
        mag_mul(tb, mw + 3, mw + 4);
        mag_add(&sum->rad, &sum->rad, tb);
      }
      ok = arb_set_round(ctx, res, sum, prec);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/log.c: positive ball check, 2^k scaling, 2*atanh((y-1)/(y+1)) + rad prop. */
u64 arb_log(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_positive(ctx->pool, x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 7ULL * sizeof(arb_t));
  if ((u64)mw == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* mw: [0]=mlo [1]=rho [2]=rprop; w: [0]=y [1]=one [2]=num [3]=den [4]=u [5]=ly [6]=ln2 */
  if (mag_is_zero(&x->rad) != 0ULL) {
    mag_zero(mw + 2);
  } else {
    arf_get_mag_lower(ctx->pool, mw, &x->mid);
    mag_div(mw + 1, &x->rad, mw);
    mag_geom_series(mw + 2, mw + 1, 1ULL);
  }
  u64 bl = arf_bi_bitlen(ctx->pool, x->mid.mant);
  slong k = x->mid.exp + (slong)bl - 1;
  u64 top = 0ULL;
  u64 sticky = 0ULL;
  C0_TIE2(top, sticky, arf_bi_top64(ctx->pool, x->mid.mant));
  if (top > 0xB504F333F9DE6484ULL) {
    k = k + 1;
  }
  ulong wp = prec + 24ULL;
  arf_set(&w->mid, &x->mid);
  mag_zero(&w->rad);
  arb_mul_2exp_si(w, w, 0 - k);
  arb_one(w + 1);
  u64 ok = 1ULL;
  if (arb_sub(ctx, w + 2, w, w + 1, wp) == 0ULL ||
      arb_add(ctx, w + 3, w, w + 1, wp) == 0ULL ||
      arb_div(ctx, w + 4, w + 2, w + 3, wp) == 0ULL ||
      arb_atanh_small(ctx, w + 5, w + 4, wp) == 0ULL) {
    ok = 0ULL;
  }
  if (ok != 0ULL) {
    arb_mul_2exp_si(w + 5, w + 5, 1);
    if (k != 0) {
      ulong uk = (k < 0) ? (0ULL - (ulong)k) : (ulong)k;
      ulong kbits = 64ULL - c0_clz64(uk);
      if (arb_const_log2(ctx, w + 6, wp + kbits + 16ULL) == 0ULL ||
          arb_mul_si(ctx, w + 6, w + 6, k, wp) == 0ULL ||
          arb_add(ctx, w + 5, w + 5, w + 6, wp) == 0ULL) {
        ok = 0ULL;
      }
    }
  }
  if (ok != 0ULL) {
    mag_add(&(w + 5)->rad, &(w + 5)->rad, mw + 2);
    ok = arb_set_round(ctx, res, w + 5, prec);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/sin_cos.c: argument reduction mod pi/2, Taylor + Leibniz rem + quadrant rot. */
u64 arb_sin_cos(ArbCtx *ctx, arb_t *s_out, arb_t *c_out, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    if ((u64)s_out != 0ULL) {
      arb_indeterminate(s_out);
    }
    if ((u64)c_out != 0ULL) {
      arb_indeterminate(c_out);
    }
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 12ULL * sizeof(arb_t));
  if ((u64)mw == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  /* mw: [0]=am [1]=xrad [2]=tb; w: [0]=xm [1]=pih [2]=q [3]=half [4]=r [5]=u [6]=u2
   * [7]=term [8]=sv [9]=cv [10]=rs [11]=rc */
  mag_t *am = mw;
  mag_t *xrad = mw + 1;
  mag_t *tb = mw + 2;
  arb_t *r = w + 4;
  arb_t *term = w + 7;
  arb_t *sv = w + 8;
  arb_t *cv = w + 9;
  arb_t *rs = w + 10;
  arb_t *rc = w + 11;
  mag_set(xrad, &x->rad);
  arf_get_mag(ctx->pool, am, &x->mid);
  if ((am->man != 0ULL && am->exp > 4096) || (xrad->man != 0ULL && xrad->exp > 2)) {
    if ((u64)s_out != 0ULL) {
      arf_zero(&s_out->mid);
      mag_one(&s_out->rad);
    }
    if ((u64)c_out != 0ULL) {
      arf_zero(&c_out->mid);
      mag_one(&c_out->rad);
    }
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  ulong wp = prec + 28ULL;
  arf_set(&w->mid, &x->mid);
  mag_zero(&w->rad);
  slong k = 0;
  u64 ok = 1ULL;
  if (am->man != 0ULL && am->exp >= 0) {
    ulong ibits = (ulong)am->exp;
    ulong pprec = wp + ibits + 24ULL;
    if (pprec > ARB_PREC_MAX) {
      pprec = ARB_PREC_MAX;
    }
    arb_one(w + 3);
    arb_mul_2exp_si(w + 3, w + 3, -1);
    ok = arb_const_pi(ctx, w + 1, pprec);
    if (ok != 0ULL) {
      arb_mul_2exp_si(w + 1, w + 1, -1);
      if (arb_div(ctx, w + 2, w, w + 1, ibits + 64ULL) == 0ULL ||
          arb_add(ctx, w + 2, w + 2, w + 3, ibits + 64ULL) == 0ULL) {
        ok = 0ULL;
      }
    }
    if (ok != 0ULL) {
      k = arf_get_si_floor(ctx->pool, &(w + 2)->mid);
      if (arb_mul_si(ctx, w + 2, w + 1, k, pprec) == 0ULL ||
          arb_sub(ctx, r, w, w + 2, wp) == 0ULL) {
        ok = 0ULL;
      }
    }
  } else {
    arb_set(r, w);
  }
  if (ok != 0ULL) {
    arf_get_mag(ctx->pool, am, &r->mid);
    if (am->man != 0ULL && am->exp >= 1) {
      if ((u64)s_out != 0ULL) {
        arf_zero(&s_out->mid);
        mag_one(&s_out->rad);
      }
      if ((u64)c_out != 0ULL) {
        arf_zero(&c_out->mid);
        mag_one(&c_out->rad);
      }
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 1ULL;
    }
    arf_set(&(w + 5)->mid, &r->mid);
    mag_zero(&(w + 5)->rad);
    ok = arb_mul(ctx, w + 6, w + 5, w + 5, wp);
  }
  slong stop_exp = 0 - (slong)(wp + 8ULL);
  ulong max_j = wp + 64ULL;
  if (ok != 0ULL) {
    arb_set(sv, w + 5);
    arb_set(term, w + 5);
  }
  ulong j = 1ULL;
  while (ok != 0ULL) {
    ulong denom = (2ULL * j) * (2ULL * j + 1ULL);
    if (arb_mul(ctx, term, term, w + 6, wp) == 0ULL ||
        arb_div_si(ctx, term, term, (slong)denom, wp) == 0ULL) {
      ok = 0ULL;
      break;
    }
    arf_get_mag(ctx->pool, tb, &term->mid);
    mag_add(tb, tb, &term->rad);
    if (tb->man == 0ULL || tb->exp <= stop_exp || j >= max_j) {
      mag_add(&sv->rad, &sv->rad, tb);
      break;
    }
    ok = ((j & 1ULL) != 0ULL) ? arb_sub(ctx, sv, sv, term, wp) : arb_add(ctx, sv, sv, term, wp);
    j = j + 1ULL;
  }
  arb_one(cv);
  arb_one(term);
  j = 1ULL;
  while (ok != 0ULL) {
    ulong denom = (2ULL * j - 1ULL) * (2ULL * j);
    if (arb_mul(ctx, term, term, w + 6, wp) == 0ULL ||
        arb_div_si(ctx, term, term, (slong)denom, wp) == 0ULL) {
      ok = 0ULL;
      break;
    }
    arf_get_mag(ctx->pool, tb, &term->mid);
    mag_add(tb, tb, &term->rad);
    if (tb->man == 0ULL || tb->exp <= stop_exp || j >= max_j) {
      mag_add(&cv->rad, &cv->rad, tb);
      break;
    }
    ok = ((j & 1ULL) != 0ULL) ? arb_sub(ctx, cv, cv, term, wp) : arb_add(ctx, cv, cv, term, wp);
    j = j + 1ULL;
  }
  if (ok != 0ULL) {
    mag_add(&sv->rad, &sv->rad, &r->rad);
    mag_add(&cv->rad, &cv->rad, &r->rad);
    ulong q4 = ((ulong)k) & 3ULL;
    if (q4 == 0ULL) {
      arb_set(rs, sv);
      arb_set(rc, cv);
    } else if (q4 == 1ULL) {
      arb_set(rs, cv);
      ok = arb_neg(ctx->pool, rc, sv);
    } else if (q4 == 2ULL) {
      if (arb_neg(ctx->pool, rs, sv) == 0ULL || arb_neg(ctx->pool, rc, cv) == 0ULL) {
        ok = 0ULL;
      }
    } else {
      ok = arb_neg(ctx->pool, rs, cv);
      arb_set(rc, sv);
    }
  }
  if (ok != 0ULL) {
    mag_add(&rs->rad, &rs->rad, xrad);
    mag_add(&rc->rad, &rc->rad, xrad);
    if ((u64)s_out != 0ULL) {
      ok = arb_set_round(ctx, s_out, rs, prec);
    }
    if (ok != 0ULL && (u64)c_out != 0ULL) {
      ok = arb_set_round(ctx, c_out, rc, prec);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arb/atanh.c: for |x| < 1, atanh_small near 0 or (1/2)*log((1+x)/(1-x)). */
u64 arb_atanh(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *am = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  arb_t *w = (arb_t *)arb_ctx_alloc(ctx, 4ULL * sizeof(arb_t));
  if ((u64)am == 0ULL || (u64)w == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  arf_get_mag(ctx->pool, am, &x->mid);
  u64 ok = 1ULL;
  if (am->man == 0ULL || am->exp < -1 || (am->exp == -1 && am->man <= MAG_LIMB_MIN)) {
    ok = arb_atanh_small(ctx, res, x, prec);
  } else {
    ulong wp = prec + 16ULL;
    arb_one(w);
    if (arb_add(ctx, w + 1, w, x, wp) == 0ULL ||
        arb_sub(ctx, w + 2, w, x, wp) == 0ULL ||
        arb_div(ctx, w + 3, w + 1, w + 2, wp) == 0ULL ||
        arb_log(ctx, w + 3, w + 3, wp) == 0ULL) {
      ok = 0ULL;
    }
    if (ok != 0ULL) {
      arb_mul_2exp_si(w + 3, w + 3, -1);
      ok = arb_set_round(ctx, res, w + 3, prec);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}
"

/-- Self-contained `mag` + `arf` + `arb` + `Std.BigNum` QBE module (`0` externs, `0` exits). -/
def flintArbMod : Module :=
  ⟨bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.Arb
