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
public import LeanQbe.T.Examples.Flint.Src.Mag
public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT `qqbar` Exact Algebraic Numbers Core in Extended C0 (`Flint/Src/Qqbar.lean`)

High-fidelity port of upstream FLINT 3 `src/qqbar/` core (with Sturm/Aberth root isolation in
`Flint/Src/QqbarRoots.lean`) over `Flint/Src/{FmpzPoly,FmpqPoly,FmpqMat,Mag,Arf,Arb,Acb}`:
* Evaluation & Interval-Newton / Krawczyk refinement: `qqbar_eval_poly_acb`,
  `qqbar_eval_poly_deriv_acb`, `qqbar_krawczyk_cert`, `qqbar_refine_enclosure`,
  `qqbar_get_acb`, `qqbar_get_arb_re`, `qqbar_get_arb_im`
* Init, setters, & predicates: `qqbar_init`, `qqbar_zero`, `qqbar_one`, `qqbar_i`, `qqbar_set`,
  `qqbar_set_si`, `qqbar_set_fmpz`, `qqbar_set_fmpq`, `qqbar_degree`, `qqbar_is_rational`,
  `qqbar_is_zero`, `qqbar_is_one`, `qqbar_get_fmpq`, `qqbar_is_real`
* Canonical reduction & normalization: `qqbar_simplify_poly` (Musser squarefree factorization,
  exact rational-root extraction, even-poly & conjugate quadratic factor reduction)
* Exact equality, order, roots of unity, & arithmetic: `qqbar_equal`, `qqbar_root_of_unity`,
  `qqbar_sqrt_ui`, `qqbar_neg`, `qqbar_conj`, `qqbar_inv`, `qqbar_sqrt`, `qqbar_pow_ui`,
  `qqbar_add`, `qqbar_sub`, `qqbar_mul`, `qqbar_div`, `qqbar_abs2`, `qqbar_abs`,
  `qqbar_cmp_re`, `qqbar_cmp_im`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 5` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Qqbar

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintQqbar "
#include \"flint_qqbar_types.h\"

extern u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);

extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);

extern void mag_zero(mag_t *x);
extern ulong mag_is_finite(const mag_t *x);
extern void mag_set(mag_t *res, const mag_t *x);
extern void mag_set_ui_2exp_si(mag_t *res, ulong x, slong e);
extern i64 mag_cmp(const mag_t *x, const mag_t *y);
extern void mag_max(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e);
extern void mag_add(mag_t *z, const mag_t *x, const mag_t *y);

extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern u64 arf_bi_bitlen(BiPool *pool, u64 a);
extern void arf_zero(arf_t *x);
extern void arf_set(arf_t *res, const arf_t *x);
extern i64 arf_cmp(BiPool *pool, const arf_t *x, const arf_t *y);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);
extern u64 arf_add_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sub_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                       const arf_t *x, const arf_t *y, ulong prec);

extern ulong arb_is_finite(const arb_t *x);
extern void arb_zero(arb_t *x);
extern void arb_indeterminate(arb_t *x);
extern void arb_set(arb_t *res, const arb_t *x);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_get_unique_fmpz(ArbCtx *ctx, u64 *z_out, const arb_t *x);
extern void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sqr(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);

extern ulong acb_is_finite(const acb_t *z);
extern void acb_zero(acb_t *z);
extern void acb_one(acb_t *z);
extern void acb_onei(acb_t *z);
extern void acb_indeterminate(acb_t *z);
extern void acb_set(acb_t *res, const acb_t *z);
extern u64 acb_set_si(BiPool *pool, acb_t *res, slong v);
extern u64 acb_set_fmpq(ArbCtx *ctx, acb_t *res, const BigRat *q, ulong prec);
extern u64 acb_set_round(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_neg(BiPool *pool, acb_t *res, const acb_t *z);
extern u64 acb_conj(BiPool *pool, acb_t *res, const acb_t *z);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern ulong acb_is_real(const acb_t *z);
extern u64 acb_add(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_sub(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul_arb(ArbCtx *ctx, acb_t *res, const acb_t *x, const arb_t *c, ulong prec);
extern u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_inv(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_pow_ui(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong e, ulong prec);
extern u64 acb_sqrt(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_exp(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);

extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpz_poly_fit_length(FlintArena *arena, fmpz_poly_t *p, u64 len);
extern u64 fmpz_poly_pow_bi(BiPool *pool, u64 base, ulong exp);
extern void fmpz_poly_normalise(fmpz_poly_t *p);
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_equal(BiPool *pool, const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_add(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_mul(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                              const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_inflate(FlintArena *arena, fmpz_poly_t *res,
                             const fmpz_poly_t *a, ulong n);
extern u64 fmpz_poly_cyclotomic(FlintPolyCtx *ctx, fmpz_poly_t *res, ulong n);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                   const fmpz_poly_t *p, const BigRat *x);

extern void fmpq_mat_zero(fmpq_mat_t *mat);
extern void fmpq_mat_one(fmpq_mat_t *mat);
extern u64 fmpq_mat_mul(FlintPolyCtx *ctx, fmpq_mat_t *res,
                        const fmpq_mat_t *a, const fmpq_mat_t *b);
extern u64 fmpq_mat_charpoly(FlintPolyCtx *ctx, fmpq_poly_t *cp, const fmpq_mat_t *mat);

/* ===== Layer 1: Scalar, Arena, & Rigorous Ball-Geometry Helpers ===== */

ulong qqbar_clamp_prec(ulong wp) {
  return (wp > ARB_PREC_MAX) ? ARB_PREC_MAX : wp;
}

void qqbar_set_mid_point(acb_t *dst, const acb_t *src, ulong is_real) {
  arf_set(&dst->real.mid, &src->real.mid);
  mag_zero(&dst->real.rad);
  if (is_real != 0ULL) {
    arb_zero(&dst->imag);
  } else {
    arf_set(&dst->imag.mid, &src->imag.mid);
    mag_zero(&dst->imag.rad);
  }
}

ulong qqbar_u64_gcd(ulong a, ulong b) {
  while (b != 0ULL) {
    ulong t = a % b;
    a = b;
    b = t;
  }
  return a;
}

ulong qqbar_u64_isqrt(ulong n) {
  if (n <= 1ULL) {
    return n;
  }
  ulong lo = 1ULL;
  ulong hi = (n < 0xFFFFFFFFULL) ? n : 0xFFFFFFFFULL;
  while (lo < hi) {
    ulong mid = lo + ((hi - lo + 1ULL) >> 1ULL);
    if (mid <= n / mid) {
      lo = mid;
    } else {
      hi = mid - 1ULL;
    }
  }
  return lo;
}

fmpz_poly_t *qqbar_alloc_zp(FlintArena *arena, u64 cap) {
  u64 c = (cap == 0ULL) ? 1ULL : cap;
  fmpz_poly_t *p = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpz_poly_t));
  u64 *buf = (u64 *)fmpz_poly_arena_alloc(arena, c * 8ULL);
  if ((u64)p == 0ULL || (u64)buf == 0ULL) {
    return (fmpz_poly_t *)0ULL;
  }
  p->coeffs = buf;
  p->length = 0ULL;
  p->alloc = c;
  return p;
}

fmpq_poly_t *qqbar_alloc_qp(FlintArena *arena, u64 cap) {
  u64 c = (cap == 0ULL) ? 1ULL : cap;
  fmpq_poly_t *p = (fmpq_poly_t *)fmpz_poly_arena_alloc(arena, sizeof(fmpq_poly_t));
  u64 *buf = (u64 *)fmpz_poly_arena_alloc(arena, c * 8ULL);
  if ((u64)p == 0ULL || (u64)buf == 0ULL) {
    return (fmpq_poly_t *)0ULL;
  }
  p->coeffs = buf;
  p->den = BI_ONE;
  p->length = 0ULL;
  p->alloc = c;
  return p;
}

/* Commit temp fmpz_poly_t src into dst while reclaiming all arena space above saved_top. */
// -- intentional deviation: uses ArbCtx scratch as bridge for aliasing-safe zero-malloc commits.
u64 qqbar_poly_commit(QqbarCtx *ctx, fmpz_poly_t *dst, const fmpz_poly_t *src, u64 saved_top) {
  FlintArena *arena = ctx->poly->arena;
  u64 len = src->length;
  if (len == 0ULL) {
    arena->top = saved_top;
    dst->length = 0ULL;
    return 1ULL;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  u64 *tmp = (u64 *)arb_ctx_alloc(ac, len * 8ULL);
  if ((u64)tmp == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    tmp[i] = src->coeffs[i];
    i = i + 1ULL;
  }
  arena->top = saved_top;
  u64 ok = fmpz_poly_fit_length(arena, dst, len);
  if (ok != 0ULL) {
    i = 0ULL;
    while (i < len) {
      dst->coeffs[i] = tmp[i];
      i = i + 1ULL;
    }
    dst->length = len;
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

u64 qqbar_arf_set_mag(BiPool *pool, arf_t *res, const mag_t *m) {
  if (mag_is_finite(m) == 0ULL) {
    return 0ULL;
  }
  if (m->man == 0ULL) {
    arf_zero(res);
    return 1ULL;
  }
  if (m->exp < (slong)(0ULL - ARF_EXP_BOUND) + 64) {
    return 0ULL;
  }
  u64 h = bi_from_i64(pool, (i64)m->man);
  if (h == BI_OOM) {
    return 0ULL;
  }
  res->mant = h;
  res->exp = m->exp - 30;
  res->special = ARF_SPECIAL_FINITE;
  return 1ULL;
}

/* Certified containment: 1 iff inner is provably a subset of outer. */
ulong qqbar_arb_contains(ArbCtx *ctx, const arb_t *outer, const arb_t *inner) {
  if (arb_is_finite(outer) == 0ULL) {
    return 1ULL;
  }
  if (arb_is_finite(inner) == 0ULL) {
    return 0ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *dm = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(mag_t));
  ulong res = 0ULL;
  if ((u64)dm != 0ULL && (u64)mw != 0ULL &&
      arf_sub_err(ctx, dm, mw, &inner->mid, &outer->mid, 64ULL) != 0ULL) {
    arf_get_mag(ctx->pool, mw + 1, dm);
    mag_add(mw + 1, mw + 1, mw);
    mag_add(mw + 1, mw + 1, &inner->rad);
    if (mag_cmp(mw + 1, &outer->rad) <= 0) {
      res = 1ULL;
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return res;
}

ulong qqbar_acb_contains(ArbCtx *ctx, const acb_t *outer, const acb_t *inner) {
  return (qqbar_arb_contains(ctx, &outer->real, &inner->real) != 0ULL &&
          qqbar_arb_contains(ctx, &outer->imag, &inner->imag) != 0ULL) ? 1ULL : 0ULL;
}

/* Rigorous convex hull ball enclosing both x and y (aliasing-safe). */
u64 qqbar_arb_hull(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL || arb_is_finite(y) == 0ULL) {
    arb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *aw = (arf_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(arf_t));
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 4ULL * sizeof(mag_t));
  u64 ok = 0ULL;
  if ((u64)aw != 0ULL && (u64)mw != 0ULL &&
      arf_add_err(ctx, aw, mw, &x->mid, &y->mid, prec + 16ULL) != 0ULL &&
      arf_sub_err(ctx, aw + 1, mw + 1, &x->mid, &y->mid, prec + 16ULL) != 0ULL) {
    arf_get_mag(ctx->pool, mw + 2, aw + 1);
    mag_add(mw + 2, mw + 2, mw + 1);
    mag_mul_2exp_si(mw + 2, mw + 2, -1);
    mag_mul_2exp_si(mw, mw, -1);
    mag_max(mw + 3, &x->rad, &y->rad);
    mag_add(mw + 3, mw + 3, mw + 2);
    mag_add(mw + 3, mw + 3, mw);
    arf_set(&res->mid, aw);
    mag_zero(&res->rad);
    arb_mul_2exp_si(res, res, -1);
    mag_set(&res->rad, mw + 3);
    if (arb_is_finite(res) == 0ULL) {
      arb_indeterminate(res);
    }
    ok = 1ULL;
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

u64 qqbar_acb_hull(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec) {
  return (qqbar_arb_hull(ctx, &res->real, &x->real, &y->real, prec) != 0ULL &&
          qqbar_arb_hull(ctx, &res->imag, &x->imag, &y->imag, prec) != 0ULL) ? 1ULL : 0ULL;
}

/* Certified intersection of two overlapping real balls (0 if provably disjoint). */
u64 qqbar_arb_intersect(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec) {
  if (arb_is_finite(x) == 0ULL) {
    arb_set(res, y);
    return 1ULL;
  }
  if (arb_is_finite(y) == 0ULL || qqbar_arb_contains(ctx, y, x) != 0ULL) {
    arb_set(res, x);
    return 1ULL;
  }
  if (qqbar_arb_contains(ctx, x, y) != 0ULL) {
    arb_set(res, y);
    return 1ULL;
  }
  if (arb_overlaps(ctx, x, y) == 0ULL) {
    return 0ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *aw = (arf_t *)arb_ctx_alloc(ctx, 8ULL * sizeof(arf_t));
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 8ULL * sizeof(mag_t));
  arb_t *cand = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  BiPool *pool = ctx->pool;
  u64 ok = 0ULL;
  if ((u64)aw != 0ULL && (u64)mw != 0ULL && (u64)cand != 0ULL) {
    ulong wp = prec + 24ULL;
    if (qqbar_arf_set_mag(pool, aw, &x->rad) == 0ULL ||
        qqbar_arf_set_mag(pool, aw + 1, &y->rad) == 0ULL) {
      if (mag_cmp(&x->rad, &y->rad) <= 0) {
        arb_set(res, x);
      } else {
        arb_set(res, y);
      }
      ok = 1ULL;
    } else if (arf_sub_err(ctx, aw + 2, mw, &x->mid, aw, wp) != 0ULL &&
               arf_sub_err(ctx, aw + 3, mw + 1, &y->mid, aw + 1, wp) != 0ULL &&
               arf_add_err(ctx, aw + 4, mw + 2, &x->mid, aw, wp) != 0ULL &&
               arf_add_err(ctx, aw + 5, mw + 3, &y->mid, aw + 1, wp) != 0ULL) {
      arf_t *lo_m = (arf_cmp(pool, aw + 2, aw + 3) >= 0) ? (aw + 2) : (aw + 3);
      arf_t *hi_m = (arf_cmp(pool, aw + 4, aw + 5) <= 0) ? (aw + 4) : (aw + 5);
      mag_max(mw + 4, mw, mw + 1);
      mag_max(mw + 5, mw + 2, mw + 3);
      if (arf_add_err(ctx, aw + 6, mw + 6, lo_m, hi_m, wp) != 0ULL &&
          arf_sub_err(ctx, aw + 7, mw + 7, hi_m, lo_m, wp) != 0ULL) {
        arf_set(&cand->mid, aw + 6);
        mag_zero(&cand->rad);
        arb_mul_2exp_si(cand, cand, -1);
        arf_get_mag(pool, mw, aw + 7);
        mag_add(mw, mw, mw + 7);
        mag_mul_2exp_si(mw, mw, -1);
        mag_mul_2exp_si(mw + 6, mw + 6, -1);
        mag_add(mw, mw, mw + 4);
        mag_add(mw, mw, mw + 5);
        mag_add(&cand->rad, mw, mw + 6);
        const arb_t *best = (mag_cmp(&x->rad, &y->rad) <= 0) ? x : y;
        arb_set(res, (arb_is_finite(cand) != 0ULL && mag_cmp(&cand->rad, &best->rad) < 0)
                       ? cand : best);
        ok = 1ULL;
      }
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

u64 qqbar_acb_intersect(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec) {
  return (qqbar_arb_intersect(ctx, &res->real, &x->real, &y->real, prec) != 0ULL &&
          qqbar_arb_intersect(ctx, &res->imag, &x->imag, &y->imag, prec) != 0ULL) ? 1ULL : 0ULL;
}

/* ===== Layer 2: Polynomial Evaluation, Krawczyk, & Interval Newton ===== */

/* Unified Horner evaluation of p(z) (is_deriv == 0) or p'(z) (is_deriv == 1). */
u64 qqbar_eval_poly_core(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                         const acb_t *z, ulong prec, ulong is_deriv) {
  u64 len = p->length;
  if (len <= is_deriv) {
    acb_zero(res);
    return 1ULL;
  }
  if (acb_is_finite(z) == 0ULL) {
    acb_indeterminate(res);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *w = (acb_t *)arb_ctx_alloc(ctx, 2ULL * sizeof(acb_t));
  arb_t *ct = (arb_t *)arb_ctx_alloc(ctx, sizeof(arb_t));
  u64 ok = 0ULL;
  if ((u64)w != 0ULL && (u64)ct != 0ULL) {
    BiPool *pool = ctx->pool;
    acb_set(w + 1, z);
    u64 deg = len - 1ULL;
    u64 ctop = p->coeffs[deg];
    if (is_deriv != 0ULL) {
      u64 dh = bi_from_i64(pool, (i64)deg);
      ctop = (dh == BI_OOM) ? BI_OOM : bi_mul(pool, ctop, dh);
    }
    ok = (ctop == BI_OOM) ? 0ULL : arb_set_fmpz(&w[0ULL].real, ctop);
    arb_zero(&w[0ULL].imag);
    u64 i = deg;
    while (i > is_deriv && ok != 0ULL) {
      i = i - 1ULL;
      ok = acb_mul(ctx, w, w, w + 1, prec);
      u64 ci = p->coeffs[i];
      if (ok != 0ULL && ci != BI_ZERO) {
        if (is_deriv != 0ULL) {
          u64 ih = bi_from_i64(pool, (i64)i);
          ci = (ih == BI_OOM) ? BI_OOM : bi_mul(pool, ci, ih);
        }
        if (ci == BI_OOM || arb_set_fmpz(ct, ci) == 0ULL ||
            arb_add(ctx, &w[0ULL].real, &w[0ULL].real, ct, prec) == 0ULL) {
          ok = 0ULL;
        }
      }
    }
    if (ok != 0ULL) {
      acb_set(res, w);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/qqbar/: Horner evaluation of fmpz_poly_t p at acb_t z (aliasing-safe). */
u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                        const acb_t *z, ulong prec) {
  return qqbar_eval_poly_core(ctx, res, p, z, prec, 0ULL);
}

/* Horner evaluation of derivative p'(z) without allocating a derivative polynomial. */
u64 qqbar_eval_poly_deriv_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                              const acb_t *z, ulong prec) {
  return qqbar_eval_poly_core(ctx, res, p, z, prec, 1ULL);
}

u64 qqbar_poly_max_bits(BiPool *pool, const fmpz_poly_t *p) {
  u64 mx = 0ULL;
  u64 i = 0ULL;
  while (i < p->length) {
    u64 bl = arf_bi_bitlen(pool, p->coeffs[i]);
    if (bl > mx) {
      mx = bl;
    }
    i = i + 1ULL;
  }
  return mx;
}

/* Certified Krawczyk root existence & uniqueness box around midpoint of pt. */
u64 qqbar_krawczyk_cert(ArbCtx *ctx, acb_t *box_out, const fmpz_poly_t *p,
                        const acb_t *pt, ulong prec) {
  if (acb_is_finite(pt) == 0ULL || p->length <= 1ULL) {
    return 0ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *w = (acb_t *)arb_ctx_alloc(ctx, 10ULL * sizeof(acb_t));
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(mag_t));
  u64 cert = 0ULL;
  if ((u64)w != 0ULL && (u64)mw != 0ULL) {
    BiPool *pool = ctx->pool;
    ulong is_real = acb_is_real(pt);
    ulong wp = qqbar_clamp_prec(prec + qqbar_poly_max_bits(pool, p) + 2ULL * p->length + 32ULL);
    qqbar_set_mid_point(w, pt, is_real);
    if (qqbar_eval_poly_acb(ctx, w + 1, p, w, wp) != 0ULL &&
        qqbar_eval_poly_deriv_acb(ctx, w + 2, p, w, wp) != 0ULL &&
        acb_contains_zero(pool, w + 2) == 0ULL &&
        acb_div(ctx, w + 3, w + 1, w + 2, wp) != 0ULL &&
        acb_is_finite(w + 3) != 0ULL) {
      arf_get_mag(pool, mw, &w[3ULL].real.mid);
      mag_add(mw, mw, &w[3ULL].real.rad);
      arf_get_mag(pool, mw + 1, &w[3ULL].imag.mid);
      mag_add(mw + 1, mw + 1, &w[3ULL].imag.rad);
      mag_add(mw, mw, mw + 1);
      mag_mul_2exp_si(mw, mw, 2);
      mag_set_ui_2exp_si(mw + 2, 1ULL, 0 - (slong)prec);
      mag_add(mw, mw, mw + 2);
      arf_set(&w[4ULL].real.mid, &w[0ULL].real.mid);
      mag_set(&w[4ULL].real.rad, mw);
      arf_zero(&w[5ULL].real.mid);
      mag_set(&w[5ULL].real.rad, mw);
      if (is_real != 0ULL) {
        arb_zero(&w[4ULL].imag);
        arb_zero(&w[5ULL].imag);
      } else {
        arf_set(&w[4ULL].imag.mid, &w[0ULL].imag.mid);
        mag_set(&w[4ULL].imag.rad, mw);
        arf_zero(&w[5ULL].imag.mid);
        mag_set(&w[5ULL].imag.rad, mw);
      }
      acb_one(w + 8);
      if (qqbar_eval_poly_deriv_acb(ctx, w + 6, p, w + 4, wp) != 0ULL &&
          acb_contains_zero(pool, w + 6) == 0ULL &&
          acb_div(ctx, w + 7, w + 6, w + 2, wp) != 0ULL &&
          acb_sub(ctx, w + 7, w + 8, w + 7, wp) != 0ULL &&
          acb_mul(ctx, w + 7, w + 7, w + 5, wp) != 0ULL &&
          acb_sub(ctx, w + 8, w, w + 3, wp) != 0ULL &&
          acb_add(ctx, w + 9, w + 8, w + 7, wp) != 0ULL) {
        if (is_real != 0ULL) {
          arb_zero(&w[9ULL].imag);
        }
        if (qqbar_acb_contains(ctx, w + 4, w + 9) != 0ULL) {
          acb_set(box_out, w + 9);
          cert = 1ULL;
        }
      }
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return cert;
}

/* Fallback for wide or stalled boxes: point Newton inside z + Krawczyk certification. */
u64 qqbar_point_newton_to_box(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                              const acb_t *z, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *w = (acb_t *)arb_ctx_alloc(ctx, 5ULL * sizeof(acb_t));
  u64 cert = 0ULL;
  if ((u64)w != 0ULL) {
    BiPool *pool = ctx->pool;
    ulong is_real = acb_is_real(z);
    ulong wp = qqbar_clamp_prec(prec + qqbar_poly_max_bits(pool, p) + 2ULL * p->length + 32ULL);
    qqbar_set_mid_point(w, z, is_real);
    u64 it = 0ULL;
    while (it < 12ULL && cert == 0ULL) {
      if (qqbar_krawczyk_cert(ctx, w + 4, p, w, prec) != 0ULL &&
          qqbar_acb_contains(ctx, z, w + 4) != 0ULL) {
        acb_set(res, w + 4);
        cert = 1ULL;
        break;
      }
      if (qqbar_eval_poly_acb(ctx, w + 1, p, w, wp) == 0ULL ||
          qqbar_eval_poly_deriv_acb(ctx, w + 2, p, w, wp) == 0ULL ||
          acb_contains_zero(pool, w + 2) != 0ULL ||
          acb_div(ctx, w + 3, w + 1, w + 2, wp) == 0ULL ||
          acb_sub(ctx, w, w, w + 3, wp) == 0ULL) {
        break;
      }
      mag_zero(&w[0ULL].real.rad);
      if (is_real != 0ULL) {
        arb_zero(&w[0ULL].imag);
      } else {
        mag_zero(&w[0ULL].imag.rad);
      }
      it = it + 1ULL;
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return cert;
}

/* Interval Newton refinement z' = (m - P(m)/P'(z)) intersect z to prec bits + 0 not in P'(z). */
u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec) {
  if (p->length <= 1ULL || acb_is_finite(z) == 0ULL) {
    return 0ULL;
  }
  if (prec < 32ULL) {
    prec = 32ULL;
  }
  BiPool *pool = ctx->pool;
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  if (p->length == 2ULL) {
    BigRat *r = (BigRat *)arb_ctx_alloc(ctx, sizeof(BigRat));
    u64 ok = 0ULL;
    if ((u64)r != 0ULL) {
      u64 num = bi_neg(pool, p->coeffs[0ULL]);
      if (num != BI_OOM && br_normalize(pool, r, num, p->coeffs[1ULL]) != 0ULL) {
        ok = acb_set_fmpq(ctx, z, r, prec + 16ULL);
      }
    }
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return ok;
  }
  acb_t *w = (acb_t *)arb_ctx_alloc(ctx, 6ULL * sizeof(acb_t));
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(mag_t));
  u64 ok = 0ULL;
  if ((u64)w != 0ULL && (u64)mw != 0ULL) {
    acb_set(w, z);
    ulong is_real = acb_is_real(w);
    u64 extra = qqbar_poly_max_bits(pool, p) + 2ULL * p->length + 32ULL;
    ulong cur_p = (prec + 16ULL < 64ULL) ? (prec + 16ULL) : 64ULL;
    u64 it = 0ULL;
    ok = 1ULL;
    while (it < 40ULL && ok != 0ULL) {
      ulong wp = qqbar_clamp_prec(cur_p + extra);
      if (qqbar_eval_poly_deriv_acb(ctx, w + 3, p, w, wp) == 0ULL) {
        ok = 0ULL;
        break;
      }
      if (acb_contains_zero(pool, w + 3) != 0ULL) {
        if (qqbar_point_newton_to_box(ctx, w + 5, p, w, cur_p) != 0ULL) {
          acb_set(w, w + 5);
          if (is_real != 0ULL) {
            arb_zero(&w[0ULL].imag);
          }
        } else if (cur_p < prec + 128ULL) {
          cur_p = cur_p * 2ULL;
        } else {
          break;
        }
        it = it + 1ULL;
        continue;
      }
      arf_get_mag(pool, mw, &w[0ULL].real.mid);
      arf_get_mag(pool, mw + 1, &w[0ULL].imag.mid);
      mag_max(mw, mw, mw + 1);
      mag_max(mw + 2, &w[0ULL].real.rad, &w[0ULL].imag.rad);
      slong base_e = (mw->man != 0ULL && mw->exp < 0) ? mw->exp : 0;
      if (mw[2ULL].man == 0ULL || mw[2ULL].exp <= base_e - (slong)prec) {
        break;
      }
      qqbar_set_mid_point(w + 1, w, is_real);
      if (qqbar_eval_poly_acb(ctx, w + 2, p, w + 1, wp) == 0ULL ||
          acb_div(ctx, w + 5, w + 2, w + 3, wp) == 0ULL ||
          acb_sub(ctx, w + 4, w + 1, w + 5, wp) == 0ULL) {
        ok = 0ULL;
        break;
      }
      if (is_real != 0ULL) {
        arb_zero(&w[4ULL].imag);
      }
      if (qqbar_acb_intersect(ctx, w + 5, w + 4, w, wp) == 0ULL) {
        ok = 0ULL;
        break;
      }
      if (mag_cmp(&w[5ULL].real.rad, &w[0ULL].real.rad) >= 0 &&
          mag_cmp(&w[5ULL].imag.rad, &w[0ULL].imag.rad) >= 0) {
        if (qqbar_point_newton_to_box(ctx, w + 5, p, w, cur_p) == 0ULL &&
            cur_p < prec + 128ULL) {
          cur_p = cur_p * 2ULL;
        }
      }
      acb_set(w, w + 5);
      if (is_real != 0ULL) {
        arb_zero(&w[0ULL].imag);
      }
      if (cur_p < prec + 32ULL) {
        cur_p = cur_p * 2ULL;
        if (cur_p > prec + 32ULL) {
          cur_p = prec + 32ULL;
        }
      }
      it = it + 1ULL;
    }
    if (ok != 0ULL) {
      acb_set(z, w);
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* ===== Layer 3: Init, Setters, Predicates, & Ball Extraction ===== */

void qqbar_init(qqbar_t *x) {
  x->poly.coeffs = (u64 *)0ULL;
  x->poly.length = 0ULL;
  x->poly.alloc = 0ULL;
  acb_zero(&x->enclosure);
}

/* Helper: set linear poly p(x) = c1*x + c0. */
u64 qqbar_set_lin_poly(FlintArena *arena, fmpz_poly_t *p, u64 c0, u64 c1) {
  if (fmpz_poly_fit_length(arena, p, 2ULL) == 0ULL) {
    return 0ULL;
  }
  p->coeffs[0ULL] = c0;
  p->coeffs[1ULL] = c1;
  p->length = 2ULL;
  return 1ULL;
}

/* Upstream src/qqbar.h qqbar_zero. */
u64 qqbar_zero(QqbarCtx *ctx, qqbar_t *res) {
  if (qqbar_set_lin_poly(ctx->poly->arena, &res->poly, BI_ZERO, BI_ONE) == 0ULL) {
    return 0ULL;
  }
  acb_zero(&res->enclosure);
  return 1ULL;
}

/* Upstream src/qqbar.h qqbar_one. */
u64 qqbar_one(QqbarCtx *ctx, qqbar_t *res) {
  if (qqbar_set_lin_poly(ctx->poly->arena, &res->poly, BI_NEG_ONE, BI_ONE) == 0ULL) {
    return 0ULL;
  }
  acb_one(&res->enclosure);
  return 1ULL;
}

/* Upstream src/qqbar.h qqbar_i. */
u64 qqbar_i(QqbarCtx *ctx, qqbar_t *res) {
  if (fmpz_poly_fit_length(ctx->poly->arena, &res->poly, 3ULL) == 0ULL) {
    return 0ULL;
  }
  res->poly.coeffs[0ULL] = BI_ONE;
  res->poly.coeffs[1ULL] = BI_ZERO;
  res->poly.coeffs[2ULL] = BI_ONE;
  res->poly.length = 3ULL;
  acb_onei(&res->enclosure);
  return 1ULL;
}

/* Upstream src/qqbar.h qqbar_set. */
u64 qqbar_set(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  if (res == x) {
    return 1ULL;
  }
  if (fmpz_poly_set(ctx->poly->arena, &res->poly, &x->poly) == 0ULL) {
    return 0ULL;
  }
  acb_set(&res->enclosure, &x->enclosure);
  return 1ULL;
}

/* Upstream src/qqbar/set_si.c. */
u64 qqbar_set_si(QqbarCtx *ctx, qqbar_t *res, slong v) {
  u64 h = bi_from_i64(ctx->poly->pool, v);
  u64 nh = (h == BI_OOM) ? BI_OOM : bi_neg(ctx->poly->pool, h);
  if (nh == BI_OOM || qqbar_set_lin_poly(ctx->poly->arena, &res->poly, nh, BI_ONE) == 0ULL) {
    return 0ULL;
  }
  return acb_set_si(ctx->arb->pool, &res->enclosure, v);
}

/* Upstream src/qqbar/set_fmpz.c. */
u64 qqbar_set_fmpz(QqbarCtx *ctx, qqbar_t *res, u64 z) {
  u64 nz = (z == BI_OOM) ? BI_OOM : bi_neg(ctx->poly->pool, z);
  if (nz == BI_OOM || qqbar_set_lin_poly(ctx->poly->arena, &res->poly, nz, BI_ONE) == 0ULL) {
    return 0ULL;
  }
  arb_zero(&res->enclosure.imag);
  return arb_set_fmpz(&res->enclosure.real, z);
}

/* Upstream src/qqbar/set_fmpq.c. */
u64 qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q) {
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  BigRat *qn = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
  u64 ok = 0ULL;
  if ((u64)qn != 0ULL && br_normalize(ctx->poly->pool, qn, q->num, q->den) != 0ULL) {
    u64 nnum = bi_neg(ctx->poly->pool, qn->num);
    if (nnum != BI_OOM && qqbar_set_lin_poly(ctx->poly->arena, &res->poly, nnum, qn->den) != 0ULL) {
      ok = acb_set_fmpq(ac, &res->enclosure, qn, QQBAR_DEFAULT_PREC);
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

ulong qqbar_degree(const qqbar_t *x) {
  return (x->poly.length > 0ULL) ? (x->poly.length - 1ULL) : 0ULL;
}

ulong qqbar_is_rational(const qqbar_t *x) {
  return (x->poly.length == 2ULL) ? 1ULL : 0ULL;
}

ulong qqbar_is_zero(const qqbar_t *x) {
  return (x->poly.length == 2ULL && x->poly.coeffs[0ULL] == BI_ZERO) ? 1ULL : 0ULL;
}

ulong qqbar_is_one(const qqbar_t *x) {
  return (x->poly.length == 2ULL &&
          x->poly.coeffs[0ULL] == BI_NEG_ONE &&
          x->poly.coeffs[1ULL] == BI_ONE) ? 1ULL : 0ULL;
}

/* Upstream src/qqbar/get_fmpq.c. */
u64 qqbar_get_fmpq(QqbarCtx *ctx, BigRat *res, const qqbar_t *x) {
  if (x->poly.length != 2ULL) {
    return 0ULL;
  }
  u64 num = bi_neg(ctx->poly->pool, x->poly.coeffs[0ULL]);
  return (num == BI_OOM) ? 0ULL : br_normalize(ctx->poly->pool, res, num, x->poly.coeffs[1ULL]);
}

/* Upstream src/qqbar/get_acb.c. */
u64 qqbar_get_acb(QqbarCtx *ctx, acb_t *res, const qqbar_t *x, ulong prec) {
  acb_set(res, &x->enclosure);
  if (qqbar_refine_enclosure(ctx->arb, res, &x->poly, prec) == 0ULL) {
    return 0ULL;
  }
  return acb_set_round(ctx->arb, res, res, prec + 16ULL);
}

/* Upstream src/qqbar/get_arb_re.c. */
u64 qqbar_get_arb_re(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec) {
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *z = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  u64 ok = ((u64)z != 0ULL) ? qqbar_get_acb(ctx, z, x, prec) : 0ULL;
  if (ok != 0ULL) {
    arb_set(res, &z->real);
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* Upstream src/qqbar/get_arb_im.c. */
u64 qqbar_get_arb_im(QqbarCtx *ctx, arb_t *res, const qqbar_t *x, ulong prec) {
  if (acb_is_real(&x->enclosure) != 0ULL) {
    arb_zero(res);
    return 1ULL;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *z = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  u64 ok = ((u64)z != 0ULL) ? qqbar_get_acb(ctx, z, x, prec) : 0ULL;
  if (ok != 0ULL) {
    arb_set(res, &z->imag);
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* Certify whether root in z of squarefree p is real (snaps z->imag = 0 when certified real). */
ulong qqbar_poly_cert_real(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p) {
  if (p->length == 2ULL || acb_is_real(z) != 0ULL) {
    arb_zero(&z->imag);
    return 1ULL;
  }
  BiPool *pool = ctx->pool;
  if (arb_contains_zero(pool, &z->imag) == 0ULL) {
    return 0ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *w = (acb_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(acb_t));
  mag_t *im_hi = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  ulong is_r = 0ULL;
  if ((u64)w != 0ULL && (u64)im_hi != 0ULL) {
    acb_set(w, z);
    u64 extra = qqbar_poly_max_bits(pool, p) + 2ULL * p->length + 32ULL;
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (arb_contains_zero(pool, &w[0ULL].imag) == 0ULL) {
        break;
      }
      arb_set(&w[1ULL].real, &w[0ULL].real);
      arf_get_mag(pool, im_hi, &w[0ULL].imag.mid);
      mag_add(im_hi, im_hi, &w[0ULL].imag.rad);
      arf_zero(&w[1ULL].imag.mid);
      mag_set(&w[1ULL].imag.rad, im_hi);
      ulong wp = qqbar_clamp_prec(prec + extra);
      if (qqbar_eval_poly_deriv_acb(ctx, w + 2, p, w + 1, wp) != 0ULL &&
          acb_contains_zero(pool, w + 2) == 0ULL) {
        arb_zero(&w[0ULL].imag);
        acb_set(z, w);
        is_r = 1ULL;
        break;
      }
      if (qqbar_refine_enclosure(ctx, w, p, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return is_r;
}

/* Upstream src/qqbar/is_real.c. */
ulong qqbar_is_real(QqbarCtx *ctx, const qqbar_t *x) {
  if (x->poly.length == 2ULL || acb_is_real(&x->enclosure) != 0ULL) {
    return 1ULL;
  }
  if (arb_contains_zero(ctx->arb->pool, &x->enclosure.imag) == 0ULL) {
    return 0ULL;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *z = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  ulong r = 0ULL;
  if ((u64)z != 0ULL) {
    acb_set(z, &x->enclosure);
    r = qqbar_poly_cert_real(ac, z, &x->poly);
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return r;
}

/* ===== Layer 4: Canonical Reduction & Squarefree Simplification ===== */

/* Musser squarefree decomposition P = prod f_k^k; selects the unique f_k containing root z. */
u64 qqbar_select_sqfree_factor(QqbarCtx *ctx, fmpz_poly_t *out, acb_t *z,
                               const fmpz_poly_t *p) {
  FlintPolyCtx *pc = ctx->poly;
  FlintArena *arena = pc->arena;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  u64 len = p->length;
  fmpz_poly_t *dp = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *g = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *rad = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *w = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *y = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *fk = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *facs = (fmpz_poly_t *)fmpz_poly_arena_alloc(arena, len * sizeof(fmpz_poly_t));
  if ((u64)dp == 0ULL || (u64)g == 0ULL || (u64)rad == 0ULL || (u64)w == 0ULL ||
      (u64)y == 0ULL || (u64)fk == 0ULL || (u64)facs == 0ULL ||
      fmpz_poly_derivative(pc, dp, p) == 0ULL ||
      fmpz_poly_gcd(pc, g, p, dp) == 0ULL ||
      fmpz_poly_primitive_part(pc, g, g) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (g->length <= 1ULL) {
    return qqbar_poly_commit(ctx, out, p, saved_top);
  }
  if (fmpz_poly_divexact(pc, rad, p, g) == 0ULL ||
      fmpz_poly_primitive_part(pc, rad, rad) == 0ULL ||
      fmpz_poly_set(arena, w, rad) == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  u64 nfac = 0ULL;
  while (w->length > 1ULL && nfac < len) {
    if (fmpz_poly_gcd(pc, y, w, g) == 0ULL ||
        fmpz_poly_primitive_part(pc, y, y) == 0ULL ||
        fmpz_poly_divexact(pc, fk, w, y) == 0ULL ||
        fmpz_poly_primitive_part(pc, fk, fk) == 0ULL) {
      arena->top = saved_top;
      return 0ULL;
    }
    if (fk->length > 1ULL) {
      u64 *cb = (u64 *)fmpz_poly_arena_alloc(arena, fk->length * 8ULL);
      if ((u64)cb == 0ULL) {
        arena->top = saved_top;
        return 0ULL;
      }
      u64 j = 0ULL;
      while (j < fk->length) {
        cb[j] = fk->coeffs[j];
        j = j + 1ULL;
      }
      facs[nfac].coeffs = cb;
      facs[nfac].length = fk->length;
      facs[nfac].alloc = fk->length;
      nfac = nfac + 1ULL;
    }
    if (fmpz_poly_set(arena, w, y) == 0ULL ||
        (w->length > 1ULL && (fmpz_poly_divexact(pc, g, g, y) == 0ULL ||
                              fmpz_poly_primitive_part(pc, g, g) == 0ULL))) {
      arena->top = saved_top;
      return 0ULL;
    }
  }
  if (nfac == 1ULL) {
    return qqbar_poly_commit(ctx, out, &facs[0ULL], saved_top);
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *ev = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  u64 winner = nfac;
  if ((u64)ev != 0ULL) {
    u64 extra = qqbar_poly_max_bits(ac->pool, rad) + 2ULL * rad->length + 32ULL;
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      u64 hit_cnt = 0ULL;
      u64 hit_idx = 0ULL;
      ulong wp = qqbar_clamp_prec(prec + extra);
      u64 k = 0ULL;
      while (k < nfac) {
        if (qqbar_eval_poly_acb(ac, ev, &facs[k], z, wp) != 0ULL &&
            acb_contains_zero(ac->pool, ev) != 0ULL) {
          hit_cnt = hit_cnt + 1ULL;
          hit_idx = k;
        }
        k = k + 1ULL;
      }
      if (hit_cnt == 1ULL) {
        winner = hit_idx;
        break;
      }
      if (qqbar_refine_enclosure(ac, z, rad, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return qqbar_poly_commit(ctx, out, (winner < nfac) ? &facs[winner] : rad, saved_top);
}

/* Verify fac | p and 0 not in (p / fac)(z); returns 1 iff verified. */
u64 qqbar_verify_factor_div(QqbarCtx *ctx, const fmpz_poly_t *p,
                            const fmpz_poly_t *fac, const acb_t *z, ulong wp) {
  FlintArena *arena = ctx->poly->arena;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  fmpz_poly_t *cof = qqbar_alloc_zp(arena, p->length);
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *ev = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  u64 ok = 0ULL;
  if ((u64)cof != 0ULL && (u64)ev != 0ULL &&
      fmpz_poly_divexact(ctx->poly, cof, p, fac) != 0ULL) {
    u64 extra = qqbar_poly_max_bits(ac->pool, cof) + 2ULL * cof->length + 32ULL;
    if (qqbar_eval_poly_acb(ac, ev, cof, z, wp + extra) != 0ULL &&
        acb_contains_zero(ac->pool, ev) == 0ULL) {
      ok = 1ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  arena->top = saved_top;
  return ok;
}

/* Extract exact rational root r_out of p inside real ball x via lc(p) * x in Z. */
u64 qqbar_find_exact_rat_root(ArbCtx *ac, BigRat *r_out, const fmpz_poly_t *p,
                              const arb_t *x, ulong wp) {
  BiPool *pool = ac->pool;
  u64 lc = p->coeffs[p->length - 1ULL];
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *aw = (arb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(arb_t));
  BigRat *ev = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
  u64 *ms = (u64 *)arb_ctx_alloc(ac, sizeof(u64));
  u64 hit = 0ULL;
  if ((u64)aw != 0ULL && (u64)ev != 0ULL && (u64)ms != 0ULL &&
      arb_set_fmpz(aw, lc) != 0ULL &&
      arb_mul(ac, aw + 1, aw, x, wp) != 0ULL &&
      arb_get_unique_fmpz(ac, ms, aw + 1) != 0ULL &&
      br_normalize(pool, r_out, *ms, lc) != 0ULL &&
      fmpz_poly_evaluate_fmpq(pool, ev, p, r_out) != 0ULL &&
      ev->num == BI_ZERO) {
    hit = 1ULL;
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return hit;
}

/* Try extracting an exact rational root of squarefree p inside z via a_d * Re(z) in Z. */
u64 qqbar_try_rat_root(QqbarCtx *ctx, fmpz_poly_t *p, acb_t *z) {
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  if (p->length <= 2ULL || arb_contains_zero(pool, &z->imag) == 0ULL) {
    return 1ULL;
  }
  ulong wp = arf_bi_bitlen(pool, p->coeffs[p->length - 1ULL]) + 64ULL;
  if (wp < QQBAR_DEFAULT_PREC) {
    wp = QQBAR_DEFAULT_PREC;
  }
  if (qqbar_refine_enclosure(ac, z, p, wp) == 0ULL) {
    return 0ULL;
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  BigRat *r = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
  u64 ok = ((u64)r != 0ULL) ? 1ULL : 0ULL;
  if (ok != 0ULL && qqbar_find_exact_rat_root(ac, r, p, &z->real, wp) != 0ULL) {
    FlintArena *arena = ctx->poly->arena;
    u64 saved_top = arena->top;
    fmpz_poly_t *lin = qqbar_alloc_zp(arena, 2ULL);
    u64 nnum = bi_neg(pool, r->num);
    if ((u64)lin != 0ULL && nnum != BI_OOM &&
        qqbar_set_lin_poly(arena, lin, nnum, r->den) != 0ULL &&
        qqbar_verify_factor_div(ctx, p, lin, z, wp) != 0ULL) {
      ok = (qqbar_poly_commit(ctx, p, lin, saved_top) != 0ULL &&
            acb_set_fmpq(ac, z, r, QQBAR_DEFAULT_PREC) != 0ULL) ? 1ULL : 0ULL;
    } else {
      arena->top = saved_top;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* Try splitting even P(x) = Q(x^2) into quadratic q*x^2 - p when Q(z^2) has a rational root. */
u64 qqbar_try_even_quad_factor(QqbarCtx *ctx, fmpz_poly_t *p, acb_t *z) {
  if (p->length < 5ULL || ((p->length - 1ULL) & 1ULL) != 0ULL) {
    return 1ULL;
  }
  u64 i = 1ULL;
  while (i < p->length) {
    if (p->coeffs[i] != BI_ZERO) {
      return 1ULL;
    }
    i = i + 2ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  u64 qlen = (p->length + 1ULL) >> 1ULL;
  fmpz_poly_t *qp = qqbar_alloc_zp(arena, qlen);
  fmpz_poly_t *fac = qqbar_alloc_zp(arena, 3ULL);
  if ((u64)qp == 0ULL || (u64)fac == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  i = 0ULL;
  while (i < qlen) {
    qp->coeffs[i] = p->coeffs[2ULL * i];
    i = i + 1ULL;
  }
  qp->length = qlen;
  ulong wp = arf_bi_bitlen(pool, qp->coeffs[qlen - 1ULL]) + 64ULL;
  if (wp < QQBAR_DEFAULT_PREC) {
    wp = QQBAR_DEFAULT_PREC;
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *z2 = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  BigRat *r = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
  u64 reduced = 0ULL;
  if ((u64)z2 != 0ULL && (u64)r != 0ULL &&
      acb_mul(ac, z2, z, z, wp) != 0ULL &&
      arb_contains_zero(pool, &z2->imag) != 0ULL &&
      qqbar_find_exact_rat_root(ac, r, qp, &z2->real, wp) != 0ULL) {
    u64 nnum = bi_neg(pool, r->num);
    if (nnum != BI_OOM) {
      fac->coeffs[0ULL] = nnum;
      fac->coeffs[1ULL] = BI_ZERO;
      fac->coeffs[2ULL] = r->den;
      fac->length = 3ULL;
      reduced = qqbar_verify_factor_div(ctx, p, fac, z, wp);
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (reduced != 0ULL) {
    return qqbar_poly_commit(ctx, p, fac, saved_top);
  }
  arena->top = saved_top;
  return 1ULL;
}

/* Try extracting a complex-conjugate quadratic factor A*x^2 + B*x + C dividing P(x). */
u64 qqbar_try_complex_quad_factor(QqbarCtx *ctx, fmpz_poly_t *p, acb_t *z) {
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  if (p->length < 4ULL || arb_contains_zero(pool, &z->imag) != 0ULL) {
    return 1ULL;
  }
  u64 lc = p->coeffs[p->length - 1ULL];
  ulong wp = arf_bi_bitlen(pool, lc) + 64ULL;
  if (wp < QQBAR_DEFAULT_PREC) {
    wp = QQBAR_DEFAULT_PREC;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  fmpz_poly_t *fac = qqbar_alloc_zp(arena, 3ULL);
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *aw = (arb_t *)arb_ctx_alloc(ac, 6ULL * sizeof(arb_t));
  u64 *slots = (u64 *)arb_ctx_alloc(ac, 2ULL * sizeof(u64));
  u64 reduced = 0ULL;
  if ((u64)fac != 0ULL && (u64)aw != 0ULL && (u64)slots != 0ULL &&
      arb_set_fmpz(aw, lc) != 0ULL &&
      arb_sqr(ac, aw + 1, &z->real, wp) != 0ULL &&
      arb_sqr(ac, aw + 2, &z->imag, wp) != 0ULL &&
      arb_add(ac, aw + 3, aw + 1, aw + 2, wp) != 0ULL &&
      arb_mul(ac, aw + 4, aw, &z->real, wp) != 0ULL &&
      arb_mul(ac, aw + 5, aw, aw + 3, wp) != 0ULL) {
    arb_mul_2exp_si(aw + 4, aw + 4, 1);
    if (arb_get_unique_fmpz(ac, slots, aw + 4) != 0ULL &&
        arb_get_unique_fmpz(ac, slots + 1, aw + 5) != 0ULL) {
      u64 nb = bi_neg(pool, slots[0ULL]);
      if (nb != BI_OOM) {
        fac->coeffs[0ULL] = slots[1ULL];
        fac->coeffs[1ULL] = nb;
        fac->coeffs[2ULL] = lc;
        fac->length = 3ULL;
        if (fmpz_poly_primitive_part(ctx->poly, fac, fac) != 0ULL) {
          reduced = qqbar_verify_factor_div(ctx, p, fac, z, wp);
        }
      }
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (reduced != 0ULL) {
    return qqbar_poly_commit(ctx, p, fac, saved_top);
  }
  arena->top = saved_top;
  return 1ULL;
}

/* Upstream src/qqbar/: primitive squarefree normalization + rat/even/quadratic factor split. */
u64 qqbar_simplify_poly(QqbarCtx *ctx, qqbar_t *x) {
  if (x->poly.length <= 1ULL ||
      fmpz_poly_primitive_part(ctx->poly, &x->poly, &x->poly) == 0ULL) {
    return 0ULL;
  }
  if (x->poly.length == 2ULL) {
    return qqbar_refine_enclosure(ctx->arb, &x->enclosure, &x->poly, QQBAR_DEFAULT_PREC);
  }
  if (qqbar_select_sqfree_factor(ctx, &x->poly, &x->enclosure, &x->poly) == 0ULL ||
      qqbar_refine_enclosure(ctx->arb, &x->enclosure, &x->poly, QQBAR_DEFAULT_PREC) == 0ULL) {
    return 0ULL;
  }
  if (arb_contains_zero(ctx->arb->pool, &x->enclosure.imag) != 0ULL &&
      acb_is_real(&x->enclosure) == 0ULL) {
    qqbar_poly_cert_real(ctx->arb, &x->enclosure, &x->poly);
  }
  if (qqbar_try_rat_root(ctx, &x->poly, &x->enclosure) == 0ULL) {
    return 0ULL;
  }
  if (x->poly.length >= 5ULL) {
    u64 prev_len = x->poly.length;
    if (qqbar_try_even_quad_factor(ctx, &x->poly, &x->enclosure) == 0ULL) {
      return 0ULL;
    }
    if (x->poly.length < prev_len &&
        qqbar_try_rat_root(ctx, &x->poly, &x->enclosure) == 0ULL) {
      return 0ULL;
    }
  }
  if (x->poly.length >= 4ULL &&
      qqbar_try_complex_quad_factor(ctx, &x->poly, &x->enclosure) == 0ULL) {
    return 0ULL;
  }
  return qqbar_refine_enclosure(ctx->arb, &x->enclosure, &x->poly, QQBAR_DEFAULT_PREC);
}

/* ===== Layer 5: Exact Equality & Algebraic Constants ===== */

/* Upstream src/qqbar/equal.c: certified gcd + disjointness or hull derivative non-vanishing. */
ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  if (x == y) {
    return 1ULL;
  }
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  if (x->poly.length == 2ULL && y->poly.length == 2ULL) {
    return fmpz_poly_equal(pool, &x->poly, &y->poly);
  }
  if (acb_overlaps(ac, &x->enclosure, &y->enclosure) == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  u64 maxl = (x->poly.length > y->poly.length) ? x->poly.length : y->poly.length;
  fmpz_poly_t *g = qqbar_alloc_zp(arena, maxl);
  fmpz_poly_t *qx = qqbar_alloc_zp(arena, x->poly.length);
  fmpz_poly_t *qy = qqbar_alloc_zp(arena, y->poly.length);
  ulong eq = 0ULL;
  if ((u64)g != 0ULL && (u64)qx != 0ULL && (u64)qy != 0ULL &&
      fmpz_poly_gcd(ctx->poly, g, &x->poly, &y->poly) != 0ULL &&
      fmpz_poly_primitive_part(ctx->poly, g, g) != 0ULL &&
      g->length > 1ULL &&
      fmpz_poly_divexact(ctx->poly, qx, &x->poly, g) != 0ULL &&
      fmpz_poly_divexact(ctx->poly, qy, &y->poly, g) != 0ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    acb_t *w = (acb_t *)arb_ctx_alloc(ac, 5ULL * sizeof(acb_t));
    if ((u64)w != 0ULL) {
      acb_set(w, &x->enclosure);
      acb_set(w + 1, &y->enclosure);
      u64 extra = qqbar_poly_max_bits(pool, &x->poly) +
                  qqbar_poly_max_bits(pool, &y->poly) + 64ULL;
      ulong prec = QQBAR_DEFAULT_PREC;
      while (prec <= QQBAR_MAX_PREC) {
        if (acb_overlaps(ac, w, w + 1) == 0ULL) {
          break;
        }
        ulong wp = qqbar_clamp_prec(prec + extra);
        if ((qqbar_eval_poly_acb(ac, w + 2, g, w, wp) != 0ULL &&
             acb_contains_zero(pool, w + 2) == 0ULL) ||
            (qqbar_eval_poly_acb(ac, w + 2, g, w + 1, wp) != 0ULL &&
             acb_contains_zero(pool, w + 2) == 0ULL)) {
          break;
        }
        u64 x_ok = (qx->length <= 1ULL ||
                    (qqbar_eval_poly_acb(ac, w + 2, qx, w, wp) != 0ULL &&
                     acb_contains_zero(pool, w + 2) == 0ULL)) ? 1ULL : 0ULL;
        u64 y_ok = (qy->length <= 1ULL ||
                    (qqbar_eval_poly_acb(ac, w + 2, qy, w + 1, wp) != 0ULL &&
                     acb_contains_zero(pool, w + 2) == 0ULL)) ? 1ULL : 0ULL;
        if (x_ok != 0ULL && y_ok != 0ULL &&
            qqbar_acb_hull(ac, w + 3, w, w + 1, wp) != 0ULL &&
            qqbar_eval_poly_deriv_acb(ac, w + 4, g, w + 3, wp) != 0ULL &&
            acb_contains_zero(pool, w + 4) == 0ULL) {
          eq = 1ULL;
          break;
        }
        if (qqbar_refine_enclosure(ac, w, &x->poly, prec) == 0ULL ||
            qqbar_refine_enclosure(ac, w + 1, &y->poly, prec) == 0ULL) {
          break;
        }
        prec = prec * 2ULL;
      }
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
  }
  arena->top = saved_top;
  return eq;
}

/* Upstream src/qqbar/root_of_unity.c: exp(2*pi*i*p/q) via Phi_{q'}(x) + acb_exp. */
u64 qqbar_root_of_unity(QqbarCtx *ctx, qqbar_t *res, slong p, ulong q) {
  if (q == 0ULL) {
    return 0ULL;
  }
  ulong up = (p >= 0) ? (((ulong)p) % q) : (0ULL - (ulong)p) % q;
  if (p < 0 && up != 0ULL) {
    up = q - up;
  }
  ulong g = qqbar_u64_gcd(up, q);
  ulong pr = up / g;
  ulong qr = q / g;
  if (qr == 1ULL) {
    return qqbar_one(ctx, res);
  }
  if (qr == 2ULL) {
    return qqbar_set_si(ctx, res, -1);
  }
  if (qr == 4ULL) {
    if (qqbar_i(ctx, res) == 0ULL) {
      return 0ULL;
    }
    return (pr == 3ULL) ? acb_neg(ctx->arb->pool, &res->enclosure, &res->enclosure) : 1ULL;
  }
  if (fmpz_poly_cyclotomic(ctx->poly, &res->poly, qr) == 0ULL) {
    return 0ULL;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *aw = (arb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(arb_t));
  acb_t *zarg = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  BigRat *frac = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
  u64 ok = 0ULL;
  if ((u64)aw != 0ULL && (u64)zarg != 0ULL && (u64)frac != 0ULL) {
    ulong wp = QQBAR_DEFAULT_PREC + 32ULL;
    u64 hp = bi_from_mag1(ac->pool, 0ULL, pr);
    u64 hq = bi_from_mag1(ac->pool, 0ULL, qr);
    if (hp != BI_OOM && hq != BI_OOM &&
        br_normalize(ac->pool, frac, hp, hq) != 0ULL &&
        arb_const_pi(ac, aw, wp) != 0ULL &&
        arb_set_fmpq(ac, aw + 1, frac, wp) != 0ULL) {
      arb_mul_2exp_si(aw, aw, 1);
      if (arb_mul(ac, &zarg->imag, aw, aw + 1, wp) != 0ULL) {
        arb_zero(&zarg->real);
        ok = acb_exp(ac, &res->enclosure, zarg, QQBAR_DEFAULT_PREC);
      }
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return (ok != 0ULL) ? qqbar_refine_enclosure(ac, &res->enclosure, &res->poly,
                                               QQBAR_DEFAULT_PREC) : 0ULL;
}

/* Upstream src/qqbar/sqrt_ui.c: x^2 - n if non-square else x - isqrt(n). */
u64 qqbar_sqrt_ui(QqbarCtx *ctx, qqbar_t *res, ulong n) {
  ulong s = qqbar_u64_isqrt(n);
  if (s * s == n) {
    return qqbar_set_si(ctx, res, (slong)s);
  }
  BiPool *pool = ctx->poly->pool;
  u64 neg_n = bi_from_mag1(pool, 1ULL, n);
  u64 pos_n = bi_from_mag1(pool, 0ULL, n);
  if (neg_n == BI_OOM || pos_n == BI_OOM ||
      fmpz_poly_fit_length(ctx->poly->arena, &res->poly, 3ULL) == 0ULL) {
    return 0ULL;
  }
  res->poly.coeffs[0ULL] = neg_n;
  res->poly.coeffs[1ULL] = BI_ZERO;
  res->poly.coeffs[2ULL] = BI_ONE;
  res->poly.length = 3ULL;
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  arb_t *tn = (arb_t *)arb_ctx_alloc(ac, sizeof(arb_t));
  u64 ok = 0ULL;
  if ((u64)tn != 0ULL && arb_set_fmpz(tn, pos_n) != 0ULL &&
      arb_sqrt(ac, &res->enclosure.real, tn, QQBAR_DEFAULT_PREC) != 0ULL) {
    arb_zero(&res->enclosure.imag);
    ok = 1ULL;
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* ===== Layer 6: Exact Arithmetic & Companion-Matrix Engine ===== */

/* Upstream src/qqbar/neg.c (aliasing-safe). */
u64 qqbar_neg(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  u64 len = x->poly.length;
  if (len <= 1ULL || fmpz_poly_set(ctx->poly->arena, &res->poly, &x->poly) == 0ULL) {
    return 0ULL;
  }
  u64 deg = len - 1ULL;
  u64 i = 0ULL;
  while (i < len) {
    if ((((deg - i) & 1ULL) != 0ULL) && res->poly.coeffs[i] != BI_ZERO) {
      u64 nc = bi_neg(ctx->poly->pool, res->poly.coeffs[i]);
      if (nc == BI_OOM) {
        return 0ULL;
      }
      res->poly.coeffs[i] = nc;
    }
    i = i + 1ULL;
  }
  return acb_neg(ctx->arb->pool, &res->enclosure, &x->enclosure);
}

/* Upstream src/qqbar/conj.c (aliasing-safe). */
u64 qqbar_conj(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  if (fmpz_poly_set(ctx->poly->arena, &res->poly, &x->poly) == 0ULL) {
    return 0ULL;
  }
  return acb_conj(ctx->arb->pool, &res->enclosure, &x->enclosure);
}

/* Upstream src/qqbar/inv.c: reciprocal polynomial + certified acb_inv (aliasing-safe). */
u64 qqbar_inv(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  if (qqbar_is_zero(x) != 0ULL || x->poly.length <= 1ULL) {
    return 0ULL;
  }
  ArbCtx *ac = ctx->arb;
  FlintArena *arena = ctx->poly->arena;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zx = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  u64 ok = 0ULL;
  if ((u64)zx != 0ULL) {
    acb_set(zx, &x->enclosure);
    ulong prec = QQBAR_DEFAULT_PREC;
    while (acb_contains_zero(ac->pool, zx) != 0ULL && prec <= QQBAR_MAX_PREC) {
      if (qqbar_refine_enclosure(ac, zx, &x->poly, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
    if (acb_contains_zero(ac->pool, zx) == 0ULL) {
      u64 saved_top = arena->top;
      u64 len = x->poly.length;
      u64 shift = 0ULL;
      while (shift < len && x->poly.coeffs[shift] == BI_ZERO) {
        shift = shift + 1ULL;
      }
      u64 rlen = len - shift;
      fmpz_poly_t *rev = qqbar_alloc_zp(arena, rlen);
      if ((u64)rev != 0ULL) {
        u64 i = 0ULL;
        while (i < rlen) {
          rev->coeffs[i] = x->poly.coeffs[len - 1ULL - i];
          i = i + 1ULL;
        }
        rev->length = rlen;
        fmpz_poly_normalise(rev);
        if (fmpz_poly_primitive_part(ctx->poly, rev, rev) != 0ULL &&
            qqbar_poly_commit(ctx, &res->poly, rev, saved_top) != 0ULL) {
          ok = acb_inv(ac, &res->enclosure, zx, QQBAR_DEFAULT_PREC);
        } else {
          arena->top = saved_top;
        }
      } else {
        arena->top = saved_top;
      }
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return (ok != 0ULL) ? qqbar_refine_enclosure(ac, &res->enclosure, &res->poly,
                                               QQBAR_DEFAULT_PREC) : 0ULL;
}

/* Upstream src/qqbar/sqrt.c: principal sqrt(x) via inflate(P, 2) + acb_sqrt + simplify. */
u64 qqbar_sqrt(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  if (x->poly.length <= 1ULL) {
    return 0ULL;
  }
  if (qqbar_is_zero(x) != 0ULL) {
    return qqbar_zero(ctx, res);
  }
  if (qqbar_is_one(x) != 0ULL) {
    return qqbar_one(ctx, res);
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zx = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  u64 ok = 0ULL;
  if ((u64)zx != 0ULL) {
    acb_set(zx, &x->enclosure);
    ulong is_r = qqbar_poly_cert_real(ac, zx, &x->poly);
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      ulong bad = (is_r != 0ULL) ? arb_contains_zero(ac->pool, &zx->real)
                                 : arb_contains_zero(ac->pool, &zx->imag);
      if (bad == 0ULL) {
        break;
      }
      if (qqbar_refine_enclosure(ac, zx, &x->poly, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
    if (fmpz_poly_inflate(ctx->poly->arena, &res->poly, &x->poly, 2ULL) != 0ULL &&
        acb_sqrt(ac, &res->enclosure, zx, QQBAR_DEFAULT_PREC) != 0ULL) {
      ok = 1ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return (ok != 0ULL) ? qqbar_simplify_poly(ctx, res) : 0ULL;
}

/* Strip all factors of qh from x; returns (reduced_x, valuation). */
flint_u64_u64 qqbar_bi_strip(BiPool *pool, u64 *rem_slot, u64 x, u64 qh) {
  ulong e = 0ULL;
  while (x != BI_OOM && x != BI_ONE) {
    *rem_slot = BI_ZERO;
    u64 q = bi_divmod(pool, x, qh, rem_slot);
    if (q == BI_OOM) {
      return C0_TUP2(flint_u64_u64, BI_OOM, 0ULL);
    }
    if (*rem_slot != BI_ZERO) {
      break;
    }
    x = q;
    e = e + 1ULL;
  }
  return C0_TUP2(flint_u64_u64, x, e);
}

/* Compute small positive integer c s.t. (c^d / lc(p)) * p(u / c) is monic in Z[u]. */
u64 qqbar_poly_smart_scale(FlintPolyCtx *ctx, const fmpz_poly_t *p) {
  BiPool *pool = ctx->pool;
  u64 deg = p->length - 1ULL;
  u64 lc = p->coeffs[deg];
  if (lc == BI_ONE) {
    return BI_ONE;
  }
  FlintArena *arena = ctx->arena;
  u64 saved_top = arena->top;
  u64 *rem_slot = (u64 *)fmpz_poly_arena_alloc(arena, 8ULL);
  if ((u64)rem_slot == 0ULL) {
    return BI_OOM;
  }
  u64 rem = lc;
  u64 c = BI_ONE;
  ulong q = 2ULL;
  while (q < 1000ULL && rem != BI_ONE && c != BI_OOM) {
    u64 qh = bi_from_i64(pool, (i64)q);
    u64 q2 = (qh == BI_OOM) ? BI_OOM : bi_mul(pool, qh, qh);
    if (q2 == BI_OOM || bi_cmp(pool, q2, rem) > 0) {
      if (q2 == BI_OOM) {
        c = BI_OOM;
      }
      break;
    }
    u64 rem2 = BI_ZERO;
    ulong ve = 0ULL;
    C0_TIE2(rem2, ve, qqbar_bi_strip(pool, rem_slot, rem, qh));
    if (rem2 == BI_OOM) {
      c = BI_OOM;
      break;
    }
    if (ve != 0ULL) {
      rem = rem2;
      ulong max_e = 0ULL;
      u64 k = 1ULL;
      while (k <= deg && c != BI_OOM) {
        u64 g = bi_gcd(pool, lc, p->coeffs[deg - k]);
        u64 dk = (g == BI_OOM) ? BI_OOM : bi_divmod(pool, lc, g, (u64 *)0ULL);
        u64 dk2 = BI_ZERO;
        ulong e = 0ULL;
        C0_TIE2(dk2, e, qqbar_bi_strip(pool, rem_slot, dk, qh));
        if (dk2 == BI_OOM) {
          c = BI_OOM;
          break;
        }
        ulong need = (e + k - 1ULL) / k;
        if (need > max_e) {
          max_e = need;
        }
        k = k + 1ULL;
      }
      u64 fac = (c == BI_OOM) ? BI_OOM : fmpz_poly_pow_bi(pool, qh, max_e);
      c = (fac == BI_OOM) ? BI_OOM : bi_mul(pool, c, fac);
    }
    q = (q == 2ULL) ? 3ULL : (q + 2ULL);
  }
  u64 k = 1ULL;
  while (rem != BI_ONE && k <= deg && c != BI_OOM) {
    u64 g = bi_gcd(pool, lc, p->coeffs[deg - k]);
    u64 dk = (g == BI_OOM) ? BI_OOM : bi_divmod(pool, lc, g, (u64 *)0ULL);
    u64 ck = fmpz_poly_pow_bi(pool, c, k);
    u64 gc = (dk == BI_OOM || ck == BI_OOM) ? BI_OOM : bi_gcd(pool, ck, dk);
    u64 need = (gc == BI_OOM) ? BI_OOM : bi_divmod(pool, dk, gc, (u64 *)0ULL);
    c = (need == BI_OOM) ? BI_OOM : ((need == BI_ONE) ? c : bi_mul(pool, c, need));
    k = k + 1ULL;
  }
  arena->top = saved_top;
  return c;
}

/* Compute monic integer poly out(u) = (scale^d / lc(p)) * p(u / scale). */
u64 qqbar_poly_make_monic_scaled(FlintPolyCtx *ctx, fmpz_poly_t *out,
                                 const fmpz_poly_t *p, u64 scale) {
  u64 len = p->length;
  if (len <= 1ULL || fmpz_poly_fit_length(ctx->arena, out, len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 deg = len - 1ULL;
  u64 lc = p->coeffs[deg];
  out->coeffs[deg] = BI_ONE;
  u64 spow = BI_ONE;
  u64 k = 1ULL;
  while (k <= deg) {
    spow = bi_mul(pool, spow, scale);
    if (spow == BI_OOM) {
      return 0ULL;
    }
    u64 ak = p->coeffs[deg - k];
    if (ak == BI_ZERO) {
      out->coeffs[deg - k] = BI_ZERO;
    } else {
      u64 prod = bi_mul(pool, ak, spow);
      u64 q = (prod == BI_OOM) ? BI_OOM : bi_divmod(pool, prod, lc, (u64 *)0ULL);
      if (q == BI_OOM) {
        return 0ULL;
      }
      out->coeffs[deg - k] = q;
    }
    k = k + 1ULL;
  }
  out->length = len;
  return 1ULL;
}

/* Compute out(z) = primitive_part(f(scale * z)). */
u64 qqbar_poly_unscale(FlintPolyCtx *ctx, fmpz_poly_t *out,
                       const fmpz_poly_t *f, u64 scale) {
  if (scale == BI_ONE) {
    return fmpz_poly_primitive_part(ctx, out, f);
  }
  u64 len = f->length;
  if (fmpz_poly_fit_length(ctx->arena, out, len) == 0ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u64 spow = BI_ONE;
  u64 i = 0ULL;
  while (i < len) {
    u64 c = (f->coeffs[i] == BI_ZERO) ? BI_ZERO : bi_mul(pool, f->coeffs[i], spow);
    if (c == BI_OOM) {
      return 0ULL;
    }
    out->coeffs[i] = c;
    if (i + 1ULL < len) {
      spow = bi_mul(pool, spow, scale);
      if (spow == BI_OOM) {
        return 0ULL;
      }
    }
    i = i + 1ULL;
  }
  out->length = len;
  return fmpz_poly_primitive_part(ctx, out, out);
}

/* Fill integer companion matrix C_P (den == BI_ONE) for monic integer poly P. */
u64 qqbar_fill_companion(BiPool *pool, fmpq_mat_t *mat, const fmpz_poly_t *monic) {
  u64 d = monic->length - 1ULL;
  fmpq_mat_zero(mat);
  u64 i = 0ULL;
  while (i + 1ULL < d) {
    mat->entries[i * d + (i + 1ULL)].num = BI_ONE;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < d) {
    u64 c = monic->coeffs[j];
    if (c != BI_ZERO) {
      u64 nc = bi_neg(pool, c);
      if (nc == BI_OOM) {
        return 0ULL;
      }
      mat->entries[(d - 1ULL) * d + j].num = nc;
    }
    j = j + 1ULL;
  }
  return 1ULL;
}

/* Compute squarefree radical rad = prim(rz / gcd(rz, rz')) from integer charpoly cp. */
u64 qqbar_charpoly_to_rz_rad(FlintPolyCtx *ctx, fmpz_poly_t *rz, fmpz_poly_t *rad,
                             const fmpq_poly_t *cp) {
  FlintArena *arena = ctx->arena;
  u64 len = cp->length;
  u64 i = 0ULL;
  while (i < len) {
    rz->coeffs[i] = cp->coeffs[i];
    i = i + 1ULL;
  }
  rz->length = len;
  u64 saved_top = arena->top;
  fmpz_poly_t *dp = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *gg = qqbar_alloc_zp(arena, len);
  u64 ok = 0ULL;
  if ((u64)dp != 0ULL && (u64)gg != 0ULL &&
      fmpz_poly_derivative(ctx, dp, rz) != 0ULL &&
      fmpz_poly_gcd(ctx, gg, rz, dp) != 0ULL &&
      fmpz_poly_divexact(ctx, rad, rz, gg) != 0ULL &&
      fmpz_poly_primitive_part(ctx, rad, rad) != 0ULL) {
    ok = 1ULL;
  }
  arena->top = saved_top;
  return ok;
}

/* Upstream src/qqbar/pow_ui.c: exact x^e via d x d integer companion matrix powering C_P^e. */
u64 qqbar_pow_ui(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, ulong e) {
  if (e == 0ULL || qqbar_is_one(x) != 0ULL) {
    return qqbar_one(ctx, res);
  }
  if (e == 1ULL) {
    return qqbar_set(ctx, res, x);
  }
  if (qqbar_is_zero(x) != 0ULL) {
    return qqbar_zero(ctx, res);
  }
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  if (x->poly.length == 2ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    BigRat *r = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
    u64 ok = 0ULL;
    if ((u64)r != 0ULL && qqbar_get_fmpq(ctx, r, x) != 0ULL) {
      u64 pn = fmpz_poly_pow_bi(pool, r->num, e);
      u64 pd = fmpz_poly_pow_bi(pool, r->den, e);
      if (pn != BI_OOM && pd != BI_OOM && br_normalize(pool, r, pn, pd) != 0ULL) {
        ok = qqbar_set_fmpq(ctx, res, r);
      }
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
    return ok;
  }
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  u64 d = x->poly.length - 1ULL;
  u64 sc = qqbar_poly_smart_scale(ctx->poly, &x->poly);
  u64 scale_e = (sc == BI_OOM) ? BI_OOM : fmpz_poly_pow_bi(pool, sc, e);
  fmpz_poly_t *mp = qqbar_alloc_zp(arena, d + 1ULL);
  fmpz_poly_t *rz = qqbar_alloc_zp(arena, d + 1ULL);
  fmpz_poly_t *rad = qqbar_alloc_zp(arena, d + 1ULL);
  fmpz_poly_t *uf = qqbar_alloc_zp(arena, d + 1ULL);
  fmpq_poly_t *cp = qqbar_alloc_qp(arena, d + 1ULL);
  fmpq_mat_t *mc = (fmpq_mat_t *)fmpz_poly_arena_alloc(arena, 2ULL * sizeof(fmpq_mat_t));
  BigRat *eb = (BigRat *)fmpz_poly_arena_alloc(arena, 2ULL * d * d * sizeof(BigRat));
  u64 ok = 0ULL;
  if (scale_e != BI_OOM && (u64)mp != 0ULL && (u64)rz != 0ULL && (u64)rad != 0ULL &&
      (u64)uf != 0ULL && (u64)cp != 0ULL && (u64)mc != 0ULL && (u64)eb != 0ULL) {
    mc[0ULL].entries = eb;
    mc[0ULL].r = d;
    mc[0ULL].c = d;
    mc[1ULL].entries = eb + d * d;
    mc[1ULL].r = d;
    mc[1ULL].c = d;
    if (qqbar_poly_make_monic_scaled(ctx->poly, mp, &x->poly, sc) != 0ULL &&
        qqbar_fill_companion(pool, mc, mp) != 0ULL) {
      fmpq_mat_one(mc + 1);
      ulong cur_e = e;
      ok = 1ULL;
      while (cur_e != 0ULL && ok != 0ULL) {
        if ((cur_e & 1ULL) != 0ULL && fmpq_mat_mul(ctx->poly, mc + 1, mc + 1, mc) == 0ULL) {
          ok = 0ULL;
        }
        cur_e = cur_e >> 1ULL;
        if (cur_e != 0ULL && ok != 0ULL && fmpq_mat_mul(ctx->poly, mc, mc, mc) == 0ULL) {
          ok = 0ULL;
        }
      }
      if (ok != 0ULL && (fmpq_mat_charpoly(ctx->poly, cp, mc + 1) == 0ULL ||
                         qqbar_charpoly_to_rz_rad(ctx->poly, rz, rad, cp) == 0ULL)) {
        ok = 0ULL;
      }
    }
  }
  if (ok != 0ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 4ULL * sizeof(acb_t));
    arb_t *sc_arb = (arb_t *)arb_ctx_alloc(ac, sizeof(arb_t));
    ok = 0ULL;
    if ((u64)zw != 0ULL && (u64)sc_arb != 0ULL && arb_set_fmpz(sc_arb, scale_e) != 0ULL) {
      acb_set(zw, &x->enclosure);
      u64 extra = qqbar_poly_max_bits(pool, rad) + 2ULL * rad->length + 32ULL;
      ulong prec = QQBAR_DEFAULT_PREC;
      while (prec <= QQBAR_MAX_PREC) {
        ulong wp = qqbar_clamp_prec(prec + extra);
        if (acb_pow_ui(ac, zw + 1, zw, e, wp) == 0ULL ||
            acb_mul_arb(ac, zw + 2, zw + 1, sc_arb, wp) == 0ULL) {
          break;
        }
        if (qqbar_eval_poly_deriv_acb(ac, zw + 3, rad, zw + 2, wp) != 0ULL &&
            acb_contains_zero(pool, zw + 3) == 0ULL) {
          ok = 1ULL;
          break;
        }
        if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL) {
          break;
        }
        prec = prec * 2ULL;
      }
      if (ok != 0ULL) {
        ok = (qqbar_select_sqfree_factor(ctx, uf, zw + 2, rz) != 0ULL &&
              qqbar_poly_unscale(ctx->poly, uf, uf, scale_e) != 0ULL) ? 1ULL : 0ULL;
      }
      if (ok != 0ULL) {
        acb_set(&res->enclosure, zw + 1);
      }
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
  }
  if (ok == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  return (qqbar_poly_commit(ctx, &res->poly, uf, saved_top) != 0ULL)
           ? qqbar_simplify_poly(ctx, res) : 0ULL;
}

/* Fast path: algebraic alg + rational r = p/q via Horner shift q^d * P(u - p/q). */
u64 qqbar_add_rat(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *alg, const BigRat *r) {
  if (r->num == BI_ZERO) {
    return qqbar_set(ctx, res, alg);
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  u64 len = alg->poly.length;
  fmpz_poly_t *lin = qqbar_alloc_zp(arena, 2ULL);
  fmpz_poly_t *acc = qqbar_alloc_zp(arena, len);
  fmpz_poly_t *term = qqbar_alloc_zp(arena, 1ULL);
  u64 np = bi_neg(pool, r->num);
  u64 ok = ((u64)lin != 0ULL && (u64)acc != 0ULL && (u64)term != 0ULL && np != BI_OOM)
             ? 1ULL : 0ULL;
  if (ok != 0ULL) {
    lin->coeffs[0ULL] = np;
    lin->coeffs[1ULL] = r->den;
    lin->length = 2ULL;
    acc->coeffs[0ULL] = alg->poly.coeffs[len - 1ULL];
    acc->length = 1ULL;
    u64 qpow = BI_ONE;
    u64 k = len - 1ULL;
    while (k > 0ULL && ok != 0ULL) {
      k = k - 1ULL;
      qpow = bi_mul(pool, qpow, r->den);
      if (qpow == BI_OOM || fmpz_poly_mul(ctx->poly, acc, acc, lin) == 0ULL) {
        ok = 0ULL;
      } else if (alg->poly.coeffs[k] != BI_ZERO) {
        u64 c = bi_mul(pool, alg->poly.coeffs[k], qpow);
        term->coeffs[0ULL] = c;
        term->length = 1ULL;
        if (c == BI_OOM || fmpz_poly_add(ctx->poly, acc, acc, term) == 0ULL) {
          ok = 0ULL;
        }
      }
    }
    if (ok != 0ULL) {
      ok = fmpz_poly_primitive_part(ctx->poly, acc, acc);
    }
  }
  if (ok != 0ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    acb_t *zr = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
    ok = ((u64)zr != 0ULL &&
          acb_set_fmpq(ac, zr, r, QQBAR_DEFAULT_PREC + 16ULL) != 0ULL &&
          acb_add(ac, &res->enclosure, &alg->enclosure, zr, QQBAR_DEFAULT_PREC) != 0ULL)
           ? 1ULL : 0ULL;
    ac->scratch = s0;
    ac->scratch_cap = c0;
  }
  if (ok == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  return (qqbar_poly_commit(ctx, &res->poly, acc, saved_top) != 0ULL)
           ? qqbar_refine_enclosure(ac, &res->enclosure, &res->poly, QQBAR_DEFAULT_PREC) : 0ULL;
}

/* Fast path: algebraic alg * rational r = p/q (p != 0) via p^d * P((q/p) * u). */
u64 qqbar_mul_rat(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *alg, const BigRat *r) {
  if (r->num == BI_ZERO) {
    return qqbar_zero(ctx, res);
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  u64 len = alg->poly.length;
  u64 deg = len - 1ULL;
  fmpz_poly_t *out = qqbar_alloc_zp(arena, len);
  u64 ok = ((u64)out != 0ULL) ? 1ULL : 0ULL;
  u64 i = 0ULL;
  while (i < len && ok != 0ULL) {
    u64 ai = alg->poly.coeffs[i];
    if (ai == BI_ZERO) {
      out->coeffs[i] = BI_ZERO;
    } else {
      u64 qi = fmpz_poly_pow_bi(pool, r->den, i);
      u64 pi = fmpz_poly_pow_bi(pool, r->num, deg - i);
      u64 c1 = (qi == BI_OOM || pi == BI_OOM) ? BI_OOM : bi_mul(pool, qi, pi);
      u64 c2 = (c1 == BI_OOM) ? BI_OOM : bi_mul(pool, ai, c1);
      if (c2 == BI_OOM) {
        ok = 0ULL;
      } else {
        out->coeffs[i] = c2;
      }
    }
    i = i + 1ULL;
  }
  if (ok != 0ULL) {
    out->length = len;
    ok = fmpz_poly_primitive_part(ctx->poly, out, out);
  }
  if (ok != 0ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    arb_t *rr = (arb_t *)arb_ctx_alloc(ac, sizeof(arb_t));
    ok = ((u64)rr != 0ULL &&
          arb_set_fmpq(ac, rr, r, QQBAR_DEFAULT_PREC + 16ULL) != 0ULL &&
          acb_mul_arb(ac, &res->enclosure, &alg->enclosure, rr, QQBAR_DEFAULT_PREC) != 0ULL)
           ? 1ULL : 0ULL;
    ac->scratch = s0;
    ac->scratch_cap = c0;
  }
  if (ok == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  return (qqbar_poly_commit(ctx, &res->poly, out, saved_top) != 0ULL)
           ? qqbar_refine_enclosure(ac, &res->enclosure, &res->poly, QQBAR_DEFAULT_PREC) : 0ULL;
}

/* Fill Kronecker sum (is_mul == 0) or product (is_mul == 1) of integer companion matrices. */
u64 qqbar_fill_kronecker(BiPool *pool, fmpq_mat_t *M, const fmpq_mat_t *ca,
                         const fmpq_mat_t *cb, ulong is_mul) {
  u64 m = ca->r;
  u64 n = cb->r;
  u64 mn = m * n;
  fmpq_mat_zero(M);
  u64 i1 = 0ULL;
  while (i1 < m) {
    u64 j1 = 0ULL;
    while (j1 < m) {
      u64 a_val = ca->entries[i1 * m + j1].num;
      u64 i2 = 0ULL;
      while (i2 < n) {
        u64 j2 = 0ULL;
        while (j2 < n) {
          u64 b_val = cb->entries[i2 * n + j2].num;
          u64 idx = (i1 * n + i2) * mn + (j1 * n + j2);
          if (is_mul != 0ULL) {
            if (a_val != BI_ZERO && b_val != BI_ZERO) {
              u64 pr = bi_mul(pool, a_val, b_val);
              if (pr == BI_OOM) {
                return 0ULL;
              }
              M->entries[idx].num = pr;
            }
          } else {
            u64 v = (i2 == j2) ? a_val : BI_ZERO;
            if (i1 == j1 && b_val != BI_ZERO) {
              v = (v == BI_ZERO) ? b_val : bi_add(pool, v, b_val);
              if (v == BI_OOM) {
                return 0ULL;
              }
            }
            if (v != BI_ZERO) {
              M->entries[idx].num = v;
            }
          }
          j2 = j2 + 1ULL;
        }
        i2 = i2 + 1ULL;
      }
      j1 = j1 + 1ULL;
    }
    i1 = i1 + 1ULL;
  }
  return 1ULL;
}

/* General composed sum (is_mul == 0) / product (is_mul == 1) via integer companion Kronecker. */
u64 qqbar_composed_op(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x,
                      const qqbar_t *y, ulong is_mul) {
  u64 m = x->poly.length - 1ULL;
  u64 n = y->poly.length - 1ULL;
  if (m == 0ULL || n == 0ULL || m > 64ULL || n > 64ULL || m * n > 256ULL) {
    return 0ULL;
  }
  u64 mn = m * n;
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  u64 cx = qqbar_poly_smart_scale(ctx->poly, &x->poly);
  u64 cy = qqbar_poly_smart_scale(ctx->poly, &y->poly);
  u64 scale_res = BI_OOM;
  u64 sx = cx;
  u64 sy = cy;
  if (cx != BI_OOM && cy != BI_OOM) {
    if (is_mul != 0ULL) {
      scale_res = bi_mul(pool, cx, cy);
    } else {
      u64 g = bi_gcd(pool, cx, cy);
      u64 qx = (g == BI_OOM) ? BI_OOM : bi_divmod(pool, cx, g, (u64 *)0ULL);
      scale_res = (qx == BI_OOM) ? BI_OOM : bi_mul(pool, qx, cy);
      sx = scale_res;
      sy = scale_res;
    }
  }
  fmpz_poly_t *pa = qqbar_alloc_zp(arena, m + 1ULL);
  fmpz_poly_t *pb = qqbar_alloc_zp(arena, n + 1ULL);
  fmpz_poly_t *rz = qqbar_alloc_zp(arena, mn + 1ULL);
  fmpz_poly_t *rad = qqbar_alloc_zp(arena, mn + 1ULL);
  fmpz_poly_t *uf = qqbar_alloc_zp(arena, mn + 1ULL);
  fmpq_poly_t *cp = qqbar_alloc_qp(arena, mn + 1ULL);
  fmpq_mat_t *mats = (fmpq_mat_t *)fmpz_poly_arena_alloc(arena, 3ULL * sizeof(fmpq_mat_t));
  BigRat *eb = (BigRat *)fmpz_poly_arena_alloc(arena, (m * m + n * n + mn * mn) * sizeof(BigRat));
  u64 ok = 0ULL;
  if (scale_res != BI_OOM && (u64)pa != 0ULL && (u64)pb != 0ULL && (u64)rz != 0ULL &&
      (u64)rad != 0ULL && (u64)uf != 0ULL && (u64)cp != 0ULL &&
      (u64)mats != 0ULL && (u64)eb != 0ULL) {
    mats[0ULL].entries = eb;
    mats[0ULL].r = m;
    mats[0ULL].c = m;
    mats[1ULL].entries = eb + m * m;
    mats[1ULL].r = n;
    mats[1ULL].c = n;
    mats[2ULL].entries = eb + m * m + n * n;
    mats[2ULL].r = mn;
    mats[2ULL].c = mn;
    if (qqbar_poly_make_monic_scaled(ctx->poly, pa, &x->poly, sx) != 0ULL &&
        qqbar_poly_make_monic_scaled(ctx->poly, pb, &y->poly, sy) != 0ULL &&
        qqbar_fill_companion(pool, mats, pa) != 0ULL &&
        qqbar_fill_companion(pool, mats + 1, pb) != 0ULL &&
        qqbar_fill_kronecker(pool, mats + 2, mats, mats + 1, is_mul) != 0ULL &&
        fmpq_mat_charpoly(ctx->poly, cp, mats + 2) != 0ULL &&
        qqbar_charpoly_to_rz_rad(ctx->poly, rz, rad, cp) != 0ULL) {
      ok = 1ULL;
    }
  }
  if (ok != 0ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 5ULL * sizeof(acb_t));
    arb_t *sc_arb = (arb_t *)arb_ctx_alloc(ac, sizeof(arb_t));
    ok = 0ULL;
    if ((u64)zw != 0ULL && (u64)sc_arb != 0ULL && arb_set_fmpz(sc_arb, scale_res) != 0ULL) {
      acb_set(zw, &x->enclosure);
      acb_set(zw + 1, &y->enclosure);
      u64 extra = qqbar_poly_max_bits(pool, rad) + 2ULL * rad->length + 32ULL;
      ulong prec = QQBAR_DEFAULT_PREC;
      while (prec <= QQBAR_MAX_PREC) {
        ulong wp = qqbar_clamp_prec(prec + extra);
        u64 op_ok = (is_mul != 0ULL) ? acb_mul(ac, zw + 2, zw, zw + 1, wp)
                                     : acb_add(ac, zw + 2, zw, zw + 1, wp);
        if (op_ok == 0ULL || acb_mul_arb(ac, zw + 3, zw + 2, sc_arb, wp) == 0ULL) {
          break;
        }
        if (qqbar_eval_poly_deriv_acb(ac, zw + 4, rad, zw + 3, wp) != 0ULL &&
            acb_contains_zero(pool, zw + 4) == 0ULL) {
          ok = 1ULL;
          break;
        }
        if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL ||
            qqbar_refine_enclosure(ac, zw + 1, &y->poly, prec) == 0ULL) {
          break;
        }
        prec = prec * 2ULL;
      }
      if (ok != 0ULL) {
        ok = (qqbar_select_sqfree_factor(ctx, uf, zw + 3, rz) != 0ULL &&
              qqbar_poly_unscale(ctx->poly, uf, uf, scale_res) != 0ULL) ? 1ULL : 0ULL;
      }
      if (ok != 0ULL) {
        acb_set(&res->enclosure, zw + 2);
      }
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
  }
  if (ok == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  return (qqbar_poly_commit(ctx, &res->poly, uf, saved_top) != 0ULL)
           ? qqbar_simplify_poly(ctx, res) : 0ULL;
}

/* Dispatch helper for qqbar_add (is_mul == 0) and qqbar_mul (is_mul == 1). */
u64 qqbar_binop(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x,
                const qqbar_t *y, ulong is_mul) {
  ArbCtx *ac = ctx->arb;
  if (x->poly.length == 2ULL && y->poly.length == 2ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    BigRat *rw = (BigRat *)arb_ctx_alloc(ac, 3ULL * sizeof(BigRat));
    u64 ok = 0ULL;
    if ((u64)rw != 0ULL && qqbar_get_fmpq(ctx, rw, x) != 0ULL &&
        qqbar_get_fmpq(ctx, rw + 1, y) != 0ULL) {
      u64 bop = (is_mul != 0ULL) ? br_mul(ctx->poly->pool, rw + 2, rw, rw + 1)
                                 : br_add(ctx->poly->pool, rw + 2, rw, rw + 1);
      if (bop != 0ULL) {
        ok = qqbar_set_fmpq(ctx, res, rw + 2);
      }
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
    return ok;
  }
  if (x->poly.length == 2ULL || y->poly.length == 2ULL) {
    const qqbar_t *rq = (x->poly.length == 2ULL) ? x : y;
    const qqbar_t *aq = (x->poly.length == 2ULL) ? y : x;
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    BigRat *r = (BigRat *)arb_ctx_alloc(ac, sizeof(BigRat));
    u64 ok = 0ULL;
    if ((u64)r != 0ULL && qqbar_get_fmpq(ctx, r, rq) != 0ULL) {
      ok = (is_mul != 0ULL) ? qqbar_mul_rat(ctx, res, aq, r) : qqbar_add_rat(ctx, res, aq, r);
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
    return ok;
  }
  return qqbar_composed_op(ctx, res, x, y, is_mul);
}

/* Upstream src/qqbar/add.c (aliasing-safe). */
u64 qqbar_add(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y) {
  if (qqbar_is_zero(x) != 0ULL) {
    return qqbar_set(ctx, res, y);
  }
  if (qqbar_is_zero(y) != 0ULL) {
    return qqbar_set(ctx, res, x);
  }
  return qqbar_binop(ctx, res, x, y, 0ULL);
}

/* Upstream src/qqbar/mul.c (aliasing-safe). */
u64 qqbar_mul(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y) {
  if (qqbar_is_zero(x) != 0ULL || qqbar_is_zero(y) != 0ULL) {
    return qqbar_zero(ctx, res);
  }
  if (qqbar_is_one(x) != 0ULL) {
    return qqbar_set(ctx, res, y);
  }
  if (qqbar_is_one(y) != 0ULL) {
    return qqbar_set(ctx, res, x);
  }
  if (x == y) {
    return qqbar_pow_ui(ctx, res, x, 2ULL);
  }
  return qqbar_binop(ctx, res, x, y, 1ULL);
}

/* Helper: run op_tag (0: x + (-y), 1: x * inv(y), 2: x * conj(x)) in arena and commit. */
u64 qqbar_derived_binop(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x,
                        const qqbar_t *y, ulong op_tag) {
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 2ULL * sizeof(qqbar_t));
  if ((u64)t == 0ULL) {
    return 0ULL;
  }
  qqbar_init(t);
  qqbar_init(t + 1);
  u64 uok = 0ULL;
  if (op_tag == 0ULL) {
    uok = qqbar_neg(ctx, t, y);
  } else if (op_tag == 1ULL) {
    uok = qqbar_inv(ctx, t, y);
  } else {
    uok = qqbar_conj(ctx, t, x);
  }
  u64 bok = (uok != 0ULL) ? ((op_tag == 0ULL) ? qqbar_add(ctx, t + 1, x, t)
                                              : qqbar_mul(ctx, t + 1, x, t)) : 0ULL;
  if (bok == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (op_tag == 2ULL) {
    arb_zero(&t[1ULL].enclosure.imag);
  }
  acb_set(&res->enclosure, &t[1ULL].enclosure);
  return qqbar_poly_commit(ctx, &res->poly, &t[1ULL].poly, saved_top);
}

/* Upstream src/qqbar/sub.c (aliasing-safe). */
u64 qqbar_sub(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y) {
  if (x == y) {
    return qqbar_zero(ctx, res);
  }
  if (qqbar_is_zero(y) != 0ULL) {
    return qqbar_set(ctx, res, x);
  }
  if (qqbar_is_zero(x) != 0ULL) {
    return qqbar_neg(ctx, res, y);
  }
  return qqbar_derived_binop(ctx, res, x, y, 0ULL);
}

/* Upstream src/qqbar/div.c (aliasing-safe). */
u64 qqbar_div(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x, const qqbar_t *y) {
  if (qqbar_is_zero(y) != 0ULL) {
    return 0ULL;
  }
  if (qqbar_is_zero(x) != 0ULL) {
    return qqbar_zero(ctx, res);
  }
  if (x == y) {
    return qqbar_one(ctx, res);
  }
  return qqbar_derived_binop(ctx, res, x, y, 1ULL);
}

/* Upstream src/qqbar/abs2.c: exact squared modulus |x|^2 = x * conj(x). */
u64 qqbar_abs2(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  if (qqbar_is_real(ctx, x) != 0ULL) {
    return qqbar_pow_ui(ctx, res, x, 2ULL);
  }
  return qqbar_derived_binop(ctx, res, x, x, 2ULL);
}

/* Upstream src/qqbar/abs.c: exact Euclidean modulus |x| = sqrt(|x|^2). */
u64 qqbar_abs(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x) {
  if (qqbar_is_zero(x) != 0ULL) {
    return qqbar_zero(ctx, res);
  }
  if (qqbar_is_real(ctx, x) != 0ULL) {
    ArbCtx *ac = ctx->arb;
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    acb_t *zx = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
    u64 ok = 0ULL;
    ulong is_neg = 0ULL;
    if ((u64)zx != 0ULL) {
      acb_set(zx, &x->enclosure);
      ulong prec = QQBAR_DEFAULT_PREC;
      ok = 1ULL;
      while (arb_contains_zero(ac->pool, &zx->real) != 0ULL && prec <= QQBAR_MAX_PREC) {
        if (qqbar_refine_enclosure(ac, zx, &x->poly, prec) == 0ULL) {
          ok = 0ULL;
          break;
        }
        prec = prec * 2ULL;
      }
      is_neg = arb_is_negative(ac->pool, &zx->real);
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
    if (ok == 0ULL) {
      return 0ULL;
    }
    return (is_neg != 0ULL) ? qqbar_neg(ctx, res, x) : qqbar_set(ctx, res, x);
  }
  return (qqbar_abs2(ctx, res, x) != 0ULL) ? qqbar_sqrt(ctx, res, res) : 0ULL;
}

/* ===== Layer 7: Exact Real/Imaginary Order & Upstream Root Order ===== */

ulong qqbar_part_equal_exact(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y, ulong is_im) {
  FlintArena *arena = ctx->poly->arena;
  u64 saved_top = arena->top;
  qqbar_t *t = (qqbar_t *)fmpz_poly_arena_alloc(arena, 4ULL * sizeof(qqbar_t));
  ulong eq = 0ULL;
  if ((u64)t != 0ULL) {
    qqbar_init(t);
    qqbar_init(t + 1);
    qqbar_init(t + 2);
    qqbar_init(t + 3);
    if (qqbar_conj(ctx, t, x) != 0ULL && qqbar_conj(ctx, t + 1, y) != 0ULL) {
      u64 ok1 = (is_im == 0ULL) ? qqbar_add(ctx, t + 2, x, t) : qqbar_sub(ctx, t + 2, x, t);
      u64 ok2 = (is_im == 0ULL) ? qqbar_add(ctx, t + 3, y, t + 1)
                                : qqbar_sub(ctx, t + 3, y, t + 1);
      if (ok1 != 0ULL && ok2 != 0ULL) {
        eq = qqbar_equal(ctx, t + 2, t + 3);
      }
    }
  }
  arena->top = saved_top;
  return eq;
}

/* Exact comparison of Re (is_im == 0) or Im (is_im == 1) parts (-1, 0, +1). */
i64 qqbar_cmp_part(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y, ulong is_im) {
  ArbCtx *ac = ctx->arb;
  const arb_t *ax = (is_im == 0ULL) ? &x->enclosure.real : &x->enclosure.imag;
  const arb_t *ay = (is_im == 0ULL) ? &y->enclosure.real : &y->enclosure.imag;
  if (arb_lt(ac, ax, ay) != 0ULL) {
    return -1;
  }
  if (arb_gt(ac, ax, ay) != 0ULL) {
    return 1;
  }
  if (is_im != 0ULL && qqbar_is_real(ctx, x) != 0ULL && qqbar_is_real(ctx, y) != 0ULL) {
    return 0;
  }
  if (qqbar_equal(ctx, x, y) != 0ULL) {
    return 0;
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(acb_t));
  i64 cmp = 0;
  if ((u64)zw != 0ULL) {
    acb_set(zw, &x->enclosure);
    acb_set(zw + 1, &y->enclosure);
    ulong checked_eq = 0ULL;
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL ||
          qqbar_refine_enclosure(ac, zw + 1, &y->poly, prec) == 0ULL) {
        break;
      }
      arb_t *px = (is_im == 0ULL) ? &zw[0ULL].real : &zw[0ULL].imag;
      arb_t *py = (is_im == 0ULL) ? &zw[1ULL].real : &zw[1ULL].imag;
      if (arb_lt(ac, px, py) != 0ULL) {
        cmp = -1;
        break;
      }
      if (arb_gt(ac, px, py) != 0ULL) {
        cmp = 1;
        break;
      }
      if (checked_eq == 0ULL && prec >= 256ULL) {
        checked_eq = 1ULL;
        if (is_im != 0ULL || qqbar_is_real(ctx, x) == 0ULL || qqbar_is_real(ctx, y) == 0ULL) {
          if (qqbar_part_equal_exact(ctx, x, y, is_im) != 0ULL) {
            cmp = 0;
            break;
          }
        }
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return cmp;
}

/* Upstream src/qqbar/cmp_re.c. */
i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  return qqbar_cmp_part(ctx, x, y, 0ULL);
}

/* Upstream src/qqbar/cmp_im.c. */
i64 qqbar_cmp_im(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  return qqbar_cmp_part(ctx, x, y, 1ULL);
}
"

/-- Self-contained `qqbar` core + `arb`/`acb` + `fmpz_poly`/`fmpq_poly`/`fmpq_mat`
+ `Std.BigNum` QBE module (`0` externs, `0` exits, strictly acyclic). -/
def flintQqbarMod : Module :=
  ⟨bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
    flintFmpzPoly_fns ++ flintFmpqPoly_fns ++ flintFmpqMat_fns ++ flintQqbar_fns, [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.Qqbar
