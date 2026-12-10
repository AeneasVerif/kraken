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
public import LeanQbe.T.Examples.Flint.Src.Qqbar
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
# FLINT `qqbar` Certified Polynomial Root Isolation (`Flint/Src/QqbarRoots.lean`)

High-fidelity port of upstream FLINT 3 `src/qqbar/roots_fmpq_poly.c` and `hilbert_matrix.c`
root isolation on top of `Flint/Src/Qqbar.lean`:
* `qqbar_roots_fmpq_poly_real_cert`: Sturm sequence via `fmpq_poly_rem` + exact power-of-two
  Cauchy bound + iterative exact rational bisection producing strictly disjoint IVT
  sign-change intervals `P(lo) * P(hi) < 0` (`QqbarIsoInterval`) and refined `qqbar_t` roots
* `qqbar_roots_fmpq_poly`: isolates ALL `deg(p_sf)` real and complex roots via certified Sturm
  real isolation + Aberth-Ehrlich + Krawczyk/pairwise-disjoint certification, deterministically
  sorted in upstream FLINT `qqbar_cmp_root_order`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack arrays/`&local`, `<= 5` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.QqbarRoots

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintQqbarRoots "
#include \"flint_qqbar_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);

extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 br_from_i64(BiPool *pool, BigRat *out, i64 x);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);

extern void mag_zero(mag_t *x);
extern void mag_max(mag_t *z, const mag_t *x, const mag_t *y);

extern u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes);
extern u64 arf_bi_bitlen(BiPool *pool, u64 a);
extern u64 arf_bi_shl(BiPool *pool, u64 a, u64 shift);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);

extern void arb_zero(arb_t *x);
extern u64 arb_set_si(BiPool *pool, arb_t *res, slong v);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_div_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_sin_cos(ArbCtx *ctx, arb_t *s_out, arb_t *c_out, const arb_t *x, ulong prec);

extern void acb_zero(acb_t *z);
extern void acb_one(acb_t *z);
extern void acb_set(acb_t *res, const acb_t *z);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern ulong acb_is_zero(const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern u64 acb_add(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_sub(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_inv(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);

extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpz_poly_fit_length(FlintArena *arena, fmpz_poly_t *p, u64 len);
extern void fmpz_poly_normalise(fmpz_poly_t *p);
extern u64 fmpz_poly_set(FlintArena *arena, fmpz_poly_t *res, const fmpz_poly_t *a);
extern u64 fmpz_poly_scalar_divexact_fmpz(FlintPolyCtx *ctx, fmpz_poly_t *res,
                                          const fmpz_poly_t *a, u64 c);
extern u64 fmpz_poly_content(BiPool *pool, const fmpz_poly_t *p);
extern u64 fmpz_poly_primitive_part(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_divexact(FlintPolyCtx *ctx, fmpz_poly_t *q,
                              const fmpz_poly_t *a, const fmpz_poly_t *b);
extern u64 fmpz_poly_evaluate_fmpq(BiPool *pool, BigRat *res,
                                   const fmpz_poly_t *p, const BigRat *x);

extern u64 fmpq_poly_neg(FlintPolyCtx *ctx, fmpq_poly_t *res, const fmpq_poly_t *a);
extern u64 fmpq_poly_rem(FlintPolyCtx *ctx, fmpq_poly_t *r,
                         const fmpq_poly_t *a, const fmpq_poly_t *b);

extern fmpz_poly_t *qqbar_alloc_zp(FlintArena *arena, u64 cap);
extern fmpq_poly_t *qqbar_alloc_qp(FlintArena *arena, u64 cap);
extern u64 qqbar_arb_hull(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 qqbar_eval_poly_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                               const acb_t *z, ulong prec);
extern u64 qqbar_eval_poly_deriv_acb(ArbCtx *ctx, acb_t *res, const fmpz_poly_t *p,
                                     const acb_t *z, ulong prec);
extern u64 qqbar_poly_max_bits(BiPool *pool, const fmpz_poly_t *p);
extern u64 qqbar_krawczyk_cert(ArbCtx *ctx, acb_t *box_out, const fmpz_poly_t *p,
                               const acb_t *pt, ulong prec);
extern u64 qqbar_refine_enclosure(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p, ulong prec);
extern void qqbar_init(qqbar_t *x);
extern u64 qqbar_set_fmpq(QqbarCtx *ctx, qqbar_t *res, const BigRat *q);
extern ulong qqbar_poly_cert_real(ArbCtx *ctx, acb_t *z, const fmpz_poly_t *p);
extern ulong qqbar_is_real(QqbarCtx *ctx, const qqbar_t *x);
extern u64 qqbar_simplify_poly(QqbarCtx *ctx, qqbar_t *x);
extern ulong qqbar_equal(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern u64 qqbar_conj(QqbarCtx *ctx, qqbar_t *res, const qqbar_t *x);
extern i64 qqbar_cmp_re(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);
extern i64 qqbar_cmp_im(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y);

/* Upstream src/qqbar/cmp_root_order.c: real first (desc), then non-real (Re desc, |Im| asc). */
i64 qqbar_cmp_root_order(QqbarCtx *ctx, const qqbar_t *x, const qqbar_t *y) {
  ulong rx = qqbar_is_real(ctx, x);
  ulong ry = qqbar_is_real(ctx, y);
  if (rx != ry) {
    return (rx != 0ULL) ? -1 : 1;
  }
  i64 cr = qqbar_cmp_re(ctx, x, y);
  if (cr != 0) {
    return 0 - cr;
  }
  if (rx != 0ULL) {
    return 0;
  }
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(acb_t));
  arb_t *aw = (arb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(arb_t));
  i64 cmp_abs_im = 0;
  if ((u64)zw != 0ULL && (u64)aw != 0ULL) {
    acb_set(zw, &x->enclosure);
    acb_set(zw + 1, &y->enclosure);
    ulong prec = QQBAR_DEFAULT_PREC;
    while (prec <= QQBAR_MAX_PREC) {
      if (arb_abs(ac->pool, aw, &zw[0ULL].imag) == 0ULL ||
          arb_abs(ac->pool, aw + 1, &zw[1ULL].imag) == 0ULL) {
        break;
      }
      if (arb_lt(ac, aw, aw + 1) != 0ULL) {
        cmp_abs_im = -1;
        break;
      }
      if (arb_gt(ac, aw, aw + 1) != 0ULL) {
        cmp_abs_im = 1;
        break;
      }
      if (prec >= 256ULL) {
        FlintArena *arena = ctx->poly->arena;
        u64 saved_top = arena->top;
        qqbar_t *cy = (qqbar_t *)fmpz_poly_arena_alloc(arena, sizeof(qqbar_t));
        ulong is_conj = 0ULL;
        if ((u64)cy != 0ULL) {
          qqbar_init(cy);
          if (qqbar_conj(ctx, cy, y) != 0ULL && qqbar_equal(ctx, x, cy) != 0ULL) {
            is_conj = 1ULL;
          }
        }
        arena->top = saved_top;
        if (is_conj != 0ULL) {
          break;
        }
      }
      if (qqbar_refine_enclosure(ac, zw, &x->poly, prec) == 0ULL ||
          qqbar_refine_enclosure(ac, zw + 1, &y->poly, prec) == 0ULL) {
        break;
      }
      prec = prec * 2ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return (cmp_abs_im != 0) ? cmp_abs_im : (0 - qqbar_cmp_im(ctx, x, y));
}

/* Convert nonzero fmpq_poly_t p into its primitive squarefree integer part (lc > 0). */
u64 qqbar_fmpq_poly_to_sqfree_z(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpq_poly_t *p) {
  if (p->length == 0ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->arena;
  u64 len = p->length;
  if (fmpz_poly_fit_length(arena, out, len) == 0ULL) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    out->coeffs[i] = p->coeffs[i];
    i = i + 1ULL;
  }
  out->length = len;
  fmpz_poly_normalise(out);
  if (out->length <= 1ULL) {
    return 1ULL;
  }
  if (fmpz_poly_primitive_part(ctx, out, out) == 0ULL) {
    return 0ULL;
  }
  u64 saved_top = arena->top;
  fmpz_poly_t *dp = qqbar_alloc_zp(arena, out->length);
  fmpz_poly_t *g = qqbar_alloc_zp(arena, out->length);
  u64 ok = 0ULL;
  if ((u64)dp != 0ULL && (u64)g != 0ULL &&
      fmpz_poly_derivative(ctx, dp, out) != 0ULL &&
      fmpz_poly_gcd(ctx, g, out, dp) != 0ULL &&
      fmpz_poly_primitive_part(ctx, g, g) != 0ULL) {
    ok = (g->length > 1ULL)
           ? ((fmpz_poly_divexact(ctx, out, out, g) != 0ULL &&
               fmpz_poly_primitive_part(ctx, out, out) != 0ULL) ? 1ULL : 0ULL)
           : 1ULL;
  }
  arena->top = saved_top;
  return ok;
}

/* Exact power-of-two Cauchy root bound B = 2^s > 1 + max_{k < d} |a_k| / a_d. */
u64 qqbar_cauchy_bound_pow2(BiPool *pool, const fmpz_poly_t *p) {
  u64 deg = p->length - 1ULL;
  u64 lc = p->coeffs[deg];
  u64 mx = BI_ZERO;
  u64 i = 0ULL;
  while (i < deg) {
    u64 c = p->coeffs[i];
    if (c != BI_ZERO) {
      u64 ac = (bi_is_neg(pool, c) != 0ULL) ? bi_neg(pool, c) : c;
      if (ac == BI_OOM) {
        return BI_OOM;
      }
      if (bi_cmp(pool, ac, mx) > 0) {
        mx = ac;
      }
    }
    i = i + 1ULL;
  }
  u64 q = bi_divmod(pool, mx, lc, (u64 *)0ULL);
  u64 bnd = (q == BI_OOM) ? BI_OOM : bi_add(pool, q, bi_from_i64(pool, 2));
  return (bnd == BI_OOM) ? BI_OOM : arf_bi_shl(pool, BI_ONE, arf_bi_bitlen(pool, bnd));
}

/* Exact sign of fmpz_poly_t p at rational x (-1, 0, +1; -2 on OOM). */
i64 qqbar_eval_zpoly_sgn(BiPool *pool, BigRat *tmp, const fmpz_poly_t *p, const BigRat *x) {
  if (fmpz_poly_evaluate_fmpq(pool, tmp, p, x) == 0ULL) {
    return -2;
  }
  if (tmp->num == BI_ZERO) {
    return 0;
  }
  return (bi_is_neg(pool, tmp->num) != 0ULL) ? -1 : 1;
}

/* Build Sturm sequence sturm[0..cnt) via fmpq_poly_rem (scaled by positive content to Z[x]). */
u64 qqbar_sturm_build(FlintPolyCtx *ctx, fmpz_poly_t *sturm, const fmpz_poly_t *p_sf) {
  FlintArena *arena = ctx->arena;
  BiPool *pool = ctx->pool;
  u64 len = p_sf->length;
  u64 *b0 = (u64 *)fmpz_poly_arena_alloc(arena, len * 8ULL);
  u64 *b1 = (u64 *)fmpz_poly_arena_alloc(arena, len * 8ULL);
  fmpq_poly_t *qa = qqbar_alloc_qp(arena, len);
  fmpq_poly_t *qb = qqbar_alloc_qp(arena, len);
  fmpq_poly_t *qr = qqbar_alloc_qp(arena, len);
  if ((u64)b0 == 0ULL || (u64)b1 == 0ULL ||
      (u64)qa == 0ULL || (u64)qb == 0ULL || (u64)qr == 0ULL) {
    return 0ULL;
  }
  sturm[0ULL].coeffs = b0;
  sturm[0ULL].length = 0ULL;
  sturm[0ULL].alloc = len;
  sturm[1ULL].coeffs = b1;
  sturm[1ULL].length = 0ULL;
  sturm[1ULL].alloc = len;
  if (fmpz_poly_set(arena, &sturm[0ULL], p_sf) == 0ULL ||
      fmpz_poly_derivative(ctx, &sturm[1ULL], p_sf) == 0ULL) {
    return 0ULL;
  }
  u64 cnt = 2ULL;
  while (sturm[cnt - 1ULL].length > 1ULL && cnt <= len) {
    fmpz_poly_t *prev = &sturm[cnt - 2ULL];
    fmpz_poly_t *curr = &sturm[cnt - 1ULL];
    u64 i = 0ULL;
    while (i < prev->length) {
      qa->coeffs[i] = prev->coeffs[i];
      i = i + 1ULL;
    }
    qa->length = prev->length;
    qa->den = BI_ONE;
    i = 0ULL;
    while (i < curr->length) {
      qb->coeffs[i] = curr->coeffs[i];
      i = i + 1ULL;
    }
    qb->length = curr->length;
    qb->den = BI_ONE;
    if (fmpq_poly_rem(ctx, qr, qa, qb) == 0ULL) {
      return 0ULL;
    }
    if (qr->length == 0ULL) {
      break;
    }
    if (fmpq_poly_neg(ctx, qr, qr) == 0ULL) {
      return 0ULL;
    }
    u64 *bk = (u64 *)fmpz_poly_arena_alloc(arena, qr->length * 8ULL);
    if ((u64)bk == 0ULL) {
      return 0ULL;
    }
    i = 0ULL;
    while (i < qr->length) {
      bk[i] = qr->coeffs[i];
      i = i + 1ULL;
    }
    sturm[cnt].coeffs = bk;
    sturm[cnt].length = qr->length;
    sturm[cnt].alloc = qr->length;
    u64 cont = fmpz_poly_content(pool, &sturm[cnt]);
    if (cont == BI_OOM || (cont != BI_ZERO && cont != BI_ONE &&
        fmpz_poly_scalar_divexact_fmpz(ctx, &sturm[cnt], &sturm[cnt], cont) == 0ULL)) {
      return 0ULL;
    }
    cnt = cnt + 1ULL;
  }
  return cnt;
}

/* Sturm sign variation count V(x) across sturm[0..cnt). */
u64 qqbar_sturm_var(BiPool *pool, BigRat *tmp, const fmpz_poly_t *sturm,
                    u64 cnt, const BigRat *x) {
  i64 last = 0;
  u64 changes = 0ULL;
  u64 i = 0ULL;
  while (i < cnt) {
    i64 s = qqbar_eval_zpoly_sgn(pool, tmp, &sturm[i], x);
    if (s == -2) {
      return QQBAR_ERR_COUNT;
    }
    if (s != 0) {
      if (last != 0 && s != last) {
        changes = changes + 1ULL;
      }
      last = s;
    }
    i = i + 1ULL;
  }
  return changes;
}

/* Compute exact midpoint m = (a + b) / 2 into out. */
u64 qqbar_br_mid(BiPool *pool, BigRat *out, BigRat *a, BigRat *b) {
  if (br_add(pool, out, a, b) == 0ULL) {
    return 0ULL;
  }
  u64 d2 = bi_mul(pool, out->den, bi_from_i64(pool, 2));
  return (d2 == BI_OOM) ? 0ULL : br_normalize(pool, out, out->num, d2);
}

/* Pull one endpoint strictly inward toward target while preserving sign of p_sf. */
u64 qqbar_pull_endpoint(BiPool *pool, BigRat *endp, BigRat *other,
                        const fmpz_poly_t *p_sf, i64 sgn_end) {
  if (qqbar_br_mid(pool, other + 1, endp, other) == 0ULL) {
    return 0ULL;
  }
  BigRat *cand = other + 1;
  BigRat *tmp = other + 2;
  u64 tries = 0ULL;
  while (tries < 64ULL) {
    if (qqbar_br_mid(pool, cand, endp, cand) == 0ULL) {
      return 0ULL;
    }
    i64 sc = qqbar_eval_zpoly_sgn(pool, tmp, p_sf, cand);
    if (sc == -2) {
      return 0ULL;
    }
    if (sc == sgn_end) {
      endp->num = cand->num;
      endp->den = cand->den;
      return 1ULL;
    }
    tries = tries + 1ULL;
  }
  return 0ULL;
}

/* Strictly shrink isolating interval (lo, hi) inward, certify P(lo)*P(hi) < 0, and polish enc. */
u64 qqbar_bisect_refine_real(QqbarCtx *ctx, acb_t *enc_out, BigRat *lo, BigRat *hi,
                             const fmpz_poly_t *p_sf) {
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  BigRat *rw = (BigRat *)arb_ctx_alloc(ac, 6ULL * sizeof(BigRat));
  arb_t *aw = (arb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(arb_t));
  acb_t *zw = (acb_t *)arb_ctx_alloc(ac, 2ULL * sizeof(acb_t));
  u64 ok = 0ULL;
  if ((u64)rw != 0ULL && (u64)aw != 0ULL && (u64)zw != 0ULL) {
    i64 slo = qqbar_eval_zpoly_sgn(pool, rw, p_sf, lo);
    i64 shi = qqbar_eval_zpoly_sgn(pool, rw, p_sf, hi);
    if (slo != -2 && shi != -2 && slo != 0 && shi != 0 && slo != shi) {
      rw[0ULL].num = hi->num;
      rw[0ULL].den = hi->den;
      u64 pulled = qqbar_pull_endpoint(pool, lo, rw, p_sf, slo);
      if (pulled != 0ULL) {
        rw[0ULL].num = lo->num;
        rw[0ULL].den = lo->den;
        pulled = qqbar_pull_endpoint(pool, hi, rw, p_sf, shi);
      }
      ulong wp = QQBAR_DEFAULT_PREC + qqbar_poly_max_bits(pool, p_sf) + 2ULL * p_sf->length + 32ULL;
      u64 round = 0ULL;
      while (pulled != 0ULL && round < 80ULL) {
        if (arb_set_fmpq(ac, aw, lo, wp) == 0ULL ||
            arb_set_fmpq(ac, aw + 1, hi, wp) == 0ULL ||
            qqbar_arb_hull(ac, &zw[0ULL].real, aw, aw + 1, wp) == 0ULL) {
          break;
        }
        arb_zero(&zw[0ULL].imag);
        if (qqbar_eval_poly_deriv_acb(ac, zw + 1, p_sf, zw, wp) != 0ULL &&
            acb_contains_zero(pool, zw + 1) == 0ULL) {
          ok = 1ULL;
          break;
        }
        if (qqbar_br_mid(pool, rw + 3, lo, hi) == 0ULL) {
          break;
        }
        i64 sm = qqbar_eval_zpoly_sgn(pool, rw, p_sf, rw + 3);
        if (sm == -2) {
          break;
        }
        if (sm == 0) {
          if (qqbar_br_mid(pool, rw + 4, lo, rw + 3) == 0ULL ||
              qqbar_br_mid(pool, rw + 5, rw + 3, hi) == 0ULL) {
            break;
          }
          lo->num = rw[4ULL].num;
          lo->den = rw[4ULL].den;
          hi->num = rw[5ULL].num;
          hi->den = rw[5ULL].den;
        } else if (sm == slo) {
          lo->num = rw[3ULL].num;
          lo->den = rw[3ULL].den;
        } else {
          hi->num = rw[3ULL].num;
          hi->den = rw[3ULL].den;
        }
        round = round + 1ULL;
      }
      if (ok != 0ULL) {
        acb_set(enc_out, zw);
        ok = qqbar_refine_enclosure(ac, enc_out, p_sf, QQBAR_DEFAULT_PREC);
      }
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return ok;
}

/* Push a Sturm bisection frame onto parallel arena stack arrays. */
void qqbar_sturm_push(QqbarIsoInterval *iv_st, u64 *v_st, u64 sp,
                      const BigRat *lo, const BigRat *hi) {
  iv_st[sp].lo.num = lo->num;
  iv_st[sp].lo.den = lo->den;
  iv_st[sp].hi.num = hi->num;
  iv_st[sp].hi.den = hi->den;
  v_st[2ULL * sp] = 0ULL;
  v_st[2ULL * sp + 1ULL] = 0ULL;
}

/* Iterative DFS Sturm real-root isolation into tmp_iv[0..found) and tmp_enc[0..found). */
ulong qqbar_sturm_isolate_dfs(QqbarCtx *ctx, QqbarIsoInterval *tmp_iv, acb_t *tmp_enc,
                              const fmpz_poly_t *sturm, u64 scnt) {
  const fmpz_poly_t *p_sf = &sturm[0ULL];
  u64 deg = p_sf->length - 1ULL;
  BiPool *pool = ctx->poly->pool;
  FlintArena *arena = ctx->poly->arena;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  u64 st_cap = 2ULL * deg + 8ULL;
  QqbarIsoInterval *iv_st = (QqbarIsoInterval *)fmpz_poly_arena_alloc(
      arena, st_cap * sizeof(QqbarIsoInterval));
  u64 *v_st = (u64 *)fmpz_poly_arena_alloc(arena, 2ULL * st_cap * 8ULL);
  u64 bnd = qqbar_cauchy_bound_pow2(pool, p_sf);
  u64 nbnd = (bnd == BI_OOM) ? BI_OOM : bi_neg(pool, bnd);
  if ((u64)iv_st == 0ULL || (u64)v_st == 0ULL || nbnd == BI_OOM) {
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  BigRat *rw = (BigRat *)arb_ctx_alloc(ac, 8ULL * sizeof(BigRat));
  if ((u64)rw == 0ULL) {
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  BigRat *eval_t = rw;
  BigRat *cur_lo = rw + 1;
  BigRat *cur_hi = rw + 2;
  BigRat *mid = rw + 3;
  BigRat *delta = rw + 4;
  BigRat *ml = rw + 5;
  BigRat *mr = rw + 6;
  BigRat *half = rw + 7;
  half->num = BI_ONE;
  half->den = bi_from_i64(pool, 2);
  iv_st[0ULL].lo.num = nbnd;
  iv_st[0ULL].lo.den = BI_ONE;
  iv_st[0ULL].hi.num = bnd;
  iv_st[0ULL].hi.den = BI_ONE;
  u64 v_neg = qqbar_sturm_var(pool, eval_t, sturm, scnt, &iv_st[0ULL].lo);
  u64 v_pos = qqbar_sturm_var(pool, eval_t, sturm, scnt, &iv_st[0ULL].hi);
  if (v_neg == QQBAR_ERR_COUNT || v_pos == QQBAR_ERR_COUNT || v_neg < v_pos) {
    ac->scratch = s0;
    ac->scratch_cap = c0;
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  u64 total = v_neg - v_pos;
  if (total == 0ULL) {
    ac->scratch = s0;
    ac->scratch_cap = c0;
    arena->top = saved_top;
    return 0ULL;
  }
  v_st[0ULL] = v_neg;
  v_st[1ULL] = v_pos;
  u64 sp = 1ULL;
  u64 found = 0ULL;
  u64 err = 0ULL;
  while (sp > 0ULL && err == 0ULL) {
    sp = sp - 1ULL;
    cur_lo->num = iv_st[sp].lo.num;
    cur_lo->den = iv_st[sp].lo.den;
    cur_hi->num = iv_st[sp].hi.num;
    cur_hi->den = iv_st[sp].hi.den;
    u64 vlo = v_st[2ULL * sp];
    u64 vhi = v_st[2ULL * sp + 1ULL];
    if (vlo - vhi == 1ULL) {
      if (found >= deg ||
          qqbar_bisect_refine_real(ctx, &tmp_enc[found], cur_lo, cur_hi, p_sf) == 0ULL) {
        err = 1ULL;
        break;
      }
      tmp_iv[found].lo.num = cur_lo->num;
      tmp_iv[found].lo.den = cur_lo->den;
      tmp_iv[found].hi.num = cur_hi->num;
      tmp_iv[found].hi.den = cur_hi->den;
      found = found + 1ULL;
      continue;
    }
    if (qqbar_br_mid(pool, mid, cur_lo, cur_hi) == 0ULL) {
      err = 1ULL;
      break;
    }
    i64 sm = qqbar_eval_zpoly_sgn(pool, eval_t, p_sf, mid);
    if (sm == -2) {
      err = 1ULL;
      break;
    }
    if (sm != 0) {
      u64 vm = qqbar_sturm_var(pool, eval_t, sturm, scnt, mid);
      if (vm == QQBAR_ERR_COUNT || vm > vlo || vm < vhi || sp + 2ULL > st_cap) {
        err = 1ULL;
        break;
      }
      if (vm > vhi) {
        qqbar_sturm_push(iv_st, v_st, sp, mid, cur_hi);
        v_st[2ULL * sp] = vm;
        v_st[2ULL * sp + 1ULL] = vhi;
        sp = sp + 1ULL;
      }
      if (vlo > vm) {
        qqbar_sturm_push(iv_st, v_st, sp, cur_lo, mid);
        v_st[2ULL * sp] = vlo;
        v_st[2ULL * sp + 1ULL] = vm;
        sp = sp + 1ULL;
      }
    } else {
      if (br_sub(pool, delta, cur_hi, cur_lo) == 0ULL ||
          br_mul(pool, delta, delta, half) == 0ULL ||
          br_mul(pool, delta, delta, half) == 0ULL) {
        err = 1ULL;
        break;
      }
      u64 vml = 0ULL;
      u64 vmr = 0ULL;
      u64 bracketed = 0ULL;
      u64 tries = 0ULL;
      while (tries < 64ULL) {
        if (br_sub(pool, ml, mid, delta) == 0ULL || br_add(pool, mr, mid, delta) == 0ULL) {
          err = 1ULL;
          break;
        }
        i64 sl = qqbar_eval_zpoly_sgn(pool, eval_t, p_sf, ml);
        i64 sr = qqbar_eval_zpoly_sgn(pool, eval_t, p_sf, mr);
        if (sl == -2 || sr == -2) {
          err = 1ULL;
          break;
        }
        if (sl != 0 && sr != 0) {
          vml = qqbar_sturm_var(pool, eval_t, sturm, scnt, ml);
          vmr = qqbar_sturm_var(pool, eval_t, sturm, scnt, mr);
          if (vml == QQBAR_ERR_COUNT || vmr == QQBAR_ERR_COUNT) {
            err = 1ULL;
            break;
          }
          if (vml >= vmr && (vml - vmr) == 1ULL) {
            bracketed = 1ULL;
            break;
          }
        }
        if (br_mul(pool, delta, delta, half) == 0ULL) {
          err = 1ULL;
          break;
        }
        tries = tries + 1ULL;
      }
      if (err != 0ULL || bracketed == 0ULL || sp + 3ULL > st_cap) {
        err = 1ULL;
        break;
      }
      if (vmr > vhi) {
        qqbar_sturm_push(iv_st, v_st, sp, mr, cur_hi);
        v_st[2ULL * sp] = vmr;
        v_st[2ULL * sp + 1ULL] = vhi;
        sp = sp + 1ULL;
      }
      qqbar_sturm_push(iv_st, v_st, sp, ml, mr);
      v_st[2ULL * sp] = vml;
      v_st[2ULL * sp + 1ULL] = vmr;
      sp = sp + 1ULL;
      if (vlo > vml) {
        qqbar_sturm_push(iv_st, v_st, sp, cur_lo, ml);
        v_st[2ULL * sp] = vlo;
        v_st[2ULL * sp + 1ULL] = vml;
        sp = sp + 1ULL;
      }
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  arena->top = saved_top;
  return (err == 0ULL && found == total) ? found : QQBAR_ERR_COUNT;
}

/* Upstream hilbert_matrix.c: certified Sturm + Cauchy + exact bisection real root isolation.
   Produces strictly ascending disjoint IVT intervals P(lo)*P(hi) < 0 + refined qqbar_t roots. */
ulong qqbar_roots_fmpq_poly_real_cert(QqbarCtx *ctx, qqbar_t *roots_out,
                                      QqbarIsoInterval *ivals_out, const fmpq_poly_t *p) {
  if (p->length == 0ULL) {
    return QQBAR_ERR_COUNT;
  }
  if (p->length == 1ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  BiPool *pool = ctx->poly->pool;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  fmpz_poly_t *p_sf = qqbar_alloc_zp(arena, p->length);
  if ((u64)p_sf == 0ULL || qqbar_fmpq_poly_to_sqfree_z(ctx->poly, p_sf, p) == 0ULL) {
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  u64 deg = p_sf->length - 1ULL;
  if (deg == 0ULL) {
    arena->top = saved_top;
    return 0ULL;
  }
  if (deg == 1ULL) {
    u8 *s0 = ac->scratch;
    u64 c0 = ac->scratch_cap;
    BigRat *rw = (BigRat *)arb_ctx_alloc(ac, 4ULL * sizeof(BigRat));
    u64 n0 = bi_neg(pool, p_sf->coeffs[0ULL]);
    u64 c1 = p_sf->coeffs[1ULL];
    arena->top = saved_top;
    u64 ok = 0ULL;
    if ((u64)rw != 0ULL && n0 != BI_OOM &&
        br_normalize(pool, rw, n0, c1) != 0ULL &&
        br_from_i64(pool, rw + 1, 1) != 0ULL &&
        br_sub(pool, rw + 2, rw, rw + 1) != 0ULL &&
        br_add(pool, rw + 3, rw, rw + 1) != 0ULL) {
      if ((u64)ivals_out != 0ULL) {
        ivals_out[0ULL].lo.num = rw[2ULL].num;
        ivals_out[0ULL].lo.den = rw[2ULL].den;
        ivals_out[0ULL].hi.num = rw[3ULL].num;
        ivals_out[0ULL].hi.den = rw[3ULL].den;
      }
      if ((u64)roots_out != 0ULL) {
        qqbar_init(&roots_out[0ULL]);
        ok = qqbar_set_fmpq(ctx, &roots_out[0ULL], rw);
      } else {
        ok = 1ULL;
      }
    }
    ac->scratch = s0;
    ac->scratch_cap = c0;
    return (ok != 0ULL) ? 1ULL : QQBAR_ERR_COUNT;
  }
  fmpz_poly_t *sturm = (fmpz_poly_t *)fmpz_poly_arena_alloc(
      arena, (deg + 2ULL) * sizeof(fmpz_poly_t));
  QqbarIsoInterval *tmp_iv = (QqbarIsoInterval *)fmpz_poly_arena_alloc(
      arena, deg * sizeof(QqbarIsoInterval));
  acb_t *tmp_enc = (acb_t *)fmpz_poly_arena_alloc(arena, deg * sizeof(acb_t));
  u64 scnt = ((u64)sturm != 0ULL && (u64)tmp_iv != 0ULL && (u64)tmp_enc != 0ULL)
               ? qqbar_sturm_build(ctx->poly, sturm, p_sf) : 0ULL;
  ulong found = (scnt != 0ULL) ? qqbar_sturm_isolate_dfs(ctx, tmp_iv, tmp_enc, sturm, scnt)
                               : QQBAR_ERR_COUNT;
  if (found == QQBAR_ERR_COUNT) {
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  if ((u64)ivals_out != 0ULL) {
    u64 k = 0ULL;
    while (k < found) {
      ivals_out[k].lo.num = tmp_iv[k].lo.num;
      ivals_out[k].lo.den = tmp_iv[k].lo.den;
      ivals_out[k].hi.num = tmp_iv[k].hi.num;
      ivals_out[k].hi.den = tmp_iv[k].hi.den;
      k = k + 1ULL;
    }
  }
  if ((u64)roots_out != 0ULL && found > 0ULL) {
    u8 *s1 = ac->scratch;
    u64 c1 = ac->scratch_cap;
    u64 plen = p_sf->length;
    u64 *pbuf = (u64 *)arb_ctx_alloc(ac, plen * 8ULL);
    acb_t *ebuf = (acb_t *)arb_ctx_alloc(ac, found * sizeof(acb_t));
    if ((u64)pbuf == 0ULL || (u64)ebuf == 0ULL) {
      ac->scratch = s1;
      ac->scratch_cap = c1;
      arena->top = saved_top;
      return QQBAR_ERR_COUNT;
    }
    u64 i = 0ULL;
    while (i < plen) {
      pbuf[i] = p_sf->coeffs[i];
      i = i + 1ULL;
    }
    i = 0ULL;
    while (i < found) {
      acb_set(&ebuf[i], &tmp_enc[i]);
      i = i + 1ULL;
    }
    arena->top = saved_top;
    u64 ok = 1ULL;
    u64 k = 0ULL;
    while (k < found && ok != 0ULL) {
      qqbar_init(&roots_out[k]);
      if (fmpz_poly_fit_length(arena, &roots_out[k].poly, plen) == 0ULL) {
        ok = 0ULL;
      } else {
        i = 0ULL;
        while (i < plen) {
          roots_out[k].poly.coeffs[i] = pbuf[i];
          i = i + 1ULL;
        }
        roots_out[k].poly.length = plen;
        acb_set(&roots_out[k].enclosure, &ebuf[k]);
        ok = qqbar_simplify_poly(ctx, &roots_out[k]);
      }
      k = k + 1ULL;
    }
    ac->scratch = s1;
    ac->scratch_cap = c1;
    return (ok != 0ULL) ? found : QQBAR_ERR_COUNT;
  }
  arena->top = saved_top;
  return found;
}

/* Aberth-Ehrlich + Krawczyk + pairwise-disjoint certification for ALL deg(p_sf) roots. */
u64 qqbar_aberth_isolate_all(ArbCtx *ctx, acb_t *boxes_out, const fmpz_poly_t *p_sf) {
  u64 d = p_sf->length - 1ULL;
  if (d == 0ULL || d > 64ULL) {
    return 0ULL;
  }
  BiPool *pool = ctx->pool;
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  acb_t *pts = (acb_t *)arb_ctx_alloc(ctx, d * sizeof(acb_t));
  acb_t *cands = (acb_t *)arb_ctx_alloc(ctx, d * sizeof(acb_t));
  acb_t *w = (acb_t *)arb_ctx_alloc(ctx, 8ULL * sizeof(acb_t));
  arb_t *aw = (arb_t *)arb_ctx_alloc(ctx, 5ULL * sizeof(arb_t));
  mag_t *mw = (mag_t *)arb_ctx_alloc(ctx, 3ULL * sizeof(mag_t));
  u64 bnd_bi = qqbar_cauchy_bound_pow2(pool, p_sf);
  u64 cert_all = 0ULL;
  u64 ok = ((u64)pts != 0ULL && (u64)cands != 0ULL && (u64)w != 0ULL &&
            (u64)aw != 0ULL && (u64)mw != 0ULL && bnd_bi != BI_OOM &&
            arb_set_fmpz(aw, bnd_bi) != 0ULL &&
            arb_const_pi(ctx, aw + 1, 96ULL) != 0ULL &&
            arb_set_si(pool, aw + 2, 1) != 0ULL &&
            arb_div_si(ctx, aw + 2, aw + 2, 7, 96ULL) != 0ULL) ? 1ULL : 0ULL;
  if (ok != 0ULL) {
    arb_mul_2exp_si(aw + 1, aw + 1, 1);
    ok = arb_div_si(ctx, aw + 1, aw + 1, (slong)d, 96ULL);
  }
  u64 k = 0ULL;
  while (k < d && ok != 0ULL) {
    if (arb_set_si(pool, aw + 3, (slong)k) == 0ULL ||
        arb_mul(ctx, aw + 3, aw + 3, aw + 1, 96ULL) == 0ULL ||
        arb_add(ctx, aw + 3, aw + 3, aw + 2, 96ULL) == 0ULL ||
        arb_sin_cos(ctx, aw + 4, &pts[k].real, aw + 3, 96ULL) == 0ULL ||
        arb_mul(ctx, &pts[k].real, &pts[k].real, aw, 96ULL) == 0ULL ||
        arb_mul(ctx, &pts[k].imag, aw + 4, aw, 96ULL) == 0ULL) {
      ok = 0ULL;
    } else {
      mag_zero(&pts[k].real.rad);
      mag_zero(&pts[k].imag.rad);
    }
    k = k + 1ULL;
  }
  u64 extra = qqbar_poly_max_bits(pool, p_sf) + 2ULL * d + 32ULL;
  ulong wp = 96ULL;
  while (ok != 0ULL && wp <= 768ULL && cert_all == 0ULL) {
    ulong ewp = (wp + extra > ARB_PREC_MAX) ? ARB_PREC_MAX : (wp + extra);
    u64 sweep = 0ULL;
    while (sweep < 64ULL && ok != 0ULL) {
      mag_zero(mw);
      k = 0ULL;
      while (k < d && ok != 0ULL) {
        if (qqbar_eval_poly_acb(ctx, w, p_sf, &pts[k], ewp) == 0ULL ||
            qqbar_eval_poly_deriv_acb(ctx, w + 1, p_sf, &pts[k], ewp) == 0ULL) {
          ok = 0ULL;
          break;
        }
        if (acb_is_zero(w) == 0ULL && acb_contains_zero(pool, w + 1) == 0ULL) {
          if (acb_div(ctx, w + 2, w, w + 1, ewp) == 0ULL) {
            ok = 0ULL;
            break;
          }
          acb_zero(w + 3);
          u64 j = 0ULL;
          while (j < d && ok != 0ULL) {
            if (j != k) {
              if (acb_sub(ctx, w + 4, &pts[k], &pts[j], ewp) == 0ULL) {
                ok = 0ULL;
              } else if (acb_contains_zero(pool, w + 4) == 0ULL &&
                         (acb_inv(ctx, w + 5, w + 4, ewp) == 0ULL ||
                          acb_add(ctx, w + 3, w + 3, w + 5, ewp) == 0ULL)) {
                ok = 0ULL;
              }
            }
            j = j + 1ULL;
          }
          acb_one(w + 6);
          if (ok != 0ULL &&
              (acb_mul(ctx, w + 7, w + 2, w + 3, ewp) == 0ULL ||
               acb_sub(ctx, w + 6, w + 6, w + 7, ewp) == 0ULL)) {
            ok = 0ULL;
          }
          if (ok != 0ULL && acb_contains_zero(pool, w + 6) == 0ULL) {
            if (acb_div(ctx, w + 7, w + 2, w + 6, ewp) == 0ULL ||
                acb_sub(ctx, &pts[k], &pts[k], w + 7, wp) == 0ULL) {
              ok = 0ULL;
            } else {
              mag_zero(&pts[k].real.rad);
              mag_zero(&pts[k].imag.rad);
              arf_get_mag(pool, mw + 1, &w[7ULL].real.mid);
              arf_get_mag(pool, mw + 2, &w[7ULL].imag.mid);
              mag_max(mw + 1, mw + 1, mw + 2);
              mag_max(mw, mw, mw + 1);
            }
          }
        }
        k = k + 1ULL;
      }
      if (ok != 0ULL &&
          (mw->man == 0ULL || mw->exp <= 0 - (slong)(wp >> 1ULL) || sweep == 63ULL)) {
        u64 all_ok = 1ULL;
        k = 0ULL;
        while (k < d && all_ok != 0ULL) {
          if (qqbar_krawczyk_cert(ctx, &cands[k], p_sf, &pts[k], wp) == 0ULL) {
            all_ok = 0ULL;
          }
          k = k + 1ULL;
        }
        u64 i1 = 0ULL;
        while (i1 < d && all_ok != 0ULL) {
          u64 i2 = i1 + 1ULL;
          while (i2 < d) {
            if (acb_overlaps(ctx, &cands[i1], &cands[i2]) != 0ULL) {
              all_ok = 0ULL;
              break;
            }
            i2 = i2 + 1ULL;
          }
          i1 = i1 + 1ULL;
        }
        if (all_ok != 0ULL) {
          cert_all = 1ULL;
          break;
        }
      }
      sweep = sweep + 1ULL;
    }
    wp = wp * 2ULL;
  }
  if (cert_all != 0ULL) {
    k = 0ULL;
    while (k < d) {
      acb_set(&boxes_out[k], &cands[k]);
      k = k + 1ULL;
    }
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return cert_all;
}

/* Swap two qqbar_t entries using ArbCtx scratch for acb_t swap (zero stack structs). */
u64 qqbar_swap_elem(ArbCtx *ac, qqbar_t *a, qqbar_t *b) {
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  acb_t *tz = (acb_t *)arb_ctx_alloc(ac, sizeof(acb_t));
  if ((u64)tz == 0ULL) {
    return 0ULL;
  }
  u64 *tc = a->poly.coeffs;
  u64 tl = a->poly.length;
  u64 ta = a->poly.alloc;
  a->poly.coeffs = b->poly.coeffs;
  a->poly.length = b->poly.length;
  a->poly.alloc = b->poly.alloc;
  b->poly.coeffs = tc;
  b->poly.length = tl;
  b->poly.alloc = ta;
  acb_set(tz, &a->enclosure);
  acb_set(&a->enclosure, &b->enclosure);
  acb_set(&b->enclosure, tz);
  ac->scratch = s0;
  ac->scratch_cap = c0;
  return 1ULL;
}

/* Upstream src/qqbar/roots_fmpq_poly.c: isolate ALL deg(p_sf) real + complex roots,
   combining certified Sturm real isolation + Aberth-Ehrlich/Krawczyk complex isolation. */
ulong qqbar_roots_fmpq_poly(QqbarCtx *ctx, qqbar_t *roots_out, const fmpq_poly_t *p) {
  if (p->length == 0ULL) {
    return QQBAR_ERR_COUNT;
  }
  if (p->length == 1ULL) {
    return 0ULL;
  }
  FlintArena *arena = ctx->poly->arena;
  ArbCtx *ac = ctx->arb;
  u64 saved_top = arena->top;
  fmpz_poly_t *p_sf = qqbar_alloc_zp(arena, p->length);
  if ((u64)p_sf == 0ULL || qqbar_fmpq_poly_to_sqfree_z(ctx->poly, p_sf, p) == 0ULL) {
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  u64 d = p_sf->length - 1ULL;
  u64 plen = p_sf->length;
  u8 *s0 = ac->scratch;
  u64 c0 = ac->scratch_cap;
  u64 *pbuf = (u64 *)arb_ctx_alloc(ac, plen * 8ULL);
  acb_t *boxes = (acb_t *)arb_ctx_alloc(ac, d * sizeof(acb_t));
  if ((u64)pbuf == 0ULL || (u64)boxes == 0ULL) {
    ac->scratch = s0;
    ac->scratch_cap = c0;
    arena->top = saved_top;
    return QQBAR_ERR_COUNT;
  }
  u64 i = 0ULL;
  while (i < plen) {
    pbuf[i] = p_sf->coeffs[i];
    i = i + 1ULL;
  }
  arena->top = saved_top;
  ulong nr = qqbar_roots_fmpq_poly_real_cert(ctx, roots_out, (QqbarIsoInterval *)0ULL, p);
  u64 ok = (nr != QQBAR_ERR_COUNT && nr <= d) ? 1ULL : 0ULL;
  if (ok != 0ULL && nr < d) {
    u64 t2 = arena->top;
    fmpz_poly_t *ps = qqbar_alloc_zp(arena, plen);
    u64 out_cnt = nr;
    if ((u64)ps == 0ULL) {
      ok = 0ULL;
    } else {
      i = 0ULL;
      while (i < plen) {
        ps->coeffs[i] = pbuf[i];
        i = i + 1ULL;
      }
      ps->length = plen;
      ok = qqbar_aberth_isolate_all(ac, boxes, ps);
      u64 k = 0ULL;
      while (k < d && ok != 0ULL) {
        if (qqbar_poly_cert_real(ac, &boxes[k], ps) == 0ULL) {
          if (out_cnt >= d) {
            ok = 0ULL;
          } else {
            acb_set(&boxes[out_cnt - nr], &boxes[k]);
            out_cnt = out_cnt + 1ULL;
          }
        }
        k = k + 1ULL;
      }
    }
    arena->top = t2;
    if (ok != 0ULL && out_cnt != d) {
      ok = 0ULL;
    }
    u64 nc = d - nr;
    u64 k = 0ULL;
    while (k < nc && ok != 0ULL) {
      qqbar_t *slot = &roots_out[nr + k];
      qqbar_init(slot);
      if (fmpz_poly_fit_length(arena, &slot->poly, plen) == 0ULL) {
        ok = 0ULL;
      } else {
        i = 0ULL;
        while (i < plen) {
          slot->poly.coeffs[i] = pbuf[i];
          i = i + 1ULL;
        }
        slot->poly.length = plen;
        acb_set(&slot->enclosure, &boxes[k]);
        ok = qqbar_simplify_poly(ctx, slot);
      }
      k = k + 1ULL;
    }
  }
  ac->scratch = s0;
  ac->scratch_cap = c0;
  if (ok == 0ULL) {
    return QQBAR_ERR_COUNT;
  }
  u64 idx = 1ULL;
  while (idx < d) {
    u64 j = idx;
    while (j > 0ULL && qqbar_cmp_root_order(ctx, &roots_out[j], &roots_out[j - 1ULL]) < 0) {
      if (qqbar_swap_elem(ac, &roots_out[j - 1ULL], &roots_out[j]) == 0ULL) {
        return QQBAR_ERR_COUNT;
      }
      j = j - 1ULL;
    }
    idx = idx + 1ULL;
  }
  return d;
}
"

/-- Closed self-contained `qqbar` + `qqbar_roots` + `arb`/`acb` + `fmpz_poly`/`fmpq_poly`/
`fmpq_mat` + `Std.BigNum` QBE module (`0` externs, `0` exits, strictly acyclic). -/
def flintQqbarRootsMod : Module :=
  ⟨flintQqbarMod.fns ++ flintQqbarRoots_fns, [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.QqbarRoots
