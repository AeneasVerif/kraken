/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Parametric Comprehensive Groebner Systems (CGS) over Z[a][x, y] and
 * Z[a, b][x, y], plus Exact 1D Real Bifurcation & Cylindrical Cell Decomposition
 * (including exact evaluation at irrational algebraic critical parameters via QQbar).
 */
#include "flint_cci.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * 1. Parameter Ring Conversions: fmpz_mpoly_t (1 or 2 vars) <-> fmpz_poly / cci_biv
 * ============================================================================ */

static void cgs_mpoly_init(fmpz_mpoly_t *p, u64 nparams) {
  p->coeffs = NULL;
  p->exps = NULL;
  p->length = 0ULL;
  p->alloc = 0ULL;
  p->nvars = nparams;
}

static u64 cgs_mpoly_copy(FlintPolyCtx *ctx, fmpz_mpoly_t *dst, const fmpz_mpoly_t *src) {
  cgs_mpoly_init(dst, src->nvars);
  return fmpz_mpoly_set(ctx->arena, dst, src);
}

static u64 cgs_mpoly_to_zpoly(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpz_mpoly_t *p) {
  cci_zpoly_init(out);
  if (p->length == 0ULL) return 1ULL;
  u64 max_e = 0ULL;
  for (u64 i = 0; i < p->length; i++) {
    u64 e = (u64)p->exps[i * p->nvars];
    if (e > max_e) max_e = e;
  }
  if (!fmpz_poly_fit_length(ctx->arena, out, max_e + 1ULL)) return 0ULL;
  for (u64 i = 0; i <= max_e; i++) out->coeffs[i] = BI_ZERO;
  for (u64 i = 0; i < p->length; i++) {
    u64 e = (u64)p->exps[i * p->nvars];
    u64 sum = bi_add(ctx->pool, out->coeffs[e], p->coeffs[i]);
    if (sum == 0ULL) return 0ULL;
    out->coeffs[e] = sum;
  }
  out->length = max_e + 1ULL;
  fmpz_poly_normalise(out);
  return 1ULL;
}

static u64 cgs_zpoly_to_mpoly(FlintPolyCtx *ctx, fmpz_mpoly_t *out, const fmpz_poly_t *p) {
  cgs_mpoly_init(out, 1ULL);
  for (u64 i = 0; i < p->length; i++) {
    if (p->coeffs[i] == BI_ZERO) continue;
    u32 e[1] = { (u32)i };
    if (!fmpz_mpoly_push_term(ctx->arena, out, p->coeffs[i], e)) return 0ULL;
  }
  return fmpz_mpoly_sort_combine(ctx, out);
}

/* Convert 2-param fmpz_mpoly_t (var 0 = a, var 1 = b) <-> cci_biv_t (x = b, y = a). */
static u64 cgs_mpoly2_to_biv(FlintPolyCtx *ctx, cci_biv_t *out, const fmpz_mpoly_t *p) {
  cci_biv_zero(out);
  for (u64 i = 0; i < p->length; i++) {
    u64 ea = (u64)p->exps[2ULL * i];
    u64 eb = (u64)p->exps[2ULL * i + 1ULL];
    if (!cci_biv_add_term_bi(ctx, out, p->coeffs[i], eb, ea)) return 0ULL;
  }
  return 1ULL;
}

static u64 cgs_biv_to_mpoly2(FlintPolyCtx *ctx, fmpz_mpoly_t *out, const cci_biv_t *f) {
  cgs_mpoly_init(out, 2ULL);
  for (u64 ea = 0; ea < f->len_y; ea++) {
    const fmpz_poly_t *cb = &f->c[ea];
    for (u64 eb = 0; eb < cb->length; eb++) {
      if (cb->coeffs[eb] == BI_ZERO) continue;
      u32 e[2] = { (u32)ea, (u32)eb };
      if (!fmpz_mpoly_push_term(ctx->arena, out, cb->coeffs[eb], e)) return 0ULL;
    }
  }
  return fmpz_mpoly_sort_combine(ctx, out);
}

static int cgs_mpoly_is_const(const fmpz_mpoly_t *p) {
  if (p->length == 0ULL) return 1;
  if (p->length > 1ULL) return 0;
  for (u64 v = 0; v < p->nvars; v++) {
    if (p->exps[v] != 0U) return 0;
  }
  return 1;
}

static u64 cgs_mpoly_gcd(FlintPolyCtx *ctx, fmpz_mpoly_t *g,
                         const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  if (a->nvars == 1ULL) {
    fmpz_poly_t pa, pb, pg;
    if (!cgs_mpoly_to_zpoly(ctx, &pa, a) || !cgs_mpoly_to_zpoly(ctx, &pb, b)) return 0ULL;
    cci_zpoly_init(&pg);
    if (!fmpz_poly_gcd(ctx, &pg, &pa, &pb)) return 0ULL;
    return cgs_zpoly_to_mpoly(ctx, g, &pg);
  }
  cci_biv_t ba, bb, bg;
  fmpz_poly_t res;
  if (!cgs_mpoly2_to_biv(ctx, &ba, a) || !cgs_mpoly2_to_biv(ctx, &bb, b)) return 0ULL;
  if (!cci_biv_subresultant(ctx, &res, &bg, &ba, &bb)) return 0ULL;
  return cgs_biv_to_mpoly2(ctx, g, &bg);
}

static u64 cgs_mpoly_divexact(FlintPolyCtx *ctx, fmpz_mpoly_t *q,
                              const fmpz_mpoly_t *a, const fmpz_mpoly_t *b) {
  if (a->nvars == 1ULL) {
    fmpz_poly_t pa, pb, pq;
    if (!cgs_mpoly_to_zpoly(ctx, &pa, a) || !cgs_mpoly_to_zpoly(ctx, &pb, b)) return 0ULL;
    cci_zpoly_init(&pq);
    if (!fmpz_poly_divexact(ctx, &pq, &pa, &pb)) return 0ULL;
    return cgs_zpoly_to_mpoly(ctx, q, &pq);
  }
  cci_biv_t ba, bb, bq;
  if (!cgs_mpoly2_to_biv(ctx, &ba, a) || !cgs_mpoly2_to_biv(ctx, &bb, b)) return 0ULL;
  if (!cci_biv_divexact(ctx, &bq, &ba, &bb)) return 0ULL;
  return cgs_biv_to_mpoly2(ctx, q, &bq);
}

static u64 cgs_mpoly_sqfree(FlintPolyCtx *ctx, fmpz_mpoly_t *out, const fmpz_mpoly_t *p) {
  if (p->length == 0ULL) {
    cgs_mpoly_init(out, p->nvars);
    return 1ULL;
  }
  if (p->nvars == 1ULL) {
    fmpz_poly_t zp, sf;
    if (!cgs_mpoly_to_zpoly(ctx, &zp, p)) return 0ULL;
    if (!cci_zpoly_sqfree(ctx, &sf, &zp)) return 0ULL;
    return cgs_zpoly_to_mpoly(ctx, out, &sf);
  }
  /* 2-param squarefree: factor out b-content cont_b(b) FIRST, make both parts squarefree,
   * and multiply them back so pure-b factors (like b in b*x + ...) are NEVER erased! */
  cci_biv_t bp, pp, dp, g, q, out_biv;
  fmpz_poly_t cont_b, sf_b, dummy;
  if (!cgs_mpoly2_to_biv(ctx, &bp, p)) return 0ULL;
  if (!cci_biv_content_x(ctx, &cont_b, &bp)) return 0ULL;
  if (!cci_zpoly_sqfree(ctx, &sf_b, &cont_b)) return 0ULL;
  if (!cci_biv_primitive_part(ctx, &pp, &bp)) return 0ULL;
  if (pp.len_y > 1ULL) {
    if (!cci_biv_deriv_y(ctx, &dp, &pp)) return 0ULL;
    if (!cci_biv_subresultant(ctx, &dummy, &g, &pp, &dp)) return 0ULL;
    if (g.len_y > 1ULL) {
      if (!cci_biv_divexact(ctx, &q, &pp, &g)) return 0ULL;
      if (!cci_biv_primitive_part(ctx, &pp, &q)) return 0ULL;
    }
  }
  /* Multiply squarefree a-primitive part by squarefree b-content */
  cci_biv_zero(&out_biv);
  for (u64 ea = 0; ea < pp.len_y; ea++) {
    fmpz_poly_t prod;
    cci_zpoly_init(&prod);
    if (!fmpz_poly_mul(ctx, &prod, &pp.c[ea], &sf_b)) return 0ULL;
    if (!fmpz_poly_set(ctx->arena, &out_biv.c[ea], &prod)) return 0ULL;
  }
  out_biv.len_y = pp.len_y;
  cci_biv_normalise(&out_biv);
  return cgs_biv_to_mpoly2(ctx, out, &out_biv);
}

/* ============================================================================
 * 2. Parametric Polynomial Operations in Z[params][y, x] (lex y > x)
 * ============================================================================ */

void cgs_ppoly_zero(cgs_ppoly_t *p, u64 nparams) {
  p->nparams = nparams;
  p->length = 0ULL;
}

static int cgs_mon_cmp(u64 ey1, u64 ex1, u64 ey2, u64 ex2) {
  if (ey1 != ey2) return ey1 > ey2 ? 1 : -1;
  if (ex1 != ex2) return ex1 > ex2 ? 1 : -1;
  return 0;
}

static u64 cgs_ppoly_copy(FlintPolyCtx *ctx, cgs_ppoly_t *dst, const cgs_ppoly_t *src) {
  dst->nparams = src->nparams;
  dst->length = src->length;
  for (u64 i = 0; i < src->length; i++) {
    dst->terms[i].ey = src->terms[i].ey;
    dst->terms[i].ex = src->terms[i].ex;
    if (!cgs_mpoly_copy(ctx, &dst->terms[i].coeff, &src->terms[i].coeff)) return 0ULL;
  }
  return 1ULL;
}

static u64 cgs_ppoly_add_term_mpoly(FlintPolyCtx *ctx, cgs_ppoly_t *p,
                                    const fmpz_mpoly_t *coeff, u64 ey, u64 ex) {
  if (coeff->length == 0ULL) return 1ULL;
  /* Find insertion point in strictly descending lex order */
  u64 pos = 0ULL;
  while (pos < p->length && cgs_mon_cmp(p->terms[pos].ey, p->terms[pos].ex, ey, ex) > 0) {
    pos++;
  }
  if (pos < p->length && p->terms[pos].ey == ey && p->terms[pos].ex == ex) {
    fmpz_mpoly_t sum;
    cgs_mpoly_init(&sum, p->nparams);
    if (!fmpz_mpoly_add(ctx, &sum, &p->terms[pos].coeff, coeff)) return 0ULL;
    if (sum.length == 0ULL) {
      for (u64 k = pos; k + 1ULL < p->length; k++) p->terms[k] = p->terms[k + 1ULL];
      p->length--;
    } else {
      p->terms[pos].coeff = sum;
    }
    return 1ULL;
  }
  if (p->length >= CGS_MAX_TERMS) return 0ULL;
  for (u64 k = p->length; k > pos; k--) p->terms[k] = p->terms[k - 1ULL];
  p->terms[pos].ey = ey;
  p->terms[pos].ex = ex;
  if (!cgs_mpoly_copy(ctx, &p->terms[pos].coeff, coeff)) return 0ULL;
  p->length++;
  return 1ULL;
}

u64 cgs_ppoly_add_term_1p(FlintPolyCtx *ctx, cgs_ppoly_t *p,
                          i64 coeff, u64 ey, u64 ex, u64 ea) {
  if (coeff == 0) return 1ULL;
  u64 ch = bi_from_i64(ctx->pool, coeff);
  if (ch == 0ULL) return 0ULL;
  fmpz_mpoly_t cm;
  cgs_mpoly_init(&cm, 1ULL);
  u32 e[1] = { (u32)ea };
  if (!fmpz_mpoly_push_term(ctx->arena, &cm, ch, e)) return 0ULL;
  if (!fmpz_mpoly_sort_combine(ctx, &cm)) return 0ULL;
  return cgs_ppoly_add_term_mpoly(ctx, p, &cm, ey, ex);
}

u64 cgs_ppoly_add_term_2p(FlintPolyCtx *ctx, cgs_ppoly_t *p,
                          i64 coeff, u64 ey, u64 ex, u64 ea, u64 eb) {
  if (coeff == 0) return 1ULL;
  u64 ch = bi_from_i64(ctx->pool, coeff);
  if (ch == 0ULL) return 0ULL;
  fmpz_mpoly_t cm;
  cgs_mpoly_init(&cm, 2ULL);
  u32 e[2] = { (u32)ea, (u32)eb };
  if (!fmpz_mpoly_push_term(ctx->arena, &cm, ch, e)) return 0ULL;
  if (!fmpz_mpoly_sort_combine(ctx, &cm)) return 0ULL;
  return cgs_ppoly_add_term_mpoly(ctx, p, &cm, ey, ex);
}

static u64 cgs_ppoly_scale_shift(FlintPolyCtx *ctx, cgs_ppoly_t *out, const cgs_ppoly_t *p,
                                 const fmpz_mpoly_t *s, u64 dey, u64 dex) {
  cgs_ppoly_zero(out, p->nparams);
  if (s->length == 0ULL) return 1ULL;
  for (u64 i = 0; i < p->length; i++) {
    fmpz_mpoly_t prod;
    cgs_mpoly_init(&prod, p->nparams);
    if (!fmpz_mpoly_mul(ctx, &prod, &p->terms[i].coeff, s)) return 0ULL;
    if (prod.length > 0ULL) {
      if (out->length >= CGS_MAX_TERMS) return 0ULL;
      out->terms[out->length].ey = p->terms[i].ey + dey;
      out->terms[out->length].ex = p->terms[i].ex + dex;
      out->terms[out->length].coeff = prod;
      out->length++;
    }
  }
  return 1ULL;
}

static u64 cgs_ppoly_sub(FlintPolyCtx *ctx, cgs_ppoly_t *out,
                         const cgs_ppoly_t *a, const cgs_ppoly_t *b) {
  cgs_ppoly_t tmp;
  if (!cgs_ppoly_copy(ctx, &tmp, a)) return 0ULL;
  for (u64 i = 0; i < b->length; i++) {
    fmpz_mpoly_t neg;
    cgs_mpoly_init(&neg, b->nparams);
    if (!fmpz_mpoly_neg(ctx, &neg, &b->terms[i].coeff)) return 0ULL;
    if (!cgs_ppoly_add_term_mpoly(ctx, &tmp, &neg, b->terms[i].ey, b->terms[i].ex)) return 0ULL;
  }
  return cgs_ppoly_copy(ctx, out, &tmp);
}

/* Strip integer content (always invertible over Q) and canonicalize leading sign > 0. */
static u64 cgs_ppoly_strip_int_content(FlintPolyCtx *ctx, cgs_ppoly_t *p) {
  if (p->length == 0ULL) return 1ULL;
  u64 g = BI_ZERO;
  for (u64 i = 0; i < p->length; i++) {
    const fmpz_mpoly_t *c = &p->terms[i].coeff;
    for (u64 j = 0; j < c->length; j++) {
      u64 cj = c->coeffs[j];
      if (cj == BI_ZERO) continue;
      if (bi_is_neg(ctx->pool, cj)) cj = bi_neg(ctx->pool, cj);
      g = (g == BI_ZERO) ? cj : bi_gcd(ctx->pool, g, cj);
      if (g == BI_ONE) break;
    }
    if (g == BI_ONE) break;
  }
  if (g != BI_ZERO && g != BI_ONE) {
    for (u64 i = 0; i < p->length; i++) {
      fmpz_mpoly_t *c = &p->terms[i].coeff;
      for (u64 j = 0; j < c->length; j++) {
        u64 q = bi_divmod(ctx->pool, c->coeffs[j], g, NULL);
        if (q == 0ULL) return 0ULL;
        c->coeffs[j] = q;
      }
    }
  }
  /* Canonicalize sign of leading term's leading coeff > 0 */
  if (p->terms[0].coeff.length > 0ULL &&
      bi_is_neg(ctx->pool, p->terms[0].coeff.coeffs[0])) {
    for (u64 i = 0; i < p->length; i++) {
      fmpz_mpoly_t neg;
      cgs_mpoly_init(&neg, p->nparams);
      if (!fmpz_mpoly_neg(ctx, &neg, &p->terms[i].coeff)) return 0ULL;
      p->terms[i].coeff = neg;
    }
  }
  return 1ULL;
}

/* ============================================================================
 * 3. Stratum Constraint Engine: E (vanishing) & N (non-vanishing) over Z[params]
 * ============================================================================ */

/* Check if a 2-param equation e(a, b) = 0 is simple linear in one var:
 * returns 0 = none, 1 = (a = val_q) for constant, 2 = (b = val_q) for constant. */
static int cgs_mpoly2_is_var_eq_const(BiPool *pool, const fmpz_mpoly_t *e,
                                      BigRat *val_out) {
  if (e->nvars != 2ULL || e->length == 0ULL || e->length > 2ULL) return 0;
  u32 ea0 = e->exps[0], eb0 = e->exps[1];
  int which = 0;
  if (ea0 == 1U && eb0 == 0U) which = 1;
  else if (ea0 == 0U && eb0 == 1U) which = 2;
  else return 0;
  u64 c1 = e->coeffs[0];
  u64 c0 = BI_ZERO;
  if (e->length == 2ULL) {
    if (e->exps[2] != 0U || e->exps[3] != 0U) return 0;
    c0 = e->coeffs[1];
  }
  u64 neg_c0 = bi_neg(pool, c0);
  if (!br_normalize(pool, val_out, neg_c0, c1)) return 0;
  return which;
}

/* Substitute var `v` (0=a, 1=b) = val_q (num/den) into 2-param p, clearing den^max_deg. */
static u64 cgs_mpoly2_subst_rat(FlintPolyCtx *ctx, fmpz_mpoly_t *out,
                                const fmpz_mpoly_t *p, int var_idx, const BigRat *q,
                                u64 *scale_pow_out) {
  u64 max_d = 0ULL;
  for (u64 i = 0; i < p->length; i++) {
    u64 d = (u64)p->exps[2ULL * i + (u64)var_idx];
    if (d > max_d) max_d = d;
  }
  if (scale_pow_out) *scale_pow_out = max_d;
  cgs_mpoly_init(out, 2ULL);
  for (u64 i = 0; i < p->length; i++) {
    u64 d = (u64)p->exps[2ULL * i + (u64)var_idx];
    u64 c = p->coeffs[i];
    for (u64 k = 0; k < d; k++) c = bi_mul(ctx->pool, c, q->num);
    for (u64 k = d; k < max_d; k++) c = bi_mul(ctx->pool, c, q->den);
    if (c == BI_ZERO) continue;
    u32 e[2] = { p->exps[2ULL * i], p->exps[2ULL * i + 1ULL] };
    e[var_idx] = 0U;
    if (!fmpz_mpoly_push_term(ctx->arena, out, c, e)) return 0ULL;
  }
  return fmpz_mpoly_sort_combine(ctx, out);
}

/* Reduce every term of ppol modulo stratum E, keeping relative scaling exact! */
static u64 cgs_reduce_ppoly_mod_E(FlintPolyCtx *ctx, cgs_ppoly_t *p, const cgs_stratum_t *st) {
  if (p->length == 0ULL || st->n_E == 0ULL) return 1ULL;
  if (st->nparams == 1ULL) {
    /* Reduce each coeff modulo E[0]; scale entire p uniformly by lc(e)^max_steps */
    fmpz_poly_t pe;
    if (!cgs_mpoly_to_zpoly(ctx, &pe, &st->E[0])) return 0ULL;
    if (pe.length <= 1ULL) return 1ULL;
    u64 deg_e = pe.length - 1ULL;
    u64 lc_e = pe.coeffs[deg_e];
    u64 max_steps = 0ULL;
    fmpz_poly_t pcs[CGS_MAX_TERMS];
    for (u64 i = 0; i < p->length; i++) {
      if (!cgs_mpoly_to_zpoly(ctx, &pcs[i], &p->terms[i].coeff)) return 0ULL;
      if (pcs[i].length > deg_e) {
        u64 s = (pcs[i].length - 1ULL) - deg_e + 1ULL;
        if (s > max_steps) max_steps = s;
      }
    }
    cgs_ppoly_t out;
    cgs_ppoly_zero(&out, 1ULL);
    for (u64 i = 0; i < p->length; i++) {
      fmpz_poly_t rem;
      cci_zpoly_init(&rem);
      u64 steps_i = (pcs[i].length > deg_e) ? ((pcs[i].length - 1ULL) - deg_e + 1ULL) : 0ULL;
      if (steps_i > 0ULL) {
        if (!fmpz_poly_pseudo_rem(ctx, &rem, &pcs[i], &pe)) return 0ULL;
      } else {
        if (!fmpz_poly_set(ctx->arena, &rem, &pcs[i])) return 0ULL;
      }
      if (rem.length == 0ULL) continue;
      /* Multiply by lc_e^(max_steps - steps_i) so all terms share exact same scale! */
      u64 sc = BI_ONE;
      for (u64 k = steps_i; k < max_steps; k++) sc = bi_mul(ctx->pool, sc, lc_e);
      if (sc != BI_ONE) {
        fmpz_poly_t scaled;
        cci_zpoly_init(&scaled);
        if (!fmpz_poly_scalar_mul_fmpz(ctx, &scaled, &rem, sc)) return 0ULL;
        rem = scaled;
      }
      fmpz_mpoly_t rm;
      if (!cgs_zpoly_to_mpoly(ctx, &rm, &rem)) return 0ULL;
      if (!cgs_ppoly_add_term_mpoly(ctx, &out, &rm, p->terms[i].ey, p->terms[i].ex)) return 0ULL;
    }
    if (!cgs_ppoly_copy(ctx, p, &out)) return 0ULL;
    return cgs_ppoly_strip_int_content(ctx, p);
  }
  /* 2-param: apply linear var=const substitutions uniformly with denominator clearing */
  for (u64 k = 0; k < st->n_E; k++) {
    BigRat q;
    int which = cgs_mpoly2_is_var_eq_const(ctx->pool, &st->E[k], &q);
    if (which <= 0) continue;
    u64 max_d = 0ULL;
    for (u64 i = 0; i < p->length; i++) {
      const fmpz_mpoly_t *c = &p->terms[i].coeff;
      for (u64 t = 0; t < c->length; t++) {
        u64 d = (u64)c->exps[2ULL * t + (u64)(which - 1)];
        if (d > max_d) max_d = d;
      }
    }
    cgs_ppoly_t out;
    cgs_ppoly_zero(&out, 2ULL);
    for (u64 i = 0; i < p->length; i++) {
      u64 d_i = 0ULL;
      fmpz_mpoly_t sub;
      if (!cgs_mpoly2_subst_rat(ctx, &sub, &p->terms[i].coeff, which - 1, &q, &d_i)) return 0ULL;
      if (sub.length == 0ULL) continue;
      u64 sc = BI_ONE;
      for (u64 s = d_i; s < max_d; s++) sc = bi_mul(ctx->pool, sc, q.den);
      if (sc != BI_ONE) {
        for (u64 t = 0; t < sub.length; t++) sub.coeffs[t] = bi_mul(ctx->pool, sub.coeffs[t], sc);
      }
      if (!cgs_ppoly_add_term_mpoly(ctx, &out, &sub, p->terms[i].ey, p->terms[i].ex)) return 0ULL;
    }
    if (!cgs_ppoly_copy(ctx, p, &out)) return 0ULL;
  }
  return cgs_ppoly_strip_int_content(ctx, p);
}

/* Certify whether parameter polynomial c is GUARANTEED non-zero on stratum (E, N). */
static int cgs_coeff_certified_nonzero(FlintPolyCtx *ctx, const fmpz_mpoly_t *c,
                                       const cgs_stratum_t *st) {
  if (c->length == 0ULL) return 0;
  if (cgs_mpoly_is_const(c)) return 1;
  fmpz_mpoly_t sf;
  if (!cgs_mpoly_sqfree(ctx, &sf, c)) return 0;
  if (cgs_mpoly_is_const(&sf)) return 1;
  /* Check 1: if E != 0 (1-param), gcd(E[0], sf) == 1 guarantees c != 0 on V(E)! */
  if (st->nparams == 1ULL && st->n_E > 0ULL) {
    fmpz_mpoly_t g;
    if (cgs_mpoly_gcd(ctx, &g, &st->E[0], &sf) && cgs_mpoly_is_const(&g)) return 1;
  }
  /* Check 2: divide sf by gcd(sf, N[k]) for all k; if reduced to const 1, c divides prod N! */
  fmpz_mpoly_t rem;
  if (!cgs_mpoly_copy(ctx, &rem, &sf)) return 0;
  for (u64 k = 0; k < st->n_N; k++) {
    fmpz_mpoly_t g;
    if (!cgs_mpoly_gcd(ctx, &g, &rem, &st->N[k])) return 0;
    if (!cgs_mpoly_is_const(&g)) {
      fmpz_mpoly_t q;
      if (!cgs_mpoly_divexact(ctx, &q, &rem, &g)) return 0;
      rem = q;
      if (cgs_mpoly_is_const(&rem)) return 1;
    }
  }
  return cgs_mpoly_is_const(&rem);
}

/* Strip any parameter content of p that is certified non-zero on stratum (E, N). */
static u64 cgs_ppoly_strip_unit_content(FlintPolyCtx *ctx, cgs_ppoly_t *p,
                                        const cgs_stratum_t *st) {
  if (p->length == 0ULL) return 1ULL;
  if (!cgs_ppoly_strip_int_content(ctx, p)) return 0ULL;
  if (p->length == 0ULL) return 1ULL;
  fmpz_mpoly_t g;
  if (!cgs_mpoly_copy(ctx, &g, &p->terms[0].coeff)) return 0ULL;
  for (u64 i = 1; i < p->length; i++) {
    fmpz_mpoly_t ng;
    if (!cgs_mpoly_gcd(ctx, &ng, &g, &p->terms[i].coeff)) return 0ULL;
    g = ng;
    if (cgs_mpoly_is_const(&g)) break;
  }
  if (!cgs_mpoly_is_const(&g) && cgs_coeff_certified_nonzero(ctx, &g, st)) {
    for (u64 i = 0; i < p->length; i++) {
      fmpz_mpoly_t q;
      if (!cgs_mpoly_divexact(ctx, &q, &p->terms[i].coeff, &g)) return 0ULL;
      p->terms[i].coeff = q;
    }
    return cgs_ppoly_strip_int_content(ctx, p);
  }
  return 1ULL;
}

/* Saturate & check consistency of stratum (E, N). Returns 1 if non-empty, 0 if provably empty. */
static int cgs_stratum_normalize(FlintPolyCtx *ctx, cgs_stratum_t *st) {
  /* Check N has no zero entries */
  for (u64 k = 0; k < st->n_N; k++) {
    if (st->N[k].length == 0ULL) return 0;
  }
  if (st->nparams == 1ULL) {
    if (st->n_E > 0ULL) {
      fmpz_mpoly_t e;
      if (!cgs_mpoly_sqfree(ctx, &e, &st->E[0])) return 0;
      if (e.length == 0ULL) {
        st->n_E = 0ULL;
      } else {
        if (cgs_mpoly_is_const(&e)) return 0; /* 1 == 0 */
        /* Saturate e against every n in N */
        for (u64 k = 0; k < st->n_N; k++) {
          fmpz_mpoly_t g;
          if (!cgs_mpoly_gcd(ctx, &g, &e, &st->N[k])) return 0;
          if (!cgs_mpoly_is_const(&g)) {
            fmpz_mpoly_t q;
            if (!cgs_mpoly_divexact(ctx, &q, &e, &g)) return 0;
            e = q;
            if (cgs_mpoly_is_const(&e)) return 0; /* V(E) subset V(N) => empty! */
          }
        }
        st->E[0] = e;
        st->n_E = 1ULL;
      }
    }
    return 1;
  }
  /* 2-parameter consistency: reduce E and N against linear equations in E */
  int changed = 1;
  while (changed) {
    changed = 0;
    for (u64 i = 0; i < st->n_E; i++) {
      if (st->E[i].length == 0ULL) continue;
      if (cgs_mpoly_is_const(&st->E[i])) return 0; /* nonzero const == 0 */
      BigRat q;
      int which = cgs_mpoly2_is_var_eq_const(ctx->pool, &st->E[i], &q);
      if (which > 0) {
        for (u64 j = 0; j < st->n_E; j++) {
          if (j == i || st->E[j].length == 0ULL) continue;
          fmpz_mpoly_t sub;
          if (!cgs_mpoly2_subst_rat(ctx, &sub, &st->E[j], which - 1, &q, NULL)) return 0;
          if (!fmpz_mpoly_equal(ctx->pool, &sub, &st->E[j])) {
            st->E[j] = sub;
            changed = 1;
          }
        }
        for (u64 k = 0; k < st->n_N; k++) {
          fmpz_mpoly_t sub;
          if (!cgs_mpoly2_subst_rat(ctx, &sub, &st->N[k], which - 1, &q, NULL)) return 0;
          if (sub.length == 0ULL) return 0; /* N[k] vanishes on V(E) => empty! */
          st->N[k] = sub;
        }
      }
    }
  }
  /* Compact zero E entries */
  u64 nw = 0ULL;
  for (u64 i = 0; i < st->n_E; i++) {
    if (st->E[i].length == 0ULL) continue;
    if (cgs_mpoly_is_const(&st->E[i])) return 0;
    fmpz_mpoly_t sf;
    if (!cgs_mpoly_sqfree(ctx, &sf, &st->E[i])) return 0;
    st->E[nw++] = sf;
  }
  st->n_E = nw;
  /* Check no E[i] divides any N[k] */
  for (u64 i = 0; i < st->n_E; i++) {
    for (u64 k = 0; k < st->n_N; k++) {
      fmpz_mpoly_t g;
      if (!cgs_mpoly_gcd(ctx, &g, &st->E[i], &st->N[k])) return 0;
      if (fmpz_mpoly_equal(ctx->pool, &g, &st->E[i])) return 0;
    }
  }
  return 1;
}

static int cgs_stratum_add_E(FlintPolyCtx *ctx, cgs_stratum_t *st, const fmpz_mpoly_t *c) {
  if (c->length == 0ULL) return 1;
  if (cgs_mpoly_is_const(c)) return 0;
  fmpz_mpoly_t sf;
  if (!cgs_mpoly_sqfree(ctx, &sf, c)) return 0;
  if (cgs_mpoly_is_const(&sf)) return 0;
  if (st->nparams == 1ULL) {
    if (st->n_E == 0ULL) {
      st->E[0] = sf;
      st->n_E = 1ULL;
    } else {
      fmpz_mpoly_t g;
      if (!cgs_mpoly_gcd(ctx, &g, &st->E[0], &sf)) return 0;
      if (cgs_mpoly_is_const(&g)) return 0;
      st->E[0] = g;
    }
  } else {
    if (st->n_E >= CGS_MAX_CONSTR) return 0;
    st->E[st->n_E++] = sf;
  }
  return cgs_stratum_normalize(ctx, st);
}

static int cgs_stratum_add_N(FlintPolyCtx *ctx, cgs_stratum_t *st, const fmpz_mpoly_t *c) {
  if (c->length == 0ULL) return 0;
  if (cgs_mpoly_is_const(c)) return 1;
  fmpz_mpoly_t sf;
  if (!cgs_mpoly_sqfree(ctx, &sf, c)) return 0;
  if (cgs_mpoly_is_const(&sf)) return 1;
  if (cgs_coeff_certified_nonzero(ctx, &sf, st)) return 1;
  if (st->n_N >= CGS_MAX_CONSTR) return 0; /* fail closed on constraint overflow */
  st->N[st->n_N++] = sf;
  return cgs_stratum_normalize(ctx, st);
}

/* ============================================================================
 * 4. Fraction-Free Parametric Buchberger / CGS Branch-and-Split Engine
 * ============================================================================ */

/* Pseudo-reduce `f` modulo `G[0..n_G-1]` (all G[k] have lc certified != 0 on st).
 * When `tail_reduce == 1`, `rem` and `cur` are ALWAYS scaled together without
 * sign/content stripping `cur` independently (preventing sign corruption of `rem`). */
static u64 cgs_pseudo_reduce(FlintPolyCtx *ctx, cgs_ppoly_t *rem, const cgs_ppoly_t *f,
                             const cgs_ppoly_t *G, u64 n_G, const cgs_stratum_t *st,
                             int tail_reduce) {
  cgs_ppoly_t cur;
  if (!cgs_ppoly_copy(ctx, &cur, f)) return 0ULL;
  if (!cgs_reduce_ppoly_mod_E(ctx, &cur, st)) return 0ULL;
  cgs_ppoly_zero(rem, f->nparams);

  u64 guard = 0ULL;
  while (cur.length > 0ULL && guard < 128ULL) {
    guard++;
    u64 ey = cur.terms[0].ey;
    u64 ex = cur.terms[0].ex;
    int reduced = 0;
    for (u64 k = 0; k < n_G; k++) {
      if (G[k].length == 0ULL) continue;
      u64 gey = G[k].terms[0].ey;
      u64 gex = G[k].terms[0].ex;
      if (ey >= gey && ex >= gex) {
        fmpz_mpoly_t g_lc, q_cur, q_gk;
        if (!cgs_mpoly_gcd(ctx, &g_lc, &cur.terms[0].coeff, &G[k].terms[0].coeff)) return 0ULL;
        if (!cgs_mpoly_divexact(ctx, &q_cur, &G[k].terms[0].coeff, &g_lc)) return 0ULL;
        if (!cgs_mpoly_divexact(ctx, &q_gk, &cur.terms[0].coeff, &g_lc)) return 0ULL;

        cgs_ppoly_t lhs, rhs, diff;
        if (!cgs_ppoly_scale_shift(ctx, &lhs, &cur, &q_cur, 0ULL, 0ULL)) return 0ULL;
        if (!cgs_ppoly_scale_shift(ctx, &rhs, &G[k], &q_gk, ey - gey, ex - gex)) return 0ULL;
        if (!cgs_ppoly_sub(ctx, &diff, &lhs, &rhs)) return 0ULL;
        if (tail_reduce && rem->length > 0ULL) {
          cgs_ppoly_t scaled_rem;
          if (!cgs_ppoly_scale_shift(ctx, &scaled_rem, rem, &q_cur, 0ULL, 0ULL)) return 0ULL;
          *rem = scaled_rem;
        }
        cur = diff;
        if (!tail_reduce) {
          if (!cgs_reduce_ppoly_mod_E(ctx, &cur, st)) return 0ULL;
          if (!cgs_ppoly_strip_unit_content(ctx, &cur, st)) return 0ULL;
        } else if (st->n_E > 0ULL) {
          /* Combine rem + cur before mod-E reduction so every term receives identical scale! */
          cgs_ppoly_t comb;
          if (!cgs_ppoly_copy(ctx, &comb, rem)) return 0ULL;
          for (u64 t = 0; t < cur.length; t++) {
            if (!cgs_ppoly_add_term_mpoly(ctx, &comb, &cur.terms[t].coeff,
                                          cur.terms[t].ey, cur.terms[t].ex)) return 0ULL;
          }
          if (!cgs_reduce_ppoly_mod_E(ctx, &comb, st)) return 0ULL;
          cgs_ppoly_zero(rem, f->nparams);
          cgs_ppoly_zero(&cur, f->nparams);
          for (u64 t = 0; t < comb.length; t++) {
            if (cgs_mon_cmp(comb.terms[t].ey, comb.terms[t].ex, ey, ex) > 0) {
              if (!cgs_ppoly_add_term_mpoly(ctx, rem, &comb.terms[t].coeff,
                                            comb.terms[t].ey, comb.terms[t].ex)) return 0ULL;
            } else {
              if (!cgs_ppoly_add_term_mpoly(ctx, &cur, &comb.terms[t].coeff,
                                            comb.terms[t].ey, comb.terms[t].ex)) return 0ULL;
            }
          }
        }
        reduced = 1;
        break;
      }
    }
    if (!reduced) {
      if (!tail_reduce) {
        return cgs_ppoly_copy(ctx, rem, &cur);
      }
      if (!cgs_ppoly_add_term_mpoly(ctx, rem, &cur.terms[0].coeff, ey, ex)) return 0ULL;
      for (u64 i = 0; i + 1ULL < cur.length; i++) cur.terms[i] = cur.terms[i + 1ULL];
      cur.length--;
    }
  }
  if (cur.length > 0ULL) return 0ULL; /* fail closed on reduction-guard exhaustion */
  if (!cgs_reduce_ppoly_mod_E(ctx, rem, st)) return 0ULL;
  return cgs_ppoly_strip_unit_content(ctx, rem, st);
}

static u64 cgs_spoly(FlintPolyCtx *ctx, cgs_ppoly_t *out,
                     const cgs_ppoly_t *a, const cgs_ppoly_t *b, const cgs_stratum_t *st) {
  u64 aey = a->terms[0].ey, aex = a->terms[0].ex;
  u64 bey = b->terms[0].ey, bex = b->terms[0].ex;
  u64 ley = aey > bey ? aey : bey;
  u64 lex = aex > bex ? aex : bex;
  fmpz_mpoly_t g_lc, sa, sb;
  if (!cgs_mpoly_gcd(ctx, &g_lc, &a->terms[0].coeff, &b->terms[0].coeff)) return 0ULL;
  if (!cgs_mpoly_divexact(ctx, &sa, &b->terms[0].coeff, &g_lc)) return 0ULL;
  if (!cgs_mpoly_divexact(ctx, &sb, &a->terms[0].coeff, &g_lc)) return 0ULL;
  cgs_ppoly_t t1, t2;
  if (!cgs_ppoly_scale_shift(ctx, &t1, a, &sa, ley - aey, lex - aex)) return 0ULL;
  if (!cgs_ppoly_scale_shift(ctx, &t2, b, &sb, ley - bey, lex - bex)) return 0ULL;
  if (!cgs_ppoly_sub(ctx, out, &t1, &t2)) return 0ULL;
  if (!cgs_reduce_ppoly_mod_E(ctx, out, st)) return 0ULL;
  return cgs_ppoly_strip_unit_content(ctx, out, st);
}

/* Auto-reduce basis G and classify dimension (-1 empty, 0 finite, 1 curve). */
static u64 cgs_finalize_stratum(FlintPolyCtx *ctx, cgs_system_t *sys, cgs_stratum_t *st) {
  if (sys->n_strata >= CGS_MAX_STRATA) return 0ULL; /* fail closed on strata overflow */
  /* Check for unit polynomial (LM = (0, 0)) */
  for (u64 i = 0; i < st->n_G; i++) {
    if (st->G[i].length > 0ULL && st->G[i].terms[0].ey == 0ULL && st->G[i].terms[0].ex == 0ULL) {
      cgs_ppoly_zero(&st->G[0], st->nparams);
      fmpz_mpoly_t one;
      cgs_mpoly_init(&one, st->nparams);
      if (!fmpz_mpoly_one(ctx->arena, &one)) return 0ULL;
      if (!cgs_ppoly_add_term_mpoly(ctx, &st->G[0], &one, 0ULL, 0ULL)) return 0ULL;
      st->n_G = 1ULL;
      st->dim = -1;
      st->deg_x = 0ULL;
      sys->strata[sys->n_strata++] = *st;
      return 1ULL;
    }
  }
  /* Remove generators whose LM is divisible by another generator's LM */
  cgs_ppoly_t minG[CGS_MAX_BASIS];
  u64 nMin = 0ULL;
  for (u64 i = 0; i < st->n_G; i++) {
    if (st->G[i].length == 0ULL) continue;
    int redundant = 0;
    for (u64 j = 0; j < st->n_G; j++) {
      if (j == i || st->G[j].length == 0ULL) continue;
      u64 iey = st->G[i].terms[0].ey, iex = st->G[i].terms[0].ex;
      u64 jey = st->G[j].terms[0].ey, jex = st->G[j].terms[0].ex;
      if (iey >= jey && iex >= jex) {
        if (iey > jey || iex > jex || j < i) {
          redundant = 1;
          break;
        }
      }
    }
    if (!redundant && nMin < CGS_MAX_BASIS) {
      minG[nMin++] = st->G[i];
    }
  }
  /* Tail-reduce each minimal generator against the others */
  for (u64 i = 0; i < nMin; i++) {
    cgs_ppoly_t others[CGS_MAX_BASIS];
    u64 nO = 0ULL;
    for (u64 j = 0; j < nMin; j++) {
      if (j != i) others[nO++] = minG[j];
    }
    cgs_ppoly_t red;
    if (!cgs_pseudo_reduce(ctx, &red, &minG[i], others, nO, st, 1)) return 0ULL;
    minG[i] = red;
  }
  /* Sort ascending by LM (so pure-x elimination poly comes first!) */
  for (u64 i = 0; i < nMin; i++) {
    for (u64 j = i + 1ULL; j < nMin; j++) {
      if (cgs_mon_cmp(minG[i].terms[0].ey, minG[i].terms[0].ex,
                      minG[j].terms[0].ey, minG[j].terms[0].ex) > 0) {
        cgs_ppoly_t tmp = minG[i];
        minG[i] = minG[j];
        minG[j] = tmp;
      }
    }
  }
  st->n_G = nMin;
  for (u64 i = 0; i < nMin; i++) st->G[i] = minG[i];

  /* Dimension check via pure-x and pure-y leading monomials (Dickson's Lemma) */
  int has_pure_x = 0, has_pure_y = 0;
  u64 min_dx = 0ULL;
  for (u64 i = 0; i < st->n_G; i++) {
    u64 ey = st->G[i].terms[0].ey;
    u64 ex = st->G[i].terms[0].ex;
    if (ey == 0ULL && ex > 0ULL) {
      if (!has_pure_x || ex < min_dx) min_dx = ex;
      has_pure_x = 1;
    }
    if (ex == 0ULL && ey > 0ULL) has_pure_y = 1;
  }
  st->dim = (has_pure_x && has_pure_y) ? 0 : 1;
  st->deg_x = has_pure_x ? min_dx : 0ULL;
  sys->strata[sys->n_strata++] = *st;
  return 1ULL;
}

static u64 cgs_solve_rec(FlintPolyCtx *ctx, cgs_system_t *sys,
                         const cgs_stratum_t *st_in, u64 depth) {
  if (depth > 20ULL || sys->n_strata >= CGS_MAX_STRATA) return 0ULL; /* fail closed */
  cgs_stratum_t *st = (cgs_stratum_t *)malloc(sizeof(cgs_stratum_t));
  if (!st) return 0ULL;
  *st = *st_in;
  if (!cgs_stratum_normalize(ctx, st)) { free(st); return 1ULL; }

  /* Step 1: Reduce all generators mod E, drop zeros, and ensure every LC is certified != 0 */
  u64 nw = 0ULL;
  for (u64 i = 0; i < st->n_G; i++) {
    if (!cgs_reduce_ppoly_mod_E(ctx, &st->G[i], st) ||
        !cgs_ppoly_strip_unit_content(ctx, &st->G[i], st)) {
      free(st); return 0ULL;
    }
    if (st->G[i].length > 0ULL) st->G[nw++] = st->G[i];
  }
  st->n_G = nw;

  /* Check if any generator's LC needs branching */
  for (u64 i = 0; i < st->n_G; i++) {
    const fmpz_mpoly_t *lc = &st->G[i].terms[0].coeff;
    if (!cgs_coeff_certified_nonzero(ctx, lc, st)) {
      cgs_stratum_t *br = (cgs_stratum_t *)malloc(sizeof(cgs_stratum_t));
      if (!br) { free(st); return 0ULL; }
      /* Branch 1 (Special): lc == 0 */
      *br = *st;
      if (cgs_stratum_add_E(ctx, br, lc)) {
        /* Guard against non-progressing coupled 2-param equations */
        cgs_ppoly_t chk = br->G[i];
        if (!cgs_reduce_ppoly_mod_E(ctx, &chk, br)) { free(br); free(st); return 0ULL; }
        if (chk.length > 0ULL && chk.terms[0].ey == br->G[i].terms[0].ey &&
            chk.terms[0].ex == br->G[i].terms[0].ex &&
            fmpz_mpoly_equal(ctx->pool, &chk.terms[0].coeff, lc)) {
          free(br); free(st); return 0ULL; /* unsupported coupled 2-param branch: fail closed */
        }
        if (!cgs_solve_rec(ctx, sys, br, depth + 1ULL)) { free(br); free(st); return 0ULL; }
      }
      /* Branch 2 (Generic): lc != 0 */
      *br = *st;
      if (cgs_stratum_add_N(ctx, br, lc)) {
        if (!cgs_solve_rec(ctx, sys, br, depth + 1ULL)) { free(br); free(st); return 0ULL; }
      }
      free(br);
      free(st);
      return 1ULL;
    }
  }

  /* Check immediate unit */
  for (u64 i = 0; i < st->n_G; i++) {
    if (st->G[i].terms[0].ey == 0ULL && st->G[i].terms[0].ex == 0ULL) {
      u64 ok = cgs_finalize_stratum(ctx, sys, st);
      free(st);
      return ok;
    }
  }

  /* Step 2: Complete Buchberger critical-pair queue (visits ALL (k, new_idx) for k < new_idx!) */
  u64 q_i[256], q_j[256];
  u64 q_head = 0ULL, q_tail = 0ULL;
  for (u64 i = 0; i < st->n_G; i++) {
    for (u64 j = i + 1ULL; j < st->n_G; j++) {
      if (q_tail >= 256ULL) { free(st); return 0ULL; }
      q_i[q_tail] = i;
      q_j[q_tail] = j;
      q_tail++;
    }
  }
  while (q_head < q_tail) {
    u64 i = q_i[q_head];
    u64 j = q_j[q_head];
    q_head++;
    u64 iey = st->G[i].terms[0].ey, iex = st->G[i].terms[0].ex;
    u64 jey = st->G[j].terms[0].ey, jex = st->G[j].terms[0].ex;
    /* Buchberger's first criterion: coprime leading monomials always reduce to 0 */
    if ((iey == 0ULL || jey == 0ULL) && (iex == 0ULL || jex == 0ULL)) continue;

    cgs_ppoly_t sp, rem;
    if (!cgs_spoly(ctx, &sp, &st->G[i], &st->G[j], st)) { free(st); return 0ULL; }
    if (sp.length == 0ULL) continue;
    if (!cgs_pseudo_reduce(ctx, &rem, &sp, st->G, st->n_G, st, 0)) { free(st); return 0ULL; }
    if (rem.length == 0ULL) continue;

    /* New non-zero remainder! If its LC isn't certified != 0 yet, branch & split! */
    const fmpz_mpoly_t *rlc = &rem.terms[0].coeff;
    if (!cgs_coeff_certified_nonzero(ctx, rlc, st)) {
      if (st->n_G >= CGS_MAX_BASIS) { free(st); return 0ULL; }
      cgs_stratum_t *br = (cgs_stratum_t *)malloc(sizeof(cgs_stratum_t));
      if (!br) { free(st); return 0ULL; }
      *br = *st;
      br->G[br->n_G++] = rem;
      if (cgs_stratum_add_E(ctx, br, rlc)) {
        if (!cgs_solve_rec(ctx, sys, br, depth + 1ULL)) { free(br); free(st); return 0ULL; }
      }
      *br = *st;
      br->G[br->n_G++] = rem;
      if (cgs_stratum_add_N(ctx, br, rlc)) {
        if (!cgs_solve_rec(ctx, sys, br, depth + 1ULL)) { free(br); free(st); return 0ULL; }
      }
      free(br);
      free(st);
      return 1ULL;
    }

    if (st->n_G >= CGS_MAX_BASIS) { free(st); return 0ULL; }
    u64 new_idx = st->n_G++;
    st->G[new_idx] = rem;
    if (rem.terms[0].ey == 0ULL && rem.terms[0].ex == 0ULL) {
      u64 ok = cgs_finalize_stratum(ctx, sys, st);
      free(st);
      return ok;
    }
    for (u64 k = 0; k < new_idx; k++) {
      if (q_tail >= 256ULL) { free(st); return 0ULL; }
      q_i[q_tail] = k;
      q_j[q_tail] = new_idx;
      q_tail++;
    }
  }

  u64 ok = cgs_finalize_stratum(ctx, sys, st);
  free(st);
  return ok;
}

u64 cgs_compute(FlintPolyCtx *ctx, cgs_system_t *out,
                const cgs_ppoly_t *gens, u64 n_gens) {
  memset(out, 0, sizeof(*out));
  if (n_gens == 0ULL) return 1ULL;
  if (n_gens > CGS_MAX_BASIS) return 0ULL;
  out->nparams = gens[0].nparams;

  cgs_stratum_t *root = (cgs_stratum_t *)calloc(1, sizeof(cgs_stratum_t));
  if (!root) return 0ULL;
  root->nparams = out->nparams;
  for (u64 i = 0; i < n_gens; i++) {
    if (!cgs_ppoly_copy(ctx, &root->G[root->n_G++], &gens[i])) {
      free(root);
      return 0ULL;
    }
  }
  u64 ok = cgs_solve_rec(ctx, out, root, 0ULL);
  free(root);
  return ok;
}

/* ============================================================================
 * 5. Exact 1D Real Bifurcation & Cylindrical Cell Decomposition (CAD)
 * ============================================================================ */

/* Convert a 1-param pure-x cgs_ppoly_t in Z[a][x] to cci_biv_t (var x_biv = a, var y_biv = x). */
static u64 cgs_purex_to_biv_xa(FlintPolyCtx *ctx, cci_biv_t *out, const cgs_ppoly_t *p) {
  cci_biv_zero(out);
  for (u64 i = 0; i < p->length; i++) {
    if (p->terms[i].ey != 0ULL) return 0ULL;
    u64 ex = p->terms[i].ex;
    fmpz_poly_t ca;
    if (!cgs_mpoly_to_zpoly(ctx, &ca, &p->terms[i].coeff)) return 0ULL;
    for (u64 ea = 0; ea < ca.length; ea++) {
      if (ca.coeffs[ea] != BI_ZERO) {
        if (!cci_biv_add_term_bi(ctx, out, ca.coeffs[ea], ea, ex)) return 0ULL;
      }
    }
  }
  return 1ULL;
}

/* Specialize 1-param p(x, y; a) at exact rational a = q (clearing denominators into Z[x][y]). */
static u64 cgs_ppoly_specialize_rat(FlintPolyCtx *ctx, cci_biv_t *out,
                                    const cgs_ppoly_t *p, const BigRat *q) {
  cci_biv_zero(out);
  u64 max_ea = 0ULL;
  for (u64 i = 0; i < p->length; i++) {
    const fmpz_mpoly_t *c = &p->terms[i].coeff;
    for (u64 t = 0; t < c->length; t++) {
      u64 ea = (u64)c->exps[t];
      if (ea > max_ea) max_ea = ea;
    }
  }
  for (u64 i = 0; i < p->length; i++) {
    const fmpz_mpoly_t *c = &p->terms[i].coeff;
    u64 acc = BI_ZERO;
    for (u64 t = 0; t < c->length; t++) {
      u64 ea = (u64)c->exps[t];
      u64 term = c->coeffs[t];
      for (u64 k = 0; k < ea; k++) term = bi_mul(ctx->pool, term, q->num);
      for (u64 k = ea; k < max_ea; k++) term = bi_mul(ctx->pool, term, q->den);
      acc = bi_add(ctx->pool, acc, term);
    }
    if (acc != BI_ZERO) {
      if (!cci_biv_add_term_bi(ctx, out, acc, p->terms[i].ex, p->terms[i].ey)) return 0ULL;
    }
  }
  /* Divide out ONLY the integer scalar content (never x-content, preserving vertical lines!) */
  u64 igcd = BI_ZERO;
  for (u64 ey = 0; ey < out->len_y; ey++) {
    const fmpz_poly_t *cx = &out->c[ey];
    for (u64 ex = 0; ex < cx->length; ex++) {
      if (cx->coeffs[ex] == BI_ZERO) continue;
      u64 ac = bi_is_neg(ctx->pool, cx->coeffs[ex])
                 ? bi_neg(ctx->pool, cx->coeffs[ex]) : cx->coeffs[ex];
      igcd = (igcd == BI_ZERO) ? ac : bi_gcd(ctx->pool, igcd, ac);
      if (igcd == BI_ONE) break;
    }
    if (igcd == BI_ONE) break;
  }
  if (igcd != BI_ZERO && igcd != BI_ONE) {
    for (u64 ey = 0; ey < out->len_y; ey++) {
      fmpz_poly_t qx;
      cci_zpoly_init(&qx);
      if (!fmpz_poly_scalar_divexact_fmpz(ctx, &qx, &out->c[ey], igcd)) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, &out->c[ey], &qx)) return 0ULL;
    }
  }
  cci_biv_normalise(out);
  return 1ULL;
}

/* Evaluate 1-param p(x, y; a) at exact (x, y, a) in QQbar^3 without univariate degree blowup. */
static u64 cgs_ppoly_eval_qqbar3(QqbarCtx *ctx, qqbar_t *out, const cgs_ppoly_t *p,
                                 const qqbar_t *x, const qqbar_t *y, const qqbar_t *a) {
  FlintPolyCtx *pctx = ctx->poly;
  qqbar_init(out);
  if (!qqbar_zero(ctx, out)) return 0ULL;

  /* Separate pure-x, pure-y, pure-a sums so univariate polynomials evaluate with ZERO blowup! */
  fmpz_poly_t px, py, pa;
  cci_zpoly_init(&px); cci_zpoly_init(&py); cci_zpoly_init(&pa);
  u64 c0 = BI_ZERO;
  int has_mixed = 0;
  for (u64 i = 0; i < p->length; i++) {
    u64 ey = p->terms[i].ey, ex = p->terms[i].ex;
    fmpz_poly_t ca;
    if (!cgs_mpoly_to_zpoly(pctx, &ca, &p->terms[i].coeff)) return 0ULL;
    int is_const_a = (ca.length <= 1ULL);
    if (ey == 0ULL && ex == 0ULL) {
      fmpz_poly_t s; cci_zpoly_init(&s);
      if (!fmpz_poly_add(pctx, &s, &pa, &ca)) return 0ULL;
      pa = s;
    } else if (ey == 0ULL && is_const_a) {
      fmpz_poly_t t, s; cci_zpoly_init(&t); cci_zpoly_init(&s);
      if (!fmpz_poly_fit_length(pctx->arena, &t, ex + 1ULL)) return 0ULL;
      for (u64 k = 0; k < ex; k++) t.coeffs[k] = BI_ZERO;
      t.coeffs[ex] = (ca.length > 0ULL) ? ca.coeffs[0] : BI_ZERO;
      t.length = ex + 1ULL; fmpz_poly_normalise(&t);
      if (!fmpz_poly_add(pctx, &s, &px, &t)) return 0ULL;
      px = s;
    } else if (ex == 0ULL && is_const_a) {
      fmpz_poly_t t, s; cci_zpoly_init(&t); cci_zpoly_init(&s);
      if (!fmpz_poly_fit_length(pctx->arena, &t, ey + 1ULL)) return 0ULL;
      for (u64 k = 0; k < ey; k++) t.coeffs[k] = BI_ZERO;
      t.coeffs[ey] = (ca.length > 0ULL) ? ca.coeffs[0] : BI_ZERO;
      t.length = ey + 1ULL; fmpz_poly_normalise(&t);
      if (!fmpz_poly_add(pctx, &s, &py, &t)) return 0ULL;
      py = s;
    } else {
      has_mixed = 1;
    }
  }
  (void)c0;
  qqbar_t vx, vy, va, tmp;
  qqbar_init(&vx); qqbar_init(&vy); qqbar_init(&va); qqbar_init(&tmp);
  if (!cci_zpoly_eval_qqbar(ctx, &vx, &px, x) ||
      !cci_zpoly_eval_qqbar(ctx, &vy, &py, y) ||
      !cci_zpoly_eval_qqbar(ctx, &va, &pa, a)) return 0ULL;
  if (!qqbar_add(ctx, &tmp, &vx, &vy) || !qqbar_add(ctx, out, &tmp, &va)) return 0ULL;

  if (!has_mixed) return 1ULL;
  for (u64 i = 0; i < p->length; i++) {
    u64 ey = p->terms[i].ey, ex = p->terms[i].ex;
    fmpz_poly_t ca;
    if (!cgs_mpoly_to_zpoly(pctx, &ca, &p->terms[i].coeff)) return 0ULL;
    int is_const_a = (ca.length <= 1ULL);
    if ((ey == 0ULL && ex == 0ULL) || (ey == 0ULL && is_const_a) || (ex == 0ULL && is_const_a))
      continue;
    qqbar_t cv, qx, qy, t1, t2, sum;
    qqbar_init(&cv); qqbar_init(&qx); qqbar_init(&qy);
    qqbar_init(&t1); qqbar_init(&t2); qqbar_init(&sum);
    if (!cci_zpoly_eval_qqbar(ctx, &cv, &ca, a) ||
        !qqbar_pow_ui(ctx, &qx, x, ex) ||
        !qqbar_pow_ui(ctx, &qy, y, ey) ||
        !qqbar_mul(ctx, &t1, &cv, &qx) ||
        !qqbar_mul(ctx, &t2, &t1, &qy) ||
        !qqbar_add(ctx, &sum, out, &t2)) return 0ULL;
    *out = sum;
  }
  return 1ULL;
}

/* Evaluate 1-param p(x, y; a) via certified 128-bit Arb ball arithmetic. */
static u64 cgs_ppoly_eval_arb3(ArbCtx *ac, FlintPolyCtx *pctx, arb_t *out,
                               const cgs_ppoly_t *p,
                               const arb_t *x, const arb_t *y, const arb_t *a, ulong prec) {
  arb_zero(out);
  for (u64 i = 0; i < p->length; i++) {
    fmpz_poly_t ca;
    if (!cgs_mpoly_to_zpoly(pctx, &ca, &p->terms[i].coeff)) return 0ULL;
    arb_t cv;
    arb_zero(&cv);
    for (u64 k = ca.length; k > 0ULL; k--) {
      arb_t prod, c_a;
      if (!arb_mul(ac, &prod, &cv, a, prec)) return 0ULL;
      arb_set_fmpz(&c_a, ca.coeffs[k - 1ULL]);
      if (!arb_add(ac, &cv, &prod, &c_a, prec)) return 0ULL;
    }
    arb_t px, py, t1, t2, sum;
    if (!arb_pow_ui(ac, &px, x, p->terms[i].ex, prec) ||
        !arb_pow_ui(ac, &py, y, p->terms[i].ey, prec) ||
        !arb_mul(ac, &t1, &cv, &px, prec) ||
        !arb_mul(ac, &t2, &t1, &py, prec) ||
        !arb_add(ac, &sum, out, &t2, prec)) return 0ULL;
    *out = sum;
  }
  return 1ULL;
}

static u64 cgs_ppoly_deriv_x(FlintPolyCtx *ctx, cgs_ppoly_t *out, const cgs_ppoly_t *p) {
  cgs_ppoly_zero(out, p->nparams);
  for (u64 i = 0; i < p->length; i++) {
    if (p->terms[i].ex == 0ULL) continue;
    fmpz_mpoly_t sc;
    if (!cgs_mpoly_copy(ctx, &sc, &p->terms[i].coeff)) return 0ULL;
    u64 eh = bi_from_i64(ctx->pool, (i64)p->terms[i].ex);
    for (u64 t = 0; t < sc.length; t++) sc.coeffs[t] = bi_mul(ctx->pool, sc.coeffs[t], eh);
    if (!cgs_ppoly_add_term_mpoly(ctx, out, &sc, p->terms[i].ey, p->terms[i].ex - 1ULL)) return 0ULL;
  }
  return 1ULL;
}

static u64 cgs_ppoly_deriv_y(FlintPolyCtx *ctx, cgs_ppoly_t *out, const cgs_ppoly_t *p) {
  cgs_ppoly_zero(out, p->nparams);
  for (u64 i = 0; i < p->length; i++) {
    if (p->terms[i].ey == 0ULL) continue;
    fmpz_mpoly_t sc;
    if (!cgs_mpoly_copy(ctx, &sc, &p->terms[i].coeff)) return 0ULL;
    u64 eh = bi_from_i64(ctx->pool, (i64)p->terms[i].ey);
    for (u64 t = 0; t < sc.length; t++) sc.coeffs[t] = bi_mul(ctx->pool, sc.coeffs[t], eh);
    if (!cgs_ppoly_add_term_mpoly(ctx, out, &sc, p->terms[i].ey - 1ULL, p->terms[i].ex)) return 0ULL;
  }
  return 1ULL;
}

/* Swap x <-> y in a 1-param cgs_ppoly_t. */
static u64 cgs_ppoly_swap_xy(FlintPolyCtx *ctx, cgs_ppoly_t *out, const cgs_ppoly_t *p) {
  cgs_ppoly_zero(out, p->nparams);
  for (u64 i = 0; i < p->length; i++) {
    if (!cgs_ppoly_add_term_mpoly(ctx, out, &p->terms[i].coeff,
                                  p->terms[i].ex, p->terms[i].ey)) return 0ULL;
  }
  return 1ULL;
}

/* Find exact rational sample strictly inside (lo, hi) using pure BigRat interval arithmetic
 * + certified qqbar_cmp_re (ZERO double/llround overflow or 2^-40 separation limit!). */
static u64 cgs_find_rational_between(QqbarCtx *ctx, BigRat *out,
                                     const qqbar_t *lo, const QqbarIsoInterval *lo_iv,
                                     const qqbar_t *hi, const QqbarIsoInterval *hi_iv) {
  BiPool *pool = ctx->poly->pool;
  BigRat half;
  if (!br_from_i64_pair(pool, &half, 1, 2)) return 0ULL;

  /* First try simple small-denominator candidates around the midpoint of [lo_iv->hi, hi_iv->lo] */
  BigRat a = lo_iv->hi;
  BigRat b = hi_iv->lo;
  if (br_cmp(pool, &a, &b) <= 0) {
    /* Try clean midpoint (a + b) / 2 first, then a, then b */
    BigRat sum, mid;
    if (br_add(pool, &sum, &a, &b) && br_mul(pool, &mid, &sum, &half)) {
      qqbar_t qqb; qqbar_init(&qqb);
      if (qqbar_set_fmpq(ctx, &qqb, &mid) &&
          qqbar_cmp_re(ctx, lo, &qqb) < 0 && qqbar_cmp_re(ctx, &qqb, hi) < 0) {
        /* Try a simpler dyadic rational inside [lo_iv->hi, hi_iv->lo] for human-readable samples */
        BigRat left = lo_iv->hi, right = hi_iv->lo;
        for (i64 cand_i = -8; cand_i <= 8; cand_i++) {
          BigRat q; qqbar_t qc; qqbar_init(&qc);
          if (br_from_i64_pair(pool, &q, cand_i, 1) && qqbar_set_fmpq(ctx, &qc, &q) &&
              qqbar_cmp_re(ctx, lo, &qc) < 0 && qqbar_cmp_re(ctx, &qc, hi) < 0) {
            *out = q; return 1ULL;
          }
        }
        (void)left; (void)right;
        *out = mid;
        return 1ULL;
      }
    }
  }
  /* Exact BigRat bisection between lo_iv->lo and hi_iv->hi (arbitrary precision!) */
  BigRat L = lo_iv->lo;
  BigRat R = hi_iv->hi;
  for (int iter = 0; iter < 256; iter++) {
    BigRat sum, mid;
    if (!br_add(pool, &sum, &L, &R) || !br_mul(pool, &mid, &sum, &half)) return 0ULL;
    qqbar_t qqb; qqbar_init(&qqb);
    if (!qqbar_set_fmpq(ctx, &qqb, &mid)) return 0ULL;
    i64 c_lo = qqbar_cmp_re(ctx, lo, &qqb);
    i64 c_hi = qqbar_cmp_re(ctx, &qqb, hi);
    if (c_lo < 0 && c_hi < 0) {
      *out = mid;
      return 1ULL;
    }
    if (c_lo >= 0) L = mid;
    else R = mid;
  }
  return 0ULL;
}

/* Exact multiplicity of u_star as a root of H(u, a_star) where H_au has y_biv=u, x_biv=a
 * (so H_au->c[d] is the polynomial in Z[a] multiplying u^d). */
static u64 cgs_biv_root_mult_at_alg(QqbarCtx *ctx, const cci_biv_t *H_au,
                                    const qqbar_t *u_star, const qqbar_t *a_star) {
  if (H_au->len_y == 0ULL) return 0ULL;
  u64 deg_u = H_au->len_y - 1ULL;
  qqbar_t *coeffs = (qqbar_t *)calloc((size_t)(deg_u + 1ULL), sizeof(qqbar_t));
  if (!coeffs) return 0ULL;
  for (u64 d = 0; d <= deg_u; d++) {
    qqbar_init(&coeffs[d]);
    if (H_au->c[d].length == 0ULL) {
      if (!qqbar_zero(ctx, &coeffs[d])) { free(coeffs); return 0ULL; }
    } else {
      if (!cci_zpoly_eval_qqbar(ctx, &coeffs[d], &H_au->c[d], a_star)) {
        free(coeffs);
        return 0ULL;
      }
    }
  }
  u64 mult = 0ULL;
  for (u64 ord = 0; ord <= deg_u; ord++) {
    qqbar_t acc, tmp;
    qqbar_init(&acc);
    if (!qqbar_zero(ctx, &acc)) { free(coeffs); return 0ULL; }
    for (u64 d = deg_u + 1ULL; d > ord; d--) {
      u64 idx = d - 1ULL;
      qqbar_init(&tmp);
      if (!qqbar_mul(ctx, &tmp, &acc, u_star) || !qqbar_add(ctx, &acc, &tmp, &coeffs[idx])) {
        free(coeffs);
        return 0ULL;
      }
    }
    if (!qqbar_is_zero(&acc)) break;
    mult++;
    for (u64 k = ord + 1ULL; k <= deg_u; k++) {
      qqbar_t factor, prod;
      qqbar_init(&factor); qqbar_init(&prod);
      if (!qqbar_set_si(ctx, &factor, (slong)(k - ord)) ||
          !qqbar_mul(ctx, &prod, &coeffs[k], &factor)) {
        free(coeffs);
        return 0ULL;
      }
      qqbar_set(ctx, &coeffs[k], &prod);
    }
  }
  free(coeffs);
  return mult;
}

/* Shear f(x, y, a) -> f(u - s*y, y, a) as a cgs_ppoly_t in (u, y; a). */
static u64 cgs_ppoly_shear_x(FlintPolyCtx *pctx, cgs_ppoly_t *out,
                             const cgs_ppoly_t *f, slong s) {
  cgs_ppoly_zero(out, f->nparams);
  for (u64 i = 0; i < f->length; i++) {
    const cgs_term_t *t = &f->terms[i];
    u64 ex = t->ex, ey = t->ey;
    u64 binom = BI_ONE;
    u64 spow = BI_ONE;
    u64 neg_s = bi_from_i64(pctx->pool, -s);
    if (neg_s == BI_OOM) return 0ULL;
    for (u64 k = 0; k <= ex; k++) {
      u64 fac = bi_mul(pctx->pool, binom, spow);
      if (fac == BI_OOM) return 0ULL;
      fmpz_mpoly_t sc, fc;
      cgs_mpoly_init(&sc, f->nparams);
      cgs_mpoly_init(&fc, f->nparams);
      u32 zexp[2] = { 0u, 0u };
      if (!fmpz_mpoly_push_term(pctx->arena, &fc, fac, zexp)) return 0ULL;
      if (!fmpz_mpoly_sort_combine(pctx, &fc)) return 0ULL;
      if (!fmpz_mpoly_mul(pctx, &sc, &t->coeff, &fc)) return 0ULL;
      if (!cgs_ppoly_add_term_mpoly(pctx, out, &sc, ey + k, ex - k)) return 0ULL;
      if (k < ex) {
        u64 num_bi = bi_from_i64(pctx->pool, (slong)(ex - k));
        u64 den_bi = bi_from_i64(pctx->pool, (slong)(k + 1ULL));
        if (num_bi == BI_OOM || den_bi == BI_OOM) return 0ULL;
        u64 bnum = bi_mul(pctx->pool, binom, num_bi);
        if (bnum == BI_OOM) return 0ULL;
        u64 rem_bi = BI_ZERO;
        binom = bi_divmod(pctx->pool, bnum, den_bi, &rem_bi);
        spow = bi_mul(pctx->pool, spow, neg_s);
        if (binom == BI_OOM || spow == BI_OOM) return 0ULL;
      }
    }
  }
  return 1ULL;
}

/* Compute exact sheared projection multiplicity of (x0, y0) at algebraic a_star using shear s. */
static u64 cgs_sheared_mult_at_alg(QqbarCtx *ctx, const cgs_ppoly_t *f, const cgs_ppoly_t *g,
                                   const qqbar_t *x0, const qqbar_t *y0,
                                   const qqbar_t *a_star, const fmpz_poly_t *ma, slong s) {
  FlintPolyCtx *pctx = ctx->poly;
  cgs_ppoly_t fsh, gsh;
  if (!cgs_ppoly_shear_x(pctx, &fsh, f, s) || !cgs_ppoly_shear_x(pctx, &gsh, g, s)) return 0ULL;
  cgs_ppoly_t gens[2] = { fsh, gsh };
  cgs_system_t *sh_cgs = (cgs_system_t *)calloc(1, sizeof(cgs_system_t));
  if (!sh_cgs) return 0ULL;
  if (!cgs_compute(pctx, sh_cgs, gens, 2ULL)) { free(sh_cgs); return 0ULL; }
  const cgs_stratum_t *hit = NULL;
  for (u64 idx = 0; idx < sh_cgs->n_strata; idx++) {
    const cgs_stratum_t *st = &sh_cgs->strata[idx];
    int ok = 1;
    if (st->n_E > 0ULL) {
      fmpz_poly_t pe, rem;
      if (!cgs_mpoly_to_zpoly(pctx, &pe, &st->E[0])) continue;
      cci_zpoly_init(&rem);
      if (!fmpz_poly_pseudo_rem(pctx, &rem, &pe, ma) || rem.length != 0ULL) ok = 0;
    }
    if (ok) {
      for (u64 k = 0; k < st->n_N; k++) {
        fmpz_poly_t pn, rem;
        if (!cgs_mpoly_to_zpoly(pctx, &pn, &st->N[k])) { ok = 0; break; }
        cci_zpoly_init(&rem);
        if (!fmpz_poly_pseudo_rem(pctx, &rem, &pn, ma) || rem.length == 0ULL) { ok = 0; break; }
      }
    }
    if (ok) { hit = st; break; }
  }
  if (!hit || hit->dim != 0 || hit->n_G == 0ULL) { free(sh_cgs); return 0ULL; }
  cci_biv_t hu_au;
  u64 ok_biv = cgs_purex_to_biv_xa(pctx, &hu_au, &hit->G[0]);
  free(sh_cgs);
  if (!ok_biv) return 0ULL;
  qqbar_t qs, sy, u_star;
  qqbar_init(&qs); qqbar_init(&sy); qqbar_init(&u_star);
  if (!qqbar_set_si(ctx, &qs, s) || !qqbar_mul(ctx, &sy, &qs, y0) ||
      !qqbar_add(ctx, &u_star, x0, &sy)) return 0ULL;
  return cgs_biv_root_mult_at_alg(ctx, &hu_au, &u_star, a_star);
}

/* Solve f(x, y; a*) = g(x, y; a*) = 0 EXACTLY at an irrational algebraic parameter a*! */
static u64 cgs_solve_at_alg_param(QqbarCtx *ctx, cgs_cad_cell_t *cell,
                                  const cgs_ppoly_t *f, const cgs_ppoly_t *g,
                                  const cgs_system_t *cgs, const qqbar_t *a_star) {
  FlintPolyCtx *pctx = ctx->poly;
  const fmpz_poly_t *ma = &a_star->poly; /* primitive irreducible minimal poly of a* in Z[a] */

  /* Find the CGS stratum containing a* (E(a*) == 0 && all N(a*) != 0) */
  const cgs_stratum_t *hit = NULL;
  for (u64 s = 0; s < cgs->n_strata; s++) {
    const cgs_stratum_t *st = &cgs->strata[s];
    int ok = 1;
    if (st->n_E > 0ULL) {
      fmpz_poly_t pe, rem;
      if (!cgs_mpoly_to_zpoly(pctx, &pe, &st->E[0])) continue;
      cci_zpoly_init(&rem);
      if (!fmpz_poly_pseudo_rem(pctx, &rem, &pe, ma) || rem.length != 0ULL) ok = 0;
    }
    if (ok) {
      for (u64 k = 0; k < st->n_N; k++) {
        fmpz_poly_t pn, rem;
        if (!cgs_mpoly_to_zpoly(pctx, &pn, &st->N[k])) { ok = 0; break; }
        cci_zpoly_init(&rem);
        if (!fmpz_poly_pseudo_rem(pctx, &rem, &pn, ma) || rem.length == 0ULL) { ok = 0; break; }
      }
    }
    if (ok) { hit = st; break; }
  }
  if (!hit || hit->dim < 0) return 1ULL;
  if (hit->dim > 0) {
    cell->has_common_component = 1ULL;
    return 1ULL;
  }

  /* Extract pure-x elimination poly h_x(x; a) from hit->G[0], build bivariate H_x(x, a)
   * where x_biv = x, y_biv = a, and compute norm N_x(x) = Res_a(H_x(x, a), m(a)) in Z[x]! */
  cci_biv_t hx_ax, hx_xa, ma_biv;
  if (!cgs_purex_to_biv_xa(pctx, &hx_ax, &hit->G[0])) return 0ULL;
  if (!cci_biv_swap_xy(pctx, &hx_xa, &hx_ax)) return 0ULL; /* x_biv = x, y_biv = a */
  cci_biv_zero(&ma_biv);
  for (u64 ea = 0; ea < ma->length; ea++) {
    if (ma->coeffs[ea] != BI_ZERO) {
      if (!cci_biv_add_term_bi(pctx, &ma_biv, ma->coeffs[ea], 0ULL, ea)) return 0ULL;
    }
  }
  fmpz_poly_t norm_x;
  if (!cci_biv_subresultant(pctx, &norm_x, NULL, &hx_xa, &ma_biv)) return 0ULL;

  /* Similarly compute swapped CGS (eliminating x to get h_y(y; a)) -> N_y(y) in Z[y] */
  cgs_ppoly_t fs, gs;
  if (!cgs_ppoly_swap_xy(pctx, &fs, f) || !cgs_ppoly_swap_xy(pctx, &gs, g)) return 0ULL;
  cgs_ppoly_t sw_gens[2] = { fs, gs };
  cgs_system_t *sw_cgs = (cgs_system_t *)calloc(1, sizeof(cgs_system_t));
  if (!sw_cgs) return 0ULL;
  if (!cgs_compute(pctx, sw_cgs, sw_gens, 2ULL)) { free(sw_cgs); return 0ULL; }
  const cgs_stratum_t *sw_hit = NULL;
  for (u64 s = 0; s < sw_cgs->n_strata; s++) {
    const cgs_stratum_t *st = &sw_cgs->strata[s];
    int ok = 1;
    if (st->n_E > 0ULL) {
      fmpz_poly_t pe, rem;
      if (!cgs_mpoly_to_zpoly(pctx, &pe, &st->E[0])) continue;
      cci_zpoly_init(&rem);
      if (!fmpz_poly_pseudo_rem(pctx, &rem, &pe, ma) || rem.length != 0ULL) ok = 0;
    }
    if (ok) {
      for (u64 k = 0; k < st->n_N; k++) {
        fmpz_poly_t pn, rem;
        if (!cgs_mpoly_to_zpoly(pctx, &pn, &st->N[k])) { ok = 0; break; }
        cci_zpoly_init(&rem);
        if (!fmpz_poly_pseudo_rem(pctx, &rem, &pn, ma) || rem.length == 0ULL) { ok = 0; break; }
      }
    }
    if (ok) { sw_hit = st; break; }
  }
  if (!sw_hit || sw_hit->dim != 0 || sw_hit->n_G == 0ULL) { free(sw_cgs); return 1ULL; }

  cci_biv_t hy_ay, hy_ya;
  u64 sw_ok = cgs_purex_to_biv_xa(pctx, &hy_ay, &sw_hit->G[0]) &&
              cci_biv_swap_xy(pctx, &hy_ya, &hy_ay);
  free(sw_cgs);
  if (!sw_ok) return 0ULL;
  fmpz_poly_t norm_y;
  if (!cci_biv_subresultant(pctx, &norm_y, NULL, &hy_ya, &ma_biv)) return 0ULL;

  /* Isolate real roots of norm_x(x) and norm_y(y) per squarefree layer so minimal polys stay minimal! */
  qqbar_t *xr = (qqbar_t *)calloc(CCI_MAX_PTS, sizeof(qqbar_t));
  qqbar_t *yr = (qqbar_t *)calloc(CCI_MAX_PTS, sizeof(qqbar_t));
  QqbarIsoInterval *xiv = (QqbarIsoInterval *)calloc(CCI_MAX_PTS, sizeof(QqbarIsoInterval));
  QqbarIsoInterval *yiv = (QqbarIsoInterval *)calloc(CCI_MAX_PTS, sizeof(QqbarIsoInterval));
  u64 *xmult = (u64 *)calloc(CCI_MAX_PTS, sizeof(u64));
  u64 *ymult = (u64 *)calloc(CCI_MAX_PTS, sizeof(u64));
  if (!xr || !yr || !xiv || !yiv || !xmult || !ymult) {
    free(xmult); free(ymult); free(xr); free(yr); free(xiv); free(yiv);
    return 0ULL;
  }
  u64 nx = cci_zpoly_real_roots_sqfree(ctx, xr, xiv, xmult, CCI_MAX_PTS, &norm_x);
  u64 ny = cci_zpoly_real_roots_sqfree(ctx, yr, yiv, ymult, CCI_MAX_PTS, &norm_y);
  if (nx == QQBAR_ERR_COUNT || ny == QQBAR_ERR_COUNT) {
    free(xmult); free(ymult); free(xr); free(yr); free(xiv); free(yiv);
    return 0ULL;
  }

  arb_t a_arb;
  if (!qqbar_get_arb_re(ctx, &a_arb, a_star, 128ULL)) {
    free(xmult); free(ymult); free(xr); free(yr); free(xiv); free(yiv);
    return 0ULL;
  }
  arb_t *xa = (arb_t *)calloc((size_t)(nx + 1ULL), sizeof(arb_t));
  arb_t *ya = (arb_t *)calloc((size_t)(ny + 1ULL), sizeof(arb_t));
  if (!xa || !ya) {
    free(xa); free(ya); free(xmult); free(ymult); free(xr); free(yr); free(xiv); free(yiv);
    return 0ULL;
  }
  for (u64 i = 0; i < nx; i++) qqbar_get_arb_re(ctx, &xa[i], &xr[i], 128ULL);
  for (u64 j = 0; j < ny; j++) qqbar_get_arb_re(ctx, &ya[j], &yr[j], 128ULL);

  /* Derivatives for exact Jacobian tangency check */
  cgs_ppoly_t fx, fy, gx, gy;
  if (!cgs_ppoly_deriv_x(pctx, &fx, f) || !cgs_ppoly_deriv_y(pctx, &fy, f) ||
      !cgs_ppoly_deriv_x(pctx, &gx, g) || !cgs_ppoly_deriv_y(pctx, &gy, g)) {
    free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
    return 0ULL;
  }

  for (u64 i = 0; i < nx; i++) {
    for (u64 j = 0; j < ny; j++) {
      arb_t ef, eg;
      if (!cgs_ppoly_eval_arb3(ctx->arb, pctx, &ef, f, &xa[i], &ya[j], &a_arb, 128ULL)) {
        free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
        return 0ULL;
      }
      if (!arb_contains_zero(pctx->pool, &ef)) continue;
      if (!cgs_ppoly_eval_arb3(ctx->arb, pctx, &eg, g, &xa[i], &ya[j], &a_arb, 128ULL)) {
        free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
        return 0ULL;
      }
      if (!arb_contains_zero(pctx->pool, &eg)) continue;

      /* Exact QQbar trivariate certification f(x_i, y_j; a*) == 0 && g(x_i, y_j; a*) == 0 */
      qqbar_t qf, qg;
      if (!cgs_ppoly_eval_qqbar3(ctx, &qf, f, &xr[i], &yr[j], a_star)) {
        free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
        return 0ULL;
      }
      if (!qqbar_is_zero(&qf)) continue;
      if (!cgs_ppoly_eval_qqbar3(ctx, &qg, g, &xr[i], &yr[j], a_star)) {
        free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
        return 0ULL;
      }
      if (!qqbar_is_zero(&qg)) continue;

      /* Deduplicate */
      int dup = 0;
      for (u64 k = 0; k < cell->n_real_pts; k++) {
        if (qqbar_equal(ctx, &cell->pts[k].x, &xr[i]) &&
            qqbar_equal(ctx, &cell->pts[k].y, &yr[j])) { dup = 1; break; }
      }
      if (dup) continue;
      if (cell->n_real_pts >= CCI_MAX_PTS) {
        free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
        return 0ULL;
      }

      /* Exact Jacobian determinant J = fx*gy - fy*gx at (x_i, y_j, a*) */
      qqbar_t qfx, qfy, qgx, qgy, t1, t2, jac;
      u64 mult = 1ULL;
      if (cgs_ppoly_eval_qqbar3(ctx, &qfx, &fx, &xr[i], &yr[j], a_star) &&
          cgs_ppoly_eval_qqbar3(ctx, &qfy, &fy, &xr[i], &yr[j], a_star) &&
          cgs_ppoly_eval_qqbar3(ctx, &qgx, &gx, &xr[i], &yr[j], a_star) &&
          cgs_ppoly_eval_qqbar3(ctx, &qgy, &gy, &xr[i], &yr[j], a_star)) {
        qqbar_init(&t1); qqbar_init(&t2); qqbar_init(&jac);
        if (qqbar_mul(ctx, &t1, &qfx, &qgy) &&
            qqbar_mul(ctx, &t2, &qfy, &qgx) &&
            qqbar_sub(ctx, &jac, &t1, &t2) &&
            qqbar_is_zero(&jac)) {
          /* Tangent / singular intersection: compute specialized & sheared multiplicities
           * (eliminating both conjugate-of-a* overcounting and vertical/horizontal collisions). */
          u64 mx = cgs_biv_root_mult_at_alg(ctx, &hx_ax, &xr[i], a_star);
          u64 my = cgs_biv_root_mult_at_alg(ctx, &hy_ay, &yr[j], a_star);
          u64 m_ord = (mx >= 2ULL) ? mx : xmult[i];
          if (my >= 2ULL && my < m_ord) m_ord = my;
          for (slong sh = 1; sh <= 2; sh++) {
            u64 msh = cgs_sheared_mult_at_alg(ctx, f, g, &xr[i], &yr[j], a_star, ma, sh);
            if (msh >= 2ULL && msh < m_ord) m_ord = msh;
          }
          mult = (m_ord >= 2ULL) ? m_ord : 2ULL;
        }
      }

      cci_point_t *pt = &cell->pts[cell->n_real_pts++];
      qqbar_init(&pt->x); qqbar_init(&pt->y);
      qqbar_set(ctx, &pt->x, &xr[i]);
      qqbar_set(ctx, &pt->y, &yr[j]);
      pt->x_iv = xiv[i];
      pt->y_iv = yiv[j];
      pt->mult = mult;
      pt->x_approx = cci_qqbar_re_to_double(ctx, &pt->x);
      pt->y_approx = cci_qqbar_re_to_double(ctx, &pt->y);
      cell->total_mult += mult;
    }
  }
  free(xmult); free(ymult); free(xa); free(ya); free(xr); free(yr); free(xiv); free(yiv);
  return 1ULL;
}

static u64 cgs_mul_crit_factor(FlintPolyCtx *ctx, fmpz_poly_t *acc, const fmpz_poly_t *fac) {
  if (fac->length <= 1ULL) return 1ULL;
  fmpz_poly_t sf, g, q, prod;
  if (!cci_zpoly_sqfree(ctx, &sf, fac)) return 0ULL;
  if (sf.length <= 1ULL) return 1ULL;
  if (acc->length <= 1ULL) return fmpz_poly_set(ctx->arena, acc, &sf);
  cci_zpoly_init(&g); cci_zpoly_init(&q); cci_zpoly_init(&prod);
  if (!fmpz_poly_gcd(ctx, &g, acc, &sf)) return 0ULL;
  if (!fmpz_poly_divexact(ctx, &q, &sf, &g)) return 0ULL;
  if (q.length <= 1ULL) return 1ULL;
  if (!fmpz_poly_mul(ctx, &prod, acc, &q)) return 0ULL;
  return fmpz_poly_primitive_part(ctx, acc, &prod);
}

/* Project all E, N, leading coeffs, and pure-x/pure-y discriminants from a 1-param CGS. */
static u64 cgs_project_cgs_into_crit(FlintPolyCtx *pctx, fmpz_poly_t *crit_poly,
                                     const cgs_system_t *cgs) {
  for (u64 s = 0; s < cgs->n_strata; s++) {
    const cgs_stratum_t *st = &cgs->strata[s];
    for (u64 i = 0; i < st->n_E; i++) {
      fmpz_poly_t pe;
      if (!cgs_mpoly_to_zpoly(pctx, &pe, &st->E[i])) return 0ULL;
      if (!cgs_mul_crit_factor(pctx, crit_poly, &pe)) return 0ULL;
    }
    for (u64 i = 0; i < st->n_N; i++) {
      fmpz_poly_t pn;
      if (!cgs_mpoly_to_zpoly(pctx, &pn, &st->N[i])) return 0ULL;
      if (!cgs_mul_crit_factor(pctx, crit_poly, &pn)) return 0ULL;
    }
    if (st->dim == 0) {
      for (u64 k = 0; k < st->n_G; k++) {
        if (st->G[k].length == 0ULL) continue;
        fmpz_poly_t lc_a;
        if (!cgs_mpoly_to_zpoly(pctx, &lc_a, &st->G[k].terms[0].coeff)) return 0ULL;
        if (!cgs_mul_crit_factor(pctx, crit_poly, &lc_a)) return 0ULL;

        cci_biv_t gx_biv;
        if (cgs_purex_to_biv_xa(pctx, &gx_biv, &st->G[k])) {
          fmpz_poly_t disc_a;
          if (cci_biv_discriminant_y(pctx, &disc_a, &gx_biv)) {
            if (!cgs_mul_crit_factor(pctx, crit_poly, &disc_a)) return 0ULL;
          }
        }
      }
    }
  }
  return 1ULL;
}

u64 cgs_real_bifurcation_cad(QqbarCtx *ctx, cgs_cad_result_t *out,
                             const cgs_ppoly_t *f, const cgs_ppoly_t *g,
                             const cgs_system_t *cgs) {
  memset(out, 0, sizeof(*out));
  FlintPolyCtx *pctx = ctx->poly;
  cci_zpoly_init(&out->crit_poly);
  if (!fmpz_poly_one(pctx->arena, &out->crit_poly)) return 0ULL;

  /* Step 1: Project BOTH lex(y > x) CGS AND swapped lex(x > y) CGS so ALL vertical/horizontal
   * fiber bifurcations (including G[1..] such as f=x, g=y^2-a) are captured in P_crit(a)! */
  if (!cgs_project_cgs_into_crit(pctx, &out->crit_poly, cgs)) return 0ULL;
  cgs_ppoly_t fs, gs;
  if (!cgs_ppoly_swap_xy(pctx, &fs, f) || !cgs_ppoly_swap_xy(pctx, &gs, g)) return 0ULL;
  cgs_ppoly_t sw_gens[2] = { fs, gs };
  cgs_system_t *sw_cgs = (cgs_system_t *)calloc(1, sizeof(cgs_system_t));
  if (!sw_cgs) return 0ULL;
  if (!cgs_compute(pctx, sw_cgs, sw_gens, 2ULL)) {
    free(sw_cgs);
    return 0ULL;
  }
  u64 ok_sw = cgs_project_cgs_into_crit(pctx, &out->crit_poly, sw_cgs);
  free(sw_cgs);
  if (!ok_sw) return 0ULL;

  /* Step 2: Isolate ALL real critical bifurcation values a_1 < ... < a_r with certified boxes */
  QqbarIsoInterval *crit_ivs = (QqbarIsoInterval *)calloc(CCI_MAX_PTS, sizeof(QqbarIsoInterval));
  if (!crit_ivs) return 0ULL;
  u64 nc = cci_zpoly_real_roots(ctx, out->crit_vals, crit_ivs, CCI_MAX_PTS, &out->crit_poly);
  if (nc == QQBAR_ERR_COUNT || 2ULL * nc + 1ULL > CGS_MAX_CELLS) {
    free(crit_ivs);
    return 0ULL;
  }
  out->n_crit = nc;

  /* Step 3: Build all 2*nc + 1 CAD cells and solve exactly on each! */
  BigRat rat_one;
  if (!br_from_i64_pair(pctx->pool, &rat_one, 1, 1)) { free(crit_ivs); return 0ULL; }
  for (u64 idx = 0; idx <= 2ULL * nc; idx++) {
    cgs_cad_cell_t *cell = &out->cells[out->n_cells++];
    memset(cell, 0, sizeof(*cell));
    qqbar_init(&cell->a_val);

    if ((idx & 1ULL) == 1ULL) {
      /* Exact critical algebraic point a_star = crit_vals[idx / 2] */
      u64 ci = idx / 2ULL;
      cell->is_critical = 1ULL;
      qqbar_set(ctx, &cell->a_val, &out->crit_vals[ci]);
      cell->a_approx = cci_qqbar_re_to_double(ctx, &cell->a_val);
      cell->has_lo = 1; cell->lo_approx = cell->a_approx;
      cell->has_hi = 1; cell->hi_approx = cell->a_approx;

      BigRat q;
      if (qqbar_degree(&cell->a_val) == 1ULL && qqbar_get_fmpq(ctx, &q, &cell->a_val)) {
        cci_biv_t fq, gq;
        cci_result_t r;
        if (!cgs_ppoly_specialize_rat(pctx, &fq, f, &q) ||
            !cgs_ppoly_specialize_rat(pctx, &gq, g, &q) ||
            !cci_intersect(ctx, &r, &fq, &gq)) { free(crit_ivs); return 0ULL; }
        cell->has_common_component = r.has_common_component;
        cell->n_real_pts = r.n_real;
        for (u64 k = 0; k < r.n_real; k++) cell->pts[k] = r.pts[k];
        cell->total_mult = r.bezout_finite_sum;
      } else {
        /* Irrational algebraic critical parameter! */
        if (!cgs_solve_at_alg_param(ctx, cell, f, g, cgs, &cell->a_val)) {
          free(crit_ivs);
          return 0ULL;
        }
      }
    } else {
      /* Open interval cell (a_{k-1}, a_k) sampled via pure exact BigRat arithmetic */
      u64 k = idx / 2ULL;
      BigRat sample_q;
      if (nc == 0ULL) {
        if (!br_from_i64_pair(pctx->pool, &sample_q, 0, 1)) { free(crit_ivs); return 0ULL; }
      } else if (k == 0ULL) {
        cell->has_hi = 1;
        cell->hi_approx = cci_qqbar_re_to_double(ctx, &out->crit_vals[0]);
        if (!br_sub(pctx->pool, &sample_q, &crit_ivs[0].lo, &rat_one)) {
          free(crit_ivs); return 0ULL;
        }
        qqbar_t qqb; qqbar_init(&qqb);
        if (!qqbar_set_fmpq(ctx, &qqb, &sample_q)) { free(crit_ivs); return 0ULL; }
        while (qqbar_cmp_re(ctx, &qqb, &out->crit_vals[0]) >= 0) {
          BigRat next_q;
          if (!br_sub(pctx->pool, &next_q, &sample_q, &rat_one) ||
              !qqbar_set_fmpq(ctx, &qqb, &next_q)) { free(crit_ivs); return 0ULL; }
          sample_q = next_q;
        }
      } else if (k == nc) {
        cell->has_lo = 1;
        cell->lo_approx = cci_qqbar_re_to_double(ctx, &out->crit_vals[nc - 1ULL]);
        if (!br_add(pctx->pool, &sample_q, &crit_ivs[nc - 1ULL].hi, &rat_one)) {
          free(crit_ivs); return 0ULL;
        }
        qqbar_t qqb; qqbar_init(&qqb);
        if (!qqbar_set_fmpq(ctx, &qqb, &sample_q)) { free(crit_ivs); return 0ULL; }
        while (qqbar_cmp_re(ctx, &out->crit_vals[nc - 1ULL], &qqb) >= 0) {
          BigRat next_q;
          if (!br_add(pctx->pool, &next_q, &sample_q, &rat_one) ||
              !qqbar_set_fmpq(ctx, &qqb, &next_q)) { free(crit_ivs); return 0ULL; }
          sample_q = next_q;
        }
      } else {
        cell->has_lo = 1; cell->lo_approx = cci_qqbar_re_to_double(ctx, &out->crit_vals[k - 1ULL]);
        cell->has_hi = 1; cell->hi_approx = cci_qqbar_re_to_double(ctx, &out->crit_vals[k]);
        if (!cgs_find_rational_between(ctx, &sample_q,
                                       &out->crit_vals[k - 1ULL], &crit_ivs[k - 1ULL],
                                       &out->crit_vals[k], &crit_ivs[k])) {
          free(crit_ivs);
          return 0ULL;
        }
      }
      if (!qqbar_set_fmpq(ctx, &cell->a_val, &sample_q)) { free(crit_ivs); return 0ULL; }
      cell->a_approx = cci_br_to_double(pctx->pool, &sample_q);

      cci_biv_t fq, gq;
      cci_result_t r;
      if (!cgs_ppoly_specialize_rat(pctx, &fq, f, &sample_q) ||
          !cgs_ppoly_specialize_rat(pctx, &gq, g, &sample_q) ||
          !cci_intersect(ctx, &r, &fq, &gq)) { free(crit_ivs); return 0ULL; }
      cell->has_common_component = r.has_common_component;
      cell->n_real_pts = r.n_real;
      for (u64 m = 0; m < r.n_real; m++) cell->pts[m] = r.pts[m];
      cell->total_mult = r.bezout_finite_sum;
    }
  }
  free(crit_ivs);
  return 1ULL;
}

/* ============================================================================
 * 6. Pretty-Printing for CGS Strata & Real Bifurcation CAD
 * ============================================================================ */

void cgs_print_mpoly(FILE *fp, BiPool *pool, const fmpz_mpoly_t *p, u64 nparams) {
  static const char *pnames[2] = { "a", "b" };
  if (p->length == 0ULL) { fputc('0', fp); return; }
  for (u64 i = 0; i < p->length; i++) {
    u64 c = p->coeffs[i];
    u64 neg = bi_is_neg(pool, c);
    u64 ac = neg ? bi_neg(pool, c) : c;
    if (i > 0ULL) fprintf(fp, neg ? " - " : " + ");
    else if (neg) fputc('-', fp);
    int has_var = 0;
    for (u64 v = 0; v < nparams; v++) if (p->exps[i * nparams + v] > 0U) has_var = 1;
    int need_mul = 0;
    if (!has_var || ac != BI_ONE) {
      cci_print_bi(fp, pool, ac);
      need_mul = 1;
    }
    for (u64 v = 0; v < nparams; v++) {
      u32 e = p->exps[i * nparams + v];
      if (e == 0U) continue;
      if (need_mul) fputc('*', fp);
      fprintf(fp, "%s", pnames[v]);
      if (e > 1U) fprintf(fp, "^%u", e);
      need_mul = 1;
    }
  }
}

void cgs_print_ppoly(FILE *fp, BiPool *pool, const cgs_ppoly_t *p) {
  if (p->length == 0ULL) { fputc('0', fp); return; }
  for (u64 i = 0; i < p->length; i++) {
    if (i > 0ULL) fprintf(fp, " + ");
    const fmpz_mpoly_t *c = &p->terms[i].coeff;
    u64 ey = p->terms[i].ey, ex = p->terms[i].ex;
    int has_xy = (ey > 0ULL || ex > 0ULL);
    int wrap = (c->length > 1ULL && has_xy);
    if (wrap) fputc('(', fp);
    cgs_print_mpoly(fp, pool, c, p->nparams);
    if (wrap) fputc(')', fp);
    if (ey > 0ULL) {
      fprintf(fp, "*y");
      if (ey > 1ULL) fprintf(fp, "^%llu", (unsigned long long)ey);
    }
    if (ex > 0ULL) {
      fprintf(fp, "*x");
      if (ex > 1ULL) fprintf(fp, "^%llu", (unsigned long long)ex);
    }
  }
}

void cgs_print_system(FILE *fp, BiPool *pool, const cgs_system_t *sys) {
  fprintf(fp, "Comprehensive Groebner System (%llu stratum/strata, %llu param(s)):\n",
          (unsigned long long)sys->n_strata, (unsigned long long)sys->nparams);
  for (u64 s = 0; s < sys->n_strata; s++) {
    const cgs_stratum_t *st = &sys->strata[s];
    fprintf(fp, "  [Stratum %llu] dim=%lld (deg_x=%llu)\n",
            (unsigned long long)s, (long long)st->dim, (unsigned long long)st->deg_x);
    fprintf(fp, "    Condition: E={");
    for (u64 i = 0; i < st->n_E; i++) {
      if (i > 0ULL) fprintf(fp, ", ");
      cgs_print_mpoly(fp, pool, &st->E[i], st->nparams);
      fprintf(fp, "=0");
    }
    fprintf(fp, "}, N={");
    for (u64 i = 0; i < st->n_N; i++) {
      if (i > 0ULL) fprintf(fp, ", ");
      cgs_print_mpoly(fp, pool, &st->N[i], st->nparams);
      fprintf(fp, "!=0");
    }
    fprintf(fp, "}\n    Reduced lex GB (y > x):\n");
    for (u64 i = 0; i < st->n_G; i++) {
      fprintf(fp, "      g_%llu = ", (unsigned long long)i);
      cgs_print_ppoly(fp, pool, &st->G[i]);
      fputc('\n', fp);
    }
  }
}

void cgs_print_cad(FILE *fp, QqbarCtx *ctx, const cgs_cad_result_t *cad) {
  fprintf(fp, "Exact Real Bifurcation CAD (%llu critical value(s), %llu cells):\n",
          (unsigned long long)cad->n_crit, (unsigned long long)cad->n_cells);
  fprintf(fp, "  P_crit(a) = ");
  cci_print_zpoly(fp, ctx->poly->pool, &cad->crit_poly, "a");
  fputc('\n', fp);
  for (u64 c = 0; c < cad->n_cells; c++) {
    const cgs_cad_cell_t *cell = &cad->cells[c];
    if (cell->is_critical) {
      fprintf(fp, "  [Cell %2llu POINT   ] a = ", (unsigned long long)c);
      cci_print_qqbar(fp, ctx, &cell->a_val);
    } else {
      fprintf(fp, "  [Cell %2llu OPEN    ] a in (", (unsigned long long)c);
      if (cell->has_lo) fprintf(fp, "%.6g", cell->lo_approx); else fprintf(fp, "-inf");
      fprintf(fp, ", ");
      if (cell->has_hi) fprintf(fp, "%.6g", cell->hi_approx); else fprintf(fp, "+inf");
      fprintf(fp, "), sample q=");
      cci_print_qqbar(fp, ctx, &cell->a_val);
    }
    if (cell->has_common_component) {
      fprintf(fp, "  ==> 1D COMMON COMPONENT!\n");
    } else {
      fprintf(fp, "  ==> %llu real pt(s), sum(mult)=%llu",
              (unsigned long long)cell->n_real_pts, (unsigned long long)cell->total_mult);
      if (cell->n_real_pts > 0ULL) {
        fprintf(fp, " [");
        for (u64 p = 0; p < cell->n_real_pts; p++) {
          if (p > 0ULL) fprintf(fp, ", ");
          fprintf(fp, "(%.5g, %.5g)^%llu",
                  cell->pts[p].x_approx, cell->pts[p].y_approx,
                  (unsigned long long)cell->pts[p].mult);
        }
        fputc(']', fp);
      }
      fputc('\n', fp);
    }
  }
}
