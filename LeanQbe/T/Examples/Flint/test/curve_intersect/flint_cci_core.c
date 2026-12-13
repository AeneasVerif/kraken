/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact bivariate polynomial algebra in Z[x][y], Collins/Cohen subresultant PRS,
 * certified real curve-curve intersection (implicit & parametric/Bezier),
 * exact algebraic multiplicity via generic shear, and Desmos export.
 */
#include "flint_cci.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * 1. Univariate `fmpz_poly_t` & Printing Helpers
 * ============================================================================ */

void cci_zpoly_init(fmpz_poly_t *p) {
  p->coeffs = NULL;
  p->length = 0ULL;
  p->alloc = 0ULL;
}

u64 cci_zpoly_from_i64(FlintPolyCtx *ctx, fmpz_poly_t *p, const i64 *c, u64 len) {
  cci_zpoly_init(p);
  if (len == 0ULL) return 1ULL;
  if (!fmpz_poly_fit_length(ctx->arena, p, len)) return 0ULL;
  for (u64 i = 0; i < len; i++) {
    u64 h = bi_from_i64(ctx->pool, c[i]);
    if (h == 0ULL) return 0ULL;
    p->coeffs[i] = h;
  }
  p->length = len;
  fmpz_poly_normalise(p);
  return 1ULL;
}

u64 cci_zpoly_sqfree(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpz_poly_t *p) {
  cci_zpoly_init(out);
  if (p->length == 0ULL) return 1ULL;
  if (p->length == 1ULL) return fmpz_poly_one(ctx->arena, out);
  fmpz_poly_t prim, dp, g, q;
  cci_zpoly_init(&prim);
  cci_zpoly_init(&dp);
  cci_zpoly_init(&g);
  cci_zpoly_init(&q);
  if (!fmpz_poly_primitive_part(ctx, &prim, p)) return 0ULL;
  if (!fmpz_poly_derivative(ctx, &dp, &prim)) return 0ULL;
  if (!fmpz_poly_gcd(ctx, &g, &prim, &dp)) return 0ULL;
  if (g.length <= 1ULL) {
    return fmpz_poly_set(ctx->arena, out, &prim);
  }
  if (!fmpz_poly_divexact(ctx, &q, &prim, &g)) return 0ULL;
  return fmpz_poly_primitive_part(ctx, out, &q);
}

u64 cci_zpoly_pow_u64(FlintPolyCtx *ctx, fmpz_poly_t *out, const fmpz_poly_t *base, u64 e) {
  cci_zpoly_init(out);
  if (!fmpz_poly_one(ctx->arena, out)) return 0ULL;
  if (e == 0ULL) return 1ULL;
  fmpz_poly_t cur, tmp;
  cci_zpoly_init(&cur);
  cci_zpoly_init(&tmp);
  if (!fmpz_poly_set(ctx->arena, &cur, base)) return 0ULL;
  while (e > 0ULL) {
    if (e & 1ULL) {
      if (!fmpz_poly_mul(ctx, &tmp, out, &cur)) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, out, &tmp)) return 0ULL;
    }
    e >>= 1ULL;
    if (e > 0ULL) {
      if (!fmpz_poly_mul(ctx, &tmp, &cur, &cur)) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, &cur, &tmp)) return 0ULL;
    }
  }
  return 1ULL;
}

/* Evaluate univariate fmpz_poly_t at an Arb ball via Horner's rule. */
static u64 cci_zpoly_eval_arb(ArbCtx *ac, arb_t *out, const fmpz_poly_t *p,
                              const arb_t *x, ulong prec) {
  arb_zero(out);
  for (u64 i = p->length; i > 0ULL; i--) {
    arb_t prod, c_a, sum;
    if (!arb_mul(ac, &prod, out, x, prec)) return 0ULL;
    arb_set_fmpz(&c_a, p->coeffs[i - 1ULL]);
    if (!arb_add(ac, &sum, &prod, &c_a, prec)) return 0ULL;
    *out = sum;
  }
  return 1ULL;
}

/* Exact decision procedure: does h(alpha) == 0 for h in Z[x] and real alpha in QQbar?
 * Uses g = gcd(h, alpha->poly) and q = alpha->poly / g; since alpha->poly is squarefree,
 * gcd(g, q) = 1 so exactly one of g(alpha), q(alpha) is nonzero, decided cleanly in Arb! */
u64 cci_zpoly_is_zero_at_qqbar(QqbarCtx *ctx, const fmpz_poly_t *h, const qqbar_t *alpha) {
  if (h->length == 0ULL) return 1ULL;
  if (h->length == 1ULL) return 0ULL;
  FlintPolyCtx *pctx = ctx->poly;
  const fmpz_poly_t *P = &alpha->poly;
  if (P->length <= 1ULL) return 0ULL;
  fmpz_poly_t g, q;
  cci_zpoly_init(&g);
  cci_zpoly_init(&q);
  if (!fmpz_poly_gcd(pctx, &g, h, P)) return 0ULL;
  if (g.length <= 1ULL) return 0ULL;
  if (g.length == P->length) return 1ULL;
  if (!fmpz_poly_divexact(pctx, &q, P, &g)) return 0ULL;
  for (ulong wp = 128ULL; wp <= QQBAR_MAX_PREC; wp *= 2ULL) {
    arb_t a, gv, qv;
    if (!qqbar_get_arb_re(ctx, &a, alpha, wp)) break;
    if (!cci_zpoly_eval_arb(ctx->arb, &gv, &g, &a, wp)) break;
    if (!arb_contains_zero(pctx->pool, &gv)) return 0ULL;
    if (!cci_zpoly_eval_arb(ctx->arb, &qv, &q, &a, wp)) break;
    if (!arb_contains_zero(pctx->pool, &qv)) return 1ULL;
  }
  return 0ULL;
}

/* Exact multiplicity of real root `alpha` in univariate `p` in Z[x] via derivatives
 * (requires NO irreducibility assumption on `alpha->poly`!). */
u64 cci_zpoly_root_mult_exact(QqbarCtx *ctx, const fmpz_poly_t *p, const qqbar_t *alpha) {
  if (p->length <= 1ULL) return 0ULL;
  FlintPolyCtx *pctx = ctx->poly;
  fmpz_poly_t cur, deriv;
  cci_zpoly_init(&cur);
  cci_zpoly_init(&deriv);
  if (!fmpz_poly_primitive_part(pctx, &cur, p)) return 0ULL;
  u64 mult = 0ULL;
  while (cur.length > 1ULL && cci_zpoly_is_zero_at_qqbar(ctx, &cur, alpha)) {
    mult++;
    if (!fmpz_poly_derivative(pctx, &deriv, &cur)) break;
    if (deriv.length == 0ULL) break;
    if (!fmpz_poly_primitive_part(pctx, &cur, &deriv)) break;
  }
  return mult;
}

/* Tighten a stalled near-double real root's rational isolating interval [lo, hi]
 * via exact BigRat bisection so Newton/Krawczyk enters quadratic convergence immediately! */
static void cci_tighten_stalled_root(QqbarCtx *ctx, qqbar_t *root, QqbarIsoInterval *iv) {
  if (qqbar_degree(root) <= 1ULL) return;
  if (root->enclosure.real.rad.man == 0ULL || root->enclosure.real.rad.exp <= -48) return;
  BiPool *pool = ctx->poly->pool;
  const fmpz_poly_t *p = &root->poly;
  BigRat lo = iv->lo, hi = iv->hi, v_lo, v_hi;
  if (!fmpz_poly_evaluate_fmpq(pool, &v_lo, p, &lo) ||
      !fmpz_poly_evaluate_fmpq(pool, &v_hi, p, &hi)) return;
  if (v_lo.num == BI_ZERO) { qqbar_set_fmpq(ctx, root, &lo); return; }
  if (v_hi.num == BI_ZERO) { qqbar_set_fmpq(ctx, root, &hi); return; }
  int s_lo = bi_is_neg(pool, v_lo.num) ? -1 : 1;
  int s_hi = bi_is_neg(pool, v_hi.num) ? -1 : 1;
  if (s_lo == s_hi) return;

  BigRat half;
  if (!br_from_i64_pair(pool, &half, 1, 2)) return;
  for (int iter = 0; iter < 64; iter++) {
    BigRat sum, mid, vm;
    if (!br_add(pool, &sum, &lo, &hi) || !br_mul(pool, &mid, &sum, &half)) break;
    if (!fmpz_poly_evaluate_fmpq(pool, &vm, p, &mid)) break;
    if (vm.num == BI_ZERO) {
      qqbar_set_fmpq(ctx, root, &mid);
      iv->lo = mid;
      iv->hi = mid;
      return;
    }
    int s_m = bi_is_neg(pool, vm.num) ? -1 : 1;
    if (s_m == s_lo) lo = mid;
    else hi = mid;
  }
  iv->lo = lo;
  iv->hi = hi;
  arb_t alo, ahi, hull;
  if (arb_set_fmpq(ctx->arb, &alo, &lo, 256ULL) &&
      arb_set_fmpq(ctx->arb, &ahi, &hi, 256ULL) &&
      qqbar_arb_hull(ctx->arb, &hull, &alo, &ahi, 256ULL)) {
    root->enclosure.real = hull;
    arb_zero(&root->enclosure.imag);
  }
}

u64 cci_zpoly_real_roots(QqbarCtx *ctx, qqbar_t *roots, QqbarIsoInterval *ivs,
                         u64 max_roots, const fmpz_poly_t *p) {
  if (p->length <= 1ULL) return 0ULL;
  fmpz_poly_t sf;
  cci_zpoly_init(&sf);
  if (!cci_zpoly_sqfree(ctx->poly, &sf, p)) return QQBAR_ERR_COUNT;
  if (sf.length <= 1ULL) return 0ULL;
  fmpq_poly_t qp;
  qp.coeffs = sf.coeffs;
  qp.den = BI_ONE;
  qp.length = sf.length;
  qp.alloc = sf.alloc;
  if (!fmpq_poly_canonicalise(ctx->poly->pool, &qp)) return QQBAR_ERR_COUNT;

  /* Allocate scratch buffers sized to deg(sf) so qqbar_roots_fmpq_poly_real_cert can NEVER OOB! */
  u64 deg = sf.length - 1ULL;
  qqbar_t *tmp_roots = (qqbar_t *)calloc((size_t)deg, sizeof(qqbar_t));
  QqbarIsoInterval *tmp_ivs = (QqbarIsoInterval *)calloc((size_t)deg, sizeof(QqbarIsoInterval));
  if (!tmp_roots || !tmp_ivs) {
    free(tmp_roots);
    free(tmp_ivs);
    return QQBAR_ERR_COUNT;
  }
  u64 n = qqbar_roots_fmpq_poly_real_cert(ctx, tmp_roots, tmp_ivs, &qp);
  if (n == QQBAR_ERR_COUNT || n == 0ULL) {
    free(tmp_roots);
    free(tmp_ivs);
    return n;
  }
  if (n > max_roots) {
    free(tmp_roots);
    free(tmp_ivs);
    return QQBAR_ERR_COUNT;
  }

  for (u64 i = 0; i < n; i++) {
    cci_tighten_stalled_root(ctx, &tmp_roots[i], &tmp_ivs[i]);
  }

  /* Deflate all found rational linear factors from every irrational root's defining polynomial! */
  if (n > 1ULL) {
    FlintPolyCtx *pctx = ctx->poly;
    fmpz_poly_t rat_prod;
    cci_zpoly_init(&rat_prod);
    if (fmpz_poly_one(pctx->arena, &rat_prod)) {
      for (u64 i = 0; i < n; i++) {
        if (qqbar_degree(&tmp_roots[i]) == 1ULL) {
          fmpz_poly_t next_rp;
          cci_zpoly_init(&next_rp);
          if (fmpz_poly_mul(pctx, &next_rp, &rat_prod, &tmp_roots[i].poly)) {
            rat_prod = next_rp;
          }
        }
      }
      if (rat_prod.length > 1ULL) {
        for (u64 i = 0; i < n; i++) {
          if (qqbar_degree(&tmp_roots[i]) <= 1ULL) continue;
          fmpz_poly_t g, q, prim;
          cci_zpoly_init(&g);
          cci_zpoly_init(&q);
          cci_zpoly_init(&prim);
          if (fmpz_poly_gcd(pctx, &g, &tmp_roots[i].poly, &rat_prod) && g.length > 1ULL &&
              fmpz_poly_divexact(pctx, &q, &tmp_roots[i].poly, &g) &&
              fmpz_poly_primitive_part(pctx, &prim, &q) && prim.length > 1ULL) {
            if (bi_is_neg(pctx->pool, prim.coeffs[prim.length - 1ULL])) {
              fmpz_poly_t neg;
              cci_zpoly_init(&neg);
              if (fmpz_poly_neg(pctx, &neg, &prim)) prim = neg;
            }
            tmp_roots[i].poly = prim;
          }
        }
      }
    }
  }
  for (u64 i = 0; i < n; i++) {
    roots[i] = tmp_roots[i];
    if (ivs) ivs[i] = tmp_ivs[i];
  }
  free(tmp_roots);
  free(tmp_ivs);
  return n;
}

/* Isolate real roots per squarefree-decomposition layer p = prod_k z_k^k.
 * Separates multiple roots from simple roots so minimal polynomials stay minimal! */
u64 cci_zpoly_real_roots_sqfree(QqbarCtx *ctx, qqbar_t *roots, QqbarIsoInterval *ivs,
                                u64 *mults_out, u64 max_roots, const fmpz_poly_t *p) {
  if (p->length <= 1ULL) return 0ULL;
  FlintPolyCtx *pctx = ctx->poly;
  fmpz_poly_t prim, dp, c, w;
  cci_zpoly_init(&prim); cci_zpoly_init(&dp); cci_zpoly_init(&c); cci_zpoly_init(&w);
  if (!fmpz_poly_primitive_part(pctx, &prim, p)) return QQBAR_ERR_COUNT;
  if (!fmpz_poly_derivative(pctx, &dp, &prim)) return QQBAR_ERR_COUNT;
  if (!fmpz_poly_gcd(pctx, &c, &prim, &dp)) return QQBAR_ERR_COUNT;
  if (!fmpz_poly_divexact(pctx, &w, &prim, &c)) return QQBAR_ERR_COUNT;

  u64 total = 0ULL;
  u64 mult = 1ULL;
  while (w.length > 1ULL) {
    fmpz_poly_t y, z, next_c;
    cci_zpoly_init(&y); cci_zpoly_init(&z); cci_zpoly_init(&next_c);
    if (!fmpz_poly_gcd(pctx, &y, &w, &c)) return QQBAR_ERR_COUNT;
    if (!fmpz_poly_divexact(pctx, &z, &w, &y)) return QQBAR_ERR_COUNT;
    if (z.length > 1ULL) {
      u64 deg_z = z.length - 1ULL;
      qqbar_t *lr = (qqbar_t *)calloc((size_t)deg_z, sizeof(qqbar_t));
      QqbarIsoInterval *liv = (QqbarIsoInterval *)calloc((size_t)deg_z, sizeof(QqbarIsoInterval));
      if (!lr || !liv) { free(lr); free(liv); return QQBAR_ERR_COUNT; }
      u64 nl = cci_zpoly_real_roots(ctx, lr, ivs ? liv : NULL, deg_z, &z);
      if (nl == QQBAR_ERR_COUNT || total + nl > max_roots) {
        free(lr); free(liv);
        return QQBAR_ERR_COUNT;
      }
      for (u64 i = 0; i < nl; i++) {
        roots[total] = lr[i];
        if (ivs) ivs[total] = liv[i];
        if (mults_out) mults_out[total] = mult;
        total++;
      }
      free(lr);
      free(liv);
    }
    if (y.length <= 1ULL) break;
    if (!fmpz_poly_divexact(pctx, &next_c, &c, &y)) return QQBAR_ERR_COUNT;
    w = y;
    c = next_c;
    mult++;
  }
  return total;
}

double cci_bi_to_double(BiPool *pool, u64 h) {
  if (h == BI_OOM) return 0.0;
  if ((h & 1ULL) != 0ULL) {
    if (h == BI_ZERO) return 0.0;
    u64 neg = h >> 63ULL;
    u64 sx = (h >> 1ULL) | (h & BI_SIGN_BIT);
    u64 mag = neg ? (0ULL - sx) : sx;
    return neg ? -(double)mag : (double)mag;
  }
  u64 n = bi_limb_len(pool, h);
  if (n == 0ULL) return 0.0;
  u64 *buf = (u64 *)malloc((size_t)(n + 2ULL) * sizeof(u64));
  if (!buf) return 0.0;
  u64 hdr = bi_unpack_mag(pool, h, buf);
  u64 neg = hdr & 1ULL;
  u64 nl = hdr >> 1ULL;
  double acc = 0.0;
  for (u64 i = nl; i > 0ULL; i--) {
    acc = ldexp(acc, 64) + (double)buf[i - 1ULL];
  }
  free(buf);
  return neg ? -acc : acc;
}

double cci_br_to_double(BiPool *pool, const BigRat *q) {
  double d = cci_bi_to_double(pool, q->den);
  if (d == 0.0) return 0.0;
  return cci_bi_to_double(pool, q->num) / d;
}

double cci_qqbar_re_to_double(QqbarCtx *ctx, const qqbar_t *x) {
  arb_t a;
  arb_zero(&a);
  if (!qqbar_get_arb_re(ctx, &a, x, 256ULL)) return 0.0;
  if (a.mid.special != 0ULL) return 0.0;
  double m = cci_bi_to_double(ctx->poly->pool, a.mid.mant);
  int e = (int)a.mid.exp;
  return ldexp(m, e);
}

static void cci_print_bi_ex(FILE *fp, BiPool *pool, u64 h, int print_sign) {
  if (h == BI_OOM) {
    fprintf(fp, "<OOM>");
    return;
  }
  if ((h & 1ULL) != 0ULL) {
    if (h == BI_ZERO) {
      fputc('0', fp);
      return;
    }
    u64 neg = h >> 63ULL;
    u64 sx = (h >> 1ULL) | (h & BI_SIGN_BIT);
    u64 mag = neg ? (0ULL - sx) : sx;
    if (print_sign && neg) fputc('-', fp);
    fprintf(fp, "%llu", (unsigned long long)mag);
    return;
  }
  u64 n = bi_limb_len(pool, h);
  if (n == 0ULL) {
    fputc('0', fp);
    return;
  }
  u64 *limbs = (u64 *)malloc((size_t)(n + 2ULL) * sizeof(u64));
  if (!limbs) {
    fprintf(fp, "?");
    return;
  }
  u64 hdr = bi_unpack_mag(pool, h, limbs);
  u64 neg = hdr & 1ULL;
  u64 nl = hdr >> 1ULL;
  if (print_sign && neg) fputc('-', fp);
  /* Base-10^9 conversion using pure ISO C11 64-bit arithmetic (two 32-bit half-limbs) */
  u32 *chunks = (u32 *)malloc((size_t)(nl * 3ULL + 4ULL) * sizeof(u32));
  if (!chunks) {
    free(limbs);
    fprintf(fp, "?");
    return;
  }
  size_t nchunks = 0;
  while (nl > 0ULL) {
    u64 rem = 0ULL;
    for (u64 i = nl; i > 0ULL; i--) {
      u64 w = limbs[i - 1ULL];
      u64 cur_hi = (rem << 32ULL) | (w >> 32ULL);
      u64 q_hi = cur_hi / 1000000000ULL;
      rem = cur_hi % 1000000000ULL;
      u64 cur_lo = (rem << 32ULL) | (w & 0xFFFFFFFFULL);
      u64 q_lo = cur_lo / 1000000000ULL;
      rem = cur_lo % 1000000000ULL;
      limbs[i - 1ULL] = (q_hi << 32ULL) | q_lo;
    }
    chunks[nchunks++] = (u32)rem;
    while (nl > 0ULL && limbs[nl - 1ULL] == 0ULL) nl--;
  }
  if (nchunks == 0) {
    fputc('0', fp);
  } else {
    fprintf(fp, "%u", chunks[nchunks - 1]);
    for (size_t i = nchunks - 1; i > 0; i--) {
      fprintf(fp, "%09u", chunks[i - 1]);
    }
  }
  free(chunks);
  free(limbs);
}

void cci_print_bi(FILE *fp, BiPool *pool, u64 h) {
  cci_print_bi_ex(fp, pool, h, 1);
}

void cci_print_zpoly(FILE *fp, BiPool *pool, const fmpz_poly_t *p, const char *var) {
  if (p->length == 0ULL) {
    fputc('0', fp);
    return;
  }
  int first = 1;
  for (u64 i = p->length; i > 0ULL; i--) {
    u64 idx = i - 1ULL;
    u64 c = p->coeffs[idx];
    if (c == BI_ZERO) continue;
    u64 neg = (c == BI_OOM) ? 0ULL : bi_is_neg(pool, c);
    int is_one = (c == BI_ONE || c == BI_NEG_ONE);
    if (!first) {
      fprintf(fp, neg ? " - " : " + ");
    } else if (neg) {
      fputc('-', fp);
    }
    first = 0;
    if (idx == 0ULL) {
      cci_print_bi_ex(fp, pool, c, 0);
    } else {
      if (!is_one) {
        cci_print_bi_ex(fp, pool, c, 0);
        fputc('*', fp);
      }
      fprintf(fp, "%s", var);
      if (idx > 1ULL) fprintf(fp, "^%llu", (unsigned long long)idx);
    }
  }
  if (first) fputc('0', fp);
}

void cci_print_biv(FILE *fp, BiPool *pool, const cci_biv_t *f,
                   const char *vx, const char *vy) {
  if (f->len_y == 0ULL) {
    fputc('0', fp);
    return;
  }
  int first = 1;
  for (u64 j = f->len_y; j > 0ULL; j--) {
    u64 ey = j - 1ULL;
    const fmpz_poly_t *cx = &f->c[ey];
    for (u64 i = cx->length; i > 0ULL; i--) {
      u64 ex = i - 1ULL;
      u64 c = cx->coeffs[ex];
      if (c == BI_ZERO) continue;
      u64 neg = bi_is_neg(pool, c);
      u64 abs_c = neg ? bi_neg(pool, c) : c;
      if (!first) {
        fprintf(fp, neg ? " - " : " + ");
      } else if (neg) {
        fputc('-', fp);
      }
      first = 0;
      int need_mul = 0;
      if ((ex == 0ULL && ey == 0ULL) || abs_c != BI_ONE) {
        cci_print_bi(fp, pool, abs_c);
        need_mul = 1;
      }
      if (ex > 0ULL) {
        if (need_mul) fputc('*', fp);
        fprintf(fp, "%s", vx);
        if (ex > 1ULL) fprintf(fp, "^%llu", (unsigned long long)ex);
        need_mul = 1;
      }
      if (ey > 0ULL) {
        if (need_mul) fputc('*', fp);
        fprintf(fp, "%s", vy);
        if (ey > 1ULL) fprintf(fp, "^%llu", (unsigned long long)ey);
      }
    }
  }
  if (first) fputc('0', fp);
}

void cci_print_qqbar(FILE *fp, QqbarCtx *ctx, const qqbar_t *x) {
  BigRat q;
  if (qqbar_degree(x) == 1ULL && qqbar_get_fmpq(ctx, &q, x)) {
    cci_print_bi(fp, ctx->poly->pool, q.num);
    if (q.den != BI_ONE) {
      fputc('/', fp);
      cci_print_bi(fp, ctx->poly->pool, q.den);
    }
    return;
  }
  double approx = cci_qqbar_re_to_double(ctx, x);
  fprintf(fp, "%.10g [root of ", approx);
  cci_print_zpoly(fp, ctx->poly->pool, &x->poly, "t");
  fputc(']', fp);
}

/* ============================================================================
 * 2. Exact Bivariate Polynomial Algebra in Z[x][y]
 * ============================================================================ */

void cci_biv_zero(cci_biv_t *f) {
  for (u64 j = 0; j < CCI_MAX_DEG_Y; j++) cci_zpoly_init(&f->c[j]);
  f->len_y = 0ULL;
}

void cci_biv_normalise(cci_biv_t *f) {
  for (u64 j = 0; j < f->len_y; j++) fmpz_poly_normalise(&f->c[j]);
  while (f->len_y > 0ULL && f->c[f->len_y - 1ULL].length == 0ULL) {
    f->len_y--;
  }
}

u64 cci_biv_copy(FlintPolyCtx *ctx, cci_biv_t *dst, const cci_biv_t *src) {
  cci_biv_zero(dst);
  for (u64 j = 0; j < src->len_y; j++) {
    if (!fmpz_poly_set(ctx->arena, &dst->c[j], &src->c[j])) return 0ULL;
  }
  dst->len_y = src->len_y;
  cci_biv_normalise(dst);
  return 1ULL;
}

u64 cci_biv_add_term_bi(FlintPolyCtx *ctx, cci_biv_t *f, u64 coeff, u64 ex, u64 ey) {
  if (coeff == BI_ZERO) return 1ULL;
  if (ey >= CCI_MAX_DEG_Y) return 0ULL;
  fmpz_poly_t term, sum;
  cci_zpoly_init(&term);
  cci_zpoly_init(&sum);
  if (!fmpz_poly_fit_length(ctx->arena, &term, ex + 1ULL)) return 0ULL;
  for (u64 i = 0; i < ex; i++) term.coeffs[i] = BI_ZERO;
  term.coeffs[ex] = coeff;
  term.length = ex + 1ULL;
  if (!fmpz_poly_add(ctx, &sum, &f->c[ey], &term)) return 0ULL;
  if (!fmpz_poly_set(ctx->arena, &f->c[ey], &sum)) return 0ULL;
  if (ey + 1ULL > f->len_y) f->len_y = ey + 1ULL;
  cci_biv_normalise(f);
  return 1ULL;
}

u64 cci_biv_add_term_i64(FlintPolyCtx *ctx, cci_biv_t *f, i64 coeff, u64 ex, u64 ey) {
  u64 h = bi_from_i64(ctx->pool, coeff);
  if (h == 0ULL) return 0ULL;
  return cci_biv_add_term_bi(ctx, f, h, ex, ey);
}

u64 cci_biv_swap_xy(FlintPolyCtx *ctx, cci_biv_t *dst, const cci_biv_t *src) {
  cci_biv_zero(dst);
  for (u64 ey = 0; ey < src->len_y; ey++) {
    const fmpz_poly_t *cx = &src->c[ey];
    for (u64 ex = 0; ex < cx->length; ex++) {
      if (cx->coeffs[ex] != BI_ZERO) {
        if (!cci_biv_add_term_bi(ctx, dst, cx->coeffs[ex], ey, ex)) return 0ULL;
      }
    }
  }
  return 1ULL;
}

u64 cci_biv_add(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *a, const cci_biv_t *b) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  u64 m = a->len_y > b->len_y ? a->len_y : b->len_y;
  for (u64 j = 0; j < m; j++) {
    fmpz_poly_t z;
    cci_zpoly_init(&z);
    const fmpz_poly_t *pa = j < a->len_y ? &a->c[j] : &z;
    const fmpz_poly_t *pb = j < b->len_y ? &b->c[j] : &z;
    if (!fmpz_poly_add(ctx, &tmp.c[j], pa, pb)) return 0ULL;
  }
  tmp.len_y = m;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

u64 cci_biv_sub(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *a, const cci_biv_t *b) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  u64 m = a->len_y > b->len_y ? a->len_y : b->len_y;
  for (u64 j = 0; j < m; j++) {
    fmpz_poly_t z;
    cci_zpoly_init(&z);
    const fmpz_poly_t *pa = j < a->len_y ? &a->c[j] : &z;
    const fmpz_poly_t *pb = j < b->len_y ? &b->c[j] : &z;
    if (!fmpz_poly_sub(ctx, &tmp.c[j], pa, pb)) return 0ULL;
  }
  tmp.len_y = m;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

u64 cci_biv_mul(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *a, const cci_biv_t *b) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  if (a->len_y == 0ULL || b->len_y == 0ULL) return cci_biv_copy(ctx, out, &tmp);
  if (a->len_y + b->len_y - 1ULL > CCI_MAX_DEG_Y) return 0ULL;
  for (u64 i = 0; i < a->len_y; i++) {
    if (a->c[i].length == 0ULL) continue;
    for (u64 j = 0; j < b->len_y; j++) {
      if (b->c[j].length == 0ULL) continue;
      fmpz_poly_t prod, sum;
      cci_zpoly_init(&prod);
      cci_zpoly_init(&sum);
      if (!fmpz_poly_mul(ctx, &prod, &a->c[i], &b->c[j])) return 0ULL;
      if (!fmpz_poly_add(ctx, &sum, &tmp.c[i + j], &prod)) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, &tmp.c[i + j], &sum)) return 0ULL;
    }
  }
  tmp.len_y = a->len_y + b->len_y - 1ULL;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

u64 cci_biv_deriv_x(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  for (u64 j = 0; j < f->len_y; j++) {
    if (!fmpz_poly_derivative(ctx, &tmp.c[j], &f->c[j])) return 0ULL;
  }
  tmp.len_y = f->len_y;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

u64 cci_biv_deriv_y(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  if (f->len_y <= 1ULL) return cci_biv_copy(ctx, out, &tmp);
  for (u64 j = 1; j < f->len_y; j++) {
    u64 jh = bi_from_i64(ctx->pool, (i64)j);
    if (jh == 0ULL) return 0ULL;
    if (!fmpz_poly_scalar_mul_fmpz(ctx, &tmp.c[j - 1ULL], &f->c[j], jh)) return 0ULL;
  }
  tmp.len_y = f->len_y - 1ULL;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

/* Compute g(u, y) = f(u - k*y, y) by exact binomial expansion. */
u64 cci_biv_shear(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f, i64 k) {
  if (k == 0) return cci_biv_copy(ctx, out, f);
  cci_biv_t lin, res;
  cci_biv_zero(&lin);
  cci_biv_zero(&res);
  /* lin(u, y) = u - k*y */
  if (!cci_biv_add_term_i64(ctx, &lin, 1, 1ULL, 0ULL)) return 0ULL;
  if (!cci_biv_add_term_i64(ctx, &lin, -k, 0ULL, 1ULL)) return 0ULL;

  /* Precompute powers lin^0 .. lin^{max_dx} */
  u64 max_dx = 0ULL;
  for (u64 j = 0; j < f->len_y; j++) {
    if (f->c[j].length > 0ULL && f->c[j].length - 1ULL > max_dx) {
      max_dx = f->c[j].length - 1ULL;
    }
  }
  if (max_dx + f->len_y > CCI_MAX_DEG_Y) return 0ULL;
  cci_biv_t *pows = (cci_biv_t *)calloc((size_t)(max_dx + 1ULL), sizeof(cci_biv_t));
  if (!pows) return 0ULL;
  cci_biv_zero(&pows[0]);
  if (!cci_biv_add_term_i64(ctx, &pows[0], 1, 0ULL, 0ULL)) { free(pows); return 0ULL; }
  for (u64 d = 1; d <= max_dx; d++) {
    if (!cci_biv_mul(ctx, &pows[d], &pows[d - 1ULL], &lin)) { free(pows); return 0ULL; }
  }
  for (u64 ey = 0; ey < f->len_y; ey++) {
    const fmpz_poly_t *cx = &f->c[ey];
    for (u64 ex = 0; ex < cx->length; ex++) {
      u64 coeff = cx->coeffs[ex];
      if (coeff == BI_ZERO) continue;
      /* Add coeff * y^ey * pows[ex](u, y) */
      const cci_biv_t *pw = &pows[ex];
      for (u64 qy = 0; qy < pw->len_y; qy++) {
        if (pw->c[qy].length == 0ULL) continue;
        fmpz_poly_t sc, sum;
        cci_zpoly_init(&sc);
        cci_zpoly_init(&sum);
        if (!fmpz_poly_scalar_mul_fmpz(ctx, &sc, &pw->c[qy], coeff)) { free(pows); return 0ULL; }
        if (!fmpz_poly_add(ctx, &sum, &res.c[ey + qy], &sc)) { free(pows); return 0ULL; }
        if (!fmpz_poly_set(ctx->arena, &res.c[ey + qy], &sum)) { free(pows); return 0ULL; }
        if (ey + qy + 1ULL > res.len_y) res.len_y = ey + qy + 1ULL;
      }
    }
  }
  free(pows);
  cci_biv_normalise(&res);
  return cci_biv_copy(ctx, out, &res);
}

static u64 cci_biv_mul_xpoly(FlintPolyCtx *ctx, cci_biv_t *out,
                             const cci_biv_t *f, const fmpz_poly_t *s) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  if (f->len_y == 0ULL || s->length == 0ULL) return cci_biv_copy(ctx, out, &tmp);
  for (u64 j = 0; j < f->len_y; j++) {
    if (!fmpz_poly_mul(ctx, &tmp.c[j], &f->c[j], s)) return 0ULL;
  }
  tmp.len_y = f->len_y;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

static u64 cci_biv_divexact_xpoly(FlintPolyCtx *ctx, cci_biv_t *out,
                                  const cci_biv_t *f, const fmpz_poly_t *s) {
  cci_biv_t tmp;
  cci_biv_zero(&tmp);
  if (s->length == 0ULL) return 0ULL;
  for (u64 j = 0; j < f->len_y; j++) {
    if (f->c[j].length == 0ULL) continue;
    if (!fmpz_poly_divexact(ctx, &tmp.c[j], &f->c[j], s)) return 0ULL;
  }
  tmp.len_y = f->len_y;
  cci_biv_normalise(&tmp);
  return cci_biv_copy(ctx, out, &tmp);
}

u64 cci_biv_content_x(FlintPolyCtx *ctx, fmpz_poly_t *cont, const cci_biv_t *f) {
  cci_zpoly_init(cont);
  for (u64 j = 0; j < f->len_y; j++) {
    if (f->c[j].length == 0ULL) continue;
    if (cont->length == 0ULL) {
      if (!fmpz_poly_set(ctx->arena, cont, &f->c[j])) return 0ULL;
      /* Make leading coeff positive */
      if (cont->length > 0ULL && bi_is_neg(ctx->pool, cont->coeffs[cont->length - 1ULL])) {
        fmpz_poly_t neg;
        cci_zpoly_init(&neg);
        if (!fmpz_poly_neg(ctx, &neg, cont)) return 0ULL;
        if (!fmpz_poly_set(ctx->arena, cont, &neg)) return 0ULL;
      }
    } else {
      fmpz_poly_t g;
      cci_zpoly_init(&g);
      if (!fmpz_poly_gcd(ctx, &g, cont, &f->c[j])) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, cont, &g)) return 0ULL;
    }
    if (cont->length == 1ULL && cont->coeffs[0] == BI_ONE) break;
  }
  return 1ULL;
}

u64 cci_biv_primitive_part(FlintPolyCtx *ctx, cci_biv_t *out, const cci_biv_t *f) {
  if (f->len_y == 0ULL) {
    cci_biv_zero(out);
    return 1ULL;
  }
  fmpz_poly_t cont;
  if (!cci_biv_content_x(ctx, &cont, f)) return 0ULL;
  if (!cci_biv_divexact_xpoly(ctx, out, f, &cont)) return 0ULL;
  /* Canonicalize sign of leading term (highest y, highest x) > 0 */
  if (out->len_y > 0ULL) {
    const fmpz_poly_t *lc = &out->c[out->len_y - 1ULL];
    if (lc->length > 0ULL && bi_is_neg(ctx->pool, lc->coeffs[lc->length - 1ULL])) {
      for (u64 j = 0; j < out->len_y; j++) {
        fmpz_poly_t neg;
        cci_zpoly_init(&neg);
        if (!fmpz_poly_neg(ctx, &neg, &out->c[j])) return 0ULL;
        if (!fmpz_poly_set(ctx->arena, &out->c[j], &neg)) return 0ULL;
      }
    }
  }
  return 1ULL;
}

/* Exact pseudo-remainder in Z[x][y]: lc_y(b)^(deg_y(a) - deg_y(b) + 1) * a = q*b + r. */
static u64 cci_biv_pseudo_rem_y(FlintPolyCtx *ctx, cci_biv_t *r,
                                const cci_biv_t *a, const cci_biv_t *b) {
  if (b->len_y == 0ULL) return 0ULL;
  if (!cci_biv_copy(ctx, r, a)) return 0ULL;
  if (a->len_y < b->len_y) return 1ULL;
  u64 db = b->len_y - 1ULL;
  u64 steps = (a->len_y - 1ULL) - db + 1ULL;
  const fmpz_poly_t *lcb = &b->c[db];
  for (u64 s = 0; s < steps; s++) {
    u64 cur_deg = (a->len_y - 1ULL) - s;
    if (r->len_y > cur_deg && r->c[cur_deg].length > 0ULL) {
      fmpz_poly_t lcr;
      cci_zpoly_init(&lcr);
      if (!fmpz_poly_set(ctx->arena, &lcr, &r->c[cur_deg])) return 0ULL;
      if (!cci_biv_mul_xpoly(ctx, r, r, lcb)) return 0ULL;
      u64 shift = cur_deg - db;
      for (u64 j = 0; j <= db; j++) {
        fmpz_poly_t prod, diff;
        cci_zpoly_init(&prod);
        cci_zpoly_init(&diff);
        if (!fmpz_poly_mul(ctx, &prod, &lcr, &b->c[j])) return 0ULL;
        if (!fmpz_poly_sub(ctx, &diff, &r->c[j + shift], &prod)) return 0ULL;
        if (!fmpz_poly_set(ctx->arena, &r->c[j + shift], &diff)) return 0ULL;
      }
      cci_biv_normalise(r);
    } else {
      if (!cci_biv_mul_xpoly(ctx, r, r, lcb)) return 0ULL;
    }
  }
  cci_biv_normalise(r);
  return 1ULL;
}

/* Exact bivariate division a / b in Z[x][y] when b divides a exactly. */
u64 cci_biv_divexact(FlintPolyCtx *ctx, cci_biv_t *q, const cci_biv_t *a, const cci_biv_t *b) {
  cci_biv_zero(q);
  if (b->len_y == 0ULL) return 0ULL;
  if (a->len_y == 0ULL) return 1ULL;
  if (a->len_y < b->len_y) return 0ULL;
  cci_biv_t rem;
  if (!cci_biv_copy(ctx, &rem, a)) return 0ULL;
  u64 db = b->len_y - 1ULL;
  const fmpz_poly_t *lcb = &b->c[db];
  while (rem.len_y >= b->len_y) {
    u64 dr = rem.len_y - 1ULL;
    u64 shift = dr - db;
    fmpz_poly_t qt;
    cci_zpoly_init(&qt);
    if (!fmpz_poly_divexact(ctx, &qt, &rem.c[dr], lcb)) return 0ULL;
    if (!fmpz_poly_set(ctx->arena, &q->c[shift], &qt)) return 0ULL;
    if (shift + 1ULL > q->len_y) q->len_y = shift + 1ULL;
    for (u64 j = 0; j <= db; j++) {
      fmpz_poly_t prod, diff;
      cci_zpoly_init(&prod);
      cci_zpoly_init(&diff);
      if (!fmpz_poly_mul(ctx, &prod, &qt, &b->c[j])) return 0ULL;
      if (!fmpz_poly_sub(ctx, &diff, &rem.c[j + shift], &prod)) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, &rem.c[j + shift], &diff)) return 0ULL;
    }
    cci_biv_normalise(&rem);
  }
  cci_biv_normalise(q);
  return (rem.len_y == 0ULL) ? 1ULL : 0ULL;
}

/* Exact Collins/Cohen Algorithm 3.3.1 Subresultant PRS in Z[x][y]:
 * Computes res_x = Res_y(f, g) in Z[x], optional gcd_out = gcd_{Z[x,y]}(f, g),
 * and optional s1_out = degree-1 subresultant S_1(x, y) = s1(x)*y + t1(x) of (pf, pg). */
static u64 cci_biv_subresultant_ex(FlintPolyCtx *ctx, fmpz_poly_t *res_x,
                                   cci_biv_t *gcd_out, cci_biv_t *s1_out,
                                   const cci_biv_t *f, const cci_biv_t *g) {
  cci_zpoly_init(res_x);
  if (gcd_out) cci_biv_zero(gcd_out);
  if (s1_out) cci_biv_zero(s1_out);
  if (f->len_y == 0ULL || g->len_y == 0ULL) {
    if (gcd_out) {
      return cci_biv_copy(ctx, gcd_out, f->len_y == 0ULL ? g : f);
    }
    return 1ULL;
  }
  /* Factor out Z[x] contents c_f(x), c_g(x) */
  fmpz_poly_t cf, cg, c_gcd;
  cci_biv_t pf, pg;
  if (!cci_biv_content_x(ctx, &cf, f)) return 0ULL;
  if (!cci_biv_content_x(ctx, &cg, g)) return 0ULL;
  cci_zpoly_init(&c_gcd);
  if (!fmpz_poly_gcd(ctx, &c_gcd, &cf, &cg)) return 0ULL;
  if (!cci_biv_divexact_xpoly(ctx, &pf, f, &cf)) return 0ULL;
  if (!cci_biv_divexact_xpoly(ctx, &pg, g, &cg)) return 0ULL;

  u64 df = pf.len_y - 1ULL;
  u64 dg = pg.len_y - 1ULL;

  /* Vertical-line / degree-0 in y base cases */
  if (df == 0ULL || dg == 0ULL) {
    if (gcd_out) {
      if (!fmpz_poly_set(ctx->arena, &gcd_out->c[0], &c_gcd)) return 0ULL;
      gcd_out->len_y = c_gcd.length > 0ULL ? 1ULL : 0ULL;
    }
    if (c_gcd.length > 1ULL) {
      /* Common vertical line component => Res_y = 0 */
      return 1ULL;
    }
    /* Res_y(c_f * 1, g) = c_f^{dg}; Res_y(f, c_g * 1) = c_g^{df} */
    fmpz_poly_t t1, t2;
    if (!cci_zpoly_pow_u64(ctx, &t1, &cf, dg)) return 0ULL;
    if (!cci_zpoly_pow_u64(ctx, &t2, &cg, df)) return 0ULL;
    return fmpz_poly_mul(ctx, res_x, &t1, &t2);
  }

  /* Subresultant PRS on primitive parts pf, pg (df >= 1, dg >= 1) */
  cci_biv_t A, B, r;
  int sign = 1;
  if (df >= dg) {
    if (!cci_biv_copy(ctx, &A, &pf)) return 0ULL;
    if (!cci_biv_copy(ctx, &B, &pg)) return 0ULL;
  } else {
    if (!cci_biv_copy(ctx, &A, &pg)) return 0ULL;
    if (!cci_biv_copy(ctx, &B, &pf)) return 0ULL;
    if ((df & 1ULL) && (dg & 1ULL)) sign = -sign;
  }

  fmpz_poly_t g_sr, h_sr;
  cci_zpoly_init(&g_sr);
  cci_zpoly_init(&h_sr);
  if (!fmpz_poly_one(ctx->arena, &g_sr)) return 0ULL;
  if (!fmpz_poly_one(ctx->arena, &h_sr)) return 0ULL;

  while (B.len_y > 1ULL) {
    if (s1_out && B.len_y == 2ULL) {
      if (!cci_biv_copy(ctx, s1_out, &B)) return 0ULL;
    }
    u64 da = A.len_y - 1ULL;
    u64 db = B.len_y - 1ULL;
    u64 delta = da - db;
    if ((da & 1ULL) && (db & 1ULL)) sign = -sign;

    if (!cci_biv_pseudo_rem_y(ctx, &r, &A, &B)) return 0ULL;
    if (r.len_y == 0ULL) {
      /* Non-trivial curved GCD: primitive_part(B) * c_gcd */
      if (gcd_out) {
        cci_biv_t ppB;
        if (!cci_biv_primitive_part(ctx, &ppB, &B)) return 0ULL;
        if (!cci_biv_mul_xpoly(ctx, gcd_out, &ppB, &c_gcd)) return 0ULL;
      }
      cci_zpoly_init(res_x); /* Res_y = 0 */
      return 1ULL;
    }

    /* Next A = B, next B = r / (g_sr * h_sr^delta) */
    fmpz_poly_t h_pow, denom;
    if (!cci_zpoly_pow_u64(ctx, &h_pow, &h_sr, delta)) return 0ULL;
    cci_zpoly_init(&denom);
    if (!fmpz_poly_mul(ctx, &denom, &g_sr, &h_pow)) return 0ULL;

    cci_biv_t nextB;
    if (!cci_biv_divexact_xpoly(ctx, &nextB, &r, &denom)) return 0ULL;

    fmpz_poly_t new_g;
    cci_zpoly_init(&new_g);
    if (!fmpz_poly_set(ctx->arena, &new_g, &B.c[db])) return 0ULL;

    if (!cci_biv_copy(ctx, &A, &B)) return 0ULL;
    if (!cci_biv_copy(ctx, &B, &nextB)) return 0ULL;
    if (!fmpz_poly_set(ctx->arena, &g_sr, &new_g)) return 0ULL;

    /* Update h_sr = g_sr^delta / h_sr^(delta - 1) when delta >= 1 */
    if (delta == 1ULL) {
      if (!fmpz_poly_set(ctx->arena, &h_sr, &g_sr)) return 0ULL;
    } else if (delta > 1ULL) {
      fmpz_poly_t g_pow, h_pm1, new_h;
      if (!cci_zpoly_pow_u64(ctx, &g_pow, &g_sr, delta)) return 0ULL;
      if (!cci_zpoly_pow_u64(ctx, &h_pm1, &h_sr, delta - 1ULL)) return 0ULL;
      cci_zpoly_init(&new_h);
      if (!fmpz_poly_divexact(ctx, &new_h, &g_pow, &h_pm1)) return 0ULL;
      if (!fmpz_poly_set(ctx->arena, &h_sr, &new_h)) return 0ULL;
    }
  }

  /* B now has deg_y == 0 (or 0): gcd is c_gcd only */
  if (gcd_out) {
    if (!fmpz_poly_set(ctx->arena, &gcd_out->c[0], &c_gcd)) return 0ULL;
    gcd_out->len_y = c_gcd.length > 0ULL ? 1ULL : 0ULL;
  }
  if (B.len_y == 0ULL) {
    cci_zpoly_init(res_x);
    return 1ULL;
  }

  /* Exact final resultant of primitive parts: sign * B_0^(deg A) / h_sr^(deg A - 1) */
  u64 da = A.len_y - 1ULL;
  fmpz_poly_t b_pow, h_pm1, res_prim;
  if (!cci_zpoly_pow_u64(ctx, &b_pow, &B.c[0], da)) return 0ULL;
  if (!cci_zpoly_pow_u64(ctx, &h_pm1, &h_sr, da - 1ULL)) return 0ULL;
  cci_zpoly_init(&res_prim);
  if (!fmpz_poly_divexact(ctx, &res_prim, &b_pow, &h_pm1)) return 0ULL;
  if (sign < 0) {
    fmpz_poly_t neg;
    cci_zpoly_init(&neg);
    if (!fmpz_poly_neg(ctx, &neg, &res_prim)) return 0ULL;
    if (!fmpz_poly_set(ctx->arena, &res_prim, &neg)) return 0ULL;
  }

  /* Multiply back content powers cf^dg * cg^df */
  fmpz_poly_t cfp, cgp, cprod;
  if (!cci_zpoly_pow_u64(ctx, &cfp, &cf, dg)) return 0ULL;
  if (!cci_zpoly_pow_u64(ctx, &cgp, &cg, df)) return 0ULL;
  cci_zpoly_init(&cprod);
  if (!fmpz_poly_mul(ctx, &cprod, &cfp, &cgp)) return 0ULL;
  return fmpz_poly_mul(ctx, res_x, &res_prim, &cprod);
}

u64 cci_biv_subresultant(FlintPolyCtx *ctx, fmpz_poly_t *res_x, cci_biv_t *gcd_out,
                         const cci_biv_t *f, const cci_biv_t *g) {
  return cci_biv_subresultant_ex(ctx, res_x, gcd_out, NULL, f, g);
}

/* Discriminant with respect to y: (-1)^(d*(d-1)/2) * Res_y(f, df/dy) / lc_y(f) in Z[x]. */
u64 cci_biv_discriminant_y(FlintPolyCtx *ctx, fmpz_poly_t *disc_x, const cci_biv_t *f) {
  cci_zpoly_init(disc_x);
  if (f->len_y <= 1ULL) return 1ULL;
  if (f->len_y == 2ULL) return fmpz_poly_one(ctx->arena, disc_x);
  cci_biv_t df;
  if (!cci_biv_deriv_y(ctx, &df, f)) return 0ULL;
  fmpz_poly_t res;
  if (!cci_biv_subresultant(ctx, &res, NULL, f, &df)) return 0ULL;
  if (res.length == 0ULL) return 1ULL;
  u64 d = f->len_y - 1ULL;
  if (!fmpz_poly_divexact(ctx, disc_x, &res, &f->c[d])) return 0ULL;
  if (((d * (d - 1ULL)) / 2ULL) & 1ULL) {
    fmpz_poly_t neg;
    cci_zpoly_init(&neg);
    if (!fmpz_poly_neg(ctx, &neg, disc_x)) return 0ULL;
    if (!fmpz_poly_set(ctx->arena, disc_x, &neg)) return 0ULL;
  }
  return 1ULL;
}

/* ============================================================================
 * 3. Certified Evaluation (Arb Fast Filter + Exact QQbar Certification)
 * ============================================================================ */

u64 cci_biv_eval_arb(ArbCtx *ac, arb_t *out, const cci_biv_t *f,
                     const arb_t *x, const arb_t *y, ulong prec) {
  arb_zero(out);
  if (f->len_y == 0ULL) return 1ULL;
  /* Horner in y, inner Horner in x */
  for (u64 j = f->len_y; j > 0ULL; j--) {
    const fmpz_poly_t *cx = &f->c[j - 1ULL];
    arb_t val_x;
    arb_zero(&val_x);
    for (u64 i = cx->length; i > 0ULL; i--) {
      arb_t tmp, c_arb;
      if (!arb_mul(ac, &tmp, &val_x, x, prec)) return 0ULL;
      arb_set_fmpz(&c_arb, cx->coeffs[i - 1ULL]);
      if (!arb_add(ac, &val_x, &tmp, &c_arb, prec)) return 0ULL;
    }
    arb_t prod, sum;
    if (!arb_mul(ac, &prod, out, y, prec)) return 0ULL;
    if (!arb_add(ac, &sum, &prod, &val_x, prec)) return 0ULL;
    *out = sum;
  }
  return 1ULL;
}

u64 cci_biv_eval_qqbar(QqbarCtx *ctx, qqbar_t *out, const cci_biv_t *f,
                       const qqbar_t *x, const qqbar_t *y) {
  qqbar_init(out);
  if (!qqbar_zero(ctx, out)) return 0ULL;
  if (f->len_y == 0ULL) return 1ULL;
  for (u64 j = f->len_y; j > 0ULL; j--) {
    const fmpz_poly_t *cx = &f->c[j - 1ULL];
    qqbar_t val_x;
    qqbar_init(&val_x);
    if (!qqbar_zero(ctx, &val_x)) return 0ULL;
    for (u64 i = cx->length; i > 0ULL; i--) {
      qqbar_t prod, c_qb, sum;
      qqbar_init(&prod);
      qqbar_init(&c_qb);
      qqbar_init(&sum);
      if (!qqbar_mul(ctx, &prod, &val_x, x)) return 0ULL;
      if (!qqbar_set_fmpz(ctx, &c_qb, cx->coeffs[i - 1ULL])) return 0ULL;
      if (!qqbar_add(ctx, &sum, &prod, &c_qb)) return 0ULL;
      val_x = sum;
    }
    qqbar_t prod, sum;
    qqbar_init(&prod);
    qqbar_init(&sum);
    if (!qqbar_mul(ctx, &prod, out, y)) return 0ULL;
    if (!qqbar_add(ctx, &sum, &prod, &val_x)) return 0ULL;
    *out = sum;
  }
  return 1ULL;
}

u64 cci_biv_to_mpoly(FlintPolyCtx *ctx, fmpz_mpoly_t *out, const cci_biv_t *f) {
  out->coeffs = NULL;
  out->exps = NULL;
  out->length = 0ULL;
  out->alloc = 0ULL;
  out->nvars = 2ULL; /* var 0 = y, var 1 = x (lex y > x) */
  for (u64 ey = 0; ey < f->len_y; ey++) {
    const fmpz_poly_t *cx = &f->c[ey];
    for (u64 ex = 0; ex < cx->length; ex++) {
      if (cx->coeffs[ex] == BI_ZERO) continue;
      u32 e[2] = { (u32)ey, (u32)ex };
      if (!fmpz_mpoly_push_term(ctx->arena, out, cx->coeffs[ex], e)) return 0ULL;
    }
  }
  return fmpz_mpoly_sort_combine(ctx, out);
}

/* ============================================================================
 * 4. Exact Curve-Curve Intersection (`cci_intersect` + Parametric Bezier)
 * ============================================================================ */

/* Check if a point (x, y) is already in `res->pts[0..res->n_real-1]`. */
static int cci_point_exists(QqbarCtx *ctx, const cci_result_t *res,
                            const qqbar_t *x, const qqbar_t *y) {
  for (u64 i = 0; i < res->n_real; i++) {
    if (qqbar_equal(ctx, &res->pts[i].x, x) && qqbar_equal(ctx, &res->pts[i].y, y)) {
      return 1;
    }
  }
  return 0;
}

/* Exact zero-degree-blowup evaluation of univariate p(t) in Z[t] at real alpha in QQbar
 * via resultant elimination R(w) = Res_t(alpha->poly(t), w - p(t)) (deg(R) == deg(alpha)!). */
u64 cci_zpoly_eval_qqbar(QqbarCtx *ctx, qqbar_t *out,
                         const fmpz_poly_t *p, const qqbar_t *alpha) {
  qqbar_init(out);
  if (p->length == 0ULL) return qqbar_zero(ctx, out);
  if (p->length == 1ULL) return qqbar_set_fmpz(ctx, out, p->coeffs[0]);
  if (qqbar_degree(alpha) == 1ULL) {
    BigRat qa, qv;
    if (!qqbar_get_fmpq(ctx, &qa, alpha)) return 0ULL;
    if (!fmpz_poly_evaluate_fmpq(ctx->poly->pool, &qv, p, &qa)) return 0ULL;
    return qqbar_set_fmpq(ctx, out, &qv);
  }
  /* Build A(w, t) = alpha->poly(t) and B(w, t) = w - p(t) in Z[w][t] (x_biv = w, y_biv = t) */
  FlintPolyCtx *pctx = ctx->poly;
  cci_biv_t A, B;
  cci_biv_zero(&A);
  cci_biv_zero(&B);
  for (u64 i = 0; i < alpha->poly.length; i++) {
    if (alpha->poly.coeffs[i] != BI_ZERO) {
      if (!cci_biv_add_term_bi(pctx, &A, alpha->poly.coeffs[i], 0ULL, i)) return 0ULL;
    }
  }
  if (!cci_biv_add_term_i64(pctx, &B, 1, 1ULL, 0ULL)) return 0ULL; /* +w */
  for (u64 i = 0; i < p->length; i++) {
    if (p->coeffs[i] != BI_ZERO) {
      u64 nc = bi_neg(pctx->pool, p->coeffs[i]);
      if (!cci_biv_add_term_bi(pctx, &B, nc, 0ULL, i)) return 0ULL;
    }
  }
  fmpz_poly_t rw;
  if (!cci_biv_subresultant(pctx, &rw, NULL, &A, &B)) return 0ULL;
  if (rw.length <= 1ULL) return 0ULL;

  u64 rw_deg = rw.length - 1ULL;
  qqbar_t *cand = (qqbar_t *)calloc((size_t)rw_deg, sizeof(qqbar_t));
  if (!cand) return 0ULL;
  u64 nc = cci_zpoly_real_roots(ctx, cand, NULL, rw_deg, &rw);
  if (nc == QQBAR_ERR_COUNT || nc == 0ULL) {
    free(cand);
    return 0ULL;
  }
  for (ulong wp = 128ULL; wp <= QQBAR_MAX_PREC; wp *= 2ULL) {
    arb_t a_arb, val_arb;
    if (!qqbar_get_arb_re(ctx, &a_arb, alpha, wp)) break;
    if (!cci_zpoly_eval_arb(ctx->arb, &val_arb, p, &a_arb, wp)) break;
    u64 hits = 0ULL, hit_idx = 0ULL;
    for (u64 k = 0; k < nc; k++) {
      arb_t ca;
      if (!qqbar_get_arb_re(ctx, &ca, &cand[k], wp)) { hits = 2ULL; break; }
      if (arb_overlaps(ctx->arb, &val_arb, &ca)) {
        hits++;
        hit_idx = k;
      }
    }
    if (hits == 1ULL) {
      u64 ok = qqbar_set(ctx, out, &cand[hit_idx]);
      free(cand);
      return ok;
    }
  }
  free(cand);
  return 0ULL;
}

/* Match sheared value u_i = x_i + k*y_i to the unique real root of `rk_roots[0..nr-1]`
 * using certified Arb enclosures (ZERO composed-sum degree blowup!). */
static int cci_match_sheared_root(QqbarCtx *ctx, u64 *idx_out,
                                  const qqbar_t *x, const qqbar_t *y, i64 k,
                                  const qqbar_t *rk_roots, u64 nr) {
  for (ulong wp = 128ULL; wp <= QQBAR_MAX_PREC; wp *= 2ULL) {
    arb_t xa, ya, ka, ky, ua;
    if (!qqbar_get_arb_re(ctx, &xa, x, wp)) return 0;
    if (k == 0) {
      ua = xa;
    } else {
      if (!qqbar_get_arb_re(ctx, &ya, y, wp)) return 0;
      u64 kh = bi_from_i64(ctx->poly->pool, k);
      arb_set_fmpz(&ka, kh);
      if (!arb_mul(ctx->arb, &ky, &ka, &ya, wp) ||
          !arb_add(ctx->arb, &ua, &xa, &ky, wp)) return 0;
    }
    u64 hits = 0ULL, hit = 0ULL;
    for (u64 m = 0; m < nr; m++) {
      arb_t ra;
      if (!qqbar_get_arb_re(ctx, &ra, &rk_roots[m], wp)) { hits = 2ULL; break; }
      if (arb_overlaps(ctx->arb, &ua, &ra)) {
        hits++;
        hit = m;
      }
    }
    if (hits == 1ULL) {
      *idx_out = hit;
      return 1;
    }
  }
  return 0;
}

/* Compute exact intersection multiplicities for all found real points using a
 * generic integer shear u = x + k*y that separates all finite intersection fibers
 * and avoids vertical asymptote intersections at infinity. */
static u64 cci_assign_multiplicities(QqbarCtx *ctx, cci_result_t *res,
                                     const cci_biv_t *f0, const cci_biv_t *g0) {
  if (res->n_real == 0ULL) return 1ULL;
  FlintPolyCtx *pctx = ctx->poly;
  qqbar_t *rk_roots = (qqbar_t *)calloc(CCI_MAX_PTS, sizeof(qqbar_t));
  if (!rk_roots) return 0ULL;

  for (i64 k = 0; k <= 12; k++) {
    cci_biv_t fk, gk;
    if (!cci_biv_shear(pctx, &fk, f0, k)) continue;
    if (!cci_biv_shear(pctx, &gk, g0, k)) continue;
    if (fk.len_y == 0ULL || gk.len_y == 0ULL) continue;
    /* Check no common vertical-asymptote direction: gcd(lc_y(fk), lc_y(gk)) == 1 */
    fmpz_poly_t lc_g;
    cci_zpoly_init(&lc_g);
    if (!fmpz_poly_gcd(pctx, &lc_g, &fk.c[fk.len_y - 1ULL], &gk.c[gk.len_y - 1ULL])) continue;
    if (lc_g.length > 1ULL) continue;

    fmpz_poly_t rk;
    if (!cci_biv_subresultant(pctx, &rk, NULL, &fk, &gk)) continue;
    if (rk.length <= 1ULL) continue;
    u64 nr = cci_zpoly_real_roots(ctx, rk_roots, NULL, CCI_MAX_PTS, &rk);
    if (nr == QQBAR_ERR_COUNT || nr < res->n_real) continue;

    /* Match every point i to its unique root rk_roots[match[i]] and verify pairwise distinct */
    u64 match[CCI_MAX_PTS];
    int distinct = 1;
    for (u64 i = 0; i < res->n_real; i++) {
      if (!cci_match_sheared_root(ctx, &match[i], &res->pts[i].x, &res->pts[i].y, k, rk_roots, nr)) {
        distinct = 0;
        break;
      }
      for (u64 j = 0; j < i; j++) {
        if (match[i] == match[j]) { distinct = 0; break; }
      }
      if (!distinct) break;
    }
    if (!distinct) continue;

    u64 mults[CCI_MAX_PTS];
    int ok = 1;
    for (u64 i = 0; i < res->n_real; i++) {
      mults[i] = cci_zpoly_root_mult_exact(ctx, &rk, &rk_roots[match[i]]);
      if (mults[i] == 0ULL) { ok = 0; break; }
    }
    if (!ok) continue;

    /* Cross-check against a second independent shear k2 to guard against complex fiber collisions */
    for (i64 k2 = k + 1; k2 <= k + 3; k2++) {
      cci_biv_t fk2, gk2;
      if (!cci_biv_shear(pctx, &fk2, f0, k2)) continue;
      if (!cci_biv_shear(pctx, &gk2, g0, k2)) continue;
      fmpz_poly_t lc2, rk2;
      cci_zpoly_init(&lc2);
      if (!fmpz_poly_gcd(pctx, &lc2, &fk2.c[fk2.len_y - 1ULL], &gk2.c[gk2.len_y - 1ULL])) continue;
      if (lc2.length > 1ULL) continue;
      if (!cci_biv_subresultant(pctx, &rk2, NULL, &fk2, &gk2)) continue;
      if (rk2.length <= 1ULL) continue;
      u64 nr2 = cci_zpoly_real_roots(ctx, rk_roots, NULL, CCI_MAX_PTS, &rk2);
      if (nr2 == QQBAR_ERR_COUNT) continue;
      for (u64 i = 0; i < res->n_real; i++) {
        u64 m_idx = 0ULL;
        if (!cci_match_sheared_root(ctx, &m_idx, &res->pts[i].x, &res->pts[i].y, k2, rk_roots, nr2))
          continue;
        u64 m2 = cci_zpoly_root_mult_exact(ctx, &rk2, &rk_roots[m_idx]);
        if (m2 > 0ULL && m2 < mults[i]) mults[i] = m2;
      }
      break;
    }

    res->shear_k = (u64)k;
    res->bezout_finite_sum = 0ULL;
    for (u64 i = 0; i < res->n_real; i++) {
      res->pts[i].mult = mults[i];
      res->bezout_finite_sum += mults[i];
    }
    free(rk_roots);
    return 1ULL;
  }
  free(rk_roots);
  return 0ULL;
}

static void cci_record_point(QqbarCtx *ctx, cci_result_t *res,
                             const qqbar_t *x, const qqbar_t *y,
                             const QqbarIsoInterval *x_iv, const QqbarIsoInterval *y_iv) {
  if (res->n_real >= CCI_MAX_PTS || cci_point_exists(ctx, res, x, y)) return;
  cci_point_t *pt = &res->pts[res->n_real++];
  qqbar_init(&pt->x);
  qqbar_init(&pt->y);
  qqbar_set(ctx, &pt->x, x);
  qqbar_set(ctx, &pt->y, y);
  pt->x_iv = *x_iv;
  pt->y_iv = *y_iv;
  pt->mult = 1ULL;
  pt->x_approx = cci_qqbar_re_to_double(ctx, &pt->x);
  pt->y_approx = cci_qqbar_re_to_double(ctx, &pt->y);
}

u64 cci_intersect(QqbarCtx *ctx, cci_result_t *res, const cci_biv_t *f, const cci_biv_t *g) {
  memset(res, 0, sizeof(*res));
  cci_biv_zero(&res->common_gcd);
  cci_zpoly_init(&res->res_x);
  cci_zpoly_init(&res->res_y);
  FlintPolyCtx *pctx = ctx->poly;

  /* Handle degenerate zero curves (f == 0 && g == 0 => entire plane is common component) */
  if (f->len_y == 0ULL && g->len_y == 0ULL) {
    res->has_common_component = 1ULL;
    return 1ULL;
  }

  /* Step 1: Compute Res_y(f, g), bivariate GCD(f, g), and linear subresultant S_1(x, y) */
  cci_biv_t gcd_fg, s1_xy;
  if (!cci_biv_subresultant_ex(pctx, &res->res_x, &gcd_fg, &s1_xy, f, g)) return 0ULL;

  cci_biv_t f0, g0;
  int has_common = (gcd_fg.len_y > 1ULL) ||
                   (gcd_fg.len_y == 1ULL && gcd_fg.c[0].length > 1ULL);
  if (has_common) {
    res->has_common_component = 1ULL;
    if (!cci_biv_copy(pctx, &res->common_gcd, &gcd_fg)) return 0ULL;
    if (!cci_biv_divexact(pctx, &f0, f, &gcd_fg)) return 0ULL;
    if (!cci_biv_divexact(pctx, &g0, g, &gcd_fg)) return 0ULL;
    if (!cci_biv_subresultant_ex(pctx, &res->res_x, NULL, &s1_xy, &f0, &g0)) return 0ULL;
  } else {
    if (!cci_biv_copy(pctx, &f0, f)) return 0ULL;
    if (!cci_biv_copy(pctx, &g0, g)) return 0ULL;
  }

  /* If either cofactor is zero or a non-zero constant, no isolated intersections remain */
  if (f0.len_y == 0ULL || g0.len_y == 0ULL ||
      (f0.len_y == 1ULL && f0.c[0].length <= 1ULL) ||
      (g0.len_y == 1ULL && g0.c[0].length <= 1ULL)) {
    return 1ULL;
  }

  /* Step 2: Compute Res_x(f0, g0) in Z[y] by swapping x <-> y */
  cci_biv_t f0s, g0s, s1_yx;
  if (!cci_biv_swap_xy(pctx, &f0s, &f0)) return 0ULL;
  if (!cci_biv_swap_xy(pctx, &g0s, &g0)) return 0ULL;
  if (!cci_biv_subresultant_ex(pctx, &res->res_y, NULL, &s1_yx, &f0s, &g0s)) return 0ULL;

  if (res->res_x.length <= 1ULL || res->res_y.length <= 1ULL) {
    return 1ULL;
  }

  /* Step 3: Isolate all certified real roots of Res_x(x) and Res_y(y) */
  qqbar_t *x_roots = (qqbar_t *)calloc(CCI_MAX_PTS, sizeof(qqbar_t));
  qqbar_t *y_roots = (qqbar_t *)calloc(CCI_MAX_PTS, sizeof(qqbar_t));
  QqbarIsoInterval *x_ivs = (QqbarIsoInterval *)calloc(CCI_MAX_PTS, sizeof(QqbarIsoInterval));
  QqbarIsoInterval *y_ivs = (QqbarIsoInterval *)calloc(CCI_MAX_PTS, sizeof(QqbarIsoInterval));
  if (!x_roots || !y_roots || !x_ivs || !y_ivs) {
    free(x_roots); free(y_roots); free(x_ivs); free(y_ivs);
    return 0ULL;
  }

  u64 nx = cci_zpoly_real_roots(ctx, x_roots, x_ivs, CCI_MAX_PTS, &res->res_x);
  if (nx == QQBAR_ERR_COUNT) {
    free(x_roots); free(y_roots); free(x_ivs); free(y_ivs);
    return 0ULL;
  }
  if (nx == 0ULL) {
    free(x_roots); free(y_roots); free(x_ivs); free(y_ivs);
    return 1ULL;
  }
  u64 ny = cci_zpoly_real_roots(ctx, y_roots, y_ivs, CCI_MAX_PTS, &res->res_y);
  if (ny == QQBAR_ERR_COUNT) {
    free(x_roots); free(y_roots); free(x_ivs); free(y_ivs);
    return 0ULL;
  }
  if (ny == 0ULL) {
    free(x_roots); free(y_roots); free(x_ivs); free(y_ivs);
    return 1ULL;
  }

  /* Precompute 128-bit certified Arb enclosures for fast sound rejection */
  arb_t *x_arb = (arb_t *)calloc((size_t)(nx + 1ULL), sizeof(arb_t));
  arb_t *y_arb = (arb_t *)calloc((size_t)(ny + 1ULL), sizeof(arb_t));
  if (!x_arb || !y_arb) {
    free(x_arb); free(y_arb); free(x_roots); free(y_roots); free(x_ivs); free(y_ivs);
    return 0ULL;
  }
  for (u64 i = 0; i < nx; i++) qqbar_get_arb_re(ctx, &x_arb[i], &x_roots[i], 128ULL);
  for (u64 j = 0; j < ny; j++) qqbar_get_arb_re(ctx, &y_arb[j], &y_roots[j], 128ULL);

  /* Step 4: Certified pairing via Subresultant Specialization Theorem (ZERO degree blowup!) */
  const fmpz_poly_t *lc_f0 = (f0.len_y > 0ULL) ? &f0.c[f0.len_y - 1ULL] : NULL;
  const fmpz_poly_t *lc_g0 = (g0.len_y > 0ULL) ? &g0.c[g0.len_y - 1ULL] : NULL;

  for (u64 i = 0; i < nx; i++) {
    /* Fast path: when linear subresultant S_1(x, y) = s1(x)*y + t1(x) has s1(x_i) != 0
     * and neither lc_y(f0)(x_i) nor lc_y(g0)(x_i) vanishes, y = -t1(x_i)/s1(x_i) is the
     * UNIQUE certified common root of f0(x_i, y) = g0(x_i, y) = 0! */
    int used_s1 = 0;
    if (s1_xy.len_y == 2ULL && lc_f0 && lc_g0 &&
        !cci_zpoly_is_zero_at_qqbar(ctx, &s1_xy.c[1], &x_roots[i]) &&
        !cci_zpoly_is_zero_at_qqbar(ctx, lc_f0, &x_roots[i]) &&
        !cci_zpoly_is_zero_at_qqbar(ctx, lc_g0, &x_roots[i])) {
      for (ulong wp = 128ULL; wp <= QQBAR_MAX_PREC; wp *= 2ULL) {
        arb_t xa, num, den, q_val, y_pred;
        if (!qqbar_get_arb_re(ctx, &xa, &x_roots[i], wp)) break;
        if (!cci_zpoly_eval_arb(ctx->arb, &num, &s1_xy.c[0], &xa, wp) ||
            !cci_zpoly_eval_arb(ctx->arb, &den, &s1_xy.c[1], &xa, wp)) break;
        if (arb_contains_zero(pctx->pool, &den)) continue;
        if (!arb_div(ctx->arb, &q_val, &num, &den, wp) ||
            !arb_neg(pctx->pool, &y_pred, &q_val)) break;
        u64 hits = 0ULL, j_hit = 0ULL;
        for (u64 j = 0; j < ny; j++) {
          arb_t ya;
          if (!qqbar_get_arb_re(ctx, &ya, &y_roots[j], wp)) { hits = 2ULL; break; }
          if (arb_overlaps(ctx->arb, &y_pred, &ya)) {
            hits++;
            j_hit = j;
          }
        }
        if (hits == 1ULL) {
          arb_t ya_h, ef, eg;
          if (qqbar_get_arb_re(ctx, &ya_h, &y_roots[j_hit], wp) &&
              cci_biv_eval_arb(ctx->arb, &ef, &f0, &xa, &ya_h, wp) &&
              arb_contains_zero(pctx->pool, &ef) &&
              cci_biv_eval_arb(ctx->arb, &eg, &g0, &xa, &ya_h, wp) &&
              arb_contains_zero(pctx->pool, &eg)) {
            cci_record_point(ctx, res, &x_roots[i], &y_roots[j_hit], &x_ivs[i], &y_ivs[j_hit]);
            used_s1 = 1;
            break;
          }
        }
      }
    }
    if (used_s1) continue;

    /* General fiber fallback (multiple points with same x_i, or lc_y vanishes at x_i):
     * First try symmetric linear subresultant S_1(y, x) in the y-direction, then exact QQbar! */
    const fmpz_poly_t *lc_f0s = (f0s.len_y > 0ULL) ? &f0s.c[f0s.len_y - 1ULL] : NULL;
    const fmpz_poly_t *lc_g0s = (g0s.len_y > 0ULL) ? &g0s.c[g0s.len_y - 1ULL] : NULL;
    for (u64 j = 0; j < ny; j++) {
      arb_t ef, eg;
      if (!cci_biv_eval_arb(ctx->arb, &ef, &f0, &x_arb[i], &y_arb[j], 128ULL)) continue;
      if (!arb_contains_zero(pctx->pool, &ef)) continue;
      if (!cci_biv_eval_arb(ctx->arb, &eg, &g0, &x_arb[i], &y_arb[j], 128ULL)) continue;
      if (!arb_contains_zero(pctx->pool, &eg)) continue;

      /* Check symmetric S_1(y, x) at y_j if non-degenerate */
      int certified = 0;
      if (s1_yx.len_y == 2ULL && lc_f0s && lc_g0s &&
          !cci_zpoly_is_zero_at_qqbar(ctx, &s1_yx.c[1], &y_roots[j]) &&
          !cci_zpoly_is_zero_at_qqbar(ctx, lc_f0s, &y_roots[j]) &&
          !cci_zpoly_is_zero_at_qqbar(ctx, lc_g0s, &y_roots[j])) {
        for (ulong wp = 128ULL; wp <= QQBAR_MAX_PREC; wp *= 2ULL) {
          arb_t ya, num, den, q_val, x_pred;
          if (!qqbar_get_arb_re(ctx, &ya, &y_roots[j], wp)) break;
          if (!cci_zpoly_eval_arb(ctx->arb, &num, &s1_yx.c[0], &ya, wp) ||
              !cci_zpoly_eval_arb(ctx->arb, &den, &s1_yx.c[1], &ya, wp)) break;
          if (arb_contains_zero(pctx->pool, &den)) continue;
          if (!arb_div(ctx->arb, &q_val, &num, &den, wp) ||
              !arb_neg(pctx->pool, &x_pred, &q_val)) break;
          u64 hits = 0ULL, i_hit = 0ULL;
          for (u64 ii = 0; ii < nx; ii++) {
            arb_t xa;
            if (!qqbar_get_arb_re(ctx, &xa, &x_roots[ii], wp)) { hits = 2ULL; break; }
            if (arb_overlaps(ctx->arb, &x_pred, &xa)) { hits++; i_hit = ii; }
          }
          if (hits == 1ULL) {
            if (i_hit == i) certified = 1;
            break;
          }
        }
      }

      if (!certified) {
        /* Exact QQbar zero certification via zero-blowup row evaluation + Horner in y */
        qqbar_t qf, qg;
        if (!cci_biv_eval_qqbar(ctx, &qf, &f0, &x_roots[i], &y_roots[j])) continue;
        if (!qqbar_is_zero(&qf)) continue;
        if (!cci_biv_eval_qqbar(ctx, &qg, &g0, &x_roots[i], &y_roots[j])) continue;
        if (!qqbar_is_zero(&qg)) continue;
        certified = 1;
      }

      if (certified) {
        cci_record_point(ctx, res, &x_roots[i], &y_roots[j], &x_ivs[i], &y_ivs[j]);
      }
    }
  }

  free(x_arb);
  free(y_arb);
  free(x_roots);
  free(y_roots);
  free(x_ivs);
  free(y_ivs);

  /* Step 5: Exact intersection multiplicity via generic shear */
  if (res->n_real > 0ULL) {
    if (!cci_assign_multiplicities(ctx, res, &f0, &g0)) return 0ULL;
  }

  return 1ULL;
}

/* Exact intersection of two parametric polynomial / Bezier curves:
 * C1(t) = (xt(t), yt(t)), C2(s) = (us(s), vs(s)).
 * Solves F(t, s) = xt(t) - us(s) = 0, G(t, s) = yt(t) - vs(s) = 0 exactly in (t, s),
 * optionally filters to [0, 1] x [0, 1] via exact qqbar_cmp_re, and maps to exact (x, y). */
u64 cci_intersect_parametric(QqbarCtx *ctx, cci_result_t *res_xy, cci_result_t *res_ts,
                             const fmpz_poly_t *xt, const fmpz_poly_t *yt,
                             const fmpz_poly_t *us, const fmpz_poly_t *vs,
                             int restrict_unit_interval) {
  FlintPolyCtx *pctx = ctx->poly;
  cci_biv_t F, G;
  cci_biv_zero(&F);
  cci_biv_zero(&G);
  /* Variable x = t, variable y = s */
  for (u64 i = 0; i < xt->length; i++) {
    if (!cci_biv_add_term_bi(pctx, &F, xt->coeffs[i], i, 0ULL)) return 0ULL;
  }
  for (u64 j = 0; j < us->length; j++) {
    u64 nc = bi_neg(pctx->pool, us->coeffs[j]);
    if (!cci_biv_add_term_bi(pctx, &F, nc, 0ULL, j)) return 0ULL;
  }
  for (u64 i = 0; i < yt->length; i++) {
    if (!cci_biv_add_term_bi(pctx, &G, yt->coeffs[i], i, 0ULL)) return 0ULL;
  }
  for (u64 j = 0; j < vs->length; j++) {
    u64 nc = bi_neg(pctx->pool, vs->coeffs[j]);
    if (!cci_biv_add_term_bi(pctx, &G, nc, 0ULL, j)) return 0ULL;
  }

  if (!cci_intersect(ctx, res_ts, &F, &G)) return 0ULL;

  memset(res_xy, 0, sizeof(*res_xy));
  res_xy->has_common_component = res_ts->has_common_component;

  qqbar_t q0, q1;
  qqbar_init(&q0);
  qqbar_init(&q1);
  if (!qqbar_zero(ctx, &q0) || !qqbar_one(ctx, &q1)) return 0ULL;

  for (u64 i = 0; i < res_ts->n_real; i++) {
    const qqbar_t *tv = &res_ts->pts[i].x;
    const qqbar_t *sv = &res_ts->pts[i].y;
    if (restrict_unit_interval) {
      if (qqbar_cmp_re(ctx, tv, &q0) < 0 || qqbar_cmp_re(ctx, tv, &q1) > 0) continue;
      if (qqbar_cmp_re(ctx, sv, &q0) < 0 || qqbar_cmp_re(ctx, sv, &q1) > 0) continue;
    }
    qqbar_t xv, yv;
    if (!cci_zpoly_eval_qqbar(ctx, &xv, xt, tv)) return 0ULL;
    if (!cci_zpoly_eval_qqbar(ctx, &yv, yt, tv)) return 0ULL;
    if (res_xy->n_real < CCI_MAX_PTS) {
      cci_point_t *pt = &res_xy->pts[res_xy->n_real++];
      pt->x = xv;
      pt->y = yv;
      pt->mult = res_ts->pts[i].mult;
      pt->x_approx = cci_qqbar_re_to_double(ctx, &xv);
      pt->y_approx = cci_qqbar_re_to_double(ctx, &yv);
      res_xy->bezout_finite_sum += pt->mult;
    }
  }
  return 1ULL;
}

void cci_print_desmos(FILE *fp, QqbarCtx *ctx, const cci_biv_t *f, const cci_biv_t *g,
                      const cci_result_t *res) {
  fprintf(fp, "# Desmos expressions (paste directly into desmos.com/calculator):\n");
  fprintf(fp, "  C1: ");
  cci_print_biv(fp, ctx->poly->pool, f, "x", "y");
  fprintf(fp, " = 0\n  C2: ");
  cci_print_biv(fp, ctx->poly->pool, g, "x", "y");
  fprintf(fp, " = 0\n");
  for (u64 i = 0; i < res->n_real; i++) {
    const cci_point_t *pt = &res->pts[i];
    fprintf(fp, "  P_%llu = (%.12g, %.12g)  # mult=%llu, box=[%.6g, %.6g]x[%.6g, %.6g]\n",
            (unsigned long long)i, pt->x_approx, pt->y_approx,
            (unsigned long long)pt->mult,
            cci_br_to_double(ctx->poly->pool, &pt->x_iv.lo),
            cci_br_to_double(ctx->poly->pool, &pt->x_iv.hi),
            cci_br_to_double(ctx->poly->pool, &pt->y_iv.lo),
            cci_br_to_double(ctx->poly->pool, &pt->y_iv.hi));
  }
}
