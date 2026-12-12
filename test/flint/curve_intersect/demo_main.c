/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Curve-Curve Intersection (`cci`), Parametric / Bezier Intersection,
 * Comprehensive Groebner Systems (`cgs`), and Exact Real Bifurcation CAD
 * Demo, Verification Suite, CLI, and JSON Exporter on LeanQbe's Verified FLINT 3.
 */
#define _POSIX_C_SOURCE 200809L
#include "flint_cci.h"
#include <ctype.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define ASSERT_TRUE(cond)                                                          \
  do {                                                                             \
    if (!(cond)) {                                                                 \
      fprintf(stderr, "CURVE-INTERSECT FAIL at line %d: %s\n", __LINE__, #cond);   \
      return 1;                                                                    \
    }                                                                              \
  } while (0)

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

typedef struct {
  BiPool pool;
  FlintArena arena;
  FlintPolyCtx pctx;
  ArbCtx actx;
  QqbarCtx qctx;
} DemoEnv;

static u64 g_pool_buf[24 << 20];
static u8  g_arena_buf[128 << 20];
static u8  g_arb_scratch[8 << 20];

static void demo_env_reset(DemoEnv *env) {
  if (bi_pool_init(&env->pool, g_pool_buf, 24ULL << 20, 1ULL << 20) == 0ULL) {
    fprintf(stderr, "bi_pool_init failed\n");
    abort();
  }
  env->arena.buf = g_arena_buf;
  env->arena.top = 0ULL;
  env->arena.cap = sizeof(g_arena_buf);
  env->pctx.pool = &env->pool;
  env->pctx.arena = &env->arena;
  env->actx.pool = &env->pool;
  env->actx.scratch = g_arb_scratch;
  env->actx.scratch_cap = sizeof(g_arb_scratch);
  env->qctx.poly = &env->pctx;
  env->qctx.arb = &env->actx;
}

/* ============================================================================
 * 1. Compact Polynomial Expression Parser for CLI (--cci, --cgs1)
 *    Grammar: expr := term (('+'|'-') term)*
 *             term := power (('*')? power)*
 *             power := atom ('^' uint)?
 *             atom := '(' expr ')' | uint | 'x' | 'y' | 'a' | '-' atom
 * ============================================================================ */

typedef struct {
  const char *s;
  FlintPolyCtx *pctx;
  u64 nparams; /* 0 for bivariate (x,y), 1 for parametric (x,y,a) */
  int err;
} ParseCtx;

static void skip_ws(ParseCtx *p) {
  while (*p->s && isspace((unsigned char)*p->s)) p->s++;
}

static u64 parse_cgs_expr(ParseCtx *p, cgs_ppoly_t *out);

static u64 cgs_ppoly_add_cli(FlintPolyCtx *ctx, cgs_ppoly_t *out,
                             const cgs_ppoly_t *a, const cgs_ppoly_t *b, int neg_b) {
  cgs_ppoly_zero(out, a->nparams);
  for (u64 i = 0; i < a->length; i++) {
    /* Copy term via temporary mpoly */
    fmpz_mpoly_t tmp;
    tmp.coeffs = NULL; tmp.exps = NULL; tmp.length = 0ULL; tmp.alloc = 0ULL; tmp.nvars = a->nparams;
    if (!fmpz_mpoly_set(ctx->arena, &tmp, &a->terms[i].coeff)) return 0ULL;
    /* Direct term merge */
    u64 pos = 0ULL;
    while (pos < out->length &&
           (out->terms[pos].ey > a->terms[i].ey ||
            (out->terms[pos].ey == a->terms[i].ey && out->terms[pos].ex > a->terms[i].ex))) {
      pos++;
    }
    if (out->length >= CGS_MAX_TERMS) return 0ULL;
    for (u64 k = out->length; k > pos; k--) out->terms[k] = out->terms[k - 1ULL];
    out->terms[pos].ey = a->terms[i].ey;
    out->terms[pos].ex = a->terms[i].ex;
    out->terms[pos].coeff = tmp;
    out->length++;
  }
  for (u64 i = 0; i < b->length; i++) {
    fmpz_mpoly_t c;
    c.coeffs = NULL; c.exps = NULL; c.length = 0ULL; c.alloc = 0ULL; c.nvars = b->nparams;
    if (neg_b) {
      if (!fmpz_mpoly_neg(ctx, &c, &b->terms[i].coeff)) return 0ULL;
    } else {
      if (!fmpz_mpoly_set(ctx->arena, &c, &b->terms[i].coeff)) return 0ULL;
    }
    u64 ey = b->terms[i].ey, ex = b->terms[i].ex;
    u64 pos = 0ULL;
    while (pos < out->length &&
           (out->terms[pos].ey > ey || (out->terms[pos].ey == ey && out->terms[pos].ex > ex))) {
      pos++;
    }
    if (pos < out->length && out->terms[pos].ey == ey && out->terms[pos].ex == ex) {
      fmpz_mpoly_t sum;
      sum.coeffs = NULL; sum.exps = NULL; sum.length = 0ULL; sum.alloc = 0ULL; sum.nvars = out->nparams;
      if (!fmpz_mpoly_add(ctx, &sum, &out->terms[pos].coeff, &c)) return 0ULL;
      if (sum.length == 0ULL) {
        for (u64 k = pos; k + 1ULL < out->length; k++) out->terms[k] = out->terms[k + 1ULL];
        out->length--;
      } else {
        out->terms[pos].coeff = sum;
      }
    } else {
      if (out->length >= CGS_MAX_TERMS) return 0ULL;
      for (u64 k = out->length; k > pos; k--) out->terms[k] = out->terms[k - 1ULL];
      out->terms[pos].ey = ey;
      out->terms[pos].ex = ex;
      out->terms[pos].coeff = c;
      out->length++;
    }
  }
  return 1ULL;
}

static u64 cgs_ppoly_mul_cli(FlintPolyCtx *ctx, cgs_ppoly_t *out,
                             const cgs_ppoly_t *a, const cgs_ppoly_t *b) {
  cgs_ppoly_zero(out, a->nparams);
  for (u64 i = 0; i < a->length; i++) {
    for (u64 j = 0; j < b->length; j++) {
      fmpz_mpoly_t prod;
      prod.coeffs = NULL; prod.exps = NULL; prod.length = 0ULL; prod.alloc = 0ULL;
      prod.nvars = a->nparams;
      if (!fmpz_mpoly_mul(ctx, &prod, &a->terms[i].coeff, &b->terms[j].coeff)) return 0ULL;
      if (prod.length == 0ULL) continue;
      cgs_ppoly_t mono, sum;
      cgs_ppoly_zero(&mono, a->nparams);
      mono.terms[0].ey = a->terms[i].ey + b->terms[j].ey;
      mono.terms[0].ex = a->terms[i].ex + b->terms[j].ex;
      mono.terms[0].coeff = prod;
      mono.length = 1ULL;
      if (!cgs_ppoly_add_cli(ctx, &sum, out, &mono, 0)) return 0ULL;
      *out = sum;
    }
  }
  return 1ULL;
}

static u64 parse_cgs_atom(ParseCtx *p, cgs_ppoly_t *out) {
  skip_ws(p);
  u64 np = p->nparams ? p->nparams : 1ULL;
  cgs_ppoly_zero(out, np);
  if (*p->s == '(') {
    p->s++;
    if (!parse_cgs_expr(p, out)) return 0ULL;
    skip_ws(p);
    if (*p->s != ')') { p->err = 1; return 0ULL; }
    p->s++;
    return 1ULL;
  }
  if (*p->s == '-') {
    p->s++;
    cgs_ppoly_t sub, zero;
    cgs_ppoly_zero(&zero, np);
    if (!parse_cgs_atom(p, &sub)) return 0ULL;
    return cgs_ppoly_add_cli(p->pctx, out, &zero, &sub, 1);
  }
  if (*p->s == '+') {
    p->s++;
    return parse_cgs_atom(p, out);
  }
  if (*p->s == 'x') { p->s++; return cgs_ppoly_add_term_1p(p->pctx, out, 1, 0ULL, 1ULL, 0ULL); }
  if (*p->s == 'y') { p->s++; return cgs_ppoly_add_term_1p(p->pctx, out, 1, 1ULL, 0ULL, 0ULL); }
  if (*p->s == 'a' && p->nparams >= 1ULL) {
    p->s++;
    return cgs_ppoly_add_term_1p(p->pctx, out, 1, 0ULL, 0ULL, 1ULL);
  }
  if (isdigit((unsigned char)*p->s)) {
    u64 uval = 0ULL;
    while (isdigit((unsigned char)*p->s)) {
      u64 d = (u64)(*p->s - '0');
      if (uval > ((u64)INT64_MAX - d) / 10ULL) { p->err = 1; return 0ULL; }
      uval = uval * 10ULL + d;
      p->s++;
    }
    return cgs_ppoly_add_term_1p(p->pctx, out, (i64)uval, 0ULL, 0ULL, 0ULL);
  }
  p->err = 1;
  return 0ULL;
}

static u64 parse_cgs_power(ParseCtx *p, cgs_ppoly_t *out) {
  cgs_ppoly_t base;
  if (!parse_cgs_atom(p, &base)) return 0ULL;
  skip_ws(p);
  if (*p->s == '^') {
    p->s++;
    skip_ws(p);
    if (!isdigit((unsigned char)*p->s)) { p->err = 1; return 0ULL; }
    u64 e = 0ULL;
    while (isdigit((unsigned char)*p->s)) {
      u64 d = (u64)(*p->s - '0');
      if (e > 16ULL || e * 10ULL + d > 16ULL) { p->err = 1; return 0ULL; }
      e = e * 10ULL + d;
      p->s++;
    }
    u64 np = p->nparams ? p->nparams : 1ULL;
    cgs_ppoly_zero(out, np);
    if (!cgs_ppoly_add_term_1p(p->pctx, out, 1, 0ULL, 0ULL, 0ULL)) return 0ULL;
    for (u64 k = 0; k < e; k++) {
      cgs_ppoly_t prod;
      if (!cgs_ppoly_mul_cli(p->pctx, &prod, out, &base)) return 0ULL;
      *out = prod;
    }
    return 1ULL;
  }
  *out = base;
  return 1ULL;
}

static u64 parse_cgs_term(ParseCtx *p, cgs_ppoly_t *out) {
  if (!parse_cgs_power(p, out)) return 0ULL;
  for (;;) {
    skip_ws(p);
    int implicit_mul = (*p->s == 'x' || *p->s == 'y' || (*p->s == 'a' && p->nparams >= 1ULL) ||
                        *p->s == '(');
    if (*p->s == '*' || implicit_mul) {
      if (*p->s == '*') p->s++;
      cgs_ppoly_t rhs, prod;
      if (!parse_cgs_power(p, &rhs)) return 0ULL;
      if (!cgs_ppoly_mul_cli(p->pctx, &prod, out, &rhs)) return 0ULL;
      *out = prod;
    } else {
      break;
    }
  }
  return 1ULL;
}

static u64 parse_cgs_expr(ParseCtx *p, cgs_ppoly_t *out) {
  if (!parse_cgs_term(p, out)) return 0ULL;
  for (;;) {
    skip_ws(p);
    if (*p->s == '+' || *p->s == '-') {
      int neg = (*p->s == '-');
      p->s++;
      cgs_ppoly_t rhs, sum;
      if (!parse_cgs_term(p, &rhs)) return 0ULL;
      if (!cgs_ppoly_add_cli(p->pctx, &sum, out, &rhs, neg)) return 0ULL;
      *out = sum;
    } else {
      break;
    }
  }
  return 1ULL;
}

static int parse_biv_string(FlintPolyCtx *pctx, cci_biv_t *out, const char *str) {
  ParseCtx pc = { str, pctx, 0ULL, 0 };
  cgs_ppoly_t pp;
  if (!parse_cgs_expr(&pc, &pp) || pc.err) return 0;
  skip_ws(&pc);
  if (*pc.s != '\0') return 0;
  cci_biv_zero(out);
  for (u64 i = 0; i < pp.length; i++) {
    const fmpz_mpoly_t *c = &pp.terms[i].coeff;
    if (c->length != 1ULL || c->exps[0] != 0U) return 0;
    if (!cci_biv_add_term_bi(pctx, out, c->coeffs[0], pp.terms[i].ex, pp.terms[i].ey)) return 0;
  }
  return 1;
}

static int parse_cgs1_string(FlintPolyCtx *pctx, cgs_ppoly_t *out, const char *str) {
  ParseCtx pc = { str, pctx, 1ULL, 0 };
  if (!parse_cgs_expr(&pc, out) || pc.err) return 0;
  skip_ws(&pc);
  return *pc.s == '\0';
}

/* ============================================================================
 * 2. JSON Export Helpers (Exact Polynomials, Boxes, Strata, CAD Cells)
 * ============================================================================ */

static void json_write_rat(FILE *fp, BiPool *pool, const BigRat *q) {
  fputc('"', fp);
  cci_print_bi(fp, pool, q->num);
  if (q->den != BI_ONE) {
    fputc('/', fp);
    cci_print_bi(fp, pool, q->den);
  }
  fputc('"', fp);
}

static void json_write_qqbar(FILE *fp, QqbarCtx *ctx, const qqbar_t *x) {
  fprintf(fp, "{\"approx\":%.15g,\"deg\":%llu,\"exact\":\"",
          cci_qqbar_re_to_double(ctx, x), (unsigned long long)qqbar_degree(x));
  cci_print_qqbar(fp, ctx, x);
  fprintf(fp, "\",\"minpoly\":\"");
  cci_print_zpoly(fp, ctx->poly->pool, &x->poly, "t");
  fprintf(fp, "\"}");
}

static void json_write_point(FILE *fp, QqbarCtx *ctx, const cci_point_t *pt, int has_boxes) {
  fprintf(fp, "{\"x\":");
  json_write_qqbar(fp, ctx, &pt->x);
  fprintf(fp, ",\"y\":");
  json_write_qqbar(fp, ctx, &pt->y);
  fprintf(fp, ",\"mult\":%llu", (unsigned long long)pt->mult);
  if (has_boxes && pt->x_iv.lo.den != 0ULL && pt->y_iv.lo.den != 0ULL) {
    fprintf(fp, ",\"x_box\":[");
    json_write_rat(fp, ctx->poly->pool, &pt->x_iv.lo);
    fputc(',', fp);
    json_write_rat(fp, ctx->poly->pool, &pt->x_iv.hi);
    fprintf(fp, "],\"x_box_num\":[%.15g,%.15g]",
            cci_br_to_double(ctx->poly->pool, &pt->x_iv.lo),
            cci_br_to_double(ctx->poly->pool, &pt->x_iv.hi));
    fprintf(fp, ",\"y_box\":[");
    json_write_rat(fp, ctx->poly->pool, &pt->y_iv.lo);
    fputc(',', fp);
    json_write_rat(fp, ctx->poly->pool, &pt->y_iv.hi);
    fprintf(fp, "],\"y_box_num\":[%.15g,%.15g]",
            cci_br_to_double(ctx->poly->pool, &pt->y_iv.lo),
            cci_br_to_double(ctx->poly->pool, &pt->y_iv.hi));
  }
  fputc('}', fp);
}

static void json_write_cci(FILE *fp, QqbarCtx *ctx, const char *id, const char *title,
                           const cci_biv_t *f, const cci_biv_t *g,
                           const cci_result_t *res, int has_boxes, double ms) {
  fprintf(fp, "  \"%s\": {\n", id);
  fprintf(fp, "    \"title\": \"%s\",\n", title);
  fprintf(fp, "    \"time_ms\": %.3f,\n", ms);
  if (f && g) {
    fprintf(fp, "    \"f\": \"");
    cci_print_biv(fp, ctx->poly->pool, f, "x", "y");
    fprintf(fp, "\",\n    \"g\": \"");
    cci_print_biv(fp, ctx->poly->pool, g, "x", "y");
    fprintf(fp, "\",\n");
  }
  fprintf(fp, "    \"has_common_component\": %s,\n",
          res->has_common_component ? "true" : "false");
  if (res->has_common_component) {
    fprintf(fp, "    \"common_gcd\": \"");
    cci_print_biv(fp, ctx->poly->pool, &res->common_gcd, "x", "y");
    fprintf(fp, "\",\n");
  }
  fprintf(fp, "    \"bezout_real_sum\": %llu,\n", (unsigned long long)res->bezout_finite_sum);
  fprintf(fp, "    \"shear_k\": %llu,\n", (unsigned long long)res->shear_k);
  fprintf(fp, "    \"points\": [");
  for (u64 i = 0; i < res->n_real; i++) {
    if (i > 0ULL) fputc(',', fp);
    json_write_point(fp, ctx, &res->pts[i], has_boxes);
  }
  fprintf(fp, "]\n  }");
}

static void json_write_cgs(FILE *fp, BiPool *pool, const cgs_system_t *sys) {
  fprintf(fp, "{\"nparams\":%llu,\"strata\":[", (unsigned long long)sys->nparams);
  for (u64 s = 0; s < sys->n_strata; s++) {
    const cgs_stratum_t *st = &sys->strata[s];
    if (s > 0ULL) fputc(',', fp);
    fprintf(fp, "{\"dim\":%lld,\"deg_x\":%llu,\"E\":[",
            (long long)st->dim, (unsigned long long)st->deg_x);
    for (u64 i = 0; i < st->n_E; i++) {
      if (i > 0ULL) fputc(',', fp);
      fputc('"', fp); cgs_print_mpoly(fp, pool, &st->E[i], st->nparams); fputc('"', fp);
    }
    fprintf(fp, "],\"N\":[");
    for (u64 i = 0; i < st->n_N; i++) {
      if (i > 0ULL) fputc(',', fp);
      fputc('"', fp); cgs_print_mpoly(fp, pool, &st->N[i], st->nparams); fputc('"', fp);
    }
    fprintf(fp, "],\"G\":[");
    for (u64 i = 0; i < st->n_G; i++) {
      if (i > 0ULL) fputc(',', fp);
      fputc('"', fp); cgs_print_ppoly(fp, pool, &st->G[i]); fputc('"', fp);
    }
    fprintf(fp, "]}");
  }
  fprintf(fp, "]}");
}

static void json_write_cad(FILE *fp, QqbarCtx *ctx, const cgs_cad_result_t *cad) {
  fprintf(fp, "{\"crit_poly\":\"");
  cci_print_zpoly(fp, ctx->poly->pool, &cad->crit_poly, "a");
  fprintf(fp, "\",\"crit_vals\":[");
  for (u64 i = 0; i < cad->n_crit; i++) {
    if (i > 0ULL) fputc(',', fp);
    json_write_qqbar(fp, ctx, &cad->crit_vals[i]);
  }
  fprintf(fp, "],\"cells\":[");
  for (u64 c = 0; c < cad->n_cells; c++) {
    const cgs_cad_cell_t *cell = &cad->cells[c];
    if (c > 0ULL) fputc(',', fp);
    fprintf(fp, "{\"is_critical\":%s,\"a\":", cell->is_critical ? "true" : "false");
    json_write_qqbar(fp, ctx, &cell->a_val);
    fprintf(fp, ",\"has_lo\":%s,\"lo\":%.15g,\"has_hi\":%s,\"hi\":%.15g",
            cell->has_lo ? "true" : "false", cell->lo_approx,
            cell->has_hi ? "true" : "false", cell->hi_approx);
    fprintf(fp, ",\"has_common_component\":%s,\"n_real\":%llu,\"total_mult\":%llu,\"points\":[",
            cell->has_common_component ? "true" : "false",
            (unsigned long long)cell->n_real_pts,
            (unsigned long long)cell->total_mult);
    for (u64 p = 0; p < cell->n_real_pts; p++) {
      if (p > 0ULL) fputc(',', fp);
      json_write_point(fp, ctx, &cell->pts[p], 1);
    }
    fprintf(fp, "]}");
  }
  fprintf(fp, "]}");
}

/* ============================================================================
 * 3. Helper to Build Exact Cubic Bezier Polynomials from 4 Control Points
 *    B(t) = P0 + 3(P1-P0)t + 3(P0-2P1+P2)t^2 + (-P0+3P1-3P2+P3)t^3
 * ============================================================================ */

static u64 make_cubic_bezier(FlintPolyCtx *pctx, fmpz_poly_t *px, fmpz_poly_t *py,
                             i64 x0, i64 y0, i64 x1, i64 y1,
                             i64 x2, i64 y2, i64 x3, i64 y3) {
  i64 cx[4] = {
    x0,
    3 * (x1 - x0),
    3 * (x0 - 2 * x1 + x2),
    -x0 + 3 * x1 - 3 * x2 + x3
  };
  i64 cy[4] = {
    y0,
    3 * (y1 - y0),
    3 * (y0 - 2 * y1 + y2),
    -y0 + 3 * y1 - 3 * y2 + y3
  };
  return cci_zpoly_from_i64(pctx, px, cx, 4ULL) && cci_zpoly_from_i64(pctx, py, cy, 4ULL);
}

/* ============================================================================
 * 4. The 10 Exact Curve-Intersection & Parametric CGS/CAD Scenarios
 * ============================================================================ */

static int run_all_scenarios(DemoEnv *env, int verbose, int show_desmos, FILE *jfp) {
  static cgs_system_t g_sys1, g_sys2;
  static cgs_cad_result_t g_cad;
  double total_ms = 0.0;
  if (jfp) fprintf(jfp, "{\n");

  /* --- Scenario 1: Two Cubic Bezier Curves on [0, 1]^2 --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    fmpz_poly_t xt, yt, us, vs;
    ASSERT_TRUE(make_cubic_bezier(&env->pctx, &xt, &yt, 0, 0, 2, 5, 1, -3, 3, 2));
    ASSERT_TRUE(make_cubic_bezier(&env->pctx, &us, &vs, 0, 1, 0, 0, 3, 2, 3, 1));
    cci_result_t res_xy, res_ts;
    ASSERT_TRUE(cci_intersect_parametric(&env->qctx, &res_xy, &res_ts, &xt, &yt, &us, &vs, 1));
    double dt = now_ms() - t0;
    total_ms += dt;

    /* Must find exact midpoint (3/2, 1) plus 2 symmetric irrational crossings = 3 total! */
    ASSERT_TRUE(res_xy.n_real == 3ULL);
    ASSERT_TRUE(res_xy.bezout_finite_sum == 3ULL);
    int found_mid = 0;
    BigRat r32, r1;
    ASSERT_TRUE(br_from_i64_pair(&env->pool, &r32, 3, 2));
    ASSERT_TRUE(br_from_i64_pair(&env->pool, &r1, 1, 1));
    qqbar_t q32, q1;
    qqbar_init(&q32); qqbar_init(&q1);
    ASSERT_TRUE(qqbar_set_fmpq(&env->qctx, &q32, &r32));
    ASSERT_TRUE(qqbar_set_fmpq(&env->qctx, &q1, &r1));
    for (u64 i = 0; i < res_xy.n_real; i++) {
      if (qqbar_equal(&env->qctx, &res_xy.pts[i].x, &q32) &&
          qqbar_equal(&env->qctx, &res_xy.pts[i].y, &q1)) {
        found_mid = 1;
      }
    }
    ASSERT_TRUE(found_mid);

    printf("DEMO 01_bezier_cubic_3pts %.3f\n", dt);
    if (verbose) {
      printf("  [1] Cubic Bezier [0,1]^2: %llu exact intersections (mid (3/2, 1) + 2 irrational):\n",
             (unsigned long long)res_xy.n_real);
      for (u64 i = 0; i < res_xy.n_real; i++) {
        printf("      P%llu = (", (unsigned long long)i);
        cci_print_qqbar(stdout, &env->qctx, &res_xy.pts[i].x);
        printf(", ");
        cci_print_qqbar(stdout, &env->qctx, &res_xy.pts[i].y);
        printf(")  mult=%llu\n", (unsigned long long)res_xy.pts[i].mult);
      }
    }
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc1_bezier", "Cubic Bezier Curve Intersection on [0,1]^2",
                     NULL, NULL, &res_xy, 0, dt);
      fprintf(jfp, ",\n");
    }
  }

  /* --- Scenario 2: Parametric Self-Intersection (Tschirnhausen Cubic) --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    i64 xc[3] = { -1, 0, 1 };      /* x(t) = t^2 - 1 */
    i64 yc[4] = { 0, -1, 0, 1 };   /* y(t) = t^3 - t */
    fmpz_poly_t xt, yt;
    ASSERT_TRUE(cci_zpoly_from_i64(&env->pctx, &xt, xc, 3ULL));
    ASSERT_TRUE(cci_zpoly_from_i64(&env->pctx, &yt, yc, 4ULL));
    cci_result_t res_xy, res_ts;
    ASSERT_TRUE(cci_intersect_parametric(&env->qctx, &res_xy, &res_ts, &xt, &yt, &xt, &yt, 0));
    double dt = now_ms() - t0;
    total_ms += dt;

    /* Automatically removes trivial diagonal t - s = 0 and finds (t,s) in {(-1,1), (1,-1)}! */
    ASSERT_TRUE(res_ts.has_common_component == 1ULL);
    ASSERT_TRUE(res_ts.n_real == 2ULL);
    ASSERT_TRUE(res_xy.n_real == 2ULL);
    for (u64 i = 0; i < res_xy.n_real; i++) {
      ASSERT_TRUE(qqbar_is_zero(&res_xy.pts[i].x));
      ASSERT_TRUE(qqbar_is_zero(&res_xy.pts[i].y));
    }

    printf("DEMO 02_tschirnhausen_self %.3f\n", dt);
    if (verbose) {
      printf("  [2] Tschirnhausen Cubic Self-Intersection: auto-removed diagonal ");
      cci_print_biv(stdout, &env->pool, &res_ts.common_gcd, "t", "s");
      printf(", certified node (0, 0) at (t,s)=(-1,1) & (1,-1)\n");
    }
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc2_tschirnhausen", "Tschirnhausen Cubic Self-Intersection",
                     NULL, NULL, &res_xy, 0, dt);
      fprintf(jfp, ",\n");
    }
  }

  /* --- Scenario 3: Multiplicity-4 Osculating Contact --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    cci_biv_t f, g;
    ASSERT_TRUE(parse_biv_string(&env->pctx, &f, "y - x^2"));
    ASSERT_TRUE(parse_biv_string(&env->pctx, &g, "4*x^2 + 4*y^2 - 4*y"));
    cci_result_t res;
    ASSERT_TRUE(cci_intersect(&env->qctx, &res, &f, &g));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(res.has_common_component == 0ULL);
    ASSERT_TRUE(res.n_real == 1ULL);
    ASSERT_TRUE(qqbar_is_zero(&res.pts[0].x) && qqbar_is_zero(&res.pts[0].y));
    ASSERT_TRUE(res.pts[0].mult == 4ULL);
    ASSERT_TRUE(res.bezout_finite_sum == 4ULL);

    printf("DEMO 03_osculating_mult4 %.3f\n", dt);
    if (verbose) {
      printf("  [3] Osculating Contact: single point (0, 0) with exact mult=%llu (Bezout=4)\n",
             (unsigned long long)res.pts[0].mult);
    }
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc3_osculating", "Multiplicity-4 Osculating Contact",
                     &f, &g, &res, 1, dt);
      fprintf(jfp, ",\n");
    }
  }

  /* --- Scenario 4: Cuspidal Cubic & Circle (Cusp mult=2 + Golden Ratio deg-4) --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    cci_biv_t f, g;
    ASSERT_TRUE(parse_biv_string(&env->pctx, &f, "y^2 - x^3"));
    ASSERT_TRUE(parse_biv_string(&env->pctx, &g, "x^2 - x + y^2"));
    cci_result_t res;
    ASSERT_TRUE(cci_intersect(&env->qctx, &res, &f, &g));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(res.has_common_component == 0ULL);
    ASSERT_TRUE(res.n_real == 3ULL);
    ASSERT_TRUE(res.bezout_finite_sum == 4ULL);
    int found_cusp = 0, n_golden = 0;
    for (u64 i = 0; i < res.n_real; i++) {
      if (qqbar_is_zero(&res.pts[i].x) && qqbar_is_zero(&res.pts[i].y)) {
        ASSERT_TRUE(res.pts[i].mult == 2ULL);
        found_cusp = 1;
      } else {
        ASSERT_TRUE(res.pts[i].mult == 1ULL);
        ASSERT_TRUE(qqbar_degree(&res.pts[i].x) == 2ULL);
        ASSERT_TRUE(qqbar_degree(&res.pts[i].y) == 4ULL);
        n_golden++;
      }
    }
    ASSERT_TRUE(found_cusp && n_golden == 2);

    printf("DEMO 04_cuspidal_golden %.3f\n", dt);
    if (verbose) {
      printf("  [4] Cuspidal Cubic vs Circle: cusp (0,0) mult=2 + 2 golden-ratio pts (deg_x=2, deg_y=4)\n");
      if (show_desmos) cci_print_desmos(stdout, &env->qctx, &f, &g, &res);
    }
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc4_cuspidal", "Cuspidal Cubic & Circle (Cusp + Golden Ratio)",
                     &f, &g, &res, 1, dt);
      fprintf(jfp, ",\n");
    }
  }

  /* --- Scenario 5: Lemniscate of Bernoulli (deg 4) vs Folium of Descartes (deg 3) --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    cci_biv_t f, g;
    ASSERT_TRUE(parse_biv_string(&env->pctx, &f, "(x^2 + y^2)^2 - 2*(x^2 - y^2)"));
    ASSERT_TRUE(parse_biv_string(&env->pctx, &g, "x^3 + y^3 - 3*x*y"));
    cci_result_t res;
    ASSERT_TRUE(cci_intersect(&env->qctx, &res, &f, &g));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(res.has_common_component == 0ULL);
    ASSERT_TRUE(res.n_real >= 3ULL);
    int found_origin = 0;
    for (u64 i = 0; i < res.n_real; i++) {
      if (qqbar_is_zero(&res.pts[i].x) && qqbar_is_zero(&res.pts[i].y)) {
        ASSERT_TRUE(res.pts[i].mult == 4ULL);
        found_origin = 1;
      }
    }
    ASSERT_TRUE(found_origin);

    printf("DEMO 05_lemniscate_folium %.3f\n", dt);
    if (verbose) {
      printf("  [5] Lemniscate (deg 4) vs Folium (deg 3): %llu real pts, origin node mult=4, sum(mult)=%llu\n",
             (unsigned long long)res.n_real, (unsigned long long)res.bezout_finite_sum);
      for (u64 i = 0; i < res.n_real; i++) {
        printf("      P%llu = (", (unsigned long long)i);
        cci_print_qqbar(stdout, &env->qctx, &res.pts[i].x);
        printf(", ");
        cci_print_qqbar(stdout, &env->qctx, &res.pts[i].y);
        printf(")  mult=%llu\n", (unsigned long long)res.pts[i].mult);
      }
    }
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc5_lemniscate_folium",
                     "Lemniscate of Bernoulli vs Folium of Descartes", &f, &g, &res, 1, dt);
      fprintf(jfp, ",\n");
    }
  }

  /* --- Scenario 6: Common 1D Component + Remaining Isolated Points --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    cci_biv_t f, g;
    ASSERT_TRUE(parse_biv_string(&env->pctx, &f, "(y - x^2)*(x^2 + y^2 - 1)"));
    ASSERT_TRUE(parse_biv_string(&env->pctx, &g, "(y - x^2)*(x + y - 1)"));
    cci_result_t res;
    ASSERT_TRUE(cci_intersect(&env->qctx, &res, &f, &g));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(res.has_common_component == 1ULL);
    ASSERT_TRUE(res.common_gcd.len_y == 2ULL); /* y - x^2 */
    ASSERT_TRUE(res.n_real == 2ULL);
    ASSERT_TRUE(res.bezout_finite_sum == 2ULL);

    printf("DEMO 06_common_component %.3f\n", dt);
    if (verbose) {
      printf("  [6] Common Component: detected 1D gcd = ");
      cci_print_biv(stdout, &env->pool, &res.common_gcd, "x", "y");
      printf(", isolated remaining points (0, 1) and (1, 0)\n");
    }
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc6_common_comp",
                     "Common 1D Component + Isolated Transverse Intersections",
                     &f, &g, &res, 1, dt);
      fprintf(jfp, ",\n");
    }
  }

  /* --- Scenario 7: Near-Tangent 10^-16 Perturbation at (1, 1) (IEEE-754 double fails!) --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    volatile double five = 5.0, eps = 1e-16;
    ASSERT_TRUE(five + eps == 5.0 && five - eps == 5.0); /* IEEE-754 double collapses both to 5.0! */

    /* Parabola y = x^2 is tangent to circle (x - 3)^2 + y^2 = 5 at (1, 1).
     * Perturbing r^2 = 5 +- 10^-16 splits (1,1) into 2 crossings (r^2 + 10^-16) vs 0 (r^2 - 10^-16)! */
    cci_biv_t f, g_minus, g_plus;
    cci_biv_zero(&f);
    cci_biv_zero(&g_minus);
    i64 S = 10000000000000000LL; /* 10^16 */
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &f, 1, 0ULL, 1ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &f, -1, 2ULL, 0ULL));

    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_minus, S, 2ULL, 0ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_minus, -6 * S, 1ULL, 0ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_minus, S, 0ULL, 2ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_minus, 4 * S - 1, 0ULL, 0ULL));

    cci_result_t r_minus, r_plus;
    ASSERT_TRUE(cci_intersect(&env->qctx, &r_minus, &f, &g_minus));
    ASSERT_TRUE(r_minus.n_real == 2ULL && r_minus.bezout_finite_sum == 2ULL);
    double x0_ap = r_minus.pts[0].x_approx;
    double x1_ap = r_minus.pts[1].x_approx;
    if (jfp) {
      json_write_cci(jfp, &env->qctx, "sc7_near_tangent_minus",
                     "Near-Tangent 10^-16 Perturbation at (1,1) (Crossing Case)",
                     &f, &g_minus, &r_minus, 1, now_ms() - t0);
      fprintf(jfp, ",\n");
    }

    demo_env_reset(env);
    cci_biv_zero(&f);
    cci_biv_zero(&g_plus);
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &f, 1, 0ULL, 1ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &f, -1, 2ULL, 0ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_plus, S, 2ULL, 0ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_plus, -6 * S, 1ULL, 0ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_plus, S, 0ULL, 2ULL));
    ASSERT_TRUE(cci_biv_add_term_i64(&env->pctx, &g_plus, 4 * S + 1, 0ULL, 0ULL));
    ASSERT_TRUE(cci_intersect(&env->qctx, &r_plus, &f, &g_plus));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(r_plus.n_real == 0ULL && r_plus.bezout_finite_sum == 0ULL);

    printf("DEMO 07_near_tangent_1e16 %.3f\n", dt);
    if (verbose) {
      printf("  [7] Near-Tangent 10^-16 at (1,1) (IEEE-754 fails: 5+-1e-16==5): g- => %llu pts (x=%.12f, %.12f), g+ => %llu pts\n",
             (unsigned long long)r_minus.n_real, x0_ap, x1_ap,
             (unsigned long long)r_plus.n_real);
    }
  }

  /* --- Scenario 8: 1-Param CGS + Exact 7-Cell CAD (Circle-Parabola Family) --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    cgs_ppoly_t gens[2];
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[0], "y - x^2"));
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[1], "x^2 + (y - a)^2 - 1"));
    cgs_system_t *sys = &g_sys1;
    ASSERT_TRUE(cgs_compute(&env->pctx, sys, gens, 2ULL));
    cgs_cad_result_t *cad = &g_cad;
    ASSERT_TRUE(cgs_real_bifurcation_cad(&env->qctx, cad, &gens[0], &gens[1], sys));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(sys->n_strata >= 1ULL);
    ASSERT_TRUE(cad->n_crit == 3ULL);
    ASSERT_TRUE(cad->n_cells == 7ULL);
    const u64 exp_pts[7]  = { 0, 1, 2, 3, 4, 2, 0 };
    const u64 exp_mult[7] = { 0, 2, 2, 4, 4, 4, 0 };
    for (u64 c = 0; c < 7ULL; c++) {
      ASSERT_TRUE(cad->cells[c].n_real_pts == exp_pts[c]);
      ASSERT_TRUE(cad->cells[c].total_mult == exp_mult[c]);
    }

    printf("DEMO 08_cgs_cad_7cells %.3f\n", dt);
    if (verbose) {
      printf("  [8] 1-Param Circle-Parabola Family (y=x^2, x^2+(y-a)^2=1):\n");
      cgs_print_system(stdout, &env->pool, sys);
      cgs_print_cad(stdout, &env->qctx, cad);
    }
    if (jfp) {
      fprintf(jfp, "  \"sc8_circle_parabola_cad\": {\"title\":\"Circle-Parabola 7-Cell Bifurcation CAD\",\"time_ms\":%.3f,\"cgs\":", dt);
      json_write_cgs(jfp, &env->pool, sys);
      fprintf(jfp, ",\"cad\":");
      json_write_cad(jfp, &env->qctx, cad);
      fprintf(jfp, "},\n");
    }
  }

  /* --- Scenario 9: 1-Param CGS + IRRATIONAL Degree-3 Algebraic Bifurcation --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    cgs_ppoly_t gens[2];
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[0], "y - x^2"));
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[1], "(x - 1)^2 + y^2 - a"));
    cgs_system_t *sys = &g_sys1;
    ASSERT_TRUE(cgs_compute(&env->pctx, sys, gens, 2ULL));
    cgs_cad_result_t *cad = &g_cad;
    ASSERT_TRUE(cgs_real_bifurcation_cad(&env->qctx, cad, &gens[0], &gens[1], sys));
    double dt = now_ms() - t0;
    total_ms += dt;

    ASSERT_TRUE(cad->n_crit == 1ULL);
    ASSERT_TRUE(qqbar_degree(&cad->crit_vals[0]) == 3ULL);
    ASSERT_TRUE(cad->n_cells == 3ULL);
    ASSERT_TRUE(cad->cells[0].n_real_pts == 0ULL);
    ASSERT_TRUE(cad->cells[1].is_critical == 1ULL && cad->cells[1].n_real_pts == 1ULL);
    ASSERT_TRUE(cad->cells[1].pts[0].mult == 2ULL);
    ASSERT_TRUE(qqbar_degree(&cad->cells[1].pts[0].x) == 3ULL);
    ASSERT_TRUE(cad->cells[2].n_real_pts == 2ULL && cad->cells[2].total_mult == 2ULL);

    printf("DEMO 09_cgs_cad_cubic_alg %.3f\n", dt);
    if (verbose) {
      printf("  [9] 1-Param Irrational Cubic Bifurcation (y=x^2, (x-1)^2+y^2=a):\n");
      cgs_print_system(stdout, &env->pool, sys);
      cgs_print_cad(stdout, &env->qctx, cad);
    }
    if (jfp) {
      fprintf(jfp, "  \"sc9_irrational_cubic_cad\": {\"title\":\"Irrational Degree-3 Algebraic Bifurcation CAD\",\"time_ms\":%.3f,\"cgs\":", dt);
      json_write_cgs(jfp, &env->pool, sys);
      fprintf(jfp, ",\"cad\":");
      json_write_cad(jfp, &env->qctx, cad);
      fprintf(jfp, "},\n");
    }
  }

  /* --- Scenario 10: CGS Dimension Jump (10a) + 2-Parameter Circle Pencil CGS (10b) --- */
  demo_env_reset(env);
  {
    double t0 = now_ms();
    /* 10a: (x - a)(y - x^2) = 0, (x - 1)(y - a) = 0 => 1D vertical line jump at a = 1! */
    cgs_ppoly_t gens1[2];
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens1[0], "(x - a)*(y - x^2)"));
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens1[1], "(x - 1)*(y - a)"));
    cgs_system_t *sys1 = &g_sys1;
    ASSERT_TRUE(cgs_compute(&env->pctx, sys1, gens1, 2ULL));
    cgs_cad_result_t *cad1 = &g_cad;
    ASSERT_TRUE(cgs_real_bifurcation_cad(&env->qctx, cad1, &gens1[0], &gens1[1], sys1));

    int has_dim1 = 0, has_dim0 = 0, has_cad_common = 0;
    for (u64 s = 0; s < sys1->n_strata; s++) {
      if (sys1->strata[s].dim == 1) has_dim1 = 1;
      if (sys1->strata[s].dim == 0) has_dim0 = 1;
    }
    for (u64 c = 0; c < cad1->n_cells; c++) {
      if (cad1->cells[c].has_common_component) has_cad_common = 1;
    }
    ASSERT_TRUE(has_dim1 && has_dim0 && has_cad_common);

    /* 10b: 2-parameter Circle-Circle Pencil: x^2 + y^2 - a = 0, (x - b)^2 + y^2 - 1 = 0 */
    cgs_ppoly_t gens2[2];
    cgs_ppoly_zero(&gens2[0], 2ULL);
    cgs_ppoly_zero(&gens2[1], 2ULL);
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[0], 1, 2ULL, 0ULL, 0ULL, 0ULL));
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[0], 1, 0ULL, 2ULL, 0ULL, 0ULL));
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[0], -1, 0ULL, 0ULL, 1ULL, 0ULL));

    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[1], 1, 2ULL, 0ULL, 0ULL, 0ULL));
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[1], 1, 0ULL, 2ULL, 0ULL, 0ULL));
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[1], -2, 0ULL, 1ULL, 0ULL, 1ULL));
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[1], 1, 0ULL, 0ULL, 0ULL, 2ULL));
    ASSERT_TRUE(cgs_ppoly_add_term_2p(&env->pctx, &gens2[1], -1, 0ULL, 0ULL, 0ULL, 0ULL));

    cgs_system_t *sys2 = &g_sys2;
    ASSERT_TRUE(cgs_compute(&env->pctx, sys2, gens2, 2ULL));
    double dt = now_ms() - t0;
    total_ms += dt;

    int s2_dim1 = 0, s2_empty = 0, s2_dim0 = 0;
    for (u64 s = 0; s < sys2->n_strata; s++) {
      if (sys2->strata[s].dim == 1) s2_dim1 = 1;
      if (sys2->strata[s].dim == -1) s2_empty = 1;
      if (sys2->strata[s].dim == 0) s2_dim0 = 1;
    }
    ASSERT_TRUE(sys2->n_strata == 3ULL);
    ASSERT_TRUE(s2_dim1 && s2_empty && s2_dim0);

    printf("DEMO 10_cgs_dimjump_2param %.3f\n", dt);
    if (verbose) {
      printf("  [10a] 1-Param Dimension Jump ((x-a)(y-x^2), (x-1)(y-a)):\n");
      cgs_print_system(stdout, &env->pool, sys1);
      cgs_print_cad(stdout, &env->qctx, cad1);
      printf("  [10b] 2-Param Circle-Circle Pencil (x^2+y^2-a, (x-b)^2+y^2-1):\n");
      cgs_print_system(stdout, &env->pool, sys2);
    }
    if (jfp) {
      fprintf(jfp, "  \"sc10a_dim_jump\": {\"title\":\"1-Parameter Common-Component Dimension Jump\",\"time_ms\":%.3f,\"cgs\":", dt);
      json_write_cgs(jfp, &env->pool, sys1);
      fprintf(jfp, ",\"cad\":");
      json_write_cad(jfp, &env->qctx, cad1);
      fprintf(jfp, "},\n");
      fprintf(jfp, "  \"sc10b_2param_pencil\": {\"title\":\"2-Parameter Circle-Circle Pencil CGS\",\"time_ms\":%.3f,\"cgs\":", dt);
      json_write_cgs(jfp, &env->pool, sys2);
      fprintf(jfp, "}\n");
    }
  }

  if (jfp) fprintf(jfp, "}\n");
  printf("DEMO TOTAL %.3f\n", total_ms);
  printf("ALL 10 FLINT CURVE-INTERSECT & PARAMETRIC CGS/CAD SCENARIOS PASSED!\n");
  return 0;
}

/* Regression self-tests closing Audit R106 P1-5 & P2-4 edge cases */
static int run_self_tests(DemoEnv *env) {
  static cgs_system_t sys;
  static cgs_cad_result_t cad;

  /* R106-1: tail_reduce sign preservation on G = {x + 1, y^2 + 3*x + 2} => {x + 1, y^2 - 1} */
  demo_env_reset(env);
  {
    cgs_ppoly_t gens[2];
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[0], "x + 1"));
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[1], "y^2 + 3*x + 2"));
    ASSERT_TRUE(cgs_compute(&env->pctx, &sys, gens, 2ULL));
    ASSERT_TRUE(sys.n_strata == 1ULL && sys.strata[0].n_G == 2ULL);
    const cgs_ppoly_t *gy = &sys.strata[0].G[1];
    ASSERT_TRUE(gy->length == 2ULL && gy->terms[0].ey == 2ULL && gy->terms[1].ey == 0ULL &&
                gy->terms[1].ex == 0ULL);
    ASSERT_TRUE(gy->terms[1].coeff.length == 1ULL &&
                bi_is_neg(&env->pool, gy->terms[1].coeff.coeffs[0]) != 0ULL);
  }

  /* R106-2: CAD projection of G[1..] on f = x, g = y^2 - a => bifurcation at a = 0 (0 -> 1 -> 2) */
  demo_env_reset(env);
  {
    cgs_ppoly_t gens[2];
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[0], "x"));
    ASSERT_TRUE(parse_cgs1_string(&env->pctx, &gens[1], "y^2 - a"));
    ASSERT_TRUE(cgs_compute(&env->pctx, &sys, gens, 2ULL));
    ASSERT_TRUE(cgs_real_bifurcation_cad(&env->qctx, &cad, &gens[0], &gens[1], &sys));
    ASSERT_TRUE(cad.n_crit == 1ULL && cad.n_cells == 3ULL);
    ASSERT_TRUE(qqbar_is_zero(&cad.crit_vals[0]));
    ASSERT_TRUE(cad.cells[0].n_real_pts == 0ULL);
    ASSERT_TRUE(cad.cells[1].n_real_pts == 1ULL && cad.cells[1].total_mult == 2ULL);
    ASSERT_TRUE(cad.cells[2].n_real_pts == 2ULL && cad.cells[2].total_mult == 2ULL);
  }

  /* R106-3: Degenerate zero curves (0, 0) => has_common_component = 1 */
  demo_env_reset(env);
  {
    cci_biv_t zf, zg;
    cci_biv_zero(&zf);
    cci_biv_zero(&zg);
    cci_result_t res;
    ASSERT_TRUE(cci_intersect(&env->qctx, &res, &zf, &zg));
    ASSERT_TRUE(res.has_common_component == 1ULL);
  }

  /* R106-4: High-degree (> CCI_MAX_PTS) root isolation fails closed with ZERO OOB */
  demo_env_reset(env);
  {
    /* Build prod_{k=1}^{35} (x - k) (degree 35 > CCI_MAX_PTS=32, 35 real roots) */
    fmpz_poly_t p, lin, prod;
    cci_zpoly_init(&p); cci_zpoly_init(&lin); cci_zpoly_init(&prod);
    ASSERT_TRUE(fmpz_poly_one(&env->arena, &p));
    for (i64 k = 1; k <= 35; k++) {
      i64 c[2] = { -k, 1 };
      ASSERT_TRUE(cci_zpoly_from_i64(&env->pctx, &lin, c, 2ULL));
      ASSERT_TRUE(fmpz_poly_mul(&env->pctx, &prod, &p, &lin));
      p = prod;
    }
    qqbar_t small_buf[4];
    u64 cnt = cci_zpoly_real_roots(&env->qctx, small_buf, NULL, 4ULL, &p);
    ASSERT_TRUE(cnt == QQBAR_ERR_COUNT); /* safely refused > max_roots with ZERO OOB! */
  }

  /* R106-5: Parser rejects integer overflow and excessive exponent cleanly without UB */
  demo_env_reset(env);
  {
    cci_biv_t tmp;
    ASSERT_TRUE(!parse_biv_string(&env->pctx, &tmp, "999999999999999999999*x"));
    ASSERT_TRUE(!parse_biv_string(&env->pctx, &tmp, "x^100 + y"));
  }

  printf("ALL 5 CURVE-INTERSECT R106 SELF-TESTS PASSED!\n");
  return 0;
}

int main(int argc, char **argv) {
  static DemoEnv env;
  int verbose = 0;
  int desmos = 0;
  const char *json_path = NULL;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--self-test") == 0) {
      return run_self_tests(&env);
    } else if (strcmp(argv[i], "--verbose") == 0 || strcmp(argv[i], "-v") == 0) {
      verbose = 1;
    } else if (strcmp(argv[i], "--desmos") == 0) {
      desmos = 1;
    } else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
      json_path = argv[++i];
    } else if (strcmp(argv[i], "--cci") == 0 && i + 2 < argc) {
      const char *fs = argv[++i];
      const char *gs = argv[++i];
      for (int j = i + 1; j < argc; j++) {
        if (strcmp(argv[j], "--desmos") == 0) desmos = 1;
      }
      demo_env_reset(&env);
      cci_biv_t f, g;
      if (!parse_biv_string(&env.pctx, &f, fs)) {
        fprintf(stderr, "Failed to parse f(x,y): %s\n", fs);
        return 2;
      }
      if (!parse_biv_string(&env.pctx, &g, gs)) {
        fprintf(stderr, "Failed to parse g(x,y): %s\n", gs);
        return 2;
      }
      double t0 = now_ms();
      cci_result_t res;
      if (!cci_intersect(&env.qctx, &res, &f, &g)) {
        fprintf(stderr, "cci_intersect failed\n");
        return 1;
      }
      double dt = now_ms() - t0;
      printf("Exact Curve-Curve Intersection (%.3f ms):\n  f(x,y) = ", dt);
      cci_print_biv(stdout, &env.pool, &f, "x", "y");
      printf("\n  g(x,y) = ");
      cci_print_biv(stdout, &env.pool, &g, "x", "y");
      printf("\n");
      if (res.has_common_component) {
        printf("  Common 1D component GCD = ");
        cci_print_biv(stdout, &env.pool, &res.common_gcd, "x", "y");
        printf("\n");
      }
      printf("  Found %llu exact real point(s), sum(mult)=%llu (shear k=%llu):\n",
             (unsigned long long)res.n_real, (unsigned long long)res.bezout_finite_sum,
             (unsigned long long)res.shear_k);
      for (u64 k = 0; k < res.n_real; k++) {
        printf("    [%llu] x = ", (unsigned long long)k);
        cci_print_qqbar(stdout, &env.qctx, &res.pts[k].x);
        printf(", y = ");
        cci_print_qqbar(stdout, &env.qctx, &res.pts[k].y);
        printf("  (mult=%llu)\n", (unsigned long long)res.pts[k].mult);
      }
      if (desmos) cci_print_desmos(stdout, &env.qctx, &f, &g, &res);
      return 0;
    } else if (strcmp(argv[i], "--cgs1") == 0 && i + 2 < argc) {
      const char *fs = argv[++i];
      const char *gs = argv[++i];
      demo_env_reset(&env);
      cgs_ppoly_t gens[2];
      if (!parse_cgs1_string(&env.pctx, &gens[0], fs) ||
          !parse_cgs1_string(&env.pctx, &gens[1], gs)) {
        fprintf(stderr, "Failed to parse 1-parameter curves in (x, y, a)\n");
        return 2;
      }
      double t0 = now_ms();
      static cgs_system_t cli_sys;
      static cgs_cad_result_t cli_cad;
      if (!cgs_compute(&env.pctx, &cli_sys, gens, 2ULL) ||
          !cgs_real_bifurcation_cad(&env.qctx, &cli_cad, &gens[0], &gens[1], &cli_sys)) {
        fprintf(stderr, "CGS/CAD computation failed\n");
        return 1;
      }
      printf("Computed CGS + Exact Real Bifurcation CAD in %.3f ms:\n", now_ms() - t0);
      cgs_print_system(stdout, &env.pool, &cli_sys);
      cgs_print_cad(stdout, &env.qctx, &cli_cad);
      return 0;
    }
  }

  FILE *jfp = NULL;
  if (json_path) {
    jfp = fopen(json_path, "w");
    if (!jfp) {
      perror("fopen --json");
      return 1;
    }
  }
  int rc = run_all_scenarios(&env, verbose, desmos, jfp);
  if (jfp) fclose(jfp);
  return rc;
}
