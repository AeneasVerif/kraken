/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * Verified x86-64 Machine-Code Live-Wiring helpers for `constraints_solve.c`
 * (`NativeConstraintsSolve`, `Realization byteSem`, <= std3, 0 sorry).
 */

#if defined(BQ_X64_SECTION_DEFS)

static _Atomic uint64_t g_bq_x64_fn_mask = 0ULL;
static _Atomic uint64_t g_bq_x64_total = 0ULL;
static _Atomic uint64_t g_bq_x64_quad_sgn = 0ULL;
static _Atomic uint64_t g_bq_x64_line_line = 0ULL;
static _Atomic uint64_t g_bq_x64_line_circle = 0ULL;
static _Atomic uint64_t g_bq_x64_circle_circle = 0ULL;
static _Atomic uint64_t g_bq_x64_eval_line_sgn = 0ULL;
static _Atomic uint64_t g_bq_x64_poly_eval = 0ULL;
static _Atomic uint64_t g_bq_x64_poly_neg_rem = 0ULL;
static _Atomic uint64_t g_bq_x64_sturm_var = 0ULL;
static _Atomic uint64_t g_bq_x64_bisect_step = 0ULL;
static _Atomic uint64_t g_bq_x64_fallback = 0ULL;

static inline uint32_t bq_popcount64(uint64_t x) {
  uint32_t c = 0U;
  while (x != 0ULL) { x &= (x - 1ULL); c++; }
  return c;
}

void bq_x64_stats_get(BqX64CallStats *out) {
  if (!out) return;
  memset(out, 0, sizeof(*out));
#ifdef BQ_LINK_VERIFIED_X64
  out->verified_x64_active = 1;
#else
  out->verified_x64_active = 0;
#endif
  out->fn_mask = atomic_load_explicit(&g_bq_x64_fn_mask, memory_order_relaxed);
  out->distinct_fns = bq_popcount64(out->fn_mask);
  out->total_calls = atomic_load_explicit(&g_bq_x64_total, memory_order_relaxed);
  out->quad_sgn_calls = atomic_load_explicit(&g_bq_x64_quad_sgn, memory_order_relaxed);
  out->line_line_calls = atomic_load_explicit(&g_bq_x64_line_line, memory_order_relaxed);
  out->line_circle_calls = atomic_load_explicit(&g_bq_x64_line_circle, memory_order_relaxed);
  out->circle_circle_calls = atomic_load_explicit(&g_bq_x64_circle_circle, memory_order_relaxed);
  out->eval_line_sgn_calls = atomic_load_explicit(&g_bq_x64_eval_line_sgn, memory_order_relaxed);
  out->poly_eval_calls = atomic_load_explicit(&g_bq_x64_poly_eval, memory_order_relaxed);
  out->poly_neg_rem_calls = atomic_load_explicit(&g_bq_x64_poly_neg_rem, memory_order_relaxed);
  out->sturm_var_calls = atomic_load_explicit(&g_bq_x64_sturm_var, memory_order_relaxed);
  out->bisect_step_calls = atomic_load_explicit(&g_bq_x64_bisect_step, memory_order_relaxed);
  out->fallback_calls = atomic_load_explicit(&g_bq_x64_fallback, memory_order_relaxed);
}

void bq_x64_stats_reset(void) {
  atomic_store_explicit(&g_bq_x64_fn_mask, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_total, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_quad_sgn, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_line_line, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_line_circle, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_circle_circle, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_eval_line_sgn, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_poly_eval, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_poly_neg_rem, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_sturm_var, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_bisect_step, 0ULL, memory_order_relaxed);
  atomic_store_explicit(&g_bq_x64_fallback, 0ULL, memory_order_relaxed);
}

#ifdef BQ_LINK_VERIFIED_X64
#define BQ_X64_BI_OOM           0ULL
#define BQ_X64_BI_ZERO          1ULL
#define BQ_X64_BI_ONE           3ULL
#define BQ_X64_BREP_ERR_OOM     0ULL
#define BQ_X64_BREP_OK          1ULL
#define BQ_X64_ISO_EXACT_ROOT   2ULL
#define BQ_X64_BREP_ERR_DEGEN   3ULL

typedef struct {
  uint64_t limbs;
  uint64_t len;
  uint64_t cap;
  uint64_t scratch;
  uint64_t scratch_cap;
} BqX64BiPool;

typedef struct {
  uint64_t num;
  uint64_t den;
} BqX64BigRat;

typedef struct {
  BqX64BigRat a;
  BqX64BigRat b;
  BqX64BigRat c;
} BqX64LineRat;

typedef struct {
  BqX64BigRat cx;
  BqX64BigRat cy;
  BqX64BigRat r2;
} BqX64CircleRat;

typedef struct {
  BqX64BigRat x;
  BqX64BigRat y;
} BqX64Pt2Rat;

typedef struct {
  BqX64BigRat x0;
  BqX64BigRat x1;
  BqX64BigRat y0;
  BqX64BigRat y1;
  BqX64BigRat rad;
} BqX64QuadPt2Rat;

typedef struct {
  uint64_t        count;
  BqX64QuadPt2Rat base;
} BqX64QuadPairOut;

typedef struct {
  const BqX64BigRat *coeffs;
  const uint64_t    *lens;
  uint64_t           n_polys;
  uint64_t           stride;
} BqX64SturmChainView;

_Static_assert(sizeof(BqX64BiPool) == 40, "BqX64BiPool ABI");
_Static_assert(sizeof(BqX64BigRat) == 16, "BqX64BigRat ABI");
_Static_assert(sizeof(BqX64LineRat) == 48, "BqX64LineRat ABI");
_Static_assert(sizeof(BqX64CircleRat) == 48, "BqX64CircleRat ABI");
_Static_assert(sizeof(BqX64Pt2Rat) == 32, "BqX64Pt2Rat ABI");
_Static_assert(sizeof(BqX64QuadPt2Rat) == 80, "BqX64QuadPt2Rat ABI");
_Static_assert(sizeof(BqX64QuadPairOut) == 88, "BqX64QuadPairOut ABI");
_Static_assert(sizeof(BqX64SturmChainView) == 32, "BqX64SturmChainView ABI");

extern uint64_t leanqbe_bi_pool_init(BqX64BiPool *pool, uint64_t *buf,
                                     uint64_t total_words, uint64_t scratch_words);
extern uint64_t leanqbe_bi_from_i64(BqX64BiPool *pool, int64_t x);
extern uint64_t leanqbe_bi_is_neg(BqX64BiPool *pool, uint64_t a);
extern uint64_t leanqbe_bi_limb_len(BqX64BiPool *pool, uint64_t a);
extern uint64_t leanqbe_bi_unpack_mag(BqX64BiPool *pool, uint64_t a, uint64_t *dst);
extern uint64_t leanqbe_bi_add(BqX64BiPool *pool, uint64_t a, uint64_t b);
extern uint64_t leanqbe_bi_sub(BqX64BiPool *pool, uint64_t a, uint64_t b);
extern uint64_t leanqbe_bi_mul(BqX64BiPool *pool, uint64_t a, uint64_t b);
extern uint64_t leanqbe_br_normalize(BqX64BiPool *pool, BqX64BigRat *out,
                                     uint64_t num, uint64_t den);
extern uint64_t leanqbe_br_from_i64_pair(BqX64BiPool *pool, BqX64BigRat *out,
                                         int64_t num, int64_t den);

extern uint64_t leanqbe_bq_quad_sgn_rat(BqX64BiPool *pool, int64_t *sgn_out,
                                        const BqX64BigRat *a, const BqX64BigRat *b,
                                        const BqX64BigRat *d, BqX64BigRat *scr);
extern uint64_t leanqbe_bq_solve_line_line_rat(BqX64BiPool *pool, BqX64Pt2Rat *out,
                                               const BqX64LineRat *l1, const BqX64LineRat *l2,
                                               BqX64BigRat *scr);
extern uint64_t leanqbe_bq_solve_line_circle_rat(BqX64BiPool *pool, BqX64QuadPairOut *out,
                                                 const BqX64LineRat *line,
                                                 const BqX64CircleRat *circ,
                                                 BqX64BigRat *scr);
extern uint64_t leanqbe_bq_solve_circle_circle_rat(BqX64BiPool *pool, BqX64QuadPairOut *out,
                                                   const BqX64CircleRat *c1,
                                                   const BqX64CircleRat *c2,
                                                   BqX64BigRat *scr);
extern uint64_t leanqbe_bq_eval_line_sgn_quad_rat(BqX64BiPool *pool, int64_t *sgn_out,
                                                  const BqX64QuadPt2Rat *pt,
                                                  const BqX64LineRat *line,
                                                  BqX64BigRat *scr);
extern uint64_t leanqbe_bq_poly_eval_rat(BqX64BiPool *pool, BqX64BigRat *out,
                                         const BqX64BigRat *coeffs, uint64_t len,
                                         const BqX64BigRat *x, BqX64BigRat *scr);
extern uint64_t leanqbe_bq_poly_neg_rem_rat(BqX64BiPool *pool, BqX64BigRat *r_buf,
                                            uint64_t *r_len_io, const BqX64BigRat *b_buf,
                                            uint64_t b_len, BqX64BigRat *scr);
extern uint64_t leanqbe_bq_sturm_variations_rat(BqX64BiPool *pool, uint64_t *var_out,
                                                const BqX64SturmChainView *chain,
                                                const BqX64BigRat *x, BqX64BigRat *scr);
extern uint64_t leanqbe_bq_iso_bisect_step_rat(BqX64BiPool *pool, BqX64BigRat *lo_io,
                                               BqX64BigRat *hi_io,
                                               const BqX64BigRat *coeffs, uint64_t len,
                                               BqX64BigRat *scr);

static inline void bq_x64_record(uint32_t fn_bit) {
  atomic_fetch_or_explicit(&g_bq_x64_fn_mask, (1ULL << fn_bit), memory_order_relaxed);
  atomic_fetch_add_explicit(&g_bq_x64_total, 1ULL, memory_order_relaxed);
}
#endif /* BQ_LINK_VERIFIED_X64 */

#elif defined(BQ_X64_SECTION_BRIDGE)

#ifdef BQ_LINK_VERIFIED_X64
static int bq_x64_pool_init(BqX64BiPool *pool, uint64_t *buf, uint64_t total_w, uint64_t scr_w) {
  bq_x64_record(BQ_X64_FN_BI_POOL_INIT);
  return leanqbe_bi_pool_init(pool, buf, total_w, scr_w) == 1ULL;
}

static int bq_x64_bi_from_u64(BqX64BiPool *pool, uint64_t v, uint64_t *out_h) {
  if (v <= (uint64_t)INT64_MAX) {
    bq_x64_record(BQ_X64_FN_BI_FROM_I64);
    uint64_t h = leanqbe_bi_from_i64(pool, (int64_t)v);
    if (h == BQ_X64_BI_OOM) return 0;
    *out_h = h;
    return 1;
  }
  bq_x64_record(BQ_X64_FN_BI_FROM_I64);
  uint64_t hi = leanqbe_bi_from_i64(pool, (int64_t)(v >> 32));
  uint64_t lo = leanqbe_bi_from_i64(pool, (int64_t)(v & 0xFFFFFFFFULL));
  uint64_t base = leanqbe_bi_from_i64(pool, (int64_t)(1ULL << 32));
  if (hi == BQ_X64_BI_OOM || lo == BQ_X64_BI_OOM || base == BQ_X64_BI_OOM) return 0;
  bq_x64_record(BQ_X64_FN_BI_MUL);
  uint64_t sh = leanqbe_bi_mul(pool, hi, base);
  if (sh == BQ_X64_BI_OOM) return 0;
  bq_x64_record(BQ_X64_FN_BI_ADD);
  uint64_t res = leanqbe_bi_add(pool, sh, lo);
  if (res == BQ_X64_BI_OOM) return 0;
  *out_h = res;
  return 1;
}

static int bq_x64_bi_from_big(BqX64BiPool *pool, const BqBigInt *a, uint64_t *out_h) {
  if (a->sign == 0 || a->len == 0U) {
    *out_h = BQ_X64_BI_ZERO;
    return 1;
  }
  const uint32_t *d = bi_cdata(a);
  if (a->len == 1U) {
    int64_t v = (a->sign < 0) ? -(int64_t)d[0] : (int64_t)d[0];
    bq_x64_record(BQ_X64_FN_BI_FROM_I64);
    uint64_t h = leanqbe_bi_from_i64(pool, v);
    if (h == BQ_X64_BI_OOM) return 0;
    *out_h = h;
    return 1;
  }
  if (a->len == 2U) {
    uint64_t mag = ((uint64_t)d[1] << 32) | (uint64_t)d[0];
    if (mag < (1ULL << 62)) {
      int64_t v = (a->sign < 0) ? -(int64_t)mag : (int64_t)mag;
      bq_x64_record(BQ_X64_FN_BI_FROM_I64);
      uint64_t h = leanqbe_bi_from_i64(pool, v);
      if (h == BQ_X64_BI_OOM) return 0;
      *out_h = h;
      return 1;
    }
  }
  bq_x64_record(BQ_X64_FN_BI_FROM_I64);
  uint64_t base = leanqbe_bi_from_i64(pool, (int64_t)(1ULL << 32));
  if (base == BQ_X64_BI_OOM) return 0;
  uint64_t acc = BQ_X64_BI_ZERO;
  for (size_t i = a->len; i > 0U; i--) {
    if (acc != BQ_X64_BI_ZERO) {
      bq_x64_record(BQ_X64_FN_BI_MUL);
      acc = leanqbe_bi_mul(pool, acc, base);
      if (acc == BQ_X64_BI_OOM) return 0;
    }
    bq_x64_record(BQ_X64_FN_BI_FROM_I64);
    uint64_t limb = leanqbe_bi_from_i64(pool, (int64_t)d[i - 1U]);
    if (limb == BQ_X64_BI_OOM) return 0;
    bq_x64_record(BQ_X64_FN_BI_ADD);
    acc = leanqbe_bi_add(pool, acc, limb);
    if (acc == BQ_X64_BI_OOM) return 0;
  }
  if (a->sign < 0) {
    bq_x64_record(BQ_X64_FN_BI_SUB);
    acc = leanqbe_bi_sub(pool, BQ_X64_BI_ZERO, acc);
    if (acc == BQ_X64_BI_OOM) return 0;
  }
  *out_h = acc;
  return 1;
}

static int bq_x64_bi_to_big(BqX64BiPool *pool, uint64_t h, BqBigInt *dst) {
  bq_x64_record(BQ_X64_FN_BI_LIMB_LEN);
  uint64_t n64 = leanqbe_bi_limb_len(pool, h);
  if (n64 == 0ULL) {
    bi_set_zero(dst);
    return 1;
  }
  bq_x64_record(BQ_X64_FN_BI_IS_NEG);
  uint64_t neg = leanqbe_bi_is_neg(pool, h);
  uint64_t stack_w[64];
  uint64_t *wbuf = stack_w;
  if (n64 > 64ULL) {
    wbuf = (uint64_t *)malloc((size_t)n64 * sizeof(uint64_t));
    if (!wbuf) return 0;
  }
  bq_x64_record(BQ_X64_FN_BI_UNPACK_MAG);
  uint64_t hdr = leanqbe_bi_unpack_mag(pool, h, wbuf);
  uint64_t got = hdr >> 1ULL;
  int ok = bi_reserve(dst, (size_t)(got * 2ULL));
  if (ok) {
    uint32_t *out32 = bi_data(dst);
    for (uint64_t i = 0ULL; i < got; i++) {
      out32[2U * i] = (uint32_t)(wbuf[i] & 0xFFFFFFFFULL);
      out32[2U * i + 1U] = (uint32_t)(wbuf[i] >> 32);
    }
    dst->len = (size_t)(got * 2ULL);
    dst->sign = (neg != 0ULL) ? -1 : 1;
    bi_trim(dst);
  }
  if (wbuf != stack_w) free(wbuf);
  return ok;
}

static int bq_x64_br_from_big(BqX64BiPool *pool, const BqBigRat *src, BqX64BigRat *dst) {
  uint64_t hn = 0ULL, hd = 0ULL;
  if (!bq_x64_bi_from_big(pool, &src->num, &hn)) return 0;
  if (!bq_x64_bi_from_big(pool, &src->den, &hd)) return 0;
  bq_x64_record(BQ_X64_FN_BR_NORMALIZE);
  return leanqbe_br_normalize(pool, dst, hn, hd) == 1ULL;
}

static int bq_x64_br_to_big(BqX64BiPool *pool, const BqX64BigRat *src, BqBigRat *dst) {
  if (!bq_x64_bi_to_big(pool, src->num, &dst->num)) return 0;
  if (!bq_x64_bi_to_big(pool, src->den, &dst->den)) return 0;
  return br_normalize(dst);
}

static int bq_x64_try_big_quad_sgn(const BqBigRat *a, const BqBigRat *b,
                                   uint64_t d, int *sgn_out) {
  uint64_t buf[4096];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 4096ULL, 1024ULL)) {
    BqX64BigRat xa, xb, xd, scr[4];
    uint64_t hd = 0ULL;
    if (bq_x64_br_from_big(&pool, a, &xa) &&
        bq_x64_br_from_big(&pool, b, &xb) &&
        bq_x64_bi_from_u64(&pool, d, &hd)) {
      xd.num = hd;
      xd.den = BQ_X64_BI_ONE;
      int64_t sgn = 0;
      bq_x64_record(BQ_X64_FN_QUAD_SGN);
      atomic_fetch_add_explicit(&g_bq_x64_quad_sgn, 1ULL, memory_order_relaxed);
      if (leanqbe_bq_quad_sgn_rat(&pool, &sgn, &xa, &xb, &xd, scr) == BQ_X64_BREP_OK) {
        *sgn_out = (int)sgn;
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}

static int bq_x64_try_rat_quad_sgn(BqRat a, BqRat b, uint64_t d, int *sgn_out) {
  if (a.den <= 0 || b.den <= 0 || a.num == INT64_MIN || b.num == INT64_MIN) return 0;
  uint64_t buf[2048];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 2048ULL, 512ULL)) {
    BqX64BigRat xa, xb, xd, scr[4];
    uint64_t hd = 0ULL;
    bq_x64_record(BQ_X64_FN_BR_FROM_I64_PAIR);
    if (leanqbe_br_from_i64_pair(&pool, &xa, a.num, a.den) == 1ULL &&
        leanqbe_br_from_i64_pair(&pool, &xb, b.num, b.den) == 1ULL &&
        bq_x64_bi_from_u64(&pool, d, &hd)) {
      xd.num = hd;
      xd.den = BQ_X64_BI_ONE;
      int64_t sgn = 0;
      bq_x64_record(BQ_X64_FN_QUAD_SGN);
      atomic_fetch_add_explicit(&g_bq_x64_quad_sgn, 1ULL, memory_order_relaxed);
      if (leanqbe_bq_quad_sgn_rat(&pool, &sgn, &xa, &xb, &xd, scr) == BQ_X64_BREP_OK) {
        *sgn_out = (int)sgn;
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}
#endif /* BQ_LINK_VERIFIED_X64 */

#elif defined(BQ_X64_SECTION_SOLVE2D)

#ifdef BQ_LINK_VERIFIED_X64
static int bq_x64_unpack_quad_pair(BqX64BiPool *pool, const BqX64QuadPairOut *qout,
                                   BqBigPt2 out[2], size_t *n_out) {
  if (qout->count == 0ULL) {
    *n_out = 0U;
    return 1;
  }
  if (qout->count == 1ULL) {
    if (!bq_x64_br_to_big(pool, &qout->base.x0, &out[0].x0) ||
        !bq_x64_br_to_big(pool, &qout->base.y0, &out[0].y0)) {
      return 0;
    }
    br_set_i64(&out[0].x1, 0);
    br_set_i64(&out[0].y1, 0);
    out[0].d = 1ULL;
    *n_out = 1U;
    return 1;
  }
  BqBigRat x0, x1, y0, y1, rad, k, sx, sy;
  BqBigInt dP, sP, dQ, sQ, d_tot, den_k;
  br_init(&x0); br_init(&x1); br_init(&y0); br_init(&y1);
  br_init(&rad); br_init(&k); br_init(&sx); br_init(&sy);
  bi_init(&dP); bi_init(&sP); bi_init(&dQ); bi_init(&sQ); bi_init(&d_tot); bi_init(&den_k);
  int ok = 0;
  if (!bq_x64_br_to_big(pool, &qout->base.x0, &x0) ||
      !bq_x64_br_to_big(pool, &qout->base.x1, &x1) ||
      !bq_x64_br_to_big(pool, &qout->base.y0, &y0) ||
      !bq_x64_br_to_big(pool, &qout->base.y1, &y1) ||
      !bq_x64_br_to_big(pool, &qout->base.rad, &rad)) {
    goto done;
  }
  if (!bi_squarefree(&rad.num, &dP, &sP) || !bi_squarefree(&rad.den, &dQ, &sQ) ||
      !bi_mul(&d_tot, &dP, &dQ) || !bi_fits_u64(&d_tot)) {
    goto done;
  }
  uint64_t d_u64 = bi_to_u64(&d_tot);
  if (!bi_mul(&den_k, &sQ, &dQ) || !bi_copy(&k.num, &sP) || !bi_copy(&k.den, &den_k) ||
      !br_normalize(&k) || !br_mul(&sx, &x1, &k) || !br_mul(&sy, &y1, &k)) {
    goto done;
  }
  if (d_u64 == 1ULL) {
    if (!br_add(&out[0].x0, &x0, &sx) || !br_add(&out[0].y0, &y0, &sy) ||
        !br_sub(&out[1].x0, &x0, &sx) || !br_sub(&out[1].y0, &y0, &sy)) {
      goto done;
    }
    br_set_i64(&out[0].x1, 0); br_set_i64(&out[0].y1, 0); out[0].d = 1ULL;
    br_set_i64(&out[1].x1, 0); br_set_i64(&out[1].y1, 0); out[1].d = 1ULL;
  } else {
    if (!br_copy(&out[0].x0, &x0) || !br_copy(&out[0].x1, &sx) ||
        !br_copy(&out[0].y0, &y0) || !br_copy(&out[0].y1, &sy) ||
        !br_copy(&out[1].x0, &x0) || !br_copy(&out[1].x1, &sx) ||
        !br_copy(&out[1].y0, &y0) || !br_copy(&out[1].y1, &sy)) {
      goto done;
    }
    br_neg(&out[1].x1);
    br_neg(&out[1].y1);
    out[0].d = d_u64;
    out[1].d = d_u64;
  }
  *n_out = 2U;
  ok = 1;
done:
  br_clear(&x0); br_clear(&x1); br_clear(&y0); br_clear(&y1);
  br_clear(&rad); br_clear(&k); br_clear(&sx); br_clear(&sy);
  bi_clear(&dP); bi_clear(&sP); bi_clear(&dQ); bi_clear(&sQ); bi_clear(&d_tot); bi_clear(&den_k);
  return ok;
}

static int bq_x64_try_line_line(const BqEq2D *l1, const BqEq2D *l2,
                                BqBigPt2 out[2], size_t *n_out, int *res_out) {
  uint64_t buf[4096];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 4096ULL, 1024ULL)) {
    BqX64LineRat xl1, xl2;
    BqX64Pt2Rat xpt;
    BqX64BigRat scr[4];
    if (bq_x64_br_from_big(&pool, &l1->a, &xl1.a) &&
        bq_x64_br_from_big(&pool, &l1->b, &xl1.b) &&
        bq_x64_br_from_big(&pool, &l1->c, &xl1.c) &&
        bq_x64_br_from_big(&pool, &l2->a, &xl2.a) &&
        bq_x64_br_from_big(&pool, &l2->b, &xl2.b) &&
        bq_x64_br_from_big(&pool, &l2->c, &xl2.c)) {
      bq_x64_record(BQ_X64_FN_SOLVE_LINE_LINE);
      atomic_fetch_add_explicit(&g_bq_x64_line_line, 1ULL, memory_order_relaxed);
      uint64_t rc = leanqbe_bq_solve_line_line_rat(&pool, &xpt, &xl1, &xl2, scr);
      if (rc == BQ_X64_BREP_ERR_DEGEN) { *res_out = 0; return 1; }
      if (rc == BQ_X64_BREP_OK &&
          bq_x64_br_to_big(&pool, &xpt.x, &out[0].x0) &&
          bq_x64_br_to_big(&pool, &xpt.y, &out[0].y0)) {
        br_set_i64(&out[0].x1, 0);
        br_set_i64(&out[0].y1, 0);
        out[0].d = 1ULL;
        *n_out = 1U;
        *res_out = 1;
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}

static int bq_x64_try_line_circle(const BqEq2D *line, const BqEq2D *circ,
                                  BqBigPt2 out[2], size_t *n_out, int *res_out) {
  uint64_t buf[4096];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 4096ULL, 1024ULL)) {
    BqX64LineRat xl;
    BqX64CircleRat xc;
    BqX64QuadPairOut qout;
    BqX64BigRat scr[8];
    memset(&qout, 0, sizeof(qout));
    if (bq_x64_br_from_big(&pool, &line->a, &xl.a) &&
        bq_x64_br_from_big(&pool, &line->b, &xl.b) &&
        bq_x64_br_from_big(&pool, &line->c, &xl.c) &&
        bq_x64_br_from_big(&pool, &circ->a, &xc.cx) &&
        bq_x64_br_from_big(&pool, &circ->b, &xc.cy) &&
        bq_x64_br_from_big(&pool, &circ->c, &xc.r2)) {
      bq_x64_record(BQ_X64_FN_SOLVE_LINE_CIRCLE);
      atomic_fetch_add_explicit(&g_bq_x64_line_circle, 1ULL, memory_order_relaxed);
      uint64_t rc = leanqbe_bq_solve_line_circle_rat(&pool, &qout, &xl, &xc, scr);
      if (rc == BQ_X64_BREP_ERR_DEGEN) { *res_out = 0; return 1; }
      if (rc == BQ_X64_BREP_OK) {
        *res_out = bq_x64_unpack_quad_pair(&pool, &qout, out, n_out);
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}

static int bq_x64_try_circle_circle(const BqEq2D *c1, const BqEq2D *c2,
                                    BqBigPt2 out[2], size_t *n_out, int *res_out) {
  uint64_t buf[4096];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 4096ULL, 1024ULL)) {
    BqX64CircleRat xc1, xc2;
    BqX64QuadPairOut qout;
    BqX64BigRat scr[14];
    memset(&qout, 0, sizeof(qout));
    if (bq_x64_br_from_big(&pool, &c1->a, &xc1.cx) &&
        bq_x64_br_from_big(&pool, &c1->b, &xc1.cy) &&
        bq_x64_br_from_big(&pool, &c1->c, &xc1.r2) &&
        bq_x64_br_from_big(&pool, &c2->a, &xc2.cx) &&
        bq_x64_br_from_big(&pool, &c2->b, &xc2.cy) &&
        bq_x64_br_from_big(&pool, &c2->c, &xc2.r2)) {
      bq_x64_record(BQ_X64_FN_SOLVE_CIRC_CIRC);
      atomic_fetch_add_explicit(&g_bq_x64_circle_circle, 1ULL, memory_order_relaxed);
      uint64_t rc = leanqbe_bq_solve_circle_circle_rat(&pool, &qout, &xc1, &xc2, scr);
      if (rc == BQ_X64_BREP_ERR_DEGEN) { *res_out = 0; return 1; }
      if (rc == BQ_X64_BREP_OK) {
        *res_out = bq_x64_unpack_quad_pair(&pool, &qout, out, n_out);
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}

static int bq_x64_try_eval_line_sgn(const BqBigPt2 *p, const BqBigRat *a,
                                    const BqBigRat *b, const BqBigRat *c, int *sgn_out) {
  uint64_t buf[4096];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 4096ULL, 1024ULL)) {
    BqX64QuadPt2Rat xpt;
    BqX64LineRat xl;
    BqX64BigRat scr[8];
    uint64_t hd = 0ULL;
    if (bq_x64_br_from_big(&pool, &p->x0, &xpt.x0) &&
        bq_x64_br_from_big(&pool, &p->x1, &xpt.x1) &&
        bq_x64_br_from_big(&pool, &p->y0, &xpt.y0) &&
        bq_x64_br_from_big(&pool, &p->y1, &xpt.y1) &&
        bq_x64_bi_from_u64(&pool, p->d, &hd) &&
        bq_x64_br_from_big(&pool, a, &xl.a) &&
        bq_x64_br_from_big(&pool, b, &xl.b) &&
        bq_x64_br_from_big(&pool, c, &xl.c)) {
      xpt.rad.num = hd;
      xpt.rad.den = BQ_X64_BI_ONE;
      int64_t sgn = 0;
      bq_x64_record(BQ_X64_FN_EVAL_LINE_SGN);
      atomic_fetch_add_explicit(&g_bq_x64_eval_line_sgn, 1ULL, memory_order_relaxed);
      if (leanqbe_bq_eval_line_sgn_quad_rat(&pool, &sgn, &xpt, &xl, scr) == BQ_X64_BREP_OK) {
        *sgn_out = (int)sgn;
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}
#endif /* BQ_LINK_VERIFIED_X64 */

#elif defined(BQ_X64_SECTION_POLY)

#ifdef BQ_LINK_VERIFIED_X64
static int bq_x64_try_poly_eval_sgn(const BqBigPoly *p, const BqBigRat *x, int *sgn_out) {
  if (p->len > 32U) return 0;
  uint64_t buf[4096];
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 4096ULL, 1024ULL)) {
    BqX64BigRat coeffs[32], xx, out, scr[2];
    int ok_c = bq_x64_br_from_big(&pool, x, &xx);
    for (size_t i = 0U; i < p->len && ok_c; i++) {
      uint64_t hc = 0ULL;
      ok_c = bq_x64_bi_from_big(&pool, &p->c[i], &hc);
      coeffs[i].num = hc;
      coeffs[i].den = BQ_X64_BI_ONE;
    }
    if (ok_c) {
      bq_x64_record(BQ_X64_FN_POLY_EVAL);
      atomic_fetch_add_explicit(&g_bq_x64_poly_eval, 1ULL, memory_order_relaxed);
      if (leanqbe_bq_poly_eval_rat(&pool, &out, coeffs, (uint64_t)p->len, &xx, scr) ==
          BQ_X64_BREP_OK) {
        if (out.num == BQ_X64_BI_ZERO) { *sgn_out = 0; return 1; }
        bq_x64_record(BQ_X64_FN_BI_IS_NEG);
        *sgn_out = (leanqbe_bi_is_neg(&pool, out.num) != 0ULL) ? -1 : 1;
        return 1;
      }
    }
  }
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}
#endif /* BQ_LINK_VERIFIED_X64 */

#elif defined(BQ_X64_SECTION_STURM)

#ifdef BQ_LINK_VERIFIED_X64
/* Returns: 0 = fallback, 1 = rem zero (break), 2 = produced rem in rem_out (success). */
static int bq_x64_try_sturm_neg_rem(const BqBigPoly *pa, const BqBigPoly *pb, BqBigPoly *rem_out) {
  if (pa->len > 32U || pb->len > 32U || pb->len == 0U) return 0;
  uint64_t *buf = (uint64_t *)malloc(8192U * sizeof(uint64_t));
  if (!buf) {
    atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
    return 0;
  }
  BqX64BiPool pool;
  int ret = 0;
  if (bq_x64_pool_init(&pool, buf, 8192ULL, 2048ULL)) {
    BqX64BigRat r_buf[32], b_buf[32], scr[4];
    int ok_c = 1;
    for (size_t i = 0U; i < pa->len && ok_c; i++) {
      uint64_t hc = 0ULL;
      ok_c = bq_x64_bi_from_big(&pool, &pa->c[i], &hc);
      r_buf[i].num = hc;
      r_buf[i].den = BQ_X64_BI_ONE;
    }
    for (size_t i = 0U; i < pb->len && ok_c; i++) {
      uint64_t hc = 0ULL;
      ok_c = bq_x64_bi_from_big(&pool, &pb->c[i], &hc);
      b_buf[i].num = hc;
      b_buf[i].den = BQ_X64_BI_ONE;
    }
    if (ok_c) {
      uint64_t r_len = (uint64_t)pa->len;
      bq_x64_record(BQ_X64_FN_POLY_NEG_REM);
      atomic_fetch_add_explicit(&g_bq_x64_poly_neg_rem, 1ULL, memory_order_relaxed);
      if (leanqbe_bq_poly_neg_rem_rat(&pool, r_buf, &r_len,
                                      b_buf, (uint64_t)pb->len, scr) == BQ_X64_BREP_OK) {
        if (r_len == 0ULL) {
          free(buf);
          return 1;
        }
        BqBigRat rr[32];
        for (uint64_t i = 0ULL; i < r_len; i++) br_init(&rr[i]);
        int ok_u = 1;
        BqBigInt lcm, g, qtmp;
        bi_init(&lcm); bi_init(&g); bi_init(&qtmp);
        bi_set_u64(&lcm, 1ULL);
        for (uint64_t i = 0ULL; i < r_len && ok_u; i++) {
          ok_u = bq_x64_br_to_big(&pool, &r_buf[i], &rr[i]) &&
                 bi_gcd(&g, &lcm, &rr[i].den) &&
                 bi_divmod(&rr[i].den, &g, &qtmp, NULL) &&
                 bi_mul(&lcm, &lcm, &qtmp);
        }
        if (ok_u && poly_alloc(rem_out, (size_t)r_len)) {
          for (uint64_t i = 0ULL; i < r_len && ok_u; i++) {
            ok_u = bi_divmod(&lcm, &rr[i].den, &qtmp, NULL) &&
                   bi_mul(&rem_out->c[i], &rr[i].num, &qtmp);
          }
        } else {
          ok_u = 0;
        }
        bi_clear(&lcm); bi_clear(&g); bi_clear(&qtmp);
        for (uint64_t i = 0ULL; i < r_len; i++) br_clear(&rr[i]);
        if (ok_u) {
          ret = 2;
        } else {
          poly_clear(rem_out);
        }
      }
    }
  }
  free(buf);
  if (ret != 0) return ret;
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}

static int bq_x64_try_sturm_variations(const BqSturmChain *sc, const BqBigRat *x, int *var_res) {
  if (sc->len == 0U || sc->len > 16U) return 0;
  size_t stride = 0U;
  for (size_t k = 0U; k < sc->len; k++) {
    if (sc->polys[k].len > stride) stride = sc->polys[k].len;
  }
  if (stride == 0U || stride > 16U) return 0;
  uint64_t *buf = (uint64_t *)malloc(8192U * sizeof(uint64_t));
  if (!buf) {
    atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
    return 0;
  }
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 8192ULL, 2048ULL)) {
    BqX64BigRat rows[256], xx, scr[4];
    uint64_t lens[16];
    int ok_c = bq_x64_br_from_big(&pool, x, &xx);
    for (size_t k = 0U; k < sc->len && ok_c; k++) {
      lens[k] = (uint64_t)sc->polys[k].len;
      for (size_t j = 0U; j < sc->polys[k].len && ok_c; j++) {
        uint64_t hc = 0ULL;
        ok_c = bq_x64_bi_from_big(&pool, &sc->polys[k].c[j], &hc);
        rows[k * stride + j].num = hc;
        rows[k * stride + j].den = BQ_X64_BI_ONE;
      }
    }
    if (ok_c) {
      BqX64SturmChainView view = { rows, lens, (uint64_t)sc->len, (uint64_t)stride };
      uint64_t var_out = 0ULL;
      bq_x64_record(BQ_X64_FN_STURM_VAR);
      atomic_fetch_add_explicit(&g_bq_x64_sturm_var, 1ULL, memory_order_relaxed);
      if (leanqbe_bq_sturm_variations_rat(&pool, &var_out, &view, &xx, scr) == BQ_X64_BREP_OK) {
        free(buf);
        *var_res = (int)var_out;
        return 1;
      }
    }
  }
  free(buf);
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}

static int bq_x64_try_refine_root_once(BqBigRoot *r, const BqBigPoly *f, int *ok_out) {
  if (f->len == 0U || f->len > 32U) return 0;
  uint64_t *buf = (uint64_t *)malloc(8192U * sizeof(uint64_t));
  if (!buf) {
    atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
    return 0;
  }
  BqX64BiPool pool;
  if (bq_x64_pool_init(&pool, buf, 8192ULL, 2048ULL)) {
    BqX64BigRat lo, hi, coeffs[32], scr[6];
    int ok_c = bq_x64_br_from_big(&pool, &r->lo, &lo) &&
               bq_x64_br_from_big(&pool, &r->hi, &hi);
    for (size_t i = 0U; i < f->len && ok_c; i++) {
      uint64_t hc = 0ULL;
      ok_c = bq_x64_bi_from_big(&pool, &f->c[i], &hc);
      coeffs[i].num = hc;
      coeffs[i].den = BQ_X64_BI_ONE;
    }
    if (ok_c) {
      bq_x64_record(BQ_X64_FN_ISO_BISECT);
      atomic_fetch_add_explicit(&g_bq_x64_bisect_step, 1ULL, memory_order_relaxed);
      uint64_t rc = leanqbe_bq_iso_bisect_step_rat(&pool, &lo, &hi,
                                                   coeffs, (uint64_t)f->len, scr);
      if (rc == BQ_X64_ISO_EXACT_ROOT) {
        r->is_rational = 1;
        *ok_out = bq_x64_br_to_big(&pool, &lo, &r->lo) &&
                  bq_x64_br_to_big(&pool, &hi, &r->hi);
        free(buf);
        return 1;
      }
      if (rc == BQ_X64_BREP_OK) {
        *ok_out = bq_x64_br_to_big(&pool, &lo, &r->lo) &&
                  bq_x64_br_to_big(&pool, &hi, &r->hi);
        free(buf);
        return 1;
      }
    }
  }
  free(buf);
  atomic_fetch_add_explicit(&g_bq_x64_fallback, 1ULL, memory_order_relaxed);
  return 0;
}
#endif /* BQ_LINK_VERIFIED_X64 */

#endif /* BQ_X64_SECTION_* */
