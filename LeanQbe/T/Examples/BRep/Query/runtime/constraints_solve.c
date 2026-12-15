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
 */

#include "constraints_solve.h"

#ifdef BREP_QUERY_USE_FLINT_VR
#include "flint_valid_range.h"
#endif

#include <inttypes.h>
#include <limits.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef __int128 bq_i128;
__extension__ typedef unsigned __int128 bq_u128;

/* ============================================================================
 * 0. Verified x86-64 Machine-Code Live-Wiring (NativeConstraintsSolve)
 * ============================================================================ */

#define BQ_X64_SECTION_DEFS
#include "constraints_solve_verified_x64.inc"
#undef BQ_X64_SECTION_DEFS

/* ============================================================================
 * 1. Low-Level 64-Bit & IEEE-754 Helpers (Zero UB, Zero libm Dependency)
 * ============================================================================ */

static inline uint64_t bq_abs_i64(int64_t x) {
  return (x < 0) ? (uint64_t)(-(x + 1)) + 1ULL : (uint64_t)x;
}

static inline uint64_t bq_gcd_u64(uint64_t a, uint64_t b) {
  while (b != 0ULL) { uint64_t t = a % b; a = b; b = t; }
  return a;
}

static uint64_t bq_isqrt_u64(uint64_t n) {
  uint64_t res = 0ULL, bit = 1ULL << 62;
  while (bit > n) bit >>= 2;
  while (bit != 0ULL) {
    if (n >= res + bit) { n -= res + bit; res = (res >> 1) + bit; }
    else { res >>= 1; }
    bit >>= 2;
  }
  return res;
}

static double bq_sqrt_f64(double x) {
  if (x <= 0.0) return 0.0;
  int exp2 = 0;
  double m = x;
  while (m >= 2.0) { m *= 0.25; exp2++; }
  while (m < 0.5)  { m *= 4.0;  exp2--; }
  double g = 0.5 * (m + 1.0);
  for (int i = 0; i < 8; i++) g = 0.5 * (g + m / g);
  while (exp2 > 0) { g *= 2.0; exp2--; }
  while (exp2 < 0) { g *= 0.5; exp2++; }
  return g;
}

/* ============================================================================
 * 2. Arbitrary-Precision Integer (BqBigInt) & Rational (BqBigRat)
 *    512-bit inline buffer (zero malloc on typical paths, trivially relocatable)
 *    with seamless heap growth for 10^-8 mm rationals & Sturm chains.
 * ============================================================================ */

#define BQ_BI_INLINE 16U

typedef struct {
  int sign; /* -1, 0, +1 */
  size_t len, cap;
  uint32_t *heap_limbs; /* NULL => inline_buf */
  uint32_t inline_buf[BQ_BI_INLINE];
} BqBigInt;

static inline uint32_t *bi_data(BqBigInt *a) {
  return a->heap_limbs ? a->heap_limbs : a->inline_buf;
}
static inline const uint32_t *bi_cdata(const BqBigInt *a) {
  return a->heap_limbs ? a->heap_limbs : a->inline_buf;
}

static void bi_init(BqBigInt *a) {
  a->sign = 0; a->len = 0; a->cap = BQ_BI_INLINE; a->heap_limbs = NULL;
}
static void bi_clear(BqBigInt *a) {
  free(a->heap_limbs);
  a->heap_limbs = NULL; a->cap = BQ_BI_INLINE; a->len = 0; a->sign = 0;
}

static int bi_reserve(BqBigInt *a, size_t need) {
  if (need <= a->cap) return 1;
  size_t ncap = a->cap;
  while (ncap < need) {
    if (ncap > SIZE_MAX / 2U) return 0;
    ncap *= 2U;
  }
  uint32_t *p = NULL;
  if (!a->heap_limbs) {
    p = (uint32_t *)malloc(ncap * sizeof(uint32_t));
    if (!p) return 0;
    if (a->len > 0U) memcpy(p, a->inline_buf, a->len * sizeof(uint32_t));
  } else {
    p = (uint32_t *)realloc(a->heap_limbs, ncap * sizeof(uint32_t));
    if (!p) return 0;
  }
  a->heap_limbs = p;
  a->cap = ncap;
  return 1;
}

static void bi_trim(BqBigInt *a) {
  uint32_t *d = bi_data(a);
  while (a->len > 0U && d[a->len - 1U] == 0U) a->len--;
  if (a->len == 0U) a->sign = 0;
}
static void bi_set_zero(BqBigInt *a) { a->len = 0U; a->sign = 0; }

static void bi_set_u64(BqBigInt *a, uint64_t v) {
  if (v == 0ULL) { bi_set_zero(a); return; }
  uint32_t *d = bi_data(a);
  a->sign = 1;
  d[0] = (uint32_t)(v & 0xFFFFFFFFULL);
  uint32_t hi = (uint32_t)(v >> 32);
  if (hi != 0U) { d[1] = hi; a->len = 2U; } else { a->len = 1U; }
}

static void bi_set_i64(BqBigInt *a, int64_t v) {
  if (v == 0) { bi_set_zero(a); return; }
  bi_set_u64(a, bq_abs_i64(v));
  a->sign = (v < 0) ? -1 : 1;
}

static int bi_copy(BqBigInt *dst, const BqBigInt *src) {
  if (dst == src) return 1;
  if (!bi_reserve(dst, src->len)) return 0;
  dst->sign = src->sign;
  dst->len = src->len;
  if (src->len > 0U) memcpy(bi_data(dst), bi_cdata(src), src->len * sizeof(uint32_t));
  return 1;
}

static void bi_neg(BqBigInt *a) { if (a->sign != 0) a->sign = -a->sign; }
static int bi_is_zero(const BqBigInt *a) { return a->sign == 0; }
static int bi_is_one(const BqBigInt *a) {
  return a->sign == 1 && a->len == 1U && bi_cdata(a)[0] == 1U;
}

static int bi_cmp_abs(const BqBigInt *a, const BqBigInt *b) {
  if (a->len != b->len) return (a->len > b->len) ? 1 : -1;
  const uint32_t *ad = bi_cdata(a), *bd = bi_cdata(b);
  for (size_t i = a->len; i > 0U; i--) {
    if (ad[i - 1U] != bd[i - 1U]) return (ad[i - 1U] > bd[i - 1U]) ? 1 : -1;
  }
  return 0;
}

static int bi_cmp(const BqBigInt *a, const BqBigInt *b) {
  if (a->sign != b->sign) return (a->sign > b->sign) ? 1 : -1;
  if (a->sign == 0) return 0;
  int c = bi_cmp_abs(a, b);
  return (a->sign > 0) ? c : -c;
}

static size_t bi_bitlen(const BqBigInt *a) {
  if (a->len == 0U) return 0U;
  uint32_t top = bi_cdata(a)[a->len - 1U];
  size_t bits = (a->len - 1U) * 32U;
  while (top != 0U) { bits++; top >>= 1; }
  return bits;
}

static size_t bi_ctz(const BqBigInt *a) {
  if (a->len == 0U) return 0U;
  const uint32_t *ad = bi_cdata(a);
  size_t i = 0U;
  while (i < a->len && ad[i] == 0U) i++;
  uint32_t w = ad[i];
  size_t tz = i * 32U;
  while ((w & 1U) == 0U) { tz++; w >>= 1; }
  return tz;
}

static int bi_get_bit(const BqBigInt *a, size_t bit) {
  size_t limb = bit / 32U;
  return (limb < a->len) ? (int)((bi_cdata(a)[limb] >> (bit & 31U)) & 1U) : 0;
}

static int bi_set_bit(BqBigInt *a, size_t bit) {
  size_t limb = bit / 32U;
  if (limb >= a->len) {
    if (!bi_reserve(a, limb + 1U)) return 0;
    memset(bi_data(a) + a->len, 0, (limb + 1U - a->len) * sizeof(uint32_t));
    a->len = limb + 1U;
  }
  bi_data(a)[limb] |= (1U << (bit & 31U));
  if (a->sign == 0) a->sign = 1;
  return 1;
}

static int bi_shl(BqBigInt *a, size_t shift) {
  if (a->sign == 0 || shift == 0U) return 1;
  size_t ws = shift / 32U;
  unsigned bs = (unsigned)(shift & 31U);
  size_t nlen = a->len + ws + (bs ? 1U : 0U);
  if (!bi_reserve(a, nlen)) return 0;
  uint32_t *ad = bi_data(a);
  if (bs == 0U) {
    memmove(ad + ws, ad, a->len * sizeof(uint32_t));
    memset(ad, 0, ws * sizeof(uint32_t));
    a->len += ws;
  } else {
    for (size_t i = a->len; i > 0U; i--) {
      uint32_t w = ad[i - 1U], hi = w >> (32U - bs);
      if (i == a->len) ad[i + ws] = hi; else ad[i + ws] |= hi;
      ad[i - 1U + ws] = (w << bs);
    }
    if (ws > 0U) memset(ad, 0, ws * sizeof(uint32_t));
    a->len = nlen;
  }
  bi_trim(a);
  return 1;
}

static void bi_shr(BqBigInt *a, size_t shift) {
  if (a->sign == 0 || shift == 0U) return;
  size_t ws = shift / 32U;
  unsigned bs = (unsigned)(shift & 31U);
  if (ws >= a->len) { bi_set_zero(a); return; }
  uint32_t *ad = bi_data(a);
  size_t nlen = a->len - ws;
  if (bs == 0U) {
    memmove(ad, ad + ws, nlen * sizeof(uint32_t));
  } else {
    for (size_t i = 0U; i < nlen; i++) {
      uint32_t lo = ad[i + ws] >> bs;
      uint32_t hi = (i + ws + 1U < a->len) ? (ad[i + ws + 1U] << (32U - bs)) : 0U;
      ad[i] = lo | hi;
    }
  }
  a->len = nlen;
  bi_trim(a);
}

static int bi_add_abs(BqBigInt *dst, const BqBigInt *a, const BqBigInt *b) {
  size_t n = (a->len > b->len) ? a->len : b->len;
  if (!bi_reserve(dst, n + 1U)) return 0;
  const uint32_t *ad = bi_cdata(a), *bd = bi_cdata(b);
  uint32_t *dd = bi_data(dst);
  uint64_t carry = 0ULL;
  for (size_t i = 0U; i < n; i++) {
    uint64_t av = (i < a->len) ? (uint64_t)ad[i] : 0ULL;
    uint64_t bv = (i < b->len) ? (uint64_t)bd[i] : 0ULL;
    uint64_t sum = av + bv + carry;
    dd[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
    carry = sum >> 32;
  }
  if (carry != 0ULL) { dd[n] = (uint32_t)carry; dst->len = n + 1U; }
  else { dst->len = n; }
  dst->sign = (dst->len > 0U) ? 1 : 0;
  return 1;
}

static int bi_sub_abs(BqBigInt *dst, const BqBigInt *a, const BqBigInt *b) {
  if (!bi_reserve(dst, a->len)) return 0;
  const uint32_t *ad = bi_cdata(a), *bd = bi_cdata(b);
  uint32_t *dd = bi_data(dst);
  int64_t borrow = 0;
  for (size_t i = 0U; i < a->len; i++) {
    int64_t diff = (int64_t)ad[i] - ((i < b->len) ? (int64_t)bd[i] : 0) - borrow;
    if (diff < 0) { diff += (int64_t)1LL << 32; borrow = 1; } else { borrow = 0; }
    dd[i] = (uint32_t)diff;
  }
  dst->len = a->len;
  dst->sign = 1;
  bi_trim(dst);
  return 1;
}

static int bi_add_sub(BqBigInt *dst, const BqBigInt *a, const BqBigInt *b, int sub) {
  int bs = sub ? -b->sign : b->sign;
  if (a->sign == 0) {
    if (!bi_copy(dst, b)) return 0;
    if (sub) bi_neg(dst);
    return 1;
  }
  if (bs == 0) return bi_copy(dst, a);
  if (a->sign == bs) {
    int s = a->sign;
    if (!bi_add_abs(dst, a, b)) return 0;
    dst->sign = (dst->len > 0U) ? s : 0;
    return 1;
  }
  int c = bi_cmp_abs(a, b);
  if (c == 0) { bi_set_zero(dst); return 1; }
  if (c > 0) {
    int s = a->sign;
    if (!bi_sub_abs(dst, a, b)) return 0;
    dst->sign = s;
  } else {
    int s = bs;
    if (!bi_sub_abs(dst, b, a)) return 0;
    dst->sign = s;
  }
  return 1;
}

static int bi_add(BqBigInt *dst, const BqBigInt *a, const BqBigInt *b) {
  return bi_add_sub(dst, a, b, 0);
}
static int bi_sub(BqBigInt *dst, const BqBigInt *a, const BqBigInt *b) {
  return bi_add_sub(dst, a, b, 1);
}

static int bi_mul(BqBigInt *dst, const BqBigInt *a, const BqBigInt *b) {
  if (a->sign == 0 || b->sign == 0) { bi_set_zero(dst); return 1; }
  BqBigInt tmp;
  bi_init(&tmp);
  size_t n = a->len + b->len;
  if (!bi_reserve(&tmp, n)) { bi_clear(&tmp); return 0; }
  const uint32_t *ad = bi_cdata(a), *bd = bi_cdata(b);
  uint32_t *td = bi_data(&tmp);
  memset(td, 0, n * sizeof(uint32_t));
  for (size_t i = 0U; i < a->len; i++) {
    uint64_t av = (uint64_t)ad[i], carry = 0ULL;
    for (size_t j = 0U; j < b->len; j++) {
      uint64_t prod = av * (uint64_t)bd[j] + (uint64_t)td[i + j] + carry;
      td[i + j] = (uint32_t)(prod & 0xFFFFFFFFULL);
      carry = prod >> 32;
    }
    td[i + b->len] = (uint32_t)carry;
  }
  tmp.len = n;
  tmp.sign = a->sign * b->sign;
  bi_trim(&tmp);
  int ok = bi_copy(dst, &tmp);
  bi_clear(&tmp);
  return ok;
}

static int bi_mul_u64(BqBigInt *dst, const BqBigInt *a, uint64_t v) {
  BqBigInt bv;
  bi_init(&bv);
  bi_set_u64(&bv, v);
  int ok = bi_mul(dst, a, &bv);
  bi_clear(&bv);
  return ok;
}

static int bi_divmod_abs(const BqBigInt *a, const BqBigInt *b,
                         BqBigInt *q_out, BqBigInt *r_out) {
  if (b->sign == 0) return 0;
  if (a->sign == 0 || bi_cmp_abs(a, b) < 0) {
    if (r_out && !bi_copy(r_out, a)) return 0;
    if (r_out && r_out->sign < 0) r_out->sign = 1;
    if (q_out) bi_set_zero(q_out);
    return 1;
  }
  if (b->len == 1U) {
    uint64_t d = (uint64_t)bi_cdata(b)[0], rem = 0ULL;
    BqBigInt q;
    bi_init(&q);
    if (!bi_reserve(&q, a->len)) { bi_clear(&q); return 0; }
    const uint32_t *ad = bi_cdata(a);
    uint32_t *qd = bi_data(&q);
    for (size_t i = a->len; i > 0U; i--) {
      uint64_t cur = (rem << 32) | (uint64_t)ad[i - 1U];
      qd[i - 1U] = (uint32_t)(cur / d);
      rem = cur % d;
    }
    q.len = a->len; q.sign = 1;
    bi_trim(&q);
    int ok = q_out ? bi_copy(q_out, &q) : 1;
    if (ok && r_out) bi_set_u64(r_out, rem);
    bi_clear(&q);
    return ok;
  }
  BqBigInt q, r;
  bi_init(&q); bi_init(&r);
  int ok = 1;
  for (size_t bit = bi_bitlen(a); bit > 0U; bit--) {
    if (!bi_shl(&r, 1U)) { ok = 0; break; }
    if (bi_get_bit(a, bit - 1U) && !bi_set_bit(&r, 0U)) { ok = 0; break; }
    if (bi_cmp_abs(&r, b) >= 0) {
      if (!bi_sub_abs(&r, &r, b)) { ok = 0; break; }
      if (q_out && !bi_set_bit(&q, bit - 1U)) { ok = 0; break; }
    }
  }
  if (ok && q_out) ok = bi_copy(q_out, &q);
  if (ok && r_out) ok = bi_copy(r_out, &r);
  bi_clear(&q); bi_clear(&r);
  return ok;
}

static int bi_divmod(const BqBigInt *a, const BqBigInt *b,
                     BqBigInt *q_out, BqBigInt *r_out) {
  int sa = a->sign, sb = b->sign;
  if (sb == 0 || !bi_divmod_abs(a, b, q_out, r_out)) return 0;
  if (q_out && q_out->sign != 0) q_out->sign = sa * sb;
  if (r_out && r_out->sign != 0) r_out->sign = sa;
  return 1;
}

static int bi_gcd(BqBigInt *dst, const BqBigInt *a_in, const BqBigInt *b_in) {
  if (a_in->sign == 0) {
    if (!bi_copy(dst, b_in)) return 0;
    if (dst->sign < 0) dst->sign = 1;
    return 1;
  }
  if (b_in->sign == 0) {
    if (!bi_copy(dst, a_in)) return 0;
    if (dst->sign < 0) dst->sign = 1;
    return 1;
  }
  BqBigInt u, v, tmp;
  bi_init(&u); bi_init(&v); bi_init(&tmp);
  int ok = bi_copy(&u, a_in) && bi_copy(&v, b_in);
  if (!ok) goto cleanup;
  u.sign = 1; v.sign = 1;
  size_t tu = bi_ctz(&u), tv = bi_ctz(&v);
  size_t k = (tu < tv) ? tu : tv;
  bi_shr(&u, tu); bi_shr(&v, tv);
  while (!bi_is_zero(&v)) {
    bi_shr(&v, bi_ctz(&v));
    if (bi_cmp_abs(&u, &v) > 0) {
      ok = bi_copy(&tmp, &u) && bi_copy(&u, &v) && bi_copy(&v, &tmp);
      if (!ok) goto cleanup;
    }
    if (!bi_sub_abs(&v, &v, &u)) { ok = 0; goto cleanup; }
  }
  ok = bi_shl(&u, k) && bi_copy(dst, &u);
cleanup:
  bi_clear(&u); bi_clear(&v); bi_clear(&tmp);
  return ok;
}

static int bi_isqrt(BqBigInt *dst, const BqBigInt *n) {
  if (n->sign <= 0) { bi_set_zero(dst); return (n->sign == 0); }
  size_t bits = bi_bitlen(n);
  if (bits <= 64U) {
    const uint32_t *nd = bi_cdata(n);
    uint64_t v = (uint64_t)nd[0] | (n->len > 1U ? ((uint64_t)nd[1] << 32) : 0ULL);
    bi_set_u64(dst, bq_isqrt_u64(v));
    return 1;
  }
  BqBigInt x, x1, q;
  bi_init(&x); bi_init(&x1); bi_init(&q);
  int ok = bi_set_bit(&x, (bits + 1U) / 2U);
  while (ok) {
    if (!bi_divmod_abs(n, &x, &q, NULL) || !bi_add_abs(&x1, &x, &q)) { ok = 0; break; }
    bi_shr(&x1, 1U);
    if (bi_cmp_abs(&x1, &x) >= 0) break;
    ok = bi_copy(&x, &x1);
  }
  if (ok) ok = bi_copy(dst, &x);
  bi_clear(&x); bi_clear(&x1); bi_clear(&q);
  return ok;
}

static int bi_fits_u64(const BqBigInt *a) { return a->sign >= 0 && a->len <= 2U; }
static uint64_t bi_to_u64(const BqBigInt *a) {
  const uint32_t *ad = bi_cdata(a);
  uint64_t v = (a->len >= 1U) ? (uint64_t)ad[0] : 0ULL;
  if (a->len >= 2U) v |= ((uint64_t)ad[1] << 32);
  return v;
}
static int bi_fits_i64(const BqBigInt *a) {
  if (a->sign == 0) return 1;
  if (a->len > 2U) return 0;
  uint64_t mag = bi_to_u64(a);
  return (a->sign > 0) ? (mag <= (uint64_t)INT64_MAX) : (mag <= (uint64_t)INT64_MAX + 1ULL);
}
static int64_t bi_to_i64(const BqBigInt *a) {
  if (a->sign == 0) return 0;
  uint64_t mag = bi_to_u64(a);
  if (a->sign > 0) return (int64_t)mag;
  return (mag == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)mag;
}
static double bi_to_double(const BqBigInt *a) {
  if (a->sign == 0) return 0.0;
  const uint32_t *ad = bi_cdata(a);
  double val = 0.0;
  for (size_t i = a->len; i > 0U; i--) val = val * 4294967296.0 + (double)ad[i - 1U];
  return (a->sign < 0) ? -val : val;
}

static int bi_squarefree(const BqBigInt *n_in, BqBigInt *d_out, BqBigInt *sq_out) {
  if (n_in->sign <= 0) { bi_set_zero(d_out); bi_set_zero(sq_out); return (n_in->sign == 0); }
  if (bi_fits_u64(n_in)) {
    uint64_t sq = 1ULL, d = bq_squarefree_u64(bi_to_u64(n_in), &sq);
    bi_set_u64(d_out, d); bi_set_u64(sq_out, sq);
    return 1;
  }
  BqBigInt m, d_acc, sq_acc, rt, rt2, p_bi, q, rem;
  bi_init(&m); bi_init(&d_acc); bi_init(&sq_acc); bi_init(&rt);
  bi_init(&rt2); bi_init(&p_bi); bi_init(&q); bi_init(&rem);
  int ok = bi_copy(&m, n_in);
  bi_set_u64(&d_acc, 1ULL); bi_set_u64(&sq_acc, 1ULL);
  if (!ok) goto cleanup;

  ok = bi_isqrt(&rt, &m) && bi_mul(&rt2, &rt, &rt);
  if (!ok) goto cleanup;
  if (bi_cmp_abs(&rt2, &m) == 0) {
    ok = bi_copy(sq_out, &rt); bi_set_u64(d_out, 1ULL);
    goto cleanup;
  }

  size_t tz = bi_ctz(&m);
  if (tz > 0U) {
    bi_shr(&m, (tz / 2U) * 2U);
    ok = bi_shl(&sq_acc, tz / 2U);
    if (ok && (tz & 1U)) { bi_shr(&m, 1U); ok = bi_mul_u64(&d_acc, &d_acc, 2ULL); }
  }

  for (uint64_t p = 3ULL; p <= 65537ULL && ok && !bi_fits_u64(&m); p += (p == 3ULL ? 2ULL : 2ULL)) {
    if (p > 5ULL && (p % 3ULL == 0ULL || p % 5ULL == 0ULL)) continue;
    bi_set_u64(&p_bi, p);
    ok = bi_divmod_abs(&m, &p_bi, &q, &rem);
    if (ok && bi_is_zero(&rem)) {
      ok = bi_copy(&m, &q);
      int odd = 1;
      while (ok) {
        ok = bi_divmod_abs(&m, &p_bi, &q, &rem);
        if (!ok || !bi_is_zero(&rem)) break;
        ok = bi_copy(&m, &q);
        if (odd) { ok = ok && bi_mul_u64(&sq_acc, &sq_acc, p); odd = 0; } else { odd = 1; }
      }
      if (ok && odd) ok = bi_mul_u64(&d_acc, &d_acc, p);
    }
  }

  if (ok) {
    if (bi_fits_u64(&m)) {
      uint64_t rem_sq = 1ULL, rem_d = bq_squarefree_u64(bi_to_u64(&m), &rem_sq);
      ok = bi_mul_u64(&d_acc, &d_acc, rem_d) && bi_mul_u64(&sq_acc, &sq_acc, rem_sq);
    } else {
      ok = bi_isqrt(&rt, &m) && bi_mul(&rt2, &rt, &rt);
      if (ok && bi_cmp_abs(&rt2, &m) == 0) ok = bi_mul(&sq_acc, &sq_acc, &rt);
      else if (ok) ok = bi_mul(&d_acc, &d_acc, &m);
    }
  }
  if (ok) ok = bi_copy(d_out, &d_acc) && bi_copy(sq_out, &sq_acc);

cleanup:
  bi_clear(&m); bi_clear(&d_acc); bi_clear(&sq_acc); bi_clear(&rt);
  bi_clear(&rt2); bi_clear(&p_bi); bi_clear(&q); bi_clear(&rem);
  return ok;
}

/* ---- Exact Arbitrary-Precision Rational BqBigRat ---- */

typedef struct { BqBigInt num, den; } BqBigRat;

static void br_init(BqBigRat *r) { bi_init(&r->num); bi_init(&r->den); bi_set_u64(&r->den, 1ULL); }
static void br_clear(BqBigRat *r) { bi_clear(&r->num); bi_clear(&r->den); }

static int br_normalize(BqBigRat *r) {
  if (r->den.sign == 0) return 0;
  if (r->num.sign == 0) { bi_set_u64(&r->den, 1ULL); return 1; }
  if (r->den.sign < 0) { bi_neg(&r->num); bi_neg(&r->den); }
  if (bi_is_one(&r->den)) return 1;
  BqBigInt g;
  bi_init(&g);
  int ok = bi_gcd(&g, &r->num, &r->den);
  if (ok && !bi_is_one(&g)) {
    ok = bi_divmod(&r->num, &g, &r->num, NULL) && bi_divmod(&r->den, &g, &r->den, NULL);
  }
  bi_clear(&g);
  return ok;
}

static void br_set_i64(BqBigRat *r, int64_t v) { bi_set_i64(&r->num, v); bi_set_u64(&r->den, 1ULL); }
static int br_set_rat(BqBigRat *r, BqRat v) {
  if (v.den == 0) return 0;
  bi_set_i64(&r->num, v.num); bi_set_i64(&r->den, v.den);
  return br_normalize(r);
}
static int br_copy(BqBigRat *dst, const BqBigRat *src) {
  return bi_copy(&dst->num, &src->num) && bi_copy(&dst->den, &src->den);
}
static void br_neg(BqBigRat *r) { bi_neg(&r->num); }
static int br_is_zero(const BqBigRat *r) { return r->num.sign == 0; }

static int br_add_sub(BqBigRat *dst, const BqBigRat *a, const BqBigRat *b, int sub) {
  BqBigInt t1, t2, num, den;
  bi_init(&t1); bi_init(&t2); bi_init(&num); bi_init(&den);
  int ok = bi_mul(&t1, &a->num, &b->den) && bi_mul(&t2, &b->num, &a->den) &&
           bi_add_sub(&num, &t1, &t2, sub) && bi_mul(&den, &a->den, &b->den) &&
           bi_copy(&dst->num, &num) && bi_copy(&dst->den, &den) && br_normalize(dst);
  bi_clear(&t1); bi_clear(&t2); bi_clear(&num); bi_clear(&den);
  return ok;
}
static int br_add(BqBigRat *d, const BqBigRat *a, const BqBigRat *b) { return br_add_sub(d, a, b, 0); }
static int br_sub(BqBigRat *d, const BqBigRat *a, const BqBigRat *b) { return br_add_sub(d, a, b, 1); }

static int br_mul(BqBigRat *dst, const BqBigRat *a, const BqBigRat *b) {
  BqBigInt num, den;
  bi_init(&num); bi_init(&den);
  int ok = bi_mul(&num, &a->num, &b->num) && bi_mul(&den, &a->den, &b->den) &&
           bi_copy(&dst->num, &num) && bi_copy(&dst->den, &den) && br_normalize(dst);
  bi_clear(&num); bi_clear(&den);
  return ok;
}

static int br_div(BqBigRat *dst, const BqBigRat *a, const BqBigRat *b) {
  if (b->num.sign == 0) return 0;
  BqBigInt num, den;
  bi_init(&num); bi_init(&den);
  int ok = bi_mul(&num, &a->num, &b->den) && bi_mul(&den, &a->den, &b->num) &&
           bi_copy(&dst->num, &num) && bi_copy(&dst->den, &den) && br_normalize(dst);
  bi_clear(&num); bi_clear(&den);
  return ok;
}

static int br_cmp(const BqBigRat *a, const BqBigRat *b) {
  if (a->num.sign != b->num.sign) return (a->num.sign > b->num.sign) ? 1 : -1;
  if (a->num.sign == 0) return 0;
  BqBigInt lhs, rhs;
  bi_init(&lhs); bi_init(&rhs);
  int c = 0;
  if (bi_mul(&lhs, &a->num, &b->den) && bi_mul(&rhs, &b->num, &a->den)) c = bi_cmp(&lhs, &rhs);
  bi_clear(&lhs); bi_clear(&rhs);
  return c;
}

static int br_mid(BqBigRat *dst, const BqBigRat *a, const BqBigRat *b) {
  BqBigRat half;
  br_init(&half);
  bi_set_u64(&half.num, 1ULL); bi_set_u64(&half.den, 2ULL);
  int ok = br_add(dst, a, b) && br_mul(dst, dst, &half);
  br_clear(&half);
  return ok;
}

static int br_round(BqBigInt *dst, const BqBigRat *r, int is_ceil) {
  BqBigInt q, rem, one;
  bi_init(&q); bi_init(&rem); bi_init(&one);
  bi_set_u64(&one, 1ULL);
  int ok = bi_divmod(&r->num, &r->den, &q, &rem);
  if (ok && !is_ceil && rem.sign < 0) ok = bi_sub(&q, &q, &one);
  if (ok && is_ceil  && rem.sign > 0) ok = bi_add(&q, &q, &one);
  if (ok) ok = bi_copy(dst, &q);
  bi_clear(&q); bi_clear(&rem); bi_clear(&one);
  return ok;
}

static int br_to_bqrat(const BqBigRat *r, BqRat *out) {
  if (!bi_fits_i64(&r->num) || !bi_fits_i64(&r->den)) return 0;
  out->num = bi_to_i64(&r->num);
  out->den = bi_to_i64(&r->den);
  return out->den > 0;
}

static double br_to_double(const BqBigRat *r) {
  return bi_to_double(&r->num) / bi_to_double(&r->den);
}

/* ============================================================================
 * 3. Public Rational, Square-Free & Exact Quadratic Sign/Comparison Functions
 * ============================================================================ */

BqRat bq_rat_make(int64_t num, int64_t den) {
  BqRat out = {0, 0};
  if (den == 0) return out;
  if (num == 0) { out.den = 1; return out; }
  int neg = ((num < 0) != (den < 0));
  uint64_t un = bq_abs_i64(num), ud = bq_abs_i64(den);
  uint64_t g = bq_gcd_u64(un, ud);
  un /= g; ud /= g;
  if (ud > (uint64_t)INT64_MAX) return out;
  if (!neg) {
    if (un > (uint64_t)INT64_MAX) return out;
    out.num = (int64_t)un;
  } else {
    if (un > (uint64_t)INT64_MAX + 1ULL) return out;
    out.num = (un == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)un;
  }
  out.den = (int64_t)ud;
  return out;
}

BqRat bq_rat_from_i64(int64_t n) { BqRat r = {n, 1}; return r; }

int bq_rat_cmp(BqRat a, BqRat b) {
  a = bq_rat_make(a.num, a.den);
  b = bq_rat_make(b.num, b.den);
  bq_i128 lhs = (bq_i128)a.num * (bq_i128)b.den;
  bq_i128 rhs = (bq_i128)b.num * (bq_i128)a.den;
  return (lhs < rhs) ? -1 : ((lhs > rhs) ? 1 : 0);
}

int bq_rat_eq(BqRat a, BqRat b) { return bq_rat_cmp(a, b) == 0; }
double bq_rat_to_double(BqRat r) { return (r.den == 0) ? 0.0 : ((double)r.num / (double)r.den); }

uint64_t bq_squarefree_u64(uint64_t n, uint64_t *sq_out) {
  if (n <= 1ULL) { if (sq_out) *sq_out = n; return n; }
  uint64_t rt = bq_isqrt_u64(n);
  if (rt * rt == n) { if (sq_out) *sq_out = rt; return 1ULL; }

  uint64_t m = n, d_acc = 1ULL, sq_acc = 1ULL;
  while ((m & 3ULL) == 0ULL) { m >>= 2; sq_acc <<= 1; }
  if ((m & 1ULL) == 0ULL) { m >>= 1; d_acc <<= 1; }
  rt = bq_isqrt_u64(m);
  if (rt * rt == m) { sq_acc *= rt; m = 1ULL; }

  static const uint64_t kSmall[2] = {3ULL, 5ULL};
  for (int i = 0; i < 2; i++) {
    uint64_t p = kSmall[i], p2 = p * p;
    while (m % p2 == 0ULL) { m /= p2; sq_acc *= p; }
    if (m % p == 0ULL) { m /= p; d_acc *= p; }
  }
  /* Mod-6 wheel while p^3 <= m; remaining m has <= 2 prime factors */
  for (uint64_t p = 7ULL, step = 4ULL; (bq_u128)p * p * p <= (bq_u128)m; p += step, step = 6ULL - step) {
    if (m % p == 0ULL) {
      m /= p;
      int odd = 1;
      while (m % p == 0ULL) {
        m /= p;
        if (odd) { sq_acc *= p; odd = 0; } else { odd = 1; }
      }
      if (odd) d_acc *= p;
    }
  }
  if (m > 1ULL) {
    rt = bq_isqrt_u64(m);
    if (rt * rt == m) { sq_acc *= rt; m = 1ULL; }
  }
  if (sq_out) *sq_out = sq_acc;
  return d_acc * m;
}

#define BQ_X64_SECTION_BRIDGE
#include "constraints_solve_verified_x64.inc"
#undef BQ_X64_SECTION_BRIDGE

static int bq_big_quad_sgn(const BqBigRat *a, const BqBigRat *b, uint64_t d) {
#ifdef BQ_LINK_VERIFIED_X64
  { int sgn = 0; if (bq_x64_try_big_quad_sgn(a, b, d, &sgn)) return sgn; }
#endif
  int sa = a->num.sign;
  if (d == 0ULL) return sa;
  int sb = b->num.sign;
  if (sb == 0) return sa;
  if (sa == 0 || sa == sb) return sb;
  BqBigInt u, v, u2, v2, rhs;
  bi_init(&u); bi_init(&v); bi_init(&u2); bi_init(&v2); bi_init(&rhs);
  int res = 0;
  if (bi_mul(&u, &a->num, &b->den) && bi_mul(&v, &b->num, &a->den) &&
      bi_mul(&u2, &u, &u) && bi_mul(&v2, &v, &v) && bi_mul_u64(&rhs, &v2, d)) {
    int c = bi_cmp_abs(&u2, &rhs);
    res = (c > 0) ? sa : ((c < 0) ? sb : 0);
  }
  bi_clear(&u); bi_clear(&v); bi_clear(&u2); bi_clear(&v2); bi_clear(&rhs);
  return res;
}

int bq_quad_sgn(BqRat a, BqRat b, uint64_t d) {
  if (a.den == 0 || b.den == 0) return 0;
#ifdef BQ_LINK_VERIFIED_X64
  { int sgn = 0; if (bq_x64_try_rat_quad_sgn(a, b, d, &sgn)) return sgn; }
#endif
  int sa = (a.num == 0) ? 0 : (((a.num < 0) != (a.den < 0)) ? -1 : 1);
  if (d == 0ULL) return sa;
  int sb = (b.num == 0) ? 0 : (((b.num < 0) != (b.den < 0)) ? -1 : 1);
  if (sb == 0) return sa;
  if (sa == 0 || sa == sb) return sb;

  bq_u128 u = (bq_u128)bq_abs_i64(a.num) * (bq_u128)bq_abs_i64(b.den);
  bq_u128 v = (bq_u128)bq_abs_i64(b.num) * (bq_u128)bq_abs_i64(a.den);
  if (u <= UINT64_MAX && v <= UINT64_MAX) {
    bq_u128 u2 = u * u, v2 = v * v;
    if (d == 1ULL || v2 <= ((~(bq_u128)0) / (bq_u128)d)) {
      bq_u128 rhs = v2 * (bq_u128)d;
      return (u2 > rhs) ? sa : ((u2 < rhs) ? sb : 0);
    }
  }
  BqBigRat ba, bb;
  br_init(&ba); br_init(&bb);
  int res = (br_set_rat(&ba, a) && br_set_rat(&bb, b)) ? bq_big_quad_sgn(&ba, &bb, d) : 0;
  br_clear(&ba); br_clear(&bb);
  return res;
}

static int quad_canon_d(BqBigRat *r0, BqBigRat *r1, uint64_t *d_io) {
  uint64_t sq = 1ULL;
  uint64_t d = (*d_io == 0ULL) ? 0ULL : bq_squarefree_u64(*d_io, &sq);
  if (d == 0ULL) { br_set_i64(r1, 0); *d_io = 1ULL; return 1; }
  if (sq > 1ULL) {
    BqBigRat s;
    br_init(&s);
    bi_set_u64(&s.num, sq);
    int ok = br_mul(r1, r1, &s);
    br_clear(&s);
    if (!ok) return 0;
  }
  if (d == 1ULL && !br_is_zero(r1)) {
    if (!br_add(r0, r0, r1)) return 0;
    br_set_i64(r1, 0);
  }
  *d_io = d;
  return 1;
}

static int bq_big_quad_cmp(const BqBigRat *a0_in, const BqBigRat *a1_in, uint64_t d1_in,
                           const BqBigRat *b0_in, const BqBigRat *b1_in, uint64_t d2_in) {
  BqBigRat a0, a1, b0, b1, c, u, v, tmp, c2, u2, t1, t2;
  br_init(&a0); br_init(&a1); br_init(&b0); br_init(&b1);
  br_init(&c);  br_init(&u);  br_init(&v);  br_init(&tmp);
  br_init(&c2); br_init(&u2); br_init(&t1); br_init(&t2);
  uint64_t d1 = d1_in, d2 = d2_in;
  int res = 0;
  if (!br_copy(&a0, a0_in) || !br_copy(&a1, a1_in) ||
      !br_copy(&b0, b0_in) || !br_copy(&b1, b1_in) ||
      !quad_canon_d(&a0, &a1, &d1) || !quad_canon_d(&b0, &b1, &d2) ||
      !br_sub(&c, &a0, &b0) || !br_copy(&u, &a1) || !br_copy(&v, &b1)) {
    goto cleanup;
  }
  br_neg(&v);
  if (d1 == d2) {
    if (br_add(&tmp, &u, &v)) res = bq_big_quad_sgn(&c, &tmp, d1);
    goto cleanup;
  }
  if (br_is_zero(&u)) { res = bq_big_quad_sgn(&c, &v, d2); goto cleanup; }
  if (br_is_zero(&v)) { res = bq_big_quad_sgn(&c, &u, d1); goto cleanup; }

  int sL = bq_big_quad_sgn(&c, &u, d1), sR = -v.num.sign;
  if (sL != sR) { res = (sL > sR) ? 1 : -1; goto cleanup; }

  /* L^2 - R^2 = (c^2 + u^2*d1 - v^2*d2) + (2*c*u)*sqrt(d1) */
  if (!br_mul(&c2, &c, &c) || !br_mul(&t1, &u, &u) || !br_mul(&t2, &v, &v)) goto cleanup;
  bi_set_u64(&tmp.num, d1); bi_set_u64(&tmp.den, 1ULL);
  if (!br_mul(&t1, &t1, &tmp) || !br_add(&c2, &c2, &t1)) goto cleanup;
  bi_set_u64(&tmp.num, d2); bi_set_u64(&tmp.den, 1ULL);
  if (!br_mul(&t2, &t2, &tmp) || !br_sub(&c2, &c2, &t2)) goto cleanup;
  br_set_i64(&tmp, 2);
  if (!br_mul(&u2, &c, &u) || !br_mul(&u2, &u2, &tmp)) goto cleanup;
  res = sL * bq_big_quad_sgn(&c2, &u2, d1);

cleanup:
  br_clear(&a0); br_clear(&a1); br_clear(&b0); br_clear(&b1);
  br_clear(&c);  br_clear(&u);  br_clear(&v);  br_clear(&tmp);
  br_clear(&c2); br_clear(&u2); br_clear(&t1); br_clear(&t2);
  return res;
}

int bq_pt2_cmp(const BqPt2 *a, const BqPt2 *b) {
  BqBigRat ax0, ax1, ay0, ay1, bx0, bx1, by0, by1;
  br_init(&ax0); br_init(&ax1); br_init(&ay0); br_init(&ay1);
  br_init(&bx0); br_init(&bx1); br_init(&by0); br_init(&by1);
  int res = 0;
  if (br_set_rat(&ax0, a->x0) && br_set_rat(&ax1, a->x1) &&
      br_set_rat(&bx0, b->x0) && br_set_rat(&bx1, b->x1)) {
    res = bq_big_quad_cmp(&ax0, &ax1, a->d, &bx0, &bx1, b->d);
    if (res == 0 && br_set_rat(&ay0, a->y0) && br_set_rat(&ay1, a->y1) &&
        br_set_rat(&by0, b->y0) && br_set_rat(&by1, b->y1)) {
      res = bq_big_quad_cmp(&ay0, &ay1, a->d, &by0, &by1, b->d);
    }
  }
  br_clear(&ax0); br_clear(&ax1); br_clear(&ay0); br_clear(&ay1);
  br_clear(&bx0); br_clear(&bx1); br_clear(&by0); br_clear(&by1);
  return res;
}

int bq_pt2_eq(const BqPt2 *a, const BqPt2 *b) { return bq_pt2_cmp(a, b) == 0; }

/* ============================================================================
 * 4. 2D Algebraic Constraint Solver
 * ============================================================================ */

static BqConstraint bq_c_seg(BqConstraintKind kind, BqRat ax, BqRat ay, BqRat bx, BqRat by) {
  BqConstraint out;
  memset(&out, 0, sizeof(out));
  out.kind = kind;
  out.u.seg.ax = ax; out.u.seg.ay = ay; out.u.seg.bx = bx; out.u.seg.by = by;
  return out;
}
BqConstraint bq_c_line_eq(BqRat a, BqRat b, BqRat c) {
  return bq_c_halfspace(BQ_C_LINE_EQ, a, b, c);
}
BqConstraint bq_c_circle_eq(BqRat cx, BqRat cy, BqRat r2) {
  BqConstraint out;
  memset(&out, 0, sizeof(out));
  out.kind = BQ_C_CIRCLE_EQ;
  out.u.circle.cx = cx; out.u.circle.cy = cy; out.u.circle.r2 = r2;
  return out;
}
BqConstraint bq_c_left_of(BqRat ax, BqRat ay, BqRat bx, BqRat by) {
  return bq_c_seg(BQ_C_LEFT_OF, ax, ay, bx, by);
}
BqConstraint bq_c_right_of(BqRat ax, BqRat ay, BqRat bx, BqRat by) {
  return bq_c_seg(BQ_C_RIGHT_OF, ax, ay, bx, by);
}
BqConstraint bq_c_between(BqRat ax, BqRat ay, BqRat bx, BqRat by) {
  return bq_c_seg(BQ_C_BETWEEN, ax, ay, bx, by);
}
BqConstraint bq_c_same_side(BqRat ax, BqRat ay, BqRat bx, BqRat by, BqRat rx, BqRat ry) {
  BqConstraint out;
  memset(&out, 0, sizeof(out));
  out.kind = BQ_C_SAME_SIDE;
  out.u.same_side.ax = ax; out.u.same_side.ay = ay;
  out.u.same_side.bx = bx; out.u.same_side.by = by;
  out.u.same_side.rx = rx; out.u.same_side.ry = ry;
  return out;
}
BqConstraint bq_c_halfspace(BqConstraintKind kind, BqRat a, BqRat b, BqRat c) {
  BqConstraint out;
  memset(&out, 0, sizeof(out));
  out.kind = kind;
  out.u.line.a = a; out.u.line.b = b; out.u.line.c = c;
  return out;
}

typedef struct { uint64_t d; BqBigRat x0, x1, y0, y1; } BqBigPt2;

static void bpt_init(BqBigPt2 *p) {
  p->d = 1ULL; br_init(&p->x0); br_init(&p->x1); br_init(&p->y0); br_init(&p->y1);
}
static void bpt_clear(BqBigPt2 *p) {
  br_clear(&p->x0); br_clear(&p->x1); br_clear(&p->y0); br_clear(&p->y1);
}

static int bpt_to_pt2(const BqBigPt2 *src, BqPt2 *dst) {
  uint64_t d = (br_is_zero(&src->x1) && br_is_zero(&src->y1)) ? 1ULL : src->d;
  if (!br_to_bqrat(&src->x0, &dst->x0) || !br_to_bqrat(&src->x1, &dst->x1) ||
      !br_to_bqrat(&src->y0, &dst->y0) || !br_to_bqrat(&src->y1, &dst->y1)) return 0;
  dst->d = d;
  double sd = (d == 1ULL) ? 1.0 : bq_sqrt_f64((double)d);
  dst->dx = br_to_double(&src->x0) + br_to_double(&src->x1) * sd;
  dst->dy = br_to_double(&src->y0) + br_to_double(&src->y1) * sd;
  return 1;
}

typedef struct { int is_circle; BqBigRat a, b, c; } BqEq2D;
static void eq2d_init(BqEq2D *e) { e->is_circle = 0; br_init(&e->a); br_init(&e->b); br_init(&e->c); }
static void eq2d_clear(BqEq2D *e) { br_clear(&e->a); br_clear(&e->b); br_clear(&e->c); }

#define BQ_X64_SECTION_SOLVE2D
#include "constraints_solve_verified_x64.inc"
#undef BQ_X64_SECTION_SOLVE2D

static int solve_line_line(const BqEq2D *l1, const BqEq2D *l2, BqBigPt2 out[2], size_t *n_out) {
#ifdef BQ_LINK_VERIFIED_X64
  { int res = 0; if (bq_x64_try_line_line(l1, l2, out, n_out, &res)) return res; }
#endif
  BqBigRat det, t1, t2, nx, ny;
  br_init(&det); br_init(&t1); br_init(&t2); br_init(&nx); br_init(&ny);
  int ok = 0;
  if (!br_mul(&t1, &l1->a, &l2->b) || !br_mul(&t2, &l2->a, &l1->b) ||
      !br_sub(&det, &t1, &t2) || br_is_zero(&det)) goto cleanup;
  if (!br_mul(&t1, &l1->b, &l2->c) || !br_mul(&t2, &l2->b, &l1->c) ||
      !br_sub(&nx, &t1, &t2) || !br_div(&out[0].x0, &nx, &det)) goto cleanup;
  if (!br_mul(&t1, &l1->c, &l2->a) || !br_mul(&t2, &l2->c, &l1->a) ||
      !br_sub(&ny, &t1, &t2) || !br_div(&out[0].y0, &ny, &det)) goto cleanup;
  br_set_i64(&out[0].x1, 0); br_set_i64(&out[0].y1, 0); out[0].d = 1ULL;
  *n_out = 1U; ok = 1;
cleanup:
  br_clear(&det); br_clear(&t1); br_clear(&t2); br_clear(&nx); br_clear(&ny);
  return ok;
}

static int solve_line_circle(const BqEq2D *line, const BqEq2D *circ,
                             BqBigPt2 out[2], size_t *n_out) {
#ifdef BQ_LINK_VERIFIED_X64
  { int res = 0; if (bq_x64_try_line_circle(line, circ, out, n_out, &res)) return res; }
#endif
  if (br_is_zero(&line->a) && br_is_zero(&line->b)) return 0;
  if (circ->c.num.sign < 0) { *n_out = 0U; return 1; }
  BqBigRat a2, b2, N, C, t1, t2, delta, xf, yf, k, sx, sy;
  BqBigInt dP, sP, dQ, sQ, d_tot, den_k;
  br_init(&a2); br_init(&b2); br_init(&N); br_init(&C);
  br_init(&t1); br_init(&t2); br_init(&delta);
  br_init(&xf); br_init(&yf); br_init(&k); br_init(&sx); br_init(&sy);
  bi_init(&dP); bi_init(&sP); bi_init(&dQ); bi_init(&sQ); bi_init(&d_tot); bi_init(&den_k);
  int ok = 0;

  if (!br_mul(&a2, &line->a, &line->a) || !br_mul(&b2, &line->b, &line->b) ||
      !br_add(&N, &a2, &b2) ||
      !br_mul(&t1, &line->a, &circ->a) || !br_mul(&t2, &line->b, &circ->b) ||
      !br_add(&C, &t1, &t2) || !br_add(&C, &C, &line->c) ||
      !br_mul(&t1, &N, &circ->c) || !br_mul(&t2, &C, &C) ||
      !br_sub(&delta, &t1, &t2)) goto cleanup;

  if (delta.num.sign < 0) { *n_out = 0U; ok = 1; goto cleanup; }

  if (!br_mul(&t1, &line->a, &C) || !br_div(&t1, &t1, &N) || !br_sub(&xf, &circ->a, &t1) ||
      !br_mul(&t2, &line->b, &C) || !br_div(&t2, &t2, &N) || !br_sub(&yf, &circ->b, &t2))
    goto cleanup;

  if (delta.num.sign == 0) {
    if (!br_copy(&out[0].x0, &xf) || !br_copy(&out[0].y0, &yf)) goto cleanup;
    br_set_i64(&out[0].x1, 0); br_set_i64(&out[0].y1, 0); out[0].d = 1ULL;
    *n_out = 1U; ok = 1; goto cleanup;
  }

  if (!bi_squarefree(&delta.num, &dP, &sP) || !bi_squarefree(&delta.den, &dQ, &sQ) ||
      !bi_mul(&d_tot, &dP, &dQ) || !bi_fits_u64(&d_tot)) goto cleanup;
  uint64_t d_u64 = bi_to_u64(&d_tot);
  if (!bi_mul(&den_k, &sQ, &dQ) || !bi_copy(&k.num, &sP) || !bi_copy(&k.den, &den_k) ||
      !br_normalize(&k)) goto cleanup;
  if (!br_mul(&sx, &line->b, &k) || !br_div(&sx, &sx, &N) ||
      !br_mul(&sy, &line->a, &k) || !br_div(&sy, &sy, &N)) goto cleanup;
  br_neg(&sx);

  if (d_u64 == 1ULL) {
    if (!br_add(&out[0].x0, &xf, &sx) || !br_add(&out[0].y0, &yf, &sy) ||
        !br_sub(&out[1].x0, &xf, &sx) || !br_sub(&out[1].y0, &yf, &sy)) goto cleanup;
    br_set_i64(&out[0].x1, 0); br_set_i64(&out[0].y1, 0); out[0].d = 1ULL;
    br_set_i64(&out[1].x1, 0); br_set_i64(&out[1].y1, 0); out[1].d = 1ULL;
  } else {
    if (!br_copy(&out[0].x0, &xf) || !br_copy(&out[0].x1, &sx) ||
        !br_copy(&out[0].y0, &yf) || !br_copy(&out[0].y1, &sy) ||
        !br_copy(&out[1].x0, &xf) || !br_copy(&out[1].x1, &sx) ||
        !br_copy(&out[1].y0, &yf) || !br_copy(&out[1].y1, &sy)) goto cleanup;
    br_neg(&out[1].x1); br_neg(&out[1].y1);
    out[0].d = d_u64; out[1].d = d_u64;
  }
  *n_out = 2U; ok = 1;
cleanup:
  br_clear(&a2); br_clear(&b2); br_clear(&N); br_clear(&C);
  br_clear(&t1); br_clear(&t2); br_clear(&delta);
  br_clear(&xf); br_clear(&yf); br_clear(&k); br_clear(&sx); br_clear(&sy);
  bi_clear(&dP); bi_clear(&sP); bi_clear(&dQ); bi_clear(&sQ); bi_clear(&d_tot); bi_clear(&den_k);
  return ok;
}

static int solve_circle_circle(const BqEq2D *c1, const BqEq2D *c2,
                               BqBigPt2 out[2], size_t *n_out) {
#ifdef BQ_LINK_VERIFIED_X64
  { int res = 0; if (bq_x64_try_circle_circle(c1, c2, out, n_out, &res)) return res; }
#endif
  if (br_cmp(&c1->a, &c2->a) == 0 && br_cmp(&c1->b, &c2->b) == 0) return 0;
  if (c1->c.num.sign < 0 || c2->c.num.sign < 0) { *n_out = 0U; return 1; }
  BqEq2D rad; eq2d_init(&rad);
  BqBigRat two, t1, t2, s1, s2;
  br_init(&two); br_init(&t1); br_init(&t2); br_init(&s1); br_init(&s2);
  br_set_i64(&two, 2);
  int ok = br_sub(&rad.a, &c2->a, &c1->a) && br_mul(&rad.a, &rad.a, &two) &&
           br_sub(&rad.b, &c2->b, &c1->b) && br_mul(&rad.b, &rad.b, &two) &&
           br_mul(&t1, &c1->a, &c1->a) && br_mul(&t2, &c1->b, &c1->b) &&
           br_add(&s1, &t1, &t2) && br_sub(&s1, &s1, &c1->c) &&
           br_mul(&t1, &c2->a, &c2->a) && br_mul(&t2, &c2->b, &c2->b) &&
           br_add(&s2, &t1, &t2) && br_sub(&s2, &s2, &c2->c) &&
           br_sub(&rad.c, &s1, &s2);
  if (ok) ok = solve_line_circle(&rad, c1, out, n_out);
  br_clear(&two); br_clear(&t1); br_clear(&t2); br_clear(&s1); br_clear(&s2);
  eq2d_clear(&rad);
  return ok;
}

static int eval_line_sgn_bpt(const BqBigPt2 *p,
                             const BqBigRat *a, const BqBigRat *b, const BqBigRat *c) {
#ifdef BQ_LINK_VERIFIED_X64
  { int sgn = 0; if (bq_x64_try_eval_line_sgn(p, a, b, c, &sgn)) return sgn; }
#endif
  BqBigRat v0, v1, t1, t2;
  br_init(&v0); br_init(&v1); br_init(&t1); br_init(&t2);
  int s = 0;
  if (br_mul(&t1, a, &p->x0) && br_mul(&t2, b, &p->y0) &&
      br_add(&v0, &t1, &t2) && br_add(&v0, &v0, c) &&
      br_mul(&t1, a, &p->x1) && br_mul(&t2, b, &p->y1) && br_add(&v1, &t1, &t2)) {
    s = bq_big_quad_sgn(&v0, &v1, p->d);
  }
  br_clear(&v0); br_clear(&v1); br_clear(&t1); br_clear(&t2);
  return s;
}

static int eval_orient_sgn_bpt(const BqBigPt2 *p,
                               BqRat ax_r, BqRat ay_r, BqRat bx_r, BqRat by_r) {
  BqBigRat ax, ay, bx, by, dx, dy, la, lb, lc, t1, t2;
  br_init(&ax); br_init(&ay); br_init(&bx); br_init(&by);
  br_init(&dx); br_init(&dy); br_init(&la); br_init(&lb); br_init(&lc);
  br_init(&t1); br_init(&t2);
  int s = 0;
  if (br_set_rat(&ax, ax_r) && br_set_rat(&ay, ay_r) &&
      br_set_rat(&bx, bx_r) && br_set_rat(&by, by_r) &&
      br_sub(&dx, &bx, &ax) && br_sub(&dy, &by, &ay) &&
      br_copy(&la, &dy) && br_copy(&lb, &dx) &&
      br_mul(&t1, &dy, &ax) && br_mul(&t2, &dx, &ay) && br_sub(&lc, &t1, &t2)) {
    br_neg(&la);
    s = eval_line_sgn_bpt(p, &la, &lb, &lc);
  }
  br_clear(&ax); br_clear(&ay); br_clear(&bx); br_clear(&by);
  br_clear(&dx); br_clear(&dy); br_clear(&la); br_clear(&lb); br_clear(&lc);
  br_clear(&t1); br_clear(&t2);
  return s;
}

static int bpt_satisfies_constraint(const BqBigPt2 *p, const BqConstraint *c) {
  switch (c->kind) {
  case BQ_C_LINE_EQ: case BQ_C_HALFSPACE_GT: case BQ_C_HALFSPACE_GE:
  case BQ_C_HALFSPACE_LT: case BQ_C_HALFSPACE_LE: {
    BqBigRat a, b, cc;
    br_init(&a); br_init(&b); br_init(&cc);
    int ok = br_set_rat(&a, c->u.line.a) && br_set_rat(&b, c->u.line.b) && br_set_rat(&cc, c->u.line.c);
    int s = ok ? eval_line_sgn_bpt(p, &a, &b, &cc) : 0;
    br_clear(&a); br_clear(&b); br_clear(&cc);
    if (!ok) return 0;
    if (c->kind == BQ_C_LINE_EQ)      return s == 0;
    if (c->kind == BQ_C_HALFSPACE_GT) return s > 0;
    if (c->kind == BQ_C_HALFSPACE_GE) return s >= 0;
    if (c->kind == BQ_C_HALFSPACE_LT) return s < 0;
    return s <= 0;
  }
  case BQ_C_CIRCLE_EQ: {
    BqBigRat cx, cy, r2, u0, v0, t1, t2, val0, val1, dr, two;
    br_init(&cx); br_init(&cy); br_init(&r2); br_init(&u0); br_init(&v0);
    br_init(&t1); br_init(&t2); br_init(&val0); br_init(&val1); br_init(&dr); br_init(&two);
    bi_set_u64(&dr.num, p->d); br_set_i64(&two, 2);
    int sat = 0;
    if (br_set_rat(&cx, c->u.circle.cx) && br_set_rat(&cy, c->u.circle.cy) &&
        br_set_rat(&r2, c->u.circle.r2) && br_sub(&u0, &p->x0, &cx) && br_sub(&v0, &p->y0, &cy) &&
        br_mul(&val0, &u0, &u0) &&
        br_mul(&t1, &p->x1, &p->x1) && br_mul(&t1, &t1, &dr) && br_add(&val0, &val0, &t1) &&
        br_mul(&t2, &v0, &v0) && br_add(&val0, &val0, &t2) &&
        br_mul(&t1, &p->y1, &p->y1) && br_mul(&t1, &t1, &dr) && br_add(&val0, &val0, &t1) &&
        br_sub(&val0, &val0, &r2) &&
        br_mul(&t1, &u0, &p->x1) && br_mul(&t2, &v0, &p->y1) &&
        br_add(&val1, &t1, &t2) && br_mul(&val1, &val1, &two)) {
      sat = (bq_big_quad_sgn(&val0, &val1, p->d) == 0);
    }
    br_clear(&cx); br_clear(&cy); br_clear(&r2); br_clear(&u0); br_clear(&v0);
    br_clear(&t1); br_clear(&t2); br_clear(&val0); br_clear(&val1); br_clear(&dr); br_clear(&two);
    return sat;
  }
  case BQ_C_LEFT_OF:
    return eval_orient_sgn_bpt(p, c->u.seg.ax, c->u.seg.ay, c->u.seg.bx, c->u.seg.by) > 0;
  case BQ_C_RIGHT_OF:
    return eval_orient_sgn_bpt(p, c->u.seg.ax, c->u.seg.ay, c->u.seg.bx, c->u.seg.by) < 0;
  case BQ_C_BETWEEN: {
    if (bq_rat_eq(c->u.seg.ax, c->u.seg.bx) && bq_rat_eq(c->u.seg.ay, c->u.seg.by)) return 0;
    if (eval_orient_sgn_bpt(p, c->u.seg.ax, c->u.seg.ay, c->u.seg.bx, c->u.seg.by) != 0) return 0;
    BqBigRat ax, ay, bx, by, dx, dy, ca, cb, t1, t2;
    br_init(&ax); br_init(&ay); br_init(&bx); br_init(&by);
    br_init(&dx); br_init(&dy); br_init(&ca); br_init(&cb); br_init(&t1); br_init(&t2);
    int sat = 0;
    if (br_set_rat(&ax, c->u.seg.ax) && br_set_rat(&ay, c->u.seg.ay) &&
        br_set_rat(&bx, c->u.seg.bx) && br_set_rat(&by, c->u.seg.by) &&
        br_sub(&dx, &bx, &ax) && br_sub(&dy, &by, &ay) &&
        br_mul(&t1, &dx, &ax) && br_mul(&t2, &dy, &ay) && br_add(&ca, &t1, &t2) &&
        br_mul(&t1, &dx, &bx) && br_mul(&t2, &dy, &by) && br_add(&cb, &t1, &t2)) {
      br_neg(&ca); br_neg(&cb);
      sat = (eval_line_sgn_bpt(p, &dx, &dy, &ca) > 0 && eval_line_sgn_bpt(p, &dx, &dy, &cb) < 0);
    }
    br_clear(&ax); br_clear(&ay); br_clear(&bx); br_clear(&by);
    br_clear(&dx); br_clear(&dy); br_clear(&ca); br_clear(&cb); br_clear(&t1); br_clear(&t2);
    return sat;
  }
  case BQ_C_SAME_SIDE: {
    BqBigPt2 ref; bpt_init(&ref);
    int sat = 0;
    if (br_set_rat(&ref.x0, c->u.same_side.rx) && br_set_rat(&ref.y0, c->u.same_side.ry)) {
      int sp = eval_orient_sgn_bpt(p, c->u.same_side.ax, c->u.same_side.ay,
                                   c->u.same_side.bx, c->u.same_side.by);
      int sr = eval_orient_sgn_bpt(&ref, c->u.same_side.ax, c->u.same_side.ay,
                                   c->u.same_side.bx, c->u.same_side.by);
      sat = (sp * sr > 0);
    }
    bpt_clear(&ref);
    return sat;
  }
  default: return 0;
  }
}

static int validate_constraint(const BqConstraint *c) {
  switch (c->kind) {
  case BQ_C_LINE_EQ: case BQ_C_HALFSPACE_GT: case BQ_C_HALFSPACE_GE:
  case BQ_C_HALFSPACE_LT: case BQ_C_HALFSPACE_LE:
    return c->u.line.a.den != 0 && c->u.line.b.den != 0 && c->u.line.c.den != 0;
  case BQ_C_CIRCLE_EQ:
    return c->u.circle.cx.den != 0 && c->u.circle.cy.den != 0 && c->u.circle.r2.den != 0;
  case BQ_C_LEFT_OF: case BQ_C_RIGHT_OF: case BQ_C_BETWEEN:
    return c->u.seg.ax.den != 0 && c->u.seg.ay.den != 0 &&
           c->u.seg.bx.den != 0 && c->u.seg.by.den != 0;
  case BQ_C_SAME_SIDE:
    return c->u.same_side.ax.den != 0 && c->u.same_side.ay.den != 0 &&
           c->u.same_side.bx.den != 0 && c->u.same_side.by.den != 0 &&
           c->u.same_side.rx.den != 0 && c->u.same_side.ry.den != 0;
  default: return 0;
  }
}

int bq_solve_2d(const BqConstraint *cs, size_t n_cs,
                BqPt2 *pts_out, size_t max_pts, size_t *n_out) {
  if (!n_out || (n_cs > 0U && !cs)) return 0;
  *n_out = 0U;
  if (n_cs == 0U) return 0;
  for (size_t i = 0U; i < n_cs; i++) {
    if (!validate_constraint(&cs[i])) return 0;
  }

  BqEq2D *eqs = (BqEq2D *)malloc(n_cs * sizeof(BqEq2D));
  if (!eqs) return 0;
  size_t n_eqs = 0U, n_cands = 0U;
  int well_posed = 0;
  BqBigPt2 cands[2];
  bpt_init(&cands[0]); bpt_init(&cands[1]);

  for (size_t i = 0U; i < n_cs; i++) {
    if (cs[i].kind == BQ_C_LINE_EQ) {
      eq2d_init(&eqs[n_eqs]);
      if (!br_set_rat(&eqs[n_eqs].a, cs[i].u.line.a) ||
          !br_set_rat(&eqs[n_eqs].b, cs[i].u.line.b) ||
          !br_set_rat(&eqs[n_eqs].c, cs[i].u.line.c)) { eq2d_clear(&eqs[n_eqs]); goto cleanup; }
      if (!br_is_zero(&eqs[n_eqs].a) || !br_is_zero(&eqs[n_eqs].b)) n_eqs++;
      else eq2d_clear(&eqs[n_eqs]);
    } else if (cs[i].kind == BQ_C_CIRCLE_EQ) {
      eq2d_init(&eqs[n_eqs]);
      eqs[n_eqs].is_circle = 1;
      if (!br_set_rat(&eqs[n_eqs].a, cs[i].u.circle.cx) ||
          !br_set_rat(&eqs[n_eqs].b, cs[i].u.circle.cy) ||
          !br_set_rat(&eqs[n_eqs].c, cs[i].u.circle.r2)) { eq2d_clear(&eqs[n_eqs]); goto cleanup; }
      if (eqs[n_eqs].c.num.sign == 0 && !well_posed) {
        if (!br_copy(&cands[0].x0, &eqs[n_eqs].a) || !br_copy(&cands[0].y0, &eqs[n_eqs].b)) {
          eq2d_clear(&eqs[n_eqs]); goto cleanup;
        }
        br_set_i64(&cands[0].x1, 0); br_set_i64(&cands[0].y1, 0); cands[0].d = 1ULL;
        n_cands = 1U; well_posed = 1;
      } else if (eqs[n_eqs].c.num.sign < 0 && !well_posed) {
        n_cands = 0U; well_posed = 1;
      }
      n_eqs++;
    } else if (cs[i].kind == BQ_C_BETWEEN &&
               (!bq_rat_eq(cs[i].u.seg.ax, cs[i].u.seg.bx) ||
                !bq_rat_eq(cs[i].u.seg.ay, cs[i].u.seg.by))) {
      BqBigRat ax, ay, bx, by, t1, t2;
      br_init(&ax); br_init(&ay); br_init(&bx); br_init(&by); br_init(&t1); br_init(&t2);
      eq2d_init(&eqs[n_eqs]);
      int ok_l = br_set_rat(&ax, cs[i].u.seg.ax) && br_set_rat(&ay, cs[i].u.seg.ay) &&
                 br_set_rat(&bx, cs[i].u.seg.bx) && br_set_rat(&by, cs[i].u.seg.by) &&
                 br_sub(&eqs[n_eqs].a, &ay, &by) && br_sub(&eqs[n_eqs].b, &bx, &ax) &&
                 br_mul(&t1, &ax, &by) && br_mul(&t2, &ay, &bx) &&
                 br_sub(&eqs[n_eqs].c, &t1, &t2);
      br_clear(&ax); br_clear(&ay); br_clear(&bx); br_clear(&by); br_clear(&t1); br_clear(&t2);
      if (!ok_l) { eq2d_clear(&eqs[n_eqs]); goto cleanup; }
      n_eqs++;
    }
  }

  for (size_t i = 0U; i < n_eqs && !well_posed; i++) {
    for (size_t j = i + 1U; j < n_eqs && !well_posed; j++) {
      int ok_pair = 0;
      size_t nc = 0U;
      if (!eqs[i].is_circle && !eqs[j].is_circle)      ok_pair = solve_line_line(&eqs[i], &eqs[j], cands, &nc);
      else if (!eqs[i].is_circle && eqs[j].is_circle)  ok_pair = solve_line_circle(&eqs[i], &eqs[j], cands, &nc);
      else if (eqs[i].is_circle && !eqs[j].is_circle)  ok_pair = solve_line_circle(&eqs[j], &eqs[i], cands, &nc);
      else                                             ok_pair = solve_circle_circle(&eqs[i], &eqs[j], cands, &nc);
      if (ok_pair) { n_cands = nc; well_posed = 1; }
    }
  }
  if (!well_posed) goto cleanup;

  BqPt2 valid[2];
  size_t n_valid = 0U;
  for (size_t k = 0U; k < n_cands; k++) {
    int all_ok = 1;
    for (size_t i = 0U; i < n_cs; i++) {
      if (!bpt_satisfies_constraint(&cands[k], &cs[i])) { all_ok = 0; break; }
    }
    if (all_ok) {
      BqPt2 pt;
      if (!bpt_to_pt2(&cands[k], &pt)) { well_posed = 0; goto cleanup; }
      int dup = 0;
      for (size_t m = 0U; m < n_valid; m++) {
        if (bq_pt2_eq(&valid[m], &pt)) { dup = 1; break; }
      }
      if (!dup) valid[n_valid++] = pt;
    }
  }
  if (n_valid == 2U && bq_pt2_cmp(&valid[0], &valid[1]) > 0) {
    BqPt2 tmp = valid[0]; valid[0] = valid[1]; valid[1] = tmp;
  }
  *n_out = n_valid;
  if (pts_out) {
    for (size_t i = 0U; i < n_valid && i < max_pts; i++) pts_out[i] = valid[i];
  }

cleanup:
  for (size_t i = 0U; i < n_eqs; i++) eq2d_clear(&eqs[i]);
  free(eqs);
  bpt_clear(&cands[0]); bpt_clear(&cands[1]);
  return well_posed;
}

int bq_the_point_2d(const BqConstraint *cs, size_t n_cs, BqPt2 *pt_out) {
  BqPt2 pts[2];
  size_t n = 0U;
  if (!bq_solve_2d(cs, n_cs, pts, 2U, &n) || n != 1U) return 0;
  if (pt_out) *pt_out = pts[0];
  return 1;
}

/* ============================================================================
 * 5. Exact Polynomials, Pairwise-Coprime Square-Free Basis & Sturm Isolation
 * ============================================================================ */

typedef struct { size_t len; BqBigInt *c; } BqBigPoly;

static void poly_init(BqBigPoly *p) { p->len = 0U; p->c = NULL; }
static void poly_clear(BqBigPoly *p) {
  if (p->c) {
    for (size_t i = 0U; i < p->len; i++) bi_clear(&p->c[i]);
    free(p->c);
  }
  p->c = NULL; p->len = 0U;
}
static void poly_trim(BqBigPoly *p) {
  while (p->len > 0U && bi_is_zero(&p->c[p->len - 1U])) {
    bi_clear(&p->c[p->len - 1U]); p->len--;
  }
  if (p->len == 0U && p->c) { free(p->c); p->c = NULL; }
}
static int poly_alloc(BqBigPoly *p, size_t len) {
  poly_clear(p);
  if (len == 0U) return 1;
  p->c = (BqBigInt *)malloc(len * sizeof(BqBigInt));
  if (!p->c) return 0;
  for (size_t i = 0U; i < len; i++) bi_init(&p->c[i]);
  p->len = len;
  return 1;
}
static int poly_copy(BqBigPoly *dst, const BqBigPoly *src) {
  if (dst == src) return 1;
  if (!poly_alloc(dst, src->len)) return 0;
  for (size_t i = 0U; i < src->len; i++) {
    if (!bi_copy(&dst->c[i], &src->c[i])) return 0;
  }
  return 1;
}
static int poly_from_i64(BqBigPoly *dst, const BqPolyI64 *src) {
  if (!src->coeffs) { poly_clear(dst); return 0; }
  if (!poly_alloc(dst, src->deg + 1U)) return 0;
  for (size_t i = 0U; i <= src->deg; i++) bi_set_i64(&dst->c[i], src->coeffs[i]);
  poly_trim(dst);
  return 1;
}

static int poly_make_primitive(BqBigPoly *p, int force_pos_lc) {
  poly_trim(p);
  if (p->len == 0U) return 1;
  BqBigInt g; bi_init(&g);
  int ok = 1;
  for (size_t i = 0U; i < p->len && ok; i++) {
    if (!bi_is_zero(&p->c[i])) {
      ok = bi_gcd(&g, &g, &p->c[i]);
      if (bi_is_one(&g)) break;
    }
  }
  if (ok && g.sign > 0 && !bi_is_one(&g)) {
    for (size_t i = 0U; i < p->len && ok; i++) ok = bi_divmod(&p->c[i], &g, &p->c[i], NULL);
  }
  bi_clear(&g);
  if (ok && force_pos_lc && p->c[p->len - 1U].sign < 0) {
    for (size_t i = 0U; i < p->len; i++) bi_neg(&p->c[i]);
  }
  return ok;
}

static int poly_deriv(BqBigPoly *dst, const BqBigPoly *p) {
  if (p->len <= 1U) { poly_clear(dst); return 1; }
  BqBigPoly tmp; poly_init(&tmp);
  int ok = poly_alloc(&tmp, p->len - 1U);
  for (size_t i = 1U; i < p->len && ok; i++) ok = bi_mul_u64(&tmp.c[i - 1U], &p->c[i], (uint64_t)i);
  if (ok) { poly_trim(&tmp); ok = poly_copy(dst, &tmp); }
  poly_clear(&tmp);
  return ok;
}

static int poly_pos_prem(const BqBigPoly *a, const BqBigPoly *b, BqBigPoly *rem) {
  if (b->len == 0U) return 0;
  BqBigPoly r; poly_init(&r);
  BqBigInt g, mul_a, mul_b, prod, la;
  bi_init(&g); bi_init(&mul_a); bi_init(&mul_b); bi_init(&prod); bi_init(&la);
  int ok = poly_copy(&r, a);
  const BqBigInt *lb = &b->c[b->len - 1U];
  while (ok && r.len >= b->len) {
    size_t shift = r.len - b->len;
    ok = bi_copy(&la, &r.c[r.len - 1U]) && bi_gcd(&g, &la, lb) &&
         bi_divmod(lb, &g, &mul_a, NULL) && bi_divmod(&la, &g, &mul_b, NULL);
    if (!ok) break;
    if (mul_a.sign < 0) { bi_neg(&mul_a); bi_neg(&mul_b); }
    for (size_t i = 0U; i < r.len && ok; i++) ok = bi_mul(&r.c[i], &r.c[i], &mul_a);
    for (size_t i = 0U; i < b->len && ok; i++) {
      ok = bi_mul(&prod, &mul_b, &b->c[i]) && bi_sub(&r.c[i + shift], &r.c[i + shift], &prod);
    }
    poly_trim(&r);
  }
  if (ok) ok = poly_copy(rem, &r);
  poly_clear(&r);
  bi_clear(&g); bi_clear(&mul_a); bi_clear(&mul_b); bi_clear(&prod); bi_clear(&la);
  return ok;
}

static int poly_gcd(const BqBigPoly *a_in, const BqBigPoly *b_in, BqBigPoly *g_out) {
  BqBigPoly a, b, r;
  poly_init(&a); poly_init(&b); poly_init(&r);
  int ok = poly_copy(&a, a_in) && poly_copy(&b, b_in) &&
           poly_make_primitive(&a, 1) && poly_make_primitive(&b, 1);
  while (ok && b.len > 0U) {
    ok = poly_pos_prem(&a, &b, &r) && poly_make_primitive(&r, 1) &&
         poly_copy(&a, &b) && poly_copy(&b, &r);
  }
  if (ok) ok = poly_copy(g_out, &a);
  poly_clear(&a); poly_clear(&b); poly_clear(&r);
  return ok;
}

static int poly_divexact(const BqBigPoly *a, const BqBigPoly *b, BqBigPoly *q_out) {
  if (b->len == 0U || a->len < b->len) return 0;
  BqBigPoly r, q; poly_init(&r); poly_init(&q);
  BqBigInt rem_i, prod; bi_init(&rem_i); bi_init(&prod);
  size_t qlen = a->len - b->len + 1U;
  int ok = poly_copy(&r, a) && poly_alloc(&q, qlen);
  const BqBigInt *lb = &b->c[b->len - 1U];
  for (size_t idx = qlen; idx > 0U && ok; idx--) {
    size_t k = idx - 1U, rpos = k + b->len - 1U;
    if (rpos >= r.len || bi_is_zero(&r.c[rpos])) continue;
    ok = bi_divmod(&r.c[rpos], lb, &q.c[k], &rem_i);
    if (!ok || !bi_is_zero(&rem_i)) { ok = 0; break; }
    for (size_t i = 0U; i < b->len && ok; i++) {
      ok = bi_mul(&prod, &q.c[k], &b->c[i]) && bi_sub(&r.c[k + i], &r.c[k + i], &prod);
    }
  }
  if (ok) {
    poly_trim(&r);
    if (r.len != 0U) ok = 0;
    else { poly_trim(&q); ok = poly_copy(q_out, &q); }
  }
  poly_clear(&r); poly_clear(&q); bi_clear(&rem_i); bi_clear(&prod);
  return ok;
}

static int poly_squarefree(const BqBigPoly *p_in, BqBigPoly *sf_out) {
  BqBigPoly p, dp, g;
  poly_init(&p); poly_init(&dp); poly_init(&g);
  int ok = poly_copy(&p, p_in) && poly_make_primitive(&p, 1);
  if (ok && p.len <= 1U) { poly_clear(sf_out); goto cleanup; }
  if (ok && p.len == 2U) { ok = poly_copy(sf_out, &p); goto cleanup; }
  ok = ok && poly_deriv(&dp, &p) && poly_gcd(&p, &dp, &g);
  if (ok) {
    ok = (g.len <= 1U) ? poly_copy(sf_out, &p)
                       : (poly_divexact(&p, &g, sf_out) && poly_make_primitive(sf_out, 1));
  }
cleanup:
  poly_clear(&p); poly_clear(&dp); poly_clear(&g);
  return ok;
}

#define BQ_X64_SECTION_POLY
#include "constraints_solve_verified_x64.inc"
#undef BQ_X64_SECTION_POLY

static int poly_eval_sgn(const BqBigPoly *p, const BqBigRat *x) {
  if (p->len == 0U) return 0;
  if (p->len == 1U) return p->c[0].sign;
#ifdef BQ_LINK_VERIFIED_X64
  { int sgn = 0; if (bq_x64_try_poly_eval_sgn(p, x, &sgn)) return sgn; }
#endif
  BqBigInt val, qpow, term;
  bi_init(&val); bi_init(&qpow); bi_init(&term);
  int ok = bi_copy(&val, &p->c[p->len - 1U]);
  bi_set_u64(&qpow, 1ULL);
  for (size_t i = p->len - 1U; i > 0U && ok; i--) {
    ok = bi_mul(&qpow, &qpow, &x->den) && bi_mul(&val, &val, &x->num) &&
         bi_mul(&term, &p->c[i - 1U], &qpow) && bi_add(&val, &val, &term);
  }
  int s = ok ? val.sign : 0;
  bi_clear(&val); bi_clear(&qpow); bi_clear(&term);
  return s;
}

/* ---- Internal Exact Root Representation ---- */

typedef struct {
  BqBigRat lo, hi;
  int is_rational, is_quad;
  uint64_t quad_d;
  BqBigRat quad_r0, quad_r1;
  size_t factor_idx, barrier_idx;
} BqBigRoot;

static void broot_init(BqBigRoot *r) {
  br_init(&r->lo); br_init(&r->hi);
  r->is_rational = 0; r->is_quad = 0; r->quad_d = 1ULL;
  br_init(&r->quad_r0); br_init(&r->quad_r1);
  r->factor_idx = 0U; r->barrier_idx = (size_t)-1;
}
static void broot_clear(BqBigRoot *r) {
  br_clear(&r->lo); br_clear(&r->hi); br_clear(&r->quad_r0); br_clear(&r->quad_r1);
}
static int broot_copy(BqBigRoot *dst, const BqBigRoot *src) {
  dst->is_rational = src->is_rational; dst->is_quad = src->is_quad;
  dst->quad_d = src->quad_d; dst->factor_idx = src->factor_idx; dst->barrier_idx = src->barrier_idx;
  return br_copy(&dst->lo, &src->lo) && br_copy(&dst->hi, &src->hi) &&
         br_copy(&dst->quad_r0, &src->quad_r0) && br_copy(&dst->quad_r1, &src->quad_r1);
}

typedef struct { BqBigRoot *items; size_t len, cap; } BqBigRootVec;
static void broot_vec_init(BqBigRootVec *v) { v->items = NULL; v->len = 0U; v->cap = 0U; }
static void broot_vec_clear(BqBigRootVec *v) {
  for (size_t i = 0U; i < v->len; i++) broot_clear(&v->items[i]);
  free(v->items);
  v->items = NULL; v->len = 0U; v->cap = 0U;
}
static int broot_vec_push(BqBigRootVec *v, const BqBigRoot *item) {
  if (v->len == v->cap) {
    size_t ncap = (v->cap == 0U) ? 8U : (v->cap * 2U);
    BqBigRoot *ni = (BqBigRoot *)realloc(v->items, ncap * sizeof(BqBigRoot));
    if (!ni) return 0;
    v->items = ni; v->cap = ncap;
  }
  broot_init(&v->items[v->len]);
  if (!broot_copy(&v->items[v->len], item)) { broot_clear(&v->items[v->len]); return 0; }
  v->len++;
  return 1;
}

static int enrich_quadratic_root(const BqBigPoly *f, BqBigRoot *r) {
  if (f->len != 3U) return 1;
  BqBigInt b2, fac, D, d_sf, s_sf, two_a;
  BqBigRat r0, r1, neg_r1, qc, diff;
  bi_init(&b2); bi_init(&fac); bi_init(&D); bi_init(&d_sf); bi_init(&s_sf); bi_init(&two_a);
  br_init(&r0); br_init(&r1); br_init(&neg_r1); br_init(&qc); br_init(&diff);

  int ok = bi_mul(&b2, &f->c[1], &f->c[1]) && bi_mul(&fac, &f->c[2], &f->c[0]) &&
           bi_mul_u64(&fac, &fac, 4ULL) && bi_sub(&D, &b2, &fac) &&
           bi_mul_u64(&two_a, &f->c[2], 2ULL);
  if (!ok || D.sign <= 0) goto cleanup;
  ok = bi_squarefree(&D, &d_sf, &s_sf) &&
       bi_copy(&r0.num, &f->c[1]) && bi_copy(&r0.den, &two_a);
  bi_neg(&r0.num);
  ok = ok && br_normalize(&r0) && bi_copy(&r1.num, &s_sf) &&
       bi_copy(&r1.den, &two_a) && br_normalize(&r1);
  if (!ok) goto cleanup;

  if (bi_is_one(&d_sf)) {
    for (int sgn = -1; sgn <= 1 && ok; sgn += 2) {
      ok = (sgn < 0) ? br_sub(&qc, &r0, &r1) : br_add(&qc, &r0, &r1);
      if (ok && br_cmp(&r->lo, &qc) < 0 && br_cmp(&qc, &r->hi) < 0) {
        r->is_rational = 1; r->is_quad = 0; r->quad_d = 1ULL;
        ok = br_copy(&r->lo, &qc) && br_copy(&r->hi, &qc);
        break;
      }
    }
  } else if (bi_fits_u64(&d_sf)) {
    uint64_t du = bi_to_u64(&d_sf);
    ok = br_copy(&neg_r1, &r1);
    br_neg(&neg_r1);
    const BqBigRat *cands[2] = {&neg_r1, &r1};
    for (int k = 0; k < 2 && ok; k++) {
      if (br_sub(&diff, &r0, &r->lo) && bq_big_quad_sgn(&diff, cands[k], du) > 0 &&
          br_sub(&diff, &r0, &r->hi) && bq_big_quad_sgn(&diff, cands[k], du) < 0) {
        r->is_quad = 1; r->quad_d = du;
        ok = br_copy(&r->quad_r0, &r0) && br_copy(&r->quad_r1, cands[k]);
        break;
      }
    }
  }
cleanup:
  bi_clear(&b2); bi_clear(&fac); bi_clear(&D); bi_clear(&d_sf); bi_clear(&s_sf); bi_clear(&two_a);
  br_clear(&r0); br_clear(&r1); br_clear(&neg_r1); br_clear(&qc); br_clear(&diff);
  return ok;
}

static int check_rational_root_deg3(const BqBigPoly *f, BqBigRoot *r) {
  if (f->len < 4U) return 1;
  const BqBigInt *lc = &f->c[f->len - 1U];
  if (bi_bitlen(lc) > 40U) return 1;
  BqBigRat width, inv_lc, mid, cand, scaled;
  BqBigInt k_int, one;
  br_init(&width); br_init(&inv_lc); br_init(&mid); br_init(&cand); br_init(&scaled);
  bi_init(&k_int); bi_init(&one);
  bi_set_u64(&one, 1ULL);
  int ok = bi_copy(&inv_lc.den, lc);
  bi_set_u64(&inv_lc.num, 1ULL);
  if (inv_lc.den.sign < 0) bi_neg(&inv_lc.den);

  int s_lo = poly_eval_sgn(f, &r->lo);
  for (int iter = 0; ok && iter < 128; iter++) {
    ok = br_sub(&width, &r->hi, &r->lo);
    if (!ok || br_cmp(&width, &inv_lc) <= 0) break;
    ok = br_mid(&mid, &r->lo, &r->hi);
    if (!ok) break;
    int sm = poly_eval_sgn(f, &mid);
    if (sm == 0) {
      r->is_rational = 1;
      ok = br_copy(&r->lo, &mid) && br_copy(&r->hi, &mid);
      goto cleanup;
    }
    ok = (sm == s_lo) ? br_copy(&r->lo, &mid) : br_copy(&r->hi, &mid);
  }
  if (ok && br_cmp(&width, &inv_lc) <= 0) {
    ok = bi_mul(&scaled.num, &r->lo.num, &inv_lc.den) && bi_copy(&scaled.den, &r->lo.den) &&
         br_normalize(&scaled) && br_round(&k_int, &scaled, 0) &&
         bi_add(&k_int, &k_int, &one) && bi_copy(&cand.num, &k_int) &&
         bi_copy(&cand.den, &inv_lc.den) && br_normalize(&cand);
    if (ok && br_cmp(&cand, &r->hi) < 0 && poly_eval_sgn(f, &cand) == 0) {
      r->is_rational = 1;
      ok = br_copy(&r->lo, &cand) && br_copy(&r->hi, &cand);
    }
  }
cleanup:
  br_clear(&width); br_clear(&inv_lc); br_clear(&mid); br_clear(&cand); br_clear(&scaled);
  bi_clear(&k_int); bi_clear(&one);
  return ok;
}

typedef struct { BqBigPoly *polys; size_t len; } BqSturmChain;

#define BQ_X64_SECTION_STURM
#include "constraints_solve_verified_x64.inc"
#undef BQ_X64_SECTION_STURM

static void sturm_clear(BqSturmChain *sc) {
  if (sc->polys) {
    for (size_t i = 0U; i < sc->len; i++) poly_clear(&sc->polys[i]);
    free(sc->polys);
  }
  sc->polys = NULL; sc->len = 0U;
}

static int sturm_build(const BqBigPoly *sf, BqSturmChain *sc) {
  sc->polys = NULL; sc->len = 0U;
  if (sf->len <= 1U) return 1;
  sc->polys = (BqBigPoly *)malloc((sf->len + 1U) * sizeof(BqBigPoly));
  if (!sc->polys) return 0;
  for (size_t i = 0U; i <= sf->len; i++) poly_init(&sc->polys[i]);
  if (!poly_copy(&sc->polys[0], sf) || !poly_make_primitive(&sc->polys[0], 1)) {
    sturm_clear(sc); return 0;
  }
  sc->len = 1U;
  if (!poly_deriv(&sc->polys[1], &sc->polys[0]) || !poly_make_primitive(&sc->polys[1], 0)) {
    sturm_clear(sc); return 0;
  }
  sc->len = 2U;
  while (sc->polys[sc->len - 1U].len > 1U) {
    BqBigPoly rem; poly_init(&rem);
    int ok = 0;
#ifdef BQ_LINK_VERIFIED_X64
    {
      int xrc = bq_x64_try_sturm_neg_rem(&sc->polys[sc->len - 2U], &sc->polys[sc->len - 1U], &rem);
      if (xrc == 1) { poly_clear(&rem); break; }
      if (xrc == 2) {
        ok = poly_make_primitive(&rem, 0) && poly_copy(&sc->polys[sc->len], &rem);
        poly_clear(&rem);
        if (!ok) { sturm_clear(sc); return 0; }
        sc->len++;
        continue;
      }
    }
#endif
    ok = poly_pos_prem(&sc->polys[sc->len - 2U], &sc->polys[sc->len - 1U], &rem);
    if (!ok) { poly_clear(&rem); sturm_clear(sc); return 0; }
    if (rem.len == 0U) { poly_clear(&rem); break; }
    for (size_t i = 0U; i < rem.len; i++) bi_neg(&rem.c[i]);
    ok = poly_make_primitive(&rem, 0) && poly_copy(&sc->polys[sc->len], &rem);
    poly_clear(&rem);
    if (!ok) { sturm_clear(sc); return 0; }
    sc->len++;
  }
  return 1;
}

static int sturm_variations(const BqSturmChain *sc, const BqBigRat *x) {
#ifdef BQ_LINK_VERIFIED_X64
  { int var_res = 0; if (bq_x64_try_sturm_variations(sc, x, &var_res)) return var_res; }
#endif
  int prev = 0, var = 0;
  for (size_t i = 0U; i < sc->len; i++) {
    int s = poly_eval_sgn(&sc->polys[i], x);
    if (s != 0) { if (prev != 0 && s != prev) var++; prev = s; }
  }
  return var;
}

static int sturm_isolate_factor(const BqBigPoly *sf, size_t factor_idx, size_t barrier_idx,
                                const BqBigRat *dom_lo, const BqBigRat *dom_hi,
                                BqBigRootVec *out) {
  if (sf->len <= 1U) return 1;
  if (sf->len == 2U) {
    BqBigRat r; br_init(&r);
    int ok = bi_copy(&r.num, &sf->c[0]) && bi_copy(&r.den, &sf->c[1]);
    bi_neg(&r.num);
    ok = ok && br_normalize(&r);
    if (ok && br_cmp(dom_lo, &r) < 0 && br_cmp(&r, dom_hi) < 0) {
      BqBigRoot rt; broot_init(&rt);
      rt.is_rational = 1; rt.factor_idx = factor_idx; rt.barrier_idx = barrier_idx;
      ok = br_copy(&rt.lo, &r) && br_copy(&rt.hi, &r) && broot_vec_push(out, &rt);
      broot_clear(&rt);
    }
    br_clear(&r);
    return ok;
  }

  BqSturmChain sc;
  if (!sturm_build(sf, &sc)) return 0;

  typedef struct { BqBigRat a, b; int va, vb, sa, sb; } IsoFrame;
  size_t sp = 0U, scap = 32U;
  IsoFrame *stack = (IsoFrame *)malloc(scap * sizeof(IsoFrame));
  if (!stack) { sturm_clear(&sc); return 0; }

  br_init(&stack[0].a); br_init(&stack[0].b);
  int ok = br_copy(&stack[0].a, dom_lo) && br_copy(&stack[0].b, dom_hi);
  if (ok) {
    stack[0].va = sturm_variations(&sc, &stack[0].a);
    stack[0].vb = sturm_variations(&sc, &stack[0].b);
    stack[0].sa = poly_eval_sgn(sf, &stack[0].a);
    stack[0].sb = poly_eval_sgn(sf, &stack[0].b);
    sp = 1U;
  }

  while (ok && sp > 0U) {
    IsoFrame cur = stack[--sp];
    int cnt = cur.va - cur.vb - (cur.sb == 0 ? 1 : 0);
    if (cnt <= 0) { br_clear(&cur.a); br_clear(&cur.b); continue; }
    if (cnt == 1 && cur.sa != 0 && cur.sb != 0) {
      BqBigRoot rt; broot_init(&rt);
      rt.factor_idx = factor_idx; rt.barrier_idx = barrier_idx;
      ok = br_copy(&rt.lo, &cur.a) && br_copy(&rt.hi, &cur.b);
      if (ok && sf->len == 3U) ok = enrich_quadratic_root(sf, &rt);
      else if (ok && sf->len >= 4U) ok = check_rational_root_deg3(sf, &rt);
      if (ok) ok = broot_vec_push(out, &rt);
      broot_clear(&rt); br_clear(&cur.a); br_clear(&cur.b);
      continue;
    }

    BqBigRat m; br_init(&m);
    ok = br_mid(&m, &cur.a, &cur.b);
    if (!ok) { br_clear(&m); br_clear(&cur.a); br_clear(&cur.b); break; }
    int sm = poly_eval_sgn(sf, &m), vm = sturm_variations(&sc, &m);
    if (sm == 0) {
      BqBigRoot rt; broot_init(&rt);
      rt.is_rational = 1; rt.factor_idx = factor_idx; rt.barrier_idx = barrier_idx;
      ok = br_copy(&rt.lo, &m) && br_copy(&rt.hi, &m) && broot_vec_push(out, &rt);
      broot_clear(&rt);
    }
    if (ok && sp + 2U > scap) {
      IsoFrame *ns = (IsoFrame *)realloc(stack, (scap * 2U) * sizeof(IsoFrame));
      if (!ns) ok = 0; else { stack = ns; scap *= 2U; }
    }
    if (ok) {
      br_init(&stack[sp].a); br_init(&stack[sp].b);
      ok = br_copy(&stack[sp].a, &m) && br_copy(&stack[sp].b, &cur.b);
      stack[sp].va = vm; stack[sp].vb = cur.vb; stack[sp].sa = sm; stack[sp].sb = cur.sb;
      sp++;
      if (ok) {
        br_init(&stack[sp].a); br_init(&stack[sp].b);
        ok = br_copy(&stack[sp].a, &cur.a) && br_copy(&stack[sp].b, &m);
        stack[sp].va = cur.va; stack[sp].vb = vm; stack[sp].sa = cur.sa; stack[sp].sb = sm;
        sp++;
      }
    }
    br_clear(&m); br_clear(&cur.a); br_clear(&cur.b);
  }
  for (size_t i = 0U; i < sp; i++) { br_clear(&stack[i].a); br_clear(&stack[i].b); }
  free(stack);
  sturm_clear(&sc);
  return ok;
}

static int refine_root_once(BqBigRoot *r, const BqBigPoly *f) {
  if (r->is_rational) return 1;
#ifdef BQ_LINK_VERIFIED_X64
  { int ok_r = 0; if (bq_x64_try_refine_root_once(r, f, &ok_r)) return ok_r; }
#endif
  BqBigRat m; br_init(&m);
  int ok = br_mid(&m, &r->lo, &r->hi);
  if (ok) {
    int s_lo = poly_eval_sgn(f, &r->lo), sm = poly_eval_sgn(f, &m);
    if (sm == 0) { r->is_rational = 1; ok = br_copy(&r->lo, &m) && br_copy(&r->hi, &m); }
    else if (sm == s_lo) ok = br_copy(&r->lo, &m);
    else ok = br_copy(&r->hi, &m);
  }
  br_clear(&m);
  return ok;
}

static int separate_root_from_rat(BqBigRoot *r, const BqBigPoly *f, const BqBigRat *q) {
  if (r->is_rational || br_cmp(q, &r->lo) < 0 || br_cmp(q, &r->hi) > 0) return 1;
  if (br_cmp(q, &r->lo) > 0 && br_cmp(q, &r->hi) < 0) {
    int s_lo = poly_eval_sgn(f, &r->lo), sq = poly_eval_sgn(f, q);
    if (sq == 0) { r->is_rational = 1; return br_copy(&r->lo, q) && br_copy(&r->hi, q); }
    if (!((sq == s_lo) ? br_copy(&r->lo, q) : br_copy(&r->hi, q))) return 0;
  }
  while (!r->is_rational && (br_cmp(q, &r->lo) == 0 || br_cmp(q, &r->hi) == 0)) {
    if (!refine_root_once(r, f)) return 0;
  }
  return 1;
}

static int simplest_dyadic_between(const BqBigRat *a, const BqBigRat *b, BqRat *out) {
  if (br_cmp(a, b) >= 0) return 0;
  if (a->num.sign < 0 && b->num.sign > 0) { *out = bq_rat_from_i64(0); return 1; }
  BqBigInt k, one;
  BqBigRat a_s, b_s, cand;
  bi_init(&k); bi_init(&one); br_init(&a_s); br_init(&b_s); br_init(&cand);
  bi_set_u64(&one, 1ULL);
  int found = 0;

  if (a->num.sign >= 0) {
    if (br_round(&k, a, 0) && bi_add(&k, &k, &one) && bi_copy(&cand.num, &k)) {
      bi_set_u64(&cand.den, 1ULL);
      if (br_cmp(&cand, b) < 0 && br_to_bqrat(&cand, out)) found = 1;
    }
  } else if (b->num.sign <= 0) {
    if (br_round(&k, b, 1) && bi_sub(&k, &k, &one) && bi_copy(&cand.num, &k)) {
      bi_set_u64(&cand.den, 1ULL);
      if (br_cmp(a, &cand) < 0 && br_to_bqrat(&cand, out)) found = 1;
    }
  }
  if (!found && br_copy(&a_s, a) && br_copy(&b_s, b)) {
    for (unsigned e = 1U; e <= 62U && !found; e++) {
      if (!bi_shl(&a_s.num, 1U) || !br_normalize(&a_s) ||
          !bi_shl(&b_s.num, 1U) || !br_normalize(&b_s)) break;
      if (br_round(&k, &a_s, 0) && bi_add(&k, &k, &one)) {
        BqBigRat kr; br_init(&kr);
        if (bi_copy(&kr.num, &k) && br_cmp(&kr, &b_s) < 0 &&
            bi_copy(&cand.num, &k)) {
          bi_set_u64(&cand.den, 1ULL << e);
          if (br_normalize(&cand) && br_to_bqrat(&cand, out)) found = 1;
        }
        br_clear(&kr);
      }
    }
  }
  if (!found && br_mid(&cand, a, b) && br_to_bqrat(&cand, out)) found = 1;
  bi_clear(&k); bi_clear(&one); br_clear(&a_s); br_clear(&b_s); br_clear(&cand);
  return found;
}

static int broot_to_public(const BqBigRoot *src, BqRoot *dst, BqRat *rep_out) {
  memset(dst, 0, sizeof(*dst));
  dst->is_rational = src->is_rational;
  dst->is_quad = src->is_quad;
  dst->quad_d = src->is_quad ? src->quad_d : 1ULL;
  dst->barrier_idx = src->barrier_idx;
  if (!br_to_bqrat(&src->lo, &dst->lo) || !br_to_bqrat(&src->hi, &dst->hi)) return 0;
  if (src->is_quad && (!br_to_bqrat(&src->quad_r0, &dst->quad_r0) ||
                       !br_to_bqrat(&src->quad_r1, &dst->quad_r1))) {
    dst->is_quad = 0; dst->quad_d = 1ULL;
  }
  if (rep_out) {
    if (src->is_rational) { *rep_out = dst->lo; }
    else {
      BqBigRat mid; br_init(&mid);
      if (!(br_mid(&mid, &src->lo, &src->hi) && br_to_bqrat(&mid, rep_out))) *rep_out = dst->lo;
      br_clear(&mid);
    }
  }
  return 1;
}

static int isolate_barriers_sturm(const BqPolyI64 *barriers, size_t n_barriers,
                                  const BqBigRat *dom_lo, const BqBigRat *dom_hi,
                                  BqBigRootVec *roots_out) {
  typedef struct { BqBigPoly poly; size_t barrier_idx; } BasisFactor;
  size_t b_len = 0U, b_cap = (n_barriers > 0U ? n_barriers * 2U : 4U);
  BasisFactor *basis = (BasisFactor *)malloc(b_cap * sizeof(BasisFactor));
  if (!basis) return 0;
  int ok = 1;

  for (size_t bi_idx = 0U; bi_idx < n_barriers && ok; bi_idx++) {
    BqBigPoly raw, sf; poly_init(&raw); poly_init(&sf);
    ok = poly_from_i64(&raw, &barriers[bi_idx]) && poly_squarefree(&raw, &sf);
    poly_clear(&raw);
    if (!ok || sf.len <= 1U) { poly_clear(&sf); continue; }
    size_t cur_len = b_len;
    for (size_t i = 0U; i < cur_len && sf.len > 1U && ok; i++) {
      BqBigPoly g; poly_init(&g);
      ok = poly_gcd(&sf, &basis[i].poly, &g);
      if (ok && g.len > 1U) {
        BqBigPoly sf_q, bi_q; poly_init(&sf_q); poly_init(&bi_q);
        ok = poly_divexact(&sf, &g, &sf_q) && poly_make_primitive(&sf_q, 1) &&
             poly_divexact(&basis[i].poly, &g, &bi_q) && poly_make_primitive(&bi_q, 1);
        if (ok && bi_q.len <= 1U) {
          ok = poly_copy(&sf, &sf_q);
        } else if (ok) {
          if (b_len == b_cap) {
            BasisFactor *nb = (BasisFactor *)realloc(basis, (b_cap * 2U) * sizeof(BasisFactor));
            if (!nb) ok = 0; else { basis = nb; b_cap *= 2U; }
          }
          if (ok) {
            ok = poly_copy(&basis[i].poly, &bi_q);
            poly_init(&basis[b_len].poly);
            basis[b_len].barrier_idx = basis[i].barrier_idx;
            ok = ok && poly_copy(&basis[b_len].poly, &g) && poly_copy(&sf, &sf_q);
            b_len++;
          }
        }
        poly_clear(&sf_q); poly_clear(&bi_q);
      }
      poly_clear(&g);
    }
    if (ok && sf.len > 1U) {
      if (b_len == b_cap) {
        BasisFactor *nb = (BasisFactor *)realloc(basis, (b_cap * 2U) * sizeof(BasisFactor));
        if (!nb) ok = 0; else { basis = nb; b_cap *= 2U; }
      }
      if (ok) {
        poly_init(&basis[b_len].poly);
        basis[b_len].barrier_idx = bi_idx;
        ok = poly_copy(&basis[b_len].poly, &sf);
        b_len++;
      }
    }
    poly_clear(&sf);
  }

  for (size_t i = 0U; i < b_len && ok; i++) {
    ok = sturm_isolate_factor(&basis[i].poly, i, basis[i].barrier_idx, dom_lo, dom_hi, roots_out);
  }
  for (size_t i = 0U; i < roots_out->len && ok; i++) {
    if (!roots_out->items[i].is_rational) {
      const BqBigPoly *f = &basis[roots_out->items[i].factor_idx].poly;
      ok = separate_root_from_rat(&roots_out->items[i], f, dom_lo) &&
           separate_root_from_rat(&roots_out->items[i], f, dom_hi);
    }
  }
  for (size_t i = 0U; i < roots_out->len && ok; i++) {
    if (!roots_out->items[i].is_rational) continue;
    for (size_t j = 0U; j < roots_out->len && ok; j++) {
      if (i != j && !roots_out->items[j].is_rational) {
        ok = separate_root_from_rat(&roots_out->items[j],
                                    &basis[roots_out->items[j].factor_idx].poly,
                                    &roots_out->items[i].lo);
      }
    }
  }
  for (size_t i = 0U; i < roots_out->len && ok; i++) {
    for (size_t j = i + 1U; j < roots_out->len && ok; j++) {
      BqBigRoot *ri = &roots_out->items[i], *rj = &roots_out->items[j];
      while (ok && !(br_cmp(&ri->hi, &rj->lo) < 0 || br_cmp(&rj->hi, &ri->lo) < 0)) {
        if (ri->is_rational && rj->is_rational) break;
        if (ri->is_rational) ok = separate_root_from_rat(rj, &basis[rj->factor_idx].poly, &ri->lo);
        else if (rj->is_rational) ok = separate_root_from_rat(ri, &basis[ri->factor_idx].poly, &rj->lo);
        else {
          BqBigRat wi, wj; br_init(&wi); br_init(&wj);
          ok = br_sub(&wi, &ri->hi, &ri->lo) && br_sub(&wj, &rj->hi, &rj->lo);
          int pick_i = (br_cmp(&wi, &wj) >= 0);
          br_clear(&wi); br_clear(&wj);
          if (ok) ok = pick_i ? refine_root_once(ri, &basis[ri->factor_idx].poly)
                              : refine_root_once(rj, &basis[rj->factor_idx].poly);
        }
      }
    }
  }
  if (ok && roots_out->len > 0U) {
    BqBigRat target_w, s256, cur_w;
    br_init(&target_w); br_init(&s256); br_init(&cur_w);
    br_set_i64(&s256, 256);
    ok = br_sub(&target_w, dom_hi, dom_lo) && br_div(&target_w, &target_w, &s256);
    for (size_t i = 0U; i < roots_out->len && ok; i++) {
      BqBigRoot *ri = &roots_out->items[i];
      for (int steps = 0; ok && !ri->is_rational && steps < 10; steps++) {
        ok = br_sub(&cur_w, &ri->hi, &ri->lo);
        if (!ok || br_cmp(&cur_w, &target_w) <= 0) break;
        ok = refine_root_once(ri, &basis[ri->factor_idx].poly);
      }
    }
    br_clear(&target_w); br_clear(&s256); br_clear(&cur_w);
  }
  for (size_t i = 1U; i < roots_out->len && ok; i++) {
    for (size_t j = i; j > 0U; j--) {
      if (br_cmp(&roots_out->items[j - 1U].lo, &roots_out->items[j].lo) > 0) {
        BqBigRoot tmp = roots_out->items[j - 1U];
        roots_out->items[j - 1U] = roots_out->items[j];
        roots_out->items[j] = tmp;
      } else break;
    }
  }
  for (size_t i = 0U; i < b_len; i++) poly_clear(&basis[i].poly);
  free(basis);
  return ok;
}

#ifdef BREP_QUERY_USE_FLINT_VR
static int isolate_barriers_flint(const BqPolyI64 *barriers, size_t n_barriers,
                                  const BqBigRat *dom_lo, const BqBigRat *dom_hi,
                                  BqBigRootVec *roots_out) {
  if (n_barriers == 0U) return 1;
  FlintVrPolyI64 *factors = (FlintVrPolyI64 *)malloc(n_barriers * sizeof(FlintVrPolyI64));
  size_t *orig_idx = (size_t *)malloc(n_barriers * sizeof(size_t));
  if (!factors || !orig_idx) { free(factors); free(orig_idx); return 0; }
  size_t n_active = 0U, total_deg = 0U;
  for (size_t i = 0U; i < n_barriers; i++) {
    if (!barriers[i].coeffs) { free(factors); free(orig_idx); return 0; }
    size_t d = barriers[i].deg;
    while (d > 0U && barriers[i].coeffs[d] == 0) d--;
    if (d == 0U) continue;
    factors[n_active].coeffs = barriers[i].coeffs;
    factors[n_active].deg = d;
    orig_idx[n_active++] = i;
    total_deg += d;
  }
  if (n_active == 0U) { free(factors); free(orig_idx); return 1; }
  if (n_active > 64U) { free(factors); free(orig_idx); return 0; }

  size_t max_roots = total_deg + 1U;
  FlintVrRoot *froots = (FlintVrRoot *)malloc(max_roots * sizeof(FlintVrRoot));
  FlintVrRat *fsamples = (FlintVrRat *)malloc((max_roots + 1U) * sizeof(FlintVrRat));
  if (!froots || !fsamples) {
    free(factors); free(orig_idx); free(froots); free(fsamples); return 0;
  }
  FlintVrResult fres;
  memset(&fres, 0, sizeof(fres));
  fres.roots = froots; fres.max_roots = max_roots; fres.samples = fsamples;

  int ok = 0;
  if (flint_vr_isolate_factors_i64(factors, n_active, &fres) == FLINT_VR_OK) {
    ok = 1;
    for (size_t k = 0U; k < fres.n_roots && ok; k++) {
      const FlintVrRoot *fr = &fres.roots[k];
      if (!fr->lo.exact_i64 || !fr->hi.exact_i64) { ok = 0; break; }
      BqBigRoot rt; broot_init(&rt);
      rt.is_rational = fr->is_exact_rat ? 1 : 0;
      size_t bidx = (size_t)-1, fact_pos = 0U;
      for (size_t m = 0U; m < n_active && m < 64U; m++) {
        if (fr->factor_mask & (1ULL << m)) { bidx = orig_idx[m]; fact_pos = m; break; }
      }
      rt.barrier_idx = bidx;
      ok = br_set_rat(&rt.lo, bq_rat_make(fr->lo.num, fr->lo.den)) &&
           br_set_rat(&rt.hi, bq_rat_make(fr->hi.num, fr->hi.den));
      if (!ok) { broot_clear(&rt); break; }
      if (rt.is_rational) {
        if (br_cmp(dom_lo, &rt.lo) < 0 && br_cmp(&rt.lo, dom_hi) < 0) ok = broot_vec_push(roots_out, &rt);
        broot_clear(&rt); continue;
      }
      if (br_cmp(&rt.hi, dom_lo) <= 0 || br_cmp(&rt.lo, dom_hi) >= 0) { broot_clear(&rt); continue; }
      if (bidx != (size_t)-1) {
        BqBigPoly raw, sf; poly_init(&raw); poly_init(&sf);
        BqPolyI64 bp = {factors[fact_pos].coeffs, factors[fact_pos].deg};
        ok = poly_from_i64(&raw, &bp) && poly_squarefree(&raw, &sf) &&
             separate_root_from_rat(&rt, &sf, dom_lo) && separate_root_from_rat(&rt, &sf, dom_hi);
        if (ok && sf.len == 3U && !rt.is_rational) ok = enrich_quadratic_root(&sf, &rt);
        poly_clear(&raw); poly_clear(&sf);
      }
      if (ok && br_cmp(dom_lo, &rt.lo) < 0 && br_cmp(&rt.hi, dom_hi) < 0) ok = broot_vec_push(roots_out, &rt);
      broot_clear(&rt);
    }
  }
  free(factors); free(orig_idx); free(froots); free(fsamples);
  if (!ok) broot_vec_clear(roots_out);
  return ok;
}
#endif

int bq_valid_range_1d(const BqPolyI64 *barriers, size_t n_barriers,
                      BqRat dom_lo, BqRat dom_hi,
                      BqParamPredFn pred, void *user,
                      BqInterval *ivs_out, size_t max_ivs, size_t *n_ivs_out) {
  if (!pred || !n_ivs_out || (n_barriers > 0U && !barriers)) return 0;
  *n_ivs_out = 0U;
  dom_lo = bq_rat_make(dom_lo.num, dom_lo.den);
  dom_hi = bq_rat_make(dom_hi.num, dom_hi.den);
  if (dom_lo.den == 0 || dom_hi.den == 0) return 0;
  int dcmp = bq_rat_cmp(dom_lo, dom_hi);
  if (dcmp > 0) return 0;
  if (dcmp == 0) {
    if (pred(dom_lo.num, dom_lo.den, user) != 0) {
      if (ivs_out && max_ivs >= 1U) {
        memset(&ivs_out[0], 0, sizeof(ivs_out[0]));
        ivs_out[0].lo = dom_lo; ivs_out[0].hi = dom_hi;
        ivs_out[0].lo_closed = 1; ivs_out[0].hi_closed = 1;
        ivs_out[0].lo_root.lo = dom_lo; ivs_out[0].lo_root.hi = dom_lo;
        ivs_out[0].lo_root.is_rational = 1; ivs_out[0].lo_root.quad_d = 1ULL;
        ivs_out[0].lo_root.barrier_idx = (size_t)-1;
        ivs_out[0].hi_root = ivs_out[0].lo_root;
      }
      *n_ivs_out = 1U;
    }
    return 1;
  }

  BqBigRat bdom_lo, bdom_hi; br_init(&bdom_lo); br_init(&bdom_hi);
  BqBigRootVec roots; broot_vec_init(&roots);
  int ok = br_set_rat(&bdom_lo, dom_lo) && br_set_rat(&bdom_hi, dom_hi);
  if (!ok) goto cleanup;

#ifdef BREP_QUERY_USE_FLINT_VR
  if (!isolate_barriers_flint(barriers, n_barriers, &bdom_lo, &bdom_hi, &roots)) {
    ok = isolate_barriers_sturm(barriers, n_barriers, &bdom_lo, &bdom_hi, &roots);
  }
#else
  ok = isolate_barriers_sturm(barriers, n_barriers, &bdom_lo, &bdom_hi, &roots);
#endif
  if (!ok) goto cleanup;

  size_t K = roots.len, n_pts = K + 2U, n_segs = K + 1U;
  BqRoot *pts_root = (BqRoot *)calloc(n_pts, sizeof(BqRoot));
  BqRat *pts_rep = (BqRat *)calloc(n_pts, sizeof(BqRat));
  int *pt_valid = (int *)calloc(n_pts, sizeof(int));
  int *seg_valid = (int *)calloc(n_segs, sizeof(int));
  if (!pts_root || !pts_rep || !pt_valid || !seg_valid) {
    free(pts_root); free(pts_rep); free(pt_valid); free(seg_valid);
    ok = 0; goto cleanup;
  }

  pts_root[0].lo = dom_lo; pts_root[0].hi = dom_lo; pts_root[0].is_rational = 1;
  pts_root[0].quad_d = 1ULL; pts_root[0].barrier_idx = (size_t)-1;
  pts_rep[0] = dom_lo; pt_valid[0] = (pred(dom_lo.num, dom_lo.den, user) != 0);

  pts_root[K + 1U].lo = dom_hi; pts_root[K + 1U].hi = dom_hi; pts_root[K + 1U].is_rational = 1;
  pts_root[K + 1U].quad_d = 1ULL; pts_root[K + 1U].barrier_idx = (size_t)-1;
  pts_rep[K + 1U] = dom_hi; pt_valid[K + 1U] = (pred(dom_hi.num, dom_hi.den, user) != 0);

  for (size_t i = 0U; i < K && ok; i++) {
    ok = broot_to_public(&roots.items[i], &pts_root[i + 1U], &pts_rep[i + 1U]);
    if (ok && pts_root[i + 1U].is_rational) {
      pt_valid[i + 1U] = (pred(pts_rep[i + 1U].num, pts_rep[i + 1U].den, user) != 0);
    }
  }
  for (size_t j = 0U; j < n_segs && ok; j++) {
    const BqBigRat *lb = (j == 0U) ? &bdom_lo : &roots.items[j - 1U].hi;
    const BqBigRat *rb = (j == K)  ? &bdom_hi : &roots.items[j].lo;
    BqRat sample;
    ok = (br_cmp(lb, rb) == 0) ? br_to_bqrat(lb, &sample) : simplest_dyadic_between(lb, rb, &sample);
    if (ok) seg_valid[j] = (pred(sample.num, sample.den, user) != 0);
  }

  if (ok) {
    size_t n_emit = 0U;
    int in_iv = 0;
    BqInterval cur; memset(&cur, 0, sizeof(cur));
    for (size_t i = 0U; i < n_pts; i++) {
      int next_seg = (i < n_segs) ? seg_valid[i] : 0;
      if (in_iv) {
        if (pt_valid[i] && next_seg) continue;
        cur.hi = pts_rep[i]; cur.hi_closed = pt_valid[i]; cur.hi_root = pts_root[i];
        if (ivs_out && n_emit < max_ivs) ivs_out[n_emit] = cur;
        n_emit++; in_iv = 0;
        if (next_seg) {
          memset(&cur, 0, sizeof(cur));
          cur.lo = pts_rep[i]; cur.lo_closed = 0; cur.lo_root = pts_root[i];
          in_iv = 1;
        }
      } else if (next_seg) {
        memset(&cur, 0, sizeof(cur));
        cur.lo = pts_rep[i]; cur.lo_closed = pt_valid[i]; cur.lo_root = pts_root[i];
        in_iv = 1;
      } else if (pt_valid[i]) {
        BqInterval pt_iv; memset(&pt_iv, 0, sizeof(pt_iv));
        pt_iv.lo = pts_rep[i]; pt_iv.hi = pts_rep[i];
        pt_iv.lo_closed = 1; pt_iv.hi_closed = 1;
        pt_iv.lo_root = pts_root[i]; pt_iv.hi_root = pts_root[i];
        if (ivs_out && n_emit < max_ivs) ivs_out[n_emit] = pt_iv;
        n_emit++;
      }
    }
    *n_ivs_out = n_emit;
  }
  free(pts_root); free(pts_rep); free(pt_valid); free(seg_valid);

cleanup:
  broot_vec_clear(&roots); br_clear(&bdom_lo); br_clear(&bdom_hi);
  return ok;
}

/* ============================================================================
 * 6. Interval String Formatter
 * ============================================================================ */

static void sb_append(char *buf, size_t sz, size_t *pos, const char *s) {
  if (!buf || sz == 0U) return;
  while (*s && *pos + 1U < sz) buf[(*pos)++] = *s++;
  buf[*pos] = '\0';
}

static void sb_append_rat(char *buf, size_t sz, size_t *pos, BqRat r) {
  char tmp[64];
  r = bq_rat_make(r.num, r.den);
  if (r.den == 1) snprintf(tmp, sizeof(tmp), "%" PRId64, r.num);
  else snprintf(tmp, sizeof(tmp), "%" PRId64 "/%" PRId64, r.num, r.den);
  sb_append(buf, sz, pos, tmp);
}

static void sb_append_endpt(char *buf, size_t sz, size_t *pos, BqRat rep, const BqRoot *rt) {
  if (rt->lo.den == 0 || rt->is_rational) {
    sb_append_rat(buf, sz, pos, (rt->lo.den != 0) ? rt->lo : rep);
    return;
  }
  if (rt->is_quad && rt->quad_d >= 2ULL) {
    BqRat r0 = bq_rat_make(rt->quad_r0.num, rt->quad_r0.den);
    BqRat r1 = bq_rat_make(rt->quad_r1.num, rt->quad_r1.den);
    char d_buf[32];
    snprintf(d_buf, sizeof(d_buf), "sqrt(%" PRIu64 ")", rt->quad_d);
    if (r0.num == 0) {
      if (r1.num == 1 && r1.den == 1) { sb_append(buf, sz, pos, d_buf); }
      else if (r1.num == -1 && r1.den == 1) { sb_append(buf, sz, pos, "-"); sb_append(buf, sz, pos, d_buf); }
      else { sb_append_rat(buf, sz, pos, r1); sb_append(buf, sz, pos, "*"); sb_append(buf, sz, pos, d_buf); }
    } else {
      sb_append_rat(buf, sz, pos, r0);
      int neg = (r1.num < 0 && r1.num != INT64_MIN);
      BqRat c = neg ? bq_rat_make(-r1.num, r1.den) : r1;
      sb_append(buf, sz, pos, neg ? " - " : " + ");
      if (c.num == 1 && c.den == 1) { sb_append(buf, sz, pos, d_buf); }
      else { sb_append_rat(buf, sz, pos, c); sb_append(buf, sz, pos, "*"); sb_append(buf, sz, pos, d_buf); }
    }
    return;
  }
  sb_append(buf, sz, pos, "root(");
  sb_append_rat(buf, sz, pos, rt->lo);
  sb_append(buf, sz, pos, "..");
  sb_append_rat(buf, sz, pos, rt->hi);
  sb_append(buf, sz, pos, ")");
}

void bq_intervals_snprint(const BqInterval *ivs, size_t n, char *buf, size_t sz) {
  if (!buf || sz == 0U) return;
  buf[0] = '\0';
  size_t pos = 0U;
  if (n == 0U || !ivs) { sb_append(buf, sz, &pos, "empty"); return; }
  for (size_t i = 0U; i < n; i++) {
    if (i > 0U) sb_append(buf, sz, &pos, " U ");
    sb_append(buf, sz, &pos, ivs[i].lo_closed ? "[" : "(");
    sb_append_endpt(buf, sz, &pos, ivs[i].lo, &ivs[i].lo_root);
    sb_append(buf, sz, &pos, ", ");
    sb_append_endpt(buf, sz, &pos, ivs[i].hi, &ivs[i].hi_root);
    sb_append(buf, sz, &pos, ivs[i].hi_closed ? "]" : ")");
  }
}
