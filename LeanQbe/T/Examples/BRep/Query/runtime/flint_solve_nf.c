/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Number-field core for flint_solve:
 * - FsEnv pool/arena lifecycle
 * - Exact arbitrary-precision BigInt/BigRat <-> FlintBigRat decimal codec
 * - Certified real number-field validation, IVT/Sturm/Arb sign evaluation with D5 splitting
 * - Exact integer de Weger LLL minimal polynomial & subfield embedding finder
 * - Primitive element join flint_nf_join_primitive with shared-subfield collapse
 */
#include "flint_solve_internal.h"

#include <stdio.h>

/* ============================================================================
 * 1. Environment & Memory Management
 * ============================================================================ */

int fs_env_init(FsEnv *e, size_t pool_words, size_t arena_bytes, size_t arb_bytes) {
  memset(e, 0, sizeof(*e));
  e->pool_mem = (u8 *)calloc(pool_words, 8u);
  e->arena_mem = (u8 *)calloc(arena_bytes, 1u);
  e->arb_mem = (u8 *)calloc(arb_bytes, 1u);
  if (!e->pool_mem || !e->arena_mem || !e->arb_mem) {
    fs_env_free(e);
    return 0;
  }
  size_t scratch_words = pool_words / 8u;
  if (scratch_words > 65536u) scratch_words = 65536u;
  if (scratch_words < 4096u) scratch_words = 4096u;
  if (bi_pool_init(&e->pool, (u64 *)e->pool_mem, (u64)pool_words, (u64)scratch_words) != 1ULL) {
    fs_env_free(e);
    return 0;
  }
  e->arena.buf = e->arena_mem;
  e->arena.top = 0ULL;
  e->arena.cap = (u64)arena_bytes;
  e->poly.pool = &e->pool;
  e->poly.arena = &e->arena;
  e->arb.pool = &e->pool;
  e->arb.scratch = e->arb_mem;
  e->arb.scratch_cap = (u64)arb_bytes;
  e->qctx.poly = &e->poly;
  e->qctx.arb = &e->arb;
  return 1;
}

void fs_env_free(FsEnv *e) {
  if (!e) return;
  free(e->pool_mem);
  free(e->arena_mem);
  free(e->arb_mem);
  memset(e, 0, sizeof(*e));
}

void fs_bigrat_clear(FlintBigRat *r) {
  if (!r) return;
  free(r->num_str);
  free(r->den_str);
  memset(r, 0, sizeof(*r));
}

void fs_nf_field_clear(FlintNfField *f) {
  if (!f) return;
  for (size_t i = 0; i <= FLINT_SOLVE_MAX_DEG; i++) {
    fs_bigrat_clear(&f->minpoly[i]);
  }
  fs_bigrat_clear(&f->theta_lo);
  fs_bigrat_clear(&f->theta_hi);
  f->deg = 0u;
  f->theta_approx = 0.0;
}

/* ============================================================================
 * 2. Exact BigInt / BigRat <-> FlintBigRat Decimal Codec
 * ============================================================================ */

static char *fs_strdup_c11(const char *s) {
  size_t n = strlen(s) + 1u;
  char *dst = (char *)malloc(n);
  if (!dst) return NULL;
  memcpy(dst, s, n);
  return dst;
}

int fs_bi_from_dec_str(BiPool *pool, const char *s, u64 *out) {
  if (!s || !out || s[0] == '\0') return FLINT_SOLVE_ERR_INPUT;
  int neg = 0;
  size_t i = 0u;
  if (s[i] == '-') {
    neg = 1;
    i++;
  } else if (s[i] == '+') {
    i++;
  }
  if (s[i] < '0' || s[i] > '9') return FLINT_SOLVE_ERR_INPUT;

  u64 acc = BI_ZERO;
  while (s[i] != '\0') {
    uint64_t chunk = 0ULL;
    uint64_t scale = 1ULL;
    unsigned cnt = 0u;
    while (cnt < 18u && s[i] != '\0') {
      if (s[i] < '0' || s[i] > '9') return FLINT_SOLVE_ERR_INPUT;
      chunk = chunk * 10ULL + (uint64_t)(s[i] - '0');
      scale *= 10ULL;
      i++;
      cnt++;
    }
    if (acc != BI_ZERO) {
      u64 sh = bi_from_mag1(pool, 0ULL, scale);
      if (sh == BI_OOM) return FLINT_SOLVE_ERR_OOM;
      acc = bi_mul(pool, acc, sh);
      if (acc == BI_OOM) return FLINT_SOLVE_ERR_OOM;
    }
    if (chunk != 0ULL) {
      u64 ch = bi_from_mag1(pool, 0ULL, chunk);
      if (ch == BI_OOM) return FLINT_SOLVE_ERR_OOM;
      acc = bi_add(pool, acc, ch);
      if (acc == BI_OOM) return FLINT_SOLVE_ERR_OOM;
    }
  }
  if (neg && acc != BI_ZERO) {
    acc = bi_neg(pool, acc);
    if (acc == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  }
  *out = acc;
  return FLINT_SOLVE_OK;
}

char *fs_bi_to_dec_str(BiPool *pool, u64 h) {
  if (h == BI_ZERO) return fs_strdup_c11("0");
  u64 neg = bi_is_neg(pool, h);
  u64 nlimbs = bi_limb_len(pool, h);
  if (nlimbs == 0ULL) return fs_strdup_c11("0");

  /* Work on an array of 32-bit limbs (little-endian) so base-10^9 division fits u64 strictly. */
  u64 *limbs64 = (u64 *)malloc((size_t)nlimbs * sizeof(u64));
  if (!limbs64) return NULL;
  bi_unpack_mag(pool, h, limbs64);

  size_t n32 = (size_t)nlimbs * 2u;
  uint32_t *w32 = (uint32_t *)malloc(n32 * sizeof(uint32_t));
  if (!w32) {
    free(limbs64);
    return NULL;
  }
  for (size_t i = 0; i < (size_t)nlimbs; i++) {
    w32[2u * i] = (uint32_t)(limbs64[i] & 0xFFFFFFFFULL);
    w32[2u * i + 1u] = (uint32_t)(limbs64[i] >> 32);
  }
  free(limbs64);
  while (n32 > 0u && w32[n32 - 1u] == 0u) n32--;
  if (n32 == 0u) {
    free(w32);
    return fs_strdup_c11("0");
  }

  /* Upper bound on base-10^9 chunks: each 32-bit word adds <= 10/9 chunks. */
  size_t cap_chunks = n32 * 2u + 4u;
  uint32_t *chunks = (uint32_t *)malloc(cap_chunks * sizeof(uint32_t));
  if (!chunks) {
    free(w32);
    return NULL;
  }
  size_t nchunks = 0u;
  const uint64_t BASE = 1000000000ULL;
  while (n32 > 0u) {
    uint64_t rem = 0ULL;
    for (size_t i = n32; i > 0u; i--) {
      uint64_t cur = (rem << 32) | (uint64_t)w32[i - 1u];
      w32[i - 1u] = (uint32_t)(cur / BASE);
      rem = cur % BASE;
    }
    chunks[nchunks++] = (uint32_t)rem;
    while (n32 > 0u && w32[n32 - 1u] == 0u) n32--;
  }
  free(w32);

  size_t str_cap = (neg ? 1u : 0u) + nchunks * 9u + 2u;
  char *out = (char *)malloc(str_cap);
  if (!out) {
    free(chunks);
    return NULL;
  }
  size_t pos = 0u;
  if (neg) out[pos++] = '-';
  pos += (size_t)snprintf(out + pos, str_cap - pos, "%u", (unsigned)chunks[nchunks - 1u]);
  for (size_t i = nchunks - 1u; i > 0u; i--) {
    pos += (size_t)snprintf(out + pos, str_cap - pos, "%09u", (unsigned)chunks[i - 1u]);
  }
  free(chunks);
  return out;
}

int fs_bi_to_i64_exact(BiPool *pool, u64 h, int64_t *out) {
  if (h == BI_ZERO) {
    *out = 0;
    return 1;
  }
  u64 neg = bi_is_neg(pool, h);
  u64 nlimbs = bi_limb_len(pool, h);
  if (nlimbs == 0ULL) {
    *out = 0;
    return 1;
  }
  if (nlimbs > 1ULL) return 0;
  u64 limb = 0ULL;
  bi_unpack_mag(pool, h, &limb);
  if (limb > (u64)INT64_MAX) return 0; /* symmetric [-INT64_MAX, INT64_MAX] */
  *out = neg ? -(int64_t)limb : (int64_t)limb;
  return 1;
}

/* Extract top 64 significant bits of |h| as double in [0.5, 1.0) and bitlen *bl_out. */
static double fs_bi_top_mant(BiPool *pool, u64 h, int64_t *bl_out, int *neg_out) {
  if (h == BI_ZERO) {
    *bl_out = 0;
    *neg_out = 0;
    return 0.0;
  }
  *neg_out = bi_is_neg(pool, h) ? 1 : 0;
  u64 nlimbs = bi_limb_len(pool, h);
  if (nlimbs == 0ULL) {
    *bl_out = 0;
    *neg_out = 0;
    return 0.0;
  }
  u64 stack_buf[64];
  u64 *limbs = stack_buf;
  if (nlimbs > 64ULL) {
    limbs = (u64 *)malloc((size_t)nlimbs * sizeof(u64));
    if (!limbs) {
      *bl_out = 0;
      return 0.0;
    }
  }
  bi_unpack_mag(pool, h, limbs);
  u64 hi = limbs[nlimbs - 1ULL];
  u64 lo = (nlimbs >= 2ULL) ? limbs[nlimbs - 2ULL] : 0ULL;
  if (limbs != stack_buf) free(limbs);

  unsigned lz = 0u;
  u64 tmp = hi;
  while ((tmp & 0x8000000000000000ULL) == 0ULL) {
    tmp <<= 1;
    lz++;
  }
  u64 top64 = (lz == 0u) ? hi : ((hi << lz) | (lo >> (64u - lz)));
  *bl_out = (int64_t)(nlimbs * 64ULL - (u64)lz);
  return ldexp((double)top64, -64);
}

double fs_bi_to_double(BiPool *pool, u64 h) {
  int64_t bl = 0;
  int neg = 0;
  double m = fs_bi_top_mant(pool, h, &bl, &neg);
  if (m == 0.0) return 0.0;
  if (bl > 1020) return neg ? -HUGE_VAL : HUGE_VAL;
  double v = ldexp(m, (int)bl);
  return neg ? -v : v;
}

double fs_br_to_double(BiPool *pool, const BigRat *r) {
  if (r->num == BI_ZERO) return 0.0;
  int64_t bn = 0, bd = 0;
  int negn = 0, negd = 0;
  double mn = fs_bi_top_mant(pool, r->num, &bn, &negn);
  double md = fs_bi_top_mant(pool, r->den, &bd, &negd);
  if (mn == 0.0 || md == 0.0) return 0.0;
  int64_t diff = bn - bd;
  if (diff > 1020) return (negn ^ negd) ? -HUGE_VAL : HUGE_VAL;
  if (diff < -1070) return 0.0;
  double v = ldexp(mn / md, (int)diff);
  return (negn ^ negd) ? -v : v;
}

double fs_arf_to_double(BiPool *pool, const arf_t *x) {
  if (x->special != ARF_SPECIAL_FINITE || x->mant == BI_ZERO) return 0.0;
  int64_t bl = 0;
  int neg = 0;
  double m = fs_bi_top_mant(pool, x->mant, &bl, &neg);
  if (m == 0.0) return 0.0;
  int64_t e = bl + (int64_t)x->exp;
  if (e > 1020) return neg ? -HUGE_VAL : HUGE_VAL;
  if (e < -1070) return 0.0;
  double v = ldexp(m, (int)e);
  return neg ? -v : v;
}

int fs_br_from_flint(BiPool *pool, const FlintBigRat *in, BigRat *out) {
  if (!in || !out) return FLINT_SOLVE_ERR_INPUT;
  u64 num = BI_ZERO, den = BI_ONE;
  if (in->exact_i64 != 0) {
    if (in->den <= 0) return FLINT_SOLVE_ERR_INPUT;
    num = bi_from_i64(pool, in->num);
    den = bi_from_i64(pool, in->den);
    if (num == BI_OOM || den == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  } else {
    if (!in->num_str) return FLINT_SOLVE_ERR_INPUT;
    int rc = fs_bi_from_dec_str(pool, in->num_str, &num);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (in->den_str) {
      rc = fs_bi_from_dec_str(pool, in->den_str, &den);
      if (rc != FLINT_SOLVE_OK) return rc;
      if (den == BI_ZERO || bi_is_neg(pool, den)) return FLINT_SOLVE_ERR_INPUT;
    } else {
      den = BI_ONE;
    }
  }
  if (br_normalize(pool, out, num, den) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  return FLINT_SOLVE_OK;
}

int fs_br_from_term(BiPool *pool, const FlintSolveTerm *t, BigRat *out) {
  if (!t || !out) return FLINT_SOLVE_ERR_INPUT;
  u64 num = BI_ZERO, den = BI_ONE;
  if (t->num_str) {
    int rc = fs_bi_from_dec_str(pool, t->num_str, &num);
    if (rc != FLINT_SOLVE_OK) return rc;
  } else {
    num = bi_from_i64(pool, t->num);
    if (num == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  }
  if (t->den_str) {
    int rc = fs_bi_from_dec_str(pool, t->den_str, &den);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (den == BI_ZERO) return FLINT_SOLVE_ERR_INPUT;
  } else if (t->den != 0) {
    den = bi_from_i64(pool, t->den);
    if (den == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  } else {
    den = BI_ONE;
  }
  if (br_normalize(pool, out, num, den) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  return FLINT_SOLVE_OK;
}

int fs_br_to_flint(BiPool *pool, const BigRat *in, FlintBigRat *out) {
  memset(out, 0, sizeof(*out));
  int64_t n = 0, d = 1;
  if (fs_bi_to_i64_exact(pool, in->num, &n) &&
      fs_bi_to_i64_exact(pool, in->den, &d) && d > 0) {
    out->num = n;
    out->den = d;
    out->exact_i64 = 1;
    out->approx = (double)n / (double)d;
    return FLINT_SOLVE_OK;
  }
  out->exact_i64 = 0;
  out->num_str = fs_bi_to_dec_str(pool, in->num);
  if (!out->num_str) return FLINT_SOLVE_ERR_OOM;
  if (in->den != BI_ONE) {
    out->den_str = fs_bi_to_dec_str(pool, in->den);
    if (!out->den_str) {
      free(out->num_str);
      out->num_str = NULL;
      return FLINT_SOLVE_ERR_OOM;
    }
  }
  out->approx = fs_br_to_double(pool, in);
  return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 3. Polynomial Conversion Helpers
 * ============================================================================ */

int fs_fmpz_poly_to_fmpq(FsEnv *e, const fmpz_poly_t *src, fmpq_poly_t *dst) {
  memset(dst, 0, sizeof(*dst));
  dst->den = BI_ONE;
  if (src->length == 0ULL) return FLINT_SOLVE_OK;
  if (fmpq_poly_fit_length(&e->arena, dst, src->length) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  for (u64 i = 0ULL; i < src->length; i++) {
    dst->coeffs[i] = src->coeffs[i];
  }
  dst->length = src->length;
  dst->den = BI_ONE;
  fmpq_poly_normalise(dst);
  return FLINT_SOLVE_OK;
}

int fs_fmpq_poly_from_flint_arr(FsEnv *e, const FlintBigRat *arr, size_t len, fmpq_poly_t *dst) {
  memset(dst, 0, sizeof(*dst));
  dst->den = BI_ONE;
  if (len == 0u) return FLINT_SOLVE_OK;

  BigRat *brs = (BigRat *)calloc(len, sizeof(BigRat));
  if (!brs) return FLINT_SOLVE_ERR_OOM;
  u64 lcm_d = BI_ONE;
  for (size_t i = 0; i < len; i++) {
    int rc = fs_br_from_flint(&e->pool, &arr[i], &brs[i]);
    if (rc != FLINT_SOLVE_OK) {
      free(brs);
      return rc;
    }
    if (brs[i].den != BI_ONE) {
      u64 g = bi_gcd(&e->pool, lcm_d, brs[i].den);
      u64 q = (g == BI_OOM) ? BI_OOM : bi_divmod(&e->pool, lcm_d, g, NULL);
      lcm_d = (q == BI_OOM) ? BI_OOM : bi_mul(&e->pool, q, brs[i].den);
      if (lcm_d == BI_OOM) {
        free(brs);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }
  if (fmpq_poly_fit_length(&e->arena, dst, (u64)len) != 1ULL) {
    free(brs);
    return FLINT_SOLVE_ERR_OOM;
  }
  for (size_t i = 0; i < len; i++) {
    if (brs[i].num == BI_ZERO) {
      dst->coeffs[i] = BI_ZERO;
    } else {
      u64 sc = (brs[i].den == lcm_d) ? BI_ONE : bi_divmod(&e->pool, lcm_d, brs[i].den, NULL);
      u64 c = (sc == BI_OOM) ? BI_OOM : bi_mul(&e->pool, brs[i].num, sc);
      if (c == BI_OOM) {
        free(brs);
        return FLINT_SOLVE_ERR_OOM;
      }
      dst->coeffs[i] = c;
    }
  }
  free(brs);
  dst->den = lcm_d;
  dst->length = (u64)len;
  if (fmpq_poly_canonicalise(&e->pool, dst) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  return FLINT_SOLVE_OK;
}

int fs_fmpq_poly_coeff_br(BiPool *pool, const fmpq_poly_t *p, size_t k, BigRat *out) {
  if ((u64)k >= p->length || p->coeffs[k] == BI_ZERO) {
    out->num = BI_ZERO;
    out->den = BI_ONE;
    return FLINT_SOLVE_OK;
  }
  if (br_normalize(pool, out, p->coeffs[k], p->den) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 4. Number Field Parsing, IVT/Sturm Verification, Bisection & Enclosure
 * ============================================================================ */

static int fs_sturm_count_open(FsEnv *e, const fmpz_poly_t *p_sf,
                               const BigRat *lo, const BigRat *hi, u64 *cnt_out) {
  u64 deg = (p_sf->length > 0ULL) ? (p_sf->length - 1ULL) : 0ULL;
  if (deg == 0ULL) {
    *cnt_out = 0ULL;
    return FLINT_SOLVE_OK;
  }
  u64 saved_top = e->arena.top;
  fmpz_poly_t *sturm = (fmpz_poly_t *)fmpz_poly_arena_alloc(
      &e->arena, (deg + 2ULL) * sizeof(fmpz_poly_t));
  if (!sturm) return FLINT_SOLVE_ERR_OOM;
  u64 scnt = qqbar_sturm_build(&e->poly, sturm, p_sf);
  if (scnt == 0ULL) {
    e->arena.top = saved_top;
    return FLINT_SOLVE_ERR_OOM;
  }
  BigRat tmp;
  u64 vlo = qqbar_sturm_var(&e->pool, &tmp, sturm, scnt, lo);
  u64 vhi = qqbar_sturm_var(&e->pool, &tmp, sturm, scnt, hi);
  e->arena.top = saved_top;
  if (vlo == QQBAR_ERR_COUNT || vhi == QQBAR_ERR_COUNT) return FLINT_SOLVE_ERR_OOM;
  *cnt_out = (vlo >= vhi) ? (vlo - vhi) : 0ULL;
  return FLINT_SOLVE_OK;
}

int fs_nf_parse_field(FsEnv *e, const FlintNfField *in, int strict_primitive, FsNf *out) {
  memset(out, 0, sizeof(*out));
  if (!in || in->deg < 1u || in->deg > FLINT_SOLVE_MAX_DEG) {
    return FLINT_SOLVE_ERR_INPUT;
  }
  u64 len = (u64)in->deg + 1ULL;
  if (fmpz_poly_fit_length(&e->arena, &out->minpoly, len) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  for (size_t i = 0; i <= in->deg; i++) {
    BigRat br;
    int rc = fs_br_from_flint(&e->pool, &in->minpoly[i], &br);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (br.den != BI_ONE) return FLINT_SOLVE_REJECT;
    out->minpoly.coeffs[i] = br.num;
  }
  out->minpoly.length = len;
  fmpz_poly_normalise(&out->minpoly);
  if (out->minpoly.length != len) return FLINT_SOLVE_REJECT;
  if (bi_cmp(&e->pool, out->minpoly.coeffs[len - 1ULL], BI_ZERO) <= 0) {
    return FLINT_SOLVE_REJECT;
  }
  u64 cont = fmpz_poly_content(&e->pool, &out->minpoly);
  if (cont == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  if (strict_primitive) {
    if (cont != BI_ONE) return FLINT_SOLVE_REJECT;
  } else if (cont != BI_ONE) {
    if (fmpz_poly_scalar_divexact_fmpz(&e->poly, &out->minpoly, &out->minpoly, cont) != 1ULL) {
      return FLINT_SOLVE_ERR_OOM;
    }
  }

  /* Verify squarefree: gcd(M, M') == 1 */
  if (out->minpoly.length > 2ULL) {
    u64 saved_top = e->arena.top;
    fmpz_poly_t dp, g;
    memset(&dp, 0, sizeof(dp));
    memset(&g, 0, sizeof(g));
    if (fmpz_poly_derivative(&e->poly, &dp, &out->minpoly) != 1ULL ||
        fmpz_poly_gcd(&e->poly, &g, &out->minpoly, &dp) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    int is_sqf = (g.length <= 1ULL);
    e->arena.top = saved_top;
    if (!is_sqf) return FLINT_SOLVE_REJECT;
  }

  /* Parse and verify IVT bracket [theta_lo, theta_hi] */
  int rc = fs_br_from_flint(&e->pool, &in->theta_lo, &out->lo);
  if (rc != FLINT_SOLVE_OK) return rc;
  rc = fs_br_from_flint(&e->pool, &in->theta_hi, &out->hi);
  if (rc != FLINT_SOLVE_OK) return rc;

  i64 cmp = br_cmp(&e->pool, &out->lo, &out->hi);
  if (cmp == -2) return FLINT_SOLVE_ERR_OOM;
  if (cmp > 0) return FLINT_SOLVE_REJECT;

  BigRat tmp;
  i64 slo = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &out->minpoly, &out->lo);
  if (slo == -2) return FLINT_SOLVE_ERR_OOM;
  if (cmp == 0) {
    if (slo != 0) return FLINT_SOLVE_REJECT;
  } else {
    i64 shi = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &out->minpoly, &out->hi);
    if (shi == -2) return FLINT_SOLVE_ERR_OOM;
    if (slo == 0 || shi == 0 || slo == shi) return FLINT_SOLVE_REJECT;
    u64 rcnt = 0ULL;
    rc = fs_sturm_count_open(e, &out->minpoly, &out->lo, &out->hi, &rcnt);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (rcnt != 1ULL) return FLINT_SOLVE_REJECT;
  }
  /* For deg == 1 (c1*t + c0 = 0, c1 > 0), collapse any open bracket to exact -c0 / c1. */
  if (out->minpoly.length == 2ULL) {
    u64 neg_c0 = bi_neg(&e->pool, out->minpoly.coeffs[0ULL]);
    if (neg_c0 == BI_OOM ||
        br_normalize(&e->pool, &out->lo, neg_c0, out->minpoly.coeffs[1ULL]) != 1ULL) {
      return FLINT_SOLVE_ERR_OOM;
    }
    out->hi = out->lo;
  }
  out->has_enc = 0;
  return FLINT_SOLVE_OK;
}

int fs_nf_bisect_once(BiPool *pool, const fmpz_poly_t *p, BigRat *lo, BigRat *hi) {
  i64 cmp = br_cmp(pool, lo, hi);
  if (cmp == -2) return FLINT_SOLVE_ERR_OOM;
  if (cmp == 0) return FLINT_SOLVE_OK;

  BigRat sum, half, mid, tmp;
  if (br_from_i64_pair(pool, &half, 1, 2) != 1ULL ||
      br_add(pool, &sum, lo, hi) != 1ULL ||
      br_mul(pool, &mid, &sum, &half) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  i64 slo = qqbar_eval_zpoly_sgn(pool, &tmp, p, lo);
  i64 smid = qqbar_eval_zpoly_sgn(pool, &tmp, p, &mid);
  if (slo == -2 || smid == -2) return FLINT_SOLVE_ERR_OOM;
  if (smid == 0) {
    *lo = mid;
    *hi = mid;
    return FLINT_SOLVE_OK;
  }
  if (slo == 0) {
    *hi = *lo;
    return FLINT_SOLVE_OK;
  }
  if (slo != smid) {
    *hi = mid;
  } else {
    *lo = mid;
  }
  return FLINT_SOLVE_OK;
}

static u64 fs_poly_max_bits(BiPool *pool, const fmpz_poly_t *p) {
  u64 mx = 0ULL;
  for (u64 i = 0ULL; i < p->length; i++) {
    u64 bl = arf_bi_bitlen(pool, p->coeffs[i]);
    if (bl > mx) mx = bl;
  }
  return mx;
}

int fs_nf_ensure_enc(FsEnv *e, FsNf *nf, ulong prec) {
  if (prec < QQBAR_DEFAULT_PREC) prec = QQBAR_DEFAULT_PREC;
  if (prec > QQBAR_MAX_PREC) prec = QQBAR_MAX_PREC;

  i64 cmp = br_cmp(&e->pool, &nf->lo, &nf->hi);
  if (cmp == -2) return FLINT_SOLVE_ERR_OOM;
  if (cmp == 0) {
    if (acb_set_fmpq(&e->arb, &nf->enc, &nf->lo, prec + 16ULL) != 1ULL) {
      return FLINT_SOLVE_ERR_OOM;
    }
    nf->has_enc = 1;
    return FLINT_SOLVE_OK;
  }

  if (!nf->has_enc) {
    BigRat clo = nf->lo, chi = nf->hi;
    ulong wp = QQBAR_DEFAULT_PREC + fs_poly_max_bits(&e->pool, &nf->minpoly)
               + 2ULL * nf->minpoly.length + 48ULL;
    if (wp > ARB_PREC_MAX) wp = ARB_PREC_MAX;
    for (int iter = 0; iter < 256; iter++) {
      i64 c2 = br_cmp(&e->pool, &clo, &chi);
      if (c2 == -2) return FLINT_SOLVE_ERR_OOM;
      if (c2 == 0) {
        nf->lo = clo;
        nf->hi = chi;
        if (acb_set_fmpq(&e->arb, &nf->enc, &clo, prec + 16ULL) != 1ULL) {
          return FLINT_SOLVE_ERR_OOM;
        }
        nf->has_enc = 1;
        return FLINT_SOLVE_OK;
      }
      arb_t alo, ahi;
      acb_t hull, deriv;
      acb_zero(&hull);
      if (arb_set_fmpq(&e->arb, &alo, &clo, wp) != 1ULL ||
          arb_set_fmpq(&e->arb, &ahi, &chi, wp) != 1ULL ||
          qqbar_arb_hull(&e->arb, &hull.real, &alo, &ahi, wp) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
      arb_zero(&hull.imag);
      if (qqbar_eval_poly_deriv_acb(&e->arb, &deriv, &nf->minpoly, &hull, wp) == 1ULL &&
          acb_contains_zero(&e->pool, &deriv) == 0ULL) {
        acb_set(&nf->enc, &hull);
        nf->has_enc = 1;
        break;
      }
      int rc = fs_nf_bisect_once(&e->pool, &nf->minpoly, &clo, &chi);
      if (rc != FLINT_SOLVE_OK) return rc;
    }
    if (!nf->has_enc) return FLINT_SOLVE_ERR_OOM;
  }
  if (qqbar_refine_enclosure(&e->arb, &nf->enc, &nf->minpoly, prec) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  return FLINT_SOLVE_OK;
}

int fs_nf_export_field(FsEnv *e, const FsNf *src, FlintNfField *out) {
  memset(out, 0, sizeof(*out));
  if (src->minpoly.length < 2ULL || src->minpoly.length - 1ULL > FLINT_SOLVE_MAX_DEG) {
    return FLINT_SOLVE_DEG_EXCEEDED;
  }
  out->deg = (size_t)(src->minpoly.length - 1ULL);
  for (size_t i = 0; i <= out->deg; i++) {
    BigRat br;
    br.num = src->minpoly.coeffs[i];
    br.den = BI_ONE;
    int rc = fs_br_to_flint(&e->pool, &br, &out->minpoly[i]);
    if (rc != FLINT_SOLVE_OK) {
      fs_nf_field_clear(out);
      return rc;
    }
  }
  int rc = fs_br_to_flint(&e->pool, &src->lo, &out->theta_lo);
  if (rc != FLINT_SOLVE_OK) {
    fs_nf_field_clear(out);
    return rc;
  }
  rc = fs_br_to_flint(&e->pool, &src->hi, &out->theta_hi);
  if (rc != FLINT_SOLVE_OK) {
    fs_nf_field_clear(out);
    return rc;
  }
  if (src->has_enc) {
    out->theta_approx = fs_arf_to_double(&e->pool, &src->enc.real.mid);
  } else {
    out->theta_approx = 0.5 * (out->theta_lo.approx + out->theta_hi.approx);
  }
  return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 5. Certified Sign & Double Evaluation in Q(theta) with D5 Splitting
 * ============================================================================ */

/* Divide nonzero fmpz_poly by its POSITIVE content (preserving sign everywhere). */
static int fs_fmpz_poly_div_pos_content(FsEnv *e, fmpz_poly_t *p) {
  if (p->length == 0ULL) return FLINT_SOLVE_OK;
  u64 c = fmpz_poly_content(&e->pool, p);
  if (c == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  if (c == BI_ZERO || c == BI_ONE) return FLINT_SOLVE_OK;
  if (fmpz_poly_scalar_divexact_fmpz(&e->poly, p, p, c) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  return FLINT_SOLVE_OK;
}

int fs_nf_eval_sign_poly(FsEnv *e, FsNf *nf, const fmpq_poly_t *g, int *sgn_out) {
  if (!g || g->length == 0ULL) {
    *sgn_out = 0;
    return FLINT_SOLVE_OK;
  }

  for (int d5_round = 0; d5_round <= (int)FLINT_SOLVE_MAX_DEG + 4; d5_round++) {
    u64 saved_top = e->arena.top;
    fmpq_poly_t mq, r;
    memset(&r, 0, sizeof(r));
    r.den = BI_ONE;
    int rc = fs_fmpz_poly_to_fmpq(e, &nf->minpoly, &mq);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    if (fmpq_poly_rem(&e->poly, &r, g, &mq) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    if (r.length == 0ULL) {
      e->arena.top = saved_top;
      *sgn_out = 0;
      return FLINT_SOLVE_OK;
    }
    if (r.length == 1ULL) {
      int s = bi_is_neg(&e->pool, r.coeffs[0ULL]) ? -1 : 1;
      e->arena.top = saved_top;
      *sgn_out = s;
      return FLINT_SOLVE_OK;
    }

    /* Extract sign-preserving integer numerator poly rz (since r.den > 0). */
    fmpz_poly_t rz;
    memset(&rz, 0, sizeof(rz));
    if (fmpz_poly_fit_length(&e->arena, &rz, r.length) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    for (u64 i = 0ULL; i < r.length; i++) rz.coeffs[i] = r.coeffs[i];
    rz.length = r.length;
    fmpz_poly_normalise(&rz);
    rc = fs_fmpz_poly_div_pos_content(e, &rz);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }

    /* Exact rational root fast path (lo == hi) */
    i64 cmp = br_cmp(&e->pool, &nf->lo, &nf->hi);
    if (cmp == -2) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    if (cmp == 0) {
      BigRat tmp;
      i64 s = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &rz, &nf->lo);
      e->arena.top = saved_top;
      if (s == -2) return FLINT_SOLVE_ERR_OOM;
      *sgn_out = (int)s;
      return FLINT_SOLVE_OK;
    }

    /* D5 dynamic splitting check: h = gcd(M, rz) */
    fmpz_poly_t h;
    memset(&h, 0, sizeof(h));
    if (fmpz_poly_gcd(&e->poly, &h, &nf->minpoly, &rz) != 1ULL ||
        fmpz_poly_primitive_part(&e->poly, &h, &h) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    if (h.length > 1ULL) {
      BigRat tmp;
      i64 sh_lo = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &h, &nf->lo);
      i64 sh_hi = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &h, &nf->hi);
      if (sh_lo == -2 || sh_hi == -2) {
        e->arena.top = saved_top;
        return FLINT_SOLVE_ERR_OOM;
      }
      if (sh_lo == 0 || sh_hi == 0 || sh_lo != sh_hi) {
        /* Root theta belongs to h | rz => r(theta) == 0 */
        e->arena.top = saved_top;
        *sgn_out = 0;
        return FLINT_SOLVE_OK;
      }
      /* Root theta belongs to cofactor q = M / h */
      fmpz_poly_t cof;
      memset(&cof, 0, sizeof(cof));
      if (fmpz_poly_divexact(&e->poly, &cof, &nf->minpoly, &h) != 1ULL ||
          fmpz_poly_primitive_part(&e->poly, &cof, &cof) != 1ULL) {
        e->arena.top = saved_top;
        return FLINT_SOLVE_ERR_OOM;
      }
      /* Overwrite nf->minpoly in place (clen < nf->minpoly.length <= alloc) before restoring arena */
      u64 clen = cof.length;
      if (nf->minpoly.alloc >= clen) {
        for (u64 i = 0ULL; i < clen; i++) nf->minpoly.coeffs[i] = cof.coeffs[i];
        nf->minpoly.length = clen;
        e->arena.top = saved_top;
      } else {
        u64 *cbuf = (u64 *)malloc((size_t)clen * sizeof(u64));
        if (!cbuf) {
          e->arena.top = saved_top;
          return FLINT_SOLVE_ERR_OOM;
        }
        for (u64 i = 0ULL; i < clen; i++) cbuf[i] = cof.coeffs[i];
        e->arena.top = saved_top;
        nf->minpoly.coeffs = NULL;
        nf->minpoly.length = 0ULL;
        nf->minpoly.alloc = 0ULL;
        if (fmpz_poly_fit_length(&e->arena, &nf->minpoly, clen) != 1ULL) {
          free(cbuf);
          return FLINT_SOLVE_ERR_OOM;
        }
        for (u64 i = 0ULL; i < clen; i++) nf->minpoly.coeffs[i] = cbuf[i];
        nf->minpoly.length = clen;
        free(cbuf);
      }
      nf->has_enc = 0;
      if (clen == 2ULL) {
        u64 n0 = bi_neg(&e->pool, nf->minpoly.coeffs[0ULL]);
        if (n0 == BI_OOM ||
            br_normalize(&e->pool, &nf->lo, n0, nf->minpoly.coeffs[1ULL]) != 1ULL) {
          return FLINT_SOLVE_ERR_OOM;
        }
        nf->hi = nf->lo;
      }
      continue;
    }

    /* Now gcd(M, rz) == 1 => rz(theta) != 0 is mathematically guaranteed! */
    u64 extra = fs_poly_max_bits(&e->pool, &rz) + 2ULL * rz.length + 48ULL;
    for (ulong prec = QQBAR_DEFAULT_PREC; prec <= QQBAR_MAX_PREC; prec *= 2ULL) {
      rc = fs_nf_ensure_enc(e, nf, prec);
      if (rc != FLINT_SOLVE_OK) {
        e->arena.top = saved_top;
        return rc;
      }
      ulong wp = prec + extra;
      if (wp > ARB_PREC_MAX) wp = ARB_PREC_MAX;
      acb_t ev;
      if (qqbar_eval_poly_acb(&e->arb, &ev, &rz, &nf->enc, wp) == 1ULL &&
          arb_contains_zero(&e->pool, &ev.real) == 0ULL) {
        int s = arb_is_positive(&e->pool, &ev.real) ? 1 : -1;
        e->arena.top = saved_top;
        *sgn_out = s;
        return FLINT_SOLVE_OK;
      }
    }

    /* Pure exact rational Sturm fallback: bisect [lo, hi] until rz has 0 roots in [lo, hi]. */
    fmpq_poly_t rz_q;
    fmpz_poly_t rz_sf;
    memset(&rz_sf, 0, sizeof(rz_sf));
    rc = fs_fmpz_poly_to_fmpq(e, &rz, &rz_q);
    if (rc != FLINT_SOLVE_OK ||
        qqbar_fmpq_poly_to_sqfree_z(&e->poly, &rz_sf, &rz_q) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    BigRat clo = nf->lo, chi = nf->hi;
    for (int it = 0; it < 512; it++) {
      BigRat tmp;
      i64 sl = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &rz, &clo);
      i64 sh = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &rz, &chi);
      if (sl == -2 || sh == -2) {
        e->arena.top = saved_top;
        return FLINT_SOLVE_ERR_OOM;
      }
      if (sl != 0 && sl == sh) {
        u64 rcnt = 0ULL;
        rc = fs_sturm_count_open(e, &rz_sf, &clo, &chi, &rcnt);
        if (rc != FLINT_SOLVE_OK) {
          e->arena.top = saved_top;
          return rc;
        }
        if (rcnt == 0ULL) {
          e->arena.top = saved_top;
          *sgn_out = (int)sl;
          return FLINT_SOLVE_OK;
        }
      }
      rc = fs_nf_bisect_once(&e->pool, &nf->minpoly, &clo, &chi);
      if (rc != FLINT_SOLVE_OK) {
        e->arena.top = saved_top;
        return rc;
      }
      if (br_cmp(&e->pool, &clo, &chi) == 0) {
        i64 s = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &rz, &clo);
        e->arena.top = saved_top;
        if (s == -2) return FLINT_SOLVE_ERR_OOM;
        *sgn_out = (int)s;
        return FLINT_SOLVE_OK;
      }
    }
    e->arena.top = saved_top;
    return FLINT_SOLVE_ERR_OOM;
  }
  return FLINT_SOLVE_ERR_OOM;
}

int fs_nf_eval_double_poly(FsEnv *e, FsNf *nf, const fmpq_poly_t *g, double *val_out) {
  if (!g || g->length == 0ULL) {
    *val_out = 0.0;
    return FLINT_SOLVE_OK;
  }
  if (g->length == 1ULL) {
    BigRat br;
    int rc = fs_fmpq_poly_coeff_br(&e->pool, g, 0u, &br);
    if (rc != FLINT_SOLVE_OK) return rc;
    *val_out = fs_br_to_double(&e->pool, &br);
    return FLINT_SOLVE_OK;
  }
  int rc = fs_nf_ensure_enc(e, nf, QQBAR_DEFAULT_PREC);
  if (rc != FLINT_SOLVE_OK) return rc;
  fmpz_poly_t num_p;
  num_p.coeffs = g->coeffs;
  num_p.length = g->length;
  num_p.alloc = g->alloc;
  acb_t ev;
  arb_t den_a, q_a;
  ulong wp = QQBAR_DEFAULT_PREC + fs_poly_max_bits(&e->pool, &num_p)
             + arf_bi_bitlen(&e->pool, g->den) + 64ULL;
  if (wp > ARB_PREC_MAX) wp = ARB_PREC_MAX;
  if (qqbar_eval_poly_acb(&e->arb, &ev, &num_p, &nf->enc, wp) != 1ULL ||
      arb_set_fmpz(&den_a, g->den) != 1ULL ||
      arb_div(&e->arb, &q_a, &ev.real, &den_a, wp) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  *val_out = fs_arf_to_double(&e->pool, &q_a.mid);
  return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 6. Exact Integer de Weger LLL + Minpoly & Subfield Embedding Finder
 * ============================================================================ */

/* Round finite arf_t x * 2^B to nearest BigInt handle in pool. */
static int fs_arf_round_2exp(BiPool *pool, const arf_t *x, ulong B, u64 *out) {
  if (x->special != ARF_SPECIAL_FINITE) return FLINT_SOLVE_ERR_OOM;
  if (x->mant == BI_ZERO) {
    *out = BI_ZERO;
    return FLINT_SOLVE_OK;
  }
  slong shift = x->exp + (slong)B;
  if (shift >= 0) {
    u64 h = arf_bi_shl(pool, x->mant, (u64)shift);
    if (h == BI_OOM) return FLINT_SOLVE_ERR_OOM;
    *out = h;
    return FLINT_SOLVE_OK;
  }
  u64 rsh = (u64)(-(shift + 1)) + 1ULL;
  u64 bl = arf_bi_bitlen(pool, x->mant);
  if (rsh > bl) {
    *out = BI_ZERO;
    return FLINT_SOLVE_OK;
  }
  u64 neg = bi_is_neg(pool, x->mant);
  u64 nlimbs = bi_limb_len(pool, x->mant);
  u64 *src = (u64 *)malloc((size_t)(nlimbs + 2ULL) * sizeof(u64));
  u64 *dst = (u64 *)calloc((size_t)(nlimbs + 2ULL), sizeof(u64));
  if (!src || !dst) {
    free(src);
    free(dst);
    return FLINT_SOLVE_ERR_OOM;
  }
  bi_unpack_mag(pool, x->mant, src);

  u64 rb_word = (rsh - 1ULL) / 64ULL;
  unsigned rb_bit = (unsigned)((rsh - 1ULL) % 64ULL);
  u64 round_up = (rb_word < nlimbs) ? ((src[rb_word] >> rb_bit) & 1ULL) : 0ULL;

  u64 ws = rsh / 64ULL;
  unsigned bs = (unsigned)(rsh % 64ULL);
  u64 out_len = (ws < nlimbs) ? (nlimbs - ws) : 0ULL;
  for (u64 i = 0ULL; i < out_len; i++) {
    u64 lo = src[i + ws] >> bs;
    u64 hi = (bs != 0u && i + ws + 1ULL < nlimbs) ? (src[i + ws + 1ULL] << (64u - bs)) : 0ULL;
    dst[i] = lo | hi;
  }
  if (round_up) {
    u64 carry = 1ULL;
    for (u64 i = 0ULL; i < out_len && carry; i++) {
      u64 sum = dst[i] + carry;
      carry = (sum < dst[i]) ? 1ULL : 0ULL;
      dst[i] = sum;
    }
    if (carry) {
      dst[out_len++] = 1ULL;
    }
  }
  u64 h = bi_pack_limbs(pool, neg, dst, out_len);
  free(src);
  free(dst);
  if (h == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  *out = h;
  return FLINT_SOLVE_OK;
}

static u64 fs_bi_dot(BiPool *pool, const u64 *a, const u64 *b, size_t m) {
  u64 acc = BI_ZERO;
  for (size_t i = 0; i < m; i++) {
    if (a[i] != BI_ZERO && b[i] != BI_ZERO) {
      u64 p = bi_mul(pool, a[i], b[i]);
      if (p == BI_OOM) return BI_OOM;
      acc = bi_add(pool, acc, p);
      if (acc == BI_OOM) return BI_OOM;
    }
  }
  return acc;
}

static u64 fs_bi_clone(BiPool *dst, BiPool *src, u64 h) {
  if (h == BI_OOM || (h & 1ULL) != 0ULL) return h;
  u64 neg = bi_is_neg(src, h);
  u64 nlimbs = bi_limb_len(src, h);
  if (nlimbs == 0ULL) return BI_ZERO;
  u64 stack_buf[64];
  u64 *limbs = stack_buf;
  if (nlimbs > 64ULL) {
    limbs = (u64 *)malloc((size_t)nlimbs * sizeof(u64));
    if (!limbs) return BI_OOM;
  }
  bi_unpack_mag(src, h, limbs);
  u64 res = bi_pack_limbs(dst, neg, limbs, nlimbs);
  if (limbs != stack_buf) free(limbs);
  return res;
}

/* Exact integer de Weger LLL (Cohen Algorithm 2.6.7) on n rows of length m (n <= 18).
 * Runs inside an isolated ping-pong BiPool with automatic compaction so out_pool never
 * overflows on transient BigInts. Mutates basis[0..n-1][0..m-1] (copies cols 0..m-2 back). */
static int fs_lll_integer(BiPool *out_pool, u64 *basis, size_t n, size_t m) {
  if (n <= 1u) return FLINT_SOLVE_OK;

  const size_t kWords = 512u * 1024u;
  const size_t kScratch = 32768u;
  u64 *mem0 = (u64 *)calloc(kWords, sizeof(u64));
  u64 *mem1 = (u64 *)calloc(kWords, sizeof(u64));
  u64 *lbasis = (u64 *)calloc(n * m, sizeof(u64));
  u64 *d = (u64 *)calloc(n + 1u, sizeof(u64));
  u64 *lam = (u64 *)calloc((n + 1u) * (n + 1u), sizeof(u64));
  if (!mem0 || !mem1 || !lbasis || !d || !lam) {
    free(mem0); free(mem1); free(lbasis); free(d); free(lam);
    return FLINT_SOLVE_ERR_OOM;
  }

  BiPool p0, p1;
  if (bi_pool_init(&p0, mem0, (u64)kWords, (u64)kScratch) != 1ULL ||
      bi_pool_init(&p1, mem1, (u64)kWords, (u64)kScratch) != 1ULL) {
    free(mem0); free(mem1); free(lbasis); free(d); free(lam);
    return FLINT_SOLVE_ERR_OOM;
  }
  BiPool *pool = &p0;
  BiPool *alt = &p1;

  int rc = FLINT_SOLVE_OK;
  for (size_t idx = 0; idx < n * m; idx++) {
    lbasis[idx] = fs_bi_clone(pool, out_pool, basis[idx]);
    if (lbasis[idx] == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
  }

  d[0] = BI_ONE;
  for (size_t i = 0; i <= n; i++) {
    for (size_t j = 0; j <= n; j++) lam[i * (n + 1u) + j] = BI_ZERO;
  }

  /* Initial exact Gram-Schmidt */
  for (size_t i = 1u; i <= n; i++) {
    for (size_t j = 1u; j <= i; j++) {
      u64 u = fs_bi_dot(pool, lbasis + (i - 1u) * m, lbasis + (j - 1u) * m, m);
      if (u == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
      for (size_t k = 1u; k < j; k++) {
        u64 t1 = bi_mul(pool, d[k], u);
        u64 t2 = bi_mul(pool, lam[i * (n + 1u) + k], lam[j * (n + 1u) + k]);
        u64 diff = (t1 == BI_OOM || t2 == BI_OOM) ? BI_OOM : bi_sub(pool, t1, t2);
        u64 rem = BI_ZERO;
        u = (diff == BI_OOM) ? BI_OOM : bi_divmod(pool, diff, d[k - 1u], &rem);
        if (u == BI_OOM || rem != BI_ZERO) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
      }
      if (j < i) {
        lam[i * (n + 1u) + j] = u;
      } else {
        if (u == BI_ZERO) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
        d[i] = u;
      }
    }
  }

  size_t k = 2u;
  int steps = 0;
  u64 two = bi_from_i64(pool, 2);
  u64 three = bi_from_i64(pool, 3);
  u64 four = bi_from_i64(pool, 4);
  if (two == BI_OOM || three == BI_OOM || four == BI_OOM) {
    rc = FLINT_SOLVE_ERR_OOM;
    goto done;
  }

  while (k <= n) {
    if (++steps > 8000) break; /* safety guard */

    /* Ping-pong compact local BiPool whenever > 50% full. */
    if (pool->len > pool->cap / 2ULL) {
      alt->len = 0ULL;
      for (size_t idx = 0; idx < n * m; idx++) {
        lbasis[idx] = fs_bi_clone(alt, pool, lbasis[idx]);
        if (lbasis[idx] == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
      }
      for (size_t idx = 0; idx <= n; idx++) {
        d[idx] = fs_bi_clone(alt, pool, d[idx]);
        if (d[idx] == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
      }
      for (size_t idx = 0; idx < (n + 1u) * (n + 1u); idx++) {
        lam[idx] = fs_bi_clone(alt, pool, lam[idx]);
        if (lam[idx] == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
      }
      BiPool *sw = pool;
      pool = alt;
      alt = sw;
    }

    /* Size-reduce (k, k-1) first, then check Lovasz, then reduce (k, k-2..1) */
    for (int pass = 0; pass < 2; pass++) {
      size_t l_start = (pass == 0) ? (k - 1u) : (k - 2u);
      size_t l_end = (pass == 0) ? (k - 1u) : 1u;
      if (pass == 1 && k <= 2u) break;
      for (size_t l = l_start; l >= l_end; l--) {
        u64 lkl = lam[k * (n + 1u) + l];
        u64 abs_lkl = bi_is_neg(pool, lkl) ? bi_neg(pool, lkl) : lkl;
        u64 dbl = (abs_lkl == BI_OOM) ? BI_OOM : bi_mul(pool, two, abs_lkl);
        if (dbl == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
        if (bi_cmp(pool, dbl, d[l]) > 0) {
          u64 rem = BI_ZERO;
          u64 q = bi_divmod(pool, lkl, d[l], &rem);
          u64 dbl_rem = (q == BI_OOM) ? BI_OOM : bi_mul(pool, two, rem);
          if (dbl_rem == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
          if (bi_cmp(pool, dbl_rem, d[l]) > 0) {
            q = bi_add(pool, q, BI_ONE);
            if (q == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
          }
          if (q != BI_ZERO) {
            u64 *bk = lbasis + (k - 1u) * m;
            u64 *bl = lbasis + (l - 1u) * m;
            for (size_t c = 0; c < m; c++) {
              if (bl[c] != BI_ZERO) {
                u64 p = bi_mul(pool, q, bl[c]);
                u64 s = (p == BI_OOM) ? BI_OOM : bi_sub(pool, bk[c], p);
                if (s == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
                bk[c] = s;
              }
            }
            u64 qd = bi_mul(pool, q, d[l]);
            u64 nl = (qd == BI_OOM) ? BI_OOM : bi_sub(pool, lkl, qd);
            if (nl == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
            lam[k * (n + 1u) + l] = nl;
            for (size_t j = 1u; j < l; j++) {
              u64 ql = bi_mul(pool, q, lam[l * (n + 1u) + j]);
              u64 nj = (ql == BI_OOM) ? BI_OOM : bi_sub(pool, lam[k * (n + 1u) + j], ql);
              if (nj == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
              lam[k * (n + 1u) + j] = nj;
            }
          }
        }
        if (l == 1u) break;
      }

      if (pass == 0) {
        /* Lovasz check: 4*(d[k]*d[k-2] + lam[k,k-1]^2) < 3*d[k-1]^2 */
        u64 lkk1 = lam[k * (n + 1u) + (k - 1u)];
        u64 p1 = bi_mul(pool, d[k], d[k - 2u]);
        u64 p2 = bi_mul(pool, lkk1, lkk1);
        u64 sum = (p1 == BI_OOM || p2 == BI_OOM) ? BI_OOM : bi_add(pool, p1, p2);
        u64 lhs = (sum == BI_OOM) ? BI_OOM : bi_mul(pool, four, sum);
        u64 dsq = bi_mul(pool, d[k - 1u], d[k - 1u]);
        u64 rhs = (dsq == BI_OOM) ? BI_OOM : bi_mul(pool, three, dsq);
        if (lhs == BI_OOM || rhs == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }

        if (bi_cmp(pool, lhs, rhs) < 0) {
          /* SWAPI(k): swap rows k and k-1 */
          u64 *bk = lbasis + (k - 1u) * m;
          u64 *bk1 = lbasis + (k - 2u) * m;
          for (size_t c = 0; c < m; c++) {
            u64 tv = bk[c]; bk[c] = bk1[c]; bk1[c] = tv;
          }
          for (size_t j = 1u; j + 1u < k; j++) {
            u64 tv = lam[k * (n + 1u) + j];
            lam[k * (n + 1u) + j] = lam[(k - 1u) * (n + 1u) + j];
            lam[(k - 1u) * (n + 1u) + j] = tv;
          }
          u64 rem = BI_ZERO;
          u64 B = bi_divmod(pool, sum, d[k - 1u], &rem);
          if (B == BI_OOM || rem != BI_ZERO) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
          for (size_t i = k + 1u; i <= n; i++) {
            u64 old_ik = lam[i * (n + 1u) + k];
            u64 old_ik1 = lam[i * (n + 1u) + (k - 1u)];
            u64 a1 = bi_mul(pool, d[k], old_ik1);
            u64 a2 = bi_mul(pool, lkk1, old_ik);
            u64 anum = (a1 == BI_OOM || a2 == BI_OOM) ? BI_OOM : bi_sub(pool, a1, a2);
            u64 new_ik = (anum == BI_OOM) ? BI_OOM : bi_divmod(pool, anum, d[k - 1u], &rem);
            if (new_ik == BI_OOM || rem != BI_ZERO) { rc = FLINT_SOLVE_ERR_OOM; goto done; }

            u64 b1 = bi_mul(pool, d[k - 2u], old_ik);
            u64 b2 = bi_mul(pool, lkk1, old_ik1);
            u64 bnum = (b1 == BI_OOM || b2 == BI_OOM) ? BI_OOM : bi_add(pool, b1, b2);
            u64 new_ik1 = (bnum == BI_OOM) ? BI_OOM : bi_divmod(pool, bnum, d[k - 1u], &rem);
            if (new_ik1 == BI_OOM || rem != BI_ZERO) { rc = FLINT_SOLVE_ERR_OOM; goto done; }

            lam[i * (n + 1u) + k] = new_ik;
            lam[i * (n + 1u) + (k - 1u)] = new_ik1;
          }
          d[k - 1u] = B;
          if (k > 2u) k--;
          goto next_iter;
        }
      }
    }
    k++;
next_iter:
    ;
  }

  /* Copy only the small reduced relation coefficients (cols 0..m-2) back into out_pool. */
  for (size_t r = 0; r < n; r++) {
    for (size_t c = 0; c + 1u < m; c++) {
      basis[r * m + c] = fs_bi_clone(out_pool, pool, lbasis[r * m + c]);
      if (basis[r * m + c] == BI_OOM) { rc = FLINT_SOLVE_ERR_OOM; goto done; }
    }
    basis[r * m + (m - 1u)] = BI_ZERO;
  }

done:
  free(mem0);
  free(mem1);
  free(lbasis);
  free(d);
  free(lam);
  return rc;
}

/* Reduce BiPool BigInt h modulo small prime p (2 <= p <= 1000) in [0, p-1]. */
static uint64_t fs_bi_mod_small(BiPool *pool, u64 h, uint64_t p) {
  if (h == BI_ZERO) return 0ULL;
  u64 neg = bi_is_neg(pool, h);
  u64 nlimbs = bi_limb_len(pool, h);
  if (nlimbs == 0ULL) return 0ULL;
  u64 stack_buf[64];
  u64 *limbs = stack_buf;
  if (nlimbs > 64ULL) {
    limbs = (u64 *)malloc((size_t)nlimbs * sizeof(u64));
    if (!limbs) return 0ULL;
  }
  bi_unpack_mag(pool, h, limbs);
  uint64_t rem = 0ULL;
  for (u64 i = nlimbs; i > 0ULL; i--) {
    uint64_t w = limbs[i - 1ULL];
    rem = ((rem << 32) | (w >> 32)) % p;
    rem = ((rem << 32) | (w & 0xFFFFFFFFULL)) % p;
  }
  if (limbs != stack_buf) free(limbs);
  return (neg && rem != 0ULL) ? (p - rem) : rem;
}

static uint64_t fs_mod_pow(uint64_t a, uint64_t e, uint64_t p) {
  uint64_t r = 1ULL;
  a %= p;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) r = (r * a) % p;
    a = (a * a) % p;
    e >>= 1;
  }
  return r;
}

typedef struct {
  uint64_t c[65];
  size_t len; /* deg + 1, 0 means zero */
} FsFpPoly;

static void fs_fp_norm(FsFpPoly *a) {
  while (a->len > 0u && a->c[a->len - 1u] == 0ULL) a->len--;
}

static void fs_fp_make_monic(FsFpPoly *a, uint64_t p) {
  fs_fp_norm(a);
  if (a->len == 0u) return;
  uint64_t inv = fs_mod_pow(a->c[a->len - 1u], p - 2ULL, p);
  for (size_t i = 0; i < a->len; i++) a->c[i] = (a->c[i] * inv) % p;
}

static void fs_fp_divrem(const FsFpPoly *a, const FsFpPoly *b,
                         FsFpPoly *q_out, FsFpPoly *r_out, uint64_t p) {
  FsFpPoly r = *a;
  FsFpPoly q;
  memset(&q, 0, sizeof(q));
  fs_fp_norm(&r);
  if (b->len > 0u && r.len >= b->len) {
    uint64_t inv_lb = fs_mod_pow(b->c[b->len - 1u], p - 2ULL, p);
    q.len = r.len - b->len + 1u;
    for (size_t k = q.len; k > 0u; k--) {
      size_t idx = k - 1u;
      uint64_t top = r.c[idx + b->len - 1u];
      if (top == 0ULL) continue;
      uint64_t qk = (top * inv_lb) % p;
      q.c[idx] = qk;
      for (size_t j = 0; j < b->len; j++) {
        uint64_t sub = (qk * b->c[j]) % p;
        r.c[idx + j] = (r.c[idx + j] + p - sub) % p;
      }
    }
    fs_fp_norm(&q);
    fs_fp_norm(&r);
  }
  if (q_out) *q_out = q;
  if (r_out) *r_out = r;
}

static void fs_fp_gcd(const FsFpPoly *a, const FsFpPoly *b, FsFpPoly *g_out, uint64_t p) {
  FsFpPoly x = *a, y = *b, r;
  fs_fp_norm(&x);
  fs_fp_norm(&y);
  while (y.len > 0u) {
    fs_fp_divrem(&x, &y, NULL, &r, p);
    x = y;
    y = r;
  }
  fs_fp_make_monic(&x, p);
  *g_out = x;
}

static void fs_fp_mulmod(const FsFpPoly *a, const FsFpPoly *b,
                         const FsFpPoly *mod, FsFpPoly *out, uint64_t p) {
  uint64_t tmp[130];
  size_t mlen = (a->len > 0u && b->len > 0u) ? (a->len + b->len - 1u) : 0u;
  memset(tmp, 0, (mlen + 1u) * sizeof(uint64_t));
  for (size_t i = 0; i < a->len; i++) {
    if (a->c[i] == 0ULL) continue;
    for (size_t j = 0; j < b->len; j++) {
      tmp[i + j] = (tmp[i + j] + a->c[i] * b->c[j]) % p;
    }
  }
  uint64_t inv_lm = fs_mod_pow(mod->c[mod->len - 1u], p - 2ULL, p);
  while (mlen >= mod->len) {
    uint64_t top = tmp[mlen - 1u];
    if (top != 0ULL) {
      uint64_t qk = (top * inv_lm) % p;
      size_t sh = mlen - mod->len;
      for (size_t j = 0; j < mod->len; j++) {
        uint64_t sub = (qk * mod->c[j]) % p;
        tmp[sh + j] = (tmp[sh + j] + p - sub) % p;
      }
    }
    mlen--;
  }
  memset(out, 0, sizeof(*out));
  for (size_t i = 0; i < mlen; i++) out->c[i] = tmp[i];
  out->len = mlen;
  fs_fp_norm(out);
}

static void fs_fp_powmod(const FsFpPoly *base, uint64_t e,
                         const FsFpPoly *mod, FsFpPoly *out, uint64_t p) {
  FsFpPoly acc, cur;
  memset(&acc, 0, sizeof(acc));
  acc.c[0] = 1ULL;
  acc.len = 1u;
  fs_fp_divrem(base, mod, NULL, &cur, p);
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) fs_fp_mulmod(&acc, &cur, mod, &acc, p);
    e >>= 1;
    if (e != 0ULL) fs_fp_mulmod(&cur, &cur, mod, &cur, p);
  }
  *out = acc;
}

/* Sound factor-degree filter via Eisenstein's criterion + F_p DDF subset-sum intersection.
 * Returns bitmask of possible proper factor degrees in 1..deg-1 (0ULL => proven irreducible!). */
static uint64_t fs_possible_factor_deg_mask(BiPool *pool, const fmpz_poly_t *M) {
  size_t deg = (size_t)(M->length - 1ULL);
  if (deg <= 1u || deg >= 63u) return ~0ULL;

  /* Check 1: Eisenstein's criterion for small primes. */
  static const uint64_t kPrimes[] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113
  };
  for (size_t pi = 0; pi < sizeof(kPrimes) / sizeof(kPrimes[0]); pi++) {
    uint64_t p = kPrimes[pi];
    if (fs_bi_mod_small(pool, M->coeffs[deg], p) == 0ULL) continue;
    int all_div = 1;
    for (size_t k = 0; k < deg; k++) {
      if (fs_bi_mod_small(pool, M->coeffs[k], p) != 0ULL) {
        all_div = 0;
        break;
      }
    }
    if (all_div && fs_bi_mod_small(pool, M->coeffs[0], p * p) != 0ULL) {
      return 0ULL; /* Proven irreducible by Eisenstein's criterion! */
    }
  }

  /* Check 2: Distinct-Degree Factorization mod p for up to 6 good primes. */
  uint64_t proper_bits = ((1ULL << deg) - 1ULL) ^ 1ULL;
  uint64_t allowed = proper_bits | 1ULL | (1ULL << deg);
  int good_primes = 0;

  for (size_t pi = 0; pi < sizeof(kPrimes) / sizeof(kPrimes[0]) && good_primes < 6; pi++) {
    uint64_t p = kPrimes[pi];
    if (fs_bi_mod_small(pool, M->coeffs[deg], p) == 0ULL) continue;
    FsFpPoly f, df, g;
    memset(&f, 0, sizeof(f));
    memset(&df, 0, sizeof(df));
    for (size_t k = 0; k <= deg; k++) f.c[k] = fs_bi_mod_small(pool, M->coeffs[k], p);
    f.len = deg + 1u;
    fs_fp_make_monic(&f, p);
    for (size_t k = 1u; k <= deg; k++) df.c[k - 1u] = (f.c[k] * (uint64_t)k) % p;
    df.len = deg;
    fs_fp_norm(&df);
    fs_fp_gcd(&f, &df, &g, p);
    if (g.len > 1u) continue; /* ramified prime (not squarefree mod p) */

    good_primes++;
    FsFpPoly h, f_rem, poly_x;
    memset(&poly_x, 0, sizeof(poly_x));
    poly_x.c[1] = 1ULL;
    poly_x.len = 2u;
    h = poly_x;
    f_rem = f;

    uint64_t mask_p = 1ULL;
    size_t k = 1u;
    while (f_rem.len > 1u && (f_rem.len - 1u) >= 2u * k) {
      fs_fp_powmod(&h, p, &f_rem, &h, p);
      FsFpPoly diff = h;
      if (diff.len < 2u) diff.len = 2u;
      diff.c[1] = (diff.c[1] + p - 1ULL) % p;
      fs_fp_norm(&diff);
      fs_fp_gcd(&diff, &f_rem, &g, p);
      if (g.len > 1u) {
        size_t cnt = (g.len - 1u) / k;
        for (size_t c = 0; c < cnt; c++) mask_p |= (mask_p << k);
        fs_fp_divrem(&f_rem, &g, &f_rem, NULL, p);
        fs_fp_divrem(&h, &f_rem, NULL, &h, p);
      }
      k++;
    }
    if (f_rem.len > 1u) {
      size_t rdeg = f_rem.len - 1u;
      mask_p |= (mask_p << rdeg);
    }
    allowed &= mask_p;
    if ((allowed & proper_bits) == 0ULL) return 0ULL; /* Proven irreducible! */
  }
  return allowed & proper_bits;
}

/* Try to replace nf->minpoly with its exact irreducible factor of degree <= max_search_deg. */
int fs_nf_shrink_minpoly(FsEnv *e, FsNf *nf, size_t max_search_deg) {
  if (nf->minpoly.length <= 2ULL) return FLINT_SOLVE_OK;

  /* Fast irreducibility / factor-degree filter BEFORE any Arb or LLL work! */
  uint64_t deg_mask = fs_possible_factor_deg_mask(&e->pool, &nf->minpoly);
  if (deg_mask == 0ULL) return FLINT_SOLVE_OK;

  /* Step 1: Verified qqbar_simplify_poly (rational roots & even-poly quadratics). */
  int rc = fs_nf_ensure_enc(e, nf, QQBAR_DEFAULT_PREC);
  if (rc != FLINT_SOLVE_OK) return rc;
  {
    qqbar_t qtmp;
    qqbar_init(&qtmp);
    if (fmpz_poly_set(&e->arena, &qtmp.poly, &nf->minpoly) != 1ULL) {
      return FLINT_SOLVE_ERR_OOM;
    }
    acb_set(&qtmp.enclosure, &nf->enc);
    if (qqbar_simplify_poly(&e->qctx, &qtmp) == 1ULL &&
        qtmp.poly.length >= 2ULL && qtmp.poly.length < nf->minpoly.length) {
      nf->minpoly = qtmp.poly;
      acb_set(&nf->enc, &qtmp.enclosure);
      nf->has_enc = 1;
      if (nf->minpoly.length == 2ULL) {
        if (qqbar_get_fmpq(&e->qctx, &nf->lo, &qtmp) != 1ULL) return FLINT_SOLVE_ERR_OOM;
        nf->hi = nf->lo;
        return FLINT_SOLVE_OK;
      }
      deg_mask = fs_possible_factor_deg_mask(&e->pool, &nf->minpoly);
      if (deg_mask == 0ULL) return FLINT_SOLVE_OK;
    }
  }

  /* Step 2: Exact de Weger LLL algebraic relation search certified via fmpz_poly_divexact. */
  size_t cur_deg = (size_t)(nf->minpoly.length - 1ULL);
  if (cur_deg <= 1u) return FLINT_SOLVE_OK;
  size_t lim = (max_search_deg < cur_deg - 1u) ? max_search_deg : (cur_deg - 1u);
  if (lim < 1u) return FLINT_SOLVE_OK;

  u64 hbits = fs_poly_max_bits(&e->pool, &nf->minpoly) + 16ULL;
  for (size_t d = 1u; d <= lim; d++) {
    if (d < 63u && ((deg_mask >> d) & 1ULL) == 0ULL) continue;
    ulong B = (ulong)((2u * d + 1u) * (d + (size_t)hbits + 8u) + 64u);
    if (B < 160ULL) B = 160ULL;
    if (B > 2048ULL) B = 2048ULL;

    rc = fs_nf_ensure_enc(e, nf, B + 64ULL);
    if (rc != FLINT_SOLVE_OK) return rc;

    ulong wp = B + 96ULL;
    if (wp > ARB_PREC_MAX) wp = ARB_PREC_MAX;

    size_t n = d + 1u;
    size_t m = d + 2u;
    u64 *basis = (u64 *)calloc(n * m, sizeof(u64));
    arb_t *pows = (arb_t *)calloc(n, sizeof(arb_t));
    if (!basis || !pows) {
      free(basis);
      free(pows);
      return FLINT_SOLVE_ERR_OOM;
    }

    int ok_pows = (arb_set_fmpz(&pows[0], BI_ONE) == 1ULL);
    for (size_t j = 1u; j < n && ok_pows; j++) {
      if (j == 1u) {
        arb_set(&pows[1], &nf->enc.real);
      } else {
        ok_pows = (arb_mul(&e->arb, &pows[j], &pows[j - 1u], &nf->enc.real, wp) == 1ULL);
      }
    }
    if (!ok_pows) {
      free(basis);
      free(pows);
      return FLINT_SOLVE_ERR_OOM;
    }

    for (size_t r = 0; r < n; r++) {
      for (size_t c = 0; c < n; c++) basis[r * m + c] = (r == c) ? BI_ONE : BI_ZERO;
      rc = fs_arf_round_2exp(&e->pool, &pows[r].mid, B, &basis[r * m + n]);
      if (rc != FLINT_SOLVE_OK) {
        free(basis);
        free(pows);
        return rc;
      }
    }
    free(pows);

    rc = fs_lll_integer(&e->pool, basis, n, m);
    if (rc != FLINT_SOLVE_OK) {
      free(basis);
      return rc;
    }

    int found = 0;
    u64 saved_top = e->arena.top;
    fmpz_poly_t cand;
    memset(&cand, 0, sizeof(cand));
    for (size_t r = 0; r < n && !found; r++) {
      e->arena.top = saved_top;
      memset(&cand, 0, sizeof(cand));
      if (fmpz_poly_fit_length(&e->arena, &cand, (u64)n) != 1ULL) {
        free(basis);
        return FLINT_SOLVE_ERR_OOM;
      }
      for (size_t j = 0; j < n; j++) cand.coeffs[j] = basis[r * m + j];
      cand.length = (u64)n;
      fmpz_poly_normalise(&cand);
      if (cand.length < 2ULL || cand.length >= nf->minpoly.length) continue;
      if (fmpz_poly_primitive_part(&e->poly, &cand, &cand) != 1ULL) continue;

      if (qqbar_verify_factor_div(&e->qctx, &nf->minpoly, &cand, &nf->enc, wp) == 1ULL) {
        /* 100% algebraically certified factor dividing minpoly with nonzero cofactor at theta! */
        u64 clen = cand.length;
        if (nf->minpoly.alloc >= clen) {
          for (u64 j = 0ULL; j < clen; j++) nf->minpoly.coeffs[j] = cand.coeffs[j];
          nf->minpoly.length = clen;
          e->arena.top = saved_top;
        } else {
          u64 *cbuf = (u64 *)malloc((size_t)clen * sizeof(u64));
          if (!cbuf) {
            free(basis);
            return FLINT_SOLVE_ERR_OOM;
          }
          for (u64 j = 0ULL; j < clen; j++) cbuf[j] = cand.coeffs[j];
          e->arena.top = saved_top;
          nf->minpoly.coeffs = NULL;
          nf->minpoly.length = 0ULL;
          nf->minpoly.alloc = 0ULL;
          if (fmpz_poly_fit_length(&e->arena, &nf->minpoly, clen) != 1ULL) {
            free(cbuf);
            free(basis);
            return FLINT_SOLVE_ERR_OOM;
          }
          for (u64 j = 0ULL; j < clen; j++) nf->minpoly.coeffs[j] = cbuf[j];
          nf->minpoly.length = clen;
          free(cbuf);
        }
        if (clen == 2ULL) {
          u64 n0 = bi_neg(&e->pool, nf->minpoly.coeffs[0ULL]);
          if (n0 == BI_OOM ||
              br_normalize(&e->pool, &nf->lo, n0, nf->minpoly.coeffs[1ULL]) != 1ULL) {
            free(basis);
            return FLINT_SOLVE_ERR_OOM;
          }
          nf->hi = nf->lo;
        }
        nf->has_enc = 0;
        found = 1;
      }
    }
    free(basis);
    if (found) break; /* smallest degree factor is guaranteed minimal */
  }
  return FLINT_SOLVE_OK;
}

/* Evaluate univariate fmpz_poly_t M(B(t)) mod Mod(t) in Q[t]/(Mod(t)); returns 1 iff == 0. */
static int fs_check_poly_root_mod(FsEnv *e, const fmpz_poly_t *M,
                                  const fmpq_poly_t *B, const fmpq_poly_t *Mod, int *is_zero_out) {
  u64 saved_top = e->arena.top;
  fmpq_poly_t acc, cpoly;
  memset(&acc, 0, sizeof(acc));
  memset(&cpoly, 0, sizeof(cpoly));
  acc.den = BI_ONE;
  cpoly.den = BI_ONE;

  for (u64 idx = M->length; idx > 0ULL; idx--) {
    u64 k = idx - 1ULL;
    if (acc.length > 0ULL) {
      if (fmpq_poly_mul(&e->poly, &acc, &acc, B) != 1ULL ||
          fmpq_poly_rem(&e->poly, &acc, &acc, Mod) != 1ULL) {
        e->arena.top = saved_top;
        return FLINT_SOLVE_ERR_OOM;
      }
    }
    if (M->coeffs[k] != BI_ZERO) {
      if (fmpq_poly_fit_length(&e->arena, &cpoly, 1ULL) != 1ULL) {
        e->arena.top = saved_top;
        return FLINT_SOLVE_ERR_OOM;
      }
      cpoly.coeffs[0ULL] = M->coeffs[k];
      cpoly.den = BI_ONE;
      cpoly.length = 1ULL;
      if (fmpq_poly_add(&e->poly, &acc, &acc, &cpoly) != 1ULL) {
        e->arena.top = saved_top;
        return FLINT_SOLVE_ERR_OOM;
      }
    }
  }
  *is_zero_out = (acc.length == 0ULL) ? 1 : 0;
  e->arena.top = saved_top;
  return FLINT_SOLVE_OK;
}

/* Check whether target_val(theta_in) lies in [tgt->lo, tgt->hi] (exact certification). */
static int fs_certify_embed_in_bracket(FsEnv *e, FsNf *base, const fmpq_poly_t *embed,
                                       const FsNf *tgt, int *ok_out) {
  u64 saved_top = e->arena.top;
  fmpq_poly_t cpoly, diff;
  memset(&cpoly, 0, sizeof(cpoly));
  memset(&diff, 0, sizeof(diff));
  cpoly.den = BI_ONE;
  diff.den = BI_ONE;

  if (fmpq_poly_fit_length(&e->arena, &cpoly, 1ULL) != 1ULL) {
    e->arena.top = saved_top;
    return FLINT_SOLVE_ERR_OOM;
  }

  /* Check embed(theta) - tgt->lo >= 0 */
  cpoly.coeffs[0ULL] = tgt->lo.num;
  cpoly.den = tgt->lo.den;
  cpoly.length = (tgt->lo.num == BI_ZERO) ? 0ULL : 1ULL;
  if (fmpq_poly_sub(&e->poly, &diff, embed, &cpoly) != 1ULL) {
    e->arena.top = saved_top;
    return FLINT_SOLVE_ERR_OOM;
  }
  int s_lo = 0;
  int rc = fs_nf_eval_sign_poly(e, base, &diff, &s_lo);
  if (rc != FLINT_SOLVE_OK) {
    e->arena.top = saved_top;
    return rc;
  }
  if (br_cmp(&e->pool, &tgt->lo, &tgt->hi) == 0) {
    e->arena.top = saved_top;
    *ok_out = (s_lo == 0) ? 1 : 0;
    return FLINT_SOLVE_OK;
  }
  if (s_lo < 0) {
    e->arena.top = saved_top;
    *ok_out = 0;
    return FLINT_SOLVE_OK;
  }

  /* Check tgt->hi - embed(theta) >= 0 */
  cpoly.coeffs[0ULL] = tgt->hi.num;
  cpoly.den = tgt->hi.den;
  cpoly.length = (tgt->hi.num == BI_ZERO) ? 0ULL : 1ULL;
  if (fmpq_poly_sub(&e->poly, &diff, &cpoly, embed) != 1ULL) {
    e->arena.top = saved_top;
    return FLINT_SOLVE_ERR_OOM;
  }
  int s_hi = 0;
  rc = fs_nf_eval_sign_poly(e, base, &diff, &s_hi);
  e->arena.top = saved_top;
  if (rc != FLINT_SOLVE_OK) return rc;
  *ok_out = (s_hi >= 0) ? 1 : 0;
  return FLINT_SOLVE_OK;
}

/* Test whether tgt in Q(base): if so, return certified polynomial embed_out with tgt = embed(base). */
static int fs_nf_express_in_field(FsEnv *e, FsNf *base, FsNf *tgt,
                                  fmpq_poly_t *embed_out, int *found_out) {
  *found_out = 0;
  size_t mdeg = (size_t)(base->minpoly.length - 1ULL);
  size_t ndeg = (size_t)(tgt->minpoly.length - 1ULL);
  if (ndeg > mdeg) return FLINT_SOLVE_OK;
  if (mdeg % ndeg != 0u) return FLINT_SOLVE_OK;

  u64 hbits = fs_poly_max_bits(&e->pool, &base->minpoly)
              + fs_poly_max_bits(&e->pool, &tgt->minpoly) + 24ULL;
  ulong B = (ulong)((2u * mdeg + 2u) * (mdeg + (size_t)hbits + 8u) + 96u);
  if (B < 256ULL) B = 256ULL;
  if (B > 2048ULL) B = 2048ULL;

  int rc = fs_nf_ensure_enc(e, base, B + 64ULL);
  if (rc != FLINT_SOLVE_OK) return rc;
  rc = fs_nf_ensure_enc(e, tgt, B + 64ULL);
  if (rc != FLINT_SOLVE_OK) return rc;

  ulong wp = B + 96ULL;
  if (wp > ARB_PREC_MAX) wp = ARB_PREC_MAX;

  size_t n = mdeg + 1u; /* basis vectors: 1, alpha, ..., alpha^{m-1}, beta */
  size_t cols = n + 1u;
  u64 *basis = (u64 *)calloc(n * cols, sizeof(u64));
  arb_t *vals = (arb_t *)calloc(n, sizeof(arb_t));
  if (!basis || !vals) {
    free(basis);
    free(vals);
    return FLINT_SOLVE_ERR_OOM;
  }

  int ok = (arb_set_fmpz(&vals[0], BI_ONE) == 1ULL);
  for (size_t j = 1u; j < mdeg && ok; j++) {
    if (j == 1u) arb_set(&vals[1], &base->enc.real);
    else ok = (arb_mul(&e->arb, &vals[j], &vals[j - 1u], &base->enc.real, wp) == 1ULL);
  }
  arb_set(&vals[mdeg], &tgt->enc.real);
  if (!ok) {
    free(basis);
    free(vals);
    return FLINT_SOLVE_ERR_OOM;
  }
  for (size_t r = 0; r < n; r++) {
    for (size_t c = 0; c < n; c++) basis[r * cols + c] = (r == c) ? BI_ONE : BI_ZERO;
    rc = fs_arf_round_2exp(&e->pool, &vals[r].mid, B, &basis[r * cols + n]);
    if (rc != FLINT_SOLVE_OK) {
      free(basis);
      free(vals);
      return rc;
    }
  }
  free(vals);

  rc = fs_lll_integer(&e->pool, basis, n, cols);
  if (rc != FLINT_SOLVE_OK) {
    free(basis);
    return rc;
  }

  fmpq_poly_t mod_q;
  rc = fs_fmpz_poly_to_fmpq(e, &base->minpoly, &mod_q);
  if (rc != FLINT_SOLVE_OK) {
    free(basis);
    return rc;
  }

  for (size_t r = 0; r < n; r++) {
    u64 qcoeff = basis[r * cols + mdeg];
    if (qcoeff == BI_ZERO) continue;
    /* Relation: sum_{j=0}^{m-1} c_j * alpha^j + qcoeff * beta == 0 => beta = (-c_j) / qcoeff */
    fmpq_poly_t cand;
    memset(&cand, 0, sizeof(cand));
    if (fmpq_poly_fit_length(&e->arena, &cand, (u64)mdeg) != 1ULL) {
      free(basis);
      return FLINT_SOLVE_ERR_OOM;
    }
    for (size_t j = 0; j < mdeg; j++) {
      u64 nc = bi_neg(&e->pool, basis[r * cols + j]);
      if (nc == BI_OOM) {
        free(basis);
        return FLINT_SOLVE_ERR_OOM;
      }
      cand.coeffs[j] = nc;
    }
    cand.den = qcoeff;
    cand.length = (u64)mdeg;
    if (fmpq_poly_canonicalise(&e->pool, &cand) != 1ULL) continue;

    int is_root = 0;
    rc = fs_check_poly_root_mod(e, &tgt->minpoly, &cand, &mod_q, &is_root);
    if (rc != FLINT_SOLVE_OK) {
      free(basis);
      return rc;
    }
    if (!is_root) continue;

    int in_br = 0;
    u64 len_before = base->minpoly.length;
    rc = fs_certify_embed_in_bracket(e, base, &cand, tgt, &in_br);
    if (rc != FLINT_SOLVE_OK) {
      free(basis);
      return rc;
    }
    if (base->minpoly.length != len_before) {
      rc = fs_fmpz_poly_to_fmpq(e, &base->minpoly, &mod_q);
      if (rc != FLINT_SOLVE_OK) {
        free(basis);
        return rc;
      }
      if (fmpq_poly_rem(&e->poly, &cand, &cand, &mod_q) != 1ULL) {
        free(basis);
        return FLINT_SOLVE_ERR_OOM;
      }
    }
    if (in_br) {
      *embed_out = cand;
      *found_out = 1;
      break;
    }
  }
  free(basis);
  return FLINT_SOLVE_OK;
}

/* ============================================================================
 * 7. D5 Polynomial GCD in (Q[t]/(M(t)))[y] for Primitive Element Embeddings
 * ============================================================================ */

typedef struct {
  fmpq_poly_t c[FLINT_SOLVE_MAX_DEG + 1u];
  size_t len; /* deg_y + 1, 0 means zero poly */
} FsKPoly;

static void fs_kpoly_zero(FsKPoly *p) {
  memset(p, 0, sizeof(*p));
  for (size_t i = 0; i <= FLINT_SOLVE_MAX_DEG; i++) p->c[i].den = BI_ONE;
}

static void fs_kpoly_norm(FsKPoly *p) {
  while (p->len > 0u && p->c[p->len - 1u].length == 0ULL) p->len--;
}

/* Build V(y) = M_a(t - k * y) in (Q[t]/(Mod(t)))[y]. */
static int fs_build_shifted_poly(FsEnv *e, const fmpz_poly_t *ma, int64_t k_val,
                                 const fmpq_poly_t *mod_q, FsKPoly *out) {
  fs_kpoly_zero(out);
  /* lin(y) = t + (-k)*y */
  FsKPoly lin, tmp;
  fs_kpoly_zero(&lin);
  if (fmpq_poly_fit_length(&e->arena, &lin.c[0], 2ULL) != 1ULL ||
      fmpq_poly_fit_length(&e->arena, &lin.c[1], 1ULL) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  lin.c[0].coeffs[0ULL] = BI_ZERO;
  lin.c[0].coeffs[1ULL] = BI_ONE;
  lin.c[0].den = BI_ONE;
  lin.c[0].length = 2ULL;
  if (fmpq_poly_rem(&e->poly, &lin.c[0], &lin.c[0], mod_q) != 1ULL) return FLINT_SOLVE_ERR_OOM;

  u64 nkh = bi_from_i64(&e->pool, -k_val);
  if (nkh == BI_OOM) return FLINT_SOLVE_ERR_OOM;
  lin.c[1].coeffs[0ULL] = nkh;
  lin.c[1].den = BI_ONE;
  lin.c[1].length = (nkh == BI_ZERO) ? 0ULL : 1ULL;
  lin.len = 2u;
  fs_kpoly_norm(&lin);

  /* Horner evaluation of ma(lin(y)) */
  for (u64 idx = ma->length; idx > 0ULL; idx--) {
    u64 j = idx - 1ULL;
    if (out->len > 0u) {
      fs_kpoly_zero(&tmp);
      for (size_t a = 0; a < out->len; a++) {
        if (out->c[a].length == 0ULL) continue;
        for (size_t b = 0; b < lin.len; b++) {
          if (lin.c[b].length == 0ULL) continue;
          fmpq_poly_t prod;
          memset(&prod, 0, sizeof(prod));
          prod.den = BI_ONE;
          if (fmpq_poly_mul(&e->poly, &prod, &out->c[a], &lin.c[b]) != 1ULL ||
              fmpq_poly_rem(&e->poly, &prod, &prod, mod_q) != 1ULL ||
              fmpq_poly_add(&e->poly, &tmp.c[a + b], &tmp.c[a + b], &prod) != 1ULL ||
              fmpq_poly_rem(&e->poly, &tmp.c[a + b], &tmp.c[a + b], mod_q) != 1ULL) {
            return FLINT_SOLVE_ERR_OOM;
          }
        }
      }
      tmp.len = out->len + lin.len - 1u;
      fs_kpoly_norm(&tmp);
      *out = tmp;
    }
    if (ma->coeffs[j] != BI_ZERO) {
      fmpq_poly_t cp;
      memset(&cp, 0, sizeof(cp));
      if (fmpq_poly_fit_length(&e->arena, &cp, 1ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
      cp.coeffs[0ULL] = ma->coeffs[j];
      cp.den = BI_ONE;
      cp.length = 1ULL;
      if (fmpq_poly_add(&e->poly, &out->c[0], &out->c[0], &cp) != 1ULL ||
          fmpq_poly_rem(&e->poly, &out->c[0], &out->c[0], mod_q) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
      if (out->len == 0u) out->len = 1u;
      fs_kpoly_norm(out);
    }
  }
  return FLINT_SOLVE_OK;
}

/* Make p monic in (Q[t]/(Mod))[y], or trigger D5 split of nf->minpoly (sets *did_split = 1). */
static int fs_kpoly_make_monic_d5(FsEnv *e, FsNf *nf, const fmpq_poly_t *mod_q,
                                  FsKPoly *p, int *did_split) {
  *did_split = 0;
  fs_kpoly_norm(p);
  while (p->len > 0u) {
    fmpq_poly_t lc;
    memset(&lc, 0, sizeof(lc));
    lc.den = BI_ONE;
    if (fmpq_poly_rem(&e->poly, &lc, &p->c[p->len - 1u], mod_q) != 1ULL) {
      return FLINT_SOLVE_ERR_OOM;
    }
    if (lc.length == 0ULL) {
      p->c[p->len - 1u] = lc;
      p->len--;
      continue;
    }
    fmpq_poly_t g;
    memset(&g, 0, sizeof(g));
    g.den = BI_ONE;
    if (fmpq_poly_gcd(&e->poly, &g, &lc, mod_q) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    if (g.length > 1ULL && g.length < mod_q->length) {
      /* D5 split! Choose unique factor of nf->minpoly containing [lo, hi]. */
      fmpz_poly_t gz, cof;
      memset(&gz, 0, sizeof(gz));
      memset(&cof, 0, sizeof(cof));
      if (qqbar_fmpq_poly_to_sqfree_z(&e->poly, &gz, &g) != 1ULL ||
          fmpz_poly_divexact(&e->poly, &cof, &nf->minpoly, &gz) != 1ULL ||
          fmpz_poly_primitive_part(&e->poly, &cof, &cof) != 1ULL) {
        return FLINT_SOLVE_ERR_OOM;
      }
      BigRat tmp;
      i64 sl = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &gz, &nf->lo);
      i64 sh = qqbar_eval_zpoly_sgn(&e->pool, &tmp, &gz, &nf->hi);
      if (sl == -2 || sh == -2) return FLINT_SOLVE_ERR_OOM;
      int use_g = (sl == 0 || sh == 0 || sl != sh);
      nf->minpoly = use_g ? gz : cof;
      nf->has_enc = 0;
      if (nf->minpoly.length == 2ULL) {
        u64 n0 = bi_neg(&e->pool, nf->minpoly.coeffs[0ULL]);
        if (n0 == BI_OOM ||
            br_normalize(&e->pool, &nf->lo, n0, nf->minpoly.coeffs[1ULL]) != 1ULL) {
          return FLINT_SOLVE_ERR_OOM;
        }
        nf->hi = nf->lo;
      }
      *did_split = 1;
      return FLINT_SOLVE_OK;
    }
    fmpq_poly_t inv_lc;
    memset(&inv_lc, 0, sizeof(inv_lc));
    inv_lc.den = BI_ONE;
    if (fmpq_poly_invmod(&e->poly, &inv_lc, &lc, mod_q) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    for (size_t i = 0; i < p->len; i++) {
      if (p->c[i].length > 0ULL) {
        if (fmpq_poly_mul(&e->poly, &p->c[i], &p->c[i], &inv_lc) != 1ULL ||
            fmpq_poly_rem(&e->poly, &p->c[i], &p->c[i], mod_q) != 1ULL) {
          return FLINT_SOLVE_ERR_OOM;
        }
      }
    }
    fs_kpoly_norm(p);
    return FLINT_SOLVE_OK;
  }
  return FLINT_SOLVE_OK;
}

/* Compute monic G(y) = gcd(M_b(y), M_a(t - k*y)) over Q[t]/(nf->minpoly) with D5 splitting. */
static int fs_d5_join_gcd(FsEnv *e, FsNf *nf, const fmpz_poly_t *ma, const fmpz_poly_t *mb,
                          int64_t k_val, FsKPoly *g_out) {
  for (int restarts = 0; restarts <= (int)FLINT_SOLVE_MAX_DEG + 4; restarts++) {
    fmpq_poly_t mod_q;
    int rc = fs_fmpz_poly_to_fmpq(e, &nf->minpoly, &mod_q);
    if (rc != FLINT_SOLVE_OK) return rc;

    FsKPoly u, v;
    fs_kpoly_zero(&u);
    for (u64 i = 0ULL; i < mb->length; i++) {
      if (mb->coeffs[i] != BI_ZERO) {
        if (fmpq_poly_fit_length(&e->arena, &u.c[i], 1ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
        u.c[i].coeffs[0ULL] = mb->coeffs[i];
        u.c[i].den = BI_ONE;
        u.c[i].length = 1ULL;
      }
    }
    u.len = (size_t)mb->length;
    fs_kpoly_norm(&u);

    rc = fs_build_shifted_poly(e, ma, k_val, &mod_q, &v);
    if (rc != FLINT_SOLVE_OK) return rc;

    int split = 0;
    rc = fs_kpoly_make_monic_d5(e, nf, &mod_q, &u, &split);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (split) continue;
    rc = fs_kpoly_make_monic_d5(e, nf, &mod_q, &v, &split);
    if (rc != FLINT_SOLVE_OK) return rc;
    if (split) continue;

    while (v.len > 0u) {
      while (u.len >= v.len && u.len > 0u) {
        size_t shift = u.len - v.len;
        fmpq_poly_t qcoef = u.c[u.len - 1u];
        for (size_t i = 0; i < v.len; i++) {
          if (v.c[i].length > 0ULL) {
            fmpq_poly_t prod;
            memset(&prod, 0, sizeof(prod));
            prod.den = BI_ONE;
            if (fmpq_poly_mul(&e->poly, &prod, &qcoef, &v.c[i]) != 1ULL ||
                fmpq_poly_rem(&e->poly, &prod, &prod, &mod_q) != 1ULL ||
                fmpq_poly_sub(&e->poly, &u.c[shift + i], &u.c[shift + i], &prod) != 1ULL ||
                fmpq_poly_rem(&e->poly, &u.c[shift + i], &u.c[shift + i], &mod_q) != 1ULL) {
              return FLINT_SOLVE_ERR_OOM;
            }
          }
        }
        fs_kpoly_norm(&u);
      }
      rc = fs_kpoly_make_monic_d5(e, nf, &mod_q, &u, &split);
      if (rc != FLINT_SOLVE_OK) return rc;
      if (split) break;
      FsKPoly sw = u;
      u = v;
      v = sw;
    }
    if (split) continue;
    *g_out = u;
    return FLINT_SOLVE_OK;
  }
  return FLINT_SOLVE_ERR_OOM;
}

static size_t fs_gcd_size(size_t a, size_t b) {
  while (b != 0u) {
    size_t t = a % b;
    a = b;
    b = t;
  }
  return a;
}

static int fs_export_poly_coeffs(FsEnv *e, const fmpq_poly_t *p, size_t deg,
                                 FlintBigRat **arr_out) {
  FlintBigRat *arr = (FlintBigRat *)calloc(deg, sizeof(FlintBigRat));
  if (!arr) return FLINT_SOLVE_ERR_OOM;
  for (size_t i = 0; i < deg; i++) {
    BigRat br;
    int rc = fs_fmpq_poly_coeff_br(&e->pool, p, i, &br);
    if (rc == FLINT_SOLVE_OK) rc = fs_br_to_flint(&e->pool, &br, &arr[i]);
    if (rc != FLINT_SOLVE_OK) {
      for (size_t j = 0; j < deg; j++) fs_bigrat_clear(&arr[j]);
      free(arr);
      return rc;
    }
  }
  *arr_out = arr;
  return FLINT_SOLVE_OK;
}

/* Isolate exact IVT bracket [lo, hi] for real algebraic number q (whose poly is squarefree). */
static int fs_qqbar_to_fsnf(FsEnv *e, const qqbar_t *q, FsNf *out) {
  memset(out, 0, sizeof(*out));
  if (fmpz_poly_set(&e->arena, &out->minpoly, &q->poly) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  acb_set(&out->enc, &q->enclosure);
  out->has_enc = 1;
  if (q->poly.length == 2ULL) {
    if (qqbar_get_fmpq(&e->qctx, &out->lo, q) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    out->hi = out->lo;
    return FLINT_SOLVE_OK;
  }
  size_t deg = (size_t)(q->poly.length - 1ULL);
  qqbar_t *roots = (qqbar_t *)calloc(deg, sizeof(qqbar_t));
  QqbarIsoInterval *ivals = (QqbarIsoInterval *)calloc(deg, sizeof(QqbarIsoInterval));
  if (!roots || !ivals) {
    free(roots);
    free(ivals);
    return FLINT_SOLVE_ERR_OOM;
  }
  ulong nr = qqbar_roots_fmpz_poly_real_cert(&e->qctx, roots, ivals, &q->poly);
  if (nr == QQBAR_ERR_COUNT) {
    free(roots);
    free(ivals);
    return FLINT_SOLVE_ERR_OOM;
  }
  int matched = 0;
  for (ulong i = 0ULL; i < nr; i++) {
    i64 eq = qqbar_equal_cert(&e->qctx, q, &roots[i]);
    if (eq == -2) {
      free(roots);
      free(ivals);
      return FLINT_SOLVE_ERR_OOM;
    }
    if (eq == 1) {
      out->lo = ivals[i].lo;
      out->hi = ivals[i].hi;
      if (roots[i].poly.length == 2ULL) {
        if (qqbar_get_fmpq(&e->qctx, &out->lo, &roots[i]) != 1ULL) {
          free(roots);
          free(ivals);
          return FLINT_SOLVE_ERR_OOM;
        }
        out->hi = out->lo;
        out->minpoly = roots[i].poly;
      } else if (roots[i].poly.length < out->minpoly.length) {
        out->minpoly = roots[i].poly;
      }
      acb_set(&out->enc, &roots[i].enclosure);
      matched = 1;
      break;
    }
  }
  free(roots);
  free(ivals);
  return matched ? FLINT_SOLVE_OK : FLINT_SOLVE_ERR_OOM;
}

static int fs_nf_join_impl(FsEnv *e, const FlintNfField *a, const FlintNfField *b,
                           FlintNfJoinOut *out) {
  FsNf fa, fb;
  int rc = fs_nf_parse_field(e, a, 0, &fa);
  if (rc != FLINT_SOLVE_OK) return (rc == FLINT_SOLVE_REJECT) ? FLINT_SOLVE_ERR_INPUT : rc;
  rc = fs_nf_parse_field(e, b, 0, &fb);
  if (rc != FLINT_SOLVE_OK) return (rc == FLINT_SOLVE_REJECT) ? FLINT_SOLVE_ERR_INPUT : rc;

  /* D5/LLL shrink both inputs to their exact minimal polynomials first! */
  rc = fs_nf_shrink_minpoly(e, &fa, FLINT_SOLVE_MAX_DEG);
  if (rc != FLINT_SOLVE_OK) return rc;
  rc = fs_nf_shrink_minpoly(e, &fb, FLINT_SOLVE_MAX_DEG);
  if (rc != FLINT_SOLVE_OK) return rc;

  size_t m = (size_t)(fa.minpoly.length - 1ULL);
  size_t n = (size_t)(fb.minpoly.length - 1ULL);

  /* Helper polynomials: t (identity embedding) and constant rational embedding. */
  fmpq_poly_t poly_t;
  memset(&poly_t, 0, sizeof(poly_t));
  if (fmpq_poly_fit_length(&e->arena, &poly_t, 2ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
  poly_t.coeffs[0ULL] = BI_ZERO;
  poly_t.coeffs[1ULL] = BI_ONE;
  poly_t.den = BI_ONE;
  poly_t.length = 2ULL;

  /* Case 1: alpha in Q (m == 1) -> joined = fb */
  if (m == 1u) {
    fmpq_poly_t emb_a, emb_b;
    memset(&emb_a, 0, sizeof(emb_a));
    if (fmpq_poly_fit_length(&e->arena, &emb_a, 1ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    emb_a.coeffs[0ULL] = fa.lo.num;
    emb_a.den = fa.lo.den;
    emb_a.length = (fa.lo.num == BI_ZERO) ? 0ULL : 1ULL;
    if (n == 1u) {
      memset(&emb_b, 0, sizeof(emb_b));
      if (fmpq_poly_fit_length(&e->arena, &emb_b, 1ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
      emb_b.coeffs[0ULL] = fb.lo.num;
      emb_b.den = fb.lo.den;
      emb_b.length = (fb.lo.num == BI_ZERO) ? 0ULL : 1ULL;
    } else {
      emb_b = poly_t;
    }
    rc = fs_nf_ensure_enc(e, &fb, QQBAR_DEFAULT_PREC);
    if (rc == FLINT_SOLVE_OK) rc = fs_nf_export_field(e, &fb, &out->joined);
    if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_a, n, &out->a_in_joined);
    if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_b, n, &out->b_in_joined);
    return rc;
  }

  /* Case 2: beta in Q (n == 1) -> joined = fa */
  if (n == 1u) {
    fmpq_poly_t emb_b;
    memset(&emb_b, 0, sizeof(emb_b));
    if (fmpq_poly_fit_length(&e->arena, &emb_b, 1ULL) != 1ULL) return FLINT_SOLVE_ERR_OOM;
    emb_b.coeffs[0ULL] = fb.lo.num;
    emb_b.den = fb.lo.den;
    emb_b.length = (fb.lo.num == BI_ZERO) ? 0ULL : 1ULL;
    rc = fs_nf_ensure_enc(e, &fa, QQBAR_DEFAULT_PREC);
    if (rc == FLINT_SOLVE_OK) rc = fs_nf_export_field(e, &fa, &out->joined);
    if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &poly_t, m, &out->a_in_joined);
    if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_b, m, &out->b_in_joined);
    return rc;
  }

  /* Case 3: beta in Q(alpha) (collapses Q(sqrt(2)) v Q(+-sqrt(2)), Q(sqrt(2),sqrt(3)) v Q(sqrt(2)), etc.) */
  {
    fmpq_poly_t b_in_a;
    int found = 0;
    rc = fs_nf_express_in_field(e, &fa, &fb, &b_in_a, &found);
    if (rc != FLINT_SOLVE_OK) return rc;
    m = (size_t)(fa.minpoly.length - 1ULL);
    if (found) {
      fmpq_poly_t mod_q, emb_a, emb_b;
      memset(&emb_a, 0, sizeof(emb_a));
      memset(&emb_b, 0, sizeof(emb_b));
      emb_a.den = BI_ONE;
      emb_b.den = BI_ONE;
      rc = fs_fmpz_poly_to_fmpq(e, &fa.minpoly, &mod_q);
      if (rc == FLINT_SOLVE_OK &&
          (fmpq_poly_rem(&e->poly, &emb_a, &poly_t, &mod_q) != 1ULL ||
           fmpq_poly_rem(&e->poly, &emb_b, &b_in_a, &mod_q) != 1ULL)) {
        rc = FLINT_SOLVE_ERR_OOM;
      }
      if (rc == FLINT_SOLVE_OK) rc = fs_nf_ensure_enc(e, &fa, QQBAR_DEFAULT_PREC);
      if (rc == FLINT_SOLVE_OK) rc = fs_nf_export_field(e, &fa, &out->joined);
      if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_a, m, &out->a_in_joined);
      if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_b, m, &out->b_in_joined);
      return rc;
    }
  }

  /* Case 4: alpha in Q(beta) */
  {
    fmpq_poly_t a_in_b;
    int found = 0;
    rc = fs_nf_express_in_field(e, &fb, &fa, &a_in_b, &found);
    if (rc != FLINT_SOLVE_OK) return rc;
    n = (size_t)(fb.minpoly.length - 1ULL);
    if (found) {
      fmpq_poly_t mod_q, emb_a, emb_b;
      memset(&emb_a, 0, sizeof(emb_a));
      memset(&emb_b, 0, sizeof(emb_b));
      emb_a.den = BI_ONE;
      emb_b.den = BI_ONE;
      rc = fs_fmpz_poly_to_fmpq(e, &fb.minpoly, &mod_q);
      if (rc == FLINT_SOLVE_OK &&
          (fmpq_poly_rem(&e->poly, &emb_a, &a_in_b, &mod_q) != 1ULL ||
           fmpq_poly_rem(&e->poly, &emb_b, &poly_t, &mod_q) != 1ULL)) {
        rc = FLINT_SOLVE_ERR_OOM;
      }
      if (rc == FLINT_SOLVE_OK) rc = fs_nf_ensure_enc(e, &fb, QQBAR_DEFAULT_PREC);
      if (rc == FLINT_SOLVE_OK) rc = fs_nf_export_field(e, &fb, &out->joined);
      if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_a, n, &out->a_in_joined);
      if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_b, n, &out->b_in_joined);
      return rc;
    }
  }

  /* Neither field contains the other -> [Q(alpha, beta):Q] >= min_deg */
  size_t mx = (m > n) ? m : n;
  size_t lcm_mn = (m / fs_gcd_size(m, n)) * n;
  size_t min_deg = (lcm_mn > mx) ? lcm_mn : (2u * mx);
  if (min_deg > FLINT_SOLVE_MAX_DEG) {
    return FLINT_SOLVE_DEG_EXCEEDED;
  }

  /* Case 5: Primitive element search theta = alpha + k * beta */
  rc = fs_nf_ensure_enc(e, &fa, QQBAR_DEFAULT_PREC);
  if (rc != FLINT_SOLVE_OK) return rc;
  rc = fs_nf_ensure_enc(e, &fb, QQBAR_DEFAULT_PREC);
  if (rc != FLINT_SOLVE_OK) return rc;

  qqbar_t qa, qb;
  qqbar_init(&qa);
  qqbar_init(&qb);
  if (fmpz_poly_set(&e->arena, &qa.poly, &fa.minpoly) != 1ULL ||
      fmpz_poly_set(&e->arena, &qb.poly, &fb.minpoly) != 1ULL) {
    return FLINT_SOLVE_ERR_OOM;
  }
  acb_set(&qa.enclosure, &fa.enc);
  acb_set(&qb.enclosure, &fb.enc);

  static const int64_t k_cands[] = {
    1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8,
    9, -9, 10, -10, 11, -11, 13, -13, 17, -17, 19, -19, 23, -23
  };
  for (size_t ki = 0; ki < sizeof(k_cands) / sizeof(k_cands[0]); ki++) {
    int64_t kv = k_cands[ki];
    u64 saved_top = e->arena.top;
    BigRat kr;
    if (br_from_i64(&e->pool, &kr, kv) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    qqbar_t kqb, qth;
    qqbar_init(&kqb);
    qqbar_init(&qth);
    if (qqbar_mul_rat(&e->qctx, &kqb, &qb, &kr) != 1ULL ||
        qqbar_add(&e->qctx, &qth, &qa, &kqb) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    if (qth.poly.length <= 2ULL) {
      e->arena.top = saved_top;
      continue; /* degenerate rational combination */
    }
    FsNf fth;
    rc = fs_qqbar_to_fsnf(e, &qth, &fth);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    rc = fs_nf_shrink_minpoly(e, &fth, FLINT_SOLVE_MAX_DEG);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    size_t dth = (size_t)(fth.minpoly.length - 1ULL);
    if (dth > FLINT_SOLVE_MAX_DEG) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_DEG_EXCEEDED;
    }
    if (dth < min_deg) {
      e->arena.top = saved_top;
      continue; /* theta fell into a proper subfield; try next k */
    }

    /* Compute exact embeddings via D5 polynomial GCD in (Q[t]/(M_theta))[y] */
    FsKPoly g;
    rc = fs_d5_join_gcd(e, &fth, &fa.minpoly, &fb.minpoly, kv, &g);
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    if (g.len != 2u) {
      e->arena.top = saved_top;
      continue; /* k not separating; try next k */
    }

    /* G(y) = y + g.c[0] => B(t) = -g.c[0], A(t) = t - k * B(t) mod M_theta */
    fmpq_poly_t mod_q, emb_b, emb_a, kb, pt;
    memset(&emb_b, 0, sizeof(emb_b));
    memset(&emb_a, 0, sizeof(emb_a));
    memset(&kb, 0, sizeof(kb));
    memset(&pt, 0, sizeof(pt));
    emb_b.den = BI_ONE;
    emb_a.den = BI_ONE;
    kb.den = BI_ONE;
    pt.den = BI_ONE;
    rc = fs_fmpz_poly_to_fmpq(e, &fth.minpoly, &mod_q);
    if (rc != FLINT_SOLVE_OK ||
        fmpq_poly_neg(&e->poly, &emb_b, &g.c[0]) != 1ULL ||
        fmpq_poly_rem(&e->poly, &emb_b, &emb_b, &mod_q) != 1ULL ||
        fmpq_poly_fit_length(&e->arena, &pt, 2ULL) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    pt.coeffs[0ULL] = BI_ZERO;
    pt.coeffs[1ULL] = BI_ONE;
    pt.den = BI_ONE;
    pt.length = 2ULL;

    fmpq_poly_t kpoly;
    memset(&kpoly, 0, sizeof(kpoly));
    if (fmpq_poly_fit_length(&e->arena, &kpoly, 1ULL) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    u64 kh = bi_from_i64(&e->pool, kv);
    if (kh == BI_OOM) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }
    kpoly.coeffs[0ULL] = kh;
    kpoly.den = BI_ONE;
    kpoly.length = 1ULL;
    if (fmpq_poly_mul(&e->poly, &kb, &kpoly, &emb_b) != 1ULL ||
        fmpq_poly_sub(&e->poly, &emb_a, &pt, &kb) != 1ULL ||
        fmpq_poly_rem(&e->poly, &emb_a, &emb_a, &mod_q) != 1ULL) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_ERR_OOM;
    }

    /* Final algebraic + interval certification of both embeddings! */
    int ok_a_root = 0, ok_b_root = 0, ok_a_br = 0, ok_b_br = 0;
    rc = fs_check_poly_root_mod(e, &fa.minpoly, &emb_a, &mod_q, &ok_a_root);
    if (rc == FLINT_SOLVE_OK) rc = fs_check_poly_root_mod(e, &fb.minpoly, &emb_b, &mod_q, &ok_b_root);
    if (rc == FLINT_SOLVE_OK && ok_a_root && ok_b_root) {
      rc = fs_certify_embed_in_bracket(e, &fth, &emb_a, &fa, &ok_a_br);
    }
    if (rc == FLINT_SOLVE_OK && ok_a_br) {
      rc = fs_certify_embed_in_bracket(e, &fth, &emb_b, &fb, &ok_b_br);
    }
    if (rc != FLINT_SOLVE_OK) {
      e->arena.top = saved_top;
      return rc;
    }
    if (!ok_a_root || !ok_b_root || !ok_a_br || !ok_b_br) {
      e->arena.top = saved_top;
      continue;
    }

    size_t final_deg = (size_t)(fth.minpoly.length - 1ULL);
    if (final_deg > FLINT_SOLVE_MAX_DEG) {
      e->arena.top = saved_top;
      return FLINT_SOLVE_DEG_EXCEEDED;
    }
    rc = fs_fmpz_poly_to_fmpq(e, &fth.minpoly, &mod_q);
    if (rc == FLINT_SOLVE_OK &&
        (fmpq_poly_rem(&e->poly, &emb_a, &emb_a, &mod_q) != 1ULL ||
         fmpq_poly_rem(&e->poly, &emb_b, &emb_b, &mod_q) != 1ULL)) {
      rc = FLINT_SOLVE_ERR_OOM;
    }
    if (rc == FLINT_SOLVE_OK) rc = fs_nf_ensure_enc(e, &fth, QQBAR_DEFAULT_PREC);
    if (rc == FLINT_SOLVE_OK) rc = fs_nf_export_field(e, &fth, &out->joined);
    if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_a, final_deg, &out->a_in_joined);
    if (rc == FLINT_SOLVE_OK) rc = fs_export_poly_coeffs(e, &emb_b, final_deg, &out->b_in_joined);
    return rc;
  }
  return FLINT_SOLVE_ERR_CAP;
}

/* ============================================================================
 * 8. Public Number-Field API Entrypoints
 * ============================================================================ */

void flint_nf_join_free(FlintNfJoinOut *out) {
  if (!out) return;
  size_t deg = out->joined.deg;
  if (out->a_in_joined) {
    for (size_t i = 0; i < deg; i++) fs_bigrat_clear(&out->a_in_joined[i]);
    free(out->a_in_joined);
  }
  if (out->b_in_joined) {
    for (size_t i = 0; i < deg; i++) fs_bigrat_clear(&out->b_in_joined[i]);
    free(out->b_in_joined);
  }
  fs_nf_field_clear(&out->joined);
  memset(out, 0, sizeof(*out));
}

int flint_nf_eval_sign(const FlintNfField *nf, const FlintBigRat *poly, size_t len, int *sgn_out) {
  if (!nf || !sgn_out || (len > 0u && !poly)) return FLINT_SOLVE_ERR_INPUT;
  *sgn_out = 0;

  static const size_t kPools[2] = { 512u * 1024u, 8u * 1024u * 1024u };
  static const size_t kArenas[2] = { 2u * 1024u * 1024u, 32u * 1024u * 1024u };
  static const size_t kArbs[2] = { 1u * 1024u * 1024u, 8u * 1024u * 1024u };

  for (int attempt = 0; attempt < 2; attempt++) {
    FsEnv env;
    if (!fs_env_init(&env, kPools[attempt], kArenas[attempt], kArbs[attempt])) {
      return FLINT_SOLVE_ERR_OOM;
    }
    FsNf fnf;
    int rc = fs_nf_parse_field(&env, nf, 0, &fnf);
    if (rc == FLINT_SOLVE_REJECT) rc = FLINT_SOLVE_ERR_INPUT;
    if (rc == FLINT_SOLVE_OK) {
      fmpq_poly_t g;
      rc = fs_fmpq_poly_from_flint_arr(&env, poly, len, &g);
      if (rc == FLINT_SOLVE_OK) {
        int handled = 0;
#ifdef FLINT_SOLVE_LINK_VERIFIED_RUR_X64
        if (fnf.minpoly.length >= 2ULL && fnf.minpoly.length - 1ULL <= FLINT_SOLVE_MAX_DEG) {
          u64 saved_top = env.arena.top;
          int erc = fs_nf_ensure_enc(&env, &fnf, QQBAR_DEFAULT_PREC);
          if (erc != FLINT_SOLVE_OK) {
            rc = erc;
            handled = 1;
          } else {
            fmpq_poly_t mod_q;
            erc = fs_fmpz_poly_to_fmpq(&env, &fnf.minpoly, &mod_q);
            if (erc != FLINT_SOLVE_OK) {
              rc = erc;
              handled = 1;
            } else {
              BrepNumFieldPrim nfp;
              memset(&nfp, 0, sizeof(nfp));
              nfp.min_poly.den = BI_ONE;
              fmpq_poly_t g_red;
              memset(&g_red, 0, sizeof(g_red));
              g_red.den = BI_ONE;
              if (fmpq_poly_make_monic(&env.poly, &nfp.min_poly, &mod_q) != 1ULL) {
                rc = FLINT_SOLVE_ERR_OOM;
                handled = 1;
              } else {
                nfp.theta.poly = fnf.minpoly;
                nfp.theta.enclosure = fnf.enc;
                nfp.deg = fnf.minpoly.length - 1ULL;
                if (leanqbe_brep_nfp_reduce(&env.poly, &g_red, &g, &nfp) != 1ULL) {
                  rc = FLINT_SOLVE_ERR_OOM;
                  handled = 1;
                } else {
                  i64 vsgn = 0;
                  u64 vrc = leanqbe_brep_nfp_d5_sgn(&env.qctx, &nfp, &vsgn, &g_red,
                                                    QQBAR_MAX_PREC);
                  if (vrc == BREP_NFP_OK) {
                    *sgn_out = (int)vsgn;
                    rc = FLINT_SOLVE_OK;
                    handled = 1;
                  } else if (vrc == BREP_NFP_ERR_OOM) {
                    rc = FLINT_SOLVE_ERR_OOM;
                    handled = 1;
                  } else {
                    env.arena.top = saved_top;
                  }
                }
              }
            }
          }
        }
#endif
        if (!handled) {
          rc = fs_nf_eval_sign_poly(&env, &fnf, &g, sgn_out);
        }
      }
    }
    fs_env_free(&env);
    if (rc != FLINT_SOLVE_ERR_OOM) return rc;
  }
  return FLINT_SOLVE_ERR_OOM;
}

int flint_nf_join_primitive(const FlintNfField *a, const FlintNfField *b, FlintNfJoinOut *out) {
  if (!a || !b || !out) return FLINT_SOLVE_ERR_INPUT;
  memset(out, 0, sizeof(*out));

  static const size_t kPools[2] = { 2u * 1024u * 1024u, 16u * 1024u * 1024u };
  static const size_t kArenas[2] = { 16u * 1024u * 1024u, 64u * 1024u * 1024u };
  static const size_t kArbs[2] = { 4u * 1024u * 1024u, 16u * 1024u * 1024u };

  for (int attempt = 0; attempt < 2; attempt++) {
    FsEnv env;
    if (!fs_env_init(&env, kPools[attempt], kArenas[attempt], kArbs[attempt])) {
      return FLINT_SOLVE_ERR_OOM;
    }
    int rc = fs_nf_join_impl(&env, a, b, out);
    fs_env_free(&env);
    if (rc == FLINT_SOLVE_OK) return FLINT_SOLVE_OK;
    flint_nf_join_free(out);
    if (rc != FLINT_SOLVE_ERR_OOM) return rc;
  }
  return FLINT_SOLVE_ERR_OOM;
}
