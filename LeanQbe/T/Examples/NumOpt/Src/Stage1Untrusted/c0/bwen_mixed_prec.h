#ifndef LEANQBE_NUMOPT_BWEN_MIXED_PREC_H
#define LEANQBE_NUMOPT_BWEN_MIXED_PREC_H

/*
 * bwen_mixed_prec.h - Mixed-Precision Stage-1 Solver (X_f32 + f64 r/beta +
 * f64 Active-Set Polish) & Verified Two-Tier Checker (X_f32 + delta_j).
 *
 * Implements:
 *   1. Exact Power-of-2 Per-Column Exponent Scaling (s_j = 2^e_j) when
 *      max_i |X_ij| is outside [2^-60, 2^60] (100% exact IEEE-754 scaling).
 *   2. Single-Pass Fused `bwen_build_x32_cache` computing X_f32[n*p],
 *      col_scale[p], col_norm2[p], col_norm_hi[p], cn32_hi[p], delta_hi[p].
 *   3. Theorem 1 (`bwen_iv_dot_norm_f64`) & Theorem 2 (`iv_dot_x32_f64`) outward-
 *      rounded enclosures with AVX2 `_mm256_cvtps_pd` + `_mm256_fmadd_pd`.
 *   4. 3-Phase Mixed-Precision Stage-1 Solver (`bwen_solve_mixed_f32`) with
 *      f64 residual/beta/Anderson/Gram, f64 active-set polish on |W| << p,
 *      and verified exit via two-tier `bwen_check_cert_x32`.
 */

#include <cstdlib>
#include <vector>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

#include "bwen_solver.h"

#define BWEN_X32_SCALE_HI_BITS 0x43B0000000000000ULL /* 2^60  */
#define BWEN_X32_SCALE_LO_BITS 0x3C30000000000000ULL /* 2^-60 */
#define BWEN_F64_MIN_NORM_BITS 0x0010000000000000ULL /* 2^-1022 */

typedef struct {
  u64 n;
  u64 p;
  float *X_f32;        /* column-major n * p */
  f64 *col_scale;      /* length p: exact power-of-2 s_j (1.0 fast path) */
  f64 *col_norm2;      /* length p: RN-even ||X_j||_2^2 */
  f64 *col_norm_hi;    /* length p: certified >= ||X_j||_2 */
  f64 *cn32_hi;        /* length p: certified >= ||s_j * X_f32_j||_2 */
  f64 *delta_hi;       /* length p: certified >= ||X_j - s_j * X_f32_j||_2 */
  bool all_unit_scale; /* true iff col_scale[j] == 1.0 for every j */
  bool owns_mem;
} BwenX32Cache;

typedef struct {
  u64 total_cols;
  u64 inactive_cols;
  u64 f32_certified_cols;
  u64 f32_certified_inactive_cols;
  u64 f64_fallback_cols;
} BwenX32CertStats;

/* Allocate arrays for BwenX32Cache */
static inline bool bwen_x32_cache_alloc(u64 n, u64 p, BwenX32Cache *cache) {
  if (cache == NULL || n == 0ULL || p == 0ULL ||
      n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return false;
  }
  u64 np = n * p;
  if (np / n != p) {
    return false;
  }
  memset(cache, 0, sizeof(*cache));
  cache->X_f32 = static_cast<float *>(std::malloc((size_t)(np * sizeof(float))));
  cache->col_scale = static_cast<f64 *>(std::malloc((size_t)(p * sizeof(f64))));
  cache->col_norm2 = static_cast<f64 *>(std::malloc((size_t)(p * sizeof(f64))));
  cache->col_norm_hi = static_cast<f64 *>(std::malloc((size_t)(p * sizeof(f64))));
  cache->cn32_hi = static_cast<f64 *>(std::malloc((size_t)(p * sizeof(f64))));
  cache->delta_hi = static_cast<f64 *>(std::malloc((size_t)(p * sizeof(f64))));
  if (cache->X_f32 == NULL || cache->col_scale == NULL ||
      cache->col_norm2 == NULL || cache->col_norm_hi == NULL ||
      cache->cn32_hi == NULL || cache->delta_hi == NULL) {
    std::free(cache->X_f32);
    std::free(cache->col_scale);
    std::free(cache->col_norm2);
    std::free(cache->col_norm_hi);
    std::free(cache->cn32_hi);
    std::free(cache->delta_hi);
    memset(cache, 0, sizeof(*cache));
    return false;
  }
  cache->n = n;
  cache->p = p;
  cache->all_unit_scale = true;
  cache->owns_mem = true;
  return true;
}

static inline void bwen_x32_cache_free(BwenX32Cache *cache) {
  if (cache == NULL) {
    return;
  }
  if (cache->owns_mem) {
    std::free(cache->X_f32);
    std::free(cache->col_scale);
    std::free(cache->col_norm2);
    std::free(cache->col_norm_hi);
    std::free(cache->cn32_hi);
    std::free(cache->delta_hi);
  }
  memset(cache, 0, sizeof(*cache));
}

/*
 * Exact power-of-2 exponent extraction for column max_abs > 0:
 *   Returns exact normal IEEE-754 powers of two s = 2^e and inv_s = 2^-e
 *   with e in [-1022, 1022] so that max_abs * inv_s lies in [2^-52, 4.0)
 *   (and in [1.0, 2.0) for all normal max_abs with |e| <= 1022).
 */
static inline void bwen_pow2_scale_for_max(f64 max_abs,
                                           f64 *scale_out,
                                           f64 *inv_scale_out) {
  u64 bits = c0_f64_to_bits(max_abs);
  i64 bexp = (i64)((bits >> 52ULL) & 0x7FFULL);
  i64 e = (bexp == 0) ? -1022 : (bexp - 1023);
  if (e > 1022) {
    e = 1022;
  }
  if (e < -1022) {
    e = -1022;
  }
  u64 s_bits = ((u64)(e + 1023)) << 52ULL;
  u64 inv_bits = ((u64)(-e + 1023)) << 52ULL;
  *scale_out = c0_bits_to_f64(s_bits);
  *inv_scale_out = c0_bits_to_f64(inv_bits);
}

/* Validate problem metadata (all fields except X, which is checked in 1 pass) */
static inline bool bwen_validate_prob_meta(const BwenProb *prob) {
  if (prob == NULL) {
    return false;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) {
    return false;
  }
  if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) {
    return false;
  }
  if (prob->X == NULL || prob->y == NULL || prob->lam_pos == NULL ||
      prob->lam_neg == NULL || prob->rho == NULL ||
      prob->lo == NULL || prob->hi == NULL) {
    return false;
  }
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(prob->y[i])) {
      return false;
    }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = prob->lam_pos[j];
    f64 ln = prob->lam_neg[j];
    f64 rj = prob->rho[j];
    f64 lj = prob->lo[j];
    f64 hj = prob->hi[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0)) {
      return false;
    }
    if (!iv_is_finite(ln) || !(ln >= 0.0)) {
      return false;
    }
    if (!iv_is_finite(rj) || !(rj >= 0.0)) {
      return false;
    }
    if (iv_is_nan(lj) || iv_is_nan(hj) || !(lj <= hj)) {
      return false;
    }
    if (lj == iv_pinf() || hj == iv_ninf()) {
      return false;
    }
    j = j + 1ULL;
  }
  if (prob->n_groups > 0ULL) {
    if (prob->n_groups > p || prob->group_ptr == NULL ||
        prob->group_kind == NULL || prob->group_w == NULL) {
      return false;
    }
    if ((u64)prob->group_ptr[0ULL] != 0ULL) {
      return false;
    }
    u64 g = 0ULL;
    while (g < prob->n_groups) {
      u64 g0 = (u64)prob->group_ptr[g];
      u64 g1 = (u64)prob->group_ptr[g + 1ULL];
      if (!(g0 < g1) || g1 > p) {
        return false;
      }
      if (prob->group_kind[g] > BWEN_KIND_GROUP_SGL) {
        return false;
      }
      f64 gw = prob->group_w[g];
      if (!iv_is_finite(gw) || !(gw >= 0.0)) {
        return false;
      }
      g = g + 1ULL;
    }
    if ((u64)prob->group_ptr[prob->n_groups] != p) {
      return false;
    }
  }
  return true;
}

/*
 * Single-pass fused X_f32 + col_scale + col_norm2 + col_norm_hi + cn32_hi +
 * delta_hi builder (optionally fused with xy_out = X^T y).
 *
 * Normal-range columns (max_i |X_ij| in [2^-60, 2^60] or 0) touch X_f64
 * exactly ONCE. Extreme-scale columns (outside [2^-60, 2^60]) trigger exact
 * power-of-2 column scaling s_j = 2^e_j with zero f32 overflow/underflow.
 */
static inline bool bwen_build_x32_cache(const BwenProb *prob,
                                        BwenX32Cache *cache,
                                        f64 *xy_out) {
  if (prob == NULL || cache == NULL || cache->X_f32 == NULL ||
      cache->n != prob->n || cache->p != prob->p) {
    return false;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  f64 nu_hi = f64_mul_hi((f64)(n + 1ULL), iv_u());
  f64 two_nu_hi = f64_mul_hi(2.0, nu_hi);
  f64 den_lo = f64_sub_lo(1.0, two_nu_hi);
  if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) {
    return false;
  }
  f64 eta_n = f64_mul_hi((f64)n, iv_eta());
  f64 scale_hi_thr = c0_bits_to_f64(BWEN_X32_SCALE_HI_BITS);
  f64 scale_lo_thr = c0_bits_to_f64(BWEN_X32_SCALE_LO_BITS);
  f64 min_norm = c0_bits_to_f64(BWEN_F64_MIN_NORM_BITS);

  bool all_unit = true;
  u64 j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    float *x32 = cache->X_f32 + j * n;
    f64 max_abs = 0.0;
    f64 c2 = 0.0;
    f64 cn32_sq = 0.0;
    f64 err_sq = 0.0;
    f64 xy = 0.0;

    u64 i = 0ULL;
    if (xy_out != NULL) {
      const f64 *y = prob->y;
      while (i < n) {
        f64 x = xj[i];
        f64 ax = (x < 0.0) ? -x : x;
        if (!(ax <= max_abs)) {
          max_abs = ax;
        }
        c2 = c2 + x * x;
        xy = xy + x * y[i];
        float xf = (float)x;
        x32[i] = xf;
        f64 xd = (f64)xf;
        cn32_sq = cn32_sq + xd * xd;
        f64 diff = x - xd;
        err_sq = err_sq + diff * diff;
        i = i + 1ULL;
      }
      xy_out[j] = xy;
    } else {
      while (i < n) {
        f64 x = xj[i];
        f64 ax = (x < 0.0) ? -x : x;
        if (!(ax <= max_abs)) {
          max_abs = ax;
        }
        c2 = c2 + x * x;
        float xf = (float)x;
        x32[i] = xf;
        f64 xd = (f64)xf;
        cn32_sq = cn32_sq + xd * xd;
        f64 diff = x - xd;
        err_sq = err_sq + diff * diff;
        i = i + 1ULL;
      }
    }

    if (!iv_is_finite(max_abs)) {
      return false;
    }
    bool need_scale = (max_abs > 0.0) &&
                      (max_abs > scale_hi_thr || max_abs < scale_lo_thr ||
                       !iv_is_finite(c2) || !iv_is_finite(cn32_sq) ||
                       !iv_is_finite(err_sq));

    if (!need_scale) {
      cache->col_scale[j] = 1.0;
      cache->col_norm2[j] = c2;
      f64 c2_hi = f64_div_hi(f64_add_hi(c2, eta_n), den_lo);
      f64 cn_hi = f64_div_hi(f64_add_hi(cn32_sq, eta_n), den_lo);
      f64 d2_hi = f64_div_hi(f64_add_hi(err_sq, eta_n), den_lo);
      cache->col_norm_hi[j] = f64_sqrt_hi(c2_hi);
      cache->cn32_hi[j] = f64_sqrt_hi(cn_hi);
      cache->delta_hi[j] = f64_sqrt_hi(d2_hi);
      if (!iv_is_finite(cache->col_norm_hi[j]) ||
          !iv_is_finite(cache->cn32_hi[j]) ||
          !iv_is_finite(cache->delta_hi[j]) ||
          !iv_is_finite(cache->col_norm2[j])) {
        return false;
      }
    } else {
      all_unit = false;
      f64 sj = 1.0;
      f64 inv_s = 1.0;
      bwen_pow2_scale_for_max(max_abs, &sj, &inv_s);
      f64 c2_s = 0.0;
      f64 cn32_s = 0.0;
      f64 err_s = 0.0;
      i = 0ULL;
      while (i < n) {
        f64 x = xj[i];
        if (!iv_is_finite(x)) {
          return false;
        }
        f64 xs = x * inv_s;
        float xf = (float)xs;
        x32[i] = xf;
        f64 xds = (f64)xf;
        c2_s = c2_s + xs * xs;
        cn32_s = cn32_s + xds * xds;
        f64 ds = iv_abs(xs - xds);
        if (sj > 1.0 && x != 0.0 && iv_abs(xs) < min_norm) {
          ds = f64_add_hi(ds, iv_eta());
        }
        err_s = err_s + ds * ds;
        i = i + 1ULL;
      }
      f64 c2_s_hi = f64_div_hi(f64_add_hi(c2_s, eta_n), den_lo);
      f64 cn_s_hi = f64_div_hi(f64_add_hi(cn32_s, eta_n), den_lo);
      f64 d2_s_hi = f64_div_hi(f64_add_hi(err_s, eta_n), den_lo);
      cache->col_scale[j] = sj;
      f64 nrm_hi = f64_mul_hi(sj, f64_sqrt_hi(c2_s_hi));
      cache->col_norm_hi[j] = nrm_hi;
      cache->cn32_hi[j] = f64_mul_hi(sj, f64_sqrt_hi(cn_s_hi));
      cache->delta_hi[j] = f64_mul_hi(sj, f64_sqrt_hi(d2_s_hi));
      cache->col_norm2[j] = (sj * sj) * c2_s;
      if (!iv_is_finite(cache->col_norm_hi[j]) ||
          !iv_is_finite(cache->cn32_hi[j]) ||
          !iv_is_finite(cache->delta_hi[j]) ||
          !iv_is_finite(cache->col_norm2[j])) {
        return false;
      }
    }
    j = j + 1ULL;
  }
  cache->all_unit_scale = all_unit;
  return true;
}

/* ============================================================================
 * AVX2 / Scalar X_f32 -> f64 Widening Kernels (exact f32->f64 conversion)
 * ============================================================================ */

#if defined(__AVX2__)
static inline f64 bwen_hsum256_pd(__m256d v) {
  __m128d lo = _mm256_castpd256_pd128(v);
  __m128d hi = _mm256_extractf128_pd(v, 1);
  __m128d s = _mm_add_pd(lo, hi);
  __m128d shuf = _mm_unpackhi_pd(s, s);
  return _mm_cvtsd_f64(_mm_add_sd(s, shuf));
}
#endif

static inline f64 bwen_dot_x32_f64(const float *x32, const f64 *v, u64 n) {
  u64 i = 0ULL;
#if defined(__AVX2__)
  __m256d acc0 = _mm256_setzero_pd();
  __m256d acc1 = _mm256_setzero_pd();
  u64 n8 = n & ~7ULL;
  while (i < n8) {
    __m256d d0 = _mm256_cvtps_pd(_mm_loadu_ps(x32 + i));
    __m256d d1 = _mm256_cvtps_pd(_mm_loadu_ps(x32 + i + 4ULL));
    __m256d v0 = _mm256_loadu_pd(v + i);
    __m256d v1 = _mm256_loadu_pd(v + i + 4ULL);
#if defined(__FMA__)
    acc0 = _mm256_fmadd_pd(d0, v0, acc0);
    acc1 = _mm256_fmadd_pd(d1, v1, acc1);
#else
    acc0 = _mm256_add_pd(acc0, _mm256_mul_pd(d0, v0));
    acc1 = _mm256_add_pd(acc1, _mm256_mul_pd(d1, v1));
#endif
    i = i + 8ULL;
  }
  f64 s = bwen_hsum256_pd(_mm256_add_pd(acc0, acc1));
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 = s0 + (f64)x32[i] * v[i];
    s1 = s1 + (f64)x32[i + 1ULL] * v[i + 1ULL];
    s2 = s2 + (f64)x32[i + 2ULL] * v[i + 2ULL];
    s3 = s3 + (f64)x32[i + 3ULL] * v[i + 3ULL];
    i = i + 4ULL;
  }
  f64 s = (s0 + s1) + (s2 + s3);
#endif
  while (i < n) {
    s = s + (f64)x32[i] * v[i];
    i = i + 1ULL;
  }
  return s;
}

static inline void bwen_dot2_x32_f64(const float *x32, const f64 *v0,
                                     const f64 *v1, u64 n,
                                     f64 *o0, f64 *o1) {
  u64 i = 0ULL;
#if defined(__AVX2__)
  __m256d a0 = _mm256_setzero_pd();
  __m256d a1 = _mm256_setzero_pd();
  __m256d b0 = _mm256_setzero_pd();
  __m256d b1 = _mm256_setzero_pd();
  u64 n8 = n & ~7ULL;
  while (i < n8) {
    __m256d d0 = _mm256_cvtps_pd(_mm_loadu_ps(x32 + i));
    __m256d d1 = _mm256_cvtps_pd(_mm_loadu_ps(x32 + i + 4ULL));
    __m256d u0 = _mm256_loadu_pd(v0 + i);
    __m256d u1 = _mm256_loadu_pd(v0 + i + 4ULL);
    __m256d w0 = _mm256_loadu_pd(v1 + i);
    __m256d w1 = _mm256_loadu_pd(v1 + i + 4ULL);
#if defined(__FMA__)
    a0 = _mm256_fmadd_pd(d0, u0, a0);
    a1 = _mm256_fmadd_pd(d1, u1, a1);
    b0 = _mm256_fmadd_pd(d0, w0, b0);
    b1 = _mm256_fmadd_pd(d1, w1, b1);
#else
    a0 = _mm256_add_pd(a0, _mm256_mul_pd(d0, u0));
    a1 = _mm256_add_pd(a1, _mm256_mul_pd(d1, u1));
    b0 = _mm256_add_pd(b0, _mm256_mul_pd(d0, w0));
    b1 = _mm256_add_pd(b1, _mm256_mul_pd(d1, w1));
#endif
    i = i + 8ULL;
  }
  f64 s = bwen_hsum256_pd(_mm256_add_pd(a0, a1));
  f64 t = bwen_hsum256_pd(_mm256_add_pd(b0, b1));
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 t0 = 0.0;
  f64 t1 = 0.0;
  u64 n2 = n & ~1ULL;
  while (i < n2) {
    f64 d0 = (f64)x32[i];
    f64 d1 = (f64)x32[i + 1ULL];
    s0 = s0 + d0 * v0[i];
    s1 = s1 + d1 * v0[i + 1ULL];
    t0 = t0 + d0 * v1[i];
    t1 = t1 + d1 * v1[i + 1ULL];
    i = i + 2ULL;
  }
  f64 s = s0 + s1;
  f64 t = t0 + t1;
#endif
  while (i < n) {
    f64 di = (f64)x32[i];
    s = s + di * v0[i];
    t = t + di * v1[i];
    i = i + 1ULL;
  }
  *o0 = s;
  *o1 = t;
}

static inline void bwen_axpy_x32_f64(f64 *dst, const float *x32,
                                     f64 scale, u64 n) {
  u64 i = 0ULL;
#if defined(__AVX2__)
  __m256d sc = _mm256_set1_pd(scale);
  u64 n8 = n & ~7ULL;
  while (i < n8) {
    __m256d d0 = _mm256_cvtps_pd(_mm_loadu_ps(x32 + i));
    __m256d d1 = _mm256_cvtps_pd(_mm_loadu_ps(x32 + i + 4ULL));
    __m256d y0 = _mm256_loadu_pd(dst + i);
    __m256d y1 = _mm256_loadu_pd(dst + i + 4ULL);
#if defined(__FMA__)
    y0 = _mm256_fmadd_pd(sc, d0, y0);
    y1 = _mm256_fmadd_pd(sc, d1, y1);
#else
    y0 = _mm256_add_pd(y0, _mm256_mul_pd(sc, d0));
    y1 = _mm256_add_pd(y1, _mm256_mul_pd(sc, d1));
#endif
    _mm256_storeu_pd(dst + i, y0);
    _mm256_storeu_pd(dst + i + 4ULL, y1);
    i = i + 8ULL;
  }
#else
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    dst[i] = dst[i] + scale * (f64)x32[i];
    dst[i + 1ULL] = dst[i + 1ULL] + scale * (f64)x32[i + 1ULL];
    dst[i + 2ULL] = dst[i + 2ULL] + scale * (f64)x32[i + 2ULL];
    dst[i + 3ULL] = dst[i + 3ULL] + scale * (f64)x32[i + 3ULL];
    i = i + 4ULL;
  }
#endif
  while (i < n) {
    dst[i] = dst[i] + scale * (f64)x32[i];
    i = i + 1ULL;
  }
}

/* ============================================================================
 * Theorem 1 (`bwen_iv_dot_norm_f64`) & Theorem 2 (`iv_dot_x32_f64`) Enclosures
 * ============================================================================ */

static inline bool bwen_iv_dot_norm_f64(const f64 *a, const f64 *b, u64 n,
                                        f64 ca_hi, f64 cb_hi,
                                        f64 *lo_out, f64 *hi_out) {
  if (n == 0ULL) {
    *lo_out = 0.0;
    *hi_out = 0.0;
    return true;
  }
  if (n >= IV64_DOT_MAX_N || !iv_is_finite(ca_hi) || !iv_is_finite(cb_hi)) {
    return iv_dot_f64(a, b, n, lo_out, hi_out);
  }
  f64 s = bwen_fast_dot(a, b, n);
  if (!iv_is_finite(s)) {
    return iv_dot_f64(a, b, n, lo_out, hi_out);
  }
  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 den_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) {
    return iv_dot_f64(a, b, n, lo_out, hi_out);
  }
  f64 coeff_hi = f64_div_hi(nu_hi, den_lo);
  f64 eta_hi = f64_div_hi(f64_mul_hi(nf, iv_eta()), den_lo);
  f64 err_hi = f64_add_hi(f64_mul_hi(coeff_hi, f64_mul_hi(ca_hi, cb_hi)),
                          eta_hi);
  f64 lo = f64_sub_lo(s, err_hi);
  f64 hi = f64_add_hi(s, err_hi);
  if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
    return iv_dot_f64(a, b, n, lo_out, hi_out);
  }
  *lo_out = lo;
  *hi_out = hi;
  return true;
}

static inline bool iv_dot_x32_f64(const BwenX32Cache *cache, u64 j,
                                  const f64 *theta, f64 tau_hi,
                                  f64 coeff_hi, f64 eta_hi,
                                  f64 *lo_out, f64 *hi_out) {
  u64 n = cache->n;
  f64 s_raw = bwen_dot_x32_f64(cache->X_f32 + j * n, theta, n);
  f64 sj = cache->col_scale[j];
  f64 s_hat = (sj == 1.0) ? s_raw : (sj * s_raw);
  if (!iv_is_finite(s_hat)) {
    return false;
  }
  f64 fp_err = f64_mul_hi(coeff_hi, f64_mul_hi(cache->cn32_hi[j], tau_hi));
  f64 eta_term = (sj > 1.0) ? f64_mul_hi(sj, eta_hi) : eta_hi;
  f64 q_err = f64_mul_hi(cache->delta_hi[j], tau_hi);
  f64 err_hi = f64_add_hi(f64_add_hi(fp_err, eta_term), q_err);
  f64 lo = f64_sub_lo(s_hat, err_hi);
  f64 hi = f64_add_hi(s_hat, err_hi);
  if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
    return false;
  }
  *lo_out = lo;
  *hi_out = hi;
  return true;
}

/* ============================================================================
 * Phase 3: Verified Two-Tier Mixed-Precision Checker (`bwen_check_cert_x32`)
 * ============================================================================ */

static inline f64 bwen_group_conj_hi_x32(const BwenProb *prob,
                                         const BwenX32Cache *cache,
                                         u64 g, const f64 *beta,
                                         const f64 *theta, f64 tau_hi,
                                         f64 coeff_hi, f64 eta_hi,
                                         BwenCertOut *out,
                                         BwenX32CertStats *stats) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  u32 kd = bwen_grp_kind(prob, g);
  f64 gw = bwen_grp_weight(prob, g);

  if (kd == BWEN_KIND_BWEN || gw == 0.0) {
    f64 sum_hi = 0.0;
    u64 j = g0;
    while (j < g1) {
      if (stats != NULL) {
        stats->total_cols = stats->total_cols + 1ULL;
        if (beta != NULL && beta[j] == 0.0) {
          stats->inactive_cols = stats->inactive_cols + 1ULL;
        }
      }
      f64 v_lo = 0.0;
      f64 v_hi = 0.0;
      bool x32_zero = false;
      if (iv_dot_x32_f64(cache, j, theta, tau_hi, coeff_hi, eta_hi,
                         &v_lo, &v_hi)) {
        f64 cj32 = bwen_coord_conj_hi_p(prob, j, v_lo, v_hi);
        if (cj32 == 0.0) {
          x32_zero = true;
        }
      }
      if (x32_zero) {
        if (stats != NULL) {
          stats->f32_certified_cols = stats->f32_certified_cols + 1ULL;
          if (beta != NULL && beta[j] == 0.0) {
            stats->f32_certified_inactive_cols =
                stats->f32_certified_inactive_cols + 1ULL;
          }
        }
      } else {
        if (stats != NULL) {
          stats->f64_fallback_cols = stats->f64_fallback_cols + 1ULL;
        }
        if (!bwen_iv_dot_norm_f64(prob->X + j * n, theta, n,
                                  cache->col_norm_hi[j], tau_hi,
                                  &out->tmp_lo, &out->tmp_hi)) {
          return iv_pinf();
        }
        f64 cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
        if (!iv_is_finite(cj)) {
          /* Tier-3 boundary fallback: tighter abs_s enclosure via iv_dot_f64 */
          if (!iv_dot_f64(prob->X + j * n, theta, n,
                          &out->tmp_lo, &out->tmp_hi)) {
            return iv_pinf();
          }
          cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
          if (!iv_is_finite(cj)) {
            return iv_pinf();
          }
        }
        sum_hi = f64_add_hi(sum_hi, cj);
      }
      j = j + 1ULL;
    }
    return sum_hi;
  }

  bool is_pure = bwen_group_is_pure(prob, g0, g1);

  if (kd == BWEN_KIND_GROUP_SGL && (is_pure || beta == NULL)) {
    u64 dg = g1 - g0;
    f64 sq_hi = 0.0;
    bool all_x32_ok = true;
    u64 j = g0;
    while (j < g1) {
      f64 v_lo = 0.0;
      f64 v_hi = 0.0;
      if (!iv_dot_x32_f64(cache, j, theta, tau_hi, coeff_hi, eta_hi,
                          &v_lo, &v_hi)) {
        all_x32_ok = false;
        break;
      }
      f64 sp = f64_sub_hi(v_hi, prob->lam_pos[j]);
      f64 sn = f64_sub_hi(-v_lo, prob->lam_neg[j]);
      if (!iv_is_finite(sp) || !iv_is_finite(sn)) {
        all_x32_ok = false;
        break;
      }
      f64 sj = iv_max(0.0, iv_max(sp, sn));
      sq_hi = f64_add_hi(sq_hi, f64_mul_hi(sj, sj));
      j = j + 1ULL;
    }
    if (all_x32_ok && iv_is_finite(sq_hi) && f64_sqrt_hi(sq_hi) <= gw) {
      if (stats != NULL) {
        stats->total_cols = stats->total_cols + dg;
        u64 jj = g0;
        while (jj < g1) {
          if (beta != NULL && beta[jj] == 0.0) {
            stats->inactive_cols = stats->inactive_cols + 1ULL;
            stats->f32_certified_inactive_cols =
                stats->f32_certified_inactive_cols + 1ULL;
          }
          jj = jj + 1ULL;
        }
        stats->f32_certified_cols = stats->f32_certified_cols + dg;
      }
      return 0.0;
    }
    /* Active or borderline SGL group: refine non-zero members in exact f64 */
    f64 sq64_hi = 0.0;
    j = g0;
    while (j < g1) {
      if (stats != NULL) {
        stats->total_cols = stats->total_cols + 1ULL;
        if (beta != NULL && beta[j] == 0.0) {
          stats->inactive_cols = stats->inactive_cols + 1ULL;
        }
      }
      f64 v_lo = 0.0;
      f64 v_hi = 0.0;
      bool coord_zero = false;
      if (iv_dot_x32_f64(cache, j, theta, tau_hi, coeff_hi, eta_hi,
                         &v_lo, &v_hi)) {
        f64 sp = f64_sub_hi(v_hi, prob->lam_pos[j]);
        f64 sn = f64_sub_hi(-v_lo, prob->lam_neg[j]);
        if (iv_is_finite(sp) && iv_is_finite(sn) && sp <= 0.0 && sn <= 0.0) {
          coord_zero = true;
        }
      }
      if (coord_zero) {
        if (stats != NULL) {
          stats->f32_certified_cols = stats->f32_certified_cols + 1ULL;
        }
      } else {
        if (stats != NULL) {
          stats->f64_fallback_cols = stats->f64_fallback_cols + 1ULL;
        }
        if (!bwen_iv_dot_norm_f64(prob->X + j * n, theta, n,
                                  cache->col_norm_hi[j], tau_hi,
                                  &out->tmp_lo, &out->tmp_hi)) {
          return iv_pinf();
        }
        f64 sp = f64_sub_hi(out->tmp_hi, prob->lam_pos[j]);
        f64 sn = f64_sub_hi(-out->tmp_lo, prob->lam_neg[j]);
        if (!iv_is_finite(sp) || !iv_is_finite(sn)) {
          return iv_pinf();
        }
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        sq64_hi = f64_add_hi(sq64_hi, f64_mul_hi(sj, sj));
      }
      j = j + 1ULL;
    }
    f64 norm_hi = f64_sqrt_hi(sq64_hi);
    if (!iv_is_finite(norm_hi) || !(norm_hi <= gw)) {
      /* Tier-3 boundary fallback: tighter abs_s enclosure via bwen_group_conj_hi */
      return bwen_group_conj_hi(prob, g, beta, theta, out, tau_hi);
    }
    return 0.0;
  }

  if (kd == BWEN_KIND_ELITIST && (is_pure || beta == NULL)) {
    /*
     * Pure Elitist argmax pruning (Rule 5):
     *   Pass 1 (X_f32): compute [s_lo[k], s_hi[k]] and max_s_lo = max_k s_lo[k].
     *   Pass 2: prune every j with s_hi[j] <= max_s_lo (0 f64 dots!);
     *           refine ONLY argmax candidates (s_hi[j] > max_s_lo) in f64.
     */
    u64 dg = g1 - g0;
    f64 stack_shi[128];
    std::vector<f64> heap_shi;
    f64 *s_hi_arr = stack_shi;
    if (dg > 128ULL) {
      heap_shi.resize((size_t)dg);
      s_hi_arr = heap_shi.data();
    }
    f64 max_s_lo = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 v_lo = 0.0;
      f64 v_hi = 0.0;
      if (iv_dot_x32_f64(cache, j, theta, tau_hi, coeff_hi, eta_hi,
                         &v_lo, &v_hi)) {
        f64 sp_hi = f64_sub_hi(v_hi, prob->lam_pos[j]);
        f64 sn_hi = f64_sub_hi(-v_lo, prob->lam_neg[j]);
        f64 sp_lo = f64_sub_lo(v_lo, prob->lam_pos[j]);
        f64 sn_lo = f64_sub_lo(-v_hi, prob->lam_neg[j]);
        if (iv_is_finite(sp_hi) && iv_is_finite(sn_hi) &&
            iv_is_finite(sp_lo) && iv_is_finite(sn_lo)) {
          s_hi_arr[j - g0] = iv_max(0.0, iv_max(sp_hi, sn_hi));
          f64 s_lo = iv_max(0.0, iv_max(sp_lo, sn_lo));
          if (s_lo > max_s_lo) {
            max_s_lo = s_lo;
          }
        } else {
          s_hi_arr[j - g0] = iv_pinf();
        }
      } else {
        s_hi_arr[j - g0] = iv_pinf();
      }
      j = j + 1ULL;
    }

    f64 m_hi = max_s_lo;
    j = g0;
    while (j < g1) {
      if (stats != NULL) {
        stats->total_cols = stats->total_cols + 1ULL;
        if (beta != NULL && beta[j] == 0.0) {
          stats->inactive_cols = stats->inactive_cols + 1ULL;
        }
      }
      f64 sh = s_hi_arr[j - g0];
      if (iv_is_finite(sh) && sh <= max_s_lo) {
        if (stats != NULL) {
          stats->f32_certified_cols = stats->f32_certified_cols + 1ULL;
        }
      } else {
        if (stats != NULL) {
          stats->f64_fallback_cols = stats->f64_fallback_cols + 1ULL;
        }
        if (!bwen_iv_dot_norm_f64(prob->X + j * n, theta, n,
                                  cache->col_norm_hi[j], tau_hi,
                                  &out->tmp_lo, &out->tmp_hi)) {
          return iv_pinf();
        }
        f64 sp = f64_sub_hi(out->tmp_hi, prob->lam_pos[j]);
        f64 sn = f64_sub_hi(-out->tmp_lo, prob->lam_neg[j]);
        if (!iv_is_finite(sp) || !iv_is_finite(sn)) {
          return iv_pinf();
        }
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        if (sj > m_hi) {
          m_hi = sj;
        }
      }
      j = j + 1ULL;
    }
    f64 two_gw_lo = f64_mul_lo(2.0, gw);
    if (!iv_is_finite(two_gw_lo) || !(two_gw_lo > 0.0)) {
      return iv_pinf();
    }
    return f64_div_hi(f64_mul_hi(m_hi, m_hi), two_gw_lo);
  }

  /* General Tier-2 (with rho > 0 or finite box): delegate to exact f64 */
  if (stats != NULL) {
    u64 j = g0;
    while (j < g1) {
      stats->total_cols = stats->total_cols + 1ULL;
      if (beta != NULL && beta[j] == 0.0) {
        stats->inactive_cols = stats->inactive_cols + 1ULL;
      }
      stats->f64_fallback_cols = stats->f64_fallback_cols + 1ULL;
      j = j + 1ULL;
    }
  }
  return bwen_group_conj_hi(prob, g, beta, theta, out, tau_hi);
}

static inline bool bwen_dual_lower_x32(const BwenProb *prob,
                                       const BwenX32Cache *cache,
                                       const f64 *beta, const f64 *theta,
                                       BwenCertOut *out,
                                       BwenX32CertStats *stats) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    i = i + 1ULL;
  }

  if (!iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 yt_lo = out->tmp_lo;

  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 tt_hi = out->tmp_hi;
  f64 tau_hi = f64_sqrt_hi(tt_hi);
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 den_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  f64 coeff_hi = f64_div_hi(nu_hi, den_lo);
  f64 eta_hi = f64_div_hi(f64_mul_hi(nf, iv_eta()), den_lo);

  if (stats != NULL) {
    memset(stats, 0, sizeof(*stats));
  }

  f64 omega_star_hi = 0.0;
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    f64 og_hi = bwen_group_conj_hi_x32(prob, cache, g, beta, theta, tau_hi,
                                       coeff_hi, eta_hi, out, stats);
    if (!iv_is_finite(og_hi)) {
      out->err_code = BWEN_ERR_DUAL_INFEAS;
      out->D_lo = iv_ninf();
      return false;
    }
    omega_star_hi = f64_add_hi(omega_star_hi, og_hi);
    if (!iv_is_finite(omega_star_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      out->D_lo = iv_ninf();
      return false;
    }
    g = g + 1ULL;
  }

  f64 D_lo = f64_sub_lo(dual_fit_lo, omega_star_hi);
  if (!iv_is_finite(D_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->D_lo = iv_ninf();
    return false;
  }
  out->D_lo = D_lo;
  return true;
}

static inline bool bwen_check_cert_x32(const BwenProb *prob,
                                       const BwenX32Cache *cache,
                                       const f64 *beta, const f64 *theta,
                                       f64 tol, f64 *work_2n,
                                       BwenCertOut *out,
                                       BwenX32CertStats *stats) {
  out->D_lo = iv_ninf();
  out->P_hi = iv_pinf();
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->err_code = BWEN_OK;

  if (!bwen_validate_prob_meta(prob) || !iv_is_finite(tol) || !(tol >= 0.0)) {
    out->err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  if (beta == NULL || theta == NULL || work_2n == NULL || cache == NULL ||
      cache->n != prob->n || cache->p != prob->p || cache->X_f32 == NULL ||
      cache->col_scale == NULL || cache->col_norm2 == NULL ||
      cache->col_norm_hi == NULL || cache->cn32_hi == NULL ||
      cache->delta_hi == NULL) {
    out->err_code = BWEN_ERR_BAD_BUF;
    return false;
  }
  if (!bwen_primal_upper(prob, beta, work_2n, out)) {
    return false;
  }
  if (!bwen_dual_lower_x32(prob, cache, beta, theta, out, stats)) {
    return false;
  }
  f64 gap_hi = f64_sub_hi(out->P_hi, out->D_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_OK;
    return true;
  }
  out->err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

/* Certified Gap-Safe screening using X_f32 + delta_j enclosure (100% sound) */
static inline u64 bwen_cert_screen_x32(const BwenProb *prob,
                                       const BwenX32Cache *cache,
                                       const f64 *theta, u8 *screen_out,
                                       BwenCertOut *out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 rad_hi = out->rad_hi;
  if (!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)) {
    return 0ULL;
  }
  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    return 0ULL;
  }
  f64 tau_hi = f64_sqrt_hi(out->tmp_hi);
  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 den_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(tau_hi) || !iv_is_finite(den_lo) || !(den_lo > 0.0)) {
    return 0ULL;
  }
  f64 coeff_hi = f64_div_hi(nu_hi, den_lo);
  f64 eta_hi = f64_div_hi(f64_mul_hi(nf, iv_eta()), den_lo);

  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (screen_out[j] == BWEN_SCREEN_ACTIVE) {
          f64 lj = prob->lo[j];
          f64 hj = prob->hi[j];
          f64 v_lo = 0.0;
          f64 v_hi = 0.0;
          if (lj == hj) {
            screen_out[j] = (lj == 0.0) ? BWEN_SCREEN_ZERO : BWEN_SCREEN_LO;
          } else if (iv_dot_x32_f64(cache, j, theta, tau_hi, coeff_hi, eta_hi,
                                    &v_lo, &v_hi)) {
            f64 delta = f64_mul_hi(cache->col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(v_lo, delta);
            f64 vhi_s = f64_add_hi(v_hi, delta);
            f64 lp = prob->lam_pos[j];
            f64 ln = prob->lam_neg[j];
            f64 rj = prob->rho[j];
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              if (lj <= 0.0 && 0.0 <= hj &&
                  (vhi_s < lp || hj <= 0.0) &&
                  (vlo_s > -ln || lj >= 0.0)) {
                screen_out[j] = BWEN_SCREEN_ZERO;
              } else if (iv_is_finite(lj)) {
                f64 base_l = (lj >= 0.0) ? lp : -ln;
                f64 thr_lo = f64_add_lo(base_l, f64_mul_lo(rj, lj));
                if (iv_is_finite(thr_lo) && vhi_s < thr_lo) {
                  screen_out[j] = BWEN_SCREEN_LO;
                }
              }
              if (screen_out[j] == BWEN_SCREEN_ACTIVE && iv_is_finite(hj)) {
                f64 base_h = (hj <= 0.0) ? -ln : lp;
                f64 thr_hi = f64_add_hi(base_h, f64_mul_hi(rj, hj));
                if (iv_is_finite(thr_hi) && vlo_s > thr_hi) {
                  screen_out[j] = BWEN_SCREEN_HI;
                }
              }
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL) {
      bool all_zero_ok = true;
      f64 grp_sq_hi = 0.0;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          all_zero_ok = false;
        }
        if (screen_out[j] == BWEN_SCREEN_ACTIVE) {
          f64 v_lo = 0.0;
          f64 v_hi = 0.0;
          if (!iv_dot_x32_f64(cache, j, theta, tau_hi, coeff_hi, eta_hi,
                              &v_lo, &v_hi)) {
            all_zero_ok = false;
          } else {
            f64 delta = f64_mul_hi(cache->col_norm_hi[j], rad_hi);
            f64 vlo_s = f64_sub_lo(v_lo, delta);
            f64 vhi_s = f64_add_hi(v_hi, delta);
            if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s)) {
              f64 lp = prob->lam_pos[j];
              f64 ln = prob->lam_neg[j];
              if (prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j] &&
                  vhi_s < lp && vlo_s > -ln) {
                screen_out[j] = BWEN_SCREEN_ZERO;
              }
              f64 sp = f64_sub_hi(vhi_s, lp);
              f64 sn = f64_sub_hi(-vlo_s, ln);
              f64 sj = iv_max(0.0, iv_max(sp, sn));
              grp_sq_hi = f64_add_hi(grp_sq_hi, f64_mul_hi(sj, sj));
            } else {
              all_zero_ok = false;
            }
          }
        }
        j = j + 1ULL;
      }
      if (all_zero_ok && iv_is_finite(grp_sq_hi) &&
          f64_sqrt_hi(grp_sq_hi) < gw) {
        j = g0;
        while (j < g1) {
          screen_out[j] = BWEN_SCREEN_ZERO;
          j = j + 1ULL;
        }
      }
    }
    g = g + 1ULL;
  }

  u64 total_screened = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (screen_out[j] != BWEN_SCREEN_ACTIVE) {
      total_screened = total_screened + 1ULL;
    }
    j = j + 1ULL;
  }
  out->screened_count = total_screened;
  return total_screened;
}

/* ============================================================================
 * Phase 1: X_f32 Inner Working-Set CD & Gap (with strictly f64 r, beta, AA)
 * ============================================================================ */

static inline f64 bwen_update_coord_bwen_x32(const BwenProb *prob,
                                             const BwenX32Cache *cache,
                                             BwenSolveState *st, u64 j) {
  if (st->screen[j] != BWEN_SCREEN_ACTIVE) {
    return 0.0;
  }
  u64 n = prob->n;
  const float *x32 = cache->X_f32 + j * n;
  f64 sj = cache->col_scale[j];
  f64 old_b = st->beta[j];
  f64 lj2 = st->col_norm2[j];
  f64 a_j = lj2 + prob->rho[j];
  f64 dot = bwen_dot_x32_f64(x32, st->r, n);
  if (sj != 1.0) {
    dot = dot * sj;
  }
  f64 c_j = dot + lj2 * old_b;
  f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j],
                                    prob->lam_neg[j],
                                    prob->lo[j], prob->hi[j]);
  f64 diff = new_b - old_b;
  if (diff != 0.0) {
    st->beta[j] = new_b;
    bwen_axpy_x32_f64(st->r, x32, -diff * sj, n);
  }
  return iv_abs(diff);
}

static inline f64 bwen_update_group_elitist_x32(const BwenProb *prob,
                                                const BwenX32Cache *cache,
                                                BwenSolveState *st, u64 g) {
  u64 n = prob->n;
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  f64 s_g = 0.0;
  if (gw > 0.0) {
    u64 j = g0;
    while (j < g1) {
      s_g = s_g + iv_abs(st->beta[j]);
      j = j + 1ULL;
    }
  }
  f64 max_diff = 0.0;
  u64 j = g0;
  while (j < g1) {
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      const float *x32 = cache->X_f32 + j * n;
      f64 sj = cache->col_scale[j];
      f64 old_b = st->beta[j];
      f64 s_other = (gw > 0.0) ? iv_max(0.0, s_g - iv_abs(old_b)) : 0.0;
      f64 lj2 = st->col_norm2[j];
      f64 a_j = lj2 + prob->rho[j] + gw;
      f64 dot = bwen_dot_x32_f64(x32, st->r, n);
      if (sj != 1.0) {
        dot = dot * sj;
      }
      f64 c_j = dot + lj2 * old_b;
      f64 add_l1 = gw * s_other;
      f64 new_b = bwen_scalar_prox_step(c_j, a_j, prob->lam_pos[j] + add_l1,
                                        prob->lam_neg[j] + add_l1,
                                        prob->lo[j], prob->hi[j]);
      f64 diff = new_b - old_b;
      if (diff != 0.0) {
        st->beta[j] = new_b;
        bwen_axpy_x32_f64(st->r, x32, -diff * sj, n);
        if (gw > 0.0) {
          s_g = s_other + iv_abs(new_b);
        }
        f64 ad = iv_abs(diff);
        if (ad > max_diff) {
          max_diff = ad;
        }
      }
    }
    j = j + 1ULL;
  }
  return max_diff;
}

static inline f64 bwen_sweep_ws_res_x32(const BwenProb *prob,
                                        const BwenX32Cache *cache,
                                        BwenSolveState *st) {
  u64 wl = st->ws_len;
  f64 md = 0.0;
  if (prob->n_groups == 0ULL) {
    u64 s = 0ULL;
    while (s < wl) {
      f64 d = bwen_update_coord_bwen_x32(prob, cache, st, st->ws_list[s]);
      if (d > md) {
        md = d;
      }
      s = s + 1ULL;
    }
    return md;
  }
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_BWEN || kd == BWEN_KIND_ELITIST) {
      d = bwen_update_group_elitist_x32(prob, cache, st, g);
    } else {
      /* GROUP_SGL inner block update stays exact in f64 */
      d = bwen_update_group_sgl(prob, st, g, 0u);
    }
    if (d > md) {
      md = d;
    }
    s = s + 1ULL;
  }
  return md;
}

/* Phase 1 Anderson step: f64 Gram/Cholesky/beta/r, X_f32 AXPY for r_tmp */
static inline bool bwen_ws_aa_step_x32(const BwenProb *prob,
                                       const BwenX32Cache *cache,
                                       BwenSolveState *st, u64 d) {
  if (!bwen_ws_aa_solve_cand(prob, st, d)) {
    return false;
  }
  u64 n = prob->n;
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * d;
  f64 *cand = aa_prev + d;
  bool ws_idx = (prob->n_groups == 0ULL && st->ws_list != NULL);

  u64 i = 0ULL;
  while (i < n) {
    st->r_tmp[i] = st->r[i];
    i = i + 1ULL;
  }
  f64 p_base = bwen_eval_primal_fast(prob, st->beta, st->r);

  u64 k = 0ULL;
  if (ws_idx) {
    while (k < d) {
      u64 j = st->ws_list[k];
      f64 cj = cand[k];
      if (!iv_is_finite(cj)) {
        st->aa_len = 0u;
        return false;
      }
      u8 sc = st->screen[j];
      if (sc == BWEN_SCREEN_ZERO) {
        cj = 0.0;
      } else if (sc == BWEN_SCREEN_LO) {
        cj = prob->lo[j];
      } else if (sc == BWEN_SCREEN_HI) {
        cj = prob->hi[j];
      } else {
        cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
      }
      cand[k] = cj;
      f64 diff = cj - st->beta[j];
      if (diff != 0.0) {
        bwen_axpy_x32_f64(st->r_tmp, cache->X_f32 + j * n,
                          -diff * cache->col_scale[j], n);
      }
      aa_prev[k] = st->beta[j];
      k = k + 1ULL;
    }
    k = 0ULL;
    while (k < d) {
      st->beta[st->ws_list[k]] = cand[k];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        f64 cj = cand[k];
        if (!iv_is_finite(cj)) {
          st->aa_len = 0u;
          return false;
        }
        u8 sc = st->screen[j];
        if (sc == BWEN_SCREEN_ZERO) {
          cj = 0.0;
        } else if (sc == BWEN_SCREEN_LO) {
          cj = prob->lo[j];
        } else if (sc == BWEN_SCREEN_HI) {
          cj = prob->hi[j];
        } else {
          cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
        }
        cand[k] = cj;
        f64 diff = cj - st->beta[j];
        if (diff != 0.0) {
          bwen_axpy_x32_f64(st->r_tmp, cache->X_f32 + j * n,
                            -diff * cache->col_scale[j], n);
        }
        aa_prev[k] = st->beta[j];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
    j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        st->beta[j] = cand[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  f64 p_cand = bwen_eval_primal_fast(prob, st->beta, st->r_tmp);
  if (iv_is_finite(p_cand) && iv_is_finite(p_base) && p_cand < p_base) {
    i = 0ULL;
    while (i < n) {
      st->r[i] = st->r_tmp[i];
      i = i + 1ULL;
    }
    return true;
  }
  if (ws_idx) {
    k = 0ULL;
    while (k < d) {
      st->beta[st->ws_list[k]] = aa_prev[k];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        st->beta[j] = aa_prev[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  st->aa_len = 0u;
  return false;
}

static inline f64 bwen_ws_gap_x32(const BwenProb *prob,
                                  const BwenX32Cache *cache,
                                  BwenSolveState *st,
                                  const f64 *th, u32 pzc) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  if (prob->n_groups != 0ULL) {
    return bwen_ws_gap(prob, st, th, pzc);
  }
  f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
  f64 a = 1.0;
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);
  u64 s = 0ULL;
  while (s < wl) {
    u64 j = st->ws_list[s];
    f64 vj = bwen_dot_x32_f64(cache->X_f32 + j * n, th, n);
    if (!cache->all_unit_scale) {
      vj = vj * cache->col_scale[j];
    }
    st->beta_tmp[s] = vj;
    if (prob->rho[j] == 0.0) {
      if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
        f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
        if (aj < a) {
          a = aj;
        }
      }
      if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
        f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
        if (aj < a) {
          a = aj;
        }
      }
    }
    s = s + 1ULL;
  }
  if (!(a > 0.0)) {
    a = 0.0;
  }
  if (pzc != 0u && tt > 0.0) {
    f64 ao = yt / tt;
    if (ao < 0.0) {
      a = 0.0;
    } else if (ao < a) {
      a = ao;
    }
  }
  f64 df = a * yt - 0.5 * a * a * tt;
  if (pzc != 0u) {
    return (P > df) ? (P - df) : 0.0;
  }
  f64 om = 0.0;
  s = 0ULL;
  while (s < wl) {
    f64 cj = bwen_coord_conj_rn(prob, st->ws_list[s], a * st->beta_tmp[s]);
    if (!iv_is_finite(cj)) {
      return iv_pinf();
    }
    om = om + cj;
    s = s + 1ULL;
  }
  f64 D = df - om;
  return (P > D) ? (P - D) : 0.0;
}

/* ============================================================================
 * 3-Phase Mixed-Precision Stage-1 Solver (`bwen_solve_mixed_f32_cached`)
 * ============================================================================ */

static inline void bwen_mixed_init_group_norms(const BwenProb *prob,
                                               BwenSolveState *st) {
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 frob = 0.0;
    u64 j = g0;
    while (j < g1) {
      frob = frob + st->col_norm2[j];
      j = j + 1ULL;
    }
    st->grp_frob[g] = frob;
    if (kd == BWEN_KIND_GROUP_SGL && (g1 - g0) >= 2ULL && frob > 0.0) {
      st->grp_lip[g] = -1.0;
    } else {
      st->grp_lip[g] = frob;
    }
    g = g + 1ULL;
  }
}

/* Outer KKT/dual scan: Phase 1 pure X_f32; Phase 2 X_f64 on W + X_f32 w/ fallback */
static inline void bwen_mixed_outer_scan(const BwenProb *prob,
                                         const BwenX32Cache *cache,
                                         BwenSolveState *st,
                                         const f64 *theta_ext,
                                         f64 *v_ext,
                                         bool has_ext,
                                         bool in_phase1) {
  u64 n = prob->n;
  u64 p = prob->p;
  bool pure_bwen = (prob->n_groups == 0ULL);
  bool unit_sc = cache->all_unit_scale;
  f64 r_norm = 0.0;
  f64 ext_norm = 0.0;
  if (!in_phase1) {
    r_norm = c0_f64_sqrt(bwen_fast_dot(st->r, st->r, n));
    if (has_ext) {
      ext_norm = c0_f64_sqrt(bwen_fast_dot(theta_ext, theta_ext, n));
    }
  }

  u64 j = 0ULL;
  while (j < p) {
    if (st->screen[j] == BWEN_SCREEN_ZERO &&
        prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j]) {
      st->v_r[j] = 0.0;
      v_ext[j] = 0.0;
      j = j + 1ULL;
      continue;
    }

    if (in_phase1) {
      const float *x32 = cache->X_f32 + j * n;
      f64 sj = unit_sc ? 1.0 : cache->col_scale[j];
      if (has_ext) {
        f64 vr = 0.0;
        f64 ve = 0.0;
        bwen_dot2_x32_f64(x32, st->r, theta_ext, n, &vr, &ve);
        st->v_r[j] = unit_sc ? vr : (vr * sj);
        v_ext[j] = unit_sc ? ve : (ve * sj);
      } else {
        f64 vr = bwen_dot_x32_f64(x32, st->r, n);
        st->v_r[j] = unit_sc ? vr : (vr * sj);
        v_ext[j] = 0.0;
      }
      j = j + 1ULL;
      continue;
    }

    /* Phase 2: exact f64 on active working set, X_f32 + borderline fallback off W */
    bool active_j = (st->beta[j] != 0.0) ||
                    (pure_bwen ? (st->ws_coord[j] != 0u) : false);
    if (!active_j && !pure_bwen) {
      active_j = (st->ws_coord[j] != 0u);
    }
    if (active_j) {
      if (has_ext) {
        bwen_fast_dot2(prob->X + j * n, st->r, theta_ext, n,
                       st->v_r + j, v_ext + j);
      } else {
        st->v_r[j] = bwen_fast_dot(prob->X + j * n, st->r, n);
        v_ext[j] = 0.0;
      }
      j = j + 1ULL;
      continue;
    }

    const float *x32 = cache->X_f32 + j * n;
    f64 sj = unit_sc ? 1.0 : cache->col_scale[j];
    f64 vr = 0.0;
    f64 ve = 0.0;
    if (has_ext) {
      bwen_dot2_x32_f64(x32, st->r, theta_ext, n, &vr, &ve);
      if (!unit_sc) {
        vr = vr * sj;
        ve = ve * sj;
      }
    } else {
      vr = bwen_dot_x32_f64(x32, st->r, n);
      if (!unit_sc) {
        vr = vr * sj;
      }
    }

    f64 dr = cache->delta_hi[j] * r_norm;
    bool border_r = (!iv_is_finite(vr)) ||
                    (prob->rho[j] > 0.0) ||
                    (prob->lo[j] > 0.0) || (prob->hi[j] < 0.0) ||
                    (vr + dr >= prob->lam_pos[j]) ||
                    (-vr + dr >= prob->lam_neg[j]);
    bool border_e = false;
    if (has_ext) {
      f64 de = cache->delta_hi[j] * ext_norm;
      border_e = (!iv_is_finite(ve)) ||
                 (prob->rho[j] > 0.0) ||
                 (prob->lo[j] > 0.0) || (prob->hi[j] < 0.0) ||
                 (ve + de >= prob->lam_pos[j]) ||
                 (-ve + de >= prob->lam_neg[j]);
    }
    if (border_r && border_e) {
      bwen_fast_dot2(prob->X + j * n, st->r, theta_ext, n, &vr, &ve);
    } else if (border_r) {
      vr = bwen_fast_dot(prob->X + j * n, st->r, n);
    } else if (border_e) {
      ve = bwen_fast_dot(prob->X + j * n, theta_ext, n);
    }
    st->v_r[j] = vr;
    v_ext[j] = ve;
    j = j + 1ULL;
  }
}

static inline bool bwen_solve_mixed_f32_cached(const BwenProb *prob,
                                               const BwenX32Cache *cache,
                                               const BwenSolveCfg *cfg,
                                               BwenSolveState *st,
                                               bool xy_in_vr,
                                               BwenX32CertStats *stats_out) {
  if (prob == NULL || cache == NULL || cfg == NULL || st == NULL) {
    if (st != NULL) {
      st->cert.err_code = BWEN_ERR_BAD_PROB;
    }
    return false;
  }
  if (!bwen_validate_prob_meta(prob) ||
      cache->n != prob->n || cache->p != prob->p || cache->X_f32 == NULL ||
      cache->col_scale == NULL || cache->col_norm2 == NULL ||
      cache->col_norm_hi == NULL || cache->cn32_hi == NULL ||
      cache->delta_hi == NULL ||
      !iv_is_finite(cfg->tol) || !(cfg->tol >= 0.0)) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }

  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  bool pure_bwen = (prob->n_groups == 0ULL);
  bool screen_en = ((cfg->enable_screen & 1u) != 0u);
  u64 max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters;
  u32 check_freq = (cfg->check_freq == 0u) ? 10u : cfg->check_freq;

  bool all_zero_beta = true;
  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    st->ws_coord[j] = 0u;
    st->col_norm2[j] = cache->col_norm2[j];
    st->col_norm_hi[j] = cache->col_norm_hi[j];
    if (cfg->warm_start == 0u) {
      st->beta[j] = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    } else {
      f64 bj = st->beta[j];
      st->beta[j] = iv_is_finite(bj) ? iv_clamp(bj, prob->lo[j], prob->hi[j])
                                     : iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    }
    if (st->beta[j] != 0.0) {
      all_zero_beta = false;
    }
    j = j + 1ULL;
  }
  u64 g = 0ULL;
  while (g < ng) {
    st->ws_grp[g] = 0u;
    g = g + 1ULL;
  }
  bwen_mixed_init_group_norms(prob, st);

  bool use_fast_tier = (cfg->anderson_m > 0u) && (st->extra_pool != NULL) &&
                       (st->extra_bytes >= 35ULL * 8ULL + 3ULL * p * 8ULL) &&
                       (st->aa_mat != NULL) && (st->ws_list != NULL) &&
                       (st->v_r != NULL);
  if (!use_fast_tier) {
    /* Fall back cleanly to pure monotone f64 tier if m == 0 or core-only buf */
    return bwen_solve_core_ex(prob, cfg, st, 1u);
  }

  bool vr_ready_outer0 = (xy_in_vr && all_zero_beta);
  if (vr_ready_outer0) {
    u64 i = 0ULL;
    while (i < n) {
      st->r[i] = prob->y[i];
      i = i + 1ULL;
    }
  }

  u32 cls = bwen_classify_prob(prob);
  u32 pzc = cls & 1u;
  bool use_exact_dual = ((cls & 6u) != 0u);

  f64 *v_ext = (f64 *)(st->extra_pool + 35ULL * 8ULL + 2ULL * p * 8ULL);
  f64 *theta_ext = (st->dual_k_cap > 0u)
                       ? (f64 *)(st->extra_pool + bwen_pool_dual_off(p))
                       : NULL;
  if (theta_ext != NULL) {
    u64 i = 0ULL;
    while (i < n) {
      theta_ext[i] = 0.0;
      i = i + 1ULL;
    }
  }

  f64 phase2_thr = iv_max(1e-4, 100.0 * cfg->tol);
  bool in_phase1 = true;
  f64 global_gap = iv_pinf();
  f64 prev_gap = iv_pinf();
  f64 tol_int = 0.5 * cfg->tol;
  u64 outer = 0ULL;
  u64 cov_cap = bwen_pool_cov_cap(prob, st);
  u64 aa_max_dim = bwen_pool_aa_max_dim(prob, st);
  f64 prev_primal = iv_pinf();
  u64 act_len = 0ULL;
  if (cov_cap > 0ULL) {
    f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
    u32 *act_slot = (u32 *)(G_act + cov_cap * cov_cap + 3ULL * cov_cap + p);
    j = 0ULL;
    while (j < p) {
      act_slot[j] = 0xFFFFFFFFu;
      j = j + 1ULL;
    }
  }

  while (st->iters < max_iters && outer < 800ULL) {
    bool skip_outer_scan = (outer == 0ULL && vr_ready_outer0);
    if (!skip_outer_scan) {
      /* Exact f64 sparse residual refresh (touches only nnz columns) */
      bwen_refresh_residual(prob, st->beta, st->r);
    }
    f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
    f64 p_eps = 64.0 * iv_u() * iv_max(1.0, iv_abs(prev_primal));

    bool did_mono_fallback = false;
    if (outer > 0ULL && (!iv_is_finite(P) || P > prev_primal + p_eps)) {
      j = 0ULL;
      while (j < p) {
        st->beta[j] = st->beta_prev[j];
        st->screen[j] = BWEN_SCREEN_ACTIVE;
        j = j + 1ULL;
      }
      in_phase1 = false;
      bwen_refresh_residual(prob, st->beta, st->r);
      bwen_monotone_block_cycle(prob, st);
      st->iters = st->iters + 1ULL;
      bwen_refresh_residual(prob, st->beta, st->r);
      P = bwen_eval_primal_fast(prob, st->beta, st->r);
      did_mono_fallback = true;
      if (theta_ext != NULL) {
        u64 i = 0ULL;
        while (i < n) {
          theta_ext[i] = 0.0;
          i = i + 1ULL;
        }
      }
    }

    bool has_ext = (!skip_outer_scan) && (theta_ext != NULL) &&
                   (outer > 0ULL) &&
                   (bwen_fast_dot(theta_ext, theta_ext, n) > 0.0);
    if (skip_outer_scan) {
      j = 0ULL;
      while (j < p) {
        v_ext[j] = 0.0;
        j = j + 1ULL;
      }
    } else {
      bwen_mixed_outer_scan(prob, cache, st, theta_ext, v_ext,
                            has_ext, in_phase1);
    }

    bool screen_changed_r = false;
    if (use_exact_dual) {
      if (bwen_rescale_dual_for_beta(prob, st->beta, st->r,
                                     st->theta, &st->cert) &&
          bwen_check_cert_x32(prob, cache, st->beta, st->theta, cfg->tol,
                              st->work_2n, &st->cert, stats_out)) {
        return true;
      }
      global_gap = st->cert.gap_hi;
    } else {
      f64 D_r = bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
      f64 a_r = st->alpha_tmp;
      f64 D_best = D_r;
      f64 a_best = a_r;
      bool use_ext = false;
      if (has_ext) {
        f64 D_ext = bwen_dual_from_v(prob, theta_ext, v_ext, pzc, st);
        f64 a_ext = st->alpha_tmp;
        if (D_ext > D_best) {
          D_best = D_ext;
          a_best = a_ext;
          use_ext = true;
        }
      }
      const f64 *th_src = use_ext ? theta_ext : st->r;
      const f64 *v_best = use_ext ? v_ext : st->v_r;
      f64 nudge = 1.0 - 64.0 * (f64)(n + 1ULL) * iv_u();
      if (nudge < 0.99999999) {
        nudge = 0.99999999;
      }
      f64 a_safe = (pzc != 0u) ? (a_best * nudge) : a_best;
      u64 i = 0ULL;
      while (i < n) {
        st->theta[i] = a_safe * th_src[i];
        i = i + 1ULL;
      }
      global_gap = (P > D_best) ? (P - D_best) : 0.0;

      if (screen_en && !in_phase1) {
        screen_changed_r = bwen_fast_screen(prob, st, v_best, a_best,
                                            global_gap, P);
      } else if (screen_en && in_phase1) {
        /* Conservative screening in Phase 1 (pad by f32 quantization margin) */
        f64 r_n = c0_f64_sqrt(bwen_fast_dot(th_src, th_src, n));
        f64 gap_pad = global_gap + 1e-6 * r_n * r_n;
        screen_changed_r = bwen_fast_screen(prob, st, v_best, a_best,
                                            gap_pad, P);
      }

      /* Phase 1 -> Phase 2 transition */
      if (in_phase1 && global_gap <= phase2_thr) {
        in_phase1 = false;
      }

      /* Phase 3: Verified exit via two-tier X_f32 + delta_j checker */
      if (global_gap <= tol_int || cfg->tol == 0.0) {
        bool cert_ok = bwen_check_cert_x32(prob, cache, st->beta, st->theta,
                                           cfg->tol, st->work_2n,
                                           &st->cert, stats_out);
        if (!cert_ok) {
          if (bwen_rescale_dual_for_beta(prob, st->beta, st->r,
                                         st->theta, &st->cert)) {
            cert_ok = bwen_check_cert_x32(prob, cache, st->beta, st->theta,
                                          cfg->tol, st->work_2n,
                                          &st->cert, stats_out);
          }
        }
        if (cert_ok) {
          return true;
        }
        in_phase1 = false;
        if (st->cert.gap_hi > 10.0 * cfg->tol) {
          j = 0ULL;
          while (j < p) {
            st->screen[j] = BWEN_SCREEN_ACTIVE;
            j = j + 1ULL;
          }
        }
        tol_int = iv_max(1e-15, tol_int * 0.2);
      }
    }

    /* Stall safeguard: escalate to Phase 2 (or run monotone f64 cycle) */
    if (outer > 0ULL && !did_mono_fallback &&
        !(P < prev_primal - p_eps) && !(global_gap < 0.9 * prev_gap)) {
      if (in_phase1) {
        in_phase1 = false;
      } else {
        j = 0ULL;
        while (j < p) {
          st->screen[j] = BWEN_SCREEN_ACTIVE;
          j = j + 1ULL;
        }
        bwen_monotone_block_cycle(prob, st);
        st->iters = st->iters + 1ULL;
        bwen_refresh_residual(prob, st->beta, st->r);
        P = bwen_eval_primal_fast(prob, st->beta, st->r);
        bwen_mixed_outer_scan(prob, cache, st, theta_ext, v_ext, false, false);
        screen_changed_r = false;
      }
    }
    prev_primal = P;
    prev_gap = global_gap;

    j = 0ULL;
    while (j < p) {
      st->beta_prev[j] = st->beta[j];
      j = j + 1ULL;
    }

    bwen_expand_working_set(prob, st, outer);

    /* Persistent incremental active-set Gram cache (strictly f64) */
    bool use_cov = false;
    if (pure_bwen && cov_cap > 0ULL && st->ws_len > 0ULL) {
      f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
      const u32 *act_slot =
          (const u32 *)(G_act + cov_cap * cov_cap + 3ULL * cov_cap + p);
      u64 n_new = 0ULL;
      u64 kk = 0ULL;
      while (kk < st->ws_len) {
        if (act_slot[st->ws_list[kk]] == 0xFFFFFFFFu) {
          n_new = n_new + 1ULL;
        }
        kk = kk + 1ULL;
      }
      if (act_len + n_new <= cov_cap && act_len + n_new <= n / 2ULL) {
        use_cov = true;
        act_len = bwen_cov_sync_ws(prob, st, cov_cap, act_len,
                                   (screen_changed_r || in_phase1) ? 0u : 1u);
      }
    }

    u64 aa_dim = st->ws_len;
    if (!pure_bwen) {
      aa_dim = 0ULL;
      j = 0ULL;
      while (j < p) {
        st->ws_coord[j] = 0u;
        j = j + 1ULL;
      }
      u64 s = 0ULL;
      while (s < st->ws_len) {
        u64 gg = st->ws_list[s];
        u64 g0 = bwen_grp_start(prob, gg);
        u64 g1 = bwen_grp_end(prob, gg);
        j = g0;
        while (j < g1) {
          if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
            st->ws_coord[j] = 1u;
            aa_dim = aa_dim + 1ULL;
          }
          j = j + 1ULL;
        }
        s = s + 1ULL;
      }
    }
    bool allow_aa = (aa_dim > 0ULL) && (aa_dim <= aa_max_dim);
    u64 aa_stride = (n < 128ULL && !use_cov) ? 8ULL : 4ULL;
    u64 aa_next = aa_stride;

    st->aa_len = 0u;
    if (!use_cov) {
      st->r_hist_len = 0u;
      if (theta_ext != NULL) {
        u64 i = 0ULL;
        while (i < n) {
          theta_ext[i] = 0.0;
          i = i + 1ULL;
        }
      }
    } else if (theta_ext != NULL) {
      bwen_dual_hist_push(st, n, p);
      bwen_build_dual_extrap(st, n, p);
    }

    f64 ws_target = iv_max(0.3 * global_gap, 0.25 * tol_int);
    if (in_phase1 && ws_target < 0.1 * phase2_thr) {
      ws_target = 0.1 * phase2_thr;
    }
    f64 inner_delta_tol = iv_max(1e-24, 1e-8 * ws_target);
    u64 n_units = pure_bwen ? p : ng;
    u64 max_inner = use_cov ? 500ULL
                            : ((st->ws_len * 4ULL < n_units) ? 300ULL : 120ULL);
    u64 inner_chk = (u64)check_freq;

    u64 it = 1ULL;
    while (it <= max_inner && st->iters < max_iters) {
      if (allow_aa) {
        u64 base = bwen_pool_aa_off(prob, st);
        u64 mp1 = (u64)st->aa_cap + 1ULL;
        f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * aa_dim;
        u64 k = 0ULL;
        if (pure_bwen) {
          while (k < aa_dim) {
            aa_prev[k] = st->beta[st->ws_list[k]];
            k = k + 1ULL;
          }
        } else {
          j = 0ULL;
          while (j < p && k < aa_dim) {
            if (st->ws_coord[j] != 0u) {
              aa_prev[k] = st->beta[j];
              k = k + 1ULL;
            }
            j = j + 1ULL;
          }
        }
      }

      f64 md = 0.0;
      if (use_cov) {
        md = bwen_sweep_ws_cov(prob, st, cov_cap, act_len);
      } else if (in_phase1) {
        md = bwen_sweep_ws_res_x32(prob, cache, st);
      } else {
        md = bwen_sweep_ws_res(prob, st);
      }
      st->iters = st->iters + 1ULL;
      if (use_cov) {
        if (md <= 1e-24 || (it >= 8ULL && md <= inner_delta_tol)) {
          break;
        }
      } else {
        if (md <= 1e-15) {
          break;
        }
      }

      if (allow_aa && it >= 2ULL) {
        bwen_ws_aa_push(prob, st, aa_dim);
        if (st->aa_len >= 3u && it >= aa_next) {
          bool aa_ok = false;
          if (use_cov) {
            aa_ok = bwen_ws_aa_step_cov(prob, st, aa_dim, cov_cap, act_len);
          } else if (in_phase1) {
            aa_ok = bwen_ws_aa_step_x32(prob, cache, st, aa_dim);
          } else {
            aa_ok = bwen_ws_aa_step(prob, st, aa_dim);
          }
          if (aa_ok) {
            aa_stride = 4ULL;
          } else {
            aa_stride = (aa_stride < 32ULL) ? (aa_stride * 2ULL) : 32ULL;
          }
          aa_next = it + aa_stride;
        }
      }

      if (!use_cov && (it % inner_chk) == 0ULL) {
        bool got_ext = false;
        if (theta_ext != NULL) {
          bwen_dual_hist_push(st, n, p);
          got_ext = bwen_build_dual_extrap(st, n, p);
        }
        if (!use_exact_dual) {
          f64 gw_val = in_phase1 ? bwen_ws_gap_x32(prob, cache, st, st->r, pzc)
                                 : bwen_ws_gap(prob, st, st->r, pzc);
          if (got_ext && theta_ext != NULL) {
            f64 ge = in_phase1
                         ? bwen_ws_gap_x32(prob, cache, st, theta_ext, pzc)
                         : bwen_ws_gap(prob, st, theta_ext, pzc);
            if (ge < gw_val) {
              gw_val = ge;
            }
          }
          if (gw_val <= ws_target) {
            break;
          }
        } else {
          break;
        }
      }
      it = it + 1ULL;
    }
    outer = outer + 1ULL;
  }

  /* Final exact refresh + Phase 3 certified exit */
  bwen_refresh_residual(prob, st->beta, st->r);
  if (bwen_rescale_dual_for_beta(prob, st->beta, st->r,
                                 st->theta, &st->cert)) {
    return bwen_check_cert_x32(prob, cache, st->beta, st->theta, cfg->tol,
                               st->work_2n, &st->cert, stats_out);
  }
  return false;
}

/* One-shot mixed-precision solver: builds X_f32 cache + runs 3-phase solver */
static inline bool bwen_solve_mixed_f32(const BwenProb *prob,
                                        const BwenSolveCfg *cfg,
                                        BwenSolveState *st,
                                        BwenX32CertStats *stats_out) {
  if (prob == NULL || cfg == NULL || st == NULL) {
    if (st != NULL) {
      st->cert.err_code = BWEN_ERR_BAD_PROB;
    }
    return false;
  }
  if (!bwen_validate_prob_meta(prob)) {
    st->cert.err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  BwenX32Cache cache;
  if (!bwen_x32_cache_alloc(prob->n, prob->p, &cache)) {
    st->cert.err_code = BWEN_ERR_BAD_BUF;
    return false;
  }
  bool use_xy = (cfg->warm_start == 0u) && (cfg->anderson_m > 0u) &&
                (st->extra_pool != NULL);
  f64 *xy_dst = use_xy ? st->v_r : NULL;
  if (!bwen_build_x32_cache(prob, &cache, xy_dst)) {
    bwen_x32_cache_free(&cache);
    st->cert.err_code = BWEN_ERR_PRIMAL_NONFIN;
    return false;
  }
  bool ok = bwen_solve_mixed_f32_cached(prob, &cache, cfg, st,
                                        use_xy, stats_out);
  bwen_x32_cache_free(&cache);
  return ok;
}

#endif /* LEANQBE_NUMOPT_BWEN_MIXED_PREC_H */
