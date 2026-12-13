#ifndef LEANQBE_NUMOPT_IV64_H
#define LEANQBE_NUMOPT_IV64_H

/*
 * iv64.h - Zero-MXCSR IEEE-754 binary64 outward-rounded interval arithmetic
 * and fast Rump/Higham certified dot product.
 *
 * Dual-compiled in pure LeanQbe C0 and host C++17/C99:
 *   - Uses only f64 RN-even ops + c0_f64_to_bits / c0_bits_to_f64 +
 *     c0_f64_abs / c0_f64_sqrt.
 *   - <= 6 arguments per function, 0 recursion, 0 malloc, 0 &local,
 *     0 local arrays, no f64 in multi-return tuples.
 */

#include "c0.h"

#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
#define BWEN_FN static
#else
#define BWEN_FN static inline
#endif

#if !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
static inline f64 iv_host_f64_abs(f64 x) {
  return c0_bits_to_f64(c0_f64_to_bits(x) & 0x7FFFFFFFFFFFFFFFULL);
}

static inline f64 iv_host_f64_sqrt(f64 x) {
  if (!(x >= 0.0)) {
    return c0_bits_to_f64(0x7FF8000000000000ULL);
  }
  return __builtin_sqrt(x);
}

#ifndef c0_f64_abs
#define c0_f64_abs(x) iv_host_f64_abs((x))
#endif

#ifndef c0_f64_sqrt
#define c0_f64_sqrt(x) iv_host_f64_sqrt((x))
#endif
#endif /* !LEANQBE_C0 && !__LEANQBE_C0__ */

#define IV64_SIGN_MASK  0x8000000000000000ULL
#define IV64_ABS_MASK   0x7FFFFFFFFFFFFFFFULL
#define IV64_EXP_MASK   0x7FF0000000000000ULL
#define IV64_PINF_BITS  0x7FF0000000000000ULL
#define IV64_NINF_BITS  0xFFF0000000000000ULL
#define IV64_QNAN_BITS  0x7FF8000000000000ULL
#define IV64_U_BITS     0x3CA0000000000000ULL /* 2^-53  = 1.1102230246251565e-16 */
#define IV64_ETA_BITS   0x0000000000000001ULL /* 2^-1074 (min positive subnormal) */
#define IV64_DOT_MAX_N  2251799813685248ULL   /* 2^51 => n * u < 0.25 strictly */

static inline f64 iv_pinf(void) {
  return c0_bits_to_f64(IV64_PINF_BITS);
}

static inline f64 iv_ninf(void) {
  return c0_bits_to_f64(IV64_NINF_BITS);
}

static inline f64 iv_qnan(void) {
  return c0_bits_to_f64(IV64_QNAN_BITS);
}

static inline f64 iv_u(void) {
  return c0_bits_to_f64(IV64_U_BITS);
}

static inline f64 iv_eta(void) {
  return c0_bits_to_f64(IV64_ETA_BITS);
}

/* IEEE-754 binary64 classification (bit-exact, immune to NaN comparison quirks) */
static inline bool iv_is_nan(f64 x) {
  u64 mag = c0_f64_to_bits(x) & IV64_ABS_MASK;
  return mag > IV64_EXP_MASK;
}

static inline bool iv_is_finite(f64 x) {
  u64 exp = c0_f64_to_bits(x) & IV64_EXP_MASK;
  return exp != IV64_EXP_MASK;
}

static inline bool iv_is_inf(f64 x) {
  u64 mag = c0_f64_to_bits(x) & IV64_ABS_MASK;
  return mag == IV64_EXP_MASK;
}

static inline f64 iv_abs(f64 x) {
  return c0_f64_abs(x);
}

static inline f64 iv_min(f64 a, f64 b) {
  if (iv_is_nan(a)) { return iv_qnan(); }
  if (iv_is_nan(b)) { return iv_qnan(); }
  return (a < b) ? a : b;
}

static inline f64 iv_max(f64 a, f64 b) {
  if (iv_is_nan(a)) { return iv_qnan(); }
  if (iv_is_nan(b)) { return iv_qnan(); }
  return (a > b) ? a : b;
}

static inline f64 iv_clamp(f64 x, f64 lo, f64 hi) {
  if (iv_is_nan(x) || iv_is_nan(lo) || iv_is_nan(hi)) {
    return iv_qnan();
  }
  if (x < lo) { return lo; }
  if (x > hi) { return hi; }
  return x;
}

/*
 * Exact zero-MXCSR outward-rounding bit steps:
 *   - f64_next_up(x): smallest binary64 > x (+Inf -> +Inf, -Inf -> -MAX_FINITE,
 *     +-0.0 -> +eta, -eta -> +0.0, +MAX_FINITE -> +Inf, NaN -> qNaN).
 *   - f64_next_dn(x): largest  binary64 < x (-Inf -> -Inf, +Inf -> +MAX_FINITE,
 *     +-0.0 -> -eta, +eta -> +0.0, -MAX_FINITE -> -Inf, NaN -> qNaN).
 */
BWEN_FN f64 f64_next_up(f64 x) {
  u64 u = c0_f64_to_bits(x);
  u64 mag = u & IV64_ABS_MASK;
  if (mag > IV64_EXP_MASK) {
    return iv_qnan();
  }
  if (u == IV64_PINF_BITS) {
    return x;
  }
  if (mag == 0ULL) {
    return c0_bits_to_f64(IV64_ETA_BITS);
  }
  if ((u & IV64_SIGN_MASK) != 0ULL) {
    u64 nu = u - 1ULL;
    if (nu == IV64_SIGN_MASK) {
      return 0.0;
    }
    return c0_bits_to_f64(nu);
  }
  return c0_bits_to_f64(u + 1ULL);
}

BWEN_FN f64 f64_next_dn(f64 x) {
  u64 u = c0_f64_to_bits(x);
  u64 mag = u & IV64_ABS_MASK;
  if (mag > IV64_EXP_MASK) {
    return iv_qnan();
  }
  if (u == IV64_NINF_BITS) {
    return x;
  }
  if (mag == 0ULL) {
    return c0_bits_to_f64(IV64_SIGN_MASK | IV64_ETA_BITS);
  }
  if ((u & IV64_SIGN_MASK) == 0ULL) {
    return c0_bits_to_f64(u - 1ULL);
  }
  return c0_bits_to_f64(u + 1ULL);
}

/*
 * Outward-rounded binary & unary operations via IEEE-754 RN-even + 1-ULP step.
 * Sound for every finite real result z (normal, subnormal, power-of-2, or
 * overflow): f64_next_dn(RN(z)) <= z <= f64_next_up(RN(z)).
 */
BWEN_FN f64 f64_add_lo(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b)) { return iv_qnan(); }
  if (b == 0.0) { return a; }
  if (a == 0.0) { return b; }
  return f64_next_dn(a + b);
}

BWEN_FN f64 f64_add_hi(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b)) { return iv_qnan(); }
  if (b == 0.0) { return a; }
  if (a == 0.0) { return b; }
  return f64_next_up(a + b);
}

BWEN_FN f64 f64_sub_lo(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b)) { return iv_qnan(); }
  if (b == 0.0) { return a; }
  if (a == 0.0) { return -b; }
  return f64_next_dn(a - b);
}

BWEN_FN f64 f64_sub_hi(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b)) { return iv_qnan(); }
  if (b == 0.0) { return a; }
  if (a == 0.0) { return -b; }
  return f64_next_up(a - b);
}

BWEN_FN f64 f64_mul_lo(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b)) { return iv_qnan(); }
  if (a == 0.0 || b == 0.0) { return 0.0; }
  return f64_next_dn(a * b);
}

BWEN_FN f64 f64_mul_hi(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b)) { return iv_qnan(); }
  if (a == 0.0 || b == 0.0) { return 0.0; }
  return f64_next_up(a * b);
}

BWEN_FN f64 f64_div_lo(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b) || b == 0.0) { return iv_qnan(); }
  if (a == 0.0) { return 0.0; }
  return f64_next_dn(a / b);
}

BWEN_FN f64 f64_div_hi(f64 a, f64 b) {
  if (!iv_is_finite(a) || !iv_is_finite(b) || b == 0.0) { return iv_qnan(); }
  if (a == 0.0) { return 0.0; }
  return f64_next_up(a / b);
}

BWEN_FN f64 f64_sqrt_lo(f64 x) {
  if (!iv_is_finite(x) || x < 0.0) { return iv_qnan(); }
  if (x == 0.0) { return 0.0; }
  f64 r = c0_f64_sqrt(x);
  f64 lo = f64_next_dn(r);
  return (lo < 0.0) ? 0.0 : lo;
}

BWEN_FN f64 f64_sqrt_hi(f64 x) {
  if (!iv_is_finite(x) || x < 0.0) { return iv_qnan(); }
  if (x == 0.0) { return 0.0; }
  return f64_next_up(c0_f64_sqrt(x));
}

/*
 * Fast Rump/Higham certified dot product:
 *   Computes finite [lo, hi] such that lo <= sum_{i=0}^{n-1} a[i]*b[i] <= hi.
 *   Uses 4-way unrolled RN-even accumulation of s = sum fl(a_i*b_i) and
 *   abs_s = sum |fl(a_i*b_i)|, plus ONE end-of-loop rigorous error enclosure:
 *     |s - sum a_i*b_i| <= (n*u / (1 - 2*n*u)) * abs_s + n * eta
 *   accounting for both summation rounding AND rounding of abs_s itself.
 *   Fails closed (*lo_out = -Inf, *hi_out = +Inf, returns false) if n*u >= 0.25
 *   or any input/intermediate overflows or is non-finite.
 */
BWEN_FN bool iv_dot_f64(const f64 *a, const f64 *b, u64 n,
                              f64 *lo_out, f64 *hi_out) {
  if (n == 0ULL) {
    *lo_out = 0.0;
    *hi_out = 0.0;
    return true;
  }
  if (n >= IV64_DOT_MAX_N) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }

  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  f64 a0 = 0.0;
  f64 a1 = 0.0;
  f64 a2 = 0.0;
  f64 a3 = 0.0;

  u64 i = 0ULL;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    f64 p0 = a[i] * b[i];
    f64 p1 = a[i + 1ULL] * b[i + 1ULL];
    f64 p2 = a[i + 2ULL] * b[i + 2ULL];
    f64 p3 = a[i + 3ULL] * b[i + 3ULL];
    s0 = s0 + p0;
    s1 = s1 + p1;
    s2 = s2 + p2;
    s3 = s3 + p3;
    a0 = a0 + iv_abs(p0);
    a1 = a1 + iv_abs(p1);
    a2 = a2 + iv_abs(p2);
    a3 = a3 + iv_abs(p3);
    i = i + 4ULL;
  }

  f64 s = (s0 + s1) + (s2 + s3);
  f64 abs_s = (a0 + a1) + (a2 + a3);

  while (i < n) {
    f64 pi = a[i] * b[i];
    s = s + pi;
    abs_s = abs_s + iv_abs(pi);
    i = i + 1ULL;
  }

  if (!iv_is_finite(s) || !iv_is_finite(abs_s)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }

  /*
   * Exact-zero fast path: if abs_s == 0.0 and every term has a[k] == 0.0 or
   * b[k] == 0.0 (no underflow from two non-zero subnormals), the mathematical
   * dot product is identically 0.0.
   */
  if (abs_s == 0.0) {
    bool exact_zero = true;
    u64 k = 0ULL;
    while (k < n) {
      if (a[k] != 0.0 && b[k] != 0.0) {
        exact_zero = false;
        break;
      }
      k = k + 1ULL;
    }
    if (exact_zero) {
      *lo_out = 0.0;
      *hi_out = 0.0;
      return true;
    }
  }

  f64 nf = (f64)n;
  f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 two_nu_hi = f64_mul_hi(2.0, nu_hi);
  f64 denom_lo = f64_sub_lo(1.0, two_nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
  f64 err_hi = f64_add_hi(f64_mul_hi(coeff_hi, abs_s), f64_mul_hi(nf, iv_eta()));
  f64 lo = f64_sub_lo(s, err_hi);
  f64 hi = f64_add_hi(s, err_hi);
  if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  *lo_out = lo;
  *hi_out = hi;
  return true;
}

BWEN_FN bool iv_norm2_sq_f64(const f64 *a, u64 n,
                                   f64 *lo_out, f64 *hi_out) {
  if (!iv_dot_f64(a, a, n, lo_out, hi_out)) {
    return false;
  }
  if (*lo_out < 0.0) {
    *lo_out = 0.0;
  }
  return true;
}

/*
 * Zero-abs_s Cauchy-Schwarz certified dot product (Theorem 1):
 *   Uses a pure 4-way unrolled RN-even FMA/mul+add loop (zero abs_s, zero fabs,
 *   zero division) plus a caller-precomputed Cauchy-Schwarz error radius err_hi
 *   >= (n*u/(1-n*u)) * ||a||_2 * ||b||_2 + (n*eta/(1-n*u)).
 */
BWEN_FN bool iv_dot_norm_f64(const f64 *a, const f64 *b, u64 n,
                             f64 err_hi, f64 *lo_out, f64 *hi_out) {
  if (n == 0ULL) {
    *lo_out = 0.0;
    *hi_out = 0.0;
    return true;
  }
  if (n >= IV64_DOT_MAX_N || !iv_is_finite(err_hi) || !(err_hi >= 0.0)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }

  f64 s = 0.0;
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 256ULL) {
    v8f64 acc0 = c0_v8f64_zero();
    v8f64 acc1 = c0_v8f64_zero();
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      acc0 = c0_v8f64_fma(c0_v8f64_loadu(a + i), c0_v8f64_loadu(b + i), acc0);
      acc1 = c0_v8f64_fma(c0_v8f64_loadu(a + i + 8ULL),
                          c0_v8f64_loadu(b + i + 8ULL), acc1);
      i = i + 16ULL;
    }
    v8f64 acc = c0_v8f64_add(acc0, acc1);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc = c0_v8f64_fma(c0_v8f64_loadu(a + i), c0_v8f64_loadu(b + i), acc);
      i = i + 8ULL;
    }
    s = c0_v8f64_hsum(acc);
  } else if (n >= 128ULL) {
    v4f64 acc0 = c0_v4f64_zero();
    v4f64 acc1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
      acc1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL),
                          c0_v4f64_loadu(b + i + 4ULL), acc1);
      i = i + 8ULL;
    }
    v4f64 acc = c0_v4f64_add(acc0, acc1);
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      acc = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc);
      i = i + 4ULL;
    }
    s = c0_v4f64_hsum(acc);
  } else {
    f64 s0 = 0.0;
    f64 s1 = 0.0;
    f64 s2 = 0.0;
    f64 s3 = 0.0;
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      s0 = c0_f64_fma(a[i], b[i], s0);
      s1 = c0_f64_fma(a[i + 1ULL], b[i + 1ULL], s1);
      s2 = c0_f64_fma(a[i + 2ULL], b[i + 2ULL], s2);
      s3 = c0_f64_fma(a[i + 3ULL], b[i + 3ULL], s3);
      i = i + 4ULL;
    }
    s = (s0 + s1) + (s2 + s3);
  }
  while (i < n) {
    s = c0_f64_fma(a[i], b[i], s);
    i = i + 1ULL;
  }
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    s0 = s0 + a[i] * b[i];
    s1 = s1 + a[i + 1ULL] * b[i + 1ULL];
    s2 = s2 + a[i + 2ULL] * b[i + 2ULL];
    s3 = s3 + a[i + 3ULL] * b[i + 3ULL];
    i = i + 4ULL;
  }
  s = (s0 + s1) + (s2 + s3);
  while (i < n) {
    s = s + a[i] * b[i];
    i = i + 1ULL;
  }
#endif
  if (!iv_is_finite(s)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  f64 lo = f64_sub_lo(s, err_hi);
  f64 hi = f64_add_hi(s, err_hi);
  if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  *lo_out = lo;
  *hi_out = hi;
  return true;
}

/*
 * Single-pass 4-way unrolled dot product + self-norm-squared (zero abs_s, zero fabs):
 *   Accumulates s ~= <a, b> and a2 ~= <a, a> in ONE pass.
 *   When returning true, *s_out and *a2_out are finite, *a2_out >= 0, and every
 *   a[i] is certified finite (free X-finiteness via f64_sq_sum_4lane_finite_implies_all_finite).
 */
BWEN_FN bool iv_dot_and_norm_f64(const f64 *a, const f64 *b, u64 n,
                                 f64 *s_out, f64 *a2_out) {
  if (n == 0ULL) {
    *s_out = 0.0;
    *a2_out = 0.0;
    return true;
  }
  if (n >= IV64_DOT_MAX_N) {
    *s_out = iv_qnan();
    *a2_out = iv_pinf();
    return false;
  }

  f64 s = 0.0;
  f64 a2 = 0.0;
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || \
    defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 256ULL) {
    v8f64 vs0 = c0_v8f64_zero();
    v8f64 vs1 = c0_v8f64_zero();
    v8f64 vx0 = c0_v8f64_zero();
    v8f64 vx1 = c0_v8f64_zero();
    u64 n16 = n & ~15ULL;
    while (i < n16) {
      v8f64 va0 = c0_v8f64_loadu(a + i);
      vs0 = c0_v8f64_fma(va0, c0_v8f64_loadu(b + i), vs0);
      vx0 = c0_v8f64_fma(va0, va0, vx0);
      v8f64 va1 = c0_v8f64_loadu(a + i + 8ULL);
      vs1 = c0_v8f64_fma(va1, c0_v8f64_loadu(b + i + 8ULL), vs1);
      vx1 = c0_v8f64_fma(va1, va1, vx1);
      i = i + 16ULL;
    }
    v8f64 vs = c0_v8f64_add(vs0, vs1);
    v8f64 vx = c0_v8f64_add(vx0, vx1);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v8f64 va = c0_v8f64_loadu(a + i);
      vs = c0_v8f64_fma(va, c0_v8f64_loadu(b + i), vs);
      vx = c0_v8f64_fma(va, va, vx);
      i = i + 8ULL;
    }
    s = c0_v8f64_hsum(vs);
    a2 = c0_v8f64_hsum(vx);
  } else if (n >= 128ULL) {
    v4f64 vs0 = c0_v4f64_zero();
    v4f64 vs1 = c0_v4f64_zero();
    v4f64 vx0 = c0_v4f64_zero();
    v4f64 vx1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v4f64 va0 = c0_v4f64_loadu(a + i);
      vs0 = c0_v4f64_fma(va0, c0_v4f64_loadu(b + i), vs0);
      vx0 = c0_v4f64_fma(va0, va0, vx0);
      v4f64 va1 = c0_v4f64_loadu(a + i + 4ULL);
      vs1 = c0_v4f64_fma(va1, c0_v4f64_loadu(b + i + 4ULL), vs1);
      vx1 = c0_v4f64_fma(va1, va1, vx1);
      i = i + 8ULL;
    }
    v4f64 vs = c0_v4f64_add(vs0, vs1);
    v4f64 vx = c0_v4f64_add(vx0, vx1);
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 va = c0_v4f64_loadu(a + i);
      vs = c0_v4f64_fma(va, c0_v4f64_loadu(b + i), vs);
      vx = c0_v4f64_fma(va, va, vx);
      i = i + 4ULL;
    }
    s = c0_v4f64_hsum(vs);
    a2 = c0_v4f64_hsum(vx);
  } else {
    f64 s0 = 0.0;
    f64 s1 = 0.0;
    f64 s2 = 0.0;
    f64 s3 = 0.0;
    f64 x0 = 0.0;
    f64 x1 = 0.0;
    f64 x2 = 0.0;
    f64 x3 = 0.0;
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      f64 ai0 = a[i];
      f64 ai1 = a[i + 1ULL];
      f64 ai2 = a[i + 2ULL];
      f64 ai3 = a[i + 3ULL];
      s0 = c0_f64_fma(ai0, b[i], s0);
      s1 = c0_f64_fma(ai1, b[i + 1ULL], s1);
      s2 = c0_f64_fma(ai2, b[i + 2ULL], s2);
      s3 = c0_f64_fma(ai3, b[i + 3ULL], s3);
      x0 = c0_f64_fma(ai0, ai0, x0);
      x1 = c0_f64_fma(ai1, ai1, x1);
      x2 = c0_f64_fma(ai2, ai2, x2);
      x3 = c0_f64_fma(ai3, ai3, x3);
      i = i + 4ULL;
    }
    s = (s0 + s1) + (s2 + s3);
    a2 = (x0 + x1) + (x2 + x3);
  }
  while (i < n) {
    f64 ai = a[i];
    s = c0_f64_fma(ai, b[i], s);
    a2 = c0_f64_fma(ai, ai, a2);
    i = i + 1ULL;
  }
#else
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
  f64 x0 = 0.0;
  f64 x1 = 0.0;
  f64 x2 = 0.0;
  f64 x3 = 0.0;
  u64 n4 = n & ~3ULL;
  while (i < n4) {
    f64 ai0 = a[i];
    f64 ai1 = a[i + 1ULL];
    f64 ai2 = a[i + 2ULL];
    f64 ai3 = a[i + 3ULL];
    s0 = s0 + ai0 * b[i];
    s1 = s1 + ai1 * b[i + 1ULL];
    s2 = s2 + ai2 * b[i + 2ULL];
    s3 = s3 + ai3 * b[i + 3ULL];
    x0 = x0 + ai0 * ai0;
    x1 = x1 + ai1 * ai1;
    x2 = x2 + ai2 * ai2;
    x3 = x3 + ai3 * ai3;
    i = i + 4ULL;
  }
  s = (s0 + s1) + (s2 + s3);
  a2 = (x0 + x1) + (x2 + x3);
  while (i < n) {
    f64 ai = a[i];
    s = s + ai * b[i];
    a2 = a2 + ai * ai;
    i = i + 1ULL;
  }
#endif
  if (!iv_is_finite(s) || !iv_is_finite(a2)) {
    *s_out = iv_qnan();
    *a2_out = iv_pinf();
    return false;
  }
  *s_out = s;
  *a2_out = a2;
  return true;
}

/*
 * Closed-form Cauchy-Schwarz error radius from a2 ~= ||a||_2^2 and precomputed
 * per-n constants (inv_1mc_hi >= 1/(1 - coeff_hi), ct_hi >= coeff_hi * tau_hi,
 * eta_n >= n*eta/(1 - n*u)). Zero divisions.
 */
BWEN_FN f64 iv_norm_dot_err_hi(f64 a2, f64 inv_1mc_hi, f64 ct_hi, f64 eta_n) {
  f64 a2_hi = f64_mul_hi(inv_1mc_hi, f64_add_hi(a2, eta_n));
  f64 ca_hi = f64_sqrt_hi(a2_hi);
  return f64_add_hi(f64_mul_hi(ct_hi, ca_hi), eta_n);
}

/*
 * In-place Cauchy-Schwarz enclosure on (*lo_inout = s, *hi_inout = a2) from
 * iv_dot_and_norm_f64: writes certified [v_lo, v_hi] back to (*lo_inout, *hi_inout).
 */
BWEN_FN bool iv_norm_enclose_pair(f64 inv_1mc_hi, f64 ct_hi, f64 eta_n,
                                  f64 *lo_inout, f64 *hi_inout) {
  f64 s = *lo_inout;
  f64 a2 = *hi_inout;
  f64 err_hi = iv_norm_dot_err_hi(a2, inv_1mc_hi, ct_hi, eta_n);
  f64 v_lo = f64_sub_lo(s, err_hi);
  f64 v_hi = f64_add_hi(s, err_hi);
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi)) {
    return false;
  }
  *lo_inout = v_lo;
  *hi_inout = v_hi;
  return true;
}

#endif /* LEANQBE_NUMOPT_IV64_H */
