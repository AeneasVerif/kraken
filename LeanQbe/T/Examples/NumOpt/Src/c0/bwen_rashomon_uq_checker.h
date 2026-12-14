#ifndef LEANQBE_NUMOPT_BWEN_RASHOMON_UQ_CHECKER_H
#define LEANQBE_NUMOPT_BWEN_RASHOMON_UQ_CHECKER_H

/*
 * bwen_rashomon_uq_checker.h - Verified Stage-2 Certify-Don't-Verify checker
 * for Extended BIC (EBIC_gamma), compound-deduplicated Boltzmann simplex
 * weights, marginal Compound PIPs, and global unseen-Rashomon tail mass (RUQ1).
 *
 * Pure LeanQbe C0 + host C++17:
 *   - ZERO libm, ZERO std::map, ZERO recursion, ZERO malloc, ZERO local arrays,
 *     ZERO &local, <= 6 args per function, <= 100 columns.
 *   - 6 FrameCalc-V2-friendly verified functions on top of iv64.h:
 *       1. iv_ln_f64
 *       2. iv_exp_neg_f64
 *       3. ruq_check_dedup
 *       4. ruq_check_ebic
 *       5. ruq_check_boltzmann_pips
 *       6. bwen_ruq_check_bytes (EXPORT)
 */

#include "iv64.h"

#define RUQ1_POOL_MAGIC        0x31505552ULL /* "RUP1" little-endian */
#define RUQ1_MAGIC             0x31515552ULL /* "RUQ1" little-endian */
#define RUQ1_VER               1ULL
#define RUQ1_POOL_HDR_WORDS    12ULL
#define RUQ1_POOL_HDR_BYTES    96ULL
#define RUQ1_CERT_HDR_WORDS    8ULL
#define RUQ1_CERT_HDR_BYTES    64ULL
#define RUQ1_OUT_HDR_WORDS     8ULL
#define RUQ1_OUT_HDR_BYTES     64ULL

#define RUQ1_MAX_NRAW          1048576ULL
#define RUQ1_MAX_COMPS         65536ULL
#define RUQ1_MAX_POOL          4096ULL
#define RUQ1_MAX_K             63ULL

#define RUQ1_FLAG_TAIL_BOUND   1ULL

#define RUQ1_OK                0ULL
#define RUQ1_ERR_BAD_BUF       1ULL
#define RUQ1_ERR_BAD_DEDUP     2ULL
#define RUQ1_ERR_BAD_EBIC      3ULL
#define RUQ1_ERR_BAD_PIPS      4ULL

/* Strict outward enclosures for ln(2) = 0.693147180559945309417...
 * LN2_LO < 6931471805599452 / 1e16 < ln(2) < 6931471805599454 / 1e16 < LN2_HI. */
#define RUQ1_LN2_LO_BITS       0x3FE62E42FEFA39EEULL
#define RUQ1_LN2_HI_BITS       0x3FE62E42FEFA39F1ULL
#define RUQ1_POW2_54_BITS      0x4350000000000000ULL /* 2^54 (exact subnormal lift) */
#define RUQ1_MIN_NORM_BITS     0x0010000000000000ULL /* 2^-1022 */
#define RUQ1_SQRT2_MANT        0x0006A09E667F3BCDULL /* mantissa of sqrt(2) */
#define RUQ1_MANT_MASK         0x000FFFFFFFFFFFFFULL
#define RUQ1_EXP_ONE           0x3FF0000000000000ULL
#define RUQ1_EXP_HALF          0x3FE0000000000000ULL

static inline u64 ruq_rd_u64(const u8 *p, u64 idx) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)p;
  return q[idx];
#else
  u64 v = 0ULL;
  memcpy(&v, p + idx * 8ULL, sizeof(v));
  return v;
#endif
}

static inline void ruq_wr_u64(u8 *p, u64 idx, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)p;
  q[idx] = v;
#else
  memcpy(p + idx * 8ULL, &v, sizeof(v));
#endif
}

static inline f64 ruq_rd_f64(const u8 *p, u64 idx) {
  return c0_bits_to_f64(ruq_rd_u64(p, idx));
}

static inline void ruq_wr_f64(u8 *p, u64 idx, f64 v) {
  ruq_wr_u64(p, idx, c0_f64_to_bits(v));
}

static inline u64 ruq_pool_bytes_size(u64 p, u64 n_pool, u64 k_cap) {
  return (RUQ1_POOL_HDR_WORDS + p + n_pool * (2ULL + k_cap)) * 8ULL;
}

static inline u64 ruq_cert_bytes_size(u64 n_pool, u64 m_dedup, u64 k_cap) {
  return (RUQ1_CERT_HDR_WORDS + n_pool + m_dedup * (3ULL + k_cap)) * 8ULL;
}

static inline u64 ruq_work_bytes_size(u64 m_dedup, u64 n_comps) {
  return (RUQ1_OUT_HDR_WORDS + 4ULL * m_dedup + 2ULL * n_comps + 4ULL) * 8ULL;
}

/*
 * 1. iv_ln_f64: Outward-rounded natural logarithm for finite x > 0.
 *    Exact binary64 exponent extraction x = 2^e * m (m in [sqrt(2)/2, sqrt(2)]),
 *    u = (m - 1)/(m + 1) (|u| <= 0.172), odd Taylor sum 2*(u + ... + u^13/13)
 *    with exact remainder 2*|u|^15 / (15*(1 - u^2)) + e * [LN2_LO, LN2_HI].
 */
BWEN_FN bool iv_ln_f64(f64 x, f64 *lo_out, f64 *hi_out) {
  if (!iv_is_finite(x) || !(x > 0.0)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  u64 bits = c0_f64_to_bits(x);
  u64 bias = 1023ULL;
  if ((bits & IV64_EXP_MASK) == 0ULL) {
    x = x * c0_bits_to_f64(RUQ1_POW2_54_BITS);
    bits = c0_f64_to_bits(x);
    bias = 1077ULL;
  }
  u64 exp_u = (bits >> 52ULL) & 0x7FFULL;
  u64 mant = bits & RUQ1_MANT_MASK;
  f64 m = c0_bits_to_f64(RUQ1_EXP_ONE | mant);
  if (mant >= RUQ1_SQRT2_MANT) {
    m = c0_bits_to_f64(RUQ1_EXP_HALF | mant);
    exp_u = exp_u + 1ULL;
  }
  bool neg = (m < 1.0);
  f64 num_lo = 0.0;
  f64 num_hi = 0.0;
  if (m != 1.0) {
    if (neg) {
      num_lo = f64_sub_lo(1.0, m);
      num_hi = f64_sub_hi(1.0, m);
    } else {
      num_lo = f64_sub_lo(m, 1.0);
      num_hi = f64_sub_hi(m, 1.0);
    }
    if (num_lo < 0.0) { num_lo = 0.0; }
  }
  f64 den_lo = f64_add_lo(m, 1.0);
  f64 den_hi = f64_add_hi(m, 1.0);
  if (!iv_is_finite(den_lo) || !(den_lo > 0.0) || !iv_is_finite(den_hi)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  f64 v_lo = f64_div_lo(num_lo, den_hi);
  if (v_lo < 0.0) { v_lo = 0.0; }
  f64 v_hi = f64_div_hi(num_hi, den_lo);
  f64 v2_lo = f64_mul_lo(v_lo, v_lo);
  if (v2_lo < 0.0) { v2_lo = 0.0; }
  f64 v2_hi = f64_mul_hi(v_hi, v_hi);
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi) ||
      !iv_is_finite(v2_lo) || !iv_is_finite(v2_hi)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  f64 p_lo = v_lo;
  f64 p_hi = v_hi;
  f64 s_lo = p_lo;
  f64 s_hi = p_hi;
  u64 d = 3ULL;
  while (d <= 13ULL) {
    p_lo = f64_mul_lo(p_lo, v2_lo);
    if (p_lo < 0.0) { p_lo = 0.0; }
    p_hi = f64_mul_hi(p_hi, v2_hi);
    f64 df = (f64)d;
    s_lo = f64_add_lo(s_lo, f64_div_lo(p_lo, df));
    s_hi = f64_add_hi(s_hi, f64_div_hi(p_hi, df));
    d = d + 2ULL;
  }
  s_lo = f64_mul_lo(2.0, s_lo);
  s_hi = f64_mul_hi(2.0, s_hi);
  f64 p15_hi = f64_mul_hi(p_hi, v2_hi);
  f64 rem_den = f64_mul_lo(15.0, f64_sub_lo(1.0, v2_hi));
  if (!iv_is_finite(rem_den) || !(rem_den > 0.0)) {
    *lo_out = iv_ninf();
    *hi_out = iv_pinf();
    return false;
  }
  f64 rem_hi = f64_div_hi(f64_mul_hi(2.0, p15_hi), rem_den);
  f64 mlo = f64_sub_lo(s_lo, rem_hi);
  f64 mhi = f64_add_hi(s_hi, rem_hi);
  if (neg) {
    f64 tlo = -mhi;
    f64 thi = -mlo;
    mlo = tlo;
    mhi = thi;
  }
  f64 ln2_lo = c0_bits_to_f64(RUQ1_LN2_LO_BITS);
  f64 ln2_hi = c0_bits_to_f64(RUQ1_LN2_HI_BITS);
  f64 eln_lo = 0.0;
  f64 eln_hi = 0.0;
  if (exp_u >= bias) {
    f64 ef = (f64)(exp_u - bias);
    eln_lo = f64_mul_lo(ef, ln2_lo);
    eln_hi = f64_mul_hi(ef, ln2_hi);
  } else {
    f64 ef = (f64)(bias - exp_u);
    eln_lo = -f64_mul_hi(ef, ln2_hi);
    eln_hi = -f64_mul_lo(ef, ln2_lo);
  }
  f64 lo = f64_add_lo(mlo, eln_lo);
  f64 hi = f64_add_hi(mhi, eln_hi);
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
 * 2. iv_exp_neg_f64: Outward-rounded exp(-x) for 0 <= x_lo <= x_hi.
 *    Range-reduces via 10-step binary search (zero fptoui) x = k*ln2 + r
 *    (r in [0, 0.7]), Leibniz alternating Taylor bracket S_15(r_hi) <= exp(-r)
 *    <= S_14(r_lo), scaled by exact 2^-k. Underflows cleanly to [0, 2^-1022].
 */
BWEN_FN bool iv_exp_neg_f64(f64 x_lo, f64 x_hi, f64 *lo_out, f64 *hi_out) {
  if (!iv_is_finite(x_lo) || !iv_is_finite(x_hi) ||
      !(x_lo >= 0.0) || !(x_lo <= x_hi)) {
    *lo_out = 0.0;
    *hi_out = iv_pinf();
    return false;
  }
  f64 ln2_lo = c0_bits_to_f64(RUQ1_LN2_LO_BITS);
  f64 ln2_hi = c0_bits_to_f64(RUQ1_LN2_HI_BITS);
  if (x_lo >= 709.0) {
    *lo_out = 0.0;
    *hi_out = c0_bits_to_f64(RUQ1_MIN_NORM_BITS);
    return true;
  }
  /* Upper bound from x_lo: exp(-x_lo) <= 2^-k1 * S_14(r_lo) */
  u64 k1 = 0ULL;
  u64 step = 512ULL;
  while (step > 0ULL) {
    u64 cand = k1 + step;
    if (cand <= 1022ULL && f64_mul_hi((f64)cand, ln2_hi) <= x_lo) {
      k1 = cand;
    }
    step = step >> 1ULL;
  }
  f64 k1_ln_hi = f64_mul_hi((f64)k1, ln2_hi);
  if (!iv_is_finite(k1_ln_hi) || !(k1_ln_hi <= x_lo)) {
    *lo_out = 0.0;
    *hi_out = iv_pinf();
    return false;
  }
  f64 r_lo = f64_sub_lo(x_lo, k1_ln_hi);
  if (r_lo < 0.0) { r_lo = 0.0; }
  if (!iv_is_finite(r_lo) || !(r_lo <= 0.7)) {
    *lo_out = 0.0;
    *hi_out = iv_pinf();
    return false;
  }
  f64 t_lo = 1.0;
  f64 t_hi = 1.0;
  f64 ev_hi = 1.0;
  f64 od_lo = 0.0;
  u64 i = 1ULL;
  while (i <= 14ULL) {
    f64 fi = (f64)i;
    t_lo = f64_div_lo(f64_mul_lo(t_lo, r_lo), fi);
    if (t_lo < 0.0) { t_lo = 0.0; }
    t_hi = f64_div_hi(f64_mul_hi(t_hi, r_lo), fi);
    if ((i & 1ULL) != 0ULL) {
      od_lo = f64_add_lo(od_lo, t_lo);
    } else {
      ev_hi = f64_add_hi(ev_hi, t_hi);
    }
    i = i + 1ULL;
  }
  f64 s14_hi = f64_sub_hi(ev_hi, od_lo);
  f64 hi = f64_mul_hi(s14_hi, c0_bits_to_f64((1023ULL - k1) << 52ULL));
  if (!iv_is_finite(hi) || !(hi >= 0.0)) {
    *lo_out = 0.0;
    *hi_out = iv_pinf();
    return false;
  }
  if (hi > 1.0) { hi = 1.0; }
  /* Lower bound from x_hi: 2^-k2 * S_15(r_hi) <= exp(-x_hi) */
  if (x_hi >= 709.0) {
    *lo_out = 0.0;
    *hi_out = hi;
    return true;
  }
  u64 k2 = 0ULL;
  step = 512ULL;
  while (step > 0ULL) {
    u64 cand = k2 + step;
    if (cand <= 1022ULL && f64_mul_lo((f64)cand, ln2_lo) <= x_hi) {
      k2 = cand;
    }
    step = step >> 1ULL;
  }
  f64 k2_ln_lo = f64_mul_lo((f64)k2, ln2_lo);
  f64 r_hi = f64_sub_hi(x_hi, k2_ln_lo);
  if (!iv_is_finite(r_hi) || !(r_hi >= 0.0) || !(r_hi <= 0.7)) {
    *lo_out = 0.0;
    *hi_out = iv_pinf();
    return false;
  }
  t_lo = 1.0;
  t_hi = 1.0;
  f64 ev_lo = 1.0;
  f64 od_hi = 0.0;
  i = 1ULL;
  while (i <= 15ULL) {
    f64 fi = (f64)i;
    t_lo = f64_div_lo(f64_mul_lo(t_lo, r_hi), fi);
    if (t_lo < 0.0) { t_lo = 0.0; }
    t_hi = f64_div_hi(f64_mul_hi(t_hi, r_hi), fi);
    if ((i & 1ULL) != 0ULL) {
      od_hi = f64_add_hi(od_hi, t_hi);
    } else {
      ev_lo = f64_add_lo(ev_lo, t_lo);
    }
    i = i + 1ULL;
  }
  f64 s15_lo = f64_sub_lo(ev_lo, od_hi);
  if (s15_lo < 0.0) { s15_lo = 0.0; }
  f64 lo = f64_mul_lo(s15_lo, c0_bits_to_f64((1023ULL - k2) << 52ULL));
  if (!iv_is_finite(lo)) {
    *lo_out = 0.0;
    *hi_out = iv_pinf();
    return false;
  }
  if (lo < 0.0) { lo = 0.0; }
  *lo_out = lo;
  *hi_out = hi;
  return true;
}

static inline bool ruq_iv_ln_at(f64 x, u8 *work, u64 lo_idx, u64 hi_idx) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  f64 *wf = (f64 *)work;
  return iv_ln_f64(x, wf + lo_idx, wf + hi_idx);
#else
  f64 lo = 0.0;
  f64 hi = 0.0;
  bool ok = iv_ln_f64(x, &lo, &hi);
  ruq_wr_f64(work, lo_idx, lo);
  ruq_wr_f64(work, hi_idx, hi);
  return ok;
#endif
}

static inline bool ruq_iv_exp_neg_at(f64 x_lo, f64 x_hi, u8 *work,
                                     u64 lo_idx, u64 hi_idx) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  f64 *wf = (f64 *)work;
  return iv_exp_neg_f64(x_lo, x_hi, wf + lo_idx, wf + hi_idx);
#else
  f64 lo = 0.0;
  f64 hi = 0.0;
  bool ok = iv_exp_neg_f64(x_lo, x_hi, &lo, &hi);
  ruq_wr_f64(work, lo_idx, lo);
  ruq_wr_f64(work, hi_idx, hi);
  return ok;
#endif
}

/*
 * 3. ruq_check_dedup: 1-pass O(M * K) deduplication & payload validator.
 *    Verifies:
 *      - comp_id[0..p-1] < n_comps,
 *      - dedup csets 0..M'-1 are strictly sorted (< n_comps), pairwise distinct
 *        via strict shortlex order (k_{m-1} < k_m or lex <), with positive
 *        finite dedup_rss[m],
 *      - every pool entry a < n_pool has positive finite pool_rss[a], maps via
 *        map_idx[a] < M' to its exact compound set (bitmask set-equality check),
 *        and satisfies dedup_rss[map_idx[a]] <= pool_rss[a],
 *      - every m < M' is witnessed by rep_idx[m] < n_pool with
 *        map_idx[rep_idx[m]] == m and dedup_rss[m] == pool_rss[rep_idx[m]].
 */
BWEN_FN bool ruq_check_dedup(const u8 *pool_buf, const u8 *cert_buf) {
  u64 p = ruq_rd_u64(pool_buf, 3ULL);
  u64 n_comps = ruq_rd_u64(pool_buf, 4ULL);
  u64 n_pool = ruq_rd_u64(pool_buf, 5ULL);
  u64 k_cap = ruq_rd_u64(pool_buf, 6ULL);
  u64 m_dedup = ruq_rd_u64(cert_buf, 2ULL);

  u64 cid_off = RUQ1_POOL_HDR_WORDS;
  u64 prss_off = cid_off + p;
  u64 pk_off = prss_off + n_pool;
  u64 psupp_off = pk_off + n_pool;

  u64 map_off = RUQ1_CERT_HDR_WORDS;
  u64 rep_off = map_off + n_pool;
  u64 drss_off = rep_off + m_dedup;
  u64 dk_off = drss_off + m_dedup;
  u64 dcset_off = dk_off + m_dedup;

  u64 j = 0ULL;
  while (j < p) {
    if (ruq_rd_u64(pool_buf, cid_off + j) >= n_comps) { return false; }
    j = j + 1ULL;
  }

  u64 m = 0ULL;
  while (m < m_dedup) {
    f64 rm = ruq_rd_f64(cert_buf, drss_off + m);
    if (!iv_is_finite(rm) || !(rm > 0.0)) { return false; }
    u64 km = ruq_rd_u64(cert_buf, dk_off + m);
    if (km > k_cap) { return false; }
    u64 t = 0ULL;
    while (t < km) {
      u64 c = ruq_rd_u64(cert_buf, dcset_off + m * k_cap + t);
      if (c >= n_comps) { return false; }
      if (t > 0ULL) {
        u64 prev = ruq_rd_u64(cert_buf, dcset_off + m * k_cap + (t - 1ULL));
        if (!(prev < c)) { return false; }
      }
      t = t + 1ULL;
    }
    if (m > 0ULL) {
      u64 kp = ruq_rd_u64(cert_buf, dk_off + (m - 1ULL));
      if (kp > km) { return false; }
      if (kp == km) {
        u64 s = 0ULL;
        bool lt = false;
        while (s < km) {
          u64 cp = ruq_rd_u64(cert_buf, dcset_off + (m - 1ULL) * k_cap + s);
          u64 cm = ruq_rd_u64(cert_buf, dcset_off + m * k_cap + s);
          if (cp != cm) {
            lt = (cp < cm);
            break;
          }
          s = s + 1ULL;
        }
        if (!lt) { return false; }
      }
    }
    m = m + 1ULL;
  }

  u64 a = 0ULL;
  while (a < n_pool) {
    f64 ra = ruq_rd_f64(pool_buf, prss_off + a);
    if (!iv_is_finite(ra) || !(ra > 0.0)) { return false; }
    u64 ka = ruq_rd_u64(pool_buf, pk_off + a);
    if (ka > k_cap) { return false; }
    u64 ma = ruq_rd_u64(cert_buf, map_off + a);
    if (ma >= m_dedup) { return false; }
    f64 rma = ruq_rd_f64(cert_buf, drss_off + ma);
    if (!(rma <= ra)) { return false; }
    u64 kma = ruq_rd_u64(cert_buf, dk_off + ma);
    u64 seen = 0ULL;
    u64 i = 0ULL;
    while (i < ka) {
      u64 feat = ruq_rd_u64(pool_buf, psupp_off + a * k_cap + i);
      if (feat >= p) { return false; }
      u64 cid = ruq_rd_u64(pool_buf, cid_off + feat);
      u64 t = 0ULL;
      bool found = false;
      while (t < kma) {
        if (ruq_rd_u64(cert_buf, dcset_off + ma * k_cap + t) == cid) {
          seen = seen | (1ULL << t);
          found = true;
          break;
        }
        t = t + 1ULL;
      }
      if (!found) { return false; }
      i = i + 1ULL;
    }
    u64 want = (1ULL << kma) - 1ULL;
    if (seen != want) { return false; }
    a = a + 1ULL;
  }

  m = 0ULL;
  while (m < m_dedup) {
    u64 rep = ruq_rd_u64(cert_buf, rep_off + m);
    if (rep >= n_pool) { return false; }
    if (ruq_rd_u64(cert_buf, map_off + rep) != m) { return false; }
    if (ruq_rd_u64(cert_buf, drss_off + m) !=
        ruq_rd_u64(pool_buf, prss_off + rep)) {
      return false;
    }
    m = m + 1ULL;
  }
  return true;
}

/*
 * 4. ruq_check_ebic: Outward-rounded EBIC_gamma intervals + winner check.
 *    Computes [ebic_lo[m], ebic_hi[m]] via iv_ln_f64 and exact
 *    sum_{t=0}^{k-1} (iv_ln(n_comps - t) - iv_ln(t + 1)) (ZERO lgamma),
 *    stores e_ref = min_m ebic_lo[m] at work[4], and verifies
 *    ebic_hi[best_idx] <= f64_add_lo(ebic_lo[m], tie_tol) for all m != best_idx.
 */
BWEN_FN bool ruq_check_ebic(const u8 *pool_buf, const u8 *cert_buf, u8 *work) {
  u64 n_raw = ruq_rd_u64(pool_buf, 2ULL);
  u64 n_comps = ruq_rd_u64(pool_buf, 4ULL);
  u64 n_pool = ruq_rd_u64(pool_buf, 5ULL);
  f64 n_eff = ruq_rd_f64(pool_buf, 8ULL);
  f64 gamma = ruq_rd_f64(pool_buf, 9ULL);

  u64 m_dedup = ruq_rd_u64(cert_buf, 2ULL);
  u64 best_idx = ruq_rd_u64(cert_buf, 3ULL);
  f64 tie_tol = ruq_rd_f64(cert_buf, 4ULL);

  u64 drss_off = RUQ1_CERT_HDR_WORDS + n_pool + m_dedup;
  u64 dk_off = drss_off + m_dedup;

  u64 elo_off = RUQ1_OUT_HDR_WORDS;
  u64 ehi_off = elo_off + m_dedup;
  u64 scr_off = RUQ1_OUT_HDR_WORDS + 4ULL * m_dedup + 2ULL * n_comps;

  if (!ruq_iv_ln_at((f64)n_raw, work, scr_off, scr_off + 1ULL)) { return false; }
  f64 ln_nr_lo = ruq_rd_f64(work, scr_off);
  f64 ln_nr_hi = ruq_rd_f64(work, scr_off + 1ULL);
  if (!ruq_iv_ln_at(n_eff, work, scr_off, scr_off + 1ULL)) { return false; }
  f64 ln_ne_lo = ruq_rd_f64(work, scr_off);
  f64 ln_ne_hi = ruq_rd_f64(work, scr_off + 1ULL);
  f64 g2_lo = f64_mul_lo(2.0, gamma);
  if (g2_lo < 0.0) { g2_lo = 0.0; }
  f64 g2_hi = f64_mul_hi(2.0, gamma);

  f64 e_ref = 0.0;
  u64 m = 0ULL;
  while (m < m_dedup) {
    f64 rm = ruq_rd_f64(cert_buf, drss_off + m);
    if (!ruq_iv_ln_at(rm, work, scr_off, scr_off + 1ULL)) { return false; }
    f64 ln_r_lo = ruq_rd_f64(work, scr_off);
    f64 ln_r_hi = ruq_rd_f64(work, scr_off + 1ULL);
    f64 fit_lo = f64_mul_lo(n_eff, f64_sub_lo(ln_r_lo, ln_nr_hi));
    f64 fit_hi = f64_mul_hi(n_eff, f64_sub_hi(ln_r_hi, ln_nr_lo));

    u64 km = ruq_rd_u64(cert_buf, dk_off + m);
    f64 kf = (f64)km;
    f64 pen_lo = f64_mul_lo(kf, ln_ne_lo);
    f64 pen_hi = f64_mul_hi(kf, ln_ne_hi);

    f64 lb_lo = 0.0;
    f64 lb_hi = 0.0;
    u64 t = 0ULL;
    while (t < km) {
      if (!ruq_iv_ln_at((f64)(n_comps - t), work, scr_off, scr_off + 1ULL)) {
        return false;
      }
      if (!ruq_iv_ln_at((f64)(t + 1ULL), work, scr_off + 2ULL, scr_off + 3ULL)) {
        return false;
      }
      f64 a_lo = ruq_rd_f64(work, scr_off);
      f64 a_hi = ruq_rd_f64(work, scr_off + 1ULL);
      f64 b_lo = ruq_rd_f64(work, scr_off + 2ULL);
      f64 b_hi = ruq_rd_f64(work, scr_off + 3ULL);
      lb_lo = f64_add_lo(lb_lo, f64_sub_lo(a_lo, b_hi));
      lb_hi = f64_add_hi(lb_hi, f64_sub_hi(a_hi, b_lo));
      t = t + 1ULL;
    }
    if (lb_lo < 0.0) { lb_lo = 0.0; }
    f64 gt_lo = f64_mul_lo(g2_lo, lb_lo);
    f64 gt_hi = f64_mul_hi(g2_hi, lb_hi);

    f64 el = f64_add_lo(f64_add_lo(fit_lo, pen_lo), gt_lo);
    f64 eh = f64_add_hi(f64_add_hi(fit_hi, pen_hi), gt_hi);
    if (!iv_is_finite(el) || !iv_is_finite(eh) || !(el <= eh)) {
      return false;
    }
    ruq_wr_f64(work, elo_off + m, el);
    ruq_wr_f64(work, ehi_off + m, eh);
    if (m == 0ULL || el < e_ref) { e_ref = el; }
    m = m + 1ULL;
  }
  ruq_wr_f64(work, 4ULL, e_ref);

  f64 best_hi = ruq_rd_f64(work, ehi_off + best_idx);
  m = 0ULL;
  while (m < m_dedup) {
    if (m != best_idx) {
      f64 rhs = f64_add_lo(ruq_rd_f64(work, elo_off + m), tie_tol);
      if (!iv_is_finite(rhs) || !(best_hi <= rhs)) { return false; }
    }
    m = m + 1ULL;
  }
  return true;
}

/*
 * 5. ruq_check_boltzmann_pips: Outward-rounded Boltzmann weights, marginal
 *    Compound PIPs (ZERO 1e-16 drop asymmetry), and optional global
 *    unseen-Rashomon tail-mass upper bound from unseen_rss_lo.
 */
BWEN_FN bool ruq_check_boltzmann_pips(const u8 *pool_buf, const u8 *cert_buf,
                                      u8 *work) {
  u64 n_raw = ruq_rd_u64(pool_buf, 2ULL);
  u64 n_comps = ruq_rd_u64(pool_buf, 4ULL);
  u64 n_pool = ruq_rd_u64(pool_buf, 5ULL);
  u64 k_cap = ruq_rd_u64(pool_buf, 6ULL);
  u64 flags = ruq_rd_u64(pool_buf, 7ULL);
  f64 n_eff = ruq_rd_f64(pool_buf, 8ULL);
  f64 gamma = ruq_rd_f64(pool_buf, 9ULL);
  f64 unseen_rss_lo = ruq_rd_f64(pool_buf, 10ULL);
  u64 k_min = ruq_rd_u64(pool_buf, 11ULL);

  u64 m_dedup = ruq_rd_u64(cert_buf, 2ULL);
  u64 dk_off = RUQ1_CERT_HDR_WORDS + n_pool + 2ULL * m_dedup;
  u64 dcset_off = dk_off + m_dedup;

  u64 elo_off = RUQ1_OUT_HDR_WORDS;
  u64 ehi_off = elo_off + m_dedup;
  u64 wlo_off = ehi_off + m_dedup;
  u64 whi_off = wlo_off + m_dedup;
  u64 plo_off = whi_off + m_dedup;
  u64 phi_off = plo_off + n_comps;
  u64 scr_off = phi_off + n_comps;

  f64 e_ref = ruq_rd_f64(work, 4ULL);
  f64 z_lo = 0.0;
  f64 z_hi = 0.0;
  u64 m = 0ULL;
  while (m < m_dedup) {
    f64 el = ruq_rd_f64(work, elo_off + m);
    f64 eh = ruq_rd_f64(work, ehi_off + m);
    f64 d_lo = f64_sub_lo(el, e_ref);
    if (d_lo < 0.0) { d_lo = 0.0; }
    f64 d_hi = f64_sub_hi(eh, e_ref);
    f64 h_lo = f64_mul_lo(0.5, d_lo);
    if (h_lo < 0.0) { h_lo = 0.0; }
    f64 h_hi = f64_mul_hi(0.5, d_hi);
    if (!ruq_iv_exp_neg_at(h_lo, h_hi, work, wlo_off + m, whi_off + m)) {
      return false;
    }
    z_lo = f64_add_lo(z_lo, ruq_rd_f64(work, wlo_off + m));
    z_hi = f64_add_hi(z_hi, ruq_rd_f64(work, whi_off + m));
    m = m + 1ULL;
  }
  if (!iv_is_finite(z_lo) || !(z_lo > 0.0) || !iv_is_finite(z_hi) ||
      !(z_lo <= z_hi)) {
    return false;
  }
  ruq_wr_f64(work, 5ULL, z_lo);
  ruq_wr_f64(work, 6ULL, z_hi);

  m = 0ULL;
  while (m < m_dedup) {
    f64 wl = f64_div_lo(ruq_rd_f64(work, wlo_off + m), z_hi);
    f64 wh = f64_div_hi(ruq_rd_f64(work, whi_off + m), z_lo);
    if (!iv_is_finite(wl) || !iv_is_finite(wh)) { return false; }
    if (wl < 0.0) { wl = 0.0; }
    if (wl > 1.0) { wl = 1.0; }
    if (wh < 0.0) { wh = 0.0; }
    if (wh > 1.0) { wh = 1.0; }
    ruq_wr_f64(work, wlo_off + m, wl);
    ruq_wr_f64(work, whi_off + m, wh);
    m = m + 1ULL;
  }

  u64 c = 0ULL;
  while (c < n_comps) {
    ruq_wr_f64(work, plo_off + c, 0.0);
    ruq_wr_f64(work, phi_off + c, 0.0);
    c = c + 1ULL;
  }
  m = 0ULL;
  while (m < m_dedup) {
    f64 wl = ruq_rd_f64(work, wlo_off + m);
    f64 wh = ruq_rd_f64(work, whi_off + m);
    u64 km = ruq_rd_u64(cert_buf, dk_off + m);
    u64 t = 0ULL;
    while (t < km) {
      u64 cid = ruq_rd_u64(cert_buf, dcset_off + m * k_cap + t);
      f64 pl = f64_add_lo(ruq_rd_f64(work, plo_off + cid), wl);
      f64 ph = f64_add_hi(ruq_rd_f64(work, phi_off + cid), wh);
      if (!iv_is_finite(pl) || !iv_is_finite(ph)) { return false; }
      ruq_wr_f64(work, plo_off + cid, pl);
      ruq_wr_f64(work, phi_off + cid, ph);
      t = t + 1ULL;
    }
    m = m + 1ULL;
  }
  c = 0ULL;
  while (c < n_comps) {
    f64 pl = ruq_rd_f64(work, plo_off + c);
    f64 ph = ruq_rd_f64(work, phi_off + c);
    if (pl < 0.0) { pl = 0.0; }
    if (pl > 1.0) { pl = 1.0; }
    if (ph < 0.0) { ph = 0.0; }
    if (ph > 1.0) { ph = 1.0; }
    ruq_wr_f64(work, plo_off + c, pl);
    ruq_wr_f64(work, phi_off + c, ph);
    c = c + 1ULL;
  }

  if ((flags & RUQ1_FLAG_TAIL_BOUND) == 0ULL) {
    ruq_wr_f64(work, 7ULL, 0.0);
    return true;
  }
  /* Optional global unseen-Rashomon tail mass bound over k in [k_min, k_cap] */
  if (!ruq_iv_ln_at(unseen_rss_lo, work, scr_off, scr_off + 1ULL)) {
    return false;
  }
  f64 ln_ur_lo = ruq_rd_f64(work, scr_off);
  if (!ruq_iv_ln_at((f64)n_raw, work, scr_off, scr_off + 1ULL)) {
    return false;
  }
  f64 ln_nr_hi = ruq_rd_f64(work, scr_off + 1ULL);
  if (!ruq_iv_ln_at(n_eff, work, scr_off, scr_off + 1ULL)) {
    return false;
  }
  f64 ln_ne_lo = ruq_rd_f64(work, scr_off);

  f64 c0_lo = f64_sub_lo(f64_mul_lo(n_eff, f64_sub_lo(ln_ur_lo, ln_nr_hi)), e_ref);
  f64 g2_lo = f64_mul_lo(2.0, f64_sub_lo(gamma, 1.0));
  f64 lb_lo = 0.0;
  f64 lb_hi = 0.0;
  f64 zu_hi = 0.0;
  bool sat = false;
  u64 k = 0ULL;
  while (k <= k_cap) {
    if (k >= k_min && !sat) {
      f64 gt_lo = (g2_lo >= 0.0) ? f64_mul_lo(g2_lo, lb_lo)
                                 : f64_mul_lo(g2_lo, lb_hi);
      f64 d_lo = f64_add_lo(f64_add_lo(c0_lo, f64_mul_lo((f64)k, ln_ne_lo)), gt_lo);
      f64 h_lo = f64_mul_lo(0.5, d_lo);
      if (!iv_is_finite(h_lo) || !(h_lo >= 0.0)) {
        sat = true;
      } else if (!ruq_iv_exp_neg_at(h_lo, h_lo, work, scr_off, scr_off + 1ULL)) {
        sat = true;
      } else {
        zu_hi = f64_add_hi(zu_hi, ruq_rd_f64(work, scr_off + 1ULL));
      }
    }
    if (k < k_cap) {
      if (!ruq_iv_ln_at((f64)(n_comps - k), work, scr_off, scr_off + 1ULL)) {
        return false;
      }
      if (!ruq_iv_ln_at((f64)(k + 1ULL), work, scr_off + 2ULL, scr_off + 3ULL)) {
        return false;
      }
      f64 a_lo = ruq_rd_f64(work, scr_off);
      f64 a_hi = ruq_rd_f64(work, scr_off + 1ULL);
      f64 b_lo = ruq_rd_f64(work, scr_off + 2ULL);
      f64 b_hi = ruq_rd_f64(work, scr_off + 3ULL);
      lb_lo = f64_add_lo(lb_lo, f64_sub_lo(a_lo, b_hi));
      lb_hi = f64_add_hi(lb_hi, f64_sub_hi(a_hi, b_lo));
      if (lb_lo < 0.0) { lb_lo = 0.0; }
      if (!iv_is_finite(lb_lo) || !iv_is_finite(lb_hi)) { sat = true; }
    }
    k = k + 1ULL;
  }
  f64 tail_hi = 1.0;
  if (!sat && iv_is_finite(zu_hi) && zu_hi >= 0.0) {
    f64 den_lo = f64_add_lo(z_lo, zu_hi);
    if (iv_is_finite(den_lo) && den_lo > 0.0) {
      f64 q = f64_div_hi(zu_hi, den_lo);
      if (iv_is_finite(q) && q >= 0.0 && q < 1.0) { tail_hi = q; }
    }
  }
  ruq_wr_f64(work, 7ULL, tail_hi);
  return true;
}

static inline u64 ruq_fail_err(u8 *work, u64 wlen, u64 code) {
  if (work != 0 && wlen >= RUQ1_OUT_HDR_BYTES && (((u64)work) & 7ULL) == 0ULL) {
    ruq_wr_u64(work, 0ULL, 0ULL);
    ruq_wr_u64(work, 1ULL, code);
    ruq_wr_u64(work, 2ULL, 0ULL);
    ruq_wr_u64(work, 3ULL, 0ULL);
    ruq_wr_u64(work, 4ULL, 0ULL);
    ruq_wr_u64(work, 5ULL, 0ULL);
    ruq_wr_u64(work, 6ULL, 0ULL);
    ruq_wr_u64(work, 7ULL, 0ULL);
  }
  return 0ULL;
}

/*
 * 6. bwen_ruq_check_bytes: Top-level verified byte-buffer entrypoint (EXPORT).
 *    Returns 1ULL iff pool_buf (RUP1) and cert_buf (RUQ1) are valid, exact
 *    compound-deduplication & EBIC_gamma optimality hold, and work contains
 *    the certified header + [ebic_lo, ebic_hi, w_lo, w_hi, pip_lo, pip_hi].
 */
BWEN_FN u64 bwen_ruq_check_bytes(const u8 *pool_buf, u64 plen,
                                 const u8 *cert_buf, u64 clen,
                                 u8 *work, u64 wlen) {
  if (pool_buf == 0 || cert_buf == 0 || work == 0) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  if (((((u64)pool_buf) | plen | ((u64)cert_buf) | clen |
        ((u64)work) | wlen) & 7ULL) != 0ULL) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  if (plen < RUQ1_POOL_HDR_BYTES || clen < RUQ1_CERT_HDR_BYTES ||
      wlen < RUQ1_OUT_HDR_BYTES) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }

  if (ruq_rd_u64(pool_buf, 0ULL) != RUQ1_POOL_MAGIC ||
      ruq_rd_u64(pool_buf, 1ULL) != RUQ1_VER) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  u64 n_raw = ruq_rd_u64(pool_buf, 2ULL);
  u64 p = ruq_rd_u64(pool_buf, 3ULL);
  u64 n_comps = ruq_rd_u64(pool_buf, 4ULL);
  u64 n_pool = ruq_rd_u64(pool_buf, 5ULL);
  u64 k_cap = ruq_rd_u64(pool_buf, 6ULL);
  u64 flags = ruq_rd_u64(pool_buf, 7ULL);
  f64 n_eff = ruq_rd_f64(pool_buf, 8ULL);
  f64 gamma = ruq_rd_f64(pool_buf, 9ULL);
  f64 unseen_rss_lo = ruq_rd_f64(pool_buf, 10ULL);
  u64 k_min = ruq_rd_u64(pool_buf, 11ULL);

  if (n_raw == 0ULL || n_raw > RUQ1_MAX_NRAW ||
      p == 0ULL || p > RUQ1_MAX_COMPS ||
      n_comps == 0ULL || n_comps > RUQ1_MAX_COMPS ||
      n_pool == 0ULL || n_pool > RUQ1_MAX_POOL ||
      k_cap > RUQ1_MAX_K || k_cap > n_comps || k_cap > p ||
      (flags & ~RUQ1_FLAG_TAIL_BOUND) != 0ULL) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  if (!iv_is_finite(n_eff) || !(n_eff >= 2.0) ||
      !iv_is_finite(gamma) || !(gamma >= 0.0)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  if ((flags & RUQ1_FLAG_TAIL_BOUND) != 0ULL) {
    if (!iv_is_finite(unseen_rss_lo) || !(unseen_rss_lo > 0.0) ||
        k_min > k_cap) {
      return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
    }
  } else {
    if (ruq_rd_u64(pool_buf, 10ULL) != 0ULL || k_min != 0ULL) {
      return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
    }
  }
  if (plen != ruq_pool_bytes_size(p, n_pool, k_cap)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }

  if (ruq_rd_u64(cert_buf, 0ULL) != RUQ1_MAGIC ||
      ruq_rd_u64(cert_buf, 1ULL) != RUQ1_VER) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  u64 m_dedup = ruq_rd_u64(cert_buf, 2ULL);
  u64 best_idx = ruq_rd_u64(cert_buf, 3ULL);
  f64 tie_tol = ruq_rd_f64(cert_buf, 4ULL);
  if (m_dedup == 0ULL || m_dedup > n_pool || best_idx >= m_dedup ||
      !iv_is_finite(tie_tol) || !(tie_tol >= 0.0) ||
      ruq_rd_u64(cert_buf, 5ULL) != 0ULL ||
      ruq_rd_u64(cert_buf, 6ULL) != 0ULL ||
      ruq_rd_u64(cert_buf, 7ULL) != clen ||
      clen != ruq_cert_bytes_size(n_pool, m_dedup, k_cap)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }
  if (wlen < ruq_work_bytes_size(m_dedup, n_comps)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_BUF);
  }

  if (!ruq_check_dedup(pool_buf, cert_buf)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_DEDUP);
  }
  if (!ruq_check_ebic(pool_buf, cert_buf, work)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_EBIC);
  }
  if (!ruq_check_boltzmann_pips(pool_buf, cert_buf, work)) {
    return ruq_fail_err(work, wlen, RUQ1_ERR_BAD_PIPS);
  }
  ruq_wr_u64(work, 0ULL, 1ULL);
  ruq_wr_u64(work, 1ULL, RUQ1_OK);
  ruq_wr_u64(work, 2ULL, m_dedup);
  ruq_wr_u64(work, 3ULL, best_idx);
  return 1ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_RASHOMON_UQ_CHECKER_H */
