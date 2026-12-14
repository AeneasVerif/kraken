#ifndef LEANQBE_NUMOPT_BWEN_SPECTRAL_COND_H
#define LEANQBE_NUMOPT_BWEN_SPECTRAL_COND_H

/*
 * bwen_spectral_cond.h - Verified opt-in Noise Weighting, Schmid MS/MS1
 * Multi-Derivative, AR(8) Levinson-Durbin Whitener, & Banded-Cholesky Spectral
 * Conditioner for BWN1 problems (< 65 KB, zero malloc, strict C0 + C++17).
 *
 * Part A (Mathematically Verified Certifier + BWN1 Emitter, 7 BWEN_FN fns):
 *   bwen_sc_prob_bytes_size, bwen_sc_cond_bytes_size, bwen_sc_validate_weights,
 *   bwen_sc_check_chol_banded, bwen_sc_apply_vec_banded,
 *   bwen_sc_validate_and_copy_tail, bwen_spectral_apply_banded_bytes (EXPORT 1).
 * Part B (Zero-malloc C0 Builder Helper, 15 compact BWEN_FN fns):
 *   bwen_sc_exp, bwen_sc_sin_cos, bwen_sc_sort_f64, bwen_sc_ms_smooth_kernel,
 *   bwen_sc_ms_deriv_kernels, bwen_sc_build_edge_extrap, bwen_sc_compose_filter,
 *   bwen_sc_colored_var_banded, bwen_sc_ar_levinson_durbin,
 *   bwen_sc_cap_sigma_and_spikes, bwen_sc_form_normal_and_chol,
 *   bwen_sc_sharp_and_psd, bwen_sc_dark_cov, bwen_spectral_build_banded_L,
 *   bwen_spectral_cond_apply_bytes (EXPORT 2).
 */

#include "../../Interval/iv64.h"

#define BWEN_SC_BWN1_MAGIC       0x314E5742ULL /* "BWN1" */
#define BWEN_SC_BWN1_VERSION     1ULL
#define BWEN_SC_SPC1_MAGIC       0x31435053ULL /* "SPC1" */
#define BWEN_SC_SPC1_VERSION     1ULL
#define BWEN_SC_SPC2_MAGIC       0x32435053ULL /* "SPC2" */
#define BWEN_SC_SPC2_VERSION     1ULL
#define BWEN_SC_HDR_BYTES        64ULL
#define BWEN_SC_OUT_HDR_BYTES    64ULL
#define BWEN_SC_MAX_DIM          1048576ULL
#define BWEN_SC_MAX_BW           64ULL
#define BWEN_SC_MAX_M            32ULL
#define BWEN_SC_MAX_AR_Q         8ULL
#define BWEN_SC_MIN_DARK_AR      5ULL

#define BWEN_SC_KIND_BWEN        0u
#define BWEN_SC_KIND_ELITIST     1u
#define BWEN_SC_KIND_GROUP_SGL   2u

#define BWEN_SC_FLAG_HAS_WEIGHTS 1ULL
#define BWEN_SC_FLAG_HAS_NORMAL  2ULL
#define BWEN_SC_FLAG_CHECK_CAP   4ULL

#define BWEN_SC_MODE_IDENTITY    0ULL
#define BWEN_SC_MODE_MS_012      1ULL
#define BWEN_SC_MODE_MS1_012     2ULL
#define BWEN_SC_MODE_AR8         3ULL
#define BWEN_SC_MODE_AR8_MS      4ULL
#define BWEN_SC_MODE_MASK        15ULL

#define BWEN_SC_CFG_HAS_SIGMA    16ULL
#define BWEN_SC_CFG_HAS_RN       32ULL
#define BWEN_SC_CFG_HAS_DARK     64ULL
#define BWEN_SC_CFG_SPIKE_MASK   128ULL
#define BWEN_SC_CFG_SHARP_GUARD  256ULL
#define BWEN_SC_CFG_PRES_SCALE   512ULL
#define BWEN_SC_CFG_HAS_GRID     1024ULL

#define BWEN_SC_OK               0ULL
#define BWEN_SC_ERR_BAD_PROB     1ULL
#define BWEN_SC_ERR_BAD_COND     2ULL
#define BWEN_SC_ERR_BAD_WEIGHTS  3ULL
#define BWEN_SC_ERR_BAD_CHOL     4ULL
#define BWEN_SC_ERR_NONFIN_OUT   5ULL
#define BWEN_SC_ERR_BAD_BUF      6ULL

#define BWEN_SC_PI               3.141592653589793238462643383279502884

static inline u64 bwen_sc_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void bwen_sc_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline f64 bwen_sc_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(bwen_sc_rd_u64(p, off));
}

static inline void bwen_sc_wr_f64(u8 *p, u64 off, f64 v) {
  bwen_sc_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 bwen_sc_align8(u64 x) { return (x + 7ULL) & ~7ULL; }
static inline u64 bwen_sc_u64_min(u64 a, u64 b) { return (a < b) ? a : b; }
static inline u64 bwen_sc_u64_max(u64 a, u64 b) { return (a > b) ? a : b; }

static inline void bwen_sc_write_err(u8 *work, u64 wlen, u64 code) {
  if (work != NULL && wlen >= BWEN_SC_OUT_HDR_BYTES &&
      (((u64)work) & 7ULL) == 0ULL) {
    bwen_sc_wr_u64(work, 0ULL, 0ULL);
    bwen_sc_wr_f64(work, 8ULL, iv_pinf());
    bwen_sc_wr_f64(work, 16ULL, iv_pinf());
    bwen_sc_wr_f64(work, 24ULL, iv_pinf());
    bwen_sc_wr_u64(work, 32ULL, code);
    bwen_sc_wr_u64(work, 40ULL, 0ULL);
    bwen_sc_wr_u64(work, 48ULL, 0ULL);
    bwen_sc_wr_f64(work, 56ULL, iv_pinf());
  }
}

static inline u64 bwen_spectral_build_scr_f64s(u64 n, u64 p, u64 m) {
  u64 mc = bwen_sc_u64_min(BWEN_SC_MAX_M, m + BWEN_SC_MAX_AR_Q);
  u64 w = 2ULL * mc + 1ULL;
  return 4096ULL + 3ULL * n * w + 8ULL * n + 2ULL * p + 256ULL;
}

static inline u64 bwen_spectral_spc1_max_bytes(u64 n, u64 b) {
  u64 bc = (b > BWEN_SC_MAX_BW) ? BWEN_SC_MAX_BW : b;
  return BWEN_SC_HDR_BYTES + 2ULL * (bc + 1ULL) * n * 8ULL + n * 8ULL;
}

static inline u64 bwen_spectral_cond_work_bytes(u64 plen, u64 n, u64 p, u64 m) {
  u64 mc = (m > BWEN_SC_MAX_M) ? BWEN_SC_MAX_M : m;
  u64 b_max = bwen_sc_u64_min(BWEN_SC_MAX_BW, 2ULL * mc + 16ULL);
  return BWEN_SC_OUT_HDR_BYTES + plen + 8ULL +
         bwen_spectral_spc1_max_bytes(n, b_max) +
         bwen_spectral_build_scr_f64s(n, p, mc) * 8ULL;
}

/* ==================== PART A: VERIFIED CERTIFIER & EMITTER ==================== */

/* 1. Exact BWN1 payload byte length (0 on invalid dims). */
BWEN_FN u64 bwen_sc_prob_bytes_size(u64 n, u64 p, u64 n_groups) {
  if (n == 0ULL || p == 0ULL || n > BWEN_SC_MAX_DIM || p > BWEN_SC_MAX_DIM) {
    return 0ULL;
  }
  if (n_groups > p) { return 0ULL; }
  u64 np = n * p;
  if (np / n != p) { return 0ULL; }
  u64 total = BWEN_SC_HDR_BYTES + np * 8ULL + n * 8ULL + p * 40ULL;
  if (n_groups > 0ULL) {
    total = total + bwen_sc_align8((n_groups + 1ULL) * 4ULL) +
            bwen_sc_align8(n_groups * 4ULL) + n_groups * 8ULL;
  }
  return total;
}

/* 2. Exact SPC1 conditioner payload byte length (0 on invalid dims/flags). */
BWEN_FN u64 bwen_sc_cond_bytes_size(u64 n, u64 b, u64 flags) {
  if (n == 0ULL || n > BWEN_SC_MAX_DIM || b > BWEN_SC_MAX_BW || b >= n) {
    return 0ULL;
  }
  if ((flags & ~7ULL) != 0ULL) { return 0ULL; }
  u64 band_bytes = (b + 1ULL) * n * 8ULL;
  u64 total = BWEN_SC_HDR_BYTES + band_bytes;
  if ((flags & BWEN_SC_FLAG_HAS_WEIGHTS) != 0ULL) { total = total + n * 8ULL; }
  if ((flags & BWEN_SC_FLAG_HAS_NORMAL) != 0ULL) { total = total + band_bytes; }
  return total;
}

/* 3. Validate non-negative weights w[0..n-1] and optional cap_ratio bound. */
BWEN_FN bool bwen_sc_validate_weights(const f64 *w, u64 n, u64 flags,
                                      f64 cap_ratio) {
  if (w == NULL || n == 0ULL || n > BWEN_SC_MAX_DIM) { return false; }
  bool check_cap = ((flags & BWEN_SC_FLAG_CHECK_CAP) != 0ULL);
  if (check_cap && (!iv_is_finite(cap_ratio) || !(cap_ratio >= 1.0))) {
    return false;
  }
  bool has_pos = false;
  f64 w_min = 0.0;
  f64 w_max = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 wi = w[i];
    if (!iv_is_finite(wi) || !(wi >= 0.0)) { return false; }
    if (wi > 0.0) {
      if (!has_pos) {
        w_min = wi;
        w_max = wi;
        has_pos = true;
      } else {
        if (wi < w_min) { w_min = wi; }
        if (wi > w_max) { w_max = wi; }
      }
    }
    i = i + 1ULL;
  }
  if (check_cap && has_pos) {
    f64 lim = f64_mul_lo(cap_ratio, w_min);
    if (!iv_is_finite(lim) || !(w_max <= lim)) { return false; }
  }
  return true;
}

/* 4. Outward-rounded iv64.h Frobenius check ||L L^T - M||_F <= *err_out. */
BWEN_FN bool bwen_sc_check_chol_banded(const f64 *L_band, const f64 *M_band,
                                       u64 n_and_b, f64 tol_chol,
                                       f64 *err_out) {
  u64 n = n_and_b & 0xFFFFFFFFULL;
  u64 b = n_and_b >> 32ULL;
  if (L_band == NULL || M_band == NULL || err_out == NULL) { return false; }
  if (n == 0ULL || n > BWEN_SC_MAX_DIM || b > BWEN_SC_MAX_BW || b >= n) {
    return false;
  }
  if (!iv_is_finite(tol_chol) || !(tol_chol >= 0.0)) { return false; }
  u64 total_ent = (b + 1ULL) * n;
  u64 idx = 0ULL;
  while (idx < total_ent) {
    if (!iv_is_finite(L_band[idx]) || !iv_is_finite(M_band[idx])) {
      return false;
    }
    idx = idx + 1ULL;
  }
  u64 j0 = 0ULL;
  while (j0 < n) {
    if (!(L_band[j0] >= 0.0)) { return false; }
    j0 = j0 + 1ULL;
  }
  f64 frob_sq_hi = 0.0;
  u64 j = 0ULL;
  while (j < n) {
    u64 d_max = bwen_sc_u64_min(b, n - 1ULL - j);
    u64 d = 0ULL;
    while (d <= d_max) {
      u64 row_i = j + d;
      u64 k0 = (row_i > b) ? (row_i - b) : 0ULL;
      f64 s_lo = 0.0;
      f64 s_hi = 0.0;
      u64 k = k0;
      while (k <= j) {
        f64 lik = L_band[(row_i - k) * n + k];
        f64 ljk = L_band[(j - k) * n + k];
        s_lo = f64_add_lo(s_lo, f64_mul_lo(lik, ljk));
        s_hi = f64_add_hi(s_hi, f64_mul_hi(lik, ljk));
        k = k + 1ULL;
      }
      f64 mij = M_band[d * n + j];
      f64 diff_lo = f64_sub_lo(s_lo, mij);
      f64 diff_hi = f64_sub_hi(s_hi, mij);
      if (!iv_is_finite(diff_lo) || !iv_is_finite(diff_hi)) { return false; }
      f64 a1 = iv_abs(diff_lo);
      f64 a2 = iv_abs(diff_hi);
      f64 ah = (a1 > a2) ? a1 : a2;
      f64 sq = f64_mul_hi(ah, ah);
      if (d > 0ULL) { sq = f64_mul_hi(2.0, sq); }
      frob_sq_hi = f64_add_hi(frob_sq_hi, sq);
      if (!iv_is_finite(frob_sq_hi)) { return false; }
      d = d + 1ULL;
    }
    j = j + 1ULL;
  }
  f64 frob_hi = f64_sqrt_hi(frob_sq_hi);
  if (!iv_is_finite(frob_hi)) { return false; }
  if (tol_chol > 0.0 && !(frob_hi <= tol_chol)) { return false; }
  err_out[0ULL] = frob_hi;
  return true;
}

/* 5. Verified banded apply dst = L^T diag(w) src + iv64.h error enclosure. */
BWEN_FN bool bwen_sc_apply_vec_banded(const f64 *L_band, const f64 *w,
                                      const f64 *src, f64 *dst, u64 n_and_b,
                                      f64 *err_pair) {
  u64 n = n_and_b & 0xFFFFFFFFULL;
  u64 b = n_and_b >> 32ULL;
  if (L_band == NULL || src == NULL || dst == NULL || err_pair == NULL) {
    return false;
  }
  if (n == 0ULL || n > BWEN_SC_MAX_DIM || b > BWEN_SC_MAX_BW || b >= n) {
    return false;
  }
  u64 chk = 0ULL;
  while (chk < n) {
    if (!iv_is_finite(src[chk])) { return false; }
    chk = chk + 1ULL;
  }
  f64 err_sq = err_pair[0ULL];
  f64 max_e = err_pair[1ULL];
  if (!iv_is_finite(err_sq) || !(err_sq >= 0.0) ||
      !iv_is_finite(max_e) || !(max_e >= 0.0)) {
    return false;
  }
  u64 i = 0ULL;
  while (i < n) {
    u64 d_max = bwen_sc_u64_min(b, n - 1ULL - i);
    f64 s_rn = 0.0;
    f64 s_lo = 0.0;
    f64 s_hi = 0.0;
    u64 d = 0ULL;
    while (d <= d_max) {
      f64 lv = L_band[d * n + i];
      f64 xv = src[i + d];
      f64 p_lo = 0.0;
      f64 p_hi = 0.0;
      if (w != NULL) {
        f64 wv = w[i + d];
        f64 wx_lo = f64_mul_lo(wv, xv);
        f64 wx_hi = f64_mul_hi(wv, xv);
        if (lv >= 0.0) {
          p_lo = f64_mul_lo(lv, wx_lo);
          p_hi = f64_mul_hi(lv, wx_hi);
        } else {
          p_lo = f64_mul_lo(lv, wx_hi);
          p_hi = f64_mul_hi(lv, wx_lo);
        }
        s_rn = s_rn + lv * (wv * xv);
      } else {
        p_lo = f64_mul_lo(lv, xv);
        p_hi = f64_mul_hi(lv, xv);
        s_rn = s_rn + lv * xv;
      }
      s_lo = f64_add_lo(s_lo, p_lo);
      s_hi = f64_add_hi(s_hi, p_hi);
      d = d + 1ULL;
    }
    if (!iv_is_finite(s_rn) || !iv_is_finite(s_lo) || !iv_is_finite(s_hi)) {
      return false;
    }
    f64 e1 = f64_sub_hi(s_rn, s_lo);
    f64 e2 = f64_sub_hi(s_hi, s_rn);
    if (!iv_is_finite(e1) || !iv_is_finite(e2)) { return false; }
    f64 ei = (e1 > e2) ? e1 : e2;
    if (ei < 0.0) { ei = 0.0; }
    dst[i] = s_rn;
    err_sq = f64_add_hi(err_sq, f64_mul_hi(ei, ei));
    if (!iv_is_finite(err_sq)) { return false; }
    if (ei > max_e) { max_e = ei; }
    i = i + 1ULL;
  }
  err_pair[0ULL] = err_sq;
  err_pair[1ULL] = max_e;
  return true;
}

/* 6. Validate BWN1 regularizers, box bounds, and groups; copy header & tail. */
BWEN_FN bool bwen_sc_validate_and_copy_tail(const u8 *prob_buf, u8 *out_bwn1,
                                            u64 n, u64 p, u64 ng, u64 plen) {
  if (prob_buf == NULL || out_bwn1 == NULL) { return false; }
  u64 off_lp = BWEN_SC_HDR_BYTES + n * p * 8ULL + n * 8ULL;
  const f64 *lam_pos = (const f64 *)(prob_buf + off_lp);
  const f64 *lam_neg = (const f64 *)(prob_buf + off_lp + p * 8ULL);
  const f64 *rho = (const f64 *)(prob_buf + off_lp + 2ULL * p * 8ULL);
  const f64 *lo = (const f64 *)(prob_buf + off_lp + 3ULL * p * 8ULL);
  const f64 *hi = (const f64 *)(prob_buf + off_lp + 4ULL * p * 8ULL);
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = lam_pos[j];
    f64 ln = lam_neg[j];
    f64 rj = rho[j];
    f64 lj = lo[j];
    f64 hj = hi[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0)) { return false; }
    if (!iv_is_finite(ln) || !(ln >= 0.0)) { return false; }
    if (!iv_is_finite(rj) || !(rj >= 0.0)) { return false; }
    if (iv_is_nan(lj) || iv_is_nan(hj) || !(lj <= hj)) { return false; }
    if (lj == iv_pinf() || hj == iv_ninf()) { return false; }
    j = j + 1ULL;
  }
  if (ng > 0ULL) {
    u64 off_gp = off_lp + 5ULL * p * 8ULL;
    u64 off_gk = off_gp + bwen_sc_align8((ng + 1ULL) * 4ULL);
    u64 off_gw = off_gk + bwen_sc_align8(ng * 4ULL);
    const u32 *gptr = (const u32 *)(prob_buf + off_gp);
    const u32 *gkind = (const u32 *)(prob_buf + off_gk);
    const f64 *gw = (const f64 *)(prob_buf + off_gw);
    if ((u64)gptr[0ULL] != 0ULL) { return false; }
    u64 g = 0ULL;
    while (g < ng) {
      u64 g0 = (u64)gptr[g];
      u64 g1 = (u64)gptr[g + 1ULL];
      if (!(g0 < g1) || g1 > p) { return false; }
      if (gkind[g] > BWEN_SC_KIND_GROUP_SGL) { return false; }
      f64 w_g = gw[g];
      if (!iv_is_finite(w_g) || !(w_g >= 0.0)) { return false; }
      g = g + 1ULL;
    }
    if ((u64)gptr[ng] != p) { return false; }
  }
  u64 hw = 0ULL;
  while (hw < 8ULL) {
    bwen_sc_wr_u64(out_bwn1, hw * 8ULL, bwen_sc_rd_u64(prob_buf, hw * 8ULL));
    hw = hw + 1ULL;
  }
  u64 off = off_lp;
  while (off < plen) {
    bwen_sc_wr_u64(out_bwn1, off, bwen_sc_rd_u64(prob_buf, off));
    off = off + 8ULL;
  }
  return true;
}

/* 7. EXPORT 1: Verified SPC1 linear apply + Cholesky & BWN1 certificate. */
BWEN_FN u64 bwen_spectral_apply_banded_bytes(const u8 *prob_buf, u64 plen,
                                             const u8 *cond_buf, u64 clen,
                                             u8 *work, u64 wlen) {
  if (prob_buf == NULL || cond_buf == NULL || work == NULL ||
      (((((u64)prob_buf) | ((u64)cond_buf) | ((u64)work)) & 7ULL) != 0ULL) ||
      (plen & 7ULL) != 0ULL || (clen & 7ULL) != 0ULL ||
      plen < BWEN_SC_HDR_BYTES || clen < BWEN_SC_HDR_BYTES ||
      wlen < BWEN_SC_OUT_HDR_BYTES || wlen - BWEN_SC_OUT_HDR_BYTES < plen) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_BUF);
    return 0ULL;
  }
  u64 n = bwen_sc_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_sc_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_sc_rd_u64(prob_buf, 32ULL);
  u64 pexpect = bwen_sc_prob_bytes_size(n, p, ng);
  if (bwen_sc_rd_u64(prob_buf, 0ULL) != BWEN_SC_BWN1_MAGIC ||
      bwen_sc_rd_u64(prob_buf, 8ULL) != BWEN_SC_BWN1_VERSION ||
      bwen_sc_rd_u64(prob_buf, 40ULL) != 0ULL ||
      pexpect == 0ULL || bwen_sc_rd_u64(prob_buf, 56ULL) != pexpect ||
      plen != pexpect) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 b = bwen_sc_rd_u64(cond_buf, 24ULL);
  u64 cflags = bwen_sc_rd_u64(cond_buf, 32ULL);
  f64 cap_ratio = bwen_sc_rd_f64(cond_buf, 40ULL);
  f64 tol_chol = bwen_sc_rd_f64(cond_buf, 48ULL);
  u64 cexpect = bwen_sc_cond_bytes_size(n, b, cflags);
  if (bwen_sc_rd_u64(cond_buf, 0ULL) != BWEN_SC_SPC1_MAGIC ||
      bwen_sc_rd_u64(cond_buf, 8ULL) != BWEN_SC_SPC1_VERSION ||
      bwen_sc_rd_u64(cond_buf, 16ULL) != n || cexpect == 0ULL ||
      bwen_sc_rd_u64(cond_buf, 56ULL) != cexpect || clen != cexpect) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
    return 0ULL;
  }
  u64 band_bytes = (b + 1ULL) * n * 8ULL;
  const f64 *L_band = (const f64 *)(cond_buf + BWEN_SC_HDR_BYTES);
  u64 l_cnt = (b + 1ULL) * n;
  u64 li = 0ULL;
  while (li < l_cnt) {
    if (!iv_is_finite(L_band[li])) {
      bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
      return 0ULL;
    }
    li = li + 1ULL;
  }
  u64 cur_off = BWEN_SC_HDR_BYTES + band_bytes;
  const f64 *w_ptr = NULL;
  if ((cflags & BWEN_SC_FLAG_HAS_WEIGHTS) != 0ULL) {
    w_ptr = (const f64 *)(cond_buf + cur_off);
    cur_off = cur_off + n * 8ULL;
    f64 eff_cap = (cap_ratio == 0.0) ? 2.5 : cap_ratio;
    if (!bwen_sc_validate_weights(w_ptr, n, cflags, eff_cap)) {
      bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_WEIGHTS);
      return 0ULL;
    }
  } else if ((cflags & BWEN_SC_FLAG_CHECK_CAP) != 0ULL) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_WEIGHTS);
    return 0ULL;
  }
  f64 chol_err_hi = 0.0;
  u64 n_and_b = n | (b << 32ULL);
  if ((cflags & BWEN_SC_FLAG_HAS_NORMAL) != 0ULL) {
    const f64 *M_band = (const f64 *)(cond_buf + cur_off);
    f64 *chol_slot = (f64 *)(work + 8ULL);
    if (!bwen_sc_check_chol_banded(L_band, M_band, n_and_b, tol_chol,
                                   chol_slot)) {
      bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_CHOL);
      return 0ULL;
    }
    chol_err_hi = chol_slot[0ULL];
  }
  u8 *out_bwn1 = work + BWEN_SC_OUT_HDR_BYTES;
  if (!bwen_sc_validate_and_copy_tail(prob_buf, out_bwn1, n, p, ng, plen)) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_PROB);
    return 0ULL;
  }
  const f64 *X_in = (const f64 *)(prob_buf + BWEN_SC_HDR_BYTES);
  f64 *X_out = (f64 *)(out_bwn1 + BWEN_SC_HDR_BYTES);
  f64 *err_pair = (f64 *)(work + 16ULL);
  err_pair[0ULL] = 0.0;
  err_pair[1ULL] = 0.0;
  u64 col = 0ULL;
  while (col < p) {
    if (!bwen_sc_apply_vec_banded(L_band, w_ptr, X_in + col * n,
                                  X_out + col * n, n_and_b, err_pair)) {
      bwen_sc_write_err(work, wlen, BWEN_SC_ERR_NONFIN_OUT);
      return 0ULL;
    }
    col = col + 1ULL;
  }
  f64 x_err_sq = err_pair[0ULL];
  f64 max_row_err = err_pair[1ULL];
  const f64 *y_in = (const f64 *)(prob_buf + BWEN_SC_HDR_BYTES + n * p * 8ULL);
  f64 *y_out = (f64 *)(out_bwn1 + BWEN_SC_HDR_BYTES + n * p * 8ULL);
  err_pair[0ULL] = 0.0;
  err_pair[1ULL] = max_row_err;
  if (!bwen_sc_apply_vec_banded(L_band, w_ptr, y_in, y_out, n_and_b,
                                err_pair)) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_NONFIN_OUT);
    return 0ULL;
  }
  f64 y_err_sq = err_pair[0ULL];
  max_row_err = err_pair[1ULL];
  f64 apply_x_hi = f64_sqrt_hi(x_err_sq);
  f64 apply_y_hi = f64_sqrt_hi(y_err_sq);
  if (!iv_is_finite(apply_x_hi) || !iv_is_finite(apply_y_hi) ||
      !iv_is_finite(max_row_err) || !iv_is_finite(chol_err_hi)) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_NONFIN_OUT);
    return 0ULL;
  }
  bwen_sc_wr_u64(work, 0ULL, 1ULL);
  bwen_sc_wr_f64(work, 8ULL, chol_err_hi);
  bwen_sc_wr_f64(work, 16ULL, apply_x_hi);
  bwen_sc_wr_f64(work, 24ULL, apply_y_hi);
  bwen_sc_wr_u64(work, 32ULL, BWEN_SC_OK);
  bwen_sc_wr_u64(work, 40ULL, BWEN_SC_OUT_HDR_BYTES);
  bwen_sc_wr_u64(work, 48ULL, plen);
  bwen_sc_wr_f64(work, 56ULL, max_row_err);
  return 1ULL;
}

/* ==================== PART B: ZERO-MALLOC C0 BUILDER ==================== */

/* 8. Pure-C0 binary64 exp(x) (<= 2 ULP, Cody-Waite + degree-13 Horner). */
BWEN_FN f64 bwen_sc_exp(f64 x) {
  if (iv_is_nan(x)) { return iv_qnan(); }
  if (x < -708.0) { return 0.0; }
  if (x > 709.0) { return iv_pinf(); }
  f64 kf = iv_abs(x) * 1.44269504088896340736;
  u64 ku = c0_f64_to_bits(kf + 4503599627370496.0) - 0x4330000000000000ULL;
  f64 qf = (f64)ku;
  f64 r = 0.0;
  u64 sb = 0ULL;
  if (x >= 0.0) {
    r = (x - qf * 0.69314718036912381649) - qf * 1.90821492927058770002e-10;
    sb = (1023ULL + ku) << 52ULL;
  } else {
    r = (x + qf * 0.69314718036912381649) + qf * 1.90821492927058770002e-10;
    sb = (1023ULL - ku) << 52ULL;
  }
  f64 p = 1.60590438368216145994e-10;
  p = 2.08767569878680989792e-9 + r * p;
  p = 2.50521083854417187751e-8 + r * p;
  p = 2.75573192239858906526e-7 + r * p;
  p = 2.75573192239858906526e-6 + r * p;
  p = 2.48015873015873015873e-5 + r * p;
  p = 1.98412698412698412698e-4 + r * p;
  p = 1.38888888888888888889e-3 + r * p;
  p = 8.33333333333333333333e-3 + r * p;
  p = 4.16666666666666666667e-2 + r * p;
  p = 1.66666666666666666667e-1 + r * p;
  p = 0.5 + r * p;
  p = 1.0 + r * p;
  return (1.0 + r * p) * c0_bits_to_f64(sb);
}

/* 9. Pure-C0 binary64 sin(x) (want_cos==0) / cos(x) (want_cos!=0) (<= 2 ULP). */
BWEN_FN f64 bwen_sc_sin_cos(f64 x, u64 want_cos) {
  if (!iv_is_finite(x)) { return iv_qnan(); }
  bool neg = (x < 0.0);
  f64 ax = iv_abs(x);
  if (ax > 1.0e12) { return 0.0; }
  f64 kf = ax * 0.63661977236758134308;
  u64 q = c0_f64_to_bits(kf + 4503599627370496.0) - 0x4330000000000000ULL;
  f64 qf = (f64)q;
  f64 r = ((ax - qf * 1.57079632673412561417) -
           qf * 6.07710050650619224932e-11) -
          qf * 2.02226624879595063154e-21;
  f64 r2 = r * r;
  u64 quad = (q + ((want_cos != 0ULL) ? 1ULL : 0ULL)) & 3ULL;
  f64 val = 0.0;
  if ((quad & 1ULL) == 0ULL) {
    f64 ps = -7.64716373181981647590e-13;
    ps = 1.60590438368216145994e-10 + r2 * ps;
    ps = -2.50521083854417187751e-8 + r2 * ps;
    ps = 2.75573192239858906526e-6 + r2 * ps;
    ps = -1.98412698412698412698e-4 + r2 * ps;
    ps = 8.33333333333333333333e-3 + r2 * ps;
    ps = -1.66666666666666666667e-1 + r2 * ps;
    val = r * (1.0 + r2 * ps);
  } else {
    f64 pc = 4.77947733238738529744e-14;
    pc = -1.14707455977297247139e-11 + r2 * pc;
    pc = 2.08767569878680989792e-9 + r2 * pc;
    pc = -2.75573192239858906526e-7 + r2 * pc;
    pc = 2.48015873015873015873e-5 + r2 * pc;
    pc = -1.38888888888888888889e-3 + r2 * pc;
    pc = 4.16666666666666666667e-2 + r2 * pc;
    val = 1.0 + r2 * (-0.5 + r2 * pc);
  }
  if ((quad & 2ULL) != 0ULL) { val = -val; }
  if (neg && want_cos == 0ULL) { val = -val; }
  return val;
}

/* 10. Deterministic in-place Shellsort on f64[0..n-1] (0 recursion). */
BWEN_FN void bwen_sc_sort_f64(f64 *arr, u64 n) {
  if (arr == NULL || n <= 1ULL) { return; }
  u64 gap = n >> 1ULL;
  while (gap > 0ULL) {
    u64 i = gap;
    while (i < n) {
      f64 tmp = arr[i];
      u64 j = i;
      while (j >= gap && arr[j - gap] > tmp) {
        arr[j] = arr[j - gap];
        j = j - gap;
      }
      arr[j] = tmp;
      i = i + 1ULL;
    }
    gap = gap >> 1ULL;
  }
}

static inline f64 bwen_sc_median_sorted(const f64 *s, u64 n) {
  if (n == 0ULL) { return 0.0; }
  u64 mid = n >> 1ULL;
  if ((n & 1ULL) == 1ULL) { return s[mid]; }
  return 0.5 * (s[mid - 1ULL] + s[mid]);
}

static inline f64 bwen_sc_schmid_win(f64 x, f64 alpha) {
  if (iv_abs(x) >= 1.0) { return 0.0; }
  f64 xp = x + 2.0;
  f64 xm = x - 2.0;
  f64 w = bwen_sc_exp(-alpha * x * x) + bwen_sc_exp(-alpha * xp * xp) +
          bwen_sc_exp(-alpha * xm * xm) - 2.0 * bwen_sc_exp(-alpha) -
          bwen_sc_exp(-9.0 * alpha);
  return (w > 0.0) ? w : 0.0;
}

static inline f64 bwen_sc_sinc(f64 u) {
  if (iv_abs(u) < 1.0e-14) { return 1.0; }
  f64 pu = BWEN_SC_PI * u;
  return bwen_sc_sin_cos(pu, 0ULL) / pu;
}

/* 11. Schmid MS / MS1 smoothing kernel of length 2*m + 1 (scr >= 1024 f64s). */
BWEN_FN bool bwen_sc_ms_smooth_kernel(u64 m, u64 deg, f64 alpha, u64 is_ms1,
                                      f64 *out_k, f64 *scr) {
  if (out_k == NULL || scr == NULL || m > BWEN_SC_MAX_M) { return false; }
  if (m == 0ULL) { out_k[0ULL] = 1.0; return true; }
  u64 d = ((deg & 1ULL) == 1ULL && deg > 2ULL) ? (deg - 1ULL) : deg;
  if (d < 2ULL) { d = 2ULL; }
  if (d > 10ULL) { d = 10ULL; }
  u64 md = 2ULL;
  if (is_ms1 != 0ULL) {
    if (m >= 2ULL && 2ULL * (m - 1ULL) > 2ULL) { md = 2ULL * (m - 1ULL); }
  } else if (m >= 3ULL && 2ULL * (m - 2ULL) > 2ULL) {
    md = 2ULL * (m - 2ULL);
  }
  if (d > md) { d = md; }
  u64 L = 2ULL * m + 1ULL;
  if (m < 3ULL) {
    f64 s = 0.0;
    u64 t = 0ULL;
    while (t < L) {
      f64 x = (((f64)t) - ((f64)m)) / ((f64)(m + 1ULL));
      out_k[t] = bwen_sc_schmid_win(x, alpha) * bwen_sc_sinc(1.5 * x);
      s = s + out_k[t];
      t = t + 1ULL;
    }
    if (s == 0.0) { return false; }
    t = 0ULL;
    while (t < L) { out_k[t] = out_k[t] / s; t = t + 1ULL; }
    return true;
  }
  f64 cycles = (is_ms1 != 0ULL) ? (0.5 * ((f64)(d + 2ULL)))
                                : (0.5 * ((f64)(d + 4ULL)));
  u64 nc = (is_ms1 == 0ULL) ? (d >> 1ULL) : (((d + 2ULL) >> 1ULL) - 1ULL);
  if (nc > 5ULL) { nc = 5ULL; }
  f64 *wb = scr;
  f64 *u = scr + 68ULL;
  f64 *cols = scr + 136ULL;
  f64 *A = scr + 480ULL;
  f64 *b = scr + 520ULL;
  f64 *kap = scr + 530ULL;
  u64 t = 0ULL;
  while (t < L) {
    f64 iv = ((f64)t) - ((f64)m);
    f64 x = iv / ((f64)(m + 1ULL));
    f64 w = bwen_sc_schmid_win(x, alpha);
    u[t] = iv / ((f64)m);
    wb[t] = w * bwen_sc_sinc(cycles * x);
    u64 j = 0ULL;
    while (j < nc) {
      u64 fq = (is_ms1 == 0ULL) ? (2ULL * j + 1ULL) : (j + 1ULL);
      cols[j * L + t] = w * x * bwen_sc_sin_cos(((f64)fq) * BWEN_SC_PI * x, 0ULL);
      j = j + 1ULL;
    }
    t = t + 1ULL;
  }
  if (nc == 0ULL) {
    f64 s = 0.0;
    t = 0ULL;
    while (t < L) { s = s + wb[t]; t = t + 1ULL; }
    if (s == 0.0) { return false; }
    t = 0ULL;
    while (t < L) { out_k[t] = wb[t] / s; t = t + 1ULL; }
    return true;
  }
  u64 r = 0ULL;
  while (r < nc) {
    f64 br = 0.0;
    u64 j = 0ULL;
    while (j < nc) { A[r * nc + j] = 0.0; j = j + 1ULL; }
    t = 0ULL;
    while (t < L) {
      f64 u2 = u[t] * u[t];
      f64 u2r = 1.0;
      u64 pw = 0ULL;
      while (pw <= r) { u2r = u2r * u2; pw = pw + 1ULL; }
      br = br - u2r * wb[t];
      j = 0ULL;
      while (j < nc) {
        A[r * nc + j] = A[r * nc + j] + u2r * cols[j * L + t];
        j = j + 1ULL;
      }
      t = t + 1ULL;
    }
    b[r] = br;
    r = r + 1ULL;
  }
  u64 col = 0ULL;
  while (col < nc) {
    u64 piv = col;
    f64 best = iv_abs(A[col * nc + col]);
    u64 row = col + 1ULL;
    while (row < nc) {
      f64 av = iv_abs(A[row * nc + col]);
      if (av > best) { best = av; piv = row; }
      row = row + 1ULL;
    }
    if (piv != col) {
      u64 c = col;
      while (c < nc) {
        f64 sw = A[col * nc + c];
        A[col * nc + c] = A[piv * nc + c];
        A[piv * nc + c] = sw;
        c = c + 1ULL;
      }
      f64 sb = b[col];
      b[col] = b[piv];
      b[piv] = sb;
    }
    f64 diag = A[col * nc + col];
    if (iv_abs(diag) < 1.0e-30) { return false; }
    row = col + 1ULL;
    while (row < nc) {
      f64 fac = A[row * nc + col] / diag;
      u64 c = col + 1ULL;
      while (c < nc) {
        A[row * nc + c] = A[row * nc + c] - fac * A[col * nc + c];
        c = c + 1ULL;
      }
      b[row] = b[row] - fac * b[col];
      row = row + 1ULL;
    }
    col = col + 1ULL;
  }
  u64 ri = nc;
  while (ri > 0ULL) {
    ri = ri - 1ULL;
    f64 acc = b[ri];
    u64 c = ri + 1ULL;
    while (c < nc) { acc = acc - A[ri * nc + c] * kap[c]; c = c + 1ULL; }
    kap[ri] = acc / A[ri * nc + ri];
  }
  f64 s = 0.0;
  t = 0ULL;
  while (t < L) {
    f64 v = wb[t];
    u64 j = 0ULL;
    while (j < nc) { v = v + kap[j] * cols[j * L + t]; j = j + 1ULL; }
    out_k[t] = v;
    s = s + v;
    t = t + 1ULL;
  }
  if (iv_abs(s) < 1.0e-30) { return false; }
  t = 0ULL;
  while (t < L) { out_k[t] = out_k[t] / s; t = t + 1ULL; }
  return true;
}

/* 12. Exact moment-preserving Schmid MS/MS1 derivative kernels k0, k1, k2. */
BWEN_FN bool bwen_sc_ms_deriv_kernels(u64 m_deg_ms1, f64 alpha, f64 dx,
                                      f64 *out_k012, f64 *scr) {
  u64 m = m_deg_ms1 & 255ULL;
  u64 deg = (m_deg_ms1 >> 8ULL) & 255ULL;
  u64 is_ms1 = (m_deg_ms1 >> 16ULL) & 1ULL;
  if (out_k012 == NULL || scr == NULL || m == 0ULL || m > BWEN_SC_MAX_M) {
    return false;
  }
  if (!iv_is_finite(dx) || iv_abs(dx) < 1.0e-30) { return false; }
  u64 L = 2ULL * m + 1ULL;
  f64 *k0 = out_k012;
  f64 *k1 = out_k012 + L;
  f64 *k2 = out_k012 + 2ULL * L;
  f64 *ksub = scr + 600ULL;
  f64 *wp = scr + 700ULL;
  if (!bwen_sc_ms_smooth_kernel(m, deg, alpha, is_ms1, k0, scr)) {
    return false;
  }
  if (!bwen_sc_ms_smooth_kernel(m - 1ULL, deg, alpha, is_ms1, ksub, scr)) {
    return false;
  }
  u64 t = 0ULL;
  while (t < L) { k1[t] = 0.0; k2[t] = 0.0; t = t + 1ULL; }
  u64 Ls = 2ULL * (m - 1ULL) + 1ULL;
  f64 inv_dx = 1.0 / dx;
  f64 inv_dx2 = inv_dx * inv_dx;
  u64 i = 0ULL;
  while (i < Ls) {
    f64 ki = ksub[i];
    k1[i] = k1[i] - 0.5 * inv_dx * ki;
    k1[i + 2ULL] = k1[i + 2ULL] + 0.5 * inv_dx * ki;
    k2[i] = k2[i] + inv_dx2 * ki;
    k2[i + 1ULL] = k2[i + 1ULL] - 2.0 * inv_dx2 * ki;
    k2[i + 2ULL] = k2[i + 2ULL] + inv_dx2 * ki;
    i = i + 1ULL;
  }
  t = 0ULL;
  while (t < L) {
    f64 v1 = 0.5 * (k1[t] - k1[L - 1ULL - t]);
    k1[t] = v1;
    k1[L - 1ULL - t] = -v1;
    f64 v2 = 0.5 * (k2[t] + k2[L - 1ULL - t]);
    k2[t] = v2;
    k2[L - 1ULL - t] = v2;
    t = t + 1ULL;
  }
  f64 s1 = 0.0;
  f64 sum_k2 = 0.0;
  f64 sum_wp = 0.0;
  t = 0ULL;
  while (t < L) {
    f64 um = ((f64)t) - ((f64)m);
    s1 = s1 + um * dx * k1[t];
    f64 w = bwen_sc_schmid_win(um / ((f64)(m + 1ULL)), alpha);
    wp[t] = (w > 1.0e-12) ? w : 1.0e-12;
    sum_k2 = sum_k2 + k2[t];
    sum_wp = sum_wp + wp[t];
    t = t + 1ULL;
  }
  if (iv_abs(s1) > 1.0e-30) {
    t = 0ULL;
    while (t < L) { k1[t] = k1[t] / s1; t = t + 1ULL; }
  }
  f64 corr = sum_k2 / sum_wp;
  f64 s2 = 0.0;
  t = 0ULL;
  while (t < L) {
    k2[t] = k2[t] - corr * wp[t];
    f64 ud = (((f64)t) - ((f64)m)) * dx;
    s2 = s2 + 0.5 * ud * ud * k2[t];
    t = t + 1ULL;
  }
  if (iv_abs(s2) > 1.0e-30) {
    t = 0ULL;
    while (t < L) { k2[t] = k2[t] / s2; t = t + 1ULL; }
  }
  return true;
}

/* 13. Weighted-OLS linear boundary extrapolation tables (left & right). */
BWEN_FN bool bwen_sc_build_edge_extrap(const f64 *grid, u64 n, u64 m,
                                       f64 *out_lr, f64 *scr) {
  if (out_lr == NULL || scr == NULL || n == 0ULL || m > BWEN_SC_MAX_M) {
    return false;
  }
  if (m == 0ULL) { return true; }
  u64 me = bwen_sc_u64_min(n, bwen_sc_u64_max(m + 1ULL, 2ULL));
  f64 *ge = scr;
  f64 *gt = scr + 64ULL;
  f64 *ew = scr + 128ULL;
  f64 *uu = scr + 192ULL;
  f64 g0_l = (grid != NULL) ? grid[0ULL] : 0.0;
  f64 g1_l = (grid != NULL && n >= 2ULL) ? grid[1ULL] : 1.0;
  f64 d_l = (n >= 2ULL) ? (g1_l - g0_l) : 1.0;
  f64 gn1 = (grid != NULL) ? grid[n - 1ULL] : ((f64)(n - 1ULL));
  f64 gn2 = (grid != NULL && n >= 2ULL) ? grid[n - 2ULL] : ((f64)(n - 2ULL));
  f64 d_r = (n >= 2ULL) ? (gn1 - gn2) : 1.0;
  u64 side = 0ULL;
  while (side < 2ULL) {
    f64 *out = out_lr + side * (m * me);
    u64 j = 0ULL;
    while (j < me) {
      f64 w = 0.5 * (1.0 + bwen_sc_sin_cos(
          BWEN_SC_PI * ((f64)j) / ((f64)me), 1ULL));
      if (w < 1.0e-6) { w = 1.0e-6; }
      if (side == 0ULL) {
        ge[j] = (grid != NULL) ? grid[j] : ((f64)j);
        ew[j] = w;
      } else {
        u64 idx = n - me + j;
        ge[j] = (grid != NULL) ? grid[idx] : ((f64)idx);
        ew[me - 1ULL - j] = w;
      }
      j = j + 1ULL;
    }
    u64 r = 0ULL;
    while (r < m) {
      gt[r] = (side == 0ULL) ? (g0_l + (((f64)r) - ((f64)m)) * d_l)
                             : (gn1 + ((f64)(r + 1ULL)) * d_r);
      r = r + 1ULL;
    }
    f64 g0 = ge[0ULL];
    f64 scale = 1.0e-15;
    j = 0ULL;
    while (j < me) {
      f64 df = iv_abs(ge[j] - g0);
      if (df > scale) { scale = df; }
      j = j + 1ULL;
    }
    f64 sw = 0.0;
    f64 su = 0.0;
    f64 suu = 0.0;
    j = 0ULL;
    while (j < me) {
      f64 uj = (ge[j] - g0) / scale;
      uu[j] = uj;
      sw = sw + ew[j];
      su = su + ew[j] * uj;
      suu = suu + ew[j] * uj * uj;
      j = j + 1ULL;
    }
    f64 det = sw * suu - su * su;
    r = 0ULL;
    while (r < m) {
      f64 ut = (gt[r] - g0) / scale;
      j = 0ULL;
      while (j < me) {
        if (iv_abs(det) < 1.0e-30) {
          out[r * me + j] = (j == 0ULL) ? 1.0 : 0.0;
        } else {
          f64 wj = ew[j];
          f64 uj = uu[j];
          out[r * me + j] =
              ((suu * wj - su * wj * uj) + ut * (-su * wj + sw * wj * uj)) /
              det;
        }
        j = j + 1ULL;
      }
      r = r + 1ULL;
    }
    side = side + 1ULL;
  }
  return true;
}

/* 14. Compose correlation kernel ker[2*m+1] with linear edge extrap -> F. */
BWEN_FN bool bwen_sc_compose_filter(const f64 *ker, const f64 *ext_lr,
                                    u64 n, u64 m, f64 *out_F) {
  if (ker == NULL || out_F == NULL || n == 0ULL || m > BWEN_SC_MAX_M) {
    return false;
  }
  u64 w = 2ULL * m + 1ULL;
  u64 me = bwen_sc_u64_min(n, bwen_sc_u64_max(m + 1ULL, 2ULL));
  const f64 *ext_r = ext_lr + m * me;
  u64 i = 0ULL;
  while (i < n) {
    f64 *row = out_F + i * w;
    u64 t = 0ULL;
    if (i >= m && i + m < n) {
      while (t < w) { row[t] = ker[t]; t = t + 1ULL; }
    } else {
      while (t < w) { row[t] = 0.0; t = t + 1ULL; }
      t = 0ULL;
      while (t < w) {
        f64 kt = ker[t];
        u64 eidx = i + t;
        if (eidx < m) {
          if (ext_lr != NULL) {
            const f64 *erow = ext_lr + eidx * me;
            u64 c = 0ULL;
            while (c < me) {
              if (c + m >= i && c + m - i < w) {
                row[c + m - i] = row[c + m - i] + kt * erow[c];
              }
              c = c + 1ULL;
            }
          }
        } else if (eidx >= n + m) {
          if (ext_lr != NULL) {
            const f64 *erow = ext_r + (eidx - (n + m)) * me;
            u64 c = 0ULL;
            while (c < me) {
              u64 col = n - me + c;
              if (col + m >= i && col + m - i < w) {
                row[col + m - i] = row[col + m - i] + kt * erow[c];
              }
              c = c + 1ULL;
            }
          }
        } else {
          u64 col = eidx - m;
          if (col + m >= i && col + m - i < w) {
            row[col + m - i] = row[col + m - i] + kt;
          }
        }
        t = t + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  return true;
}

/* 15. Exact O(n m^2) colored output variance v_i = (F Sigma F^T)_{ii}. */
BWEN_FN bool bwen_sc_colored_var_banded(const f64 *F, const f64 *sig,
                                        const f64 *r_n, u64 n_and_m,
                                        f64 *v_out, f64 *tmp_w) {
  u64 n = n_and_m & 0xFFFFFFFFULL;
  u64 m = n_and_m >> 32ULL;
  if (F == NULL || sig == NULL || r_n == NULL || v_out == NULL ||
      tmp_w == NULL || n == 0ULL || m > BWEN_SC_MAX_M) {
    return false;
  }
  u64 w = 2ULL * m + 1ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 j0 = (i > m) ? (i - m) : 0ULL;
    u64 j1 = bwen_sc_u64_min(n, i + m + 1ULL);
    u64 len = j1 - j0;
    const f64 *row = F + i * w;
    u64 a = 0ULL;
    while (a < len) {
      u64 ca = j0 + a;
      tmp_w[a] = row[ca + m - i] * sig[ca];
      a = a + 1ULL;
    }
    f64 acc = 0.0;
    a = 0ULL;
    while (a < len) {
      f64 fa = tmp_w[a];
      f64 s = fa * r_n[0ULL];
      u64 bb = a + 1ULL;
      while (bb < len) {
        s = s + 2.0 * tmp_w[bb] * r_n[bb - a];
        bb = bb + 1ULL;
      }
      acc = acc + fa * s;
      a = a + 1ULL;
    }
    f64 vi = acc + 1.0e-18;
    v_out[i] = (vi > 1.0e-18) ? vi : 1.0e-18;
    i = i + 1ULL;
  }
  return true;
}

/* 16. Exact O(q^2) AR(q<=8) Levinson-Durbin banded inverse Cholesky whitener. */
BWEN_FN bool bwen_sc_ar_levinson_durbin(const f64 *r_n, u64 q, f64 *out_a,
                                        f64 *out_inv_v) {
  if (r_n == NULL || out_a == NULL || out_inv_v == NULL ||
      q > BWEN_SC_MAX_AR_Q) {
    return false;
  }
  f64 v_prev = r_n[0ULL];
  if (!iv_is_finite(v_prev)) { return false; }
  out_inv_v[0ULL] = 1.0 / c0_f64_sqrt((v_prev > 1.0e-15) ? v_prev : 1.0e-15);
  u64 k = 1ULL;
  while (k <= q) {
    f64 num = r_n[k];
    u64 j = 1ULL;
    while (j < k) {
      num = num + out_a[(k - 1ULL) * 8ULL + (j - 1ULL)] * r_n[k - j];
      j = j + 1ULL;
    }
    f64 kap = -num / ((v_prev > 1.0e-15) ? v_prev : 1.0e-15);
    if (kap < -0.999999) { kap = -0.999999; }
    if (kap > 0.999999) { kap = 0.999999; }
    j = 0ULL;
    while (j + 1ULL < k) {
      out_a[k * 8ULL + j] = out_a[(k - 1ULL) * 8ULL + j] +
                            kap * out_a[(k - 1ULL) * 8ULL + (k - 2ULL - j)];
      j = j + 1ULL;
    }
    out_a[k * 8ULL + (k - 1ULL)] = kap;
    f64 vn = v_prev * (1.0 - kap * kap);
    v_prev = (vn > 1.0e-15) ? vn : 1.0e-15;
    out_inv_v[k] = 1.0 / c0_f64_sqrt(v_prev);
    k = k + 1ULL;
  }
  return true;
}

/* 17. 2.5x-capped D_sigma [0.5*med, cap*med] + blind impulsive spike mask. */
BWEN_FN bool bwen_sc_cap_sigma_and_spikes(const f64 *y, const f64 *sig_in,
                                          u64 n_and_flags, f64 cap_ratio,
                                          f64 *out_sig_mask, f64 *scr) {
  u64 n = n_and_flags & 0xFFFFFFFFULL;
  bool do_spike = (((n_and_flags >> 32ULL) & 1ULL) != 0ULL);
  bool sharp_bypass = (((n_and_flags >> 33ULL) & 1ULL) != 0ULL);
  if (y == NULL || out_sig_mask == NULL || scr == NULL ||
      n == 0ULL || n > BWEN_SC_MAX_DIM) {
    return false;
  }
  f64 *sig_out = out_sig_mask;
  f64 *mask_out = out_sig_mask + n;
  f64 eff_cap = (cap_ratio >= 1.0 && iv_is_finite(cap_ratio)) ? cap_ratio : 2.5;
  u64 i = 0ULL;
  if (sig_in != NULL) {
    while (i < n) {
      f64 sv = sig_in[i];
      scr[i] = (!iv_is_finite(sv) || sv < 1.0e-15) ? 1.0e-15 : sv;
      i = i + 1ULL;
    }
    bwen_sc_sort_f64(scr, n);
    f64 med = bwen_sc_median_sorted(scr, n);
    if (med < 1.0e-15) { med = 1.0e-15; }
    f64 lo_c = 0.5 * med;
    f64 hi_c = eff_cap * med;
    i = 0ULL;
    while (i < n) {
      f64 sv = sig_in[i];
      if (!iv_is_finite(sv) || sv < lo_c) { sv = lo_c; }
      if (sv > hi_c) { sv = hi_c; }
      sig_out[i] = sv;
      mask_out[i] = 1.0;
      i = i + 1ULL;
    }
  } else {
    while (i < n) { sig_out[i] = 1.0; mask_out[i] = 1.0; i = i + 1ULL; }
  }
  if (!do_spike || sharp_bypass || n < 7ULL) { return true; }
  f64 *res_med = scr;
  f64 *d2_arr = scr + n;
  f64 *sort_buf = scr + 2ULL * n;
  i = 0ULL;
  while (i < n) {
    u64 im2 = (i >= 2ULL) ? (i - 2ULL) : 0ULL;
    u64 im1 = (i >= 1ULL) ? (i - 1ULL) : 0ULL;
    u64 ip1 = (i + 1ULL < n) ? (i + 1ULL) : (n - 1ULL);
    u64 ip2 = (i + 2ULL < n) ? (i + 2ULL) : (n - 1ULL);
    f64 a0 = y[im2];
    f64 a1 = y[im1];
    f64 a2 = y[ip1];
    f64 a3 = y[ip2];
    f64 t = 0.0;
    if (a0 > a1) { t = a0; a0 = a1; a1 = t; }
    if (a2 > a3) { t = a2; a2 = a3; a3 = t; }
    if (a0 > a2) { t = a0; a0 = a2; a2 = t; }
    if (a1 > a3) { t = a1; a1 = a3; a3 = t; }
    f64 rm = iv_abs(y[i] - 0.5 * (a1 + a2));
    f64 d2 = iv_abs(y[i] - 0.5 * (y[im1] + y[ip1]));
    res_med[i] = rm;
    d2_arr[i] = d2;
    sort_buf[i] = rm;
    i = i + 1ULL;
  }
  bwen_sc_sort_f64(sort_buf, n);
  f64 mad_m = 1.4826 * bwen_sc_median_sorted(sort_buf, n);
  if (mad_m < 1.0e-12) { mad_m = 1.0e-12; }
  i = 0ULL;
  while (i < n) { sort_buf[i] = d2_arr[i]; i = i + 1ULL; }
  bwen_sc_sort_f64(sort_buf, n);
  f64 mad_d2 = 1.4826 * bwen_sc_median_sorted(sort_buf, n);
  if (mad_d2 < 1.0e-12) { mad_d2 = 1.0e-12; }
  u64 n_sp = 0ULL;
  i = 0ULL;
  while (i < n) {
    if (res_med[i] > 4.5 * mad_m && d2_arr[i] > 4.5 * mad_d2) {
      n_sp = n_sp + 1ULL;
    }
    i = i + 1ULL;
  }
  if (n_sp <= bwen_sc_u64_max(5ULL, n / 20ULL)) {
    i = 0ULL;
    while (i < n) {
      if (res_med[i] > 4.5 * mad_m && d2_arr[i] > 4.5 * mad_d2) {
        mask_out[i] = 0.0;
      }
      i = i + 1ULL;
    }
  }
  return true;
}

/* 18. Assemble banded M = sum_k F_k^T W_k^2 F_k + delta*I and factor M = L L^T. */
BWEN_FN bool bwen_sc_form_normal_and_chol(const f64 *F_stack,
                                          const f64 *W_stack, u64 n_m_nblk,
                                          f64 delta, f64 *out_M, f64 *out_L) {
  u64 n = n_m_nblk & 0xFFFFFFFFULL;
  u64 m = (n_m_nblk >> 32ULL) & 255ULL;
  u64 nblk = (n_m_nblk >> 40ULL) & 255ULL;
  if (F_stack == NULL || W_stack == NULL || out_M == NULL || out_L == NULL ||
      n == 0ULL || n > BWEN_SC_MAX_DIM || m > BWEN_SC_MAX_M ||
      nblk == 0ULL || nblk > 3ULL) {
    return false;
  }
  u64 b = bwen_sc_u64_min(n - 1ULL, 2ULL * m);
  if (b > BWEN_SC_MAX_BW) { return false; }
  u64 total = (b + 1ULL) * n;
  u64 t = 0ULL;
  while (t < total) { out_M[t] = 0.0; t = t + 1ULL; }
  u64 w = 2ULL * m + 1ULL;
  u64 blk = 0ULL;
  while (blk < nblk) {
    const f64 *F = F_stack + blk * (n * w);
    const f64 *W = W_stack + blk * n;
    u64 i = 0ULL;
    while (i < n) {
      f64 wi2 = W[i] * W[i];
      if (wi2 != 0.0) {
        u64 j0 = (i > m) ? (i - m) : 0ULL;
        u64 j1 = bwen_sc_u64_min(n, i + m + 1ULL);
        const f64 *row = F + i * w;
        u64 c1 = j0;
        while (c1 < j1) {
          f64 f1 = row[c1 + m - i] * wi2;
          u64 c2_max = bwen_sc_u64_min(j1, c1 + b + 1ULL);
          u64 c2 = c1;
          while (c2 < c2_max) {
            out_M[(c2 - c1) * n + c1] =
                out_M[(c2 - c1) * n + c1] + f1 * row[c2 + m - i];
            c2 = c2 + 1ULL;
          }
          c1 = c1 + 1ULL;
        }
      }
      i = i + 1ULL;
    }
    blk = blk + 1ULL;
  }
  if (delta > 0.0) {
    u64 j = 0ULL;
    while (j < n) { out_M[j] = out_M[j] + delta; j = j + 1ULL; }
  }
  u64 attempt = 0ULL;
  while (attempt < 2ULL) {
    if (attempt == 1ULL) {
      f64 md = 0.0;
      u64 j = 0ULL;
      while (j < n) { md = md + out_M[j]; j = j + 1ULL; }
      md = md / ((f64)n);
      if (md < 1.0e-12) { md = 1.0e-12; }
      f64 ridge = 1.0e-11 * md;
      j = 0ULL;
      while (j < n) { out_M[j] = out_M[j] + ridge; j = j + 1ULL; }
    }
    t = 0ULL;
    while (t < total) { out_L[t] = out_M[t]; t = t + 1ULL; }
    bool ok = true;
    u64 j = 0ULL;
    while (j < n && ok) {
      f64 diag = out_L[j];
      if (!iv_is_finite(diag) || !(diag > 0.0)) {
        ok = false;
      } else {
        f64 ljj = c0_f64_sqrt(diag);
        out_L[j] = ljj;
        u64 dm = bwen_sc_u64_min(b, n - 1ULL - j);
        if (dm > 0ULL) {
          f64 inv_l = 1.0 / ljj;
          u64 d = 1ULL;
          while (d <= dm) { out_L[d * n + j] = out_L[d * n + j] * inv_l; d = d + 1ULL; }
          u64 r = 0ULL;
          while (r < dm) {
            f64 cr = out_L[(r + 1ULL) * n + j];
            u64 k = j + 1ULL + r;
            u64 rem = dm - r;
            u64 s = 0ULL;
            while (s < rem) {
              out_L[s * n + k] =
                  out_L[s * n + k] - cr * out_L[(r + 1ULL + s) * n + j];
              s = s + 1ULL;
            }
            r = r + 1ULL;
          }
        }
      }
      j = j + 1ULL;
    }
    if (ok) { return true; }
    attempt = attempt + 1ULL;
  }
  return false;
}

/* 19. Library-only 32-bin signal PSD & sharp-line guard (w99 > 0.7*pi). */
BWEN_FN u64 bwen_sc_sharp_and_psd(const f64 *X_in, u64 n, u64 p,
                                  f64 *s_x_bins) {
  if (X_in == NULL || s_x_bins == NULL || n == 0ULL || p == 0ULL) {
    return 0ULL;
  }
  u64 kf = 0ULL;
  while (kf < 32ULL) { s_x_bins[kf] = 0.0; kf = kf + 1ULL; }
  u64 ns = bwen_sc_u64_min(p, 16ULL);
  u64 st = (p > ns) ? (p / ns) : 1ULL;
  u64 step_i = (n > 256ULL) ? (n / 256ULL) : 1ULL;
  u64 n_sharp = 0ULL;
  u64 sc = 0ULL;
  while (sc < ns) {
    const f64 *xj = X_in + (sc * st) * n;
    f64 d0 = 0.0;
    f64 d1 = 0.0;
    u64 ii = 0ULL;
    while (ii < n) {
      d0 = d0 + xj[ii] * xj[ii];
      if (ii + 1ULL < n) {
        f64 df = xj[ii + 1ULL] - xj[ii];
        d1 = d1 + df * df;
      }
      ii = ii + 1ULL;
    }
    f64 tot_ac = 0.0;
    f64 hi_ac = 0.0;
    kf = 0ULL;
    while (kf < 32ULL) {
      f64 om = BWEN_SC_PI * ((f64)kf) / 31.0;
      f64 re = 0.0;
      f64 im = 0.0;
      ii = 0ULL;
      while (ii < n) {
        f64 ang = om * ((f64)ii);
        re = re + xj[ii] * bwen_sc_sin_cos(ang, 1ULL);
        im = im + xj[ii] * bwen_sc_sin_cos(ang, 0ULL);
        ii = ii + step_i;
      }
      f64 pw = re * re + im * im;
      s_x_bins[kf] = s_x_bins[kf] + pw;
      if (kf >= 1ULL) {
        tot_ac = tot_ac + pw;
        if (kf > 21ULL) { hi_ac = hi_ac + pw; }
      }
      kf = kf + 1ULL;
    }
    if ((tot_ac > 1.0e-30 && hi_ac > 0.02 * tot_ac) ||
        (d0 > 1.0e-30 && d1 > 1.2 * d0)) {
      n_sharp = n_sharp + 1ULL;
    }
    sc = sc + 1ULL;
  }
  return (n_sharp * 2ULL >= ns) ? 1ULL : 0ULL;
}

/* 20. Empirical dark-frame sigma_env + lag autocorr r_n with Bayes shrinkage. */
BWEN_FN void bwen_sc_dark_cov(const f64 *dark_in, u64 n, u64 n_dark,
                              u64 max_lag, f64 *sig_out, f64 *r_n) {
  if (dark_in == NULL || sig_out == NULL || r_n == NULL ||
      n == 0ULL || n_dark < 2ULL) {
    return;
  }
  f64 mv = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 acc = 0.0;
    u64 d = 0ULL;
    while (d < n_dark) {
      f64 e = dark_in[d * n + i];
      acc = acc + e * e;
      d = d + 1ULL;
    }
    f64 ve = acc / ((f64)n_dark);
    sig_out[i] = ve;
    mv = mv + ve;
    i = i + 1ULL;
  }
  mv = mv / ((f64)n);
  if (mv < 1.0e-18) { mv = 1.0e-18; }
  f64 lv = 4.0 / ((f64)(n_dark + 4ULL));
  i = 0ULL;
  while (i < n) {
    f64 vs = (1.0 - lv) * sig_out[i] + lv * mv;
    sig_out[i] = c0_f64_sqrt((vs > 1.0e-18) ? vs : 1.0e-18);
    i = i + 1ULL;
  }
  f64 eta = 1.5 / ((f64)(n_dark + 3ULL));
  f64 r0_acc = 1.0;
  u64 ml = bwen_sc_u64_min(max_lag, n - 1ULL);
  u64 lag = 0ULL;
  while (lag <= ml) {
    f64 acc = 0.0;
    u64 d = 0ULL;
    while (d < n_dark) {
      const f64 *ef = dark_in + d * n;
      u64 t = 0ULL;
      u64 lim = n - lag;
      while (t < lim) {
        acc = acc + (ef[t] / sig_out[t]) * (ef[t + lag] / sig_out[t + lag]);
        t = t + 1ULL;
      }
      d = d + 1ULL;
    }
    f64 rl = acc / ((f64)(n_dark * (n - lag)));
    if (lag == 0ULL) {
      r0_acc = (rl > 1.0e-15) ? rl : 1.0;
      r_n[0ULL] = 1.0;
    } else {
      r_n[lag] = (1.0 - eta) * (rl / r0_acc);
    }
    lag = lag + 1ULL;
  }
}

/* 21. Zero-malloc C0 builder: builds SPC1 (L_band, w, M_band) in spc1_out. */
BWEN_FN bool bwen_spectral_build_banded_L(const u8 *prob_buf, const u8 *cfg_buf,
                                          u8 *spc1_out, u64 *spc1_len_out,
                                          f64 *scr, u64 scr_cap) {
  if (prob_buf == NULL || cfg_buf == NULL || spc1_out == NULL ||
      spc1_len_out == NULL || scr == NULL) {
    return false;
  }
  u64 n = bwen_sc_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_sc_rd_u64(prob_buf, 24ULL);
  if (n == 0ULL || p == 0ULL || n > BWEN_SC_MAX_DIM || p > BWEN_SC_MAX_DIM) {
    return false;
  }
  u64 mflags = bwen_sc_rd_u64(cfg_buf, 16ULL);
  u64 mdq = bwen_sc_rd_u64(cfg_buf, 24ULL);
  f64 alpha = bwen_sc_rd_f64(cfg_buf, 32ULL);
  f64 sigma_cap = bwen_sc_rd_f64(cfg_buf, 40ULL);
  f64 delta = bwen_sc_rd_f64(cfg_buf, 48ULL);
  if (bwen_sc_rd_u64(cfg_buf, 0ULL) != BWEN_SC_SPC2_MAGIC ||
      bwen_sc_rd_u64(cfg_buf, 8ULL) != BWEN_SC_SPC2_VERSION) {
    return false;
  }
  u64 mode = mflags & BWEN_SC_MODE_MASK;
  u64 m = mdq & 255ULL;
  u64 deg = (mdq >> 8ULL) & 255ULL;
  u64 ar_q = (mdq >> 16ULL) & 255ULL;
  u64 n_dark = (mdq >> 24ULL) & 65535ULL;
  u64 r_len = (mdq >> 40ULL) & 65535ULL;
  if (mode > BWEN_SC_MODE_AR8_MS || m > BWEN_SC_MAX_M ||
      ar_q > BWEN_SC_MAX_AR_Q) {
    return false;
  }
  if (!iv_is_finite(alpha) || alpha <= 0.0) { alpha = 4.0; }
  if (!iv_is_finite(sigma_cap) || sigma_cap < 1.0) { sigma_cap = 2.5; }
  if (!iv_is_finite(delta) || delta < 0.0) { delta = 0.0; }
  if (m == 0ULL && mode != BWEN_SC_MODE_IDENTITY && mode != BWEN_SC_MODE_AR8) {
    m = 8ULL;
  }
  if (m >= n) { m = (n > 1ULL) ? (n - 1ULL) : 0ULL; }
  if (deg == 0ULL) { deg = 4ULL; }
  if (ar_q == 0ULL) { ar_q = BWEN_SC_MAX_AR_Q; }
  if (ar_q >= n) { ar_q = (n > 1ULL) ? (n - 1ULL) : 0ULL; }
  if (scr_cap < bwen_spectral_build_scr_f64s(n, p, m)) { return false; }
  u64 coff = BWEN_SC_HDR_BYTES;
  const f64 *sig_in = NULL;
  if ((mflags & BWEN_SC_CFG_HAS_SIGMA) != 0ULL) {
    sig_in = (const f64 *)(cfg_buf + coff);
    coff = coff + n * 8ULL;
  }
  const f64 *rn_in = NULL;
  if ((mflags & BWEN_SC_CFG_HAS_RN) != 0ULL) {
    if (r_len == 0ULL) { return false; }
    rn_in = (const f64 *)(cfg_buf + coff);
    coff = coff + r_len * 8ULL;
  }
  const f64 *dark_in = NULL;
  if ((mflags & BWEN_SC_CFG_HAS_DARK) != 0ULL) {
    if (n_dark == 0ULL) { return false; }
    dark_in = (const f64 *)(cfg_buf + coff);
    coff = coff + n * n_dark * 8ULL;
  }
  const f64 *grid_in = NULL;
  if ((mflags & BWEN_SC_CFG_HAS_GRID) != 0ULL) {
    grid_in = (const f64 *)(cfg_buf + coff);
  }
  const f64 *X_in = (const f64 *)(prob_buf + BWEN_SC_HDR_BYTES);
  const f64 *y_in = (const f64 *)(prob_buf + BWEN_SC_HDR_BYTES + n * p * 8ULL);
  f64 *small_scr = scr;
  f64 *k012 = scr + 1024ULL;
  f64 *ext_lr = scr + 1280ULL;
  f64 *ar_a = scr + 3584ULL;
  f64 *ar_inv_v = scr + 3664ULL;
  f64 *s_x_bins = scr + 3680ULL;
  f64 *s_n_bins = scr + 3712ULL;
  f64 *sig_mask = scr + 4096ULL;
  f64 *r_n = sig_mask + 2ULL * n;
  f64 *W_stack = r_n + n;
  f64 *tmp_n = W_stack + 3ULL * n;
  f64 *norms_buf = tmp_n + 2ULL * n;
  f64 *F_stack = norms_buf + 2ULL * p;
  bool sharp_bypass = false;
  if ((mflags & BWEN_SC_CFG_SHARP_GUARD) != 0ULL ||
      mode == BWEN_SC_MODE_MS_012 || mode == BWEN_SC_MODE_MS1_012) {
    u64 is_sh = bwen_sc_sharp_and_psd(X_in, n, p, s_x_bins);
    if ((mflags & BWEN_SC_CFG_SHARP_GUARD) != 0ULL && is_sh != 0ULL) {
      sharp_bypass = true;
    }
  }
  u64 i = 0ULL;
  while (i < n) { r_n[i] = (i == 0ULL) ? 1.0 : 0.0; tmp_n[i] = 1.0; i = i + 1ULL; }
  const f64 *eff_sig_in = sig_in;
  if (dark_in != NULL && n_dark >= 2ULL) {
    bwen_sc_dark_cov(dark_in, n, n_dark, bwen_sc_u64_max(ar_q, 2ULL * m),
                     tmp_n, r_n);
    if (eff_sig_in == NULL) { eff_sig_in = tmp_n; }
  }
  if (rn_in != NULL) {
    u64 lim = bwen_sc_u64_min(n, r_len);
    f64 r0 = (rn_in[0ULL] > 1.0e-15) ? rn_in[0ULL] : 1.0;
    i = 0ULL;
    while (i < lim) { r_n[i] = rn_in[i] / r0; i = i + 1ULL; }
  }
  u64 sp_fl = ((mflags & BWEN_SC_CFG_SPIKE_MASK) != 0ULL) ? 1ULL : 0ULL;
  u64 sh_fl = sharp_bypass ? 1ULL : 0ULL;
  if (!bwen_sc_cap_sigma_and_spikes(y_in, eff_sig_in,
                                    n | (sp_fl << 32ULL) | (sh_fl << 33ULL),
                                    sigma_cap, sig_mask, W_stack)) {
    return false;
  }
  f64 *sig_eff = sig_mask;
  f64 *mask = sig_mask + n;
  u64 eff_mode = mode;
  bool has_ar = (rn_in != NULL) ||
                (dark_in != NULL && n_dark >= BWEN_SC_MIN_DARK_AR);
  if ((eff_mode == BWEN_SC_MODE_AR8 || eff_mode == BWEN_SC_MODE_AR8_MS) &&
      !has_ar) {
    eff_mode = (m > 0ULL && !sharp_bypass) ? BWEN_SC_MODE_MS_012
                                           : BWEN_SC_MODE_IDENTITY;
  }
  if (eff_mode == BWEN_SC_MODE_IDENTITY || n <= 1ULL ||
      (sharp_bypass && eff_mode != BWEN_SC_MODE_AR8 &&
       eff_mode != BWEN_SC_MODE_AR8_MS)) {
    u64 cflags = BWEN_SC_FLAG_HAS_WEIGHTS | BWEN_SC_FLAG_HAS_NORMAL |
                 BWEN_SC_FLAG_CHECK_CAP;
    u64 csize = bwen_sc_cond_bytes_size(n, 0ULL, cflags);
    if (csize == 0ULL) { return false; }
    f64 *L_out = (f64 *)(spc1_out + BWEN_SC_HDR_BYTES);
    f64 *w_out = (f64 *)(spc1_out + BWEN_SC_HDR_BYTES + n * 8ULL);
    f64 *M_out = (f64 *)(spc1_out + BWEN_SC_HDR_BYTES + 2ULL * n * 8ULL);
    i = 0ULL;
    while (i < n) {
      L_out[i] = 1.0;
      M_out[i] = 1.0;
      w_out[i] = mask[i] / sig_eff[i];
      i = i + 1ULL;
    }
    bwen_sc_wr_u64(spc1_out, 0ULL, BWEN_SC_SPC1_MAGIC);
    bwen_sc_wr_u64(spc1_out, 8ULL, BWEN_SC_SPC1_VERSION);
    bwen_sc_wr_u64(spc1_out, 16ULL, n);
    bwen_sc_wr_u64(spc1_out, 24ULL, 0ULL);
    bwen_sc_wr_u64(spc1_out, 32ULL, cflags);
    bwen_sc_wr_f64(spc1_out, 40ULL, 2.0 * sigma_cap + 1.0e-6);
    bwen_sc_wr_f64(spc1_out, 48ULL, 0.0);
    bwen_sc_wr_u64(spc1_out, 56ULL, csize);
    spc1_len_out[0ULL] = csize;
    return true;
  }
  u64 nblk = 1ULL;
  u64 filt_m = m;
  if (eff_mode == BWEN_SC_MODE_AR8 ||
      (eff_mode == BWEN_SC_MODE_AR8_MS && sharp_bypass)) {
    if (!bwen_sc_ar_levinson_durbin(r_n, ar_q, ar_a, ar_inv_v)) { return false; }
    filt_m = ar_q;
    u64 w = 2ULL * filt_m + 1ULL;
    i = 0ULL;
    while (i < n) {
      f64 *row = F_stack + i * w;
      u64 t = 0ULL;
      while (t < w) { row[t] = 0.0; t = t + 1ULL; }
      u64 ord = (i < ar_q) ? i : ar_q;
      f64 sc = ar_inv_v[ord];
      row[filt_m] = sc / sig_eff[i];
      u64 j = 1ULL;
      while (j <= ord) {
        row[filt_m - j] = ar_a[ord * 8ULL + (j - 1ULL)] * sc / sig_eff[i - j];
        j = j + 1ULL;
      }
      W_stack[i] = mask[i];
      i = i + 1ULL;
    }
  } else if (eff_mode == BWEN_SC_MODE_AR8_MS) {
    if (!bwen_sc_ar_levinson_durbin(r_n, ar_q, ar_a, ar_inv_v)) { return false; }
    u64 mu = bwen_sc_u64_min(m, 16ULL);
    if (mu + ar_q > BWEN_SC_MAX_M) { mu = BWEN_SC_MAX_M - ar_q; }
    if (!bwen_sc_ms_smooth_kernel(mu, deg, alpha, 0ULL, k012, small_scr) ||
        !bwen_sc_build_edge_extrap(grid_in, n, mu, ext_lr, small_scr)) {
      return false;
    }
    filt_m = mu + ar_q;
    u64 w0 = 2ULL * mu + 1ULL;
    u64 wh = 2ULL * filt_m + 1ULL;
    f64 *F0_tmp = F_stack + n * wh;
    if (!bwen_sc_compose_filter(k012, ext_lr, n, mu, F0_tmp)) { return false; }
    i = 0ULL;
    while (i < n) {
      f64 *hrow = F_stack + i * wh;
      u64 t = 0ULL;
      while (t < wh) { hrow[t] = 0.0; t = t + 1ULL; }
      const f64 *f0row = F0_tmp + i * w0;
      u64 kk = (i > mu) ? (i - mu) : 0ULL;
      u64 k1 = bwen_sc_u64_min(n, i + mu + 1ULL);
      while (kk < k1) {
        f64 fv = f0row[kk + mu - i];
        u64 ord = (kk < ar_q) ? kk : ar_q;
        f64 sc = ar_inv_v[ord];
        hrow[kk + filt_m - i] = hrow[kk + filt_m - i] + fv * sc / sig_eff[kk];
        u64 jj = 1ULL;
        while (jj <= ord) {
          u64 cc = kk - jj;
          hrow[cc + filt_m - i] = hrow[cc + filt_m - i] +
              fv * ar_a[ord * 8ULL + (jj - 1ULL)] * sc / sig_eff[cc];
          jj = jj + 1ULL;
        }
        kk = kk + 1ULL;
      }
      W_stack[i] = mask[i];
      i = i + 1ULL;
    }
  } else {
    u64 is_ms1 = (eff_mode == BWEN_SC_MODE_MS1_012) ? 1ULL : 0ULL;
    f64 dx = 1.0;
    if (grid_in != NULL && n >= 2ULL && iv_abs(grid_in[1ULL] - grid_in[0ULL]) > 1.0e-30) {
      dx = grid_in[1ULL] - grid_in[0ULL];
    }
    if (!bwen_sc_ms_deriv_kernels(m | (deg << 8ULL) | (is_ms1 << 16ULL),
                                  alpha, dx, k012, small_scr) ||
        !bwen_sc_build_edge_extrap(grid_in, n, m, ext_lr, small_scr)) {
      return false;
    }
    u64 L = 2ULL * m + 1ULL;
    nblk = 3ULL;
    f64 sn_max = 1.0;
    u64 kf = 0ULL;
    while (kf < 32ULL) {
      f64 om = BWEN_SC_PI * ((f64)kf) / 31.0;
      f64 sv = r_n[0ULL];
      u64 lag = 1ULL;
      u64 lmax = bwen_sc_u64_min(n - 1ULL, 2ULL * m);
      while (lag <= lmax) {
        sv = sv + 2.0 * r_n[lag] * bwen_sc_sin_cos(om * ((f64)lag), 1ULL);
        lag = lag + 1ULL;
      }
      if (sv < 1.0e-6) { sv = 1.0e-6; }
      s_n_bins[kf] = sv;
      if (sv > sn_max) { sn_max = sv; }
      kf = kf + 1ULL;
    }
    f64 qw0 = 1.0;
    f64 qw1 = 1.0;
    f64 qw2 = 1.0;
    f64 sb0 = 1.0;
    f64 sb1 = 1.0;
    f64 sb2 = 1.0;
    u64 blk = 0ULL;
    while (blk < 3ULL) {
      const f64 *ker = k012 + blk * L;
      f64 *Fk = F_stack + blk * (n * L);
      f64 *Wk = W_stack + blk * n;
      if (!bwen_sc_compose_filter(ker, ext_lr, n, m, Fk) ||
          !bwen_sc_colored_var_banded(Fk, sig_eff, r_n, n | (m << 32ULL),
                                      Wk, small_scr)) {
        return false;
      }
      i = 0ULL;
      while (i < n) { Wk[i] = 1.0 / c0_f64_sqrt(Wk[i]); i = i + 1ULL; }
      u64 ns = bwen_sc_u64_min(p, 32ULL);
      u64 st = (p > ns) ? (p / ns) : 1ULL;
      u64 c = 0ULL;
      while (c < ns) {
        const f64 *xj = X_in + (c * st) * n;
        f64 nsq = 0.0;
        i = 0ULL;
        while (i < n) {
          u64 j0 = (i > m) ? (i - m) : 0ULL;
          u64 j1 = bwen_sc_u64_min(n, i + m + 1ULL);
          const f64 *row = Fk + i * L;
          f64 fv = 0.0;
          u64 cc = j0;
          while (cc < j1) { fv = fv + row[cc + m - i] * xj[cc]; cc = cc + 1ULL; }
          f64 zv = fv * Wk[i] * mask[i];
          nsq = nsq + zv * zv;
          i = i + 1ULL;
        }
        norms_buf[c] = c0_f64_sqrt(nsq);
        c = c + 1ULL;
      }
      bwen_sc_sort_f64(norms_buf, ns);
      f64 sk = bwen_sc_median_sorted(norms_buf, ns);
      if (sk < 1.0e-15) { sk = 1.0e-15; }
      f64 vkp = 0.0;
      f64 qk = 0.0;
      kf = 0ULL;
      while (kf < 32ULL) {
        f64 om = BWEN_SC_PI * ((f64)kf) / 31.0;
        f64 H = 0.0;
        u64 t = 0ULL;
        while (t < L) {
          H = H + ker[t] * bwen_sc_sin_cos(om * (((f64)t) - ((f64)m)),
                                           (blk == 1ULL) ? 0ULL : 1ULL);
          t = t + 1ULL;
        }
        f64 H2 = H * H;
        f64 sn = (s_n_bins[kf] > 1.0e-12 * sn_max) ? s_n_bins[kf]
                                                   : (1.0e-12 * sn_max);
        vkp = vkp + H2 * sn;
        qk = qk + H2 * (s_x_bins[kf] / sn);
        kf = kf + 1ULL;
      }
      qk = qk / ((vkp > 1.0e-30) ? vkp : 1.0e-30);
      if (qk < 1.0e-30) { qk = 1.0e-30; }
      if (blk == 0ULL) { qw0 = qk; sb0 = sk; }
      else if (blk == 1ULL) { qw1 = qk; sb1 = sk; }
      else { qw2 = qk; sb2 = sk; }
      blk = blk + 1ULL;
    }
    f64 a0 = c0_f64_sqrt(qw0) * sb0;
    f64 a1 = c0_f64_sqrt(qw1) * sb1;
    f64 a2 = c0_f64_sqrt(qw2) * sb2;
    f64 an = c0_f64_sqrt(a0 * a0 + a1 * a1 + a2 * a2);
    if (an < 1.0e-30) { an = 1.0; }
    f64 ws0 = (a0 / an) / sb0;
    f64 ws1 = (a1 / an) / sb1;
    f64 ws2 = (a2 / an) / sb2;
    i = 0ULL;
    while (i < n) {
      W_stack[i] = W_stack[i] * ws0 * mask[i];
      W_stack[n + i] = W_stack[n + i] * ws1 * mask[i];
      W_stack[2ULL * n + i] = W_stack[2ULL * n + i] * ws2 * mask[i];
      i = i + 1ULL;
    }
  }
  u64 out_b = bwen_sc_u64_min(n - 1ULL, 2ULL * filt_m);
  u64 cflags = BWEN_SC_FLAG_HAS_NORMAL;
  u64 csize = bwen_sc_cond_bytes_size(n, out_b, cflags);
  if (csize == 0ULL) { return false; }
  u64 band_ent = (out_b + 1ULL) * n;
  f64 *L_out = (f64 *)(spc1_out + BWEN_SC_HDR_BYTES);
  f64 *M_out = (f64 *)(spc1_out + BWEN_SC_HDR_BYTES + band_ent * 8ULL);
  if (!bwen_sc_form_normal_and_chol(F_stack, W_stack,
                                    n | (filt_m << 32ULL) | (nblk << 40ULL),
                                    delta, M_out, L_out)) {
    return false;
  }
  if ((mflags & BWEN_SC_CFG_PRES_SCALE) != 0ULL) {
    u64 ns = bwen_sc_u64_min(p, 32ULL);
    u64 st = (p > ns) ? (p / ns) : 1ULL;
    u64 c = 0ULL;
    while (c < ns) {
      const f64 *xj = X_in + (c * st) * n;
      f64 nr = 0.0;
      f64 nt = 0.0;
      i = 0ULL;
      while (i < n) {
        nr = nr + xj[i] * xj[i];
        u64 dm = bwen_sc_u64_min(out_b, n - 1ULL - i);
        f64 lv = 0.0;
        u64 d = 0ULL;
        while (d <= dm) { lv = lv + L_out[d * n + i] * xj[i + d]; d = d + 1ULL; }
        nt = nt + lv * lv;
        i = i + 1ULL;
      }
      norms_buf[c] = c0_f64_sqrt(nr);
      norms_buf[p + c] = c0_f64_sqrt(nt);
      c = c + 1ULL;
    }
    bwen_sc_sort_f64(norms_buf, ns);
    bwen_sc_sort_f64(norms_buf + p, ns);
    f64 med_r = bwen_sc_median_sorted(norms_buf, ns);
    f64 med_t = bwen_sc_median_sorted(norms_buf + p, ns);
    if (med_t > 1.0e-30 && med_r > 0.0) {
      f64 sc_c = med_r / med_t;
      f64 sc_c2 = sc_c * sc_c;
      u64 t = 0ULL;
      while (t < band_ent) {
        L_out[t] = L_out[t] * sc_c;
        M_out[t] = M_out[t] * sc_c2;
        t = t + 1ULL;
      }
    }
  }
  bwen_sc_wr_u64(spc1_out, 0ULL, BWEN_SC_SPC1_MAGIC);
  bwen_sc_wr_u64(spc1_out, 8ULL, BWEN_SC_SPC1_VERSION);
  bwen_sc_wr_u64(spc1_out, 16ULL, n);
  bwen_sc_wr_u64(spc1_out, 24ULL, out_b);
  bwen_sc_wr_u64(spc1_out, 32ULL, cflags);
  bwen_sc_wr_f64(spc1_out, 40ULL, 0.0);
  bwen_sc_wr_f64(spc1_out, 48ULL, 0.0);
  bwen_sc_wr_u64(spc1_out, 56ULL, csize);
  spc1_len_out[0ULL] = csize;
  return true;
}

/* 22. EXPORT 2: Build + Verified Apply + Certified BWN1 Emission. */
BWEN_FN u64 bwen_spectral_cond_apply_bytes(const u8 *prob_buf, u64 plen,
                                           const u8 *cfg_buf, u64 clen,
                                           u8 *work, u64 wlen) {
  if (prob_buf == NULL || cfg_buf == NULL || work == NULL ||
      (((((u64)prob_buf) | ((u64)cfg_buf) | ((u64)work)) & 7ULL) != 0ULL) ||
      (plen & 7ULL) != 0ULL || (clen & 7ULL) != 0ULL ||
      plen < BWEN_SC_HDR_BYTES || clen < BWEN_SC_HDR_BYTES) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_BUF);
    return 0ULL;
  }
  u64 n = bwen_sc_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_sc_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_sc_rd_u64(prob_buf, 32ULL);
  u64 pexpect = bwen_sc_prob_bytes_size(n, p, ng);
  if (bwen_sc_rd_u64(prob_buf, 0ULL) != BWEN_SC_BWN1_MAGIC ||
      bwen_sc_rd_u64(prob_buf, 8ULL) != BWEN_SC_BWN1_VERSION ||
      bwen_sc_rd_u64(prob_buf, 40ULL) != 0ULL ||
      pexpect == 0ULL || bwen_sc_rd_u64(prob_buf, 56ULL) != pexpect ||
      plen != pexpect) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 mflags = bwen_sc_rd_u64(cfg_buf, 16ULL);
  u64 mdq = bwen_sc_rd_u64(cfg_buf, 24ULL);
  u64 m = mdq & 255ULL;
  u64 n_dark = (mdq >> 24ULL) & 65535ULL;
  u64 r_len = (mdq >> 40ULL) & 65535ULL;
  if (bwen_sc_rd_u64(cfg_buf, 0ULL) != BWEN_SC_SPC2_MAGIC ||
      bwen_sc_rd_u64(cfg_buf, 8ULL) != BWEN_SC_SPC2_VERSION ||
      m > BWEN_SC_MAX_M) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
    return 0ULL;
  }
  u64 cneed = BWEN_SC_HDR_BYTES;
  if ((mflags & BWEN_SC_CFG_HAS_SIGMA) != 0ULL) { cneed = cneed + n * 8ULL; }
  if ((mflags & BWEN_SC_CFG_HAS_RN) != 0ULL) {
    if (r_len == 0ULL) {
      bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
      return 0ULL;
    }
    cneed = cneed + r_len * 8ULL;
  }
  if ((mflags & BWEN_SC_CFG_HAS_DARK) != 0ULL) {
    if (n_dark == 0ULL) {
      bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
      return 0ULL;
    }
    cneed = cneed + n * n_dark * 8ULL;
  }
  if ((mflags & BWEN_SC_CFG_HAS_GRID) != 0ULL) { cneed = cneed + n * 8ULL; }
  if (bwen_sc_rd_u64(cfg_buf, 56ULL) != cneed || clen != cneed) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
    return 0ULL;
  }
  u64 m_cap = (m == 0ULL) ? 8ULL : m;
  if (m_cap >= n) { m_cap = (n > 1ULL) ? (n - 1ULL) : 0ULL; }
  u64 out_bytes = BWEN_SC_OUT_HDR_BYTES + plen;
  if (wlen < bwen_spectral_cond_work_bytes(plen, n, p, m_cap)) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_BUF);
    return 0ULL;
  }
  u64 b_max = bwen_sc_u64_min(BWEN_SC_MAX_BW, 2ULL * m_cap + 16ULL);
  u64 spc1_max = bwen_spectral_spc1_max_bytes(n, b_max);
  u64 *spc1_len_slot = (u64 *)(work + out_bytes);
  u8 *spc1_out = work + out_bytes + 8ULL;
  f64 *scr = (f64 *)(spc1_out + spc1_max);
  u64 scr_cap = bwen_spectral_build_scr_f64s(n, p, m_cap);
  spc1_len_slot[0ULL] = 0ULL;
  if (!bwen_spectral_build_banded_L(prob_buf, cfg_buf, spc1_out, spc1_len_slot,
                                    scr, scr_cap)) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
    return 0ULL;
  }
  u64 spc1_len = spc1_len_slot[0ULL];
  if (spc1_len == 0ULL || spc1_len > spc1_max) {
    bwen_sc_write_err(work, wlen, BWEN_SC_ERR_BAD_COND);
    return 0ULL;
  }
  return bwen_spectral_apply_banded_bytes(prob_buf, plen, spc1_out, spc1_len,
                                          work, out_bytes);
}

#endif /* LEANQBE_NUMOPT_BWEN_SPECTRAL_COND_H */
