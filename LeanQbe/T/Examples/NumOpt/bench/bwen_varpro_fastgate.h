#ifndef BWEN_VARPRO_FASTGATE_H
#define BWEN_VARPRO_FASTGATE_H

/*
 * bwen_varpro_fastgate.h - Fast (< 2 ms) O(n) Post-Shift Profiled Rao-Score,
 * Fused Toeplitz-HAC, and Unmodeled Smooth-Dome Guard Gate wrapping
 * `bwen_varpro_psf.h` (joint PSF & affine-dispersion VarPro alignment).
 *
 * Mathematical foundation (strictly O(n * K + n * L_hac), zero O(n * p) scan):
 *   Given the post-shift whitened observation y_w (len n_w), active columns W_act
 *   (n_w x k_act, k_act <= K), and NNLS weights u_act:
 *     y_hat = W_act * u_act,    r_0 = y_w - y_hat.
 *   Let Q_act = orth(W_act) via Modified Gram-Schmidt and P_perp = I - Q_act Q_act^T.
 *   1. Profiled Rao Score Test for Gaussian PSF Broadening (K_s = I + (s^2/2) D2):
 *        g_d2[i] = y_hat[i-1] - 2*y_hat[i] + y_hat[i+1]
 *        plus finite-scale Difference-of-Gaussians g_dog15 = (K_{1.5}-I)y_hat,
 *        g_dog30 = (K_{3.0}-I)y_hat for narrow 1-2 bin sharp-line spectra.
 *   2. Profiled Rao Score Test for Linear Dispersion Stretch (delta_1):
 *        g_str[i] = (i - i_bar) * D1(y_hat)[i]
 *        plus smoothed derivative g_str_sm[i] = (i - i_bar) * D1(K_{2.5} y_hat)[i].
 *   3. Fused Toeplitz-HAC Variance Normalization:
 *        For each score vector g_perp = P_perp g, compute BOTH:
 *          - Filtered-white-noise quadratic form Q_ir = g_perp^T R^(0) g_perp
 *            from pre-applied low-pass filter impulse response f0_ir; AND
 *          - Empirical Bartlett-tapered residual HAC form Q_emp = g_perp^T R_hat g_perp
 *            up to lag L_hac = min(32, n_w / 4) (guaranteed PSD).
 *        z_HAC(g) = |<r_0, g_perp>| / (sigma_rms * sqrt(max(Q_ir, Q_emp))).
 *      Under clean white/filtered noise, z_HAC ~ |N(0,1)|; under smooth
 *      unmodeled replicate mismatch, Q_emp automatically inflates to prevent
 *      false escalation.
 *   4. Fast Residual-Structure & Unmodeled-Dome Guard Diagnostics:
 *        - Lag-1/lag-2 excess autocorrelation (delta_rho1, delta_rho2) vs f0_ir.
 *        - Peak-localized excess residual energy F_peak & robust MAD ratio.
 *        - Unmodeled broadband fluorescence dome guard:
 *            rms_dmad = sigma_rms / sigma_diff_mad  and  dome_frac = ||K_18 r_0||^2 / ||r_0||^2.
 *            When (rms_dmad > dome_rms_dmad_thresh && dome_frac > dome_frac_thresh),
 *            PSF broadening escalation is suppressed so un-baselined sharp-line
 *            spectra do not absorb smooth domes into spurious PSF blur.
 *
 * Pure C++17, thread-safe (zero mutable globals).
 */

#include "bwen_varpro_psf.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace bwen_varpro_fastgate {

struct FastGateConfig {
  bool enable_psf_score = true;       // (a) Rao curvature / DoG score test
  bool enable_stretch_score = true;   // (b) Rao position-weighted D1 stretch score test
  bool enable_resid_struct = false;   // (c) Optional standalone residual-structure backup trigger
  bool enable_hac_norm = true;        // Use max(Q_ir, Q_emp) Bartlett-HAC variance
  bool enable_dome_guard = true;      // Suppress PSF escalation on unmodeled smooth domes

  uint32_t hac_max_lag = 32U;         // Bartlett HAC lag cap (matches VarPro-PSF bartlett_neff)
  double z_psf_thresh = 3.80;         // Bonferroni alpha~7e-4 across 5 score tests
  double z_stretch_thresh = 3.80;     // Bonferroni alpha~7e-4 across 5 score tests
  double z_shift_thresh = 3.80;       // Diagnostic rigid-shift Rao score threshold

  // Optional (c) residual-structure backup thresholds (only used if enable_resid_struct == true)
  double peak_bg_f_thresh = 10.0;     // Peak-region excess residual F-ratio
  double tail_excess_thresh = 0.25;   // Heavy-tail excess energy above 4.0*MAD
  double rho1_excess_thresh = 0.20;   // Lag-1 residual autocorrelation excess over f0_ir

  // Unmodeled smooth broadband dome guard (B=0 sharp-line fluorescence dome protection)
  double dome_rms_dmad_thresh = 5.0;  // sigma_rms / sigma_diff_mad threshold
  double dome_frac_thresh = 0.20;     // ||K_18 r_0||^2 / ||r_0||^2 threshold
  double dome_sigma = 18.0;           // Smoothing width for broadband dome detection
};

struct FastGateResult {
  // Core Rao score statistics (exact Toeplitz-HAC normalized if enable_hac_norm)
  double z_d2 = 0.0;
  double z_dog15 = 0.0;
  double z_dog30 = 0.0;
  double z_psf_max = 0.0;

  double z_str_d1 = 0.0;
  double z_str_sm = 0.0;
  double z_str_max = 0.0;

  double z_shift = 0.0;               // Exact Rao score for rigid shift <r_0, D1(y_hat)>

  // Residual-structure diagnostics (c)
  double sigma_rms = 0.0;
  double sigma_mad = 0.0;
  double sigma_dmad = 0.0;
  double rms_mad_ratio = 1.0;
  double rms_dmad_ratio = 1.0;
  double peak_bg_f = 1.0;
  double tail_excess = 0.0;
  double rho1_excess = 0.0;
  double rho2_excess = 0.0;
  double dome_frac = 0.0;
  double bartlett_neff = 0.0;

  // Gate decisions
  bool trigger_psf = false;
  bool trigger_stretch = false;
  bool trigger_struct = false;
  bool dome_detected = false;
  bool trigger_t3 = false;            // Final escalation decision to run full T3 search
  bool allow_psf_in_t3 = true;        // False if dome_detected suppressed PSF broadening
};

// Fast O(n) median of a mutable buffer
inline double median_inplace(std::vector<double> &buf) {
  const size_t n = buf.size();
  if (n == 0U) return 0.0;
  const size_t mid = n / 2U;
  std::nth_element(buf.begin(), buf.begin() + static_cast<std::ptrdiff_t>(mid), buf.end());
  double m = buf[mid];
  if ((n & 1U) == 0U && mid > 0U) {
    const double lo = *std::max_element(buf.begin(), buf.begin() + static_cast<std::ptrdiff_t>(mid));
    m = 0.5 * (lo + m);
  }
  return m;
}

inline double quantile_inplace(std::vector<double> &buf, double q) {
  const size_t n = buf.size();
  if (n == 0U) return 0.0;
  const double clamped = std::max(0.0, std::min(1.0, q));
  const size_t idx = static_cast<size_t>(std::floor(clamped * static_cast<double>(n - 1U)));
  std::nth_element(buf.begin(), buf.begin() + static_cast<std::ptrdiff_t>(idx), buf.end());
  return buf[idx];
}

// Compute max(g^T R_ir g, g^T R_emp g) in a SINGLE fused lag pass!
inline double quad_form_toeplitz_fused(const double *g, uint64_t n,
                                       const std::vector<double> &rho_ir,
                                       const std::vector<double> &rho_emp,
                                       bool use_emp) {
  if (n == 0ULL || g == nullptr || rho_ir.empty()) return 0.0;
  const double g0 = bwen_varpro_psf::dot_n(g, g, n);
  double acc_ir = rho_ir[0] * g0;
  double acc_emp = (use_emp && !rho_emp.empty()) ? (rho_emp[0] * g0) : 0.0;
  const uint64_t L_ir = std::min<uint64_t>(static_cast<uint64_t>(rho_ir.size()) - 1ULL, n - 1ULL);
  const uint64_t L_emp =
      (use_emp && !rho_emp.empty())
          ? std::min<uint64_t>(static_cast<uint64_t>(rho_emp.size()) - 1ULL, n - 1ULL)
          : 0ULL;
  const uint64_t L_max = std::max(L_ir, L_emp);
  for (uint64_t lag = 1ULL; lag <= L_max; ++lag) {
    const double r_ir = (lag <= L_ir) ? rho_ir[static_cast<size_t>(lag)] : 0.0;
    const double r_em = (lag <= L_emp) ? rho_emp[static_cast<size_t>(lag)] : 0.0;
    if (std::fabs(r_ir) < 1e-15 && std::fabs(r_em) < 1e-15) continue;
    const double gl = 2.0 * bwen_varpro_psf::dot_n(g, g + lag, n - lag);
    acc_ir += r_ir * gl;
    if (use_emp) acc_emp += r_em * gl;
  }
  acc_ir = std::max(0.0, acc_ir);
  acc_emp = std::max(0.0, acc_emp);
  return use_emp ? std::max(acc_ir, acc_emp) : acc_ir;
}

// Fast 1D Gaussian approximation for broadband dome estimation (O(n) independent of sigma).
inline void fast_box3_smooth(const double *src, uint64_t n, double sigma, double *dst) {
  if (n == 0ULL || src == nullptr || dst == nullptr) return;
  if (n < 4ULL || !std::isfinite(sigma) || !(sigma > 0.5)) {
    if (dst != src) std::memcpy(dst, src, static_cast<size_t>(n * sizeof(double)));
    return;
  }
  // Variance of 3-pass box filter of half-width r is ((2r+1)^2 - 1) / 4 = r*(r+1).
  // Match sigma^2 -> r = round(0.5 * (-1 + sqrt(1 + 4*sigma^2)))
  const int64_t ni = static_cast<int64_t>(n);
  const double max_r_d = static_cast<double>(std::max<int64_t>(1, ni / 3));
  const double r_d = (sigma >= max_r_d + 1.0)
                         ? max_r_d
                         : std::min(max_r_d, 0.5 * (-1.0 + std::sqrt(1.0 + 4.0 * sigma * sigma)));
  const int64_t r = std::max<int64_t>(1, static_cast<int64_t>(std::llround(r_d)));
  const double inv_w = 1.0 / static_cast<double>(2 * r + 1);
  std::vector<double> buf_a(src, src + n);
  std::vector<double> buf_b(static_cast<size_t>(n), 0.0);
  double *in_p = buf_a.data();
  double *out_p = buf_b.data();

  for (int pass = 0; pass < 3; ++pass) {
    double win = 0.0;
    for (int64_t t = -r; t <= r; ++t) {
      win += in_p[bwen_varpro_psf::clamp_i64(t, 0, ni - 1)];
    }
    out_p[0] = win * inv_w;
    for (int64_t i = 1; i < ni; ++i) {
      const int64_t add_i = bwen_varpro_psf::clamp_i64(i + r, 0, ni - 1);
      const int64_t sub_i = bwen_varpro_psf::clamp_i64(i - r - 1, 0, ni - 1);
      win += in_p[add_i] - in_p[sub_i];
      out_p[i] = win * inv_w;
    }
    std::swap(in_p, out_p);
  }
  std::memcpy(dst, in_p, static_cast<size_t>(n * sizeof(double)));
}

// ============================================================================
// Core Post-Shift O(n*K + n*L_hac) Fast Gate Evaluation (zero O(n*p) library scan)
// ============================================================================

inline FastGateResult evaluate_varpro_fast_gate(
    const double *y_w, uint64_t n_w,
    const double *W_act, uint64_t k_act, const double *u_act,
    const double *f0_ir, uint64_t f0_len, double neff0,
    const FastGateConfig &cfg = FastGateConfig{}) {
  FastGateResult out;
  if (y_w == nullptr || n_w < 8ULL) return out;
  for (uint64_t i = 0ULL; i < n_w; ++i) {
    if (!std::isfinite(y_w[i])) return out;
  }

  const double ne0 = (std::isfinite(neff0) && neff0 > 0.0) ? std::max(2.0, neff0)
                                                           : static_cast<double>(n_w);
  out.bartlett_neff = ne0;

  // 1. Compute y_hat = W_act * u_act and residual r = y_w - y_hat in O(n_w * k_act)
  std::vector<double> y_hat(static_cast<size_t>(n_w), 0.0);
  std::vector<double> r(static_cast<size_t>(n_w), 0.0);
  const uint64_t k_use = (W_act != nullptr && u_act != nullptr) ? k_act : 0ULL;
  for (uint64_t c = 0ULL; c < k_use; ++c) {
    const double uc = u_act[c];
    if (!std::isfinite(uc) || uc == 0.0) continue;
    const double *wc = W_act + c * n_w;
    for (uint64_t i = 0ULL; i < n_w; ++i) y_hat[static_cast<size_t>(i)] += wc[i] * uc;
  }
  double r_norm2 = 0.0;
  double y_hat_norm2 = 0.0;
  double r_sum = 0.0;
  for (uint64_t i = 0ULL; i < n_w; ++i) {
    const double ri = y_w[i] - y_hat[static_cast<size_t>(i)];
    if (!std::isfinite(ri)) return out;
    r[static_cast<size_t>(i)] = ri;
    r_norm2 += ri * ri;
    y_hat_norm2 += y_hat[static_cast<size_t>(i)] * y_hat[static_cast<size_t>(i)];
    r_sum += ri;
  }
  if (!(r_norm2 > 1e-30) || !(y_hat_norm2 > 1e-30)) return out;

  const double dof_den = static_cast<double>(std::max<uint64_t>(1ULL, (n_w > k_use) ? (n_w - k_use) : 1ULL));
  out.sigma_rms = std::sqrt(r_norm2 / dof_den);

  // 2. Orthonormalize W_act -> Q_act (Modified Gram-Schmidt, O(n_w * k_act^2))
  std::vector<double> Q_act;
  uint64_t q_cols = 0ULL;
  if (k_use > 0ULL) {
    Q_act.resize(static_cast<size_t>(n_w * k_use), 0.0);
    for (uint64_t c = 0ULL; c < k_use; ++c) {
      const double *src = W_act + c * n_w;
      bool col_finite = true;
      for (uint64_t i = 0ULL; i < n_w; ++i) {
        if (!std::isfinite(src[i])) {
          col_finite = false;
          break;
        }
      }
      if (!col_finite) continue;
      double *dst = Q_act.data() + q_cols * n_w;
      std::memcpy(dst, src, static_cast<size_t>(n_w * sizeof(double)));
      for (uint64_t prev = 0ULL; prev < q_cols; ++prev) {
        const double *qp = Q_act.data() + prev * n_w;
        const double proj = bwen_varpro_psf::dot_n(qp, dst, n_w);
        if (!std::isfinite(proj)) {
          col_finite = false;
          break;
        }
        for (uint64_t i = 0ULL; i < n_w; ++i) dst[i] -= proj * qp[i];
      }
      if (!col_finite) continue;
      const double nrm = std::sqrt(bwen_varpro_psf::dot_n(dst, dst, n_w));
      if (std::isfinite(nrm) && nrm > 1e-12) {
        const double inv_n = 1.0 / nrm;
        for (uint64_t i = 0ULL; i < n_w; ++i) dst[i] *= inv_n;
        ++q_cols;
      }
    }
  }

  // 3. Theoretical autocorrelation rho_ir from f0_ir (empty => white noise [1.0])
  std::vector<double> rho_ir;
  bool f0_ok = (f0_ir != nullptr && f0_len > 0ULL);
  if (f0_ok) {
    for (uint64_t i = 0ULL; i < f0_len; ++i) {
      if (!std::isfinite(f0_ir[i])) {
        f0_ok = false;
        break;
      }
    }
  }
  if (f0_ok) {
    rho_ir.assign(static_cast<size_t>(f0_len), 0.0);
    for (uint64_t lag = 0ULL; lag < f0_len; ++lag) {
      rho_ir[static_cast<size_t>(lag)] = bwen_varpro_psf::dot_n(f0_ir, f0_ir + lag, f0_len - lag);
    }
    if (std::isfinite(rho_ir[0]) && rho_ir[0] > 1e-30) {
      const double inv0 = 1.0 / rho_ir[0];
      for (double &v : rho_ir) v = std::isfinite(v) ? (v * inv0) : 0.0;
    } else {
      rho_ir.assign(1U, 1.0);
    }
  } else {
    rho_ir.assign(1U, 1.0);
  }

  // 4. Empirical residual autocorrelation (centered) -> Bartlett HAC + Bartlett neff + rho1/rho2
  const double r_mean = r_sum / static_cast<double>(n_w);
  std::vector<double> rc(static_cast<size_t>(n_w));
  double c0 = 0.0;
  for (uint64_t i = 0ULL; i < n_w; ++i) {
    const double d = r[static_cast<size_t>(i)] - r_mean;
    rc[static_cast<size_t>(i)] = d;
    c0 += d * d;
  }
  const uint64_t L_hac = std::min<uint64_t>(cfg.hac_max_lag, n_w / 4ULL);
  std::vector<double> rho_emp(static_cast<size_t>(L_hac + 1ULL), 0.0);
  rho_emp[0] = 1.0;
  double bart_tau = 1.0;
  bool bart_pos = true;
  double rho1_raw = 0.0;
  double rho2_raw = 0.0;
  if (c0 > 1e-30) {
    const double inv_c0 = 1.0 / c0;
    if (n_w > 1ULL) {
      rho1_raw = bwen_varpro_psf::dot_n(rc.data(), rc.data() + 1ULL, n_w - 1ULL) * inv_c0;
    }
    if (n_w > 2ULL) {
      rho2_raw = bwen_varpro_psf::dot_n(rc.data(), rc.data() + 2ULL, n_w - 2ULL) * inv_c0;
    }
    for (uint64_t lag = 1ULL; lag <= L_hac; ++lag) {
      const double cl = bwen_varpro_psf::dot_n(rc.data(), rc.data() + lag, n_w - lag);
      const double rl = cl * inv_c0;
      // Bartlett taper guarantees PSD Toeplitz matrix for HAC variance!
      rho_emp[static_cast<size_t>(lag)] =
          rl * (1.0 - static_cast<double>(lag) / static_cast<double>(L_hac + 1ULL));
      if (bart_pos) {
        if (cl > 0.0) {
          bart_tau += 2.0 * (1.0 - static_cast<double>(lag) / static_cast<double>(n_w)) * rl;
        } else {
          bart_pos = false;
        }
      }
    }
  }
  out.bartlett_neff =
      std::max(4.0, std::min(static_cast<double>(n_w), static_cast<double>(n_w) / bart_tau));
  const double rho1_0 = (rho_ir.size() > 1U) ? rho_ir[1] : 0.0;
  const double rho2_0 = (rho_ir.size() > 2U) ? rho_ir[2] : 0.0;
  out.rho1_excess = rho1_raw - rho1_0;
  out.rho2_excess = rho2_raw - rho2_0;

  // 5. Robust MAD, first-difference MAD (calibrated for f0_ir!), Peak-F, Tail excess, Dome frac
  std::vector<double> scratch(r.begin(), r.end());
  const double med_r = median_inplace(scratch);
  for (uint64_t i = 0ULL; i < n_w; ++i) {
    scratch[static_cast<size_t>(i)] = std::fabs(r[static_cast<size_t>(i)] - med_r);
  }
  out.sigma_mad = std::max(1e-15, 1.4826 * median_inplace(scratch));
  out.rms_mad_ratio = out.sigma_rms / out.sigma_mad;

  // Tail excess energy above 4.0 * sigma_mad
  double tail_sum = 0.0;
  const double inv_mad = 1.0 / out.sigma_mad;
  for (uint64_t i = 0ULL; i < n_w; ++i) {
    const double z = std::fabs(r[static_cast<size_t>(i)] - med_r) * inv_mad;
    if (z > 4.0) {
      const double ex = z - 4.0;
      tail_sum += ex * ex;
    }
  }
  out.tail_excess = tail_sum / std::max(1.0, ne0);

  // Calibrated first-difference MAD
  scratch.resize(static_cast<size_t>(n_w - 1ULL));
  for (uint64_t i = 0ULL; i + 1ULL < n_w; ++i) {
    scratch[static_cast<size_t>(i)] = r[static_cast<size_t>(i + 1ULL)] - r[static_cast<size_t>(i)];
  }
  const double med_dr = median_inplace(scratch);
  for (size_t i = 0U; i < scratch.size(); ++i) scratch[i] = std::fabs(scratch[i] - med_dr);
  const double diff_scale = std::sqrt(std::max(1e-4, 2.0 * (1.0 - rho1_0)));
  out.sigma_dmad = std::max(1e-15, 1.4826 * median_inplace(scratch) / diff_scale);
  out.rms_dmad_ratio = out.sigma_rms / out.sigma_dmad;

  // Peak-localized excess residual F-ratio (top 15% |y_w| vs bottom 50% |y_w|)
  scratch.resize(static_cast<size_t>(n_w));
  for (uint64_t i = 0ULL; i < n_w; ++i) scratch[static_cast<size_t>(i)] = std::fabs(y_w[i]);
  const double q85 = quantile_inplace(scratch, 0.85);
  for (uint64_t i = 0ULL; i < n_w; ++i) scratch[static_cast<size_t>(i)] = std::fabs(y_w[i]);
  const double q50 = quantile_inplace(scratch, 0.50);
  double pk_sum = 0.0, bg_sum = 0.0;
  uint64_t pk_cnt = 0ULL, bg_cnt = 0ULL;
  for (uint64_t i = 0ULL; i < n_w; ++i) {
    const double ay = std::fabs(y_w[i]);
    const double r2 = r[static_cast<size_t>(i)] * r[static_cast<size_t>(i)];
    if (ay >= q85) { pk_sum += r2; ++pk_cnt; }
    if (ay <= q50) { bg_sum += r2; ++bg_cnt; }
  }
  const double pk_mean = (pk_cnt > 0ULL) ? (pk_sum / static_cast<double>(pk_cnt)) : 0.0;
  const double bg_mean = (bg_cnt > 0ULL) ? (bg_sum / static_cast<double>(bg_cnt)) : 1e-30;
  out.peak_bg_f = pk_mean / std::max(1e-30, bg_mean);

  // Unmodeled broadband dome fraction via O(n) 3-pass box Gaussian approximation
  std::vector<double> r_dome(static_cast<size_t>(n_w), 0.0);
  fast_box3_smooth(r.data(), n_w, cfg.dome_sigma, r_dome.data());
  out.dome_frac = bwen_varpro_psf::dot_n(r_dome.data(), r_dome.data(), n_w) / std::max(1e-30, r_norm2);

  // 6. Helper: Profiled Rao Score z-statistic with exact Toeplitz-HAC variance
  std::vector<double> gp(static_cast<size_t>(n_w));
  auto eval_rao_z = [&](const std::vector<double> &g_raw) -> double {
    std::memcpy(gp.data(), g_raw.data(), static_cast<size_t>(n_w * sizeof(double)));
    for (uint64_t c = 0ULL; c < q_cols; ++c) {
      const double *qc = Q_act.data() + c * n_w;
      const double proj = bwen_varpro_psf::dot_n(qc, gp.data(), n_w);
      for (uint64_t i = 0ULL; i < n_w; ++i) gp[static_cast<size_t>(i)] -= proj * qc[i];
    }
    const double q_var =
        quad_form_toeplitz_fused(gp.data(), n_w, rho_ir, rho_emp, cfg.enable_hac_norm);
    const double denom = out.sigma_rms * std::sqrt(std::max(1e-30, q_var));
    if (!(denom > 1e-30)) return 0.0;
    return std::fabs(bwen_varpro_psf::dot_n(r.data(), gp.data(), n_w)) / denom;
  };

  // 7. Compute D1, D2, multi-scale DoG (PSF Rao scores) and position-weighted D1 (Stretch Rao)
  std::vector<double> d1(static_cast<size_t>(n_w), 0.0);
  std::vector<double> d2(static_cast<size_t>(n_w), 0.0);
  for (uint64_t i = 1ULL; i + 1ULL < n_w; ++i) {
    d1[static_cast<size_t>(i)] = 0.5 * (y_hat[static_cast<size_t>(i + 1ULL)] - y_hat[static_cast<size_t>(i - 1ULL)]);
    d2[static_cast<size_t>(i)] = y_hat[static_cast<size_t>(i + 1ULL)] - 2.0 * y_hat[static_cast<size_t>(i)] +
                                 y_hat[static_cast<size_t>(i - 1ULL)];
  }
  out.z_shift = eval_rao_z(d1);

  if (cfg.enable_psf_score) {
    out.z_d2 = eval_rao_z(d2);
    std::vector<double> g_dog(static_cast<size_t>(n_w), 0.0);
    bwen_varpro_psf::convolve_psf_colmajor(y_hat.data(), n_w, 1ULL, 1.5, 0.0, g_dog.data());
    for (uint64_t i = 0ULL; i < n_w; ++i) g_dog[static_cast<size_t>(i)] -= y_hat[static_cast<size_t>(i)];
    out.z_dog15 = eval_rao_z(g_dog);

    bwen_varpro_psf::convolve_psf_colmajor(y_hat.data(), n_w, 1ULL, 3.0, 0.0, g_dog.data());
    for (uint64_t i = 0ULL; i < n_w; ++i) g_dog[static_cast<size_t>(i)] -= y_hat[static_cast<size_t>(i)];
    out.z_dog30 = eval_rao_z(g_dog);

    out.z_psf_max = std::max(out.z_d2, std::max(out.z_dog15, out.z_dog30));
  }

  if (cfg.enable_stretch_score) {
    const double ctr = 0.5 * static_cast<double>(n_w - 1ULL);
    std::vector<double> g_str(static_cast<size_t>(n_w), 0.0);
    for (uint64_t i = 0ULL; i < n_w; ++i) {
      g_str[static_cast<size_t>(i)] = (static_cast<double>(i) - ctr) * d1[static_cast<size_t>(i)];
    }
    out.z_str_d1 = eval_rao_z(g_str);

    std::vector<double> y_sm(static_cast<size_t>(n_w), 0.0);
    bwen_varpro_psf::convolve_psf_colmajor(y_hat.data(), n_w, 1ULL, 2.5, 0.0, y_sm.data());
    g_str[0] = 0.0;
    g_str[static_cast<size_t>(n_w - 1ULL)] = 0.0;
    for (uint64_t i = 1ULL; i + 1ULL < n_w; ++i) {
      const double d1s = 0.5 * (y_sm[static_cast<size_t>(i + 1ULL)] - y_sm[static_cast<size_t>(i - 1ULL)]);
      g_str[static_cast<size_t>(i)] = (static_cast<double>(i) - ctr) * d1s;
    }
    out.z_str_sm = eval_rao_z(g_str);
    out.z_str_max = std::max(out.z_str_d1, out.z_str_sm);
  }

  // 8. Combine gate decisions
  out.dome_detected = cfg.enable_dome_guard &&
                      (out.rms_dmad_ratio > cfg.dome_rms_dmad_thresh) &&
                      (out.dome_frac > cfg.dome_frac_thresh);
  out.allow_psf_in_t3 = !out.dome_detected;

  out.trigger_psf = cfg.enable_psf_score && out.allow_psf_in_t3 &&
                    (out.z_psf_max >= cfg.z_psf_thresh);
  out.trigger_stretch = cfg.enable_stretch_score && (out.z_str_max >= cfg.z_stretch_thresh);
  out.trigger_struct = cfg.enable_resid_struct &&
                       ((out.peak_bg_f >= cfg.peak_bg_f_thresh && out.tail_excess >= cfg.tail_excess_thresh) ||
                        (out.rho1_excess >= cfg.rho1_excess_thresh && out.peak_bg_f >= 4.0));

  out.trigger_t3 = out.trigger_psf || out.trigger_stretch || out.trigger_struct;
  return out;
}

// ============================================================================
// Post-Shift Lightweight Active-Fit Extraction & Gated Escalation Wrapper
// ============================================================================

struct PostShiftFitState {
  bwen_varpro_psf::VarProPsfResult shift_res;
  std::vector<double> y_w_post_shift; // length n_w
  std::vector<double> W_act;          // n_w x k_act (col-major)
  std::vector<double> u_act;          // length k_act
  std::vector<uint32_t> supp_act;     // global column indices
  uint64_t k_act = 0ULL;
};

// Extract the post-shift NNLS active fit (W_act, u_act) for a given support.
inline void compute_post_fit_from_supp(
    const double *X_w, uint64_t n_w, const double *y_w,
    const std::vector<uint32_t> &supp, double rho,
    std::vector<double> &W_act_out, std::vector<double> &u_act_out) {
  const uint64_t k = static_cast<uint64_t>(supp.size());
  W_act_out.resize(static_cast<size_t>(n_w * k));
  std::vector<uint32_t> loc(static_cast<size_t>(k));
  for (uint64_t c = 0ULL; c < k; ++c) {
    std::memcpy(W_act_out.data() + c * n_w, X_w + static_cast<uint64_t>(supp[static_cast<size_t>(c)]) * n_w,
                static_cast<size_t>(n_w * sizeof(double)));
    loc[static_cast<size_t>(c)] = static_cast<uint32_t>(c);
  }
  (void)bwen_varpro_psf::solve_small_nnls(W_act_out.data(), n_w, loc, y_w, rho, u_act_out);
}

// Combined 1D Rigid-Shift + < 2 ms FastGate + Conditional Full 3D Alignment result
struct FastGatedVarProResult {
  bwen_varpro_psf::VarProPsfResult vp;
  FastGateResult gate;
  double shift_ms = 0.0;
  double gate_ms = 0.0;
  double full_align_ms = 0.0;
  bool escalated_to_t3 = false;
};

// 1D Rigid-Shift VarPro exporting its already-computed post-shift active fit
// (y_w_post_shift, W_act, u_act) with zero extra O(n*p) library scan.
inline PostShiftFitState align_rigid_shift_with_fit(
    const double *X_raw, uint64_t n, uint64_t p, const double *y_raw,
    const double *X_w0_opt, const double *y_w0_opt,
    const bwen_varpro_psf::BandedWhitener *U_opt,
    double *X_out, double *y_out,
    const bwen_varpro_psf::VarProPsfConfig &cfg_in,
    const uint32_t *comp_id) {
  using namespace bwen_varpro_psf;
  PostShiftFitState st;
  VarProPsfConfig cfg = cfg_in;
  cfg.enable_psf = false;
  cfg.enable_stretch = false;

  const bool has_U = (U_opt != nullptr && !U_opt->empty());
  const uint64_t n_w = has_U ? U_opt->n_out : n;
  const double ne0 = (std::isfinite(cfg.n_eff) && cfg.n_eff > 0.0)
                         ? std::max(2.0, cfg.n_eff)
                         : std::max(2.0, static_cast<double>(n_w));
  st.shift_res.out_neff = ne0;

  if (y_raw != nullptr && y_out != nullptr && y_raw != y_out && n > 0ULL) {
    std::memcpy(y_out, y_raw, static_cast<size_t>(n * sizeof(double)));
  }
  if (X_raw != nullptr && X_out != nullptr && X_raw != X_out && n > 0ULL && p > 0ULL) {
    std::memcpy(X_out, X_raw, static_cast<size_t>(n * p * sizeof(double)));
  }
  if (X_raw == nullptr || y_raw == nullptr || n < 8ULL || p == 0ULL || cfg.k_target == 0ULL) {
    return st;
  }
  if (has_U && (U_opt->n_in != n || !U_opt->is_valid())) return st;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!std::isfinite(y_raw[i])) return st;
  }
  for (uint64_t k = 0ULL; k < n * p; ++k) {
    if (!std::isfinite(X_raw[k])) return st;
  }

  std::vector<double> X_w0_buf, y_w0_buf;
  const double *X_w0 = X_raw;
  const double *y_w0 = y_raw;
  if (has_U) {
    if (X_w0_opt != nullptr) {
      for (uint64_t k = 0ULL; k < n_w * p; ++k) {
        if (!std::isfinite(X_w0_opt[k])) return st;
      }
      X_w0 = X_w0_opt;
    } else {
      X_w0_buf.resize(static_cast<size_t>(n_w * p));
      U_opt->apply_colmajor(X_raw, p, X_w0_buf.data());
      X_w0 = X_w0_buf.data();
    }
    if (y_w0_opt != nullptr) {
      for (uint64_t i = 0ULL; i < n_w; ++i) {
        if (!std::isfinite(y_w0_opt[i])) return st;
      }
      y_w0 = y_w0_opt;
    } else {
      y_w0_buf.resize(static_cast<size_t>(n_w));
      U_opt->apply_colmajor(y_raw, 1ULL, y_w0_buf.data());
      y_w0 = y_w0_buf.data();
    }
  }
  if (!(dot_n(y_w0, y_w0, n_w) > 1e-30)) return st;

  const double dmax = (cfg.enable_shift && std::isfinite(cfg.delta_max) && cfg.delta_max > 0.0)
                          ? std::min(cfg.delta_max, 4.0)
                          : 0.0;
  if (dmax == 0.0) {
    // Skip shift search, but populate 0-shift pilot OMP fit so Step 2 (FastGate) and Step 3 can run.
    const auto ev0 = eval_omp_varpro(X_w0, n_w, p, y_w0, comp_id, cfg.k_target, cfg.rho, true);
    st.shift_res.phi_0_star = ev0.first;
    st.shift_res.phi_best = ev0.first;
    st.shift_res.subspace_size = static_cast<uint32_t>(std::min<uint64_t>(p, UINT32_MAX));
    st.y_w_post_shift.assign(y_w0, y_w0 + n_w);
    st.supp_act = ev0.second;
    st.k_act = static_cast<uint64_t>(st.supp_act.size());
    if (st.k_act > 0ULL) {
      compute_post_fit_from_supp(X_w0, n_w, y_w0, st.supp_act, cfg.rho, st.W_act, st.u_act);
    }
    return st;
  }

  const uint64_t max_sub =
      std::max<uint64_t>(cfg.k_target + 4ULL, std::min<uint64_t>(cfg.max_subspace, 32ULL));
  std::vector<uint32_t> S;
  auto add_s = [&](uint32_t j) {
    if (S.size() < static_cast<size_t>(max_sub) && std::find(S.begin(), S.end(), j) == S.end()) {
      S.push_back(j);
    }
  };

  if (p <= max_sub) {
    for (uint32_t j = 0U; j < static_cast<uint32_t>(p); ++j) S.push_back(j);
  } else {
    const auto og0 =
        eval_omp_varpro(X_w0, n_w, p, y_w0, comp_id, cfg.k_target + 2ULL, cfg.rho, true);
    for (uint32_t j : og0.second) add_s(j);

    std::vector<double> cn_inv(static_cast<size_t>(p), 0.0);
    for (uint64_t j = 0ULL; j < p; ++j) {
      cn_inv[static_cast<size_t>(j)] =
          1.0 / std::max(std::sqrt(dot_n(X_w0 + j * n_w, X_w0 + j * n_w, n_w)), 1e-15);
    }

    auto build_y_sh = [&](double d_g, std::vector<double> &yw_out) {
      std::vector<double> y_tmp(static_cast<size_t>(n));
      warp_affine_colmajor(y_raw, n, 1ULL, -d_g, 0.0, cfg.interp_mode, y_tmp.data());
      yw_out.resize(static_cast<size_t>(n_w));
      if (has_U) U_opt->apply_colmajor(y_tmp.data(), 1ULL, yw_out.data());
      else std::memcpy(yw_out.data(), y_tmp.data(), static_cast<size_t>(n * sizeof(double)));
    };

    auto score_batch = [&](const std::vector<std::vector<double>> &yws,
                           std::vector<double> &scores_out,
                           std::vector<std::vector<std::pair<double, uint32_t>>> *tops_out) {
      const size_t G = yws.size();
      scores_out.assign(G, 0.0);
      std::vector<double> inv_yn(G, 0.0);
      for (size_t g = 0U; g < G; ++g) {
        const double yn = std::sqrt(dot_n(yws[g].data(), yws[g].data(), n_w));
        inv_yn[g] = (yn > 1e-30) ? (1.0 / yn) : 0.0;
      }
      const size_t k_top =
          static_cast<size_t>(std::min<uint64_t>(std::max<uint64_t>(cfg.k_target, 3ULL), p));
      std::vector<std::vector<std::pair<double, uint32_t>>> bests(G);
      for (size_t g = 0U; g < G; ++g) bests[g].reserve(k_top + 4U);
      for (uint32_t j = 0U; j < static_cast<uint32_t>(p); ++j) {
        const double *xj = X_w0 + static_cast<uint64_t>(j) * n_w;
        const double cj_inv = cn_inv[j];
        const uint32_t cid = (comp_id != nullptr) ? comp_id[j] : j;
        for (size_t g = 0U; g < G; ++g) {
          if (inv_yn[g] == 0.0) continue;
          const double c = dot_n(xj, yws[g].data(), n_w) * cj_inv * inv_yn[g];
          if (c <= 0.0) continue;
          auto &bg = bests[g];
          bool found_c = false;
          for (size_t q = 0U; q < bg.size(); ++q) {
            const uint32_t qcid = (comp_id != nullptr) ? comp_id[bg[q].second] : bg[q].second;
            if (qcid == cid) {
              found_c = true;
              if (c > bg[q].first) {
                bg[q] = {c, j};
                std::sort(bg.begin(), bg.end(),
                          [](const auto &a, const auto &b) { return a.first > b.first; });
              }
              break;
            }
          }
          if (found_c) continue;
          if (bg.size() < k_top) {
            bg.emplace_back(c, j);
            if (bg.size() == k_top) {
              std::sort(bg.begin(), bg.end(),
                        [](const auto &a, const auto &b) { return a.first > b.first; });
            }
          } else if (c > bg.back().first) {
            bg.back() = {c, j};
            for (size_t q = k_top - 1U; q > 0U && bg[q].first > bg[q - 1U].first; --q) {
              std::swap(bg[q], bg[q - 1U]);
            }
          }
        }
      }
      for (size_t g = 0U; g < G; ++g) {
        auto &bg = bests[g];
        std::sort(bg.begin(), bg.end(),
                  [](const auto &a, const auto &b) { return a.first > b.first; });
        double sc = 0.0;
        for (const auto &pr : bg) sc += pr.first * pr.first;
        scores_out[g] = sc;
      }
      if (tops_out != nullptr) *tops_out = std::move(bests);
    };

    std::vector<double> grid_d(7);
    std::vector<std::vector<double>> yws_g(7);
    for (int id = 0; id < 7; ++id) {
      grid_d[static_cast<size_t>(id)] = -dmax + (2.0 * dmax) * static_cast<double>(id) / 6.0;
      build_y_sh(grid_d[static_cast<size_t>(id)], yws_g[static_cast<size_t>(id)]);
    }
    std::vector<double> g_scores;
    std::vector<std::vector<std::pair<double, uint32_t>>> g_tops;
    score_batch(yws_g, g_scores, &g_tops);

    std::vector<std::pair<double, double>> seeds;
    for (int id = 0; id < 7; ++id) seeds.emplace_back(g_scores[static_cast<size_t>(id)], grid_d[static_cast<size_t>(id)]);
    std::sort(seeds.begin(), seeds.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
    std::vector<double> basins;
    for (const auto &pr : seeds) {
      bool dist = true;
      for (double b : basins) {
        if (std::fabs(pr.second - b) < 0.8) { dist = false; break; }
      }
      if (dist) basins.push_back(pr.second);
      if (basins.size() >= 2U) break;
    }

    std::vector<double> loc_d;
    std::vector<size_t> loc_bi;
    std::vector<std::vector<double>> loc_yws;
    for (size_t bi = 0U; bi < basins.size(); ++bi) {
      for (int kd = -1; kd <= 1; ++kd) {
        const double dt = std::max(-dmax, std::min(dmax, basins[bi] + 0.35 * kd));
        loc_d.push_back(dt);
        loc_bi.push_back(bi);
        loc_yws.emplace_back();
        build_y_sh(dt, loc_yws.back());
      }
    }
    std::vector<double> loc_scores;
    std::vector<std::vector<std::pair<double, uint32_t>>> loc_tops;
    score_batch(loc_yws, loc_scores, &loc_tops);
    std::vector<size_t> best_loc_idx(basins.size(), 0U);
    std::vector<double> best_loc_sc(basins.size(), -1.0);
    for (size_t li = 0U; li < loc_d.size(); ++li) {
      const size_t bi = loc_bi[li];
      if (loc_scores[li] > best_loc_sc[bi]) {
        best_loc_sc[bi] = loc_scores[li];
        best_loc_idx[bi] = li;
        basins[bi] = loc_d[li];
      }
    }

    std::vector<double> yw_g;
    for (double bd : basins) {
      build_y_sh(bd, yw_g);
      const auto og_b = eval_omp_varpro(X_w0, n_w, p, yw_g.data(), comp_id,
                                        cfg.k_target + 2ULL, cfg.rho, false);
      for (uint32_t j : og_b.second) add_s(j);
    }
    if (S.size() < static_cast<size_t>(max_sub)) {
      if (!basins.empty() && !loc_tops.empty()) {
        for (const auto &pr : loc_tops[best_loc_idx[0]]) add_s(pr.second);
      }
      const std::vector<uint32_t> sd = S;
      for (uint32_t sj : sd) {
        if (comp_id == nullptr || S.size() >= static_cast<size_t>(max_sub)) break;
        int added_rep = 0;
        for (uint32_t j = 0U; j < static_cast<uint32_t>(p) && S.size() < static_cast<size_t>(max_sub); ++j) {
          if (comp_id[j] == comp_id[sj]) {
            const size_t before = S.size();
            add_s(j);
            if (S.size() > before && ++added_rep >= 2) break;
          }
        }
      }
    }
    std::sort(S.begin(), S.end());
  }

  const uint64_t s_dim = static_cast<uint64_t>(S.size());
  st.shift_res.subspace_size = static_cast<uint32_t>(s_dim);
  if (s_dim == 0ULL) return st;

  std::vector<double> X_S_raw(static_cast<size_t>(n * s_dim));
  std::vector<double> X_S_w0(static_cast<size_t>(n_w * s_dim));
  std::vector<uint32_t> comp_S(static_cast<size_t>(s_dim));
  for (uint64_t c = 0ULL; c < s_dim; ++c) {
    std::memcpy(X_S_raw.data() + c * n, X_raw + static_cast<uint64_t>(S[c]) * n,
                static_cast<size_t>(n * sizeof(double)));
    std::memcpy(X_S_w0.data() + c * n_w, X_w0 + static_cast<uint64_t>(S[c]) * n_w,
                static_cast<size_t>(n_w * sizeof(double)));
    comp_S[static_cast<size_t>(c)] = (comp_id != nullptr) ? comp_id[S[c]] : S[c];
  }

  std::vector<double> X_tmp(static_cast<size_t>(n * s_dim));
  std::vector<double> W_cur(static_cast<size_t>(n_w * s_dim));
  std::vector<double> u_tmp;

  auto eval_sh = [&](double d, bool polish) -> std::pair<double, std::vector<uint32_t>> {
    if (std::fabs(d) < 1e-15) {
      return eval_omp_varpro(X_S_w0.data(), n_w, s_dim, y_w0, comp_S.data(), cfg.k_target, cfg.rho, polish);
    }
    warp_affine_colmajor(X_S_raw.data(), n, s_dim, d, 0.0, cfg.interp_mode, X_tmp.data());
    if (has_U) U_opt->apply_colmajor(X_tmp.data(), s_dim, W_cur.data());
    else std::memcpy(W_cur.data(), X_tmp.data(), static_cast<size_t>(n * s_dim * sizeof(double)));
    return eval_omp_varpro(W_cur.data(), n_w, s_dim, y_w0, comp_S.data(), cfg.k_target, cfg.rho, polish);
  };

  auto eval_fixed_sh = [&](double d, const std::vector<uint32_t> &supp) -> double {
    const uint64_t m = static_cast<uint64_t>(supp.size());
    if (m == 0ULL) return 0.5 * dot_n(y_w0, y_w0, n_w);
    for (uint64_t a = 0ULL; a < m; ++a) {
      std::memcpy(X_tmp.data() + a * n, X_S_raw.data() + static_cast<uint64_t>(supp[a]) * n,
                  static_cast<size_t>(n * sizeof(double)));
    }
    if (std::fabs(d) >= 1e-15) {
      warp_affine_colmajor(X_tmp.data(), n, m, d, 0.0, cfg.interp_mode, X_tmp.data());
    }
    if (has_U) U_opt->apply_colmajor(X_tmp.data(), m, W_cur.data());
    else std::memcpy(W_cur.data(), X_tmp.data(), static_cast<size_t>(n * m * sizeof(double)));
    std::vector<uint32_t> loc(static_cast<size_t>(m));
    for (uint64_t a = 0ULL; a < m; ++a) loc[static_cast<size_t>(a)] = static_cast<uint32_t>(a);
    return solve_small_nnls(W_cur.data(), n_w, loc, y_w0, cfg.rho, u_tmp);
  };

  const double gr = 0.5 * (std::sqrt(5.0) - 1.0);
  auto golden_min = [&](auto &&fn, double a, double b, int iters) -> double {
    double c = b - gr * (b - a);
    double d = a + gr * (b - a);
    double fc = fn(c), fd = fn(d);
    for (int it = 0; it < iters; ++it) {
      if (fc < fd) { b = d; d = c; fd = fc; c = b - gr * (b - a); fc = fn(c); }
      else { a = c; c = d; fc = fd; d = a + gr * (b - a); fd = fn(d); }
    }
    return 0.5 * (a + b);
  };

  const auto ev0 = eval_sh(0.0, true);
  const double phi_0 = ev0.first;

  constexpr int NG = 17;
  double gv[NG];
  const double step = 2.0 * dmax / static_cast<double>(NG - 1);
  int b0 = NG / 2, b1 = -1;
  for (int i = 0; i < NG; ++i) {
    gv[i] = eval_sh(-dmax + step * i, false).first;
    if (gv[i] < gv[b0]) b0 = i;
  }
  for (int i = 0; i < NG; ++i) {
    if (std::abs(i - b0) >= 2 && (b1 < 0 || gv[i] < gv[b1])) b1 = i;
  }
  double best_d = 0.0;
  auto best_ev = ev0;
  for (int bi : {b0, b1}) {
    if (bi < 0) continue;
    const double ctr = -dmax + step * bi;
    const double d_opt = golden_min([&](double x) { return eval_sh(x, false).first; },
                                    std::max(-dmax, ctr - step), std::min(dmax, ctr + step), 10);
    auto pol = eval_sh(d_opt, true);
    if (pol.first < best_ev.first) { best_ev = std::move(pol); best_d = d_opt; }
  }
  if (!best_ev.second.empty()) {
    const double df = golden_min([&](double x) { return eval_fixed_sh(x, best_ev.second); },
                                 std::max(-dmax, best_d - step), std::min(dmax, best_d + step), 10);
    auto pol = eval_sh(df, true);
    if (pol.first <= best_ev.first) { best_ev = std::move(pol); best_d = df; }
  }

  st.shift_res.delta_raw_best = best_d;
  st.shift_res.phi_0_star = phi_0;
  st.shift_res.phi_best = best_ev.first;

  bool accepted = false;
  if (std::fabs(best_d) >= cfg.delta_deadzone) {
    const double lne0 = std::log(ne0);
    const double phi_0_same =
        best_ev.second.empty()
            ? phi_0
            : solve_small_nnls(X_S_w0.data(), n_w, best_ev.second, y_w0, cfg.rho, u_tmp);
    const double phi_0_star = std::min(phi_0, phi_0_same);
    const double warp_prior = (best_d / 1.25) * (best_d / 1.25);
    const double bic_gain =
        ne0 * std::log(std::max(1e-30, phi_0_star) / std::max(1e-30, best_ev.first)) -
        (cfg.bic_kappa + warp_prior) * lne0;
    const double same_gain =
        ne0 * std::log(std::max(1e-30, phi_0_same) / std::max(1e-30, best_ev.first));
    if (bic_gain > 0.0 && same_gain > cfg.bic_kappa * lne0) {
      accepted = true;
      st.shift_res.accepted = true;
      st.shift_res.delta_hat = best_d;
      st.shift_res.bic_gain = bic_gain;
      st.shift_res.phi_0_star = phi_0_star;
      st.shift_res.active_dofs = 1U;
    }
  }

  // Export post-shift whitened vector y_w_post_shift and active fit (W_act, u_act)
  // in O(n * K) with zero extra O(n * p) library scan.
  const std::vector<uint32_t> &win_sub_supp = accepted ? best_ev.second : ev0.second;
  st.k_act = static_cast<uint64_t>(win_sub_supp.size());
  st.supp_act.resize(static_cast<size_t>(st.k_act));
  for (uint64_t c = 0ULL; c < st.k_act; ++c) {
    st.supp_act[static_cast<size_t>(c)] = S[win_sub_supp[static_cast<size_t>(c)]];
  }
  st.y_w_post_shift.resize(static_cast<size_t>(n_w));

  if (accepted) {
    if (cfg.apply_warp_to_obs) {
      std::vector<double> y_sh_raw(static_cast<size_t>(n));
      warp_affine_colmajor(y_raw, n, 1ULL, -best_d, 0.0, cfg.interp_mode, y_sh_raw.data());
      if (y_out != nullptr) {
        std::memcpy(y_out, y_sh_raw.data(), static_cast<size_t>(n * sizeof(double)));
      }
      if (has_U) U_opt->apply_colmajor(y_sh_raw.data(), 1ULL, st.y_w_post_shift.data());
      else std::memcpy(st.y_w_post_shift.data(), y_sh_raw.data(), static_cast<size_t>(n * sizeof(double)));
      st.shift_res.x_modified = false;
      st.shift_res.x_nonneg_preserved = true;

      // Update Satterthwaite n_eff for rigid shift identically to bwen_varpro_psf.h
      const double sh = -best_d;
      const double f = sh - std::floor(sh);
      if (cfg.interp_mode == InterpMode::LINEAR_CLAMP) {
        const double w0 = 1.0 - f, w1 = f;
        const double r0 = w0 * w0 + w1 * w1, r1 = w0 * w1;
        st.shift_res.out_neff =
            std::max(2.0, ne0 * (r0 * r0) / std::max(1e-30, r0 * r0 + 2.0 * r1 * r1));
      } else {
        double h[4];
        catmull_weights(f, h);
        const double r0 = dot_n(h, h, 4ULL);
        const double r1 = h[0] * h[1] + h[1] * h[2] + h[2] * h[3];
        const double r2 = h[0] * h[2] + h[1] * h[3];
        const double r3 = h[0] * h[3];
        const double tr2 = std::max(1e-30, r0 * r0 + 2.0 * (r1 * r1 + r2 * r2 + r3 * r3));
        st.shift_res.out_neff = std::max(2.0, ne0 * (r0 * r0) / tr2);
      }
    } else {
      if (X_out != nullptr) {
        warp_affine_colmajor(X_raw, n, p, best_d, 0.0, cfg.interp_mode, X_out);
      }
      std::memcpy(st.y_w_post_shift.data(), y_w0, static_cast<size_t>(n_w * sizeof(double)));
      st.shift_res.x_modified = true;
      st.shift_res.x_nonneg_preserved = (cfg.interp_mode == InterpMode::LINEAR_CLAMP);
    }
  } else {
    std::memcpy(st.y_w_post_shift.data(), y_w0, static_cast<size_t>(n_w * sizeof(double)));
  }

  // Pack the k_act active columns and solve tiny k_act x k_act NNLS against y_w_post_shift
  st.W_act.resize(static_cast<size_t>(n_w * st.k_act));
  std::vector<uint32_t> loc(static_cast<size_t>(st.k_act));
  if (accepted && !cfg.apply_warp_to_obs && st.k_act > 0ULL) {
    std::vector<double> X_act_raw(static_cast<size_t>(n * st.k_act));
    for (uint64_t c = 0ULL; c < st.k_act; ++c) {
      std::memcpy(X_act_raw.data() + c * n,
                  X_S_raw.data() + static_cast<uint64_t>(win_sub_supp[static_cast<size_t>(c)]) * n,
                  static_cast<size_t>(n * sizeof(double)));
      loc[static_cast<size_t>(c)] = static_cast<uint32_t>(c);
    }
    warp_affine_colmajor(X_act_raw.data(), n, st.k_act, best_d, 0.0, cfg.interp_mode,
                         X_act_raw.data());
    if (has_U) U_opt->apply_colmajor(X_act_raw.data(), st.k_act, st.W_act.data());
    else std::memcpy(st.W_act.data(), X_act_raw.data(), static_cast<size_t>(n * st.k_act * sizeof(double)));
  } else {
    for (uint64_t c = 0ULL; c < st.k_act; ++c) {
      std::memcpy(st.W_act.data() + c * n_w,
                  X_S_w0.data() + static_cast<uint64_t>(win_sub_supp[static_cast<size_t>(c)]) * n_w,
                  static_cast<size_t>(n_w * sizeof(double)));
      loc[static_cast<size_t>(c)] = static_cast<uint32_t>(c);
    }
  }
  (void)solve_small_nnls(st.W_act.data(), n_w, loc, st.y_w_post_shift.data(), cfg.rho, st.u_act);
  return st;
}

// End-to-end 1D Rigid-Shift -> < 2 ms Fast Gate -> Conditional Full 3D Alignment
inline FastGatedVarProResult align_spectrum_varpro_psf_fastgated(
    const double *X_raw, uint64_t n, uint64_t p, const double *y_raw,
    const double *X_w0_opt, const double *y_w0_opt,
    const bwen_varpro_psf::BandedWhitener *U_opt,
    double *X_out, double *y_out,
    const bwen_varpro_psf::VarProPsfConfig &cfg_full_in,
    const FastGateConfig &gate_cfg,
    const uint32_t *comp_id) {
  FastGatedVarProResult out;
  const bool has_U = (U_opt != nullptr && !U_opt->empty());
  const uint64_t n_w = has_U ? U_opt->n_out : n;
  const double ne0 = (std::isfinite(cfg_full_in.n_eff) && cfg_full_in.n_eff > 0.0)
                         ? std::max(2.0, cfg_full_in.n_eff)
                         : std::max(2.0, static_cast<double>(n_w));
  out.vp.out_neff = ne0;

  if (!cfg_full_in.enable_shift && !cfg_full_in.enable_psf && !cfg_full_in.enable_stretch) {
    if (y_raw != nullptr && y_out != nullptr && y_raw != y_out && n > 0ULL) {
      std::memcpy(y_out, y_raw, static_cast<size_t>(n * sizeof(double)));
    }
    if (X_raw != nullptr && X_out != nullptr && X_raw != X_out && n > 0ULL && p > 0ULL) {
      std::memcpy(X_out, X_raw, static_cast<size_t>(n * p * sizeof(double)));
    }
    return out;
  }

  // Step 1: Run 1D Rigid-Shift into scratch buffers so X_raw/y_raw are NEVER mutated
  // even under in-place aliasing (X_out == X_raw or y_out == y_raw).
  bwen_varpro_psf::VarProPsfConfig cfg_shift = cfg_full_in;
  cfg_shift.enable_psf = false;
  cfg_shift.enable_stretch = false;

  std::vector<double> y_sh_buf;
  std::vector<double> X_sh_buf;
  if (y_raw != nullptr && n > 0ULL) y_sh_buf.resize(static_cast<size_t>(n));
  if (!cfg_shift.apply_warp_to_obs && X_raw != nullptr && X_out != nullptr && n > 0ULL && p > 0ULL) {
    X_sh_buf.resize(static_cast<size_t>(n * p));
  }

  auto commit_step1 = [&]() {
    if (y_out != nullptr && !y_sh_buf.empty()) {
      std::memcpy(y_out, y_sh_buf.data(), static_cast<size_t>(n * sizeof(double)));
    }
    if (X_out != nullptr && n > 0ULL && p > 0ULL) {
      if (!X_sh_buf.empty()) {
        std::memcpy(X_out, X_sh_buf.data(), static_cast<size_t>(n * p * sizeof(double)));
      } else if (X_raw != nullptr && X_out != X_raw) {
        std::memcpy(X_out, X_raw, static_cast<size_t>(n * p * sizeof(double)));
      }
    }
  };

  auto t_sh_0 = std::chrono::steady_clock::now();
  PostShiftFitState sh = align_rigid_shift_with_fit(
      X_raw, n, p, y_raw, X_w0_opt, y_w0_opt, U_opt,
      X_sh_buf.empty() ? nullptr : X_sh_buf.data(),
      y_sh_buf.empty() ? nullptr : y_sh_buf.data(),
      cfg_shift, comp_id);
  out.shift_ms = std::chrono::duration<double, std::milli>(
                     std::chrono::steady_clock::now() - t_sh_0).count();
  out.vp = sh.shift_res;

  if (sh.y_w_post_shift.size() != static_cast<size_t>(n_w)) {
    commit_step1();
    return out;
  }

  // Step 2: Run O(n*K + n*L_hac) Fast Clean-Spectrum Gate (zero extra O(n*p) scan)
  auto t_g0 = std::chrono::steady_clock::now();
  out.gate = evaluate_varpro_fast_gate(
      sh.y_w_post_shift.data(), n_w,
      sh.k_act > 0ULL ? sh.W_act.data() : nullptr, sh.k_act,
      sh.k_act > 0ULL ? sh.u_act.data() : nullptr,
      cfg_full_in.noise_filter_ir.empty() ? nullptr : cfg_full_in.noise_filter_ir.data(),
      static_cast<uint64_t>(cfg_full_in.noise_filter_ir.size()),
      sh.shift_res.out_neff, gate_cfg);
  out.gate_ms = std::chrono::duration<double, std::milli>(
                    std::chrono::steady_clock::now() - t_g0).count();

  // Step 3: Escalate to full 3D PSF/Stretch alignment only if gate triggered
  if (!out.gate.trigger_t3) {
    out.escalated_to_t3 = false;
    commit_step1();
    return out;
  }

  out.escalated_to_t3 = true;
  bwen_varpro_psf::VarProPsfConfig cfg_full = cfg_full_in;
  if (!out.gate.allow_psf_in_t3) {
    cfg_full.enable_psf = false;
  }
  auto t_full_0 = std::chrono::steady_clock::now();
  out.vp = bwen_varpro_psf::align_spectrum_varpro_psf_impl(
      X_raw, n, p, y_raw, X_w0_opt, y_w0_opt, U_opt, X_out, y_out, cfg_full, comp_id);
  out.full_align_ms = std::chrono::duration<double, std::milli>(
                          std::chrono::steady_clock::now() - t_full_0).count();
  return out;
}

}  // namespace bwen_varpro_fastgate

#endif  // BWEN_VARPRO_FASTGATE_H
