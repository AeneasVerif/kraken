#ifndef BWEN_IRLS_H
#define BWEN_IRLS_H
/*
 * bwen_irls.h - Opt-In Additive-Covariance Scale-Mixture IRLS Preprocessor
 * and Pilot-Residual Narrow-Spike Detector (zero TCB, zero BWN1 wire changes).
 *
 * Implements the Bayesian scale-mixture covariance model:
 *   Sigma_IRLS = Sigma_base + diag(tau_i^2)
 * where outlier variances tau_i^2 >= 0 are estimated via:
 *   1. Low-frequency DCT-II Sobolev-Schur detrending (pilot residual only, so
 *      slow 1/f^2 drift or fluorescence baselines never masquerade as outliers),
 *   2. 3-step COMP_DISTINCT pilot OMP + small NNLS/LS (k_pilot = max(K+2, 6)),
 *   3. Relative pilot-residual energy floor (||r_pilot||_2 / ||y||_2 > min_rel_res_floor)
 *      preventing false activation on ultra-high-SNR / exact matches,
 *   4. Joint residual-tail + 2nd-difference curvature innovation gate (zero
 *      regression on clean Gaussian spectra: returns untouched when clean),
 *   5. Redescending Student-t_nu weights (default max_std_cap = 15.0, w_min = 1/cap^2)
 *      with optional Keep1px post-1px-mask gate and +-1-dilated 2nd-diff coverage,
 *   6. Masked / out-of-range channel exclusion (!isfinite(sigma_in[i]) || sigma_in[i] >= 1e9),
 *   7. Self-contained O(n * q^2) banded Cholesky whitening L_H^{-1} W_AR for
 *      colored AR(q) covariance:
 *        (W_AR^{-1} W_AR^{-T} + diag(tau^2))^{-1}
 *          = W_AR^T (I + W_AR diag(tau^2) W_AR^T)^{-1} W_AR
 *          = (L_H^{-1} W_AR)^T (L_H^{-1} W_AR)
 *      where H = I + W_AR diag(tau^2) W_AR^T is strictly SPD banded with
 *      half-bandwidth q <= 8 (zero n x n matrix, machine-precision parity with
 *      dense Cholesky). For diagonal modes (raw/WLS), reduces to positive row
 *      scaling sqrt(w_i) / sigma_i, preserving X >= 0 for Root OBBT.
 *
 * Pure C++17, header-only, thread-safe (zero mutable globals).
 */

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <utility>
#include <vector>

#include "bwen_varpro_shift.h"

namespace bwen_irls {

static constexpr double kPi = 3.141592653589793238462643383279502884;
static constexpr double kMaskedSigmaThreshold = 1e9;

inline bool is_masked_channel(const double *sigma_in, uint64_t i) {
  if (sigma_in == nullptr) return false;
  const double s = sigma_in[i];
  return !std::isfinite(s) || !(s > 0.0) || (s >= kMaskedSigmaThreshold);
}

struct IrlsConfig {
  bool enable_irls = false;          // Strictly opt-in (disabled by default)
  int n_steps = 3;                   // 3-step pilot IRLS
  double nu = 4.0;                   // Student-t degrees of freedom
  double delta_core = 1.6;           // Gaussian core radius
  double max_std_cap = 15.0;         // Redescending cap (recommended [10.0, 25.0])
  bool keep_1px_mask = false;        // Skip full IRLS if masking isolated 1-px spikes cleans residual
  double min_rel_res_floor = 2e-3;   // Require ||r_pilot||_2 / ||y||_2 > floor to activate
  double ar_tau_mult = 4.0;          // Additive variance multiplier for colored AR modes
  double rho = 1e-4;
  uint64_t k_target = 5ULL;
  bool nonneg = true;
};

struct IrlsResult {
  bool activated = false;
  bool skipped_low_rel_res = false;
  bool skipped_keep_1px = false;
  uint64_t n_downweighted = 0ULL;
  uint64_t n_masked = 0ULL;
  uint64_t n_1px_spikes = 0ULL;
  double pilot_rel_res = 0.0;
  double tail_frac_3sig = 0.0;
  double d2_kurtosis = 0.0;          // Excess kurtosis of 2nd-diff pilot innovation
  double d2_max_u = 0.0;             // Max standardized |d2(r_pilot)|
  double min_weight = 1.0;           // Minimum w_i over unmasked channels in [w_min, 1.0]
  std::vector<double> weights;       // 0.0 on masked bins; w_i in [w_min, 1.0] on valid bins
};

struct PilotSpikeMaskConfig {
  double min_rel_res_floor = 2e-3;     // Floor on ||r_pilot||_2 / max(||y||_2, 1e-12)
  double spike_z_thresh = 6.0;         // Standardized local 2nd-diff threshold
  double neighbor_ratio_thresh = 0.35; // Max outer-flank / spike amplitude ratio
  int max_width = 2;                   // Narrow glitch width cap (1 or 2 bins)
  double rho = 1e-4;
  uint64_t k_target = 5ULL;
  bool nonneg = true;
};

struct PilotSpikeMaskResult {
  bool checked = false;
  bool skipped_low_rel_res = false;
  uint64_t n_flagged = 0ULL;
  uint64_t n_masked_input = 0ULL;
  double pilot_rel_res = 0.0;
  double d2_mad = 0.0;
  std::vector<uint8_t> spike_mask;     // 1 = narrow pilot-residual glitch, 0 = clean
};

// Self-contained AR(q) Levinson-Durbin banded inverse-Cholesky whitener
struct ArWhitener {
  int n = 0;
  int q = 0;
  std::vector<std::vector<double>> a_list;
  std::vector<double> inv_sqrt_v;
  std::vector<double> inv_sigma;
};

// Compact row-banded filter F[i, j] for |j - i| <= m
struct BandedFilter {
  int n = 0;
  int m = 0;
  std::vector<double> data;  // size n * (2*m + 1)
};

namespace detail {

inline double vec_median(std::vector<double> v) {
  if (v.empty()) return 0.0;
  const size_t mid = v.size() / 2U;
  std::nth_element(v.begin(), v.begin() + static_cast<std::ptrdiff_t>(mid), v.end());
  if (v.size() % 2U == 1U) return v[mid];
  const double hi = v[mid];
  const double lo = *std::max_element(v.begin(), v.begin() + static_cast<std::ptrdiff_t>(mid));
  return 0.5 * (lo + hi);
}

inline double vec_std_valid(const double *v, const std::vector<uint8_t> &valid, uint64_t n) {
  uint64_t cnt = 0ULL;
  double mu = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (valid[static_cast<size_t>(i)]) {
      mu += v[i];
      ++cnt;
    }
  }
  if (cnt < 2ULL) return 0.0;
  mu /= static_cast<double>(cnt);
  double ss = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (valid[static_cast<size_t>(i)]) {
      const double d = v[i] - mu;
      ss += d * d;
    }
  }
  return std::sqrt(ss / static_cast<double>(cnt));
}

inline void solve_small_linear(int k, std::vector<double> A, std::vector<double> b,
                               std::vector<double> &x_out) {
  x_out.assign(static_cast<size_t>(std::max(0, k)), 0.0);
  if (k <= 0) return;
  for (int col = 0; col < k; ++col) {
    int piv = col;
    double best = std::fabs(A[static_cast<size_t>(col * k + col)]);
    for (int row = col + 1; row < k; ++row) {
      const double v = std::fabs(A[static_cast<size_t>(row * k + col)]);
      if (v > best) {
        best = v;
        piv = row;
      }
    }
    if (piv != col) {
      for (int c = col; c < k; ++c) {
        std::swap(A[static_cast<size_t>(col * k + c)],
                  A[static_cast<size_t>(piv * k + c)]);
      }
      std::swap(b[static_cast<size_t>(col)], b[static_cast<size_t>(piv)]);
    }
    const double diag = A[static_cast<size_t>(col * k + col)];
    if (!(std::fabs(diag) > 1e-30)) continue;
    for (int row = col + 1; row < k; ++row) {
      const double fac = A[static_cast<size_t>(row * k + col)] / diag;
      for (int c = col + 1; c < k; ++c) {
        A[static_cast<size_t>(row * k + c)] -= fac * A[static_cast<size_t>(col * k + c)];
      }
      b[static_cast<size_t>(row)] -= fac * b[static_cast<size_t>(col)];
    }
  }
  for (int row = k - 1; row >= 0; --row) {
    double s = b[static_cast<size_t>(row)];
    for (int c = row + 1; c < k; ++c) {
      s -= A[static_cast<size_t>(row * k + c)] * x_out[static_cast<size_t>(c)];
    }
    const double diag = A[static_cast<size_t>(row * k + row)];
    x_out[static_cast<size_t>(row)] = (std::fabs(diag) > 1e-30) ? (s / diag) : 0.0;
  }
}

inline double median_col_norm_colmajor(const double *X, int n, int p) {
  std::vector<double> norms(static_cast<size_t>(p), 0.0);
  for (int col = 0; col < p; ++col) {
    const double *xj = X + static_cast<size_t>(col) * static_cast<size_t>(n);
    double s = 0.0;
    for (int i = 0; i < n; ++i) {
      if (std::isfinite(xj[i])) s += xj[i] * xj[i];
    }
    norms[static_cast<size_t>(col)] = std::sqrt(s);
  }
  return vec_median(std::move(norms));
}

inline double preserve_scale_colmajor(const double *X_raw, double *X_tilde,
                                      double *y_tilde, int n, int p) {
  if (n <= 0 || p <= 0 || X_raw == nullptr || X_tilde == nullptr) return 1.0;
  const double med_raw = median_col_norm_colmajor(X_raw, n, p);
  const double med_til = std::max(1e-30, median_col_norm_colmajor(X_tilde, n, p));
  const double c = (std::isfinite(med_raw) && med_raw > 0.0) ? (med_raw / med_til) : 1.0;
  const size_t np = static_cast<size_t>(n) * static_cast<size_t>(p);
  for (size_t i = 0U; i < np; ++i) X_tilde[i] *= c;
  if (y_tilde != nullptr) {
    for (int i = 0; i < n; ++i) y_tilde[i] *= c;
  }
  return c;
}

// Orthonormal low-frequency DCT-II Sobolev-Schur detrender P_S = I - Q diag(sh) Q^T
// Orthonormalized strictly on the valid (unmasked) channel mask so masked bins remain 0.
struct DctSchurBasis {
  uint64_t n = 0ULL;
  int d_b = 0;
  std::vector<double> Q;    // d_b x n (column-major: basis k at Q + k*n)
  std::vector<double> sh;   // shrinkage factor 1 - sqrt(tau_k / (1 + tau_k))
  std::vector<uint8_t> valid;

  void init(uint64_t n_in, const std::vector<uint8_t> &valid_in) {
    n = n_in;
    valid = valid_in;
    uint64_t n_valid = 0ULL;
    for (uint8_t v : valid) {
      if (v) ++n_valid;
    }
    if (n_valid < 16ULL) {
      d_b = 0;
      Q.clear();
      sh.clear();
      return;
    }
    d_b = static_cast<int>(std::min<uint64_t>(8ULL, std::max<uint64_t>(2ULL, n_valid / 24ULL)));
    if (n_valid < 64ULL) d_b = std::min(d_b, 4);
    Q.assign(static_cast<size_t>(d_b) * static_cast<size_t>(n), 0.0);
    sh.assign(static_cast<size_t>(d_b), 0.0);
    const double dn = static_cast<double>(n);
    const double scale_k = std::max(1.0, 0.45 * static_cast<double>(d_b));
    int kept = 0;
    for (int k = 0; k < d_b; ++k) {
      double *qk = Q.data() + static_cast<size_t>(kept) * static_cast<size_t>(n);
      const double w = kPi * static_cast<double>(k) / dn;
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (!valid[static_cast<size_t>(i)]) {
          qk[i] = 0.0;
        } else if (k == 0) {
          qk[i] = 1.0;
        } else {
          qk[i] = std::cos(w * (static_cast<double>(i) + 0.5));
        }
      }
      // Modified Gram-Schmidt on valid mask guarantees exact orthonormality even with masked gaps
      for (int prev = 0; prev < kept; ++prev) {
        const double *qp = Q.data() + static_cast<size_t>(prev) * static_cast<size_t>(n);
        const double proj = bwen_varpro::dot_n(qp, qk, n);
        for (uint64_t i = 0ULL; i < n; ++i) qk[i] -= proj * qp[i];
      }
      const double nrm = std::sqrt(bwen_varpro::dot_n(qk, qk, n));
      if (nrm > 1e-12) {
        const double inv = 1.0 / nrm;
        for (uint64_t i = 0ULL; i < n; ++i) qk[i] *= inv;
        const double rk = static_cast<double>(k) / scale_k;
        const double tau_k = 0.01 * (1.0 + rk * rk * rk);
        sh[static_cast<size_t>(kept)] = 1.0 - std::sqrt(tau_k / (1.0 + tau_k));
        ++kept;
      }
    }
    d_b = kept;
  }

  // out = P_S * (valid .* v), strictly zero on masked channels
  void apply(const double *v, double *out) const {
    for (uint64_t i = 0ULL; i < n; ++i) {
      out[i] = valid[static_cast<size_t>(i)] ? v[i] : 0.0;
    }
    for (int k = 0; k < d_b; ++k) {
      const double *qk = Q.data() + static_cast<size_t>(k) * static_cast<size_t>(n);
      const double coeff = sh[static_cast<size_t>(k)] * bwen_varpro::dot_n(qk, out, n);
      for (uint64_t i = 0ULL; i < n; ++i) out[i] -= coeff * qk[i];
    }
  }

  // Exact ||P_S (valid .* x)||_2^2
  double projected_norm_sq(const double *x) const {
    double n2 = 0.0;
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (valid[static_cast<size_t>(i)]) n2 += x[i] * x[i];
    }
    for (int k = 0; k < d_b; ++k) {
      const double *qk = Q.data() + static_cast<size_t>(k) * static_cast<size_t>(n);
      double c = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (valid[static_cast<size_t>(i)]) c += qk[i] * x[i];
      }
      const double s = sh[static_cast<size_t>(k)];
      n2 -= (2.0 * s - s * s) * c * c;
    }
    return std::max(0.0, n2);
  }
};

// Small weighted ridge LS / NNLS on materialized pilot sub-basis Xs_sub (n x m)
inline void solve_small_weighted_sub(const double *Xs_sub, uint64_t n, size_t m,
                                     const double *y_s, const double *sqrt_w,
                                     const std::vector<uint8_t> &valid,
                                     double rho, bool nonneg,
                                     std::vector<double> &u_out,
                                     std::vector<double> &r_unweighted_out) {
  u_out.assign(m, 0.0);
  if (m == 0U) {
    r_unweighted_out.assign(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      r_unweighted_out[static_cast<size_t>(i)] = valid[static_cast<size_t>(i)] ? y_s[i] : 0.0;
    }
    return;
  }
  if (nonneg) {
    std::vector<double> Ww(m * static_cast<size_t>(n), 0.0);
    std::vector<double> yw(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      yw[static_cast<size_t>(i)] =
          valid[static_cast<size_t>(i)] ? (y_s[i] * sqrt_w[i]) : 0.0;
    }
    for (size_t a = 0U; a < m; ++a) {
      const double *src = Xs_sub + a * static_cast<size_t>(n);
      double *dst = Ww.data() + a * static_cast<size_t>(n);
      for (uint64_t i = 0ULL; i < n; ++i) {
        dst[i] = valid[static_cast<size_t>(i)] ? (src[i] * sqrt_w[i]) : 0.0;
      }
    }
    std::vector<uint32_t> idx(m);
    for (size_t a = 0U; a < m; ++a) idx[a] = static_cast<uint32_t>(a);
    bwen_varpro::solve_small_nnls(Ww.data(), n, idx, yw.data(), rho, u_out, nullptr);
  } else {
    std::vector<double> G(m * m, 0.0), b(m, 0.0);
    for (size_t a = 0U; a < m; ++a) {
      const double *xa = Xs_sub + a * static_cast<size_t>(n);
      double ba = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (!valid[static_cast<size_t>(i)]) continue;
        const double wi = sqrt_w[i] * sqrt_w[i];
        ba += wi * xa[i] * y_s[i];
      }
      b[a] = ba;
      for (size_t c = a; c < m; ++c) {
        const double *xc = Xs_sub + c * static_cast<size_t>(n);
        double g = 0.0;
        for (uint64_t i = 0ULL; i < n; ++i) {
          if (!valid[static_cast<size_t>(i)]) continue;
          const double wi = sqrt_w[i] * sqrt_w[i];
          g += wi * xa[i] * xc[i];
        }
        G[a * m + c] = G[c * m + a] = g;
      }
      G[a * m + a] += std::max(1e-10, rho);
    }
    solve_small_linear(static_cast<int>(m), G, b, u_out);
  }
  r_unweighted_out.assign(static_cast<size_t>(n), 0.0);
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!valid[static_cast<size_t>(i)]) continue;
    double fit = 0.0;
    for (size_t a = 0U; a < m; ++a) fit += Xs_sub[a * static_cast<size_t>(n) + i] * u_out[a];
    r_unweighted_out[static_cast<size_t>(i)] = y_s[i] - fit;
  }
}

// Compute 2nd-difference curvature innovation diagnostics strictly over valid triples
struct D2Stats {
  std::vector<double> u_d2;
  double mad_d2 = 0.0;
  double kurtosis_excess = 0.0;
  double tail_frac = 0.0;
  double max_u = 0.0;
  uint64_t n_triples = 0ULL;
};

inline D2Stats compute_d2_stats(const double *r, const std::vector<uint8_t> &valid,
                                uint64_t n, double y_scale) {
  D2Stats st;
  st.u_d2.assign(static_cast<size_t>(n), 0.0);
  if (n < 5ULL) return st;
  std::vector<uint64_t> idx;
  std::vector<double> d2;
  std::vector<double> ad2;
  idx.reserve(static_cast<size_t>(n));
  d2.reserve(static_cast<size_t>(n));
  ad2.reserve(static_cast<size_t>(n));
  double mean_d2 = 0.0;
  for (uint64_t i = 1ULL; i + 1ULL < n; ++i) {
    if (!valid[static_cast<size_t>(i - 1ULL)] ||
        !valid[static_cast<size_t>(i)] ||
        !valid[static_cast<size_t>(i + 1ULL)]) {
      continue;
    }
    const double val = r[i] - 0.5 * (r[i - 1ULL] + r[i + 1ULL]);
    idx.push_back(i);
    d2.push_back(val);
    ad2.push_back(std::fabs(val));
    mean_d2 += val;
  }
  st.n_triples = static_cast<uint64_t>(d2.size());
  if (st.n_triples < 3ULL) return st;
  mean_d2 /= static_cast<double>(st.n_triples);
  st.mad_d2 = std::max(1e-12 * std::max(1e-12, y_scale), 1.4826 * vec_median(ad2));
  uint64_t tail_cnt = 0ULL;
  double m2 = 0.0, m4 = 0.0;
  for (size_t k = 0U; k < d2.size(); ++k) {
    const double ui = ad2[k] / st.mad_d2;
    st.u_d2[static_cast<size_t>(idx[k])] = ui;
    if (ui > 3.3) ++tail_cnt;
    if (ui > st.max_u) st.max_u = ui;
    const double dc = d2[k] - mean_d2;
    const double dc2 = dc * dc;
    m2 += dc2;
    m4 += dc2 * dc2;
  }
  st.tail_frac = static_cast<double>(tail_cnt) / static_cast<double>(st.n_triples);
  if (m2 > 1e-30) {
    const double var = m2 / static_cast<double>(st.n_triples);
    st.kurtosis_excess = (m4 / static_cast<double>(st.n_triples)) / (var * var) - 3.0;
  }
  return st;
}

inline bool eval_tail_gate(const double *r, const std::vector<uint8_t> &valid,
                           uint64_t n, double y_scale,
                           double &tail_frac_out, D2Stats &d2s_out) {
  std::vector<double> r_val;
  r_val.reserve(static_cast<size_t>(n));
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (valid[static_cast<size_t>(i)]) r_val.push_back(r[i]);
  }
  const uint64_t n_val = static_cast<uint64_t>(r_val.size());
  if (n_val < 8ULL) {
    tail_frac_out = 0.0;
    d2s_out = D2Stats{};
    return false;
  }
  const double med_r = vec_median(r_val);
  std::vector<double> abs_dev;
  abs_dev.reserve(r_val.size());
  for (double rv : r_val) abs_dev.push_back(std::fabs(rv - med_r));
  const double sigma_hat = std::max(1e-12 * std::max(1e-12, y_scale), 1.4826 * vec_median(abs_dev));
  uint64_t tail_cnt = 0ULL;
  double max_u_r = 0.0;
  for (double ad : abs_dev) {
    const double ui = ad / sigma_hat;
    if (ui > 3.0) ++tail_cnt;
    if (ui > max_u_r) max_u_r = ui;
  }
  tail_frac_out = static_cast<double>(tail_cnt) / static_cast<double>(n_val);
  d2s_out = compute_d2_stats(r, valid, n, y_scale);
  const double gauss_thresh =
      0.0027 + 3.0 * std::sqrt(0.0027 / static_cast<double>(std::max<uint64_t>(n_val, 10ULL)));
  const double d2_thresh =
      0.004 + 2.8 * std::sqrt(0.004 / static_cast<double>(std::max<uint64_t>(d2s_out.n_triples, 10ULL)));
  const bool res_heavy = (tail_frac_out > gauss_thresh) || (max_u_r > 4.3);
  const bool sharp_tail = (d2s_out.tail_frac > d2_thresh) || (d2s_out.max_u > 5.2);
  return res_heavy && sharp_tail;
}

}  // namespace detail

// ============================================================================
// 1. Pilot-Residual Narrow-Spike Masking Helper (1-2 px glitches on r_pilot)
//    NEVER operates on raw y peaks; requires ||r_pilot||_2 / ||y||_2 > floor
//    and local 2nd-difference dominance over immediate neighbor flanks.
// ============================================================================

inline PilotSpikeMaskResult mask_pilot_residual_spikes(
    const double *r_pilot, const double *y_raw, uint64_t n,
    const double *sigma_in = nullptr,
    const PilotSpikeMaskConfig &cfg = PilotSpikeMaskConfig{}) {
  PilotSpikeMaskResult out;
  out.spike_mask.assign(static_cast<size_t>(n), 0U);
  if (r_pilot == nullptr || y_raw == nullptr || n < 5ULL) return out;

  std::vector<uint8_t> valid(static_cast<size_t>(n), 1U);
  uint64_t n_valid = 0ULL;
  double r_norm2 = 0.0;
  double y_norm2 = 0.0;
  bool has_bad = false;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (is_masked_channel(sigma_in, i)) {
      valid[static_cast<size_t>(i)] = 0U;
      ++out.n_masked_input;
      continue;
    }
    if (!std::isfinite(r_pilot[i]) || !std::isfinite(y_raw[i])) {
      has_bad = true;
      continue;
    }
    ++n_valid;
    r_norm2 += r_pilot[i] * r_pilot[i];
    y_norm2 += y_raw[i] * y_raw[i];
  }
  if (has_bad || n_valid < 5ULL) return out;
  out.checked = true;
  out.pilot_rel_res = std::sqrt(r_norm2) / std::max(1e-12, std::sqrt(y_norm2));
  if (cfg.min_rel_res_floor > 0.0 && !(out.pilot_rel_res > cfg.min_rel_res_floor)) {
    out.skipped_low_rel_res = true;
    return out;
  }

  const double y_scale = std::max(1e-12, detail::vec_std_valid(y_raw, valid, n));
  const detail::D2Stats d2s = detail::compute_d2_stats(r_pilot, valid, n, y_scale);
  out.d2_mad = d2s.mad_d2;
  if (d2s.n_triples < 3ULL || !(d2s.mad_d2 > 0.0)) return out;

  const double z_thr = std::max(3.5, cfg.spike_z_thresh);
  const double nb_rat = std::max(0.05, std::min(0.8, cfg.neighbor_ratio_thresh));
  const int max_w = std::max(1, std::min(2, cfg.max_width));

  // Pass 1: Isolated 1-px glitches on pilot residual
  for (uint64_t i = 1ULL; i + 1ULL < n; ++i) {
    if (!valid[static_cast<size_t>(i - 1ULL)] ||
        !valid[static_cast<size_t>(i)] ||
        !valid[static_cast<size_t>(i + 1ULL)]) {
      continue;
    }
    if (!(d2s.u_d2[static_cast<size_t>(i)] >= z_thr)) continue;
    const double bg_l = (i >= 2ULL && valid[static_cast<size_t>(i - 2ULL)])
                            ? r_pilot[i - 2ULL]
                            : r_pilot[i - 1ULL];
    const double bg_r = (i + 2ULL < n && valid[static_cast<size_t>(i + 2ULL)])
                            ? r_pilot[i + 2ULL]
                            : r_pilot[i + 1ULL];
    const double bg = 0.5 * (bg_l + bg_r);
    const double amp_c = std::fabs(r_pilot[i] - bg);
    const double amp_l = std::fabs(r_pilot[i - 1ULL] - bg);
    const double amp_r = std::fabs(r_pilot[i + 1ULL] - bg);
    if (amp_c > z_thr * d2s.mad_d2 &&
        std::max(amp_l, amp_r) <= nb_rat * amp_c) {
      out.spike_mask[static_cast<size_t>(i)] = 1U;
    }
  }

  // Pass 2: Isolated 2-px narrow glitches on pilot residual (same-sign adjacent pair)
  if (max_w >= 2 && n >= 6ULL) {
    for (uint64_t i = 1ULL; i + 2ULL < n; ++i) {
      if (out.spike_mask[static_cast<size_t>(i)] ||
          out.spike_mask[static_cast<size_t>(i + 1ULL)]) {
        continue;
      }
      if (!valid[static_cast<size_t>(i - 1ULL)] ||
          !valid[static_cast<size_t>(i)] ||
          !valid[static_cast<size_t>(i + 1ULL)] ||
          !valid[static_cast<size_t>(i + 2ULL)]) {
        continue;
      }
      const double bg = 0.5 * (r_pilot[i - 1ULL] + r_pilot[i + 2ULL]);
      const double d_a = r_pilot[i] - bg;
      const double d_b = r_pilot[i + 1ULL] - bg;
      if (d_a * d_b <= 0.0) continue;
      const double min_ab = std::min(std::fabs(d_a), std::fabs(d_b));
      if (!(min_ab >= z_thr * d2s.mad_d2)) continue;
      const double outer_l = (i >= 2ULL && valid[static_cast<size_t>(i - 2ULL)])
                                 ? std::fabs(r_pilot[i - 1ULL] - r_pilot[i - 2ULL])
                                 : 0.0;
      const double outer_r = (i + 3ULL < n && valid[static_cast<size_t>(i + 3ULL)])
                                 ? std::fabs(r_pilot[i + 2ULL] - r_pilot[i + 3ULL])
                                 : 0.0;
      const double d2_pair = std::max(d2s.u_d2[static_cast<size_t>(i)],
                                      d2s.u_d2[static_cast<size_t>(i + 1ULL)]);
      if (d2_pair >= 0.5 * z_thr && std::max(outer_l, outer_r) <= nb_rat * min_ab) {
        out.spike_mask[static_cast<size_t>(i)] = 1U;
        out.spike_mask[static_cast<size_t>(i + 1ULL)] = 1U;
      }
    }
  }

  uint64_t cnt = 0ULL;
  for (uint8_t fl : out.spike_mask) {
    if (fl) ++cnt;
  }
  out.n_flagged = cnt;
  return out;
}

inline PilotSpikeMaskResult mask_pilot_residual_spikes_from_dict(
    const double *X_raw, const double *y_raw, uint64_t n, uint64_t p,
    const uint32_t *comp_id = nullptr, const double *sigma_in = nullptr,
    const PilotSpikeMaskConfig &cfg = PilotSpikeMaskConfig{}) {
  PilotSpikeMaskResult empty;
  empty.spike_mask.assign(static_cast<size_t>(n), 0U);
  if (X_raw == nullptr || y_raw == nullptr || n < 5ULL || p == 0ULL) return empty;

  std::vector<uint8_t> valid(static_cast<size_t>(n), 1U);
  uint64_t n_valid = 0ULL;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (is_masked_channel(sigma_in, i)) {
      valid[static_cast<size_t>(i)] = 0U;
    } else {
      if (!std::isfinite(y_raw[i])) return empty;
      ++n_valid;
    }
  }
  if (n_valid < 5ULL) return empty;

  const uint64_t k_pilot = std::min<uint64_t>(p, std::max<uint64_t>(cfg.k_target + 2ULL, 6ULL));
  std::vector<double> cn_inv(static_cast<size_t>(p), 0.0);
  for (uint64_t j = 0ULL; j < p; ++j) {
    const double *xj = X_raw + j * n;
    double n2 = 0.0;
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (valid[static_cast<size_t>(i)]) n2 += xj[i] * xj[i];
    }
    cn_inv[static_cast<size_t>(j)] = (n2 > 1e-30) ? (1.0 / std::sqrt(n2)) : 0.0;
  }

  std::vector<double> ones(static_cast<size_t>(n), 1.0);
  std::vector<double> r_pilot(static_cast<size_t>(n), 0.0);
  for (uint64_t i = 0ULL; i < n; ++i) {
    r_pilot[static_cast<size_t>(i)] = valid[static_cast<size_t>(i)] ? y_raw[i] : 0.0;
  }
  std::vector<uint32_t> supp;
  std::vector<double> X_sub;
  std::vector<double> u_hat;
  for (uint64_t st = 0ULL; st < k_pilot; ++st) {
    double best_sc = 0.0;
    uint32_t best_j = 0U;
    bool found = false;
    for (uint32_t j = 0U; j < static_cast<uint32_t>(p); ++j) {
      const double inv_n = cn_inv[static_cast<size_t>(j)];
      if (inv_n <= 0.0 || bwen_varpro::has_comp_clash(supp, j, comp_id)) continue;
      const double *xj = X_raw + static_cast<uint64_t>(j) * n;
      double d = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (valid[static_cast<size_t>(i)]) d += xj[i] * r_pilot[static_cast<size_t>(i)];
      }
      d *= inv_n;
      const double sc = cfg.nonneg ? d : std::fabs(d);
      if (sc > best_sc) {
        best_sc = sc;
        best_j = j;
        found = true;
      }
    }
    if (!found || !(best_sc > 0.0)) break;
    supp.push_back(best_j);
    const size_t m_cur = supp.size();
    X_sub.resize(m_cur * static_cast<size_t>(n));
    std::memcpy(X_sub.data() + (m_cur - 1U) * static_cast<size_t>(n),
                X_raw + static_cast<uint64_t>(best_j) * n,
                static_cast<size_t>(n) * sizeof(double));
    detail::solve_small_weighted_sub(X_sub.data(), n, m_cur, y_raw, ones.data(),
                                     valid, cfg.rho, cfg.nonneg, u_hat, r_pilot);
  }
  return mask_pilot_residual_spikes(r_pilot.data(), y_raw, n, sigma_in, cfg);
}

// ============================================================================
// 2. 3-Step Pilot COMP_DISTINCT OMP + Innovation-Gated Weight Estimator
// ============================================================================

inline IrlsResult estimate_irls_weights(const double *X_raw, const double *y_raw,
                                        uint64_t n, uint64_t p,
                                        const uint32_t *comp_id,
                                        const IrlsConfig &cfg,
                                        const double *sigma_in = nullptr) {
  IrlsResult res;
  res.weights.assign(static_cast<size_t>(n), 1.0);
  if (n == 0ULL) return res;

  std::vector<uint8_t> valid(static_cast<size_t>(n), 1U);
  uint64_t n_valid = 0ULL;
  double y_raw_n2 = 0.0;
  bool has_bad_y = (y_raw == nullptr);
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (is_masked_channel(sigma_in, i)) {
      valid[static_cast<size_t>(i)] = 0U;
      res.weights[static_cast<size_t>(i)] = 0.0;
      ++res.n_masked;
      continue;
    }
    if (has_bad_y || !std::isfinite(y_raw[i])) {
      has_bad_y = true;
      continue;
    }
    ++n_valid;
    y_raw_n2 += y_raw[i] * y_raw[i];
  }
  if (has_bad_y || !cfg.enable_irls || X_raw == nullptr || y_raw == nullptr ||
      n_valid < 12ULL || p == 0ULL || !(y_raw_n2 > 1e-30)) {
    return res;
  }

  const double cap = std::isfinite(cfg.max_std_cap) ? std::max(1.0, cfg.max_std_cap) : 15.0;
  const double nu = (std::isfinite(cfg.nu) && cfg.nu > 0.0) ? std::max(0.5, cfg.nu) : 4.0;
  const double dc =
      (std::isfinite(cfg.delta_core) && cfg.delta_core >= 0.0) ? cfg.delta_core : 1.6;
  const double w_min = 1.0 / (cap * cap);
  const uint64_t k_pilot = std::min<uint64_t>(p, std::max<uint64_t>(cfg.k_target + 2ULL, 6ULL));
  const int n_steps = std::max(1, cfg.n_steps);

  detail::DctSchurBasis ps;
  ps.init(n, valid);

  std::vector<double> y_s(static_cast<size_t>(n), 0.0);
  ps.apply(y_raw, y_s.data());
  const double y_scale = std::max(1e-12, detail::vec_std_valid(y_s.data(), valid, n));

  // One streaming pass over X_raw for exact projected column norms ||P_S X_j||
  std::vector<double> cn_inv(static_cast<size_t>(p), 0.0);
  for (uint64_t j = 0ULL; j < p; ++j) {
    const double n2 = ps.projected_norm_sq(X_raw + j * n);
    cn_inv[static_cast<size_t>(j)] = (n2 > 1e-30) ? (1.0 / std::sqrt(n2)) : 0.0;
  }

  std::vector<double> w(static_cast<size_t>(n), 1.0);
  std::vector<double> sqrt_w(static_cast<size_t>(n), 1.0);
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!valid[static_cast<size_t>(i)]) {
      w[static_cast<size_t>(i)] = 0.0;
      sqrt_w[static_cast<size_t>(i)] = 0.0;
    }
  }
  std::vector<double> r_raw(static_cast<size_t>(n), 0.0);
  std::vector<double> z_tmp(static_cast<size_t>(n), 0.0);
  std::vector<double> pz(static_cast<size_t>(n), 0.0);
  std::vector<double> Xs_sub;
  std::vector<double> u_hat;

  for (int step = 0; step < n_steps; ++step) {
    std::vector<uint32_t> supp;
    supp.reserve(static_cast<size_t>(k_pilot));
    Xs_sub.clear();
    r_raw.assign(y_s.begin(), y_s.end());

    // Fast COMP_DISTINCT pilot OMP without allocating an n x p projected copy of X
    for (uint64_t st = 0ULL; st < k_pilot; ++st) {
      for (uint64_t i = 0ULL; i < n; ++i) {
        z_tmp[static_cast<size_t>(i)] =
            valid[static_cast<size_t>(i)]
                ? (w[static_cast<size_t>(i)] * r_raw[static_cast<size_t>(i)])
                : 0.0;
      }
      ps.apply(z_tmp.data(), pz.data());

      double best_sc = 0.0;
      uint32_t best_j = 0U;
      bool found = false;
      for (uint32_t j = 0U; j < static_cast<uint32_t>(p); ++j) {
        const double inv_n = cn_inv[static_cast<size_t>(j)];
        if (inv_n <= 0.0 || bwen_varpro::has_comp_clash(supp, j, comp_id)) continue;
        const double *xj = X_raw + static_cast<uint64_t>(j) * n;
        double d = 0.0;
        for (uint64_t i = 0ULL; i < n; ++i) {
          if (valid[static_cast<size_t>(i)]) d += xj[i] * pz[static_cast<size_t>(i)];
        }
        d *= inv_n;
        const double sc = cfg.nonneg ? d : std::fabs(d);
        if (sc > best_sc) {
          best_sc = sc;
          best_j = j;
          found = true;
        }
      }
      if (!found || !(best_sc > 0.0)) break;

      supp.push_back(best_j);
      const size_t m_cur = supp.size();
      Xs_sub.resize(m_cur * static_cast<size_t>(n));
      ps.apply(X_raw + static_cast<uint64_t>(best_j) * n,
               Xs_sub.data() + (m_cur - 1U) * static_cast<size_t>(n));
      detail::solve_small_weighted_sub(Xs_sub.data(), n, m_cur, y_s.data(), sqrt_w.data(),
                                       valid, cfg.rho, cfg.nonneg, u_hat, r_raw);
    }

    // Step-0 gates: relative residual energy floor + tail/curvature gate + optional Keep1px gate
    double tail_frac = 0.0;
    detail::D2Stats d2s;
    const bool gate_pass = detail::eval_tail_gate(r_raw.data(), valid, n, y_scale, tail_frac, d2s);

    if (step == 0) {
      double r_norm2 = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (valid[static_cast<size_t>(i)]) {
          r_norm2 += r_raw[static_cast<size_t>(i)] * r_raw[static_cast<size_t>(i)];
        }
      }
      res.pilot_rel_res = std::sqrt(r_norm2) / std::max(1e-12, std::sqrt(y_raw_n2));
      res.tail_frac_3sig = tail_frac;
      res.d2_kurtosis = d2s.kurtosis_excess;
      res.d2_max_u = d2s.max_u;

      if (cfg.min_rel_res_floor > 0.0 && !(res.pilot_rel_res > cfg.min_rel_res_floor)) {
        res.activated = false;
        res.skipped_low_rel_res = true;
        res.n_downweighted = 0ULL;
        res.min_weight = 1.0;
        return res;
      }

      if (!gate_pass) {
        res.activated = false;
        res.n_downweighted = 0ULL;
        res.min_weight = 1.0;
        return res;
      }

      if (cfg.keep_1px_mask) {
        PilotSpikeMaskConfig scfg;
        scfg.min_rel_res_floor = cfg.min_rel_res_floor;
        scfg.max_width = 1;
        const auto sp1 = mask_pilot_residual_spikes(r_raw.data(), y_raw, n, sigma_in, scfg);
        res.n_1px_spikes = sp1.n_flagged;
        if (sp1.n_flagged > 0ULL) {
          std::vector<uint8_t> valid_post = valid;
          for (uint64_t i = 0ULL; i < n; ++i) {
            if (sp1.spike_mask[static_cast<size_t>(i)]) valid_post[static_cast<size_t>(i)] = 0U;
          }
          double tf_post = 0.0;
          detail::D2Stats d2_post;
          if (!detail::eval_tail_gate(r_raw.data(), valid_post, n, y_scale, tf_post, d2_post)) {
            res.activated = false;
            res.skipped_keep_1px = true;
            res.n_downweighted = 0ULL;
            res.min_weight = 1.0;
            return res;
          }
        }
      }
      res.activated = true;
    }

    // Robust MAD standardization strictly on valid channels
    std::vector<double> r_valid;
    r_valid.reserve(static_cast<size_t>(n_valid));
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (valid[static_cast<size_t>(i)]) r_valid.push_back(r_raw[static_cast<size_t>(i)]);
    }
    const double med_r = detail::vec_median(r_valid);
    std::vector<double> abs_dev_valid;
    abs_dev_valid.reserve(r_valid.size());
    for (double rv : r_valid) abs_dev_valid.push_back(std::fabs(rv - med_r));
    const double sigma_hat = std::max(1e-12 * y_scale, 1.4826 * detail::vec_median(abs_dev_valid));

    std::vector<double> u_r(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (valid[static_cast<size_t>(i)]) {
        u_r[static_cast<size_t>(i)] = std::fabs(r_raw[static_cast<size_t>(i)] - med_r) / sigma_hat;
      }
    }

    // Student-t_nu residual weights combined with +-1 dilated 2nd-diff innovation weights
    const double num_t = nu + dc * dc;
    const double d2_core = 1.8;
    const double num_d2 = nu + d2_core * d2_core;

    std::vector<double> w_d2(static_cast<size_t>(n), 1.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (!valid[static_cast<size_t>(i)]) continue;
      const double ud = d2s.u_d2[static_cast<size_t>(i)];
      if (ud > d2_core) {
        w_d2[static_cast<size_t>(i)] = std::max(w_min, std::min(1.0, num_d2 / (nu + ud * ud)));
      }
    }
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (!valid[static_cast<size_t>(i)]) {
        w[static_cast<size_t>(i)] = 0.0;
        sqrt_w[static_cast<size_t>(i)] = 0.0;
        continue;
      }
      const double ur = u_r[static_cast<size_t>(i)];
      const double wt = (ur <= dc) ? 1.0 : std::max(w_min, std::min(1.0, num_t / (nu + ur * ur)));
      double wd = w_d2[static_cast<size_t>(i)];
      if (ur > 1.2) {
        if (i > 0ULL && valid[static_cast<size_t>(i - 1ULL)]) {
          wd = std::min(wd, w_d2[static_cast<size_t>(i - 1ULL)]);
        }
        if (i + 1ULL < n && valid[static_cast<size_t>(i + 1ULL)]) {
          wd = std::min(wd, w_d2[static_cast<size_t>(i + 1ULL)]);
        }
      } else {
        wd = 1.0;
      }
      const double wc = std::max(w_min, std::min(1.0, std::min(wt, wd)));
      w[static_cast<size_t>(i)] = wc;
      sqrt_w[static_cast<size_t>(i)] = std::sqrt(wc);
    }
  }

  uint64_t n_down = 0ULL;
  double min_w = 1.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!valid[static_cast<size_t>(i)]) continue;
    if (w[static_cast<size_t>(i)] < 0.999) ++n_down;
    if (w[static_cast<size_t>(i)] < min_w) min_w = w[static_cast<size_t>(i)];
  }
  res.n_downweighted = n_down;
  res.min_weight = min_w;
  res.weights = std::move(w);
  return res;
}

// ============================================================================
// 3. Self-Contained AR(q) Levinson-Durbin & Exact O(n * q^2) Banded
//    Additive-Covariance Cholesky Whitening
// ============================================================================

inline ArWhitener build_ar_whitener(int n, const double *r_n, const double *sigma_env,
                                    int order = 8, int r_n_len = -1) {
  ArWhitener out;
  if (n <= 0 || r_n == nullptr || sigma_env == nullptr || r_n_len == 0) return out;
  out.n = n;
  int eff_order = order;
  if (r_n_len > 0) eff_order = std::min(eff_order, r_n_len - 1);
  out.q = std::max(0, std::min(eff_order, n - 1));
  out.a_list.resize(static_cast<size_t>(out.q + 1));
  out.inv_sqrt_v.resize(static_cast<size_t>(out.q + 1));
  out.inv_sigma.resize(static_cast<size_t>(n));
  for (int i = 0; i < n; ++i) {
    const double si = sigma_env[i];
    out.inv_sigma[static_cast<size_t>(i)] =
        (std::isfinite(si) && si > 0.0 && si < kMaskedSigmaThreshold)
            ? (1.0 / std::max(1e-15, si))
            : 0.0;
  }

  double v_prev = std::isfinite(r_n[0]) ? std::max(1e-15, r_n[0]) : 1e-15;
  out.inv_sqrt_v[0] = 1.0 / std::sqrt(v_prev);
  std::vector<double> a_prev;
  for (int k = 1; k <= out.q; ++k) {
    double num = std::isfinite(r_n[k]) ? r_n[k] : 0.0;
    for (int j = 1; j < k; ++j) {
      const double rkj = std::isfinite(r_n[k - j]) ? r_n[k - j] : 0.0;
      num += a_prev[static_cast<size_t>(j - 1)] * rkj;
    }
    double kap = -num / std::max(1e-15, v_prev);
    kap = std::isfinite(kap) ? std::max(-0.999999, std::min(0.999999, kap)) : 0.0;
    std::vector<double> a_cur(static_cast<size_t>(k));
    for (int j = 0; j < k - 1; ++j) {
      a_cur[static_cast<size_t>(j)] =
          a_prev[static_cast<size_t>(j)] + kap * a_prev[static_cast<size_t>(k - 2 - j)];
    }
    a_cur[static_cast<size_t>(k - 1)] = kap;
    v_prev = std::max(1e-15, v_prev * (1.0 - kap * kap));
    out.a_list[static_cast<size_t>(k)] = a_cur;
    out.inv_sqrt_v[static_cast<size_t>(k)] = 1.0 / std::sqrt(v_prev);
    a_prev = std::move(a_cur);
  }
  return out;
}

inline void apply_ar_whitener_colmajor(const ArWhitener &ar, const double *X,
                                       int p, double *out) {
  const int n = ar.n;
  const int q = ar.q;
  if (n <= 0 || q < 0 || p <= 0 || X == nullptr || out == nullptr ||
      ar.inv_sigma.size() < static_cast<size_t>(n) ||
      ar.a_list.size() <= static_cast<size_t>(q) ||
      ar.inv_sqrt_v.size() <= static_cast<size_t>(q)) {
    return;
  }
  const double *inv_s = ar.inv_sigma.data();
  const double sc_q = ar.inv_sqrt_v[static_cast<size_t>(q)];
  const auto &aq = ar.a_list[static_cast<size_t>(q)];
  std::vector<double> z(static_cast<size_t>(n));

  for (int col = 0; col < p; ++col) {
    const double *xj = X + static_cast<size_t>(col) * static_cast<size_t>(n);
    double *oj = out + static_cast<size_t>(col) * static_cast<size_t>(n);
    for (int i = 0; i < n; ++i) {
      z[static_cast<size_t>(i)] = (inv_s[i] > 0.0 && std::isfinite(xj[i])) ? (xj[i] * inv_s[i]) : 0.0;
    }
    for (int i = 0; i < q; ++i) {
      double acc = z[static_cast<size_t>(i)];
      const auto &ai = ar.a_list[static_cast<size_t>(i)];
      for (int j = 1; j <= i; ++j) {
        acc += ai[static_cast<size_t>(j - 1)] * z[static_cast<size_t>(i - j)];
      }
      oj[i] = acc * ar.inv_sqrt_v[static_cast<size_t>(i)];
    }
    for (int i = q; i < n; ++i) oj[i] = z[static_cast<size_t>(i)];
    for (int j = 1; j <= q; ++j) {
      const double aj = aq[static_cast<size_t>(j - 1)];
      const double *zshift = z.data() + (q - j);
      double *odst = oj + q;
      const int lim = n - q;
      for (int i = 0; i < lim; ++i) odst[i] += aj * zshift[i];
    }
    for (int i = q; i < n; ++i) oj[i] *= sc_q;
  }
}

struct BandedLowerTri {
  int n = 0;
  int q = 0;
  // Row-major lower band: L(i, i - d) stored at data[i * (q + 1) + d] for 0 <= d <= min(i, q)
  std::vector<double> data;

  inline double at(int i, int d) const {
    return data[static_cast<size_t>(i) * static_cast<size_t>(q + 1) + static_cast<size_t>(d)];
  }
  inline double &at(int i, int d) {
    return data[static_cast<size_t>(i) * static_cast<size_t>(q + 1) + static_cast<size_t>(d)];
  }
};

inline BandedLowerTri build_ar_additive_lh(const ArWhitener &ar,
                                           const std::vector<double> &tau2) {
  const int n = ar.n;
  const int q = ar.q;
  BandedLowerTri L;
  if (n <= 0 || q < 0 || ar.inv_sigma.size() < static_cast<size_t>(n) ||
      ar.a_list.size() <= static_cast<size_t>(q) ||
      ar.inv_sqrt_v.size() <= static_cast<size_t>(q) ||
      tau2.size() < static_cast<size_t>(n)) {
    return L;
  }
  L.n = n;
  L.q = q;
  L.data.assign(static_cast<size_t>(n) * static_cast<size_t>(q + 1), 0.0);

  auto w_entry = [&](int row, int col) -> double {
    const int lag = row - col;
    if (lag < 0 || lag > q || col < 0 || row >= n) return 0.0;
    const int ord = (row < q) ? row : q;
    if (lag > ord) return 0.0;
    const double sc = ar.inv_sqrt_v[static_cast<size_t>(ord)] * ar.inv_sigma[static_cast<size_t>(col)];
    if (lag == 0) return sc;
    return sc * ar.a_list[static_cast<size_t>(ord)][static_cast<size_t>(lag - 1)];
  };

  for (int i = 0; i < n; ++i) {
    const int max_d = std::min(i, q);
    for (int d = 0; d <= max_d; ++d) {
      const int j = i - d;
      const int k_lo = std::max(0, i - q);
      double acc = (d == 0) ? 1.0 : 0.0;
      for (int k = k_lo; k <= j; ++k) {
        const double tk = tau2[static_cast<size_t>(k)];
        if (std::isfinite(tk) && tk > 0.0) acc += w_entry(i, k) * tk * w_entry(j, k);
      }
      L.at(i, d) = acc;
    }
  }

  for (int i = 0; i < n; ++i) {
    const int j_lo = std::max(0, i - q);
    for (int j = j_lo; j <= i; ++j) {
      const int d_ij = i - j;
      double s = L.at(i, d_ij);
      const int k_lo = std::max(0, i - q);
      for (int k = k_lo; k < j; ++k) {
        s -= L.at(i, i - k) * L.at(j, j - k);
      }
      if (i == j) {
        L.at(i, 0) = std::sqrt(std::max(1e-15, s));
      } else {
        L.at(i, d_ij) = s / L.at(j, 0);
      }
    }
  }
  return L;
}

inline void solve_banded_lower_colmajor(const BandedLowerTri &L, int cols, double *data) {
  const int n = L.n;
  const int q = L.q;
  if (n <= 0 || q < 0 || cols <= 0 || data == nullptr ||
      L.data.size() < static_cast<size_t>(n) * static_cast<size_t>(q + 1)) {
    return;
  }
  for (int c = 0; c < cols; ++c) {
    double *v = data + static_cast<size_t>(c) * static_cast<size_t>(n);
    for (int i = 0; i < n; ++i) {
      double s = v[i];
      const int max_d = std::min(i, q);
      const double *row = L.data.data() + static_cast<size_t>(i) * static_cast<size_t>(q + 1);
      for (int d = 1; d <= max_d; ++d) {
        s -= row[d] * v[i - d];
      }
      v[i] = s / row[0];
    }
  }
}

// Positive diagonal WLS + IRLS row scaling preserving X >= 0 for Root OBBT
inline void apply_diagonal_irls_scaling(const double *X_raw, const double *y_raw,
                                        uint64_t n, uint64_t p,
                                        const double *sigma_in,
                                        const std::vector<double> &weights,
                                        std::vector<double> &X_out,
                                        std::vector<double> &y_out) {
  X_out.assign(static_cast<size_t>(n * p), 0.0);
  y_out.assign(static_cast<size_t>(n), 0.0);
  if (n == 0ULL || p == 0ULL || X_raw == nullptr || y_raw == nullptr) return;

  std::vector<double> valid_sig;
  if (sigma_in != nullptr) {
    valid_sig.reserve(static_cast<size_t>(n));
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (!is_masked_channel(sigma_in, i)) valid_sig.push_back(sigma_in[i]);
    }
  }
  const double med_s = valid_sig.empty() ? 1.0 : std::max(1e-15, detail::vec_median(valid_sig));

  std::vector<double> row_sc(static_cast<size_t>(n), 0.0);
  uint64_t n_valid = 0ULL;
  double sc2_sum = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (is_masked_channel(sigma_in, i)) continue;
    const double wi_raw = (i < weights.size()) ? weights[static_cast<size_t>(i)] : 1.0;
    const double wi = std::isfinite(wi_raw) ? std::max(0.0, std::min(1.0, wi_raw)) : 0.0;
    const double s_rel = (sigma_in != nullptr) ? std::max(1e-6, sigma_in[i] / med_s) : 1.0;
    const double sc = std::sqrt(wi) / s_rel;
    row_sc[static_cast<size_t>(i)] = sc;
    ++n_valid;
    sc2_sum += sc * sc;
  }
  if (n_valid > 0ULL && sc2_sum > 1e-30) {
    const double rms_norm = std::sqrt(static_cast<double>(n_valid) / sc2_sum);
    for (uint64_t i = 0ULL; i < n; ++i) row_sc[static_cast<size_t>(i)] *= rms_norm;
  }

  for (uint64_t i = 0ULL; i < n; ++i) {
    y_out[static_cast<size_t>(i)] = (row_sc[static_cast<size_t>(i)] > 0.0)
                                        ? (y_raw[i] * row_sc[static_cast<size_t>(i)])
                                        : 0.0;
  }
  for (uint64_t j = 0ULL; j < p; ++j) {
    const double *src = X_raw + j * n;
    double *dst = X_out.data() + j * n;
    for (uint64_t i = 0ULL; i < n; ++i) {
      dst[i] = (row_sc[static_cast<size_t>(i)] > 0.0) ? (src[i] * row_sc[static_cast<size_t>(i)]) : 0.0;
    }
  }
}

// Exact Additive-Covariance AR(q) whitening on (X_raw, y_raw) with smooth sigma_smooth
inline void apply_ar_additive_irls(const double *X_raw, const double *y_raw,
                                   uint64_t n, uint64_t p,
                                   const std::vector<double> &sigma_smooth,
                                   const std::vector<double> &r_n,
                                   const std::vector<double> &weights,
                                   double ar_tau_mult, int ar_order,
                                   std::vector<double> &X_out,
                                   std::vector<double> &y_out) {
  X_out.clear();
  y_out.clear();
  if (n == 0ULL || p == 0ULL || X_raw == nullptr || y_raw == nullptr ||
      sigma_smooth.size() < static_cast<size_t>(n) ||
      weights.size() < static_cast<size_t>(n) || r_n.empty() ||
      n > static_cast<uint64_t>(std::numeric_limits<int>::max()) ||
      p > static_cast<uint64_t>(std::numeric_limits<int>::max())) {
    return;
  }
  const int ni = static_cast<int>(n);
  const int pi = static_cast<int>(p);
  const int q_eff = std::max(0, std::min<int>(ar_order, static_cast<int>(r_n.size()) - 1));
  const double tau_mult =
      (std::isfinite(ar_tau_mult) && ar_tau_mult >= 0.0) ? ar_tau_mult : 0.0;

  std::vector<double> valid_sig;
  valid_sig.reserve(static_cast<size_t>(n));
  for (uint64_t i = 0ULL; i < n; ++i) {
    const double s = sigma_smooth[static_cast<size_t>(i)];
    if (std::isfinite(s) && s > 0.0 && s < kMaskedSigmaThreshold) valid_sig.push_back(s);
  }
  const double med_s = valid_sig.empty() ? 1.0 : std::max(1e-15, detail::vec_median(valid_sig));

  std::vector<double> s_rel(static_cast<size_t>(n), 1.0);
  std::vector<double> tau2(static_cast<size_t>(n), 0.0);
  std::vector<uint8_t> masked_vec(static_cast<size_t>(n), 0U);
  bool any_masked = false;
  for (uint64_t i = 0ULL; i < n; ++i) {
    const double s = sigma_smooth[static_cast<size_t>(i)];
    const double w_raw = weights[static_cast<size_t>(i)];
    const bool masked = !std::isfinite(s) || !(s > 0.0) || (s >= kMaskedSigmaThreshold) ||
                        !std::isfinite(w_raw) || !(w_raw > 0.0);
    if (masked) {
      // Keep finite s_rel = 1.0 so W_AR stays invertible, and marginalize via tau2 = 1e12.
      s_rel[static_cast<size_t>(i)] = 1.0;
      tau2[static_cast<size_t>(i)] = 1e12;
      masked_vec[static_cast<size_t>(i)] = 1U;
      any_masked = true;
    } else {
      const double sr = std::max(1e-6, s / med_s);
      s_rel[static_cast<size_t>(i)] = sr;
      const double wi = std::max(1e-6, std::min(1.0, w_raw));
      tau2[static_cast<size_t>(i)] = tau_mult * sr * sr * std::max(0.0, (1.0 / wi) - 1.0);
    }
  }

  const ArWhitener ar = build_ar_whitener(ni, r_n.data(), s_rel.data(), q_eff,
                                          static_cast<int>(r_n.size()));
  if (ar.n != ni) return;
  const BandedLowerTri L_H = build_ar_additive_lh(ar, tau2);
  if (L_H.n != ni) return;

  const double *X_src = X_raw;
  const double *y_src = y_raw;
  std::vector<double> X_clean, y_clean;
  if (any_masked) {
    X_clean.assign(X_raw, X_raw + static_cast<size_t>(n * p));
    y_clean.assign(y_raw, y_raw + static_cast<size_t>(n));
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (masked_vec[static_cast<size_t>(i)]) y_clean[static_cast<size_t>(i)] = 0.0;
    }
    for (uint64_t j = 0ULL; j < p; ++j) {
      double *col = X_clean.data() + j * n;
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (masked_vec[static_cast<size_t>(i)]) col[i] = 0.0;
      }
    }
    X_src = X_clean.data();
    y_src = y_clean.data();
  }

  X_out.resize(static_cast<size_t>(n * p));
  y_out.resize(static_cast<size_t>(n));
  apply_ar_whitener_colmajor(ar, X_src, pi, X_out.data());
  apply_ar_whitener_colmajor(ar, y_src, 1, y_out.data());
  solve_banded_lower_colmajor(L_H, pi, X_out.data());
  solve_banded_lower_colmajor(L_H, 1, y_out.data());
  detail::preserve_scale_colmajor(X_src, X_out.data(), y_out.data(), ni, pi);
}

// Add exact propagated diagonal outlier variance sum_c F(i,c)^2 * tau2[c] to banded filter variance v
inline void add_banded_filter_outlier_var(const BandedFilter &F,
                                          const std::vector<double> &tau2,
                                          std::vector<double> &v) {
  const int n = F.n;
  const int m = F.m;
  if (n <= 0 || m < 0) return;
  const size_t w = static_cast<size_t>(2 * m + 1);
  if (F.data.size() < static_cast<size_t>(n) * w ||
      tau2.size() < static_cast<size_t>(n) ||
      v.size() < static_cast<size_t>(n)) {
    return;
  }
  for (int i = 0; i < n; ++i) {
    const int c0 = std::max(0, i - m);
    const int c1 = std::min(n, i + m + 1);
    const double *row = F.data.data() + static_cast<size_t>(i) * w;
    double extra = 0.0;
    for (int c = c0; c < c1; ++c) {
      const double fc = row[c - i + m];
      extra += fc * fc * tau2[static_cast<size_t>(c)];
    }
    v[static_cast<size_t>(i)] += extra;
  }
}

}  // namespace bwen_irls

#endif  // BWEN_IRLS_H
