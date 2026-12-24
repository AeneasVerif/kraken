#ifndef BWEN_VARPRO_PSF_H
#define BWEN_VARPRO_PSF_H

/*
 * bwen_varpro_psf.h - Joint VarPro-PSF & Affine-Dispersion Alignment over
 * (delta_lambda, sigma_PSF s, linear stretch delta_1).
 *
 * Key design properties:
 *   - Zero Lean TCB changes, zero BWN1 wire format changes, 100% L0C1 compatible.
 *   - Strictly preserves X >= 0 for Stage-1 Root OBBT:
 *       * s > 0: convolves library X forward with strictly nonnegative normalized
 *                Gaussian / Pseudo-Voigt kernel K_s >= 0 (K_s X >= 0 identically).
 *       * s < 0: convolves observation y forward with K_{|s|} (zero ill-posed
 *                deconvolution; X untouched).
 *       * (delta, delta_1): applied to y via exact inverse affine warp
 *         (delta_inv = -delta/(1+delta_1), delta1_inv = -delta_1/(1+delta_1))
 *         in default ObsWarp mode (so X is never touched by Catmull-Rom).
 *   - Coarse-to-fine reduced-subspace (<= 32-col) VarPro with screening-blur
 *     coarse basin discovery (handles +-2.5% stretch even on 1-bin sharp lines).
 *   - Exact noise-power-normalized objective + same-data K_{|s|} y matched-filter
 *     dominance check for s < 0 + exact same-support hierarchical multi-DOF
 *     (d in {0,1,2,3}) BIC gate using Satterthwaite n_eff for white-noise safety.
 *   - Pure C++17, thread-safe (zero mutable globals).
 */

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <utility>
#include <vector>

namespace bwen_varpro_psf {

enum class InterpMode : uint32_t {
  CATMULL_ROM_CLAMP = 0U,     // C^1 cubic Catmull-Rom, clamped boundaries (safe for +-2.5% stretch)
  LINEAR_CLAMP = 1U,          // Strictly nonnegative linear interp, clamped boundaries (X >= 0)
  CATMULL_ROM_LINEXTRAP = 2U  // C^1 cubic Catmull-Rom, linear edge extrap (1D shift parity at delta1=0)
};

struct BandedWhitener {
  uint64_t n_in = 0ULL;
  uint64_t n_out = 0ULL;
  std::vector<uint32_t> row_lo;
  std::vector<uint32_t> row_len;
  std::vector<uint64_t> row_off;
  std::vector<double> vals;

  bool empty() const { return n_in == 0ULL || n_out == 0ULL || vals.empty(); }

  bool is_valid() const {
    if (n_in == 0ULL || n_out == 0ULL) return false;
    const size_t no = static_cast<size_t>(n_out);
    if (row_lo.size() != no || row_len.size() != no || row_off.size() != no) return false;
    const uint64_t nvals = static_cast<uint64_t>(vals.size());
    for (size_t i = 0U; i < no; ++i) {
      const uint64_t lo = static_cast<uint64_t>(row_lo[i]);
      const uint64_t len = static_cast<uint64_t>(row_len[i]);
      const uint64_t off = row_off[i];
      if (lo > n_in || len > n_in - lo || off > nvals || len > nvals - off) return false;
    }
    return true;
  }

  void apply_colmajor(const double *A, uint64_t cols, double *out) const {
    if (A == nullptr || out == nullptr || cols == 0ULL || !is_valid()) return;
    const bool aliased =
        (A == out) || (std::less<const double *>{}(out, A + cols * n_in) &&
                       std::less<const double *>{}(A, out + cols * n_out));
    std::vector<double> tmp;
    double *dst_base = out;
    if (aliased) {
      tmp.resize(static_cast<size_t>(cols * n_out), 0.0);
      dst_base = tmp.data();
    }
    for (uint64_t j = 0ULL; j < cols; ++j) {
      const double *src = A + j * n_in;
      double *dst = dst_base + j * n_out;
      for (uint64_t i = 0ULL; i < n_out; ++i) {
        const uint32_t lo = row_lo[static_cast<size_t>(i)];
        const uint32_t len = row_len[static_cast<size_t>(i)];
        const double *w = vals.data() + row_off[static_cast<size_t>(i)];
        const double *s = src + lo;
        double acc = 0.0;
        for (uint32_t k = 0U; k < len; ++k) acc += w[k] * s[k];
        dst[i] = acc;
      }
    }
    if (aliased) {
      std::memcpy(out, tmp.data(), static_cast<size_t>(cols * n_out * sizeof(double)));
    }
  }
};

struct VarProPsfConfig {
  bool enable_shift = true;
  bool enable_psf = true;
  bool enable_stretch = true;
  bool apply_warp_to_obs = true;  // ObsWarp default: preserves X >= 0 strictly for Root OBBT
  InterpMode interp_mode = InterpMode::CATMULL_ROM_CLAMP;

  double delta_max = 2.0;         // max rigid shift in bins
  double psf_max = 7.0;           // max |s| PSF sigma in bins (s>0 blurs X, s<0 blurs y)
  double stretch_max = 0.025;     // max |delta_1| dimensionless stretch (+-2.5%)
  double voigt_eta = 0.0;         // 0.0 = pure Gaussian, (0,1] = Pseudo-Voigt Lorentzian mix

  double rho = 1e-4;
  double bic_kappa = 2.2;
  double delta_deadzone = 0.03;
  double psf_deadzone = 0.30;
  double stretch_deadzone = 0.0005;
  double n_eff = 0.0;             // <= 0 -> defaults to n_w

  uint64_t k_target = 5ULL;
  uint64_t max_subspace = 32ULL;  // <= 32-col reduced subspace

  // Optional impulse response of any pre-applied low-pass filter so s < 0
  // noise-power ratio alpha_eff(|s|) & Satterthwaite n_eff(s) are exact.
  std::vector<double> noise_filter_ir;
};

struct VarProPsfResult {
  double delta_hat = 0.0;         // accepted rigid shift (bins)
  double psf_hat = 0.0;           // accepted PSF sigma (bins; >0 blurs X, <0 blurs y)
  double stretch_hat = 0.0;       // accepted linear stretch delta_1
  double delta_raw_best = 0.0;
  double psf_raw_best = 0.0;
  double stretch_raw_best = 0.0;

  double phi_0_star = 0.0;
  double phi_best = 0.0;
  double bic_gain = 0.0;
  double out_neff = 0.0;
  uint32_t active_dofs = 0U;
  uint32_t subspace_size = 0U;
  bool accepted = false;
  bool x_modified = false;        // true iff accepted && (psf_hat > 0 || !apply_warp_to_obs)
  bool x_nonneg_preserved = true;
};

// ============================================================================
// 1. Low-Level Kernels: Dot, Interpolation, Affine Warp, and Nonnegative PSF
// ============================================================================

inline double bartlett_residual_neff(const double *r, uint64_t n, uint64_t max_lag = 32ULL) {
  if (r == nullptr || n < 8ULL) return static_cast<double>(n);
  double mean = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!std::isfinite(r[i])) return static_cast<double>(n);
    mean += r[i];
  }
  mean /= static_cast<double>(n);
  double c0 = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    const double d = r[i] - mean;
    c0 += d * d;
  }
  if (!(c0 > 1e-24)) return static_cast<double>(n);
  const uint64_t l_cap = std::min<uint64_t>(max_lag, n / 2ULL);
  double tau = 1.0;
  for (uint64_t lag = 1ULL; lag <= l_cap; ++lag) {
    double cl = 0.0;
    for (uint64_t i = 0ULL; i + lag < n; ++i) {
      cl += (r[i] - mean) * (r[i + lag] - mean);
    }
    if (!(cl > 0.0)) break;
    tau += 2.0 * (1.0 - static_cast<double>(lag) / static_cast<double>(n)) * (cl / c0);
  }
  return std::max(4.0, std::min(static_cast<double>(n), static_cast<double>(n) / tau));
}

inline double dot_n(const double *a, const double *b, uint64_t n) {
  double s = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) s += a[i] * b[i];
  return s;
}

inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
  return (v < lo) ? lo : ((v > hi) ? hi : v);
}

inline double eval_edge_linextrap(const double *c, int64_t ni, int64_t idx) {
  if (idx >= 0 && idx < ni) return c[idx];
  return (idx < 0) ? (c[0] + static_cast<double>(idx) * (c[1] - c[0]))
                   : (c[ni - 1] + static_cast<double>(idx - ni + 1) * (c[ni - 1] - c[ni - 2]));
}

inline void catmull_weights(double f, double h[4]) {
  const double f2 = f * f;
  const double f3 = f2 * f;
  h[0] = 0.5 * (-f + 2.0 * f2 - f3);
  h[1] = 0.5 * (2.0 - 5.0 * f2 + 3.0 * f3);
  h[2] = 0.5 * (f + 4.0 * f2 - 3.0 * f3);
  h[3] = 0.5 * (-f2 + f3);
}

// Build strictly nonnegative normalized Gaussian / Pseudo-Voigt PSF kernel K_sigma.
// Returns half-width R; kernel has length 2*R + 1, k[t] >= 0, sum(k) == 1.0.
inline int build_psf_kernel(double sigma, double voigt_eta, std::vector<double> &kernel) {
  const double s = std::fabs(sigma);
  if (!(s > 1e-12) || !std::isfinite(s)) {
    kernel.assign(1U, 1.0);
    return 0;
  }
  const double r_d = (s >= 10.0) ? 32.0 : std::min(32.0, std::max(1.0, std::ceil(3.5 * s)));
  const int R = static_cast<int>(r_d);
  const int len = 2 * R + 1;
  kernel.assign(static_cast<size_t>(len), 0.0);
  const double eta = std::max(0.0, std::min(1.0, std::isfinite(voigt_eta) ? voigt_eta : 0.0));

  std::vector<double> kg(static_cast<size_t>(len), 0.0);
  double zg = 0.0;
  const double inv_2s2 = 0.5 / (s * s);
  for (int t = -R; t <= R; ++t) {
    const double v = std::exp(-static_cast<double>(t * t) * inv_2s2);
    kg[static_cast<size_t>(t + R)] = v;
    zg += v;
  }
  if (!(zg > 0.0)) {
    kernel.assign(1U, 1.0);
    return 0;
  }
  if (eta <= 1e-15) {
    const double inv_z = 1.0 / zg;
    for (int i = 0; i < len; ++i) {
      kernel[static_cast<size_t>(i)] = kg[static_cast<size_t>(i)] * inv_z;
    }
    return R;
  }

  // Pseudo-Voigt: matched FWHM Lorentzian gamma_L = sigma * sqrt(2 ln 2)
  const double gamma_l = s * 1.17741002251547469101;
  const double inv_gl2 = 1.0 / std::max(1e-30, gamma_l * gamma_l);
  std::vector<double> kl(static_cast<size_t>(len), 0.0);
  double zl = 0.0;
  for (int t = -R; t <= R; ++t) {
    const double v = 1.0 / (1.0 + static_cast<double>(t * t) * inv_gl2);
    kl[static_cast<size_t>(t + R)] = v;
    zl += v;
  }
  double ztot = 0.0;
  for (int i = 0; i < len; ++i) {
    const double v = (1.0 - eta) * (kg[static_cast<size_t>(i)] / zg) +
                     eta * (kl[static_cast<size_t>(i)] / std::max(1e-30, zl));
    kernel[static_cast<size_t>(i)] = std::max(0.0, v);
    ztot += kernel[static_cast<size_t>(i)];
  }
  const double inv_tot = 1.0 / std::max(1e-30, ztot);
  for (int i = 0; i < len; ++i) kernel[static_cast<size_t>(i)] *= inv_tot;
  return R;
}

// Convolve column-major A (n x cols) with strictly nonnegative PSF kernel K_sigma.
// Clamped edge padding guarantees: (1) A >= 0 => out >= 0, (2) K_sigma * 1 == 1,
// (3) sigma == 0 => exact identity copy.
inline void convolve_psf_colmajor(const double *A, uint64_t n, uint64_t cols,
                                  double sigma, double voigt_eta, double *out) {
  if (n == 0ULL || cols == 0ULL || A == nullptr || out == nullptr) return;
  const double s = std::fabs(sigma);
  if (!(s > 1e-12) || !std::isfinite(s) || n < 2ULL) {
    if (out != A) std::memcpy(out, A, static_cast<size_t>(n * cols * sizeof(double)));
    return;
  }
  std::vector<double> ker;
  const int R = build_psf_kernel(s, voigt_eta, ker);
  if (R == 0) {
    if (out != A) std::memcpy(out, A, static_cast<size_t>(n * cols * sizeof(double)));
    return;
  }
  const int64_t ni = static_cast<int64_t>(n);
  const int64_t ri = static_cast<int64_t>(R);
  const int64_t safe_lo = std::min<int64_t>(ri, ni);
  const int64_t safe_hi = std::max<int64_t>(safe_lo, ni - ri);
  std::vector<double> tmp;
  if (A == out) tmp.resize(static_cast<size_t>(n));

  for (uint64_t j = 0ULL; j < cols; ++j) {
    const double *src = A + j * n;
    double *dst = (A == out) ? tmp.data() : (out + j * n);
    for (int64_t i = 0; i < safe_lo; ++i) {
      double acc = 0.0;
      for (int64_t t = -ri; t <= ri; ++t) {
        acc += ker[static_cast<size_t>(t + ri)] * src[clamp_i64(i + t, 0, ni - 1)];
      }
      dst[i] = acc;
    }
    for (int64_t i = safe_lo; i < safe_hi; ++i) {
      double acc = 0.0;
      const double *sbase = src + (i - ri);
      const int klen = 2 * R + 1;
      for (int u = 0; u < klen; ++u) acc += ker[static_cast<size_t>(u)] * sbase[u];
      dst[i] = acc;
    }
    for (int64_t i = safe_hi; i < ni; ++i) {
      double acc = 0.0;
      for (int64_t t = -ri; t <= ri; ++t) {
        acc += ker[static_cast<size_t>(t + ri)] * src[clamp_i64(i + t, 0, ni - 1)];
      }
      dst[i] = acc;
    }
    if (A == out) std::memcpy(out + j * n, tmp.data(), static_cast<size_t>(n * sizeof(double)));
  }
}

// Compute exact filter noise-power attenuation alpha_eff = ||k * f0||_2^2 / ||f0||_2^2
// and Satterthwaite DOF ratio rho_eff = neff(k * f0) / neff(f0) in (0, 1].
inline void compute_psf_noise_stats(double sigma, double voigt_eta,
                                    const std::vector<double> &f0_ir,
                                    double &alpha_out, double &neff_ratio_out) {
  alpha_out = 1.0;
  neff_ratio_out = 1.0;
  if (!(std::fabs(sigma) > 1e-12)) return;

  std::vector<double> ker;
  build_psf_kernel(sigma, voigt_eta, ker);
  auto neff_factor = [](const std::vector<double> &h) -> std::pair<double, double> {
    const size_t L = h.size();
    double r0 = 0.0;
    for (size_t i = 0U; i < L; ++i) r0 += h[i] * h[i];
    double sum_r2 = r0 * r0;
    for (size_t lag = 1U; lag < L; ++lag) {
      double rl = 0.0;
      for (size_t i = 0U; i + lag < L; ++i) rl += h[i] * h[i + lag];
      sum_r2 += 2.0 * rl * rl;
    }
    return {r0, (r0 * r0) / std::max(1e-30, sum_r2)};
  };

  if (f0_ir.empty()) {
    const auto st = neff_factor(ker);
    alpha_out = std::max(1e-6, st.first);
    neff_ratio_out = std::max(1e-3, std::min(1.0, st.second));
    return;
  }
  const size_t nk = ker.size();
  const size_t nf = f0_ir.size();
  std::vector<double> conv(nk + nf - 1U, 0.0);
  for (size_t i = 0U; i < nk; ++i) {
    for (size_t j = 0U; j < nf; ++j) conv[i + j] += ker[i] * f0_ir[j];
  }
  const auto st_f0 = neff_factor(f0_ir);
  const auto st_c = neff_factor(conv);
  alpha_out = std::max(1e-6, st_c.first / std::max(1e-30, st_f0.first));
  neff_ratio_out = std::max(1e-3, std::min(1.0, st_c.second / std::max(1e-30, st_f0.second)));
}

// Affine dispersion warp: evaluates A(u(i)) where u(i) = i + delta + delta_1 * (i - c),
// c = 0.5 * (n - 1). Exact identity copy at (0, 0).
inline void warp_affine_colmajor(const double *A, uint64_t n, uint64_t cols,
                                 double delta, double delta1, InterpMode mode,
                                 double *out) {
  if (n == 0ULL || cols == 0ULL || A == nullptr || out == nullptr) return;
  if (!std::isfinite(delta) || !std::isfinite(delta1) ||
      (std::fabs(delta) < 1e-15 && std::fabs(delta1) < 1e-15) || n < 2ULL) {
    if (out != A) std::memcpy(out, A, static_cast<size_t>(n * cols * sizeof(double)));
    return;
  }
  const int64_t ni = static_cast<int64_t>(n);
  const double center = 0.5 * static_cast<double>(n - 1ULL);
  const double bound = 2.0 * static_cast<double>(ni);

  // Fast path: pure rigid shift (delta1 == 0) shares stencil weights across all rows!
  if (std::fabs(delta1) < 1e-15) {
    const double d_cl = std::max(-bound, std::min(bound, delta));
    const int64_t k = static_cast<int64_t>(std::floor(d_cl));
    const double f = d_cl - static_cast<double>(k);
    std::vector<double> tmp;
    if (A == out) tmp.resize(static_cast<size_t>(n));
    if (mode == InterpMode::LINEAR_CLAMP) {
      const double w0 = 1.0 - f;
      const double w1 = f;
      for (uint64_t j = 0ULL; j < cols; ++j) {
        const double *src = A + j * n;
        double *dst = (A == out) ? tmp.data() : (out + j * n);
        for (int64_t i = 0; i < ni; ++i) {
          dst[i] = w0 * src[clamp_i64(i + k, 0, ni - 1)] +
                   w1 * src[clamp_i64(i + k + 1, 0, ni - 1)];
        }
        if (A == out) std::memcpy(out + j * n, tmp.data(), static_cast<size_t>(n * sizeof(double)));
      }
    } else {
      double h[4];
      catmull_weights(f, h);
      const bool lin_ext = (mode == InterpMode::CATMULL_ROM_LINEXTRAP);
      const int64_t safe_lo = std::max<int64_t>(0, 1 - k);
      const int64_t safe_hi = std::min<int64_t>(ni, ni - 2 - k);
      for (uint64_t j = 0ULL; j < cols; ++j) {
        const double *src = A + j * n;
        double *dst = (A == out) ? tmp.data() : (out + j * n);
        for (int64_t i = 0; i < safe_lo && i < ni; ++i) {
          if (lin_ext) {
            dst[i] = h[0] * eval_edge_linextrap(src, ni, i + k - 1) +
                     h[1] * eval_edge_linextrap(src, ni, i + k) +
                     h[2] * eval_edge_linextrap(src, ni, i + k + 1) +
                     h[3] * eval_edge_linextrap(src, ni, i + k + 2);
          } else {
            dst[i] = h[0] * src[clamp_i64(i + k - 1, 0, ni - 1)] +
                     h[1] * src[clamp_i64(i + k, 0, ni - 1)] +
                     h[2] * src[clamp_i64(i + k + 1, 0, ni - 1)] +
                     h[3] * src[clamp_i64(i + k + 2, 0, ni - 1)];
          }
        }
        for (int64_t i = safe_lo; i < safe_hi; ++i) {
          const int64_t b = i + k;
          dst[i] = h[0] * src[b - 1] + h[1] * src[b] + h[2] * src[b + 1] + h[3] * src[b + 2];
        }
        for (int64_t i = std::max<int64_t>(safe_lo, safe_hi); i < ni; ++i) {
          if (lin_ext) {
            dst[i] = h[0] * eval_edge_linextrap(src, ni, i + k - 1) +
                     h[1] * eval_edge_linextrap(src, ni, i + k) +
                     h[2] * eval_edge_linextrap(src, ni, i + k + 1) +
                     h[3] * eval_edge_linextrap(src, ni, i + k + 2);
          } else {
            dst[i] = h[0] * src[clamp_i64(i + k - 1, 0, ni - 1)] +
                     h[1] * src[clamp_i64(i + k, 0, ni - 1)] +
                     h[2] * src[clamp_i64(i + k + 1, 0, ni - 1)] +
                     h[3] * src[clamp_i64(i + k + 2, 0, ni - 1)];
          }
        }
        if (A == out) std::memcpy(out + j * n, tmp.data(), static_cast<size_t>(n * sizeof(double)));
      }
    }
    return;
  }

  // General affine warp (delta1 != 0): precompute per-row indices & weights once across all cols!
  std::vector<int64_t> ks(static_cast<size_t>(n));
  std::vector<double> wbuf(static_cast<size_t>(n * 4ULL));
  for (int64_t i = 0; i < ni; ++i) {
    const double u_raw =
        static_cast<double>(i) + delta + delta1 * (static_cast<double>(i) - center);
    const double u = std::isfinite(u_raw) ? std::max(-bound, std::min(bound, u_raw))
                                          : static_cast<double>(i);
    const int64_t k = static_cast<int64_t>(std::floor(u));
    const double f = u - static_cast<double>(k);
    ks[static_cast<size_t>(i)] = k;
    double *hw = wbuf.data() + static_cast<size_t>(i) * 4U;
    if (mode == InterpMode::LINEAR_CLAMP) {
      hw[0] = 0.0; hw[1] = 1.0 - f; hw[2] = f; hw[3] = 0.0;
    } else {
      catmull_weights(f, hw);
    }
  }

  std::vector<double> tmp;
  if (A == out) tmp.resize(static_cast<size_t>(n));
  const bool lin_ext = (mode == InterpMode::CATMULL_ROM_LINEXTRAP);
  for (uint64_t j = 0ULL; j < cols; ++j) {
    const double *src = A + j * n;
    double *dst = (A == out) ? tmp.data() : (out + j * n);
    if (mode == InterpMode::LINEAR_CLAMP) {
      for (int64_t i = 0; i < ni; ++i) {
        const int64_t k = ks[static_cast<size_t>(i)];
        const double *hw = wbuf.data() + static_cast<size_t>(i) * 4U;
        dst[i] = hw[1] * src[clamp_i64(k, 0, ni - 1)] +
                 hw[2] * src[clamp_i64(k + 1, 0, ni - 1)];
      }
    } else {
      for (int64_t i = 0; i < ni; ++i) {
        const int64_t k = ks[static_cast<size_t>(i)];
        const double *hw = wbuf.data() + static_cast<size_t>(i) * 4U;
        if (k >= 1 && k <= ni - 3) {
          dst[i] = hw[0] * src[k - 1] + hw[1] * src[k] + hw[2] * src[k + 1] + hw[3] * src[k + 2];
        } else if (lin_ext) {
          dst[i] = hw[0] * eval_edge_linextrap(src, ni, k - 1) +
                   hw[1] * eval_edge_linextrap(src, ni, k) +
                   hw[2] * eval_edge_linextrap(src, ni, k + 1) +
                   hw[3] * eval_edge_linextrap(src, ni, k + 2);
        } else {
          dst[i] = hw[0] * src[clamp_i64(k - 1, 0, ni - 1)] +
                   hw[1] * src[clamp_i64(k, 0, ni - 1)] +
                   hw[2] * src[clamp_i64(k + 1, 0, ni - 1)] +
                   hw[3] * src[clamp_i64(k + 2, 0, ni - 1)];
        }
      }
    }
    if (A == out) std::memcpy(out + j * n, tmp.data(), static_cast<size_t>(n * sizeof(double)));
  }
}

inline void inverse_affine_params(double delta, double delta1,
                                  double &delta_inv, double &delta1_inv) {
  const double denom = 1.0 + delta1;
  if (!std::isfinite(delta) || !std::isfinite(delta1) || !(std::fabs(denom) > 1e-12)) {
    delta_inv = 0.0;
    delta1_inv = 0.0;
    return;
  }
  delta_inv = -delta / denom;
  delta1_inv = -delta1 / denom;
}

// ============================================================================
// 2. Fast Small NNLS & COMP_DISTINCT OMP + 1-Swap Polish (Subspace |S| <= 32)
// ============================================================================

inline double solve_small_nnls(const double *W, uint64_t n, const std::vector<uint32_t> &supp,
                               const double *y, double rho, std::vector<double> &u_out,
                               std::vector<double> *r_out = nullptr) {
  const size_t m = supp.size();
  u_out.assign(m, 0.0);
  if (m == 0U) {
    if (r_out != nullptr) r_out->assign(y, y + n);
    return 0.5 * dot_n(y, y, n);
  }
  std::vector<double> G(m * m, 0.0), b(m, 0.0);
  for (size_t a = 0U; a < m; ++a) {
    const double *wa = W + static_cast<uint64_t>(supp[a]) * n;
    b[a] = dot_n(wa, y, n);
    for (size_t c = a; c < m; ++c) {
      G[a * m + c] = G[c * m + a] = dot_n(wa, W + static_cast<uint64_t>(supp[c]) * n, n);
    }
    G[a * m + a] += std::max(1e-12, rho);
  }
  for (int it = 0; it < 160; ++it) {
    double max_du = 0.0;
    for (size_t a = 0U; a < m; ++a) {
      double rhs = b[a];
      for (size_t c = 0U; c < m; ++c) {
        if (c != a) rhs -= G[a * m + c] * u_out[c];
      }
      const double un = std::max(0.0, rhs / std::max(1e-30, G[a * m + a]));
      max_du = std::max(max_du, std::fabs(un - u_out[a]));
      u_out[a] = un;
    }
    if (max_du <= 1e-13) break;
  }
  if (r_out != nullptr) r_out->resize(static_cast<size_t>(n));
  double r2 = 0.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    double fit = 0.0;
    for (size_t a = 0U; a < m; ++a) {
      fit += W[static_cast<uint64_t>(supp[a]) * n + i] * u_out[a];
    }
    const double ri = y[i] - fit;
    if (r_out != nullptr) (*r_out)[static_cast<size_t>(i)] = ri;
    r2 += ri * ri;
  }
  return 0.5 * r2 + 0.5 * std::max(0.0, rho) * dot_n(u_out.data(), u_out.data(), m);
}

inline bool has_comp_clash(const std::vector<uint32_t> &sp, uint32_t j, const uint32_t *cs) {
  const uint32_t cj = (cs != nullptr) ? cs[j] : j;
  for (uint32_t q : sp) {
    if (q == j || ((cs != nullptr ? cs[q] : q) == cj)) return true;
  }
  return false;
}

inline std::pair<double, std::vector<uint32_t>> eval_omp_varpro(
    const double *W, uint64_t n, uint64_t s, const double *y, const uint32_t *comp_s,
    uint64_t K, double rho, bool polish) {
  std::vector<double> cn_inv(static_cast<size_t>(s), 0.0);
  std::vector<double> r(y, y + n);
  std::vector<double> u;
  for (uint64_t j = 0ULL; j < s; ++j) {
    cn_inv[static_cast<size_t>(j)] =
        1.0 / std::max(1e-15, std::sqrt(dot_n(W + j * n, W + j * n, n)));
  }
  std::vector<uint32_t> supp;
  double obj = 0.5 * dot_n(y, y, n);
  for (uint64_t st = 0ULL, k_lim = std::min(K, s); st < k_lim; ++st) {
    double best_sc = 0.0;
    uint32_t best_j = 0U;
    for (uint32_t j = 0U; j < static_cast<uint32_t>(s); ++j) {
      if (has_comp_clash(supp, j, comp_s)) continue;
      const double sc = dot_n(W + static_cast<uint64_t>(j) * n, r.data(), n) * cn_inv[j];
      if (sc > best_sc) {
        best_sc = sc;
        best_j = j;
      }
    }
    if (!(best_sc > 0.0)) break;
    supp.push_back(best_j);
    obj = solve_small_nnls(W, n, supp, y, rho, u, &r);
  }
  for (int sw = 0; polish && sw < 2 && !supp.empty() && s > supp.size(); ++sw) {
    bool imp = false;
    for (size_t sl = 0U; sl < supp.size(); ++sl) {
      std::vector<uint32_t> oth;
      oth.reserve(supp.size() - 1U);
      for (size_t q = 0U; q < supp.size(); ++q) {
        if (q != sl) oth.push_back(supp[q]);
      }
      solve_small_nnls(W, n, oth, y, rho, u, &r);
      std::vector<std::pair<double, uint32_t>> cands;
      cands.reserve(20U);
      for (uint32_t j = 0U; j < static_cast<uint32_t>(s); ++j) {
        if (j == supp[sl] || has_comp_clash(oth, j, comp_s)) continue;
        const double sc = dot_n(W + static_cast<uint64_t>(j) * n, r.data(), n) * cn_inv[j];
        if (sc <= 0.0) continue;
        if (cands.size() < 16U) {
          cands.emplace_back(sc, j);
          if (cands.size() == 16U) {
            std::sort(cands.begin(), cands.end(),
                      [](const auto &a, const auto &b) { return a.first > b.first; });
          }
        } else if (sc > cands.back().first) {
          cands.back() = {sc, j};
          for (size_t q = 15U; q > 0U && cands[q].first > cands[q - 1U].first; --q) {
            std::swap(cands[q], cands[q - 1U]);
          }
        }
      }
      for (const auto &pr : cands) {
        std::vector<uint32_t> tr = oth;
        tr.push_back(pr.second);
        const double ot = solve_small_nnls(W, n, tr, y, rho, u);
        if (ot < obj - 1e-12) {
          obj = ot;
          supp[sl] = pr.second;
          imp = true;
        }
      }
    }
    if (!imp) break;
  }
  return {obj, supp};
}

// ============================================================================
// 3. Main Joint 3D Reduced-Subspace VarPro-PSF & Affine-Dispersion Alignment
// ============================================================================

inline VarProPsfResult align_spectrum_varpro_psf_impl(
    const double *X_raw, uint64_t n, uint64_t p, const double *y_raw,
    const double *X_w0_opt, const double *y_w0_opt, const BandedWhitener *U_opt,
    double *X_out, double *y_out,
    const VarProPsfConfig &cfg, const uint32_t *comp_id) {
  VarProPsfResult res;
  const bool has_U = (U_opt != nullptr && !U_opt->empty());
  const uint64_t n_w = has_U ? U_opt->n_out : n;
  const double ne0 = (std::isfinite(cfg.n_eff) && cfg.n_eff > 0.0)
                         ? std::max(2.0, cfg.n_eff)
                         : std::max(2.0, static_cast<double>(n_w));
  res.out_neff = ne0;

  if (y_raw != nullptr && y_out != nullptr && y_raw != y_out && n > 0ULL) {
    std::memcpy(y_out, y_raw, static_cast<size_t>(n * sizeof(double)));
  }
  if (X_raw != nullptr && X_out != nullptr && X_raw != X_out && n > 0ULL && p > 0ULL) {
    std::memcpy(X_out, X_raw, static_cast<size_t>(n * p * sizeof(double)));
  }

  const bool any_en = cfg.enable_shift || cfg.enable_psf || cfg.enable_stretch;
  if (!any_en || X_raw == nullptr || y_raw == nullptr || n < 8ULL || p == 0ULL ||
      cfg.k_target == 0ULL) {
    return res;
  }
  if (has_U && (U_opt->n_in != n || !U_opt->is_valid())) return res;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!std::isfinite(y_raw[i])) return res;
  }
  for (uint64_t k = 0ULL; k < n * p; ++k) {
    if (!std::isfinite(X_raw[k])) return res;
  }

  const double dmax = cfg.enable_shift && std::isfinite(cfg.delta_max) && cfg.delta_max > 0.0
                          ? std::min(cfg.delta_max, 4.0)
                          : 0.0;
  const double smax = cfg.enable_psf && std::isfinite(cfg.psf_max) && cfg.psf_max > 0.0
                          ? std::min(cfg.psf_max, 8.0)
                          : 0.0;
  const double e1max = cfg.enable_stretch && std::isfinite(cfg.stretch_max) && cfg.stretch_max > 0.0
                           ? std::min(cfg.stretch_max, 0.05)
                           : 0.0;
  if (dmax == 0.0 && smax == 0.0 && e1max == 0.0) return res;

  // Prepare whitened baseline (X_w0, y_w0)
  std::vector<double> X_w0_buf, y_w0_buf;
  const double *X_w0 = X_raw;
  const double *y_w0 = y_raw;
  if (has_U) {
    if (X_w0_opt != nullptr) {
      for (uint64_t k = 0ULL; k < n_w * p; ++k) {
        if (!std::isfinite(X_w0_opt[k])) return res;
      }
      X_w0 = X_w0_opt;
    } else {
      X_w0_buf.resize(static_cast<size_t>(n_w * p));
      U_opt->apply_colmajor(X_raw, p, X_w0_buf.data());
      X_w0 = X_w0_buf.data();
    }
    if (y_w0_opt != nullptr) {
      for (uint64_t i = 0ULL; i < n_w; ++i) {
        if (!std::isfinite(y_w0_opt[i])) return res;
      }
      y_w0 = y_w0_opt;
    } else {
      y_w0_buf.resize(static_cast<size_t>(n_w));
      U_opt->apply_colmajor(y_raw, 1ULL, y_w0_buf.data());
      y_w0 = y_w0_buf.data();
    }
  }
  if (!(dot_n(y_w0, y_w0, n_w) > 1e-30)) return res;

  const uint64_t max_sub =
      std::max<uint64_t>(cfg.k_target + 4ULL, std::min<uint64_t>(cfg.max_subspace, 32ULL));

  // --------------------------------------------------------------------------
  // Step 1: Coarse Candidate Subspace Screening (|S| <= 32) over (delta, s, delta1)
  // --------------------------------------------------------------------------
  struct CoarseSeed {
    double delta;
    double psf;
    double stretch;
    double score;
  };
  std::vector<CoarseSeed> coarse_seeds;
  std::vector<uint32_t> S;
  auto add_s = [&](uint32_t j) {
    if (S.size() < static_cast<size_t>(max_sub) && std::find(S.begin(), S.end(), j) == S.end()) {
      S.push_back(j);
    }
  };

  std::vector<double> cn_inv(static_cast<size_t>(p), 0.0);
  for (uint64_t j = 0ULL; j < p; ++j) {
    cn_inv[static_cast<size_t>(j)] =
        1.0 / std::max(1e-15, std::sqrt(dot_n(X_w0 + j * n_w, X_w0 + j * n_w, n_w)));
  }

  auto build_y_screen = [&](double d_g, double s_g, double e1_g, std::vector<double> &yw_out) {
    std::vector<double> y_tmp(static_cast<size_t>(n));
    double di = 0.0, e1i = 0.0;
    inverse_affine_params(d_g, e1_g, di, e1i);
    warp_affine_colmajor(y_raw, n, 1ULL, di, e1i, cfg.interp_mode, y_tmp.data());
    if (s_g > 1e-9) {
      convolve_psf_colmajor(y_tmp.data(), n, 1ULL, s_g, cfg.voigt_eta, y_tmp.data());
    }
    yw_out.resize(static_cast<size_t>(n_w));
    if (has_U) {
      U_opt->apply_colmajor(y_tmp.data(), 1ULL, yw_out.data());
    } else {
      std::memcpy(yw_out.data(), y_tmp.data(), static_cast<size_t>(n * sizeof(double)));
    }
  };

  auto score_y_batch = [&](const std::vector<std::vector<double>> &yws,
                           std::vector<double> &scores_out,
                           std::vector<std::vector<std::pair<double, uint32_t>>> *tops_out = nullptr) {
    const size_t G = yws.size();
    scores_out.assign(G, 0.0);
    if (G == 0U) return;
    std::vector<double> inv_yn(G, 0.0);
    for (size_t g = 0U; g < G; ++g) {
      const double yn = std::sqrt(dot_n(yws[g].data(), yws[g].data(), n_w));
      inv_yn[g] = (yn > 1e-30) ? (1.0 / yn) : 0.0;
    }
    const size_t k_top =
        static_cast<size_t>(std::min<uint64_t>(std::max<uint64_t>(cfg.k_target, 3ULL), p));
    std::vector<std::vector<std::pair<double, uint32_t>>> bests(G);
    for (size_t g = 0U; g < G; ++g) bests[g].reserve(k_top + 4U);

    // Stream X_w0 ONCE from RAM across all G screening vectors (L1 cache reuse!)
    for (uint32_t j = 0U; j < static_cast<uint32_t>(p); ++j) {
      const double *xj = X_w0 + static_cast<uint64_t>(j) * n_w;
      const double cj_inv = cn_inv[j];
      const uint32_t cid = (comp_id != nullptr) ? comp_id[j] : j;
      for (size_t g = 0U; g < G; ++g) {
        if (inv_yn[g] == 0.0) continue;
        const double c = dot_n(xj, yws[g].data(), n_w) * cj_inv * inv_yn[g];
        if (c <= 0.0) continue;
        auto &bg = bests[g];
        // Compound-deduplicated top-k: if cid already present, replace only if strictly higher!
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

  if (p <= max_sub) {
    for (uint32_t j = 0U; j < static_cast<uint32_t>(p); ++j) S.push_back(j);
  } else {
    {
      const auto og0 =
          eval_omp_varpro(X_w0, n_w, p, y_w0, comp_id, cfg.k_target + 2ULL, cfg.rho, true);
      for (uint32_t j : og0.second) add_s(j);
      if (smax > 0.0) {
        std::vector<double> yw_s0;
        build_y_screen(0.0, std::min(2.5, smax), 0.0, yw_s0);
        const auto ogs0 =
            eval_omp_varpro(X_w0, n_w, p, yw_s0.data(), comp_id, cfg.k_target + 2ULL, cfg.rho, true);
        for (uint32_t j : ogs0.second) add_s(j);
      }
    }

    struct GridPt { double d, s_scr, e1; };
    std::vector<GridPt> grid;
    if (e1max > 0.0) {
      const double d_vals[3] = {dmax > 0.0 ? -0.6 * dmax : 0.0, 0.0,
                                dmax > 0.0 ? 0.6 * dmax : 0.0};
      const int nd = (dmax > 0.0) ? 3 : 1;
      const int n_e1 = 9;
      for (int ie = 0; ie < n_e1; ++ie) {
        const double e1 =
            -e1max + (2.0 * e1max) * static_cast<double>(ie) / static_cast<double>(n_e1 - 1);
        for (int id = 0; id < nd; ++id) {
          const double dv = (nd == 1) ? 0.0 : d_vals[id];
          grid.push_back({dv, (std::fabs(e1) > 1e-6) ? 2.0 : 0.0, e1});
        }
      }
    } else if (dmax > 0.0) {
      for (int id = 0; id < 7; ++id) {
        const double dv = -dmax + (2.0 * dmax) * static_cast<double>(id) / 6.0;
        grid.push_back({dv, 0.0, 0.0});
      }
    }
    if (smax > 0.0) {
      grid.push_back({0.0, std::min(2.0, smax), 0.0});
      grid.push_back({0.0, std::min(4.0, smax), 0.0});
    }

    std::vector<std::vector<double>> yws_grid(grid.size());
    for (size_t gi = 0U; gi < grid.size(); ++gi) {
      build_y_screen(grid[gi].d, grid[gi].s_scr, grid[gi].e1, yws_grid[gi]);
    }
    std::vector<double> g_scores;
    std::vector<std::vector<std::pair<double, uint32_t>>> g_tops;
    score_y_batch(yws_grid, g_scores, &g_tops);
    for (size_t gi = 0U; gi < grid.size(); ++gi) {
      coarse_seeds.push_back({grid[gi].d, 0.0, grid[gi].e1, g_scores[gi]});
    }
    std::sort(coarse_seeds.begin(), coarse_seeds.end(),
              [](const CoarseSeed &a, const CoarseSeed &b) { return a.score > b.score; });

    std::vector<CoarseSeed> basins;
    for (const auto &cs : coarse_seeds) {
      bool distinct = true;
      for (const auto &b : basins) {
        if (std::fabs(cs.stretch - b.stretch) < 0.004 && std::fabs(cs.delta - b.delta) < 0.8) {
          distinct = false;
          break;
        }
      }
      if (distinct) basins.push_back(cs);
      if (basins.size() >= 2U) break;
    }

    // Batch local unsmoothed refinement around top-2 basins in ONE pass over X_w0!
    struct LocPt { size_t b_idx; double d, e1; };
    std::vector<LocPt> loc_pts;
    std::vector<std::vector<double>> loc_yws;
    for (size_t bi = 0U; bi < basins.size(); ++bi) {
      const double de1 = (e1max > 0.0) ? (e1max / 12.0) : 0.0;
      const double dd = (dmax > 0.0) ? 0.35 : 0.0;
      const int ke_lo = (e1max > 0.0) ? -2 : 0, ke_hi = (e1max > 0.0) ? 2 : 0;
      const int kd_lo = (dmax > 0.0) ? -1 : 0, kd_hi = (dmax > 0.0) ? 1 : 0;
      for (int ke = ke_lo; ke <= ke_hi; ++ke) {
        const double e1_t = std::max(-e1max, std::min(e1max, basins[bi].stretch + de1 * ke));
        for (int kd = kd_lo; kd <= kd_hi; ++kd) {
          const double d_t = std::max(-dmax, std::min(dmax, basins[bi].delta + dd * kd));
          loc_pts.push_back({bi, d_t, e1_t});
          loc_yws.emplace_back();
          build_y_screen(d_t, 0.0, e1_t, loc_yws.back());
        }
      }
    }
    std::vector<double> loc_scores;
    std::vector<std::vector<std::pair<double, uint32_t>>> loc_tops;
    score_y_batch(loc_yws, loc_scores, &loc_tops);
    std::vector<size_t> best_loc_idx(basins.size(), 0U);
    std::vector<double> best_loc_sc(basins.size(), -1.0);
    for (size_t li = 0U; li < loc_pts.size(); ++li) {
      const size_t bi = loc_pts[li].b_idx;
      if (loc_scores[li] > best_loc_sc[bi]) {
        best_loc_sc[bi] = loc_scores[li];
        best_loc_idx[bi] = li;
        basins[bi].delta = loc_pts[li].d;
        basins[bi].stretch = loc_pts[li].e1;
        basins[bi].score = loc_scores[li];
      }
    }

    std::vector<double> yw_g;
    for (size_t bi = 0U; bi < basins.size(); ++bi) {
      const auto &bs = basins[bi];
      build_y_screen(bs.delta, 0.0, bs.stretch, yw_g);
      const auto og_b = eval_omp_varpro(X_w0, n_w, p, yw_g.data(), comp_id,
                                        cfg.k_target + 2ULL, cfg.rho, false);
      for (uint32_t j : og_b.second) add_s(j);

      if (smax > 0.0) {
        build_y_screen(bs.delta, std::min(2.5, smax), bs.stretch, yw_g);
        const auto og_s = eval_omp_varpro(X_w0, n_w, p, yw_g.data(), comp_id,
                                          cfg.k_target + 2ULL, cfg.rho, true);
        for (uint32_t j : og_s.second) add_s(j);
      }
    }

    if (S.size() < static_cast<size_t>(max_sub)) {
      if (!basins.empty() && !loc_tops.empty()) {
        for (const auto &pr : loc_tops[best_loc_idx[0]]) add_s(pr.second);
      }
      const std::vector<uint32_t> seeds = S;
      for (uint32_t sj : seeds) {
        if (comp_id == nullptr || S.size() >= static_cast<size_t>(max_sub)) break;
        int added_rep = 0;
        for (uint32_t j = 0U; j < static_cast<uint32_t>(p) && S.size() < static_cast<size_t>(max_sub);
             ++j) {
          if (comp_id[j] == comp_id[sj]) {
            const size_t before = S.size();
            add_s(j);
            if (S.size() > before && ++added_rep >= 2) break;
          }
        }
      }
    }
    std::sort(S.begin(), S.end());
    coarse_seeds = basins;
  }

  const uint64_t s_dim = static_cast<uint64_t>(S.size());
  res.subspace_size = static_cast<uint32_t>(s_dim);
  if (s_dim == 0ULL) return res;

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

  std::vector<double> X_tmp1(static_cast<size_t>(n * s_dim));
  std::vector<double> X_tmp2(static_cast<size_t>(n * s_dim));
  std::vector<double> W_cur(static_cast<size_t>(n_w * s_dim));
  std::vector<double> y_tmp_raw(static_cast<size_t>(n));
  std::vector<double> y_cur(static_cast<size_t>(n_w));
  std::vector<double> u_tmp;

  struct EvalOut {
    double phi_norm = 0.0;
    double phi_raw = 0.0;
    double alpha_eff = 1.0;
    double neff_ratio = 1.0;
    std::vector<uint32_t> supp;
  };

  auto prepare_subspace = [&](double d, double psf_s, double e1,
                              double &alpha_eff, double &neff_ratio) -> const double * {
    alpha_eff = 1.0;
    neff_ratio = 1.0;
    const bool zero_w = (std::fabs(d) < 1e-15 && std::fabs(e1) < 1e-15);
    const double *y_use = y_w0;

    if (psf_s > 1e-12) {
      convolve_psf_colmajor(X_S_raw.data(), n, s_dim, psf_s, cfg.voigt_eta, X_tmp1.data());
      if (!zero_w) {
        warp_affine_colmajor(X_tmp1.data(), n, s_dim, d, e1, cfg.interp_mode, X_tmp2.data());
        if (has_U) {
          U_opt->apply_colmajor(X_tmp2.data(), s_dim, W_cur.data());
        } else {
          std::memcpy(W_cur.data(), X_tmp2.data(), static_cast<size_t>(n * s_dim * sizeof(double)));
        }
      } else {
        if (has_U) {
          U_opt->apply_colmajor(X_tmp1.data(), s_dim, W_cur.data());
        } else {
          std::memcpy(W_cur.data(), X_tmp1.data(), static_cast<size_t>(n * s_dim * sizeof(double)));
        }
      }
    } else {
      if (!zero_w) {
        warp_affine_colmajor(X_S_raw.data(), n, s_dim, d, e1, cfg.interp_mode, X_tmp1.data());
        if (has_U) {
          U_opt->apply_colmajor(X_tmp1.data(), s_dim, W_cur.data());
        } else {
          std::memcpy(W_cur.data(), X_tmp1.data(), static_cast<size_t>(n * s_dim * sizeof(double)));
        }
      } else {
        std::memcpy(W_cur.data(), X_S_w0.data(), static_cast<size_t>(n_w * s_dim * sizeof(double)));
      }
      if (psf_s < -1e-12) {
        convolve_psf_colmajor(y_raw, n, 1ULL, -psf_s, cfg.voigt_eta, y_tmp_raw.data());
        if (has_U) {
          U_opt->apply_colmajor(y_tmp_raw.data(), 1ULL, y_cur.data());
        } else {
          std::memcpy(y_cur.data(), y_tmp_raw.data(), static_cast<size_t>(n * sizeof(double)));
        }
        y_use = y_cur.data();
        compute_psf_noise_stats(-psf_s, cfg.voigt_eta, cfg.noise_filter_ir, alpha_eff, neff_ratio);
      }
    }
    return y_use;
  };

  auto eval_pt = [&](double d, double psf_s, double e1, bool polish) -> EvalOut {
    EvalOut eo;
    const double *y_use = prepare_subspace(d, psf_s, e1, eo.alpha_eff, eo.neff_ratio);
    const auto r = eval_omp_varpro(W_cur.data(), n_w, s_dim, y_use, comp_S.data(),
                                   cfg.k_target, cfg.rho, polish);
    eo.phi_raw = r.first;
    eo.phi_norm = r.first / std::max(1e-6, eo.alpha_eff);
    eo.supp = r.second;
    return eo;
  };

  auto eval_fixed = [&](double d, double psf_s, double e1,
                        const std::vector<uint32_t> &supp) -> double {
    const uint64_t m = static_cast<uint64_t>(supp.size());
    if (m == 0ULL) return 0.5 * dot_n(y_w0, y_w0, n_w);
    double a_eff = 1.0, nr = 1.0;
    const bool zero_w = (std::fabs(d) < 1e-15 && std::fabs(e1) < 1e-15);
    const double *y_use = y_w0;
    // Pack only the m <= K active columns into X_tmp1[0..m*n) (6x faster than transforming all 32!)
    for (uint64_t a = 0ULL; a < m; ++a) {
      std::memcpy(X_tmp1.data() + a * n, X_S_raw.data() + static_cast<uint64_t>(supp[a]) * n,
                  static_cast<size_t>(n * sizeof(double)));
    }
    if (psf_s > 1e-12) {
      convolve_psf_colmajor(X_tmp1.data(), n, m, psf_s, cfg.voigt_eta, X_tmp2.data());
      if (!zero_w) {
        warp_affine_colmajor(X_tmp2.data(), n, m, d, e1, cfg.interp_mode, X_tmp1.data());
        if (has_U) U_opt->apply_colmajor(X_tmp1.data(), m, W_cur.data());
        else std::memcpy(W_cur.data(), X_tmp1.data(), static_cast<size_t>(n * m * sizeof(double)));
      } else {
        if (has_U) U_opt->apply_colmajor(X_tmp2.data(), m, W_cur.data());
        else std::memcpy(W_cur.data(), X_tmp2.data(), static_cast<size_t>(n * m * sizeof(double)));
      }
    } else {
      if (!zero_w) {
        warp_affine_colmajor(X_tmp1.data(), n, m, d, e1, cfg.interp_mode, X_tmp2.data());
        if (has_U) U_opt->apply_colmajor(X_tmp2.data(), m, W_cur.data());
        else std::memcpy(W_cur.data(), X_tmp2.data(), static_cast<size_t>(n * m * sizeof(double)));
      } else {
        for (uint64_t a = 0ULL; a < m; ++a) {
          std::memcpy(W_cur.data() + a * n_w, X_S_w0.data() + static_cast<uint64_t>(supp[a]) * n_w,
                      static_cast<size_t>(n_w * sizeof(double)));
        }
      }
      if (psf_s < -1e-12) {
        convolve_psf_colmajor(y_raw, n, 1ULL, -psf_s, cfg.voigt_eta, y_tmp_raw.data());
        if (has_U) U_opt->apply_colmajor(y_tmp_raw.data(), 1ULL, y_cur.data());
        else std::memcpy(y_cur.data(), y_tmp_raw.data(), static_cast<size_t>(n * sizeof(double)));
        y_use = y_cur.data();
        compute_psf_noise_stats(-psf_s, cfg.voigt_eta, cfg.noise_filter_ir, a_eff, nr);
      }
    }
    std::vector<uint32_t> loc_s(static_cast<size_t>(m));
    for (uint64_t a = 0ULL; a < m; ++a) loc_s[static_cast<size_t>(a)] = static_cast<uint32_t>(a);
    const double pr = solve_small_nnls(W_cur.data(), n_w, loc_s, y_use, cfg.rho, u_tmp);
    return pr / std::max(1e-6, a_eff);
  };

  const double gr = 0.5 * (std::sqrt(5.0) - 1.0);
  auto golden_min = [&](auto &&fn, double a, double b, int iters) -> double {
    double c = b - gr * (b - a);
    double d = a + gr * (b - a);
    double fc = fn(c);
    double fd = fn(d);
    for (int it = 0; it < iters; ++it) {
      if (fc < fd) {
        b = d; d = c; fd = fc;
        c = b - gr * (b - a);
        fc = fn(c);
      } else {
        a = c; c = d; fc = fd;
        d = a + gr * (b - a);
        fd = fn(d);
      }
    }
    return 0.5 * (a + b);
  };

  // --------------------------------------------------------------------------
  // Step 2: Hierarchical Multi-DOF Candidate Optimization (d = 0, 1, 2, 3)
  // --------------------------------------------------------------------------
  struct ModelCand {
    double delta = 0.0;
    double psf = 0.0;
    double stretch = 0.0;
    EvalOut ev;
  };
  std::vector<ModelCand> candidates;

  const EvalOut ev0 = eval_pt(0.0, 0.0, 0.0, true);
  const double phi_0 = ev0.phi_norm;

  // 2A: 1-DOF Shift-only
  ModelCand cand_shift;
  cand_shift.ev = ev0;
  if (dmax > 0.0) {
    constexpr int NG = 17;
    double gv[NG];
    const double step = 2.0 * dmax / static_cast<double>(NG - 1);
    int b0 = NG / 2, b1 = -1;
    for (int i = 0; i < NG; ++i) {
      const double dv = -dmax + step * i;
      gv[i] = eval_pt(dv, 0.0, 0.0, false).phi_norm;
      if (gv[i] < gv[b0]) b0 = i;
    }
    for (int i = 0; i < NG; ++i) {
      if (std::abs(i - b0) >= 2 && (b1 < 0 || gv[i] < gv[b1])) b1 = i;
    }
    double best_d = 0.0;
    EvalOut best_ev = ev0;
    for (int bi : {b0, b1}) {
      if (bi < 0) continue;
      const double ctr = -dmax + step * bi;
      const double d_opt = golden_min(
          [&](double x) { return eval_pt(x, 0.0, 0.0, false).phi_norm; },
          std::max(-dmax, ctr - step), std::min(dmax, ctr + step), 10);
      auto pol = eval_pt(d_opt, 0.0, 0.0, true);
      if (pol.phi_norm < best_ev.phi_norm) {
        best_ev = std::move(pol);
        best_d = d_opt;
      }
    }
    if (!best_ev.supp.empty()) {
      const double df = golden_min(
          [&](double x) { return eval_fixed(x, 0.0, 0.0, best_ev.supp); },
          std::max(-dmax, best_d - step), std::min(dmax, best_d + step), 10);
      auto pol = eval_pt(df, 0.0, 0.0, true);
      if (pol.phi_norm <= best_ev.phi_norm) { best_ev = std::move(pol); best_d = df; }
    }
    cand_shift = {best_d, 0.0, 0.0, std::move(best_ev)};
    candidates.push_back(cand_shift);
  }

  // 2B: 1-DOF PSF-only (search both s > 0 and s < 0 basins separately!)
  ModelCand cand_psf;
  cand_psf.ev = ev0;
  if (smax > 0.0) {
    const double pts_pos[7] = {0.0, 0.12 * smax, 0.25 * smax, 0.42 * smax,
                               0.62 * smax, 0.82 * smax, smax};
    double best_vp = phi_0;
    int bp = 0;
    for (int i = 1; i < 7; ++i) {
      const double v = eval_pt(0.0, pts_pos[i], 0.0, false).phi_norm;
      if (v < best_vp) { best_vp = v; bp = i; }
    }
    if (bp > 0) {
      const double lo = pts_pos[bp - 1];
      const double hi = (bp + 1 < 7) ? pts_pos[bp + 1] : smax;
      double best_sp = golden_min([&](double x) { return eval_pt(0.0, x, 0.0, false).phi_norm; },
                                  lo, hi, 9);
      auto pol = eval_pt(0.0, best_sp, 0.0, true);
      if (!pol.supp.empty()) {
        const double sf = golden_min(
            [&](double x) { return eval_fixed(0.0, x, 0.0, pol.supp); },
            std::max(0.0, best_sp - 0.2 * smax), std::min(smax, best_sp + 0.2 * smax), 8);
        auto p2 = eval_pt(0.0, sf, 0.0, true);
        if (p2.phi_norm <= pol.phi_norm) { pol = std::move(p2); best_sp = sf; }
      }
      candidates.push_back({0.0, best_sp, 0.0, std::move(pol)});
    }

    double best_vn = phi_0;
    int bn = 0;
    for (int i = 1; i < 7; ++i) {
      // Polish during s < 0 scan & check ev0.supp because 1/alpha(|s|) amplifies unpolished OMP mistakes!
      const double v_pol = eval_pt(0.0, -pts_pos[i], 0.0, true).phi_norm;
      const double v_fix = ev0.supp.empty() ? v_pol : eval_fixed(0.0, -pts_pos[i], 0.0, ev0.supp);
      const double v = std::min(v_pol, v_fix);
      if (v < best_vn) { best_vn = v; bn = i; }
    }
    if (bn > 0) {
      const double hi = -pts_pos[bn - 1];
      const double lo = (bn + 1 < 7) ? -pts_pos[bn + 1] : -smax;
      auto pol_seed = eval_pt(0.0, -pts_pos[bn], 0.0, true);
      const std::vector<uint32_t> &s_ref = !pol_seed.supp.empty() ? pol_seed.supp : ev0.supp;
      double best_sn = golden_min(
          [&](double x) {
            const double vf = s_ref.empty() ? 1e300 : eval_fixed(0.0, x, 0.0, s_ref);
            const double vp = eval_pt(0.0, x, 0.0, true).phi_norm;
            return std::min(vf, vp);
          },
          lo, hi, 8);
      auto pol = eval_pt(0.0, best_sn, 0.0, true);
      if (!pol.supp.empty()) {
        const double sf = golden_min(
            [&](double x) { return eval_fixed(0.0, x, 0.0, pol.supp); },
            std::max(-smax, best_sn - 0.2 * smax), std::min(0.0, best_sn + 0.2 * smax), 8);
        auto p2 = eval_pt(0.0, sf, 0.0, true);
        if (p2.phi_norm <= pol.phi_norm) { pol = std::move(p2); best_sn = sf; }
      }
      candidates.push_back({0.0, best_sn, 0.0, std::move(pol)});
    }
    for (const auto &c : candidates) {
      if (std::fabs(c.psf) > 0.0 && c.ev.phi_norm < cand_psf.ev.phi_norm) cand_psf = c;
    }
  }

  // 2C: 1-DOF Stretch-only
  ModelCand cand_stretch;
  cand_stretch.ev = ev0;
  if (e1max > 0.0) {
    constexpr int NG = 17;
    double gv[NG];
    const double step = 2.0 * e1max / static_cast<double>(NG - 1);
    int b0 = NG / 2, b1 = -1;
    for (int i = 0; i < NG; ++i) {
      const double e1v = -e1max + step * i;
      gv[i] = eval_pt(0.0, 0.0, e1v, false).phi_norm;
      if (gv[i] < gv[b0]) b0 = i;
    }
    for (int i = 0; i < NG; ++i) {
      if (std::abs(i - b0) >= 2 && (b1 < 0 || gv[i] < gv[b1])) b1 = i;
    }
    double best_e1 = 0.0;
    EvalOut best_ev = ev0;
    for (int bi : {b0, b1}) {
      if (bi < 0) continue;
      const double ctr = -e1max + step * bi;
      const double e_opt = golden_min(
          [&](double x) { return eval_pt(0.0, 0.0, x, false).phi_norm; },
          std::max(-e1max, ctr - step), std::min(e1max, ctr + step), 10);
      auto pol = eval_pt(0.0, 0.0, e_opt, true);
      if (pol.phi_norm < best_ev.phi_norm) {
        best_ev = std::move(pol);
        best_e1 = e_opt;
      }
    }
    if (!best_ev.supp.empty()) {
      const double ef = golden_min(
          [&](double x) { return eval_fixed(0.0, 0.0, x, best_ev.supp); },
          std::max(-e1max, best_e1 - step), std::min(e1max, best_e1 + step), 10);
      auto pol = eval_pt(0.0, 0.0, ef, true);
      if (pol.phi_norm <= best_ev.phi_norm) { best_ev = std::move(pol); best_e1 = ef; }
    }
    cand_stretch = {0.0, 0.0, best_e1, std::move(best_ev)};
    candidates.push_back(cand_stretch);
  }

  // 2D: Joint 2-DOF & 3-DOF Coordinate-Descent Golden-Section from Best Basins
  const int n_modes = (dmax > 0.0 ? 1 : 0) + (smax > 0.0 ? 1 : 0) + (e1max > 0.0 ? 1 : 0);
  if (n_modes >= 2) {
    struct Seed3 { double d, s, e1; };
    std::vector<Seed3> seeds3;
    {
      double bd = 0.0, bs = 0.0, be = 0.0, bv = phi_0;
      for (const auto &c : candidates) {
        if (c.ev.phi_norm < bv) { bv = c.ev.phi_norm; bd = c.delta; bs = c.psf; be = c.stretch; }
      }
      seeds3.push_back({bd, bs, be});
    }
    seeds3.push_back({cand_shift.delta, cand_psf.psf, cand_stretch.stretch});
    for (const auto &cs : coarse_seeds) {
      seeds3.push_back({cs.delta, 0.0, cs.stretch});
    }
    if (dmax > 0.0 && e1max > 0.0) {
      // 5 x 9 coarse (delta, delta1) grid in X_S ensures joint basin discovery even when p <= 32!
      double bd = 0.0, be = 0.0, bv = phi_0;
      for (int id = -2; id <= 2; ++id) {
        const double dv = 0.45 * dmax * id;
        for (int ie = -4; ie <= 4; ++ie) {
          if (id == 0 && ie == 0) continue;
          const double ev = 0.24 * e1max * ie;
          const double v = eval_pt(dv, 0.0, ev, false).phi_norm;
          if (v < bv) { bv = v; bd = dv; be = ev; }
        }
      }
      seeds3.push_back({bd, 0.0, be});
    }

    std::vector<std::pair<double, Seed3>> ranked_seeds;
    for (const auto &sd : seeds3) {
      ranked_seeds.emplace_back(eval_pt(sd.d, sd.s, sd.e1, false).phi_norm, sd);
    }
    std::sort(ranked_seeds.begin(), ranked_seeds.end(),
              [](const auto &a, const auto &b) { return a.first < b.first; });

    std::vector<Seed3> top_seeds;
    for (const auto &pr : ranked_seeds) {
      bool dup = false;
      for (const auto &ts : top_seeds) {
        if (std::fabs(pr.second.d - ts.d) < 0.35 && std::fabs(pr.second.s - ts.s) < 0.5 &&
            std::fabs(pr.second.e1 - ts.e1) < 0.003) {
          dup = true;
          break;
        }
      }
      if (!dup) top_seeds.push_back(pr.second);
      if (top_seeds.size() >= 2U) break;
    }

    auto refine_joint = [&](double d0, double s0, double e0,
                            bool use_d, bool use_s, bool use_e) -> ModelCand {
      double cd = use_d ? d0 : 0.0;
      double cs = use_s ? s0 : 0.0;
      double ce = use_e ? e0 : 0.0;
      const double step_d = dmax * 0.40;
      const double step_e = e1max * 0.30;

      for (int rd = 0; rd < 2; ++rd) {
        const double sc = (rd == 0) ? 1.0 : 0.35;
        if (use_e) {
          ce = golden_min([&](double x) { return eval_pt(cd, cs, x, false).phi_norm; },
                          std::max(-e1max, ce - sc * step_e),
                          std::min(e1max, ce + sc * step_e), 8);
        }
        if (use_d) {
          cd = golden_min([&](double x) { return eval_pt(x, cs, ce, false).phi_norm; },
                          std::max(-dmax, cd - sc * step_d),
                          std::min(dmax, cd + sc * step_d), 8);
        }
        if (use_s) {
          if (rd == 0) {
            const double sgrid[7] = {-0.75 * smax, -0.4 * smax, -0.15 * smax, 0.0,
                                     0.15 * smax, 0.4 * smax, 0.75 * smax};
            double bv = eval_pt(cd, cs, ce, false).phi_norm;
            int bi = -1;
            for (int k = 0; k < 7; ++k) {
              const double v = eval_pt(cd, sgrid[k], ce, sgrid[k] < -1e-12).phi_norm;
              if (v < bv) { bv = v; cs = sgrid[k]; bi = k; }
            }
            const double lo = (bi > 0) ? sgrid[bi - 1] : std::max(-smax, cs - 0.35 * smax);
            const double hi =
                (bi >= 0 && bi < 6) ? sgrid[bi + 1] : std::min(smax, cs + 0.35 * smax);
            cs = golden_min([&](double x) { return eval_pt(cd, x, ce, false).phi_norm; }, lo, hi, 8);
          } else {
            const double lo = (cs >= 0.0) ? std::max(0.0, cs - 0.25 * smax)
                                          : std::max(-smax, cs - 0.25 * smax);
            const double hi = (cs >= 0.0) ? std::min(smax, cs + 0.25 * smax)
                                          : std::min(0.0, cs + 0.25 * smax);
            cs = golden_min([&](double x) { return eval_pt(cd, x, ce, false).phi_norm; }, lo, hi, 8);
          }
        }
      }

      auto pol = eval_pt(cd, cs, ce, true);
      if (!pol.supp.empty()) {
        double fd = cd, fs = cs, fe = ce;
        for (int rd = 0; rd < 2; ++rd) {
          if (use_e) {
            fe = golden_min([&](double x) { return eval_fixed(fd, fs, x, pol.supp); },
                            std::max(-e1max, fe - 0.12 * e1max),
                            std::min(e1max, fe + 0.12 * e1max), 8);
          }
          if (use_d) {
            fd = golden_min([&](double x) { return eval_fixed(x, fs, fe, pol.supp); },
                            std::max(-dmax, fd - 0.18 * dmax),
                            std::min(dmax, fd + 0.18 * dmax), 8);
          }
          if (use_s) {
            const double lo = (fs >= 0.0) ? std::max(0.0, fs - 0.2 * smax)
                                          : std::max(-smax, fs - 0.2 * smax);
            const double hi = (fs >= 0.0) ? std::min(smax, fs + 0.2 * smax)
                                          : std::min(0.0, fs + 0.2 * smax);
            fs = golden_min([&](double x) { return eval_fixed(fd, x, fe, pol.supp); }, lo, hi, 8);
          }
        }
        auto pol2 = eval_pt(fd, fs, fe, true);
        if (pol2.phi_norm <= pol.phi_norm) {
          pol = std::move(pol2);
          cd = fd; cs = fs; ce = fe;
        }
      }
      return {cd, cs, ce, std::move(pol)};
    };

    ModelCand best_full;
    best_full.ev = ev0;
    for (const auto &sd : top_seeds) {
      auto mc = refine_joint(sd.d, sd.s, sd.e1, dmax > 0.0, smax > 0.0, e1max > 0.0);
      if (mc.ev.phi_norm < best_full.ev.phi_norm) best_full = mc;
      candidates.push_back(std::move(mc));
    }

    if (n_modes == 3) {
      candidates.push_back(refine_joint(best_full.delta, 0.0, best_full.stretch, true, false, true));
      candidates.push_back(refine_joint(best_full.delta, best_full.psf, 0.0, true, true, false));
      candidates.push_back(refine_joint(0.0, best_full.psf, best_full.stretch, false, true, true));
    }
  }

  // --------------------------------------------------------------------------
  // Step 3: Exact Same-Support Multi-DOF BIC Gate + s < 0 Same-Data Dominance
  // --------------------------------------------------------------------------
  double best_bic = 0.0;
  bool found_valid = false;
  ModelCand winner;
  double win_phi0_star = phi_0;
  uint32_t win_dofs = 0U;

  double raw_best_phi = phi_0;
  for (const auto &mc : candidates) {
    if (mc.ev.phi_norm < raw_best_phi) {
      raw_best_phi = mc.ev.phi_norm;
      res.delta_raw_best = mc.delta;
      res.psf_raw_best = mc.psf;
      res.stretch_raw_best = mc.stretch;
    }
  }

  for (const auto &mc : candidates) {
    const bool act_d = (dmax > 0.0 && std::fabs(mc.delta) >= cfg.delta_deadzone);
    const bool act_s = (smax > 0.0 && std::fabs(mc.psf) >= cfg.psf_deadzone);
    const bool act_e = (e1max > 0.0 && std::fabs(mc.stretch) >= cfg.stretch_deadzone);
    const uint32_t dofs = (act_d ? 1U : 0U) + (act_s ? 1U : 0U) + (act_e ? 1U : 0U);
    if (dofs == 0U) continue;

    const double cd = act_d ? mc.delta : 0.0;
    const double cs = act_s ? mc.psf : 0.0;
    const double ce = act_e ? mc.stretch : 0.0;
    const EvalOut ev_c = (cd == mc.delta && cs == mc.psf && ce == mc.stretch)
                             ? mc.ev
                             : eval_pt(cd, cs, ce, true);

    // Compute post-alignment residual r_best to measure empirical Bartlett residual DOF!
    // On genuine white/whitened noise, bartlett_neff(r_best) ~= ne_c (full power!).
    // On unmodeled deterministic fluorescence/polymorph mismatch,
    // bartlett_neff(r_best) << n_w automatically guards against pseudo-replication overfitting.
    double bart_neff = ne0;
    {
      double a_dummy = 1.0, nr_dummy = 1.0;
      const double *y_use_b = prepare_subspace(cd, cs, ce, a_dummy, nr_dummy);
      std::vector<double> r_best;
      (void)solve_small_nnls(W_cur.data(), n_w, ev_c.supp, y_use_b, cfg.rho, u_tmp, &r_best);
      bart_neff = bartlett_residual_neff(r_best.data(), n_w, 32ULL);
    }
    // For s < 0 with active warp, r_best is already smoothed by K_{|s|}, so evaluate the warp
    // Bartlett DOF on the unblurred (cd, 0, ce) residual to match the s=0 nested model identically!
    double bart_warp = bart_neff;
    if (cs < -1e-12 && (act_d || act_e)) {
      double ad = 1.0, nd = 1.0;
      const double *yw_u = prepare_subspace(cd, 0.0, ce, ad, nd);
      std::vector<double> r_w0;
      (void)solve_small_nnls(W_cur.data(), n_w, ev_c.supp, yw_u, cfg.rho, u_tmp, &r_w0);
      bart_warp = std::max(bart_neff / std::max(1e-3, ev_c.neff_ratio),
                           bartlett_residual_neff(r_w0.data(), n_w, 32ULL));
    }
    const double ne0_eff = (act_s || act_e) ? std::max(4.0, std::min(ne0, bart_warp)) : ne0;
    const double ne_c =
        (cs < -1e-12) ? std::max(4.0, std::min(ne0 * ev_c.neff_ratio, bart_neff))
                      : std::max(4.0, ne0_eff * ev_c.neff_ratio);
    const double lne0 = std::log(ne0_eff);
    const double lne = std::log(ne_c);

    const double phi_0_same =
        ev_c.supp.empty()
            ? phi_0
            : solve_small_nnls(X_S_w0.data(), n_w, ev_c.supp, y_w0, cfg.rho, u_tmp);
    const double phi_0_star = std::min(phi_0, phi_0_same);

    // Per-DOF BIC complexity weights: shift uses base bic_kappa (2.2); PSF & stretch use
    // slightly stricter kappa (+0.8 / +0.6) to account for 3D search multiplicity on wide libraries.
    const double k_shift = cfg.bic_kappa;
    const double k_psf = cfg.bic_kappa + 0.8;
    const double k_str = cfg.bic_kappa + 0.6;
    double warp_prior = 0.0;
    double warp_k_sum = 0.0;
    uint32_t warp_dofs = 0U;
    if (act_d) { warp_prior += (cd / 1.25) * (cd / 1.25); warp_k_sum += k_shift; ++warp_dofs; }
    if (act_e) { warp_prior += (ce / 0.022) * (ce / 0.022); warp_k_sum += k_str; ++warp_dofs; }
    const double psf_prior = act_s ? ((cs / 4.2) * (cs / 4.2)) : 0.0;
    const double psf_k = act_s ? k_psf : 0.0;

    double bic_gain = 0.0;
    double same_gain = 0.0;
    double same_thresh = 0.0;
    if (cs < -1e-12 && warp_dofs > 0U) {
      // Exact telescopic decomposition: warp gain on ne0_eff, marginal s < 0 PSF gain on ne_c
      const double phi_w0_same =
          ev_c.supp.empty() ? phi_0 : eval_fixed(cd, 0.0, ce, ev_c.supp);
      const double phi_w0_omp = eval_pt(cd, 0.0, ce, false).phi_norm;
      const double phi_w0_ref = std::min(phi_0_star, std::min(phi_w0_same, phi_w0_omp));
      const double ll_warp =
          ne0_eff * std::log(std::max(1e-30, phi_0_star) / std::max(1e-30, phi_w0_ref));
      const double ll_psf =
          ne_c * std::log(std::max(1e-30, phi_w0_ref) / std::max(1e-30, ev_c.phi_norm));
      const double pen_warp = (warp_k_sum + warp_prior) * lne0;
      const double pen_psf = (psf_k + psf_prior) * lne;
      bic_gain = (ll_warp - pen_warp) + (ll_psf - pen_psf);
      same_gain =
          ne0_eff * std::log(std::max(1e-30, phi_0_same) / std::max(1e-30, std::min(phi_0_same, phi_w0_same))) +
          ne_c * std::log(std::max(1e-30, std::min(phi_0_same, phi_w0_same)) / std::max(1e-30, ev_c.phi_norm));
      same_thresh = warp_k_sum * lne0 + psf_k * lne;
      if (!(ll_psf > pen_psf)) continue;
    } else {
      const double k_tot = warp_k_sum + psf_k;
      const double pen_bic = (k_tot + warp_prior + psf_prior) * lne;
      const double ll_gain =
          ne_c * std::log(std::max(1e-30, phi_0_star) / std::max(1e-30, ev_c.phi_norm));
      bic_gain = ll_gain - pen_bic;
      same_gain = ne_c * std::log(std::max(1e-30, phi_0_same) / std::max(1e-30, ev_c.phi_norm));
      same_thresh = k_tot * lne;
    }

    if (!(bic_gain > 0.0) || !(same_gain > same_thresh)) {
      continue;
    }

    // Exact same-data matched-filter dominance check when s < 0 (forward blur of y):
    // Under H0 (y = Warp(X beta*) + eta), K_{|s|} y = K_{|s|} Warp(X beta*) + K_{|s|} eta!
    // Comparing unblurred Warp(X) vs H0-consistent K_{|s|}(Warp(X)) on the EXACT SAME vector
    // U(K_{|s|} y) cancels noise power identically regardless of SNR, spectrum smoothness, or F0!
    if (cs < -1e-12) {
      convolve_psf_colmajor(y_raw, n, 1ULL, -cs, cfg.voigt_eta, y_tmp_raw.data());
      if (has_U) {
        U_opt->apply_colmajor(y_tmp_raw.data(), 1ULL, y_cur.data());
      } else {
        std::memcpy(y_cur.data(), y_tmp_raw.data(), static_cast<size_t>(n * sizeof(double)));
      }
      if (std::fabs(cd) >= 1e-15 || std::fabs(ce) >= 1e-15) {
        warp_affine_colmajor(X_S_raw.data(), n, s_dim, cd, ce, cfg.interp_mode, X_tmp1.data());
        convolve_psf_colmajor(X_tmp1.data(), n, s_dim, -cs, cfg.voigt_eta, X_tmp2.data());
        if (has_U) {
          U_opt->apply_colmajor(X_tmp2.data(), s_dim, W_cur.data());
        } else {
          std::memcpy(W_cur.data(), X_tmp2.data(), static_cast<size_t>(n * s_dim * sizeof(double)));
        }
      } else {
        convolve_psf_colmajor(X_S_raw.data(), n, s_dim, -cs, cfg.voigt_eta, X_tmp1.data());
        if (has_U) {
          U_opt->apply_colmajor(X_tmp1.data(), s_dim, W_cur.data());
        } else {
          std::memcpy(W_cur.data(), X_tmp1.data(), static_cast<size_t>(n * s_dim * sizeof(double)));
        }
      }
      const double phi_blur_same =
          ev_c.supp.empty()
              ? ev_c.phi_raw
              : solve_small_nnls(W_cur.data(), n_w, ev_c.supp, y_cur.data(), cfg.rho, u_tmp);
      const double phi_blur_omp = eval_omp_varpro(W_cur.data(), n_w, s_dim, y_cur.data(),
                                                  comp_S.data(), cfg.k_target, cfg.rho, true).first;
      const double phi_blur_ref = std::min(phi_blur_same, phi_blur_omp);
      const double s_marg_gain =
          ne_c * std::log(std::max(1e-30, phi_blur_ref) / std::max(1e-30, ev_c.phi_raw));
      if (!(s_marg_gain > cfg.bic_kappa * lne)) {
        continue;
      }
    }

    if (!found_valid || bic_gain > best_bic) {
      found_valid = true;
      best_bic = bic_gain;
      winner = {cd, cs, ce, ev_c};
      win_phi0_star = phi_0_star;
      win_dofs = dofs;
    }
  }

  res.phi_0_star = win_phi0_star;
  res.phi_best = found_valid ? winner.ev.phi_norm : raw_best_phi;
  res.bic_gain = found_valid ? best_bic : 0.0;
  res.accepted = found_valid;
  res.active_dofs = win_dofs;

  if (!found_valid) return res;

  // --------------------------------------------------------------------------
  // Step 4: Apply Accepted Alignment (Preserving X >= 0 in ObsWarp Mode!)
  // --------------------------------------------------------------------------
  res.delta_hat = winner.delta;
  res.psf_hat = winner.psf;
  res.stretch_hat = winner.stretch;

  const bool has_warp = (std::fabs(winner.delta) >= 1e-15 || std::fabs(winner.stretch) >= 1e-15);
  if (cfg.apply_warp_to_obs) {
    if (y_out != nullptr) {
      if (has_warp) {
        double di = 0.0, e1i = 0.0;
        inverse_affine_params(winner.delta, winner.stretch, di, e1i);
        warp_affine_colmajor(y_raw, n, 1ULL, di, e1i, cfg.interp_mode, y_out);
      } else if (y_out != y_raw) {
        std::memcpy(y_out, y_raw, static_cast<size_t>(n * sizeof(double)));
      }
      if (winner.psf < -1e-12) {
        const double sigma_emit = (-winner.psf) * (1.0 + winner.stretch);
        convolve_psf_colmajor(y_out, n, 1ULL, sigma_emit, cfg.voigt_eta, y_out);
      }
    }
    if (winner.psf > 1e-12) {
      res.x_modified = true;
      if (X_out != nullptr) {
        convolve_psf_colmajor(X_raw, n, p, winner.psf, cfg.voigt_eta, X_out);
      }
    } else {
      res.x_modified = false;
    }
    res.x_nonneg_preserved = true;
  } else {
    res.x_modified = has_warp || (winner.psf > 1e-12);
    if (X_out != nullptr) {
      if (winner.psf > 1e-12) {
        convolve_psf_colmajor(X_raw, n, p, winner.psf, cfg.voigt_eta, X_out);
        if (has_warp) {
          warp_affine_colmajor(X_out, n, p, winner.delta, winner.stretch, cfg.interp_mode, X_out);
        }
      } else if (has_warp) {
        warp_affine_colmajor(X_raw, n, p, winner.delta, winner.stretch, cfg.interp_mode, X_out);
      }
    }
    if (y_out != nullptr) {
      if (winner.psf < -1e-12) {
        convolve_psf_colmajor(y_raw, n, 1ULL, -winner.psf, cfg.voigt_eta, y_out);
      } else if (y_out != y_raw) {
        std::memcpy(y_out, y_raw, static_cast<size_t>(n * sizeof(double)));
      }
    }
    res.x_nonneg_preserved = (!has_warp) || (cfg.interp_mode == InterpMode::LINEAR_CLAMP);
  }

  // Update Satterthwaite n_eff for downstream EBIC UQ
  double ne_out = ne0 * winner.ev.neff_ratio;
  if (cfg.apply_warp_to_obs && has_warp && std::fabs(winner.stretch) < 1e-15) {
    const double sh = -winner.delta;
    const double f = sh - std::floor(sh);
    if (cfg.interp_mode == InterpMode::LINEAR_CLAMP) {
      const double w0 = 1.0 - f, w1 = f;
      const double r0 = w0 * w0 + w1 * w1, r1 = w0 * w1;
      ne_out = std::max(2.0, ne_out * (r0 * r0) / std::max(1e-30, r0 * r0 + 2.0 * r1 * r1));
    } else {
      double h[4];
      catmull_weights(f, h);
      const double r0 = dot_n(h, h, 4ULL);
      const double r1 = h[0] * h[1] + h[1] * h[2] + h[2] * h[3];
      const double r2 = h[0] * h[2] + h[1] * h[3];
      const double r3 = h[0] * h[3];
      const double tr2 = std::max(1e-30, r0 * r0 + 2.0 * (r1 * r1 + r2 * r2 + r3 * r3));
      ne_out = std::max(2.0, ne_out * (r0 * r0) / tr2);
    }
  }
  res.out_neff = std::max(2.0, ne_out);
  return res;
}

inline VarProPsfResult align_spectrum_varpro_psf(
    const double *X, uint64_t n, uint64_t p, const double *y,
    double *X_out, double *y_out,
    const VarProPsfConfig &cfg = VarProPsfConfig{}, const uint32_t *comp_id = nullptr) {
  return align_spectrum_varpro_psf_impl(
      X, n, p, y, nullptr, nullptr, nullptr, X_out, y_out, cfg, comp_id);
}

inline VarProPsfResult align_spectrum_varpro_psf_whitened(
    const double *X_raw, uint64_t n, uint64_t p, const double *y_raw,
    const double *X_w0, const double *y_w0, const BandedWhitener &U,
    double *X_out, double *y_out,
    const VarProPsfConfig &cfg = VarProPsfConfig{}, const uint32_t *comp_id = nullptr) {
  return align_spectrum_varpro_psf_impl(
      X_raw, n, p, y_raw, X_w0, y_w0, &U, X_out, y_out, cfg, comp_id);
}

}  // namespace bwen_varpro_psf

#endif  // BWEN_VARPRO_PSF_H
