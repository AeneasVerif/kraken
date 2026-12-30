#ifndef BWEN_FTIR_HARMONIZE_H
#define BWEN_FTIR_HARMONIZE_H

/*
 * bwen_ftir_harmonize.h - Strictly Downward Band-Limited FTIR Deapodization
 * and Reapodization Harmonizer (zero TCB, zero BWN1 wire changes).
 *
 * Key mathematical & architectural guarantees:
 *   - Exact orthonormal DCT-II (even-mirror symmetric Fourier transform, zero
 *     boundary step discontinuity, exact constant preservation H(1) = 1, exact
 *     associative deapodization H_lib * A_lib == A_common == H_obs * A_obs).
 *   - Provably strictly non-amplifying transfer ratio:
 *       0 <= H(x) = A_common(x) / A_src(x) <= 1   for all |x| <= L_tgt
 *       H(x) = 0                                  for all |x| >  L_tgt
 *     Guarantees spectral contraction ||H||_2 <= 1 (zero noise amplification).
 *   - Exact Polya-Fejer discrete positivity for Triangular (Bartlett) target:
 *       A_tri(u) = max(0, 1 - u) is convex decreasing => discrete DCT-II kernel
 *       is strictly nonnegative everywhere => restores X_harm >= 0 even from
 *       ringing Boxcar libraries and preserves Stage-1 Root OBBT.
 *   - Supports 6 standard FTIR apodizations on u = |x|/L in [0, 1]:
 *       Boxcar, Triangular (Bartlett), Happ-Genzel, Norton-Beer Medium,
 *       Norton-Beer Strong, and Gaussian (sigma_u = 1/3, truncated at L).
 *   - Exact Fourier noise-covariance propagation:
 *       R_harm = H_obs * R_in * H_obs^T = C_II^T diag(|H_obs|^2) C_II (white)
 *     plus O(n log n) exact regularized spectral GLS whitener.
 *   - Optical-depth warning helper (`high_od_warning` when max(y) >= 1.5 OD)
 *     guarding against Beer-Lambert transmittance nonlinearity.
 *   - Pure C++17, zero external dependencies, thread-safe (zero mutable globals).
 */

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <utility>
#include <vector>

namespace bwen_ftir_harmonize {

static constexpr double kPi = 3.141592653589793238462643383279502884;
static constexpr double kHighOdWarningThreshold = 1.5;

enum class ApodKind : uint32_t {
  BOXCAR = 0U,
  TRIANGULAR = 1U,
  HAPP_GENZEL = 2U,
  NB_MEDIUM = 3U,
  NB_STRONG = 4U,
  GAUSSIAN = 5U
};

struct HarmonizeApplyStats {
  bool high_od_warning = false;
  double max_y_od = 0.0;
};

inline bool check_high_od_warning(const double *y, uint64_t n,
                                  double threshold = kHighOdWarningThreshold,
                                  double *max_od_out = nullptr) {
  double max_v = 0.0;
  bool any_finite = false;
  if (y != nullptr) {
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (!std::isfinite(y[i])) continue;
      if (!any_finite || y[i] > max_v) {
        max_v = y[i];
        any_finite = true;
      }
    }
  }
  if (max_od_out != nullptr) *max_od_out = any_finite ? max_v : 0.0;
  return any_finite && (max_v >= threshold);
}

// Exact FTIR apodization weight A(u) for normalized OPD u = |x| / L >= 0.
inline double eval_apodization(ApodKind kind, double u) {
  if (!std::isfinite(u) || u < 0.0) return 0.0;
  if (u > 1.0) return 0.0;
  switch (kind) {
    case ApodKind::BOXCAR:
      return 1.0;
    case ApodKind::TRIANGULAR:
      return std::max(0.0, 1.0 - u);
    case ApodKind::HAPP_GENZEL:
      return 0.54 + 0.46 * std::cos(kPi * u);
    case ApodKind::NB_MEDIUM: {
      const double t = 1.0 - u * u;
      return 0.152442 - 0.136176 * t + 0.983734 * t * t;
    }
    case ApodKind::NB_STRONG: {
      const double t = 1.0 - u * u;
      const double t2 = t * t;
      return 0.045335 + 0.554883 * t2 + 0.399782 * t2 * t2;
    }
    case ApodKind::GAUSSIAN: {
      const double z = 3.0 * u;
      return std::exp(-0.5 * z * z);
    }
  }
  return 0.0;
}

// Compute maximum scaling factor gamma* in [0, 1] such that
//   A_tgt(u) <= A_src(gamma * u)   for all u in [0, 1].
inline double max_downward_gamma(ApodKind src, ApodKind tgt) {
  if (src == tgt) return 1.0;
  if (src == ApodKind::BOXCAR) return 1.0;
  if (src == ApodKind::TRIANGULAR && tgt != ApodKind::TRIANGULAR) {
    return 0.0;
  }

  auto check_gamma = [&](double gamma) -> bool {
    constexpr int kSamples = 2048;
    for (int i = 0; i <= kSamples; ++i) {
      const double u = static_cast<double>(i) / static_cast<double>(kSamples);
      const double a_t = eval_apodization(tgt, u);
      const double a_s = eval_apodization(src, gamma * u);
      if (a_t > a_s + 1e-12) return false;
    }
    return true;
  };

  if (check_gamma(1.0)) return 1.0;
  double lo = 0.0;
  double hi = 1.0;
  for (int it = 0; it < 48; ++it) {
    const double mid = 0.5 * (lo + hi);
    if (check_gamma(mid)) {
      lo = mid;
    } else {
      hi = mid;
    }
  }
  return std::max(0.0, lo * (1.0 - 1e-6));
}

// ============================================================================
// 1. Self-Contained O(n log n) Radix-2 + Bluestein Complex FFT & Orthonormal DCT-II
// ============================================================================

struct ComplexD {
  double re;
  double im;
};

inline ComplexD cmul(ComplexD a, ComplexD b) {
  return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}

inline ComplexD cadd(ComplexD a, ComplexD b) { return {a.re + b.re, a.im + b.im}; }
inline ComplexD csub(ComplexD a, ComplexD b) { return {a.re - b.re, a.im - b.im}; }

struct Radix2Plan {
  size_t m = 0U;
  std::vector<size_t> bitrev;
  std::vector<ComplexD> tw_fwd;

  void init(size_t m_pow2) {
    m = m_pow2;
    bitrev.assign(m, 0U);
    size_t logm = 0U;
    while ((static_cast<size_t>(1U) << logm) < m) ++logm;
    for (size_t i = 0U; i < m; ++i) {
      size_t r = 0U;
      size_t x = i;
      for (size_t b = 0U; b < logm; ++b) {
        r = (r << 1U) | (x & 1U);
        x >>= 1U;
      }
      bitrev[i] = r;
    }
    tw_fwd.resize(m / 2U);
    const double ang_step = -2.0 * kPi / static_cast<double>(m);
    for (size_t k = 0U; k < m / 2U; ++k) {
      const double a = ang_step * static_cast<double>(k);
      tw_fwd[k] = {std::cos(a), std::sin(a)};
    }
  }

  void transform(ComplexD *buf, bool inverse) const {
    if (m <= 1U) return;
    for (size_t i = 0U; i < m; ++i) {
      const size_t j = bitrev[i];
      if (i < j) std::swap(buf[i], buf[j]);
    }
    for (size_t len = 2U; len <= m; len <<= 1U) {
      const size_t half = len >> 1U;
      const size_t stride = m / len;
      for (size_t i = 0U; i < m; i += len) {
        for (size_t j = 0U; j < half; ++j) {
          ComplexD w = tw_fwd[j * stride];
          if (inverse) w.im = -w.im;
          const ComplexD u = buf[i + j];
          const ComplexD v = cmul(buf[i + j + half], w);
          buf[i + j] = cadd(u, v);
          buf[i + j + half] = csub(u, v);
        }
      }
    }
    if (inverse) {
      const double inv_m = 1.0 / static_cast<double>(m);
      for (size_t i = 0U; i < m; ++i) {
        buf[i].re *= inv_m;
        buf[i].im *= inv_m;
      }
    }
  }
};

struct Dct2Plan {
  size_t n = 0U;
  bool is_pow2 = false;
  Radix2Plan fft;
  std::vector<ComplexD> chirp;
  std::vector<ComplexD> chirp_fft;
  std::vector<ComplexD> dct_tw;
  std::vector<double> alpha;

  void init(size_t n_in) {
    n = n_in;
    if (n == 0U) return;
    is_pow2 = ((n & (n - 1U)) == 0U);
    if (is_pow2) {
      fft.init(n);
      chirp.clear();
      chirp_fft.clear();
    } else {
      size_t m = 1U;
      while (m < 2U * n - 1U) m <<= 1U;
      fft.init(m);
      chirp.resize(n);
      const uint64_t two_n = 2ULL * static_cast<uint64_t>(n);
      for (size_t k = 0U; k < n; ++k) {
        const uint64_t k2_mod = (static_cast<uint64_t>(k) * static_cast<uint64_t>(k)) % two_n;
        const double ang = -kPi * static_cast<double>(k2_mod) / static_cast<double>(n);
        chirp[k] = {std::cos(ang), std::sin(ang)};
      }
      chirp_fft.assign(m, {0.0, 0.0});
      chirp_fft[0] = {1.0, 0.0};
      for (size_t k = 1U; k < n; ++k) {
        const ComplexD c_conj = {chirp[k].re, -chirp[k].im};
        chirp_fft[k] = c_conj;
        chirp_fft[m - k] = c_conj;
      }
      fft.transform(chirp_fft.data(), false);
    }
    dct_tw.resize(n);
    alpha.resize(n);
    const double s0 = 1.0 / std::sqrt(static_cast<double>(n));
    const double sk = std::sqrt(2.0 / static_cast<double>(n));
    for (size_t k = 0U; k < n; ++k) {
      const double ang = -kPi * static_cast<double>(k) / (2.0 * static_cast<double>(n));
      dct_tw[k] = {std::cos(ang), std::sin(ang)};
      alpha[k] = (k == 0U) ? s0 : sk;
    }
  }

  void dft_forward(const ComplexD *in, ComplexD *out, std::vector<ComplexD> &ws) const {
    if (n == 0U) return;
    if (n == 1U) {
      out[0] = in[0];
      return;
    }
    if (is_pow2) {
      if (out != in) std::memcpy(out, in, n * sizeof(ComplexD));
      fft.transform(out, false);
      return;
    }
    const size_t m = fft.m;
    if (ws.size() < m) ws.resize(m);
    for (size_t k = 0U; k < n; ++k) ws[k] = cmul(in[k], chirp[k]);
    for (size_t k = n; k < m; ++k) ws[k] = {0.0, 0.0};
    fft.transform(ws.data(), false);
    for (size_t k = 0U; k < m; ++k) ws[k] = cmul(ws[k], chirp_fft[k]);
    fft.transform(ws.data(), true);
    for (size_t k = 0U; k < n; ++k) out[k] = cmul(ws[k], chirp[k]);
  }

  void dft_inverse_unnorm(const ComplexD *in, ComplexD *out,
                          std::vector<ComplexD> &ws, std::vector<ComplexD> &tmp) const {
    if (n == 0U) return;
    if (n == 1U) {
      out[0] = in[0];
      return;
    }
    if (tmp.size() < n) tmp.resize(n);
    for (size_t k = 0U; k < n; ++k) tmp[k] = {in[k].re, -in[k].im};
    dft_forward(tmp.data(), out, ws);
    for (size_t k = 0U; k < n; ++k) out[k].im = -out[k].im;
  }

  void dct2_one(const double *x, double *c,
                std::vector<ComplexD> &buf_a, std::vector<ComplexD> &buf_b,
                std::vector<ComplexD> &ws) const {
    if (n == 0U) return;
    if (n == 1U) {
      c[0] = x[0];
      return;
    }
    if (buf_a.size() < n) buf_a.resize(n);
    if (buf_b.size() < n) buf_b.resize(n);
    const size_t n_even = (n + 1U) / 2U;
    const size_t n_odd = n / 2U;
    for (size_t m = 0U; m < n_even; ++m) buf_a[m] = {x[2U * m], 0.0};
    for (size_t m = 0U; m < n_odd; ++m) buf_a[n - 1U - m] = {x[2U * m + 1U], 0.0};
    dft_forward(buf_a.data(), buf_b.data(), ws);
    for (size_t k = 0U; k < n; ++k) {
      const ComplexD v = buf_b[k];
      const ComplexD tw = dct_tw[k];
      c[k] = alpha[k] * (v.re * tw.re - v.im * tw.im);
    }
  }

  void idct2_one(const double *c, double *x,
                 std::vector<ComplexD> &buf_a, std::vector<ComplexD> &buf_b,
                 std::vector<ComplexD> &ws, std::vector<ComplexD> &tmp) const {
    if (n == 0U) return;
    if (n == 1U) {
      x[0] = c[0];
      return;
    }
    if (buf_a.size() < n) buf_a.resize(n);
    if (buf_b.size() < n) buf_b.resize(n);
    for (size_t k = 0U; k < n; ++k) {
      const double sc = alpha[k] * c[k];
      const ComplexD tw = dct_tw[k];
      buf_a[k] = {sc * tw.re, -sc * tw.im};
    }
    dft_inverse_unnorm(buf_a.data(), buf_b.data(), ws, tmp);
    const size_t n_even = (n + 1U) / 2U;
    const size_t n_odd = n / 2U;
    for (size_t m = 0U; m < n_even; ++m) x[2U * m] = buf_b[m].re;
    for (size_t m = 0U; m < n_odd; ++m) x[2U * m + 1U] = buf_b[n - 1U - m].re;
  }

  void filter_pair(const double *x1, const double *x2, const double *H,
                   double *y1, double *y2,
                   std::vector<ComplexD> &buf_a, std::vector<ComplexD> &buf_b,
                   std::vector<ComplexD> &ws, std::vector<ComplexD> &tmp,
                   std::vector<double> &c1, std::vector<double> &c2) const {
    if (n == 0U) return;
    if (n == 1U) {
      y1[0] = x1[0] * H[0];
      y2[0] = x2[0] * H[0];
      return;
    }
    if (buf_a.size() < n) buf_a.resize(n);
    if (buf_b.size() < n) buf_b.resize(n);
    if (c1.size() < n) c1.resize(n);
    if (c2.size() < n) c2.resize(n);

    const size_t n_even = (n + 1U) / 2U;
    const size_t n_odd = n / 2U;
    for (size_t m = 0U; m < n_even; ++m) buf_a[m] = {x1[2U * m], x2[2U * m]};
    for (size_t m = 0U; m < n_odd; ++m) buf_a[n - 1U - m] = {x1[2U * m + 1U], x2[2U * m + 1U]};
    dft_forward(buf_a.data(), buf_b.data(), ws);

    c1[0] = alpha[0] * buf_b[0].re * H[0];
    c2[0] = alpha[0] * buf_b[0].im * H[0];
    for (size_t k = 1U; k < n; ++k) {
      const ComplexD wk = buf_b[k];
      const ComplexD wnk = buf_b[n - k];
      const ComplexD v1 = {0.5 * (wk.re + wnk.re), 0.5 * (wk.im - wnk.im)};
      const ComplexD v2 = {0.5 * (wk.im + wnk.im), 0.5 * (-wk.re + wnk.re)};
      const ComplexD tw = dct_tw[k];
      const double ah = alpha[k] * H[k];
      c1[k] = ah * (v1.re * tw.re - v1.im * tw.im);
      c2[k] = ah * (v2.re * tw.re - v2.im * tw.im);
    }

    buf_a[0] = {alpha[0] * c1[0], alpha[0] * c2[0]};
    for (size_t k = 1U; k < n; ++k) {
      const size_t nk = n - k;
      const double sc1_k = 0.5 * alpha[k] * c1[k];
      const double sc1_nk = 0.5 * alpha[nk] * c1[nk];
      const double sc2_k = 0.5 * alpha[k] * c2[k];
      const double sc2_nk = 0.5 * alpha[nk] * c2[nk];
      const ComplexD twk = dct_tw[k];
      const ComplexD twnk = dct_tw[nk];
      const double u1_re = sc1_k * twk.re + sc1_nk * twnk.re;
      const double u1_im = -sc1_k * twk.im + sc1_nk * twnk.im;
      const double u2_re = sc2_k * twk.re + sc2_nk * twnk.re;
      const double u2_im = -sc2_k * twk.im + sc2_nk * twnk.im;
      buf_a[k] = {u1_re - u2_im, u1_im + u2_re};
    }
    dft_inverse_unnorm(buf_a.data(), buf_b.data(), ws, tmp);
    for (size_t m = 0U; m < n_even; ++m) {
      y1[2U * m] = buf_b[m].re;
      y2[2U * m] = buf_b[m].im;
    }
    for (size_t m = 0U; m < n_odd; ++m) {
      y1[2U * m + 1U] = buf_b[n - 1U - m].re;
      y2[2U * m + 1U] = buf_b[n - 1U - m].im;
    }
  }
};

// ============================================================================
// 2. Strictly Downward FTIR Harmonization Plan & Execution Engine
// ============================================================================

struct HarmonizePlan {
  uint64_t n = 0ULL;
  double dnu_cm1 = 0.0;
  double L_lib = 0.0;
  double L_obs = 0.0;
  double L_tgt = 0.0;
  double res_tgt_cm1 = 0.0;
  ApodKind apod_lib = ApodKind::BOXCAR;
  ApodKind apod_obs = ApodKind::BOXCAR;
  ApodKind apod_tgt = ApodKind::TRIANGULAR;
  bool used_min_envelope = false;

  std::vector<double> x_opd;
  std::vector<double> A_lib;
  std::vector<double> A_obs;
  std::vector<double> A_common;
  std::vector<double> H_lib;
  std::vector<double> H_obs;

  uint64_t passband_bins = 0ULL;
  double max_H_lib = 0.0;
  double max_H_obs = 0.0;
  double min_H_lib = 0.0;
  double min_H_obs = 0.0;
  double max_ils_mismatch = 0.0;
  double obs_noise_power_ratio = 1.0;
  double lib_pass_energy_ratio = 1.0;

  Dct2Plan dct;
  std::vector<double> C_sub;
};

inline HarmonizePlan design_downward_pair(
    uint64_t n, double dnu_cm1,
    double res_lib_cm1, ApodKind apod_lib,
    double res_obs_cm1, ApodKind apod_obs,
    ApodKind apod_tgt) {
  HarmonizePlan plan;
  plan.apod_lib = apod_lib;
  plan.apod_obs = apod_obs;
  plan.apod_tgt = apod_tgt;
  if (n == 0ULL || !std::isfinite(dnu_cm1) || !(dnu_cm1 > 0.0) ||
      !std::isfinite(res_lib_cm1) || !(res_lib_cm1 > 0.0) ||
      !std::isfinite(res_obs_cm1) || !(res_obs_cm1 > 0.0)) {
    return plan;
  }
  plan.n = n;
  plan.dnu_cm1 = dnu_cm1;

  plan.L_lib = 1.0 / res_lib_cm1;
  plan.L_obs = 1.0 / res_obs_cm1;
  const double L_min = std::min(plan.L_lib, plan.L_obs);

  const double g_lib = max_downward_gamma(apod_lib, apod_tgt);
  const double g_obs = max_downward_gamma(apod_obs, apod_tgt);
  if (g_lib > 0.5 && g_obs > 0.5) {
    plan.used_min_envelope = false;
    plan.L_tgt = std::min(g_lib * plan.L_lib, g_obs * plan.L_obs);
  } else {
    plan.used_min_envelope = true;
    plan.L_tgt = L_min;
  }
  plan.res_tgt_cm1 = 1.0 / std::max(1e-30, plan.L_tgt);

  const size_t ns = static_cast<size_t>(n);
  plan.x_opd.resize(ns, 0.0);
  plan.A_lib.resize(ns, 0.0);
  plan.A_obs.resize(ns, 0.0);
  plan.A_common.resize(ns, 0.0);
  plan.H_lib.resize(ns, 0.0);
  plan.H_obs.resize(ns, 0.0);

  const double inv_2ndnu = 1.0 / (2.0 * static_cast<double>(n) * dnu_cm1);
  double max_hl = 0.0, max_ho = 0.0;
  double min_hl = 1.0, min_ho = 1.0;
  double max_mis = 0.0;
  double sum_ho2 = 0.0;
  double sum_hl2 = 0.0;
  uint64_t k_act = 0ULL;

  for (size_t k = 0U; k < ns; ++k) {
    const double x = static_cast<double>(k) * inv_2ndnu;
    plan.x_opd[k] = x;
    const double al = eval_apodization(apod_lib, x / plan.L_lib);
    const double ao = eval_apodization(apod_obs, x / plan.L_obs);
    const double at = eval_apodization(apod_tgt, x / plan.L_tgt);
    plan.A_lib[k] = al;
    plan.A_obs[k] = ao;

    double ac = (x <= plan.L_tgt + 1e-15) ? std::min(std::min(al, ao), at) : 0.0;
    if (ac < 1e-15 || al <= 1e-12 || ao <= 1e-12) ac = 0.0;
    plan.A_common[k] = ac;

    const double hl = (ac > 0.0) ? std::min(1.0, std::max(0.0, ac / al)) : 0.0;
    const double ho = (ac > 0.0) ? std::min(1.0, std::max(0.0, ac / ao)) : 0.0;
    plan.H_lib[k] = hl;
    plan.H_obs[k] = ho;

    if (ac > 0.0) k_act = static_cast<uint64_t>(k) + 1ULL;
    max_hl = std::max(max_hl, hl);
    max_ho = std::max(max_ho, ho);
    min_hl = std::min(min_hl, hl);
    min_ho = std::min(min_ho, ho);
    max_mis = std::max(max_mis, std::fabs(hl * al - ho * ao));
    sum_ho2 += ho * ho;
    sum_hl2 += hl * hl;
  }

  plan.passband_bins = k_act;
  plan.max_H_lib = max_hl;
  plan.max_H_obs = max_ho;
  plan.min_H_lib = min_hl;
  plan.min_H_obs = min_ho;
  plan.max_ils_mismatch = max_mis;
  plan.obs_noise_power_ratio = sum_ho2 / static_cast<double>(n);
  plan.lib_pass_energy_ratio = sum_hl2 / static_cast<double>(n);

  plan.dct.init(ns);
  if (k_act > 0ULL && k_act <= 36ULL && 8ULL * k_act < n) {
    plan.C_sub.resize(static_cast<size_t>(k_act) * ns);
    for (uint64_t k = 0ULL; k < k_act; ++k) {
      const double ak = plan.dct.alpha[static_cast<size_t>(k)];
      const double coeff = kPi * static_cast<double>(k) / (2.0 * static_cast<double>(n));
      double *row = plan.C_sub.data() + static_cast<size_t>(k) * ns;
      for (size_t j = 0U; j < ns; ++j) {
        row[j] = ak * std::cos(coeff * (2.0 * static_cast<double>(j) + 1.0));
      }
    }
  }
  return plan;
}

inline void build_single_transfer(
    uint64_t n, double dnu_cm1,
    double res_src_cm1, ApodKind apod_src,
    double res_tgt_cm1, ApodKind apod_tgt,
    std::vector<double> &H_out, double *max_H_out = nullptr) {
  H_out.assign(static_cast<size_t>(n), 0.0);
  if (max_H_out != nullptr) *max_H_out = 0.0;
  if (n == 0ULL || !std::isfinite(dnu_cm1) || !(dnu_cm1 > 0.0) ||
      !std::isfinite(res_src_cm1) || !(res_src_cm1 > 0.0) ||
      !std::isfinite(res_tgt_cm1) || !(res_tgt_cm1 > 0.0)) {
    return;
  }
  const double L_src = 1.0 / res_src_cm1;
  const double L_tgt = std::min(1.0 / res_tgt_cm1, L_src);
  const double inv_2ndnu = 1.0 / (2.0 * static_cast<double>(n) * dnu_cm1);
  double mh = 0.0;
  for (uint64_t k = 0ULL; k < n; ++k) {
    const double x = static_cast<double>(k) * inv_2ndnu;
    const double as = eval_apodization(apod_src, x / L_src);
    const double at = (x <= L_tgt + 1e-15) ? eval_apodization(apod_tgt, x / L_tgt) : 0.0;
    const double ac = std::min(as, at);
    const double h = (ac > 1e-15 && as > 1e-12) ? std::min(1.0, std::max(0.0, ac / as)) : 0.0;
    H_out[static_cast<size_t>(k)] = h;
    if (h > mh) mh = h;
  }
  if (max_H_out != nullptr) *max_H_out = mh;
}

inline void apply_dct_multiplier_colmajor(
    const Dct2Plan &dct, const double *H,
    const double *C_sub_opt, uint64_t k_act_opt,
    const double *A, uint64_t n, uint64_t cols, double *out,
    bool force_fft = false) {
  if (n == 0ULL || cols == 0ULL || A == nullptr || out == nullptr || H == nullptr) return;
  const size_t ns = static_cast<size_t>(n);

  bool is_id = true;
  for (size_t k = 0U; k < ns; ++k) {
    if (std::fabs(H[k] - 1.0) > 1e-15) {
      is_id = false;
      break;
    }
  }
  if (is_id) {
    if (out != A) std::memcpy(out, A, static_cast<size_t>(n * cols * sizeof(double)));
    return;
  }

  if (!force_fft && C_sub_opt != nullptr && k_act_opt > 0ULL && k_act_opt <= 36ULL &&
      cols >= 4ULL) {
    const size_t ka = static_cast<size_t>(k_act_opt);
    bool zero_tail = true;
    for (size_t k = ka; k < ns; ++k) {
      if (std::fabs(H[k]) > 1e-15) {
        zero_tail = false;
        break;
      }
    }
    if (zero_tail) {
      constexpr uint64_t kBlk = 8ULL;
      std::vector<double> Z(ka * static_cast<size_t>(kBlk), 0.0);
      std::vector<double> Yblk(ns * static_cast<size_t>(kBlk), 0.0);
      for (uint64_t c0 = 0ULL; c0 < cols; c0 += kBlk) {
        const uint64_t nb = std::min(kBlk, cols - c0);
        for (size_t k = 0U; k < ka; ++k) {
          const double *crow = C_sub_opt + k * ns;
          const double hk = H[k];
          double *zrow = Z.data() + k * static_cast<size_t>(nb);
          for (uint64_t b = 0ULL; b < nb; ++b) {
            const double *acol = A + (c0 + b) * n;
            double acc = 0.0;
            for (size_t j = 0U; j < ns; ++j) acc += crow[j] * acol[j];
            zrow[b] = acc * hk;
          }
        }
        std::fill(Yblk.begin(), Yblk.begin() + static_cast<std::ptrdiff_t>(ns * nb), 0.0);
        for (size_t k = 0U; k < ka; ++k) {
          const double *crow = C_sub_opt + k * ns;
          const double *zrow = Z.data() + k * static_cast<size_t>(nb);
          for (uint64_t b = 0ULL; b < nb; ++b) {
            const double zkb = zrow[b];
            double *ycol = Yblk.data() + static_cast<size_t>(b) * ns;
            for (size_t j = 0U; j < ns; ++j) ycol[j] += zkb * crow[j];
          }
        }
        for (uint64_t b = 0ULL; b < nb; ++b) {
          std::memcpy(out + (c0 + b) * n, Yblk.data() + static_cast<size_t>(b) * ns,
                      ns * sizeof(double));
        }
      }
      return;
    }
  }

  std::vector<ComplexD> buf_a, buf_b, ws, tmp;
  std::vector<double> c1, c2;
  std::vector<double> y1_tmp, y2_tmp;
  if (A == out) {
    y1_tmp.resize(ns);
    y2_tmp.resize(ns);
  }
  uint64_t j = 0ULL;
  for (; j + 1ULL < cols; j += 2ULL) {
    const double *x1 = A + j * n;
    const double *x2 = A + (j + 1ULL) * n;
    double *d1 = (A == out) ? y1_tmp.data() : (out + j * n);
    double *d2 = (A == out) ? y2_tmp.data() : (out + (j + 1ULL) * n);
    dct.filter_pair(x1, x2, H, d1, d2, buf_a, buf_b, ws, tmp, c1, c2);
    if (A == out) {
      std::memcpy(out + j * n, y1_tmp.data(), ns * sizeof(double));
      std::memcpy(out + (j + 1ULL) * n, y2_tmp.data(), ns * sizeof(double));
    }
  }
  if (j < cols) {
    const double *x1 = A + j * n;
    double *d1 = (A == out) ? y1_tmp.data() : (out + j * n);
    if (c1.size() < ns) c1.resize(ns);
    dct.dct2_one(x1, c1.data(), buf_a, buf_b, ws);
    for (size_t k = 0U; k < ns; ++k) c1[k] *= H[k];
    dct.idct2_one(c1.data(), d1, buf_a, buf_b, ws, tmp);
    if (A == out) std::memcpy(out + j * n, y1_tmp.data(), ns * sizeof(double));
  }
}

// Apply a designed HarmonizePlan to library X (n x p col-major) and obs y (length n).
// Returns HarmonizeApplyStats with `high_od_warning` set when max(y_in) >= high_od_threshold.
inline HarmonizeApplyStats apply_harmonize_pair(
    const HarmonizePlan &plan,
    const double *X_in, uint64_t p, const double *y_in,
    double *X_out, double *y_out,
    bool force_fft = false,
    double high_od_threshold = kHighOdWarningThreshold) {
  HarmonizeApplyStats stats;
  if (plan.n == 0ULL) return stats;
  const size_t ns = static_cast<size_t>(plan.n);
  if (plan.H_lib.size() != ns || plan.H_obs.size() != ns || plan.dct.n != ns) return stats;
  if (y_in != nullptr) {
    stats.high_od_warning =
        check_high_od_warning(y_in, plan.n, high_od_threshold, &stats.max_y_od);
  }
  const double *csub = plan.C_sub.empty() ? nullptr : plan.C_sub.data();
  if (X_in != nullptr && X_out != nullptr && p > 0ULL) {
    apply_dct_multiplier_colmajor(
        plan.dct, plan.H_lib.data(), csub, plan.passband_bins,
        X_in, plan.n, p, X_out, force_fft);
  }
  if (y_in != nullptr && y_out != nullptr) {
    apply_dct_multiplier_colmajor(
        plan.dct, plan.H_obs.data(), csub, plan.passband_bins,
        y_in, plan.n, 1ULL, y_out, force_fft);
  }
  return stats;
}

inline void apply_ftir_ils_colmajor(
    const double *A_in, uint64_t n, uint64_t cols,
    double dnu_cm1, double res_cm1, ApodKind apod,
    double *out) {
  if (n == 0ULL || cols == 0ULL || A_in == nullptr || out == nullptr) return;
  if (!std::isfinite(dnu_cm1) || !(dnu_cm1 > 0.0) ||
      !std::isfinite(res_cm1) || !(res_cm1 > 0.0)) {
    if (out != A_in) {
      std::memcpy(out, A_in, static_cast<size_t>(n * cols * sizeof(double)));
    }
    return;
  }
  Dct2Plan dct;
  dct.init(static_cast<size_t>(n));
  std::vector<double> mult(static_cast<size_t>(n), 0.0);
  const double L = 1.0 / res_cm1;
  const double inv_2ndnu = 1.0 / (2.0 * static_cast<double>(n) * dnu_cm1);
  uint64_t k_act = 0ULL;
  for (uint64_t k = 0ULL; k < n; ++k) {
    const double x = static_cast<double>(k) * inv_2ndnu;
    const double w = eval_apodization(apod, x / L);
    mult[static_cast<size_t>(k)] = w;
    if (w > 1e-15) k_act = k + 1ULL;
  }
  std::vector<double> C_sub;
  if (k_act > 0ULL && k_act <= 36ULL && 8ULL * k_act < n && cols >= 4ULL) {
    C_sub.resize(static_cast<size_t>(k_act * n));
    for (uint64_t k = 0ULL; k < k_act; ++k) {
      const double ak = dct.alpha[static_cast<size_t>(k)];
      const double coeff = kPi * static_cast<double>(k) / (2.0 * static_cast<double>(n));
      double *row = C_sub.data() + static_cast<size_t>(k * n);
      for (uint64_t j = 0ULL; j < n; ++j) {
        row[j] = ak * std::cos(coeff * (2.0 * static_cast<double>(j) + 1.0));
      }
    }
  }
  apply_dct_multiplier_colmajor(
      dct, mult.data(), C_sub.empty() ? nullptr : C_sub.data(), k_act,
      A_in, n, cols, out, false);
}

// ============================================================================
// 3. Exact Fourier Noise-Covariance Propagation (R_harm = H_obs R_in H_obs^T)
// ============================================================================

inline void build_propagated_cov(
    const HarmonizePlan &plan,
    const double *R_in_opt,
    double *R_harm_out) {
  const uint64_t n = plan.n;
  if (n == 0ULL || R_harm_out == nullptr) return;
  const size_t ns = static_cast<size_t>(n);
  if (plan.H_obs.size() != ns || plan.A_common.size() != ns || plan.dct.n != ns) return;
  const double *csub = plan.C_sub.empty() ? nullptr : plan.C_sub.data();

  if (R_in_opt == nullptr) {
    std::vector<double> H2(ns, 0.0);
    for (size_t k = 0U; k < ns; ++k) H2[k] = plan.H_obs[k] * plan.H_obs[k];
    if (csub != nullptr && plan.passband_bins > 0ULL && plan.passband_bins <= 256ULL) {
      const size_t ka = static_cast<size_t>(plan.passband_bins);
      std::fill(R_harm_out, R_harm_out + ns * ns, 0.0);
      for (size_t k = 0U; k < ka; ++k) {
        const double h2k = H2[k];
        if (h2k <= 0.0) continue;
        const double *crow = csub + k * ns;
        for (size_t i = 0U; i < ns; ++i) {
          const double ci = h2k * crow[i];
          double *rrow = R_harm_out + i * ns;
          for (size_t j = 0U; j < ns; ++j) rrow[j] += ci * crow[j];
        }
      }
      return;
    }
    std::vector<double> eye(ns * ns, 0.0);
    for (size_t i = 0U; i < ns; ++i) eye[i * ns + i] = 1.0;
    apply_dct_multiplier_colmajor(plan.dct, H2.data(), nullptr, 0ULL, eye.data(), n, n, R_harm_out);
    return;
  }

  std::vector<double> M(ns * ns, 0.0);
  apply_dct_multiplier_colmajor(
      plan.dct, plan.H_obs.data(), csub, plan.passband_bins,
      R_in_opt, n, n, M.data());
  std::vector<double> Mt(ns * ns, 0.0);
  for (size_t i = 0U; i < ns; ++i) {
    for (size_t j = 0U; j < ns; ++j) {
      Mt[i * ns + j] = M[j * ns + i];
    }
  }
  apply_dct_multiplier_colmajor(
      plan.dct, plan.H_obs.data(), csub, plan.passband_bins,
      Mt.data(), n, n, R_harm_out);
  for (size_t i = 0U; i < ns; ++i) {
    for (size_t j = i + 1U; j < ns; ++j) {
      const double v = 0.5 * (R_harm_out[i * ns + j] + R_harm_out[j * ns + i]);
      R_harm_out[i * ns + j] = v;
      R_harm_out[j * ns + i] = v;
    }
  }
}

// Exact O(n log n) spectral GLS whitener for white input noise propagated through H_obs:
//   U_harm = C_II^T diag(1 / sqrt(max(H_obs[k]^2, tau_floor))) C_II
inline void apply_spectral_covprop_whitener_colmajor(
    const HarmonizePlan &plan,
    double tau_floor,
    const double *A_harm, uint64_t cols, double *out) {
  if (plan.n == 0ULL || cols == 0ULL || A_harm == nullptr || out == nullptr) return;
  const size_t ns = static_cast<size_t>(plan.n);
  if (plan.H_obs.size() != ns || plan.A_common.size() != ns || plan.dct.n != ns) return;
  const double tau = std::isfinite(tau_floor) ? std::max(1e-8, std::min(1.0, tau_floor)) : 1e-8;
  std::vector<double> W(ns, 0.0);
  for (size_t k = 0U; k < ns; ++k) {
    if (plan.A_common[k] > 0.0) {
      const double h2 = plan.H_obs[k] * plan.H_obs[k];
      W[k] = 1.0 / std::sqrt(std::max(h2, tau));
    } else {
      W[k] = 0.0;
    }
  }
  const double *csub = plan.C_sub.empty() ? nullptr : plan.C_sub.data();
  apply_dct_multiplier_colmajor(
      plan.dct, W.data(), csub, plan.passband_bins,
      A_harm, plan.n, cols, out, false);
}

}  // namespace bwen_ftir_harmonize

#endif  // BWEN_FTIR_HARMONIZE_H
