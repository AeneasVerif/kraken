#ifndef BWEN_INSTRUMENT_PSF_H
#define BWEN_INSTRUMENT_PSF_H

/*
 * bwen_instrument_psf.h - Load-Time Per-Instrument Calibrated PSF Pre-Convolver
 * (X -> H_inst * X) and Opt-In Multi-Width SOS1 Dictionary Augmentation.
 *
 * Key design properties:
 *   - Load-time amortized cost: O(n * p * R) once per instrument/library load,
 *     yielding zero per-query PSF alignment overhead at inference time.
 *   - Supports:
 *       (a) Stationary discrete kernels h[-R..R]: Gaussian, Pseudo-Voigt,
 *           Asymmetric Optical Coma (split-Gaussian + gamma coma wing, mode- or
 *           centroid-aligned), and measured calibration-lamp discrete taps.
 *       (b) Wavelength-varying banded operators H_inst[i, .] in compact CSR-like
 *           banded storage.
 *       (c) Opt-in discrete multi-width SOS1 dictionary builder duplicating
 *           columns across discrete widths sharing comp_id, with leak-free
 *           compound-preserving pre-screening when n_widths * p > max_aug_cols.
 *   - Strict nonnegativity preservation:
 *       H_inst[i, j] >= 0 and sum_j H_inst[i, j] == 1  ==>  X >= 0 implies
 *       H_inst * X >= 0 identically (preserving Stage-1 Root OBBT).
 *   - Zero Lean TCB LOC, zero BWN1/L0C1 wire format changes.
 *   - Pure C++17, thread-safe (zero mutable globals).
 */

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <map>
#include <utility>
#include <vector>

namespace bwen_instrument_psf {

static constexpr int kDefaultMaxRadius = 48;
static constexpr double kSqrt2Ln2 = 1.17741002251547469101;  // sqrt(2 * ln(2))
static constexpr uint64_t kDefaultMaxAugCols = 16384ULL;

inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
  return (v < lo) ? lo : ((v > hi) ? hi : v);
}

// ============================================================================
// 1. Core Operator Structures: StationaryPsf & BandedInstrumentPsf
// ============================================================================

struct BandedInstrumentPsf {
  uint64_t n = 0ULL;
  uint32_t max_row_len = 0U;
  bool identity_flag = true;
  std::vector<uint32_t> row_lo;
  std::vector<uint32_t> row_len;
  std::vector<uint64_t> row_off;
  std::vector<double> vals;

  bool empty() const { return n == 0ULL; }
  bool is_identity() const { return identity_flag; }
  uint64_t nnz() const { return static_cast<uint64_t>(vals.size()); }

  size_t memory_bytes() const {
    return row_lo.size() * sizeof(uint32_t) + row_len.size() * sizeof(uint32_t) +
           row_off.size() * sizeof(uint64_t) + vals.size() * sizeof(double);
  }

  bool is_valid(double sum_tol = 1e-11) const {
    if (n == 0ULL) return false;
    if (identity_flag) return true;
    if (row_lo.size() != static_cast<size_t>(n) ||
        row_len.size() != static_cast<size_t>(n) ||
        row_off.size() != static_cast<size_t>(n)) {
      return false;
    }
    const uint64_t total_vals = static_cast<uint64_t>(vals.size());
    for (uint64_t i = 0ULL; i < n; ++i) {
      const uint64_t lo = static_cast<uint64_t>(row_lo[static_cast<size_t>(i)]);
      const uint64_t len = static_cast<uint64_t>(row_len[static_cast<size_t>(i)]);
      const uint64_t off = row_off[static_cast<size_t>(i)];
      if (len == 0ULL || lo > n || len > n - lo || off > total_vals || len > total_vals - off) {
        return false;
      }
      double rsum = 0.0;
      for (uint64_t k = 0ULL; k < len; ++k) {
        const double w = vals[static_cast<size_t>(off + k)];
        if (!std::isfinite(w) || w < 0.0) return false;
        rsum += w;
      }
      if (std::fabs(rsum - 1.0) > sum_tol) return false;
    }
    return true;
  }
};

struct StationaryPsf {
  int radius = 0;               // R >= 0; kernel length == 2*R + 1
  std::vector<double> kernel;   // indexed by t + R for offset t in [-R, +R]
                                // Physical PSF sign: (H x)[i] = sum_{t=-R}^R kernel[t+R] * x[clamp(i-t, 0, n-1)]
                                // so an impulse delta(i0) maps to kernel[i - i0 + R].

  bool is_identity() const {
    if (radius <= 0 || kernel.size() <= 1U) return true;
    if (kernel.size() != static_cast<size_t>(2 * radius + 1)) return false;
    const double c = kernel[static_cast<size_t>(radius)];
    if (std::fabs(c - 1.0) > 1e-15) return false;
    for (size_t i = 0U; i < kernel.size(); ++i) {
      if (i == static_cast<size_t>(radius)) continue;
      if (std::fabs(kernel[i]) > 1e-15) return false;
    }
    return true;
  }

  bool is_valid(double sum_tol = 1e-11) const {
    if (radius < 0) return false;
    if (kernel.size() != static_cast<size_t>(2 * radius + 1)) return false;
    double s = 0.0;
    for (double v : kernel) {
      if (!std::isfinite(v) || v < 0.0) return false;
      s += v;
    }
    return std::fabs(s - 1.0) <= sum_tol;
  }

  double centroid() const {
    if (!is_valid()) return 0.0;
    double mu = 0.0;
    for (int t = -radius; t <= radius; ++t) {
      mu += static_cast<double>(t) * kernel[static_cast<size_t>(t + radius)];
    }
    return mu;
  }

  double rms_width() const {
    if (!is_valid()) return 0.0;
    const double mu = centroid();
    double v = 0.0;
    for (int t = -radius; t <= radius; ++t) {
      const double d = static_cast<double>(t) - mu;
      v += d * d * kernel[static_cast<size_t>(t + radius)];
    }
    return std::sqrt(std::max(0.0, v));
  }

  double skewness() const {
    if (!is_valid()) return 0.0;
    const double mu = centroid();
    const double sig = rms_width();
    if (!(sig > 1e-12)) return 0.0;
    double m3 = 0.0;
    for (int t = -radius; t <= radius; ++t) {
      const double d = (static_cast<double>(t) - mu) / sig;
      m3 += d * d * d * kernel[static_cast<size_t>(t + radius)];
    }
    return m3;
  }

  BandedInstrumentPsf to_banded(uint64_t n) const {
    BandedInstrumentPsf H;
    H.n = n;
    if (n == 0ULL || !is_valid() || is_identity() || n < 2ULL) {
      H.identity_flag = true;
      H.max_row_len = (n > 0ULL) ? 1U : 0U;
      return H;
    }
    H.identity_flag = false;
    H.row_lo.resize(static_cast<size_t>(n));
    H.row_len.resize(static_cast<size_t>(n));
    H.row_off.resize(static_cast<size_t>(n));
    const int64_t ni = static_cast<int64_t>(n);
    const int64_t ri = static_cast<int64_t>(radius);
    uint64_t total_nnz = 0ULL;
    uint32_t max_len = 0U;
    for (int64_t i = 0; i < ni; ++i) {
      const int64_t lo = std::max<int64_t>(0, i - ri);
      const int64_t hi = std::min<int64_t>(ni - 1, i + ri);
      const uint32_t len = static_cast<uint32_t>(hi - lo + 1);
      H.row_lo[static_cast<size_t>(i)] = static_cast<uint32_t>(lo);
      H.row_len[static_cast<size_t>(i)] = len;
      H.row_off[static_cast<size_t>(i)] = total_nnz;
      total_nnz += static_cast<uint64_t>(len);
      if (len > max_len) max_len = len;
    }
    H.max_row_len = max_len;
    H.vals.assign(static_cast<size_t>(total_nnz), 0.0);
    for (int64_t i = 0; i < ni; ++i) {
      const int64_t lo = static_cast<int64_t>(H.row_lo[static_cast<size_t>(i)]);
      const uint32_t len = H.row_len[static_cast<size_t>(i)];
      double *row_w = H.vals.data() + H.row_off[static_cast<size_t>(i)];
      for (int64_t t = -ri; t <= ri; ++t) {
        const int64_t col = clamp_i64(i - t, 0, ni - 1);
        row_w[static_cast<size_t>(col - lo)] += kernel[static_cast<size_t>(t + ri)];
      }
      double rsum = 0.0;
      for (uint32_t k = 0U; k < len; ++k) {
        row_w[k] = std::max(0.0, row_w[k]);
        rsum += row_w[k];
      }
      if (rsum > 0.0) {
        const double inv = 1.0 / rsum;
        for (uint32_t k = 0U; k < len; ++k) row_w[k] *= inv;
      } else {
        row_w[static_cast<size_t>(i - lo)] = 1.0;
      }
    }
    return H;
  }
};

// ============================================================================
// 2. Stationary PSF Kernel Builders (Gaussian, Voigt, Asymmetric Coma, Custom)
// ============================================================================

inline StationaryPsf make_identity_psf() {
  StationaryPsf p;
  p.radius = 0;
  p.kernel.assign(1U, 1.0);
  return p;
}

inline StationaryPsf make_gaussian_psf(double sigma, int max_radius = kDefaultMaxRadius) {
  if (!std::isfinite(sigma) || sigma < 0.0) {
    StationaryPsf bad;
    bad.radius = -1;
    return bad;
  }
  if (!(sigma > 1e-12) || max_radius <= 0) {
    return make_identity_psf();
  }
  const double max_r_d = static_cast<double>(max_radius);
  const double r_d = (sigma >= max_r_d)
                         ? max_r_d
                         : std::min(max_r_d, std::max(1.0, std::ceil(3.5 * sigma)));
  const int R = static_cast<int>(r_d);
  const int len = 2 * R + 1;
  StationaryPsf p;
  p.radius = R;
  p.kernel.assign(static_cast<size_t>(len), 0.0);
  const double inv_2s2 = 0.5 / (sigma * sigma);
  double z = 0.0;
  for (int t = -R; t <= R; ++t) {
    const double v = std::exp(-static_cast<double>(t * t) * inv_2s2);
    p.kernel[static_cast<size_t>(t + R)] = v;
    z += v;
  }
  if (!(z > 0.0)) return make_identity_psf();
  const double inv_z = 1.0 / z;
  for (int i = 0; i < len; ++i) p.kernel[static_cast<size_t>(i)] *= inv_z;
  return p;
}

inline StationaryPsf make_voigt_psf(double sigma, double voigt_eta,
                                    int max_radius = kDefaultMaxRadius) {
  if (!std::isfinite(sigma) || sigma < 0.0) {
    StationaryPsf bad;
    bad.radius = -1;
    return bad;
  }
  if (!(sigma > 1e-12) || max_radius <= 0) {
    return make_identity_psf();
  }
  const double eta = std::max(0.0, std::min(1.0, std::isfinite(voigt_eta) ? voigt_eta : 0.0));
  if (eta <= 1e-15) return make_gaussian_psf(sigma, max_radius);

  const double max_r_d = static_cast<double>(max_radius);
  const double r_d = (sigma >= max_r_d)
                         ? max_r_d
                         : std::min(max_r_d, std::max(1.0, std::ceil(3.5 * sigma)));
  const int R = static_cast<int>(r_d);
  const int len = 2 * R + 1;
  StationaryPsf p;
  p.radius = R;
  p.kernel.assign(static_cast<size_t>(len), 0.0);

  std::vector<double> kg(static_cast<size_t>(len), 0.0);
  std::vector<double> kl(static_cast<size_t>(len), 0.0);
  const double inv_2s2 = 0.5 / (sigma * sigma);
  const double gamma_l = sigma * kSqrt2Ln2;
  const double inv_gl2 = 1.0 / std::max(1e-30, gamma_l * gamma_l);
  double zg = 0.0;
  double zl = 0.0;
  for (int t = -R; t <= R; ++t) {
    const double t2 = static_cast<double>(t * t);
    const double vg = std::exp(-t2 * inv_2s2);
    const double vl = 1.0 / (1.0 + t2 * inv_gl2);
    kg[static_cast<size_t>(t + R)] = vg;
    kl[static_cast<size_t>(t + R)] = vl;
    zg += vg;
    zl += vl;
  }
  if (!(zg > 0.0) || !(zl > 0.0)) return make_identity_psf();
  double ztot = 0.0;
  for (int i = 0; i < len; ++i) {
    const double v = (1.0 - eta) * (kg[static_cast<size_t>(i)] / zg) +
                     eta * (kl[static_cast<size_t>(i)] / zl);
    p.kernel[static_cast<size_t>(i)] = std::max(0.0, v);
    ztot += p.kernel[static_cast<size_t>(i)];
  }
  if (!(ztot > 0.0)) return make_identity_psf();
  const double inv_tot = 1.0 / ztot;
  for (int i = 0; i < len; ++i) p.kernel[static_cast<size_t>(i)] *= inv_tot;
  return p;
}

inline StationaryPsf make_asymmetric_coma_psf(double sigma_left, double sigma_right,
                                              double coma_tail = 0.35,
                                              int coma_sign = 1,
                                              bool zero_centroid = false,
                                              int max_radius = kDefaultMaxRadius) {
  if (!std::isfinite(sigma_left) || sigma_left < 0.0 ||
      !std::isfinite(sigma_right) || sigma_right < 0.0 ||
      !std::isfinite(coma_tail) || coma_tail < 0.0) {
    StationaryPsf bad;
    bad.radius = -1;
    return bad;
  }
  const double sl = sigma_left;
  const double sr = sigma_right;
  const double ct = coma_tail;
  if (!(sl > 1e-12 || sr > 1e-12) || max_radius <= 0) {
    return make_identity_psf();
  }
  const double smax = std::max(sl, sr);
  const double max_r_d = static_cast<double>(max_radius);
  const double r_d = (smax >= max_r_d)
                         ? max_r_d
                         : std::min(max_r_d, std::max(2.0, std::ceil(4.2 * smax)));
  const int R = static_cast<int>(r_d);
  const int len = 2 * R + 1;
  const double dir = (coma_sign >= 0) ? 1.0 : -1.0;

  auto eval_raw = [&](double u) -> double {
    if (u <= 0.0) {
      if (!(sl > 1e-12)) return (std::fabs(u) < 1e-12) ? 1.0 : 0.0;
      const double z = u / sl;
      return std::exp(-0.5 * z * z);
    }
    double v = 0.0;
    if (sr > 1e-12) {
      const double z = u / sr;
      v += std::exp(-0.5 * z * z);
      if (ct > 0.0) {
        v += ct * z * std::exp(1.0 - z);
      }
    }
    return std::max(0.0, v);
  };

  auto fill_shifted = [&](double shift_u, std::vector<double> &ker) -> double {
    ker.assign(static_cast<size_t>(len), 0.0);
    double zsum = 0.0;
    for (int t = -R; t <= R; ++t) {
      const double u = dir * static_cast<double>(t) + shift_u;
      const double v = eval_raw(u);
      ker[static_cast<size_t>(t + R)] = v;
      zsum += v;
    }
    if (!(zsum > 0.0)) return 0.0;
    const double inv = 1.0 / zsum;
    double mu = 0.0;
    for (int t = -R; t <= R; ++t) {
      ker[static_cast<size_t>(t + R)] *= inv;
      mu += static_cast<double>(t) * ker[static_cast<size_t>(t + R)];
    }
    return mu;
  };

  StationaryPsf p;
  p.radius = R;
  double shift_u = 0.0;
  double mu = fill_shifted(shift_u, p.kernel);
  if (zero_centroid) {
    for (int it = 0; it < 4; ++it) {
      shift_u += dir * mu;
      mu = fill_shifted(shift_u, p.kernel);
    }
  }
  if (!p.is_valid()) return make_identity_psf();
  return p;
}

inline StationaryPsf make_discrete_psf(const double *raw_taps, uint64_t len,
                                       int64_t center_idx = -1,
                                       bool reject_negative = true) {
  StationaryPsf bad;
  bad.radius = -1;
  if (raw_taps == nullptr || len == 0ULL) return bad;
  const int64_t ctr = (center_idx >= 0) ? center_idx : static_cast<int64_t>(len / 2ULL);
  if (ctr < 0 || ctr >= static_cast<int64_t>(len)) return bad;
  const int64_t r_left = ctr;
  const int64_t r_right = static_cast<int64_t>(len) - 1 - ctr;
  const int64_t R = std::max(r_left, r_right);
  if (R > 1024) return bad;

  StationaryPsf p;
  p.radius = static_cast<int>(R);
  p.kernel.assign(static_cast<size_t>(2 * R + 1), 0.0);
  double zsum = 0.0;
  for (uint64_t i = 0ULL; i < len; ++i) {
    const double v = raw_taps[i];
    if (!std::isfinite(v)) return bad;
    if (v < 0.0) {
      if (reject_negative) return bad;
      continue;
    }
    const int64_t t = static_cast<int64_t>(i) - ctr;
    p.kernel[static_cast<size_t>(t + R)] = v;
    zsum += v;
  }
  if (!(zsum > 0.0)) return bad;
  const double inv = 1.0 / zsum;
  for (double &v : p.kernel) v *= inv;
  return p;
}

// ============================================================================
// 3. Wavelength-Varying Banded Instrument PSF Builders (H_inst[i, .])
// ============================================================================

inline BandedInstrumentPsf make_identity_banded_psf(uint64_t n) {
  BandedInstrumentPsf H;
  H.n = n;
  H.identity_flag = true;
  H.max_row_len = (n > 0ULL) ? 1U : 0U;
  return H;
}

inline BandedInstrumentPsf build_banded_from_row_kernels(
    uint64_t n, const std::vector<StationaryPsf> &row_psfs) {
  BandedInstrumentPsf H;
  H.n = n;
  if (n == 0ULL || row_psfs.size() != static_cast<size_t>(n)) {
    H.n = 0ULL;
    H.identity_flag = false;
    return H;
  }
  bool all_id = true;
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (!row_psfs[static_cast<size_t>(i)].is_valid()) {
      H.n = 0ULL;
      H.identity_flag = false;
      return H;
    }
    if (!row_psfs[static_cast<size_t>(i)].is_identity()) all_id = false;
  }
  if (all_id || n < 2ULL) {
    return make_identity_banded_psf(n);
  }

  H.identity_flag = false;
  H.row_lo.resize(static_cast<size_t>(n));
  H.row_len.resize(static_cast<size_t>(n));
  H.row_off.resize(static_cast<size_t>(n));
  const int64_t ni = static_cast<int64_t>(n);
  uint64_t total_nnz = 0ULL;
  uint32_t max_len = 0U;
  for (int64_t i = 0; i < ni; ++i) {
    const int64_t ri = static_cast<int64_t>(row_psfs[static_cast<size_t>(i)].radius);
    const int64_t lo = std::max<int64_t>(0, i - ri);
    const int64_t hi = std::min<int64_t>(ni - 1, i + ri);
    const uint32_t len = static_cast<uint32_t>(hi - lo + 1);
    H.row_lo[static_cast<size_t>(i)] = static_cast<uint32_t>(lo);
    H.row_len[static_cast<size_t>(i)] = len;
    H.row_off[static_cast<size_t>(i)] = total_nnz;
    total_nnz += static_cast<uint64_t>(len);
    if (len > max_len) max_len = len;
  }
  H.max_row_len = max_len;
  H.vals.assign(static_cast<size_t>(total_nnz), 0.0);

  for (int64_t i = 0; i < ni; ++i) {
    const StationaryPsf &rp = row_psfs[static_cast<size_t>(i)];
    const int64_t ri = static_cast<int64_t>(rp.radius);
    const int64_t lo = static_cast<int64_t>(H.row_lo[static_cast<size_t>(i)]);
    const uint32_t len = H.row_len[static_cast<size_t>(i)];
    double *row_w = H.vals.data() + H.row_off[static_cast<size_t>(i)];
    for (int64_t t = -ri; t <= ri; ++t) {
      const int64_t col = clamp_i64(i - t, 0, ni - 1);
      row_w[static_cast<size_t>(col - lo)] += rp.kernel[static_cast<size_t>(t + ri)];
    }
    double rsum = 0.0;
    for (uint32_t k = 0U; k < len; ++k) {
      row_w[k] = std::max(0.0, row_w[k]);
      rsum += row_w[k];
    }
    if (rsum > 0.0) {
      const double inv = 1.0 / rsum;
      for (uint32_t k = 0U; k < len; ++k) row_w[k] *= inv;
    } else {
      row_w[static_cast<size_t>(i - lo)] = 1.0;
    }
  }
  return H;
}

inline BandedInstrumentPsf make_wavelength_varying_gaussian_psf(
    uint64_t n, const double *sigma_per_bin, int max_radius = kDefaultMaxRadius) {
  if (n == 0ULL || sigma_per_bin == nullptr) return BandedInstrumentPsf{};
  std::vector<StationaryPsf> rows(static_cast<size_t>(n));
  for (uint64_t i = 0ULL; i < n; ++i) {
    rows[static_cast<size_t>(i)] = make_gaussian_psf(sigma_per_bin[i], max_radius);
  }
  return build_banded_from_row_kernels(n, rows);
}

inline BandedInstrumentPsf make_wavelength_varying_linear_gaussian_psf(
    uint64_t n, double sigma_start, double sigma_end, int max_radius = kDefaultMaxRadius) {
  if (n == 0ULL || !std::isfinite(sigma_start) || sigma_start < 0.0 ||
      !std::isfinite(sigma_end) || sigma_end < 0.0) {
    return BandedInstrumentPsf{};
  }
  std::vector<double> sigs(static_cast<size_t>(n), 0.0);
  const double denom = (n > 1ULL) ? static_cast<double>(n - 1ULL) : 1.0;
  for (uint64_t i = 0ULL; i < n; ++i) {
    const double frac = static_cast<double>(i) / denom;
    sigs[static_cast<size_t>(i)] = std::max(0.0, sigma_start + (sigma_end - sigma_start) * frac);
  }
  return make_wavelength_varying_gaussian_psf(n, sigs.data(), max_radius);
}

inline BandedInstrumentPsf make_wavelength_varying_voigt_psf(
    uint64_t n, const double *sigma_per_bin, const double *eta_per_bin,
    int max_radius = kDefaultMaxRadius) {
  if (n == 0ULL || sigma_per_bin == nullptr || eta_per_bin == nullptr) {
    return BandedInstrumentPsf{};
  }
  std::vector<StationaryPsf> rows(static_cast<size_t>(n));
  for (uint64_t i = 0ULL; i < n; ++i) {
    rows[static_cast<size_t>(i)] =
        make_voigt_psf(sigma_per_bin[i], eta_per_bin[i], max_radius);
  }
  return build_banded_from_row_kernels(n, rows);
}

inline BandedInstrumentPsf make_wavelength_varying_coma_psf(
    uint64_t n, const double *sigma_left_per_bin, const double *sigma_right_per_bin,
    const double *coma_tail_per_bin, int coma_sign = 1, bool zero_centroid = false,
    int max_radius = kDefaultMaxRadius) {
  if (n == 0ULL || sigma_left_per_bin == nullptr || sigma_right_per_bin == nullptr) {
    return BandedInstrumentPsf{};
  }
  std::vector<StationaryPsf> rows(static_cast<size_t>(n));
  for (uint64_t i = 0ULL; i < n; ++i) {
    const double ct = (coma_tail_per_bin != nullptr) ? coma_tail_per_bin[i] : 0.0;
    rows[static_cast<size_t>(i)] = make_asymmetric_coma_psf(
        sigma_left_per_bin[i], sigma_right_per_bin[i], ct, coma_sign, zero_centroid, max_radius);
  }
  return build_banded_from_row_kernels(n, rows);
}

// ============================================================================
// 4. Load-Time Library Convolvers (O(n * p * R), Strictly X >= 0 Preserving)
// ============================================================================

inline bool apply_stationary_colmajor(const StationaryPsf &psf, const double *X,
                                      uint64_t n, uint64_t p, double *X_out) {
  if (!psf.is_valid()) return false;
  if (n == 0ULL || p == 0ULL) return true;
  if (X == nullptr || X_out == nullptr) return false;

  if (psf.is_identity() || n < 2ULL) {
    if (X_out != X) {
      std::memcpy(X_out, X, static_cast<size_t>(n * p * sizeof(double)));
    }
    return true;
  }

  const int R = psf.radius;
  const int klen = 2 * R + 1;
  std::vector<double> k_rev(static_cast<size_t>(klen), 0.0);
  for (int u = 0; u < klen; ++u) {
    k_rev[static_cast<size_t>(u)] = psf.kernel[static_cast<size_t>(klen - 1 - u)];
  }

  const int64_t ni = static_cast<int64_t>(n);
  const int64_t ri = static_cast<int64_t>(R);
  const int64_t safe_lo = std::min<int64_t>(ri, ni);
  const int64_t safe_hi = std::max<int64_t>(safe_lo, ni - ri);
  const bool in_place = (X_out == X);
  std::vector<double> tmp;
  if (in_place) tmp.resize(static_cast<size_t>(n));

  for (uint64_t j = 0ULL; j < p; ++j) {
    const double *src = X + j * n;
    double *dst = in_place ? tmp.data() : (X_out + j * n);

    for (int64_t i = 0; i < safe_lo; ++i) {
      double acc = 0.0;
      for (int64_t t = -ri; t <= ri; ++t) {
        acc += psf.kernel[static_cast<size_t>(t + ri)] * src[clamp_i64(i - t, 0, ni - 1)];
      }
      dst[i] = acc;
    }
    for (int64_t i = safe_lo; i < safe_hi; ++i) {
      const double *sbase = src + (i - ri);
      double acc = 0.0;
      for (int u = 0; u < klen; ++u) {
        acc += k_rev[static_cast<size_t>(u)] * sbase[u];
      }
      dst[i] = acc;
    }
    for (int64_t i = safe_hi; i < ni; ++i) {
      double acc = 0.0;
      for (int64_t t = -ri; t <= ri; ++t) {
        acc += psf.kernel[static_cast<size_t>(t + ri)] * src[clamp_i64(i - t, 0, ni - 1)];
      }
      dst[i] = acc;
    }

    if (in_place) {
      std::memcpy(X_out + j * n, tmp.data(), static_cast<size_t>(n * sizeof(double)));
    }
  }
  return true;
}

inline bool apply_banded_colmajor(const BandedInstrumentPsf &H, const double *X,
                                  uint64_t n, uint64_t p, double *X_out) {
  if (H.n != n || !H.is_valid()) return false;
  if (n == 0ULL || p == 0ULL) return true;
  if (X == nullptr || X_out == nullptr) return false;

  if (H.is_identity()) {
    if (X_out != X) {
      std::memcpy(X_out, X, static_cast<size_t>(n * p * sizeof(double)));
    }
    return true;
  }

  const bool in_place = (X_out == X);
  std::vector<double> tmp;
  if (in_place) tmp.resize(static_cast<size_t>(n));
  const double *w_base = H.vals.data();

  for (uint64_t j = 0ULL; j < p; ++j) {
    const double *src = X + j * n;
    double *dst = in_place ? tmp.data() : (X_out + j * n);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const uint32_t lo = H.row_lo[static_cast<size_t>(i)];
      const uint32_t len = H.row_len[static_cast<size_t>(i)];
      const double *w = w_base + H.row_off[static_cast<size_t>(i)];
      const double *s = src + lo;
      double acc = 0.0;
      for (uint32_t k = 0U; k < len; ++k) {
        acc += w[k] * s[k];
      }
      dst[i] = acc;
    }
    if (in_place) {
      std::memcpy(X_out + j * n, tmp.data(), static_cast<size_t>(n * sizeof(double)));
    }
  }
  return true;
}

struct InstrumentPsfOperator {
  bool is_banded = false;
  StationaryPsf stationary = make_identity_psf();
  BandedInstrumentPsf banded;

  static InstrumentPsfOperator from_stationary(const StationaryPsf &s) {
    InstrumentPsfOperator op;
    op.is_banded = false;
    op.stationary = s;
    return op;
  }

  static InstrumentPsfOperator from_banded(const BandedInstrumentPsf &b) {
    InstrumentPsfOperator op;
    op.is_banded = true;
    op.banded = b;
    return op;
  }

  bool is_identity() const {
    return is_banded ? banded.is_identity() : stationary.is_identity();
  }

  bool is_valid() const {
    return is_banded ? banded.is_valid() : stationary.is_valid();
  }

  bool apply_colmajor(const double *X, uint64_t n, uint64_t p, double *X_out) const {
    return is_banded ? apply_banded_colmajor(banded, X, n, p, X_out)
                     : apply_stationary_colmajor(stationary, X, n, p, X_out);
  }
};

// ============================================================================
// 5. Opt-In Multi-Width SOS1 Dictionary Augmentation (Shared comp_id Copies)
//    Duplicates base columns across discrete PSF widths (default {0, 1.8, 3.6})
//    with identical comp_id so existing COMP_DISTINCT / SOS1 selects at most
//    one width per species. Automatically runs leak-free compound-preserving
//    pre-screening when n_widths * p > max_aug_cols (default 16,384).
// ============================================================================

struct MultiWidthSos1Config {
  std::vector<double> sigmas = {0.0, 1.8, 3.6};
  double voigt_eta = 0.0;
  uint64_t max_aug_cols = kDefaultMaxAugCols;
  uint64_t screen_base_cap = 1500ULL;
  bool dense_remap_comp_id = true;
};

struct MultiWidthSos1Library {
  bool ok = false;
  bool was_prescreened = false;
  uint64_t n = 0ULL;
  uint64_t p_base_kept = 0ULL;
  uint64_t n_widths = 0ULL;
  uint64_t p_aug = 0ULL;
  uint64_t n_unique_comps = 0ULL;
  std::vector<double> X_aug;           // col-major n x p_aug (strictly >= 0 if X_raw >= 0)
  std::vector<uint32_t> comp_id_aug;   // length p_aug (shared across width copies)
  std::vector<uint32_t> orig_col_idx;  // length p_aug (original column index in [0, p))
  std::vector<uint32_t> orig_comp_id;  // length p_aug (original compound ID before remap)
  std::vector<uint32_t> width_idx;     // length p_aug (width bucket in [0, n_widths))
};

inline MultiWidthSos1Library build_multi_width_sos1_library(
    const double *X_raw, uint64_t n, uint64_t p,
    const uint32_t *comp_id = nullptr,
    const double *y_screen = nullptr,
    const MultiWidthSos1Config &cfg = MultiWidthSos1Config{}) {
  MultiWidthSos1Library out;
  if (X_raw == nullptr || n == 0ULL || p == 0ULL || cfg.sigmas.empty()) return out;
  for (uint64_t k = 0ULL; k < n * p; ++k) {
    if (!std::isfinite(X_raw[k])) return out;
  }

  const uint64_t nw = static_cast<uint64_t>(cfg.sigmas.size());
  const uint64_t max_cols = std::max<uint64_t>(nw, cfg.max_aug_cols);
  std::vector<StationaryPsf> psfs(static_cast<size_t>(nw));
  for (uint64_t w = 0ULL; w < nw; ++w) {
    const double sig = cfg.sigmas[static_cast<size_t>(w)];
    if (!std::isfinite(sig) || sig < 0.0) return out;
    psfs[static_cast<size_t>(w)] = (std::isfinite(cfg.voigt_eta) && cfg.voigt_eta > 1e-15)
                                       ? make_voigt_psf(sig, cfg.voigt_eta)
                                       : make_gaussian_psf(sig);
    if (!psfs[static_cast<size_t>(w)].is_valid()) return out;
  }

  std::vector<uint32_t> keep_idx;
  if (p * nw > max_cols) {
    out.was_prescreened = true;
    const uint64_t cap_base = std::min<uint64_t>(
        p, std::min<uint64_t>(std::max<uint64_t>(1ULL, cfg.screen_base_cap), max_cols / nw));
    std::vector<double> scores(static_cast<size_t>(p), -1e300);

    bool y_ok = (y_screen != nullptr);
    if (y_ok) {
      for (uint64_t i = 0ULL; i < n; ++i) {
        if (!std::isfinite(y_screen[i])) {
          y_ok = false;
          break;
        }
      }
    }
    if (y_ok) {
      std::vector<std::vector<double>> y_blur(static_cast<size_t>(nw),
                                              std::vector<double>(static_cast<size_t>(n), 0.0));
      for (uint64_t w = 0ULL; w < nw; ++w) {
        if (!apply_stationary_colmajor(psfs[static_cast<size_t>(w)], y_screen, n, 1ULL,
                                       y_blur[static_cast<size_t>(w)].data())) {
          return out;
        }
      }
      for (uint64_t j = 0ULL; j < p; ++j) {
        const double *xj = X_raw + j * n;
        double n2 = 0.0;
        for (uint64_t i = 0ULL; i < n; ++i) n2 += xj[i] * xj[i];
        const double inv_n = 1.0 / std::max(1e-15, std::sqrt(n2));
        double best = -1e300;
        for (uint64_t w = 0ULL; w < nw; ++w) {
          const double *yw = y_blur[static_cast<size_t>(w)].data();
          double dot = 0.0;
          for (uint64_t i = 0ULL; i < n; ++i) dot += xj[i] * yw[i];
          const double cand_sc = dot * inv_n;
          if (std::isfinite(cand_sc) && cand_sc > best) best = cand_sc;
        }
        scores[static_cast<size_t>(j)] = std::isfinite(best) ? best : -1e300;
      }
    } else {
      for (uint64_t j = 0ULL; j < p; ++j) {
        const double *xj = X_raw + j * n;
        double n2 = 0.0;
        for (uint64_t i = 0ULL; i < n; ++i) n2 += xj[i] * xj[i];
        const double nrm = std::sqrt(n2);
        scores[static_cast<size_t>(j)] = std::isfinite(nrm) ? nrm : -1e300;
      }
    }

    for (double &sc : scores) {
      if (!std::isfinite(sc)) sc = -1e300;
    }

    std::vector<uint32_t> order(static_cast<size_t>(p));
    for (uint64_t j = 0ULL; j < p; ++j) order[static_cast<size_t>(j)] = static_cast<uint32_t>(j);
    std::sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
      if (scores[a] != scores[b]) return scores[a] > scores[b];
      return a < b;
    });

    // Pass 1: preserve top replicate of every unique compound first
    std::vector<uint8_t> chosen(static_cast<size_t>(p), 0U);
    std::map<uint32_t, bool> seen_comp;
    keep_idx.reserve(static_cast<size_t>(cap_base));
    for (uint32_t j : order) {
      const uint32_t cid = (comp_id != nullptr) ? comp_id[j] : j;
      if (seen_comp.find(cid) == seen_comp.end()) {
        seen_comp[cid] = true;
        chosen[j] = 1U;
        keep_idx.push_back(j);
        if (static_cast<uint64_t>(keep_idx.size()) >= cap_base) break;
      }
    }
    // Pass 2: fill remaining slots up to cap_base by highest multi-width correlation score
    if (static_cast<uint64_t>(keep_idx.size()) < cap_base) {
      for (uint32_t j : order) {
        if (!chosen[j]) {
          chosen[j] = 1U;
          keep_idx.push_back(j);
          if (static_cast<uint64_t>(keep_idx.size()) >= cap_base) break;
        }
      }
    }
    std::sort(keep_idx.begin(), keep_idx.end());
  } else {
    keep_idx.resize(static_cast<size_t>(p));
    for (uint64_t j = 0ULL; j < p; ++j) keep_idx[static_cast<size_t>(j)] = static_cast<uint32_t>(j);
  }

  const uint64_t p_sub = static_cast<uint64_t>(keep_idx.size());
  const uint64_t p_aug = p_sub * nw;
  std::vector<double> X_sub(static_cast<size_t>(n * p_sub));
  std::map<uint32_t, uint32_t> comp_remap;
  for (uint64_t k = 0ULL; k < p_sub; ++k) {
    const uint32_t orig_j = keep_idx[static_cast<size_t>(k)];
    std::memcpy(X_sub.data() + k * n, X_raw + static_cast<uint64_t>(orig_j) * n,
                static_cast<size_t>(n * sizeof(double)));
    const uint32_t raw_c = (comp_id != nullptr) ? comp_id[orig_j] : orig_j;
    comp_remap.emplace(raw_c, 0U);
  }
  uint32_t next_dense = 0U;
  for (auto &kv : comp_remap) kv.second = next_dense++;

  out.n = n;
  out.p_base_kept = p_sub;
  out.n_widths = nw;
  out.p_aug = p_aug;
  out.n_unique_comps = static_cast<uint64_t>(comp_remap.size());
  out.X_aug.resize(static_cast<size_t>(n * p_aug));
  out.comp_id_aug.resize(static_cast<size_t>(p_aug));
  out.orig_col_idx.resize(static_cast<size_t>(p_aug));
  out.orig_comp_id.resize(static_cast<size_t>(p_aug));
  out.width_idx.resize(static_cast<size_t>(p_aug));

  for (uint64_t w = 0ULL; w < nw; ++w) {
    double *dst_blk = out.X_aug.data() + w * p_sub * n;
    if (!apply_stationary_colmajor(psfs[static_cast<size_t>(w)], X_sub.data(), n, p_sub, dst_blk)) {
      return MultiWidthSos1Library{};
    }
    for (uint64_t k = 0ULL; k < p_sub; ++k) {
      const uint64_t dst_col = w * p_sub + k;
      const uint32_t orig_j = keep_idx[static_cast<size_t>(k)];
      const uint32_t raw_c = (comp_id != nullptr) ? comp_id[orig_j] : orig_j;
      out.orig_col_idx[static_cast<size_t>(dst_col)] = orig_j;
      out.orig_comp_id[static_cast<size_t>(dst_col)] = raw_c;
      out.comp_id_aug[static_cast<size_t>(dst_col)] =
          cfg.dense_remap_comp_id ? comp_remap[raw_c] : raw_c;
      out.width_idx[static_cast<size_t>(dst_col)] = static_cast<uint32_t>(w);
    }
  }
  out.ok = true;
  return out;
}

}  // namespace bwen_instrument_psf

#endif  // BWEN_INSTRUMENT_PSF_H
