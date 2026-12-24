#ifndef BWEN_VARPRO_EMSC_H
#define BWEN_VARPRO_EMSC_H

/*
 * bwen_varpro_emsc.h - Opt-In Non-Additive Physics Pre-Conditioner:
 *   - Stray-Light / Detector-Floor VarPro (alpha in [0, 0.05]) with physical
 *     optical-depth guard (`min_od_for_stray_light = 1.2` OD default):
 *       Forward:  A_obs = -log10((1 - alpha) * 10^{-A_true} + alpha)
 *       Inverse:  A_corr(alpha) = -log10(max(eps, (10^{-A_obs} - alpha) / (1 - alpha)))
 *       Jacobian: sigma_corr[i] = sigma[i] / max(0.4, 1 - alpha * 10^{A_obs[i]})  (2.5x cap)
 *       Gate:     1-DOF same-support BIC gate in fixed observation metric.
 *   - Multiplicative EMSC-VarPro (m(lam) = 1 + g1*P1 + g2*P2 in [0.5, 2.0]):
 *       Forward:  y(lam) ~= m(lam) * (X beta)(lam) + b(lam)
 *       Fold:     y_out[i] = y[i] / m(lam_i), sigma_out[i] = sigma[i] / m(lam_i)
 *       Gate:     2-DOF same-support BIC gate (3-DOF nested selector when joint).
 *
 * Key architectural properties:
 *   - Zero Lean TCB LOC, zero BWN1 wire format changes, zero L0C1 checker changes.
 *   - Takes `const double *X` (100% read-only; preserves X >= 0 for Root OBBT).
 *   - Opt-in (`enable_stray_light = false`, `enable_emsc = false` by default).
 *   - Pure C++17, thread-safe (zero mutable globals).
 */

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <utility>
#include <vector>

namespace bwen_varpro_emsc {

struct VarProEmscConfig {
  bool enable_stray_light = false;  // strictly opt-in by default
  bool enable_emsc = false;         // strictly opt-in by default
  double min_od_for_stray_light = 1.2;  // physical OD guard: skip stray-light when max(y) < 1.2 OD
  double alpha_max = 0.05;
  double alpha_deadzone = 0.001;
  double eps_floor = 1e-4;          // safe transmittance clamp (A_cap = 4.0 OD)
  double jac_min_denom = 0.4;       // exact 2.5x capped Jacobian WLS (1 / 0.4 = 2.5)
  double m_min = 0.5;
  double m_max = 2.0;
  double emsc_deadzone = 0.03;      // require >= 3% peak envelope deviation
  double rho = 1e-4;
  double bic_kappa = 2.2;
  double n_eff = 0.0;               // <= 0 -> auto use n
  uint64_t k_target = 5ULL;
  uint64_t max_subspace = 32ULL;    // reduced <= 32-col subspace
  bool use_bartlett_dof = true;     // guards correlated mismatch against overfitting
};

struct VarProEmscResult {
  double alpha_hat = 0.0;
  double alpha_raw_best = 0.0;
  double stray_bic_gain = 0.0;
  bool stray_accepted = false;
  bool stray_skipped_low_od = false;
  double max_y_od = 0.0;
  uint64_t n_clamped_channels = 0ULL;

  double gamma1_hat = 0.0;
  double gamma2_hat = 0.0;
  double gamma1_raw_best = 0.0;
  double gamma2_raw_best = 0.0;
  double emsc_m_min = 1.0;
  double emsc_m_max = 1.0;
  double emsc_bic_gain = 0.0;
  bool emsc_accepted = false;

  double phi_0_star = 0.0;
  double phi_best = 0.0;
  double joint_bic_gain = 0.0;
  double out_neff = 0.0;
  bool accepted = false;
};

namespace detail {

inline double clamp_d(double v, double lo, double hi) {
  return (v < lo) ? lo : ((v > hi) ? hi : v);
}

inline void sanitize_emsc_bounds(double m_min, double m_max,
                                 double &m_min_eff, double &m_max_eff) {
  m_min_eff = std::isfinite(m_min) ? clamp_d(m_min, 0.05, 0.99) : 0.5;
  m_max_eff = std::isfinite(m_max) ? std::max(1.01, m_max) : 2.0;
}

inline double dot_n(const double *a, const double *b, uint64_t n) {
  double s = 0.0;
  for (uint64_t i = 0; i < n; ++i) s += a[i] * b[i];
  return s;
}

inline double median_pos(const double *v, uint64_t n) {
  if (v == nullptr || n == 0ULL) return 1.0;
  std::vector<double> tmp;
  tmp.reserve(static_cast<size_t>(n));
  for (uint64_t i = 0ULL; i < n; ++i) {
    if (std::isfinite(v[i]) && v[i] > 0.0) tmp.push_back(v[i]);
  }
  if (tmp.empty()) return 1.0;
  const size_t sz = tmp.size();
  const size_t mid = sz / 2U;
  std::nth_element(tmp.begin(), tmp.begin() + static_cast<std::ptrdiff_t>(mid), tmp.end());
  double med = tmp[mid];
  if ((sz & 1U) == 0U && mid > 0U) {
    const double lo_m = *std::max_element(tmp.begin(), tmp.begin() + static_cast<std::ptrdiff_t>(mid));
    med = 0.5 * (lo_m + med);
  }
  return std::max(1e-15, med);
}

inline double bartlett_neff(const double *r, uint64_t n) {
  const double kMinNeff = 2.0;
  if (r == nullptr || n == 0ULL) return kMinNeff;
  if (n < 6ULL) return std::max(kMinNeff, static_cast<double>(n));
  double mean = 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    if (!std::isfinite(r[i])) return static_cast<double>(n);
    mean += r[i];
  }
  mean /= static_cast<double>(n);
  double c0 = 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    const double d = r[i] - mean;
    c0 += d * d;
  }
  if (!(c0 > 1e-24)) return static_cast<double>(n);
  const uint64_t l_cap = std::min<uint64_t>(n - 1ULL, std::max<uint64_t>(16ULL, n / 2ULL));
  double tau = 1.0;
  for (uint64_t lag = 1ULL; lag <= l_cap; ++lag) {
    double cl = 0.0;
    for (uint64_t i = 0; i + lag < n; ++i) {
      cl += (r[i] - mean) * (r[i + lag] - mean);
    }
    if (!(cl > 0.0)) break;
    tau += 2.0 * (1.0 - static_cast<double>(lag) / static_cast<double>(n)) * (cl / c0);
  }
  return clamp_d(static_cast<double>(n) / std::max(1.0, tau), 4.0, static_cast<double>(n));
}

inline void build_legendre_p1_p2(const double *grid, uint64_t n,
                                 std::vector<double> &p1,
                                 std::vector<double> &p2) {
  p1.resize(static_cast<size_t>(n), 0.0);
  p2.resize(static_cast<size_t>(n), 0.0);
  if (n == 0ULL) return;
  if (n == 1ULL) {
    p1[0] = 0.0;
    p2[0] = -0.5;
    return;
  }
  bool use_grid = (grid != nullptr);
  double g_lo = 0.0, g_hi = 0.0;
  if (use_grid) {
    g_lo = grid[0];
    g_hi = grid[0];
    for (uint64_t i = 0; i < n; ++i) {
      if (!std::isfinite(grid[i])) {
        use_grid = false;
        break;
      }
      if (grid[i] < g_lo) g_lo = grid[i];
      if (grid[i] > g_hi) g_hi = grid[i];
    }
    if (!(g_hi - g_lo > 1e-15)) use_grid = false;
  }
  const double inv_span = use_grid ? (2.0 / (g_hi - g_lo)) : (2.0 / static_cast<double>(n - 1ULL));
  for (uint64_t i = 0; i < n; ++i) {
    const double u = use_grid ? clamp_d((grid[i] - g_lo) * inv_span - 1.0, -1.0, 1.0)
                              : clamp_d(static_cast<double>(i) * inv_span - 1.0, -1.0, 1.0);
    p1[static_cast<size_t>(i)] = u;
    p2[static_cast<size_t>(i)] = 0.5 * (3.0 * u * u - 1.0);
  }
}

inline void eval_envelope_extrema(double g1, double g2, double &m_lo, double &m_hi) {
  const double m_m1 = 1.0 - g1 + g2;
  const double m_p1 = 1.0 + g1 + g2;
  m_lo = std::min(m_m1, m_p1);
  m_hi = std::max(m_m1, m_p1);
  if (std::fabs(g2) > 1e-15) {
    const double u_star = -g1 / (3.0 * g2);
    if (u_star > -1.0 && u_star < 1.0) {
      const double m_st = 1.0 + g1 * u_star + 0.5 * g2 * (3.0 * u_star * u_star - 1.0);
      if (m_st < m_lo) m_lo = m_st;
      if (m_st > m_hi) m_hi = m_st;
    }
  }
}

inline void project_gamma_radial(double &g1, double &g2, double m_min, double m_max) {
  double m_lo = 1.0, m_hi = 1.0;
  eval_envelope_extrema(g1, g2, m_lo, m_hi);
  double t = 1.0;
  if (m_lo < m_min) {
    const double d_lo = m_lo - 1.0;
    if (d_lo < -1e-15) t = std::min(t, (m_min - 1.0) / d_lo);
  }
  if (m_hi > m_max) {
    const double d_hi = m_hi - 1.0;
    if (d_hi > 1e-15) t = std::min(t, (m_max - 1.0) / d_hi);
  }
  t = clamp_d(t, 0.0, 1.0);
  g1 *= t;
  g2 *= t;
}

inline void project_gamma_convex(double &g1, double &g2, double m_min, double m_max) {
  auto proj_at_u = [&](double u) {
    const double a1 = u;
    const double a2 = 0.5 * (3.0 * u * u - 1.0);
    const double norm2 = a1 * a1 + a2 * a2;
    if (!(norm2 > 1e-18)) return;
    const double val = 1.0 + g1 * a1 + g2 * a2;
    if (val < m_min) {
      const double step = (m_min - val) / norm2;
      g1 += step * a1;
      g2 += step * a2;
    } else if (val > m_max) {
      const double step = (m_max - val) / norm2;
      g1 += step * a1;
      g2 += step * a2;
    }
  };
  for (int it = 0; it < 8; ++it) {
    proj_at_u(-1.0);
    proj_at_u(1.0);
    proj_at_u(0.0);
    if (std::fabs(g2) > 1e-15) {
      const double u_st = -g1 / (3.0 * g2);
      if (u_st > -1.0 && u_st < 1.0) proj_at_u(u_st);
    }
  }
  project_gamma_radial(g1, g2, m_min, m_max);
}

inline void solve_emsc_gamma_2d_qp(const double *r0, const double *v1, const double *v2,
                                   uint64_t n, double m_min, double m_max,
                                   double ridge, double &g1_out, double &g2_out) {
  const double h11 = dot_n(v1, v1, n) + ridge;
  const double h12 = dot_n(v1, v2, n);
  const double h22 = dot_n(v2, v2, n) + ridge;
  const double b1 = dot_n(v1, r0, n);
  const double b2 = dot_n(v2, r0, n);
  const double det = h11 * h22 - h12 * h12;
  if (!(det > 1e-30) || !std::isfinite(det)) {
    g1_out = 0.0;
    g2_out = 0.0;
    return;
  }
  double g1 = (h22 * b1 - h12 * b2) / det;
  double g2 = (-h12 * b1 + h11 * b2) / det;
  if (!std::isfinite(g1) || !std::isfinite(g2)) {
    g1_out = 0.0;
    g2_out = 0.0;
    return;
  }
  double m_lo = 1.0, m_hi = 1.0;
  eval_envelope_extrema(g1, g2, m_lo, m_hi);
  if (m_lo >= m_min && m_hi <= m_max) {
    g1_out = g1;
    g2_out = g2;
    return;
  }
  const double tr = h11 + h22;
  const double disc = std::sqrt(std::max(0.0, (h11 - h22) * (h11 - h22) + 4.0 * h12 * h12));
  const double L_max = std::max(1e-18, 0.5 * (tr + disc));
  const double step = 1.0 / L_max;

  project_gamma_radial(g1, g2, m_min, m_max);
  auto q_obj = [&](double x1, double x2) {
    return 0.5 * (h11 * x1 * x1 + 2.0 * h12 * x1 * x2 + h22 * x2 * x2) - (b1 * x1 + b2 * x2);
  };
  double best_g1 = g1, best_g2 = g2, best_q = q_obj(g1, g2);
  if (0.0 < best_q) {
    best_g1 = 0.0; best_g2 = 0.0; best_q = 0.0;
  }
  for (int it = 0; it < 48; ++it) {
    const double grad1 = h11 * g1 + h12 * g2 - b1;
    const double grad2 = h12 * g1 + h22 * g2 - b2;
    double n1 = g1 - step * grad1;
    double n2 = g2 - step * grad2;
    project_gamma_convex(n1, n2, m_min, m_max);
    const double qn = q_obj(n1, n2);
    if (qn < best_q) {
      best_q = qn;
      best_g1 = n1;
      best_g2 = n2;
    }
    const double dg = std::fabs(n1 - g1) + std::fabs(n2 - g2);
    g1 = n1;
    g2 = n2;
    if (dg < 1e-12) break;
  }
  project_gamma_radial(best_g1, best_g2, m_min, m_max);
  g1_out = best_g1;
  g2_out = best_g2;
}

inline double solve_small_nnls(const double *W, uint64_t n,
                               const std::vector<uint32_t> &supp,
                               const double *y, double rho,
                               std::vector<double> &u_out,
                               std::vector<double> *r_out = nullptr) {
  const size_t m = supp.size();
  u_out.assign(m, 0.0);
  if (m == 0U) {
    if (r_out != nullptr) r_out->assign(y, y + n);
    return 0.5 * dot_n(y, y, n);
  }
  std::vector<double> G(m * m, 0.0), b(m, 0.0);
  for (size_t a = 0; a < m; ++a) {
    const double *wa = W + static_cast<uint64_t>(supp[a]) * n;
    b[a] = dot_n(wa, y, n);
    for (size_t c = a; c < m; ++c) {
      G[a * m + c] = G[c * m + a] = dot_n(wa, W + static_cast<uint64_t>(supp[c]) * n, n);
    }
    G[a * m + a] += std::max(1e-12, rho);
  }
  bool exact_ok = false;
  {
    std::vector<double> L(m * m, 0.0), z(m, 0.0), sol(m, 0.0);
    bool chol_ok = true;
    for (size_t i = 0; i < m; ++i) {
      for (size_t j = 0; j <= i; ++j) {
        double s = G[i * m + j];
        for (size_t k = 0; k < j; ++k) s -= L[i * m + k] * L[j * m + k];
        if (i == j) {
          if (!(s > 1e-18)) { chol_ok = false; break; }
          L[i * m + j] = std::sqrt(s);
        } else {
          L[i * m + j] = s / L[j * m + j];
        }
      }
      if (!chol_ok) break;
    }
    if (chol_ok) {
      for (size_t i = 0; i < m; ++i) {
        double s = b[i];
        for (size_t k = 0; k < i; ++k) s -= L[i * m + k] * z[k];
        z[i] = s / L[i * m + i];
      }
      bool all_nonneg = true;
      for (size_t ii = m; ii > 0; --ii) {
        const size_t i = ii - 1;
        double s = z[i];
        for (size_t k = i + 1; k < m; ++k) s -= L[k * m + i] * sol[k];
        sol[i] = s / L[i * m + i];
        if (!(sol[i] >= 0.0) || !std::isfinite(sol[i])) all_nonneg = false;
      }
      if (all_nonneg) {
        u_out = sol;
        exact_ok = true;
      }
    }
  }
  if (!exact_ok) {
    for (int it = 0; it < 200; ++it) {
      double max_du = 0.0;
      for (size_t a = 0; a < m; ++a) {
        double rhs = b[a];
        for (size_t c = 0; c < m; ++c) {
          if (c != a) rhs -= G[a * m + c] * u_out[c];
        }
        const double un = std::max(0.0, rhs / std::max(1e-30, G[a * m + a]));
        max_du = std::max(max_du, std::fabs(un - u_out[a]));
        u_out[a] = un;
      }
      if (max_du <= 1e-13) break;
    }
  }

  if (r_out != nullptr) r_out->resize(static_cast<size_t>(n));
  double r2 = 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    double fit = 0.0;
    for (size_t a = 0; a < m; ++a) {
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

struct OmpFit {
  double obj = 0.0;
  std::vector<uint32_t> supp;
  std::vector<double> vals;
};

inline OmpFit eval_omp_subspace(const double *W, uint64_t n, uint64_t s,
                                const double *y, const uint32_t *comp_s,
                                uint64_t K, double rho, bool polish,
                                const double *cn_inv_pre = nullptr) {
  OmpFit out;
  std::vector<double> cn_inv_local;
  const double *cn_inv = cn_inv_pre;
  if (cn_inv == nullptr) {
    cn_inv_local.resize(static_cast<size_t>(s), 0.0);
    for (uint64_t j = 0; j < s; ++j) {
      cn_inv_local[static_cast<size_t>(j)] =
          1.0 / std::max(1e-15, std::sqrt(dot_n(W + j * n, W + j * n, n)));
    }
    cn_inv = cn_inv_local.data();
  }
  std::vector<double> r(y, y + n);
  out.obj = 0.5 * dot_n(y, y, n);
  const uint64_t k_lim = std::min(K, s);
  for (uint64_t st = 0; st < k_lim; ++st) {
    double best_sc = 0.0;
    uint32_t best_j = 0U;
    for (uint32_t j = 0; j < s; ++j) {
      if (has_comp_clash(out.supp, j, comp_s)) continue;
      const double sc = dot_n(W + static_cast<uint64_t>(j) * n, r.data(), n) * cn_inv[j];
      if (sc > best_sc) {
        best_sc = sc;
        best_j = j;
      }
    }
    if (!(best_sc > 0.0)) break;
    out.supp.push_back(best_j);
    out.obj = solve_small_nnls(W, n, out.supp, y, rho, out.vals, &r);
  }
  if (polish && !out.supp.empty() && s > out.supp.size()) {
    std::vector<double> u_tmp;
    for (int sw = 0; sw < 2; ++sw) {
      bool imp = false;
      for (size_t sl = 0; sl < out.supp.size(); ++sl) {
        std::vector<uint32_t> oth;
        oth.reserve(out.supp.size() - 1U);
        for (size_t q = 0; q < out.supp.size(); ++q) {
          if (q != sl) oth.push_back(out.supp[q]);
        }
        solve_small_nnls(W, n, oth, y, rho, u_tmp, &r);
        std::vector<std::pair<double, uint32_t>> cands;
        cands.reserve(static_cast<size_t>(s));
        for (uint32_t j = 0; j < s; ++j) {
          if (j == out.supp[sl] || has_comp_clash(oth, j, comp_s)) continue;
          const double sc = dot_n(W + static_cast<uint64_t>(j) * n, r.data(), n) * cn_inv[j];
          if (sc > 0.0) cands.emplace_back(sc, j);
        }
        const size_t n_try = std::min<size_t>(cands.size(), 24U);
        if (n_try < cands.size()) {
          std::nth_element(cands.begin(), cands.begin() + static_cast<std::ptrdiff_t>(n_try),
                           cands.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
        }
        for (size_t ci = 0; ci < n_try; ++ci) {
          std::vector<uint32_t> tr = oth;
          tr.push_back(cands[ci].second);
          const double ot = solve_small_nnls(W, n, tr, y, rho, u_tmp);
          if (ot < out.obj - 1e-12) {
            out.obj = ot;
            out.supp[sl] = cands[ci].second;
            imp = true;
          }
        }
      }
      if (!imp) break;
    }
    out.obj = solve_small_nnls(W, n, out.supp, y, rho, out.vals);
  }
  return out;
}

}  // namespace detail

// Exact forward stray-light absorbance distortion: A_obs = -log10((1 - alpha) * 10^{-A} + alpha)
inline double forward_stray_light(double a_true, double alpha) {
  if (!std::isfinite(a_true) || !std::isfinite(alpha) || !(alpha > 0.0)) return a_true;
  const double a_cl = detail::clamp_d(alpha, 0.0, 0.999999);
  const double a_c = detail::clamp_d(a_true, 0.0, 30.0);
  const double t = (1.0 - a_cl) * std::pow(10.0, -a_c) + a_cl;
  return -std::log10(std::max(1e-30, t));
}

// Exact stray-light inversion + safe clamping at 10^{-A_obs} <= alpha + 2.5x-capped Jacobian WLS.
// Safe for in-place aliasing (y_corr == y_obs, sigma_corr == sigma_in) and sigma_in == nullptr.
inline uint64_t invert_stray_light_vec(const double *y_obs, const double *sigma_in,
                                       uint64_t n, double alpha,
                                       double eps_floor, double jac_min_denom,
                                       double *y_corr, double *sigma_corr) {
  if (n == 0ULL || y_obs == nullptr || y_corr == nullptr) return 0ULL;
  if (!std::isfinite(alpha) || !(alpha > 0.0)) {
    if (y_corr != y_obs) std::memcpy(y_corr, y_obs, static_cast<size_t>(n * sizeof(double)));
    if (sigma_corr != nullptr) {
      if (sigma_in != nullptr) {
        if (sigma_corr != sigma_in) {
          std::memcpy(sigma_corr, sigma_in, static_cast<size_t>(n * sizeof(double)));
        }
      } else {
        for (uint64_t i = 0; i < n; ++i) sigma_corr[i] = 1.0;
      }
    }
    return 0ULL;
  }
  const double a_cl = detail::clamp_d(alpha, 0.0, 0.5);
  const double inv_1ma = 1.0 / (1.0 - a_cl);
  const double eps_safe = std::max(1e-12, eps_floor);
  const double jmin = std::isfinite(jac_min_denom) ? detail::clamp_d(jac_min_denom, 0.05, 1.0) : 0.4;
  uint64_t n_clamped = 0ULL;
  for (uint64_t i = 0; i < n; ++i) {
    const double yi = std::isfinite(y_obs[i]) ? detail::clamp_d(y_obs[i], -20.0, 20.0) : 0.0;
    const double t_obs = std::pow(10.0, -yi);
    double t_corr = (t_obs - a_cl) * inv_1ma;
    if (t_corr <= eps_safe) {
      ++n_clamped;
      t_corr = eps_safe;
    }
    y_corr[i] = -std::log10(t_corr);
    if (sigma_corr != nullptr) {
      const double sig_i = (sigma_in != nullptr) ? std::max(1e-15, sigma_in[i]) : 1.0;
      const double denom = 1.0 - (a_cl / t_obs);
      const double jac_inv = detail::clamp_d(denom, jmin, 1.0);
      sigma_corr[i] = sig_i / jac_inv;
    }
  }
  return n_clamped;
}

// Observation-space EMSC folding: y_out[i] = y_in[i] / m(lam_i), sigma_out[i] = sigma[i] / m(lam_i).
// Leaves library X >= 0 untouched so Root OBBT stays active.
inline void fold_emsc_obs(const double *y_in, const double *sigma_in,
                          const double *p1, const double *p2, uint64_t n,
                          double g1, double g2, double m_min, double m_max,
                          double *y_out, double *sigma_out) {
  if (n == 0ULL || y_in == nullptr || y_out == nullptr || p1 == nullptr || p2 == nullptr) return;
  double m_lo = 0.5, m_hi = 2.0;
  detail::sanitize_emsc_bounds(m_min, m_max, m_lo, m_hi);
  const double g1_s = std::isfinite(g1) ? g1 : 0.0;
  const double g2_s = std::isfinite(g2) ? g2 : 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    const double raw_m = 1.0 + g1_s * p1[i] + g2_s * p2[i];
    const double mi = std::isfinite(raw_m) ? detail::clamp_d(raw_m, m_lo, m_hi) : 1.0;
    const double inv_m = 1.0 / mi;
    y_out[i] = y_in[i] * inv_m;
    if (sigma_out != nullptr) {
      const double sig_i = (sigma_in != nullptr) ? std::max(1e-15, sigma_in[i]) : 1.0;
      sigma_out[i] = sig_i * inv_m;
    }
  }
}

// Templated core accepting any linear whitener `whiten_vec(const double *in, double *out)`.
// Optional `X_w0_pre` (col-major n x p) avoids recomputing U_0 * X when screening p > 32!
template <typename WhitenVecFn>
inline VarProEmscResult apply_varpro_emsc_whitened(
    const double *X, uint64_t n, uint64_t p,
    const double *y, const double *sigma_in, const double *grid,
    double *y_out, double *sigma_out,
    WhitenVecFn &&whiten_vec,
    const VarProEmscConfig &cfg = VarProEmscConfig{},
    const uint32_t *comp_id = nullptr,
    const double *X_w0_pre = nullptr) {
  VarProEmscResult res;
  res.out_neff = (std::isfinite(cfg.n_eff) && cfg.n_eff > 0.0)
                     ? std::max(4.0, cfg.n_eff)
                     : std::max(4.0, static_cast<double>(n));

  if (y != nullptr && y_out != nullptr && y != y_out && n > 0ULL) {
    std::memcpy(y_out, y, static_cast<size_t>(n * sizeof(double)));
  }
  if (sigma_out != nullptr && n > 0ULL) {
    if (sigma_in != nullptr) {
      if (sigma_out != sigma_in) {
        std::memcpy(sigma_out, sigma_in, static_cast<size_t>(n * sizeof(double)));
      }
    } else {
      for (uint64_t i = 0; i < n; ++i) sigma_out[i] = 1.0;
    }
  }

  if ((!cfg.enable_stray_light && !cfg.enable_emsc) ||
      X == nullptr || y == nullptr || y_out == nullptr ||
      n < 8ULL || p == 0ULL || cfg.k_target == 0ULL) {
    return res;
  }
  double max_y_od = -std::numeric_limits<double>::infinity();
  for (uint64_t i = 0; i < n; ++i) {
    if (!std::isfinite(y[i])) return res;
    if (y[i] > max_y_od) max_y_od = y[i];
    if (sigma_in != nullptr && (!std::isfinite(sigma_in[i]) || !(sigma_in[i] > 0.0))) return res;
  }
  res.max_y_od = std::isfinite(max_y_od) ? max_y_od : 0.0;
  const bool run_stray = cfg.enable_stray_light &&
                         (!(cfg.min_od_for_stray_light > 0.0) ||
                          res.max_y_od >= cfg.min_od_for_stray_light);
  if (cfg.enable_stray_light && !run_stray) {
    res.stray_skipped_low_od = true;
  }
  if (!run_stray && !cfg.enable_emsc) {
    return res;
  }
  for (uint64_t k = 0; k < n * p; ++k) {
    if (!std::isfinite(X[k])) return res;
  }
  if (X_w0_pre != nullptr) {
    for (uint64_t k = 0; k < n * p; ++k) {
      if (!std::isfinite(X_w0_pre[k])) return res;
    }
  }
  if (!(detail::dot_n(y, y, n) > 1e-30)) return res;

  double m_min_eff = 0.5, m_max_eff = 2.0;
  detail::sanitize_emsc_bounds(cfg.m_min, cfg.m_max, m_min_eff, m_max_eff);
  const double rho_eff = (std::isfinite(cfg.rho) && cfg.rho >= 0.0) ? cfg.rho : 1e-4;
  const double kappa_eff = (std::isfinite(cfg.bic_kappa) && cfg.bic_kappa > 0.0) ? cfg.bic_kappa : 2.2;
  const double amax_eff = (std::isfinite(cfg.alpha_max) && cfg.alpha_max > 0.0)
                              ? detail::clamp_d(cfg.alpha_max, 0.0, 0.25)
                              : 0.0;
  const double adz_eff =
      (std::isfinite(cfg.alpha_deadzone) && cfg.alpha_deadzone >= 0.0) ? cfg.alpha_deadzone : 0.001;
  const double edz_eff =
      (std::isfinite(cfg.emsc_deadzone) && cfg.emsc_deadzone >= 0.0) ? cfg.emsc_deadzone : 0.03;

  std::vector<double> sig_base(static_cast<size_t>(n), 1.0);
  if (sigma_in != nullptr) {
    for (uint64_t i = 0; i < n; ++i) sig_base[static_cast<size_t>(i)] = std::max(1e-15, sigma_in[i]);
  }
  std::vector<double> p1, p2;
  detail::build_legendre_p1_p2(grid, n, p1, p2);

  std::vector<double> y_w0(static_cast<size_t>(n), 0.0);
  whiten_vec(y, y_w0.data());

  // Step 1: Build compact reduced subspace S (|S| <= max_subspace <= 32)
  const uint64_t max_s = std::min<uint64_t>(std::max<uint64_t>(cfg.max_subspace, cfg.k_target + 2ULL), 32ULL);
  std::vector<uint32_t> S;
  auto add_s = [&](uint32_t j) {
    if (S.size() < max_s && std::find(S.begin(), S.end(), j) == S.end()) S.push_back(j);
  };
  if (p <= max_s) {
    for (uint32_t j = 0; j < p; ++j) S.push_back(j);
  } else {
    std::vector<double> X_w0_buf;
    const double *X_scr = X_w0_pre;
    if (X_scr == nullptr) {
      X_w0_buf.resize(static_cast<size_t>(n * p), 0.0);
      for (uint64_t j = 0; j < p; ++j) {
        whiten_vec(X + j * n, X_w0_buf.data() + j * n);
      }
      X_scr = X_w0_buf.data();
    }
    std::vector<double> cn_inv_scr(static_cast<size_t>(p), 0.0);
    for (uint64_t j = 0; j < p; ++j) {
      cn_inv_scr[static_cast<size_t>(j)] =
          1.0 / std::max(1e-15, std::sqrt(detail::dot_n(X_scr + j * n, X_scr + j * n, n)));
    }

    // Always run polished OMP at exact k_target FIRST so S guarantees phi_0 <= P_omp(K)!
    const auto fit0_k = detail::eval_omp_subspace(
        X_scr, n, p, y_w0.data(), comp_id, std::min<uint64_t>(cfg.k_target, p),
        rho_eff, true, cn_inv_scr.data());
    for (uint32_t j : fit0_k.supp) add_s(j);
    const auto fit0_ext = detail::eval_omp_subspace(
        X_scr, n, p, y_w0.data(), comp_id, std::min<uint64_t>(cfg.k_target + 3ULL, p),
        rho_eff, false, cn_inv_scr.data());
    for (uint32_t j : fit0_ext.supp) add_s(j);

    // Fast single-matvec top-distinct-compound probe helper (O(n*p), 5x faster than full OMP!)
    std::vector<std::pair<double, uint32_t>> probe_sc(static_cast<size_t>(p));
    auto add_probe_top = [&](const double *yw_p, size_t want_distinct) {
      for (uint32_t j = 0; j < p; ++j) {
        probe_sc[j] = {detail::dot_n(X_scr + static_cast<uint64_t>(j) * n, yw_p, n) * cn_inv_scr[j], j};
      }
      const size_t k_part = std::min<size_t>(probe_sc.size(), want_distinct * 6U + 16U);
      std::partial_sort(probe_sc.begin(), probe_sc.begin() + static_cast<std::ptrdiff_t>(k_part),
                        probe_sc.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
      std::vector<uint32_t> seen_c;
      seen_c.reserve(want_distinct);
      for (size_t i = 0; i < k_part && seen_c.size() < want_distinct && S.size() < max_s; ++i) {
        const uint32_t ji = probe_sc[i].second;
        const uint32_t ci = (comp_id != nullptr) ? comp_id[ji] : ji;
        if (std::find(seen_c.begin(), seen_c.end(), ci) == seen_c.end()) {
          seen_c.push_back(ci);
          add_s(ji);
        }
      }
    };

    std::vector<double> y_probe(static_cast<size_t>(n));
    std::vector<double> y_probe_w(static_cast<size_t>(n));
    if (run_stray) {
      // One fast K-step OMP at mid-stray alpha + single-matvec probes at low/high alpha
      const double a_mid = std::min(0.020, amax_eff);
      if (a_mid > 0.0) {
        invert_stray_light_vec(y, sig_base.data(), n, a_mid, cfg.eps_floor,
                               cfg.jac_min_denom, y_probe.data(), nullptr);
        whiten_vec(y_probe.data(), y_probe_w.data());
        const auto fm = detail::eval_omp_subspace(
            X_scr, n, p, y_probe_w.data(), comp_id, cfg.k_target, rho_eff, false, cn_inv_scr.data());
        for (uint32_t j : fm.supp) add_s(j);
      }
      const double a_fast[2] = {0.005, std::min(0.042, amax_eff)};
      for (int g = 0; g < 2 && S.size() < max_s; ++g) {
        if (!(a_fast[g] > 0.0) || a_fast[g] > amax_eff) continue;
        invert_stray_light_vec(y, sig_base.data(), n, a_fast[g], cfg.eps_floor,
                               cfg.jac_min_denom, y_probe.data(), nullptr);
        whiten_vec(y_probe.data(), y_probe_w.data());
        add_probe_top(y_probe_w.data(), 4U);
      }
    }
    if (cfg.enable_emsc) {
      // K-step OMP on linear slope probes (+-0.45) so weaker species at attenuated end enter S!
      const double g_omp[2][2] = {{0.45, 0.0}, {-0.45, 0.0}};
      for (int g = 0; g < 2 && S.size() < max_s; ++g) {
        fold_emsc_obs(y, nullptr, p1.data(), p2.data(), n,
                      g_omp[g][0], g_omp[g][1], m_min_eff, m_max_eff,
                      y_probe.data(), nullptr);
        whiten_vec(y_probe.data(), y_probe_w.data());
        const auto fg = detail::eval_omp_subspace(
            X_scr, n, p, y_probe_w.data(), comp_id, cfg.k_target, rho_eff, false, cn_inv_scr.data());
        for (uint32_t j : fg.supp) add_s(j);
      }
      const double g_quad[2][2] = {{0.0, 0.40}, {0.0, -0.40}};
      for (int g = 0; g < 2 && S.size() < max_s; ++g) {
        fold_emsc_obs(y, nullptr, p1.data(), p2.data(), n,
                      g_quad[g][0], g_quad[g][1], m_min_eff, m_max_eff,
                      y_probe.data(), nullptr);
        whiten_vec(y_probe.data(), y_probe_w.data());
        add_probe_top(y_probe_w.data(), 4U);
      }
    }
    if (S.size() < max_s) {
      std::vector<std::pair<double, uint32_t>> sc;
      sc.reserve(static_cast<size_t>(p));
      for (uint32_t j = 0; j < p; ++j) {
        sc.emplace_back(detail::dot_n(X_scr + static_cast<uint64_t>(j) * n, y_w0.data(), n) *
                            cn_inv_scr[j],
                        j);
      }
      const size_t top_k = std::min<size_t>(sc.size(), static_cast<size_t>(max_s) * 2U);
      std::partial_sort(sc.begin(), sc.begin() + static_cast<std::ptrdiff_t>(top_k), sc.end(),
                        [](const auto &a, const auto &b) { return a.first > b.first; });
      for (size_t i = 0; i < top_k && S.size() < max_s; ++i) add_s(sc[i].second);
    }
    std::sort(S.begin(), S.end());
  }

  const uint64_t s = static_cast<uint64_t>(S.size());
  if (s == 0ULL) return res;

  std::vector<double> X_S(static_cast<size_t>(n * s), 0.0);
  std::vector<double> W0(static_cast<size_t>(n * s), 0.0);
  std::vector<double> W1(static_cast<size_t>(n * s), 0.0);
  std::vector<double> W2(static_cast<size_t>(n * s), 0.0);
  std::vector<uint32_t> comp_S(static_cast<size_t>(s), 0U);
  std::vector<double> col_tmp(static_cast<size_t>(n), 0.0);
  for (uint64_t c = 0; c < s; ++c) {
    const double *src = X + static_cast<uint64_t>(S[c]) * n;
    std::memcpy(X_S.data() + c * n, src, static_cast<size_t>(n * sizeof(double)));
    comp_S[c] = (comp_id != nullptr) ? comp_id[S[c]] : S[c];
    if (X_w0_pre != nullptr) {
      std::memcpy(W0.data() + c * n, X_w0_pre + static_cast<uint64_t>(S[c]) * n,
                  static_cast<size_t>(n * sizeof(double)));
    } else {
      whiten_vec(src, W0.data() + c * n);
    }
    if (cfg.enable_emsc) {
      for (uint64_t i = 0; i < n; ++i) col_tmp[i] = p1[i] * src[i];
      whiten_vec(col_tmp.data(), W1.data() + c * n);
      for (uint64_t i = 0; i < n; ++i) col_tmp[i] = p2[i] * src[i];
      whiten_vec(col_tmp.data(), W2.data() + c * n);
    }
  }

  const auto fit_0 = detail::eval_omp_subspace(
      W0.data(), n, s, y_w0.data(), comp_S.data(), cfg.k_target, rho_eff, true);
  const double phi_0 = fit_0.obj;

  std::vector<double> a_pred(static_cast<size_t>(n));
  std::vector<double> y_fwd(static_cast<size_t>(n));
  std::vector<double> r_obs(static_cast<size_t>(n));
  std::vector<double> r_w_tmp(static_cast<size_t>(n));
  auto eval_obs_obj = [&](double alpha, double g1, double g2,
                          const std::vector<uint32_t> &supp,
                          const std::vector<double> &vals,
                          std::vector<double> *rw_out) -> double {
    for (uint64_t i = 0; i < n; ++i) {
      double lin = 0.0;
      for (size_t a = 0; a < supp.size(); ++a) {
        lin += X_S[static_cast<uint64_t>(supp[a]) * n + i] * vals[a];
      }
      const double mi = cfg.enable_emsc
                            ? detail::clamp_d(1.0 + g1 * p1[i] + g2 * p2[i], m_min_eff, m_max_eff)
                            : 1.0;
      const double a_true = mi * lin;
      y_fwd[i] = (alpha > 0.0) ? forward_stray_light(a_true, alpha) : a_true;
      r_obs[i] = y[i] - y_fwd[i];
    }
    whiten_vec(r_obs.data(), r_w_tmp.data());
    if (rw_out != nullptr) *rw_out = r_w_tmp;
    const double r2 = detail::dot_n(r_w_tmp.data(), r_w_tmp.data(), n);
    const double b2 = vals.empty() ? 0.0 : detail::dot_n(vals.data(), vals.data(), vals.size());
    return 0.5 * r2 + 0.5 * rho_eff * b2;
  };

  auto gauss_newton_polish_stray = [&](double alpha, double g1, double g2,
                                       const std::vector<uint32_t> &supp,
                                       std::vector<double> &vals,
                                       std::vector<double> *rw_out) -> double {
    double cur_obj = eval_obs_obj(alpha, g1, g2, supp, vals, rw_out);
    if (!(alpha > 0.0) || supp.empty()) return cur_obj;
    const size_t m_k = supp.size();
    std::vector<double> J_w(static_cast<size_t>(n) * m_k, 0.0);
    std::vector<double> col_j(static_cast<size_t>(n), 0.0);
    std::vector<double> y_lin(static_cast<size_t>(n), 0.0);
    std::vector<double> y_lin_w(static_cast<size_t>(n), 0.0);
    std::vector<uint32_t> local_idx(m_k);
    for (size_t a = 0; a < m_k; ++a) local_idx[a] = static_cast<uint32_t>(a);
    std::vector<double> u_try;
    for (int gn = 0; gn < 3; ++gn) {
      for (uint64_t i = 0; i < n; ++i) {
        double lin = 0.0;
        for (size_t a = 0; a < m_k; ++a) {
          lin += X_S[static_cast<uint64_t>(supp[a]) * n + i] * vals[a];
        }
        const double mi = cfg.enable_emsc
                              ? detail::clamp_d(1.0 + g1 * p1[i] + g2 * p2[i], m_min_eff, m_max_eff)
                              : 1.0;
        const double a_t = detail::clamp_d(mi * lin, 0.0, 30.0);
        const double t_true = std::pow(10.0, -a_t);
        const double t_obs = (1.0 - alpha) * t_true + alpha;
        const double df_da = ((1.0 - alpha) * t_true) / std::max(1e-30, t_obs);
        const double f_cur = -std::log10(std::max(1e-30, t_obs));
        y_lin[i] = (y[i] - f_cur) + df_da * (mi * lin);
        a_pred[i] = df_da * mi;
      }
      whiten_vec(y_lin.data(), y_lin_w.data());
      for (size_t a = 0; a < m_k; ++a) {
        const double *xs = X_S.data() + static_cast<uint64_t>(supp[a]) * n;
        for (uint64_t i = 0; i < n; ++i) col_j[i] = a_pred[i] * xs[i];
        whiten_vec(col_j.data(), J_w.data() + a * n);
      }
      detail::solve_small_nnls(J_w.data(), n, local_idx, y_lin_w.data(), rho_eff, u_try);
      std::vector<double> rw_try;
      const double obj_try = eval_obs_obj(alpha, g1, g2, supp, u_try, &rw_try);
      if (obj_try < cur_obj - 1e-12) {
        cur_obj = obj_try;
        vals = u_try;
        if (rw_out != nullptr) *rw_out = std::move(rw_try);
      } else {
        break;
      }
    }
    return cur_obj;
  };

  struct StrayCand {
    double alpha = 0.0;
    double obj = 0.0;
    std::vector<uint32_t> supp;
    std::vector<double> vals;
    std::vector<double> rw;
  };

  std::vector<double> y_corr_buf(static_cast<size_t>(n));
  std::vector<double> sig_corr_buf(static_cast<size_t>(n));
  std::vector<double> y_corr_w(static_cast<size_t>(n));
  std::vector<double> W_alpha(static_cast<size_t>(n * s));
  std::vector<double> t_obs_pre(static_cast<size_t>(n), 1.0);
  if (run_stray) {
    for (uint64_t i = 0; i < n; ++i) {
      t_obs_pre[static_cast<size_t>(i)] = std::pow(10.0, -detail::clamp_d(y[i], -20.0, 20.0));
    }
  }
  auto invert_stray_fast = [&](double a_val) {
    if (!(a_val > 0.0)) {
      std::memcpy(y_corr_buf.data(), y, static_cast<size_t>(n * sizeof(double)));
      std::memcpy(sig_corr_buf.data(), sig_base.data(), static_cast<size_t>(n * sizeof(double)));
      return;
    }
    const double a_cl = detail::clamp_d(a_val, 0.0, 0.5);
    const double inv_1ma = 1.0 / (1.0 - a_cl);
    const double eps_safe = std::max(1e-12, cfg.eps_floor);
    const double jmin =
        std::isfinite(cfg.jac_min_denom) ? detail::clamp_d(cfg.jac_min_denom, 0.05, 1.0) : 0.4;
    for (uint64_t i = 0; i < n; ++i) {
      const double t_obs = t_obs_pre[static_cast<size_t>(i)];
      double t_corr = (t_obs - a_cl) * inv_1ma;
      if (t_corr <= eps_safe) t_corr = eps_safe;
      y_corr_buf[static_cast<size_t>(i)] = -std::log10(t_corr);
      const double jac_inv = detail::clamp_d(1.0 - (a_cl / t_obs), jmin, 1.0);
      sig_corr_buf[static_cast<size_t>(i)] = sig_base[static_cast<size_t>(i)] / jac_inv;
    }
  };

  auto run_stray_search = [&](double g1, double g2) -> StrayCand {
    StrayCand best;
    best.alpha = 0.0;
    best.supp = fit_0.supp;
    best.vals = fit_0.vals;
    best.obj = eval_obs_obj(0.0, g1, g2, best.supp, best.vals, &best.rw);

    const double amax = amax_eff;
    if (!(amax > 0.0)) return best;

    auto eval_alpha = [&](double a_val, bool pol, bool gn_pol, StrayCand &out_c) -> double {
      out_c.alpha = a_val;
      invert_stray_fast(a_val);
      for (uint64_t i = 0; i < n; ++i) {
        const double j_inv = sig_base[i] / std::max(1e-15, sig_corr_buf[i]);
        col_tmp[i] = y_corr_buf[i] * j_inv;
      }
      whiten_vec(col_tmp.data(), y_corr_w.data());
      for (uint64_t c = 0; c < s; ++c) {
        const double *xs = X_S.data() + c * n;
        for (uint64_t i = 0; i < n; ++i) {
          const double mi = cfg.enable_emsc
                                ? detail::clamp_d(1.0 + g1 * p1[i] + g2 * p2[i], m_min_eff, m_max_eff)
                                : 1.0;
          const double j_inv = sig_base[i] / std::max(1e-15, sig_corr_buf[i]);
          col_tmp[i] = xs[i] * mi * j_inv;
        }
        whiten_vec(col_tmp.data(), W_alpha.data() + c * n);
      }
      const auto f = detail::eval_omp_subspace(
          W_alpha.data(), n, s, y_corr_w.data(), comp_S.data(), cfg.k_target, rho_eff, pol);
      out_c.supp = f.supp;
      out_c.vals = f.vals;
      if (gn_pol) {
        out_c.obj = gauss_newton_polish_stray(a_val, g1, g2, out_c.supp, out_c.vals, &out_c.rw);
      } else {
        out_c.obj = eval_obs_obj(a_val, g1, g2, out_c.supp, out_c.vals, &out_c.rw);
      }
      return out_c.obj;
    };

    const double raw_grid[16] = {
        0.0, 0.0005, 0.001, 0.002, 0.004, 0.006, 0.009, 0.012,
        0.016, 0.020, 0.025, 0.030, 0.035, 0.040, 0.045, 0.050};
    std::vector<double> a_grid;
    a_grid.reserve(17);
    for (int i = 0; i < 16; ++i) {
      if (raw_grid[i] <= amax + 1e-15) a_grid.push_back(std::min(raw_grid[i], amax));
    }
    if (a_grid.empty() || a_grid.back() < amax - 1e-12) a_grid.push_back(amax);

    const size_t ng = a_grid.size();
    std::vector<double> g_objs(ng, std::numeric_limits<double>::infinity());
    StrayCand tmp_c;
    size_t b0 = 0;
    for (size_t i = 0; i < ng; ++i) {
      g_objs[i] = eval_alpha(a_grid[i], false, false, tmp_c);
      if (g_objs[i] < g_objs[b0]) b0 = i;
    }
    int b1 = -1;
    for (size_t i = 0; i < ng; ++i) {
      if (std::abs(static_cast<int>(i) - static_cast<int>(b0)) >= 2) {
        if (b1 < 0 || g_objs[i] < g_objs[static_cast<size_t>(b1)]) b1 = static_cast<int>(i);
      }
    }

    const double gr = 0.5 * (std::sqrt(5.0) - 1.0);
    int basins[2] = {static_cast<int>(b0), b1};
    for (int bi : basins) {
      if (bi < 0) continue;
      double lo = (bi > 0) ? a_grid[static_cast<size_t>(bi - 1)] : 0.0;
      double hi = (static_cast<size_t>(bi + 1) < ng) ? a_grid[static_cast<size_t>(bi + 1)] : amax;
      double c = hi - gr * (hi - lo);
      double d = lo + gr * (hi - lo);
      double fc = eval_alpha(c, false, false, tmp_c);
      double fd = eval_alpha(d, false, false, tmp_c);
      for (int it = 0; it < 10; ++it) {
        if (fc < fd) {
          hi = d; d = c; fd = fc; c = hi - gr * (hi - lo);
          fc = eval_alpha(c, false, false, tmp_c);
        } else {
          lo = c; c = d; fc = fd; d = lo + gr * (hi - lo);
          fd = eval_alpha(d, false, false, tmp_c);
        }
      }
      const double a_opt = 0.5 * (lo + hi);
      StrayCand pol_c;
      eval_alpha(a_opt, true, true, pol_c);
      if (pol_c.obj < best.obj) best = std::move(pol_c);
    }
    if (!best.supp.empty() && best.alpha > 0.0) {
      const double span = std::max(0.004, 0.25 * best.alpha);
      double lo = std::max(0.0, best.alpha - span);
      double hi = std::min(amax, best.alpha + span);
      auto eval_fixed = [&](double a_v, std::vector<double> &v_io, std::vector<double> *rw_o) {
        return gauss_newton_polish_stray(a_v, g1, g2, best.supp, v_io, rw_o);
      };
      double c = hi - gr * (hi - lo);
      double d = lo + gr * (hi - lo);
      std::vector<double> vc = best.vals, vd = best.vals;
      double fc = eval_fixed(c, vc, nullptr);
      double fd = eval_fixed(d, vd, nullptr);
      for (int it = 0; it < 10; ++it) {
        if (fc < fd) {
          hi = d; d = c; fd = fc; vd = vc; c = hi - gr * (hi - lo);
          vc = best.vals;
          fc = eval_fixed(c, vc, nullptr);
        } else {
          lo = c; c = d; fc = fd; vc = vd; d = lo + gr * (hi - lo);
          vd = best.vals;
          fd = eval_fixed(d, vd, nullptr);
        }
      }
      const double a_fin = 0.5 * (lo + hi);
      std::vector<double> v_fin = best.vals, rw_fin;
      const double f_fin = eval_fixed(a_fin, v_fin, &rw_fin);
      if (f_fin < best.obj) {
        best.alpha = a_fin;
        best.obj = f_fin;
        best.vals = std::move(v_fin);
        best.rw = std::move(rw_fin);
      }
    }
    return best;
  };

  struct EmscCand {
    double g1 = 0.0;
    double g2 = 0.0;
    double obj = 0.0;
    std::vector<uint32_t> supp;
    std::vector<double> vals;
    std::vector<double> rw;
  };

  std::vector<double> W_emsc(static_cast<size_t>(n * s));
  std::vector<double> f0_buf(static_cast<size_t>(n));
  std::vector<double> f1_buf(static_cast<size_t>(n));
  std::vector<double> f2_buf(static_cast<size_t>(n));
  std::vector<double> r0_buf(static_cast<size_t>(n));

  auto run_emsc_search = [&](const double *W0_in, const double *W1_in,
                             const double *W2_in, const double *yw_in) -> EmscCand {
    const double yw2 = detail::dot_n(yw_in, yw_in, n);
    const double ridge_g = 1e-8 * std::max(1.0, yw2);
    auto fit_base = detail::eval_omp_subspace(
        W0_in, n, s, yw_in, comp_S.data(), cfg.k_target, rho_eff, true);

    EmscCand best;
    best.g1 = 0.0;
    best.g2 = 0.0;
    best.obj = fit_base.obj;
    best.supp = fit_base.supp;
    best.vals = fit_base.vals;
    best.rw.resize(static_cast<size_t>(n));
    for (uint64_t i = 0; i < n; ++i) {
      double fit = 0.0;
      for (size_t a = 0; a < best.supp.size(); ++a) {
        fit += W0_in[static_cast<uint64_t>(best.supp[a]) * n + i] * best.vals[a];
      }
      best.rw[i] = yw_in[i] - fit;
    }

    auto build_Wm = [&](double g1, double g2) {
      const uint64_t ns = n * s;
      for (uint64_t k = 0; k < ns; ++k) {
        W_emsc[k] = W0_in[k] + g1 * W1_in[k] + g2 * W2_in[k];
      }
    };

    const double seeds[5][2] = {{0.0, 0.0}, {0.45, 0.0}, {-0.45, 0.0}, {0.0, 0.40}, {0.0, -0.40}};
    double seed_obj[5];
    seed_obj[0] = fit_base.obj;
    for (int sd = 1; sd < 5; ++sd) {
      build_Wm(seeds[sd][0], seeds[sd][1]);
      seed_obj[sd] = detail::eval_omp_subspace(
                         W_emsc.data(), n, s, yw_in, comp_S.data(), cfg.k_target, rho_eff, false)
                         .obj;
    }
    int top1 = 1, top2 = 2;
    if (seed_obj[2] < seed_obj[1]) std::swap(top1, top2);
    for (int sd = 3; sd < 5; ++sd) {
      if (seed_obj[sd] < seed_obj[top1]) {
        top2 = top1;
        top1 = sd;
      } else if (seed_obj[sd] < seed_obj[top2]) {
        top2 = sd;
      }
    }

    int chosen_seeds[3] = {0, top1, top2};
    for (int sd : chosen_seeds) {
      double g1 = seeds[sd][0];
      double g2 = seeds[sd][1];
      std::vector<uint32_t> cur_supp;
      std::vector<double> cur_vals;
      double cur_obj = std::numeric_limits<double>::infinity();

      for (int alt = 0; alt < 6; ++alt) {
        build_Wm(g1, g2);
        const bool do_pol = (alt == 0 || alt == 5);
        auto f = detail::eval_omp_subspace(
            W_emsc.data(), n, s, yw_in, comp_S.data(), cfg.k_target, rho_eff, do_pol);
        cur_supp = std::move(f.supp);
        cur_vals = std::move(f.vals);
        cur_obj = f.obj;
        if (cur_supp.empty()) break;

        for (uint64_t i = 0; i < n; ++i) {
          double v0 = 0.0, v1 = 0.0, v2 = 0.0;
          for (size_t a = 0; a < cur_supp.size(); ++a) {
            const uint64_t off = static_cast<uint64_t>(cur_supp[a]) * n + i;
            const double ba = cur_vals[a];
            v0 += W0_in[off] * ba;
            v1 += W1_in[off] * ba;
            v2 += W2_in[off] * ba;
          }
          f0_buf[i] = v0;
          f1_buf[i] = v1;
          f2_buf[i] = v2;
          r0_buf[i] = yw_in[i] - v0;
        }
        double ng1 = g1, ng2 = g2;
        detail::solve_emsc_gamma_2d_qp(r0_buf.data(), f1_buf.data(), f2_buf.data(), n,
                                       m_min_eff, m_max_eff, ridge_g, ng1, ng2);
        const double dg = std::fabs(ng1 - g1) + std::fabs(ng2 - g2);
        g1 = ng1;
        g2 = ng2;
        if (dg < 1e-5 && alt >= 2) break;
      }

      if (!cur_supp.empty()) {
        std::vector<double> rw_loc(static_cast<size_t>(n), 0.0);
        for (int pol_it = 0; pol_it < 8; ++pol_it) {
          build_Wm(g1, g2);
          cur_obj = detail::solve_small_nnls(W_emsc.data(), n, cur_supp, yw_in, rho_eff, cur_vals, &rw_loc);
          for (uint64_t i = 0; i < n; ++i) {
            double v0 = 0.0, v1 = 0.0, v2 = 0.0;
            for (size_t a = 0; a < cur_supp.size(); ++a) {
              const uint64_t off = static_cast<uint64_t>(cur_supp[a]) * n + i;
              const double ba = cur_vals[a];
              v0 += W0_in[off] * ba;
              v1 += W1_in[off] * ba;
              v2 += W2_in[off] * ba;
            }
            f0_buf[i] = v0;
            f1_buf[i] = v1;
            f2_buf[i] = v2;
            r0_buf[i] = yw_in[i] - v0;
          }
          double ng1 = g1, ng2 = g2;
          detail::solve_emsc_gamma_2d_qp(r0_buf.data(), f1_buf.data(), f2_buf.data(), n,
                                         m_min_eff, m_max_eff, ridge_g, ng1, ng2);
          const double dg = std::fabs(ng1 - g1) + std::fabs(ng2 - g2);
          g1 = ng1;
          g2 = ng2;
          if (dg < 1e-8) break;
        }
        build_Wm(g1, g2);
        cur_obj = detail::solve_small_nnls(W_emsc.data(), n, cur_supp, yw_in, rho_eff, cur_vals, &rw_loc);
        if (cur_obj < best.obj) {
          best.g1 = g1;
          best.g2 = g2;
          best.obj = cur_obj;
          best.supp = cur_supp;
          best.vals = cur_vals;
          best.rw = std::move(rw_loc);
        }
      }
    }
    return best;
  };

  // Step 2: Single-layer candidates
  StrayCand cand_a;
  cand_a.obj = phi_0;
  cand_a.supp = fit_0.supp;
  cand_a.vals = fit_0.vals;
  if (run_stray) {
    cand_a = run_stray_search(0.0, 0.0);
    res.alpha_raw_best = cand_a.alpha;
  }

  EmscCand cand_b;
  cand_b.obj = phi_0;
  cand_b.supp = fit_0.supp;
  cand_b.vals = fit_0.vals;
  if (cfg.enable_emsc) {
    cand_b = run_emsc_search(W0.data(), W1.data(), W2.data(), y_w0.data());
    res.gamma1_raw_best = cand_b.g1;
    res.gamma2_raw_best = cand_b.g2;
  }

  // Step 3: Joint alternating refinement when BOTH enabled
  struct JointCand {
    double alpha = 0.0;
    double g1 = 0.0;
    double g2 = 0.0;
    double obj = 0.0;
    std::vector<uint32_t> supp;
    std::vector<double> vals;
    std::vector<double> rw;
  };
  JointCand cand_ab;
  cand_ab.obj = phi_0;
  cand_ab.supp = fit_0.supp;
  cand_ab.vals = fit_0.vals;

  if (run_stray && cfg.enable_emsc) {
    const double ne_hi = res.out_neff;
    const double min_hint = 0.35 * kappa_eff * std::log(std::max(2.0, ne_hi));
    const double raw_ga = ne_hi * std::log(std::max(1e-30, phi_0) / std::max(1e-30, cand_a.obj));
    const double raw_gb = ne_hi * std::log(std::max(1e-30, phi_0) / std::max(1e-30, cand_b.obj));
    if (raw_ga > min_hint || raw_gb > min_hint) {
      std::vector<double> Wa0(static_cast<size_t>(n * s)), Wa1(static_cast<size_t>(n * s)),
          Wa2(static_cast<size_t>(n * s)), ya_w(static_cast<size_t>(n));
      const bool start_from_a = (cand_a.obj < cand_b.obj);
      double cur_a = start_from_a ? cand_a.alpha : 0.0;
      double cur_g1 = start_from_a ? 0.0 : cand_b.g1;
      double cur_g2 = start_from_a ? 0.0 : cand_b.g2;

      for (int pass = 0; pass < 2; ++pass) {
        if (!(pass == 0 && start_from_a)) {
          StrayCand sa = run_stray_search(cur_g1, cur_g2);
          cur_a = sa.alpha;
        }
        invert_stray_light_vec(y, sig_base.data(), n, cur_a, cfg.eps_floor,
                               cfg.jac_min_denom, y_corr_buf.data(), sig_corr_buf.data());
        for (uint64_t i = 0; i < n; ++i) {
          const double j_inv = sig_base[i] / std::max(1e-15, sig_corr_buf[i]);
          col_tmp[i] = y_corr_buf[i] * j_inv;
        }
        whiten_vec(col_tmp.data(), ya_w.data());
        for (uint64_t c = 0; c < s; ++c) {
          const double *xs = X_S.data() + c * n;
          for (uint64_t i = 0; i < n; ++i) {
            const double j_inv = sig_base[i] / std::max(1e-15, sig_corr_buf[i]);
            col_tmp[i] = xs[i] * j_inv;
          }
          whiten_vec(col_tmp.data(), Wa0.data() + c * n);
          for (uint64_t i = 0; i < n; ++i) {
            const double j_inv = sig_base[i] / std::max(1e-15, sig_corr_buf[i]);
            col_tmp[i] = xs[i] * p1[i] * j_inv;
          }
          whiten_vec(col_tmp.data(), Wa1.data() + c * n);
          for (uint64_t i = 0; i < n; ++i) {
            const double j_inv = sig_base[i] / std::max(1e-15, sig_corr_buf[i]);
            col_tmp[i] = xs[i] * p2[i] * j_inv;
          }
          whiten_vec(col_tmp.data(), Wa2.data() + c * n);
        }
        EmscCand eb = run_emsc_search(Wa0.data(), Wa1.data(), Wa2.data(), ya_w.data());
        cur_g1 = eb.g1;
        cur_g2 = eb.g2;

        std::vector<double> vals_j = eb.vals;
        std::vector<double> rw_j;
        const double obj_j = gauss_newton_polish_stray(cur_a, cur_g1, cur_g2, eb.supp, vals_j, &rw_j);
        if (obj_j < cand_ab.obj) {
          cand_ab.alpha = cur_a;
          cand_ab.g1 = cur_g1;
          cand_ab.g2 = cur_g2;
          cand_ab.obj = obj_j;
          cand_ab.supp = eb.supp;
          cand_ab.vals = std::move(vals_j);
          cand_ab.rw = std::move(rw_j);
        }
      }
      if (cand_ab.alpha > 0.0 || std::fabs(cand_ab.g1) > 1e-6 || std::fabs(cand_ab.g2) > 1e-6) {
        StrayCand sa_fin = run_stray_search(cand_ab.g1, cand_ab.g2);
        if (sa_fin.obj < cand_ab.obj) {
          cand_ab.alpha = sa_fin.alpha;
          cand_ab.obj = sa_fin.obj;
          cand_ab.supp = sa_fin.supp;
          cand_ab.vals = sa_fin.vals;
          cand_ab.rw = sa_fin.rw;
        }
      }
    }
  }

  // Step 4: Exact Same-Support Nested BIC Model Selection across {H0, H_a, H_b, H_ab}
  const double ne_nom = res.out_neff;
  std::vector<double> u_tmp;

  auto eval_same_supp_phi0 = [&](const std::vector<uint32_t> &supp) -> double {
    if (supp.empty()) return phi_0;
    return detail::solve_small_nnls(W0.data(), n, supp, y_w0.data(), rho_eff, u_tmp);
  };

  auto compute_gate_neff = [&](const std::vector<double> &rw) -> double {
    if (!cfg.use_bartlett_dof || rw.size() != static_cast<size_t>(n)) return ne_nom;
    return std::min(ne_nom, detail::bartlett_neff(rw.data(), n));
  };

  bool ok_a = false;
  double bic_gain_a = -1e30;
  double phi0_star_a = phi_0;
  if (run_stray && cand_a.alpha >= adz_eff) {
    const double phi0_same = eval_same_supp_phi0(cand_a.supp);
    phi0_star_a = std::min(phi_0, phi0_same);
    const double ne_g = compute_gate_neff(cand_a.rw);
    const double pen1 = 1.0 * kappa_eff * std::log(std::max(2.0, ne_g));
    const double g_star = ne_g * std::log(std::max(1e-30, phi0_star_a) / std::max(1e-30, cand_a.obj));
    const double g_same = ne_g * std::log(std::max(1e-30, phi0_same) / std::max(1e-30, cand_a.obj));
    bic_gain_a = g_star - pen1;
    ok_a = (bic_gain_a > 0.0) && (g_same > pen1);
  }
  res.stray_bic_gain = bic_gain_a;

  bool ok_b = false;
  double bic_gain_b = -1e30;
  double phi0_star_b = phi_0;
  double m_lo_b = 1.0, m_hi_b = 1.0;
  detail::eval_envelope_extrema(cand_b.g1, cand_b.g2, m_lo_b, m_hi_b);
  const double dev_b = std::max(std::fabs(m_lo_b - 1.0), std::fabs(m_hi_b - 1.0));
  if (cfg.enable_emsc && dev_b >= edz_eff) {
    const double phi0_same = eval_same_supp_phi0(cand_b.supp);
    phi0_star_b = std::min(phi_0, phi0_same);
    const double ne_g = compute_gate_neff(cand_b.rw);
    const double pen2 = 2.0 * kappa_eff * std::log(std::max(2.0, ne_g));
    const double g_star = ne_g * std::log(std::max(1e-30, phi0_star_b) / std::max(1e-30, cand_b.obj));
    const double g_same = ne_g * std::log(std::max(1e-30, phi0_same) / std::max(1e-30, cand_b.obj));
    bic_gain_b = g_star - pen2;
    ok_b = (bic_gain_b > 0.0) && (g_same > pen2);
  }
  res.emsc_bic_gain = bic_gain_b;

  bool ok_ab = false;
  double bic_gain_ab = -1e30;
  double phi0_star_ab = phi_0;
  double m_lo_ab = 1.0, m_hi_ab = 1.0;
  detail::eval_envelope_extrema(cand_ab.g1, cand_ab.g2, m_lo_ab, m_hi_ab);
  const double dev_ab = std::max(std::fabs(m_lo_ab - 1.0), std::fabs(m_hi_ab - 1.0));
  if (run_stray && cfg.enable_emsc &&
      cand_ab.alpha >= adz_eff && dev_ab >= edz_eff) {
    const double phi0_same = eval_same_supp_phi0(cand_ab.supp);
    phi0_star_ab = std::min(phi_0, phi0_same);
    const double ne_g = compute_gate_neff(cand_ab.rw);
    const double lne = std::log(std::max(2.0, ne_g));
    const double pen3 = 3.0 * kappa_eff * lne;
    const double g_star = ne_g * std::log(std::max(1e-30, phi0_star_ab) / std::max(1e-30, cand_ab.obj));
    const double g_same = ne_g * std::log(std::max(1e-30, phi0_same) / std::max(1e-30, cand_ab.obj));
    const double g_vs_a = ne_g * std::log(std::max(1e-30, cand_a.obj) / std::max(1e-30, cand_ab.obj));
    const double g_vs_b = ne_g * std::log(std::max(1e-30, cand_b.obj) / std::max(1e-30, cand_ab.obj));
    bic_gain_ab = g_star - pen3;
    ok_ab = (bic_gain_ab > 0.0) && (g_same > pen3) &&
            (g_vs_a > 2.0 * kappa_eff * lne) &&
            (g_vs_b > 1.0 * kappa_eff * lne);
  }
  res.joint_bic_gain = bic_gain_ab;

  int winner = 0;
  double best_gain = 0.0;
  if (ok_a && bic_gain_a > best_gain) { winner = 1; best_gain = bic_gain_a; }
  if (ok_b && bic_gain_b > best_gain) { winner = 2; best_gain = bic_gain_b; }
  if (ok_ab && bic_gain_ab > best_gain) { winner = 3; best_gain = bic_gain_ab; }

  res.phi_0_star = phi_0;
  res.phi_best = phi_0;

  if (winner == 1) {
    res.stray_accepted = true;
    res.accepted = true;
    res.alpha_hat = cand_a.alpha;
    res.phi_0_star = phi0_star_a;
    res.phi_best = cand_a.obj;
    res.n_clamped_channels = invert_stray_light_vec(
        y, sig_base.data(), n, res.alpha_hat, cfg.eps_floor, cfg.jac_min_denom, y_out, sigma_out);
  } else if (winner == 2) {
    res.emsc_accepted = true;
    res.accepted = true;
    res.gamma1_hat = cand_b.g1;
    res.gamma2_hat = cand_b.g2;
    res.emsc_m_min = m_lo_b;
    res.emsc_m_max = m_hi_b;
    res.phi_0_star = phi0_star_b;
    res.phi_best = cand_b.obj;
    fold_emsc_obs(y, sig_base.data(), p1.data(), p2.data(), n,
                  res.gamma1_hat, res.gamma2_hat, m_min_eff, m_max_eff, y_out, sigma_out);
  } else if (winner == 3) {
    res.stray_accepted = true;
    res.emsc_accepted = true;
    res.accepted = true;
    res.alpha_hat = cand_ab.alpha;
    res.gamma1_hat = cand_ab.g1;
    res.gamma2_hat = cand_ab.g2;
    res.emsc_m_min = m_lo_ab;
    res.emsc_m_max = m_hi_ab;
    res.phi_0_star = phi0_star_ab;
    res.phi_best = cand_ab.obj;
    res.n_clamped_channels = invert_stray_light_vec(
        y, sig_base.data(), n, res.alpha_hat, cfg.eps_floor, cfg.jac_min_denom,
        y_corr_buf.data(), sig_corr_buf.data());
    fold_emsc_obs(y_corr_buf.data(), sig_corr_buf.data(), p1.data(), p2.data(), n,
                  res.gamma1_hat, res.gamma2_hat, m_min_eff, m_max_eff, y_out, sigma_out);
  }

  return res;
}

// Standard non-templated diagonal-WLS / optional AR(q) or dense lower-triangular L_inv entrypoint.
// Takes `const double *X` (100% read-only; preserves X >= 0 for Root OBBT).
inline VarProEmscResult apply_varpro_emsc(
    const double *X, uint64_t n, uint64_t p,
    const double *y, const double *sigma_in, const double *grid,
    double *y_out, double *sigma_out,
    const VarProEmscConfig &cfg = VarProEmscConfig{},
    const uint32_t *comp_id = nullptr,
    const double *ar_coeffs = nullptr, uint64_t ar_q = 0ULL,
    const double *L_inv_rowmajor = nullptr,
    const double *X_w0_pre = nullptr) {
  std::vector<double> inv_sig(static_cast<size_t>(n), 1.0);
  bool is_uniform_sig = true;
  if (sigma_in != nullptr && n > 0ULL) {
    const double med = detail::median_pos(sigma_in, n);
    double max_dev = 0.0;
    for (uint64_t i = 0; i < n; ++i) {
      if (std::isfinite(sigma_in[i]) && sigma_in[i] > 0.0) {
        const double w = med / std::max(1e-15, sigma_in[i]);
        inv_sig[static_cast<size_t>(i)] = w;
        max_dev = std::max(max_dev, std::fabs(w - 1.0));
      }
    }
    is_uniform_sig = (max_dev <= 1e-12);
  }
  const bool use_linv = (L_inv_rowmajor != nullptr);
  const bool use_ar = (!use_linv && ar_coeffs != nullptr && ar_q > 0ULL && ar_q <= 16ULL);
  const bool is_identity = (!use_linv && !use_ar && is_uniform_sig);
  std::vector<double> scaled((use_ar || use_linv) ? static_cast<size_t>(n) : 0U, 0.0);

  auto whiten = [&](const double *in, double *out) {
    if (is_identity) {
      if (out != in) std::memcpy(out, in, static_cast<size_t>(n * sizeof(double)));
      return;
    }
    if (!use_ar && !use_linv) {
      for (uint64_t i = 0; i < n; ++i) out[i] = in[i] * inv_sig[static_cast<size_t>(i)];
      return;
    }
    for (uint64_t i = 0; i < n; ++i) {
      scaled[static_cast<size_t>(i)] = in[i] * inv_sig[static_cast<size_t>(i)];
    }
    if (use_linv) {
      // Lower-triangular L_R^{-1} matvec (exact GLS whitening for colored noise!)
      for (uint64_t i = 0; i < n; ++i) {
        const double *row = L_inv_rowmajor + i * n;
        double acc = 0.0;
        for (uint64_t j = 0; j <= i; ++j) acc += row[j] * scaled[static_cast<size_t>(j)];
        out[i] = acc;
      }
      return;
    }
    for (uint64_t i = 0; i < n; ++i) {
      double acc = scaled[static_cast<size_t>(i)];
      const uint64_t lim = std::min<uint64_t>(i, ar_q);
      for (uint64_t k = 1ULL; k <= lim; ++k) {
        acc += ar_coeffs[k - 1ULL] * scaled[static_cast<size_t>(i - k)];
      }
      out[i] = acc;
    }
  };
  const double *x_pre = (X_w0_pre != nullptr) ? X_w0_pre : (is_identity ? X : nullptr);
  return apply_varpro_emsc_whitened(
      X, n, p, y, sigma_in, grid, y_out, sigma_out, whiten, cfg, comp_id, x_pre);
}

// Helper: apply positive diagonal WLS weights (with optional 2.5x median cap)
// preserving X_wls >= 0 identically whenever X >= 0 so Root OBBT stays active.
inline void apply_positive_diag_wls(const double *X, const double *y,
                                    const double *sigma_eff, uint64_t n, uint64_t p,
                                    double lo_cap_mult, double hi_cap_mult,
                                    double *X_out, double *y_out) {
  if (n == 0ULL || p == 0ULL || X == nullptr || y == nullptr ||
      X_out == nullptr || y_out == nullptr) return;
  if (sigma_eff == nullptr) {
    if (X_out != X) std::memcpy(X_out, X, static_cast<size_t>(n * p * sizeof(double)));
    if (y_out != y) std::memcpy(y_out, y, static_cast<size_t>(n * sizeof(double)));
    return;
  }
  const double med = detail::median_pos(sigma_eff, n);
  const double s_lo = lo_cap_mult * med;
  const double s_hi = hi_cap_mult * med;
  std::vector<double> w(static_cast<size_t>(n), 1.0);
  double w2_sum = 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    const double s_val = std::isfinite(sigma_eff[i]) ? std::max(1e-15, sigma_eff[i]) : med;
    const double sc = detail::clamp_d(s_val, s_lo, s_hi);
    w[static_cast<size_t>(i)] = med / sc;
    w2_sum += w[static_cast<size_t>(i)] * w[static_cast<size_t>(i)];
  }
  const double rms_scale = std::sqrt(static_cast<double>(n) / std::max(1e-30, w2_sum));
  for (uint64_t i = 0; i < n; ++i) w[static_cast<size_t>(i)] *= rms_scale;
  for (uint64_t i = 0; i < n; ++i) y_out[i] = y[i] * w[static_cast<size_t>(i)];
  for (uint64_t j = 0; j < p; ++j) {
    const double *src = X + j * n;
    double *dst = X_out + j * n;
    for (uint64_t i = 0; i < n; ++i) dst[i] = src[i] * w[static_cast<size_t>(i)];
  }
}

}  // namespace bwen_varpro_emsc

#endif  // BWEN_VARPRO_EMSC_H
