#ifndef BWEN_VARPRO_SHIFT_H
#define BWEN_VARPRO_SHIFT_H
/* bwen_varpro_shift.h - Opt-in (enable_varpro = false default) 1D global VarPro
 * Catmull-Rom y-shift alignment (|delta| <= delta_max) + same-support 1-DOF BIC gate. */
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <utility>
#include <vector>
namespace bwen_varpro {
struct VarProConfig {
  bool enable_varpro = false;  // strictly disabled by default!
  double delta_max = 1.5, rho = 1e-4, bic_kappa = 2.2, delta_deadzone = 0.03, n_eff = 0.0;
  uint64_t k_target = 5ULL;
};
struct VarProResult {
  double delta_hat = 0.0, delta_raw_best = 0.0, out_neff = 0.0;
  double phi_0_star = 0.0, phi_best = 0.0, bic_gain = 0.0;
  bool accepted = false;
};
inline double dot_n(const double *a, const double *b, uint64_t n) {
  double s = 0.0;
  for (uint64_t i = 0; i < n; ++i) s += a[i] * b[i];
  return s;
}
inline double eval_lin(const double *c, int64_t ni, int64_t idx) {
  if (idx >= 0 && idx < ni) return c[idx];
  return (idx < 0) ? (c[0] + static_cast<double>(idx) * (c[1] - c[0]))
                   : (c[ni - 1] + static_cast<double>(idx - ni + 1) * (c[ni - 1] - c[ni - 2]));
}
inline void catmull_weights(double f, double h[4]) {
  const double f2 = f * f, f3 = f2 * f;
  h[0] = 0.5 * (-f + 2.0 * f2 - f3); h[1] = 0.5 * (2.0 - 5.0 * f2 + 3.0 * f3);
  h[2] = 0.5 * (f + 4.0 * f2 - 3.0 * f3); h[3] = 0.5 * (-f2 + f3);
}
inline void shift_catmull_rom_colmajor(const double *A, uint64_t n, uint64_t cols,
                                       double delta, double *out) {
  if (n == 0ULL || cols == 0ULL || A == nullptr || out == nullptr) return;
  if (std::fabs(delta) < 1e-15 || n < 2ULL) {
    if (out != A) std::memcpy(out, A, static_cast<size_t>(n * cols * 8ULL));
    return;
  }
  const int64_t k = static_cast<int64_t>(std::floor(delta)), ni = static_cast<int64_t>(n);
  double h[4]; catmull_weights(delta - static_cast<double>(k), h);
  std::vector<double> tmp(static_cast<size_t>(n));
  for (uint64_t j = 0; j < cols; ++j) {
    const double *src = A + j * n;
    double *dst = (A == out) ? tmp.data() : (out + j * n);
    for (int64_t i = 0; i < ni; ++i)
      dst[i] = h[0] * eval_lin(src, ni, i + k - 1) + h[1] * eval_lin(src, ni, i + k) +
               h[2] * eval_lin(src, ni, i + k + 1) + h[3] * eval_lin(src, ni, i + k + 2);
    if (A == out) std::memcpy(out + j * n, tmp.data(), static_cast<size_t>(n * 8ULL));
  }
}
inline void shift_catmull_rom_1d(const double *y, uint64_t n, double delta, double *y_out) {
  shift_catmull_rom_colmajor(y, n, 1ULL, delta, y_out);
}

inline double solve_small_nnls(const double *W, uint64_t n, const std::vector<uint32_t> &supp,
                               const double *y, double rho, std::vector<double> &u_out,
                               std::vector<double> *r_out = nullptr) {
  const size_t m = supp.size(); u_out.assign(m, 0.0);
  if (m == 0U) { if (r_out != nullptr) r_out->assign(y, y + n); return 0.5 * dot_n(y, y, n); }
  std::vector<double> G(m * m, 0.0), b(m, 0.0);
  for (size_t a = 0; a < m; ++a) {
    const double *wa = W + static_cast<uint64_t>(supp[a]) * n; b[a] = dot_n(wa, y, n);
    for (size_t c = a; c < m; ++c)
      G[a * m + c] = G[c * m + a] = dot_n(wa, W + static_cast<uint64_t>(supp[c]) * n, n);
    G[a * m + a] += std::max(rho, 1e-12);
  }
  for (int it = 0; it < 160; ++it) {
    double max_du = 0.0;
    for (size_t a = 0; a < m; ++a) {
      double rhs = b[a];
      for (size_t c = 0; c < m; ++c) if (c != a) rhs -= G[a * m + c] * u_out[c];
      const double un = std::max(0.0, rhs / std::max(G[a * m + a], 1e-30));
      max_du = std::max(max_du, std::fabs(un - u_out[a])); u_out[a] = un;
    }
    if (max_du <= 1e-13) break;
  }
  if (r_out != nullptr) r_out->resize(static_cast<size_t>(n));
  double r2 = 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    double fit = 0.0;
    for (size_t a = 0; a < m; ++a) fit += W[static_cast<uint64_t>(supp[a]) * n + i] * u_out[a];
    const double ri = y[i] - fit;
    if (r_out != nullptr) (*r_out)[static_cast<size_t>(i)] = ri;
    r2 += ri * ri;
  }
  return 0.5 * r2 + 0.5 * std::max(rho, 0.0) * dot_n(u_out.data(), u_out.data(), m);
}
inline bool has_comp_clash(const std::vector<uint32_t> &sp, uint32_t j, const uint32_t *cs) {
  const uint32_t cj = (cs != nullptr) ? cs[j] : j;
  for (uint32_t p : sp) if (p == j || ((cs != nullptr ? cs[p] : p) == cj)) return true;
  return false;
}
inline std::pair<double, std::vector<uint32_t>> eval_omp_varpro(
    const double *W, uint64_t n, uint64_t s, const double *y, const uint32_t *comp_s,
    uint64_t K, double rho, bool polish) {
  std::vector<double> cn_inv(static_cast<size_t>(s), 0.0), r(y, y + n), u;
  for (uint64_t j = 0; j < s; ++j)
    cn_inv[j] = 1.0 / std::max(std::sqrt(dot_n(W + j * n, W + j * n, n)), 1e-15);
  std::vector<uint32_t> supp;
  double obj = 0.5 * dot_n(y, y, n);
  for (uint64_t st = 0, k_lim = std::min(K, s); st < k_lim; ++st) {
    double best_sc = 0.0; uint32_t best_j = 0U;
    for (uint32_t j = 0; j < s; ++j) {
      if (has_comp_clash(supp, j, comp_s)) continue;
      const double sc = dot_n(W + static_cast<uint64_t>(j) * n, r.data(), n) * cn_inv[j];
      if (sc > best_sc) { best_sc = sc; best_j = j; }
    }
    if (!(best_sc > 0.0)) break;
    supp.push_back(best_j); obj = solve_small_nnls(W, n, supp, y, rho, u, &r);
  }
  for (int sw = 0; polish && sw < 2 && !supp.empty() && s > supp.size(); ++sw) {
    bool imp = false;
    for (size_t sl = 0; sl < supp.size(); ++sl) {
      std::vector<uint32_t> oth;
      for (size_t q = 0; q < supp.size(); ++q) if (q != sl) oth.push_back(supp[q]);
      solve_small_nnls(W, n, oth, y, rho, u, &r);
      for (uint32_t j = 0; j < s; ++j) {
        if (j == supp[sl] || has_comp_clash(oth, j, comp_s) ||
            dot_n(W + static_cast<uint64_t>(j) * n, r.data(), n) <= 0.0) continue;
        std::vector<uint32_t> tr = oth; tr.push_back(j);
        const double ot = solve_small_nnls(W, n, tr, y, rho, u);
        if (ot < obj - 1e-12) { obj = ot; supp[sl] = j; imp = true; }
      }
    }
    if (!imp) break;
  }
  return {obj, supp};
}
// Models y[i] ~= sum_j beta_j X_j(i + delta); emits aligned y_out[i] = y(i - delta_hat).
inline VarProResult align_spectrum_varpro(
    const double *X, uint64_t n, uint64_t p, const double *y, double *y_out,
    const VarProConfig &cfg = VarProConfig{}, const uint32_t *comp_id = nullptr) {
  VarProResult res;
  res.out_neff = static_cast<double>(n);
  if (y != nullptr && y_out != nullptr && y != y_out && n > 0ULL) {
    std::memcpy(y_out, y, static_cast<size_t>(n * sizeof(double)));
  }
  if (!cfg.enable_varpro || X == nullptr || y == nullptr || y_out == nullptr || n < 6ULL ||
      p == 0ULL || cfg.k_target == 0ULL || !std::isfinite(cfg.delta_max) || !(cfg.delta_max > 0.0))
    return res;
  for (uint64_t i = 0; i < n; ++i) if (!std::isfinite(y[i])) return res;
  for (uint64_t k = 0; k < n * p; ++k) if (!std::isfinite(X[k])) return res;
  if (!(dot_n(y, y, n) > 1e-30)) return res;
  const double dmax = std::min(cfg.delta_max, 4.0);
  std::vector<uint32_t> S;
  auto add_s = [&](uint32_t j) {
    if (S.size() < 32U && std::find(S.begin(), S.end(), j) == S.end()) S.push_back(j);
  };
  if (p <= 32ULL) { for (uint32_t j = 0; j < p; ++j) S.push_back(j); }
  else {
    std::vector<double> y_sh(static_cast<size_t>(n));
    for (int g = 0; g < 7 && S.size() < 32U; ++g) {
      shift_catmull_rom_1d(y, n, dmax - 2.0 * dmax * static_cast<double>(g) / 6.0, y_sh.data());
      const auto og =
          eval_omp_varpro(X, n, p, y_sh.data(), comp_id, cfg.k_target + 2ULL, cfg.rho, true);
      for (uint32_t j : og.second) add_s(j);
    }
    const std::vector<uint32_t> seeds = S;
    for (uint32_t sj : seeds) {
      if (comp_id == nullptr || S.size() >= 32U) break;
      for (uint32_t j = 0; j < p && S.size() < 32U; ++j) if (comp_id[j] == comp_id[sj]) add_s(j);
    }
    std::sort(S.begin(), S.end());
  }
  const uint64_t s = static_cast<uint64_t>(S.size());
  std::vector<double> X_S(static_cast<size_t>(n * s)), W_d(static_cast<size_t>(n * s)), u_tmp;
  std::vector<uint32_t> comp_S(static_cast<size_t>(s));
  for (uint64_t c = 0; c < s; ++c) {
    std::memcpy(X_S.data() + c * n, X + S[c] * n, static_cast<size_t>(n * 8ULL));
    comp_S[c] = (comp_id != nullptr) ? comp_id[S[c]] : S[c];
  }
  auto eval_d = [&](double d, bool pol) {
    shift_catmull_rom_colmajor(X_S.data(), n, s, d, W_d.data());
    return eval_omp_varpro(W_d.data(), n, s, y, comp_S.data(), cfg.k_target, cfg.rho, pol);
  };
  const double gr = 0.5 * (std::sqrt(5.0) - 1.0);
  auto golden_min = [&](auto &&fn, double a, double b) {
    double c = b - gr * (b - a), d = a + gr * (b - a), fc = fn(c), fd = fn(d);
    for (int it = 0; it < 12; ++it) {
      if (fc < fd) { b = d; d = c; fd = fc; c = b - gr * (b - a); fc = fn(c); }
      else { a = c; c = d; fc = fd; d = a + gr * (b - a); fd = fn(d); }
    }
    return 0.5 * (a + b);
  };
  const double phi_0 = eval_d(0.0, true).first, step = 2.0 * dmax / 20.0;
  double g_vals[21]; int b0 = 10, b1 = -1;
  for (int i = 0; i < 21; ++i) {
    if ((g_vals[i] = eval_d(-dmax + step * i, false).first) < g_vals[b0]) b0 = i;
  }
  for (int i = 0; i < 21; ++i)
    if (std::abs(i - b0) >= 2 && (b1 < 0 || g_vals[i] < g_vals[b1])) b1 = i;
  double best_delta = 0.0, best_phi = phi_0;
  std::vector<uint32_t> best_supp;
  for (int bi : {b0, b1}) {
    if (bi < 0) continue;
    const double ctr = -dmax + step * static_cast<double>(bi);
    const double d_opt = golden_min([&](double x) { return eval_d(x, false).first; },
                                    std::max(-dmax, ctr - step), std::min(dmax, ctr + step));
    const auto pol = eval_d(d_opt, true);
    if (pol.first < best_phi) { best_phi = pol.first; best_delta = d_opt; best_supp = pol.second; }
  }
  if (!best_supp.empty()) {
    auto ef = [&](double d) {
      shift_catmull_rom_colmajor(X_S.data(), n, s, d, W_d.data());
      return solve_small_nnls(W_d.data(), n, best_supp, y, cfg.rho, u_tmp);
    };
    const double df = golden_min(ef, std::max(-dmax, best_delta - step),
                                 std::min(dmax, best_delta + step)), ff = ef(df);
    if (ff <= best_phi) { best_phi = ff; best_delta = df; }
  }
  const double phi_0_same = best_supp.empty()
      ? phi_0 : solve_small_nnls(X_S.data(), n, best_supp, y, cfg.rho, u_tmp);
  const double ne0 = (std::isfinite(cfg.n_eff) && cfg.n_eff > 0.0)
                         ? std::max(cfg.n_eff, 2.0) : std::max(static_cast<double>(n), 2.0);
  res.out_neff = ne0;
  const double phi_0_star = std::min(phi_0, phi_0_same), lne = std::log(ne0);
  const double bic_gain = ne0 * std::log(std::max(phi_0_star, 1e-30) / std::max(best_phi, 1e-30)) -
                          (cfg.bic_kappa + (best_delta / 1.25) * (best_delta / 1.25)) * lne;
  const double same_gain = ne0 * std::log(std::max(phi_0_same, 1e-30) / std::max(best_phi, 1e-30));
  res.delta_raw_best = best_delta; res.phi_0_star = phi_0_star;
  res.phi_best = best_phi; res.bic_gain = bic_gain;
  res.accepted = (std::fabs(best_delta) >= cfg.delta_deadzone) &&
                 (bic_gain > 0.0) && (same_gain > cfg.bic_kappa * lne);
  if (res.accepted) {
    res.delta_hat = best_delta; shift_catmull_rom_1d(y, n, -best_delta, y_out);
    double h[4]; catmull_weights((-best_delta) - std::floor(-best_delta), h);
    const double r0 = dot_n(h, h, 4ULL), r1 = h[0] * h[1] + h[1] * h[2] + h[2] * h[3];
    const double r2 = h[0] * h[2] + h[1] * h[3], r3 = h[0] * h[3];
    const double tr2 = std::max(r0 * r0 + 2.0 * (r1 * r1 + r2 * r2 + r3 * r3), 1e-30);
    res.out_neff = std::max(2.0, ne0 * (r0 * r0) / tr2);
  }
  return res;
}
}  // namespace bwen_varpro
#endif  // BWEN_VARPRO_SHIFT_H
