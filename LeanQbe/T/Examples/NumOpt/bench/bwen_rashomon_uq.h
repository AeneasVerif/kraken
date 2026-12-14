#ifndef BWEN_RASHOMON_UQ_H
#define BWEN_RASHOMON_UQ_H
/*
 * bwen_rashomon_uq.h - Post-solver Extended BIC (EBIC_gamma), compound-deduplicated
 * Boltzmann inclusion probabilities, and Bartlett residual-ACF mismatch diagnostic.
 */
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>

namespace bwen_uq {
inline double log_binom_f64(uint64_t n_tot, uint64_t k) {
  if (k == 0ULL || k >= n_tot) return 0.0;
  return std::lgamma(static_cast<double>(n_tot) + 1.0) -
         std::lgamma(static_cast<double>(k) + 1.0) -
         std::lgamma(static_cast<double>(n_tot - k) + 1.0);
}
inline double eval_ebic(double rss, uint64_t n_raw, double n_eff,
                        uint64_t k, uint64_t n_comps, double gamma) {
  const double denom = (n_raw > 0ULL) ? static_cast<double>(n_raw) : 1.0;
  const double ne = (std::isfinite(n_eff) && n_eff >= 2.0) ? n_eff : 2.0;
  const double gm = (std::isfinite(gamma) && gamma >= 0.0) ? gamma : 0.0;
  const double safe_rss = (std::isfinite(rss) && rss > 0.0) ? rss : 0.0;
  return ne * std::log(std::max(safe_rss / denom, 1e-30)) +
         static_cast<double>(k) * std::log(ne) + 2.0 * gm * log_binom_f64(n_comps, k);
}
inline double bartlett_residual_neff(const double *r, uint64_t n, uint64_t max_lag = 0ULL) {
  if (r == nullptr || n == 0ULL) return 0.0;
  double mean = 0.0;
  for (uint64_t i = 0; i < n; ++i) {
    if (!std::isfinite(r[i])) return static_cast<double>(n);
    mean += r[i];
  }
  if (n < 4ULL) return static_cast<double>(n);
  mean /= static_cast<double>(n);
  double c0 = 0.0;
  for (uint64_t i = 0; i < n; ++i) c0 += (r[i] - mean) * (r[i] - mean);
  if (!(c0 > 1e-24)) return static_cast<double>(n);
  const uint64_t auto_cap = std::min<uint64_t>(n - 1ULL, std::max<uint64_t>(16ULL, n / 2ULL));
  const uint64_t l_cap = (max_lag > 0ULL) ? std::min<uint64_t>(max_lag, n - 1ULL) : auto_cap;
  double tau = 1.0;
  for (uint64_t lag = 1ULL; lag <= l_cap; ++lag) {
    double cl = 0.0;
    for (uint64_t i = 0; i + lag < n; ++i) cl += (r[i] - mean) * (r[i + lag] - mean);
    if (!(cl > 0.0)) break;
    tau += 2.0 * (1.0 - static_cast<double>(lag) / static_cast<double>(n)) * (cl / c0);
  }
  return std::max(1.0, std::min(static_cast<double>(n), static_cast<double>(n) / tau));
}

struct RashomonCandidate {
  double p_fit = 0.0;
  uint64_t k = 0;
  std::vector<uint32_t> supp;
  RashomonCandidate() = default;
  RashomonCandidate(double pf, uint64_t ki, std::vector<uint32_t> s)
      : p_fit(pf), k(ki), supp(std::move(s)) {}
  RashomonCandidate(double pf, std::vector<uint32_t> s)
      : p_fit(pf), k(s.size()), supp(std::move(s)) {}
};
struct RashomonUQConfig {
  double gamma = 0.5, n_eff = 0.0, null_p_fit = -1.0, bartlett_warn_ratio = 0.15;
  uint64_t bartlett_max_lag = 0ULL;
};
struct RashomonUQResult {
  bool ok = false, bartlett_mismatch_warn = false;
  uint64_t k_hat = 0ULL, n_distinct_models = 0ULL;
  double ebic_min = 0.0, bartlett_neff = 0.0, bartlett_neff_ratio = 1.0;
  std::vector<uint32_t> selected_cids, selected_supp;
  std::vector<double> model_probs;
  std::map<uint32_t, double> compound_pip;
  double pip(uint32_t cid) const {
    const auto it = compound_pip.find(cid);
    return (it != compound_pip.end()) ? it->second : 0.0;
  }
};

inline RashomonUQResult compute_rashomon_uq(
    uint64_t n, uint64_t p, const std::vector<RashomonCandidate> &pool,
    const uint32_t *comp_id = nullptr, const RashomonUQConfig &cfg = RashomonUQConfig{},
    const double *r_hat = nullptr) {
  RashomonUQResult out;
  if (n == 0ULL || p == 0ULL) return out;
  uint64_t n_comps = p;
  if (comp_id != nullptr) {
    std::vector<uint32_t> u(comp_id, comp_id + p);
    std::sort(u.begin(), u.end());
    u.erase(std::unique(u.begin(), u.end()), u.end());
    n_comps = static_cast<uint64_t>(u.size());
  }
  std::map<std::vector<uint32_t>, std::pair<double, std::vector<uint32_t>>> by_cset;
  if (std::isfinite(cfg.null_p_fit) && cfg.null_p_fit >= 0.0) {
    by_cset[{}] = {2.0 * cfg.null_p_fit, {}};
  }
  for (const auto &c : pool) {
    if (!std::isfinite(c.p_fit) || c.p_fit < 0.0 || c.k > c.supp.size()) continue;
    std::vector<uint32_t> sp, cs;
    bool valid = true;
    for (uint64_t idx = 0; idx < c.k; ++idx) {
      const uint32_t j = c.supp[static_cast<size_t>(idx)];
      if (static_cast<uint64_t>(j) >= p) { valid = false; break; }
      sp.push_back(j);
      cs.push_back((comp_id != nullptr) ? comp_id[j] : j);
    }
    if (!valid) continue;
    std::sort(cs.begin(), cs.end());
    cs.erase(std::unique(cs.begin(), cs.end()), cs.end());
    const double rss = 2.0 * c.p_fit;
    auto it = by_cset.find(cs);
    if (it == by_cset.end() || rss < it->second.first) by_cset[std::move(cs)] = {rss, sp};
  }
  if (by_cset.empty()) return out;
  const double ne = (std::isfinite(cfg.n_eff) && cfg.n_eff > 0.0)
                        ? std::max(cfg.n_eff, 2.0) : std::max(static_cast<double>(n), 2.0);
  const double gm = (std::isfinite(cfg.gamma) && cfg.gamma >= 0.0) ? cfg.gamma : 0.5;
  struct Scored { double ebic; std::vector<uint32_t> cset, supp; };
  std::vector<Scored> sc;
  sc.reserve(by_cset.size());
  for (auto &kv : by_cset) {
    sc.push_back({eval_ebic(kv.second.first, n, ne, kv.first.size(), n_comps, gm),
                  kv.first, std::move(kv.second.second)});
  }
  std::sort(sc.begin(), sc.end(), [](const Scored &a, const Scored &b) {
    if (a.ebic != b.ebic) return a.ebic < b.ebic;
    return (a.cset.size() != b.cset.size()) ? (a.cset.size() < b.cset.size()) : (a.cset < b.cset);
  });
  out.ok = true; out.ebic_min = sc[0].ebic;
  out.k_hat = static_cast<uint64_t>(sc[0].cset.size());
  out.selected_cids = sc[0].cset; out.selected_supp = sc[0].supp;
  out.n_distinct_models = static_cast<uint64_t>(sc.size());
  out.model_probs.resize(sc.size(), 0.0);
  double w_sum = 0.0;
  for (size_t m = 0; m < sc.size(); ++m) {
    const double d_ic = std::min(std::max(0.0, sc[m].ebic - out.ebic_min), 200.0);
    w_sum += (out.model_probs[m] = std::exp(-0.5 * d_ic));
  }
  for (size_t m = 0; m < sc.size(); ++m) {
    if ((out.model_probs[m] /= std::max(w_sum, 1e-30)) >= 1e-16) {
      for (uint32_t cid : sc[m].cset) out.compound_pip[cid] += out.model_probs[m];
    }
  }
  for (auto &kv : out.compound_pip) kv.second = std::min(1.0, std::max(0.0, kv.second));
  out.bartlett_neff = (r_hat != nullptr) ? bartlett_residual_neff(r_hat, n, cfg.bartlett_max_lag)
                                         : static_cast<double>(n);
  out.bartlett_neff_ratio = out.bartlett_neff / static_cast<double>(n);
  const double thr = (std::isfinite(cfg.bartlett_warn_ratio) && cfg.bartlett_warn_ratio > 0.0)
                         ? cfg.bartlett_warn_ratio : 0.15;
  out.bartlett_mismatch_warn = (r_hat != nullptr) && (out.bartlett_neff_ratio < thr);
  return out;
}

}  // namespace bwen_uq
#endif  // BWEN_RASHOMON_UQ_H
