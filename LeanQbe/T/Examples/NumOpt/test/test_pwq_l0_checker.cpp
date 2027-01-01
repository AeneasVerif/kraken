/*
 * test_pwq_l0_checker.cpp - Exhaustive C(p, K) oracle, hostile binary tampering,
 * and blind signal-diagnostics verification suite for `bwen_pwq_l0_checker.h` (PWC1)
 * and `bwen_pwq_l0_solver.h`.
 */

#include "../bench/bwen_pwq_l0_solver.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <random>
#include <string>
#include <vector>

using namespace bwen_pwq;

namespace {

static void wr_u64_vec(std::vector<uint8_t> &b, size_t off, uint64_t v) {
  std::memcpy(b.data() + off, &v, 8U);
}
static void wr_f64_vec(std::vector<uint8_t> &b, size_t off, double v) {
  wr_u64_vec(b, off, c0_f64_to_bits(v));
}
static uint64_t rd_u64_vec(const std::vector<uint8_t> &b, size_t off) {
  uint64_t v = 0ULL;
  std::memcpy(&v, b.data() + off, 8U);
  return v;
}

/* Completely independent exact convex PWQ oracle on a fixed support. */
double indep_pwq_primal(const PwqNormProb &prob, const std::vector<uint32_t> &supp,
                        const std::vector<double> &u) {
  double f = 0.0;
  for (uint64_t i = 0ULL; i < prob.n; ++i) {
    double pred = 0.0;
    for (size_t a = 0U; a < supp.size(); ++a) {
      pred += prob.X[static_cast<uint64_t>(supp[a]) * prob.n + i] * u[a];
    }
    const double r = prob.y[i] - pred;
    const double wp = prob.w_pos[i], wn = prob.w_neg[i];
    const double dl = prob.d_lo[i], dh = prob.d_hi[i];
    if (r >= 0.0) {
      if (wp > 0.0) {
        if (wp * r <= dh) f += 0.5 * wp * r * r;
        else f += dh * r - 0.5 * dh * dh / wp;
      }
    } else {
      if (wn > 0.0) {
        if (wn * r >= dl) f += 0.5 * wn * r * r;
        else f += dl * r - 0.5 * dl * dl / wn;
      }
    }
  }
  for (size_t a = 0U; a < supp.size(); ++a) {
    const uint32_t j = supp[a];
    const double v = u[a];
    if (v != 0.0) {
      f += prob.lam0[j] + ((v > 0.0) ? prob.lam_pos[j] * v : prob.lam_neg[j] * (-v)) +
           0.5 * prob.rho[j] * v * v;
    }
  }
  return f;
}

double indep_solve_support(const PwqNormProb &prob, const std::vector<uint32_t> &supp,
                           bool min_effect, double dmin, std::vector<double> &u_best) {
  const size_t m = supp.size();
  u_best.assign(m, 0.0);
  if (m == 0U) return indep_pwq_primal(prob, supp, u_best);

  std::vector<std::vector<int>> sign_combos(1);
  for (size_t a = 0U; a < m; ++a) {
    const uint32_t j = supp[a];
    std::vector<int> opts;
    if (min_effect) {
      if (prob.hi[j] >= std::max(prob.lo[j], dmin) && prob.hi[j] > 0.0) opts.push_back(1);
      if (-prob.lo[j] >= std::max(-prob.hi[j], dmin) && prob.lo[j] < 0.0) opts.push_back(-1);
    } else {
      opts.push_back(0);
    }
    if (opts.empty()) return std::numeric_limits<double>::infinity();
    std::vector<std::vector<int>> next;
    for (const auto &sc : sign_combos) {
      for (int o : opts) {
        auto s2 = sc;
        s2.push_back(o);
        next.push_back(std::move(s2));
      }
    }
    sign_combos = std::move(next);
  }

  double best_val = std::numeric_limits<double>::infinity();
  std::vector<double> L_col(m, 0.0);
  for (size_t a = 0U; a < m; ++a) {
    const double *xa = prob.X + static_cast<uint64_t>(supp[a]) * prob.n;
    double l = 0.0;
    for (uint64_t i = 0ULL; i < prob.n; ++i) {
      l += std::max(prob.w_pos[i], prob.w_neg[i]) * xa[i] * xa[i];
    }
    L_col[a] = l + prob.rho[supp[a]];
  }

  for (const auto &sc : sign_combos) {
    std::vector<double> lo(m), hi(m), u(m);
    for (size_t a = 0U; a < m; ++a) {
      const uint32_t j = supp[a];
      if (sc[a] == 1) { lo[a] = std::max(prob.lo[j], dmin); hi[a] = prob.hi[j]; }
      else if (sc[a] == -1) { lo[a] = prob.lo[j]; hi[a] = std::min(prob.hi[j], -dmin); }
      else { lo[a] = prob.lo[j]; hi[a] = prob.hi[j]; }
      u[a] = std::min(hi[a], std::max(lo[a], 0.0));
    }

    std::vector<double> r(static_cast<size_t>(prob.n), 0.0);
    for (uint64_t i = 0ULL; i < prob.n; ++i) {
      double pr = 0.0;
      for (size_t a = 0U; a < m; ++a) {
        pr += prob.X[static_cast<uint64_t>(supp[a]) * prob.n + i] * u[a];
      }
      r[i] = prob.y[i] - pr;
    }
    for (int it = 0; it < 2000; ++it) {
      double md = 0.0;
      for (size_t a = 0U; a < m; ++a) {
        const uint32_t j = supp[a];
        const double *xj = prob.X + static_cast<uint64_t>(j) * prob.n;
        double g = 0.0;
        for (uint64_t i = 0ULL; i < prob.n; ++i) {
          const double ri = r[i];
          double df = 0.0;
          if (ri >= 0.0) {
            if (prob.w_pos[i] > 0.0) df = std::min(prob.d_hi[i], prob.w_pos[i] * ri);
          } else {
            if (prob.w_neg[i] > 0.0) df = std::max(prob.d_lo[i], prob.w_neg[i] * ri);
          }
          g += xj[i] * df;
        }
        const double L = std::max(L_col[a], 1e-12);
        const double z = (L - prob.rho[j]) * u[a] + g;
        double nb = 0.0;
        if (z > prob.lam_pos[j] && hi[a] > 0.0) nb = std::min(hi[a], (z - prob.lam_pos[j]) / L);
        else if (z < -prob.lam_neg[j] && lo[a] < 0.0) nb = std::max(lo[a], (z + prob.lam_neg[j]) / L);
        else nb = std::min(hi[a], std::max(lo[a], 0.0));
        nb = std::min(hi[a], std::max(lo[a], nb));
        const double d = nb - u[a];
        if (d != 0.0) {
          u[a] = nb;
          for (uint64_t i = 0ULL; i < prob.n; ++i) r[i] -= d * xj[i];
          md = std::max(md, std::fabs(d));
        }
      }
      if (md < 1e-13) break;
    }
    const double fv = indep_pwq_primal(prob, supp, u);
    if (fv < best_val) { best_val = fv; u_best = u; }
  }
  return best_val;
}

struct OracleResult {
  double best_obj = std::numeric_limits<double>::infinity();
  std::vector<uint32_t> best_supp;
  std::vector<double> topM_objs;
};

OracleResult run_brute_force_oracle(const PwqProblem &prob_in, const PwqConfig &cfg) {
  PwqNormProb prob;
  if (!detail::materialize_prob(prob_in, cfg.comp_distinct, prob)) {
    std::fprintf(stderr, "FATAL: materialize_prob failed in oracle\n");
    std::exit(2);
  }
  OracleResult res;
  std::vector<std::pair<double, std::vector<uint32_t>>> all_evals;
  std::vector<uint32_t> cur;
  std::vector<uint8_t> used_comp(static_cast<size_t>(prob.n_comps), 0u);

  auto dfs = [&](auto &&self, uint32_t start) -> void {
    if (!cfg.exact_k || cur.size() == cfg.K) {
      std::vector<double> u;
      const double f = indep_solve_support(prob, cur, cfg.min_effect, cfg.delta_min, u);
      if (std::isfinite(f)) {
        bool ok_nnz = true;
        if (cfg.exact_k) {
          for (double v : u) if (v == 0.0) ok_nnz = false;
        }
        if (ok_nnz) {
          std::vector<uint32_t> act_s;
          for (size_t a = 0U; a < cur.size(); ++a) {
            if (std::fabs(u[a]) > 1e-12) act_s.push_back(cur[a]);
          }
          if (!cfg.exact_k || act_s.size() == cfg.K) all_evals.emplace_back(f, std::move(act_s));
        }
      }
    }
    if (cur.size() == cfg.K) return;
    for (uint32_t j = start; j < static_cast<uint32_t>(prob.p); ++j) {
      if (cfg.comp_distinct && used_comp[prob.comp_id[j]]) continue;
      cur.push_back(j);
      if (cfg.comp_distinct) used_comp[prob.comp_id[j]] = 1u;
      self(self, j + 1u);
      if (cfg.comp_distinct) used_comp[prob.comp_id[j]] = 0u;
      cur.pop_back();
    }
  };
  dfs(dfs, 0u);

  std::sort(all_evals.begin(), all_evals.end(),
            [](const auto &a, const auto &b) { return a.first < b.first; });
  std::vector<std::pair<double, std::vector<uint32_t>>> uniq;
  for (const auto &e : all_evals) {
    bool seen = false;
    for (const auto &u : uniq) if (u.second == e.second) { seen = true; break; }
    if (!seen) uniq.push_back(e);
  }
  if (!uniq.empty()) {
    res.best_obj = uniq[0].first;
    res.best_supp = uniq[0].second;
    for (size_t i = 0U; i < std::min<size_t>(uniq.size(), static_cast<size_t>(cfg.M)); ++i) {
      res.topM_objs.push_back(uniq[i].first);
    }
  }
  return res;
}

struct CaseSpec {
  std::string name;
  uint64_t n, p, K, M, seed;
  double w_pos_val, w_neg_val, clip_frac, huber_pos, huber_neg;
  double rho_val, lam1_val, lam0_val;
  bool signed_X, signed_beta, finite_box, comp_distinct, exact_k, min_effect;
  double delta_min;
  bool add_pos_interferent;
};

struct SavedCase {
  PwqNormProb norm;
  PwqCert cert;
  std::vector<uint8_t> prob_bytes;
  std::vector<uint8_t> cert_bytes;
  std::vector<double> X, y;
};

bool run_oracle_case(const CaseSpec &cs, int &unsound_cnt, int &miss_cnt,
                     SavedCase *save_out = nullptr) {
  std::mt19937_64 rng(cs.seed);
  std::normal_distribution<double> nd(0.0, 1.0);
  std::uniform_real_distribution<double> ud(0.0, 1.0);

  const uint64_t n = cs.n, p = cs.p;
  std::vector<double> X(static_cast<size_t>(n * p));
  for (uint64_t j = 0ULL; j < p; ++j) {
    double n2 = 0.0;
    for (uint64_t i = 0ULL; i < n; ++i) {
      double v = cs.signed_X ? nd(rng) : std::fabs(nd(rng)) + 0.05;
      if (!cs.signed_X) {
        const double center = static_cast<double>((j * 7ULL + 3ULL) % n);
        const double dist = static_cast<double>(i) - center;
        v = std::exp(-0.5 * dist * dist / 9.0) + 0.08 * ud(rng);
      }
      X[j * n + i] = v;
      n2 += v * v;
    }
    const double inv = 1.0 / std::sqrt(std::max(n2, 1e-12));
    for (uint64_t i = 0ULL; i < n; ++i) X[j * n + i] *= inv;
  }

  std::vector<uint32_t> comp(static_cast<size_t>(p));
  for (uint64_t j = 0ULL; j < p; ++j) {
    comp[static_cast<size_t>(j)] = static_cast<uint32_t>(cs.comp_distinct ? (j / 2ULL) : j);
  }

  std::vector<double> y(static_cast<size_t>(n), 0.0);
  for (uint64_t a = 0ULL; a < cs.K; ++a) {
    const uint64_t col = cs.comp_distinct ? ((a * 2ULL) % p) : ((a * 3ULL + 1ULL) % p);
    double w = 2.0 - 0.35 * static_cast<double>(a);
    if (cs.signed_beta && (a % 2ULL == 1ULL)) w = -w;
    for (uint64_t i = 0ULL; i < n; ++i) y[i] += w * X[col * n + i];
  }
  for (uint64_t i = 0ULL; i < n; ++i) y[i] += 0.05 * nd(rng);
  if (cs.add_pos_interferent) {
    const uint64_t c0 = n / 2ULL;
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double d = static_cast<double>(i) - static_cast<double>(c0);
      y[i] += 0.85 * std::exp(-0.5 * d * d / 6.0);
    }
  }

  std::vector<double> wp(static_cast<size_t>(n), cs.w_pos_val);
  std::vector<double> wn(static_cast<size_t>(n), cs.w_neg_val);
  std::vector<double> dl(static_cast<size_t>(n),
                         (cs.huber_neg > 0.0) ? (-cs.huber_neg) : ((cs.w_neg_val > 0.0) ? iv_ninf() : 0.0));
  std::vector<double> dh(static_cast<size_t>(n),
                         (cs.huber_pos > 0.0) ? cs.huber_pos : ((cs.w_pos_val > 0.0) ? iv_pinf() : 0.0));

  if (cs.clip_frac > 0.0) {
    std::vector<double> ys = y;
    std::sort(ys.begin(), ys.end());
    const size_t idx_c = static_cast<size_t>((1.0 - cs.clip_frac) * static_cast<double>(n - 1ULL));
    const double a_clip = ys[idx_c];
    for (uint64_t i = 0ULL; i < n; ++i) {
      if (y[i] >= a_clip) { y[i] = a_clip; wn[i] = 0.0; dl[i] = 0.0; }
    }
  }

  std::vector<double> rho(static_cast<size_t>(p), cs.rho_val);
  std::vector<double> l1(static_cast<size_t>(p), cs.lam1_val);
  std::vector<double> l0(static_cast<size_t>(p), cs.lam0_val);
  std::vector<double> lo(static_cast<size_t>(p), cs.signed_beta ? (cs.finite_box ? -4.0 : iv_ninf()) : 0.0);
  std::vector<double> hi(static_cast<size_t>(p), cs.finite_box ? 4.0 : iv_pinf());

  PwqProblem prob;
  prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
  prob.w_pos = wp.data(); prob.w_neg = wn.data(); prob.d_lo = dl.data(); prob.d_hi = dh.data();
  prob.lam_pos = l1.data(); prob.lam_neg = l1.data(); prob.rho = rho.data();
  prob.lo = lo.data(); prob.hi = hi.data(); prob.lam0 = l0.data();
  prob.comp_id = cs.comp_distinct ? comp.data() : nullptr;

  PwqConfig cfg;
  cfg.K = cs.K; cfg.M = cs.M; cfg.rel_tol = 1e-5; cfg.delta_min = cs.delta_min;
  cfg.max_nodes = 100000ULL; cfg.timeout_us = 10000000ULL;
  cfg.exact_k = cs.exact_k; cfg.comp_distinct = cs.comp_distinct;
  cfg.min_effect = cs.min_effect; cfg.use_obbt = true; cfg.use_screening = true;
  cfg.emit_cert = true; cfg.verify_stage2 = true;

  const OracleResult oracle = run_brute_force_oracle(prob, cfg);
  const PwqResult sol = solve_pwq_l0(prob, cfg);

  const double p_star = oracle.best_obj;
  const double p_m_oracle = (oracle.topM_objs.size() >= cfg.M) ? oracle.topM_objs[cfg.M - 1ULL] : p_star;
  const double tol_allow = cfg.rel_tol * std::max(1.0, std::fabs(p_m_oracle)) + 1e-8;
  const double p_cut_sol = (sol.pool.size() == cfg.M) ? sol.pool.back().P_hi : sol.obj;

  const bool d_lo_sound = sol.stage2_ok && (sol.stage2_D_lo <= p_m_oracle + 1e-9);
  const bool p_hi_sound = sol.stage2_ok && (sol.stage2_P_hi >= p_star - 1e-9);
  const bool no_miss = sol.certified && sol.stage2_ok &&
                       (sol.stage2_P_hi <= p_star + tol_allow) &&
                       (p_cut_sol <= p_m_oracle + tol_allow);

  if (!d_lo_sound || !p_hi_sound) ++unsound_cnt;
  if (!no_miss) ++miss_cnt;

  std::printf(
      "  [%s] %-26s n=%2llu p=%2llu K=%llu M=%llu | P*=%9.5f D_lo=%9.5f P_hi=%9.5f "
      "| nodes=%4llu leaves=%4llu obbt=%d | s2=%d err=%llu\n",
      (d_lo_sound && p_hi_sound && no_miss) ? "PASS" : "FAIL",
      cs.name.c_str(),
      static_cast<unsigned long long>(n), static_cast<unsigned long long>(p),
      static_cast<unsigned long long>(cs.K), static_cast<unsigned long long>(cs.M),
      p_star, sol.stage2_D_lo, sol.stage2_P_hi,
      static_cast<unsigned long long>(sol.nodes),
      static_cast<unsigned long long>(sol.stage2_leaves),
      sol.obbt_used ? 1 : 0,
      sol.stage2_ok ? 1 : 0,
      static_cast<unsigned long long>(sol.stage2_err));

  if (save_out) {
    save_out->X = X;
    save_out->y = y;
    PwqProblem pcopy = prob;
    pcopy.X = save_out->X.data();
    pcopy.y = save_out->y.data();
    detail::materialize_prob(pcopy, cfg.comp_distinct, save_out->norm);
    save_out->cert = sol.cert;
    save_out->prob_bytes = sol.prob_bytes;
    save_out->cert_bytes = sol.cert_bytes;
  }

  return d_lo_sound && p_hi_sound && no_miss;
}

bool test_diagnostics() {
  std::printf("\n=== Blind Signal Diagnostics (AutoPlateau + Skew/Kurtosis Gate) ===\n");
  int pass = 0, tot = 0;
  auto chk = [&](const char *name, bool ok) {
    ++tot;
    if (ok) ++pass;
    std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", name);
  };

  // 1. AutoPlateau: exact ADC rail ties above od_guard
  {
    const uint64_t n = 128ULL;
    std::vector<double> y(n, 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double d = static_cast<double>(i) - 64.0;
      y[i] = std::min(1.8, 2.8 * std::exp(-0.5 * d * d / 25.0));
    }
    const auto r = detect_flat_top_plateaus(y.data(), n, 1.2);
    chk("D01_AutoPlateau_exact_ties", r.kind == 2 && r.n_flagged >= 5ULL && r.mask[64] == 1u);
  }

  // 2. AutoPlateau: noisy flat-top plateau (steep shoulders + compressed flat top)
  {
    std::mt19937_64 rng(77701ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    const uint64_t n = 200ULL;
    std::vector<double> y(n, 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double d = static_cast<double>(i) - 100.0;
      const double raw = 3.2 * std::exp(-0.5 * d * d / 64.0) + 0.03 * nd(rng);
      if (raw >= 1.8) y[i] = 1.8 + 0.002 * nd(rng);
      else y[i] = raw;
    }
    const auto r = detect_flat_top_plateaus(y.data(), n, 1.2);
    chk("D02_AutoPlateau_noisy_plateau", r.kind == 3 && r.n_flagged >= 10ULL && r.mask[100] == 1u);
  }

  // 3. AutoPlateau: below od_guard skipped
  {
    const uint64_t n = 128ULL;
    std::vector<double> y(n, 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double d = static_cast<double>(i) - 64.0;
      y[i] = std::min(0.8, 1.4 * std::exp(-0.5 * d * d / 25.0));
    }
    const auto r = detect_flat_top_plateaus(y.data(), n, 1.2);
    chk("D03_AutoPlateau_od_guard_skip", r.kind == 1 && r.n_flagged == 0ULL);
  }

  // 4. AutoPlateau: 100 unclipped smooth peaks + white Gaussian noise -> 0 false triggers
  {
    std::mt19937_64 rng(88801ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    int fp = 0;
    for (int trial = 0; trial < 100; ++trial) {
      const uint64_t n = 256ULL;
      std::vector<double> y(n, 0.0);
      for (uint64_t i = 0ULL; i < n; ++i) {
        const double d1 = static_cast<double>(i) - 80.0;
        const double d2 = static_cast<double>(i) - 175.0;
        y[i] = 1.9 * std::exp(-0.5 * d1 * d1 / 36.0) +
               1.4 * std::exp(-0.5 * d2 * d2 / 25.0) + 0.05 * nd(rng);
      }
      const auto r = detect_flat_top_plateaus(y.data(), n, 1.2);
      if (r.n_flagged > 0ULL) ++fp;
    }
    chk("D04_AutoPlateau_zero_FP_white_peaks", fp == 0);
  }

  // 5. Skew/Kurtosis gate: 100 independent white Gaussian residuals -> 0 false triggers
  {
    std::mt19937_64 rng(99901ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    int fp = 0;
    for (int trial = 0; trial < 100; ++trial) {
      const uint64_t n = 256ULL;
      std::vector<double> r0(n);
      for (uint64_t i = 0ULL; i < n; ++i) r0[i] = 0.05 * nd(rng);
      const auto g = eval_residual_skew_kurt_gate(r0.data(), n);
      if (g.triggered) ++fp;
    }
    chk("D05_SkewKurtGate_zero_FP_white_100", fp == 0);
  }

  // 6. Skew/Kurtosis gate: positive unmodeled interferent peak triggers cleanly
  {
    std::mt19937_64 rng(99902ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    const uint64_t n = 256ULL;
    std::vector<double> r0(n);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double d = static_cast<double>(i) - 120.0;
      r0[i] = 0.05 * nd(rng) + 0.8 * std::exp(-0.5 * d * d / 16.0);
    }
    const auto g = eval_residual_skew_kurt_gate(r0.data(), n);
    chk("D06_SkewKurtGate_pos_interferent", g.triggered && g.z_skew0 > 4.5);
  }

  // 7. Skew/Kurtosis gate: narrow positive burst atop slow sinusoidal drift triggers via r_hp/d2
  {
    std::mt19937_64 rng(99903ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    const uint64_t n = 256ULL;
    std::vector<double> r0(n);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double t = static_cast<double>(i) / static_cast<double>(n);
      const double d = static_cast<double>(i) - 180.0;
      r0[i] = 0.4 * std::sin(6.28318530718 * t) + 0.02 * nd(rng) +
              0.35 * std::exp(-0.5 * d * d / 4.0);
    }
    const auto g = eval_residual_skew_kurt_gate(r0.data(), n);
    chk("D07_SkewKurtGate_burst_on_drift", g.triggered);
  }

  std::printf("Diagnostics Summary: %d / %d PASSED\n", pass, tot);
  return pass == tot;
}

bool test_cr_regressions() {
  std::printf("\n=== PWQ-L0 Edge-Case & Adversarial Fix Regressions ===\n");
  int pass = 0, tot = 0;
  auto chk = [&](const char *name, bool ok) {
    ++tot;
    if (ok) ++pass;
    std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", name);
  };

  // R01: K > MAX_K and K == 0 cleanly rejected without stack overflow / OOB
  {
    const uint64_t n = 4ULL, p = 70ULL;
    std::vector<double> X(n * p, 0.1), y(n, 1.0);
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    PwqConfig cfg; cfg.K = MAX_K + 1ULL; cfg.M = 1ULL;
    const auto r_big = solve_pwq_l0(prob, cfg);
    cfg.K = 0ULL;
    const auto r_zero = solve_pwq_l0(prob, cfg);
    chk("R01_K_gt_MAX_K_and_K0_rejected", !r_big.certified && !r_big.stage2_ok && !r_zero.certified);
  }

  // R02: Invalid rel_tol and min_effect / delta_min cleanly rejected
  {
    std::vector<double> X = {1.0, 0.0, 0.0, 1.0}, y = {1.0, 0.5};
    PwqProblem prob; prob.n = 2ULL; prob.p = 2ULL; prob.X = X.data(); prob.y = y.data();
    bool ok = true;
    for (double bad_tol : {-1e-4, iv_qnan(), iv_pinf()}) {
      PwqConfig c; c.K = 1ULL; c.M = 1ULL; c.rel_tol = bad_tol;
      if (solve_pwq_l0(prob, c).certified) ok = false;
    }
    for (double bad_dm : {0.0, -0.5, iv_qnan(), iv_pinf()}) {
      PwqConfig c; c.K = 1ULL; c.M = 1ULL; c.min_effect = true; c.delta_min = bad_dm;
      if (solve_pwq_l0(prob, c).certified) ok = false;
    }
    chk("R02_Invalid_rel_tol_and_min_effect", ok);
  }

  // R03: Minimal n=1, p=1, K=1 exact solve + Stage-2 verify
  {
    double X1[1] = {2.0}, y1[1] = {3.0}, rho1[1] = {0.1};
    PwqProblem prob; prob.n = 1ULL; prob.p = 1ULL; prob.X = X1; prob.y = y1; prob.rho = rho1;
    PwqConfig cfg; cfg.K = 1ULL; cfg.M = 1ULL; cfg.rel_tol = 1e-6;
    const auto r = solve_pwq_l0(prob, cfg);
    const double u_star = 6.0 / 4.1;
    const double p_star = 0.5 * (3.0 - 2.0 * u_star) * (3.0 - 2.0 * u_star) + 0.05 * u_star * u_star;
    chk("R03_Minimal_n1_p1_K1", r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK &&
        std::fabs(r.stage2_P_hi - p_star) <= 1e-6);
  }

  // R04: pool.size() < M with wide P_hi spread (P1-1: tol_abs uses pool.back().P_hi)
  {
    const uint64_t n = 8ULL, p = 2ULL;
    std::vector<double> X(n * p, 0.0), y(n, 0.0), rho(p, 0.0), l1(p, 1e-4);
    X[0 * n + 0] = 1.0; X[1 * n + 1] = 1.0;
    y[0] = 200.0; y[1] = 1.0; y[2] = 0.01;
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.rho = rho.data(); prob.lam_pos = l1.data(); prob.lam_neg = l1.data();
    PwqConfig cfg; cfg.K = 1ULL; cfg.M = 10ULL; cfg.rel_tol = 1e-5; cfg.use_obbt = false;
    const auto r = solve_pwq_l0(prob, cfg);
    const double exp_tol = f64_mul_hi(cfg.rel_tol, iv_max(1.0, iv_abs(r.pool.back().P_hi)));
    chk("R04_Pool_lt_M_wide_Phi",
        r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK &&
        r.pool.size() < cfg.M && r.pool.back().P_hi > 100.0 * r.pool.front().P_hi &&
        r.cert.tol_abs == exp_tol);
  }

  // R05a: Unbounded rho=0 signed X with lam1 > 0 (P1-3a closed leaf dual feasibility)
  {
    std::mt19937_64 rng(202601ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    const uint64_t n = 12ULL, p = 4ULL;
    std::vector<double> X(n * p), y(n, 0.0), rho(p, 0.0), l1(p, 0.25);
    std::vector<double> lo(p, iv_ninf()), hi(p, iv_pinf());
    for (uint64_t j = 0ULL; j < p; ++j) {
      double n2 = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) { X[j * n + i] = nd(rng); n2 += X[j * n + i] * X[j * n + i]; }
      const double inv = 1.0 / std::sqrt(n2);
      for (uint64_t i = 0ULL; i < n; ++i) X[j * n + i] *= inv;
    }
    for (uint64_t i = 0ULL; i < n; ++i) y[i] = 1.6 * X[0 * n + i] - 1.3 * X[2 * n + i] + 0.05 * nd(rng);
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.rho = rho.data(); prob.lam_pos = l1.data(); prob.lam_neg = l1.data();
    prob.lo = lo.data(); prob.hi = hi.data();
    PwqConfig cfg; cfg.K = 2ULL; cfg.M = 1ULL; cfg.rel_tol = 1e-5; cfg.exact_k = true;
    const auto oracle = run_brute_force_oracle(prob, cfg);
    const auto r = solve_pwq_l0(prob, cfg);
    chk("R05a_Unbounded_rho0_signed_X",
        r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK &&
        std::fabs(r.stage2_P_hi - oracle.best_obj) <= 1e-4);
  }

  // R05b: Unbounded rho=0 Huber loss with lam1 > 0 (P1-3a)
  {
    std::mt19937_64 rng(202602ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    const uint64_t n = 12ULL, p = 4ULL;
    std::vector<double> X(n * p), y(n, 0.0), rho(p, 0.0), l1(p, 0.30);
    std::vector<double> lo(p, iv_ninf()), hi(p, iv_pinf()), dl(n, -0.6), dh(n, 0.6);
    for (uint64_t j = 0ULL; j < p; ++j) {
      double n2 = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) { X[j * n + i] = nd(rng); n2 += X[j * n + i] * X[j * n + i]; }
      const double inv = 1.0 / std::sqrt(n2);
      for (uint64_t i = 0ULL; i < n; ++i) X[j * n + i] *= inv;
    }
    for (uint64_t i = 0ULL; i < n; ++i) y[i] = 1.5 * X[1 * n + i] - 1.1 * X[3 * n + i] + 0.04 * nd(rng);
    y[0] += 3.0;  // Huber-saturated outlier
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.d_lo = dl.data(); prob.d_hi = dh.data();
    prob.rho = rho.data(); prob.lam_pos = l1.data(); prob.lam_neg = l1.data();
    prob.lo = lo.data(); prob.hi = hi.data();
    PwqConfig cfg; cfg.K = 2ULL; cfg.M = 1ULL; cfg.rel_tol = 1e-5;
    const auto oracle = run_brute_force_oracle(prob, cfg);
    const auto r = solve_pwq_l0(prob, cfg);
    chk("R05b_Unbounded_rho0_Huber",
        r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK &&
        std::fabs(r.stage2_P_hi - oracle.best_obj) <= 1e-4);
  }

  // R06: Uncertified exits never emit unsound lb > obj or fake lb == best_P_hi (P1-3b)
  {
    const uint64_t n = 6ULL, p = 3ULL;
    std::vector<double> X(n * p, 0.0), y(n, 1.0), rho(p, 0.0), lo(p, iv_ninf()), hi(p, iv_pinf());
    X[0] = 1.0; X[n + 1] = 1.0; X[2 * n + 2] = 1.0;
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.rho = rho.data(); prob.lo = lo.data(); prob.hi = hi.data();
    PwqConfig cfg; cfg.K = 1ULL; cfg.M = 1ULL; cfg.max_nodes = 8ULL; cfg.use_obbt = false;
    const auto r_unb = solve_pwq_l0(prob, cfg);

    // Also infeasible exact_k + min_effect box: lo=0, hi=0.1, dmin=0.5
    std::vector<double> lo_i(p, 0.0), hi_i(p, 0.1), rho_i(p, 0.1);
    PwqProblem pinf = prob; pinf.lo = lo_i.data(); pinf.hi = hi_i.data(); pinf.rho = rho_i.data();
    PwqConfig cinf; cinf.K = 2ULL; cinf.M = 1ULL; cinf.exact_k = true; cinf.min_effect = true; cinf.delta_min = 0.5;
    const auto r_inf = solve_pwq_l0(pinf, cinf);
    chk("R06_Uncertified_exit_lb_sound",
        !r_unb.certified && r_unb.lb == iv_ninf() && r_unb.lb <= r_unb.obj &&
        !r_inf.certified && r_inf.lb == iv_ninf() && r_inf.lb <= r_inf.obj);
  }

  // R07: Signed MIN_EFFECT at u=0 (P1-4 exact reproducer + coupled 2-coord sign choice)
  {
    const uint64_t n = 8ULL, p = 2ULL;
    std::vector<double> X(n * p, 0.0), y(n, 0.0), lo(p, -4.0), hi(p, 4.0);
    std::vector<double> l1(p, 0.5), rho(p, 0.0);
    // X0 has ||X0||^2 = 0.5, X0^T y = -0.4 -> |X0^T y| < lam1=0.5 so relaxed u0=0,
    // optimal u0 = -0.5 with X0^T r = -0.15 < 0 (exact zero duality gap!)
    X[0 * n + 0] = 0.5; X[0 * n + 1] = 0.5;
    X[1 * n + 2] = 1.0;
    y[0] = -0.4; y[1] = -0.4; y[2] = 2.5;
    // Add exact orthogonal residual so total optimal objective = 1.53875
    y[3] = std::sqrt(2.0 * (1.53875 - 1.3975));
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.lo = lo.data(); prob.hi = hi.data();
    prob.lam_pos = l1.data(); prob.lam_neg = l1.data(); prob.rho = rho.data();
    PwqConfig cfg; cfg.K = 2ULL; cfg.M = 1ULL; cfg.exact_k = true;
    cfg.min_effect = true; cfg.delta_min = 0.5; cfg.rel_tol = 1e-6;
    const auto oracle = run_brute_force_oracle(prob, cfg);
    const auto r = solve_pwq_l0(prob, cfg);
    const bool got_u0_neg = !r.pool.empty() && r.pool[0].vals.size() == 2U &&
                            std::fabs(r.pool[0].vals[0] - (-0.5)) <= 1e-9;
    chk("R07a_Signed_MinEffect_u0_neg",
        r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK && got_u0_neg &&
        std::fabs(r.stage2_P_hi - 1.53875) <= 1e-6 &&
        std::fabs(r.stage2_P_hi - oracle.best_obj) <= 1e-6);

    // R07b: Both coordinates soft-thresholded to 0.0 with opposite optimal signs (-0.5, +0.5)
    std::vector<double> X2(n * p, 0.0), y2(n, 0.0);
    X2[0 * n + 0] = 0.5; X2[0 * n + 1] = 0.5;
    X2[1 * n + 2] = 0.5; X2[1 * n + 3] = 0.5;
    y2[0] = -0.4; y2[1] = -0.4; y2[2] = 0.35; y2[3] = 0.35;
    PwqProblem prob2 = prob; prob2.X = X2.data(); prob2.y = y2.data();
    const auto oracle2 = run_brute_force_oracle(prob2, cfg);
    const auto r2 = solve_pwq_l0(prob2, cfg);
    const bool got_both = !r2.pool.empty() && r2.pool[0].vals.size() == 2U &&
                          std::fabs(r2.pool[0].vals[0] - (-0.5)) <= 1e-9 &&
                          std::fabs(r2.pool[0].vals[1] - 0.5) <= 1e-9;
    chk("R07b_Signed_MinEffect_dual_zero_flip",
        r2.certified && r2.stage2_ok && r2.stage2_err == PWQ1_OK && got_both &&
        std::fabs(r2.stage2_P_hi - oracle2.best_obj) <= 1e-6);
  }

  // R08: Tiny Huber cap (1e-20) ray scaling (P2-2: threshold 0.0 instead of 1e-18)
  {
    const uint64_t n = 8ULL, p = 4ULL;
    std::vector<double> X(n * p, 0.0), y(n, 1.0), dl(n, -1e-20), dh(n, 1e-20);
    std::vector<double> rho(p, 1e-2), lo(p, 0.0), hi(p, 5.0);
    for (uint64_t j = 0ULL; j < p; ++j) X[j * n + j] = 1.0;
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.d_lo = dl.data(); prob.d_hi = dh.data();
    prob.rho = rho.data(); prob.lo = lo.data(); prob.hi = hi.data();
    PwqConfig cfg; cfg.K = 2ULL; cfg.M = 1ULL; cfg.rel_tol = 1e-5;
    const auto oracle = run_brute_force_oracle(prob, cfg);
    const auto r = solve_pwq_l0(prob, cfg);
    chk("R08_Tiny_Huber_cap_1e_20",
        r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK &&
        std::fabs(r.stage2_P_hi - oracle.best_obj) <= 1e-6);
  }

  // R09: Deep BnB tree exercises iterative emit_tree_dfs (P2-1)
  {
    const uint64_t n = 8ULL, p = 32ULL;
    std::vector<double> X(n * p, 0.0), y(n, 0.0), rho(p, 1e-2), lo(p, 0.0), hi(p, 2.0);
    for (uint64_t j = 0ULL; j < p; ++j) {
      X[j * n + (j % n)] = 1.0;
      X[j * n + ((j + 1ULL) % n)] = 0.05;
    }
    for (uint64_t i = 0ULL; i < n; ++i) y[i] = 1.0;
    PwqProblem prob; prob.n = n; prob.p = p; prob.X = X.data(); prob.y = y.data();
    prob.rho = rho.data(); prob.lo = lo.data(); prob.hi = hi.data();
    PwqConfig cfg; cfg.K = 1ULL; cfg.M = 1ULL; cfg.exact_k = true;
    cfg.rel_tol = 1e-6; cfg.use_screening = false; cfg.use_obbt = false;
    const auto r = solve_pwq_l0(prob, cfg);
    chk("R09_Deep_tree_iterative_emit",
        r.certified && r.stage2_ok && r.stage2_err == PWQ1_OK && r.stage2_leaves >= 25ULL);
  }

  std::printf("Regressions Summary: %d / %d PASSED\n", pass, tot);
  return pass == tot;
}

}  // namespace

int main() {
  std::printf("=== PWQ-L0 Stage-2 C0 Checker (PWC1) Exhaustive Oracle & Tampering Suite ===\n");

  const std::vector<CaseSpec> cases = {
      {"01_Expectile_r025_nnls",   28, 12, 3, 1, 1001, 0.40, 1.60, 0.0, -1.0, -1.0, 1e-2, 0.0, 0.0,  false, false, false, false, false, false, 0.0,  true},
      {"02_Expectile_r040_top5",   30, 12, 3, 5, 1002, 0.5714, 1.4286, 0.0, -1.0, -1.0, 1e-2, 0.0, 0.0, false, false, false, false, false, false, 0.0, true},
      {"03_Expectile_r050_l0",     24, 11, 3, 3, 1003, 0.6667, 1.3333, 0.0, -1.0, -1.0, 5e-3, 0.0, 0.02, false, false, false, false, false, false, 0.0, true},
      {"04_Expectile_signed_rev",  24, 10, 2, 1, 1004, 1.50, 0.50, 0.0, -1.0, -1.0, 1e-2, 0.02, 0.0, true,  true,  true,  false, false, false, 0.0,  false},
      {"05_Tobit_clip25_nnls",     32, 12, 3, 1, 2001, 1.00, 1.00, 0.25, -1.0, -1.0, 1e-2, 0.0, 0.0, false, false, false, false, false, false, 0.0,  false},
      {"06_Tobit_clip40_top4",     32, 12, 3, 4, 2002, 1.00, 1.00, 0.40, -1.0, -1.0, 1e-2, 0.0, 0.0, false, false, false, false, false, false, 0.0,  false},
      {"07_Tobit_PureBSS_OBBT",    30, 11, 3, 1, 2003, 1.00, 1.00, 0.30, -1.0, -1.0, 0.0,  0.0, 0.0, false, false, false, false, false, false, 0.0,  false},
      {"08_Combined_ExpTobHub",    32, 12, 3, 1, 3001, 0.40, 1.60, 0.20, 0.35, 0.80, 1e-2, 0.0, 0.0, false, false, false, false, false, false, 0.0,  true},
      {"09_AsymHuber_signed",      26, 10, 2, 3, 3002, 1.00, 1.00, 0.0,  0.30, 0.60, 2e-2, 0.01, 0.0, true, true,  true,  false, false, false, 0.0,  true},
      {"10_CompDist_Expectile",    30, 12, 3, 3, 4001, 0.40, 1.60, 0.0, -1.0, -1.0, 1e-2, 0.0, 0.0,  false, false, false, true,  false, false, 0.0,  true},
      {"11_CompDist_Tobit",        30, 12, 3, 3, 4002, 1.00, 1.00, 0.30, -1.0, -1.0, 1e-2, 0.0, 0.0, false, false, false, true,  false, false, 0.0,  false},
      {"12_CompDist_Comb_ExactK",  28, 12, 3, 2, 4003, 0.50, 1.50, 0.20, 0.45, -1.0, 1e-2, 0.0, 0.0, false, false, false, true,  true,  false, 0.0,  true},
      {"13_PureBSS_Exp_OBBT",      28, 11, 3, 2, 5001, 0.40, 1.60, 0.0, -1.0, -1.0, 0.0,  0.0, 0.0,  false, false, false, false, false, false, 0.0,  true},
      {"14_PureBSS_SignedBox",     24, 10, 2, 1, 5002, 0.60, 1.40, 0.0, -1.0, -1.0, 0.0,  0.0, 0.0,  true,  true,  true,  false, false, false, 0.0,  false},
      {"15_MinEffect_Expectile",   28, 11, 3, 2, 6001, 0.40, 1.60, 0.0, -1.0, -1.0, 1e-2, 0.0, 0.0,  false, false, false, false, false, true,  0.35, true},
      {"16_MinEffect_Signed_Tob",  26, 10, 2, 1, 6002, 1.00, 1.00, 0.20, -1.0, -1.0, 2e-2, 0.0, 0.0, true,  true,  true,  false, false, true,  0.40, false},
      {"17_SymL2_TopM_Parity",     28, 12, 3, 4, 7001, 1.00, 1.00, 0.0, -1.0, -1.0, 1e-2, 0.0, 0.01, false, false, false, false, false, false, 0.0,  false},
      {"18_ExactK_PureBSS_OBBT",   26, 10, 2, 2, 7002, 0.50, 1.50, 0.25, -1.0, -1.0, 0.0,  0.0, 0.0, false, false, false, false, true,  false, 0.0,  true},
  };

  int unsound_cnt = 0, miss_cnt = 0, passed = 0;
  SavedCase sv_comb, sv_comp, sv_mineff, sv_obbt;

  for (size_t i = 0U; i < cases.size(); ++i) {
    SavedCase *dst = nullptr;
    if (i == 7U) dst = &sv_comb;       // 08_Combined_ExpTobHub
    else if (i == 10U) dst = &sv_comp; // 11_CompDist_Tobit
    else if (i == 14U) dst = &sv_mineff; // 15_MinEffect_Expectile
    else if (i == 6U) dst = &sv_obbt;  // 07_Tobit_PureBSS_OBBT
    if (run_oracle_case(cases[i], unsound_cnt, miss_cnt, dst)) ++passed;
  }

  std::printf("\nOracle Summary: %d / %zu PASSED | unsound=%d | misses=%d\n",
              passed, cases.size(), unsound_cnt, miss_cnt);

  // =========================================================================
  // Hostile Stage-2 Binary Tampering Suite (18 distinct attacks, all MUST reject!)
  // =========================================================================
  std::printf("\n=== Hostile Stage-2 Binary Tampering Suite ===\n");
  int tamp_pass = 0, tamp_tot = 0;

  auto expect_reject_bytes = [&](const char *name,
                                 const std::vector<uint8_t> &pb,
                                 const std::vector<uint8_t> &cb,
                                 uint64_t expected_err) {
    ++tamp_tot;
    const PwqCheckOut chk = check_pwq_l0_bytes(pb, cb);
    const bool ok = (!chk.ok) && (chk.err_code == expected_err);
    if (ok) ++tamp_pass;
    std::printf("  [%s] %-38s ok=%d err=%llu (expect=%llu)\n",
                ok ? "PASS" : "FAIL", name, chk.ok ? 1 : 0,
                static_cast<unsigned long long>(chk.err_code),
                static_cast<unsigned long long>(expected_err));
  };

  auto find_dual_ev = [](PwqCert &ct) -> PwqCertEvent * {
    for (auto &e : ct.events) {
      if ((e.op == EV_DUAL_PRUNE || e.op == EV_CLOSE_LEAF) && !e.theta.empty()) return &e;
    }
    return nullptr;
  };

  size_t tobit_px = 0U, hub_px = 0U;
  for (size_t i = 0U; i < sv_comb.norm.n; ++i) {
    if (sv_comb.norm.w_neg[i] == 0.0) tobit_px = i;
    else hub_px = i;
  }

  // T01: theta_i < 0 on Tobit rail-clipped pixel
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) e->theta[tobit_px] = -1e-6;
    expect_reject_bytes("T01_Tobit_neg_theta", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_DUAL_INFEAS);
  }
  // T02: theta_i > d_hi[i] on Huber pixel
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) e->theta[hub_px] = sv_comb.norm.d_hi[hub_px] + 1e-6;
    expect_reject_bytes("T02_Huber_above_dhi", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_DUAL_INFEAS);
  }
  // T03: theta_i < d_lo[i] on Huber pixel
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) e->theta[hub_px] = sv_comb.norm.d_lo[hub_px] - 1e-6;
    expect_reject_bytes("T03_Huber_below_dlo", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_DUAL_INFEAS);
  }
  // T04: theta_i = NaN
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) e->theta[0] = iv_qnan();
    expect_reject_bytes("T04_Theta_NaN", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_DUAL_INFEAS);
  }
  // T05: theta_i = +Inf
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) e->theta[0] = iv_pinf();
    expect_reject_bytes("T05_Theta_Inf", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_DUAL_INFEAS);
  }
  // T06: NaN in X column
  {
    auto bad_pb = sv_comb.prob_bytes;
    wr_f64_vec(bad_pb, PWQ1_PROB_HDR_BYTES, iv_qnan());
    expect_reject_bytes("T06_X_NaN", bad_pb, sv_comb.cert_bytes, PWQ1_ERR_BAD_PROB);
  }
  // T07: mu < 0
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) { e->op = EV_DUAL_PRUNE; e->mu = -1e-4; }
    expect_reject_bytes("T07_Negative_mu", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_DUAL_NONFIN);
  }
  // T08: w_neg == 0 && d_lo != 0
  {
    auto bad_pb = sv_comb.prob_bytes;
    const uint64_t n = sv_comb.norm.n, p = sv_comb.norm.p;
    const size_t d_lo_off = static_cast<size_t>(PWQ1_PROB_HDR_BYTES + (n * p + 3ULL * n + tobit_px) * 8ULL);
    wr_f64_vec(bad_pb, d_lo_off, -1.0);
    expect_reject_bytes("T08_Inconsistent_wneg0_dlo", bad_pb, sv_comb.cert_bytes, PWQ1_ERR_BAD_PROB);
  }
  // T09: w_pos == 0 && d_hi != 0
  {
    auto bad_pb = sv_comb.prob_bytes;
    const uint64_t n = sv_comb.norm.n, p = sv_comb.norm.p;
    const size_t w_pos_off = static_cast<size_t>(PWQ1_PROB_HDR_BYTES + (n * p + n) * 8ULL);
    const size_t d_hi_off = static_cast<size_t>(PWQ1_PROB_HDR_BYTES + (n * p + 4ULL * n) * 8ULL);
    wr_f64_vec(bad_pb, w_pos_off, 0.0);
    wr_f64_vec(bad_pb, d_hi_off, 1.0);
    expect_reject_bytes("T09_Inconsistent_wpos0_dhi", bad_pb, sv_comb.cert_bytes, PWQ1_ERR_BAD_PROB);
  }
  // T10: Truncated PWC1 cert
  {
    auto bad_cb = sv_comb.cert_bytes;
    bad_cb.resize(bad_cb.size() - 8U);
    expect_reject_bytes("T10_Truncated_cert", sv_comb.prob_bytes, bad_cb, PWQ1_ERR_BAD_CERT);
  }
  // T11: Weak zero theta -> gap > tol
  {
    PwqCert bad = sv_comb.cert;
    if (auto *e = find_dual_ev(bad)) {
      std::fill(e->theta.begin(), e->theta.end(), 0.0);
      e->mu = 0.0;
    }
    expect_reject_bytes("T11_Weak_dual_gap", sv_comb.prob_bytes,
                        serialize_pwc1_cert(sv_comb.norm, bad), PWQ1_ERR_GAP_ABOVE_TOL);
  }
  // T12: Duplicate compound in COMP_DISTINCT primal pool
  {
    PwqCert bad = sv_comp.cert;
    bad.pool[0].supp = {0u, 1u};  // comp_id[0] == comp_id[1] == 0
    bad.pool[0].vals = {0.5, 0.5};
    expect_reject_bytes("T12_CompDist_dup_primal", sv_comp.prob_bytes,
                        serialize_pwc1_cert(sv_comp.norm, bad), PWQ1_ERR_PRIMAL_INFEAS);
  }
  // T13: MinEffect violation |val| < delta_min
  {
    PwqCert bad = sv_mineff.cert;
    if (!bad.pool[0].vals.empty()) bad.pool[0].vals[0] = 0.05;
    expect_reject_bytes("T13_MinEffect_viol_primal", sv_mineff.prob_bytes,
                        serialize_pwc1_cert(sv_mineff.norm, bad), PWQ1_ERR_PRIMAL_INFEAS);
  }
  // T14: Non-root PWQ_OBBT (emitted after BRANCH)
  {
    auto bad_cb = sv_obbt.cert_bytes;
    // Append an OP_BRANCH before OP_OBBT by rebuilding a tiny cert: SPARSE_BETA, BRANCH 0, OBBT
    const uint64_t p = sv_obbt.norm.p;
    std::vector<uint8_t> cb;
    const uint64_t flags = PWQ1_FLAG_OBBT | (1ULL << 8ULL) | (4ULL << 16ULL);
    detail::push_u64(cb, PWC1_MAGIC);
    detail::push_u64(cb, PWC1_VERSION);
    detail::push_f64(cb, 1e-4);
    detail::push_u64(cb, flags);
    detail::push_u64(cb, sv_obbt.cert.K);
    detail::push_u64(cb, 0ULL);
    detail::push_u64(cb, 0ULL);
    detail::push_u64(cb, 3ULL);
    for (uint64_t j = 0ULL; j < p; ++j) detail::push_f64(cb, 0.0);
    // Event 1: SPARSE_BETA (empty support k=0)
    detail::push_u64(cb, PWQ1_OP_SPARSE_BETA);
    detail::push_u64(cb, 0ULL);
    // Event 2: BRANCH 0 (sp becomes 2!)
    detail::push_u64(cb, PWQ1_OP_BRANCH);
    detail::push_u64(cb, 0ULL);
    // Event 3: OBBT at non-root!
    detail::push_u64(cb, PWQ1_OP_OBBT);
    expect_reject_bytes("T14_NonRoot_PWQ_OBBT", sv_obbt.prob_bytes, cb, PWQ1_ERR_BAD_CERT);
  }
  // T15: Signed X on PWQ_OBBT
  {
    auto bad_pb = sv_obbt.prob_bytes;
    wr_f64_vec(bad_pb, PWQ1_PROB_HDR_BYTES, -0.5);
    expect_reject_bytes("T15_Signed_X_PWQ_OBBT", bad_pb, sv_obbt.cert_bytes, PWQ1_ERR_BAD_PROB);
  }
  // T16: Finite d_lo on PWQ_OBBT (for pixel where w_neg > 0)
  {
    auto bad_pb = sv_obbt.prob_bytes;
    const uint64_t n = sv_obbt.norm.n, p = sv_obbt.norm.p;
    size_t non_tobit = 0U;
    for (size_t i = 0U; i < n; ++i) if (sv_obbt.norm.w_neg[i] > 0.0) { non_tobit = i; break; }
    const size_t d_lo_off = static_cast<size_t>(PWQ1_PROB_HDR_BYTES + (n * p + 3ULL * n + non_tobit) * 8ULL);
    wr_f64_vec(bad_pb, d_lo_off, -2.0);
    expect_reject_bytes("T16_Finite_dlo_PWQ_OBBT", bad_pb, sv_obbt.cert_bytes, PWQ1_ERR_BAD_PROB);
  }
  // T17: wlen < need (insufficient work buffer)
  {
    ++tamp_tot;
    const uint64_t n = sv_comb.norm.n, p = sv_comb.norm.p;
    const uint64_t flags = rd_u64_vec(sv_comb.cert_bytes, 24U);
    const uint64_t need = pwq1_work_bytes(n, p, (flags >> 8ULL) & 255ULL, (flags >> 16ULL) & 65535ULL);
    const uint64_t small_w = need - 8ULL;
    std::vector<uint8_t> work(static_cast<size_t>(small_w), 0u);
    const uint64_t rc = bwen_pwq_l0_check_bytes(
        sv_comb.prob_bytes.data(), sv_comb.prob_bytes.size(),
        sv_comb.cert_bytes.data(), sv_comb.cert_bytes.size(),
        work.data(), small_w);
    const uint64_t err = pwq1_rd_u64(work.data(), 32ULL);
    const bool ok = (rc == 0ULL && err == PWQ1_ERR_BAD_BUF);
    if (ok) ++tamp_pass;
    std::printf("  [%s] %-38s ok=%llu err=%llu (expect=%llu)\n",
                ok ? "PASS" : "FAIL", "T17_Work_buf_too_small",
                static_cast<unsigned long long>(rc),
                static_cast<unsigned long long>(err),
                static_cast<unsigned long long>(PWQ1_ERR_BAD_BUF));
  }
  // T18: Reserved flag bits set
  {
    auto bad_cb = sv_comb.cert_bytes;
    const uint64_t fl = rd_u64_vec(bad_cb, 24U);
    wr_u64_vec(bad_cb, 24U, fl | 0x10ULL);
    expect_reject_bytes("T18_Reserved_flag_bits", sv_comb.prob_bytes, bad_cb, PWQ1_ERR_BAD_CERT);
  }

  std::printf("\nTampering Summary: %d / %d REJECTED cleanly!\n", tamp_pass, tamp_tot);

  const bool diag_ok = test_diagnostics();
  const bool reg_ok = test_cr_regressions();
  const bool all_ok = (passed == static_cast<int>(cases.size())) &&
                      (unsound_cnt == 0) && (miss_cnt == 0) &&
                      (tamp_pass == tamp_tot) && diag_ok && reg_ok;
  std::printf("\nOVERALL PWQ-L0 GATE: %s\n", all_ok ? "PASS" : "FAIL");
  return all_ok ? 0 : 1;
}
