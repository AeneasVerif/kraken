#ifndef BWEN_RASHOMON_RERANK_H
#define BWEN_RASHOMON_RERANK_H
/*
 * bwen_rashomon_rerank.h - Opt-In Post-Solver Certified Rashomon Re-Ranker:
 *   - GhostPeak    : Asymmetric negative-residual ghost-peak / asymmetric Huber
 *                    penalty on locally high-pass detrended residuals.
 *   - DerivConsist : Discrete D1/D2 derivative residual energy consistency.
 *
 * Strictly post-solver over an already-certified Top-M L0C1 pool within relative
 * gap <= eps_gate of P_hi[0]. Blind rank-0 autocorrelation and kurtosis gates
 * ensure zero false swaps on clean white-Gaussian spectra. Zero Lean TCB.
 */
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <vector>

namespace bwen_rerank {

using f64 = double;
using u64 = uint64_t;
using u32 = uint32_t;
using VecF = std::vector<f64>;
using VecU = std::vector<u32>;
using VecSz = std::vector<size_t>;

enum RerankMode : int32_t {
  MODE_BASE_RSS = 0,
  MODE_GHOST_PEAK = 1,
  MODE_DERIV_CONSIST = 2,
  MODE_COMBO = 3
};

struct PoolCandidate {
  f64 p_hi = 0.0;
  VecU supp;
  VecF vals;
};

struct RerankConfig {
  int32_t mode = MODE_COMBO;
  f64 eps_gate = 0.05;
  f64 ghost_tau_sigma = 2.0;
  int32_t ghost_detrend_hw = 0;     // 0 = auto max(15, n/25); < 0 = disabled
  bool ghost_asym_huber = true;     // true: asymmetric Huber; false: negative-tail excess
  bool ghost_use_raw = true;        // use X_raw/y_raw when supplied
  f64 deriv_w1 = 0.5;
  f64 deriv_w2 = 1.0 / 6.0;
  bool use_white_gates = true;      // blind rank-0 acf/kurt gates for white-noise safety
  f64 acf_gate_thresh = 0.35;
  f64 kurt_gate_thresh = 2.0;
  f64 d2_kurt_gate_thresh = 3.5;
  f64 w_p = 1.0;
  f64 w_ghost = 0.6;
  f64 w_deriv = 0.6;
};

struct CandDiag {
  u32 orig_idx = 0u;
  bool in_gate = false;
  f64 rel_gap = 0.0;
  f64 rss_t = 0.0;
  f64 ghost_score = 0.0;
  f64 ghost_neg_tail = 0.0;
  f64 deriv_d1 = 0.0;
  f64 deriv_d2 = 0.0;
  f64 deriv_comb = 0.0;
  f64 final_score = 0.0;
};
using CandidateDiag = CandDiag;

struct RerankResult {
  bool ok = false;
  bool acf_gate_active = false;
  bool kurt_gate_active = false;
  u32 selected_idx = 0u;
  u32 n_in_gate = 0u;
  f64 rank0_acf1 = 0.0;
  f64 rank0_kurt = 0.0;
  f64 rank0_d2_kurt = 0.0;
  VecU order;
  std::vector<CandDiag> diags;
};

namespace detail {

inline f64 median_inplace(VecF &v) {
  const size_t n = v.size();
  if (n == 0U) return 0.0;
  const size_t mid = n / 2U;
  std::nth_element(v.begin(), v.begin() + static_cast<std::ptrdiff_t>(mid), v.end());
  f64 m = v[mid];
  if ((n & 1U) == 0U && mid > 0U) {
    m = 0.5 * (*std::max_element(v.begin(), v.begin() + static_cast<std::ptrdiff_t>(mid)) + m);
  }
  return m;
}

inline f64 robust_mad(const f64 *r, u64 n, VecF &tmp) {
  if (n == 0ULL) return 1e-12;
  tmp.assign(r, r + n);
  const f64 med = median_inplace(tmp);
  for (u64 i = 0ULL; i < n; ++i) tmp[static_cast<size_t>(i)] = std::abs(r[i] - med);
  return std::max(1e-12, 1.4826 * median_inplace(tmp));
}

inline void resid_moments(const f64 *r, u64 n, f64 &acf1, f64 &kurt) {
  acf1 = 0.0;
  kurt = 0.0;
  if (n < 3ULL) return;
  f64 mean = 0.0;
  for (u64 i = 0ULL; i < n; ++i) mean += r[i];
  mean /= static_cast<f64>(n);
  f64 c0 = 0.0, c1 = 0.0, m4 = 0.0;
  for (u64 i = 0ULL; i < n; ++i) {
    const f64 d = r[i] - mean;
    const f64 d2 = d * d;
    c0 += d2;
    m4 += d2 * d2;
    if (i > 0ULL) c1 += (r[i - 1ULL] - mean) * d;
  }
  if (c0 > 1e-30) acf1 = c1 / c0;
  const f64 m2 = c0 / static_cast<f64>(n);
  if (n >= 4ULL && m2 > 1e-24) kurt = (m4 / static_cast<f64>(n)) / (m2 * m2) - 3.0;
}

inline void detrend_boxcar_hp(const f64 *r, u64 n, int32_t hw,
                              VecF &cs, f64 *out) {
  if (hw <= 0 || n < 3ULL) {
    std::memcpy(out, r, static_cast<size_t>(n) * sizeof(f64));
    return;
  }
  cs.resize(static_cast<size_t>(n) + 1U);
  cs[0] = 0.0;
  for (u64 i = 0ULL; i < n; ++i) cs[static_cast<size_t>(i + 1ULL)] = cs[static_cast<size_t>(i)] + r[i];
  const u64 hwu = static_cast<u64>(hw);
  for (u64 i = 0ULL; i < n; ++i) {
    const u64 lo = (i > hwu) ? (i - hwu) : 0ULL;
    const u64 hi = std::min<u64>(n, i + hwu + 1ULL);
    out[i] = r[i] - (cs[static_cast<size_t>(hi)] - cs[static_cast<size_t>(lo)]) /
                        static_cast<f64>(hi - lo);
  }
}

inline bool candidate_finite(const PoolCandidate &c) {
  if (!std::isfinite(c.p_hi)) return false;
  const size_t k = std::min(c.supp.size(), c.vals.size());
  for (size_t a = 0U; a < k; ++a) {
    if (!std::isfinite(c.vals[a])) return false;
  }
  return true;
}

inline void build_residual(const f64 *X, const f64 *y, u64 n, u64 p,
                           const PoolCandidate &c, f64 *r_out) {
  std::memcpy(r_out, y, static_cast<size_t>(n) * sizeof(f64));
  const size_t k = std::min(c.supp.size(), c.vals.size());
  for (size_t a = 0U; a < k; ++a) {
    const u32 j = c.supp[a];
    const f64 v = c.vals[a];
    if (static_cast<u64>(j) >= p || !std::isfinite(v) || v == 0.0) continue;
    const f64 *xj = X + static_cast<u64>(j) * n;
    for (u64 i = 0ULL; i < n; ++i) r_out[i] -= v * xj[i];
  }
}

}  // namespace detail

inline RerankResult rerank_rashomon_pool(
    const f64 *X_t, const f64 *y_t, u64 n_t, u64 p,
    const std::vector<PoolCandidate> &pool, const RerankConfig &cfg,
    const f64 *X_raw = nullptr, const f64 *y_raw = nullptr, u64 n_raw = 0ULL) {
  RerankResult res;
  const size_t M = pool.size();
  if (!X_t || !y_t || n_t == 0ULL || p == 0ULL || M == 0U) return res;
  if (!detail::candidate_finite(pool[0])) return res;
  for (u64 i = 0ULL; i < n_t; ++i) {
    if (!std::isfinite(y_t[i])) return res;
  }
  for (u64 k = 0ULL; k < n_t * p; ++k) {
    if (!std::isfinite(X_t[k])) return res;
  }

  const bool has_raw = (cfg.ghost_use_raw && X_raw != nullptr && y_raw != nullptr && n_raw > 0ULL);
  const bool diff_raw = has_raw && (X_raw != X_t || y_raw != y_t || n_raw != n_t);
  if (diff_raw) {
    for (u64 i = 0ULL; i < n_raw; ++i) {
      if (!std::isfinite(y_raw[i])) return res;
    }
    for (u64 k = 0ULL; k < n_raw * p; ++k) {
      if (!std::isfinite(X_raw[k])) return res;
    }
  }

  res.ok = true;
  res.order.resize(M);
  res.diags.resize(M);
  for (size_t m = 0U; m < M; ++m) {
    res.order[m] = static_cast<u32>(m);
    res.diags[m].orig_idx = static_cast<u32>(m);
  }
  if (M == 1U || cfg.mode == MODE_BASE_RSS) {
    res.selected_idx = 0u;
    res.n_in_gate = 1u;
    res.diags[0].in_gate = true;
    return res;
  }

  const f64 *Xg = diff_raw ? X_raw : X_t;
  const f64 *yg = diff_raw ? y_raw : y_t;
  const u64 ng = diff_raw ? n_raw : n_t;

  const f64 p0 = std::max(1e-30, pool[0].p_hi);
  const f64 eps_eff = std::isfinite(cfg.eps_gate) ? std::max(0.0, cfg.eps_gate) : 0.0;

  VecF rt(static_cast<size_t>(n_t), 0.0);
  VecF rg_buf;
  VecF rg_hp(static_cast<size_t>(ng), 0.0);
  VecF cs_buf;
  VecF mad_buf;

  detail::build_residual(X_t, y_t, n_t, p, pool[0], rt.data());
  const f64 *rg0 = rt.data();
  if (diff_raw) {
    rg_buf.resize(static_cast<size_t>(ng));
    detail::build_residual(Xg, yg, ng, p, pool[0], rg_buf.data());
    rg0 = rg_buf.data();
  }
  f64 rss_g0_raw = 0.0;
  for (u64 i = 0ULL; i < ng; ++i) rss_g0_raw += rg0[i] * rg0[i];
  const f64 rss_g0 = std::max(1e-30, rss_g0_raw);

  f64 dk = 0.0, da = 0.0;
  detail::resid_moments(rt.data(), n_t, res.rank0_acf1, dk);
  if (diff_raw) {
    detail::resid_moments(rg0, ng, da, res.rank0_kurt);
  } else {
    res.rank0_kurt = dk;
  }
  if (ng >= 6ULL) {
    VecF d2(static_cast<size_t>(ng - 2ULL));
    for (u64 i = 0ULL; i + 2ULL < ng; ++i) {
      d2[static_cast<size_t>(i)] = rg0[i] - 2.0 * rg0[i + 1ULL] + rg0[i + 2ULL];
    }
    detail::resid_moments(d2.data(), ng - 2ULL, da, res.rank0_d2_kurt);
  }

  res.acf_gate_active = (!cfg.use_white_gates) || (res.rank0_acf1 > cfg.acf_gate_thresh);
  res.kurt_gate_active = (!cfg.use_white_gates) ||
                         (res.rank0_kurt > cfg.kurt_gate_thresh) ||
                         (res.rank0_d2_kurt > cfg.d2_kurt_gate_thresh);

  VecSz act;
  act.reserve(M);
  for (size_t m = 0U; m < M; ++m) {
    const bool valid_cand = detail::candidate_finite(pool[m]);
    const f64 gap = valid_cand ? ((pool[m].p_hi - p0) / p0) : 1e30;
    res.diags[m].rel_gap = gap;
    if (m == 0U || (valid_cand && gap <= eps_eff)) {
      res.diags[m].in_gate = true;
      act.push_back(m);
    } else {
      res.diags[m].final_score = std::numeric_limits<f64>::infinity();
    }
  }
  res.n_in_gate = static_cast<u32>(act.size());
  if (act.size() <= 1U) {
    res.selected_idx = 0u;
    return res;
  }

  const bool need_ghost =
      ((cfg.mode == MODE_GHOST_PEAK) || (cfg.mode == MODE_COMBO && cfg.w_ghost > 0.0)) &&
      res.kurt_gate_active;
  const bool need_deriv =
      ((cfg.mode == MODE_DERIV_CONSIST) || (cfg.mode == MODE_COMBO && cfg.w_deriv > 0.0)) &&
      res.acf_gate_active;
  if (!need_ghost && !need_deriv) {
    res.selected_idx = 0u;
    return res;
  }

  const int32_t hw = (cfg.ghost_detrend_hw > 0)
                         ? cfg.ghost_detrend_hw
                         : ((cfg.ghost_detrend_hw == 0)
                                ? std::max<int32_t>(15, static_cast<int32_t>(ng / 25ULL))
                                : -1);
  f64 tau_g = 0.0;
  if (need_ghost) {
    detail::detrend_boxcar_hp(rg0, ng, hw, cs_buf, rg_hp.data());
    const f64 tau_mult = std::isfinite(cfg.ghost_tau_sigma) ? std::max(0.0, cfg.ghost_tau_sigma) : 2.0;
    tau_g = tau_mult * detail::robust_mad(rg_hp.data(), ng, mad_buf);
  }

  for (size_t m : act) {
    CandDiag &d = res.diags[m];
    const bool need_rt = need_deriv || (need_ghost && !diff_raw) || (m == 0U);
    if (need_rt) {
      if (m > 0U) detail::build_residual(X_t, y_t, n_t, p, pool[m], rt.data());
      f64 rss_t = 0.0;
      for (u64 i = 0ULL; i < n_t; ++i) rss_t += rt[static_cast<size_t>(i)] * rt[static_cast<size_t>(i)];
      d.rss_t = std::max(1e-30, rss_t);
    } else {
      d.rss_t = std::max(1e-30, 2.0 * pool[m].p_hi);
    }

    if (need_ghost) {
      const f64 *rg_ptr = rt.data();
      if (diff_raw) {
        if (m > 0U) detail::build_residual(Xg, yg, ng, p, pool[m], rg_buf.data());
        rg_ptr = rg_buf.data();
      }
      detail::detrend_boxcar_hp(rg_ptr, ng, hw, cs_buf, rg_hp.data());
      f64 ah = 0.0, neg_t = 0.0;
      for (u64 i = 0ULL; i < ng; ++i) {
        const f64 ri = rg_hp[static_cast<size_t>(i)];
        ah += (ri <= tau_g) ? (0.5 * ri * ri) : (tau_g * (ri - 0.5 * tau_g));
        const f64 exc = -ri - tau_g;
        if (exc > 0.0) neg_t += exc * exc;
      }
      d.ghost_neg_tail = neg_t;
      d.ghost_score = cfg.ghost_asym_huber ? std::max(1e-30, ah) : neg_t;
    }

    if (need_deriv) {
      f64 e1 = 0.0, e2 = 0.0;
      for (u64 i = 0ULL; i + 1ULL < n_t; ++i) {
        const f64 df = rt[static_cast<size_t>(i + 1ULL)] - rt[static_cast<size_t>(i)];
        e1 += df * df;
      }
      for (u64 i = 0ULL; i + 2ULL < n_t; ++i) {
        const f64 df = rt[static_cast<size_t>(i + 2ULL)] -
                       2.0 * rt[static_cast<size_t>(i + 1ULL)] +
                       rt[static_cast<size_t>(i)];
        e2 += df * df;
      }
      d.deriv_d1 = std::max(1e-30, e1);
      d.deriv_d2 = std::max(1e-30, e2);
      d.deriv_comb = std::max(1e-30, cfg.deriv_w1 * e1 + cfg.deriv_w2 * e2);
    }
  }

  const CandDiag &d0 = res.diags[0];
  const f64 g0 = std::max(1e-30, d0.ghost_score);
  const f64 dv0 = std::max(1e-30, d0.deriv_comb);
  auto ghost_delta = [&](const CandDiag &d) -> f64 {
    return cfg.ghost_asym_huber
               ? ((d.ghost_score - g0) / g0)
               : ((d.ghost_neg_tail - d0.ghost_neg_tail) / rss_g0);
  };
  for (size_t m : act) {
    CandDiag &d = res.diags[m];
    f64 sc = d.rel_gap;
    if (cfg.mode == MODE_GHOST_PEAK) {
      sc = cfg.ghost_asym_huber ? ghost_delta(d) : (d.rel_gap + ghost_delta(d));
    } else if (cfg.mode == MODE_DERIV_CONSIST) {
      sc = (d.deriv_comb - dv0) / dv0;
    } else if (cfg.mode == MODE_COMBO) {
      sc = cfg.w_p * d.rel_gap;
      if (need_ghost) sc += cfg.w_ghost * ghost_delta(d);
      if (need_deriv) sc += cfg.w_deriv * ((d.deriv_comb - dv0) / dv0);
    }
    d.final_score = sc;
  }

  std::stable_sort(act.begin(), act.end(), [&](size_t a, size_t b) {
    const f64 sa = res.diags[a].final_score;
    const f64 sb = res.diags[b].final_score;
    const bool fa = std::isfinite(sa);
    const bool fb = std::isfinite(sb);
    if (fa != fb) return fa;
    if (fa && sa != sb) return sa < sb;
    return a < b;
  });
  size_t pos = 0U;
  for (size_t m : act) res.order[pos++] = static_cast<u32>(m);
  for (size_t m = 0U; m < M; ++m) {
    if (!res.diags[m].in_gate) res.order[pos++] = static_cast<u32>(m);
  }
  res.selected_idx = res.order[0];
  return res;
}

}  // namespace bwen_rerank

#endif  // BWEN_RASHOMON_RERANK_H
