/*
 * test_spectral_uq_varpro.cpp - ASan + UBSan + -Werror unit and end-to-end L0C1
 * verification suite for bwen_rashomon_uq.h and bwen_varpro_shift.h.
 */
#include "../bench/bwen_rashomon_uq.h"
#include "../bench/bwen_varpro_shift.h"
#include "bwen_l0_card_fast.h"
#include "bwen_l0_card_checker.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <vector>

namespace {

#define CHECK_TRUE(cond, msg)                                    \
  do {                                                           \
    if (!(cond)) {                                               \
      std::fprintf(stderr, "FAIL [%d]: %s\n", __LINE__, (msg));  \
      return false;                                              \
    }                                                            \
  } while (0)

struct SplitMixRng {
  uint64_t state;
  explicit SplitMixRng(uint64_t seed) : state(seed) {}
  uint64_t next_u64() {
    uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30U)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27U)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31U);
  }
  double uniform01() {
    return static_cast<double>(next_u64() >> 11U) * (1.0 / 9007199254740992.0);
  }
  double uniform(double lo, double hi) { return lo + (hi - lo) * uniform01(); }
  double normal() {
    const double u1 = std::max(uniform01(), 1e-15);
    const double u2 = uniform01();
    return std::sqrt(-2.0 * std::log(u1)) * std::cos(6.28318530717958647692 * u2);
  }
};

static std::vector<uint8_t> pack_bwn1_nonneg(uint64_t n, uint64_t p, const double *X,
                                             const double *y, double rho_val) {
  const uint64_t sz = l0c1_prob_bytes_size(n, p, 0ULL);
  std::vector<uint8_t> buf(static_cast<size_t>(sz), 0U);
  bwen_wr_u64(buf.data(), 0ULL, L0C1_BWN1_MAGIC);
  bwen_wr_u64(buf.data(), 8ULL, L0C1_BWN1_VERSION);
  bwen_wr_u64(buf.data(), 16ULL, n); bwen_wr_u64(buf.data(), 24ULL, p);
  bwen_wr_u64(buf.data(), 56ULL, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  std::memcpy(buf.data() + off, X, static_cast<size_t>(n * p * 8ULL));
  off += static_cast<size_t>(n * p * 8ULL);
  std::memcpy(buf.data() + off, y, static_cast<size_t>(n * 8ULL));
  off += static_cast<size_t>((n + 2ULL * p) * 8ULL);
  for (uint64_t j = 0; j < p; ++j) bwen_wr_f64(buf.data(), off + j * 8ULL, rho_val);
  off += static_cast<size_t>(2ULL * p * 8ULL);
  for (uint64_t j = 0; j < p; ++j) bwen_wr_f64(buf.data(), off + j * 8ULL, iv_pinf());
  return buf;
}

static std::vector<uint8_t> pack_fast_cfg(double rel_tol, uint64_t max_nodes, uint64_t K,
                                          uint64_t M, uint64_t p, const uint32_t *comp_id) {
  uint64_t flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL |
                   L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG | L0_CARD_FAST_FLAG_EMIT_L0C1;
  if (comp_id != nullptr) flags |= L0_CARD_FAST_FLAG_COMP_DISTINCT;
  const size_t sz = L0_CARD_FAST_CFG_HDR + static_cast<size_t>(p * 8ULL) +
                    (comp_id != nullptr ? static_cast<size_t>(bwen_align8(p * 4ULL)) : 0U);
  std::vector<uint8_t> cfg(sz, 0U);
  bwen_wr_f64(cfg.data(), 0ULL, rel_tol); bwen_wr_u64(cfg.data(), 8ULL, max_nodes);
  bwen_wr_u64(cfg.data(), 16ULL, flags); bwen_wr_u64(cfg.data(), 24ULL, K);
  bwen_wr_u64(cfg.data(), 32ULL, M);
  if (comp_id != nullptr) {
    std::memcpy(cfg.data() + L0_CARD_FAST_CFG_HDR + static_cast<size_t>(p * 8ULL),
                comp_id, static_cast<size_t>(p * 4ULL));
  }
  return cfg;
}

struct CertifiedPoolOut {
  bool s1_ok = false, s2_ok = false;
  double best_obj = 0.0;
  std::vector<bwen_uq::RashomonCandidate> cands;
  std::vector<double> top1_residual;
};

static CertifiedPoolOut solve_and_verify_l0c1(uint64_t n, uint64_t p, const double *X,
                                              const double *y, const uint32_t *comp_id,
                                              uint64_t K, uint64_t M, double rho = 1e-4) {
  CertifiedPoolOut out;
  const auto pbuf = pack_bwn1_nonneg(n, p, X, y, rho);
  const auto cfg = pack_fast_cfg(1e-4, 100000ULL, K, M, p, comp_id);
  const uint64_t base_wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
  std::vector<uint8_t> work1(static_cast<size_t>(base_wb + 24ULL * 1024ULL * 1024ULL), 0U);
  out.s1_ok = (bwen_l0_card_fast_solve_bytes(
                   pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                   work1.data(), work1.size()) == 1ULL);
  if (!out.s1_ok) return out;
  out.best_obj = bwen_rd_f64(work1.data(), 16ULL);
  const uint64_t m_found = std::min(bwen_rd_u64(work1.data(), 48ULL), M);
  const uint8_t *wbase = work1.data() + L0_CARD_FAST_OUT_HDR;
  uint64_t poff = (p + M) * 8ULL;
  const uint64_t *pool_nnz = reinterpret_cast<const uint64_t *>(wbase + poff);
  poff += M * 8ULL;
  const uint32_t *pool_supp = reinterpret_cast<const uint32_t *>(wbase + poff);
  poff += bwen_align8(M * K * 4ULL);
  const double *pool_vals = reinterpret_cast<const double *>(wbase + poff);
  for (uint64_t mi = 0; mi < m_found; ++mi) {
    const uint64_t nz = std::min(pool_nnz[mi], K);
    std::vector<uint32_t> sp;
    std::vector<double> r(y, y + n);
    for (uint64_t a = 0; a < nz; ++a) {
      const uint32_t col = pool_supp[mi * K + a];
      const double val = pool_vals[mi * K + a];
      if (std::fabs(val) <= 1e-13) continue;
      sp.push_back(col);
      for (uint64_t i = 0; i < n; ++i) r[i] -= X[static_cast<uint64_t>(col) * n + i] * val;
    }
    double r2 = 0.0;
    for (double ri : r) r2 += ri * ri;
    out.cands.emplace_back(0.5 * r2, static_cast<uint64_t>(sp.size()), std::move(sp));
    if (mi == 0ULL) out.top1_residual = std::move(r);
  }
  const uint64_t cbytes = bwen_rd_u64(work1.data(), base_wb);
  if (cbytes < L0C1_HDR_WORDS * 8ULL || base_wb + 8ULL + cbytes > work1.size()) return out;
  const uint8_t *cbuf = work1.data() + base_wb + 8ULL;
  const uint64_t fl = bwen_rd_u64(cbuf, 24ULL);
  const uint64_t obbt_ex = ((fl & L0C1_FLAG_OBBT) != 0ULL) ? (p * 8ULL) : 0ULL;
  const uint64_t cneed =
      l0c1_work_bytes(n, p, (fl >> 8ULL) & 255ULL, (fl >> 16ULL) & 65535ULL) + obbt_ex;
  std::vector<uint8_t> work2(static_cast<size_t>(cneed + 64ULL), 0U);
  out.s2_ok = (bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), cbuf, cbytes,
                                        work2.data(), cneed) == 1ULL);
  return out;
}

static void build_synthetic_library(uint64_t n, uint64_t n_comps, uint64_t reps_per_c,
                                    uint64_t seed, std::vector<double> &X_out,
                                    std::vector<uint32_t> &comp_out) {
  SplitMixRng rng(seed);
  const uint64_t p = n_comps * reps_per_c;
  X_out.assign(static_cast<size_t>(n * p), 0.0);
  comp_out.assign(static_cast<size_t>(p), 0U);
  for (uint64_t c = 0; c < n_comps; ++c) {
    const double c1 = 22.0 + (static_cast<double>(n) - 44.0) *
                                 (static_cast<double>(c) + 0.5) / static_cast<double>(n_comps);
    const double c2 = std::min(static_cast<double>(n) - 18.0,
                               std::max(18.0, c1 + rng.uniform(-16.0, 16.0)));
    const double w1 = rng.uniform(4.2, 8.5), w2 = rng.uniform(3.8, 7.5);
    const double a2 = rng.uniform(0.30, 0.65);
    for (uint64_t r = 0; r < reps_per_c; ++r) {
      const uint64_t j = c * reps_per_c + r;
      comp_out[static_cast<size_t>(j)] = static_cast<uint32_t>(c);
      const double jw1 = w1 * (1.0 + 0.03 * static_cast<double>(r));
      const double ja2 = a2 * (1.0 + 0.04 * (static_cast<double>(r) - 1.0));
      double n2 = 0.0;
      double *col = X_out.data() + j * n;
      for (uint64_t i = 0; i < n; ++i) {
        const double x = static_cast<double>(i);
        const double d1 = (x - c1) / jw1, d2 = (x - c2) / w2;
        col[i] = std::exp(-0.5 * d1 * d1) + ja2 * std::exp(-0.5 * d2 * d2);
        n2 += col[i] * col[i];
      }
      const double inv = 1.0 / std::sqrt(std::max(n2, 1e-30));
      for (uint64_t i = 0; i < n; ++i) col[i] *= inv;
    }
  }
}

static bool test_ebic_formula_and_safety() {
  CHECK_TRUE(std::fabs(bwen_uq::log_binom_f64(1800ULL, 0ULL)) == 0.0, "binom k=0");
  CHECK_TRUE(std::fabs(bwen_uq::log_binom_f64(1800ULL, 1800ULL)) == 0.0, "binom k=n");
  CHECK_TRUE(std::fabs(bwen_uq::log_binom_f64(10ULL, 3ULL) - std::log(120.0)) < 1e-12,
             "log_binom(10,3) == log(120)");
  const double ref = 820.5 * std::log(0.054 / 1000.0) + 5.0 * std::log(820.5) +
                     2.0 * 0.5 * bwen_uq::log_binom_f64(1800ULL, 5ULL);
  const double got = bwen_uq::eval_ebic(0.054, 1000ULL, 820.5, 5ULL, 1800ULL, 0.5);
  CHECK_TRUE(std::fabs(got - ref) <= 1e-12, "eval_ebic closed-form parity");

  // Empty pool, zero dims, NaN/Inf/negative p_fit, and out-of-bounds support safety
  std::vector<bwen_uq::RashomonCandidate> empty_pool;
  const auto r_empty = bwen_uq::compute_rashomon_uq(240ULL, 45ULL, empty_pool);
  CHECK_TRUE(!r_empty.ok && r_empty.k_hat == 0ULL && r_empty.model_probs.empty(),
             "empty pool returns ok=false safely");
  const auto r_zero = bwen_uq::compute_rashomon_uq(0ULL, 45ULL, empty_pool);
  CHECK_TRUE(!r_zero.ok && !std::isnan(r_zero.ebic_min), "n=0 safety");

  const double qnan = std::numeric_limits<double>::quiet_NaN();
  const double pinf = std::numeric_limits<double>::infinity();
  std::vector<bwen_uq::RashomonCandidate> poisoned = {
      {qnan, 1ULL, {2U}}, {pinf, 1ULL, {3U}}, {-0.25, 1ULL, {1U}},
      {0.10, 3ULL, {1U}}, {0.10, 1ULL, {99U}}};
  const auto r_bad = bwen_uq::compute_rashomon_uq(100ULL, 20ULL, poisoned);
  CHECK_TRUE(!r_bad.ok && r_bad.n_distinct_models == 0ULL, "all-malformed pool rejected");

  // Add one valid candidate alongside malformed entries + NaN residual
  poisoned.emplace_back(0.04, std::vector<uint32_t>{3U, 7U});
  std::vector<double> nan_res(100U, 0.0);
  nan_res[17] = qnan;
  bwen_uq::RashomonUQConfig cfg_nan;
  cfg_nan.gamma = qnan;
  cfg_nan.n_eff = qnan;
  const auto r_mix = bwen_uq::compute_rashomon_uq(
      100ULL, 20ULL, poisoned, nullptr, cfg_nan, nan_res.data());
  CHECK_TRUE(r_mix.ok && r_mix.k_hat == 2ULL && std::isfinite(r_mix.ebic_min),
             "valid candidate survives poisoned neighbors and NaN config");
  CHECK_TRUE(std::fabs(r_mix.model_probs[0] - 1.0) < 1e-14 &&
                 std::fabs(r_mix.pip(3U) - 1.0) < 1e-14 &&
                 !std::isnan(r_mix.bartlett_neff_ratio) && !r_mix.bartlett_mismatch_warn,
             "no NaNs leak into Boltzmann PIPs or Bartlett diagnostic");
  return true;
}

static bool test_ebic_exact_k_dedup_and_boltzmann() {
  const uint64_t n = 240ULL, n_comps = 15ULL, reps = 3ULL, p = n_comps * reps;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_synthetic_library(n, n_comps, reps, 20261214ULL, X, comp);

  // Test K* in {0, 1, 3, 4} on noisy mixtures solved via certified q=1..6 pools
  const std::vector<std::vector<uint32_t>> true_supports = {
      {}, {13U}, {2U, 19U, 37U}, {1U, 10U, 25U, 40U}};
  const std::vector<std::vector<double>> true_weights = {
      {}, {1.8}, {2.1, 1.4, 0.9}, {2.0, 1.5, 1.1, 0.85}};
  for (size_t tc = 0; tc < true_supports.size(); ++tc) {
    SplitMixRng rng(9100ULL + tc * 37ULL);
    std::vector<double> y(static_cast<size_t>(n), 0.0);
    std::vector<uint32_t> expected_cids;
    for (size_t idx = 0; idx < true_supports[tc].size(); ++idx) {
      const uint32_t col = true_supports[tc][idx];
      expected_cids.push_back(comp[col]);
      for (uint64_t i = 0; i < n; ++i)
        y[i] += true_weights[tc][idx] * X[static_cast<uint64_t>(col) * n + i];
    }
    std::sort(expected_cids.begin(), expected_cids.end());
    double y2 = 0.0;
    for (uint64_t i = 0; i < n; ++i) { y[i] += 0.012 * rng.normal(); y2 += y[i] * y[i]; }

    std::vector<bwen_uq::RashomonCandidate> multi_q_pool;
    std::vector<double> best_k_res;
    for (uint64_t q = 1ULL; q <= 6ULL; ++q) {
      auto pq = solve_and_verify_l0c1(n, p, X.data(), y.data(), comp.data(), q, 8ULL);
      CHECK_TRUE(pq.s1_ok && pq.s2_ok, "Stage-1 + Stage-2 L0C1 pass on q=1..6 pool");
      if (q == std::max<uint64_t>(1ULL, expected_cids.size())) {
        best_k_res = pq.top1_residual;
      }
      multi_q_pool.insert(multi_q_pool.end(), pq.cands.begin(), pq.cands.end());
    }

    for (double gm : {0.5, 1.0}) {
      bwen_uq::RashomonUQConfig uq_cfg;
      uq_cfg.gamma = gm;
      uq_cfg.null_p_fit = 0.5 * y2;
      const auto uq = bwen_uq::compute_rashomon_uq(
          n, p, multi_q_pool, comp.data(), uq_cfg, best_k_res.data());
      CHECK_TRUE(uq.ok && uq.k_hat == expected_cids.size() && uq.selected_cids == expected_cids,
                 "EBIC_gamma selected exact K* and compounds");
      CHECK_TRUE(!uq.bartlett_mismatch_warn && uq.bartlett_neff_ratio > 0.45,
                 "white residual no Bartlett mismatch warning");
      double sum_m = 0.0, sum_pip = 0.0, max_inact = 0.0, sum_inact = 0.0;
      for (double pm : uq.model_probs) {
        CHECK_TRUE(pm >= 0.0 && pm <= 1.0, "model_prob in [0,1]");
        sum_m += pm;
      }
      CHECK_TRUE(std::fabs(sum_m - 1.0) <= 1e-13, "Boltzmann model probs sum to 1");
      for (const auto &kv : uq.compound_pip) {
        CHECK_TRUE(kv.second >= 0.0 && kv.second <= 1.0, "PIP in [0,1]");
        sum_pip += kv.second;
      }
      for (uint32_t cid : expected_cids) CHECK_TRUE(uq.pip(cid) > 0.95, "true PIP > 0.95");
      uint64_t n_inact = 0ULL;
      for (uint32_t cid = 0; cid < n_comps; ++cid) {
        if (std::find(expected_cids.begin(), expected_cids.end(), cid) == expected_cids.end()) {
          max_inact = std::max(max_inact, uq.pip(cid));
          sum_inact += uq.pip(cid);
          ++n_inact;
        }
      }
      CHECK_TRUE(max_inact < 0.40 && (sum_inact / static_cast<double>(n_inact)) < 0.06,
                 "inactive PIPs calibrated (< 0.06 mean, < 0.40 max)");
      CHECK_TRUE(std::fabs(sum_pip - static_cast<double>(expected_cids.size())) < 0.65,
                 "Boltzmann E[K] calibrated around K*");
    }

    // Replicate-duplication invariance audit on K* = 3
    if (expected_cids.size() == 3U) {
      bwen_uq::RashomonUQConfig uq_cfg;
      uq_cfg.gamma = 0.5; uq_cfg.null_p_fit = 0.5 * y2;
      const auto uq_base = bwen_uq::compute_rashomon_uq(n, p, multi_q_pool, comp.data(), uq_cfg);
      std::vector<uint32_t> comp_dup = comp;
      for (int e = 0; e < 21; ++e) comp_dup.push_back(0U);
      for (int e = 0; e < 12; ++e) comp_dup.push_back(6U);
      auto pool_dup = multi_q_pool;
      for (int d = 0; d < 10; ++d) {
        pool_dup.emplace_back(multi_q_pool[0].p_fit * 1.001,
                              std::vector<uint32_t>{static_cast<uint32_t>(p + d), 19U, 37U});
      }
      const auto uq_dup = bwen_uq::compute_rashomon_uq(
          n, static_cast<uint64_t>(comp_dup.size()), pool_dup, comp_dup.data(), uq_cfg);
      CHECK_TRUE(uq_dup.k_hat == uq_base.k_hat &&
                     uq_dup.n_distinct_models == uq_base.n_distinct_models &&
                     std::fabs(uq_dup.ebic_min - uq_base.ebic_min) <= 1e-13,
                 "EBIC_min and model count invariant to replicate duplication");
      for (uint32_t c = 0; c < n_comps; ++c) {
        CHECK_TRUE(std::fabs(uq_dup.pip(c) - uq_base.pip(c)) <= 1e-14,
                   "0.0 replicate-duplication bias in Boltzmann PIPs");
      }
    }
  }

  const std::vector<uint32_t> comp4 = {0U, 0U, 1U, 2U};
  const std::vector<bwen_uq::RashomonCandidate> tied_pool = {
      {0.050, {0U, 2U}}, {0.052, {1U, 2U}}, {0.050, {2U, 3U}}};
  const auto uq_tie = bwen_uq::compute_rashomon_uq(200ULL, 4ULL, tied_pool, comp4.data());
  CHECK_TRUE(uq_tie.ok && uq_tie.n_distinct_models == 2ULL, "duplicate compound set collapsed");
  CHECK_TRUE(std::fabs(uq_tie.pip(0U) - 0.5) <= 1e-14 &&
                 std::fabs(uq_tie.pip(1U) - 1.0) <= 1e-14 &&
                 std::fabs(uq_tie.pip(2U) - 0.5) <= 1e-14,
             "exact 0.5 / 1.0 / 0.5 Boltzmann PIP split under replicate asymmetry");
  return true;
}

static bool test_bartlett_acf_mismatch_warning() {
  const uint64_t n = 240ULL;
  for (uint64_t s = 0; s < 10ULL; ++s) {
    SplitMixRng rng(5500ULL + s);
    std::vector<double> r_white(static_cast<size_t>(n));
    for (double &v : r_white) v = 0.02 * rng.normal();
    const double neff_w = bwen_uq::bartlett_residual_neff(r_white.data(), n);
    CHECK_TRUE(neff_w / static_cast<double>(n) > 0.45, "white residual high Bartlett DOF");
  }

  // Deterministic mismatch: broad unmodeled Gaussian peak + smooth continuum drift
  std::vector<double> r_mm(static_cast<size_t>(n), 0.0);
  for (uint64_t i = 0; i < n; ++i) {
    const double x = static_cast<double>(i), u = (x - 110.0) / 14.0;
    r_mm[i] = 0.35 * std::exp(-0.5 * u * u) + 0.12 * std::sin(x / 28.0);
  }
  const std::vector<bwen_uq::RashomonCandidate> pool1 = {{0.08, {1U, 4U}}};
  const auto uq_mm =
      bwen_uq::compute_rashomon_uq(n, 10ULL, pool1, nullptr, {}, r_mm.data());
  CHECK_TRUE(uq_mm.bartlett_neff_ratio < 0.15 && uq_mm.bartlett_mismatch_warn,
             "Bartlett n_eff(r_hat)/n < 0.15 flags deterministic mismatch");
  return true;
}

static bool test_varpro_disabled_identity_and_catmull_rom() {
  const uint64_t n = 240ULL, p = 18ULL;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_synthetic_library(n, 6ULL, 3ULL, 7777ULL, X, comp);

  std::vector<double> y_clean(static_cast<size_t>(n), 0.0), y_sh(static_cast<size_t>(n), 0.0);
  for (uint64_t i = 0; i < n; ++i) {
    y_clean[i] = 1.9 * X[2ULL * n + i] + 1.2 * X[10ULL * n + i];
  }
  bwen_varpro::shift_catmull_rom_1d(y_clean.data(), n, 0.85, y_sh.data());
  y_sh[0] = -0.0;  // verify exact sign-bit preservation when disabled

  // Default config MUST have enable_varpro == false and delta_max == 1.5
  bwen_varpro::VarProConfig cfg_default;
  CHECK_TRUE(!cfg_default.enable_varpro && std::fabs(cfg_default.delta_max - 1.5) < 1e-15,
             "VarPro strictly disabled by default with delta_max = 1.5");
  std::vector<double> y_out(static_cast<size_t>(n), 123.0);
  const auto r_dis = bwen_varpro::align_spectrum_varpro(
      X.data(), n, p, y_sh.data(), y_out.data(), cfg_default, comp.data());
  CHECK_TRUE(!r_dis.accepted && r_dis.delta_hat == 0.0, "disabled returns delta_hat == 0.0");
  CHECK_TRUE(std::memcmp(y_out.data(), y_sh.data(), static_cast<size_t>(n * 8ULL)) == 0,
             "disabled VarPro returns exact bit-identical y");

  // Catmull-Rom constant and affine reproduction + in-place safety
  std::vector<double> ones(static_cast<size_t>(n), 1.0), aff(static_cast<size_t>(n));
  std::vector<double> sh_ones(static_cast<size_t>(n)), sh_aff(static_cast<size_t>(n));
  for (uint64_t i = 0; i < n; ++i) aff[i] = 3.2 - 0.45 * static_cast<double>(i);
  for (double d : {-1.10, -0.65, 0.37, 1.10}) {
    bwen_varpro::shift_catmull_rom_1d(ones.data(), n, d, sh_ones.data());
    bwen_varpro::shift_catmull_rom_1d(aff.data(), n, d, sh_aff.data());
    for (uint64_t i = 0; i < n; ++i) {
      const double exp_aff = 3.2 - 0.45 * (static_cast<double>(i) + d);
      CHECK_TRUE(std::fabs(sh_ones[i] - 1.0) <= 1e-14, "Catmull-Rom constant reproduction");
      CHECK_TRUE(std::fabs(sh_aff[i] - exp_aff) <= 1e-12, "Catmull-Rom affine reproduction");
    }
  }
  std::vector<double> inp = aff;
  bwen_varpro::shift_catmull_rom_1d(inp.data(), n, -0.65, inp.data());
  for (uint64_t i = 0; i < n; ++i) {
    const double exp_aff = 3.2 - 0.45 * (static_cast<double>(i) - 0.65);
    CHECK_TRUE(std::fabs(inp[i] - exp_aff) <= 1e-12, "in-place Catmull-Rom shift safety");
  }
  return true;
}

static bool test_varpro_bic_gate_and_multishift_l0c1() {
  const uint64_t n = 240ULL, n_comps = 15ULL, reps = 3ULL, p = n_comps * reps;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_synthetic_library(n, n_comps, reps, 20260610ULL, X, comp);
  const std::vector<double> X_orig_snapshot = X;

  const std::vector<uint32_t> supp_true = {2U, 19U, 37U};
  const std::vector<double> w_true = {2.2, 1.45, 0.95};
  const std::vector<uint32_t> true_cids = {comp[2], comp[19], comp[37]};
  std::vector<double> y_clean(static_cast<size_t>(n), 0.0);
  for (size_t a = 0; a < supp_true.size(); ++a) {
    for (uint64_t i = 0; i < n; ++i) {
      y_clean[i] += w_true[a] * X[static_cast<uint64_t>(supp_true[a]) * n + i];
    }
  }

  bwen_varpro::VarProConfig cfg;
  cfg.enable_varpro = true; cfg.delta_max = 1.5; cfg.k_target = 3ULL;
  for (uint64_t tr = 0; tr < 20ULL; ++tr) {
    SplitMixRng rng(31000ULL + tr * 131ULL);
    std::vector<double> y_unsh(static_cast<size_t>(n)), y_out(static_cast<size_t>(n));
    for (uint64_t i = 0; i < n; ++i) y_unsh[i] = y_clean[i] + 0.008 * rng.normal();
    const auto vp0 = bwen_varpro::align_spectrum_varpro(
        X.data(), n, p, y_unsh.data(), y_out.data(), cfg, comp.data());
    CHECK_TRUE(!vp0.accepted && vp0.delta_hat == 0.0 &&
                   std::memcmp(y_out.data(), y_unsh.data(), static_cast<size_t>(n * 8ULL)) == 0,
               "1-DOF BIC gate rejects spurious shift and preserves bit-identical y");
  }
  const double shifts[4] = {-1.10, -0.65, 0.65, 1.10};
  for (int si = 0; si < 4; ++si) {
    const double d_true = shifts[si];
    SplitMixRng rng(44000ULL + static_cast<uint64_t>(si) * 97ULL);
    std::vector<double> y_obs(static_cast<size_t>(n)), y_hat(static_cast<size_t>(n));
    bwen_varpro::shift_catmull_rom_1d(y_clean.data(), n, d_true, y_obs.data());
    for (uint64_t i = 0; i < n; ++i) y_obs[i] += 0.009 * rng.normal();
    const auto vp = bwen_varpro::align_spectrum_varpro(
        X.data(), n, p, y_obs.data(), y_hat.data(), cfg, comp.data());
    CHECK_TRUE(std::memcmp(X.data(), X_orig_snapshot.data(), X.size() * 8U) == 0, "0 X changes");
    CHECK_TRUE(vp.accepted && std::fabs(vp.delta_hat) <= cfg.delta_max &&
                   std::fabs(vp.delta_hat - d_true) < 0.05,
               "VarPro recovers true shift to < 0.05 bins within delta_max");

    // Verify unmodified Stage-1 bwen_l0_card_fast + Stage-2 L0C1 checker (rc == 1)
    const auto raw_sol =
        solve_and_verify_l0c1(n, p, X.data(), y_obs.data(), comp.data(), 3ULL, 8ULL);
    const auto aln_sol =
        solve_and_verify_l0c1(n, p, X.data(), y_hat.data(), comp.data(), 3ULL, 8ULL);
    CHECK_TRUE(raw_sol.s1_ok && raw_sol.s2_ok && aln_sol.s1_ok && aln_sol.s2_ok,
               "Unmodified bwen_l0_card_fast + Stage-2 bwen_l0_card_check_bytes rc == 1");
    CHECK_TRUE(aln_sol.best_obj < 0.35 * raw_sol.best_obj,
               "VarPro y-alignment drops primal fit residual vs unaligned");

    // End-to-end Strategy 6 + Stage-1/Stage-2 q=1..5 + Strategy 10 EBIC_gamma UQ
    std::vector<bwen_uq::RashomonCandidate> path_pool;
    for (uint64_t q = 1ULL; q <= 5ULL; ++q) {
      const auto pq = solve_and_verify_l0c1(n, p, X.data(), y_hat.data(), comp.data(), q, 6ULL);
      CHECK_TRUE(pq.s1_ok && pq.s2_ok, "Stage-2 L0C1 rc == 1 across all q=1..5 on (X, y_hat)");
      path_pool.insert(path_pool.end(), pq.cands.begin(), pq.cands.end());
    }
    bwen_uq::RashomonUQConfig vp_uq_cfg;
    vp_uq_cfg.gamma = 1.0;
    vp_uq_cfg.n_eff = vp.out_neff;
    const auto uq = bwen_uq::compute_rashomon_uq(n, p, path_pool, comp.data(), vp_uq_cfg);
    CHECK_TRUE(uq.ok && uq.k_hat == 3ULL && uq.selected_cids == true_cids,
               "End-to-end VarPro + L0CardFast + L0C1 + EBIC_gamma recovers exact K*=3");
  }

  // Also test p <= 32 branch + NaN fallback safety on VarPro
  std::vector<double> y_sm0(static_cast<size_t>(n), 0.0);
  for (uint64_t i = 0; i < n; ++i) y_sm0[i] = 1.9 * X[2ULL * n + i] + 1.4 * X[19ULL * n + i];
  std::vector<double> y_small(static_cast<size_t>(n)), y_small_out(static_cast<size_t>(n));
  bwen_varpro::shift_catmull_rom_1d(y_sm0.data(), n, 0.65, y_small.data());
  const auto vp_p24 = bwen_varpro::align_spectrum_varpro(
      X.data(), n, 24ULL, y_small.data(), y_small_out.data(), cfg, comp.data());
  CHECK_TRUE(vp_p24.accepted && std::fabs(vp_p24.delta_hat - 0.65) < 0.02,
             "p <= 32 branch recovery");

  y_small[12] = std::numeric_limits<double>::quiet_NaN();
  const auto vp_nan = bwen_varpro::align_spectrum_varpro(
      X.data(), n, 24ULL, y_small.data(), y_small_out.data(), cfg, comp.data());
  CHECK_TRUE(!vp_nan.accepted && vp_nan.delta_hat == 0.0 && std::isnan(y_small_out[12]),
             "NaN input falls back cleanly to identity copy of y");
  return true;
}

}  // namespace

int main() {
  std::printf("[1/5] test_ebic_formula_and_safety ...\n");
  if (!test_ebic_formula_and_safety()) return 1;
  std::printf("[2/5] test_ebic_exact_k_dedup_and_boltzmann ...\n");
  if (!test_ebic_exact_k_dedup_and_boltzmann()) return 1;
  std::printf("[3/5] test_bartlett_acf_mismatch_warning ...\n");
  if (!test_bartlett_acf_mismatch_warning()) return 1;
  std::printf("[4/5] test_varpro_disabled_identity_and_catmull_rom ...\n");
  if (!test_varpro_disabled_identity_and_catmull_rom()) return 1;
  std::printf("[5/5] test_varpro_bic_gate_and_multishift_l0c1 ...\n");
  if (!test_varpro_bic_gate_and_multishift_l0c1()) return 1;
  std::printf("== test_spectral_uq_varpro: ALL 5 TEST GROUPS PASSED ==\n");
  return 0;
}
