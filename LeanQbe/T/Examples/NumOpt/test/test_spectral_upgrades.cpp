/*
 * test_spectral_upgrades.cpp - ASan + UBSan + -Wall -Wextra -Werror unit and
 * end-to-end Stage-1/Stage-2 L0C1 verification suite for all 7 zero-TCB
 * spectral conditioning, alignment, calibration, FTIR, IRLS, and Rashomon
 * post-ranking headers in LeanQbe/T/Examples/NumOpt/bench/.
 */

#include "../bench/bwen_ftir_harmonize.h"
#include "../bench/bwen_instrument_psf.h"
#include "../bench/bwen_irls.h"
#include "../bench/bwen_rashomon_rerank.h"
#include "../bench/bwen_varpro_emsc.h"
#include "../bench/bwen_varpro_fastgate.h"
#include "../bench/bwen_varpro_psf.h"
#include "bwen_l0_card_checker.h"
#include "bwen_l0_card_fast.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <vector>

namespace {

#define CHECK_TRUE(cond, msg)                                             \
  do {                                                                    \
    if (!(cond)) {                                                        \
      std::fprintf(stderr, "FAIL [%d]: %s\n", __LINE__, (msg));           \
      return false;                                                       \
    }                                                                     \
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
  bwen_wr_u64(buf.data(), 16ULL, n);
  bwen_wr_u64(buf.data(), 24ULL, p);
  bwen_wr_u64(buf.data(), 56ULL, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  std::memcpy(buf.data() + off, X, static_cast<size_t>(n * p * 8ULL));
  off += static_cast<size_t>(n * p * 8ULL);
  std::memcpy(buf.data() + off, y, static_cast<size_t>(n * 8ULL));
  off += static_cast<size_t>((n + 2ULL * p) * 8ULL);
  for (uint64_t j = 0ULL; j < p; ++j) bwen_wr_f64(buf.data(), off + j * 8ULL, rho_val);
  off += static_cast<size_t>(2ULL * p * 8ULL);
  for (uint64_t j = 0ULL; j < p; ++j) bwen_wr_f64(buf.data(), off + j * 8ULL, iv_pinf());
  return buf;
}

static std::vector<uint8_t> pack_fast_cfg(double rel_tol, uint64_t max_nodes, uint64_t K,
                                          uint64_t M, uint64_t p, const uint32_t *comp_id) {
  uint64_t flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL |
                   L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
                   L0_CARD_FAST_FLAG_EMIT_L0C1;
  if (comp_id != nullptr) flags |= L0_CARD_FAST_FLAG_COMP_DISTINCT;
  const size_t sz = L0_CARD_FAST_CFG_HDR + static_cast<size_t>(p * 8ULL) +
                    (comp_id != nullptr ? static_cast<size_t>(bwen_align8(p * 4ULL)) : 0U);
  std::vector<uint8_t> cfg(sz, 0U);
  bwen_wr_f64(cfg.data(), 0ULL, rel_tol);
  bwen_wr_u64(cfg.data(), 8ULL, max_nodes);
  bwen_wr_u64(cfg.data(), 16ULL, flags);
  bwen_wr_u64(cfg.data(), 24ULL, K);
  bwen_wr_u64(cfg.data(), 32ULL, M);
  if (comp_id != nullptr) {
    std::memcpy(cfg.data() + L0_CARD_FAST_CFG_HDR + static_cast<size_t>(p * 8ULL),
                comp_id, static_cast<size_t>(p * 4ULL));
  }
  return cfg;
}

struct L0VerifyOut {
  bool s1_ok = false;
  bool s2_ok = false;
  bool obbt_used = false;
  uint64_t nodes = 0ULL;
  double best_obj = 0.0;
  std::vector<uint32_t> top1_supp;
  std::vector<bwen_rerank::PoolCandidate> pool;
};

static L0VerifyOut solve_and_verify_l0c1(uint64_t n, uint64_t p, const double *X,
                                         const double *y, const uint32_t *comp_id,
                                         uint64_t K, uint64_t M = 4ULL, double rho = 1e-4) {
  L0VerifyOut out;
  const auto pbuf = pack_bwn1_nonneg(n, p, X, y, rho);
  const auto cfg = pack_fast_cfg(1e-4, 100000ULL, K, M, p, comp_id);
  const uint64_t base_wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
  std::vector<uint8_t> work1(static_cast<size_t>(base_wb + 24ULL * 1024ULL * 1024ULL), 0U);
  out.s1_ok = (bwen_l0_card_fast_solve_bytes(
                   pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                   work1.data(), work1.size()) == 1ULL);
  if (!out.s1_ok) return out;
  out.best_obj = bwen_rd_f64(work1.data(), 16ULL);
  out.nodes = bwen_rd_u64(work1.data(), 40ULL);
  const uint64_t m_found = std::min(bwen_rd_u64(work1.data(), 48ULL), M);
  const uint8_t *wbase = work1.data() + L0_CARD_FAST_OUT_HDR;
  uint64_t poff = p * 8ULL;
  const double *pool_P = reinterpret_cast<const double *>(wbase + poff);
  poff += M * 8ULL;
  const uint64_t *pool_nnz = reinterpret_cast<const uint64_t *>(wbase + poff);
  poff += M * 8ULL;
  const uint32_t *pool_supp = reinterpret_cast<const uint32_t *>(wbase + poff);
  poff += bwen_align8(M * K * 4ULL);
  const double *pool_vals = reinterpret_cast<const double *>(wbase + poff);
  for (uint64_t mi = 0ULL; mi < m_found; ++mi) {
    const uint64_t nz = std::min(pool_nnz[mi], K);
    bwen_rerank::PoolCandidate cand;
    cand.p_hi = pool_P[mi];
    for (uint64_t a = 0ULL; a < nz; ++a) {
      const double v = pool_vals[mi * K + a];
      if (std::fabs(v) <= 1e-13) continue;
      cand.supp.push_back(pool_supp[mi * K + a]);
      cand.vals.push_back(v);
    }
    if (mi == 0ULL) {
      out.top1_supp = cand.supp;
      std::sort(out.top1_supp.begin(), out.top1_supp.end());
    }
    out.pool.push_back(std::move(cand));
  }
  const uint64_t cbytes = bwen_rd_u64(work1.data(), base_wb);
  if (cbytes < L0C1_HDR_WORDS * 8ULL || base_wb + 8ULL + cbytes > work1.size()) return out;
  const uint8_t *cbuf = work1.data() + base_wb + 8ULL;
  const uint64_t fl = bwen_rd_u64(cbuf, 24ULL);
  out.obbt_used = ((fl & L0C1_FLAG_OBBT) != 0ULL);
  const uint64_t obbt_ex = out.obbt_used ? (p * 8ULL) : 0ULL;
  const uint64_t cneed =
      l0c1_work_bytes(n, p, (fl >> 8ULL) & 255ULL, (fl >> 16ULL) & 65535ULL) + obbt_ex;
  std::vector<uint8_t> work2(static_cast<size_t>(cneed + 64ULL), 0U);
  out.s2_ok = (bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), cbuf, cbytes,
                                        work2.data(), cneed) == 1ULL);
  return out;
}

static void build_peak_library(uint64_t n, uint64_t n_comps, uint64_t reps,
                               double w_lo, double w_hi, uint64_t seed,
                               std::vector<double> &X_out, std::vector<uint32_t> &comp_out) {
  SplitMixRng rng(seed);
  const uint64_t p = n_comps * reps;
  X_out.assign(static_cast<size_t>(n * p), 0.0);
  comp_out.assign(static_cast<size_t>(p), 0U);
  for (uint64_t c = 0ULL; c < n_comps; ++c) {
    const double c1 = 20.0 + (static_cast<double>(n) - 40.0) *
                                 (static_cast<double>(c) + 0.5) / static_cast<double>(n_comps);
    const double c2 = std::min(static_cast<double>(n) - 18.0,
                               std::max(18.0, c1 + rng.uniform(-35.0, 35.0)));
    const double c3 = std::min(static_cast<double>(n) - 18.0,
                               std::max(18.0, static_cast<double>(n) - 1.0 - c1));
    const double w1 = rng.uniform(w_lo, w_hi);
    const double w2 = rng.uniform(w_lo, w_hi);
    const double w3 = rng.uniform(w_lo, w_hi);
    const double a2 = rng.uniform(0.40, 0.75);
    const double a3 = rng.uniform(0.25, 0.55);
    for (uint64_t r = 0ULL; r < reps; ++r) {
      const uint64_t j = c * reps + r;
      comp_out[static_cast<size_t>(j)] = static_cast<uint32_t>(c);
      const double jw1 = w1 * (1.0 + 0.025 * static_cast<double>(r));
      double n2 = 0.0;
      double *col = X_out.data() + j * n;
      for (uint64_t i = 0ULL; i < n; ++i) {
        const double x = static_cast<double>(i);
        const double d1 = (x - c1) / jw1;
        const double d2 = (x - c2) / w2;
        const double d3 = (x - c3) / w3;
        const double v = std::exp(-0.5 * d1 * d1) + a2 * std::exp(-0.5 * d2 * d2) +
                         a3 * std::exp(-0.5 * d3 * d3);
        col[i] = v;
        n2 += v * v;
      }
      const double inv = 1.0 / std::sqrt(std::max(n2, 1e-30));
      for (uint64_t i = 0ULL; i < n; ++i) col[i] *= inv;
    }
  }
}

static bool dense_cholesky(int n, const std::vector<double> &A, std::vector<double> &L) {
  L.assign(static_cast<size_t>(n * n), 0.0);
  for (int i = 0; i < n; ++i) {
    for (int j = 0; j <= i; ++j) {
      double s = A[static_cast<size_t>(i * n + j)];
      for (int k = 0; k < j; ++k) {
        s -= L[static_cast<size_t>(i * n + k)] * L[static_cast<size_t>(j * n + k)];
      }
      if (i == j) {
        if (!(s > 0.0)) return false;
        L[static_cast<size_t>(i * n + i)] = std::sqrt(s);
      } else {
        L[static_cast<size_t>(i * n + j)] = s / L[static_cast<size_t>(j * n + j)];
      }
    }
  }
  return true;
}

static void dense_lower_solve(int n, const std::vector<double> &L, int cols,
                              const double *B, double *X) {
  for (int c = 0; c < cols; ++c) {
    const double *bc = B + static_cast<size_t>(c * n);
    double *xc = X + static_cast<size_t>(c * n);
    for (int i = 0; i < n; ++i) {
      double s = bc[i];
      for (int k = 0; k < i; ++k) s -= L[static_cast<size_t>(i * n + k)] * xc[k];
      xc[i] = s / L[static_cast<size_t>(i * n + i)];
    }
  }
}

// ============================================================================
// Group 1: bwen_irls.h (Redescending Cap, Rel-Res Floor, Pilot Spike Mask,
//          Masked Bins, Banded AR(q) Parity, and E2E L0C1 rc == 1)
// ============================================================================

static bool test_irls_all_upgrades() {
  using namespace bwen_irls;

  // Verify defaults: strictly opt-in, redescending max_std_cap = 15.0, rel_res floor = 2e-3
  IrlsConfig def_cfg;
  CHECK_TRUE(!def_cfg.enable_irls, "IRLS disabled by default");
  CHECK_TRUE(std::fabs(def_cfg.max_std_cap - 15.0) < 1e-12, "default max_std_cap == 15.0");
  CHECK_TRUE(std::fabs(def_cfg.min_rel_res_floor - 2e-3) < 1e-15, "default min_rel_res_floor == 2e-3");

  const uint64_t n = 256ULL, p = 32ULL;
  std::vector<double> X_sharp;
  std::vector<uint32_t> comp_sharp;
  build_peak_library(n, p, 1ULL, 1.1, 1.6, 1001ULL, X_sharp, comp_sharp);

  // (a) Exact ultra-high-SNR (> 60 dB) sharp-peak match:
  //     MUST flag 0 spikes, irls_activated == false, 0 pixels downweighted!
  {
    SplitMixRng rng(1002ULL);
    std::vector<double> y_exact(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_exact[i] = 2.0 * X_sharp[3ULL * n + i] + 1.4 * X_sharp[14ULL * n + i] +
                   0.9 * X_sharp[25ULL * n + i] + 5e-5 * rng.normal();
    }
    // Add tiny isolated quantization-like residual glitch below floor (rel_res < 2e-3)
    y_exact[120] += 1e-4;

    const auto sm = mask_pilot_residual_spikes_from_dict(
        X_sharp.data(), y_exact.data(), n, p, comp_sharp.data());
    CHECK_TRUE(sm.checked && sm.skipped_low_rel_res && sm.n_flagged == 0ULL,
               "exact high-SNR sharp-peak match: 0 spikes flagged");

    IrlsConfig cfg;
    cfg.enable_irls = true;
    cfg.k_target = 3ULL;
    const auto ir = estimate_irls_weights(X_sharp.data(), y_exact.data(), n, p, comp_sharp.data(), cfg);
    CHECK_TRUE(!ir.activated && ir.skipped_low_rel_res && ir.n_downweighted == 0ULL,
               "exact high-SNR sharp-peak match: irls_activated == false and 0 pixels downweighted");
    for (double wi : ir.weights) CHECK_TRUE(wi == 1.0, "all weights == 1.0 on exact match");
  }

  // (b) Clean white Gaussian null across broad+baseline and sharp-line dictionaries: 0 false triggers
  {
    SplitMixRng rng(2003ULL);
    int false_irls = 0;
    int false_spikes = 0;
    for (int trial = 0; trial < 20; ++trial) {
      const bool sharp = (trial >= 10);
      std::vector<double> X_t;
      std::vector<uint32_t> comp_t;
      build_peak_library(n, p, 1ULL, sharp ? 1.4 : 4.0, sharp ? 2.0 : 6.0,
                         2100ULL + static_cast<uint64_t>(trial), X_t, comp_t);
      std::vector<double> y_t(static_cast<size_t>(n), 0.0);
      for (uint64_t i = 0ULL; i < n; ++i) {
        const double u = static_cast<double>(i) / static_cast<double>(n - 1ULL);
        const double base = sharp ? 0.0 : (0.15 + 0.25 * u - 0.12 * u * u);
        y_t[i] = base + 1.8 * X_t[4ULL * n + i] + 1.1 * X_t[15ULL * n + i] +
                 0.7 * X_t[27ULL * n + i] + 0.015 * rng.normal();
      }
      IrlsConfig cfg;
      cfg.enable_irls = true;
      cfg.k_target = 5ULL;
      const auto ir = estimate_irls_weights(X_t.data(), y_t.data(), n, p, comp_t.data(), cfg);
      if (ir.activated) ++false_irls;
      if (sharp) {
        const auto sp = mask_pilot_residual_spikes_from_dict(X_t.data(), y_t.data(), n, p, comp_t.data());
        if (sp.n_flagged > 0ULL) ++false_spikes;
      }
    }
    CHECK_TRUE(false_irls == 0, "clean white Gaussian null: 0 false IRLS triggers");
    CHECK_TRUE(false_spikes == 0, "clean white Gaussian sharp null: 0 false spike flags");
  }

  // (c) 50-sigma 1-px spike, 2-px narrow glitch, Keep1px gate, and 40-sigma 6-px burst redescending tail
  {
    SplitMixRng rng(3004ULL);
    std::vector<double> y_clean(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_clean[i] = 2.0 * X_sharp[3ULL * n + i] + 1.4 * X_sharp[14ULL * n + i] +
                   0.9 * X_sharp[25ULL * n + i] + 0.012 * rng.normal();
    }

    // 1-px 50-sigma cosmic ray
    std::vector<double> y_1px = y_clean;
    y_1px[100] += 50.0 * 0.012;
    const auto sp1 = mask_pilot_residual_spikes_from_dict(
        X_sharp.data(), y_1px.data(), n, p, comp_sharp.data());
    CHECK_TRUE(sp1.checked && sp1.n_flagged == 1ULL && sp1.spike_mask[100] == 1U,
               "1-px 50-sigma pilot-residual spike detected cleanly without touching sharp peaks");

    IrlsConfig cfg_1px;
    cfg_1px.enable_irls = true;
    cfg_1px.k_target = 3ULL;
    const auto ir_1px = estimate_irls_weights(
        X_sharp.data(), y_1px.data(), n, p, comp_sharp.data(), cfg_1px);
    CHECK_TRUE(ir_1px.activated && ir_1px.min_weight <= 0.02 && ir_1px.weights[100] <= 0.02,
               "1-px 50-sigma spike redescends to min_weight <= 0.02");

    cfg_1px.keep_1px_mask = true;
    const auto ir_k1 = estimate_irls_weights(
        X_sharp.data(), y_1px.data(), n, p, comp_sharp.data(), cfg_1px);
    CHECK_TRUE(!ir_k1.activated && ir_k1.skipped_keep_1px && ir_k1.n_1px_spikes >= 1ULL,
               "Keep1px defers full IRLS when isolated 1-px spike masking cleans residual");

    // 2-px narrow glitch
    std::vector<double> y_2px = y_clean;
    y_2px[180] += 40.0 * 0.012;
    y_2px[181] += 40.0 * 0.012;
    const auto sp2 = mask_pilot_residual_spikes_from_dict(
        X_sharp.data(), y_2px.data(), n, p, comp_sharp.data());
    CHECK_TRUE(sp2.checked && sp2.spike_mask[180] == 1U && sp2.spike_mask[181] == 1U &&
                   sp2.n_flagged == 2ULL,
               "2-px narrow glitch detected cleanly");

    // 6-px 40-sigma contiguous burst -> MUST activate even with keep_1px_mask=true and redescend <= 0.02!
    std::vector<double> y_6px = y_clean;
    for (uint64_t i = 130ULL; i < 136ULL; ++i) y_6px[i] += 40.0 * 0.012;
    IrlsConfig cfg_6px;
    cfg_6px.enable_irls = true;
    cfg_6px.keep_1px_mask = true;
    cfg_6px.k_target = 3ULL;
    const auto ir_6px = estimate_irls_weights(
        X_sharp.data(), y_6px.data(), n, p, comp_sharp.data(), cfg_6px);
    CHECK_TRUE(ir_6px.activated && ir_6px.min_weight <= 0.02,
               "6-px 40-sigma burst activates redescending IRLS with min_weight <= 0.02");
    for (uint64_t i = 130ULL; i < 136ULL; ++i) {
      CHECK_TRUE(ir_6px.weights[i] <= 0.02, "entire 6-px burst interior strongly downweighted <= 0.02");
    }

    // E2E Stage-1 + Stage-2 L0C1 rc == 1 with diagonal IRLS scaling (X >= 0, Root OBBT active!)
    std::vector<double> X_scaled, y_scaled;
    apply_diagonal_irls_scaling(X_sharp.data(), y_6px.data(), n, p, nullptr,
                                ir_6px.weights, X_scaled, y_scaled);
    for (double v : X_scaled) CHECK_TRUE(v >= 0.0 && std::isfinite(v), "diagonal IRLS preserves X >= 0");
    const auto l0 = solve_and_verify_l0c1(n, p, X_scaled.data(), y_scaled.data(),
                                          comp_sharp.data(), 3ULL, 4ULL, 1e-4);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok, "IRLS Stage-1 + Stage-2 L0C1 rc == 1");
    const std::vector<uint32_t> exp_supp = {3U, 14U, 25U};
    CHECK_TRUE(l0.top1_supp == exp_supp, "IRLS recovers exact true 3-species support under 6-px 40-sigma burst");
  }

  // (d) Masked out-of-range bins (sigma = +inf / >= 1e9) cleanly ignored
  {
    SplitMixRng rng(4005ULL);
    std::vector<double> y_m(static_cast<size_t>(n), 0.0);
    std::vector<double> sig_m(static_cast<size_t>(n), 0.012);
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_m[i] = 1.9 * X_sharp[3ULL * n + i] + 1.2 * X_sharp[14ULL * n + i] + 0.012 * rng.normal();
    }
    // Inject extreme garbage values on out-of-range masked channels
    sig_m[0] = std::numeric_limits<double>::infinity();
    sig_m[1] = std::numeric_limits<double>::quiet_NaN();
    sig_m[254] = 1e12;
    sig_m[255] = std::numeric_limits<double>::infinity();
    y_m[0] = 1e6;
    y_m[1] = std::numeric_limits<double>::quiet_NaN();
    y_m[254] = -1e6;
    y_m[255] = 1e9;

    IrlsConfig cfg;
    cfg.enable_irls = true;
    cfg.k_target = 3ULL;
    const auto ir_m = estimate_irls_weights(
        X_sharp.data(), y_m.data(), n, p, comp_sharp.data(), cfg, sig_m.data());
    CHECK_TRUE(!ir_m.activated && ir_m.n_masked == 4ULL && ir_m.n_downweighted == 0ULL &&
                   ir_m.min_weight == 1.0,
               "masked out-of-range bins ignored without triggering false IRLS");
    CHECK_TRUE(ir_m.weights[0] == 0.0 && ir_m.weights[1] == 0.0 &&
                   ir_m.weights[254] == 0.0 && ir_m.weights[255] == 0.0,
               "masked bins receive exact 0.0 weight");
    const auto sp_m = mask_pilot_residual_spikes_from_dict(
        X_sharp.data(), y_m.data(), n, p, comp_sharp.data(), sig_m.data());
    CHECK_TRUE(sp_m.checked && sp_m.n_masked_input == 4ULL && sp_m.n_flagged == 0ULL,
               "masked out-of-range bins ignored by pilot spike masker");
    std::vector<double> X_sc, y_sc;
    apply_diagonal_irls_scaling(X_sharp.data(), y_m.data(), n, p, sig_m.data(), ir_m.weights, X_sc, y_sc);
    CHECK_TRUE(y_sc[0] == 0.0 && y_sc[1] == 0.0 && y_sc[254] == 0.0 && y_sc[255] == 0.0,
               "masked bins zeroed in diagonal scaling");
    for (double v : y_sc) CHECK_TRUE(std::isfinite(v), "finite scaled y with masked NaN/Inf bins");
  }

  // (e) Exact O(n q^2) banded vs dense Cholesky parity for apply_ar_additive_irls + add_banded_filter_outlier_var
  {
    const int nb = 80, pb = 10, q = 6;
    SplitMixRng rng(5006ULL);
    std::vector<double> r_n(static_cast<size_t>(q + 1), 0.0);
    r_n[0] = 1.0;
    for (int k = 1; k <= q; ++k) r_n[static_cast<size_t>(k)] = 0.70 * std::pow(0.80, static_cast<double>(k));
    std::vector<double> sig_s(static_cast<size_t>(nb));
    for (int i = 0; i < nb; ++i) sig_s[static_cast<size_t>(i)] = 1.2 + 0.8 * static_cast<double>(i) / nb;
    std::vector<double> weights(static_cast<size_t>(nb), 1.0);
    for (int i = 20; i < 24; ++i) weights[static_cast<size_t>(i)] = 0.01;
    weights[55] = 0.04;
    std::vector<double> X(static_cast<size_t>(nb * pb)), y(static_cast<size_t>(nb));
    for (double &v : X) v = std::fabs(rng.normal());
    for (double &v : y) v = rng.normal();

    std::vector<double> X_fast, y_fast;
    apply_ar_additive_irls(X.data(), y.data(), static_cast<uint64_t>(nb), static_cast<uint64_t>(pb),
                           sig_s, r_n, weights, 4.0, q, X_fast, y_fast);

    const double med_s = detail::vec_median(sig_s);
    std::vector<double> s_rel(static_cast<size_t>(nb)), tau2(static_cast<size_t>(nb));
    for (int i = 0; i < nb; ++i) {
      s_rel[static_cast<size_t>(i)] = sig_s[static_cast<size_t>(i)] / med_s;
      tau2[static_cast<size_t>(i)] = 4.0 * s_rel[static_cast<size_t>(i)] * s_rel[static_cast<size_t>(i)] *
                                     (1.0 / weights[static_cast<size_t>(i)] - 1.0);
    }
    const auto ar = build_ar_whitener(nb, r_n.data(), s_rel.data(), q);
    std::vector<double> I_mat(static_cast<size_t>(nb * nb), 0.0), W_col(static_cast<size_t>(nb * nb), 0.0);
    for (int i = 0; i < nb; ++i) I_mat[static_cast<size_t>(i * nb + i)] = 1.0;
    apply_ar_whitener_colmajor(ar, I_mat.data(), nb, W_col.data());
    std::vector<double> W_row(static_cast<size_t>(nb * nb), 0.0);
    for (int c = 0; c < nb; ++c)
      for (int r = 0; r < nb; ++r)
        W_row[static_cast<size_t>(r * nb + c)] = W_col[static_cast<size_t>(c * nb + r)];
    std::vector<double> W_inv_col(static_cast<size_t>(nb * nb), 0.0);
    dense_lower_solve(nb, W_row, nb, I_mat.data(), W_inv_col.data());
    std::vector<double> Sig_tot(static_cast<size_t>(nb * nb), 0.0);
    for (int i = 0; i < nb; ++i) {
      for (int j = 0; j < nb; ++j) {
        double acc = (i == j) ? tau2[static_cast<size_t>(i)] : 0.0;
        for (int k = 0; k < nb; ++k) {
          acc += W_inv_col[static_cast<size_t>(k * nb + i)] * W_inv_col[static_cast<size_t>(k * nb + j)];
        }
        Sig_tot[static_cast<size_t>(i * nb + j)] = acc;
      }
    }
    std::vector<double> L_dense;
    CHECK_TRUE(dense_cholesky(nb, Sig_tot, L_dense), "dense Cholesky SPD");
    std::vector<double> X_ref(static_cast<size_t>(nb * pb)), y_ref(static_cast<size_t>(nb));
    dense_lower_solve(nb, L_dense, pb, X.data(), X_ref.data());
    dense_lower_solve(nb, L_dense, 1, y.data(), y_ref.data());
    detail::preserve_scale_colmajor(X.data(), X_ref.data(), y_ref.data(), nb, pb);
    for (size_t i = 0U; i < X_fast.size(); ++i) {
      CHECK_TRUE(std::fabs(X_fast[i] - X_ref[i]) < 1e-12, "banded vs dense AR additive-cov X parity < 1e-12");
    }
    for (size_t i = 0U; i < y_fast.size(); ++i) {
      CHECK_TRUE(std::fabs(y_fast[i] - y_ref[i]) < 1e-12, "banded vs dense AR additive-cov y parity < 1e-12");
    }

    // Exercise add_banded_filter_outlier_var
    BandedFilter F;
    F.n = 6;
    F.m = 1;
    F.data.assign(18U, 0.0);
    for (int i = 0; i < 6; ++i) {
      F.data[static_cast<size_t>(i * 3 + 0)] = 0.25;
      F.data[static_cast<size_t>(i * 3 + 1)] = 0.50;
      F.data[static_cast<size_t>(i * 3 + 2)] = 0.25;
    }
    std::vector<double> t2 = {0.0, 0.0, 16.0, 0.0, 0.0, 0.0};
    std::vector<double> v(6U, 1.0);
    add_banded_filter_outlier_var(F, t2, v);
    CHECK_TRUE(std::fabs(v[1] - 2.0) < 1e-14 && std::fabs(v[2] - 5.0) < 1e-14 &&
                   std::fabs(v[3] - 2.0) < 1e-14,
               "add_banded_filter_outlier_var exact propagated variance");
  }
  return true;
}

// ============================================================================
// Group 2: bwen_varpro_psf.h + bwen_varpro_fastgate.h
// ============================================================================

static bool test_varpro_psf_and_fastgate() {
  using namespace bwen_varpro_psf;
  using namespace bwen_varpro_fastgate;

  // Defensive edge cases
  {
    FastGateConfig gcfg;
    CHECK_TRUE(!evaluate_varpro_fast_gate(nullptr, 0ULL, nullptr, 0ULL, nullptr, nullptr, 0ULL, 0.0, gcfg).trigger_t3,
               "fastgate nullptr safe");
    std::vector<double> bad(32U, 1.0);
    bad[5] = std::numeric_limits<double>::quiet_NaN();
    CHECK_TRUE(!evaluate_varpro_fast_gate(bad.data(), 32ULL, bad.data(), 1ULL, bad.data(), nullptr, 0ULL, 32.0, gcfg).trigger_t3,
               "fastgate NaN safe");
  }

  const uint64_t n = 400ULL, n_comps = 16ULL, reps = 2ULL, p = n_comps * reps;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_peak_library(n, n_comps, reps, 2.2, 3.8, 6001ULL, X, comp);

  const uint32_t true_supp[3] = {4U, 14U, 26U};
  const double true_w[3] = {2.2, 1.5, 1.0};
  const std::vector<uint32_t> true_cids = {comp[4], comp[14], comp[26]};
  std::vector<double> y_clean(static_cast<size_t>(n), 0.0);
  for (uint64_t i = 0ULL; i < n; ++i) {
    y_clean[i] = true_w[0] * X[true_supp[0] * n + i] +
                 true_w[1] * X[true_supp[1] * n + i] +
                 true_w[2] * X[true_supp[2] * n + i];
  }
  const double y_norm = std::sqrt(dot_n(y_clean.data(), y_clean.data(), n));

  // (a) Clean white null -> 0/20 false triggers, < 2 ms gate latency
  {
    SplitMixRng rng(6002ULL);
    FastGateConfig gcfg;
    std::vector<double> W_act, u_act;
    const std::vector<uint32_t> sp_vec = {4U, 14U, 26U};
    int fp = 0;
    double sum_ms = 0.0;
    for (int tr = 0; tr < 20; ++tr) {
      const double sig = y_norm * std::pow(10.0, -20.0 / 20.0) / std::sqrt(static_cast<double>(n));
      std::vector<double> y(static_cast<size_t>(n));
      for (uint64_t i = 0ULL; i < n; ++i) y[i] = y_clean[i] + sig * rng.normal();
      compute_post_fit_from_supp(X.data(), n, y.data(), sp_vec, 1e-4, W_act, u_act);
      auto t0 = std::chrono::steady_clock::now();
      const auto gr = evaluate_varpro_fast_gate(y.data(), n, W_act.data(), 3ULL, u_act.data(),
                                                nullptr, 0ULL, static_cast<double>(n), gcfg);
      sum_ms += std::chrono::duration<double, std::milli>(
                    std::chrono::steady_clock::now() - t0).count();
      if (gr.trigger_t3) ++fp;
    }
    CHECK_TRUE(fp == 0, "FastGate clean white null: 0/20 false triggers");
#if !defined(__SANITIZE_ADDRESS__)
    CHECK_TRUE((sum_ms / 20.0) < 2.0, "FastGate mean latency < 2.0 ms");
#else
    (void)sum_ms;
#endif
  }

  // (b) Smooth fluorescence dome guard: dome_detected == true && allow_psf_in_t3 == false
  {
    SplitMixRng rng(6003ULL);
    std::vector<double> y_dome = y_clean;
    const double sig = y_norm * std::pow(10.0, -25.0 / 20.0) / std::sqrt(static_cast<double>(n));
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double t = (static_cast<double>(i) - 200.0) / 90.0;
      y_dome[i] += 0.35 * std::exp(-0.5 * t * t) + sig * rng.normal();
    }
    std::vector<double> W_act, u_act;
    compute_post_fit_from_supp(X.data(), n, y_dome.data(), {4U, 14U, 26U}, 1e-4, W_act, u_act);
    const auto gr = evaluate_varpro_fast_gate(y_dome.data(), n, W_act.data(), 3ULL, u_act.data(),
                                              nullptr, 0ULL, static_cast<double>(n), FastGateConfig{});
    CHECK_TRUE(gr.dome_detected && !gr.allow_psf_in_t3,
               "Unmodeled smooth dome triggers dome guard and sets allow_psf_in_t3 == false");
  }

  // (c) Synthetic +PSF, -PSF, +stretch, -stretch through FastGate + VarPro-PSF + L0C1 rc == 1 + Root OBBT
  VarProPsfConfig vcfg;
  vcfg.k_target = 3ULL;
  vcfg.delta_max = 1.5;
  vcfg.psf_max = 5.0;
  vcfg.stretch_max = 0.025;
  FastGateConfig gcfg;

  // +PSF (+2.4 bins)
  {
    SplitMixRng rng(6010ULL);
    std::vector<double> y_obs(static_cast<size_t>(n));
    convolve_psf_colmajor(y_clean.data(), n, 1ULL, 2.4, 0.0, y_obs.data());
    const double sig = y_norm * std::pow(10.0, -24.0 / 20.0) / std::sqrt(static_cast<double>(n));
    for (uint64_t i = 0ULL; i < n; ++i) y_obs[i] += sig * rng.normal();
    std::vector<double> X_al(X.size()), y_al(static_cast<size_t>(n));
    const auto fg = align_spectrum_varpro_psf_fastgated(
        X.data(), n, p, y_obs.data(), nullptr, nullptr, nullptr,
        X_al.data(), y_al.data(), vcfg, gcfg, comp.data());
    CHECK_TRUE(fg.gate.trigger_psf && fg.escalated_to_t3 && fg.vp.accepted,
               "+PSF escalates through FastGate and is accepted by VarPro-PSF");
    CHECK_TRUE(fg.vp.psf_hat > 1.8 && fg.vp.psf_hat < 3.0 && fg.vp.x_nonneg_preserved,
               "+PSF recovers sigma ~= +2.4 and preserves X >= 0");
    for (double v : X_al) CHECK_TRUE(v >= 0.0 && std::isfinite(v), "+PSF X_al >= 0");
    const auto l0 = solve_and_verify_l0c1(n, p, X_al.data(), y_al.data(), comp.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok && l0.obbt_used, "+PSF Stage-2 L0C1 rc == 1 with Root OBBT");
    std::vector<uint32_t> got_cids;
    for (uint32_t j : l0.top1_supp) got_cids.push_back(comp[j]);
    std::sort(got_cids.begin(), got_cids.end());
    CHECK_TRUE(got_cids == true_cids, "+PSF exact true compound recovery");
  }

  // -PSF (library is broader than observation by sigma = 2.2 bins -> s_hat < 0 blurs y, X untouched)
  {
    SplitMixRng rng(6011ULL);
    std::vector<double> X_broad(X.size());
    convolve_psf_colmajor(X.data(), n, p, 2.2, 0.0, X_broad.data());
    std::vector<double> y_obs = y_clean;
    const double sig = y_norm * std::pow(10.0, -24.0 / 20.0) / std::sqrt(static_cast<double>(n));
    for (uint64_t i = 0ULL; i < n; ++i) y_obs[i] += sig * rng.normal();
    std::vector<double> X_al(X.size()), y_al(static_cast<size_t>(n));
    const auto fg = align_spectrum_varpro_psf_fastgated(
        X_broad.data(), n, p, y_obs.data(), nullptr, nullptr, nullptr,
        X_al.data(), y_al.data(), vcfg, gcfg, comp.data());
    CHECK_TRUE(fg.escalated_to_t3 && fg.vp.accepted && fg.vp.psf_hat < -1.5 &&
                   !fg.vp.x_modified && fg.vp.x_nonneg_preserved,
               "-PSF recovers s_hat < 0 by forward-blurring y while leaving X untouched");
    const auto l0 = solve_and_verify_l0c1(n, p, X_al.data(), y_al.data(), comp.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok, "-PSF Stage-2 L0C1 rc == 1");
  }

  // +-stretch (+1.6% and -1.5%)
  const double stretches[2] = {0.016, -0.015};
  for (int si = 0; si < 2; ++si) {
    SplitMixRng rng(6020ULL + static_cast<uint64_t>(si));
    std::vector<double> y_obs(static_cast<size_t>(n));
    warp_affine_colmajor(y_clean.data(), n, 1ULL, 0.0, stretches[si],
                         InterpMode::CATMULL_ROM_CLAMP, y_obs.data());
    const double sig = y_norm * std::pow(10.0, -24.0 / 20.0) / std::sqrt(static_cast<double>(n));
    for (uint64_t i = 0ULL; i < n; ++i) y_obs[i] += sig * rng.normal();
    std::vector<double> X_al(X.size()), y_al(static_cast<size_t>(n));
    const auto fg = align_spectrum_varpro_psf_fastgated(
        X.data(), n, p, y_obs.data(), nullptr, nullptr, nullptr,
        X_al.data(), y_al.data(), vcfg, gcfg, comp.data());
    CHECK_TRUE(fg.gate.trigger_t3 && fg.escalated_to_t3 && fg.vp.accepted,
               "stretch escalates through FastGate and is accepted");
    CHECK_TRUE(std::fabs(fg.vp.stretch_hat - stretches[si]) < 0.003 &&
                   !fg.vp.x_modified && fg.vp.x_nonneg_preserved,
               "stretch recovers delta_1 to < 0.003 while leaving X >= 0 untouched");
    const auto l0 = solve_and_verify_l0c1(n, p, X_al.data(), y_al.data(), comp.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok, "stretch Stage-2 L0C1 rc == 1");
  }

  // Also exercise BandedWhitener API (identity banded whitener parity)
  {
    BandedWhitener U;
    U.n_in = n;
    U.n_out = n;
    U.row_lo.resize(static_cast<size_t>(n));
    U.row_len.assign(static_cast<size_t>(n), 1U);
    U.row_off.resize(static_cast<size_t>(n));
    U.vals.assign(static_cast<size_t>(n), 1.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      U.row_lo[static_cast<size_t>(i)] = static_cast<uint32_t>(i);
      U.row_off[static_cast<size_t>(i)] = i;
    }
    std::vector<double> X_al(X.size()), y_al(static_cast<size_t>(n));
    std::vector<double> y_sh(static_cast<size_t>(n));
    warp_affine_colmajor(y_clean.data(), n, 1ULL, 0.85, 0.0, InterpMode::CATMULL_ROM_CLAMP, y_sh.data());
    VarProPsfConfig wcfg;
    wcfg.enable_shift = true;
    wcfg.enable_psf = false;
    wcfg.enable_stretch = false;
    wcfg.k_target = 3ULL;
    const auto wr = align_spectrum_varpro_psf_whitened(
        X.data(), n, p, y_sh.data(), X.data(), y_sh.data(), U,
        X_al.data(), y_al.data(), wcfg, comp.data());
    CHECK_TRUE(wr.accepted && std::fabs(wr.delta_hat - 0.85) < 0.08,
               "align_spectrum_varpro_psf_whitened recovers shift");
  }

  return true;
}

// ============================================================================
// Group 3: bwen_instrument_psf.h (Stationary, Banded, & Multi-Width SOS1)
// ============================================================================

static bool test_instrument_psf_and_multiwidth_sos1() {
  using namespace bwen_instrument_psf;

  SplitMixRng rng(7001ULL);
  const uint64_t n = 240ULL, n_comps = 14ULL, reps = 2ULL, p = n_comps * reps;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_peak_library(n, n_comps, reps, 1.4, 2.2, 7002ULL, X, comp);

  // (a) Stationary vs to_banded parity (< 1e-13), impulse orientation, nonnegativity, defensive checks
  std::vector<StationaryPsf> kernels = {
      make_gaussian_psf(2.4),
      make_voigt_psf(2.4, 0.45),
      make_asymmetric_coma_psf(0.9, 3.0, 0.40, +1, true),
      make_asymmetric_coma_psf(0.9, 3.0, 0.40, -1, false),
  };
  const double disc_taps[7] = {0.03, 0.09, 0.32, 0.28, 0.16, 0.08, 0.04};
  kernels.push_back(make_discrete_psf(disc_taps, 7ULL, 2, true));

  CHECK_TRUE(std::fabs(kernels[2].centroid()) < 1e-4 && kernels[2].skewness() > 0.5,
             "zero-centroid right coma preserves skewness");
  CHECK_TRUE(kernels[3].skewness() < -0.5, "left coma negative skewness");
  const double bad_neg[3] = {0.2, -0.1, 0.9};
  CHECK_TRUE(!make_discrete_psf(bad_neg, 3ULL, 1, true).is_valid(), "negative discrete tap rejected");

  std::vector<double> X_st(X.size()), X_bd(X.size()), X_inp(X.size());
  std::vector<double> imp(static_cast<size_t>(n), 0.0), imp_out(static_cast<size_t>(n), 0.0);
  imp[120] = 1.0;
  for (const auto &psf : kernels) {
    CHECK_TRUE(psf.is_valid(), "stationary PSF valid");
    const auto H = psf.to_banded(n);
    CHECK_TRUE(H.is_valid(), "banded PSF valid");
    CHECK_TRUE(apply_stationary_colmajor(psf, X.data(), n, p, X_st.data()), "stat apply");
    CHECK_TRUE(apply_banded_colmajor(H, X.data(), n, p, X_bd.data()), "banded apply");
    X_inp = X;
    CHECK_TRUE(apply_stationary_colmajor(psf, X_inp.data(), n, p, X_inp.data()), "stat in-place");
    for (size_t k = 0U; k < X.size(); ++k) {
      CHECK_TRUE(X_st[k] >= 0.0 && X_bd[k] >= 0.0, "H_inst * X >= 0");
      CHECK_TRUE(std::fabs(X_st[k] - X_bd[k]) < 1e-13, "stationary == banded parity < 1e-13");
      CHECK_TRUE(X_inp[k] == X_st[k], "in-place bit-exact");
    }
    CHECK_TRUE(apply_stationary_colmajor(psf, imp.data(), n, 1ULL, imp_out.data()), "impulse");
    for (int t = -psf.radius; t <= psf.radius; ++t) {
      CHECK_TRUE(std::fabs(imp_out[static_cast<size_t>(120 + t)] -
                           psf.kernel[static_cast<size_t>(t + psf.radius)]) < 1e-15,
                 "exact physical impulse orientation");
    }
  }

  // (b) Wavelength-varying banded operators (Linear Gaussian, Voigt, Coma) + L0C1 rc == 1 + Root OBBT
  {
    const auto H_lin = make_wavelength_varying_linear_gaussian_psf(n, 1.3, 3.2);
    CHECK_TRUE(H_lin.is_valid() && !H_lin.is_identity(), "varying linear Gaussian valid");
    std::vector<double> X_inst(X.size()), y_clean(static_cast<size_t>(n), 0.0), y_obs(static_cast<size_t>(n));
    CHECK_TRUE(apply_banded_colmajor(H_lin, X.data(), n, p, X_inst.data()), "varying apply");
    for (double v : X_inst) CHECK_TRUE(v >= 0.0 && std::isfinite(v), "varying H_inst * X >= 0");
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_clean[i] = 2.0 * X[4ULL * n + i] + 1.4 * X[12ULL * n + i] + 0.9 * X[22ULL * n + i];
    }
    CHECK_TRUE(apply_banded_colmajor(H_lin, y_clean.data(), n, 1ULL, y_obs.data()), "varying y");
    for (uint64_t i = 0ULL; i < n; ++i) y_obs[i] += 0.015 * rng.normal();
    const auto l0 = solve_and_verify_l0c1(n, p, X_inst.data(), y_obs.data(), comp.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok && l0.obbt_used, "varying banded PSF L0C1 rc == 1 with Root OBBT");

    std::vector<double> sl(static_cast<size_t>(n), 1.0), sr(static_cast<size_t>(n), 2.5),
        eta(static_cast<size_t>(n), 0.35), ct(static_cast<size_t>(n), 0.30);
    const auto Hv = make_wavelength_varying_voigt_psf(n, sr.data(), eta.data());
    const auto Hc = make_wavelength_varying_coma_psf(n, sl.data(), sr.data(), ct.data(), +1, true);
    CHECK_TRUE(Hv.is_valid() && Hc.is_valid(), "varying Voigt and Coma valid");
    const auto op_c = InstrumentPsfOperator::from_banded(Hc);
    CHECK_TRUE(op_c.is_valid() && op_c.apply_colmajor(X.data(), n, p, X_bd.data()), "op wrapper apply");
    for (double v : X_bd) CHECK_TRUE(v >= 0.0, "varying Coma H_inst * X >= 0");
  }

  // (c) build_multi_width_sos1_library: heterogeneous per-species broadening + L0C1 rc == 1 + prescreen
  {
    // Mixture where species 0 has sigma=0, species 1 has sigma=1.8, species 2 has sigma=3.6
    std::vector<double> c1_b(static_cast<size_t>(n)), c2_b(static_cast<size_t>(n));
    CHECK_TRUE(apply_stationary_colmajor(make_gaussian_psf(1.8), X.data() + 12ULL * n, n, 1ULL, c1_b.data()), "blur1");
    CHECK_TRUE(apply_stationary_colmajor(make_gaussian_psf(3.6), X.data() + 22ULL * n, n, 1ULL, c2_b.data()), "blur2");
    std::vector<double> y_het(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_het[i] = 2.0 * X[4ULL * n + i] + 1.5 * c1_b[i] + 1.1 * c2_b[i] + 0.012 * rng.normal();
    }
    const auto mw = build_multi_width_sos1_library(X.data(), n, p, comp.data(), y_het.data());
    CHECK_TRUE(mw.ok && !mw.was_prescreened && mw.p_aug == 3ULL * p && mw.n_widths == 3ULL,
               "multi-width SOS1 builds 3x dictionary");
    for (double v : mw.X_aug) CHECK_TRUE(v >= 0.0 && std::isfinite(v), "X_aug >= 0");
    // Verify identical comp_id across width copies
    for (uint64_t k = 0ULL; k < p; ++k) {
      CHECK_TRUE(mw.comp_id_aug[k] == mw.comp_id_aug[p + k] &&
                     mw.comp_id_aug[k] == mw.comp_id_aug[2ULL * p + k],
                 "all 3 width copies share identical comp_id");
    }
    const auto l0 = solve_and_verify_l0c1(n, mw.p_aug, mw.X_aug.data(), y_het.data(),
                                          mw.comp_id_aug.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok && l0.obbt_used,
               "multi-width SOS1 Stage-1 + Stage-2 L0C1 rc == 1 with Root OBBT");
    std::vector<uint32_t> got_orig_cids;
    for (uint32_t j : l0.top1_supp) got_orig_cids.push_back(mw.orig_comp_id[j]);
    std::sort(got_orig_cids.begin(), got_orig_cids.end());
    const std::vector<uint32_t> exp_cids = {comp[4], comp[12], comp[22]};
    CHECK_TRUE(got_orig_cids == exp_cids, "multi-width SOS1 recovers exact 3 heterogeneous species");

    // Pre-screen branch when 3*p > max_aug_cols: preserves all unique compounds inside cap!
    MultiWidthSos1Config scfg;
    scfg.max_aug_cols = 60ULL;
    scfg.screen_base_cap = 20ULL;
    const auto mw_scr = build_multi_width_sos1_library(X.data(), n, p, comp.data(), y_het.data(), scfg);
    CHECK_TRUE(mw_scr.ok && mw_scr.was_prescreened && mw_scr.p_aug == 60ULL &&
                   mw_scr.n_unique_comps == n_comps,
               "leak-free compound-preserving pre-screen caps p_aug <= max_aug_cols with 100% compound coverage");
  }
  return true;
}

// ============================================================================
// Group 4: bwen_ftir_harmonize.h (DCT-II Roundtrip, sup|H|<=1, Triangular
//          Positivity + Root OBBT, high_od_warning, +CovProp, L0C1 rc == 1)
// ============================================================================

static bool test_ftir_harmonize() {
  using namespace bwen_ftir_harmonize;

  // (a) DCT-II roundtrip (< 1e-12), packed-pair parity, and low-rank C_sub vs FFT parity
  {
    SplitMixRng rng(8001ULL);
    const uint64_t sizes[4] = {64ULL, 127ULL, 256ULL, 400ULL};
    for (uint64_t n : sizes) {
      Dct2Plan dct;
      dct.init(static_cast<size_t>(n));
      std::vector<double> x1(static_cast<size_t>(n)), x2(static_cast<size_t>(n));
      for (uint64_t i = 0ULL; i < n; ++i) {
        x1[i] = rng.normal();
        x2[i] = rng.normal();
      }
      std::vector<double> c1(static_cast<size_t>(n)), r1(static_cast<size_t>(n));
      std::vector<ComplexD> ba, bb, ws, tmp;
      dct.dct2_one(x1.data(), c1.data(), ba, bb, ws);
      dct.idct2_one(c1.data(), r1.data(), ba, bb, ws, tmp);
      for (uint64_t i = 0ULL; i < n; ++i) {
        CHECK_TRUE(std::fabs(x1[i] - r1[i]) < 1e-12, "DCT-II roundtrip < 1e-12");
      }
      auto hp = design_downward_pair(n, 0.14, 2.0, ApodKind::BOXCAR, 4.0,
                                     ApodKind::HAPP_GENZEL, ApodKind::TRIANGULAR);
      std::vector<double> Xm(static_cast<size_t>(n * 6ULL));
      for (double &v : Xm) v = rng.normal();
      std::vector<double> Y_fast(Xm.size()), Y_fft(Xm.size());
      apply_harmonize_pair(hp, Xm.data(), 6ULL, nullptr, Y_fast.data(), nullptr, false);
      apply_harmonize_pair(hp, Xm.data(), 6ULL, nullptr, Y_fft.data(), nullptr, true);
      for (size_t i = 0U; i < Xm.size(); ++i) {
        CHECK_TRUE(std::fabs(Y_fast[i] - Y_fft[i]) < 1e-12, "low-rank vs FFT parity < 1e-12");
      }
    }
  }

  // (b) sup|H| <= 1.0 across all apodizations & associative ILS match (< 1e-12) + single transfer
  {
    const uint64_t n = 256ULL;
    const double dnu = 0.14;
    std::vector<double> s_ideal(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double x = static_cast<double>(i);
      s_ideal[i] = 1.2 * std::exp(-0.5 * std::pow((x - 70.0) / 3.5, 2.0)) +
                   0.9 * std::exp(-0.5 * std::pow((x - 165.0) / 4.2, 2.0));
    }
    const ApodKind srcs[4] = {ApodKind::BOXCAR, ApodKind::HAPP_GENZEL,
                              ApodKind::NB_MEDIUM, ApodKind::TRIANGULAR};
    const ApodKind tgts[3] = {ApodKind::TRIANGULAR, ApodKind::NB_STRONG, ApodKind::GAUSSIAN};
    for (ApodKind al : srcs) {
      for (ApodKind ao : srcs) {
        std::vector<double> sl(static_cast<size_t>(n)), so(static_cast<size_t>(n));
        apply_ftir_ils_colmajor(s_ideal.data(), n, 1ULL, dnu, 2.0, al, sl.data());
        apply_ftir_ils_colmajor(s_ideal.data(), n, 1ULL, dnu, 4.0, ao, so.data());
        for (ApodKind tgt : tgts) {
          const auto plan = design_downward_pair(n, dnu, 2.0, al, 4.0, ao, tgt);
          CHECK_TRUE(plan.max_H_lib <= 1.0 + 1e-15 && plan.max_H_obs <= 1.0 + 1e-15 &&
                         plan.min_H_lib >= 0.0 && plan.min_H_obs >= 0.0,
                     "strict downward contraction 0 <= H <= 1");
          std::vector<double> hl(static_cast<size_t>(n)), ho(static_cast<size_t>(n));
          apply_harmonize_pair(plan, sl.data(), 1ULL, so.data(), hl.data(), ho.data());
          double d2 = 0.0, r2 = 0.0;
          for (uint64_t i = 0ULL; i < n; ++i) {
            d2 += (hl[i] - ho[i]) * (hl[i] - ho[i]);
            r2 += hl[i] * hl[i];
            if (tgt == ApodKind::TRIANGULAR) CHECK_TRUE(hl[i] >= 0.0, "Triangular strict nonnegativity");
          }
          CHECK_TRUE(std::sqrt(d2 / std::max(r2, 1e-30)) < 1e-12,
                     "exact associative FTIR deapodization+reapodization match < 1e-12");
        }
      }
    }
    std::vector<double> H_single;
    double mh = 0.0;
    build_single_transfer(n, dnu, 2.0, ApodKind::BOXCAR, 4.0, ApodKind::NB_STRONG, H_single, &mh);
    CHECK_TRUE(mh <= 1.0 + 1e-15 && mh > 0.99, "single transfer sup|H| <= 1.0");
  }

  // (c) high_od_warning threshold at 1.5 OD + CovProp quadratic parity + Boxcar->Triangular Root OBBT & L0C1
  {
    const uint64_t n = 128ULL;
    auto plan = design_downward_pair(
        n, 0.14, 2.0, ApodKind::BOXCAR, 4.0, ApodKind::HAPP_GENZEL, ApodKind::NB_STRONG);
    std::vector<double> y_lo(static_cast<size_t>(n), 0.8), y_hi(static_cast<size_t>(n), 0.8);
    y_hi[60] = 1.65;
    std::vector<double> y_tmp(static_cast<size_t>(n));
    const auto st_lo = apply_harmonize_pair(plan, nullptr, 0ULL, y_lo.data(), nullptr, y_tmp.data());
    const auto st_hi = apply_harmonize_pair(plan, nullptr, 0ULL, y_hi.data(), nullptr, y_tmp.data());
    CHECK_TRUE(!st_lo.high_od_warning && st_lo.max_y_od < 1.5, "high_od_warning false below 1.5 OD");
    CHECK_TRUE(st_hi.high_od_warning && st_hi.max_y_od >= 1.5, "high_od_warning true at >= 1.5 OD");

    // +CovProp quadratic parity: R_harm == C^T diag(H_obs^2) C and U_harm whitens passband
    std::vector<double> R_w(static_cast<size_t>(n * n), 0.0), R_g(static_cast<size_t>(n * n), 0.0);
    std::vector<double> eye(static_cast<size_t>(n * n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) eye[static_cast<size_t>(i * n + i)] = 1.0;
    build_propagated_cov(plan, nullptr, R_w.data());
    build_propagated_cov(plan, eye.data(), R_g.data());
    double tr = 0.0, sh2 = 0.0;
    for (uint64_t i = 0ULL; i < n; ++i) {
      tr += R_w[static_cast<size_t>(i * n + i)];
      sh2 += plan.H_obs[static_cast<size_t>(i)] * plan.H_obs[static_cast<size_t>(i)];
    }
    for (size_t i = 0U; i < R_w.size(); ++i) {
      CHECK_TRUE(std::fabs(R_w[i] - R_g[i]) < 1e-12, "build_propagated_cov white vs general parity");
    }
    CHECK_TRUE(std::fabs(tr - sh2) < 1e-11, "trace(R_harm) == sum(H_obs^2)");

    // Verify spectral CovProp whitener quadratic identity: ||U_harm (H_obs z)||^2 == sum_{pass} z_k^2 * H_k^2 / max(H_k^2, tau)
    SplitMixRng rng(8002ULL);
    std::vector<double> z(static_cast<size_t>(n)), hz(static_cast<size_t>(n)), uz(static_cast<size_t>(n));
    for (double &v : z) v = rng.normal();
    apply_harmonize_pair(plan, nullptr, 0ULL, z.data(), nullptr, hz.data());
    const double tau = 0.04;
    apply_spectral_covprop_whitener_colmajor(plan, tau, hz.data(), 1ULL, uz.data());
    std::vector<double> cz(static_cast<size_t>(n));
    std::vector<ComplexD> ba, bb, ws;
    plan.dct.dct2_one(z.data(), cz.data(), ba, bb, ws);
    double ref_q = 0.0, got_q = 0.0;
    for (uint64_t k = 0ULL; k < n; ++k) {
      got_q += uz[k] * uz[k];
      if (plan.A_common[k] > 0.0) {
        const double h2 = plan.H_obs[k] * plan.H_obs[k];
        ref_q += cz[k] * cz[k] * h2 / std::max(h2, tau);
      }
    }
    CHECK_TRUE(std::fabs(got_q - ref_q) / std::max(ref_q, 1e-30) < 1e-12,
               "spectral +CovProp quadratic parity < 1e-12");

    // Boxcar ringing library -> Triangular restores X >= 0 + Root OBBT + Stage-2 L0C1 rc == 1
    const uint64_t ns = 240ULL, ps = 24ULL;
    std::vector<double> X_id;
    std::vector<uint32_t> comp_s;
    build_peak_library(ns, ps, 1ULL, 1.5, 2.2, 8003ULL, X_id, comp_s);
    std::vector<double> X_box(X_id.size()), y_id(static_cast<size_t>(ns), 0.0), y_hg(static_cast<size_t>(ns));
    apply_ftir_ils_colmajor(X_id.data(), ns, ps, 0.14, 2.0, ApodKind::BOXCAR, X_box.data());
    for (uint64_t i = 0ULL; i < ns; ++i) {
      y_id[i] = 2.0 * X_id[2ULL * ns + i] + 1.4 * X_id[11ULL * ns + i] + 0.9 * X_id[19ULL * ns + i];
    }
    apply_ftir_ils_colmajor(y_id.data(), ns, 1ULL, 0.14, 4.0, ApodKind::HAPP_GENZEL, y_hg.data());
    for (uint64_t i = 0ULL; i < ns; ++i) y_hg[i] += 0.02 * rng.normal();
    CHECK_TRUE(*std::min_element(X_box.begin(), X_box.end()) < 0.0, "Boxcar library exhibits negative ringing");

    auto hp_tri = design_downward_pair(
        ns, 0.14, 2.0, ApodKind::BOXCAR, 4.0, ApodKind::HAPP_GENZEL, ApodKind::TRIANGULAR);
    std::vector<double> X_h(X_id.size()), y_h(static_cast<size_t>(ns));
    apply_harmonize_pair(hp_tri, X_box.data(), ps, y_hg.data(), X_h.data(), y_h.data());
    CHECK_TRUE(*std::min_element(X_h.begin(), X_h.end()) >= 0.0,
               "Triangular harmonization restores strict X >= 0 from Boxcar ringing");
    const auto l0 = solve_and_verify_l0c1(ns, ps, X_h.data(), y_h.data(), comp_s.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok && l0.obbt_used,
               "Triangular FTIR harmonization activates Root OBBT and certifies L0C1 rc == 1");
  }
  return true;
}

// ============================================================================
// Group 5: bwen_varpro_emsc.h (Stray-Light Roundtrip, 1.2 OD Guard,
//          High-OD Recovery, EMSC Bounds, X Immutability, L0C1 rc == 1)
// ============================================================================

static bool test_varpro_emsc() {
  using namespace bwen_varpro_emsc;

  // Verify strict opt-in defaults + default 1.2 OD physical stray-light guard
  VarProEmscConfig def_cfg;
  CHECK_TRUE(!def_cfg.enable_stray_light && !def_cfg.enable_emsc &&
                 std::fabs(def_cfg.min_od_for_stray_light - 1.2) < 1e-12,
             "VarPro-EMSC strictly opt-in by default with min_od_for_stray_light == 1.2");

  // (a) Exact forward/inverse stray-light roundtrip + clamping count + Jacobian 2.5x cap
  {
    const double alpha = 0.025;
    std::vector<double> a_true = {0.0, 0.3, 1.0, 2.0, 3.0};
    std::vector<double> a_obs(5U), a_rec(5U), sig_in(5U, 0.01), sig_rec(5U);
    for (size_t i = 0U; i < 5U; ++i) a_obs[i] = forward_stray_light(a_true[i], alpha);
    const uint64_t cl = invert_stray_light_vec(a_obs.data(), sig_in.data(), 5ULL, alpha,
                                               1e-4, 0.4, a_rec.data(), sig_rec.data());
    CHECK_TRUE(cl == 0ULL, "no clamping on exact forward-generated absorbances");
    for (size_t i = 0U; i < 5U; ++i) {
      CHECK_TRUE(std::fabs(a_rec[i] - a_true[i]) < 1e-11, "stray-light forward/inverse roundtrip");
      CHECK_TRUE(sig_rec[i] >= sig_in[i] - 1e-15 && sig_rec[i] <= 2.5 * sig_in[i] + 1e-12,
                 "Jacobian WLS strictly 2.5x-capped");
    }
    // Over-saturated pixel beyond -log10(alpha) triggers safe clamp
    const double a_sat[1] = {3.5};
    double y_cl[1] = {0.0};
    const uint64_t cl2 = invert_stray_light_vec(a_sat, nullptr, 1ULL, alpha, 1e-4, 0.4, y_cl, nullptr);
    CHECK_TRUE(cl2 == 1ULL && std::fabs(y_cl[0] - 4.0) < 1e-12, "clamped channel maps safely to A_cap = 4.0 OD");
  }

  const uint64_t n = 240ULL, n_comps = 14ULL, reps = 2ULL, p = n_comps * reps;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_peak_library(n, n_comps, reps, 3.0, 6.0, 9001ULL, X, comp);
  // Scale columns to peak ~= 1.0 OD so realistic absorbance mixtures reach 0.8 or 2.8 OD
  for (uint64_t j = 0ULL; j < p; ++j) {
    double mx = 0.0;
    for (uint64_t i = 0ULL; i < n; ++i) mx = std::max(mx, X[j * n + i]);
    if (mx > 1e-15) {
      for (uint64_t i = 0ULL; i < n; ++i) X[j * n + i] /= mx;
    }
  }
  const std::vector<double> X_snap = X;

  // (b) max(y) < 1.2 OD physical skip guard
  {
    SplitMixRng rng(9002ULL);
    std::vector<double> y_lo(static_cast<size_t>(n), 0.0), y_out(static_cast<size_t>(n)), sig_out(static_cast<size_t>(n));
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_lo[i] = 0.65 * X[2ULL * n + i] + 0.45 * X[12ULL * n + i] + 0.005 * rng.normal();
    }
    VarProEmscConfig cfg;
    cfg.enable_stray_light = true;
    cfg.k_target = 2ULL;
    const auto r_lo = apply_varpro_emsc(X.data(), n, p, y_lo.data(), nullptr, nullptr,
                                        y_out.data(), sig_out.data(), cfg, comp.data());
    CHECK_TRUE(r_lo.stray_skipped_low_od && !r_lo.stray_accepted && !r_lo.accepted &&
                   r_lo.max_y_od < 1.2,
               "stray-light physical guard skips when max(y) < 1.2 OD");
    CHECK_TRUE(std::memcmp(y_out.data(), y_lo.data(), static_cast<size_t>(n * sizeof(double))) == 0,
               "skipped stray-light preserves bit-identical y");
  }

  // (c) High-OD (max(y) >= 2.5 OD) stray-light recovery + X immutability + L0C1 rc == 1
  {
    SplitMixRng rng(9003ULL);
    const double alpha_true = 0.025;
    std::vector<double> y_true(static_cast<size_t>(n), 0.0), y_obs(static_cast<size_t>(n));
    for (uint64_t i = 0ULL; i < n; ++i) {
      y_true[i] = 2.6 * X[2ULL * n + i] + 1.8 * X[12ULL * n + i] + 1.1 * X[22ULL * n + i];
      y_obs[i] = forward_stray_light(y_true[i], alpha_true) + 0.006 * rng.normal();
    }
    std::vector<double> y_corr(static_cast<size_t>(n)), sig_corr(static_cast<size_t>(n));
    VarProEmscConfig cfg;
    cfg.enable_stray_light = true;
    cfg.k_target = 3ULL;
    const auto r_hi = apply_varpro_emsc(X.data(), n, p, y_obs.data(), nullptr, nullptr,
                                        y_corr.data(), sig_corr.data(), cfg, comp.data());
    CHECK_TRUE(std::memcmp(X.data(), X_snap.data(), X.size() * sizeof(double)) == 0,
               "const double *X immutable");
    CHECK_TRUE(!r_hi.stray_skipped_low_od && r_hi.stray_accepted && r_hi.accepted &&
                   std::fabs(r_hi.alpha_hat - alpha_true) < 0.004,
               "high-OD stray-light accurately recovers alpha_hat ~= 0.025");

    std::vector<double> X_wls(X.size()), y_wls(static_cast<size_t>(n));
    apply_positive_diag_wls(X.data(), y_corr.data(), sig_corr.data(), n, p, 0.4, 2.5,
                            X_wls.data(), y_wls.data());
    for (double v : X_wls) CHECK_TRUE(v >= 0.0 && std::isfinite(v), "positive diag WLS preserves X >= 0");
    const auto l0 = solve_and_verify_l0c1(n, p, X_wls.data(), y_wls.data(), comp.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok && l0.obbt_used,
               "stray-light corrected problem certifies Stage-2 L0C1 rc == 1 with Root OBBT");
  }

  // (d) Multiplicative EMSC [0.5, 2.0] recovery + clean null rejection + L0C1 rc == 1
  {
    SplitMixRng rng(9004ULL);
    std::vector<double> p1, p2;
    detail::build_legendre_p1_p2(nullptr, n, p1, p2);
    const double g1_true = 0.35, g2_true = -0.20;
    std::vector<double> y_emsc(static_cast<size_t>(n), 0.0), y_clean(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double base = 1.6 * X[2ULL * n + i] + 1.2 * X[12ULL * n + i] + 0.9 * X[22ULL * n + i];
      const double m_i = 1.0 + g1_true * p1[i] + g2_true * p2[i];
      y_emsc[i] = m_i * base + 0.008 * rng.normal();
      y_clean[i] = base + 0.008 * rng.normal();
    }
    VarProEmscConfig cfg;
    cfg.enable_emsc = true;
    cfg.k_target = 3ULL;
    std::vector<double> y_out(static_cast<size_t>(n)), sig_out(static_cast<size_t>(n));
    const auto r_em = apply_varpro_emsc(X.data(), n, p, y_emsc.data(), nullptr, nullptr,
                                        y_out.data(), sig_out.data(), cfg, comp.data());
    CHECK_TRUE(r_em.emsc_accepted && r_em.accepted &&
                   r_em.emsc_m_min >= cfg.m_min - 1e-12 && r_em.emsc_m_max <= cfg.m_max + 1e-12 &&
                   std::fabs(r_em.gamma1_hat - g1_true) < 0.06 &&
                   std::fabs(r_em.gamma2_hat - g2_true) < 0.06,
               "EMSC recovers multiplicative envelope within [0.5, 2.0]");
    CHECK_TRUE(std::memcmp(X.data(), X_snap.data(), X.size() * sizeof(double)) == 0,
               "EMSC preserves X immutability");
    const auto l0 = solve_and_verify_l0c1(n, p, X.data(), y_out.data(), comp.data(), 3ULL, 4ULL);
    CHECK_TRUE(l0.s1_ok && l0.s2_ok, "EMSC-folded spectrum certifies Stage-2 L0C1 rc == 1");

    // Clean white null must NOT trigger EMSC
    const auto r_null = apply_varpro_emsc(X.data(), n, p, y_clean.data(), nullptr, nullptr,
                                          y_out.data(), sig_out.data(), cfg, comp.data());
    CHECK_TRUE(!r_null.emsc_accepted && !r_null.accepted, "EMSC rejects clean white null");
  }
  return true;
}

// ============================================================================
// Group 6: bwen_rashomon_rerank.h (GhostPeak, DerivConsist, Clean Null,
//          Timing < 0.3 ms, Edge Cases, & E2E L0C1 Certified Pool)
// ============================================================================

static bool test_rashomon_rerank() {
  using namespace bwen_rerank;

  const uint64_t n = 240ULL, p = 20ULL;
  std::vector<double> X;
  std::vector<uint32_t> comp;
  build_peak_library(n, p, 1ULL, 3.0, 5.0, 10001ULL, X, comp);

  // (a) Edge cases: empty pool, M == 1, MODE_BASE_RSS
  {
    std::vector<double> y_z(static_cast<size_t>(n), 0.0);
    std::vector<PoolCandidate> empty_p;
    RerankConfig cfg;
    CHECK_TRUE(!rerank_rashomon_pool(X.data(), y_z.data(), n, p, empty_p, cfg).ok,
               "empty pool returns ok == false");
    std::vector<PoolCandidate> single_p = {{0.1, {2U}, {1.0}}};
    const auto r1 = rerank_rashomon_pool(X.data(), y_z.data(), n, p, single_p, cfg);
    CHECK_TRUE(r1.ok && r1.selected_idx == 0U && r1.n_in_gate == 1U, "M == 1 safe");
    cfg.mode = MODE_BASE_RSS;
    std::vector<PoolCandidate> two_p = {{0.1, {2U}, {1.0}}, {0.101, {3U}, {1.0}}};
    const auto rb = rerank_rashomon_pool(X.data(), y_z.data(), n, p, two_p, cfg);
    CHECK_TRUE(rb.ok && rb.selected_idx == 0U, "MODE_BASE_RSS preserves rank-0");
  }

  // (b) Clean white null: 0/20 swaps (both acf and kurt gates stay inactive)
  {
    SplitMixRng rng(10002ULL);
    int swaps = 0;
    RerankConfig cfg;
    cfg.mode = MODE_COMBO;
    cfg.eps_gate = 0.20;
    for (int tr = 0; tr < 20; ++tr) {
      std::vector<double> y(static_cast<size_t>(n), 0.0);
      for (uint64_t i = 0ULL; i < n; ++i) {
        y[i] = 1.8 * X[3ULL * n + i] + 1.2 * X[11ULL * n + i] + 0.02 * rng.normal();
      }
      const auto l0 = solve_and_verify_l0c1(n, p, X.data(), y.data(), comp.data(), 2ULL, 5ULL);
      CHECK_TRUE(l0.s1_ok && l0.s2_ok && !l0.pool.empty(), "certified white pool");
      const auto rr = rerank_rashomon_pool(X.data(), y.data(), n, p, l0.pool, cfg);
      if (rr.selected_idx != 0U) ++swaps;
    }
    CHECK_TRUE(swaps == 0, "clean white null: 0/20 Rashomon re-ranking swaps");
  }

  // (c) GhostPeak re-ranking under positive burst: penalizes ghost negative over-prediction
  {
    SplitMixRng rng(10003ULL);
    std::vector<double> y(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      y[i] = 1.5 * X[4ULL * n + i] + 0.015 * rng.normal();
    }
    // Positive localized burst at a different region; candidate 0 uses a spurious atom
    // that over-predicts clean bins (ghost negative residuals), candidate 1 is true support!
    for (uint64_t i = 180ULL; i < 185ULL; ++i) y[i] += 0.9;
    std::vector<PoolCandidate> pool(2U);
    // Candidate 0: true atom + wrong atom 15 with big positive weight -> ghost negative dips where X_15 peaks
    pool[0] = {1.00, {4U, 15U}, {1.5, 0.55}};
    // Candidate 1: true atom only -> slightly higher nominal p_hi within eps_gate, zero ghost dips!
    pool[1] = {1.03, {4U}, {1.5}};
    RerankConfig cfg;
    cfg.mode = MODE_GHOST_PEAK;
    cfg.eps_gate = 0.05;
    auto t0 = std::chrono::steady_clock::now();
    const auto rr = rerank_rashomon_pool(X.data(), y.data(), n, p, pool, cfg, X.data(), y.data(), n);
    const double ms = std::chrono::duration<double, std::milli>(
                          std::chrono::steady_clock::now() - t0).count();
    CHECK_TRUE(rr.ok && rr.kurt_gate_active && rr.selected_idx == 1U,
               "GhostPeak detects heavy-tail burst and promotes ghost-free candidate 1");
#if !defined(__SANITIZE_ADDRESS__)
    CHECK_TRUE(ms < 0.3, "GhostPeak re-ranker runs in < 0.3 ms");
#else
    (void)ms;
#endif
    // Also exercise non-Huber negative-tail mode
    cfg.ghost_asym_huber = false;
    const auto rr_neg = rerank_rashomon_pool(X.data(), y.data(), n, p, pool, cfg);
    CHECK_TRUE(rr_neg.ok && rr_neg.selected_idx == 1U, "GhostPeak neg-tail mode promotes candidate 1");
  }

  // (d) DerivConsist re-ranking under smooth unwhitened drift
  {
    std::vector<double> y(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double u = static_cast<double>(i) / static_cast<double>(n - 1ULL);
      // Smooth low-frequency drift + true narrow feature X[5]
      y[i] = 0.45 * std::sin(3.14159265 * u) + 1.5 * X[5ULL * n + i];
    }
    // Candidate 0 misses X[5] partially and introduces wrong sharp atom X[14] (high D1/D2 residual!)
    // Candidate 1 matches X[5] cleanly (only smooth drift remains -> tiny D1/D2 residual!)
    std::vector<PoolCandidate> pool(3U);
    pool[0] = {1.00, {5U, 14U}, {1.1, 0.7}};
    pool[1] = {1.02, {5U}, {1.5}};
    pool[2] = {1.30, {14U}, {0.9}};  // outside eps_gate
    RerankConfig cfg;
    cfg.mode = MODE_DERIV_CONSIST;
    cfg.eps_gate = 0.05;
    const auto rr = rerank_rashomon_pool(X.data(), y.data(), n, p, pool, cfg);
    CHECK_TRUE(rr.ok && rr.acf_gate_active && rr.selected_idx == 1U &&
                   rr.n_in_gate == 2U && rr.order[2] == 2U,
               "DerivConsist activates on smooth drift, promotes candidate 1, keeps out-of-gate last");

    // Combo mode with both GhostPeak and DerivConsist enabled
    cfg.mode = MODE_COMBO;
    const auto rc = rerank_rashomon_pool(X.data(), y.data(), n, p, pool, cfg);
    CHECK_TRUE(rc.ok && rc.selected_idx == 1U, "MODE_COMBO promotes candidate 1");
  }
  return true;
}

// ============================================================================
// Group 7: Adversarial Regression Tests for All 7 Spectral Headers
// ============================================================================

static bool test_adversarial_regression_fixes() {
  const double kNaN = std::numeric_limits<double>::quiet_NaN();
  const double kInf = std::numeric_limits<double>::infinity();

  // 7.1 bwen_irls.h: P0-1, P0-2, P1-8, P1-12c, P1-13, P2-4
  {
    using namespace bwen_irls;

    // P0-1: null build_ar_whitener leaves n == 0; short r_n clamps order cleanly
    {
      const auto ar_null = build_ar_whitener(16, nullptr, nullptr, 8);
      CHECK_TRUE(ar_null.n == 0 && ar_null.q == 0, "null build_ar_whitener leaves n == 0");
      double dummy[16] = {0.0};
      apply_ar_whitener_colmajor(ar_null, dummy, 1, dummy);
      const auto lh_null = build_ar_additive_lh(ar_null, std::vector<double>(16U, 0.0));
      CHECK_TRUE(lh_null.n == 0, "build_ar_additive_lh safe on empty ArWhitener");

      const double rn_short[3] = {1.0, 0.6, 0.36};
      std::vector<double> sig(16U, 1.0);
      const auto ar_cl = build_ar_whitener(16, rn_short, sig.data(), 8, 3);
      CHECK_TRUE(ar_cl.n == 16 && ar_cl.q == 2, "build_ar_whitener clamps order to r_n_len - 1");

      std::vector<double> X(32U, 1.0), y(16U, 1.0), w(16U, 1.0), Xo, yo;
      apply_ar_additive_irls(X.data(), y.data(), 16ULL, 2ULL, sig, {1.0, 0.5}, w, 4.0, 8, Xo, yo);
      CHECK_TRUE(Xo.size() == 32U && yo.size() == 16U, "apply_ar_additive_irls clamps short r_n");
      for (double v : Xo) CHECK_TRUE(std::isfinite(v), "short r_n Xo finite");
      for (double v : yo) CHECK_TRUE(std::isfinite(v), "short r_n yo finite");

      // Invalid dimensions / empty r_n / short vectors safely no-op
      apply_ar_additive_irls(X.data(), y.data(), 16ULL, 2ULL, sig, {}, w, 4.0, 4, Xo, yo);
      CHECK_TRUE(Xo.empty() && yo.empty(), "empty r_n returns empty");
      apply_ar_additive_irls(X.data(), y.data(), 16ULL, 2ULL, {1.0}, {1.0, 0.5}, w, 4.0, 4, Xo, yo);
      CHECK_TRUE(Xo.empty() && yo.empty(), "short sigma_smooth returns empty");
      apply_ar_additive_irls(nullptr, y.data(), 16ULL, 2ULL, sig, {1.0}, w, 4.0, 4, Xo, yo);
      CHECK_TRUE(Xo.empty() && yo.empty(), "null X_raw returns empty");

      BandedFilter badF;
      badF.n = 6;
      badF.m = 2;
      badF.data.assign(5U, 1.0);  // too short
      std::vector<double> t2(6U, 1.0), vv(6U, 2.0);
      add_banded_filter_outlier_var(badF, t2, vv);
      CHECK_TRUE(vv[0] == 2.0, "malformed BandedFilter safely no-ops");
      badF.m = -1;
      add_banded_filter_outlier_var(badF, t2, vv);
      CHECK_TRUE(vv[0] == 2.0, "negative BandedFilter::m safely no-ops");
    }

    // P0-2: NaN on masked channel in solve_small_weighted_sub (nonneg=true & false)
    {
      const uint64_t n = 12ULL;
      std::vector<double> Xs(static_cast<size_t>(2ULL * n), 0.5), ys(static_cast<size_t>(n), 1.0);
      std::vector<double> sw(static_cast<size_t>(n), 1.0);
      std::vector<uint8_t> valid(static_cast<size_t>(n), 1U);
      for (uint64_t i = 0ULL; i < n; ++i) {
        Xs[i] = (i < 6ULL) ? (1.0 + 0.1 * static_cast<double>(i)) : 0.0;
        Xs[n + i] = (i >= 6ULL) ? (1.0 + 0.1 * static_cast<double>(i - 6ULL)) : 0.0;
        ys[i] = 2.0 * Xs[i] + 0.5 * Xs[n + i];
      }
      valid[3] = 0U;
      sw[3] = 0.0;
      ys[3] = kNaN;
      Xs[3] = kNaN;
      Xs[n + 3] = kInf;
      std::vector<double> u_nn, r_nn, u_ls, r_ls;
      detail::solve_small_weighted_sub(Xs.data(), n, 2U, ys.data(), sw.data(), valid, 1e-6, true, u_nn, r_nn);
      detail::solve_small_weighted_sub(Xs.data(), n, 2U, ys.data(), sw.data(), valid, 1e-6, false, u_ls, r_ls);
      for (double v : u_nn) CHECK_TRUE(std::isfinite(v), "nonneg u finite with masked NaN");
      for (double v : r_nn) CHECK_TRUE(std::isfinite(v), "nonneg r finite with masked NaN");
      for (double v : u_ls) CHECK_TRUE(std::isfinite(v), "ls u finite with masked NaN");
      for (double v : r_ls) CHECK_TRUE(std::isfinite(v), "ls r finite with masked NaN");
      CHECK_TRUE(std::fabs(u_nn[0] - 2.0) < 1e-3 && std::fabs(u_nn[1] - 0.5) < 1e-3,
                 "nonneg recovers coefficients cleanly with masked NaN");
    }

    // P1-8: Masked-channel AR(4) marginalization preserves adjacent precision without singularity
    {
      const int nb = 32, pb = 3, q = 4;
      SplitMixRng rng(11001ULL);
      std::vector<double> r_n(static_cast<size_t>(q + 1), 0.0);
      r_n[0] = 1.0;
      for (int k = 1; k <= q; ++k) r_n[static_cast<size_t>(k)] = 0.72 * std::pow(0.75, static_cast<double>(k));
      std::vector<double> sig_s(static_cast<size_t>(nb), 1.0);
      std::vector<double> weights(static_cast<size_t>(nb), 1.0);
      std::vector<double> X(static_cast<size_t>(nb * pb)), y(static_cast<size_t>(nb));
      for (double &v : X) v = std::fabs(rng.normal()) + 0.1;
      for (double &v : y) v = rng.normal();

      // Mask channels 10, 11, 20 via >= 1e9, NaN, and weight == 0 with extreme garbage
      sig_s[10] = 1e12;
      sig_s[11] = kNaN;
      weights[20] = 0.0;
      y[10] = 1e9;
      y[11] = kNaN;
      y[20] = -1e8;
      X[10] = kNaN;
      X[nb + 11] = kInf;

      std::vector<double> Xo, yo;
      apply_ar_additive_irls(X.data(), y.data(), static_cast<uint64_t>(nb), static_cast<uint64_t>(pb),
                             sig_s, r_n, weights, 4.0, q, Xo, yo);
      CHECK_TRUE(Xo.size() == static_cast<size_t>(nb * pb) && yo.size() == static_cast<size_t>(nb),
                 "masked AR outputs sized properly");
      for (double v : Xo) CHECK_TRUE(std::isfinite(v), "masked AR Xo finite");
      for (double v : yo) CHECK_TRUE(std::isfinite(v), "masked AR yo finite");

      // Verify exact marginalization on observed subblock O:
      // Compare ||yo - Xo * beta||^2 / ||Xo[:,0]||^2 against (y_O - X_O * beta)^T Sigma_{OO}^{-1} (y_O - X_O * beta) / (X_O[:,0]^T Sigma_{OO}^{-1} X_O[:,0])
      std::vector<double> s_unif(static_cast<size_t>(nb), 1.0);
      const auto ar_full = build_ar_whitener(nb, r_n.data(), s_unif.data(), q, q + 1);
      std::vector<double> I_mat(static_cast<size_t>(nb * nb), 0.0), W_col(static_cast<size_t>(nb * nb), 0.0);
      for (int i = 0; i < nb; ++i) I_mat[static_cast<size_t>(i * nb + i)] = 1.0;
      apply_ar_whitener_colmajor(ar_full, I_mat.data(), nb, W_col.data());
      std::vector<double> W_row(static_cast<size_t>(nb * nb), 0.0);
      for (int c = 0; c < nb; ++c)
        for (int r = 0; r < nb; ++r)
          W_row[static_cast<size_t>(r * nb + c)] = W_col[static_cast<size_t>(c * nb + r)];
      std::vector<double> W_inv(static_cast<size_t>(nb * nb), 0.0);
      dense_lower_solve(nb, W_row, nb, I_mat.data(), W_inv.data());
      std::vector<int> obs;
      for (int i = 0; i < nb; ++i) {
        if (i != 10 && i != 11 && i != 20) obs.push_back(i);
      }
      const int no = static_cast<int>(obs.size());
      std::vector<double> Sig_oo(static_cast<size_t>(no * no), 0.0);
      for (int a = 0; a < no; ++a) {
        for (int b = 0; b < no; ++b) {
          double acc = 0.0;
          for (int k = 0; k < nb; ++k) {
            acc += W_inv[static_cast<size_t>(k * nb + obs[static_cast<size_t>(a)])] *
                   W_inv[static_cast<size_t>(k * nb + obs[static_cast<size_t>(b)])];
          }
          Sig_oo[static_cast<size_t>(a * no + b)] = acc;
        }
      }
      std::vector<double> L_oo;
      CHECK_TRUE(dense_cholesky(no, Sig_oo, L_oo), "observed subblock Sigma_OO SPD");
      std::vector<double> r_o(static_cast<size_t>(no)), x0_o(static_cast<size_t>(no));
      std::vector<double> wr_o(static_cast<size_t>(no)), wx0_o(static_cast<size_t>(no));
      const double beta_t[3] = {0.7, 0.3, 0.5};
      for (int a = 0; a < no; ++a) {
        const int idx = obs[static_cast<size_t>(a)];
        r_o[static_cast<size_t>(a)] = y[static_cast<size_t>(idx)] -
            (beta_t[0] * X[static_cast<size_t>(idx)] +
             beta_t[1] * X[static_cast<size_t>(nb + idx)] +
             beta_t[2] * X[static_cast<size_t>(2 * nb + idx)]);
        x0_o[static_cast<size_t>(a)] = X[static_cast<size_t>(idx)];
      }
      dense_lower_solve(no, L_oo, 1, r_o.data(), wr_o.data());
      dense_lower_solve(no, L_oo, 1, x0_o.data(), wx0_o.data());
      double q_ref_r = 0.0, q_ref_x0 = 0.0, q_fast_r = 0.0, q_fast_x0 = 0.0;
      for (int a = 0; a < no; ++a) {
        q_ref_r += wr_o[static_cast<size_t>(a)] * wr_o[static_cast<size_t>(a)];
        q_ref_x0 += wx0_o[static_cast<size_t>(a)] * wx0_o[static_cast<size_t>(a)];
      }
      for (int i = 0; i < nb; ++i) {
        const double rf = yo[static_cast<size_t>(i)] -
            (beta_t[0] * Xo[static_cast<size_t>(i)] +
             beta_t[1] * Xo[static_cast<size_t>(nb + i)] +
             beta_t[2] * Xo[static_cast<size_t>(2 * nb + i)]);
        q_fast_r += rf * rf;
        q_fast_x0 += Xo[static_cast<size_t>(i)] * Xo[static_cast<size_t>(i)];
      }
      const double ratio_ref = q_ref_r / q_ref_x0;
      const double ratio_fast = q_fast_r / q_fast_x0;
      CHECK_TRUE(std::fabs(ratio_fast - ratio_ref) / std::max(1e-12, ratio_ref) < 1e-4,
                 "masked AR marginalization matches exact observed-subblock Sigma_OO^{-1}");
    }

    // P1-12c, P1-13, P2-4
    {
      const uint64_t n = 128ULL, p = 12ULL;
      std::vector<double> X;
      std::vector<uint32_t> comp;
      build_peak_library(n, p, 1ULL, 1.5, 2.2, 11002ULL, X, comp);
      SplitMixRng rng(11003ULL);
      std::vector<double> y(static_cast<size_t>(n), 0.0);
      for (uint64_t i = 0ULL; i < n; ++i) {
        y[i] = 2.0 * X[2ULL * n + i] + 1.1 * X[7ULL * n + i] + 0.01 * rng.normal();
      }
      for (uint64_t i = 60ULL; i < 65ULL; ++i) y[i] += 0.5;
      IrlsConfig bad_cfg;
      bad_cfg.enable_irls = true;
      bad_cfg.nu = -3.0;
      bad_cfg.delta_core = kNaN;
      bad_cfg.max_std_cap = kNaN;
      bad_cfg.k_target = 2ULL;
      const auto ir_bad = estimate_irls_weights(X.data(), y.data(), n, p, comp.data(), bad_cfg);
      CHECK_TRUE(ir_bad.activated && std::isfinite(ir_bad.min_weight) && ir_bad.min_weight > 0.0,
                 "sanitized invalid nu/delta_core/max_std_cap produces valid weights");
      for (double wi : ir_bad.weights) CHECK_TRUE(std::isfinite(wi) && wi > 0.0 && wi <= 1.0, "finite weights");

      // P2-4: NaN at bin 2 must still mark masked bin 100
      std::vector<double> y_nan = y, sig(static_cast<size_t>(n), 0.01);
      y_nan[2] = kNaN;
      sig[100] = 1e12;
      const auto ir_nan = estimate_irls_weights(X.data(), y_nan.data(), n, p, comp.data(), bad_cfg, sig.data());
      CHECK_TRUE(!ir_nan.activated && ir_nan.n_masked == 1ULL && ir_nan.weights[100] == 0.0,
                 "P2-4: marks masked bins after NaN before returning");

      // P1-13: apply_diagonal_irls_scaling preserves RMS scale and X >= 0
      std::vector<double> sig_het(static_cast<size_t>(n), 1.0);
      for (uint64_t i = 0ULL; i < n; ++i) sig_het[i] = 0.2 + 3.0 * static_cast<double>(i) / static_cast<double>(n);
      std::vector<double> X_sc, y_sc;
      apply_diagonal_irls_scaling(X.data(), y.data(), n, p, sig_het.data(), ir_bad.weights, X_sc, y_sc);
      double norm_raw2 = 0.0, norm_sc2 = 0.0;
      for (size_t k = 0U; k < X.size(); ++k) {
        CHECK_TRUE(X_sc[k] >= 0.0 && std::isfinite(X_sc[k]), "P1-13 X_sc >= 0");
        norm_raw2 += X[k] * X[k];
        norm_sc2 += X_sc[k] * X_sc[k];
      }
      // Verify exact RMS weight == 1.0 by scaling an all-ones vector
      std::vector<double> ones(static_cast<size_t>(n), 1.0), X_one, y_one;
      apply_diagonal_irls_scaling(ones.data(), ones.data(), n, 1ULL, sig_het.data(), ir_bad.weights, X_one, y_one);
      double ones_n2 = 0.0;
      for (double v : X_one) ones_n2 += v * v;
      CHECK_TRUE(std::fabs(ones_n2 - static_cast<double>(n)) < 1e-10,
                 "P1-13 diagonal IRLS scaling preserves exact RMS weight over valid channels");
      CHECK_TRUE(norm_sc2 > 0.1 * norm_raw2 && norm_sc2 < 10.0 * norm_raw2,
                 "P1-13 ||X_out||_2^2 stays on same scale as ||X_raw||_2^2");
    }
  }

  // 7.2 bwen_ftir_harmonize.h: P0-3, P1-12a
  {
    using namespace bwen_ftir_harmonize;
    const auto p_bad1 = design_downward_pair(64ULL, kNaN, 2.0, ApodKind::BOXCAR, 4.0,
                                             ApodKind::HAPP_GENZEL, ApodKind::TRIANGULAR);
    const auto p_bad2 = design_downward_pair(64ULL, 0.14, 0.0, ApodKind::BOXCAR, 4.0,
                                             ApodKind::HAPP_GENZEL, ApodKind::TRIANGULAR);
    const auto p_bad3 = design_downward_pair(64ULL, 0.14, 2.0, ApodKind::BOXCAR, kInf,
                                             ApodKind::HAPP_GENZEL, ApodKind::TRIANGULAR);
    CHECK_TRUE(p_bad1.n == 0ULL && p_bad2.n == 0ULL && p_bad3.n == 0ULL,
               "P0-3: invalid design_downward_pair leaves plan.n == 0");

    // Corrupted plan with plan.n > 0 but empty H_obs / A_common must safely no-op
    HarmonizePlan corrupt;
    corrupt.n = 16ULL;
    std::vector<double> buf(256U, 3.0), out(256U, 7.0);
    build_propagated_cov(corrupt, nullptr, out.data());
    apply_spectral_covprop_whitener_colmajor(corrupt, 0.01, buf.data(), 1ULL, out.data());
    (void)apply_harmonize_pair(corrupt, buf.data(), 1ULL, buf.data(), out.data(), out.data());
    CHECK_TRUE(out[0] == 7.0, "P0-3: mismatched plan vector sizes safely no-op");

    // P1-12a: invalid dnu / res in apply_ftir_ils_colmajor copies input cleanly
    std::vector<double> in_v = {1.0, 2.0, 3.0, 4.0}, out_v(4U, -1.0);
    apply_ftir_ils_colmajor(in_v.data(), 4ULL, 1ULL, kNaN, 2.0, ApodKind::BOXCAR, out_v.data());
    CHECK_TRUE(out_v == in_v, "P1-12a: NaN dnu copies input to output");
    out_v.assign(4U, -1.0);
    apply_ftir_ils_colmajor(in_v.data(), 4ULL, 1ULL, 0.14, 0.0, ApodKind::BOXCAR, out_v.data());
    CHECK_TRUE(out_v == in_v, "P1-12a: zero res copies input to output");
  }

  // 7.3 bwen_varpro_fastgate.h & bwen_varpro_psf.h: P0-4, P0-6, P1-9, P1-11, P2-1, P2-2, P2-3, P2-5, P2-7
  {
    using namespace bwen_varpro_psf;
    using namespace bwen_varpro_fastgate;

    // P0-6: huge PSF radius + NaN/Inf/huge warp + fast_box3_smooth
    {
      std::vector<double> ker;
      const int R = build_psf_kernel(1e10, 0.3, ker);
      CHECK_TRUE(R == 32 && ker.size() == 65U, "P0-6: huge sigma PSF clamps cleanly in double");
      for (double v : ker) CHECK_TRUE(std::isfinite(v) && v >= 0.0, "huge PSF kernel finite");

      std::vector<double> v(32U, 1.0), o(32U, 0.0);
      for (size_t i = 0U; i < 32U; ++i) v[i] = static_cast<double>(i);
      fast_box3_smooth(v.data(), 32ULL, 1e10, o.data());
      for (double x : o) CHECK_TRUE(std::isfinite(x), "fast_box3_smooth 1e10 finite");
      fast_box3_smooth(v.data(), 32ULL, kNaN, o.data());
      CHECK_TRUE(o == v, "fast_box3_smooth NaN copies input");
      fast_box3_smooth(v.data(), 32ULL, kInf, o.data());
      CHECK_TRUE(o == v, "fast_box3_smooth Inf copies input");

      warp_affine_colmajor(v.data(), 32ULL, 1ULL, kNaN, 0.0, InterpMode::CATMULL_ROM_CLAMP, o.data());
      CHECK_TRUE(o == v, "warp NaN delta copies input");
      warp_affine_colmajor(v.data(), 32ULL, 1ULL, 1e10, 0.0, InterpMode::CATMULL_ROM_CLAMP, o.data());
      for (double x : o) CHECK_TRUE(std::isfinite(x), "warp 1e10 delta finite");
      warp_affine_colmajor(v.data(), 32ULL, 1ULL, 1e10, 1e10, InterpMode::CATMULL_ROM_CLAMP, o.data());
      for (double x : o) CHECK_TRUE(std::isfinite(x), "warp 1e10 delta1 finite");

      // P2-1: CATMULL_ROM_LINEXTRAP with delta1 != 0 exact on linear ramp
      std::vector<double> ramp(32U), ramp_w(32U);
      for (size_t i = 0U; i < 32U; ++i) ramp[i] = 2.0 + 3.0 * static_cast<double>(i);
      const double c = 15.5, d = 0.7, d1 = 0.05;
      warp_affine_colmajor(ramp.data(), 32ULL, 1ULL, d, d1, InterpMode::CATMULL_ROM_LINEXTRAP, ramp_w.data());
      for (size_t i = 0U; i < 32U; ++i) {
        const double u = static_cast<double>(i) + d + d1 * (static_cast<double>(i) - c);
        CHECK_TRUE(std::fabs(ramp_w[i] - (2.0 + 3.0 * u)) < 1e-11,
                   "P2-1: CATMULL_ROM_LINEXTRAP exact on linear ramp when delta1 != 0");
      }

      // P2-2: inverse_affine_params singular denom
      double di = 9.0, e1i = 9.0;
      inverse_affine_params(1.0, -1.0, di, e1i);
      CHECK_TRUE(di == 0.0 && e1i == 0.0, "P2-2: inverse_affine_params guards denom == 0");

      // P2-3: BandedWhitener validation + in-place aliasing
      BandedWhitener badU;
      badU.n_in = 8ULL;
      badU.n_out = 8ULL;
      badU.row_lo.assign(8U, 0U);
      badU.row_len.assign(8U, 2U);
      badU.row_off.assign(8U, 0ULL);
      badU.vals.assign(1U, 1.0);  // too short
      CHECK_TRUE(!badU.is_valid(), "P2-3: short BandedWhitener::vals rejected");
      badU.apply_colmajor(v.data(), 1ULL, o.data());  // safe no-op

      BandedWhitener shiftU;
      shiftU.n_in = 8ULL;
      shiftU.n_out = 8ULL;
      shiftU.row_lo.resize(8U);
      shiftU.row_len.resize(8U);
      shiftU.row_off.resize(8U);
      for (uint64_t i = 0ULL; i < 8ULL; ++i) {
        shiftU.row_off[static_cast<size_t>(i)] = static_cast<uint64_t>(shiftU.vals.size());
        if (i == 0ULL) {
          shiftU.row_lo[0] = 0U; shiftU.row_len[0] = 2U;
          shiftU.vals.push_back(0.5); shiftU.vals.push_back(0.5);
        } else {
          shiftU.row_lo[static_cast<size_t>(i)] = static_cast<uint32_t>(i - 1ULL);
          shiftU.row_len[static_cast<size_t>(i)] = 2U;
          shiftU.vals.push_back(-0.25); shiftU.vals.push_back(1.0);
        }
      }
      CHECK_TRUE(shiftU.is_valid(), "valid BandedWhitener");
      std::vector<double> a_in = {1, 2, 3, 4, 5, 6, 7, 8};
      std::vector<double> a_oop(8U), a_inp = a_in;
      shiftU.apply_colmajor(a_in.data(), 1ULL, a_oop.data());
      shiftU.apply_colmajor(a_inp.data(), 1ULL, a_inp.data());
      CHECK_TRUE(a_inp == a_oop, "P2-3: BandedWhitener in-place aliasing matches out-of-place");
    }

    // P1-11 & P2-5: +Inf in zero-weight W_act column, NaN in f0_ir, and hac_max_lag == 0
    {
      const uint64_t nw = 64ULL;
      std::vector<double> yw(static_cast<size_t>(nw)), W_act(static_cast<size_t>(2ULL * nw), 0.0);
      for (uint64_t i = 0ULL; i < nw; ++i) {
        W_act[i] = std::exp(-0.5 * std::pow((static_cast<double>(i) - 30.0) / 3.0, 2.0));
        W_act[nw + i] = (i == 10ULL) ? kInf : 1.0;  // +Inf in zero-weight column
        // Strongly autocorrelated smooth residual
        yw[i] = 2.0 * W_act[i] + 0.15 * std::sin(0.15 * static_cast<double>(i));
      }
      const double u_act[2] = {2.0, 0.0};
      const double bad_f0[3] = {1.0, kNaN, 0.5};
      FastGateConfig gcfg;
      gcfg.hac_max_lag = 0U;
      const auto gr = evaluate_varpro_fast_gate(
          yw.data(), nw, W_act.data(), 2ULL, u_act, bad_f0, 3ULL, static_cast<double>(nw), gcfg);
      CHECK_TRUE(std::isfinite(gr.z_psf_max) && std::isfinite(gr.z_str_max) &&
                     std::isfinite(gr.z_shift) && std::isfinite(gr.rho1_excess),
                 "P1-11: +Inf in zero-weight W_act and NaN in f0_ir stay finite");
      CHECK_TRUE(gr.rho1_excess > 0.5,
                 "P2-5: hac_max_lag == 0 still computes lag-1 autocorrelation rho1_excess");
    }

    // P0-4 & P1-9: In-place aliasing, enable_shift=false, delta_max=0, apply_warp_to_obs=false
    {
      const uint64_t n = 256ULL, p = 16ULL;
      std::vector<double> X;
      std::vector<uint32_t> comp;
      build_peak_library(n, p, 1ULL, 2.2, 3.4, 11010ULL, X, comp);
      std::vector<double> y_clean(static_cast<size_t>(n), 0.0);
      for (uint64_t i = 0ULL; i < n; ++i) {
        y_clean[i] = 2.0 * X[2ULL * n + i] + 1.4 * X[6ULL * n + i];
      }

      // P0-4: Combined shift (+1.1) + PSF (+2.3) with 24 dB noise -> in-place MUST match out-of-place!
      SplitMixRng rng_fg(11011ULL);
      const double yn_fg = std::sqrt(dot_n(y_clean.data(), y_clean.data(), n));
      const double sig_fg = yn_fg * std::pow(10.0, -24.0 / 20.0) / std::sqrt(static_cast<double>(n));
      std::vector<double> y_psf(static_cast<size_t>(n)), y_both(static_cast<size_t>(n));
      convolve_psf_colmajor(y_clean.data(), n, 1ULL, 2.3, 0.0, y_psf.data());
      warp_affine_colmajor(y_psf.data(), n, 1ULL, 1.1, 0.0, InterpMode::CATMULL_ROM_CLAMP, y_both.data());
      for (uint64_t i = 0ULL; i < n; ++i) {
        const double nz = sig_fg * rng_fg.normal();
        y_psf[i] += nz;
        y_both[i] += nz;
      }
      VarProPsfConfig vcfg;
      vcfg.k_target = 2ULL;
      vcfg.delta_max = 2.0;
      vcfg.psf_max = 5.0;
      vcfg.enable_stretch = false;
      FastGateConfig gcfg;

      std::vector<double> X_oop(X.size()), y_oop(static_cast<size_t>(n));
      const auto r_oop = align_spectrum_varpro_psf_fastgated(
          X.data(), n, p, y_both.data(), nullptr, nullptr, nullptr,
          X_oop.data(), y_oop.data(), vcfg, gcfg, comp.data());
      std::vector<double> X_inp = X, y_inp = y_both;
      const auto r_inp = align_spectrum_varpro_psf_fastgated(
          X_inp.data(), n, p, y_inp.data(), nullptr, nullptr, nullptr,
          X_inp.data(), y_inp.data(), vcfg, gcfg, comp.data());
      CHECK_TRUE(r_oop.escalated_to_t3 && r_inp.escalated_to_t3 && r_inp.vp.accepted,
                 "P0-4: in-place and out-of-place both escalate and accept");
      CHECK_TRUE(std::fabs(r_inp.vp.delta_hat - r_oop.vp.delta_hat) < 1e-12 &&
                     std::fabs(r_inp.vp.psf_hat - r_oop.vp.psf_hat) < 1e-12,
                 "P0-4: in-place aliasing matches out-of-place (no double-shift)");
      for (size_t i = 0U; i < y_oop.size(); ++i) {
        CHECK_TRUE(std::fabs(y_inp[i] - y_oop[i]) < 1e-12, "P0-4: y_inp == y_oop");
      }

      // P1-9a: all disabled -> untouched copy & early return
      VarProPsfConfig cfg_off = vcfg;
      cfg_off.enable_shift = false;
      cfg_off.enable_psf = false;
      cfg_off.enable_stretch = false;
      std::vector<double> X_off(X.size(), -1.0), y_off(static_cast<size_t>(n), -1.0);
      const auto r_off = align_spectrum_varpro_psf_fastgated(
          X.data(), n, p, y_both.data(), nullptr, nullptr, nullptr,
          X_off.data(), y_off.data(), cfg_off, gcfg, comp.data());
      CHECK_TRUE(!r_off.vp.accepted && !r_off.escalated_to_t3 && X_off == X && y_off == y_both,
                 "P1-9: all-disabled copies inputs and returns early");

      // P1-9b: enable_shift=false OR delta_max=0 still runs Step 2 + Step 3 PSF!
      VarProPsfConfig cfg_nosh = vcfg;
      cfg_nosh.enable_shift = false;
      cfg_nosh.enable_psf = true;
      std::vector<double> X_ns(X.size()), y_ns(static_cast<size_t>(n));
      const auto r_ns = align_spectrum_varpro_psf_fastgated(
          X.data(), n, p, y_psf.data(), nullptr, nullptr, nullptr,
          X_ns.data(), y_ns.data(), cfg_nosh, gcfg, comp.data());
      CHECK_TRUE(r_ns.escalated_to_t3 && r_ns.vp.accepted &&
                     r_ns.vp.psf_hat > 1.8 && r_ns.vp.psf_hat < 2.8,
                 "P1-9: enable_shift=false still triggers FastGate & recovers PSF");

      VarProPsfConfig cfg_d0 = vcfg;
      cfg_d0.enable_shift = true;
      cfg_d0.delta_max = 0.0;
      cfg_d0.enable_psf = true;
      const auto r_d0 = align_spectrum_varpro_psf_fastgated(
          X.data(), n, p, y_psf.data(), nullptr, nullptr, nullptr,
          X_ns.data(), y_ns.data(), cfg_d0, gcfg, comp.data());
      CHECK_TRUE(r_d0.escalated_to_t3 && r_d0.vp.accepted &&
                     r_d0.vp.psf_hat > 1.8 && r_d0.vp.psf_hat < 2.8,
                 "P1-9: delta_max=0 still triggers FastGate & recovers PSF");

      // P1-9c: apply_warp_to_obs=false + LINEAR_CLAMP in shift-only fastgated mode
      std::vector<double> y_sh(static_cast<size_t>(n));
      warp_affine_colmajor(y_clean.data(), n, 1ULL, 0.9, 0.0, InterpMode::LINEAR_CLAMP, y_sh.data());
      VarProPsfConfig cfg_lib = vcfg;
      cfg_lib.enable_shift = true;
      cfg_lib.enable_psf = false;
      cfg_lib.enable_stretch = false;
      cfg_lib.apply_warp_to_obs = false;
      cfg_lib.interp_mode = InterpMode::LINEAR_CLAMP;
      std::vector<double> X_lw(X.size()), y_lw(static_cast<size_t>(n));
      const auto r_lw = align_spectrum_varpro_psf_fastgated(
          X.data(), n, p, y_sh.data(), nullptr, nullptr, nullptr,
          X_lw.data(), y_lw.data(), cfg_lib, gcfg, comp.data());
      CHECK_TRUE(r_lw.vp.accepted && r_lw.vp.x_modified && r_lw.vp.x_nonneg_preserved &&
                     y_lw == y_sh && X_lw != X,
                 "P1-9: apply_warp_to_obs=false warps X and leaves y untouched");
      for (double v : X_lw) CHECK_TRUE(v >= 0.0 && std::isfinite(v), "P1-9: LINEAR_CLAMP keeps X >= 0");

      // P2-7: NaN in X_w0_opt / y_w0_opt safely rejected
      BandedWhitener idU;
      idU.n_in = n;
      idU.n_out = n;
      idU.row_lo.resize(static_cast<size_t>(n));
      idU.row_len.assign(static_cast<size_t>(n), 1U);
      idU.row_off.resize(static_cast<size_t>(n));
      idU.vals.assign(static_cast<size_t>(n), 1.0);
      for (uint64_t i = 0ULL; i < n; ++i) {
        idU.row_lo[static_cast<size_t>(i)] = static_cast<uint32_t>(i);
        idU.row_off[static_cast<size_t>(i)] = i;
      }
      std::vector<double> y_bad_w0 = y_sh;
      y_bad_w0[5] = kNaN;
      const auto r_nanw = align_spectrum_varpro_psf_whitened(
          X.data(), n, p, y_sh.data(), X.data(), y_bad_w0.data(), idU,
          X_lw.data(), y_lw.data(), cfg_lib, comp.data());
      CHECK_TRUE(!r_nanw.accepted, "P2-7: NaN y_w0_opt safely rejected");
    }
  }

  // 7.4 bwen_instrument_psf.h: P0-6, P0-7, P2-6
  {
    using namespace bwen_instrument_psf;
    CHECK_TRUE(make_gaussian_psf(1e10).is_valid(), "P0-6: Gaussian 1e10 valid");
    CHECK_TRUE(make_voigt_psf(1e10, 0.4).is_valid(), "P0-6: Voigt 1e10 valid");
    CHECK_TRUE(make_asymmetric_coma_psf(1e10, 1e10).is_valid(), "P0-6: Coma 1e10 valid");
    CHECK_TRUE(make_wavelength_varying_linear_gaussian_psf(16ULL, 1e10, 1e12).is_valid(),
               "P0-6: linear Gaussian 1e10 valid");

    CHECK_TRUE(!make_gaussian_psf(-1.5).is_valid(), "P2-6: negative Gaussian sigma rejected");
    CHECK_TRUE(!make_voigt_psf(-1.5, 0.3).is_valid(), "P2-6: negative Voigt sigma rejected");
    CHECK_TRUE(!make_asymmetric_coma_psf(-1.0, 2.0).is_valid(), "P2-6: negative Coma sigma rejected");
    CHECK_TRUE(!make_wavelength_varying_linear_gaussian_psf(16ULL, -1.0, 2.0).is_valid(),
               "P2-6: negative linear Gaussian sigma rejected");

    BandedInstrumentPsf ovf;
    ovf.n = 2ULL;
    ovf.identity_flag = false;
    ovf.row_lo = {0U, 0U};
    ovf.row_len = {2U, 2U};
    ovf.row_off = {std::numeric_limits<uint64_t>::max() - 1ULL, 0ULL};
    ovf.vals = {0.5, 0.5};
    CHECK_TRUE(!ovf.is_valid(), "P2-6: BandedInstrumentPsf::is_valid overflow-safe");

    // P0-7: NaN in X_raw rejected; NaN in y_screen sanitized before std::sort during prescreen
    std::vector<double> X_nan(64U * 8U, 1.0), y_nan(64U, 1.0);
    X_nan[10] = kNaN;
    MultiWidthSos1Config mcfg;
    mcfg.max_aug_cols = 12ULL;
    mcfg.screen_base_cap = 4ULL;
    CHECK_TRUE(!build_multi_width_sos1_library(X_nan.data(), 64ULL, 8ULL, nullptr, y_nan.data(), mcfg).ok,
               "P0-7: NaN X_raw cleanly rejected");
    X_nan[10] = 1.0;
    y_nan[3] = kNaN;
    const auto mw_ok = build_multi_width_sos1_library(X_nan.data(), 64ULL, 8ULL, nullptr, y_nan.data(), mcfg);
    CHECK_TRUE(mw_ok.ok && mw_ok.was_prescreened,
               "P0-7: NaN y_screen sanitized safely before std::sort");
  }

  // 7.5 bwen_varpro_emsc.h: P0-7, P1-12b, P2-7
  {
    using namespace bwen_varpro_emsc;
    const double all_bad[4] = {kNaN, -kInf, 0.0, -3.0};
    CHECK_TRUE(detail::median_pos(all_bad, 4ULL) == 1.0, "P0-7: median_pos all bad returns 1.0");
    const double mixed[6] = {kNaN, -2.0, 4.0, 0.0, 2.0, kInf};
    CHECK_TRUE(std::fabs(detail::median_pos(mixed, 6ULL) - 3.0) < 1e-12,
               "P0-7: median_pos filters finite positive values");

    const double f_hi = forward_stray_light(2.0, 1.5);
    CHECK_TRUE(std::isfinite(f_hi) && f_hi >= 0.0, "P1-12b: forward_stray_light clamps alpha <= 0.999999");

    std::vector<double> p1(8U, 1.0), p2(8U, 1.0), yin(8U, 1.0), yout(8U, 0.0);
    fold_emsc_obs(yin.data(), nullptr, p1.data(), p2.data(), 8ULL, 0.5, 0.5, -2.0, 0.1, yout.data(), nullptr);
    for (double v : yout) CHECK_TRUE(std::isfinite(v) && v > 0.0, "P1-12b: fold_emsc_obs sanitizes m_min/m_max");

    // P1-12b: stray-light with enable_emsc=false bypasses invalid m_min/m_max clamp
    const uint64_t n = 128ULL, p = 8ULL;
    std::vector<double> X;
    std::vector<uint32_t> comp;
    build_peak_library(n, p, 1ULL, 3.0, 5.0, 11020ULL, X, comp);
    for (uint64_t j = 0ULL; j < p; ++j) {
      double mx = 0.0;
      for (uint64_t i = 0ULL; i < n; ++i) mx = std::max(mx, X[j * n + i]);
      if (mx > 1e-15) for (uint64_t i = 0ULL; i < n; ++i) X[j * n + i] /= mx;
    }
    std::vector<double> y_obs(static_cast<size_t>(n)), y_o(static_cast<size_t>(n)), s_o(static_cast<size_t>(n));
    for (uint64_t i = 0ULL; i < n; ++i) {
      const double yt = 2.6 * X[1ULL * n + i] + 1.8 * X[5ULL * n + i];
      y_obs[i] = forward_stray_light(yt, 0.025);
    }
    VarProEmscConfig ecfg;
    ecfg.enable_stray_light = true;
    ecfg.enable_emsc = false;
    ecfg.m_min = -10.0;
    ecfg.m_max = 0.01;
    ecfg.k_target = 2ULL;
    const auto er = apply_varpro_emsc(X.data(), n, p, y_obs.data(), nullptr, nullptr,
                                      y_o.data(), s_o.data(), ecfg, comp.data());
    CHECK_TRUE(er.stray_accepted && std::fabs(er.alpha_hat - 0.025) < 0.004,
               "P1-12b: stray-light bypasses EMSC clamp when enable_emsc == false");

    // P2-7: NaN in X_w0_pre rejected cleanly
    std::vector<double> X_bad_pre = X;
    X_bad_pre[3] = kNaN;
    const auto er_nan = apply_varpro_emsc(X.data(), n, p, y_obs.data(), nullptr, nullptr,
                                          y_o.data(), s_o.data(), ecfg, comp.data(),
                                          nullptr, 0ULL, nullptr, X_bad_pre.data());
    CHECK_TRUE(!er_nan.accepted, "P2-7: NaN X_w0_pre safely rejected");
  }

  // 7.6 bwen_rashomon_rerank.h: P0-5, P1-10
  {
    using namespace bwen_rerank;
    const uint64_t n = 160ULL, p = 10ULL;
    std::vector<double> X;
    std::vector<uint32_t> comp;
    build_peak_library(n, p, 1ULL, 3.0, 5.0, 11030ULL, X, comp);
    std::vector<double> y(static_cast<size_t>(n), 0.0);
    for (uint64_t i = 0ULL; i < n; ++i) y[i] = 1.5 * X[2ULL * n + i];
    for (uint64_t i = 110ULL; i < 114ULL; ++i) y[i] += 0.9;

    RerankConfig rcfg;
    rcfg.mode = MODE_COMBO;
    rcfg.eps_gate = 0.10;

    // P0-5: NaN in X_t / y_t / X_raw / y_raw / pool[0] returns ok == false
    std::vector<PoolCandidate> pool_ok = {
        {1.00, {2U, 6U}, {1.5, 0.6}},
        {1.02, {2U}, {1.5}},
    };
    std::vector<double> y_nan = y;
    y_nan[10] = kNaN;
    CHECK_TRUE(!rerank_rashomon_pool(X.data(), y_nan.data(), n, p, pool_ok, rcfg).ok,
               "P0-5: NaN y_t returns ok == false");
    CHECK_TRUE(!rerank_rashomon_pool(X.data(), y.data(), n, p, pool_ok, rcfg, X.data(), y_nan.data(), n).ok,
               "P0-5: NaN y_raw returns ok == false");
    std::vector<PoolCandidate> pool_bad0 = {{kNaN, {2U}, {1.5}}, {1.02, {2U}, {1.5}}};
    CHECK_TRUE(!rerank_rashomon_pool(X.data(), y.data(), n, p, pool_bad0, rcfg).ok,
               "P0-5: NaN pool[0].p_hi returns ok == false");

    // P0-5: NaN in non-zero candidate vals skipped cleanly without breaking strict weak ordering
    std::vector<PoolCandidate> pool_mix = {
        {1.00, {2U, 6U}, {1.5, 0.6}},
        {1.01, {2U}, {kNaN}},
        {1.02, {2U}, {1.5}},
    };
    const auto rm = rerank_rashomon_pool(X.data(), y.data(), n, p, pool_mix, rcfg);
    CHECK_TRUE(rm.ok && !rm.diags[1].in_gate && rm.selected_idx == 2U && rm.order[2] == 1U,
               "P0-5: candidate with NaN vals skipped and placed last");

    // P1-10: Unit invariance across raw vs whitened scaling in BOTH MODE_GHOST_PEAK and MODE_COMBO
    // with ghost_asym_huber == false (including zero ghost_neg_tail on rank-0!)
    std::vector<double> X_raw_s(X.size()), y_raw_s(y.size());
    for (size_t i = 0U; i < X.size(); ++i) X_raw_s[i] = 1000.0 * X[i];
    for (size_t i = 0U; i < y.size(); ++i) y_raw_s[i] = 1000.0 * y[i];
    std::vector<PoolCandidate> pool_zero0 = {
        {1.00, {2U}, {1.5}},          // zero ghost_neg_tail on rank-0!
        {1.01, {2U, 6U}, {1.5, 0.5}}, // nonzero ghost_neg_tail on rank-1
    };
    for (int32_t mode : {MODE_GHOST_PEAK, MODE_COMBO}) {
      RerankConfig ucfg;
      ucfg.mode = mode;
      ucfg.ghost_asym_huber = false;
      ucfg.ghost_use_raw = true;
      ucfg.use_white_gates = false;
      ucfg.eps_gate = 0.10;
      const auto r1 = rerank_rashomon_pool(X.data(), y.data(), n, p, pool_zero0, ucfg,
                                           X.data(), y.data(), n);
      const auto r2 = rerank_rashomon_pool(X.data(), y.data(), n, p, pool_zero0, ucfg,
                                           X_raw_s.data(), y_raw_s.data(), n);
      CHECK_TRUE(r1.ok && r2.ok && r1.selected_idx == 0U && r2.selected_idx == 0U,
                 "P1-10: clean rank-0 stays selected");
      CHECK_TRUE(std::isfinite(r1.diags[1].final_score) && std::fabs(r1.diags[1].final_score) < 1e4,
                 "P1-10: MODE_COMBO with ghost_neg_tail(0) == 0 does not blow up by 1e30");
      CHECK_TRUE(std::fabs(r1.diags[1].final_score - r2.diags[1].final_score) < 1e-12,
                 "P1-10: ghost_delta is invariant to raw-vs-whitened unit scaling");
    }
  }

  return true;
}

}  // namespace

int main() {
  std::printf("[1/7] test_irls_all_upgrades ...\n");
  if (!test_irls_all_upgrades()) return 1;
  std::printf("[2/7] test_varpro_psf_and_fastgate ...\n");
  if (!test_varpro_psf_and_fastgate()) return 1;
  std::printf("[3/7] test_instrument_psf_and_multiwidth_sos1 ...\n");
  if (!test_instrument_psf_and_multiwidth_sos1()) return 1;
  std::printf("[4/7] test_ftir_harmonize ...\n");
  if (!test_ftir_harmonize()) return 1;
  std::printf("[5/7] test_varpro_emsc ...\n");
  if (!test_varpro_emsc()) return 1;
  std::printf("[6/7] test_rashomon_rerank ...\n");
  if (!test_rashomon_rerank()) return 1;
  std::printf("[7/7] test_adversarial_regression_fixes ...\n");
  if (!test_adversarial_regression_fixes()) return 1;
  std::printf("== test_spectral_upgrades: ALL 7 TEST GROUPS PASSED ==\n");
  return 0;
}
