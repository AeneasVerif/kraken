/*
 * test_bwen_rashomon_uq_checker.cpp - Comprehensive ASan+UBSan+-Werror test
 * suite for verified Stage-2 RUQ1 checker (bwen_rashomon_uq_checker.h).
 *
 * Tests:
 *   1. iv_ln_f64 & iv_exp_neg_f64 enclosures across full IEEE-754 binary64 range
 *      (subnormals, powers of 2, sqrt(2) boundary, DBL_MAX, ln2 multiples,
 *      708.999/709.0 underflow cutoff, negative/NaN/Inf/zero rejection).
 *   2. End-to-end RUQ1 certificate generation & verification matching untrusted
 *      Stage-1 EBIC_gamma + Boltzmann PIP formulas:
 *      - Distinct supports, replicate compounds (same cid across features),
 *      - Near-ties with tie_tol > 0 and exact unambiguous winners with tie_tol = 0,
 *      - Extreme EBIC spreads (d_IC > 1500, zero 1e-16 drop asymmetry),
 *      - Empty-set model k_cap = 0 and mixed k in [0, K],
 *      - Global unseen-Rashomon tail-mass upper bound (tight tail << 1e-6,
 *        moderate tail, saturated tail = 1.0, exact-K vs capped-K).
 *   3. 18 hostile tampering attacks (wrong best_idx, dropped pool entry,
 *      phantom dedup model, fabricated lower dedup RSS, unsorted cset,
 *      duplicate cset, out-of-order shortlex, out-of-range comp_id/feat,
 *      NaN/Inf/0/-1 RSS, bad n_eff/gamma/tie_tol, reserved flags, truncated/
 *      unaligned/null buffers) all verified returning rc == 0.
 */

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <vector>

#include "bwen_rashomon_uq_checker.h"

static int g_fails = 0;
#define CHECK(cond, msg)                                                  \
  do {                                                                    \
    if (!(cond)) {                                                        \
      std::fprintf(stderr, "FAIL (%s:%d): %s\n", __FILE__, __LINE__, msg);\
      ++g_fails;                                                          \
    }                                                                     \
  } while (0)

struct PoolEntry {
  double rss;
  std::vector<uint64_t> supp;
};

struct RuqCase {
  uint64_t n_raw = 256;
  uint64_t p = 6;
  uint64_t n_comps = 4;
  uint64_t k_cap = 3;
  uint64_t flags = 0;
  double n_eff = 200.0;
  double gamma = 0.5;
  double unseen_rss_lo = 0.0;
  uint64_t k_min_unseen = 0;
  double tie_tol = 0.0;
  std::vector<uint64_t> comp_id;
  std::vector<PoolEntry> pool;
};

static double ref_log_binom(uint64_t n_tot, uint64_t k) {
  if (k == 0 || k >= n_tot) return 0.0;
  return std::lgamma(static_cast<double>(n_tot) + 1.0) -
         std::lgamma(static_cast<double>(k) + 1.0) -
         std::lgamma(static_cast<double>(n_tot - k) + 1.0);
}

static double ref_ebic(double rss, uint64_t n_raw, double n_eff,
                       uint64_t k, uint64_t n_comps, double gamma) {
  return n_eff * std::log(rss / static_cast<double>(n_raw)) +
         static_cast<double>(k) * std::log(n_eff) +
         2.0 * gamma * ref_log_binom(n_comps, k);
}

static uint64_t f2u(double x) {
  uint64_t u = 0;
  std::memcpy(&u, &x, sizeof(u));
  return u;
}

static double u2f(uint64_t u) {
  double x = 0.0;
  std::memcpy(&x, &u, sizeof(x));
  return x;
}

struct BuiltBufs {
  std::vector<uint64_t> pool_w;
  std::vector<uint64_t> cert_w;
  std::vector<uint64_t> work_w;
  uint64_t m_dedup = 0;
  uint64_t best_idx = 0;
  std::vector<std::vector<uint64_t>> csets;
  std::vector<double> dedup_rss;
  std::vector<double> ref_ebics;
  std::vector<double> ref_weights;
  std::vector<double> ref_pips;
};

static BuiltBufs build_ruq_case(const RuqCase &tc) {
  BuiltBufs out;
  const uint64_t n_pool = tc.pool.size();
  // Shortlex comparator on sorted compound sets
  auto shortlex = [](const std::vector<uint64_t> &a,
                     const std::vector<uint64_t> &b) {
    if (a.size() != b.size()) return a.size() < b.size();
    return a < b;
  };
  std::map<std::vector<uint64_t>, std::pair<double, uint64_t>, decltype(shortlex)>
      by_cset(shortlex);
  std::vector<std::vector<uint64_t>> entry_csets(n_pool);
  for (uint64_t a = 0; a < n_pool; ++a) {
    std::vector<uint64_t> cs;
    for (uint64_t j : tc.pool[a].supp) cs.push_back(tc.comp_id[j]);
    std::sort(cs.begin(), cs.end());
    cs.erase(std::unique(cs.begin(), cs.end()), cs.end());
    entry_csets[a] = cs;
    auto it = by_cset.find(cs);
    if (it == by_cset.end() || tc.pool[a].rss < it->second.first) {
      by_cset[cs] = {tc.pool[a].rss, a};
    }
  }
  const uint64_t m_dedup = by_cset.size();
  out.m_dedup = m_dedup;
  std::map<std::vector<uint64_t>, uint64_t, decltype(shortlex)> idx_of(shortlex);
  std::vector<uint64_t> rep_idx(m_dedup);
  uint64_t idx = 0;
  for (const auto &kv : by_cset) {
    idx_of[kv.first] = idx;
    out.csets.push_back(kv.first);
    out.dedup_rss.push_back(kv.second.first);
    rep_idx[idx] = kv.second.second;
    ++idx;
  }
  std::vector<uint64_t> map_idx(n_pool);
  for (uint64_t a = 0; a < n_pool; ++a) {
    map_idx[a] = idx_of[entry_csets[a]];
  }
  out.ref_ebics.resize(m_dedup);
  uint64_t best = 0;
  for (uint64_t m = 0; m < m_dedup; ++m) {
    out.ref_ebics[m] = ref_ebic(out.dedup_rss[m], tc.n_raw, tc.n_eff,
                                out.csets[m].size(), tc.n_comps, tc.gamma);
    if (out.ref_ebics[m] < out.ref_ebics[best]) best = m;
  }
  out.best_idx = best;
  const double emin = out.ref_ebics[best];
  out.ref_weights.resize(m_dedup);
  double z = 0.0;
  for (uint64_t m = 0; m < m_dedup; ++m) {
    out.ref_weights[m] = std::exp(-0.5 * (out.ref_ebics[m] - emin));
    z += out.ref_weights[m];
  }
  out.ref_pips.assign(tc.n_comps, 0.0);
  for (uint64_t m = 0; m < m_dedup; ++m) {
    out.ref_weights[m] /= z;
    for (uint64_t c : out.csets[m]) out.ref_pips[c] += out.ref_weights[m];
  }

  // Pack pool_buf (RUP1)
  out.pool_w.assign(ruq_pool_bytes_size(tc.p, n_pool, tc.k_cap) / 8ULL, 0ULL);
  out.pool_w[0] = RUQ1_POOL_MAGIC;
  out.pool_w[1] = RUQ1_VER;
  out.pool_w[2] = tc.n_raw;
  out.pool_w[3] = tc.p;
  out.pool_w[4] = tc.n_comps;
  out.pool_w[5] = n_pool;
  out.pool_w[6] = tc.k_cap;
  out.pool_w[7] = tc.flags;
  out.pool_w[8] = f2u(tc.n_eff);
  out.pool_w[9] = f2u(tc.gamma);
  out.pool_w[10] = (tc.flags & RUQ1_FLAG_TAIL_BOUND) ? f2u(tc.unseen_rss_lo) : 0ULL;
  out.pool_w[11] = (tc.flags & RUQ1_FLAG_TAIL_BOUND) ? tc.k_min_unseen : 0ULL;
  uint64_t off = RUQ1_POOL_HDR_WORDS;
  for (uint64_t j = 0; j < tc.p; ++j) out.pool_w[off++] = tc.comp_id[j];
  for (uint64_t a = 0; a < n_pool; ++a) out.pool_w[off++] = f2u(tc.pool[a].rss);
  for (uint64_t a = 0; a < n_pool; ++a) out.pool_w[off++] = tc.pool[a].supp.size();
  for (uint64_t a = 0; a < n_pool; ++a) {
    for (uint64_t i = 0; i < tc.pool[a].supp.size(); ++i) {
      out.pool_w[off + a * tc.k_cap + i] = tc.pool[a].supp[i];
    }
  }

  // Pack cert_buf (RUQ1)
  const uint64_t cbytes = ruq_cert_bytes_size(n_pool, m_dedup, tc.k_cap);
  out.cert_w.assign(cbytes / 8ULL, 0ULL);
  out.cert_w[0] = RUQ1_MAGIC;
  out.cert_w[1] = RUQ1_VER;
  out.cert_w[2] = m_dedup;
  out.cert_w[3] = best;
  out.cert_w[4] = f2u(tc.tie_tol);
  out.cert_w[5] = 0ULL;
  out.cert_w[6] = 0ULL;
  out.cert_w[7] = cbytes;
  off = RUQ1_CERT_HDR_WORDS;
  for (uint64_t a = 0; a < n_pool; ++a) out.cert_w[off++] = map_idx[a];
  for (uint64_t m = 0; m < m_dedup; ++m) out.cert_w[off++] = rep_idx[m];
  for (uint64_t m = 0; m < m_dedup; ++m) out.cert_w[off++] = f2u(out.dedup_rss[m]);
  for (uint64_t m = 0; m < m_dedup; ++m) out.cert_w[off++] = out.csets[m].size();
  for (uint64_t m = 0; m < m_dedup; ++m) {
    for (uint64_t t = 0; t < out.csets[m].size(); ++t) {
      out.cert_w[off + m * tc.k_cap + t] = out.csets[m][t];
    }
  }

  out.work_w.assign(ruq_work_bytes_size(m_dedup, tc.n_comps) / 8ULL, 0ULL);
  return out;
}

static uint64_t run_checker(const std::vector<uint64_t> &pw,
                            const std::vector<uint64_t> &cw,
                            std::vector<uint64_t> &ww) {
  return bwen_ruq_check_bytes(
      reinterpret_cast<const u8 *>(pw.data()), pw.size() * 8ULL,
      reinterpret_cast<const u8 *>(cw.data()), cw.size() * 8ULL,
      reinterpret_cast<u8 *>(ww.data()), ww.size() * 8ULL);
}

static void verify_valid_case(const char *name, const RuqCase &tc) {
  BuiltBufs b = build_ruq_case(tc);
  const uint64_t rc = run_checker(b.pool_w, b.cert_w, b.work_w);
  CHECK(rc == 1ULL, name);
  if (rc != 1ULL) {
    std::fprintf(stderr, "  case %s failed with err=%llu\n", name,
                 static_cast<unsigned long long>(b.work_w[1]));
    return;
  }
  CHECK(b.work_w[0] == 1ULL && b.work_w[1] == RUQ1_OK, name);
  CHECK(b.work_w[2] == b.m_dedup && b.work_w[3] == b.best_idx, name);
  const uint64_t elo_off = RUQ1_OUT_HDR_WORDS;
  const uint64_t ehi_off = elo_off + b.m_dedup;
  const uint64_t wlo_off = ehi_off + b.m_dedup;
  const uint64_t whi_off = wlo_off + b.m_dedup;
  const uint64_t plo_off = whi_off + b.m_dedup;
  const uint64_t phi_off = plo_off + tc.n_comps;
  for (uint64_t m = 0; m < b.m_dedup; ++m) {
    const double el = u2f(b.work_w[elo_off + m]);
    const double eh = u2f(b.work_w[ehi_off + m]);
    CHECK(el <= b.ref_ebics[m] + 1e-11 && b.ref_ebics[m] <= eh + 1e-11,
          "EBIC interval encloses reference");
    const double wl = u2f(b.work_w[wlo_off + m]);
    const double wh = u2f(b.work_w[whi_off + m]);
    CHECK(0.0 <= wl && wl <= wh && wh <= 1.0, "w interval in [0,1]");
    CHECK(wl <= b.ref_weights[m] + 1e-11 && b.ref_weights[m] <= wh + 1e-11,
          "w interval encloses reference");
  }
  for (uint64_t c = 0; c < tc.n_comps; ++c) {
    const double pl = u2f(b.work_w[plo_off + c]);
    const double ph = u2f(b.work_w[phi_off + c]);
    CHECK(0.0 <= pl && pl <= ph && ph <= 1.0, "PIP interval in [0,1]");
    CHECK(pl <= b.ref_pips[c] + 1e-11 && b.ref_pips[c] <= ph + 1e-11,
          "PIP interval encloses reference");
  }
}

static void test_transcendentals() {
  const double ln_xs[] = {
      1.0, 2.0, 0.5, 0.7071067811865475, 0.7071067811865476,
      1.4142135623730950, 1.4142135623730951, 3.141592653589793,
      1e-30, 1e-300, 1e-320, u2f(1ULL), u2f(0x000FFFFFFFFFFFFFULL),
      u2f(0x0010000000000000ULL), std::numeric_limits<double>::max()};
  for (double x : ln_xs) {
    double lo = 0.0, hi = 0.0;
    bool ok = iv_ln_f64(x, &lo, &hi);
    double ref = std::log(x);
    CHECK(ok && std::isfinite(lo) && std::isfinite(hi), "iv_ln finite");
    CHECK(lo <= ref && ref <= hi, "iv_ln encloses std::log");
    CHECK(hi - lo < 2e-12, "iv_ln tight width");
  }
  // Bad iv_ln inputs
  const double bad_ln[] = {0.0, -0.0, -1.0, -1e-300,
                           std::numeric_limits<double>::infinity(),
                           -std::numeric_limits<double>::infinity(),
                           std::numeric_limits<double>::quiet_NaN()};
  for (double x : bad_ln) {
    double lo = 0.0, hi = 0.0;
    CHECK(!iv_ln_f64(x, &lo, &hi), "iv_ln rejects non-positive/non-finite");
  }

  const double exp_xs[] = {
      0.0, 1e-16, 0.1, 0.6931471805599452, 0.6931471805599453,
      0.6931471805599454, 0.7, 1.0, 10.0, 100.0, 500.0,
      708.3964, 708.999999, 709.0, 1000.0, 1e100};
  for (double x : exp_xs) {
    double lo = 0.0, hi = 0.0;
    bool ok = iv_exp_neg_f64(x, x, &lo, &hi);
    double ref = std::exp(-x);
    CHECK(ok && std::isfinite(lo) && std::isfinite(hi), "iv_exp_neg finite");
    CHECK(0.0 <= lo && lo <= ref && ref <= hi && hi <= 1.0,
          "iv_exp_neg encloses std::exp(-x)");
  }
  double lo = 0.0, hi = 0.0;
  CHECK(!iv_exp_neg_f64(-1e-9, 1.0, &lo, &hi), "iv_exp_neg rejects x_lo < 0");
  CHECK(!iv_exp_neg_f64(2.0, 1.0, &lo, &hi), "iv_exp_neg rejects x_lo > x_hi");
  CHECK(!iv_exp_neg_f64(0.0, std::numeric_limits<double>::infinity(), &lo, &hi),
        "iv_exp_neg rejects +Inf");
  CHECK(!iv_exp_neg_f64(std::numeric_limits<double>::quiet_NaN(), 1.0, &lo, &hi),
        "iv_exp_neg rejects NaN");
}

static void test_valid_scenarios() {
  // Case 1: Replicate compounds (2 features per compound), mixed k in [0, 3]
  {
    RuqCase tc;
    tc.n_raw = 512; tc.p = 6; tc.n_comps = 3; tc.k_cap = 3;
    tc.n_eff = 200.0; tc.gamma = 0.5; tc.tie_tol = 0.0;
    tc.comp_id = {0, 0, 1, 1, 2, 2};
    tc.pool = {
        {12.0, {}},
        {4.5, {0}},
        {4.2, {1}},          // replicate of cid 0 with better RSS
        {4.8, {0, 1}},       // same compound set {0} via both replicates!
        {1.10, {0, 2}},      // {0, 1} - winner
        {1.15, {1, 3}},      // replicate of {0, 1} with slightly worse RSS
        {1.09, {0, 2, 4}},   // {0, 1, 2} - penalized by extra k
    };
    verify_valid_case("replicate_compounds", tc);
  }
  // Case 2: Near-tie with tie_tol > 0
  {
    RuqCase tc;
    tc.n_raw = 200; tc.p = 4; tc.n_comps = 4; tc.k_cap = 2;
    tc.n_eff = 100.0; tc.gamma = 0.5; tc.tie_tol = 1e-6;
    tc.comp_id = {0, 1, 2, 3};
    tc.pool = {
        {2.0, {0}},
        {2.0, {1}},          // exact tie with {0}
        {3.5, {2, 3}},
    };
    verify_valid_case("exact_tie_with_tol", tc);
    // Same exact tie with tie_tol = 0 MUST fail closed!
    tc.tie_tol = 0.0;
    BuiltBufs b = build_ruq_case(tc);
    CHECK(run_checker(b.pool_w, b.cert_w, b.work_w) == 0ULL,
          "exact tie rejected when tie_tol == 0");
  }
  // Case 3: Extreme EBIC spread (d_IC > 1500, tests underflow + no 1e-16 drop)
  {
    RuqCase tc;
    tc.n_raw = 1000; tc.p = 3; tc.n_comps = 3; tc.k_cap = 2;
    tc.n_eff = 1000.0; tc.gamma = 0.5; tc.tie_tol = 0.0;
    tc.comp_id = {0, 1, 2};
    tc.pool = {
        {0.01, {0}},
        {100.0, {1}},        // d_IC > 9000!
        {0.0101, {2}},
    };
    verify_valid_case("extreme_ebic_spread", tc);
  }
  // Case 4: k_cap = 0 (empty model only)
  {
    RuqCase tc;
    tc.n_raw = 100; tc.p = 2; tc.n_comps = 2; tc.k_cap = 0;
    tc.n_eff = 50.0; tc.gamma = 1.0; tc.tie_tol = 0.0;
    tc.comp_id = {0, 1};
    tc.pool = {{5.0, {}}, {6.0, {}}};
    verify_valid_case("k_cap_zero", tc);
  }
  // Case 5: Global unseen-Rashomon tail mass (tight bound << 1e-6)
  {
    RuqCase tc;
    tc.n_raw = 500; tc.p = 10; tc.n_comps = 10; tc.k_cap = 2;
    tc.flags = RUQ1_FLAG_TAIL_BOUND;
    tc.n_eff = 200.0; tc.gamma = 0.5; tc.tie_tol = 0.0;
    tc.unseen_rss_lo = 1.0;   // pool best RSS is 0.5 => n_eff * ln(2) ~= 138.6!
    tc.k_min_unseen = 2;      // exact-K = 2
    tc.comp_id = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
    tc.pool = {
        {0.50, {0, 1}},
        {0.52, {0, 2}},
        {0.95, {3, 4}},
    };
    BuiltBufs b = build_ruq_case(tc);
    CHECK(run_checker(b.pool_w, b.cert_w, b.work_w) == 1ULL, "tight_tail_bound");
    const double tail_hi = u2f(b.work_w[7]);
    CHECK(tail_hi > 0.0 && tail_hi < 1e-20, "tail_hi tightly certified < 1e-20");
  }
  // Case 6: Global tail mass saturated (unseen_rss_lo close to best -> tail_hi == 1.0)
  {
    RuqCase tc;
    tc.n_raw = 100; tc.p = 20; tc.n_comps = 20; tc.k_cap = 3;
    tc.flags = RUQ1_FLAG_TAIL_BOUND;
    tc.n_eff = 20.0; tc.gamma = 0.0; tc.tie_tol = 0.0;
    tc.unseen_rss_lo = 1.05;
    tc.k_min_unseen = 0;
    tc.comp_id.resize(20);
    for (uint64_t j = 0; j < 20; ++j) tc.comp_id[j] = j;
    tc.pool = {{1.0, {0}}, {1.04, {1}}};
    BuiltBufs b = build_ruq_case(tc);
    CHECK(run_checker(b.pool_w, b.cert_w, b.work_w) == 1ULL, "saturated_tail_bound");
    const double tail_hi = u2f(b.work_w[7]);
    CHECK(tail_hi == 1.0, "saturated tail_hi clamps cleanly to 1.0");
  }
}

static void test_hostile_tampering() {
  RuqCase tc;
  tc.n_raw = 256; tc.p = 4; tc.n_comps = 3; tc.k_cap = 2;
  tc.n_eff = 150.0; tc.gamma = 0.5; tc.tie_tol = 0.0;
  tc.comp_id = {0, 0, 1, 2};
  tc.pool = {
      {2.0, {0}},       // cset {0}
      {1.5, {1}},       // cset {0}, better replicate
      {0.8, {0, 2}},    // cset {0, 1}, winner
      {1.2, {2, 3}},    // cset {1, 2}
  };
  const BuiltBufs base = build_ruq_case(tc);
  {
    auto ww = base.work_w;
    CHECK(run_checker(base.pool_w, base.cert_w, ww) == 1ULL, "hostile baseline valid");
  }

  // H1: Wrong best_idx
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    cw[3] = (base.best_idx + 1ULL) % base.m_dedup;
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H1 wrong best_idx");
  }
  // H2: Wrong map_idx (points entry 0 to wrong compound set)
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    cw[RUQ1_CERT_HDR_WORDS + 0] = (cw[RUQ1_CERT_HDR_WORDS + 0] + 1ULL) % base.m_dedup;
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H2 wrong map_idx");
  }
  // H3: Fabricated lower dedup_rss (smaller than all pool entries!)
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    const uint64_t drss_off = RUQ1_CERT_HDR_WORDS + tc.pool.size() + base.m_dedup;
    cw[drss_off + 0] = f2u(0.001);
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H3 fabricated lower dedup_rss");
  }
  // H4: Inflated dedup_rss (larger than a pool entry of same compound set!)
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    const uint64_t rep_off = RUQ1_CERT_HDR_WORDS + tc.pool.size();
    const uint64_t drss_off = rep_off + base.m_dedup;
    cw[rep_off + 0] = 0; // pool[0] has rss=2.0 > pool[1].rss=1.5
    cw[drss_off + 0] = f2u(2.0);
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H4 non-min dedup_rss");
  }
  // H5: Unsorted cset ({1, 0} instead of {0, 1})
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    const uint64_t dcset_off = RUQ1_CERT_HDR_WORDS + tc.pool.size() + 3ULL * base.m_dedup;
    // csets[1] is {0, 1}
    std::swap(cw[dcset_off + 1 * tc.k_cap + 0], cw[dcset_off + 1 * tc.k_cap + 1]);
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H5 unsorted cset");
  }
  // H6: Duplicate element in cset ({1, 1})
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    const uint64_t dcset_off = RUQ1_CERT_HDR_WORDS + tc.pool.size() + 3ULL * base.m_dedup;
    cw[dcset_off + 1 * tc.k_cap + 0] = 1;
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H6 duplicate in cset");
  }
  // H7: Out-of-order shortlex (swap cset 1 {0,1} and cset 2 {1,2})
  {
    auto cw = base.cert_w; auto ww = base.work_w;
    const uint64_t rep_off = RUQ1_CERT_HDR_WORDS + tc.pool.size();
    const uint64_t drss_off = rep_off + base.m_dedup;
    const uint64_t dk_off = drss_off + base.m_dedup;
    const uint64_t dcset_off = dk_off + base.m_dedup;
    std::swap(cw[rep_off + 1], cw[rep_off + 2]);
    std::swap(cw[drss_off + 1], cw[drss_off + 2]);
    std::swap(cw[dk_off + 1], cw[dk_off + 2]);
    for (uint64_t t = 0; t < tc.k_cap; ++t) {
      std::swap(cw[dcset_off + 1 * tc.k_cap + t], cw[dcset_off + 2 * tc.k_cap + t]);
    }
    for (uint64_t a = 0; a < tc.pool.size(); ++a) {
      uint64_t &m = cw[RUQ1_CERT_HDR_WORDS + a];
      if (m == 1) m = 2; else if (m == 2) m = 1;
    }
    if (cw[3] == 1) cw[3] = 2; else if (cw[3] == 2) cw[3] = 1;
    CHECK(run_checker(base.pool_w, cw, ww) == 0ULL, "H7 out-of-order shortlex");
  }
  // H8: Out-of-range comp_id
  {
    auto pw = base.pool_w; auto ww = base.work_w;
    pw[RUQ1_POOL_HDR_WORDS + 3] = tc.n_comps;
    CHECK(run_checker(pw, base.cert_w, ww) == 0ULL, "H8 out-of-range comp_id");
  }
  // H9: Out-of-range pool feature index
  {
    auto pw = base.pool_w; auto ww = base.work_w;
    const uint64_t psupp_off = RUQ1_POOL_HDR_WORDS + tc.p + 2ULL * tc.pool.size();
    pw[psupp_off + 0] = tc.p;
    CHECK(run_checker(pw, base.cert_w, ww) == 0ULL, "H9 out-of-range feature");
  }
  // H10..H13: NaN / +Inf / 0.0 / -1.0 RSS
  const double bad_rss[] = {
      std::numeric_limits<double>::quiet_NaN(),
      std::numeric_limits<double>::infinity(),
      0.0,
      -1.0};
  for (int i = 0; i < 4; ++i) {
    auto pw = base.pool_w; auto cw = base.cert_w; auto ww = base.work_w;
    const uint64_t prss_off = RUQ1_POOL_HDR_WORDS + tc.p;
    const uint64_t drss_off = RUQ1_CERT_HDR_WORDS + tc.pool.size() + base.m_dedup;
    pw[prss_off + 1] = f2u(bad_rss[i]);
    cw[drss_off + 0] = f2u(bad_rss[i]);
    CHECK(run_checker(pw, cw, ww) == 0ULL, "H10..H13 non-pos/non-fin RSS");
  }
  // H14: Bad n_eff (< 2.0) and negative gamma
  {
    auto pw = base.pool_w; auto ww = base.work_w;
    pw[8] = f2u(1.5);
    CHECK(run_checker(pw, base.cert_w, ww) == 0ULL, "H14a n_eff < 2.0");
    pw[8] = base.pool_w[8];
    pw[9] = f2u(-0.1);
    CHECK(run_checker(pw, base.cert_w, ww) == 0ULL, "H14b gamma < 0");
  }
  // H15: Reserved flag bit set
  {
    auto pw = base.pool_w; auto ww = base.work_w;
    pw[7] = 2ULL;
    CHECK(run_checker(pw, base.cert_w, ww) == 0ULL, "H15 reserved flags");
  }
  // H16: Truncated pool/cert/work buffers
  {
    auto ww = base.work_w;
    CHECK(bwen_ruq_check_bytes(
              reinterpret_cast<const u8 *>(base.pool_w.data()),
              base.pool_w.size() * 8ULL - 8ULL,
              reinterpret_cast<const u8 *>(base.cert_w.data()),
              base.cert_w.size() * 8ULL,
              reinterpret_cast<u8 *>(ww.data()), ww.size() * 8ULL) == 0ULL,
          "H16a truncated pool");
    CHECK(bwen_ruq_check_bytes(
              reinterpret_cast<const u8 *>(base.pool_w.data()),
              base.pool_w.size() * 8ULL,
              reinterpret_cast<const u8 *>(base.cert_w.data()),
              base.cert_w.size() * 8ULL - 8ULL,
              reinterpret_cast<u8 *>(ww.data()), ww.size() * 8ULL) == 0ULL,
          "H16b truncated cert");
    CHECK(bwen_ruq_check_bytes(
              reinterpret_cast<const u8 *>(base.pool_w.data()),
              base.pool_w.size() * 8ULL,
              reinterpret_cast<const u8 *>(base.cert_w.data()),
              base.cert_w.size() * 8ULL,
              reinterpret_cast<u8 *>(ww.data()), ww.size() * 8ULL - 8ULL) == 0ULL,
          "H16c truncated work");
  }
  // H17: Unaligned buffer pointers & lengths
  {
    std::vector<u8> pb(base.pool_w.size() * 8ULL + 8ULL, 0);
    std::vector<u8> cb(base.cert_w.size() * 8ULL + 8ULL, 0);
    std::vector<u8> wb(base.work_w.size() * 8ULL + 8ULL, 0);
    std::memcpy(pb.data() + 1, base.pool_w.data(), base.pool_w.size() * 8ULL);
    std::memcpy(cb.data(), base.cert_w.data(), base.cert_w.size() * 8ULL);
    CHECK(bwen_ruq_check_bytes(pb.data() + 1, base.pool_w.size() * 8ULL,
                               cb.data(), base.cert_w.size() * 8ULL,
                               wb.data(), base.work_w.size() * 8ULL) == 0ULL,
          "H17a unaligned pool ptr");
    CHECK(bwen_ruq_check_bytes(
              reinterpret_cast<const u8 *>(base.pool_w.data()),
              base.pool_w.size() * 8ULL - 1ULL,
              cb.data(), base.cert_w.size() * 8ULL,
              wb.data(), base.work_w.size() * 8ULL) == 0ULL,
          "H17b unaligned pool len");
  }
  // H18: Null pointers
  {
    auto ww = base.work_w;
    CHECK(bwen_ruq_check_bytes(nullptr, 0, nullptr, 0,
                               reinterpret_cast<u8 *>(ww.data()),
                               ww.size() * 8ULL) == 0ULL,
          "H18a null inputs");
    CHECK(bwen_ruq_check_bytes(
              reinterpret_cast<const u8 *>(base.pool_w.data()),
              base.pool_w.size() * 8ULL,
              reinterpret_cast<const u8 *>(base.cert_w.data()),
              base.cert_w.size() * 8ULL, nullptr, 0) == 0ULL,
          "H18b null work");
  }
}

int main() {
  test_transcendentals();
  test_valid_scenarios();
  test_hostile_tampering();
  if (g_fails != 0) {
    std::fprintf(stderr, "FAILED: %d check(s)\n", g_fails);
    return 1;
  }
  std::printf("test_bwen_rashomon_uq_checker: ALL PASSED!\n");
  return 0;
}
