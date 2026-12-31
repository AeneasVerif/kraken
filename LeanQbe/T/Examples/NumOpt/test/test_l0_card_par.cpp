/*
 * test_l0_card_par.cpp - ASan + UBSan + TSan + -O3 -Werror test suite for
 * bwen_l0_card_par.h (Multi-Core Stage-1 Parallel BnB + 2-Phase Parallel Stage-2
 * Verified L0C1 Proof-Forest Verifier).
 */
#include "bwen_l0_card_par.h"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace {

struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed) {}
  uint64_t next_u64() {
    uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
  }
  double u01() {
    return (static_cast<double>(next_u64() >> 11) + 0.5) * (1.0 / 9007199254740992.0);
  }
  double normal() {
    double a = u01(), b = u01();
    return std::sqrt(-2.0 * std::log(a)) * std::cos(6.28318530717958647692 * b);
  }
};

static void wr_u64(uint8_t *b, size_t off, uint64_t v) { std::memcpy(b + off, &v, 8); }
static void wr_f64(uint8_t *b, size_t off, double v) { std::memcpy(b + off, &v, 8); }
static uint64_t rd_u64(const uint8_t *b, size_t off) {
  uint64_t v = 0ULL;
  std::memcpy(&v, b + off, 8);
  return v;
}

struct ProbSpec {
  std::string name;
  uint64_t n = 0ULL, p = 0ULL, K = 0ULL, M = 1ULL;
  bool exact_k = false;
  bool comp_distinct = false;
  bool min_effect = false;
  double delta_min = 0.0;
  double tol = 1e-6;
  bool enable_rins = false;
  bool enable_obbt = false;
  std::vector<double> X, y, lam_pos, lam_neg, rho, lo, hi, lam0;
  std::vector<uint32_t> comp_id;
};

static std::vector<uint8_t> build_bwn1(const ProbSpec &ps) {
  uint64_t sz = l0c1_prob_bytes_size(ps.n, ps.p, 0ULL);
  std::vector<uint8_t> buf(static_cast<size_t>(sz), 0u);
  wr_u64(buf.data(), 0, L0C1_BWN1_MAGIC);
  wr_u64(buf.data(), 8, L0C1_BWN1_VERSION);
  wr_u64(buf.data(), 16, ps.n);
  wr_u64(buf.data(), 24, ps.p);
  wr_u64(buf.data(), 32, 0ULL);
  wr_u64(buf.data(), 40, 0ULL);
  wr_u64(buf.data(), 48, 0ULL);
  wr_u64(buf.data(), 56, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  auto cp = [&](const std::vector<double> &v) {
    std::memcpy(buf.data() + off, v.data(), v.size() * 8ULL);
    off += v.size() * 8ULL;
  };
  cp(ps.X); cp(ps.y); cp(ps.lam_pos); cp(ps.lam_neg); cp(ps.rho); cp(ps.lo); cp(ps.hi);
  return buf;
}

static std::vector<uint8_t> build_cfg(const ProbSpec &ps) {
  uint64_t flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL |
                   L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
                   L0_CARD_FAST_FLAG_EMIT_L0C1 | L0_CARD_FAST_FLAG_EL0PS1 |
                   L0_CARD_FAST_FLAG_EL0PS2 | L0_CARD_FAST_FLAG_EL0PS4;
  if (ps.exact_k) flags |= L0_CARD_FAST_FLAG_EXACT_K;
  if (ps.comp_distinct) flags |= L0_CARD_FAST_FLAG_COMP_DISTINCT;
  if (ps.min_effect) flags |= L0_CARD_FAST_FLAG_MIN_EFFECT;
  size_t p = static_cast<size_t>(ps.p);
  size_t sz = 56ULL + p * 8ULL +
              (ps.comp_distinct ? static_cast<size_t>(l0c1_align8(ps.p * 4ULL)) : 0ULL);
  std::vector<uint8_t> cfg(sz, 0u);
  wr_f64(cfg.data(), 0, ps.tol);
  wr_u64(cfg.data(), 8, 200000ULL);
  wr_u64(cfg.data(), 16, flags);
  wr_u64(cfg.data(), 24, ps.K);
  wr_u64(cfg.data(), 32, ps.M);
  wr_u64(cfg.data(), 40, 15000000ULL);
  wr_f64(cfg.data(), 48, ps.min_effect ? ps.delta_min : 0.0);
  std::memcpy(cfg.data() + 56ULL, ps.lam0.data(), p * 8ULL);
  if (ps.comp_distinct) {
    std::memcpy(cfg.data() + 56ULL + p * 8ULL, ps.comp_id.data(), p * 4ULL);
  }
  return cfg;
}

struct OracleSol {
  double obj;
  std::vector<uint32_t> supp;
};

static double eval_support_exact(const ProbSpec &ps, const std::vector<uint32_t> &supp,
                                 bool &feasible) {
  const uint64_t n = ps.n;
  const size_t m = supp.size();
  feasible = true;
  if (ps.comp_distinct && m > 1) {
    for (size_t a = 0; a < m; ++a) {
      for (size_t b = a + 1; b < m; ++b) {
        if (ps.comp_id[supp[a]] == ps.comp_id[supp[b]]) {
          feasible = false;
          return 1e300;
        }
      }
    }
  }
  if (m == 0) {
    double y2 = 0.0;
    for (uint64_t i = 0; i < n; ++i) y2 += ps.y[i] * ps.y[i];
    return 0.5 * y2;
  }
  std::vector<double> G(m * m, 0.0), b(m, 0.0), x(m, 0.0);
  for (size_t a = 0; a < m; ++a) {
    const double *xa = ps.X.data() + supp[a] * n;
    for (uint64_t i = 0; i < n; ++i) b[a] += xa[i] * ps.y[i];
    for (size_t c = a; c < m; ++c) {
      const double *xc = ps.X.data() + supp[c] * n;
      double d = 0.0;
      for (uint64_t i = 0; i < n; ++i) d += xa[i] * xc[i];
      G[a * m + c] = d;
      G[c * m + a] = d;
    }
  }
  int n_signs = ps.min_effect ? (1 << m) : 1;
  double best_obj = 1e300;
  bool any_feas = false;
  for (int mask = 0; mask < n_signs; ++mask) {
    std::vector<double> lo_m(m), hi_m(m);
    bool sm_ok = true;
    for (size_t a = 0; a < m; ++a) {
      uint32_t j = supp[a];
      if (!ps.min_effect) {
        lo_m[a] = ps.lo[j];
        hi_m[a] = ps.hi[j];
      } else if ((mask >> a) & 1) {
        lo_m[a] = std::max(ps.lo[j], ps.delta_min);
        hi_m[a] = ps.hi[j];
      } else {
        lo_m[a] = ps.lo[j];
        hi_m[a] = std::min(ps.hi[j], -ps.delta_min);
      }
      if (lo_m[a] > hi_m[a]) {
        sm_ok = false;
        break;
      }
    }
    if (!sm_ok) continue;
    for (size_t a = 0; a < m; ++a) {
      if (lo_m[a] > 0.0) x[a] = lo_m[a];
      else if (hi_m[a] < 0.0) x[a] = hi_m[a];
      else x[a] = 0.0;
    }
    for (int it = 0; it < 1500; ++it) {
      double md = 0.0;
      for (size_t a = 0; a < m; ++a) {
        uint32_t j = supp[a];
        double diag = G[a * m + a] + ps.rho[j];
        if (diag <= 1e-18) continue;
        double g = b[a];
        for (size_t c = 0; c < m; ++c) {
          if (c != a) g -= G[a * m + c] * x[c];
        }
        double nx = 0.0;
        if (g > ps.lam_pos[j]) nx = (g - ps.lam_pos[j]) / diag;
        else if (g < -ps.lam_neg[j]) nx = (g + ps.lam_neg[j]) / diag;
        if (nx < lo_m[a]) nx = lo_m[a];
        if (nx > hi_m[a]) nx = hi_m[a];
        double d = std::fabs(nx - x[a]);
        if (d > md) md = d;
        x[a] = nx;
      }
      if (md < 1e-13) break;
    }
    bool ok_nz = true;
    for (size_t a = 0; a < m; ++a) {
      if (ps.min_effect && std::fabs(x[a]) < ps.delta_min - 1e-12) ok_nz = false;
      if (ps.exact_k && ps.lo[supp[a]] == 0.0 && ps.hi[supp[a]] == 0.0) ok_nz = false;
    }
    if (!ok_nz) continue;
    double r2 = 0.0;
    for (uint64_t i = 0; i < n; ++i) {
      double ri = ps.y[i];
      for (size_t a = 0; a < m; ++a) ri -= ps.X[supp[a] * n + i] * x[a];
      r2 += ri * ri;
    }
    double pen = 0.0;
    for (size_t a = 0; a < m; ++a) {
      uint32_t j = supp[a];
      double v = x[a];
      pen += (v > 0.0 ? ps.lam_pos[j] * v : ps.lam_neg[j] * (-v)) + 0.5 * ps.rho[j] * v * v;
      if (v != 0.0 || ps.exact_k || ps.min_effect) pen += ps.lam0[j];
    }
    double obj = 0.5 * r2 + pen;
    if (obj < best_obj) {
      best_obj = obj;
      any_feas = true;
    }
  }
  feasible = any_feas;
  return best_obj;
}

static std::vector<OracleSol> solve_brute_force(const ProbSpec &ps) {
  std::vector<OracleSol> all;
  std::vector<uint32_t> cur;
  auto dfs = [&](auto &&self, uint32_t start) -> void {
    if ((!ps.exact_k && cur.size() <= ps.K) || (ps.exact_k && cur.size() == ps.K)) {
      bool feas = false;
      double obj = eval_support_exact(ps, cur, feas);
      if (feas) all.push_back({obj, cur});
    }
    if (cur.size() == ps.K) return;
    for (uint32_t j = start; j < ps.p; ++j) {
      cur.push_back(j);
      self(self, j + 1u);
      cur.pop_back();
    }
  };
  dfs(dfs, 0u);
  std::sort(all.begin(), all.end(),
            [](const OracleSol &a, const OracleSol &b) { return a.obj < b.obj; });
  if (all.size() > ps.M) all.resize(static_cast<size_t>(ps.M));
  return all;
}

static ProbSpec make_problem(const std::string &name, uint64_t n, uint64_t p, uint64_t K,
                             uint64_t M, bool exact_k, bool comp_d, bool min_eff, double dmin,
                             double rho_val, bool nonneg, double lo_v, double hi_v,
                             double lam0_val, uint64_t seed, bool obbt = false,
                             bool rins = false) {
  Rng rng(seed);
  ProbSpec ps;
  ps.name = name; ps.n = n; ps.p = p; ps.K = K; ps.M = M;
  ps.exact_k = exact_k; ps.comp_distinct = comp_d; ps.min_effect = min_eff;
  ps.delta_min = dmin; ps.enable_obbt = obbt; ps.enable_rins = rins;
  ps.X.resize(n * p);
  ps.y.assign(n, 0.0);
  ps.lam_pos.assign(p, 0.0);
  ps.lam_neg.assign(p, 0.0);
  ps.rho.assign(p, rho_val);
  ps.lo.assign(p, nonneg ? 0.0 : lo_v);
  ps.hi.assign(p, hi_v);
  ps.lam0.assign(p, lam0_val);
  if (comp_d) {
    ps.comp_id.resize(p);
    for (uint64_t j = 0; j < p; ++j) ps.comp_id[j] = static_cast<uint32_t>(j / 3ULL);
  }
  std::vector<double> prev(n, 0.0);
  for (uint64_t j = 0; j < p; ++j) {
    double n2 = 0.0;
    for (uint64_t i = 0; i < n; ++i) {
      double v = nonneg ? (std::fabs(rng.normal()) + 0.05) : rng.normal();
      if (j > 0) v = 0.80 * prev[i] + 0.60 * v;
      if (nonneg && v < 0.0) v = 0.0;
      ps.X[j * n + i] = v;
      prev[i] = v;
      n2 += v * v;
    }
    double inv = 1.0 / std::sqrt(std::max(1e-18, n2));
    for (uint64_t i = 0; i < n; ++i) ps.X[j * n + i] *= inv;
  }
  for (uint64_t t = 0; t < K; ++t) {
    uint64_t j = (t * (p / std::max<uint64_t>(1ULL, K)) + 1ULL) % p;
    double amp = nonneg ? (1.2 + 0.5 * t) : (((t & 1ULL) ? -1.0 : 1.0) * (1.2 + 0.4 * t));
    for (uint64_t i = 0; i < n; ++i) ps.y[i] += amp * ps.X[j * n + i];
  }
  for (uint64_t i = 0; i < n; ++i) ps.y[i] += 0.25 * rng.normal();
  return ps;
}

static int g_failures = 0;
static std::atomic<uint64_t> g_cb_calls{0ULL};

static u64 counting_check_cb(const u8 *prob_buf, u64 plen, const u8 *cert_buf, u64 clen, u8 *work,
                             u64 wlen) {
  g_cb_calls.fetch_add(1ULL, std::memory_order_relaxed);
  return bwen_l0_card_check_bytes(prob_buf, plen, cert_buf, clen, work, wlen);
}

static void check_cond(bool ok, const char *msg) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", msg);
    ++g_failures;
  }
}

/* Locate word offset of the k-th L0C1_OP_FRONTIER_DEFER in a valid L0C1 cert stream. */
static bool find_defer_word_offset(uint64_t n, uint64_t p, const std::vector<uint8_t> &cert,
                                   size_t which, size_t &off_w_out) {
  if (cert.size() < 64ULL || (cert.size() & 7ULL) != 0ULL) return false;
  const u64 *cw = reinterpret_cast<const u64 *>(cert.data());
  const u64 clen_w = static_cast<u64>(cert.size()) / 8ULL;
  const u64 flags = cw[3ULL];
  const u64 n_events = cw[7ULL];
  const bool comp_d = (flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  const bool is_init = (flags & L0C1_FLAG_SHARD_INIT) != 0ULL;
  const u64 n_aw = l0c1_align8(p) >> 3ULL;
  u64 pos = L0C1_HDR_WORDS + p + (comp_d ? p : 0ULL) + (is_init ? (1ULL + n_aw) : 0ULL);
  size_t found = 0;
  for (u64 ev = 0ULL; ev < n_events && pos < clen_w; ++ev) {
    u64 tag_pos = pos;
    u64 tag = cw[pos++];
    if (tag == L0C1_OP_SPARSE_BETA) {
      pos += 1ULL + 2ULL * cw[pos];
    } else if (tag == L0C1_OP_BRANCH) {
      pos += 1ULL;
    } else if (tag == L0C1_OP_SOS1_BRANCH || tag == L0C1_OP_SOS1_SPLIT) {
      pos += 2ULL + cw[pos + 1ULL];
    } else if (tag == L0C1_OP_SOS1_SINGLETON) {
      pos += 2ULL;
    } else if (tag == L0C1_OP_INFEAS || tag == L0C1_OP_COLLAPSE0 || tag == L0C1_OP_COLLAPSE1) {
      /* 0 words */
    } else if (tag == L0C1_OP_DUAL_PRUNE || tag == L0C1_OP_CLOSE_LEAF) {
      pos += 1ULL + n;
    } else if (tag == L0C1_OP_SCREEN) {
      pos += 2ULL + cw[pos + 1ULL] + n;
    } else if (tag == L0C1_OP_RESCREEN_MU) {
      pos += 2ULL + cw[pos + 1ULL];
    } else if (tag == L0C1_OP_MULTICUT_PRUNE) {
      u64 T = cw[pos + 1ULL];
      pos += 2ULL + T + T * n;
    } else if (tag == L0C1_OP_MULTICUT_SCREEN) {
      u64 T = cw[pos + 1ULL], nf = cw[pos + 2ULL];
      pos += 3ULL + T + nf + T * n;
    } else if (tag == L0C1_OP_OBBT_TIGHTEN) {
      u64 mode = cw[pos];
      if (mode == L0C1_OBBT_DUAL_KKT) {
        if (pos + 3ULL > clen_w) return false;
        u64 nk = cw[pos + 2ULL];
        pos += 3ULL + n + 2ULL * nk;
      } else {
        pos += 2ULL + ((mode == L0C1_OBBT_DUAL_XJ) ? n : 0ULL);
      }
    } else if (tag == L0C1_OP_FRONTIER_DEFER) {
      if (found == which) {
        off_w_out = static_cast<size_t>(tag_pos);
        return true;
      }
      ++found;
      pos += 2ULL + n_aw;
    } else {
      return false;
    }
  }
  return false;
}

static void run_oracle_suite() {
  std::vector<ProbSpec> specs;
  specs.push_back(make_problem("PureBSS_rho0_box", 40, 14, 3, 1, false, false, false, 0.0, 0.0,
                               false, -10.0, 10.0, 0.0, 101ULL));
  specs.push_back(make_problem("Ridge_1e-4_exactK", 40, 14, 3, 1, true, false, false, 0.0, 1e-4,
                               false, -1e300, 1e300, 0.01, 102ULL));
  specs.push_back(make_problem("TopM5_CompDistinct", 45, 15, 3, 5, false, true, false, 0.0, 1e-4,
                               true, 0.0, 1e300, 0.0, 103ULL));
  specs.push_back(make_problem("MinEffect_exactK", 40, 13, 3, 1, true, false, true, 0.5, 1e-4,
                               false, -10.0, 10.0, 0.0, 104ULL));
  specs.push_back(make_problem("AsymBox_RINS", 40, 14, 3, 1, false, false, false, 0.0, 1e-4, false,
                               -1.5, 2.5, 0.02, 105ULL, false, true));
  specs.push_back(make_problem("Nonneg_OBBT_RINS", 45, 14, 3, 1, false, false, false, 0.0, 0.0,
                               true, 0.0, 15.0, 0.0, 106ULL, true, true));

  const uint32_t worker_counts[4] = {1u, 4u, 8u, 16u};

  for (const auto &ps : specs) {
    auto pbuf = build_bwn1(ps);
    auto cfg = build_cfg(ps);
    auto oracle = solve_brute_force(ps);
    check_cond(!oracle.empty(), "oracle non-empty");
    double oracle_best = oracle[0].obj;
    double oracle_cut = oracle.back().obj;

    for (uint32_t W : worker_counts) {
      BwenParL0Config pcfg;
      pcfg.num_workers = W;
      pcfg.frontier_target = (W == 1u) ? 0ULL : std::max<uint64_t>(4ULL * W, 8ULL);
      pcfg.node_split_thr = 8ULL;
      pcfg.enable_emit = true;
      pcfg.enable_rins = ps.enable_rins;
      pcfg.enable_obbt = ps.enable_obbt;
      pcfg.numa_replicate_X = (W == 8u);
      pcfg.pin_threads = false;

      BwenParL0Result res;
      uint64_t rc1 =
          bwen_l0_card_par_solve(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(), pcfg, res);
      char msg[256];
      std::snprintf(msg, sizeof(msg), "[%s W=%u] Stage-1 certified (err=%llu)", ps.name.c_str(), W,
                    (unsigned long long)res.err_code);
      check_cond(rc1 == 1ULL && res.certified == 1ULL, msg);

      double tol_chk = ps.tol * std::max(1.0, std::fabs(oracle_best)) + 1e-5;
      std::snprintf(msg, sizeof(msg), "[%s W=%u] best_P_hi=%.8g vs oracle=%.8g", ps.name.c_str(),
                    W, res.best_P_hi, oracle_best);
      check_cond(std::fabs(res.best_P_hi - oracle_best) <= tol_chk, msg);
      check_cond(res.min_D_lo <= oracle_best + 1e-7, "Stage-1 min_D_lo sound");

      if (ps.M > 1ULL) {
        check_cond(res.pool_len == oracle.size(), "Top-M pool_len matches oracle");
        double tol_cut = ps.tol * std::max(1.0, std::fabs(oracle_cut)) + 1e-4;
        check_cond(std::fabs(res.cutoff_P_hi - oracle_cut) <= tol_cut,
                   "Top-M cutoff matches oracle");
      }

      /* Verify through pluggable verified Stage-2 callback */
      g_cb_calls.store(0ULL, std::memory_order_relaxed);
      BwenParL0C1VerifyResult vres;
      uint64_t rc2 = bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), res.forest, W, vres,
                                                    &counting_check_cb);
      std::snprintf(msg, sizeof(msg), "[%s W=%u] Stage-2 verify (rc=%llu err=%llu shards=%llu)",
                    ps.name.c_str(), W, (unsigned long long)rc2, (unsigned long long)vres.err_code,
                    (unsigned long long)res.total_shards);
      check_cond(rc2 == 1ULL && vres.certified == 1ULL && vres.shards_needed_resolve == 0ULL, msg);
      check_cond(g_cb_calls.load(std::memory_order_relaxed) == 1ULL + res.forest.shard_certs.size(),
                 "Pluggable check_fn called exactly 1 + S times");
      check_cond(vres.min_D_lo <= oracle_best + 1e-7, "Stage-2 min_D_lo sound");
    }
    std::printf("  [PASS] Oracle parity + Stage-2 verify: %-20s (oracle=%.6f, W in {1,4,8,16})\n",
                ps.name.c_str(), oracle_best);
  }
}

static void run_straggler_resplit_and_hostile_suite() {
  ProbSpec ps = make_problem("Hard_Resplit_p38_K4_M3", 60, 38, 4, 3, false, false, false, 0.0,
                             1e-4, false, -10.0, 10.0, 0.0, 777ULL);
  ps.tol = 1e-5;
  auto pbuf = build_bwn1(ps);
  auto cfg = build_cfg(ps);

  BwenParL0Config cfg1t;
  cfg1t.num_workers = 1u;
  cfg1t.enable_emit = true;
  cfg1t.pin_threads = false;
  BwenParL0Result res1t;
  check_cond(
      bwen_l0_card_par_solve(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(), cfg1t, res1t) ==
          1ULL,
      "Hard_Resplit 1T certified");

  BwenParL0Config cfg8t;
  cfg8t.num_workers = 8u;
  cfg8t.frontier_target = 6ULL;
  cfg8t.node_split_thr = 8ULL;
  cfg8t.enable_emit = true;
  cfg8t.pin_threads = false;
  BwenParL0Result res8t;
  check_cond(
      bwen_l0_card_par_solve(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(), cfg8t, res8t) ==
          1ULL,
      "Hard_Resplit 8T certified");

  check_cond(std::fabs(res8t.best_P_hi - res1t.best_P_hi) <= 1e-4 * std::max(1.0, res1t.best_P_hi),
             "Hard_Resplit 8T matches 1T best_P_hi");
  check_cond(res8t.resplit_events > 0ULL && res8t.resplit_shards_created > 0ULL,
             "Straggler re-split triggered at node_split_thr=8");

  BwenParL0C1VerifyResult vres;
  uint64_t rc_good =
      bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), res8t.forest, 8u, vres);
  check_cond(rc_good == 1ULL && vres.certified == 1ULL && vres.max_resplit_depth >= 2ULL &&
                 vres.shards_needed_resolve == 0ULL,
             "Straggler re-split forest verifies 100% with max_resplit_depth >= 2");
  std::printf("  [PASS] Straggler re-split stress (nodes=%llu, init=%llu -> total=%llu, "
              "resplits=%llu, depth=%llu)\n",
              (unsigned long long)res8t.total_nodes, (unsigned long long)res8t.initial_shards,
              (unsigned long long)res8t.total_shards, (unsigned long long)res8t.resplit_events,
              (unsigned long long)vres.max_resplit_depth);

  /* ============================================================================
   * HOSTILE FOREST REJECTION SUITE (14/14 ATTACKS MUST RETURN rc == 0!)
   * ============================================================================ */
  const BwenParL0C1Forest &good = res8t.forest;
  check_cond(good.shard_certs.size() >= 4, "good forest has >= 4 shards");

  /* 1a: Missing frontier shard */
  {
    BwenParL0C1Forest bad = good;
    bad.shard_certs.pop_back();
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 1a: Missing frontier shard rejected");
  }
  /* 1b: Empty/truncated shard buffer */
  {
    BwenParL0C1Forest bad = good;
    bad.shard_certs[0].clear();
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 1b: Truncated frontier shard rejected");
  }
  /* 2a: Duplicate frontier shard ID in T_root */
  {
    BwenParL0C1Forest bad = good;
    size_t d0 = 0, d1 = 0;
    check_cond(find_defer_word_offset(ps.n, ps.p, bad.root_cert, 0, d0) &&
                   find_defer_word_offset(ps.n, ps.p, bad.root_cert, 1, d1),
               "Located two DEFER ops in T_root");
    uint64_t *rw = reinterpret_cast<uint64_t *>(bad.root_cert.data());
    rw[d1 + 1] = rw[d0 + 1];
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 2a: Duplicate frontier shard ID rejected");
  }
  /* 2b: Cyclic defer (shard defers back to itself) */
  {
    BwenParL0C1Forest bad = good;
    bool mutated = false;
    for (size_t s = 0; s < bad.shard_certs.size(); ++s) {
      size_t d0 = 0;
      if (find_defer_word_offset(ps.n, ps.p, bad.shard_certs[s], 0, d0)) {
        uint64_t *sw = reinterpret_cast<uint64_t *>(bad.shard_certs[s].data());
        sw[d0 + 1] = s + 1ULL;
        mutated = true;
        break;
      }
    }
    check_cond(mutated, "Mutated shard defer into self-cycle");
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 2b: Cyclic defer rejected");
  }
  /* 2c: Extra orphan shard appended */
  {
    BwenParL0C1Forest bad = good;
    bad.shard_certs.push_back(good.shard_certs[0]);
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 2c: Orphan shard rejected");
  }
  /* 3a: Corrupted shard SHARD_INIT assignment (flip 1 coordinate) */
  {
    BwenParL0C1Forest bad = good;
    size_t ass_off = static_cast<size_t>((L0C1_HDR_WORDS + ps.p + 1ULL) * 8ULL);
    bad.shard_certs[0][ass_off] =
        (bad.shard_certs[0][ass_off] == L0C1_FIXED0) ? L0C1_UNDEC : L0C1_FIXED0;
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 3a: Corrupted shard init_assign rejected");
  }
  /* 3b: Corrupted T_root OP_FRONTIER_DEFER verbatim assign byte */
  {
    BwenParL0C1Forest bad = good;
    size_t d0 = 0;
    check_cond(find_defer_word_offset(ps.n, ps.p, bad.root_cert, 0, d0), "Found root DEFER 0");
    bad.root_cert[(d0 + 3) * 8] ^= 1u;
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 3b: Corrupted T_root defer assign rejected");
  }
  /* 3c: Corrupted T_root OP_FRONTIER_DEFER mm mask */
  {
    BwenParL0C1Forest bad = good;
    size_t d0 = 0;
    check_cond(find_defer_word_offset(ps.n, ps.p, bad.root_cert, 0, d0), "Found root DEFER 0");
    uint64_t *rw = reinterpret_cast<uint64_t *>(bad.root_cert.data());
    rw[d0 + 2] ^= 1ULL;
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 3c: Corrupted T_root defer mm mask rejected");
  }
  /* 3d: Non-zero padding byte in SHARD_INIT [p..stride-1] (p=38, stride=40 => byte 39) */
  {
    BwenParL0C1Forest bad = good;
    size_t pad_off = static_cast<size_t>((L0C1_HDR_WORDS + ps.p + 1ULL) * 8ULL + ps.p);
    bad.shard_certs[0][pad_off] = 1u;
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 3d: Non-zero SHARD_INIT padding rejected");
  }
  /* 4a: Inflated claimed_cutoff_P_hi */
  {
    BwenParL0C1Forest bad = good;
    bad.claimed_cutoff_P_hi = good.claimed_cutoff_P_hi + 1.0;
    bad.has_claimed_cutoff = true;
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 4a: Inflated claimed_cutoff_P_hi rejected");
  }
  /* 4b: Mismatched P_final between T_root and shard T_1 (perturb 1st beta value in T_1) */
  {
    BwenParL0C1Forest bad = good;
    size_t n_aw = static_cast<size_t>(l0c1_align8(ps.p) >> 3ULL);
    size_t ev0 = static_cast<size_t>(L0C1_HDR_WORDS + ps.p + 1ULL) + n_aw;
    uint64_t *sw = reinterpret_cast<uint64_t *>(bad.shard_certs[0].data());
    check_cond(sw[ev0] == L0C1_OP_SPARSE_BETA && sw[ev0 + 1] >= 1ULL,
               "Located leading OP_SPARSE_BETA in shard 1");
    double bv = 0.0;
    std::memcpy(&bv, &sw[ev0 + 3], 8);
    bv += 0.25;
    std::memcpy(&sw[ev0 + 3], &bv, 8);
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 4b: Mismatched shard P_final pool rejected");
  }
  /* 4c: Header config mismatch (tamper tol word[2] in shard T_1) */
  {
    BwenParL0C1Forest bad = good;
    double bad_tol = 1.0;
    wr_f64(bad.shard_certs[0].data(), 16, bad_tol);
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 4c: Header tol mismatch rejected");
  }
  /* 5a: Unclosed subtree shard (exits with sp == 1 > 0) */
  {
    BwenParL0C1Forest bad = good;
    size_t n_aw = static_cast<size_t>(l0c1_align8(ps.p) >> 3ULL);
    size_t hdr_bytes = (L0C1_HDR_WORDS + ps.p + 1ULL + n_aw) * 8ULL;
    bad.shard_certs[0].resize(hdr_bytes);
    wr_u64(bad.shard_certs[0].data(), 7ULL * 8ULL, 0ULL);
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 5a: Unclosed subtree shard rejected");
  }
  /* 5b & 5c: Illegal SHARD_INIT on T_root / missing SHARD_INIT on shard T_1 */
  {
    BwenParL0C1Forest bad = good;
    wr_u64(bad.root_cert.data(), 24, rd_u64(bad.root_cert.data(), 24) | L0C1_FLAG_SHARD_INIT);
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 5b: T_root with SHARD_INIT rejected");
  }
  {
    BwenParL0C1Forest bad = good;
    wr_u64(bad.shard_certs[0].data(), 24,
           rd_u64(bad.shard_certs[0].data(), 24) & ~L0C1_FLAG_SHARD_INIT);
    BwenParL0C1VerifyResult vr;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 4u, vr) == 0ULL,
               "Hostile 5c: Shard without SHARD_INIT rejected");
  }

  std::printf("  [PASS] All 15 hostile-forest attacks cleanly rejected (rc == 0)!\n");
}

static void run_mixed_flag_forest_and_kkt_defer_suite() {
  /* 1. Verify find_defer_word_offset handles L0C1_OBBT_DUAL_KKT streams cleanly */
  {
    const uint64_t n = 4ULL, p = 4ULL, n_aw = l0c1_align8(p) >> 3ULL;
    std::vector<u64> w(8 + p, 0ULL);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    w[2] = c0_f64_to_bits(1e-4);
    w[3] = L0C1_FLAG_OBBT | L0C1_FLAG_SHARD_DEFER | (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 1ULL; w[7] = 3ULL;
    w.push_back(L0C1_OP_SPARSE_BETA); w.push_back(0ULL);
    w.push_back(L0C1_OP_OBBT_TIGHTEN); w.push_back(L0C1_OBBT_DUAL_KKT);
    w.push_back(0ULL); w.push_back(2ULL);
    for (uint64_t i = 0; i < n; ++i) w.push_back(0ULL);
    w.push_back(0ULL); w.push_back(c0_f64_to_bits(0.1));
    w.push_back(1ULL); w.push_back(c0_f64_to_bits(0.2));
    const size_t expected_off = w.size();
    w.push_back(L0C1_OP_FRONTIER_DEFER); w.push_back(1ULL); w.push_back(0ULL);
    for (uint64_t a = 0; a < n_aw; ++a) w.push_back(0ULL);
    std::vector<uint8_t> cert(w.size() * 8ULL);
    std::memcpy(cert.data(), w.data(), cert.size());
    size_t got_off = 0U;
    check_cond(find_defer_word_offset(n, p, cert, 0, got_off) && got_off == expected_off,
               "find_defer_word_offset parses L0C1_OBBT_DUAL_KKT before OP_FRONTIER_DEFER");
  }

  /* 2. Mixed-flag parallel forest: T_root without NODE_PSD + worker shards WITH L0C1_FLAG_NODE_PSD */
  {
    ProbSpec ps;
    ps.n = 8ULL; ps.p = 6ULL; ps.K = 2ULL; ps.M = 1ULL;
    ps.X.assign(ps.n * ps.p, 0.0);
    for (uint64_t j = 0; j < ps.p; ++j) ps.X[j * ps.n + j] = 1.0;
    ps.y.assign(ps.n, 0.0);
    ps.lam_pos.assign(ps.p, 0.0); ps.lam_neg.assign(ps.p, 0.0);
    ps.rho.assign(ps.p, 1.0); ps.lo.assign(ps.p, 0.0);
    ps.hi.assign(ps.p, 10.0); ps.lam0.assign(ps.p, 0.0);
    auto pbuf = build_bwn1(ps);

    const u64 stride = l0c1_align8(ps.p), n_aw = stride >> 3ULL;
    auto to_bytes = [](const std::vector<u64> &w) {
      std::vector<uint8_t> b(w.size() * 8ULL);
      std::memcpy(b.data(), w.data(), b.size());
      return b;
    };
    auto push_assign_words = [&](std::vector<u64> &w, const std::vector<uint8_t> &asgn) {
      size_t base = w.size();
      w.resize(base + static_cast<size_t>(n_aw), 0ULL);
      std::memcpy(reinterpret_cast<uint8_t *>(w.data() + base), asgn.data(), asgn.size());
    };
    auto push_id_psd = [](std::vector<u64> &w, u64 m) {
      w.push_back(L0C1_OP_NODE_PSD);
      for (u64 a = 0; a < m; ++a) w.push_back(c0_f64_to_bits(0.5));
      for (u64 a = 0; a < m; ++a) {
        for (u64 b = 0; b <= a; ++b) {
          w.push_back(c0_f64_to_bits(a == b ? std::sqrt(0.5) : 0.0));
        }
      }
    };

    std::vector<uint8_t> asgn1(ps.p, L0C1_UNDEC), asgn2(ps.p, L0C1_UNDEC);
    asgn1[0] = L0C1_FIXED1; /* m = 6 active cols */
    asgn2[0] = L0C1_FIXED0; /* m = 5 active cols */

    /* T_root: SHARD_DEFER only (NO L0C1_FLAG_NODE_PSD) */
    std::vector<u64> rw(8 + ps.p, 0ULL);
    rw[0] = L0C1_MAGIC; rw[1] = L0C1_VERSION;
    rw[2] = c0_f64_to_bits(1e-4);
    rw[3] = L0C1_FLAG_SHARD_DEFER | (1ULL << 8ULL) | ((ps.p + 2ULL) << 16ULL);
    rw[4] = ps.K; rw[7] = 4ULL;
    rw.push_back(L0C1_OP_SPARSE_BETA); rw.push_back(0ULL);
    rw.push_back(L0C1_OP_BRANCH); rw.push_back(0ULL);
    rw.push_back(L0C1_OP_FRONTIER_DEFER); rw.push_back(1ULL); rw.push_back(0ULL);
    push_assign_words(rw, asgn1);
    rw.push_back(L0C1_OP_FRONTIER_DEFER); rw.push_back(2ULL); rw.push_back(0ULL);
    push_assign_words(rw, asgn2);

    auto make_psd_shard = [&](const std::vector<uint8_t> &asgn, u64 m_act) {
      std::vector<u64> sw(8 + ps.p, 0ULL);
      sw[0] = L0C1_MAGIC; sw[1] = L0C1_VERSION;
      sw[2] = c0_f64_to_bits(1e-4);
      sw[3] = L0C1_FLAG_SHARD_INIT | L0C1_FLAG_NODE_PSD | (1ULL << 8ULL) | ((ps.p + 2ULL) << 16ULL);
      sw[4] = ps.K; sw[7] = 3ULL;
      sw.push_back(0ULL); /* init_mm */
      push_assign_words(sw, asgn);
      sw.push_back(L0C1_OP_SPARSE_BETA); sw.push_back(0ULL);
      push_id_psd(sw, m_act);
      sw.push_back(L0C1_OP_PSD_PRUNE); sw.push_back(c0_f64_to_bits(0.0));
      for (u64 a = 0; a < m_act; ++a) sw.push_back(c0_f64_to_bits(0.0));
      return to_bytes(sw);
    };

    BwenParL0C1Forest forest;
    forest.root_cert = to_bytes(rw);
    forest.shard_certs.push_back(make_psd_shard(asgn1, 6ULL));
    forest.shard_certs.push_back(make_psd_shard(asgn2, 5ULL));
    forest.claimed_cutoff_P_hi = 0.0;
    forest.has_claimed_cutoff = true;

    BwenParL0C1VerifyResult vres;
    u64 rc = bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), forest, 2u, vres);
    char msg[256];
    std::snprintf(msg, sizeof(msg),
                  "Mixed-flag forest (rc=%llu cert=%llu err=%llu shards=%llu leaves=%llu)",
                  (unsigned long long)rc, (unsigned long long)vres.certified,
                  (unsigned long long)vres.err_code,
                  (unsigned long long)vres.total_shards_verified,
                  (unsigned long long)vres.total_leaves_checked);
    check_cond(rc == 1ULL && vres.certified == 1ULL && vres.total_shards_verified == 2ULL &&
                   vres.total_leaves_checked == 4ULL,
               msg);

    /* Negative control: shard setting NODE_PSD | SHARD_DEFER together must be rejected */
    BwenParL0C1Forest bad = forest;
    wr_u64(bad.shard_certs[0].data(), 24,
           rd_u64(bad.shard_certs[0].data(), 24) | L0C1_FLAG_SHARD_DEFER);
    BwenParL0C1VerifyResult vbad;
    check_cond(bwen_l0_card_par_verify_forest(pbuf.data(), pbuf.size(), bad, 2u, vbad) == 0ULL,
               "Mixed-flag negative control: shard with NODE_PSD | SHARD_DEFER rejected");
    std::printf("  [PASS] Mixed-flag parallel forest composition (root + NODE_PSD shards) & KKT defer scan!\n");
  }
}

} /* namespace */

int main() {
  std::printf("=== test_l0_card_par: Oracle Parity, Straggler Re-Split, & Hostile Forest ===\n");
  run_oracle_suite();
  run_straggler_resplit_and_hostile_suite();
  run_mixed_flag_forest_and_kkt_defer_suite();
  if (g_failures == 0) {
    std::printf("=== ALL PARALLEL BNB TESTS PASSED (0 failures) ===\n");
    return 0;
  }
  std::fprintf(stderr, "=== FAILED: %d failure(s) ===\n", g_failures);
  return 1;
}
