#include "bwen_l0_card_fast.h"
#include "bwen_l0_card_checker.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

static void wr_u64(std::vector<u8> &b, size_t o, u64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static void wr_f64(std::vector<u8> &b, size_t o, f64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static u64 rd_u64(const u8 *b, size_t o) {
  u64 v = 0; std::memcpy(&v, b + o, 8); return v;
}
static f64 rd_f64(const u8 *b, size_t o) {
  f64 v = 0; std::memcpy(&v, b + o, 8); return v;
}

static std::vector<u8> make_prob_buf(u64 n, u64 p, const f64 *X, const f64 *y,
                                     const f64 *lo, const f64 *hi,
                                     const f64 *lp, const f64 *ln,
                                     const f64 *rho) {
  u64 sz = l0c1_prob_bytes_size(n, p, 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, L0C1_BWN1_MAGIC);
  wr_u64(buf, 8, L0C1_BWN1_VERSION);
  wr_u64(buf, 16, n);
  wr_u64(buf, 24, p);
  wr_u64(buf, 32, 0ULL);
  wr_u64(buf, 40, 0ULL);
  wr_u64(buf, 48, 0ULL);
  wr_u64(buf, 56, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  auto put = [&](const f64 *src, size_t cnt) {
    std::memcpy(buf.data() + off, src, cnt * 8);
    off += cnt * 8;
  };
  put(X, n * p); put(y, n); put(lp, p); put(ln, p); put(rho, p); put(lo, p); put(hi, p);
  return buf;
}

static std::vector<u8> make_fast_cfg(f64 tol, u64 max_nodes, u64 flags, u64 K, u64 M,
                                     const f64 *lam0, const u32 *comp_id, u64 p,
                                     f64 delta_min = 0.0) {
  size_t sz = L0_CARD_FAST_CFG_HDR + p * 8 + (comp_id ? bwen_align8(p * 4ULL) : 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_f64(buf, 0, tol);
  wr_u64(buf, 8, max_nodes);
  wr_u64(buf, 16, flags);
  wr_u64(buf, 24, K);
  wr_u64(buf, 32, M);
  wr_u64(buf, 40, 0ULL);
  if ((flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) {
    wr_f64(buf, 48, delta_min);
  } else {
    wr_u64(buf, 48, 0ULL);
  }
  if (lam0) { std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR, lam0, p * 8); }
  if (comp_id) { std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR + p * 8, comp_id, p * 4); }
  return buf;
}

struct E2EResult {
  bool s1_ok = false;
  bool s2_ok = false;
  u64 s1_nodes = 0;
  u64 s2_leaves = 0;
  u64 s2_pool_len = 0;
  u64 s2_err = 0;
  f64 s1_p_hi = 0.0;
  f64 s2_p_hi = 0.0;
  f64 s2_d_lo = 0.0;
  f64 s2_gap = 0.0;
  f64 s1_ms = 0.0;
  f64 s2_ms = 0.0;
  std::vector<u8> cert;
};

static E2EResult run_stage1_to_stage2(const std::vector<u8> &pbuf,
                                      const std::vector<u8> &cfg,
                                      u64 n, u64 p, u64 K, u64 M,
                                      u64 extra_emit_bytes = 32ULL * 1024ULL * 1024ULL) {
  E2EResult res;
  u64 base = bwen_l0_card_fast_work_bytes(n, p, K, M);
  std::vector<u8> work1(base + extra_emit_bytes, 0);
  auto t0 = std::chrono::steady_clock::now();
  u64 rc1 = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                                          work1.data(), work1.size());
  auto t1 = std::chrono::steady_clock::now();
  res.s1_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
  res.s1_ok = (rc1 == 1ULL);
  res.s1_nodes = rd_u64(work1.data(), 40);
  res.s1_p_hi = rd_f64(work1.data(), 16);
  if (!res.s1_ok) { return res; }
  u64 cert_bytes = rd_u64(work1.data(), base);
  if (cert_bytes == 0ULL || base + 8ULL + cert_bytes > work1.size()) {
    return res;
  }
  res.cert.assign(work1.data() + base + 8ULL, work1.data() + base + 8ULL + cert_bytes);
  u64 flags2 = rd_u64(res.cert.data(), 24);
  u64 m2 = (flags2 >> 8ULL) & 255ULL;
  u64 md2 = (flags2 >> 16ULL) & 65535ULL;
  u64 w2_need = l0c1_work_bytes(n, p, m2, md2) +
                (((flags2 & L0C1_FLAG_OBBT) != 0ULL) ? p * 8ULL : 0ULL);
  std::vector<u8> work2(w2_need + 64ULL, 0x55);
  auto t2 = std::chrono::steady_clock::now();
  u64 rc2 = bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), res.cert.data(), res.cert.size(),
                                     work2.data(), w2_need);
  auto t3 = std::chrono::steady_clock::now();
  res.s2_ms = std::chrono::duration<double, std::milli>(t3 - t2).count();
  res.s2_ok = (rc2 == 1ULL);
  res.s2_d_lo = rd_f64(work2.data(), 8);
  res.s2_p_hi = rd_f64(work2.data(), 16);
  res.s2_gap = rd_f64(work2.data(), 24);
  res.s2_err = rd_u64(work2.data(), 32);
  res.s2_leaves = rd_u64(work2.data(), 40);
  res.s2_pool_len = rd_u64(work2.data(), 48);
  return res;
}

static bool test_e2e_synthetic(void) {
  std::mt19937_64 rng(20261213ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);
  auto make_inst = [&](u64 n, u64 p, bool nonneg, f64 l0_val, f64 l1_val, f64 rho_val,
                       bool add_twins) {
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, nonneg ? 0.0 : -5.0), hi(p, 5.0),
        lp(p, l1_val), ln(p, l1_val), rho(p, rho_val), lam0(p, l0_val);
    for (u64 j = 0; j < p; ++j) {
      if (add_twins && (j % 4) != 0) {
        u64 base = j - (j % 4);
        for (u64 i = 0; i < n; ++i) X[j * n + i] = X[base * n + i] + 0.02 * nd(rng);
      } else {
        for (u64 i = 0; i < n; ++i) X[j * n + i] = nd(rng);
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] = 2.1 * X[0 * n + i] + 1.4 * X[4 * n + i] + 0.1 * nd(rng);
      if (!nonneg && p > 8) y[i] -= 1.2 * X[8 * n + i];
    }
    return std::make_tuple(make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                                         lp.data(), ln.data(), rho.data()),
                           lam0);
  };

  /* 1. Ext 1 M=1 NNLS <= K (with SOS1 twins) */
  {
    u64 n = 32, p = 20, K = 3, M = 1;
    auto [pbuf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, true);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-8, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || std::abs(r.s1_p_hi - r.s2_p_hi) > 1e-8) {
      std::printf("FAIL e2e_nnls_le: s1=%d s2=%d err=%llu\n", (int)r.s1_ok, (int)r.s2_ok,
                  (unsigned long long)r.s2_err);
      return false;
    }
    std::printf("PASS e2e_nnls_le              nodes=%llu leaves=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s1_ms, r.s2_ms);
  }

  /* 2. Ext 1 EXACT_K signed box + lam0 > 0 */
  {
    u64 n = 24, p = 12, K = 3, M = 1;
    auto [pbuf, lam0] = make_inst(n, p, false, 0.2, 0.05, 1e-3, false);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_EXACT_K | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-8, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok) {
      std::printf("FAIL e2e_exact_k_signed: s1=%d s2=%d err=%llu\n", (int)r.s1_ok, (int)r.s2_ok,
                  (unsigned long long)r.s2_err);
      return false;
    }
    std::printf("PASS e2e_exact_k_signed       nodes=%llu leaves=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s1_ms, r.s2_ms);
  }

  /* 3. Ext 3 Top-M=20 Rashomon + B_tile=16 batching (>= 20 leaves -> full tile flush!) */
  {
    u64 n = 24, p = 14, K = 3, M = 20;
    auto [pbuf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, false);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-7, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M || r.s2_leaves < 16ULL) {
      std::printf("FAIL e2e_topm20: s1=%d s2=%d err=%llu pool=%llu leaves=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err,
                  (unsigned long long)r.s2_pool_len, (unsigned long long)r.s2_leaves);
      return false;
    }
    std::printf("PASS e2e_topm20_batched      nodes=%llu leaves=%llu pool=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s1_ms, r.s2_ms);
  }

  /* 4. COMP_DISTINCT + SOS1 whole-cluster branching + Top-M=5 */
  {
    u64 n = 40, p = 24, K = 3, M = 5;
    auto [pbuf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, true);
    std::vector<u32> comp_id(p);
    for (u64 j = 0; j < p; ++j) comp_id[j] = (u32)(j / 4);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_COMP_DISTINCT | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-6, 20000, fl, K, M, lam0.data(), comp_id.data(), p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M) {
      std::printf("FAIL e2e_comp_distinct_sos1: s1=%d s2=%d err=%llu pool=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err,
                  (unsigned long long)r.s2_pool_len);
      return false;
    }
    std::printf("PASS e2e_comp_distinct_sos1  nodes=%llu leaves=%llu pool=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s1_ms, r.s2_ms);
  }

  /* 5. MinEffectFeas delta_min > 0 */
  {
    u64 n = 24, p = 10, K = 2, M = 3;
    auto [pbuf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, false);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_MIN_EFFECT | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-6, 20000, fl, K, M, lam0.data(), nullptr, p, 0.05);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok) {
      std::printf("FAIL e2e_min_effect: s1=%d s2=%d err=%llu\n", (int)r.s1_ok, (int)r.s2_ok,
                  (unsigned long long)r.s2_err);
      return false;
    }
    std::printf("PASS e2e_min_effect          nodes=%llu leaves=%llu pool=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s1_ms, r.s2_ms);
  }

  /* 6. Wide p = 2200 (> 2048 residual-space WS CD + auto-SOS1 + FIXED0 skipping!) */
  {
    u64 n = 80, p = 2200, K = 2, M = 1;
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, 10.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    for (u64 j = 0; j < p; ++j) {
      if (j < 200 && (j % 10) != 0) {
        u64 base = j - (j % 10);
        for (u64 i = 0; i < n; ++i) X[j * n + i] = X[base * n + i] + 0.005 * nd(rng);
      } else {
        for (u64 i = 0; i < n; ++i) X[j * n + i] = nd(rng);
      }
    }
    for (u64 i = 0; i < n; ++i) y[i] = 3.0 * X[0 * n + i] + 2.5 * X[500 * n + i] + 0.05 * nd(rng);
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-4, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok) {
      std::printf("FAIL e2e_wide_p2200: s1=%d s2=%d err=%llu\n", (int)r.s1_ok, (int)r.s2_ok,
                  (unsigned long long)r.s2_err);
      return false;
    }
    std::printf("PASS e2e_wide_p2200_res_cd    nodes=%llu leaves=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s1_ms, r.s2_ms);
  }

  return true;
}

/* Hostile tampered proof-tree rejection suite: EVERY tampered certificate MUST return rc == 0! */
static bool test_hostile_tampering(void) {
  u64 n = 8, p = 6, K = 2, M = 2;
  f64 X[48] = {
    1,0,0,0,0,0,0,0,  0,1,0,0,0,0,0,0,  0,0,1,0,0,0,0,0,
    0,0,0,1,0,0,0,0,  0,0,0,0,1,0,0,0,  0,0,0,0,0,1,0,0
  };
  f64 y[8] = {3.0, 2.0, 1.5, 0.5, 0.2, 0.1, 0.0, 0.0};
  f64 lo[6] = {0,0,0,0,0,0}, hi[6] = {10,10,10,10,10,10};
  f64 lp[6] = {0,0,0,0,0,0}, ln[6] = {0,0,0,0,0,0}, rho[6] = {1e-4,1e-4,1e-4,1e-4,1e-4,1e-4};
  f64 lam0[6] = {0,0,0,0,0,0};
  u32 comp_id[6] = {0, 0, 1, 1, 2, 2};
  auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
  u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
  auto cfg = make_fast_cfg(1e-8, 10000, fl, K, M, lam0, nullptr, p);
  auto base = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
  if (!base.s1_ok || !base.s2_ok) {
    std::printf("FAIL hostile_setup: s1=%d s2=%d err=%llu\n",
                (int)base.s1_ok, (int)base.s2_ok, (unsigned long long)base.s2_err);
    return false;
  }

  auto check_reject = [&](const char *name, const std::vector<u8> &bad_cert) -> bool {
    u64 wneed = l0c1_work_bytes(n, p, M, p + 2ULL);
    std::vector<u8> work(wneed + 64ULL, 0);
    u64 rc = bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), bad_cert.data(), bad_cert.size(),
                                      work.data(), wneed);
    if (rc != 0ULL || rd_u64(work.data(), 0) != 0ULL) {
      std::printf("FAIL hostile '%s': unexpectedly ACCEPTED!\n", name);
      return false;
    }
    return true;
  };

  /* H1: Bad magic */
  {
    auto c = base.cert; wr_u64(c, 0, 0xDEADBEEFULL);
    if (!check_reject("bad_magic", c)) return false;
  }
  /* H2: Truncated stream */
  {
    auto c = base.cert; c.resize(c.size() - 8);
    if (!check_reject("truncated_stream", c)) return false;
  }
  /* H3: Trailing garbage */
  {
    auto c = base.cert; c.resize(c.size() + 8, 0);
    if (!check_reject("trailing_garbage", c)) return false;
  }
  /* H4: Missing branch (decrement n_events by 1 so stack not exhausted / trailing bytes) */
  {
    auto c = base.cert; wr_u64(c, 56, rd_u64(c.data(), 56) - 1ULL);
    if (!check_reject("missing_event", c)) return false;
  }
  /* H5: Negative tolerance */
  {
    auto c = base.cert; wr_f64(c, 16, -1e-6);
    if (!check_reject("negative_tol", c)) return false;
  }
  /* H6: Corrupted theta in a DUAL_PRUNE event */
  {
    auto c = base.cert;
    u64 *cw = (u64 *)c.data();
    size_t nw = c.size() / 8;
    bool mutated = false;
    for (size_t i = 8 + p; i + 2 + n <= nw; ++i) {
      if (cw[i] == L0C1_OP_DUAL_PRUNE) {
        f64 bad = 100.0;
        std::memcpy(&cw[i + 2], &bad, 8);
        mutated = true;
        break;
      }
    }
    if (mutated && !check_reject("corrupted_theta", c)) return false;
  }
  /* H7: Empty pool (0 SPARSE_BETA, single bogus OP_INFEAS) */
  {
    std::vector<u64> w(8 + p + 1, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 1e-6; std::memcpy(&w[2], &tol, 8);
    w[3] = (M << 8ULL) | (4ULL << 16ULL);
    w[4] = K; w[5] = 0ULL; w[6] = 0ULL; w[7] = 1ULL;
    w[8 + p] = L0C1_OP_INFEAS;
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("bogus_infeas_empty_pool", c)) return false;
  }
  /* H8: Violated COMP_DISTINCT in SPARSE_BETA (two coords from comp 0: idx 0 and 1!) */
  {
    std::vector<u64> w(8 + 2 * p + 6, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 1.0; std::memcpy(&w[2], &tol, 8);
    w[3] = L0C1_FLAG_COMP_DISTINCT | (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; w[5] = 0ULL; w[6] = 3ULL; w[7] = 1ULL;
    for (u64 j = 0; j < p; ++j) w[8 + p + j] = comp_id[j];
    size_t o = 8 + 2 * p;
    w[o + 0] = L0C1_OP_SPARSE_BETA; w[o + 1] = 2ULL;
    w[o + 2] = 0ULL; f64 v = 1.0; std::memcpy(&w[o + 3], &v, 8);
    w[o + 4] = 1ULL; std::memcpy(&w[o + 5], &v, 8);
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("violated_comp_distinct", c)) return false;
  }
  /* H9: Violated MinEffectFeas delta_min in SPARSE_BETA */
  {
    std::vector<u64> w(8 + p + 4, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 1.0; std::memcpy(&w[2], &tol, 8);
    w[3] = L0C1_FLAG_MIN_EFFECT | (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; f64 dm = 0.5; std::memcpy(&w[5], &dm, 8);
    w[6] = 0ULL; w[7] = 1ULL;
    size_t o = 8 + p;
    w[o + 0] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL;
    w[o + 2] = 0ULL; f64 v = 0.1; std::memcpy(&w[o + 3], &v, 8);
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("violated_min_effect", c)) return false;
  }
  /* H10: Unclosed stack (OP_BRANCH with only 1 child pruned) */
  {
    std::vector<u64> w(8 + p + 4 + 2 + 2 + n, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
    w[3] = (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; w[5] = 0ULL; w[6] = 0ULL; w[7] = 3ULL;
    size_t o = 8 + p;
    w[o + 0] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL;
    w[o + 2] = 0ULL; f64 v = 3.0; std::memcpy(&w[o + 3], &v, 8);
    o += 4;
    w[o + 0] = L0C1_OP_BRANCH; w[o + 1] = 0ULL; o += 2;
    w[o + 0] = L0C1_OP_DUAL_PRUNE; w[o + 1] = 0ULL;
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("unclosed_stack", c)) return false;
  }
  /* H11: Bogus SOS1_SINGLETON when 2 members still in group */
  {
    std::vector<u64> w(8 + p + 4 + 5 + 3, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
    w[3] = (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; w[5] = 0ULL; w[6] = 0ULL; w[7] = 3ULL;
    size_t o = 8 + p;
    w[o + 0] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL;
    w[o + 2] = 0ULL; f64 v = 3.0; std::memcpy(&w[o + 3], &v, 8);
    o += 4;
    w[o + 0] = L0C1_OP_SOS1_BRANCH; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
    w[o + 3] = 0ULL; w[o + 4] = 1ULL; o += 5;
    w[o + 0] = L0C1_OP_SOS1_SINGLETON; w[o + 1] = 0ULL; w[o + 2] = 0ULL;
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("bogus_sos1_singleton", c)) return false;
  }
  /* H12: Bogus OP_SCREEN trying to fix0 an unscreenable coordinate */
  {
    std::vector<u64> w(8 + p + 4 + 4 + n, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
    w[3] = (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; w[5] = 0ULL; w[6] = 0ULL; w[7] = 2ULL;
    size_t o = 8 + p;
    w[o + 0] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL;
    w[o + 2] = 0ULL; f64 v = 3.0; std::memcpy(&w[o + 3], &v, 8);
    o += 4;
    w[o + 0] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL; w[o + 3] = 0ULL;
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("bogus_screen_fix0", c)) return false;
  }
  /* H13..H21: EL0PS-1 / EL0PS-2 / EL0PS-4 hostile opcode tampering attacks */
  {
    u64 n8 = 8, p6 = 6, K2 = 2, M1 = 1;
    f64 X6[48] = {
      1,0,0,0,0,0,0,0,  0,1,0,0,0,0,0,0,  0,0,1,0,0,0,0,0,
      0,0,0,1,0,0,0,0,  0,0,0,0,1,0,0,0,  0,0,0,0,0,1,0,0
    };
    f64 y6[8] = {2.0, 1.8, 1.5, 0.4, 0.2, 0.1, 0.0, 0.0};
    f64 lo6[6] = {0,0,0,0,0,0}, hi6[6] = {10,10,10,10,10,10};
    f64 lp6[6] = {0,0,0,0,0,0}, ln6[6] = {0,0,0,0,0,0};
    f64 rho6[6] = {1e-2,1e-2,1e-2,1e-2,1e-2,1e-2};
    u64 cid6[6] = {0, 0, 1, 1, 2, 2};
    auto pbuf6 = make_prob_buf(n8, p6, X6, y6, lo6, hi6, lp6, ln6, rho6);
    auto rej6 = [&](const char *nm, const std::vector<u64> &w) -> bool {
      std::vector<u8> c(w.size() * 8);
      std::memcpy(c.data(), w.data(), c.size());
      u64 wn = l0c1_work_bytes(n8, p6, M1, p6 + 2ULL);
      std::vector<u8> wk(wn + 64ULL, 0);
      u64 rc = bwen_l0_card_check_bytes(pbuf6.data(), pbuf6.size(), c.data(), c.size(),
                                        wk.data(), wn);
      if (rc != 0ULL || rd_u64(wk.data(), 0) != 0ULL) {
        std::printf("FAIL hostile '%s': ACCEPTED!\n", nm);
        return false;
      }
      return true;
    };
    auto ihdr = [&](std::vector<u64> &w, bool cd, u64 nev) -> size_t {
      w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
      f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
      w[3] = (cd ? L0C1_FLAG_COMP_DISTINCT : 0ULL) | (1ULL << 8ULL) | (4ULL << 16ULL);
      w[4] = K2; w[5] = 0ULL; w[6] = cd ? 3ULL : 0ULL; w[7] = nev;
      if (cd) for (u64 j = 0; j < p6; ++j) w[8 + p6 + j] = cid6[j];
      size_t o = 8 + p6 + (cd ? p6 : 0);
      w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL;
      w[o + 2] = 0ULL; f64 v = 2.0; std::memcpy(&w[o + 3], &v, 8);
      return o + 4;
    };
    /* H13: Bogus FIX1 in OP_SCREEN */
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, false, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL;
      w[o + 3] = (L0C1_SCR_KIND_FIX1 << 32ULL) | 5ULL; o += 4 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("bogus_screen_fix1", w)) return false;
    }
    /* H14: Bogus MP_COMP in OP_SCREEN */
    {
      std::vector<u64> w(8 + 2 * p6 + 4 + 4 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, true, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL;
      w[o + 3] = (L0C1_SCR_KIND_MP_COMP << 32ULL) | (0ULL << 16ULL) | 2ULL; o += 4 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("bogus_screen_mp_comp", w)) return false;
    }
    /* H15: Bogus MP_DOM0 on non-MP coordinate */
    {
      std::vector<u64> w(8 + 2 * p6 + 4 + 4 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, true, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL;
      w[o + 3] = (L0C1_SCR_KIND_MP_DOM0 << 32ULL) | 1ULL; o += 4 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("bogus_screen_mp_dom0", w)) return false;
    }
    /* H16: Orphan OP_RESCREEN_MU without preceding OP_SCREEN */
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + 2 + n8, 0);
      size_t o = ihdr(w, false, 3ULL);
      w[o] = L0C1_OP_RESCREEN_MU; w[o + 1] = 0ULL; w[o + 2] = 1ULL; w[o + 3] = 5ULL; o += 4;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("orphan_rescreen_mu", w)) return false;
    }
    /* H17: OP_MULTICUT_PRUNE with weight sum != 2^48 */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + 2 * n8, 0);
      size_t o = ihdr(w, false, 2ULL);
      w[o] = L0C1_OP_MULTICUT_PRUNE; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
      w[o + 3] = L0C1_WEIGHT_ONE; w[o + 4] = L0C1_WEIGHT_ONE;
      if (!rej6("multicut_bad_weight_sum", w)) return false;
    }
    /* H18: OP_MULTICUT_PRUNE with T = 17 > 16 */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 17 + 17 * n8, 0);
      size_t o = ihdr(w, false, 2ULL);
      w[o] = L0C1_OP_MULTICUT_PRUNE; w[o + 1] = 0ULL; w[o + 2] = 17ULL;
      for (u64 t = 0; t < 16; ++t) w[o + 3 + t] = L0C1_WEIGHT_ONE / 32ULL;
      w[o + 3 + 16] = L0C1_WEIGHT_ONE - 16ULL * (L0C1_WEIGHT_ONE / 32ULL);
      if (!rej6("multicut_T_gt_16", w)) return false;
    }
    /* H19: OP_MULTICUT_PRUNE failing gap <= tol */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + 2 * n8, 0);
      size_t o = ihdr(w, false, 2ULL);
      f64 tight = 1e-6; std::memcpy(&w[2], &tight, 8);
      w[o] = L0C1_OP_MULTICUT_PRUNE; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
      w[o + 3] = L0C1_WEIGHT_ONE / 2ULL;
      w[o + 4] = L0C1_WEIGHT_ONE - (L0C1_WEIGHT_ONE / 2ULL);
      if (!rej6("multicut_gap_above_tol", w)) return false;
    }
    /* H20: OP_MULTICUT_SCREEN with bogus FIX1 */
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + 2 + 1 + 2 * n8 + 2 + n8, 0);
      size_t o = ihdr(w, false, 3ULL);
      w[o] = L0C1_OP_MULTICUT_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 2ULL; w[o + 3] = 1ULL;
      w[o + 4] = L0C1_WEIGHT_ONE / 2ULL;
      w[o + 5] = L0C1_WEIGHT_ONE - (L0C1_WEIGHT_ONE / 2ULL);
      w[o + 6] = (L0C1_SCR_KIND_FIX1 << 32ULL) | 4ULL; o += 7 + 2 * n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("multicut_screen_bogus_fix1", w)) return false;
    }
    /* H21: Same-OP_SCREEN MP_COMP(g=0) followed by MP_DOM0 on newly created g=0 (mm0==0 guard) */
    {
      std::vector<u64> w(8 + 2 * p6 + 4 + 5 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, true, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
      w[o + 3] = (L0C1_SCR_KIND_MP_COMP << 32ULL) | (0ULL << 16ULL) | 0ULL;
      w[o + 4] = (L0C1_SCR_KIND_MP_DOM0 << 32ULL) | 1ULL;
      f64 th_big = 2.0; std::memcpy(&w[o + 5], &th_big, 8);
      o += 5 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("same_screen_mp_comp_then_mp_dom0", w)) return false;
    }
    /* H22..H32: Hostile tag 15 (OP_OBBT_TIGHTEN) & self-certifying unseen-X attacks */
    auto rej_obbt = [&](const char *nm, const std::vector<u8> &pb, const std::vector<u64> &w,
                        bool dirty_work, bool omit_extra_bytes) -> bool {
      std::vector<u8> c(w.size() * 8);
      std::memcpy(c.data(), w.data(), c.size());
      u64 wn = l0c1_work_bytes(n8, p6, M1, omit_extra_bytes ? 4ULL : (p6 + 2ULL)) +
               (omit_extra_bytes ? 0ULL : p6 * 8ULL);
      std::vector<u8> wk(wn + 64ULL, dirty_work ? 0x55 : 0);
      u64 rc = bwen_l0_card_check_bytes(pb.data(), pb.size(), c.data(), c.size(), wk.data(), wn);
      if (rc != 0ULL || rd_u64(wk.data(), 0) != 0ULL) {
        std::printf("FAIL hostile '%s': ACCEPTED!\n", nm);
        return false;
      }
      return true;
    };
    auto ihdr_obbt = [&](std::vector<u64> &w, bool set_flag, u64 nev) -> size_t {
      w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
      f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
      w[3] = (set_flag ? L0C1_FLAG_OBBT : 0ULL) | (1ULL << 8ULL) | (4ULL << 16ULL);
      w[4] = K2; w[5] = 0ULL; w[6] = 0ULL; w[7] = nev;
      size_t o = 8 + p6;
      w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL;
      w[o + 2] = 0ULL; f64 v = 2.0; std::memcpy(&w[o + 3], &v, 8);
      return o + 4;
    };
    /* H22: OP_OBBT_TIGHTEN without L0C1_FLAG_OBBT header bit */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, false, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_missing_flag", pbuf6, w, true, false)) return false;
    }
    /* H23: L0C1_FLAG_OBBT on signed X (X[0] < 0) */
    {
      f64 Xs[48]; std::memcpy(Xs, X6, sizeof(X6)); Xs[7] = -1e-6;
      auto pbs = make_prob_buf(n8, p6, Xs, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_signed_X", pbs, w, true, false)) return false;
    }
    /* H24: L0C1_FLAG_OBBT on signed lo (lo[0] < 0) */
    {
      f64 los[6] = {-1.0, 0, 0, 0, 0, 0};
      auto pbs = make_prob_buf(n8, p6, X6, y6, los, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_signed_lo", pbs, w, true, false)) return false;
    }
    /* H25: L0C1_FLAG_OBBT with NaN in X (R3 P0-1 / R1 P0-5) */
    {
      f64 Xn[48]; std::memcpy(Xn, X6, sizeof(X6)); Xn[47] = std::nan("");
      auto pbn = make_prob_buf(n8, p6, Xn, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_nan_in_X", pbn, w, true, false)) return false;
    }
    /* H26: L0C1_FLAG_OBBT with +Inf in X (R1 P0-5) */
    {
      f64 Xi[48]; std::memcpy(Xi, X6, sizeof(X6)); Xi[47] = iv_pinf();
      auto pbi = make_prob_buf(n8, p6, Xi, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_inf_in_X", pbi, w, true, false)) return false;
    }
    /* H27: OP_SCREEN before OP_OBBT_TIGHTEN on 0x55 dirty work buffer (R1 P0-2 / P1-6) */
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + n8 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 4ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL; w[o + 3] = 5ULL; o += 4 + n8;
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_after_screen_dirty_work", pbuf6, w, true, false)) return false;
    }
    /* H28: Invalid OBBT mode >= 2 (dropped signed/tau modes) */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = 2ULL; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_invalid_mode_2", pbuf6, w, true, false)) return false;
    }
    /* H29: L0C1_FLAG_OBBT with legacy work buffer missing + p * 8 bytes */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_short_work_buf", pbuf6, w, true, true)) return false;
    }
    /* H30: Self-certifying unseen-X NaN attack (R2 P1-6) on legacy v1 cert without OBBT */
    {
      f64 Xn[48]; std::memcpy(Xn, X6, sizeof(X6)); Xn[5 * n8 + 7] = std::nan("");
      auto pbn = make_prob_buf(n8, p6, Xn, y6, lo6, hi6, lp6, ln6, rho6);
      /* Branch on col 5: FIXED0 skips col 5 in dual check; FIXED1 branch gets pruned via
       * OP_BRANCH + OP_INFEAS (K+1 fixed1s) without ever touching col 5 -> unseen_x catches! */
      std::vector<u64> w(8 + p6 + 4 + 2 + 2 + n8 + 2 + 2 + n8 + 2 + 2 + n8 + 1, 0);
      size_t o = ihdr_obbt(w, false, 8ULL);
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 5ULL; o += 2;          /* push c0(5=0), c1(5=1) -> top=c1 */
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 0ULL; o += 2;          /* top: 5=1,0=1 */
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 1ULL; o += 2;          /* top: 5=1,0=1,1=1 -> k1=3>K=2 */
      w[o] = L0C1_OP_INFEAS; o += 1;                           /* pop 5=1,0=1,1=1 */
      w[o] = L0C1_OP_DUAL_PRUNE; o += 2 + n8;                  /* would touch col 5 if reached */
      w[o] = L0C1_OP_DUAL_PRUNE; o += 2 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE; o += 2 + n8;
      if (!rej_obbt("unseen_x_nan_self_cert", pbn, w, true, true)) return false;
    }
    /* H31: Non-root OP_OBBT_TIGHTEN after OP_BRANCH (sp == 2) */
    {
      std::vector<u64> w(8 + p6 + 4 + 2 + 3 + 2 + n8 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 5ULL);
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 0ULL; o += 2;
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; w[o + 2] = 0ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE; o += 2 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_non_root_after_branch", pbuf6, w, true, false)) return false;
    }
    /* H32: OP_OBBT_TIGHTEN with negative mu / NaN mu */
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      f64 bad_mu = -0.5;
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ;
      std::memcpy(&w[o + 2], &bad_mu, 8); o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_neg_mu", pbuf6, w, true, false)) return false;
    }
    /* H33-H39: Verbatim L0C1_OP_FRONTIER_DEFER (tag 16) + L0C1_FLAG_SHARD_INIT (0x20) */
    {
      auto run_sh = [&](const std::vector<u64> &w, bool has_obbt) -> u64 {
        std::vector<u8> c(w.size() * 8);
        std::memcpy(c.data(), w.data(), c.size());
        u64 wn = l0c1_work_bytes(n8, p6, 1ULL, 8ULL) + (has_obbt ? p6 * 8ULL : 0ULL);
        std::vector<u8> wk(wn + 64ULL, 0x55);
        return bwen_l0_card_check_bytes(pbuf6.data(), pbuf6.size(), c.data(), c.size(),
                                        wk.data(), wn);
      };
      auto mk_sh_hdr = [&](std::vector<u64> &w, u64 fl_extra, u64 nev) -> size_t {
        w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
        f64 tol = 1e-4; std::memcpy(&w[2], &tol, 8);
        w[3] = fl_extra | (1ULL << 8ULL) | (8ULL << 16ULL);
        w[4] = 2ULL; w[5] = 0ULL; w[6] = 0ULL; w[7] = nev;
        return 8 + p6;
      };
      /* Positive: T_root defers root node via tag 16 (SHARD_DEFER) -> MUST ACCEPT (rc == 1) */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh(w, false) != 1ULL) {
          std::printf("FAIL positive_shard_defer_tag16 rejected\n"); return false;
        }
      }
      /* Positive: SHARD_INIT shard starts at k1=2, collapses & closes or defers -> ACCEPT */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = 0ULL; /* init_mm = 0 */
        u8 ass[8] = {L0C1_FIXED1, L0C1_FIXED0, L0C1_UNDEC, L0C1_UNDEC,
                     L0C1_UNDEC, L0C1_UNDEC, 0u, 0u};
        std::memcpy(&w[o + 1], ass, 8); o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 2ULL; w[o + 2] = 0ULL;
        std::memcpy(&w[o + 3], ass, 8);
        if (run_sh(w, false) != 1ULL) {
          std::printf("FAIL positive_shard_init_and_defer rejected\n"); return false;
        }
      }
      /* H33: OP_FRONTIER_DEFER without L0C1_FLAG_SHARD_DEFER bit -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, 0ULL, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh(w, false) != 0ULL) {
          std::printf("FAIL H33 defer_without_flag accepted\n"); return false;
        }
      }
      /* H34: OP_FRONTIER_DEFER with shard_id == 0 -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 0ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh(w, false) != 0ULL) {
          std::printf("FAIL H34 defer_shard_id_0 accepted\n"); return false;
        }
      }
      /* H35: OP_FRONTIER_DEFER with mismatched verbatim assign byte -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL; w[o + 3] = 1ULL;
        if (run_sh(w, false) != 0ULL) {
          std::printf("FAIL H35 defer_wrong_assign accepted\n"); return false;
        }
      }
      /* H36: OP_FRONTIER_DEFER with non-zero tail padding byte (j=6 >= p=6) -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        w[o + 3] = (1ULL << 48ULL);
        if (run_sh(w, false) != 0ULL) {
          std::printf("FAIL H36 defer_nonzero_pad accepted\n"); return false;
        }
      }
      /* H37: SHARD_INIT with non-zero tail padding byte (j=6 >= p=6) -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = 0ULL; w[o + 1] = (1ULL << 48ULL); o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 2ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh(w, false) != 0ULL) {
          std::printf("FAIL H37 shard_init_nonzero_pad accepted\n"); return false;
        }
      }
      /* H38: SHARD_INIT with k1 > K (3 FIXED1 when K=2) -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER, 2ULL);
        u8 ass[8] = {L0C1_FIXED1, L0C1_FIXED1, L0C1_FIXED1, 0u, 0u, 0u, 0u, 0u};
        w[o] = 0ULL; std::memcpy(&w[o + 1], ass, 8); o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 2ULL; w[o + 2] = 0ULL;
        std::memcpy(&w[o + 3], ass, 8);
        if (run_sh(w, false) != 0ULL) {
          std::printf("FAIL H38 shard_init_k1_gt_K accepted\n"); return false;
        }
      }
      /* H39: SHARD_INIT + OP_OBBT_TIGHTEN mode 0 (DUAL_XJ forbidden on shard) -> MUST REJECT */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + (3 + n8) + 4, 0);
        size_t o = mk_sh_hdr(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER | L0C1_FLAG_OBBT,
                             3ULL);
        w[o] = 0ULL; w[o + 1] = 0ULL; o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_DUAL_XJ; w[o + 2] = 0ULL; o += 3 + n8;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 2ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh(w, true) != 0ULL) {
          std::printf("FAIL H39 shard_init_obbt_dual_xj accepted\n"); return false;
        }
      }
    }
  }

  std::printf("PASS hostile_tampering (39/39 attacks rejected rc=0 + sharding positive)\n");
  return true;
}

static bool test_obbt_e2e_and_neg_xt_theta(void) {
  /* 1. Nonneg Pure-BSS rho=0 (hi=20) & unbounded hi=+Inf spectral OBBT E2E */
  std::mt19937_64 rng(40415ULL);
  std::uniform_real_distribution<f64> ud(0.0, 1.0);
  {
    u64 n = 32, p = 24, K = 3, M = 1;
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, 20.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, 0.0), lam0(p, 0.0);
    for (u64 i = 0; i < n * p; ++i) X[i] = ud(rng);
    for (u64 i = 0; i < n; ++i) y[i] = 1.5 * X[0 * n + i] + 0.9 * X[5 * n + i] + 0.05 * ud(rng);
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-7, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    u64 fl2 = r.cert.size() >= 32 ? rd_u64(r.cert.data(), 24) : 0ULL;
    if (!r.s1_ok || !r.s2_ok || (fl2 & L0C1_FLAG_OBBT) == 0ULL) {
      std::printf("FAIL e2e_obbt_pure_bss: s1=%d s2=%d fl2=0x%llx err=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)fl2,
                  (unsigned long long)r.s2_err);
      return false;
    }
    std::printf("PASS e2e_obbt_pure_bss        nodes=%llu leaves=%llu s1=%.2fms s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s1_ms, r.s2_ms);
  }
  {
    u64 n = 32, p = 24, K = 3, M = 5;
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, iv_pinf()),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    std::vector<u32> cid(p);
    for (u64 j = 0; j < p; ++j) cid[j] = (u32)(j / 3ULL);
    for (u64 i = 0; i < n * p; ++i) X[i] = ud(rng);
    for (u64 i = 0; i < n; ++i) y[i] = 1.8 * X[0 * n + i] + 1.1 * X[6 * n + i] + 0.05 * ud(rng);
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_COMP_DISTINCT | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-7, 20000, fl, K, M, lam0.data(), cid.data(), p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    u64 fl2 = r.cert.size() >= 32 ? rd_u64(r.cert.data(), 24) : 0ULL;
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M || (fl2 & L0C1_FLAG_OBBT) == 0ULL) {
      std::printf("FAIL e2e_obbt_unb_hi_inf: s1=%d s2=%d fl2=0x%llx err=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)fl2,
                  (unsigned long long)r.s2_err);
      return false;
    }
    std::printf("PASS e2e_obbt_unb_hi_inf      nodes=%llu leaves=%llu pool=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s2_ms);
  }
  /* 2. R2 P0-2 regression: Dual-sphere OBBT with <X_j, theta> < 0 must NOT clobber dot_lo!
   * True optimum on X = I_2, y = [1.0, 2.0], K = 1, rho = 0, hi = 10 is beta = [0, 2] (obj = 0.5).
   * Craft an adversarial certificate trying to certify beta = [1, 0] (obj = 2.0) by feeding
   * OP_OBBT_TIGHTEN (mode 0) with theta = [0, -10.0] (<X_1, theta> = -10 < 0!):
   *   - True bound for col 1: base = 2 - (-10) = 12, eff_hi[1] stays 10.0 -> CANNOT prune!
   *   - Under the old tmp_beta clobber bug, dot_lo[1] became 0 -> base = 2 -> unsoundly tight! */
  {
    u64 n = 2, p = 2, K = 1, M = 1;
    f64 X[4] = {1.0, 0.0, 0.0, 1.0};
    f64 y[2] = {1.0, 2.0};
    f64 lo[2] = {0.0, 0.0}, hi[2] = {10.0, 10.0};
    f64 lp[2] = {0.0, 0.0}, ln[2] = {0.0, 0.0}, rho[2] = {0.0, 0.0};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    std::vector<u64> w(8 + p + 4 + (3 + n) + (2 + n), 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
    f64 tol = 0.01; std::memcpy(&w[2], &tol, 8);
    w[3] = L0C1_FLAG_OBBT | (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = K; w[5] = 0ULL; w[6] = 0ULL; w[7] = 3ULL;
    size_t o = 8 + p;
    /* Suboptimal incumbent beta = [1, 0] (obj = 2.0 > true opt 0.5) */
    w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
    f64 b0 = 1.0; std::memcpy(&w[o + 3], &b0, 8); o += 4;
    /* Dual-sphere OBBT with negative <X_1, theta> = -10.0 */
    w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_DUAL_XJ; w[o + 2] = 0ULL;
    f64 t0 = 0.0, t1 = -10.0;
    std::memcpy(&w[o + 3], &t0, 8); std::memcpy(&w[o + 4], &t1, 8); o += 5;
    /* Follow-up dual prune with theta = [0, 0.2] MUST fail (obj=2.0 vs opt=0.5) */
    w[o] = L0C1_OP_DUAL_PRUNE; w[o + 1] = 0ULL;
    f64 d0 = 0.0, d1 = 0.2;
    std::memcpy(&w[o + 2], &d0, 8); std::memcpy(&w[o + 3], &d1, 8);
    std::vector<u8> c(w.size() * 8);
    std::memcpy(c.data(), w.data(), c.size());
    u64 wn = l0c1_work_bytes(n, p, M, 4ULL) + p * 8ULL;
    std::vector<u8> wk(wn + 64ULL, 0x55);
    u64 rc = bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), c.data(), c.size(), wk.data(), wn);
    if (rc != 0ULL) {
      std::printf("FAIL obbt_neg_xt_theta regression: suboptimal beta=[1,0] ACCEPTED!\n");
      return false;
    }
    std::printf("PASS obbt_neg_xt_theta_r2_p0_2 (neg <X_j,theta> safe, subopt rejected)\n");
  }
  return true;
}

static bool test_p0_emitter_regressions(void) {
  auto check_pool_match = [](const L0CardState *st, const std::vector<u8> &pbuf,
                             const std::vector<u8> &work1, u64 base, u64 n, u64 p,
                             u64 M, const char *label, bool check_obbt_before_scr) -> bool {
    u64 cert_bytes = rd_u64(work1.data(), base);
    if (cert_bytes == 0ULL || base + 8ULL + cert_bytes > work1.size()) {
      std::printf("FAIL %s: empty cert\n", label);
      return false;
    }
    const u8 *cert_ptr = work1.data() + base + 8ULL;
    u64 flags2 = rd_u64(cert_ptr, 24);
    u64 md2 = (flags2 >> 16ULL) & 65535ULL;
    bool has_obbt = (flags2 & L0C1_FLAG_OBBT) != 0ULL;
    if (!has_obbt) {
      std::printf("FAIL %s: expected L0C1_FLAG_OBBT\n", label);
      return false;
    }
    if (check_obbt_before_scr) {
      /* Verify prefix ordering: obbt_pool -> OP_OBBT_TIGHTEN -> final_pool -> OP_SCREEN */
      const u64 *cw = (const u64 *)cert_ptr;
      u64 clen_w = cert_bytes / 8ULL;
      bool comp_d = (flags2 & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
      u64 pos = 8ULL + p + (comp_d ? p : 0ULL);
      u64 n_ev = cw[7];
      u64 last_obbt_ev = 0ULL, post_obbt_beta_cnt = 0ULL, first_scr_ev = n_ev;
      bool seen_obbt = false;
      for (u64 ev = 0; ev < n_ev && pos < clen_w; ++ev) {
        u64 tag = cw[pos++];
        if (tag == L0C1_OP_SPARSE_BETA) {
          u64 k = cw[pos++]; pos += 2ULL * k;
          if (seen_obbt && first_scr_ev == n_ev) { post_obbt_beta_cnt++; }
        } else if (tag == L0C1_OP_OBBT_TIGHTEN) {
          u64 mode = cw[pos];
          if (mode == L0C1_OBBT_DUAL_KKT && pos + 3ULL <= clen_w) {
            u64 nk = cw[pos + 2ULL];
            pos += 3ULL + n + 2ULL * nk;
          } else {
            pos += 2ULL + ((mode == L0C1_OBBT_DUAL_XJ) ? n : 0ULL);
          }
          seen_obbt = true; last_obbt_ev = ev;
        } else if (tag == L0C1_OP_SCREEN || tag == L0C1_OP_MULTICUT_SCREEN) {
          if (first_scr_ev == n_ev) { first_scr_ev = ev; }
          break;
        } else {
          break;
        }
      }
      if (!seen_obbt || post_obbt_beta_cnt != st->pool_len ||
          first_scr_ev == n_ev || !(last_obbt_ev < first_scr_ev)) {
        std::printf("FAIL %s: bad OBBT/pool/screen ordering (seen=%d post_beta=%llu scr_ev=%llu/%llu)\n",
                    label, (int)seen_obbt, (unsigned long long)post_obbt_beta_cnt,
                    (unsigned long long)first_scr_ev, (unsigned long long)n_ev);
        return false;
      }
    }
    u64 w2_need = l0c1_work_bytes(n, p, M, md2) + p * 8ULL;
    std::vector<u8> work2(w2_need + 64ULL, 0x55);
    u64 rc2 = bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), cert_ptr, cert_bytes,
                                       work2.data(), w2_need);
    if (rc2 != 1ULL) {
      std::printf("FAIL %s: Stage-2 rejected err=%llu\n",
                  label, (unsigned long long)rd_u64(work2.data(), 32));
      return false;
    }
    u64 s2_plen = rd_u64(work2.data(), 48);
    if (s2_plen != st->pool_len) {
      std::printf("FAIL %s: pool_len mismatch s1=%llu s2=%llu\n",
                  label, (unsigned long long)st->pool_len, (unsigned long long)s2_plen);
      return false;
    }
    const f64 *s2_pHi = (const f64 *)(work2.data() + L0C1_OUT_HDR_BYTES);
    for (u64 m = 0; m < s2_plen; ++m) {
      if (std::abs(s2_pHi[m] - st->pool_P_hi[m]) > 1e-8 * (1.0 + std::abs(st->pool_P_hi[m]))) {
        std::printf("FAIL %s: pool_pHi[%llu] mismatch s1=%.12g s2=%.12g\n",
                    label, (unsigned long long)m, st->pool_P_hi[m], s2_pHi[m]);
        return false;
      }
    }
    return true;
  };

  /* 1. Bug 1 regression: early non-pruning dual cert at l0c_eval_node must snapshot mid_best_th.
   * Clustered Voigt matrix (n=128, p=180, K=3, M=20, hi=+Inf) fails Stage-2 err=6 without fix. */
  {
    u64 n = 128, p = 180, n_comp = 56, K = 3, M = 20;
    std::mt19937_64 rng(44050ULL);
    std::uniform_real_distribution<f64> u01(0.0, 1.0);
    std::normal_distribution<f64> nd(0.0, 1.0);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0), hi(p, iv_pinf()),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    std::vector<f64> bc(n_comp * 3), bw(n_comp * 3), ba(n_comp * 3);
    for (u64 c = 0; c < n_comp; ++c) {
      for (int r = 0; r < 3; ++r) {
        bc[c * 3 + r] = 0.06 + 0.88 * u01(rng);
        bw[c * 3 + r] = 0.012 + 0.043 * u01(rng);
        ba[c * 3 + r] = 0.35 + 0.65 * u01(rng);
      }
    }
    for (u64 j = 0; j < p; ++j) {
      u64 c = (j < n_comp) ? j : (rng() % n_comp);
      f64 sh = (j >= n_comp) ? (0.008 * (u01(rng) - 0.5)) : 0.0;
      f64 n2 = 0.0;
      for (u64 i = 0; i < n; ++i) {
        f64 t = (f64)i / (f64)(n - 1ULL);
        f64 v = 0.0;
        for (int r = 0; r < 3; ++r) {
          f64 d = (t - (bc[c * 3 + r] + sh)) / bw[c * 3 + r];
          v += ba[c * 3 + r] * (0.55 * std::exp(-0.5 * d * d) + 0.45 / (1.0 + d * d));
        }
        X[j * n + i] = v; n2 += v * v;
      }
      f64 inv = 1.0 / std::sqrt(n2);
      for (u64 i = 0; i < n; ++i) X[j * n + i] *= inv;
    }
    f64 amps[3] = {5.0, 2.2, 1.0};
    for (u64 k = 0; k < K; ++k) {
      u64 j = rng() % p;
      for (u64 i = 0; i < n; ++i) y[i] += amps[k] * X[j * n + i];
    }
    f64 yn = 0.0;
    for (u64 i = 0; i < n; ++i) yn += y[i] * y[i];
    f64 sig = std::sqrt(yn / (f64)n) * 0.0316227766;
    for (u64 i = 0; i < n; ++i) { f64 v = y[i] + sig * nd(rng); y[i] = (v > 0.0) ? v : 0.0; }
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
             L0_CARD_FAST_FLAG_EMIT_L0C1 | L0_CARD_FAST_FLAG_REL_TOL;
    auto cfg = make_fast_cfg(1e-4, 5000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M) {
      std::printf("FAIL p0_bug1_mid_best_th: s1=%d s2=%d err=%llu pool=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err,
                  (unsigned long long)r.s2_pool_len);
      return false;
    }
    std::printf("PASS p0_bug1_mid_best_th      nodes=%llu leaves=%llu pool=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s2_ms);
  }

  /* 2. Bug 2a regression: M=20 + OBBT + RINS + root_scr_head with cutoff_P_hi < obbt_P_cut.
   * Final pool MUST be emitted after OP_OBBT_TIGHTEN and BEFORE root_scr_head. */
  {
    u64 n = 64, p = 48, K = 3, M = 20;
    std::mt19937_64 rng(95001ULL);
    std::uniform_real_distribution<f64> u01(0.0, 1.0);
    std::normal_distribution<f64> nd(0.0, 1.0);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0), hi(p, iv_pinf()),
        lp(p, 0.0), ln(p, 0.0), rho(p, 0.5), lam0(p, 0.0);
    for (u64 j = 0; j < p; ++j) {
      f64 c0 = (j == 0) ? 0.08 : ((j == 1) ? 0.92 : (0.20 + 0.60 * ((f64)(j - 2) / (f64)(p - 3))));
      f64 w0 = (j < 2) ? 0.015 : (0.025 + 0.02 * u01(rng));
      f64 n2 = 0.0;
      for (u64 i = 0; i < n; ++i) {
        f64 t = (f64)i / (f64)(n - 1ULL);
        f64 d = (t - c0) / w0;
        f64 v = std::exp(-0.5 * d * d);
        X[j * n + i] = v; n2 += v * v;
      }
      f64 inv = 1.0 / std::sqrt(n2);
      for (u64 i = 0; i < n; ++i) X[j * n + i] *= inv;
    }
    for (u64 i = 0; i < n; ++i) {
      f64 v = 9.0 * X[0 * n + i] + 4.0 * X[1 * n + i] + 0.15 * X[15 * n + i] + 0.005 * nd(rng);
      y[i] = (v > 0.0) ? v : 0.0;
    }
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
             L0_CARD_FAST_FLAG_EMIT_L0C1 | L0_CARD_FAST_FLAG_REL_TOL;
    auto cfg = make_fast_cfg(1e-4, 10000, fl, K, M, lam0.data(), nullptr, p);
    u64 base = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work1(base + 16ULL * 1024ULL * 1024ULL, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                                       work1.data(), M);
    if (!st) return false;
    l0c_attach_emit_arena(st, work1.data() + base, 16ULL * 1024ULL * 1024ULL);
    if (!l0c_bnb_solve(st) || st->obbt_emit_cnt == 0ULL ||
        st->root_scr_head == 0xFFFFFFFFu || !(st->cutoff_P_hi < st->obbt_P_cut)) {
      std::printf("FAIL p0_bug2a_obbt_rootscr setup: obbt=%llu rscr=%u cut=%.6g/%.6g\n",
                  (unsigned long long)st->obbt_emit_cnt, st->root_scr_head,
                  st->cutoff_P_hi, st->obbt_P_cut);
      return false;
    }
    if (!check_pool_match(st, pbuf, work1, base, n, p, M, "p0_bug2a_obbt_rootscr", true)) {
      return false;
    }
    std::printf("PASS p0_bug2a_obbt_rootscr    nodes=%llu obbt=%llu cut=%.4g->%.4g\n",
                (unsigned long long)st->nodes_explored, (unsigned long long)st->obbt_emit_cnt,
                st->obbt_P_cut, st->cutoff_P_hi);
  }

  /* 3. Bug 2b regression: M=20 + OBBT intermediate pool entries change while cutoff/best stay eq.
   * Unconditional final-pool emission keeps Stage-2 pool_pHi/pool_beta synchronized. */
  {
    u64 n = 64, p = 40, n_comp = 24, K = 3, M = 20;
    std::mt19937_64 rng(50079ULL);
    std::uniform_real_distribution<f64> u01(0.0, 1.0);
    std::normal_distribution<f64> nd(0.0, 1.0);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0), hi(p, iv_pinf()),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    std::vector<f64> bc(n_comp), bw(n_comp);
    for (u64 c = 0; c < n_comp; ++c) {
      bc[c] = 0.05 + 0.9 * u01(rng);
      bw[c] = 0.015 + 0.05 * u01(rng);
    }
    for (u64 j = 0; j < p; ++j) {
      u64 c = j % n_comp;
      f64 c0 = bc[c] + ((j >= n_comp) ? (0.004 * (u01(rng) - 0.5)) : 0.0);
      f64 w0 = bw[c], n2 = 0.0;
      for (u64 i = 0; i < n; ++i) {
        f64 t = (f64)i / (f64)(n - 1ULL);
        f64 d = (t - c0) / w0;
        f64 v = 1.0 / (1.0 + d * d) + 0.5 * std::exp(-0.5 * d * d);
        X[j * n + i] = v; n2 += v * v;
      }
      f64 inv = 1.0 / std::sqrt(n2);
      for (u64 i = 0; i < n; ++i) X[j * n + i] *= inv;
    }
    for (u64 k = 0; k < K; ++k) {
      u64 j = (k * (p / (K + 1ULL)) + 1ULL) % p;
      f64 amp = 1.0 + 2.0 * u01(rng);
      for (u64 i = 0; i < n; ++i) y[i] += amp * X[j * n + i];
    }
    for (u64 i = 0; i < n; ++i) { f64 v = y[i] + 0.02 * nd(rng); y[i] = (v > 0.0) ? v : 0.0; }
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
             L0_CARD_FAST_FLAG_EMIT_L0C1 | L0_CARD_FAST_FLAG_REL_TOL;
    auto cfg = make_fast_cfg(1e-4, 10000, fl, K, M, lam0.data(), nullptr, p);
    u64 base = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work1(base + 16ULL * 1024ULL * 1024ULL, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                                       work1.data(), M);
    if (!st) return false;
    l0c_attach_emit_arena(st, work1.data() + base, 16ULL * 1024ULL * 1024ULL);
    if (!l0c_bnb_solve(st) || st->obbt_emit_cnt == 0ULL) {
      std::printf("FAIL p0_bug2b_interm_pool solve\n");
      return false;
    }
    if (!check_pool_match(st, pbuf, work1, base, n, p, M, "p0_bug2b_interm_pool", false)) {
      return false;
    }
    std::printf("PASS p0_bug2b_interm_pool     nodes=%llu obbt=%llu pool=%llu exact match\n",
                (unsigned long long)st->nodes_explored, (unsigned long long)st->obbt_emit_cnt,
                (unsigned long long)st->pool_len);
  }

  /* 4. Deep SOS1 path regression: COMP_DISTINCT clusters with path len > p in l0c_reconstruct */
  {
    u64 n = 48, p = 12, n_comp = 9, K = 5, M = 20;
    std::mt19937_64 rng(60001ULL);
    std::uniform_real_distribution<f64> u01(0.0, 1.0);
    std::normal_distribution<f64> nd(0.0, 1.0);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0), hi(p, iv_pinf()),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    std::vector<u32> cid(p);
    std::vector<f64> bc(n_comp), bw(n_comp);
    for (u64 c = 0; c < n_comp; ++c) {
      bc[c] = 0.05 + 0.9 * u01(rng);
      bw[c] = 0.015 + 0.05 * u01(rng);
    }
    for (u64 j = 0; j < p; ++j) {
      u64 c = j % n_comp;
      cid[j] = (u32)c;
      f64 c0 = bc[c] + ((j >= n_comp) ? (0.004 * (u01(rng) - 0.5)) : 0.0);
      f64 w0 = bw[c], n2 = 0.0;
      for (u64 i = 0; i < n; ++i) {
        f64 t = (f64)i / (f64)(n - 1ULL);
        f64 d = (t - c0) / w0;
        f64 v = 1.0 / (1.0 + d * d) + 0.5 * std::exp(-0.5 * d * d);
        X[j * n + i] = v; n2 += v * v;
      }
      f64 inv = 1.0 / std::sqrt(n2);
      for (u64 i = 0; i < n; ++i) X[j * n + i] *= inv;
    }
    for (u64 k = 0; k < K; ++k) {
      u64 j = (k * (p / (K + 1ULL)) + 1ULL) % p;
      f64 amp = 1.0 + 2.0 * u01(rng);
      for (u64 i = 0; i < n; ++i) y[i] += amp * X[j * n + i];
    }
    for (u64 i = 0; i < n; ++i) { f64 v = y[i] + 0.04 * nd(rng); y[i] = (v > 0.0) ? v : 0.0; }
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
             L0_CARD_FAST_FLAG_COMP_DISTINCT | L0_CARD_FAST_FLAG_EMIT_L0C1 |
             L0_CARD_FAST_FLAG_REL_TOL;
    auto cfg = make_fast_cfg(1e-4, 10000, fl, K, M, lam0.data(), cid.data(), p);
    auto r = run_stage1_to_stage2(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M) {
      std::printf("FAIL p0_sos1_deep_path: s1=%d s2=%d err=%llu pool=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err,
                  (unsigned long long)r.s2_pool_len);
      return false;
    }
    std::printf("PASS p0_sos1_deep_path        nodes=%llu leaves=%llu pool=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s2_ms);
  }
  return true;
}

int main(void) {
  if (!test_e2e_synthetic()) return 1;
  if (!test_obbt_e2e_and_neg_xt_theta()) return 1;
  if (!test_p0_emitter_regressions()) return 1;
  if (!test_hostile_tampering()) return 1;
  std::printf("\nALL L0C1 CHECKER TESTS: PASSED\n");
  return 0;
}
