/*
 * test_l0_card_checker_avx512.cpp - ASan + UBSan + -Werror test suite for the
 * EVEX-512 v8f64 L0C1 proof-tree checker (bwen_l0_card_checker_avx512.h) and
 * f32 vcvtps2pd Stage-1 L0CardFast solver (bwen_l0_card_fast_f32.h).
 *
 * Tests:
 *   1. l0c1_dot4_tile_v8 exact numerical accuracy across n = 1, 7, 8, 9, 15, 16, 17, 63, 64, 65.
 *   2. All 6 Stage-1 (bwen_l0_card_fast.h) -> L0C1 -> EVEX-512 Stage-2 E2E suites.
 *   3. Stage-1 f32 (bwen_l0_card_fast_f32.h) -> L0C1 -> exact f64 EVEX-512 Stage-2 E2E suites
 *      (nnls <= K, exact K signed, Top-M Rashomon, COMP_DISTINCT, MinEffect, wide p=2000).
 *   4. All 12 hostile tampered L0C1 proof-tree rejection tests (every attack returns rc == 0).
 */

#include "bwen_l0_card_fast.h"
#include "bwen_l0_card_fast_f32.h"
#define L0C1_FORCE_V8 1
#include "bwen_l0_card_checker_avx512.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <tuple>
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
  wr_u64(buf, 0, L0C1_BWN1_MAGIC); wr_u64(buf, 8, L0C1_BWN1_VERSION);
  wr_u64(buf, 16, n); wr_u64(buf, 24, p); wr_u64(buf, 56, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  auto put = [&](const f64 *src, size_t cnt) {
    std::memcpy(buf.data() + off, src, cnt * 8); off += cnt * 8;
  };
  put(X, n * p); put(y, n); put(lp, p); put(ln, p); put(rho, p); put(lo, p); put(hi, p);
  return buf;
}

static std::vector<u8> make_bwf1_buf(u64 n, u64 p, const f64 *X, const f64 *y,
                                     const f64 *lo, const f64 *hi,
                                     const f64 *lp, const f64 *ln,
                                     const f64 *rho) {
  u64 n_pad = (n + 3ULL) & ~3ULL;
  u64 sz = bwen_l0_card_f32_prob_bytes(n, p, 0ULL, 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, L0F32_BWF1_MAGIC); wr_u64(buf, 8, L0F32_BWF1_VER);
  wr_u64(buf, 16, n); wr_u64(buf, 24, p); wr_u64(buf, 32, 0ULL);
  wr_u64(buf, 40, n_pad); wr_u64(buf, 48, 0ULL); wr_u64(buf, 56, sz);
  size_t off = L0F32_BWF1_HDR_BYTES;
  std::vector<f32> X32(n_pad * p, 0.0f);
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) { X32[j * n_pad + i] = (f32)X[j * n + i]; }
  }
  std::memcpy(buf.data() + off, X32.data(), n_pad * p * 4);
  off += bwen_align8(n_pad * p * 4ULL);
  auto put = [&](const f64 *src, size_t cnt) {
    std::memcpy(buf.data() + off, src, cnt * 8); off += cnt * 8;
  };
  put(y, n); put(lp, p); put(ln, p); put(rho, p); put(lo, p); put(hi, p);
  return buf;
}

static std::vector<u8> make_fast_cfg(f64 tol, u64 max_nodes, u64 flags, u64 K, u64 M,
                                     const f64 *lam0, const u32 *comp_id, u64 p,
                                     f64 delta_min = 0.0) {
  size_t sz = L0_CARD_FAST_CFG_HDR + p * 8 + (comp_id ? bwen_align8(p * 4ULL) : 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_f64(buf, 0, tol); wr_u64(buf, 8, max_nodes); wr_u64(buf, 16, flags);
  wr_u64(buf, 24, K); wr_u64(buf, 32, M); wr_u64(buf, 40, 0ULL);
  wr_f64(buf, 48, (flags & L0_CARD_FAST_FLAG_MIN_EFFECT) ? delta_min : 0.0);
  if (lam0) { std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR, lam0, p * 8); }
  if (comp_id) { std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR + p * 8, comp_id, p * 4); }
  return buf;
}

struct E2EResult {
  bool s1_ok = false; bool s2_ok = false;
  u64 s1_nodes = 0; u64 s2_leaves = 0; u64 s2_pool_len = 0; u64 s2_err = 0;
  f64 s1_p_hi = 0.0; f64 s2_p_hi = 0.0; f64 s2_d_lo = 0.0; f64 s2_gap = 0.0;
  f64 s1_ms = 0.0; f64 s2_ms = 0.0;
  std::vector<u8> cert;
};

static E2EResult run_s1_to_v8(const std::vector<u8> &pbuf, const std::vector<u8> &cfg,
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
  if (cert_bytes == 0ULL || base + 8ULL + cert_bytes > work1.size()) { return res; }
  res.cert.assign(work1.data() + base + 8ULL, work1.data() + base + 8ULL + cert_bytes);
  u64 flags2 = rd_u64(res.cert.data(), 24);
  u64 m2 = (flags2 >> 8ULL) & 255ULL;
  u64 md2 = (flags2 >> 16ULL) & 65535ULL;
  u64 w2_need = l0c1_work_bytes(n, p, m2, md2) +
                (((flags2 & L0C1_FLAG_OBBT) != 0ULL) ? p * 8ULL : 0ULL);
  std::vector<u8> work2(w2_need + 64ULL, 0x55);
  auto t2 = std::chrono::steady_clock::now();
  u64 rc2 = bwen_l0_card_check_v8_bytes(pbuf.data(), pbuf.size(), res.cert.data(),
                                        res.cert.size(), work2.data(), w2_need);
  auto t3 = std::chrono::steady_clock::now();
  res.s2_ms = std::chrono::duration<double, std::milli>(t3 - t2).count();
  res.s2_ok = (rc2 == 1ULL);
  res.s2_d_lo = rd_f64(work2.data(), 8); res.s2_p_hi = rd_f64(work2.data(), 16);
  res.s2_gap = rd_f64(work2.data(), 24); res.s2_err = rd_u64(work2.data(), 32);
  res.s2_leaves = rd_u64(work2.data(), 40); res.s2_pool_len = rd_u64(work2.data(), 48);
  return res;
}

static bool test_dot4_v8_unit(void) {
  std::mt19937_64 rng(0x512512512ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);
  const u64 ns[] = {1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 63, 64, 65};
  for (u64 n : ns) {
    std::vector<f64> x(n), th(4 * n);
    for (u64 i = 0; i < n; ++i) { x[i] = nd(rng); }
    for (u64 i = 0; i < 4 * n; ++i) { th[i] = nd(rng); }
    f64 out4[4] = {0, 0, 0, 0};
    l0c1_dot4_tile_v8(x.data(), th.data(), n, n, out4);
    for (u64 k = 0; k < 4; ++k) {
      f64 ref = 0.0;
      for (u64 i = 0; i < n; ++i) { ref += x[i] * th[k * n + i]; }
      if (std::abs(out4[k] - ref) > 1e-11 * (1.0 + std::abs(ref))) {
        std::printf("FAIL dot4_v8 n=%llu k=%llu got=%.15g ref=%.15g\n",
                    (unsigned long long)n, (unsigned long long)k, out4[k], ref);
        return false;
      }
    }
  }
  std::printf("PASS dot4_v8_unit (13 lengths n=1..65)\n");
  return true;
}

static bool test_e2e_v8_synthetic(void) {
  std::mt19937_64 rng(20261213ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);
  auto make_inst = [&](u64 n, u64 p, bool nonneg, f64 l0_val, f64 l1_val, f64 rho_val,
                       bool add_twins) {
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, nonneg ? 0.0 : -5.0), hi(p, 5.0),
        lp(p, l1_val), ln(p, l1_val), rho(p, rho_val), lam0(p, l0_val);
    for (u64 j = 0; j < p; ++j) {
      if (add_twins && (j % 4) != 0) {
        u64 base = j - (j % 4);
        for (u64 i = 0; i < n; ++i) { X[j * n + i] = X[base * n + i] + 0.02 * nd(rng); }
      } else {
        for (u64 i = 0; i < n; ++i) { X[j * n + i] = nd(rng); }
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] = 2.1 * X[0 * n + i] + 1.4 * X[4 * n + i] + 0.1 * nd(rng);
      if (!nonneg && p > 8) { y[i] -= 1.2 * X[8 * n + i]; }
    }
    return std::make_tuple(make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                                         lp.data(), ln.data(), rho.data()),
                           make_bwf1_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                                         lp.data(), ln.data(), rho.data()),
                           lam0);
  };

  /* 1. Ext 1 M=1 NNLS <= K (SOS1 twins) */
  {
    u64 n = 32, p = 20, K = 3, M = 1;
    auto [pbuf, f32buf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, true);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-8, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_s1_to_v8(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || std::abs(r.s1_p_hi - r.s2_p_hi) > 1e-8) {
      std::printf("FAIL e2e_v8_nnls_le: s1=%d s2=%d err=%llu\n", (int)r.s1_ok, (int)r.s2_ok,
                  (unsigned long long)r.s2_err);
      return false;
    }
    (void)f32buf;
    std::printf("PASS e2e_v8_nnls_le           nodes=%llu leaves=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s2_ms);
  }

  /* 2. Ext 1 EXACT_K signed box + lam0 > 0 */
  {
    u64 n = 24, p = 12, K = 3, M = 1;
    auto [pbuf, f32buf, lam0] = make_inst(n, p, false, 0.2, 0.05, 1e-3, false);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_EXACT_K | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-8, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_s1_to_v8(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok) {
      std::printf("FAIL e2e_v8_exact_k_signed: s1=%d s2=%d err=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err);
      return false;
    }
    (void)f32buf;
    std::printf("PASS e2e_v8_exact_k_signed    nodes=%llu leaves=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s2_ms);
  }

  /* 3. Ext 3 Top-M=20 Rashomon + B_tile=16 batching */
  {
    u64 n = 24, p = 14, K = 3, M = 20;
    auto [pbuf, f32buf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, false);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-7, 20000, fl, K, M, lam0.data(), nullptr, p);
    auto r = run_s1_to_v8(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M || r.s2_leaves < 16ULL) {
      std::printf("FAIL e2e_v8_topm20: s1=%d s2=%d err=%llu pool=%llu leaves=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err,
                  (unsigned long long)r.s2_pool_len, (unsigned long long)r.s2_leaves);
      return false;
    }
    (void)f32buf;
    std::printf("PASS e2e_v8_topm20_batched    nodes=%llu leaves=%llu pool=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s2_ms);
  }

  /* 4. COMP_DISTINCT + SOS1 whole-cluster branching + Top-M=5 */
  {
    u64 n = 40, p = 24, K = 3, M = 5;
    auto [pbuf, f32buf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, true);
    std::vector<u32> comp_id(p);
    for (u64 j = 0; j < p; ++j) { comp_id[j] = (u32)(j / 4); }
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_COMP_DISTINCT | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-6, 20000, fl, K, M, lam0.data(), comp_id.data(), p);
    auto r = run_s1_to_v8(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok || r.s2_pool_len != M) {
      std::printf("FAIL e2e_v8_comp_distinct: s1=%d s2=%d err=%llu pool=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err,
                  (unsigned long long)r.s2_pool_len);
      return false;
    }
    (void)f32buf;
    std::printf("PASS e2e_v8_comp_distinct     nodes=%llu leaves=%llu pool=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s2_ms);
  }

  /* 5. MinEffectFeas delta_min > 0 */
  {
    u64 n = 24, p = 10, K = 2, M = 3;
    auto [pbuf, f32buf, lam0] = make_inst(n, p, true, 0.0, 0.0, 1e-4, false);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
             L0_CARD_FAST_FLAG_MIN_EFFECT | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-6, 20000, fl, K, M, lam0.data(), nullptr, p, 0.05);
    auto r = run_s1_to_v8(pbuf, cfg, n, p, K, M);
    if (!r.s1_ok || !r.s2_ok) {
      std::printf("FAIL e2e_v8_min_effect: s1=%d s2=%d err=%llu\n",
                  (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)r.s2_err);
      return false;
    }
    (void)f32buf;
    std::printf("PASS e2e_v8_min_effect        nodes=%llu leaves=%llu pool=%llu s2=%.2fms\n",
                (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves,
                (unsigned long long)r.s2_pool_len, r.s2_ms);
  }

  /* 6. Stage-1 f32 (vcvtps2pd) -> L0C1 -> exact f64 EVEX-512 Stage-2 checker (incl. p=2000) */
  {
    const struct {
      const char *name; u64 n; u64 p; u64 K; u64 M; bool nonneg; u64 xfl; f64 dm;
    } f32_cases[] = {
      {"f32_nnls_le_k3", 24, 12, 3, 1, true, 0ULL, 0.0},
      {"f32_exact_k3", 24, 10, 3, 1, false, L0F32_FLAG_EXACT_K, 0.0},
      {"f32_topm10", 24, 9, 2, 10, true, 0ULL, 0.0},
      {"f32_comp_dist", 24, 12, 3, 5, true, L0F32_FLAG_COMP_DISTINCT, 0.0},
      {"f32_min_effect", 24, 9, 2, 3, false, L0F32_FLAG_MIN_EFFECT, 0.15},
      {"f32_wide_p2000", 80, 2000, 2, 1, true, 0ULL, 0.0},
    };
    for (const auto &tc : f32_cases) {
      auto [pbuf, bwf1, lam0] = make_inst(tc.n, tc.p, tc.nonneg, 0.0, 0.0, 1e-2, false);
      std::vector<u32> cids(tc.p);
      for (u64 j = 0; j < tc.p; ++j) { cids[j] = (u32)(j / 3); }
      bool cd = (tc.xfl & L0F32_FLAG_COMP_DISTINCT) != 0ULL;
      u64 fl = L0F32_FLAG_SCREEN | L0F32_FLAG_REL_TOL | L0F32_FLAG_EMIT_L0C1 | tc.xfl;
      auto cfg = make_fast_cfg(1e-4, 50000, fl, tc.K, tc.M, lam0.data(),
                               cd ? cids.data() : nullptr, tc.p, tc.dm);
      u64 base = bwen_l0_card_f32_work_bytes(tc.n, tc.p, tc.K, tc.M);
      std::vector<u8> work1(base + 32ULL * 1024ULL * 1024ULL, 0);
      u64 rc1 = bwen_l0_card_f32_solve_bytes(bwf1.data(), bwf1.size(), cfg.data(), cfg.size(),
                                             work1.data(), work1.size());
      u64 cert_b = rd_u64(work1.data(), base);
      if (rc1 != 1ULL || cert_b < 64ULL) {
        std::printf("FAIL %s: f32 s1 rc=%llu cert_b=%llu\n", tc.name,
                    (unsigned long long)rc1, (unsigned long long)cert_b);
        return false;
      }
      const u8 *cert = work1.data() + base + 8ULL;
      u64 fl2 = rd_u64(cert, 24);
      u64 w2 = l0c1_work_bytes(tc.n, tc.p, (fl2 >> 8ULL) & 255ULL, (fl2 >> 16ULL) & 65535ULL);
      std::vector<u8> work2(w2 + 64ULL, 0);
      u64 rc2 = bwen_l0_card_check_v8_bytes(pbuf.data(), pbuf.size(), cert, cert_b,
                                            work2.data(), w2);
      if (rc2 != 1ULL) {
        std::printf("FAIL %s: exact f64 v8 s2 rejected f32 cert! err=%llu\n",
                    tc.name, (unsigned long long)rd_u64(work2.data(), 32));
        return false;
      }
      std::printf("PASS %-24s bwn1=%zu B bwf1=%zu B leaves=%llu pool=%llu\n",
                  tc.name, pbuf.size(), bwf1.size(),
                  (unsigned long long)rd_u64(work2.data(), 40),
                  (unsigned long long)rd_u64(work2.data(), 48));
    }
  }
  return true;
}

static bool test_hostile_tampering_v8(void) {
  u64 n = 16, p = 6, K = 2, M = 2;
  std::vector<f64> X(n * p, 0.0), y(n, 0.0);
  for (u64 j = 0; j < p; ++j) { X[j * n + j] = 1.0; X[j * n + j + 8] = 0.5; }
  y[0] = 3.0; y[1] = 2.0; y[2] = 1.5; y[3] = 0.5; y[4] = 0.2; y[5] = 0.1;
  f64 lo[6] = {0,0,0,0,0,0}, hi[6] = {10,10,10,10,10,10};
  f64 lp[6] = {0,0,0,0,0,0}, ln[6] = {0,0,0,0,0,0};
  f64 rho[6] = {1e-4,1e-4,1e-4,1e-4,1e-4,1e-4}, lam0[6] = {0,0,0,0,0,0};
  u32 comp_id[6] = {0, 0, 1, 1, 2, 2};
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo, hi, lp, ln, rho);
  u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
  auto cfg = make_fast_cfg(1e-8, 10000, fl, K, M, lam0, nullptr, p);
  auto base = run_s1_to_v8(pbuf, cfg, n, p, K, M);
  if (!base.s1_ok || !base.s2_ok) {
    std::printf("FAIL hostile_v8_setup: s1=%d s2=%d err=%llu\n",
                (int)base.s1_ok, (int)base.s2_ok, (unsigned long long)base.s2_err);
    return false;
  }

  auto check_reject = [&](const char *name, const std::vector<u8> &bad_cert) -> bool {
    u64 wneed = l0c1_work_bytes(n, p, M, p + 2ULL);
    std::vector<u8> work(wneed + 64ULL, 0);
    u64 rc = bwen_l0_card_check_v8_bytes(pbuf.data(), pbuf.size(), bad_cert.data(),
                                         bad_cert.size(), work.data(), wneed);
    if (rc != 0ULL || rd_u64(work.data(), 0) != 0ULL) {
      std::printf("FAIL hostile_v8 '%s': unexpectedly ACCEPTED!\n", name);
      return false;
    }
    return true;
  };

  {
    auto c = base.cert;
    wr_u64(c, 0, 0xDEADBEEFULL);
    if (!check_reject("bad_magic", c)) return false;
  }
  { auto c = base.cert; c.resize(c.size() - 8); if (!check_reject("truncated", c)) return false; }
  { auto c = base.cert; c.resize(c.size() + 8, 0); if (!check_reject("trailing", c)) return false; }
  {
    auto c = base.cert;
    wr_u64(c, 56, rd_u64(c.data(), 56) - 1ULL);
    if (!check_reject("missing_ev", c)) return false;
  }
  { auto c = base.cert; wr_f64(c, 16, -1e-6); if (!check_reject("neg_tol", c)) return false; }
  {
    auto c = base.cert; u64 *cw = (u64 *)c.data(); size_t nw = c.size() / 8;
    for (size_t i = 8 + p; i + 2 + n <= nw; ++i) {
      if (cw[i] == L0C1_OP_DUAL_PRUNE) {
        f64 bad = 100.0; std::memcpy(&cw[i + 2], &bad, 8);
        if (!check_reject("corrupt_theta", c)) return false;
        break;
      }
    }
  }
  {
    std::vector<u64> w(8 + p + 1, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION; f64 tol = 1e-6; std::memcpy(&w[2], &tol, 8);
    w[3] = (M << 8ULL) | (4ULL << 16ULL); w[4] = K; w[7] = 1ULL; w[8 + p] = L0C1_OP_INFEAS;
    std::vector<u8> c(w.size() * 8); std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("empty_pool", c)) return false;
  }
  {
    std::vector<u64> w(8 + 2 * p + 6, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION; f64 tol = 1.0; std::memcpy(&w[2], &tol, 8);
    w[3] = L0C1_FLAG_COMP_DISTINCT | (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; w[6] = 3ULL; w[7] = 1ULL;
    for (u64 j = 0; j < p; ++j) { w[8 + p + j] = comp_id[j]; }
    size_t o = 8 + 2 * p; f64 v = 1.0;
    w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 2ULL; w[o + 2] = 0ULL; std::memcpy(&w[o + 3], &v, 8);
    w[o + 4] = 1ULL; std::memcpy(&w[o + 5], &v, 8);
    std::vector<u8> c(w.size() * 8); std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("comp_dist_viol", c)) return false;
  }
  {
    std::vector<u64> w(8 + p + 4, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION; f64 tol = 1.0; std::memcpy(&w[2], &tol, 8);
    w[3] = L0C1_FLAG_MIN_EFFECT | (1ULL << 8ULL) | (4ULL << 16ULL);
    w[4] = 2ULL; f64 dm = 0.5; std::memcpy(&w[5], &dm, 8); w[7] = 1ULL;
    size_t o = 8 + p; f64 v = 0.1;
    w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL; std::memcpy(&w[o + 3], &v, 8);
    std::vector<u8> c(w.size() * 8); std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("min_eff_viol", c)) return false;
  }
  {
    std::vector<u64> w(8 + p + 4 + 2 + 2 + n, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION; f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
    w[3] = (1ULL << 8ULL) | (4ULL << 16ULL); w[4] = 2ULL; w[7] = 3ULL;
    size_t o = 8 + p; f64 v = 3.0;
    w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL; std::memcpy(&w[o + 3], &v, 8);
    o += 4; w[o] = L0C1_OP_BRANCH; w[o + 1] = 0ULL; o += 2; w[o] = L0C1_OP_DUAL_PRUNE;
    std::vector<u8> c(w.size() * 8); std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("unclosed_stack", c)) return false;
  }
  {
    std::vector<u64> w(8 + p + 4 + 5 + 3, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION; f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
    w[3] = (1ULL << 8ULL) | (4ULL << 16ULL); w[4] = 2ULL; w[7] = 3ULL;
    size_t o = 8 + p; f64 v = 3.0;
    w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL; std::memcpy(&w[o + 3], &v, 8);
    o += 4; w[o] = L0C1_OP_SOS1_BRANCH; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
    w[o + 3] = 0ULL; w[o + 4] = 1ULL; o += 5; w[o] = L0C1_OP_SOS1_SINGLETON;
    std::vector<u8> c(w.size() * 8); std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("bogus_sos1_sing", c)) return false;
  }
  {
    std::vector<u64> w(8 + p + 4 + 4 + n, 0);
    w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION; f64 tol = 100.0; std::memcpy(&w[2], &tol, 8);
    w[3] = (1ULL << 8ULL) | (4ULL << 16ULL); w[4] = 2ULL; w[7] = 2ULL;
    size_t o = 8 + p; f64 v = 3.0;
    w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL; std::memcpy(&w[o + 3], &v, 8);
    o += 4; w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL; w[o + 3] = 0ULL;
    std::vector<u8> c(w.size() * 8); std::memcpy(c.data(), w.data(), c.size());
    if (!check_reject("bogus_screen", c)) return false;
  }
  /* H13..H21: EL0PS-1 / EL0PS-2 / EL0PS-4 hostile opcode tampering attacks (EVEX-512) */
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
      u64 rc = bwen_l0_card_check_v8_bytes(pbuf6.data(), pbuf6.size(), c.data(), c.size(),
                                           wk.data(), wn);
      if (rc != 0ULL || rd_u64(wk.data(), 0) != 0ULL) {
        std::printf("FAIL hostile_v8 '%s': ACCEPTED!\n", nm);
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
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, false, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL;
      w[o + 3] = (L0C1_SCR_KIND_FIX1 << 32ULL) | 5ULL; o += 4 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("bogus_screen_fix1", w)) return false;
    }
    {
      std::vector<u64> w(8 + 2 * p6 + 4 + 4 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, true, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL;
      w[o + 3] = (L0C1_SCR_KIND_MP_COMP << 32ULL) | (0ULL << 16ULL) | 2ULL; o += 4 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("bogus_screen_mp_comp", w)) return false;
    }
    {
      std::vector<u64> w(8 + 2 * p6 + 4 + 4 + n8 + 2 + n8, 0);
      size_t o = ihdr(w, true, 3ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL;
      w[o + 3] = (L0C1_SCR_KIND_MP_DOM0 << 32ULL) | 1ULL; o += 4 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("bogus_screen_mp_dom0", w)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + 2 + n8, 0);
      size_t o = ihdr(w, false, 3ULL);
      w[o] = L0C1_OP_RESCREEN_MU; w[o + 1] = 0ULL; w[o + 2] = 1ULL; w[o + 3] = 5ULL; o += 4;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej6("orphan_rescreen_mu", w)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + 2 * n8, 0);
      size_t o = ihdr(w, false, 2ULL);
      w[o] = L0C1_OP_MULTICUT_PRUNE; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
      w[o + 3] = L0C1_WEIGHT_ONE; w[o + 4] = L0C1_WEIGHT_ONE;
      if (!rej6("multicut_bad_weight_sum", w)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 17 + 17 * n8, 0);
      size_t o = ihdr(w, false, 2ULL);
      w[o] = L0C1_OP_MULTICUT_PRUNE; w[o + 1] = 0ULL; w[o + 2] = 17ULL;
      for (u64 t = 0; t < 16; ++t) w[o + 3 + t] = L0C1_WEIGHT_ONE / 32ULL;
      w[o + 3 + 16] = L0C1_WEIGHT_ONE - 16ULL * (L0C1_WEIGHT_ONE / 32ULL);
      if (!rej6("multicut_T_gt_16", w)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + 2 * n8, 0);
      size_t o = ihdr(w, false, 2ULL);
      f64 tight = 1e-6; std::memcpy(&w[2], &tight, 8);
      w[o] = L0C1_OP_MULTICUT_PRUNE; w[o + 1] = 0ULL; w[o + 2] = 2ULL;
      w[o + 3] = L0C1_WEIGHT_ONE / 2ULL;
      w[o + 4] = L0C1_WEIGHT_ONE - (L0C1_WEIGHT_ONE / 2ULL);
      if (!rej6("multicut_gap_above_tol", w)) return false;
    }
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
    /* H22..H32: Hostile tag 15 (OP_OBBT_TIGHTEN) & self-certifying unseen-X attacks (EVEX-512) */
    auto rej_obbt = [&](const char *nm, const std::vector<u8> &pb, const std::vector<u64> &w,
                        bool omit_extra) -> bool {
      std::vector<u8> c(w.size() * 8);
      std::memcpy(c.data(), w.data(), c.size());
      u64 wn = l0c1_work_bytes(n8, p6, M1, omit_extra ? 4ULL : (p6 + 2ULL)) +
               (omit_extra ? 0ULL : p6 * 8ULL);
      std::vector<u8> wk(wn + 64ULL, 0x55);
      u64 rc = bwen_l0_card_check_v8_bytes(pb.data(), pb.size(), c.data(), c.size(), wk.data(), wn);
      if (rc != 0ULL || rd_u64(wk.data(), 0) != 0ULL) {
        std::printf("FAIL hostile_v8 '%s': ACCEPTED!\n", nm);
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
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, false, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_missing_flag", pbuf6, w, false)) return false;
    }
    {
      f64 Xs[48]; std::memcpy(Xs, X6, sizeof(X6)); Xs[7] = -1e-6;
      auto pbs = make_prob_buf(n8, p6, Xs, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_signed_X", pbs, w, false)) return false;
    }
    {
      f64 Xn[48]; std::memcpy(Xn, X6, sizeof(X6)); Xn[47] = std::nan("");
      auto pbn = make_prob_buf(n8, p6, Xn, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_nan_in_X", pbn, w, false)) return false;
    }
    {
      f64 Xi[48]; std::memcpy(Xi, X6, sizeof(X6)); Xi[47] = iv_pinf();
      auto pbi = make_prob_buf(n8, p6, Xi, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_inf_in_X", pbi, w, false)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 4 + n8 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 4ULL);
      w[o] = L0C1_OP_SCREEN; w[o + 1] = 0ULL; w[o + 2] = 1ULL; w[o + 3] = 5ULL; o += 4 + n8;
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_after_screen_dirty_work", pbuf6, w, false)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = 2ULL; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_invalid_mode", pbuf6, w, false)) return false;
    }
    {
      std::vector<u64> w(8 + p6 + 4 + 3 + 2 + n8, 0);
      size_t o = ihdr_obbt(w, true, 3ULL);
      w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_PRIMAL_XJ; o += 3;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("obbt_short_work_buf", pbuf6, w, true)) return false;
    }
    {
      f64 Xn[48]; std::memcpy(Xn, X6, sizeof(X6)); Xn[5 * n8 + 7] = std::nan("");
      auto pbn = make_prob_buf(n8, p6, Xn, y6, lo6, hi6, lp6, ln6, rho6);
      std::vector<u64> w(8 + p6 + 4 + 2 + 2 + n8 + 2 + 2 + n8 + 2 + 2 + n8 + 1, 0);
      size_t o = ihdr_obbt(w, false, 8ULL);
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 5ULL; o += 2;
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 0ULL; o += 2;
      w[o] = L0C1_OP_BRANCH; w[o + 1] = 1ULL; o += 2;
      w[o] = L0C1_OP_INFEAS; o += 1;
      w[o] = L0C1_OP_DUAL_PRUNE; o += 2 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE; o += 2 + n8;
      w[o] = L0C1_OP_DUAL_PRUNE;
      if (!rej_obbt("unseen_x_nan_self_cert_v8", pbn, w, true)) return false;
    }
    /* H30: BWF1 f32 hardening tests (R2 P0-1, R3 P1-1, R2 P2-3) */
    {
      if (bwen_l0_card_f32_prob_bytes(8, 6, 0ULL, L0F32_BWF1_FLAG_SCALE) != 0ULL) {
        std::printf("FAIL f32_flag_scale_not_rejected\n");
        return false;
      }
      std::vector<u8> tiny_pb(8, 0), cfg64(64, 0), wk(256, 0);
      if (bwen_l0_card_f32_solve_bytes(tiny_pb.data(), tiny_pb.size(),
                                       cfg64.data(), cfg64.size(), wk.data(), wk.size()) != 0ULL) {
        std::printf("FAIL f32_truncated_prob_buf\n");
        return false;
      }
      u64 n5 = 5, p2 = 2;
      f64 X5[10] = {1,2,3,4,5, 2,1,4,3,2};
      f64 y5[5] = {1,1,1,1,1}, lo2[2] = {0,0}, hi2[2] = {5,5};
      f64 lp2[2] = {0,0}, ln2[2] = {0,0}, rho2[2] = {1e-4,1e-4};
      auto bwf = make_bwf1_buf(n5, p2, X5, y5, lo2, hi2, lp2, ln2, rho2);
      /* Over-sized blen > expect must be rejected (R3 P1-1) */
      std::vector<u8> bwf_long = bwf;
      bwf_long.resize(bwf.size() + 8, 0);
      L0fProb pf;
      if (l0f_parse_bwf1(bwf_long.data(), bwf_long.size(), &pf)) {
        std::printf("FAIL f32_blen_gt_expect_accepted\n");
        return false;
      }
      /* Non-zero SIMD tail padding at i=5 (n=5, n_pad=8) must be rejected (R2 P2-3) */
      std::vector<u8> bwf_pad = bwf;
      f32 bad_pad = 1.0f;
      std::memcpy(bwf_pad.data() + L0F32_BWF1_HDR_BYTES + 5 * 4, &bad_pad, 4);
      if (l0f_parse_bwf1(bwf_pad.data(), bwf_pad.size(), &pf)) {
        std::printf("FAIL f32_nonzero_tail_padding_accepted\n");
        return false;
      }
    }
    /* H31-H35: EVEX-512 Verbatim OP_FRONTIER_DEFER (tag 16) + SHARD_INIT (0x20) */
    {
      auto run_sh_v8 = [&](const std::vector<u64> &w, bool has_obbt) -> u64 {
        std::vector<u8> c(w.size() * 8);
        std::memcpy(c.data(), w.data(), c.size());
        u64 wn = l0c1_work_bytes(n8, p6, 1ULL, 8ULL) + (has_obbt ? p6 * 8ULL : 0ULL);
        std::vector<u8> wk(wn + 64ULL, 0x55);
        return bwen_l0_card_check_v8_bytes(pbuf6.data(), pbuf6.size(), c.data(), c.size(),
                                           wk.data(), wn);
      };
      auto mk_sh_hdr_v8 = [&](std::vector<u64> &w, u64 fl_extra, u64 nev) -> size_t {
        w[0] = L0C1_MAGIC; w[1] = L0C1_VERSION;
        f64 tol = 1e-4; std::memcpy(&w[2], &tol, 8);
        w[3] = fl_extra | (1ULL << 8ULL) | (8ULL << 16ULL);
        w[4] = 2ULL; w[5] = 0ULL; w[6] = 0ULL; w[7] = nev;
        return 8 + p6;
      };
      /* Positive: SHARD_INIT + OP_FRONTIER_DEFER -> MUST ACCEPT (rc == 1) */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + 4, 0);
        size_t o = mk_sh_hdr_v8(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER, 2ULL);
        u8 ass[8] = {L0C1_FIXED1, L0C1_FIXED0, L0C1_UNDEC, L0C1_UNDEC,
                     L0C1_UNDEC, L0C1_UNDEC, 0u, 0u};
        w[o] = 0ULL; std::memcpy(&w[o + 1], ass, 8); o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        std::memcpy(&w[o + 3], ass, 8);
        if (run_sh_v8(w, false) != 1ULL) {
          std::printf("FAIL v8_positive_shard_init_defer rejected\n"); return false;
        }
      }
      /* H31: OP_FRONTIER_DEFER without SHARD_DEFER flag -> REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr_v8(w, 0ULL, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh_v8(w, false) != 0ULL) {
          std::printf("FAIL v8_H31 defer_without_flag accepted\n"); return false;
        }
      }
      /* H32: OP_FRONTIER_DEFER wrong verbatim assign -> REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr_v8(w, L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL; w[o + 3] = 2ULL;
        if (run_sh_v8(w, false) != 0ULL) {
          std::printf("FAIL v8_H32 defer_wrong_assign accepted\n"); return false;
        }
      }
      /* H33: SHARD_INIT non-zero padding -> REJECT */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + 4, 0);
        size_t o = mk_sh_hdr_v8(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = 0ULL; w[o + 1] = (1ULL << 48ULL); o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 2ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh_v8(w, false) != 0ULL) {
          std::printf("FAIL v8_H33 shard_init_nonzero_pad accepted\n"); return false;
        }
      }
      /* H34: SHARD_INIT + OP_OBBT_TIGHTEN DUAL_XJ -> REJECT */
      {
        std::vector<u64> w(8 + p6 + 2 + 4 + (3 + n8) + 4, 0);
        size_t o = mk_sh_hdr_v8(w, L0C1_FLAG_SHARD_INIT | L0C1_FLAG_SHARD_DEFER | L0C1_FLAG_OBBT,
                                3ULL);
        w[o] = 0ULL; w[o + 1] = 0ULL; o += 2;
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_OBBT_TIGHTEN; w[o + 1] = L0C1_OBBT_DUAL_XJ; w[o + 2] = 0ULL; o += 3 + n8;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 2ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh_v8(w, true) != 0ULL) {
          std::printf("FAIL v8_H34 shard_init_obbt_dual_xj accepted\n"); return false;
        }
      }
      /* H35: Reserved flag bit 0x40 -> REJECT */
      {
        std::vector<u64> w(8 + p6 + 4 + 4, 0);
        size_t o = mk_sh_hdr_v8(w, 0x40ULL | L0C1_FLAG_SHARD_DEFER, 2ULL);
        w[o] = L0C1_OP_SPARSE_BETA; w[o + 1] = 1ULL; w[o + 2] = 0ULL;
        f64 b0 = 0.5; std::memcpy(&w[o + 3], &b0, 8); o += 4;
        w[o] = L0C1_OP_FRONTIER_DEFER; w[o + 1] = 1ULL; w[o + 2] = 0ULL; w[o + 3] = 0ULL;
        if (run_sh_v8(w, false) != 0ULL) {
          std::printf("FAIL v8_H35 reserved_bit_0x40 accepted\n"); return false;
        }
      }
    }
  }
  std::printf("PASS hostile_tampering_v8 (35/35 OBBT + EL0PS + BWF1 + SHARD attacks rejected)\n");
  return true;
}

static bool test_obbt_v8_e2e(void) {
  std::mt19937_64 rng(40415ULL);
  std::uniform_real_distribution<f64> ud(0.0, 1.0);
  u64 n = 32, p = 24, K = 3, M = 1;
  std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, 20.0),
      lp(p, 0.0), ln(p, 0.0), rho(p, 0.0), lam0(p, 0.0);
  for (u64 i = 0; i < n * p; ++i) X[i] = ud(rng);
  for (u64 i = 0; i < n; ++i) y[i] = 1.5 * X[0 * n + i] + 0.9 * X[5 * n + i] + 0.05 * ud(rng);
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EMIT_L0C1;
  auto cfg = make_fast_cfg(1e-7, 20000, fl, K, M, lam0.data(), nullptr, p);
  auto r = run_s1_to_v8(pbuf, cfg, n, p, K, M);
  u64 fl2 = r.cert.size() >= 32 ? rd_u64(r.cert.data(), 24) : 0ULL;
  if (!r.s1_ok || !r.s2_ok || (fl2 & L0C1_FLAG_OBBT) == 0ULL) {
    std::printf("FAIL e2e_v8_obbt_pure_bss: s1=%d s2=%d fl2=0x%llx err=%llu\n",
                (int)r.s1_ok, (int)r.s2_ok, (unsigned long long)fl2,
                (unsigned long long)r.s2_err);
    return false;
  }
  std::printf("PASS e2e_v8_obbt_pure_bss     nodes=%llu leaves=%llu s2=%.2fms\n",
              (unsigned long long)r.s1_nodes, (unsigned long long)r.s2_leaves, r.s2_ms);
  return true;
}

int main(void) {
  if (!test_dot4_v8_unit()) return 1;
  if (!test_e2e_v8_synthetic()) return 1;
  if (!test_obbt_v8_e2e()) return 1;
  if (!test_hostile_tampering_v8()) return 1;
  std::printf("\nALL L0C1 AVX-512 & F32 CHECKER TESTS: PASSED\n");
  return 0;
}
