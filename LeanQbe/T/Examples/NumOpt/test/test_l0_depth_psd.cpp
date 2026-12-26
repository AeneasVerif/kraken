/*
 * test_l0_depth_psd.cpp - Comprehensive C++17 ASan+UBSan+O3 verification suite for Upgrade 1B
 * (T2b_DepthPSD: Depth-Triggered Subspace SDD AM-GM PSD Lifting + OP_PSD_SCREEN + R1 P1-5 rb_hi).
 *
 * Verifies:
 *   1. Noninvasive ABI invariants (sizeof(BwenL0C1State)==312, sizeof(BwenL0C1PsdState)==144,
 *      zero extra Stage-1/Stage-2 workspace & zero L0C1_FLAG_NODE_PSD when flag is off).
 *   2. Brute-force C(p, K) exact oracle across 17 diverse instances (p<=n, wide p>n depth-PSD,
 *      Pure BSS, rho=1e-4, Top-M=5 + COMP_DISTINCT, exact_k, MinEffect, boxed L1+lam0 R1 P1-5,
 *      rank-deficient duplicates, and OBBT+DepthPSD combined) verified under BOTH AVX2
 *      (bwen_l0_card_check_bytes) AND EVEX-512 (bwen_l0_card_check_v8_bytes) — 100% rc == 1.
 *   3. Flag-off bit-exact parity check (DEPTH_PSD off vs baseline work bytes, 0 PSD bit/work).
 *   4. 16 hostile tampering attacks + positive controls under BOTH AVX2 and EVEX-512 checkers.
 */

#include "iv64.h"
#include "bwen_l0_card_fast.h"

namespace chk_avx2 {
#include "bwen_l0_card_checker.h"
}  // namespace chk_avx2

#undef LEANQBE_NUMOPT_BWEN_L0_CARD_KKT_OBBT_H
#undef LEANQBE_NUMOPT_BWEN_L0_CARD_DEPTH_PSD_H
#define L0C1_FORCE_V8 1
namespace chk_avx512 {
#include "bwen_l0_card_checker_avx512.h"
}  // namespace chk_avx512

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <random>
#include <set>
#include <string>
#include <vector>

static_assert(sizeof(chk_avx2::BwenL0C1State) == 312ULL, "BwenL0C1State must remain 312 bytes");
static_assert(sizeof(chk_avx512::BwenL0C1State) == 312ULL, "AVX512 BwenL0C1State must be 312 B");
static_assert(sizeof(chk_avx2::BwenL0C1PsdState) == 144ULL, "BwenL0C1PsdState must be 144 bytes");
static_assert(sizeof(chk_avx512::BwenL0C1PsdState) == 144ULL, "AVX512 PsdState must be 144 bytes");
static_assert(sizeof(L0CardTreeNode) == 56ULL, "L0CardTreeNode must remain 56 bytes");
static_assert(sizeof(L0CardEmitScr) == 32ULL, "L0CardEmitScr must remain 32 bytes");
static_assert(sizeof(L0CardEmitMeta) == 48ULL, "L0CardEmitMeta must remain 48 bytes");

namespace {

static void wr_u64(std::vector<u8> &b, size_t o, u64 v) { std::memcpy(b.data() + o, &v, 8); }
static void wr_f64(std::vector<u8> &b, size_t o, f64 v) { std::memcpy(b.data() + o, &v, 8); }
static u64 rd_u64(const u8 *b, size_t o) { u64 v = 0; std::memcpy(&v, b + o, 8); return v; }
static f64 rd_f64(const u8 *b, size_t o) { f64 v = 0; std::memcpy(&v, b + o, 8); return v; }

static const L0CardState *inspect_st(const u8 *work, u64 p, u64 k_cap, u64 pool_m) {
  u64 off = L0_CARD_FAST_OUT_HDR + p * 8ULL + pool_m * 16ULL;
  off += bwen_align8(pool_m * k_cap * 4ULL) + pool_m * k_cap * 8ULL;
  off += bwen_align8((u64)sizeof(BwenProb));
  return reinterpret_cast<const L0CardState *>(work + off);
}

static u64 checker_work_bytes_flags(u64 n, u64 p, u64 m, u64 md, u64 flags) {
  u64 need = chk_avx2::l0c1_work_bytes(n, p, m, md);
  if (need == 0ULL) return 0ULL;
  if ((flags & L0C1_FLAG_OBBT) != 0ULL) need += p * 8ULL;
  if ((flags & L0C1_FLAG_NODE_PSD) != 0ULL) need += chk_avx2::l0c1_psd_extra_bytes(n, p);
  return need;
}

static std::vector<u8> make_prob_buf(u64 n, u64 p, const f64 *X, const f64 *y,
                                     const f64 *lo, const f64 *hi,
                                     const f64 *lp, const f64 *ln, const f64 *rho) {
  u64 sz = chk_avx2::l0c1_prob_bytes_size(n, p, 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, L0C1_BWN1_MAGIC); wr_u64(buf, 8, L0C1_BWN1_VERSION);
  wr_u64(buf, 16, n); wr_u64(buf, 24, p);
  wr_u64(buf, 32, 0ULL); wr_u64(buf, 40, 0ULL); wr_u64(buf, 48, 0ULL); wr_u64(buf, 56, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  auto put = [&](const f64 *src, size_t cnt) {
    std::memcpy(buf.data() + off, src, cnt * 8); off += cnt * 8;
  };
  put(X, n * p); put(y, n); put(lp, p); put(ln, p); put(rho, p); put(lo, p); put(hi, p);
  return buf;
}

static std::vector<u8> make_fast_cfg(f64 tol, u64 max_nodes, u64 flags, u64 K, u64 M,
                                     f64 delta_min, const f64 *lam0, const u32 *comp_id, u64 p) {
  size_t sz = L0_CARD_FAST_CFG_HDR + p * 8 + (comp_id ? bwen_align8(p * 4ULL) : 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_f64(buf, 0, tol); wr_u64(buf, 8, max_nodes); wr_u64(buf, 16, flags);
  wr_u64(buf, 24, K); wr_u64(buf, 32, M); wr_u64(buf, 40, 0ULL);
  if ((flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) wr_f64(buf, 48, delta_min);
  else wr_u64(buf, 48, 0ULL);
  if (lam0) std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR, lam0, p * 8);
  if (comp_id) std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR + p * 8, comp_id, p * 4);
  return buf;
}

static f64 solve_subset_exact(u64 n, u64 p, const f64 *X, const f64 *y,
                              const f64 *lo, const f64 *hi, const f64 *lp,
                              const f64 *ln, const f64 *rho, const f64 *lam0,
                              f64 delta_min, const std::vector<u32> &supp,
                              std::vector<u32> &nz_supp) {
  nz_supp.clear();
  (void)p;
  size_t m = supp.size();
  f64 y2 = 0.0;
  for (u64 i = 0; i < n; ++i) y2 += y[i] * y[i];
  if (m == 0) return 0.5 * y2;
  std::vector<f64> G(m * m, 0.0), b(m, 0.0), x(m, 0.0);
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a];
    for (u64 i = 0; i < n; ++i) b[a] += X[ca * n + i] * y[i];
    for (size_t c = 0; c < m; ++c) {
      u32 cc = supp[c];
      f64 g = 0.0;
      for (u64 i = 0; i < n; ++i) g += X[ca * n + i] * X[cc * n + i];
      G[a * m + c] = g;
    }
    G[a * m + a] += rho[ca];
  }
  if (delta_min <= 0.0) {
    for (int it = 0; it < 4000; ++it) {
      f64 md = 0.0;
      for (size_t a = 0; a < m; ++a) {
        u32 ca = supp[a];
        f64 g = b[a];
        for (size_t c = 0; c < m; ++c) if (c != a) g -= G[a * m + c] * x[c];
        f64 den = G[a * m + a];
        f64 nx = 0.0;
        if (den > 1e-18) {
          if (g > lp[ca] && hi[ca] > 0.0) nx = std::min(hi[ca], (g - lp[ca]) / den);
          else if (g < -ln[ca] && lo[ca] < 0.0) nx = std::max(lo[ca], (g + ln[ca]) / den);
        }
        md = std::max(md, std::fabs(nx - x[a]));
        x[a] = nx;
      }
      if (md < 1e-13) break;
    }
    f64 r2 = 0.0;
    for (u64 i = 0; i < n; ++i) {
      f64 r = y[i];
      for (size_t a = 0; a < m; ++a) r -= X[supp[a] * n + i] * x[a];
      r2 += r * r;
    }
    f64 pen = 0.0;
    for (size_t a = 0; a < m; ++a) {
      u32 ca = supp[a];
      if (x[a] != 0.0) {
        nz_supp.push_back(ca);
        pen += lam0[ca] + 0.5 * rho[ca] * x[a] * x[a] +
               (x[a] > 0.0 ? lp[ca] * x[a] : ln[ca] * (-x[a]));
      }
    }
    return 0.5 * r2 + pen;
  }
  f64 best_obj = std::numeric_limits<f64>::infinity();
  for (u32 sm = 0; sm < (1u << m); ++sm) {
    bool feas = true;
    std::vector<f64> slo(m), shi(m);
    for (size_t a = 0; a < m; ++a) {
      u32 ca = supp[a];
      if ((sm >> a) & 1u) {
        slo[a] = std::max(lo[ca], delta_min); shi[a] = hi[ca];
      } else {
        slo[a] = lo[ca]; shi[a] = std::min(hi[ca], -delta_min);
      }
      if (slo[a] > shi[a]) { feas = false; break; }
      x[a] = (slo[a] > 0.0) ? slo[a] : shi[a];
    }
    if (!feas) continue;
    for (int it = 0; it < 2000; ++it) {
      f64 md = 0.0;
      for (size_t a = 0; a < m; ++a) {
        u32 ca = supp[a];
        f64 g = b[a];
        for (size_t c = 0; c < m; ++c) if (c != a) g -= G[a * m + c] * x[c];
        f64 den = G[a * m + a];
        f64 pen_lin = (slo[a] > 0.0) ? lp[ca] : -ln[ca];
        f64 nx = (den > 1e-18) ? ((g - pen_lin) / den) : x[a];
        if (nx < slo[a]) nx = slo[a];
        if (nx > shi[a]) nx = shi[a];
        md = std::max(md, std::fabs(nx - x[a]));
        x[a] = nx;
      }
      if (md < 1e-13) break;
    }
    f64 r2 = 0.0;
    for (u64 i = 0; i < n; ++i) {
      f64 r = y[i];
      for (size_t a = 0; a < m; ++a) r -= X[supp[a] * n + i] * x[a];
      r2 += r * r;
    }
    f64 pen = 0.0;
    for (size_t a = 0; a < m; ++a) {
      u32 ca = supp[a];
      pen += lam0[ca] + 0.5 * rho[ca] * x[a] * x[a] +
             (x[a] > 0.0 ? lp[ca] * x[a] : ln[ca] * (-x[a]));
    }
    if (0.5 * r2 + pen < best_obj) { best_obj = 0.5 * r2 + pen; nz_supp = supp; }
  }
  return best_obj;
}

static std::vector<f64> brute_force_topM(u64 n, u64 p, const f64 *X, const f64 *y,
                                         const f64 *lo, const f64 *hi,
                                         const f64 *lp, const f64 *ln,
                                         const f64 *rho, const f64 *lam0,
                                         u64 K, u64 M, bool exact_k, f64 delta_min,
                                         const std::vector<u32> *comp_id,
                                         bool dedup_comp) {
  std::vector<std::pair<f64, std::vector<u32>>> items;
  std::vector<u32> cur;
  auto dfs = [&](auto &&self, u32 start, u64 rem) -> void {
    if (!exact_k || cur.size() == K) {
      std::vector<u32> nzs;
      f64 o = solve_subset_exact(n, p, X, y, lo, hi, lp, ln, rho, lam0, delta_min, cur, nzs);
      if (std::isfinite(o)) {
        std::vector<u32> key;
        if (dedup_comp && comp_id != nullptr) {
          for (u32 c : nzs) key.push_back((*comp_id)[c]);
          std::sort(key.begin(), key.end());
        } else {
          key = nzs;
        }
        items.push_back({o, key});
      }
    }
    if (rem == 0) return;
    for (u32 j = start; j < p; ++j) {
      if (comp_id != nullptr) {
        bool clash = false;
        for (u32 c : cur) if ((*comp_id)[c] == (*comp_id)[j]) { clash = true; break; }
        if (clash) continue;
      }
      cur.push_back(j);
      self(self, j + 1, rem - 1);
      cur.pop_back();
    }
  };
  dfs(dfs, 0, K);
  std::sort(items.begin(), items.end(),
            [](const auto &a, const auto &b) { return a.first < b.first; });
  std::vector<f64> objs;
  std::set<std::vector<u32>> seen;
  for (const auto &it : items) {
    if (seen.insert(it.second).second) {
      objs.push_back(it.first);
      if (objs.size() == M) break;
    }
  }
  return objs;
}

struct OracleCase {
  std::string name;
  u64 n, p, K, M;
  bool exact_k, comp_d, use_obbt;
  f64 delta_min;
  std::vector<f64> X, y, lo, hi, lp, ln, rho, lam0;
  std::vector<u32> comp_id;
};

static OracleCase make_case(const std::string &name, u64 n, u64 p, u64 K, u64 M,
                            bool nonneg_X, bool nonneg_b, f64 hi_val, f64 rho_val,
                            f64 l1_val, f64 lam0_val, f64 corr, u64 clique_sz,
                            bool exact_k, bool comp_d, bool distinct_clique_comps,
                            f64 delta_min, bool make_rank_def, bool use_obbt, u64 seed) {
  OracleCase oc;
  oc.name = name; oc.n = n; oc.p = p; oc.K = K; oc.M = M;
  oc.exact_k = exact_k; oc.comp_d = comp_d; oc.use_obbt = use_obbt; oc.delta_min = delta_min;
  oc.X.assign(n * p, 0.0); oc.y.assign(n, 0.0);
  oc.lo.assign(p, nonneg_b ? 0.0 : -hi_val);
  oc.hi.assign(p, hi_val);
  oc.lp.assign(p, l1_val); oc.ln.assign(p, l1_val);
  oc.rho.assign(p, rho_val); oc.lam0.assign(p, lam0_val);
  std::mt19937_64 rng(seed);
  std::normal_distribution<f64> nd(0.0, 1.0);
  std::uniform_real_distribution<f64> ud(0.0, 1.0);
  for (u64 j = 0; j < p; ++j) {
    u64 anchor = (clique_sz >= 2) ? ((j / clique_sz) * clique_sz) : j;
    for (u64 i = 0; i < n; ++i) {
      f64 v = nonneg_X ? std::fabs(nd(rng)) : nd(rng);
      if (j > anchor && corr > 0.0) {
        v = corr * oc.X[anchor * n + i] + std::sqrt(std::max(0.0, 1.0 - corr * corr)) * v;
        if (nonneg_X && v < 0.0) v = 0.0;
      }
      oc.X[j * n + i] = v;
    }
    if (make_rank_def && j == p - 1 && p >= 2) {
      for (u64 i = 0; i < n; ++i) oc.X[j * n + i] = oc.X[(j - 1) * n + i];
    }
    f64 n2 = 0.0;
    for (u64 i = 0; i < n; ++i) n2 += oc.X[j * n + i] * oc.X[j * n + i];
    f64 inv = 1.0 / std::sqrt(std::max(n2, 1e-18));
    for (u64 i = 0; i < n; ++i) oc.X[j * n + i] *= inv;
  }
  for (u64 t = 0; t < std::min<u64>(K, p); ++t) {
    u64 col = (t < 2 && clique_sz >= 2) ? t : ((t * 3 + 1) % p);
    f64 amp = nonneg_b ? (0.8 + 1.2 * ud(rng)) : ((t % 2 ? 1.0 : -1.0) * (0.8 + 1.2 * ud(rng)));
    for (u64 i = 0; i < n; ++i) oc.y[i] += amp * oc.X[col * n + i];
  }
  for (u64 i = 0; i < n; ++i) oc.y[i] += 0.06 * nd(rng);
  if (comp_d) {
    oc.comp_id.resize(p);
    if (distinct_clique_comps) {
      u64 nc = std::max<u64>(clique_sz + 2, p / 2 + 1);
      for (u64 j = 0; j < p; ++j) oc.comp_id[j] = static_cast<u32>(j % nc);
    } else {
      for (u64 j = 0; j < p; ++j) oc.comp_id[j] = static_cast<u32>(j / 2);
    }
  }
  return oc;
}

static bool run_checker_both(const std::vector<u8> &pbuf, const std::vector<u64> &cw,
                             u64 &err_avx2, u64 &err_v8, bool &ok_v8_out) {
  u64 n = rd_u64(pbuf.data(), 16);
  u64 p = rd_u64(pbuf.data(), 24);
  u64 flags = cw.size() > 3 ? cw[3] : 0ULL;
  u64 m2 = (flags >> 8ULL) & 255ULL;
  u64 md2 = (flags >> 16ULL) & 65535ULL;
  if (m2 == 0) m2 = 1;
  if (md2 == 0) md2 = p + 2;
  u64 w2_need = checker_work_bytes_flags(n, p, m2, md2, flags);
  if (w2_need == 0) w2_need = 4096;
  std::vector<u8> w_avx2(w2_need, 0), w_v8(w2_need, 0);
  u64 rc_a = chk_avx2::bwen_l0_card_check_bytes(
      pbuf.data(), pbuf.size(), reinterpret_cast<const u8 *>(cw.data()),
      cw.size() * 8ULL, w_avx2.data(), w2_need);
  u64 rc_v = chk_avx512::bwen_l0_card_check_v8_bytes(
      pbuf.data(), pbuf.size(), reinterpret_cast<const u8 *>(cw.data()),
      cw.size() * 8ULL, w_v8.data(), w2_need);
  err_avx2 = rd_u64(w_avx2.data(), 32);
  err_v8 = rd_u64(w_v8.data(), 32);
  ok_v8_out = (rc_v == 1ULL);
  return rc_a == 1ULL;
}

static int run_hostile_tampering_suite() {
  int fails = 0;
  auto expect_reject = [&](const char *name, const std::vector<u8> &pbuf,
                           const std::vector<u64> &cw, u64 expect_err = 0ULL) {
    u64 ea = 0, ev = 0;
    bool ok_v = false;
    bool ok_a = run_checker_both(pbuf, cw, ea, ev, ok_v);
    if (ok_a || ok_v) {
      std::fprintf(stderr, "SECURITY FAIL: Attack '%s' ACCEPTED (avx2=%d, v8=%d)!\n",
                   name, ok_a ? 1 : 0, ok_v ? 1 : 0);
      ++fails;
    } else if (ea == L0C1_ERR_BAD_BUF || ev == L0C1_ERR_BAD_BUF) {
      std::fprintf(stderr, "TEST BUG: Attack '%s' hit BAD_BUF (ea=%llu, ev=%llu)!\n",
                   name, (unsigned long long)ea, (unsigned long long)ev);
      ++fails;
    } else if (ea != ev) {
      std::fprintf(stderr, "PARITY FAIL: Attack '%s' err mismatch (avx2=%llu, v8=%llu)!\n",
                   name, (unsigned long long)ea, (unsigned long long)ev);
      ++fails;
    } else if (expect_err != 0ULL && ea != expect_err) {
      std::fprintf(stderr, "ERR CODE FAIL: Attack '%s' got err=%llu expected %llu!\n",
                   name, (unsigned long long)ea, (unsigned long long)expect_err);
      ++fails;
    } else {
      std::printf("  [PASS] Rejected by AVX2 & EVEX-512 (rc=0, err=%llu): %s\n",
                  (unsigned long long)ea, name);
    }
  };
  auto expect_accept = [&](const char *name, const std::vector<u8> &pbuf,
                           const std::vector<u64> &cw) {
    u64 ea = 0, ev = 0;
    bool ok_v = false;
    bool ok_a = run_checker_both(pbuf, cw, ea, ev, ok_v);
    if (!ok_a || !ok_v) {
      std::fprintf(stderr, "CONTROL FAIL: '%s' REJECTED (avx2=%d err=%llu, v8=%d err=%llu)!\n",
                   name, ok_a ? 1 : 0, (unsigned long long)ea,
                   ok_v ? 1 : 0, (unsigned long long)ev);
      ++fails;
    } else {
      std::printf("  [PASS] Positive control accepted by AVX2 & EVEX-512 (rc=1): %s\n", name);
    }
  };

  auto oc = make_case("tamper_base", 8, 6, 2, 1, false, false, 10.0, 1e-3, 0.0, 0.0,
                      0.97, 3, false, false, false, 0.0, false, false, 777);
  auto pbuf = make_prob_buf(oc.n, oc.p, oc.X.data(), oc.y.data(),
                            oc.lo.data(), oc.hi.data(), oc.lp.data(), oc.ln.data(), oc.rho.data());
  auto mk_hdr = [&](u64 p_dim, u64 flags, u64 K, u64 n_ev) {
    std::vector<u64> cw(8, 0);
    cw[0] = L0C1_MAGIC; cw[1] = L0C1_VERSION;
    cw[2] = c0_f64_to_bits(1e-4);
    cw[3] = flags | (1ULL << 8ULL) | ((p_dim + 2ULL) << 16ULL);
    cw[4] = K; cw[5] = 0ULL; cw[6] = 0ULL; cw[7] = n_ev;
    for (u64 j = 0; j < p_dim; ++j) cw.push_back(c0_f64_to_bits(0.0));
    return cw;
  };
  auto push_sparse0 = [](std::vector<u64> &cw) {
    cw.push_back(L0C1_OP_SPARSE_BETA); cw.push_back(0ULL);
  };
  auto push_valid_id_psd = [](std::vector<u64> &cw, u64 m) {
    cw.push_back(L0C1_OP_NODE_PSD);
    for (u64 a = 0; a < m; ++a) cw.push_back(c0_f64_to_bits(0.5));
    for (u64 a = 0; a < m; ++a) {
      for (u64 b = 0; b <= a; ++b) {
        cw.push_back(c0_f64_to_bits(a == b ? std::sqrt(0.5) : 0.0));
      }
    }
  };

  /* Identity-column problem n=8, p=6 (nonneg so also valid for OBBT!) */
  std::vector<f64> Xi(oc.n * oc.p, 0.0), yi(oc.n, 0.0), loi(oc.p, 0.0), hii(oc.p, 10.0);
  std::vector<f64> lpi(oc.p, 0.0), lni(oc.p, 0.0), rhoi(oc.p, 1.0);
  for (u64 j = 0; j < oc.p; ++j) Xi[j * oc.n + j] = 1.0;
  auto pbuf_id = make_prob_buf(oc.n, oc.p, Xi.data(), yi.data(), loi.data(), hii.data(),
                               lpi.data(), lni.data(), rhoi.data());

  /* Control 0a: Valid OP_NODE_PSD + OP_BRANCH + OP_PSD_PRUNE + OP_PSD_MC_PRUNE */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 5);
    push_sparse0(cw);
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_BRANCH); cw.push_back(0ULL);
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(L0C1_OP_PSD_MC_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(2ULL);
    cw.push_back(L0C1_WEIGHT_ONE / 2ULL); cw.push_back(L0C1_WEIGHT_ONE / 2ULL);
    for (u64 t = 0; t < 2ULL * oc.p; ++t) cw.push_back(c0_f64_to_bits(0.0));
    expect_accept("0a. Positive control (OP_NODE_PSD + OP_PSD_PRUNE + OP_PSD_MC_PRUNE)", pbuf_id, cw);
  }

  /* Control 0b: Valid L0C1_FLAG_OBBT | L0C1_FLAG_NODE_PSD combined (verifies eff_hi + psd offset!) */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_OBBT | L0C1_FLAG_NODE_PSD, 2, 4);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_OBBT_TIGHTEN); cw.push_back(L0C1_OBBT_PRIMAL_XJ);
    cw.push_back(c0_f64_to_bits(0.0));
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_accept("0b. Positive control (OBBT + OP_NODE_PSD combined tail layout)", pbuf_id, cw);
  }

  /* Attack 1: Invalid L breaking SDD (r_eff < 0) */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_NODE_PSD);
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.01));
    u64 tri = (oc.p * (oc.p + 1)) / 2;
    for (u64 t = 0; t < tri; ++t) cw.push_back(c0_f64_to_bits(t == 0 ? 50.0 : 0.0));
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("1. Invalid L breaking SDD (r_eff < 0)", pbuf, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 2: NaN in OP_NODE_PSD L matrix */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_NODE_PSD);
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    u64 tri = (oc.p * (oc.p + 1)) / 2;
    for (u64 t = 0; t < tri; ++t) {
      cw.push_back(c0_f64_to_bits(t == 0 ? std::numeric_limits<f64>::quiet_NaN() : 0.0));
    }
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("2. NaN in OP_NODE_PSD L matrix", pbuf, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 3: NaN in OP_NODE_PSD B_diag */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_NODE_PSD);
    for (u64 a = 0; a < oc.p; ++a) {
      cw.push_back(c0_f64_to_bits(a == 0 ? std::numeric_limits<f64>::quiet_NaN() : 0.0));
    }
    u64 tri = (oc.p * (oc.p + 1)) / 2;
    for (u64 t = 0; t < tri; ++t) cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("3. NaN in OP_NODE_PSD B_diag", pbuf, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 4: NaN in OP_PSD_PRUNE eta vector */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) {
      cw.push_back(c0_f64_to_bits(a == 0 ? std::numeric_limits<f64>::quiet_NaN() : 0.0));
    }
    expect_reject("4. NaN in OP_PSD_PRUNE eta vector", pbuf_id, cw, L0C1_ERR_DUAL_NONFIN);
  }

  /* Attack 5: Sibling-subtree PSD scope leak (pop past owner_sp, THEN push sp BACK UP!) */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 7);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_BRANCH); cw.push_back(0ULL); /* sp=2: c1(top) has col0=1, c0 has col0=0 */
    push_valid_id_psd(cw, oc.p);                       /* owner_sp = 2 on c1 */
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0)); /* pops to sp=1 (< owner_sp!) */
    cw.push_back(L0C1_OP_BRANCH); cw.push_back(1ULL); /* pushes sp BACK UP to sp=2 on sibling c0! */
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("5. Sibling-subtree PSD scope leak (pop then push sp back up)",
                  pbuf_id, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 6: Sibling-subtree PSD scope leak after buffered OP_DUAL_PRUNE pop */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 7);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_BRANCH); cw.push_back(0ULL);
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_DUAL_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 i = 0; i < oc.n; ++i) cw.push_back(c0_f64_to_bits(0.0)); /* pops sp=1 via tile buffer */
    cw.push_back(L0C1_OP_BRANCH); cw.push_back(1ULL); /* pushes sp=2 on sibling */
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("6. Sibling PSD scope leak after buffered OP_DUAL_PRUNE pop",
                  pbuf_id, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 7: Oversized OP_NODE_PSD when m > n (wide 4x6 matrix) */
  {
    auto ocw = make_case("tamper_wide", 4, 6, 2, 1, false, false, 10.0, 1e-3, 0.0, 0.0,
                         0.95, 2, false, false, false, 0.0, false, false, 888);
    auto pbufw = make_prob_buf(ocw.n, ocw.p, ocw.X.data(), ocw.y.data(),
                               ocw.lo.data(), ocw.hi.data(), ocw.lp.data(),
                               ocw.ln.data(), ocw.rho.data());
    auto cw = mk_hdr(ocw.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    cw.push_back(L0C1_OP_NODE_PSD);
    for (u64 a = 0; a < ocw.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    u64 tri = (ocw.p * (ocw.p + 1)) / 2;
    for (u64 t = 0; t < tri; ++t) cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < ocw.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("7. Oversized OP_NODE_PSD on wide m > n matrix", pbufw, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 8: Direct subset-violation check in l0c1_psd_fill_cj (top[j]!=FIXED0 outside psd->cols) */
  {
    chk_avx2::BwenL0C1Prob prob;
    chk_avx2::l0c1_parse_prob_bytes(pbuf_id.data(), pbuf_id.size(), &prob);
    u64 need = checker_work_bytes_flags(oc.n, oc.p, 1, oc.p + 2, L0C1_FLAG_NODE_PSD);
    std::vector<u8> wb(need, 0);
    chk_avx2::BwenL0C1State st{};
    std::vector<u8> stack_assign(chk_avx2::l0c1_align8(oc.p), L0C1_UNDEC);
    std::vector<f64> cj_buf(oc.p, 0.0), tile_f64(128, 0.0);
    std::vector<u8> psd_tail(chk_avx2::l0c1_psd_extra_bytes(oc.n, oc.p), 0);
    chk_avx2::l0c1_psd_init(psd_tail.data(), oc.n, oc.p);
    auto *psd = reinterpret_cast<chk_avx2::BwenL0C1PsdState *>(psd_tail.data());
    /* psd->cols only covers {1, 2, 3, 4, 5}, while top[0] == UNDEC (outside cols!) */
    psd->m = oc.p - 1ULL;
    for (u64 a = 0; a < psd->m; ++a) psd->cols[a] = static_cast<u32>(a + 1ULL);
    psd->active = 1ULL; psd->owner_sp = 1ULL; psd->y2_ok = 1ULL; psd->y2_lo = 0.0;
    st.flags = L0C1_FLAG_NODE_PSD;
    st.sp = 1ULL; st.pool_len = 1ULL; st.pool_M = 1ULL;
    st.stride = chk_avx2::l0c1_align8(oc.p);
    st.stack_assign = stack_assign.data();
    st.cj_buf = cj_buf.data();
    st.tile_f64 = tile_f64.data();
    st.cur_pos = 0ULL;
    std::vector<u64> body(1ULL + psd->m, 0ULL);
    bool ok_sub = chk_avx2::l0c1_psd_fill_cj(&prob, body.data(), body.size(),
                                             L0C1_OP_PSD_PRUNE, &st, psd);
    if (ok_sub || st.cert.err_code != L0C1_ERR_BAD_CERT) {
      std::fprintf(stderr, "SECURITY FAIL: Attack 8 non-subset top[j]!=FIXED0 not rejected!\n");
      ++fails;
    } else {
      std::printf("  [PASS] Rejected non-subset top[j]!=FIXED0 outside psd->cols (err=%llu)\n",
                  (unsigned long long)st.cert.err_code);
    }
  }

  /* Attack 9: Nested OP_NODE_PSD while psd->active == 1 */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 5);
    push_sparse0(cw);
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_BRANCH); cw.push_back(0ULL);
    push_valid_id_psd(cw, oc.p); /* illegal nested OP_NODE_PSD! */
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("9. Nested OP_NODE_PSD while psd->active == 1", pbuf_id, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 10a-d: L0C1_FLAG_NODE_PSD == 0 with tags 18, 19, 20, 21 */
  {
    auto cw18 = mk_hdr(oc.p, 0ULL, 2, 2);
    push_sparse0(cw18); push_valid_id_psd(cw18, oc.p);
    expect_reject("10a. FLAG_NODE_PSD==0 with tag 18 (OP_NODE_PSD)",
                  pbuf_id, cw18, L0C1_ERR_BAD_CERT);

    auto cw19 = mk_hdr(oc.p, 0ULL, 2, 2);
    push_sparse0(cw19); cw19.push_back(L0C1_OP_PSD_PRUNE); cw19.push_back(0ULL);
    for (u64 a = 0; a < oc.p; ++a) cw19.push_back(0ULL);
    expect_reject("10b. FLAG_NODE_PSD==0 with tag 19 (OP_PSD_PRUNE)",
                  pbuf_id, cw19, L0C1_ERR_BAD_CERT);

    auto cw20 = mk_hdr(oc.p, 0ULL, 2, 2);
    push_sparse0(cw20); cw20.push_back(L0C1_OP_PSD_MC_PRUNE);
    cw20.push_back(0ULL); cw20.push_back(1ULL); cw20.push_back(L0C1_WEIGHT_ONE);
    for (u64 a = 0; a < oc.p; ++a) cw20.push_back(0ULL);
    expect_reject("10c. FLAG_NODE_PSD==0 with tag 20 (OP_PSD_MC_PRUNE)",
                  pbuf_id, cw20, L0C1_ERR_BAD_CERT);

    auto cw21 = mk_hdr(oc.p, 0ULL, 2, 2);
    push_sparse0(cw21); cw21.push_back(L0C1_OP_PSD_SCREEN);
    cw21.push_back(0ULL); cw21.push_back(1ULL); cw21.push_back(1ULL);
    cw21.push_back(L0C1_WEIGHT_ONE); cw21.push_back(0ULL);
    for (u64 a = 0; a < oc.p; ++a) cw21.push_back(0ULL);
    expect_reject("10d. FLAG_NODE_PSD==0 with tag 21 (OP_PSD_SCREEN)",
                  pbuf_id, cw21, L0C1_ERR_BAD_CERT);
  }

  /* Attack 11: Reserved header flag bit 7 (128ULL) */
  {
    auto cw = mk_hdr(oc.p, 128ULL, 2, 1);
    push_sparse0(cw);
    expect_reject("11. Reserved header flag bit 7 (128ULL)", pbuf_id, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 12: Bad dyadic weights in OP_PSD_MC_PRUNE (sum != 2^48) */
  {
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_PSD_MC_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    cw.push_back(2ULL);
    cw.push_back(L0C1_WEIGHT_ONE / 2ULL); cw.push_back(L0C1_WEIGHT_ONE / 2ULL - 1ULL);
    for (u64 t = 0; t < 2ULL * oc.p; ++t) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("12. Bad dyadic weights sum != 2^48 in OP_PSD_MC_PRUNE",
                  pbuf_id, cw, L0C1_ERR_BAD_CERT);
  }

  /* Attack 13: OP_PSD_PRUNE with gap > tol (nonzero y, eta=0 -> D_lo < P_hi) */
  {
    std::vector<f64> y_nz(oc.n, 0.0);
    y_nz[0] = 2.0;
    auto pbuf_nz = make_prob_buf(oc.n, oc.p, Xi.data(), y_nz.data(), loi.data(), hii.data(),
                                 lpi.data(), lni.data(), rhoi.data());
    auto cw = mk_hdr(oc.p, L0C1_FLAG_NODE_PSD, 2, 3);
    push_sparse0(cw);
    push_valid_id_psd(cw, oc.p);
    cw.push_back(L0C1_OP_PSD_PRUNE); cw.push_back(c0_f64_to_bits(0.0));
    for (u64 a = 0; a < oc.p; ++a) cw.push_back(c0_f64_to_bits(0.0));
    expect_reject("13. OP_PSD_PRUNE with gap above tol", pbuf_nz, cw, L0C1_ERR_GAP_ABOVE_TOL);
  }

  /* Attack 14: n = 1 (mc < 2, m_cap = 0) with FLAG_NODE_PSD: valid cert passes, OP_NODE_PSD fails */
  {
    std::vector<f64> X1(4, 1.0), y1(1, 0.0), lo1(4, 0.0), hi1(4, 5.0);
    std::vector<f64> lp1(4, 0.0), ln1(4, 0.0), rho1(4, 1.0);
    auto pbuf1 = make_prob_buf(1, 4, X1.data(), y1.data(), lo1.data(), hi1.data(),
                               lp1.data(), ln1.data(), rho1.data());
    if (chk_avx2::l0c1_psd_extra_bytes(1, 4) != 144ULL) {
      std::fprintf(stderr, "FAIL: l0c1_psd_extra_bytes(1, 4) != 144\n");
      ++fails;
    }
    auto cw_ok = mk_hdr(4, L0C1_FLAG_NODE_PSD, 1, 2);
    push_sparse0(cw_ok);
    cw_ok.push_back(L0C1_OP_DUAL_PRUNE); cw_ok.push_back(0ULL); cw_ok.push_back(0ULL);
    expect_accept("14a. n=1 (mc<2) with FLAG_NODE_PSD and no OP_NODE_PSD", pbuf1, cw_ok);

    auto cw_bad = mk_hdr(4, L0C1_FLAG_NODE_PSD, 1, 2);
    push_sparse0(cw_bad);
    cw_bad.push_back(L0C1_OP_NODE_PSD);
    for (u64 i = 0; i < 14ULL; ++i) cw_bad.push_back(0ULL);
    expect_reject("14b. n=1 (mc<2) attempting OP_NODE_PSD", pbuf1, cw_bad, L0C1_ERR_BAD_CERT);

    auto cw_shd = mk_hdr(4, L0C1_FLAG_NODE_PSD | L0C1_FLAG_SHARD_DEFER, 1, 2);
    push_sparse0(cw_shd);
    cw_shd.push_back(L0C1_OP_DUAL_PRUNE); cw_shd.push_back(0ULL); cw_shd.push_back(0ULL);
    expect_reject("15. FLAG_NODE_PSD | FLAG_SHARD_DEFER rejected", pbuf1, cw_shd,
                  L0C1_ERR_BAD_CERT);
  }

  return fails;
}

struct CombinedCertOps {
  bool parse_ok = false;
  u64 kkt_obbt_ops = 0;
  u64 node_psd_ops = 0;
  u64 psd_prune_ops = 0;
  u64 psd_screen_ops = 0;
};

static CombinedCertOps scan_cert_ops(u64 n, u64 p, const u8 *cptr, u64 cbytes) {
  CombinedCertOps out;
  if (cbytes < L0C1_HDR_WORDS * 8ULL || (cbytes & 7ULL) != 0ULL) return out;
  const u64 *cw = reinterpret_cast<const u64 *>(cptr);
  const u64 clen_w = cbytes / 8ULL;
  const u64 flags = cw[3ULL];
  const u64 n_events = cw[7ULL];
  const bool comp_d = (flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  const u64 *comp_id = comp_d ? (cw + L0C1_HDR_WORDS + p) : nullptr;
  u64 pos = L0C1_HDR_WORDS + p + (comp_d ? p : 0ULL);
  if (pos > clen_w) return out;
  std::vector<std::vector<u8>> stk(1, std::vector<u8>(static_cast<size_t>(p), L0C1_UNDEC));
  u64 psd_m = 0ULL;
  auto apply_scr = [&](u64 fpos, u64 nf) {
    if (stk.empty()) return;
    auto &top = stk.back();
    for (u64 r = 0; r < nf; ++r) {
      u64 ow = cw[fpos + r], k = ow >> 32ULL, a = ow & 0xFFFFFFFFULL;
      if (k == L0C1_SCR_KIND_FIX0 && a < p) top[a] = L0C1_FIXED0;
      else if (k == L0C1_SCR_KIND_FIX1 && a < p) {
        top[a] = L0C1_FIXED1;
        if (comp_d && comp_id) {
          for (u64 j = 0; j < p; ++j) if (j != a && comp_id[j] == comp_id[a]) top[j] = L0C1_FIXED0;
        }
      } else if (k == L0C1_SCR_KIND_MP_COMP && comp_d && comp_id) {
        u64 cid = a & 0xFFFFULL, g = (a >> 16ULL) & 0xFFFFULL;
        for (u64 j = 0; j < p; ++j) {
          if (comp_id[j] == cid && top[j] == L0C1_UNDEC) top[j] = static_cast<u8>(L0C1_MP_BASE + g);
        }
      } else if (k == L0C1_SCR_KIND_MP_DOM0 && a < p) top[a] = L0C1_FIXED0;
    }
  };
  for (u64 ev = 0; ev < n_events; ++ev) {
    if (pos >= clen_w) return out;
    u64 tag = cw[pos++];
    if (tag == L0C1_OP_SPARSE_BETA) {
      if (pos >= clen_w) return out;
      u64 k = cw[pos]; pos += 1ULL + 2ULL * k;
    } else if (tag == L0C1_OP_BRANCH) {
      if (pos >= clen_w || stk.empty()) return out;
      u64 bv = cw[pos++];
      auto c1 = stk.back();
      if (bv < p) {
        stk.back()[bv] = L0C1_FIXED0; c1[bv] = L0C1_FIXED1;
        if (comp_d && comp_id) {
          for (u64 j = 0; j < p; ++j) if (j != bv && comp_id[j] == comp_id[bv]) c1[j] = L0C1_FIXED0;
        }
      }
      stk.push_back(std::move(c1));
    } else if (tag == L0C1_OP_SOS1_BRANCH || tag == L0C1_OP_SOS1_SPLIT) {
      if (pos + 2ULL > clen_w || stk.empty()) return out;
      u64 g = cw[pos], cnt = cw[pos + 1ULL];
      u8 mt = static_cast<u8>(L0C1_MP_BASE + g);
      auto c1 = stk.back();
      if (tag == L0C1_OP_SOS1_BRANCH) {
        for (u64 r = 0; r < cnt; ++r) {
          u64 idx = cw[pos + 2ULL + r]; stk.back()[idx] = L0C1_FIXED0; c1[idx] = mt;
        }
      } else {
        for (u64 r = 0; r < cnt; ++r) {
          u64 idx = cw[pos + 2ULL + r]; stk.back()[idx] = L0C1_FIXED0; c1[idx] = 255u;
        }
        u8 repl = comp_d ? static_cast<u8>(L0C1_FIXED0) : static_cast<u8>(L0C1_UNDEC);
        for (u64 j = 0; j < p; ++j) {
          if (c1[j] == mt) c1[j] = repl; else if (c1[j] == 255u) c1[j] = mt;
        }
      }
      stk.push_back(std::move(c1));
      pos += 2ULL + cnt;
    } else if (tag == L0C1_OP_SOS1_SINGLETON) {
      if (pos + 2ULL > clen_w || stk.empty()) return out;
      stk.back()[cw[pos + 1ULL]] = L0C1_FIXED1; pos += 2ULL;
    } else if (tag == L0C1_OP_INFEAS) {
      if (stk.empty()) return out;
      stk.pop_back();
    } else if (tag == L0C1_OP_COLLAPSE0) {
      for (u64 j = 0; j < p; ++j) {
        if (stk.back()[j] == L0C1_UNDEC) stk.back()[j] = L0C1_FIXED0;
      }
    } else if (tag == L0C1_OP_COLLAPSE1) {
      for (u64 j = 0; j < p; ++j) {
        if (stk.back()[j] == L0C1_UNDEC) stk.back()[j] = L0C1_FIXED1;
      }
    } else if (tag == L0C1_OP_DUAL_PRUNE || tag == L0C1_OP_CLOSE_LEAF) {
      pos += 1ULL + n;
      if (stk.empty()) return out;
      stk.pop_back();
    } else if (tag == L0C1_OP_SCREEN) {
      u64 nf = cw[pos + 1ULL]; apply_scr(pos + 2ULL, nf); pos += 2ULL + nf + n;
    } else if (tag == L0C1_OP_RESCREEN_MU) {
      u64 nf = cw[pos + 1ULL]; apply_scr(pos + 2ULL, nf); pos += 2ULL + nf;
    } else if (tag == L0C1_OP_MULTICUT_PRUNE) {
      u64 T = cw[pos + 1ULL]; pos += 2ULL + T + T * n;
      if (stk.empty()) return out;
      stk.pop_back();
    } else if (tag == L0C1_OP_MULTICUT_SCREEN) {
      u64 T = cw[pos + 1ULL], nf = cw[pos + 2ULL];
      apply_scr(pos + 3ULL + T, nf); pos += 3ULL + T + nf + T * n;
    } else if (tag == L0C1_OP_OBBT_TIGHTEN) {
      u64 mode = cw[pos];
      if (mode == L0C1_OBBT_DUAL_KKT) {
        ++out.kkt_obbt_ops; pos += 3ULL + n + 2ULL * cw[pos + 2ULL];
      } else if (mode == L0C1_OBBT_DUAL_XJ) {
        pos += 2ULL + n;
      } else {
        pos += 2ULL;
      }
    } else if (tag == L0C1_OP_NODE_PSD) {
      ++out.node_psd_ops;
      u64 m = 0;
      for (u64 j = 0; j < p; ++j) {
        if (stk.back()[j] != L0C1_FIXED0) ++m;
      }
      psd_m = m; pos += m + (m * (m + 1ULL)) / 2ULL;
    } else if (tag == L0C1_OP_PSD_PRUNE) {
      ++out.psd_prune_ops; pos += 1ULL + psd_m;
      if (stk.empty()) return out;
      stk.pop_back();
    } else if (tag == L0C1_OP_PSD_MC_PRUNE) {
      ++out.psd_prune_ops;
      u64 T = cw[pos + 1ULL]; pos += 2ULL + T + T * psd_m;
      if (stk.empty()) return out;
      stk.pop_back();
    } else if (tag == L0C1_OP_PSD_SCREEN) {
      ++out.psd_screen_ops;
      u64 T = cw[pos + 1ULL], nf = cw[pos + 2ULL];
      apply_scr(pos + 3ULL + T, nf); pos += 3ULL + T + nf + T * psd_m;
    } else {
      return out;
    }
  }
  out.parse_ok = (pos == clen_w);
  return out;
}

/* Regression for P1-6b: verify Stage-1 l0c_psd_cert_sdd under emit_enabled matches Stage-2
 * l0c1_psd_check_sdd bit-exact even for n >= 256 (SIMD iv_dot_norm_f64 path) & high correlation. */
static int run_psd_sdd_emit_parity_regression() {
  std::printf("=== Running Stage-1 vs Stage-2 PSD SDD Emit Parity Regression (P1-6b) ===\n");
  const f64 INF = std::numeric_limits<f64>::infinity();
  auto oc = make_case("psd_sdd_n260_corr99", 260, 10, 2, 1, false, false, INF, 1e-4, 0.0, 0.0,
                      0.99, 4, false, false, false, 0.0, false, false, 991);
  auto pbuf = make_prob_buf(oc.n, oc.p, oc.X.data(), oc.y.data(),
                            oc.lo.data(), oc.hi.data(), oc.lp.data(), oc.ln.data(), oc.rho.data());
  u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL | L0_CARD_FAST_FLAG_GRAM |
           L0_CARD_FAST_FLAG_STRONG | L0_CARD_FAST_FLAG_DEPTH_PSD |
           L0_CARD_FAST_FLAG_NO_KKT_OBBT | L0_CARD_FAST_FLAG_EMIT_L0C1;
  auto cfg = make_fast_cfg(1e-6, 100000ULL, fl, oc.K, oc.M, 0.0, oc.lam0.data(), nullptr, oc.p);
  u64 wb = bwen_l0_card_fast_work_bytes_flags(oc.n, oc.p, oc.K, oc.M, fl);
  u64 extra = 16ULL * 1024ULL * 1024ULL;
  std::vector<u8> work1(wb + extra, 0);
  u64 rc1 = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                                          work1.data(), work1.size());
  if (rc1 != 1ULL) {
    std::fprintf(stderr, "FAIL [psd_sdd_n260]: Stage-1 failed (err=%llu)\n",
                 (unsigned long long)rd_u64(work1.data(), 32));
    return 1;
  }
  u64 cbytes = rd_u64(work1.data(), wb);
  const u8 *cptr = work1.data() + wb + 8ULL;
  auto ops = scan_cert_ops(oc.n, oc.p, cptr, cbytes);
  if (!ops.parse_ok || ops.node_psd_ops == 0ULL) {
    std::fprintf(stderr, "FAIL [psd_sdd_n260]: expected OP_NODE_PSD > 0 (got %llu, parse=%d)\n",
                 (unsigned long long)ops.node_psd_ops, (int)ops.parse_ok);
    return 1;
  }
  u64 fl2 = rd_u64(cptr, 24);
  u64 w2_need = checker_work_bytes_flags(oc.n, oc.p, (fl2 >> 8ULL) & 255ULL,
                                         (fl2 >> 16ULL) & 65535ULL, fl2);
  std::vector<u8> w2a(w2_need, 0), w2v(w2_need, 0);
  u64 rca = chk_avx2::bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(), cptr, cbytes,
                                               w2a.data(), w2_need);
  u64 rcv = chk_avx512::bwen_l0_card_check_v8_bytes(pbuf.data(), pbuf.size(), cptr, cbytes,
                                                    w2v.data(), w2_need);
  if (rca != 1ULL || rcv != 1ULL) {
    std::fprintf(stderr, "FAIL [psd_sdd_n260]: Stage-2 reject (avx2=%llu err=%llu, v8=%llu err=%llu)\n",
                 (unsigned long long)rca, (unsigned long long)rd_u64(w2a.data(), 32),
                 (unsigned long long)rcv, (unsigned long long)rd_u64(w2v.data(), 32));
    return 1;
  }
  /* Directly verify Stage-1 ctx 0 rho_eff == Stage-2 l0c1_psd_check_sdd rho_eff bit-exact */
  const L0CardState *st1 = inspect_st(work1.data(), oc.p, oc.K, oc.M);
  if (st1->psd == nullptr || st1->psd->ctx_cnt == 0ULL) {
    std::fprintf(stderr, "FAIL [psd_sdd_n260]: missing Stage-1 PSD ctx\n");
    return 1;
  }
  const u64 m = st1->psd->ctxs[0].m;
  const u32 *cols1 = l0c_psd_cols(st1->psd, 0);
  const f64 *L1 = l0c_psd_L(st1->psd, 0);
  const f64 *B1 = l0c_psd_B(st1->psd, 0);
  const f64 *rho1 = l0c_psd_rho(st1->psd, 0);
  const f64 *ln1 = l0c_psd_Lnorm(st1->psd, 0);
  chk_avx2::BwenL0C1Prob p2;
  chk_avx2::l0c1_parse_prob_bytes(pbuf.data(), pbuf.size(), &p2);
  chk_avx2::BwenL0C1State st2{};
  std::vector<f64> cn2(oc.p, 0.0);
  for (u64 j = 0; j < oc.p; ++j) {
    f64 lo_s = 0.0, hi_s = 0.0;
    iv_norm2_sq_f64(p2.X + j * oc.n, oc.n, &lo_s, &hi_s);
    cn2[j] = f64_sqrt_hi(hi_s);
  }
  st2.col_norm_hi = cn2.data();
  st2.n_coeff_hi = st1->n_coeff_hi;
  st2.eta_n = st1->eta_n;
  std::vector<u8> psd_tail(chk_avx2::l0c1_psd_extra_bytes(oc.n, oc.p), 0);
  chk_avx2::l0c1_psd_init(psd_tail.data(), oc.n, oc.p);
  auto *psd2 = reinterpret_cast<chk_avx2::BwenL0C1PsdState *>(psd_tail.data());
  psd2->m = m;
  for (u64 a = 0; a < m; ++a) {
    psd2->cols[a] = cols1[a];
    psd2->rho_eff[a] = B1[a];
    psd2->row_err[a] = 0.0;
    for (u64 b = 0; b < m; ++b) psd2->L[a * m + b] = L1[a * m + b];
    f64 lo_s = 0.0, hi_s = 0.0;
    iv_norm2_sq_f64(psd2->L + a * m, a + 1ULL, &lo_s, &hi_s);
    psd2->L_norm_hi[a] = f64_sqrt_hi(hi_s);
    if (c0_f64_to_bits(psd2->L_norm_hi[a]) != c0_f64_to_bits(ln1[a])) {
      std::fprintf(stderr, "FAIL [psd_sdd_n260]: L_norm mismatch at a=%llu\n", (unsigned long long)a);
      return 1;
    }
  }
  f64 mf = (f64)m, m_nu = f64_mul_hi(mf, iv_u()), m_den = f64_sub_lo(1.0, m_nu);
  f64 m_coeff = f64_div_hi(m_nu, m_den), m_eta = f64_div_hi(f64_mul_hi(mf, iv_eta()), m_den);
  if (!chk_avx2::l0c1_psd_check_sdd(&p2, &st2, psd2, m_coeff, m_eta)) {
    std::fprintf(stderr, "FAIL [psd_sdd_n260]: l0c1_psd_check_sdd failed\n");
    return 1;
  }
  for (u64 a = 0; a < m; ++a) {
    if (c0_f64_to_bits(psd2->rho_eff[a]) != c0_f64_to_bits(rho1[a])) {
      std::fprintf(stderr, "FAIL [psd_sdd_n260]: rho_eff bit mismatch at a=%llu (%.17g vs %.17g)\n",
                   (unsigned long long)a, rho1[a], psd2->rho_eff[a]);
      return 1;
    }
  }
  std::printf("  [PASS] Stage-1 l0c_psd_cert_sdd == Stage-2 l0c1_psd_check_sdd bit-exact on n=260, m=%llu (avx2=1, v8=1)\n",
              (unsigned long long)m);
  return 0;
}

}  // namespace

int main() {
  const f64 INF = std::numeric_limits<f64>::infinity();
  std::vector<OracleCase> cases = {
    make_case("nn_cos98_CD_M1",             24, 12, 3, 1, true,  true,  INF,  1e-4, 0.0,  0.0,  0.98, 3, false, true,  true,  0.0,  false, false, 201),
    make_case("nn_cos98_CD_TopM5",          24, 12, 3, 5, true,  true,  INF,  1e-4, 0.0,  0.0,  0.98, 3, false, true,  true,  0.0,  false, false, 202),
    make_case("nn_pureBSS_cos98_p_le_n",    24, 12, 3, 1, true,  true,  20.0, 0.0,  0.0,  0.0,  0.98, 3, false, true,  true,  0.0,  false, false, 203),
    make_case("nn_pureBSS_cos96_p_gt_n",    10, 14, 3, 1, true,  true,  20.0, 0.0,  0.0,  0.0,  0.96, 2, false, true,  true,  0.0,  false, false, 204),
    make_case("wide_depthPSD_nn_rho1e3",     9, 13, 3, 1, true,  true,  15.0, 1e-3, 0.0,  0.0,  0.95, 2, false, false, false, 0.0,  false, false, 205),
    make_case("wide_depthPSD_signed",       10, 14, 3, 1, false, false, INF,  1e-3, 0.0,  0.0,  0.96, 3, false, false, false, 0.0,  false, false, 206),
    make_case("signed_cos98_exactK",        24, 12, 3, 1, false, false, INF,  1e-3, 0.0,  0.0,  0.98, 3, true,  false, false, 0.0,  false, false, 207),
    make_case("nn_pureBSS_exactK_CD_M3",    20, 12, 3, 3, true,  true,  20.0, 0.0,  0.0,  0.0,  0.97, 2, true,  true,  true,  0.0,  false, false, 208),
    make_case("signed_minEff_cos97",        22, 11, 3, 1, false, false, 8.0,  1e-3, 0.0,  0.0,  0.97, 3, false, false, false, 0.35, false, false, 209),
    make_case("nn_minEff_CD_cos97",         22, 11, 3, 2, true,  true,  10.0, 1e-3, 0.0,  0.0,  0.97, 2, false, true,  true,  0.35, false, false, 210),
    make_case("signed_box_L1_lam0_R1P15",   24, 12, 3, 1, false, false, 1.2,  1e-2, 0.02, 0.01, 0.96, 3, false, false, false, 0.0,  false, false, 211),
    make_case("nn_box_L1_lam0_CD",          24, 12, 3, 3, true,  true,  1.5,  1e-2, 0.01, 0.01, 0.96, 2, false, true,  true,  0.0,  false, false, 212),
    make_case("rank_def_cos98_signed",      24, 12, 3, 1, false, false, INF,  1e-4, 0.0,  0.0,  0.98, 3, false, false, false, 0.0,  true,  false, 213),
    make_case("nn_same_and_cross_CD",       24, 12, 3, 4, true,  true,  INF,  1e-4, 0.0,  0.0,  0.98, 4, false, true,  false, 0.0,  false, false, 214),
    make_case("signed_wellcond_p_le_n",     30, 14, 3, 1, false, false, INF,  1e-4, 0.0,  0.0,  0.40, 2, false, false, false, 0.0,  false, false, 215),
    make_case("signed_topM4_cos98",         22, 12, 3, 4, false, false, INF,  1e-3, 0.0,  0.0,  0.98, 4, false, false, false, 0.0,  false, false, 216),
    make_case("nn_obbt_plus_depthPSD",      24, 12, 3, 2, true,  true,  INF,  1e-4, 0.0,  0.0,  0.97, 3, false, true,  false, 0.0,  false, true,  217),
  };

  struct Cfg { std::string name; u64 flags; bool is_psd; bool is_combo; };
  std::vector<Cfg> cfgs = {
    {"Base_Off_NoKKT",          L0_CARD_FAST_FLAG_NO_KKT_OBBT, false, false},
    {"+T2b_DepthPSD_NoKKT",     L0_CARD_FAST_FLAG_NO_KKT_OBBT |
                                L0_CARD_FAST_FLAG_DEPTH_PSD,   true,  false},
    {"+Default_KKT+T2b_PSD",    L0_CARD_FAST_FLAG_DEPTH_PSD,   true,  true},
  };

  int total_runs = 0, failures = 0;
  u64 sum_psd_root = 0, sum_psd_depth = 0, sum_psd_prunes = 0, sum_psd_scr = 0;
  u64 combo_kkt_ops = 0, combo_psd_node = 0, combo_psd_scr = 0, combo_psd_prune = 0;
  u64 combo_single_cert_all = 0;
  std::vector<u8> work1, work2_a, work2_v;

  for (const auto &oc : cases) {
    auto bf_exact = brute_force_topM(oc.n, oc.p, oc.X.data(), oc.y.data(),
                                     oc.lo.data(), oc.hi.data(), oc.lp.data(), oc.ln.data(),
                                     oc.rho.data(), oc.lam0.data(), oc.K, oc.M, oc.exact_k,
                                     oc.delta_min, oc.comp_d ? &oc.comp_id : nullptr, false);
    auto bf_cd = brute_force_topM(oc.n, oc.p, oc.X.data(), oc.y.data(),
                                  oc.lo.data(), oc.hi.data(), oc.lp.data(), oc.ln.data(),
                                  oc.rho.data(), oc.lam0.data(), oc.K, oc.M, oc.exact_k,
                                  oc.delta_min, oc.comp_d ? &oc.comp_id : nullptr, true);
    auto pbuf = make_prob_buf(oc.n, oc.p, oc.X.data(), oc.y.data(),
                              oc.lo.data(), oc.hi.data(), oc.lp.data(), oc.ln.data(), oc.rho.data());
    for (const auto &c : cfgs) {
      for (int emit = 0; emit <= 1; ++emit) {
        ++total_runs;
        u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL |
                 L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG | c.flags |
                 (oc.use_obbt ? L0_CARD_FAST_FLAG_OBBT : 0ULL) |
                 (oc.exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL) |
                 (oc.comp_d ? L0_CARD_FAST_FLAG_COMP_DISTINCT : 0ULL) |
                 (oc.delta_min > 0.0 ? L0_CARD_FAST_FLAG_MIN_EFFECT : 0ULL) |
                 (emit ? L0_CARD_FAST_FLAG_EMIT_L0C1 : 0ULL);
        auto cfg = make_fast_cfg(1e-6, 100000ULL, fl, oc.K, oc.M, oc.delta_min, oc.lam0.data(),
                                 oc.comp_d ? oc.comp_id.data() : nullptr, oc.p);
        u64 base_wb = bwen_l0_card_fast_work_bytes(oc.n, oc.p, oc.K, oc.M);
        u64 wb = bwen_l0_card_fast_work_bytes_flags(oc.n, oc.p, oc.K, oc.M, fl);
        bool ok = true;
        if (!c.is_psd && wb != base_wb) {
          std::fprintf(stderr, "NONINVASIVE FAIL: flag-off wb=%llu != base=%llu\n",
                       (unsigned long long)wb, (unsigned long long)base_wb);
          ok = false;
        }
        u64 extra = emit ? (16ULL * 1024ULL * 1024ULL) : 0ULL;
        work1.assign(wb + extra, 0);
        u64 rc1 = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(),
                                                cfg.data(), cfg.size(),
                                                work1.data(), wb + extra);
        f64 d_lo = rd_f64(work1.data(), 8);
        f64 p_hi = rd_f64(work1.data(), 16);
        const L0CardState *st = inspect_st(work1.data(), oc.p, oc.K, oc.M);
        if (!c.is_psd && st->psd != nullptr) {
          std::fprintf(stderr, "NONINVASIVE FAIL: flag-off st->psd != NULL!\n");
          ok = false;
        }
        if (c.is_psd && emit == 1 && st->psd != nullptr) {
          sum_psd_root += st->psd->root_init;
          sum_psd_depth += st->psd->depth_inits;
          sum_psd_prunes += st->psd->prunes;
          sum_psd_scr += st->psd->screens;
        }
        const auto &bf = (oc.comp_d && !emit) ? bf_cd : bf_exact;
        f64 tol_abs = 1e-5 * std::max(1.0, std::fabs(bf[0])) + 1e-6;
        if (rc1 != 1ULL) {
          std::fprintf(stderr, "SOLVE FAIL! case=%s cfg=%s emit=%d err=%llu\n",
                       oc.name.c_str(), c.name.c_str(), emit,
                       (unsigned long long)rd_u64(work1.data(), 32));
          ok = false;
        }
        if (d_lo > bf[0] + 1e-6 * std::max(1.0, std::fabs(bf[0])) + 1e-7) {
          std::fprintf(stderr, "UNSOUND D_LO! case=%s cfg=%s emit=%d D_lo=%.10g > BF=%.10g\n",
                       oc.name.c_str(), c.name.c_str(), emit, d_lo, bf[0]);
          ok = false;
        }
        if (p_hi > bf[0] + tol_abs) {
          std::fprintf(stderr, "SUBOPTIMAL P_HI! case=%s cfg=%s emit=%d P_hi=%.10g > BF=%.10g\n",
                       oc.name.c_str(), c.name.c_str(), emit, p_hi, bf[0]);
          ok = false;
        }
        if (oc.M > 1 && bf.size() == oc.M) {
          const f64 *pool_P = reinterpret_cast<const f64 *>(
              work1.data() + L0_CARD_FAST_OUT_HDR + oc.p * 8);
          f64 m_hi = pool_P[oc.M - 1];
          f64 m_tol = 1e-5 * std::max(1.0, std::fabs(bf[oc.M - 1])) + 1e-5;
          if (m_hi > bf[oc.M - 1] + m_tol) {
            std::fprintf(stderr, "TOPM MISS! case=%s cfg=%s emit=%d pool[M-1]=%.10g > BF=%.10g\n",
                         oc.name.c_str(), c.name.c_str(), emit, m_hi, bf[oc.M - 1]);
            ok = false;
          }
        }
        if (ok && emit) {
          u64 cbytes = rd_u64(work1.data(), wb);
          if (cbytes == 0ULL || wb + 8ULL + cbytes > wb + extra) {
            std::fprintf(stderr, "EMPTY CERT! case=%s cfg=%s cbytes=%llu\n",
                         oc.name.c_str(), c.name.c_str(), (unsigned long long)cbytes);
            ok = false;
          } else {
            const u8 *cptr = work1.data() + wb + 8ULL;
            u64 fl2 = rd_u64(cptr, 24);
            if (!c.is_psd && (fl2 & L0C1_FLAG_NODE_PSD) != 0ULL) {
              std::fprintf(stderr, "NONINVASIVE FAIL: flag-off emitted L0C1_FLAG_NODE_PSD!\n");
              ok = false;
            }
            u64 m2 = (fl2 >> 8ULL) & 255ULL;
            u64 md2 = (fl2 >> 16ULL) & 65535ULL;
            u64 w2_need = checker_work_bytes_flags(oc.n, oc.p, m2, md2, fl2);
            if (!c.is_psd) {
              u64 base2 = chk_avx2::l0c1_work_bytes(oc.n, oc.p, m2, md2) +
                          (((fl2 & L0C1_FLAG_OBBT) != 0ULL) ? oc.p * 8ULL : 0ULL);
              if (w2_need != base2) {
                std::fprintf(stderr, "NONINVASIVE FAIL: Stage-2 extra bytes when PSD flag off!\n");
                ok = false;
              }
            }
            work2_a.assign(w2_need, 0);
            work2_v.assign(w2_need, 0);
            u64 rc_a = chk_avx2::bwen_l0_card_check_bytes(
                pbuf.data(), pbuf.size(), cptr, cbytes, work2_a.data(), w2_need);
            u64 rc_v = chk_avx512::bwen_l0_card_check_v8_bytes(
                pbuf.data(), pbuf.size(), cptr, cbytes, work2_v.data(), w2_need);
            if (rc_a != 1ULL || rd_u64(work2_a.data(), 0) != 1ULL ||
                rc_v != 1ULL || rd_u64(work2_v.data(), 0) != 1ULL) {
              std::fprintf(stderr,
                           "STAGE-2 REJECT! case=%s cfg=%s rc_a=%llu(err=%llu) rc_v=%llu(err=%llu)\n",
                           oc.name.c_str(), c.name.c_str(),
                           (unsigned long long)rc_a, (unsigned long long)rd_u64(work2_a.data(), 32),
                           (unsigned long long)rc_v, (unsigned long long)rd_u64(work2_v.data(), 32));
              ok = false;
            }
            /* Exact workspace bound tightness: w2_need - 8 must fail with BAD_BUF! */
            if (ok && w2_need > L0C1_OUT_HDR_BYTES + 8ULL) {
              std::vector<u8> small_w(w2_need - 8ULL, 0);
              u64 rc_s = chk_avx2::bwen_l0_card_check_bytes(
                  pbuf.data(), pbuf.size(), cptr, cbytes, small_w.data(), w2_need - 8ULL);
              if (rc_s != 0ULL || rd_u64(small_w.data(), 32) != L0C1_ERR_BAD_BUF) {
                std::fprintf(stderr, "WORKSPACE BOUND FAIL: w2_need-8 did not fail BAD_BUF!\n");
                ok = false;
              }
            }
            if (ok && c.is_combo) {
              auto ops = scan_cert_ops(oc.n, oc.p, cptr, cbytes);
              if (!ops.parse_ok) {
                std::fprintf(stderr, "COMBO SCAN FAIL! case=%s\n", oc.name.c_str());
                ok = false;
              } else {
                combo_kkt_ops += ops.kkt_obbt_ops;
                combo_psd_node += ops.node_psd_ops;
                combo_psd_scr += ops.psd_screen_ops;
                combo_psd_prune += ops.psd_prune_ops;
                if (ops.kkt_obbt_ops > 0 && ops.node_psd_ops > 0 &&
                    (ops.psd_screen_ops > 0 || ops.psd_prune_ops > 0)) {
                  ++combo_single_cert_all;
                }
              }
            }
          }
        }
        if (!ok) ++failures;
      }
    }
  }

  std::printf("=== Oracle E2E + Stage-2 (AVX2 + EVEX-512): %d / %d PASSED (failures=%d) ===\n",
              total_runs - failures, total_runs, failures);
  std::printf("  DepthPSD Telemetry (emit=1): root_init=%llu depth_inits=%llu prunes=%llu screens=%llu\n",
              (unsigned long long)sum_psd_root, (unsigned long long)sum_psd_depth,
              (unsigned long long)sum_psd_prunes, (unsigned long long)sum_psd_scr);
  std::printf("  Combined KKT_OBBT+DepthPSD Certs: kkt_mode2=%llu node_psd=%llu psd_scr=%llu psd_prune=%llu joint_certs=%llu\n",
              (unsigned long long)combo_kkt_ops, (unsigned long long)combo_psd_node,
              (unsigned long long)combo_psd_scr, (unsigned long long)combo_psd_prune,
              (unsigned long long)combo_single_cert_all);
  if (sum_psd_root == 0 || sum_psd_depth == 0 || sum_psd_prunes == 0 || sum_psd_scr == 0) {
    std::fprintf(stderr, "COVERAGE FAIL: expected nonzero root/depth/prunes/screens telemetry!\n");
    ++failures;
  }
  if (combo_kkt_ops == 0 || combo_psd_node == 0 || combo_psd_scr == 0 ||
      combo_psd_prune == 0 || combo_single_cert_all == 0) {
    std::fprintf(stderr, "COMBO COVERAGE FAIL: expected live certs with BOTH KKT_OBBT mode 2 AND DepthPSD tags 18..21!\n");
    ++failures;
  }

  std::printf("=== Running Hostile Tampering Suite (AVX2 + EVEX-512) ===\n");
  int tamper_fails = run_hostile_tampering_suite();
  std::printf("=== Hostile Tampering: %d failures ===\n", tamper_fails);
  int parity_fails = run_psd_sdd_emit_parity_regression();
  return (failures == 0 && tamper_fails == 0 && parity_fails == 0) ? 0 : 1;
}
