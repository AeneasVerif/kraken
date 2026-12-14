/*
 * test_l0_card_verified.cpp - ASan + UBSan + -Werror brute-force C(p, K) parity,
 * exact cardinality path q = 1..4, Top-M Rashomon (M = 5, 10), poisoned warm-pool,
 * EM Beer's-law spectral unmixing, and hostile wire rejection tests for
 * bwen_l0_card_solver.h.
 *
 * Compile & run:
 *   g++ -std=c++17 -O2 -march=native -Wall -Wextra -Werror \
 *       -fsanitize=address,undefined -I../../../Frontend/C0 \
 *       test_l0_card_verified.cpp -o /tmp/test_l0_card_verified && \
 *       /tmp/test_l0_card_verified
 */

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>

#include "bwen_l0_card_solver.h"

namespace {

struct Rng {
  u64 state;
  explicit Rng(u64 seed) : state(seed) {}

  u64 next_u64() {
    u64 z = (state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
  }

  f64 uniform01() {
    return (f64)(next_u64() >> 11) * (1.0 / 9007199254740992.0);
  }

  f64 normal() {
    f64 u1 = uniform01();
    f64 u2 = uniform01();
    if (u1 < 1e-15) { u1 = 1e-15; }
    return std::sqrt(-2.0 * std::log(u1)) *
           std::cos(6.28318530717958647692 * u2);
  }
};

struct OwnedProb {
  u64 n = 0ULL;
  u64 p = 0ULL;
  std::vector<f64> X;
  std::vector<f64> y;
  std::vector<f64> lam0;
  std::vector<f64> lam_pos;
  std::vector<f64> lam_neg;
  std::vector<f64> rho;
  std::vector<f64> lo;
  std::vector<f64> hi;

  BwenProb view() const {
    BwenProb pr{};
    pr.n = n;
    pr.p = p;
    pr.n_groups = 0ULL;
    pr.X = X.data();
    pr.y = y.data();
    pr.lam_pos = lam_pos.data();
    pr.lam_neg = lam_neg.data();
    pr.rho = rho.data();
    pr.lo = lo.data();
    pr.hi = hi.data();
    return pr;
  }

  std::vector<u8> pack_bwn1() const {
    u64 total = bwen_prob_bytes_size(n, p, 0ULL);
    std::vector<u8> buf(total, 0u);
    bwen_wr_u64(buf.data(), 0ULL, BWEN_WIRE_MAGIC);
    bwen_wr_u64(buf.data(), 8ULL, BWEN_WIRE_VERSION);
    bwen_wr_u64(buf.data(), 16ULL, n);
    bwen_wr_u64(buf.data(), 24ULL, p);
    bwen_wr_u64(buf.data(), 32ULL, 0ULL);
    bwen_wr_u64(buf.data(), 40ULL, 0ULL);
    bwen_wr_u64(buf.data(), 48ULL, 0ULL);
    bwen_wr_u64(buf.data(), 56ULL, total);
    u64 off = BWEN_WIRE_HDR_BYTES;
    auto push_vec = [&](const std::vector<f64> &v) {
      for (f64 x : v) {
        bwen_wr_f64(buf.data(), off, x);
        off += 8ULL;
      }
    };
    push_vec(X);
    push_vec(y);
    push_vec(lam_pos);
    push_vec(lam_neg);
    push_vec(rho);
    push_vec(lo);
    push_vec(hi);
    return buf;
  }

  f64 eval_l0_obj(const f64 *beta) const {
    f64 r2 = 0.0;
    for (u64 i = 0; i < n; ++i) {
      f64 xb = 0.0;
      for (u64 j = 0; j < p; ++j) {
        xb += X[j * n + i] * beta[j];
      }
      f64 ri = y[i] - xb;
      r2 += ri * ri;
    }
    f64 obj = 0.5 * r2;
    for (u64 j = 0; j < p; ++j) {
      f64 bj = beta[j];
      if (bj != 0.0) {
        obj += lam0[j];
        if (bj > 0.0) {
          obj += lam_pos[j] * bj;
        } else {
          obj += lam_neg[j] * (-bj);
        }
        obj += 0.5 * rho[j] * bj * bj;
      }
    }
    return obj;
  }
};

std::vector<u8> pack_cfg(f64 tol, u64 max_nodes, u64 flags, u64 K_or_Q,
                         const std::vector<f64> &lam0,
                         const std::vector<std::vector<f64>> *warm = nullptr) {
  u64 p = (u64)lam0.size();
  u64 extra = 0ULL;
  if (warm != nullptr) {
    extra = 8ULL + (u64)warm->size() * p * 8ULL;
  }
  std::vector<u8> buf(L0_CARD_CFG_HDR + p * 8ULL + extra, 0u);
  bwen_wr_f64(buf.data(), 0ULL, tol);
  bwen_wr_u64(buf.data(), 8ULL, max_nodes);
  bwen_wr_u64(buf.data(), 16ULL, flags);
  bwen_wr_u64(buf.data(), 24ULL, K_or_Q);
  u64 off = L0_CARD_CFG_HDR;
  for (f64 l0 : lam0) {
    bwen_wr_f64(buf.data(), off, l0);
    off += 8ULL;
  }
  if (warm != nullptr) {
    bwen_wr_u64(buf.data(), off, (u64)warm->size());
    off += 8ULL;
    for (const auto &v : *warm) {
      for (f64 x : v) {
        bwen_wr_f64(buf.data(), off, x);
        off += 8ULL;
      }
    }
  }
  return buf;
}

OwnedProb make_correlated_prob(u64 n, u64 p, u64 seed, f64 corr,
                               f64 lam0_scale, f64 lam1_scale,
                               f64 rho_val, f64 lo_val, f64 hi_val) {
  Rng rng(seed);
  OwnedProb pr;
  pr.n = n;
  pr.p = p;
  pr.X.resize(n * p);
  pr.y.resize(n);
  for (u64 i = 0; i < n; ++i) {
    f64 prev = rng.normal();
    for (u64 j = 0; j < p; ++j) {
      f64 z = (j == 0) ? prev : (corr * prev + std::sqrt(1.0 - corr * corr) * rng.normal());
      pr.X[j * n + i] = z / std::sqrt((f64)n);
      prev = z;
    }
  }
  std::vector<f64> btrue(p, 0.0);
  if (p >= 6) {
    btrue[0] = 1.4;
    btrue[2] = (lo_val < 0.0) ? -1.1 : 1.1;
    btrue[5] = 0.85;
  } else {
    btrue[0] = 1.2;
    if (p > 1) { btrue[p - 1] = 0.9; }
  }
  for (u64 i = 0; i < n; ++i) {
    f64 s = 0.0;
    for (u64 j = 0; j < p; ++j) { s += pr.X[j * n + i] * btrue[j]; }
    pr.y[i] = s + 0.08 * rng.normal();
  }
  f64 max_xty = 0.0;
  for (u64 j = 0; j < p; ++j) {
    f64 d = 0.0;
    for (u64 i = 0; i < n; ++i) { d += pr.X[j * n + i] * pr.y[i]; }
    max_xty = std::max(max_xty, std::fabs(d));
  }
  pr.lam0.assign(p, lam0_scale * max_xty);
  pr.lam_pos.assign(p, lam1_scale * max_xty);
  pr.lam_neg.assign(p, 1.2 * lam1_scale * max_xty);
  pr.rho.assign(p, rho_val);
  pr.lo.assign(p, lo_val);
  pr.hi.assign(p, hi_val);
  return pr;
}

/* Realistic 20x10 EM Spectral Beer's-Law Unmixing (non-negative Lorentzian/Gaussian peaks) */
OwnedProb make_beers_law_spectral_prob(f64 lam0_val) {
  const u64 n = 20ULL;
  const u64 p = 10ULL;
  OwnedProb pr;
  pr.n = n;
  pr.p = p;
  pr.X.resize(n * p);
  pr.y.resize(n);
  /* 10 chromophore absorption peaks across 20 wavelength channels (400..780 nm) */
  const f64 centers[10] = {1.5, 3.2, 5.0, 6.8, 8.6, 10.5, 12.2, 14.0, 15.9, 17.8};
  const f64 widths[10]  = {1.4, 1.5, 1.3, 1.6, 1.4, 1.5, 1.4, 1.6, 1.3, 1.5};
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) {
      f64 d = ((f64)i - centers[j]) / widths[j];
      /* Voigt-like mix of Lorentzian + Gaussian Beer-Lambert molar absorptivity */
      f64 a = 0.65 / (1.0 + d * d) + 0.35 * std::exp(-0.5 * d * d);
      pr.X[j * n + i] = a;
    }
  }
  /* True mixture: 3 chromophores (#1, #4, #8) with concentrations 1.25, 0.90, 1.10 */
  const f64 c_true[10] = {0.0, 1.25, 0.0, 0.0, 0.90, 0.0, 0.0, 0.0, 1.10, 0.0};
  Rng rng(20260717ULL);
  for (u64 i = 0; i < n; ++i) {
    f64 s = 0.0;
    for (u64 j = 0; j < p; ++j) { s += pr.X[j * n + i] * c_true[j]; }
    pr.y[i] = std::max(0.0, s + 0.03 * rng.normal());
  }
  pr.lam0.assign(p, lam0_val);
  pr.lam_pos.assign(p, 0.01);
  pr.lam_neg.assign(p, 0.01);
  pr.rho.assign(p, 0.05);
  pr.lo.assign(p, 0.0);
  pr.hi.assign(p, 5.0);
  return pr;
}

struct SupportSol {
  u64 mask;
  f64 obj;
  std::vector<f64> beta;
};

/* High-accuracy brute-force solver for a fixed support mask (exact infimum on S_1 = mask) */
SupportSol solve_fixed_mask(const OwnedProb &pr, u64 mask, bool exact_support) {
  u64 n = pr.n;
  u64 p = pr.p;
  std::vector<f64> b(p, 0.0);
  std::vector<f64> r = pr.y;
  for (int sw = 0; sw < 2000; ++sw) {
    f64 maxd = 0.0;
    for (u64 j = 0; j < p; ++j) {
      if (((mask >> j) & 1ULL) == 0ULL) { continue; }
      const f64 *xj = pr.X.data() + j * n;
      f64 x2 = 0.0, xr = 0.0;
      for (u64 i = 0; i < n; ++i) {
        x2 += xj[i] * xj[i];
        xr += xj[i] * r[i];
      }
      f64 curv = x2 + pr.rho[j];
      f64 g = x2 * b[j] + xr;
      f64 xunc = 0.0;
      if (g > pr.lam_pos[j]) { xunc = (g - pr.lam_pos[j]) / curv; }
      else if (g < -pr.lam_neg[j]) { xunc = (g + pr.lam_neg[j]) / curv; }
      f64 bnew = std::min(pr.hi[j], std::max(pr.lo[j], xunc));
      f64 d = b[j] - bnew;
      if (d != 0.0) {
        maxd = std::max(maxd, std::fabs(d));
        b[j] = bnew;
        for (u64 i = 0; i < n; ++i) { r[i] += d * xj[i]; }
      }
    }
    if (maxd < 1e-15) { break; }
  }
  if (exact_support) {
    for (u64 j = 0; j < p; ++j) {
      if (((mask >> j) & 1ULL) != 0ULL && b[j] == 0.0) {
        if (pr.hi[j] > 0.0) { b[j] = std::min(1e-12, pr.hi[j]); }
        else if (pr.lo[j] < 0.0) { b[j] = std::max(-1e-12, pr.lo[j]); }
      }
    }
  }
  f64 obj = pr.eval_l0_obj(b.data());
  return {mask, obj, b};
}

std::vector<SupportSol> brute_force_all(const OwnedProb &pr, u64 K, bool exact_card) {
  std::vector<SupportSol> out;
  u64 total = 1ULL << pr.p;
  for (u64 mask = 0; mask < total; ++mask) {
    u64 pop = (u64)__builtin_popcountll(mask);
    if (exact_card ? (pop != K) : (pop > K)) { continue; }
    out.push_back(solve_fixed_mask(pr, mask, true));
  }
  std::sort(out.begin(), out.end(), [](const SupportSol &a, const SupportSol &b) {
    return a.obj < b.obj;
  });
  return out;
}

u64 mask_of_beta(const f64 *beta, u64 p) {
  u64 m = 0ULL;
  for (u64 j = 0; j < p; ++j) {
    if (beta[j] != 0.0) { m |= (1ULL << j); }
  }
  return m;
}

void expect(bool cond, const char *msg) {
  if (!cond) {
    std::fprintf(stderr, "FAIL: %s\n", msg);
    std::exit(1);
  }
}

void test_ext1_and_ext3_brute_force(const char *label, const OwnedProb &pr,
                                    u64 K, bool exact_card, u64 M, f64 tol,
                                    bool no_screen, bool with_poisoned_warm) {
  auto prob_bytes = pr.pack_bwn1();
  u64 flags = (M << 8ULL) | (exact_card ? L0_CARD_FLAG_EXACT : 0ULL) |
              (no_screen ? L0_CARD_FLAG_NO_SCREEN : 0ULL) |
              (with_poisoned_warm ? L0_CARD_FLAG_WARM_POOL : 0ULL) |
              (512ULL << 16ULL);

  std::vector<std::vector<f64>> warm;
  if (with_poisoned_warm) {
    /* Entry 0: poisoned NaN */
    std::vector<f64> w0(pr.p, 0.0);
    w0[0] = std::numeric_limits<f64>::quiet_NaN();
    warm.push_back(w0);
    /* Entry 1: out of box */
    std::vector<f64> w1(pr.p, 0.0);
    w1[0] = 999999.0;
    warm.push_back(w1);
    /* Entry 2: wrong cardinality (all 1s > K) */
    if (K < pr.p) {
      std::vector<f64> w2(pr.p, 0.1);
      warm.push_back(w2);
    }
    /* Entry 3: valid feasible candidate if M >= 4 */
    if (warm.size() < M && K >= 1) {
      std::vector<f64> w3(pr.p, 0.0);
      for (u64 j = 0; j < K; ++j) { w3[j] = 0.25; }
      warm.push_back(w3);
    }
  }

  auto cfg = pack_cfg(tol, 200000ULL, flags, K, pr.lam0,
                      with_poisoned_warm ? &warm : nullptr);
  u64 wlen = bwen_l0_card_work_bytes(pr.n, pr.p, M, 0ULL);
  expect(wlen > 0ULL, "work_bytes > 0");
  std::vector<u8> work(wlen, 0xA5u);

  u64 rc = bwen_l0_card_solve_bytes(prob_bytes.data(), (u64)prob_bytes.size(),
                                    cfg.data(), (u64)cfg.size(),
                                    work.data(), wlen);
  u64 status = bwen_rd_u64(work.data(), 0ULL);
  f64 min_d = bwen_rd_f64(work.data(), 8ULL);
  f64 best_p = bwen_rd_f64(work.data(), 16ULL);
  f64 worst_p = bwen_rd_f64(work.data(), 24ULL);
  u64 err = bwen_rd_u64(work.data(), 32ULL);
  u64 nodes = bwen_rd_u64(work.data(), 40ULL);
  u64 plen = bwen_rd_u64(work.data(), 48ULL);
  u64 pm_out = bwen_rd_u64(work.data(), 56ULL);

  expect(rc == 1ULL && status == 1ULL && err == BWEN_OK, label);
  expect(pm_out == M, "pool_M matches");

  auto bf = brute_force_all(pr, K, exact_card);
  u64 expect_len = std::min(M, (u64)bf.size());
  expect(plen == expect_len, "pool_len matches min(M, #feasible_supports)");

  const f64 *pHi = (const f64 *)(work.data() + BWEN_OUT_HDR_BYTES);
  const f64 *pBeta = (const f64 *)(work.data() + BWEN_OUT_HDR_BYTES + M * 8ULL);

  std::vector<u64> masks;
  for (u64 a = 0; a < plen; ++a) {
    const f64 *ba = pBeta + a * pr.p;
    f64 obj_a = pr.eval_l0_obj(ba);
    expect(obj_a <= pHi[a] + 1e-12, "eval_l0_obj <= pHi");
    if (a > 0) {
      expect(pHi[a - 1] <= pHi[a], "pool sorted ascending");
    }
    u64 ma = mask_of_beta(ba, pr.p);
    u64 pop = (u64)__builtin_popcountll(ma);
    expect(exact_card ? (pop == K) : (pop <= K), "cardinality satisfied");
    for (u64 prev_m : masks) {
      expect(prev_m != ma, "pairwise distinct supports");
    }
    masks.push_back(ma);
    /* Every pool entry matches brute-force objective for its own support within tol */
    auto ref = solve_fixed_mask(pr, ma, true);
    expect(pHi[a] - ref.obj <= tol + 1e-10, "pool entry tol-optimal on its support");
  }

  /* Global Rashomon check: every brute-force solution outside pool has obj >= worst_p - tol */
  for (const auto &s : bf) {
    bool in_pool = (std::find(masks.begin(), masks.end(), s.mask) != masks.end());
    if (!in_pool) {
      expect(plen == M && worst_p - s.obj <= tol + 1e-10,
            "every outside support no better than M-th pool entry within tol");
    }
  }
  /* Best entry matches global brute-force optimum */
  if (plen > 0) {
    expect(std::fabs(best_p - bf[0].obj) <= tol + 1e-9, "best_p matches brute-force optimum");
  }

  std::printf("  [PASS] %-34s K=%llu exact=%d M=%2llu nodes=%5llu best=%.6f worst=%.6f minD=%.6f\n",
              label, (unsigned long long)K, (int)exact_card, (unsigned long long)M,
              (unsigned long long)nodes, best_p, worst_p, min_d);
}

void test_ext2_path_brute_force(const char *label, const OwnedProb &pr, u64 Q, f64 tol) {
  auto prob_bytes = pr.pack_bwn1();
  u64 flags = L0_CARD_FLAG_PATH_MODE | (1ULL << 8ULL) | (512ULL << 16ULL);
  auto cfg = pack_cfg(tol, 200000ULL, flags, Q, pr.lam0);
  u64 wlen = bwen_l0_card_work_bytes(pr.n, pr.p, Q, L0_CARD_FLAG_PATH_MODE);
  expect(wlen > 0ULL, "path work_bytes > 0");
  std::vector<u8> work(wlen, 0x5Au);

  u64 rc = bwen_l0_card_path_bytes(prob_bytes.data(), (u64)prob_bytes.size(),
                                   cfg.data(), (u64)cfg.size(),
                                   work.data(), wlen);
  u64 status = bwen_rd_u64(work.data(), 0ULL);
  u64 q_out = bwen_rd_u64(work.data(), 8ULL);
  u64 err = bwen_rd_u64(work.data(), 32ULL);
  u64 total_nodes = bwen_rd_u64(work.data(), 40ULL);
  expect(rc == 1ULL && status == 1ULL && q_out == Q && err == BWEN_OK, label);

  const f64 *pHi = (const f64 *)(work.data() + BWEN_OUT_HDR_BYTES);
  const f64 *pBeta = (const f64 *)(work.data() + BWEN_OUT_HDR_BYTES + Q * 8ULL);

  for (u64 q = 1; q <= Q; ++q) {
    auto bf = brute_force_all(pr, q, false);
    const f64 *bq = pBeta + (q - 1) * pr.p;
    u64 pop = (u64)__builtin_popcountll(mask_of_beta(bq, pr.p));
    expect(pop <= q, "path step cardinality <= q");
    f64 obj_q = pr.eval_l0_obj(bq);
    expect(obj_q <= pHi[q - 1] + 1e-12, "path step obj <= pHi");
    expect(pHi[q - 1] - bf[0].obj <= tol + 1e-9, "path step matches brute-force optimum");
    if (q > 1) {
      f64 obj_prev = pr.eval_l0_obj(pBeta + (q - 2) * pr.p);
      expect(obj_q <= obj_prev + tol + 1e-9, "path monotone non-increasing");
    }
  }
  std::printf("  [PASS] %-34s Q=%llu total_nodes=%5llu pHi=[",
              label, (unsigned long long)Q, (unsigned long long)total_nodes);
  for (u64 q = 0; q < Q; ++q) {
    std::printf("%s%.5f", (q ? ", " : ""), pHi[q]);
  }
  std::printf("]\n");
}

void test_hostile_rejections(const OwnedProb &pr) {
  auto prob_bytes = pr.pack_bwn1();
  u64 wlen = bwen_l0_card_work_bytes(pr.n, pr.p, 4ULL, 0ULL);
  std::vector<u8> work(wlen, 0u);
  u64 flags_ok = (1ULL << 8ULL);

  /* 1. Empty cfg */
  expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                 nullptr, 0ULL, work.data(), wlen) == 0ULL,
        "null cfg rejected");
  /* 2. M = 0 */
  {
    auto cfg = pack_cfg(1e-7, 1000ULL, 0ULL, 2ULL, pr.lam0);
    expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "M=0 rejected");
  }
  /* 3. M = 65 > 64 */
  {
    auto cfg = pack_cfg(1e-7, 1000ULL, 65ULL << 8ULL, 2ULL, pr.lam0);
    expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "M=65 rejected");
  }
  /* 4. K > p */
  {
    auto cfg = pack_cfg(1e-7, 1000ULL, flags_ok, pr.p + 1ULL, pr.lam0);
    expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "K>p rejected");
  }
  /* 5. NaN tol */
  {
    auto cfg = pack_cfg(std::numeric_limits<f64>::quiet_NaN(), 1000ULL, flags_ok, 2ULL, pr.lam0);
    expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "NaN tol rejected");
  }
  /* 6. Negative tol */
  {
    auto cfg = pack_cfg(-1e-6, 1000ULL, flags_ok, 2ULL, pr.lam0);
    expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "neg tol rejected");
  }
  /* 7. Negative lam0 */
  {
    auto bad_lam0 = pr.lam0;
    bad_lam0[0] = -0.1;
    auto cfg = pack_cfg(1e-7, 1000ULL, flags_ok, 2ULL, bad_lam0);
    expect(bwen_l0_card_solve_bytes(prob_bytes.data(), prob_bytes.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "neg lam0 rejected");
  }
  /* 8. Corrupt BWN1 magic */
  {
    auto bad_prob = prob_bytes;
    bad_prob[0] = 0x00u;
    auto cfg = pack_cfg(1e-7, 1000ULL, flags_ok, 2ULL, pr.lam0);
    expect(bwen_l0_card_solve_bytes(bad_prob.data(), bad_prob.size(),
                                   cfg.data(), cfg.size(), work.data(), wlen) == 0ULL,
          "corrupt magic rejected");
  }
  /* 9. Path Q = 0, Q > p, M != 1, and missing PATH_MODE bit */
  {
    u64 pwlen = bwen_l0_card_work_bytes(pr.n, pr.p, pr.p, L0_CARD_FLAG_PATH_MODE);
    std::vector<u8> pwork(pwlen, 0u);
    u64 pflags = L0_CARD_FLAG_PATH_MODE | flags_ok;
    auto cfg0 = pack_cfg(1e-7, 1000ULL, pflags, 0ULL, pr.lam0);
    expect(bwen_l0_card_path_bytes(prob_bytes.data(), prob_bytes.size(),
                                  cfg0.data(), cfg0.size(), pwork.data(), pwlen) == 0ULL,
          "path Q=0 rejected");
    auto cfgOver = pack_cfg(1e-7, 1000ULL, pflags, pr.p + 1ULL, pr.lam0);
    expect(bwen_l0_card_path_bytes(prob_bytes.data(), prob_bytes.size(),
                                  cfgOver.data(), cfgOver.size(), pwork.data(), pwlen) == 0ULL,
          "path Q>p rejected");
    auto cfgM2 = pack_cfg(1e-7, 1000ULL, L0_CARD_FLAG_PATH_MODE | (2ULL << 8ULL), 2ULL, pr.lam0);
    expect(bwen_l0_card_path_bytes(prob_bytes.data(), prob_bytes.size(),
                                  cfgM2.data(), cfgM2.size(), pwork.data(), pwlen) == 0ULL,
          "path M=2 rejected");
    auto cfgNoPath = pack_cfg(1e-7, 1000ULL, flags_ok, 2ULL, pr.lam0);
    expect(bwen_l0_card_path_bytes(prob_bytes.data(), prob_bytes.size(),
                                  cfgNoPath.data(), cfgNoPath.size(), pwork.data(), pwlen) == 0ULL,
          "path without PATH_MODE bit rejected");
  }
  /* 10. Primal-infeasible zero-box exact K=1 MUST fail closed (rc=0, pool_len=0) */
  {
    OwnedProb zbox = pr;
    zbox.lo.assign(pr.p, 0.0);
    zbox.hi.assign(pr.p, 0.0);
    auto zp = zbox.pack_bwn1();
    auto cfg = pack_cfg(1e-7, 1000ULL, (1ULL << 8ULL) | L0_CARD_FLAG_EXACT, 1ULL, zbox.lam0);
    u64 rc = bwen_l0_card_solve_bytes(zp.data(), zp.size(),
                                      cfg.data(), cfg.size(), work.data(), wlen);
    expect(rc == 0ULL && bwen_rd_u64(work.data(), 0ULL) == 0ULL &&
           bwen_rd_u64(work.data(), 48ULL) == 0ULL &&
           bwen_rd_u64(work.data(), 32ULL) == BWEN_ERR_GAP_ABOVE_TOL,
          "primal-infeasible zero-box exact K=1 fails closed (rc=0)");
  }
  /* 11. High-lam / tight-tol exact-K leaf closes cleanly with tol-scaled nudge */
  {
    OwnedProb hi_lam;
    hi_lam.n = 2ULL;
    hi_lam.p = 3ULL;
    hi_lam.X = {1.0, 0.0,  0.0, 1.0,  0.0, 0.0};
    hi_lam.y = {2.0, 0.0};
    hi_lam.lam0 = {0.0, 0.0, 0.0};
    hi_lam.lam_pos = {0.1, 1e4, 1e4};
    hi_lam.lam_neg = {0.1, 1e4, 1e4};
    hi_lam.rho = {0.1, 0.1, 0.1};
    hi_lam.lo = {-5.0, -5.0, -5.0};
    hi_lam.hi = {5.0, 5.0, 5.0};
    auto hp = hi_lam.pack_bwn1();
    u64 hw = bwen_l0_card_work_bytes(hi_lam.n, hi_lam.p, 1ULL, 0ULL);
    std::vector<u8> hwork(hw, 0u);
    auto cfg = pack_cfg(1e-10, 10000ULL,
                        (1ULL << 8ULL) | L0_CARD_FLAG_EXACT | (512ULL << 16ULL),
                        2ULL, hi_lam.lam0);
    u64 rc = bwen_l0_card_solve_bytes(hp.data(), hp.size(),
                                      cfg.data(), cfg.size(), hwork.data(), hw);
    expect(rc == 1ULL && bwen_rd_u64(hwork.data(), 48ULL) == 1ULL &&
           iv_is_finite(bwen_rd_f64(hwork.data(), 8ULL)) &&
           iv_is_finite(bwen_rd_f64(hwork.data(), 16ULL)) &&
           iv_is_finite(bwen_rd_f64(hwork.data(), 24ULL)),
          "high-lam tight-tol exact-K closes with tol-scaled nudge");
  }
  std::printf("  [PASS] all 11 hostile & edge-case tests\n");
}

void test_relaxed_completeness_regressions() {
  /* 1. Pure BSS with rho = 0 (RSC mu_K > 0), both atMost and exact K=3 vs brute force */
  auto p_rho0 = make_correlated_prob(20, 10, 404, 0.30, 0.00, 0.00, 0.00, -4.0, 4.0);
  test_ext1_and_ext3_brute_force("Relaxed Pure BSS (rho=0) atMost K=3",
                                 p_rho0, 3, false, 1, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Relaxed Pure BSS (rho=0) exact  K=3",
                                 p_rho0, 3, true,  1, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Relaxed Pure BSS (rho=0) Top-5 atMost K=2",
                                 p_rho0, 2, false, 5, 1e-7, false, false);

  /* 2. Raised L0_CARD_MAX_LEAF_IT (> 4096): ill-conditioned 2-col rho=0 leaf requiring >4096 CCD sweeps */
  {
    OwnedProb ill;
    ill.n = 2ULL;
    ill.p = 2ULL;
    /* Two nearly collinear columns: condition number ~ 2500 (rho = 0) */
    ill.X = {1.0, 0.0,  1.0, 0.04};
    ill.y = {1.0, 0.02};
    ill.lam0 = {0.0, 0.0};
    ill.lam_pos = {0.0, 0.0};
    ill.lam_neg = {0.0, 0.0};
    ill.rho = {0.0, 0.0};
    ill.lo = {-10.0, -10.0};
    ill.hi = {10.0, 10.0};
    auto pb = ill.pack_bwn1();
    u64 wl = bwen_l0_card_work_bytes(ill.n, ill.p, 1ULL, 0ULL);
    std::vector<u8> work(wl, 0u);
    /* With only 256 sweeps, gap cannot reach 1e-11; with 20000 sweeps (> 4096), it certifies! */
    u64 flags_small = (1ULL << 8ULL) | L0_CARD_FLAG_EXACT | (256ULL << 16ULL);
    auto cfg_small = pack_cfg(1e-11, 1000ULL, flags_small, 2ULL, ill.lam0);
    u64 rc_small = bwen_l0_card_solve_arena(pb.data(), pb.size(),
                                            cfg_small.data(), cfg_small.size(),
                                            work.data(), wl);
    expect(rc_small == 0ULL, "ill-conditioned rho=0 fails with only 256 sweeps");

    u64 flags_big = (1ULL << 8ULL) | L0_CARD_FLAG_EXACT | (20000ULL << 16ULL);
    auto cfg_big = pack_cfg(1e-11, 1000ULL, flags_big, 2ULL, ill.lam0);
    u64 rc_big = bwen_l0_card_solve_arena(pb.data(), pb.size(),
                                          cfg_big.data(), cfg_big.size(),
                                          work.data(), wl);
    expect(rc_big == 1ULL && bwen_rd_u64(work.data(), 48ULL) == 1ULL &&
           iv_is_finite(bwen_rd_f64(work.data(), 8ULL)) &&
           iv_is_finite(bwen_rd_f64(work.data(), 16ULL)),
           "ill-conditioned rho=0 certifies with leaf_iters=20000 (> 4096)");
    std::printf("  [PASS] Relaxed leaf_iters=20000 (>4096) ill-conditioned rho=0 certified\n");
  }

  /* 3. Raised L0_CARD_MAX_P = 16384: p = 16384, K = 1 Pure BSS (rho = 0) exact recovery + p = 16385 rejected */
  {
    const u64 n = 8ULL;
    const u64 p = 16384ULL;
    OwnedProb big;
    big.n = n;
    big.p = p;
    big.X.resize(n * p);
    big.y.resize(n, 0.0);
    Rng rng(16384ULL);
    for (u64 j = 0; j < p; ++j) {
      f64 norm2 = 0.0;
      for (u64 i = 0; i < n; ++i) {
        f64 v = rng.normal();
        big.X[j * n + i] = v;
        norm2 += v * v;
      }
      f64 inv = 1.0 / std::sqrt(norm2);
      for (u64 i = 0; i < n; ++i) { big.X[j * n + i] *= inv; }
    }
    /* Plant a strong clean 1-sparse signal at column j_star = 12345 (> 4096) */
    const u64 j_star = 12345ULL;
    for (u64 i = 0; i < n; ++i) { big.X[j_star * n + i] = (i == 0ULL) ? 1.0 : 0.0; }
    for (u64 j = 0; j < p; ++j) {
      if (j != j_star) { big.X[j * n + 0ULL] *= 0.05; }
    }
    big.y[0] = 3.5;
    big.lam0.assign(p, 0.0);
    big.lam_pos.assign(p, 0.0);
    big.lam_neg.assign(p, 0.0);
    big.rho.assign(p, 0.0);
    big.lo.assign(p, -10.0);
    big.hi.assign(p, 10.0);

    u64 wl = bwen_l0_card_work_bytes(n, p, 1ULL, 0ULL);
    expect(wl > 0ULL, "p=16384 work_bytes non-zero");
    expect(bwen_l0_card_work_bytes(n, p + 1ULL, 1ULL, 0ULL) == 0ULL,
           "p=16385 rejected by work_bytes");
    auto pb = big.pack_bwn1();
    /* Sub-optimal warm start at j_star=12345 triggers root screening across all 16,384 vars */
    std::vector<f64> warm_b(p, 0.0);
    warm_b[j_star] = 3.0;
    std::vector<std::vector<f64>> warm_pool = {warm_b};
    auto cfg = pack_cfg(1e-7, 2ULL * (p + 1ULL),
                        (1ULL << 8ULL) | L0_CARD_FLAG_WARM_POOL, 1ULL, big.lam0, &warm_pool);
    std::vector<u8> work(wl, 0u);
    u64 rc = bwen_l0_card_solve_arena(pb.data(), pb.size(),
                                      cfg.data(), cfg.size(),
                                      work.data(), wl);
    expect(rc == 1ULL && bwen_rd_u64(work.data(), 48ULL) == 1ULL,
           "p=16384 K=1 Pure BSS (rho=0) certified");
    f64 best_p = bwen_rd_f64(work.data(), 16ULL);
    u64 nodes = bwen_rd_u64(work.data(), 40ULL);
    u64 beta_off = BWEN_OUT_HDR_BYTES + 8ULL;
    f64 b_star = bwen_rd_f64(work.data(), beta_off + j_star * 8ULL);
    expect(best_p <= 1e-6 && std::fabs(b_star - 3.5) <= 1e-3,
           "p=16384 recovered planted j_star=12345 with beta=3.5");
    std::printf("  [PASS] Relaxed p=16384 K=1 Pure BSS (rho=0) certified in %llu nodes (beta[12345]=%.4f)\n",
                (unsigned long long)nodes, b_star);
  }
}

}  // namespace

int main() {
  std::printf("=== test_l0_card_verified (ASan/UBSan + Brute-Force C(p,K) Parity) ===\n");

  auto p_enet = make_correlated_prob(16, 10, 101, 0.45, 0.08, 0.03, 0.20, -2.0, 2.0);
  auto p_bss  = make_correlated_prob(16, 10, 202, 0.35, 0.00, 0.00, 0.15, -3.0, 3.0);
  auto p_beer = make_beers_law_spectral_prob(0.0);
  auto p_beer_l0 = make_beers_law_spectral_prob(0.05);

  /* Extension 1: cardinality-capped & exact-K */
  test_ext1_and_ext3_brute_force("Ext1 Enet atMost K=3", p_enet, 3, false, 1, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Ext1 Enet exact  K=3", p_enet, 3, true,  1, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Ext1 Pure BSS (lam0=0) atMost K=3", p_bss, 3, false, 1, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Ext1 Pure BSS (lam0=0) exact  K=3", p_bss, 3, true,  1, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Ext1 Pure BSS no-screen K=2", p_bss, 2, false, 1, 1e-7, true, false);
  test_ext1_and_ext3_brute_force("Ext1 BeerLaw (lam0=0) K=3", p_beer, 3, false, 1, 1e-7, false, false);

  /* Extension 2: exact cardinality path q = 1..4 */
  test_ext2_path_brute_force("Ext2 Enet path q=1..4", p_enet, 4, 1e-7);
  test_ext2_path_brute_force("Ext2 Pure BSS path q=1..4", p_bss, 4, 1e-7);
  test_ext2_path_brute_force("Ext2 BeerLaw path q=1..4", p_beer, 4, 1e-7);

  /* Extension 3: Top-M Rashomon (M = 5, 10), exact & atMost, cold & poisoned warm-pool */
  test_ext1_and_ext3_brute_force("Ext3 Enet Top-5 atMost K=3", p_enet, 3, false, 5, 1e-7, false, false);
  test_ext1_and_ext3_brute_force("Ext3 Enet Top-10 exact K=3", p_enet, 3, true, 10, 1e-7, false, true);
  test_ext1_and_ext3_brute_force("Ext3 Pure BSS Top-5 exact K=3", p_bss, 3, true, 5, 1e-7, false, true);
  test_ext1_and_ext3_brute_force("Ext3 BeerLaw Top-5 exact K=3", p_beer, 3, true, 5, 1e-7, false, true);
  test_ext1_and_ext3_brute_force("Ext3 BeerLaw+L0 Top-5 atMost K=3", p_beer_l0, 3, false, 5, 1e-7, false, false);

  /* Hostile rejections */
  test_hostile_rejections(p_enet);

  /* Relaxed completeness regressions (rho=0 Pure BSS, leaf_iters>4096, p=16384) */
  test_relaxed_completeness_regressions();

  std::printf("=== ALL TESTS PASSED ===\n");
  return 0;
}
