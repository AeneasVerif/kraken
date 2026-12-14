/*
 * test_l0_bnb.cpp - Unit tests, brute-force 2^p global optimality parity,
 * hostile L0B1 proof-tree rejection tests, and head-to-head benchmark of
 * bwen_l0_bnb.h vs an El0ps-style residual-only WS-CD BnB baseline on real
 * academic datasets.
 *
 * Compile & run (ASan + UBSan):
 *   g++ -O2 -g -std=c++17 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *       -I../../../Frontend/C0 test_l0_bnb.cpp -o /tmp/test_l0_bnb_asan && \
 *       /tmp/test_l0_bnb_asan --tests-only
 *
 * Compile & run (Release benchmark):
 *   g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror \
 *       -I../../../Frontend/C0 test_l0_bnb.cpp -o /tmp/test_l0_bnb && \
 *       /tmp/test_l0_bnb
 */

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "bwen_l0_bnb.h"

#if defined(__has_include)
#if __has_include("bwen_l0_checker.h")
#define HAVE_BWEN_L0_CHECKER 1
#include "bwen_l0_checker.h"
#endif
#if __has_include("bwen_l0_verified_solver.h")
#define HAVE_BWEN_L0_VERIFIED_SOLVER 1
#include "bwen_l0_verified_solver.h"
#endif
#endif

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
    auto put = [&](const std::vector<f64> &v) {
      std::memcpy(buf.data() + off, v.data(), v.size() * sizeof(f64));
      off += v.size() * sizeof(f64);
    };
    put(X);
    put(y);
    put(lam_pos);
    put(lam_neg);
    put(rho);
    put(lo);
    put(hi);
    return buf;
  }
};

OwnedProb make_synth(u64 n, u64 p, u64 seed, f64 corr, u64 k_true) {
  OwnedProb op;
  op.n = n;
  op.p = p;
  op.X.assign(n * p, 0.0);
  op.y.assign(n, 0.0);
  op.lam0.assign(p, 0.0);
  op.lam_pos.assign(p, 0.0);
  op.lam_neg.assign(p, 0.0);
  op.rho.assign(p, 0.0);
  op.lo.assign(p, iv_ninf());
  op.hi.assign(p, iv_pinf());

  Rng rng(seed);
  f64 inv_sn = 1.0 / std::sqrt((f64)n);
  f64 s = std::sqrt(1.0 - corr * corr);
  for (u64 i = 0ULL; i < n; ++i) {
    f64 prev = rng.normal();
    op.X[i] = prev * inv_sn;
    for (u64 j = 1ULL; j < p; ++j) {
      prev = corr * prev + s * rng.normal();
      op.X[j * n + i] = prev * inv_sn;
    }
  }
  for (u64 j = 0ULL; j < k_true && j < p; ++j) {
    f64 c = ((j & 1ULL) == 0ULL ? 1.4 : -1.1) * (1.0 + 0.2 * (f64)j);
    for (u64 i = 0ULL; i < n; ++i) { op.y[i] += op.X[j * n + i] * c; }
  }
  for (u64 i = 0ULL; i < n; ++i) { op.y[i] += 0.15 * rng.normal() * inv_sn; }
  return op;
}

/* Brute-force 2^p exact global optimum solver for small p <= 14. */
f64 brute_force_l0(const OwnedProb &op, std::vector<f64> *best_beta_out) {
  u64 n = op.n;
  u64 p = op.p;
  std::vector<f64> G(p * p, 0.0);
  std::vector<f64> xty(p, 0.0);
  f64 y2 = l0bnb::fast_dot(op.y.data(), op.y.data(), n);
  for (u64 j = 0ULL; j < p; ++j) {
    xty[j] = l0bnb::fast_dot(op.X.data() + j * n, op.y.data(), n);
    for (u64 k = j; k < p; ++k) {
      f64 d = l0bnb::fast_dot(op.X.data() + j * n, op.X.data() + k * n, n);
      G[j * p + k] = d;
      G[k * p + j] = d;
    }
  }

  f64 best_P = iv_pinf();
  std::vector<f64> best_beta(p, 0.0);
  u64 n_masks = 1ULL << p;
  std::vector<u64> supp;
  supp.reserve(p);
  std::vector<f64> b(p, 0.0);
  std::vector<f64> grad(p, 0.0);

  for (u64 mask = 0ULL; mask < n_masks; ++mask) {
    supp.clear();
    f64 l0_sum = 0.0;
    for (u64 j = 0ULL; j < p; ++j) {
      b[j] = 0.0;
      if ((mask >> j) & 1ULL) {
        supp.push_back(j);
        l0_sum += op.lam0[j];
      }
    }
    if (supp.empty()) {
      f64 val = 0.5 * y2;
      if (val < best_P) {
        best_P = val;
        best_beta.assign(p, 0.0);
      }
      continue;
    }
    for (u64 j : supp) { grad[j] = xty[j]; }
    for (int it = 0; it < 2000; ++it) {
      f64 md = 0.0;
      for (u64 j : supp) {
        f64 old_b = b[j];
        f64 g = grad[j] + G[j * p + j] * old_b;
        f64 denom = G[j * p + j] + op.rho[j];
        f64 nb = 0.0;
        if (g > op.lam_pos[j] && op.hi[j] > 0.0) {
          nb = (denom > 0.0) ? std::min((g - op.lam_pos[j]) / denom, op.hi[j]) : op.hi[j];
        } else if (g < -op.lam_neg[j] && op.lo[j] < 0.0) {
          nb = (denom > 0.0) ? std::max((g + op.lam_neg[j]) / denom, op.lo[j]) : op.lo[j];
        }
        f64 diff = nb - old_b;
        if (diff != 0.0) {
          b[j] = nb;
          for (u64 k : supp) { grad[k] -= diff * G[j * p + k]; }
          if (std::fabs(diff) > md) { md = std::fabs(diff); }
        }
      }
      if (md < 1e-14) { break; }
    }
    /* Compute exact L0 primal objective. */
    f64 lin = 0.0;
    f64 quad = 0.0;
    f64 reg = 0.0;
    for (u64 j : supp) {
      f64 bj = b[j];
      if (bj != 0.0) {
        reg += op.lam0[j];
        reg += (bj > 0.0) ? (op.lam_pos[j] * bj) : (op.lam_neg[j] * (-bj));
        reg += 0.5 * op.rho[j] * bj * bj;
        lin += bj * xty[j];
        for (u64 k : supp) { quad += bj * b[k] * G[j * p + k]; }
      }
    }
    f64 val = 0.5 * y2 - lin + 0.5 * quad + reg;
    if (val < best_P) {
      best_P = val;
      best_beta = b;
    }
  }
  if (best_beta_out) { *best_beta_out = best_beta; }
  return best_P;
}

/* ========================================================================= */
/*  Reference El0ps-Style Residual-Only WS-CD BnB Baseline (No Gram/AA/Cut)  */
/* ========================================================================= */

l0bnb::L0BnbResult run_el0ps_baseline(const BwenProb &prob, const f64 *lam0, f64 tol) {
  l0bnb::L0BnbConfig bcfg;
  bcfg.tol = tol;
  bcfg.max_nodes = 200000ULL;
  bcfg.max_cd_sweeps = 400u;
  bcfg.anderson_m = 0u;
  bcfg.gram_cap = 0u;
  bcfg.enable_gram = false;
  bcfg.enable_anderson = false;
  bcfg.enable_early_cutoff = false;
  bcfg.enable_node_screen = true;
  bcfg.emit_l0b1 = false;
  l0bnb::L0BnbSolver solver;
  return solver.solve(prob, lam0, bcfg);
}

/* ========================================================================= */
/*  Unit Tests                                                               */
/* ========================================================================= */

bool verify_both_checkers(const std::vector<u8> &pbuf, const std::vector<u8> &tbuf,
                          l0bnb::L0B1VerifyOut *vout) {
  bool ok = l0bnb::l0b1_verify_bytes(pbuf.data(), (u64)pbuf.size(),
                                     tbuf.data(), (u64)tbuf.size(), vout);
#ifdef HAVE_BWEN_L0_CHECKER
  u64 pn = bwen_rd_u64(pbuf.data(), 16ULL);
  u64 pp = bwen_rd_u64(pbuf.data(), 24ULL);
  u64 nn = (tbuf.size() >= L0B1_WIRE_HDR_BYTES) ? bwen_rd_u64(tbuf.data(), 32ULL) : 1ULL;
  if (nn == 0ULL || nn > L0B1_MAX_NODES) { nn = 1ULL; }
  u64 wlen = bwen_l0_check_work_bytes(pn, pp, nn);
  std::vector<u8> work(wlen, 0u);
  u64 ok2 = bwen_l0_check_bytes(pbuf.data(), (u64)pbuf.size(),
                                tbuf.data(), (u64)tbuf.size(),
                                work.data(), wlen);
  if ((ok ? 1ULL : 0ULL) != ok2) {
    std::printf("  [ERROR] Checker mismatch: self=%d vs bwen_l0_check_bytes=%llu\n",
                (int)ok, (unsigned long long)ok2);
    return false;
  }
#endif
  return ok;
}

bool test_brute_force_parity() {
  std::printf("=== Test 1: Brute-Force 2^p Exact Global Optimality Parity ===\n");
  struct Case {
    const char *name;
    u64 n;
    u64 p;
    u64 seed;
    f64 corr;
    int kind; /* 0: L0+L2, 1: L0+Big-M, 2: L0+L1+L2, 3: NN-L0 */
  };
  const Case cases[] = {
      {"L0+L2 (p=10, corr=0.5)", 60, 10, 101, 0.5, 0},
      {"L0+L2 (p=12, corr=0.7)", 80, 12, 202, 0.7, 0},
      {"L0+Big-M (p=10, corr=0.4)", 60, 10, 303, 0.4, 1},
      {"L0+Big-M (p=12, corr=0.6)", 70, 12, 404, 0.6, 1},
      {"L0+L1+L2 (p=11, asym)", 64, 11, 505, 0.5, 2},
      {"NN-L0 (p=11, non-neg)", 64, 11, 606, 0.5, 3},
  };

  for (const auto &c : cases) {
    OwnedProb op = make_synth(c.n, c.p, c.seed, c.corr, 4ULL);
    if (c.kind == 0) {
      op.lam0.assign(c.p, 0.25);
      op.rho.assign(c.p, 0.15);
    } else if (c.kind == 1) {
      op.lam0.assign(c.p, 0.30);
      op.rho.assign(c.p, 0.0);
      op.lo.assign(c.p, -2.5);
      op.hi.assign(c.p, 2.5);
    } else if (c.kind == 2) {
      op.lam0.assign(c.p, 0.20);
      op.lam_pos.assign(c.p, 0.08);
      op.lam_neg.assign(c.p, 0.14);
      op.rho.assign(c.p, 0.10);
      op.lo.assign(c.p, -3.0);
      op.hi.assign(c.p, 3.0);
    } else {
      op.lam0.assign(c.p, 0.20);
      op.rho.assign(c.p, 0.12);
      op.lo.assign(c.p, 0.0);
      op.hi.assign(c.p, iv_pinf());
    }

    std::vector<f64> bf_beta;
    f64 bf_P = brute_force_l0(op, &bf_beta);

    l0bnb::L0BnbConfig cfg;
    cfg.tol = 1e-11;
    cfg.emit_l0b1 = true;
    l0bnb::L0BnbSolver solver;
    l0bnb::L0BnbResult res = solver.solve(op.view(), op.lam0.data(), cfg);

    std::vector<u8> pbuf = op.pack_bwn1();
    l0bnb::L0B1VerifyOut vout;
    bool vok = res.certified && verify_both_checkers(pbuf, res.l0b1_bytes, &vout);
    f64 diff = std::fabs(res.P_hi - bf_P);

    std::printf("  %-26s bf=%.10f bnb=%.10f |diff|=%.2e nodes=%llu leaves=%llu L0B1=%s\n",
                c.name, bf_P, res.P_hi, diff,
                (unsigned long long)res.nodes_explored,
                (unsigned long long)res.leaves_pruned,
                vok ? "PASS" : "FAIL");
    if (!vok || diff > 1e-10) {
      std::printf("  [FAIL] %s: vok=%d err=%u diff=%.3e\n",
                  c.name, (int)vok, vout.err_code, diff);
      return false;
    }

    if (c.kind == 2) {
      l0bnb::L0BnbConfig dcfg = cfg;
      dcfg.enable_best_first = false;
      l0bnb::L0BnbSolver dsolver;
      l0bnb::L0BnbResult dres = dsolver.solve(op.view(), op.lam0.data(), dcfg);
      l0bnb::L0B1VerifyOut dvout;
      bool dvok = dres.certified && verify_both_checkers(pbuf, dres.l0b1_bytes, &dvout);
      f64 ddiff = std::fabs(dres.P_hi - bf_P);
      bool dlo_ok = iv_is_finite(dres.D_lo) && dres.D_lo <= dres.P_hi &&
                    f64_sub_hi(dres.P_hi, dres.D_lo) <= dcfg.tol;
      if (!dvok || ddiff > 1e-10 || !dlo_ok) {
        std::printf("  [FAIL] %s (DFS mode): dvok=%d dlo_ok=%d D_lo=%.10f P_hi=%.10f diff=%.3e\n",
                    c.name, (int)dvok, (int)dlo_ok, dres.D_lo, dres.P_hi, ddiff);
        return false;
      }
    }
  }
  return true;
}

bool test_hostile_trees() {
  std::printf("\n=== Test 2: Hostile L0B1 Proof-Tree Rejection Tests ===\n");
  OwnedProb op = make_synth(40, 8, 777, 0.6, 3ULL);
  op.lam0.assign(8, 0.15);
  op.rho.assign(8, 0.05);

  l0bnb::L0BnbConfig cfg;
  cfg.tol = 1e-8;
  cfg.emit_l0b1 = true;
  l0bnb::L0BnbSolver solver;
  l0bnb::L0BnbResult res = solver.solve(op.view(), op.lam0.data(), cfg);
  std::vector<u8> pbuf = op.pack_bwn1();
  l0bnb::L0B1VerifyOut vout;

  if (!res.certified || !l0bnb::l0b1_verify_bytes(pbuf.data(), (u64)pbuf.size(),
                                                  res.l0b1_bytes.data(),
                                                  (u64)res.l0b1_bytes.size(), &vout)) {
    std::printf("  [FAIL] Baseline valid tree failed verification!\n");
    return false;
  }
  if (vout.n_nodes < 3ULL) {
    std::printf("  [INFO] Root pruned directly; adjusting lam0 to force branching...\n");
    op.lam0.assign(8, 0.08);
    op.rho.assign(8, 0.02);
    res = solver.solve(op.view(), op.lam0.data(), cfg);
    pbuf = op.pack_bwn1();
    if (!res.certified || !l0bnb::l0b1_verify_bytes(pbuf.data(), (u64)pbuf.size(),
                                                    res.l0b1_bytes.data(),
                                                    (u64)res.l0b1_bytes.size(), &vout) ||
        vout.n_nodes < 3ULL) {
      std::printf("  [FAIL] Could not produce multi-node tree for hostile tests.\n");
      return false;
    }
  }
  std::printf("  Valid baseline tree: nodes=%llu leaves=%llu (PASS)\n",
              (unsigned long long)vout.n_nodes, (unsigned long long)vout.n_leaves);

  u64 nodes_off = L0B1_WIRE_HDR_BYTES + 2ULL * op.p * 8ULL;
  u64 thetas_off = nodes_off + vout.n_nodes * L0B1_NODE_BYTES;

  auto expect_reject_prob = [&](const char *label, const std::vector<u8> &pb,
                              const std::vector<u8> &bad) -> bool {
    l0bnb::L0B1VerifyOut bv;
    bool ok1 = l0bnb::l0b1_verify_bytes(pb.data(), (u64)pb.size(),
                                        bad.data(), (u64)bad.size(), &bv);
#ifdef HAVE_BWEN_L0_CHECKER
    u64 nn = (bad.size() >= L0B1_WIRE_HDR_BYTES) ? bwen_rd_u64(bad.data(), 32ULL) : vout.n_nodes;
    if (nn == 0ULL || nn > BWEN_MAX_DIM) { nn = vout.n_nodes; }
    u64 wlen = bwen_l0_check_work_bytes(op.n, op.p, nn);
    if (wlen < BWEN_OUT_HDR_BYTES) { wlen = BWEN_OUT_HDR_BYTES; }
    std::vector<u8> work(wlen, 0u);
    u64 c0 = bwen_l0_check_bytes(pb.data(), (u64)pb.size(),
                                 bad.data(), (u64)bad.size(),
                                 work.data(), wlen);
    bool rej = (!ok1) && (c0 == 0ULL);
    std::printf("  %-34s rejected=%s (err=%u, c0=%llu)\n", label,
                rej ? "YES" : "NO [FAIL]", bv.err_code, (unsigned long long)c0);
    return rej;
#else
    std::printf("  %-34s rejected=%s (err=%u)\n", label, ok1 ? "NO [FAIL]" : "YES",
                bv.err_code);
    return !ok1;
#endif
  };

  auto expect_reject = [&](const char *label, const std::vector<u8> &bad) -> bool {
    return expect_reject_prob(label, pbuf, bad);
  };

  bool all_ok = true;

  /* 1. Bad magic */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    bwen_wr_u64(bad.data(), 0ULL, 0xDEADBEEFULL);
    all_ok = expect_reject("Bad magic", bad) && all_ok;
  }
  /* 2. Bad child index (left_idx == idx) */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    l0bnb::wr_u32(bad.data(), nodes_off + 8ULL, 0u);
    all_ok = expect_reject("Bad child index (left_idx <= idx)", bad) && all_ok;
  }
  /* 3. Missing branch (left_idx == right_idx) */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    u32 lidx = l0bnb::rd_u32(bad.data(), nodes_off + 8ULL);
    l0bnb::wr_u32(bad.data(), nodes_off + 12ULL, lidx);
    all_ok = expect_reject("Missing branch (left == right)", bad) && all_ok;
  }
  /* 3b. R95 P2-22: Minimal 2-node branch with left_idx == right_idx */
  {
    OwnedProb bop = make_synth(4, 2, 95221ULL, 0.1, 1ULL);
    bop.lam0.assign(2, 0.5);
    bop.rho.assign(2, 0.1);
    std::vector<u8> bpbuf = bop.pack_bwn1();
    const u64 bn_nodes = 2ULL;
    const u64 bn_leaves = 1ULL;
    u64 btlen = L0B1_WIRE_HDR_BYTES + 2ULL * bop.p * 8ULL +
                bn_nodes * L0B1_NODE_BYTES + bn_leaves * bop.n * 8ULL;
    std::vector<u8> bbad(btlen, 0u);
    bwen_wr_u64(bbad.data(), 0ULL, L0B1_WIRE_MAGIC);
    bwen_wr_u64(bbad.data(), 8ULL, L0B1_WIRE_VERSION);
    bwen_wr_u64(bbad.data(), 16ULL, bop.n);
    bwen_wr_u64(bbad.data(), 24ULL, bop.p);
    bwen_wr_u64(bbad.data(), 32ULL, bn_nodes);
    bwen_wr_u64(bbad.data(), 40ULL, bn_leaves);
    bwen_wr_f64(bbad.data(), 48ULL, 1e-6);
    bwen_wr_u64(bbad.data(), 56ULL, btlen);
    for (u64 j = 0ULL; j < bop.p; ++j) {
      bwen_wr_f64(bbad.data(), L0B1_WIRE_HDR_BYTES + j * 8ULL, bop.lam0[j]);
    }
    u64 bnoff = L0B1_WIRE_HDR_BYTES + 2ULL * bop.p * 8ULL;
    l0bnb::wr_u32(bbad.data(), bnoff, L0B1_KIND_BRANCH);
    l0bnb::wr_u32(bbad.data(), bnoff + 4ULL, 0u);
    l0bnb::wr_u32(bbad.data(), bnoff + 8ULL, 1u);
    l0bnb::wr_u32(bbad.data(), bnoff + 12ULL, 1u);
    l0bnb::wr_u32(bbad.data(), bnoff + L0B1_NODE_BYTES, L0B1_KIND_LEAF);
    all_ok = expect_reject_prob("R95 P2-22: 2-node branch left==right", bpbuf, bbad) && all_ok;
  }
  /* 3c. R95 P2-22: Leaf with non-zero left_idx / right_idx */
  {
    std::vector<u8> bad_l = res.l0b1_bytes;
    std::vector<u8> bad_r = res.l0b1_bytes;
    bool mutated = false;
    for (u64 k = 0ULL; k < vout.n_nodes; ++k) {
      u64 noff = nodes_off + k * L0B1_NODE_BYTES;
      if (l0bnb::rd_u32(bad_l.data(), noff) == L0B1_KIND_LEAF) {
        l0bnb::wr_u32(bad_l.data(), noff + 8ULL, 1u);
        l0bnb::wr_u32(bad_r.data(), noff + 12ULL, 1u);
        mutated = true;
        break;
      }
    }
    all_ok = mutated && expect_reject("R95 P2-22: Leaf left_idx != 0", bad_l) && all_ok;
    all_ok = mutated && expect_reject("R95 P2-22: Leaf right_idx != 0", bad_r) && all_ok;
  }
  /* 3d. R95 P2-22: Duplicate leaf var_or_leaf index */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    u32 first_leaf_idx = 0u;
    int seen_leaves = 0;
    for (u64 k = 0ULL; k < vout.n_nodes; ++k) {
      u64 noff = nodes_off + k * L0B1_NODE_BYTES;
      if (l0bnb::rd_u32(bad.data(), noff) == L0B1_KIND_LEAF) {
        if (seen_leaves == 0) {
          first_leaf_idx = l0bnb::rd_u32(bad.data(), noff + 4ULL);
        } else {
          l0bnb::wr_u32(bad.data(), noff + 4ULL, first_leaf_idx);
        }
        seen_leaves += 1;
      }
    }
    all_ok = (seen_leaves >= 2) &&
             expect_reject("R95 P2-22: Duplicate leaf index", bad) && all_ok;
  }
  /* 3e. R95 P2-22: Unvisited node (visited_cnt != n_nodes) & leaf count mismatch */
  {
    std::vector<u8> bad_unv = res.l0b1_bytes;
    u64 new_nodes = vout.n_nodes + 1ULL;
    u64 new_thetas_off = nodes_off + new_nodes * L0B1_NODE_BYTES;
    std::vector<u8> leaf_bytes(bad_unv.begin() + (std::ptrdiff_t)thetas_off, bad_unv.end());
    bad_unv.resize(new_thetas_off, 0u);
    l0bnb::wr_u32(bad_unv.data(), nodes_off + vout.n_nodes * L0B1_NODE_BYTES, L0B1_KIND_LEAF);
    bad_unv.insert(bad_unv.end(), leaf_bytes.begin(), leaf_bytes.end());
    bwen_wr_u64(bad_unv.data(), 32ULL, new_nodes);
    bwen_wr_u64(bad_unv.data(), 56ULL, (u64)bad_unv.size());
    all_ok = expect_reject("R95 P2-22: Unvisited node mismatch", bad_unv) && all_ok;

    std::vector<u8> bad_lc = res.l0b1_bytes;
    bad_lc.resize(bad_lc.size() + op.n * 8ULL, 0u);
    bwen_wr_u64(bad_lc.data(), 40ULL, vout.n_leaves + 1ULL);
    bwen_wr_u64(bad_lc.data(), 56ULL, (u64)bad_lc.size());
    all_ok = expect_reject("R95 P2-22: Leaf count mismatch", bad_lc) && all_ok;
  }
  /* 4. Poisoned leaf dual */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    for (u64 i = 0ULL; i < op.n; ++i) {
      bwen_wr_f64(bad.data(), thetas_off + i * 8ULL, 100.0);
    }
    all_ok = expect_reject("Poisoned leaf dual theta", bad) && all_ok;
  }
  /* 5. Non-zero padding */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    bwen_wr_u64(bad.data(), nodes_off + 16ULL, 1ULL);
    all_ok = expect_reject("Non-zero node padding", bad) && all_ok;
  }
  /* 6. Truncated buffer */
  {
    std::vector<u8> bad = res.l0b1_bytes;
    bad.resize(bad.size() - 8ULL);
    all_ok = expect_reject("Truncated L0B1 buffer", bad) && all_ok;
  }
  /* 7. Infeasible beta_best (outside box) */
  {
    OwnedProb op_box = op;
    op_box.lo.assign(op.p, -0.5);
    op_box.hi.assign(op.p, 0.5);
    std::vector<u8> pbuf_box = op_box.pack_bwn1();
    std::vector<u8> bad = res.l0b1_bytes;
    bwen_wr_f64(bad.data(), L0B1_WIRE_HDR_BYTES + op.p * 8ULL, 99.0);
    all_ok = expect_reject_prob("Infeasible beta_best", pbuf_box, bad) && all_ok;
  }
  /* 8. R89 P1-10: Exponential 2^64 DAG DoS (65-node chain where node i -> (i+1, i+1)) */
  {
    OwnedProb dop = make_synth(4, 65, 888, 0.2, 1ULL);
    dop.lam0.assign(65, 1.0);
    dop.rho.assign(65, 0.1);
    std::vector<u8> dpbuf = dop.pack_bwn1();
    const u64 dn_nodes = 65ULL;
    const u64 dn_leaves = 1ULL;
    u64 dtlen = L0B1_WIRE_HDR_BYTES + 2ULL * dop.p * 8ULL +
                dn_nodes * L0B1_NODE_BYTES + dn_leaves * dop.n * 8ULL;
    std::vector<u8> dag(dtlen, 0u);
    bwen_wr_u64(dag.data(), 0ULL, L0B1_WIRE_MAGIC);
    bwen_wr_u64(dag.data(), 8ULL, L0B1_WIRE_VERSION);
    bwen_wr_u64(dag.data(), 16ULL, dop.n);
    bwen_wr_u64(dag.data(), 24ULL, dop.p);
    bwen_wr_u64(dag.data(), 32ULL, dn_nodes);
    bwen_wr_u64(dag.data(), 40ULL, dn_leaves);
    bwen_wr_f64(dag.data(), 48ULL, 1e-6);
    bwen_wr_u64(dag.data(), 56ULL, dtlen);
    for (u64 j = 0ULL; j < dop.p; ++j) {
      bwen_wr_f64(dag.data(), L0B1_WIRE_HDR_BYTES + j * 8ULL, dop.lam0[j]);
    }
    u64 dnoff = L0B1_WIRE_HDR_BYTES + 2ULL * dop.p * 8ULL;
    for (u64 k = 0ULL; k + 1ULL < dn_nodes; ++k) {
      u64 off = dnoff + k * L0B1_NODE_BYTES;
      l0bnb::wr_u32(dag.data(), off, L0B1_KIND_BRANCH);
      l0bnb::wr_u32(dag.data(), off + 4ULL, (u32)k);
      l0bnb::wr_u32(dag.data(), off + 8ULL, (u32)(k + 1ULL));
      l0bnb::wr_u32(dag.data(), off + 12ULL, (u32)(k + 1ULL));
    }
    l0bnb::wr_u32(dag.data(), dnoff + (dn_nodes - 1ULL) * L0B1_NODE_BYTES, L0B1_KIND_LEAF);
    bool ok1 = l0bnb::l0b1_verify_bytes(dpbuf.data(), (u64)dpbuf.size(),
                                        dag.data(), (u64)dag.size(), &vout);
#ifdef HAVE_BWEN_L0_CHECKER
    u64 dwlen = bwen_l0_check_work_bytes(dop.n, dop.p, dn_nodes);
    std::vector<u8> dwork(dwlen, 0u);
    u64 ok2 = bwen_l0_check_bytes(dpbuf.data(), (u64)dpbuf.size(),
                                  dag.data(), (u64)dag.size(),
                                  dwork.data(), dwlen);
    bool dag_rej = (!ok1) && (ok2 == 0ULL);
    std::printf("  %-34s rejected=%s (c0=%llu)\n", "Exp 2^64 DAG DoS (65-node chain)",
                dag_rej ? "YES" : "NO [FAIL]", (unsigned long long)ok2);
#else
    bool dag_rej = !ok1;
    std::printf("  %-34s rejected=%s\n", "Exp 2^64 DAG DoS (65-node chain)",
                dag_rej ? "YES" : "NO [FAIL]");
#endif
    all_ok = dag_rej && all_ok;
  }

  return all_ok;
}

#ifdef HAVE_BWEN_L0_VERIFIED_SOLVER
bool test_r101_p1_3_root_primal_overflow() {
  std::printf("\n=== Test 3: R101 P1-3 Root leaf_primal_upper Overflow & Init ===\n");
  bool all_ok = true;

  OwnedProb op;
  op.n = 1ULL;
  op.p = 1ULL;
  op.X = {1.0};
  op.y = {1e200};
  op.lam0 = {0.0};
  op.lam_pos = {0.0};
  op.lam_neg = {0.0};
  op.rho = {1.0};
  op.lo = {-1.0};
  op.hi = {1.0};

  std::vector<u8> pbuf = op.pack_bwn1();
  std::vector<u8> cbuf(L0_VSOLV_CFG_HDR + op.p * 8ULL, 0u);
  bwen_wr_f64(cbuf.data(), 0ULL, 1.0);   /* tol = 1.0 */
  bwen_wr_u64(cbuf.data(), 8ULL, 0ULL);  /* max_nodes = default */
  bwen_wr_u64(cbuf.data(), 16ULL, 0ULL); /* flags = 0 */
  bwen_wr_f64(cbuf.data(), 24ULL, op.lam0[0]);

  u64 wlen = bwen_l0_vsolv_work_bytes(op.n, op.p);
  if (wlen == 0ULL) {
    std::printf("  [FAIL] bwen_l0_vsolv_work_bytes returned 0\n");
    return false;
  }

  auto check_overflow_hdr = [&](const char *label, const std::vector<u8> &work, u64 rc) -> bool {
    u64 status = bwen_rd_u64(work.data(), 0ULL);
    f64 min_D_lo = bwen_rd_f64(work.data(), 8ULL);
    f64 best_P_hi = bwen_rd_f64(work.data(), 16ULL);
    f64 max_gap_hi = bwen_rd_f64(work.data(), 24ULL);
    u64 err_code = bwen_rd_u64(work.data(), 32ULL);
    u64 nodes_explored = bwen_rd_u64(work.data(), 40ULL);
    u64 hdr_n = bwen_rd_u64(work.data(), 48ULL);
    u64 hdr_p = bwen_rd_u64(work.data(), 56ULL);
    bool ok = (rc == 0ULL) && (status == 0ULL) &&
              (min_D_lo == iv_ninf()) && (best_P_hi == iv_pinf()) &&
              (max_gap_hi == iv_pinf()) &&
              (err_code == BWEN_ERR_PRIMAL_NONFIN) &&
              (nodes_explored == 0ULL) && (hdr_n == 1ULL) && (hdr_p == 1ULL);
    std::printf("  %-42s rc=%llu err=%llu D_lo=%g P_hi=%g gap=%g nodes=%llu -> %s\n",
                label, (unsigned long long)rc, (unsigned long long)err_code,
                min_D_lo, best_P_hi, max_gap_hi, (unsigned long long)nodes_explored,
                ok ? "PASS" : "FAIL");
    return ok;
  };

  /* 1. Poisoned 0xAA scratch buffer: must not leak garbage into work[8..48). */
  {
    std::vector<u8> work(wlen, 0xAAu);
    u64 rc = bwen_l0_vsolv_solve_and_check_bytes(
        pbuf.data(), (u64)pbuf.size(), cbuf.data(), (u64)cbuf.size(),
        work.data(), wlen);
    all_ok = check_overflow_hdr("Poisoned 0xAA work (root primal overflow)", work, rc) && all_ok;
  }

  /* 2. Zero-filled work buffer: must preserve (-Inf, +Inf, +Inf), not (0, 0, 0). */
  {
    std::vector<u8> work(wlen, 0u);
    u64 rc = bwen_l0_vsolv_solve_and_check_bytes(
        pbuf.data(), (u64)pbuf.size(), cbuf.data(), (u64)cbuf.size(),
        work.data(), wlen);
    all_ok = check_overflow_hdr("Zero-filled work (root primal overflow)", work, rc) && all_ok;
  }

  /* 3. Direct bwen_l0_vsolv_dfs_core call with uninitialized output fields (ASan/UBSan). */
  {
    BwenProb pr = op.view();
    BwenL0VsolvState *st = new BwenL0VsolvState;
    st->cert.D_lo = iv_ninf();
    st->cert.P_hi = iv_pinf();
    st->cert.gap_hi = iv_pinf();
    st->cert.rad_hi = iv_pinf();
    st->cert.tmp_lo = 0.0;
    st->cert.tmp_hi = 0.0;
    st->cert.certified = 0ULL;
    st->cert.screened_count = 0ULL;
    st->cert.err_code = BWEN_OK;
    std::vector<f64> beta_best(op.p, 0.0), beta_cand(op.p, 0.0);
    std::vector<f64> theta_cand(op.n, 0.0), r_cand(op.n, 0.0), work_2n(2ULL * op.n, 0.0);
    u64 stride = bwen_align8(op.p);
    std::vector<u8> cur_assign(stride, 0u), stack_buf((op.p + 2ULL) * stride, 0u);
    st->beta_best = beta_best.data();
    st->beta_cand = beta_cand.data();
    st->theta_cand = theta_cand.data();
    st->r_cand = r_cand.data();
    st->work_2n = work_2n.data();
    st->cur_assign = cur_assign.data();
    st->stack_buf = stack_buf.data();

    bool ok_dfs = bwen_l0_vsolv_dfs_core(&pr, op.lam0.data(), st, 1.0, 100ULL, 0ULL);
    bool dfs_ok = (!ok_dfs) && (st->cert.err_code == BWEN_ERR_PRIMAL_NONFIN) &&
                  (st->min_D_lo == iv_ninf()) && (st->best_P_hi == iv_pinf()) &&
                  (st->max_gap_hi == iv_pinf()) && (st->nodes_explored == 0ULL);
    std::printf("  %-42s ok=%d err=%llu D_lo=%g P_hi=%g gap=%g nodes=%llu -> %s\n",
                "Direct dfs_core (uninit output fields)", (int)ok_dfs,
                (unsigned long long)st->cert.err_code, st->min_D_lo, st->best_P_hi,
                st->max_gap_hi, (unsigned long long)st->nodes_explored,
                dfs_ok ? "PASS" : "FAIL");
    delete st;
    all_ok = dfs_ok && all_ok;
  }

  /* 4. Valid non-overflowing instance still certifies cleanly with poisoned scratch. */
  {
    OwnedProb vop = make_synth(8, 3, 777, 0.3, 1ULL);
    vop.lam0.assign(3, 0.05);
    vop.rho.assign(3, 0.5);
    vop.lo.assign(3, -2.0);
    vop.hi.assign(3, 2.0);
    std::vector<u8> vpbuf = vop.pack_bwn1();
    std::vector<u8> vcbuf(L0_VSOLV_CFG_HDR + vop.p * 8ULL, 0u);
    bwen_wr_f64(vcbuf.data(), 0ULL, 1e-6);
    bwen_wr_u64(vcbuf.data(), 8ULL, 10000ULL);
    bwen_wr_u64(vcbuf.data(), 16ULL, 1ULL);
    for (u64 j = 0ULL; j < vop.p; ++j) {
      bwen_wr_f64(vcbuf.data(), L0_VSOLV_CFG_HDR + j * 8ULL, vop.lam0[j]);
    }
    u64 vwlen = bwen_l0_vsolv_work_bytes(vop.n, vop.p);
    std::vector<u8> vwork(vwlen, 0xAAu);
    u64 rc = bwen_l0_vsolv_solve_and_check_bytes(
        vpbuf.data(), (u64)vpbuf.size(), vcbuf.data(), (u64)vcbuf.size(),
        vwork.data(), vwlen);
    u64 err_code = bwen_rd_u64(vwork.data(), 32ULL);
    f64 max_gap = bwen_rd_f64(vwork.data(), 24ULL);
    bool vok = (rc == 1ULL) && (err_code == BWEN_OK) && (max_gap <= 1e-6);
    std::printf("  %-42s rc=%llu err=%llu gap=%.3e -> %s\n",
                "Valid poisoned-work solve_and_check_bytes",
                (unsigned long long)rc, (unsigned long long)err_code, max_gap,
                vok ? "PASS" : "FAIL");
    all_ok = vok && all_ok;
  }

  return all_ok;
}

bool test_cr2_relaxed_completeness() {
  std::printf("\n=== Test 4: CR-2 Relaxed Completeness (leaf_iters > 4096, rho=0, Coercive) ===\n");
  bool all_ok = true;

  auto run_arena = [](const OwnedProb &op, f64 tol, u64 max_nodes, u64 flags,
                      f64 *best_p_out, f64 *max_gap_out, u64 *err_out,
                      std::vector<f64> *beta_out) -> u64 {
    std::vector<u8> pbuf = op.pack_bwn1();
    std::vector<u8> cbuf(L0_VSOLV_CFG_HDR + op.p * 8ULL, 0u);
    bwen_wr_f64(cbuf.data(), 0ULL, tol);
    bwen_wr_u64(cbuf.data(), 8ULL, max_nodes);
    bwen_wr_u64(cbuf.data(), 16ULL, flags);
    for (u64 j = 0ULL; j < op.p; ++j) {
      bwen_wr_f64(cbuf.data(), L0_VSOLV_CFG_HDR + j * 8ULL, op.lam0[j]);
    }
    u64 wlen = bwen_l0_vsolv_work_bytes(op.n, op.p);
    std::vector<u8> work(wlen, 0u);
    u64 rc = bwen_l0_verified_solve_arena(pbuf.data(), (u64)pbuf.size(),
                                          cbuf.data(), (u64)cbuf.size(),
                                          work.data(), wlen);
    if (best_p_out) { *best_p_out = bwen_rd_f64(work.data(), 16ULL); }
    if (max_gap_out) { *max_gap_out = bwen_rd_f64(work.data(), 24ULL); }
    if (err_out) { *err_out = bwen_rd_u64(work.data(), 32ULL); }
    if (beta_out) {
      beta_out->resize(op.p);
      for (u64 j = 0ULL; j < op.p; ++j) {
        (*beta_out)[j] = bwen_rd_f64(work.data(), BWEN_OUT_HDR_BYTES + j * 8ULL);
      }
    }
    return rc;
  };

  /* 1. Verify raised L0_VSOLV_MAX_LEAF_ITERS = 2^32 and > 4096 sweeps close ill-cond rho=0. */
  {
    bool cap_ok = (L0_VSOLV_MAX_LEAF_ITERS == 4294967296ULL);
    OwnedProb op;
    op.n = 2ULL;
    op.p = 2ULL;
    /* Highly correlated 2-col Pure BSS (rho=0, mu_2 ~ 1e-4): needs > 4096 CCD sweeps! */
    op.X = {1.0, 0.0,  0.9995, 0.0316};
    op.y = {1.0, 0.05};
    op.lam0 = {0.0001, 0.0001};
    op.lam_pos = {0.0, 0.0};
    op.lam_neg = {0.0, 0.0};
    op.rho = {0.0, 0.0};
    op.lo = {-5.0, -5.0};
    op.hi = {5.0, 5.0};
    f64 p_hi = 0.0, gap = 0.0;
    u64 err = 0ULL;
    u64 rc_4k = run_arena(op, 1e-9, 1024ULL, (4096ULL << 16ULL) | 1ULL,
                          &p_hi, &gap, &err, nullptr);
    u64 rc_big = run_arena(op, 1e-9, 1024ULL, (30000ULL << 16ULL) | 1ULL,
                           &p_hi, &gap, &err, nullptr);
    /* Exact analytic optimum on {0,1}: X*beta = y exactly, so P* = lam0[0] + lam0[1] = 2e-4. */
    f64 exact_opt = op.lam0[0] + op.lam0[1];
    bool ok = cap_ok && (rc_4k == 0ULL) && (rc_big == 1ULL) &&
              (err == BWEN_OK) && (gap <= 1e-9) && (std::fabs(p_hi - exact_opt) <= 1e-9);
    std::printf("  %-44s cap=%llu rc4k=%llu rc30k=%llu gap=%.2e P=%.8f -> %s\n",
                "Raised leaf_iters (>4096) ill-cond rho=0",
                (unsigned long long)L0_VSOLV_MAX_LEAF_ITERS,
                (unsigned long long)rc_4k, (unsigned long long)rc_big, gap, p_hi,
                ok ? "PASS" : "FAIL");
    all_ok = ok && all_ok;
  }

  /* 2. rho=0 Finite-Box O(1/K) rank-deficient (n < p) + RSC full-rank (n > p) parity. */
  {
    OwnedProb op = make_synth(4, 6, 202601, 0.5, 2ULL);
    op.lam0.assign(6, 0.08);
    op.lam_pos.assign(6, 0.0);
    op.lam_neg.assign(6, 0.0);
    op.rho.assign(6, 0.0);
    op.lo.assign(6, -3.0);
    op.hi.assign(6, 3.0);
    f64 p_hi = 0.0, gap = 0.0;
    u64 err = 0ULL;
    u64 rc = run_arena(op, 1e-5, 65536ULL, (8192ULL << 16ULL) | 1ULL,
                       &p_hi, &gap, &err, nullptr);
    f64 bf = brute_force_l0(op, nullptr);
    bool ok = (rc == 1ULL) && (err == BWEN_OK) && (gap <= 1e-5) &&
              (p_hi <= bf + 2e-5) && (bf <= p_hi + 2e-5);
    std::printf("  %-44s rc=%llu gap=%.2e P=%.6f BF=%.6f -> %s\n",
                "rho=0 Finite-Box O(1/K) rank-def (4x6)",
                (unsigned long long)rc, gap, p_hi, bf, ok ? "PASS" : "FAIL");
    all_ok = ok && all_ok;
  }
  {
    OwnedProb op = make_synth(12, 5, 202602, 0.35, 2ULL);
    op.lam0.assign(5, 0.05);
    op.lam_pos.assign(5, 0.0);
    op.lam_neg.assign(5, 0.0);
    op.rho.assign(5, 0.0);
    op.lo.assign(5, -4.0);
    op.hi.assign(5, 4.0);
    f64 p_hi = 0.0, gap = 0.0;
    u64 err = 0ULL;
    u64 rc = run_arena(op, 1e-7, 65536ULL, (1024ULL << 16ULL) | 1ULL,
                       &p_hi, &gap, &err, nullptr);
    f64 bf = brute_force_l0(op, nullptr);
    bool ok = (rc == 1ULL) && (err == BWEN_OK) && (gap <= 1e-7) &&
              (std::fabs(p_hi - bf) <= 1e-6);
    std::printf("  %-44s rc=%llu gap=%.2e P=%.6f BF=%.6f -> %s\n",
                "rho=0 Pure BSS RSC (12x5) geom O(log)",
                (unsigned long long)rc, gap, p_hi, bf, ok ? "PASS" : "FAIL");
    all_ok = ok && all_ok;
  }

  /* 3. Coercive Unbounded-Box (L2, L1@rho=0, RSC@rho=0) + literal [-inf,+inf]. */
  {
    OwnedProb op = make_synth(10, 4, 202603, 0.25, 2ULL);
    op.lam0.assign(4, 0.04);
    op.lam_pos.assign(4, 0.05);
    op.lam_neg.assign(4, 0.05);
    op.rho.assign(4, 0.0);
    f64 y2 = l0bnb::fast_dot(op.y.data(), op.y.data(), op.n);
    f64 B_l1 = y2 / (2.0 * 0.05) + 1.0;
    op.lo.assign(4, -B_l1);
    op.hi.assign(4, B_l1);
    f64 p_hi = 0.0, gap = 0.0;
    u64 err = 0ULL;
    u64 rc = run_arena(op, 1e-6, 65536ULL, (8192ULL << 16ULL) | 1ULL,
                       &p_hi, &gap, &err, nullptr);
    OwnedProb op_unb = op;
    op_unb.lo.assign(4, iv_ninf());
    op_unb.hi.assign(4, iv_pinf());
    f64 bf_unb = brute_force_l0(op_unb, nullptr);
    bool ok = (rc == 1ULL) && (err == BWEN_OK) && (gap <= 1e-6) &&
              (std::fabs(p_hi - bf_unb) <= 1e-5);
    std::printf("  %-44s rc=%llu B=%.2f P=%.6f BF_unb=%.6f -> %s\n",
                "Coercive L1@rho=0 sublevel-box -> [-inf,+inf]",
                (unsigned long long)rc, B_l1, p_hi, bf_unb, ok ? "PASS" : "FAIL");
    all_ok = ok && all_ok;
  }
  {
    OwnedProb op = make_synth(10, 4, 202604, 0.2, 2ULL);
    op.lam0.assign(4, 0.05);
    op.lam_pos.assign(4, 0.0);
    op.lam_neg.assign(4, 0.0);
    op.rho.assign(4, 0.1);
    op.lo.assign(4, iv_ninf());
    op.hi.assign(4, iv_pinf());
    f64 p_hi = 0.0, gap = 0.0;
    u64 err = 0ULL;
    u64 rc = run_arena(op, 1e-6, 65536ULL, (1024ULL << 16ULL) | 1ULL,
                       &p_hi, &gap, &err, nullptr);
    f64 bf_unb = brute_force_l0(op, nullptr);
    bool ok = (rc == 1ULL) && (err == BWEN_OK) && (gap <= 1e-6) &&
              (std::fabs(p_hi - bf_unb) <= 1e-5);
    std::printf("  %-44s rc=%llu gap=%.2e P=%.6f BF=%.6f -> %s\n",
                "Literal [-inf,+inf] L2 node_dual fallback",
                (unsigned long long)rc, gap, p_hi, bf_unb, ok ? "PASS" : "FAIL");
    all_ok = ok && all_ok;
  }

  /* 4. Boundary boxes: 0 at boundary [0, hi]/[lo, 0] passes; 0 not in [lo, hi] rejected cleanly. */
  {
    OwnedProb op = make_synth(8, 3, 202605, 0.2, 1ULL);
    op.lam0.assign(3, 0.02);
    op.rho.assign(3, 0.2);
    op.lo = {0.0, -2.0, -2.0};
    op.hi = {2.0, 0.0, 2.0};
    f64 p_hi = 0.0, gap = 0.0;
    u64 err = 0ULL;
    u64 rc_bdy = run_arena(op, 1e-6, 10000ULL, 1ULL, &p_hi, &gap, &err, nullptr);
    f64 bf_bdy = brute_force_l0(op, nullptr);
    OwnedProb bad = op;
    bad.lo[0] = 0.5;
    bad.hi[0] = 2.0;
    u64 err_bad = 0ULL;
    u64 rc_bad = run_arena(bad, 1e-6, 10000ULL, 1ULL, nullptr, nullptr, &err_bad, nullptr);
    bool ok = (rc_bdy == 1ULL) && (err == BWEN_OK) && (std::fabs(p_hi - bf_bdy) <= 1e-5) &&
              (rc_bad == 0ULL) && (err_bad == BWEN_ERR_BAD_PROB);
    std::printf("  %-44s bdy_rc=%llu bad_rc=%llu bad_err=%llu -> %s\n",
                "Box boundary 0 in [lo,hi] & 0 not in [lo,hi]",
                (unsigned long long)rc_bdy, (unsigned long long)rc_bad,
                (unsigned long long)err_bad, ok ? "PASS" : "FAIL");
    all_ok = ok && all_ok;
  }

  return all_ok;
}
#endif

/* ========================================================================= */
/*  Real Dataset Loader & Head-to-Head Benchmark                             */
/* ========================================================================= */

bool load_xy_from_bwn1(const std::string &path, OwnedProb &op) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f.is_open()) { return false; }
  std::streamsize sz = f.tellg();
  if (sz <= 0) { return false; }
  f.seekg(0, std::ios::beg);
  std::vector<u8> raw((size_t)sz);
  if (!f.read((char *)raw.data(), sz)) { return false; }

  BwenProb pr{};
  if (!bwen_parse_prob_bytes(raw.data(), (u64)raw.size(), &pr)) { return false; }
  op.n = pr.n;
  op.p = pr.p;
  op.X.assign(pr.X, pr.X + pr.n * pr.p);
  op.y.assign(pr.y, pr.y + pr.n);
  op.lam0.assign(pr.p, 0.0);
  op.lam_pos.assign(pr.p, 0.0);
  op.lam_neg.assign(pr.p, 0.0);
  op.rho.assign(pr.p, 0.0);
  op.lo.assign(pr.p, iv_ninf());
  op.hi.assign(pr.p, iv_pinf());
  return true;
}

void run_real_benchmarks() {
  std::printf("\n=== Head-to-Head Benchmark: Persistent-Gram+AA+EarlyCut vs "
              "El0ps-Style Res-CD ===\n");
  const std::string base =
      "/usr/local/google/home/andreser/.gemini/jetski/brain/"
      "986b5e19-3115-4852-bcef-9ed4110ae792/scratch/bench_suite/datasets/real/";

  struct RealCase {
    const char *name;
    const char *file;
    f64 lam0_frac; /* fraction of max_j (0.5 * (X_j^T y)^2 / (||X_j||^2 + rho)) */
    f64 rho;
    f64 tol;
  };
  const RealCase cases[] = {
      {"bodyfat",      "bodyfat_r0p10.bwn1",      0.015, 0.05, 1e-6},
      {"diabetes",     "diabetes_r0p10.bwn1",     0.030, 0.05, 1e-6},
      {"housing",      "housing_r0p10.bwn1",      0.025, 0.05, 1e-6},
      {"pyrim",        "pyrim_r0p10.bwn1",        0.045, 0.05, 1e-6},
      {"triazines",    "triazines_r0p10.bwn1",    0.090, 0.10, 1e-6},
      {"leukemia",     "leukemia_r0p10.bwn1",     0.350, 0.20, 1e-6},
      {"colon_cancer", "colon_cancer_r0p10.bwn1", 0.300, 0.20, 1e-6},
      {"duke",         "duke_r0p10.bwn1",         0.500, 0.20, 1e-6},
  };

  std::printf("%-13s %9s %4s %6s %6s %9s %9s %7s %8s %7s\n",
              "Dataset", "(n, p)", "nnz*", "Nodes", "Leaves",
              "Ours(ms)", "El0ps(ms)", "Speedup", "Vfy(ms)", "L0B1");
  std::printf("------------------------------------------------------------------"
              "--------------------------\n");

  for (const auto &rc : cases) {
    OwnedProb op;
    if (!load_xy_from_bwn1(base + rc.file, op)) {
      std::printf("%-13s [SKIP: file not found]\n", rc.name);
      continue;
    }
    op.rho.assign(op.p, rc.rho);
    f64 max_gain = 0.0;
    for (u64 j = 0ULL; j < op.p; ++j) {
      const f64 *xj = op.X.data() + j * op.n;
      f64 c2 = l0bnb::fast_dot(xj, xj, op.n);
      f64 xy = l0bnb::fast_dot(xj, op.y.data(), op.n);
      f64 g = 0.5 * (xy * xy) / (c2 + rc.rho);
      if (g > max_gain) { max_gain = g; }
    }
    op.lam0.assign(op.p, rc.lam0_frac * max_gain);

    BwenProb pr = op.view();
    std::vector<u8> pbuf = op.pack_bwn1();

    l0bnb::L0BnbConfig cfg;
    cfg.tol = rc.tol;
    cfg.max_nodes = 100000ULL;
    cfg.emit_l0b1 = true;

    auto t0 = std::chrono::steady_clock::now();
    l0bnb::L0BnbSolver solver;
    l0bnb::L0BnbResult ours = solver.solve(pr, op.lam0.data(), cfg);
    auto t1 = std::chrono::steady_clock::now();
    f64 ours_ms = std::chrono::duration<f64, std::milli>(t1 - t0).count();

    auto t2 = std::chrono::steady_clock::now();
    l0bnb::L0BnbResult base_res = run_el0ps_baseline(pr, op.lam0.data(), rc.tol);
    auto t3 = std::chrono::steady_clock::now();
    f64 base_ms = std::chrono::duration<f64, std::milli>(t3 - t2).count();

    l0bnb::L0B1VerifyOut vout;
    auto tv0 = std::chrono::steady_clock::now();
    bool vok = ours.certified && verify_both_checkers(pbuf, ours.l0b1_bytes, &vout);
    auto tv1 = std::chrono::steady_clock::now();
    f64 vfy_ms = std::chrono::duration<f64, std::milli>(tv1 - tv0).count();

    u64 nnz = 0ULL;
    for (f64 v : ours.beta_best) {
      if (v != 0.0) { nnz += 1ULL; }
    }
    f64 speedup = (ours_ms > 1e-6) ? (base_ms / ours_ms) : 1.0;

    char dim_buf[32];
    std::snprintf(dim_buf, sizeof(dim_buf), "%llux%llu",
                  (unsigned long long)op.n, (unsigned long long)op.p);
    std::printf("%-13s %9s %4llu %6llu %6llu %9.3f %9.3f %6.2fx %8.3f %7s\n",
                rc.name, dim_buf, (unsigned long long)nnz,
                (unsigned long long)ours.nodes_explored,
                (unsigned long long)ours.leaves_pruned,
                ours_ms, base_ms, speedup, vfy_ms,
                vok ? "PASS" : "FAIL");
    if (ours.certified && base_res.certified) {
      f64 pdiff = std::fabs(ours.P_hi - base_res.P_hi);
      if (pdiff > 10.0 * rc.tol) {
        std::printf("  [WARN] P_hi diff vs baseline: %.3e\n", pdiff);
      }
    }
  }
}

} /* namespace */

static bool test_rf1_l0_zero_col_prox() {
  OwnedProb op;
  op.n = 3ULL;
  op.p = 3ULL;
  op.X = {1.0, 0.0, 0.0,  0.0, 0.0, 0.0,  0.0, 1.0, 0.0};
  op.y = {2.0, 1.0, 0.0};
  op.lam_pos.assign(op.p, 0.0);
  op.lam_neg.assign(op.p, 0.0);
  op.rho.assign(op.p, 0.0);
  op.lo.assign(op.p, iv_ninf());
  op.hi.assign(op.p, iv_pinf());
  op.lam0.assign(op.p, 0.01);

  l0bnb::L0BnbConfig cfg;
  cfg.tol = 1e-10;
  cfg.max_nodes = 10000ULL;
  l0bnb::L0BnbSolver solver;
  l0bnb::L0BnbResult res = solver.solve(op.view(), op.lam0.data(), cfg);
  if (!res.certified || !iv_is_finite(res.P_hi) || !iv_is_finite(res.D_lo)) {
    std::printf("FAIL test_rf1_l0_zero_col_prox: cert=%d P=%.12g D=%.12g\n",
                (int)res.certified, res.P_hi, res.D_lo);
    return false;
  }
  for (f64 v : res.beta_best) {
    if (!iv_is_finite(v)) {
      std::printf("FAIL test_rf1_l0_zero_col_prox: non-finite beta\n");
      return false;
    }
  }
  std::printf("PASS test_rf1_l0_zero_col_prox\n");
  return true;
}

int main(int argc, char **argv) {
  bool tests_only = (argc > 1 && std::strcmp(argv[1], "--tests-only") == 0);
  if (!test_brute_force_parity()) {
    std::printf("\nFAILED: brute-force parity!\n");
    return 1;
  }
  if (!test_hostile_trees()) {
    std::printf("\nFAILED: hostile tree tests!\n");
    return 1;
  }
#ifdef HAVE_BWEN_L0_VERIFIED_SOLVER
  if (!test_r101_p1_3_root_primal_overflow()) {
    std::printf("\nFAILED: R101 P1-3 root primal overflow tests!\n");
    return 1;
  }
  if (!test_cr2_relaxed_completeness()) {
    std::printf("\nFAILED: CR-2 relaxed completeness tests!\n");
    return 1;
  }
#endif
  if (!test_rf1_l0_zero_col_prox()) {
    std::printf("\nFAILED: RF1 zero-column prox regression!\n");
    return 1;
  }
  if (!tests_only) {
    run_real_benchmarks();
  }
  std::printf("\nALL L0-BNB TESTS PASSED.\n");
  return 0;
}
