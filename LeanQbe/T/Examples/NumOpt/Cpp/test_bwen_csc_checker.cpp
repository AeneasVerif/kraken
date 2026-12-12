/*
 * test_bwen_csc_checker.cpp - ASan + UBSan + -Werror unit tests, forged &
 * malformed BWN2 certificate rejection tests, and Stage-2 dense vs sparse CSC
 * certification latency benchmark (rcv1_1kx5k, L10_sparse5pct, synthetic).
 *
 * Compile & run:
 *   g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror \
 *       -fsanitize=address,undefined -I../../../Frontend/C0 \
 *       test_bwen_csc_checker.cpp -o /tmp/test_bwen_csc_checker && \
 *       /tmp/test_bwen_csc_checker
 */

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "bwen_solver.h"
#include "bwen_csc.h"
#include "bwen_csc_checker.h"

namespace {

static int g_pass = 0;
static int g_fail = 0;

#define EXPECT(cond, msg)                                                      \
  do {                                                                         \
    if (!(cond)) {                                                             \
      std::fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));   \
      g_fail++;                                                                \
      return;                                                                  \
    }                                                                          \
  } while (0)

#define RUN_TEST(fn)                                                           \
  do {                                                                         \
    int before = g_fail;                                                       \
    fn();                                                                      \
    if (g_fail == before) {                                                    \
      g_pass++;                                                                \
      std::printf("[PASS] %s\n", #fn);                                         \
    } else {                                                                   \
      std::printf("[FAIL] %s\n", #fn);                                         \
    }                                                                          \
  } while (0)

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
    return std::sqrt(-2.0 * std::log(u1)) * std::cos(6.28318530717958647692 * u2);
  }
};

std::vector<u8> pack_bwn1(u64 n, u64 p, u64 ng,
                          const std::vector<f64> &X,
                          const std::vector<f64> &y,
                          const std::vector<f64> &lam_pos,
                          const std::vector<f64> &lam_neg,
                          const std::vector<f64> &rho,
                          const std::vector<f64> &lo,
                          const std::vector<f64> &hi,
                          const std::vector<u32> &gptr,
                          const std::vector<u32> &gkind,
                          const std::vector<f64> &gw) {
  u64 total = bwen_prob_bytes_size(n, p, ng);
  std::vector<u8> buf(total, 0);
  bwen_wr_u64(buf.data(), 0ULL, BWEN_WIRE_MAGIC);
  bwen_wr_u64(buf.data(), 8ULL, BWEN_WIRE_VERSION);
  bwen_wr_u64(buf.data(), 16ULL, n);
  bwen_wr_u64(buf.data(), 24ULL, p);
  bwen_wr_u64(buf.data(), 32ULL, ng);
  bwen_wr_u64(buf.data(), 40ULL, 0ULL);
  bwen_wr_u64(buf.data(), 48ULL, 0ULL);
  bwen_wr_u64(buf.data(), 56ULL, total);
  u64 off = BWEN_WIRE_HDR_BYTES;
  std::memcpy(buf.data() + off, X.data(), n * p * 8ULL);
  off += n * p * 8ULL;
  std::memcpy(buf.data() + off, y.data(), n * 8ULL);
  off += n * 8ULL;
  std::memcpy(buf.data() + off, lam_pos.data(), p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, lam_neg.data(), p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, rho.data(), p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, lo.data(), p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, hi.data(), p * 8ULL);
  off += p * 8ULL;
  if (ng > 0ULL) {
    std::memcpy(buf.data() + off, gptr.data(), (ng + 1ULL) * 4ULL);
    off += bwen_align8((ng + 1ULL) * 4ULL);
    std::memcpy(buf.data() + off, gkind.data(), ng * 4ULL);
    off += bwen_align8(ng * 4ULL);
    std::memcpy(buf.data() + off, gw.data(), ng * 8ULL);
  }
  return buf;
}

std::vector<u8> bwn1_to_bwn2(const std::vector<u8> &bwn1) {
  BwenProb prob{};
  if (!bwen_parse_prob_bytes(bwn1.data(), bwn1.size(), &prob)) { return {}; }
  u64 n = prob.n, p = prob.p, ng = prob.n_groups;
  std::vector<u64> col_ptr(p + 1ULL, 0ULL);
  std::vector<u32> row_idx;
  std::vector<f64> vals;
  for (u64 j = 0ULL; j < p; ++j) {
    col_ptr[j] = vals.size();
    const f64 *xj = prob.X + j * n;
    for (u64 i = 0ULL; i < n; ++i) {
      if (xj[i] != 0.0) {
        row_idx.push_back((u32)i);
        vals.push_back(xj[i]);
      }
    }
  }
  col_ptr[p] = vals.size();
  u64 nnz = vals.size();

  u64 total = bwen_csc_prob_bytes_size(n, p, ng, nnz);
  std::vector<u8> buf(total, 0);
  bwen_csc_wr_u64(buf.data(), 0ULL, BWEN_CSC_WIRE_MAGIC);
  bwen_csc_wr_u64(buf.data(), 8ULL, BWEN_CSC_WIRE_VERSION);
  bwen_csc_wr_u64(buf.data(), 16ULL, n);
  bwen_csc_wr_u64(buf.data(), 24ULL, p);
  bwen_csc_wr_u64(buf.data(), 32ULL, ng);
  bwen_csc_wr_u64(buf.data(), 40ULL, nnz);
  bwen_csc_wr_u64(buf.data(), 48ULL, 0ULL);
  bwen_csc_wr_u64(buf.data(), 56ULL, total);

  u64 off = BWEN_CSC_WIRE_HDR_BYTES;
  std::memcpy(buf.data() + off, col_ptr.data(), (p + 1ULL) * 8ULL);
  off += (p + 1ULL) * 8ULL;
  if (nnz > 0ULL) { std::memcpy(buf.data() + off, row_idx.data(), nnz * 4ULL); }
  off += bwen_csc_align8(nnz * 4ULL);
  if (nnz > 0ULL) { std::memcpy(buf.data() + off, vals.data(), nnz * 8ULL); }
  off += nnz * 8ULL;
  std::memcpy(buf.data() + off, prob.y, n * 8ULL);
  off += n * 8ULL;
  std::memcpy(buf.data() + off, prob.lam_pos, p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, prob.lam_neg, p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, prob.rho, p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, prob.lo, p * 8ULL);
  off += p * 8ULL;
  std::memcpy(buf.data() + off, prob.hi, p * 8ULL);
  off += p * 8ULL;
  if (ng > 0ULL) {
    std::memcpy(buf.data() + off, prob.group_ptr, (ng + 1ULL) * 4ULL);
    off += bwen_csc_align8((ng + 1ULL) * 4ULL);
    std::memcpy(buf.data() + off, prob.group_kind, ng * 4ULL);
    off += bwen_csc_align8(ng * 4ULL);
    std::memcpy(buf.data() + off, prob.group_w, ng * 8ULL);
  }
  return buf;
}

std::vector<u8> pack_cert(f64 tol, const std::vector<f64> &beta,
                          const std::vector<f64> *theta) {
  bool has_theta = (theta != nullptr);
  u64 len = 16ULL + beta.size() * 8ULL + (has_theta ? theta->size() * 8ULL : 0ULL);
  std::vector<u8> buf(len, 0);
  bwen_csc_wr_f64(buf.data(), 0ULL, tol);
  bwen_csc_wr_u64(buf.data(), 8ULL, has_theta ? 1ULL : 0ULL);
  std::memcpy(buf.data() + 16ULL, beta.data(), beta.size() * 8ULL);
  if (has_theta) {
    std::memcpy(buf.data() + 16ULL + beta.size() * 8ULL, theta->data(),
                theta->size() * 8ULL);
  }
  return buf;
}

std::vector<u8> make_sparse_bwn1(u64 n, u64 p, f64 density, f64 lam_ratio,
                                 f64 rho_val, bool box_bounds, u64 ng,
                                 u32 gkind_val, f64 gw_val, u64 seed) {
  Rng rng(seed);
  std::vector<f64> X(n * p, 0.0);
  for (u64 j = 0ULL; j < p; ++j) {
    for (u64 i = 0ULL; i < n; ++i) {
      if (rng.uniform01() < density) { X[j * n + i] = rng.normal(); }
    }
  }
  std::vector<f64> beta_true(p, 0.0);
  u64 k_true = (p < 20ULL) ? (p / 3ULL + 1ULL) : 15ULL;
  for (u64 t = 0ULL; t < k_true; ++t) {
    u64 idx = rng.next_u64() % p;
    beta_true[idx] = rng.normal() * 1.5;
  }
  std::vector<f64> y(n, 0.0);
  for (u64 j = 0ULL; j < p; ++j) {
    if (beta_true[j] != 0.0) {
      for (u64 i = 0ULL; i < n; ++i) { y[i] += X[j * n + i] * beta_true[j]; }
    }
  }
  for (u64 i = 0ULL; i < n; ++i) { y[i] += 0.1 * rng.normal(); }
  f64 lam_max = 0.0;
  for (u64 j = 0ULL; j < p; ++j) {
    f64 d = 0.0;
    for (u64 i = 0ULL; i < n; ++i) { d += X[j * n + i] * y[i]; }
    if (std::fabs(d) > lam_max) { lam_max = std::fabs(d); }
  }
  if (lam_max < 1e-6) { lam_max = 1.0; }
  f64 lam = lam_ratio * lam_max;
  std::vector<f64> lam_pos(p, lam);
  std::vector<f64> lam_neg(p, box_bounds ? (0.8 * lam) : lam);
  std::vector<f64> rho(p, rho_val);
  std::vector<f64> lo(p, box_bounds ? -0.5 : iv_ninf());
  std::vector<f64> hi(p, box_bounds ? 0.75 : iv_pinf());
  std::vector<u32> gptr, gkind;
  std::vector<f64> gw;
  if (ng > 0ULL) {
    gptr.resize(ng + 1ULL);
    gkind.assign(ng, gkind_val);
    gw.assign(ng, gw_val * lam_max);
    for (u64 g = 0ULL; g <= ng; ++g) { gptr[g] = (u32)((g * p) / ng); }
  }
  return pack_bwn1(n, p, ng, X, y, lam_pos, lam_neg, rho, lo, hi, gptr, gkind, gw);
}

void test_synthetic_tier1_and_tier2_certification() {
  struct Case {
    const char *name;
    u64 n, p, ng;
    f64 density, lam_ratio, rho;
    bool box;
    u32 gkind;
    f64 gw;
    u64 seed;
  };
  Case cases[] = {
    {"lasso_sparse",    80, 160,  0, 0.08, 0.15, 0.0,  false, 0, 0.0,  111},
    {"enet_box_asym",   60, 120,  0, 0.12, 0.10, 0.25, true,  0, 0.0,  222},
    {"all_zero_X",      20,  30,  0, 0.00, 0.20, 0.0,  false, 0, 0.0,  333},
    {"tiny_1x1",         1,   1,  0, 1.00, 0.10, 0.1,  false, 0, 0.0,  444},
    {"elitist_pure",    50, 100, 10, 0.15, 0.05, 0.0,  false, BWEN_CSC_KIND_ELITIST,   0.05, 555},
    {"elitist_hybrid",  50, 100, 10, 0.15, 0.05, 0.2,  true,  BWEN_CSC_KIND_ELITIST,   0.05, 556},
    {"sgl_pure",        50, 100, 10, 0.15, 0.05, 0.0,  false, BWEN_CSC_KIND_GROUP_SGL, 0.15, 666},
    {"sgl_hybrid",      50, 100, 10, 0.15, 0.05, 0.2,  true,  BWEN_CSC_KIND_GROUP_SGL, 0.15, 667},
  };
  f64 tol = 1e-10;
  std::vector<u8> aux(24ULL, 0);
  bwen_wr_f64(aux.data(), 0ULL, tol);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL);

  for (const auto &c : cases) {
    auto bwn1 = make_sparse_bwn1(c.n, c.p, c.density, c.lam_ratio, c.rho,
                                 c.box, c.ng, c.gkind, c.gw, c.seed);
    auto bwn2 = bwn1_to_bwn2(bwn1);
    EXPECT(!bwn2.empty(), "bwn1_to_bwn2 ok");

    std::vector<u8> sw(bwen_solver_work_bytes(c.n, c.p, c.ng, 5u), 0);
    u64 oks = bwen_solve_and_check_bytes(bwn1.data(), bwn1.size(),
                                         aux.data(), aux.size(), sw.data(), sw.size());
    EXPECT(oks == 1ULL, "dense solver converged");

    std::vector<f64> beta(c.p), theta(c.n);
    std::memcpy(beta.data(), sw.data() + 64ULL, c.p * 8ULL);
    std::memcpy(theta.data(), sw.data() + 64ULL + c.p * 8ULL, c.n * 8ULL);

    auto cert_exp = pack_cert(tol, beta, &theta);
    auto cert_auto = pack_cert(tol, beta, nullptr);
    std::vector<u8> cw(bwen_csc_check_work_bytes(c.n), 0);

    u64 ok1 = bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                   cert_exp.data(), cert_exp.size(), cw.data(), cw.size());
    f64 g1 = bwen_csc_rd_f64(cw.data(), 24ULL);
    f64 P1 = bwen_csc_rd_f64(cw.data(), 16ULL);
    f64 D1 = bwen_csc_rd_f64(cw.data(), 8ULL);
    EXPECT(ok1 == 1ULL && g1 <= tol && D1 <= P1, "bwen_csc_check_bytes flags=1 certifies");

    u64 ok0 = bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                   cert_auto.data(), cert_auto.size(), cw.data(), cw.size());
    f64 g0 = bwen_csc_rd_f64(cw.data(), 24ULL);
    EXPECT(ok0 == 1ULL && g0 <= tol, "bwen_csc_check_bytes flags=0 certifies");

    /* Exact y == 0 with tol == 0.0 */
    if (c.seed == 111ULL) {
      std::vector<f64> z_y(c.n, 0.0), z_b(c.p, 0.0), z_t(c.n, 0.0);
      std::vector<f64> z_X(c.n * c.p, 0.0), ones(c.p, 0.1), zeros(c.p, 0.0);
      std::vector<f64> ni(c.p, iv_ninf()), pi(c.p, iv_pinf());
      auto zb1 = pack_bwn1(c.n, c.p, 0, z_X, z_y, ones, ones, zeros, ni, pi, {}, {}, {});
      auto zb2 = bwn1_to_bwn2(zb1);
      auto zcert = pack_cert(0.0, z_b, &z_t);
      u64 okz = bwen_csc_check_bytes(zb2.data(), zb2.size(),
                                     zcert.data(), zcert.size(), cw.data(), cw.size());
      EXPECT(okz == 1ULL && bwen_csc_rd_f64(cw.data(), 24ULL) == 0.0,
             "exact y == 0 certifies 0.0 gap");
    }
    std::printf("  [cert] %-16s flags1_gap=%.2e flags0_gap=%.2e\n", c.name, g1, g0);
  }
}

void test_hostile_and_forged_certificates() {
  auto bwn1 = make_sparse_bwn1(40, 80, 0.15, 0.12, 0.0, true, 0, 0, 0.0, 777);
  auto bwn2 = bwn1_to_bwn2(bwn1);
  f64 tol = 1e-10;
  std::vector<u8> aux(24ULL, 0);
  bwen_wr_f64(aux.data(), 0ULL, tol);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL);
  std::vector<u8> sw(bwen_solver_work_bytes(40, 80, 0, 5u), 0);
  EXPECT(bwen_solve_and_check_bytes(bwn1.data(), bwn1.size(),
                                    aux.data(), aux.size(), sw.data(), sw.size()) == 1ULL,
         "base solve ok");
  std::vector<f64> beta(80), theta(40);
  std::memcpy(beta.data(), sw.data() + 64ULL, 80 * 8ULL);
  std::memcpy(theta.data(), sw.data() + 64ULL + 80 * 8ULL, 40 * 8ULL);
  std::vector<u8> cw(bwen_csc_check_work_bytes(40), 0);

  /* Valid baseline passes */
  auto c_ok = pack_cert(tol, beta, &theta);
  EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                              c_ok.data(), c_ok.size(), cw.data(), cw.size()) == 1ULL,
         "valid cert passes");

  /* 1. Forged suboptimal beta (perturbed) */
  {
    auto b_bad = beta;
    b_bad[0] += 0.25;
    if (b_bad[0] > 0.75) { b_bad[0] = -0.25; }
    auto c_bad = pack_cert(tol, b_bad, &theta);
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_bad.data(), c_bad.size(), cw.data(), cw.size()) == 0ULL,
           "reject suboptimal beta");
    EXPECT(bwen_csc_rd_u64(cw.data(), 32ULL) == BWEN_CSC_ERR_GAP_ABOVE_TOL, "err GAP_ABOVE_TOL");
  }
  /* 2. Box-infeasible beta (beta[0] > hi[0] = 0.75) */
  {
    auto b_bad = beta;
    b_bad[0] = 0.76;
    auto c_bad = pack_cert(tol, b_bad, &theta);
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_bad.data(), c_bad.size(), cw.data(), cw.size()) == 0ULL,
           "reject box-infeasible beta");
    EXPECT(bwen_csc_rd_u64(cw.data(), 32ULL) == BWEN_CSC_ERR_PRIMAL_INFEAS, "err PRIMAL_INFEAS");
  }
  /* 3. NaN beta */
  {
    auto b_bad = beta;
    b_bad[3] = iv_qnan();
    auto c_bad = pack_cert(tol, b_bad, &theta);
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_bad.data(), c_bad.size(), cw.data(), cw.size()) == 0ULL,
           "reject NaN beta");
  }
  /* 4. NaN / Inf theta */
  {
    auto t_bad = theta;
    t_bad[2] = iv_pinf();
    auto c_bad = pack_cert(tol, beta, &t_bad);
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_bad.data(), c_bad.size(), cw.data(), cw.size()) == 0ULL,
           "reject Inf theta");
    EXPECT(bwen_csc_rd_u64(cw.data(), 32ULL) == BWEN_CSC_ERR_DUAL_NONFIN, "err DUAL_NONFIN");
  }
  /* 5. Negative tol / NaN tol */
  {
    auto c_neg = pack_cert(-1e-12, beta, &theta);
    auto c_nan = pack_cert(iv_qnan(), beta, &theta);
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_neg.data(), c_neg.size(), cw.data(), cw.size()) == 0ULL,
           "reject negative tol");
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_nan.data(), c_nan.size(), cw.data(), cw.size()) == 0ULL,
           "reject NaN tol");
  }
  /* 6. Corrupted BWN2 magic, version, unsorted row_idx, OOB row_idx, bad col_ptr, NaN val */
  {
    auto bad_m = bwn2;
    bwen_csc_wr_u64(bad_m.data(), 0ULL, BWEN_WIRE_MAGIC);
    EXPECT(bwen_csc_check_bytes(bad_m.data(), bad_m.size(),
                                c_ok.data(), c_ok.size(), cw.data(), cw.size()) == 0ULL,
           "reject BWN1 magic");

    auto bad_cp = bwn2;
    bwen_csc_wr_u64(bad_cp.data(), 64ULL, 1ULL); /* col_ptr[0] != 0 */
    EXPECT(bwen_csc_check_bytes(bad_cp.data(), bad_cp.size(),
                                c_ok.data(), c_ok.size(), cw.data(), cw.size()) == 0ULL,
           "reject col_ptr[0] != 0");

    u64 off_row = 64ULL + 81ULL * 8ULL;
    auto bad_row = bwn2;
    u32 oob = 40u;
    std::memcpy(bad_row.data() + off_row, &oob, 4ULL);
    EXPECT(bwen_csc_check_bytes(bad_row.data(), bad_row.size(),
                                c_ok.data(), c_ok.size(), cw.data(), cw.size()) == 0ULL,
           "reject oob row_idx");

    auto bad_dup = bwn2;
    BwenCscProb pr{};
    EXPECT(bwen_csc_parse_prob_bytes(bwn2.data(), bwn2.size(), &pr), "parse ok");
    for (u64 j = 0; j < pr.p; ++j) {
      if (pr.col_ptr[j + 1] - pr.col_ptr[j] >= 2ULL) {
        u32 r0 = pr.row_idx[pr.col_ptr[j]];
        std::memcpy(bad_dup.data() + off_row + (pr.col_ptr[j] + 1ULL) * 4ULL, &r0, 4ULL);
        break;
      }
    }
    EXPECT(bwen_csc_check_bytes(bad_dup.data(), bad_dup.size(),
                                c_ok.data(), c_ok.size(), cw.data(), cw.size()) == 0ULL,
           "reject duplicate row_idx");
  }
  /* 7. Truncated work / cert buffer */
  {
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_ok.data(), c_ok.size() - 8ULL, cw.data(), cw.size()) == 0ULL,
           "reject truncated cert");
    EXPECT(bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                c_ok.data(), c_ok.size(), cw.data(), 64ULL) == 0ULL,
           "reject small work buffer");
  }
}

bool read_file_bytes(const std::string &path, std::vector<u8> &out) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f.is_open()) { return false; }
  std::streamsize sz = f.tellg();
  if (sz <= 0) { return false; }
  out.resize((size_t)sz);
  f.seekg(0, std::ios::beg);
  return (bool)f.read(reinterpret_cast<char *>(out.data()), sz);
}

void bench_stage2_dataset(const char *label, const std::vector<u8> &bwn1) {
  auto bwn2 = bwn1_to_bwn2(bwn1);
  EXPECT(!bwn2.empty(), "bwn2 conversion ok");
  BwenCscProb pr{};
  EXPECT(bwen_csc_parse_prob_bytes(bwn2.data(), bwn2.size(), &pr), "bwn2 parse ok");

  f64 tol = 1e-10;
  std::vector<u8> aux(24ULL, 0);
  bwen_wr_f64(aux.data(), 0ULL, tol);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL);

  std::vector<u8> sw_d(bwen_solver_work_bytes(pr.n, pr.p, pr.n_groups, 5u), 0);
  EXPECT(bwen_solve_and_check_bytes(bwn1.data(), bwn1.size(),
                                    aux.data(), aux.size(), sw_d.data(), sw_d.size()) == 1ULL,
         "dense Stage-1 solve ok");
  std::vector<f64> beta_d(pr.p), theta_d(pr.n);
  std::memcpy(beta_d.data(), sw_d.data() + 64ULL, pr.p * 8ULL);
  std::memcpy(theta_d.data(), sw_d.data() + 64ULL + pr.p * 8ULL, pr.n * 8ULL);
  auto cert_d = pack_cert(tol, beta_d, &theta_d);

  std::vector<u8> sw_s(bwen2_solver_work_bytes(pr.n, pr.p, pr.n_groups), 0);
  EXPECT(bwen2_solve_and_check_bytes(bwn2.data(), bwn2.size(),
                                     aux.data(), aux.size(), sw_s.data(), sw_s.size()) == 1ULL,
         "sparse Stage-1 solve ok");
  std::vector<f64> beta_s(pr.p), theta_s(pr.n);
  std::memcpy(beta_s.data(), sw_s.data() + 64ULL, pr.p * 8ULL);
  std::memcpy(theta_s.data(), sw_s.data() + 64ULL + pr.p * 8ULL, pr.n * 8ULL);
  auto cert_s = pack_cert(tol, beta_s, &theta_s);

  std::vector<u8> cw_dense(bwen_check_work_bytes(pr.n), 0);
  std::vector<u8> cw_csc(bwen_csc_check_work_bytes(pr.n), 0);

  /* Cross-check: sparse checker also certifies dense solver's certificate */
  u64 ok_cross = bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                      cert_d.data(), cert_d.size(), cw_csc.data(), cw_csc.size());
  EXPECT(ok_cross == 1ULL, "sparse BWN2 checker certifies dense Stage-1 certificate");

  const int reps = 11;
  std::vector<f64> td1, ts1;
  u64 ok_d = 0, ok_s1 = 0;
  for (int r = 0; r < reps; ++r) {
    auto t0 = std::chrono::steady_clock::now();
    ok_d = bwen_check_bytes(bwn1.data(), bwn1.size(),
                            cert_d.data(), cert_d.size(), cw_dense.data(), cw_dense.size());
    auto t1 = std::chrono::steady_clock::now();
    ok_s1 = bwen_csc_check_bytes(bwn2.data(), bwn2.size(),
                                 cert_s.data(), cert_s.size(), cw_csc.data(), cw_csc.size());
    auto t2 = std::chrono::steady_clock::now();
    td1.push_back(std::chrono::duration<f64, std::milli>(t1 - t0).count());
    ts1.push_back(std::chrono::duration<f64, std::milli>(t2 - t1).count());
  }
  auto med = [](std::vector<f64> &v) {
    std::sort(v.begin(), v.end());
    return v[v.size() / 2];
  };
  f64 md = med(td1), ms1 = med(ts1);
  f64 gd = bwen_rd_f64(cw_dense.data(), 24ULL);
  f64 gs = bwen_csc_rd_f64(cw_csc.data(), 24ULL);
  f64 density = 100.0 * (f64)pr.nnz / (f64)(pr.n * pr.p);
  std::printf("  [stage2] %-20s (%4llux%-4llu, %.2f%% nnz): "
              "dense_chk=%.3f ms, csc_chk=%.3f ms (%.1fx speedup!) | "
              "gap_d=%.2e gap_s=%.2e\n",
              label, (unsigned long long)pr.n, (unsigned long long)pr.p, density,
              md, ms1, md / (ms1 > 1e-6 ? ms1 : 1e-6), gd, gs);
  EXPECT(ok_d == 1ULL && ok_s1 == 1ULL,
         "both dense and sparse Stage-2 checkers certify");
}

void test_live_stage2_sparse_vs_dense() {
  const std::string base_dir =
      "/usr/local/google/home/andreser/.gemini/jetski/brain/"
      "986b5e19-3115-4852-bcef-9ed4110ae792/scratch/bench_suite/datasets";
  struct BenchFile {
    const char *label;
    std::string path;
  };
  BenchFile files[] = {
    {"rcv1_1kx5k r=0.10", base_dir + "/real/rcv1_1kx5k_r0p10.bwn1"},
    {"rcv1_1kx5k r=0.05", base_dir + "/real/rcv1_1kx5k_r0p05.bwn1"},
    {"L10_sparse5pct",    base_dir + "/L10_sparse5pct_500x5000.bwn1"},
  };
  bool ran_any = false;
  for (const auto &bf : files) {
    std::vector<u8> bwn1;
    if (read_file_bytes(bf.path, bwn1)) {
      ran_any = true;
      bench_stage2_dataset(bf.label, bwn1);
    }
  }
  if (!ran_any) {
    auto synth = make_sparse_bwn1(1000ULL, 5000ULL, 0.014, 0.10, 0.0,
                                  false, 0ULL, 0u, 0.0, 999ULL);
    bench_stage2_dataset("synth_1kx5k_1.4pct", synth);
  }
}

}  // namespace

int main() {
  RUN_TEST(test_synthetic_tier1_and_tier2_certification);
  RUN_TEST(test_hostile_and_forged_certificates);
  RUN_TEST(test_live_stage2_sparse_vs_dense);
  std::printf("\nSummary: %d passed, %d failed\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
