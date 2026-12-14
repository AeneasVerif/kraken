/*
 * test_bwen_csc.cpp - ASan + UBSan + -Werror unit tests, hostile malformed
 * BWN2 rejection tests, dense BWN1 vs sparse BWN2 parity tests, and live
 * sparse benchmark (rcv1_1kx5k + L10_sparse5pct + synthetic fallback).
 *
 * Compile & run:
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *       -I../../../Frontend/C0 test_bwen_csc.cpp -o /tmp/test_bwen_csc && /tmp/test_bwen_csc
 */

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <limits>
#include <string>
#include <vector>

#include "bwen_solver.h"
#include "bwen_csc.h"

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

/* Pack dense BWN1 buffer from raw arrays */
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

/* Convert any valid BWN1 dense buffer into an equivalent BWN2 sparse CSC buffer */
std::vector<u8> bwn1_to_bwn2(const std::vector<u8> &bwn1) {
  BwenProb prob;
  if (!bwen_parse_prob_bytes(bwn1.data(), bwn1.size(), &prob)) {
    return {};
  }
  u64 n = prob.n;
  u64 p = prob.p;
  u64 ng = prob.n_groups;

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

  u64 total = bwen2_prob_bytes_size(n, p, ng, nnz);
  std::vector<u8> buf(total, 0);
  bwen_wr_u64(buf.data(), 0ULL, BWEN2_WIRE_MAGIC);
  bwen_wr_u64(buf.data(), 8ULL, BWEN2_WIRE_VERSION);
  bwen_wr_u64(buf.data(), 16ULL, n);
  bwen_wr_u64(buf.data(), 24ULL, p);
  bwen_wr_u64(buf.data(), 32ULL, ng);
  bwen_wr_u64(buf.data(), 40ULL, nnz);
  bwen_wr_u64(buf.data(), 48ULL, 0ULL);
  bwen_wr_u64(buf.data(), 56ULL, total);

  u64 off = BWEN2_WIRE_HDR_BYTES;
  std::memcpy(buf.data() + off, col_ptr.data(), (p + 1ULL) * 8ULL);
  off += (p + 1ULL) * 8ULL;
  if (nnz > 0ULL) {
    std::memcpy(buf.data() + off, row_idx.data(), nnz * 4ULL);
  }
  off += bwen_align8(nnz * 4ULL);
  if (nnz > 0ULL) {
    std::memcpy(buf.data() + off, vals.data(), nnz * 8ULL);
  }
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
    off += bwen_align8((ng + 1ULL) * 4ULL);
    std::memcpy(buf.data() + off, prob.group_kind, ng * 4ULL);
    off += bwen_align8(ng * 4ULL);
    std::memcpy(buf.data() + off, prob.group_w, ng * 8ULL);
  }
  return buf;
}

std::vector<u8> pack_cert(f64 tol, const std::vector<f64> &beta,
                          const std::vector<f64> *theta) {
  bool has_theta = (theta != nullptr);
  u64 len = 16ULL + beta.size() * 8ULL + (has_theta ? theta->size() * 8ULL : 0ULL);
  std::vector<u8> buf(len, 0);
  bwen_wr_f64(buf.data(), 0ULL, tol);
  bwen_wr_u64(buf.data(), 8ULL, has_theta ? 1ULL : 0ULL);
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
      if (rng.uniform01() < density) {
        X[j * n + i] = rng.normal();
      }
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
      for (u64 i = 0ULL; i < n; ++i) {
        y[i] += X[j * n + i] * beta_true[j];
      }
    }
  }
  for (u64 i = 0ULL; i < n; ++i) {
    y[i] += 0.1 * rng.normal();
  }
  f64 lam_max = 0.0;
  for (u64 j = 0ULL; j < p; ++j) {
    f64 d = 0.0;
    for (u64 i = 0ULL; i < n; ++i) {
      d += X[j * n + i] * y[i];
    }
    if (std::fabs(d) > lam_max) { lam_max = std::fabs(d); }
  }
  if (lam_max < 1e-6) { lam_max = 1.0; }
  f64 lam = lam_ratio * lam_max;
  std::vector<f64> lam_pos(p, lam);
  std::vector<f64> lam_neg(p, box_bounds ? (0.8 * lam) : lam);
  std::vector<f64> rho(p, rho_val);
  std::vector<f64> lo(p, box_bounds ? -0.5 : iv_ninf());
  std::vector<f64> hi(p, box_bounds ? 0.75 : iv_pinf());

  std::vector<u32> gptr;
  std::vector<u32> gkind;
  std::vector<f64> gw;
  if (ng > 0ULL) {
    gptr.resize(ng + 1ULL);
    gkind.assign(ng, gkind_val);
    gw.assign(ng, gw_val * lam_max);
    for (u64 g = 0ULL; g <= ng; ++g) {
      gptr[g] = (u32)((g * p) / ng);
    }
  }
  return pack_bwn1(n, p, ng, X, y, lam_pos, lam_neg, rho, lo, hi, gptr, gkind, gw);
}

/* ========================================================================= */
/* Unit Tests                                                                */
/* ========================================================================= */

void test_iv_dot_csc_rigor() {
  /* Empty column */
  BwenCertOut out;
  f64 v_dummy[4] = {1.0, 2.0, 3.0, 4.0};
  EXPECT(iv_dot_csc_f64(nullptr, nullptr, 0ULL, v_dummy, 10.0, &out), "nnz=0 ok");
  EXPECT(out.tmp_lo == 0.0 && out.tmp_hi == 0.0, "nnz=0 exact zero");

  /* Zero v_norm_hi */
  u32 rows[3] = {0u, 2u, 3u};
  f64 vals[3] = {1.5, -2.25, 3.75};
  EXPECT(iv_dot_csc_f64(rows, vals, 3ULL, v_dummy, 0.0, &out), "v_norm=0 ok");
  EXPECT(out.tmp_lo == 0.0 && out.tmp_hi == 0.0, "v_norm=0 exact zero");

  /* Cancellation test against long double ground truth */
  u64 n = 200ULL;
  std::vector<u32> ridx;
  std::vector<f64> xvals;
  std::vector<f64> v(n, 0.0);
  Rng rng(42ULL);
  for (u64 i = 0ULL; i < n; ++i) {
    v[i] = rng.normal() * 1e3;
    if ((i % 3ULL) == 0ULL) {
      ridx.push_back((u32)i);
      xvals.push_back(rng.normal() * 1e3);
    }
  }
  f64 v_lo = 0.0;
  f64 v_hi = 0.0;
  EXPECT(iv_norm2_sq_f64(v.data(), n, &v_lo, &v_hi), "v norm2 ok");
  f64 v_norm_hi = f64_sqrt_hi(v_hi);
  EXPECT(iv_dot_csc_f64(ridx.data(), xvals.data(), ridx.size(), v.data(),
                        v_norm_hi, &out), "iv_dot_csc ok");
  long double exact = 0.0L;
  for (size_t k = 0; k < ridx.size(); ++k) {
    exact += (long double)xvals[k] * (long double)v[ridx[k]];
  }
  EXPECT((long double)out.tmp_lo <= exact && exact <= (long double)out.tmp_hi,
         "iv_dot_csc encloses exact long double sum");
  EXPECT(out.tmp_hi - out.tmp_lo < 1e-5, "iv_dot_csc interval tight (~1e-14 rel)");

  /* Subnormal underflow safety */
  u32 srow[2] = {0u, 1u};
  f64 sval[2] = {1e-200, 1e-200};
  f64 sv[2] = {1e100, 1e100};
  f64 sv_norm = f64_sqrt_hi(2.0e200);
  EXPECT(iv_dot_csc_f64(srow, sval, 2ULL, sv, sv_norm, &out), "subnormal ok");
  long double sexact = 2.0e-100L;
  EXPECT((long double)out.tmp_lo <= sexact && sexact <= (long double)out.tmp_hi,
         "subnormal enclosed");
}

void test_dense_vs_sparse_parity() {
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
    {"lasso_sparse",   80, 160, 0, 0.10, 0.15, 0.0,  false, 0, 0.0,  101},
    {"enet_box_asym",  60, 120, 0, 0.15, 0.10, 0.25, true,  0, 0.0,  202},
    {"all_zero_X",     20,  30, 0, 0.00, 0.20, 0.0,  false, 0, 0.0,  303},
    {"tiny_1x1",        1,   1, 0, 1.00, 0.10, 0.1,  false, 0, 0.0,  404},
    {"elitist_sparse", 50, 100, 10, 0.15, 0.05, 0.0, false, BWEN_KIND_ELITIST,   0.05, 505},
    {"sgl_sparse",     50, 100, 10, 0.15, 0.05, 0.0, false, BWEN_KIND_GROUP_SGL, 0.15, 606},
  };

  f64 tol = 1e-10;
  std::vector<u8> aux(24ULL, 0);
  bwen_wr_f64(aux.data(), 0ULL, tol);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL); /* dual extrap on, screen on */

  for (const auto &c : cases) {
    auto bwn1 = make_sparse_bwn1(c.n, c.p, c.density, c.lam_ratio, c.rho,
                                 c.box, c.ng, c.gkind, c.gw, c.seed);
    auto bwn2 = bwn1_to_bwn2(bwn1);
    EXPECT(!bwn2.empty(), "bwn1_to_bwn2 succeeded");

    /* Solve dense BWN1 */
    u64 w1_sz = bwen_solver_work_bytes(c.n, c.p, c.ng, 5u);
    std::vector<u8> w1(w1_sz, 0);
    u64 ok1 = bwen_solve_and_check_bytes(bwn1.data(), bwn1.size(),
                                         aux.data(), aux.size(),
                                         w1.data(), w1.size());
    EXPECT(ok1 == 1ULL, "dense BWN1 certified");

    /* Solve sparse BWN2 */
    u64 w2_sz = bwen2_solver_work_bytes(c.n, c.p, c.ng);
    std::vector<u8> w2(w2_sz, 0);
    u64 ok2 = bwen2_solve_and_check_bytes(bwn2.data(), bwn2.size(),
                                          aux.data(), aux.size(),
                                          w2.data(), w2.size());
    EXPECT(ok2 == 1ULL, "sparse BWN2 certified");

    f64 D1 = bwen_rd_f64(w1.data(), 8ULL);
    f64 P1 = bwen_rd_f64(w1.data(), 16ULL);
    f64 g1 = bwen_rd_f64(w1.data(), 24ULL);
    f64 D2 = bwen_rd_f64(w2.data(), 8ULL);
    f64 P2 = bwen_rd_f64(w2.data(), 16ULL);
    f64 g2 = bwen_rd_f64(w2.data(), 24ULL);
    EXPECT(g1 <= tol && g2 <= tol, "both gaps <= tol");
    EXPECT(std::fabs(P1 - P2) <= 1e-7 * (1.0 + std::fabs(P1)),
           "dense and sparse objectives match");
    EXPECT(D1 <= P2 + 1e-12 && D2 <= P1 + 1e-12,
           "cross weak duality holds between dense and sparse");

    /* Cross-certification: BWN2 beta certified by dense BWN1 checker (flags=0)
     * AND BWN1 beta certified by sparse BWN2 checker (both explicit & auto-dual)! */
    std::vector<f64> beta1(c.p), theta1(c.n), beta2(c.p), theta2(c.n);
    std::memcpy(beta1.data(), w1.data() + 64ULL, c.p * 8ULL);
    std::memcpy(theta1.data(), w1.data() + 64ULL + c.p * 8ULL, c.n * 8ULL);
    std::memcpy(beta2.data(), w2.data() + 64ULL, c.p * 8ULL);
    std::memcpy(theta2.data(), w2.data() + 64ULL + c.p * 8ULL, c.n * 8ULL);

    auto cert2_auto = pack_cert(tol, beta2, nullptr);
    std::vector<u8> cw1(bwen_check_work_bytes(c.n), 0);
    u64 xchk1 = bwen_check_bytes(bwn1.data(), bwn1.size(),
                                 cert2_auto.data(), cert2_auto.size(),
                                 cw1.data(), cw1.size());
    EXPECT(xchk1 == 1ULL, "dense BWN1 checker certifies sparse BWN2 solution");

    auto cert1_auto = pack_cert(tol, beta1, nullptr);
    std::vector<u8> cw2(bwen2_check_work_bytes(c.n), 0);
    u64 xchk2 = bwen2_check_bytes(bwn2.data(), bwn2.size(),
                                  cert1_auto.data(), cert1_auto.size(),
                                  cw2.data(), cw2.size());
    EXPECT(xchk2 == 1ULL, "sparse BWN2 checker certifies dense BWN1 solution");

    /* Explicit-theta certification on BWN2 (flags=1) */
    auto cert2_explicit = pack_cert(tol, beta2, &theta2);
    u64 xchk2_exp = bwen2_check_bytes(bwn2.data(), bwn2.size(),
                                      cert2_explicit.data(), cert2_explicit.size(),
                                      cw2.data(), cw2.size());
    EXPECT(xchk2_exp == 1ULL, "sparse BWN2 checker explicit-theta (flags=1) certifies");

    /* Auto-dual certification on BWN2 (flags=0) */
    u64 xchk_auto = bwen2_check_bytes(bwn2.data(), bwn2.size(),
                                      cert2_auto.data(), cert2_auto.size(),
                                      cw2.data(), cw2.size());
    EXPECT(xchk_auto == 1ULL, "sparse BWN2 checker auto-dual (flags=0) certifies");

    /* Bit-exact primal objective check on identical beta */
    f64 P1_of_b2 = bwen_rd_f64(cw1.data(), 16ULL);
    EXPECT(std::fabs(P1_of_b2 - P2) <= 1e-12 * (1.0 + std::fabs(P2)),
           "primal upper parity on same beta");

    std::printf("  [parity] %-15s P1=%.10g P2=%.10g g1=%.2e g2=%.2e\n",
                c.name, P1, P2, g1, g2);
  }
}

void test_hostile_malformed_bwn2() {
  /* Build a small valid 4x3 BWN2 buffer with nnz=5:
   * col 0: rows [0, 2]
   * col 1: rows [1, 3]
   * col 2: rows [0] */
  u64 n = 4ULL;
  u64 p = 3ULL;
  u64 ng = 0ULL;
  u64 nnz = 5ULL;
  u64 total = bwen2_prob_bytes_size(n, p, ng, nnz);
  std::vector<u8> base(total, 0);
  bwen_wr_u64(base.data(), 0ULL, BWEN2_WIRE_MAGIC);
  bwen_wr_u64(base.data(), 8ULL, BWEN2_WIRE_VERSION);
  bwen_wr_u64(base.data(), 16ULL, n);
  bwen_wr_u64(base.data(), 24ULL, p);
  bwen_wr_u64(base.data(), 32ULL, ng);
  bwen_wr_u64(base.data(), 40ULL, nnz);
  bwen_wr_u64(base.data(), 48ULL, 0ULL);
  bwen_wr_u64(base.data(), 56ULL, total);

  u64 off_col = 64ULL;
  u64 col_ptr[4] = {0ULL, 2ULL, 4ULL, 5ULL};
  std::memcpy(base.data() + off_col, col_ptr, 4ULL * 8ULL);

  u64 off_row = off_col + 4ULL * 8ULL;
  u32 row_idx[5] = {0u, 2u, 1u, 3u, 0u};
  std::memcpy(base.data() + off_row, row_idx, 5ULL * 4ULL);

  u64 off_val = off_row + bwen_align8(5ULL * 4ULL);
  f64 vals[5] = {1.0, -2.0, 0.5, 3.0, -1.5};
  std::memcpy(base.data() + off_val, vals, 5ULL * 8ULL);

  u64 off_y = off_val + 5ULL * 8ULL;
  f64 y[4] = {1.0, 0.0, -1.0, 2.0};
  std::memcpy(base.data() + off_y, y, 4ULL * 8ULL);

  u64 off_lp = off_y + 4ULL * 8ULL;
  f64 ones[3] = {0.5, 0.5, 0.5};
  f64 zeros[3] = {0.0, 0.0, 0.0};
  f64 ninf[3] = {iv_ninf(), iv_ninf(), iv_ninf()};
  f64 pinf[3] = {iv_pinf(), iv_pinf(), iv_pinf()};
  std::memcpy(base.data() + off_lp, ones, 24ULL);
  std::memcpy(base.data() + off_lp + 24ULL, ones, 24ULL);
  std::memcpy(base.data() + off_lp + 48ULL, zeros, 24ULL);
  std::memcpy(base.data() + off_lp + 72ULL, ninf, 24ULL);
  std::memcpy(base.data() + off_lp + 96ULL, pinf, 24ULL);

  /* Sanity check: base buffer is valid */
  Bwen2Prob pr;
  EXPECT(bwen2_parse_prob_bytes(base.data(), base.size(), &pr), "base parse ok");
  EXPECT(bwen2_validate_csc(&pr), "base validate ok");

  std::vector<f64> zero_beta(p, 0.0);
  auto cert = pack_cert(1e-6, zero_beta, nullptr);
  std::vector<u8> work(bwen2_check_work_bytes(n), 0);

  /* 1. bad_magic */
  {
    auto bad = base;
    bwen_wr_u64(bad.data(), 0ULL, BWEN_WIRE_MAGIC); /* BWN1 magic instead of BWN2 */
    EXPECT(!bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "reject bad_magic");
    EXPECT(bwen2_check_bytes(bad.data(), bad.size(), cert.data(), cert.size(),
                             work.data(), work.size()) == 0ULL, "check_bytes rejects bad_magic");
    EXPECT(bwen_rd_u64(work.data(), 32ULL) == BWEN_ERR_BAD_PROB, "err_code BAD_PROB");
  }
  /* 2. bad_version */
  {
    auto bad = base;
    bwen_wr_u64(bad.data(), 8ULL, 1ULL);
    EXPECT(!bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "reject bad_version");
  }
  /* 3. nonzero_flags */
  {
    auto bad = base;
    bwen_wr_u64(bad.data(), 48ULL, 1ULL);
    EXPECT(!bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "reject nonzero_flags");
  }
  /* 4. unsorted_row_idx (col 0: [2, 0]) */
  {
    auto bad = base;
    u32 bad_rows[5] = {2u, 0u, 1u, 3u, 0u};
    std::memcpy(bad.data() + off_row, bad_rows, 5ULL * 4ULL);
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject unsorted_row_idx");
    EXPECT(bwen2_check_bytes(bad.data(), bad.size(), cert.data(), cert.size(),
                             work.data(), work.size()) == 0ULL, "check rejects unsorted");
  }
  /* 5. duplicate_row_idx (col 0: [1, 1]) */
  {
    auto bad = base;
    u32 bad_rows[5] = {1u, 1u, 1u, 3u, 0u};
    std::memcpy(bad.data() + off_row, bad_rows, 5ULL * 4ULL);
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject duplicate_row_idx");
  }
  /* 6. oob_row_idx (row == n == 4) */
  {
    auto bad = base;
    u32 bad_rows[5] = {0u, 4u, 1u, 3u, 0u};
    std::memcpy(bad.data() + off_row, bad_rows, 5ULL * 4ULL);
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject oob_row_idx");
  }
  /* 7. bad_col_ptr: non-zero start */
  {
    auto bad = base;
    u64 bad_cp[4] = {1ULL, 2ULL, 4ULL, 5ULL};
    std::memcpy(bad.data() + off_col, bad_cp, 32ULL);
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject col_ptr[0] != 0");
  }
  /* 8. bad_col_ptr: decreasing */
  {
    auto bad = base;
    u64 bad_cp[4] = {0ULL, 3ULL, 2ULL, 5ULL};
    std::memcpy(bad.data() + off_col, bad_cp, 32ULL);
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject non-monotone col_ptr");
  }
  /* 9. bad_col_ptr: wrong end */
  {
    auto bad = base;
    u64 bad_cp[4] = {0ULL, 2ULL, 4ULL, 4ULL};
    std::memcpy(bad.data() + off_col, bad_cp, 32ULL);
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject col_ptr[p] != nnz");
  }
  /* 10. nan_val */
  {
    auto bad = base;
    bwen_wr_f64(bad.data(), off_val + 8ULL, iv_qnan());
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject nan_val");
  }
  /* 11. inf_val */
  {
    auto bad = base;
    bwen_wr_f64(bad.data(), off_val + 16ULL, iv_pinf());
    EXPECT(bwen2_parse_prob_bytes(bad.data(), bad.size(), &pr), "parse ok");
    EXPECT(!bwen2_validate_csc(&pr), "reject inf_val");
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

void bench_one_dataset(const char *label, const std::vector<u8> &bwn1) {
  auto bwn2 = bwn1_to_bwn2(bwn1);
  if (bwn2.empty()) {
    std::fprintf(stderr, "FAIL: could not convert %s to BWN2\n", label);
    g_fail++;
    return;
  }
  Bwen2Prob p2;
  if (!bwen2_parse_prob_bytes(bwn2.data(), bwn2.size(), &p2)) {
    g_fail++;
    return;
  }
  f64 density = 100.0 * (f64)p2.nnz / (f64)(p2.n * p2.p);
  f64 tol = 1e-10;
  std::vector<u8> aux(24ULL, 0);
  bwen_wr_f64(aux.data(), 0ULL, tol);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL);

  std::vector<u8> w1(bwen_solver_work_bytes(p2.n, p2.p, p2.n_groups, 5u), 0);
  std::vector<u8> w2(bwen2_solver_work_bytes(p2.n, p2.p, p2.n_groups), 0);

  auto t0 = std::chrono::steady_clock::now();
  u64 ok1 = bwen_solve_and_check_bytes(bwn1.data(), bwn1.size(),
                                       aux.data(), aux.size(),
                                       w1.data(), w1.size());
  auto t1 = std::chrono::steady_clock::now();
  u64 ok2 = bwen2_solve_and_check_bytes(bwn2.data(), bwn2.size(),
                                        aux.data(), aux.size(),
                                        w2.data(), w2.size());
  auto t2 = std::chrono::steady_clock::now();

  double ms_dense = std::chrono::duration<double, std::milli>(t1 - t0).count();
  double ms_sparse = std::chrono::duration<double, std::milli>(t2 - t1).count();
  f64 P1 = bwen_rd_f64(w1.data(), 16ULL);
  f64 P2 = bwen_rd_f64(w2.data(), 16ULL);
  f64 g2 = bwen_rd_f64(w2.data(), 24ULL);

  EXPECT(ok1 == 1ULL && ok2 == 1ULL, "benchmark certified both dense and sparse");
  EXPECT(std::fabs(P1 - P2) <= 1e-6 * (1.0 + std::fabs(P1)),
         "benchmark dense vs sparse objective parity");

  std::printf("  [bench] %-22s (%llux%llu, %.2f%% nnz, %.2fMB->%.2fMB): "
              "dense=%.2f ms, sparse=%.2f ms (%.1fx speedup!), gap2=%.2e\n",
              label, (unsigned long long)p2.n, (unsigned long long)p2.p,
              density, (double)bwn1.size() / 1e6, (double)bwn2.size() / 1e6,
              ms_dense, ms_sparse, ms_dense / (ms_sparse > 1e-6 ? ms_sparse : 1e-6), g2);
}

void test_live_sparse_benchmark() {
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

  bool ran_any_file = false;
  for (const auto &bf : files) {
    std::vector<u8> bwn1;
    if (read_file_bytes(bf.path, bwn1)) {
      ran_any_file = true;
      bench_one_dataset(bf.label, bwn1);
    }
  }
  if (!ran_any_file) {
    auto synth = make_sparse_bwn1(1000ULL, 5000ULL, 0.014, 0.10, 0.0,
                                  false, 0ULL, 0u, 0.0, 999ULL);
    bench_one_dataset("synth_1kx5k_1.4pct", synth);
  }
}

static void test_rf1_csc_regressions() {
  /* 1. Early validation failure in bwen2_solve_and_check_bytes leaves zeroed state */
  {
    auto b1 = make_sparse_bwn1(8ULL, 4ULL, 0.5, 0.1, 0.0, false, 0ULL, 0u, 0.0, 123ULL);
    auto b2 = bwn1_to_bwn2(b1);
    u64 n = 8ULL, p = 4ULL, nnz = bwen_rd_u64(b2.data(), 40ULL);
    u64 y_off = BWEN2_WIRE_HDR_BYTES + (p + 1ULL) * 8ULL +
                bwen_align8(nnz * 4ULL) + nnz * 8ULL;
    bwen_wr_f64(b2.data(), y_off, iv_qnan());
    u64 sw = bwen2_solver_work_bytes(n, p, 0ULL);
    std::vector<u8> work(sw, 0xAAu);
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 1000ULL);
    u64 ok = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(),
                                         aux.size(), work.data(), work.size());
    EXPECT(ok == 0ULL && bwen_rd_u64(work.data(), 0ULL) == 0ULL &&
               bwen_rd_u64(work.data(), 32ULL) == 0ULL &&
               bwen_rd_f64(work.data(), 8ULL) == iv_ninf(),
           "RF1 B3: early validation fail zeroes iters & bounds");
  }

  /* 2. NaN/+Inf warm-start beta sanitized cleanly */
  {
    auto b1 = make_sparse_bwn1(12ULL, 6ULL, 0.5, 0.2, 0.0, false, 0ULL, 0u, 0.0, 234ULL);
    auto b2 = bwn1_to_bwn2(b1);
    u64 sw = bwen2_solver_work_bytes(12ULL, 6ULL, 0ULL);
    std::vector<u8> work(sw, 0u);
    std::vector<u8> aux(24ULL + 6ULL * 8ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 1ULL);
    bwen_wr_f64(aux.data(), 24ULL, iv_qnan());
    bwen_wr_f64(aux.data(), 32ULL, iv_pinf());
    u64 ok = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(),
                                         aux.size(), work.data(), work.size());
    EXPECT(ok == 1ULL, "RF1 B3: NaN/Inf warm-start sanitized and certifies");
  }

  /* 3. GROUP_SGL box + heterogeneous rho parity vs dense bwen_solver.h + screen respect */
  {
    u64 n = 16ULL, p = 6ULL, ng = 2ULL;
    auto b1 = make_sparse_bwn1(n, p, 0.6, 0.05, 0.02, true, ng,
                               BWEN_KIND_GROUP_SGL, 0.15, 345ULL);
    u64 hdr = 64ULL, xsz = n * p * 8ULL, ysz = n * 8ULL;
    u64 rho_off = hdr + xsz + ysz + 2ULL * p * 8ULL;
    u64 lo_off = rho_off + p * 8ULL;
    u64 hi_off = lo_off + p * 8ULL;
    for (u64 j = 0; j < p; ++j) {
      bwen_wr_f64(b1.data(), rho_off + j * 8ULL, 0.01 * (f64)(j + 1ULL));
      bwen_wr_f64(b1.data(), lo_off + j * 8ULL, (j == 0) ? 0.1 : -0.3);
      bwen_wr_f64(b1.data(), hi_off + j * 8ULL, 0.4);
    }
    auto b2 = bwn1_to_bwn2(b1);
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 10000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> w1(bwen_solver_work_bytes(n, p, ng, 5u), 0u);
    std::vector<u8> w2(bwen2_solver_work_bytes(n, p, ng), 0u);
    u64 ok1 = bwen_solve_and_check_bytes(b1.data(), b1.size(), aux.data(),
                                         aux.size(), w1.data(), w1.size());
    u64 ok2 = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(),
                                          aux.size(), w2.data(), w2.size());
    f64 p1 = bwen_rd_f64(w1.data(), 16ULL);
    f64 p2 = bwen_rd_f64(w2.data(), 16ULL);
    EXPECT(ok1 == 1ULL && ok2 == 1ULL && std::fabs(p1 - p2) < 1e-9,
           "RF1 B3: CSC GROUP_SGL heterogeneous rho + box matches dense P_hi");

    Bwen2Prob prob2;
    EXPECT(bwen2_parse_prob_bytes(b2.data(), b2.size(), &prob2), "parse b2");
    std::vector<f64> theta(n, 0.0), col_hi(p, 1.0);
    std::vector<u8> scr(p, BWEN_SCREEN_ACTIVE);
    scr[0] = BWEN_SCREEN_HI;
    BwenCertOut cout_s;
    std::memset(&cout_s, 0, sizeof(cout_s));
    cout_s.rad_hi = 0.01;
    (void)bwen2_cert_screen(&prob2, theta.data(), col_hi.data(), scr.data(), &cout_s);
    EXPECT(scr[0] == BWEN_SCREEN_HI,
           "RF1 B3: GROUP_SGL screen preserves pre-pinned BWEN_SCREEN_HI");
  }

  /* 4. [R111-P1-1] GROUP_SGL frob2 overflow (+Inf * 0.0 = NaN) and L == 0 && rho == 0 box corner */
  {
    /* (a) Two finite columns whose col_norm2 sum to +Inf with beta == 0.0 */
    u64 n = 1ULL, p = 2ULL, ng = 1ULL;
    std::vector<u64> col_ptr = {0ULL, 1ULL, 2ULL};
    std::vector<u32> row_idx = {0u, 0u};
    std::vector<f64> vals = {1e155, 1e155};
    std::vector<f64> y = {1.0};
    std::vector<f64> lp(p, 0.1), ln(p, 0.1), rho(p, 0.0), lo(p, -1.0), hi(p, 1.0);
    std::vector<u32> gp = {0u, 2u}, gk = {BWEN_KIND_GROUP_SGL};
    std::vector<f64> gw = {0.2};
    Bwen2Prob prob = {n, p, ng, 2ULL, col_ptr.data(), row_idx.data(), vals.data(), y.data(),
                      lp.data(), ln.data(), rho.data(), lo.data(), hi.data(),
                      gp.data(), gk.data(), gw.data()};
    std::vector<f64> col_norm2(p, 1e308);
    std::vector<f64> beta(p, 0.0), r(n, 1.0), theta(n, 0.0);
    std::vector<f64> col_hi(p, 1e155), pcg(5ULL * p, 0.0), w2n(2ULL * n, 0.0);
    std::vector<u8> scr(p, BWEN_SCREEN_ACTIVE);
    Bwen2SolveState st;
    std::memset(&st, 0, sizeof(st));
    st.beta = beta.data();
    st.r = r.data();
    st.theta = theta.data();
    st.col_norm2 = col_norm2.data();
    st.col_norm_hi = col_hi.data();
    st.pcg_buf = pcg.data();
    st.work_2n = w2n.data();
    st.screen = scr.data();
    f64 md = bwen2_monotone_sweep(&prob, &st);
    EXPECT(md == 0.0 && !std::isnan(beta[0]) && !std::isnan(beta[1]) && !std::isnan(r[0]),
           "R111 P1-1: frob2=+Inf with beta=0 produces no NaN in monotone sweep");

    /* (b) Zero columns (L == 0.0, rho == 0.0) with zero_in_box == false (lo > 0) */
    std::vector<f64> z_X(n * p, 0.0), z_y = {1.0};
    std::vector<f64> z_lo = {1.0, 2.0}, z_hi = {5.0, 5.0};
    std::vector<f64> z_lp(p, 0.1), z_ln(p, 0.1), z_rho(p, 0.0), z_gw = {0.5};
    auto b1 = pack_bwn1(n, p, ng, z_X, z_y, z_lp, z_ln, z_rho, z_lo, z_hi, gp, gk, z_gw);
    auto b2 = bwn1_to_bwn2(b1);
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 1000ULL);
    std::vector<u8> work(bwen2_solver_work_bytes(n, p, ng), 0u);
    u64 ok = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(), aux.size(),
                                         work.data(), work.size());
    f64 b0 = bwen_rd_f64(work.data(), 64ULL);
    f64 b1v = bwen_rd_f64(work.data(), 72ULL);
    EXPECT(ok == 1ULL && b0 == 1.0 && b1v == 2.0,
           "R111 P1-1: L==0 && rho==0 zero_in_box=false clamps cleanly to lo");
  }
}

static void test_12a_extrap_enet_csc_screen() {
  /* 1. #12A: Sparse Elastic-Net (rho > 0) CSC screening + dense parity */
  {
    u64 n = 80ULL, p = 240ULL;
    Rng rng(121201ULL);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0);
    for (u64 j = 0; j < p; ++j) {
      for (u64 i = 0; i < n; ++i) {
        if ((rng.next_u64() % 10ULL) == 0ULL) {
          X[j * n + i] = rng.normal() / std::sqrt(static_cast<f64>(n));
        }
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] = 2.0 * X[0 * n + i] - 1.5 * X[3 * n + i] + 1.2 * X[7 * n + i] + 0.05 * rng.normal();
    }
    f64 lmax = 0.0;
    for (u64 j = 0; j < p; ++j) {
      f64 d = 0.0;
      for (u64 i = 0; i < n; ++i) { d += X[j * n + i] * y[i]; }
      if (std::fabs(d) > lmax) { lmax = std::fabs(d); }
    }
    std::vector<f64> lp(p, 0.35 * lmax), ln(p, 0.35 * lmax), rho(p, 0.25);
    std::vector<f64> lo(p, iv_ninf()), hi(p, iv_pinf());
    auto b1 = pack_bwn1(n, p, 0ULL, X, y, lp, ln, rho, lo, hi, {}, {}, {});
    auto b2 = bwn1_to_bwn2(b1);
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> w1(bwen_solver_work_bytes(n, p, 0ULL, 5u), 0u);
    std::vector<u8> w2(bwen2_solver_work_bytes(n, p, 0ULL), 0u);
    u64 ok1 = bwen_solve_and_check_bytes(b1.data(), b1.size(), aux.data(), aux.size(),
                                         w1.data(), w1.size());
    u64 ok2 = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(), aux.size(),
                                          w2.data(), w2.size());
    f64 p1 = bwen_rd_f64(w1.data(), 16ULL);
    f64 p2 = bwen_rd_f64(w2.data(), 16ULL);
    u64 scr2 = bwen_rd_u64(w2.data(), 40ULL);
    EXPECT(ok1 == 1ULL && ok2 == 1ULL && std::fabs(p1 - p2) < 1e-9,
           "#12A: sparse Elastic-Net (rho>0) CSC matches dense P_hi");
    EXPECT(scr2 >= 100ULL,
           "#12A: sparse Elastic-Net (rho>0) Gap-Safe screens >= 100/240 cols");
  }

  /* 2. #12A: Extrapolated dual screening on correlated sparse LASSO + scale-tol flag */
  {
    u64 n = 90ULL, p = 280ULL;
    Rng rng(121202ULL);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0);
    for (u64 j = 0; j < p; ++j) {
      for (u64 i = 0; i < n; ++i) {
        if ((rng.next_u64() % 12ULL) == 0ULL) {
          X[j * n + i] = rng.normal() / std::sqrt(static_cast<f64>(n));
        }
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] = 15.0 * X[1 * n + i] - 12.0 * X[5 * n + i] + 10.0 * X[9 * n + i] + 0.5 * rng.normal();
    }
    f64 lmax = 0.0;
    for (u64 j = 0; j < p; ++j) {
      f64 d = 0.0;
      for (u64 i = 0; i < n; ++i) { d += X[j * n + i] * y[i]; }
      if (std::fabs(d) > lmax) { lmax = std::fabs(d); }
    }
    f64 eff_tol = bwen_scale_norm_tol(y.data(), n, 1e-10);
    EXPECT(eff_tol > 1e-10, "#12A: scaled y gives eff_tol > 1e-10");
    std::vector<f64> lp(p, 0.25 * lmax), ln(p, 0.25 * lmax), rho(p, 0.0);
    std::vector<f64> lo(p, iv_ninf()), hi(p, iv_pinf());
    auto b1 = pack_bwn1(n, p, 0ULL, X, y, lp, ln, rho, lo, hi, {}, {}, {});
    auto b2 = bwn1_to_bwn2(b1);
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL | BWEN_FLAG_SCALE_TOL);
    std::vector<u8> w2(bwen2_solver_work_bytes(n, p, 0ULL), 0u);
    u64 ok2 = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(), aux.size(),
                                          w2.data(), w2.size());
    EXPECT(ok2 == 1ULL && bwen_rd_f64(w2.data(), 24ULL) <= eff_tol,
           "#12A: correlated sparse LASSO + BWEN_FLAG_SCALE_TOL certifies <= eff_tol");
    EXPECT(bwen_rd_u64(w2.data(), 40ULL) >= 150ULL,
           "#12A: correlated sparse LASSO Gap-Safe screens >= 150/280 cols");
  }

  /* 3. R2 P1-3: Nonnegative one-sided box CSC LASSO (lo=0, hi=+Inf) screening */
  {
    u64 n = 80ULL, p = 200ULL;
    Rng rng(121203ULL);
    std::vector<f64> X(n * p, 0.0), y(n, 0.0);
    for (u64 j = 0; j < p; ++j) {
      for (u64 i = 0; i < n; ++i) {
        if ((rng.next_u64() % 10ULL) == 0ULL) {
          X[j * n + i] = rng.normal() / std::sqrt(static_cast<f64>(n));
        }
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] = 2.0 * X[0 * n + i] + 1.5 * X[2 * n + i] + 0.05 * rng.normal();
    }
    f64 lmax = 0.0;
    for (u64 j = 0; j < p; ++j) {
      f64 d = 0.0;
      for (u64 i = 0; i < n; ++i) { d += X[j * n + i] * y[i]; }
      if (d > lmax) { lmax = d; }
    }
    std::vector<f64> lp(p, 0.30 * lmax), ln(p, 0.0), rho(p, 0.0);
    std::vector<f64> lo(p, 0.0), hi(p, iv_pinf());
    auto b1 = pack_bwn1(n, p, 0ULL, X, y, lp, ln, rho, lo, hi, {}, {}, {});
    auto b2 = bwn1_to_bwn2(b1);
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> w1(bwen_solver_work_bytes(n, p, 0ULL, 5u), 0u);
    std::vector<u8> w2(bwen2_solver_work_bytes(n, p, 0ULL), 0u);
    u64 ok1 = bwen_solve_and_check_bytes(b1.data(), b1.size(), aux.data(), aux.size(),
                                         w1.data(), w1.size());
    u64 ok2 = bwen2_solve_and_check_bytes(b2.data(), b2.size(), aux.data(), aux.size(),
                                          w2.data(), w2.size());
    f64 p1 = bwen_rd_f64(w1.data(), 16ULL);
    f64 p2 = bwen_rd_f64(w2.data(), 16ULL);
    EXPECT(ok1 == 1ULL && ok2 == 1ULL && std::fabs(p1 - p2) < 1e-9,
           "R2 P1-3: nonnegative CSC LASSO certifies & matches dense P_hi");
    EXPECT(bwen_rd_u64(w2.data(), 40ULL) >= 100ULL,
           "R2 P1-3: nonnegative CSC LASSO screens negatively correlated cols");
  }
}

}  // namespace

int main() {
  RUN_TEST(test_iv_dot_csc_rigor);
  RUN_TEST(test_dense_vs_sparse_parity);
  RUN_TEST(test_hostile_malformed_bwn2);
  RUN_TEST(test_live_sparse_benchmark);
  RUN_TEST(test_rf1_csc_regressions);
  RUN_TEST(test_12a_extrap_enet_csc_screen);

  std::printf("\nSummary: %d passed, %d failed\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
