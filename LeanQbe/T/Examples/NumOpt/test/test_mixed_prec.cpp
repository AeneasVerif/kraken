/*
 * test_mixed_prec.cpp - Unit tests & real-dataset benchmark for
 * bwen_mixed_prec.h (3-Phase Mixed-Precision Stage-1 + Two-Tier X_f32 Checker).
 *
 * Compile & run (ASan/UBSan):
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *       -I../../../Frontend/C0 test_mixed_prec.cpp -o /tmp/test_mixed_asan && \
 *       /tmp/test_mixed_asan
 *
 * Compile & run (Native AVX2/FMA):
 *   g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror \
 *       -I../../../Frontend/C0 test_mixed_prec.cpp -o /tmp/test_mixed_native && \
 *       /tmp/test_mixed_native
 */

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "bwen_mixed_prec.h"
#include "bwen_solver_f32.h"

namespace {

static int g_failures = 0;

#define EXPECT_TRUE(cond, msg)                                                 \
  do {                                                                         \
    if (!(cond)) {                                                             \
      std::fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));   \
      ++g_failures;                                                            \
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
    if (u1 < 1e-15) {
      u1 = 1e-15;
    }
    return std::sqrt(-2.0 * std::log(u1)) *
           std::cos(6.28318530717958647692 * u2);
  }
};

struct OwnedProb {
  u64 n = 0;
  u64 p = 0;
  u64 n_groups = 0;
  std::vector<f64> X;
  std::vector<f64> y;
  std::vector<f64> lam_pos;
  std::vector<f64> lam_neg;
  std::vector<f64> rho;
  std::vector<f64> lo;
  std::vector<f64> hi;
  std::vector<u32> group_ptr;
  std::vector<u32> group_kind;
  std::vector<f64> group_w;

  BwenProb view() const {
    BwenProb pr;
    pr.n = n;
    pr.p = p;
    pr.n_groups = n_groups;
    pr.X = X.data();
    pr.y = y.data();
    pr.lam_pos = lam_pos.data();
    pr.lam_neg = lam_neg.data();
    pr.rho = rho.data();
    pr.lo = lo.data();
    pr.hi = hi.data();
    pr.group_ptr = n_groups > 0ULL ? group_ptr.data() : NULL;
    pr.group_kind = n_groups > 0ULL ? group_kind.data() : NULL;
    pr.group_w = n_groups > 0ULL ? group_w.data() : NULL;
    return pr;
  }

  std::vector<u8> pack_bwn1() const {
    u64 total = bwen_prob_bytes_size(n, p, n_groups);
    std::vector<u8> buf(total, 0u);
    bwen_wr_u64(buf.data(), 0ULL, BWEN_WIRE_MAGIC);
    bwen_wr_u64(buf.data(), 8ULL, BWEN_WIRE_VERSION);
    bwen_wr_u64(buf.data(), 16ULL, n);
    bwen_wr_u64(buf.data(), 24ULL, p);
    bwen_wr_u64(buf.data(), 32ULL, n_groups);
    bwen_wr_u64(buf.data(), 40ULL, 0ULL);
    bwen_wr_u64(buf.data(), 48ULL, 0ULL);
    bwen_wr_u64(buf.data(), 56ULL, total);

    u64 off = BWEN_WIRE_HDR_BYTES;
    auto put_f64 = [&](const std::vector<f64> &v) {
      if (!v.empty()) {
        std::memcpy(buf.data() + off, v.data(), v.size() * sizeof(f64));
        off += v.size() * sizeof(f64);
      }
    };
    put_f64(X);
    put_f64(y);
    put_f64(lam_pos);
    put_f64(lam_neg);
    put_f64(rho);
    put_f64(lo);
    put_f64(hi);
    if (n_groups > 0ULL) {
      std::memcpy(buf.data() + off, group_ptr.data(),
                  group_ptr.size() * sizeof(u32));
      off += bwen_align8((n_groups + 1ULL) * 4ULL);
      std::memcpy(buf.data() + off, group_kind.data(),
                  group_kind.size() * sizeof(u32));
      off += bwen_align8(n_groups * 4ULL);
      put_f64(group_w);
    }
    return buf;
  }

  void build_iid(u64 n_, u64 p_, u64 seed, u64 nnz_true) {
    n = n_;
    p = p_;
    n_groups = 0;
    X.assign(n * p, 0.0);
    y.assign(n, 0.0);
    lam_pos.assign(p, 0.0);
    lam_neg.assign(p, 0.0);
    rho.assign(p, 0.0);
    lo.assign(p, iv_ninf());
    hi.assign(p, iv_pinf());
    group_ptr.clear();
    group_kind.clear();
    group_w.clear();

    Rng rng(seed);
    f64 inv_sn = 1.0 / std::sqrt((f64)n);
    for (u64 j = 0; j < p; ++j) {
      for (u64 i = 0; i < n; ++i) {
        X[j * n + i] = rng.normal() * inv_sn;
      }
    }
    u64 k = (nnz_true < p) ? nnz_true : p;
    for (u64 j = 0; j < k; ++j) {
      f64 c = ((j & 1ULL) == 0ULL ? 1.5 : -1.2) *
              (1.0 + 0.25 * (f64)(j % 4ULL));
      for (u64 i = 0; i < n; ++i) {
        y[i] += X[j * n + i] * c;
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] += 0.1 * rng.normal() * inv_sn;
    }
  }

  f64 max_xty() const {
    f64 m = 0.0;
    for (u64 j = 0; j < p; ++j) {
      f64 v = bwen_fast_dot(X.data() + j * n, y.data(), n);
      if (std::fabs(v) > m) {
        m = std::fabs(v);
      }
    }
    return m;
  }
};

/* Independent cross-verification via bwen_check_bytes (flags = 1) */
bool independent_check_bytes(const std::vector<u8> &pbuf,
                             const f64 *beta, const f64 *theta,
                             u64 n, u64 p, f64 tol,
                             f64 *gap_hi_out, u64 *err_out) {
  u64 clen = 16ULL + (p + n) * 8ULL;
  std::vector<u8> cbuf(clen, 0u);
  bwen_wr_f64(cbuf.data(), 0ULL, tol);
  bwen_wr_u64(cbuf.data(), 8ULL, 1ULL); /* flags = 1: explicit theta */
  std::memcpy(cbuf.data() + 16ULL, beta, p * sizeof(f64));
  std::memcpy(cbuf.data() + 16ULL + p * 8ULL, theta, n * sizeof(f64));

  u64 wlen = bwen_check_work_bytes(n);
  std::vector<u8> work(wlen, 0u);
  u64 ok = bwen_check_bytes(pbuf.data(), pbuf.size(),
                            cbuf.data(), cbuf.size(),
                            work.data(), work.size());
  if (gap_hi_out != NULL) {
    *gap_hi_out = bwen_rd_f64(work.data(), 24ULL);
  }
  if (err_out != NULL) {
    *err_out = bwen_rd_u64(work.data(), 32ULL);
  }
  return ok == 1ULL;
}

/* ============================================================================
 * Unit Tests
 * ============================================================================ */

void test_extreme_scale_pow2(f64 scale_factor, const char *label) {
  OwnedProb op;
  op.build_iid(80, 200, 101ULL, 10);
  for (u64 k = 0; k < op.X.size(); ++k) {
    op.X[k] *= scale_factor;
  }
  /* Keep beta ~ O(1/scale_factor) by keeping y ~ O(1), lam ~ O(scale_factor) */
  f64 lmax = op.max_xty();
  op.lam_pos.assign(op.p, 0.15 * lmax);
  op.lam_neg.assign(op.p, 0.15 * lmax);
  BwenProb prob = op.view();

  BwenX32Cache cache;
  EXPECT_TRUE(bwen_x32_cache_alloc(op.n, op.p, &cache), label);
  EXPECT_TRUE(bwen_build_x32_cache(&prob, &cache, NULL), label);
  EXPECT_TRUE(!cache.all_unit_scale, "extreme scale must trigger pow2 scaling");

  /* Verify every column's pow2 scale, finiteness, and dot enclosure soundness */
  for (u64 j = 0; j < op.p; ++j) {
    f64 sj = cache.col_scale[j];
    u64 bits = c0_f64_to_bits(sj);
    EXPECT_TRUE((bits & 0x000FFFFFFFFFFFFFULL) == 0ULL && sj > 0.0,
                "col_scale must be exact power of 2");
    for (u64 i = 0; i < op.n; ++i) {
      float xf = cache.X_f32[j * op.n + i];
      EXPECT_TRUE(std::isfinite(xf), "X_f32 entry must be finite");
    }
    /* Verify delta_hi >= true ||X_j - s_j * X_f32_j||_2 */
    f64 inv_s = 1.0 / sj;
    f64 err2_s = 0.0;
    for (u64 i = 0; i < op.n; ++i) {
      f64 ds = op.X[j * op.n + i] * inv_s - (f64)cache.X_f32[j * op.n + i];
      err2_s += ds * ds;
    }
    f64 true_delta = sj * std::sqrt(err2_s);
    EXPECT_TRUE(cache.delta_hi[j] >= true_delta * (1.0 - 1e-14),
                "delta_hi must bound quantization error");
  }

  /* Verify solve + two-tier cert + independent bwen_check_bytes */
  BwenSolveCfg cfg = {1e-10, 5000ULL, 5u, 1u, 10u, 0u};
  u64 wlen = bwen_solver_work_bytes(op.n, op.p, op.n_groups, cfg.anderson_m);
  std::vector<u8> work(wlen, 0u);
  BwenSolveState st;
  EXPECT_TRUE(bwen_solve_init_state(&prob, work.data(), wlen,
                                    cfg.anderson_m, &st), label);
  BwenX32CertStats stats;
  bool ok = bwen_solve_mixed_f32(&prob, &cfg, &st, &stats);
  EXPECT_TRUE(ok && st.cert.certified == 1ULL, label);

  std::vector<u8> pbuf = op.pack_bwn1();
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  bool ind_ok = independent_check_bytes(pbuf, st.beta, st.theta,
                                        op.n, op.p, cfg.tol,
                                        &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= cfg.tol, "independent bwen_check_bytes");
  f64 pass_pct = (stats.inactive_cols > 0ULL)
                     ? 100.0 * (f64)stats.f32_certified_cols /
                           (f64)stats.inactive_cols
                     : 100.0;
  std::printf("[PASS] %-28s | gap=%.2e | ind_gap=%.2e | f32_inact=%5.1f%%\n",
              label, st.cert.gap_hi, ind_gap, pass_pct);
  bwen_x32_cache_free(&cache);
}

void test_asymmetric_lambda_fallback() {
  OwnedProb op;
  op.build_iid(80, 200, 202ULL, 12);
  f64 lmax = op.max_xty();
  for (u64 j = 0; j < op.p; ++j) {
    if ((j & 1ULL) == 0ULL) {
      op.lam_pos[j] = 1e6 * lmax;
      op.lam_neg[j] = 0.05 * lmax;
    } else {
      op.lam_pos[j] = 0.05 * lmax;
      op.lam_neg[j] = 1e6 * lmax;
    }
  }
  BwenProb prob = op.view();
  BwenSolveCfg cfg = {1e-10, 5000ULL, 5u, 1u, 10u, 0u};
  u64 wlen = bwen_solver_work_bytes(op.n, op.p, op.n_groups, cfg.anderson_m);
  std::vector<u8> work(wlen, 0u);
  BwenSolveState st;
  EXPECT_TRUE(bwen_solve_init_state(&prob, work.data(), wlen,
                                    cfg.anderson_m, &st), "asym init");

  BwenX32CertStats stats;
  bool ok = bwen_solve_mixed_f32(&prob, &cfg, &st, &stats);
  EXPECT_TRUE(ok && st.cert.certified == 1ULL, "asym mixed solve");

  std::vector<u8> pbuf = op.pack_bwn1();
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  bool ind_ok = independent_check_bytes(pbuf, st.beta, st.theta,
                                        op.n, op.p, cfg.tol,
                                        &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= cfg.tol, "asym independent check");

  /* Also verify an infeasible dual (2 * theta) is REJECTED by bwen_check_cert_x32 */
  BwenX32Cache cache;
  EXPECT_TRUE(bwen_x32_cache_alloc(op.n, op.p, &cache), "asym cache");
  EXPECT_TRUE(bwen_build_x32_cache(&prob, &cache, NULL), "asym build");
  std::vector<f64> bad_theta(op.n);
  for (u64 i = 0; i < op.n; ++i) {
    bad_theta[i] = 2.0 * st.theta[i];
  }
  BwenCertOut bad_out;
  std::vector<f64> w2n(2ULL * op.n, 0.0);
  bool bad_ok = bwen_check_cert_x32(&prob, &cache, st.beta, bad_theta.data(),
                                    cfg.tol, w2n.data(), &bad_out, NULL);
  EXPECT_TRUE(!bad_ok && bad_out.err_code == BWEN_ERR_DUAL_INFEAS,
              "infeasible dual must be rejected");
  bwen_x32_cache_free(&cache);

  f64 pass_pct = (stats.inactive_cols > 0ULL)
                     ? 100.0 * (f64)stats.f32_certified_cols /
                           (f64)stats.inactive_cols
                     : 100.0;
  std::printf("[PASS] %-28s | gap=%.2e | ind_gap=%.2e | f32_inact=%5.1f%%\n",
              "asymmetric_lam_pos>>lam_neg", st.cert.gap_hi, ind_gap, pass_pct);
}

void test_tight_box() {
  OwnedProb op;
  op.build_iid(60, 120, 303ULL, 8);
  f64 lmax = op.max_xty();
  op.lam_pos.assign(op.p, 0.05 * lmax);
  op.lam_neg.assign(op.p, 0.05 * lmax);
  op.rho.assign(op.p, 0.1);
  op.lo.assign(op.p, 1.0);
  op.hi.assign(op.p, 1.0 + 1e-7);

  BwenProb prob = op.view();
  BwenSolveCfg cfg = {1e-10, 5000ULL, 5u, 1u, 10u, 0u};
  u64 wlen = bwen_solver_work_bytes(op.n, op.p, op.n_groups, cfg.anderson_m);
  std::vector<u8> work(wlen, 0u);
  BwenSolveState st;
  EXPECT_TRUE(bwen_solve_init_state(&prob, work.data(), wlen,
                                    cfg.anderson_m, &st), "tight box init");
  BwenX32CertStats stats;
  bool ok = bwen_solve_mixed_f32(&prob, &cfg, &st, &stats);
  EXPECT_TRUE(ok && st.cert.certified == 1ULL, "tight box solve");

  /* Verify box feasibility strictly inside [1.0, 1.0 + 1e-7] */
  for (u64 j = 0; j < op.p; ++j) {
    EXPECT_TRUE(st.beta[j] >= 1.0 && st.beta[j] <= 1.0 + 1e-7,
                "beta must stay in tight f64 box");
  }

  std::vector<u8> pbuf = op.pack_bwn1();
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  bool ind_ok = independent_check_bytes(pbuf, st.beta, st.theta,
                                        op.n, op.p, cfg.tol,
                                        &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= cfg.tol, "tight box independent check");
  std::printf("[PASS] %-28s | gap=%.2e | ind_gap=%.2e | f64_fb=%llu/%llu\n",
              "tight_box_[1.0,1.0+1e-7]", st.cert.gap_hi, ind_gap,
              (unsigned long long)stats.f64_fallback_cols,
              (unsigned long long)stats.total_cols);
}

void test_tier2_group_sgl() {
  OwnedProb op;
  u64 ng = 50ULL;
  u64 gsz = 8ULL;
  op.build_iid(120, ng * gsz, 404ULL, 16);
  op.n_groups = ng;
  op.group_ptr.resize(ng + 1ULL);
  op.group_kind.assign(ng, BWEN_KIND_GROUP_SGL);
  f64 lmax = op.max_xty();
  op.lam_pos.assign(op.p, 0.08 * lmax);
  op.lam_neg.assign(op.p, 0.08 * lmax);
  op.group_w.assign(ng, 0.35 * lmax * std::sqrt((f64)gsz));
  for (u64 g = 0; g <= ng; ++g) {
    op.group_ptr[g] = (u32)(g * gsz);
  }

  BwenProb prob = op.view();
  BwenSolveCfg cfg = {1e-10, 5000ULL, 5u, 1u, 10u, 0u};
  u64 wlen = bwen_solver_work_bytes(op.n, op.p, op.n_groups, cfg.anderson_m);
  std::vector<u8> work(wlen, 0u);
  BwenSolveState st;
  EXPECT_TRUE(bwen_solve_init_state(&prob, work.data(), wlen,
                                    cfg.anderson_m, &st), "sgl init");
  BwenX32CertStats stats;
  bool ok = bwen_solve_mixed_f32(&prob, &cfg, &st, &stats);
  EXPECT_TRUE(ok && st.cert.certified == 1ULL, "sgl mixed solve");

  std::vector<u8> pbuf = op.pack_bwn1();
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  bool ind_ok = independent_check_bytes(pbuf, st.beta, st.theta,
                                        op.n, op.p, cfg.tol,
                                        &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= cfg.tol, "sgl independent check");
  f64 pass_pct = 100.0 * (f64)stats.f32_certified_cols / (f64)stats.total_cols;
  EXPECT_TRUE(pass_pct >= 80.0, "GROUP_SGL f32 pass rate must be high");
  std::printf("[PASS] %-28s | gap=%.2e | ind_gap=%.2e | f32_tot=%5.1f%%\n",
              "tier2_GROUP_SGL", st.cert.gap_hi, ind_gap, pass_pct);
}

void test_tier2_elitist_argmax_pruning() {
  OwnedProb op;
  u64 ng = 40ULL;
  u64 gsz = 10ULL;
  op.build_iid(120, ng * gsz, 505ULL, 20);
  op.n_groups = ng;
  op.group_ptr.resize(ng + 1ULL);
  op.group_kind.assign(ng, BWEN_KIND_ELITIST);
  f64 lmax = op.max_xty();
  op.lam_pos.assign(op.p, 0.05 * lmax);
  op.lam_neg.assign(op.p, 0.05 * lmax);
  op.group_w.assign(ng, 0.25 * lmax);
  for (u64 g = 0; g <= ng; ++g) {
    op.group_ptr[g] = (u32)(g * gsz);
  }

  BwenProb prob = op.view();
  BwenSolveCfg cfg = {1e-10, 5000ULL, 5u, 1u, 10u, 0u};
  u64 wlen = bwen_solver_work_bytes(op.n, op.p, op.n_groups, cfg.anderson_m);
  std::vector<u8> work(wlen, 0u);
  BwenSolveState st;
  EXPECT_TRUE(bwen_solve_init_state(&prob, work.data(), wlen,
                                    cfg.anderson_m, &st), "elitist init");
  BwenX32CertStats stats;
  bool ok = bwen_solve_mixed_f32(&prob, &cfg, &st, &stats);
  EXPECT_TRUE(ok && st.cert.certified == 1ULL, "elitist mixed solve");

  std::vector<u8> pbuf = op.pack_bwn1();
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  bool ind_ok = independent_check_bytes(pbuf, st.beta, st.theta,
                                        op.n, op.p, cfg.tol,
                                        &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= cfg.tol, "elitist independent check");
  f64 prune_pct = 100.0 * (f64)stats.f32_certified_cols / (f64)stats.total_cols;
  EXPECT_TRUE(prune_pct >= 75.0, "ELITIST argmax pruning must eliminate >=75%");
  std::printf("[PASS] %-28s | gap=%.2e | ind_gap=%.2e | pruned=%5.1f%%\n",
              "tier2_ELITIST_argmax_prune", st.cert.gap_hi, ind_gap, prune_pct);
}

void test_rf1_mixed_prec_regressions() {
  /* 1. bwen_build_x32_cache rejects finite column whose col_norm2[j] overflows to +Inf */
  {
    u64 n = 4ULL, p = 2ULL;
    std::vector<f64> X(n * p, 0.0), y(n, 1.0), lp(p, 1.0), ln(p, 1.0), rho(p, 0.0);
    std::vector<f64> lo(p, iv_ninf()), hi(p, iv_pinf());
    X[0] = 1e160;
    X[1] = 1e160;
    BwenProb prob = {n, p, 0ULL, X.data(), y.data(), lp.data(), ln.data(),
                     rho.data(), lo.data(), hi.data(), NULL, NULL, NULL};
    BwenX32Cache cache;
    EXPECT_TRUE(bwen_x32_cache_alloc(n, p, &cache), "rf1 mp alloc");
    EXPECT_TRUE(!bwen_build_x32_cache(&prob, &cache, NULL),
                "rf1 mp col_norm2 overflow rejected");
    bwen_x32_cache_free(&cache);
  }

  /* 2. bwen_check_cert_x32 validates prob metadata & cache dims/pointers */
  {
    u64 n = 4ULL, p = 2ULL;
    std::vector<f64> X(n * p, 1.0), y(n, 1.0), lp(p, 0.5), ln(p, 0.5), rho(p, 0.0);
    std::vector<f64> lo(p, iv_ninf()), hi(p, iv_pinf());
    BwenProb prob = {n, p, 0ULL, X.data(), y.data(), lp.data(), ln.data(),
                     rho.data(), lo.data(), hi.data(), NULL, NULL, NULL};
    BwenX32Cache cache;
    EXPECT_TRUE(bwen_x32_cache_alloc(n, p, &cache), "rf1 mp2 alloc");
    EXPECT_TRUE(bwen_build_x32_cache(&prob, &cache, NULL), "rf1 mp2 build");
    std::vector<f64> beta(p, 0.0), theta(n, 0.0), work2n(2ULL * n, 0.0);
    BwenCertOut out;
    BwenX32CertStats stats;
    BwenProb bad_prob = prob;
    bad_prob.n = 0ULL;
    EXPECT_TRUE(!bwen_check_cert_x32(&bad_prob, &cache, beta.data(), theta.data(),
                                     1e-6, work2n.data(), &out, &stats) &&
                    out.err_code == BWEN_ERR_BAD_PROB,
                "rf1 mp2 rejects invalid prob meta");
    cache.p = 99ULL;
    EXPECT_TRUE(!bwen_check_cert_x32(&prob, &cache, beta.data(), theta.data(),
                                     1e-6, work2n.data(), &out, &stats) &&
                    out.err_code == BWEN_ERR_BAD_BUF,
                "rf1 mp2 rejects mismatched cache dims");
    cache.p = p;
    bwen_x32_cache_free(&cache);
  }

  /* 3. Small extra_bytes < 35*8 + 3*p*8 falls back cleanly without OOB v_ext write */
  {
    u64 n = 4ULL, p = 2ULL;
    std::vector<f64> X = {1.0, 0.0, 0.0, 0.0,  0.0, 1.0, 0.0, 0.0};
    std::vector<f64> y = {1.0, 1.0, 0.0, 0.0};
    std::vector<f64> lp(p, 0.1), ln(p, 0.1), rho(p, 0.0);
    std::vector<f64> lo(p, iv_ninf()), hi(p, iv_pinf());
    BwenProb prob = {n, p, 0ULL, X.data(), y.data(), lp.data(), ln.data(),
                     rho.data(), lo.data(), hi.data(), NULL, NULL, NULL};
    BwenX32Cache cache;
    EXPECT_TRUE(bwen_x32_cache_alloc(n, p, &cache), "rf1 mp3 alloc");
    EXPECT_TRUE(bwen_build_x32_cache(&prob, &cache, NULL), "rf1 mp3 build");
    u64 core_sz = bwen_solver_core_bytes(n, p, 0ULL);
    std::vector<u8> work(core_sz + 64ULL, 0u);
    BwenSolveState st;
    EXPECT_TRUE(bwen_solve_init_state(&prob, work.data(), core_sz + 64ULL, 5u, &st),
                "rf1 mp3 init");
    std::vector<u8> tiny_pool(64ULL, 0u);
    st.extra_pool = tiny_pool.data();
    st.extra_bytes = 64ULL;
    BwenSolveCfg cfg = {1e-10, 5000ULL, 5u, 1u, 10u, 0u};
    BwenX32CertStats stats;
    EXPECT_TRUE(bwen_solve_mixed_f32_cached(&prob, &cache, &cfg, &st, false, &stats),
                "rf1 mp3 small extra_bytes falls back safely");
    bwen_x32_cache_free(&cache);
  }
  std::printf("[PASS] %-28s\n", "rf1_mixed_prec_regressions");
}

/* ============================================================================
 * Real .bwn1 Dataset Benchmark
 * ============================================================================ */

bool read_file_bytes(const std::string &path, std::vector<u8> *out) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) {
    return false;
  }
  std::streamsize sz = ifs.tellg();
  if (sz <= 0) {
    return false;
  }
  ifs.seekg(0, std::ios::beg);
  out->resize((size_t)sz);
  return (bool)ifs.read(reinterpret_cast<char *>(out->data()), sz);
}

void test_c0_bwen_solver_f32() {
  const u64 n = 37ULL;
  const u64 p = 80ULL;
  const u64 n_pad = (n + 3ULL) & ~3ULL;
  Rng rng(7771ULL);
  std::vector<f64> X(n * p), y(n), lp(p, 0.25), ln(p, 0.25), rho(p, 0.01);
  std::vector<f64> lo(p, iv_ninf()), hi(p, iv_pinf());
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) { X[j * n + i] = rng.normal() / std::sqrt((f64)n); }
  }
  for (u64 i = 0; i < n; ++i) {
    y[i] = 1.5 * X[3ULL * n + i] - 0.9 * X[17ULL * n + i] + 0.05 * rng.normal();
  }
  OwnedProb op;
  op.n = n; op.p = p; op.n_groups = 0ULL;
  op.X = X; op.y = y; op.lam_pos = lp; op.lam_neg = ln; op.rho = rho;
  op.lo = lo; op.hi = hi;
  std::vector<u8> bwn1 = op.pack_bwn1();

  u64 total = bwen_f32_prob_bytes_size(n, p, 0ULL, 0ULL);
  EXPECT_TRUE(total > 0ULL && total < bwn1.size(), "BWF1 smaller than BWN1");
  std::vector<u8> bwf1(total, 0u);
  bf32_wr_u64(bwf1.data(), 0ULL, BWEN_F32_MAGIC);
  bf32_wr_u64(bwf1.data(), 8ULL, BWEN_F32_VER);
  bf32_wr_u64(bwf1.data(), 16ULL, n);
  bf32_wr_u64(bwf1.data(), 24ULL, p);
  bf32_wr_u64(bwf1.data(), 32ULL, 0ULL);
  bf32_wr_u64(bwf1.data(), 40ULL, n_pad);
  bf32_wr_u64(bwf1.data(), 48ULL, 0ULL);
  bf32_wr_u64(bwf1.data(), 56ULL, total);
  f32 *X32 = reinterpret_cast<f32 *>(bwf1.data() + 64ULL);
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) { X32[j * n_pad + i] = static_cast<f32>(X[j * n + i]); }
    for (u64 i = n; i < n_pad; ++i) { X32[j * n_pad + i] = 0.0f; }
  }
  u64 off64 = 64ULL + n * p * 8ULL;
  u64 off32 = 64ULL + bf32_align8(n_pad * p * 4ULL);
  std::memcpy(bwf1.data() + off32, bwn1.data() + off64, (n + 5ULL * p) * 8ULL);

  u64 sw = bwen_f32_solver_work_bytes(n, p, 0ULL);
  std::vector<u64> w1((sw + 7ULL) / 8ULL, 0ULL), w2((sw + 7ULL) / 8ULL, 0ULL);
  u64 aux[3] = {0ULL, 5000ULL, 0ULL};
  f64 tol = 1e-10;
  std::memcpy(&aux[0], &tol, 8);
  u64 rc1 = bwen_f32_solve_bytes(bwf1.data(), bwf1.size(),
                                 reinterpret_cast<const u8 *>(aux), 24ULL,
                                 reinterpret_cast<u8 *>(w1.data()), sw);
  EXPECT_TRUE(rc1 == 1ULL, "bwen_f32_solve_bytes rc == 1");
  std::vector<u64> warm(3ULL + p, 0ULL);
  warm[0] = aux[0]; warm[1] = 5000ULL; warm[2] = 0ULL;
  std::memcpy(&warm[3], reinterpret_cast<const u8 *>(w1.data()) + 64ULL, p * 8ULL);
  u64 rc2 = bwen_f32_polish_f64_bytes(bwn1.data(), bwn1.size(),
                                      reinterpret_cast<const u8 *>(warm.data()),
                                      warm.size() * 8ULL,
                                      reinterpret_cast<u8 *>(w2.data()), sw);
  EXPECT_TRUE(rc2 == 1ULL, "bwen_f32_polish_f64_bytes rc == 1");
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  const f64 *b2 = reinterpret_cast<const f64 *>(reinterpret_cast<const u8 *>(w2.data()) + 64ULL);
  const f64 *t2 = b2 + p;
  bool ind_ok = independent_check_bytes(bwn1, b2, t2, n, p, tol, &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= tol, "Stage-2 independent check certifies f32->f64 <= 1e-10");

  std::vector<u8> bad = bwf1;
  bad[0] ^= 0xFFu;
  EXPECT_TRUE(bwen_f32_solve_bytes(bad.data(), bad.size(),
                                   reinterpret_cast<const u8 *>(aux), 24ULL,
                                   reinterpret_cast<u8 *>(w1.data()), sw) == 0ULL,
              "hostile BWF1 bad magic rejected");
  EXPECT_TRUE(bwen_f32_solve_bytes(bwf1.data(), bwf1.size() - 8ULL,
                                   reinterpret_cast<const u8 *>(aux), 24ULL,
                                   reinterpret_cast<u8 *>(w1.data()), sw) == 0ULL,
              "hostile truncated BWF1 rejected");
  std::printf("[PASS] %-28s | bwn1=%zu B -> bwf1=%zu B (%.2fx) | ind_gap=%.2e\n",
              "c0_bwen_solver_f32", bwn1.size(), bwf1.size(),
              (f64)bwn1.size() / (f64)bwf1.size(), ind_gap);
}

void bench_real_dataset(const std::string &dir, const char *name, int reps) {
  std::string path = dir + "/" + name + ".bwn1";
  std::vector<u8> pbuf;
  if (!read_file_bytes(path, &pbuf)) {
    std::fprintf(stderr, "SKIP missing dataset: %s\n", path.c_str());
    return;
  }
  BwenProb prob;
  if (!bwen_parse_prob_bytes(pbuf.data(), pbuf.size(), &prob)) {
    std::fprintf(stderr, "FAIL parse BWN1: %s\n", path.c_str());
    ++g_failures;
    return;
  }

  f64 tol = 1e-10;
  BwenSolveCfg cfg = {tol, 15000ULL, 5u, 1u, 10u, 0u};
  u64 wlen = bwen_solver_work_bytes(prob.n, prob.p, prob.n_groups,
                                    cfg.anderson_m);
  std::vector<u8> work_f64(wlen, 0u);
  std::vector<u8> work_mix(wlen, 0u);
  BwenSolveState st_f64;
  BwenSolveState st_mix;

  /* 1. Pure f64 baseline (bwen_solver.h) */
  f64 f64_best_ms = 1e30;
  bool f64_ok = false;
  for (int r = 0; r < reps; ++r) {
    bwen_solve_init_state(&prob, work_f64.data(), wlen,
                          cfg.anderson_m, &st_f64);
    auto t0 = std::chrono::steady_clock::now();
    f64_ok = bwen_solve_core(&prob, &cfg, &st_f64);
    auto t1 = std::chrono::steady_clock::now();
    f64 ms = std::chrono::duration<f64, std::milli>(t1 - t0).count();
    if (ms < f64_best_ms) {
      f64_best_ms = ms;
    }
  }
  EXPECT_TRUE(f64_ok, name);

  /* 2. Mixed-Precision One-Shot (includes X_f32 cache build) */
  f64 mix_1s_best_ms = 1e30;
  bool mix_ok = false;
  BwenX32CertStats stats = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
  for (int r = 0; r < reps; ++r) {
    bwen_solve_init_state(&prob, work_mix.data(), wlen,
                          cfg.anderson_m, &st_mix);
    auto t0 = std::chrono::steady_clock::now();
    mix_ok = bwen_solve_mixed_f32(&prob, &cfg, &st_mix, &stats);
    auto t1 = std::chrono::steady_clock::now();
    f64 ms = std::chrono::duration<f64, std::milli>(t1 - t0).count();
    if (ms < mix_1s_best_ms) {
      mix_1s_best_ms = ms;
    }
  }
  EXPECT_TRUE(mix_ok && st_mix.cert.certified == 1ULL, name);

  /* 3. Mixed-Precision Cached (amortized X_f32 cache + solve + X_f32 cert) */
  BwenX32Cache cache;
  EXPECT_TRUE(bwen_x32_cache_alloc(prob.n, prob.p, &cache), name);
  std::vector<f64> xy_cache(prob.p, 0.0);
  EXPECT_TRUE(bwen_build_x32_cache(&prob, &cache, xy_cache.data()), name);

  f64 mix_c_best_ms = 1e30;
  for (int r = 0; r < reps; ++r) {
    bwen_solve_init_state(&prob, work_mix.data(), wlen,
                          cfg.anderson_m, &st_mix);
    std::memcpy(st_mix.v_r, xy_cache.data(), prob.p * sizeof(f64));
    auto t0 = std::chrono::steady_clock::now();
    bool ok_c = bwen_solve_mixed_f32_cached(&prob, &cache, &cfg, &st_mix,
                                            true, &stats);
    auto t1 = std::chrono::steady_clock::now();
    EXPECT_TRUE(ok_c, name);
    f64 ms = std::chrono::duration<f64, std::milli>(t1 - t0).count();
    if (ms < mix_c_best_ms) {
      mix_c_best_ms = ms;
    }
  }

  /* 4. Standalone checker comparison: bwen_check_cert_validated vs _x32 */
  BwenCertOut c64_out;
  BwenCertOut c32_out;
  std::vector<f64> w2n(2ULL * prob.n, 0.0);
  f64 cert64_ms = 1e30;
  f64 cert32_ms = 1e30;
  for (int r = 0; r < reps; ++r) {
    auto t0 = std::chrono::steady_clock::now();
    bwen_check_cert_validated(&prob, st_mix.beta, st_mix.theta, tol,
                              w2n.data(), &c64_out);
    auto t1 = std::chrono::steady_clock::now();
    f64 ms = std::chrono::duration<f64, std::milli>(t1 - t0).count();
    if (ms < cert64_ms) {
      cert64_ms = ms;
    }

    auto t2 = std::chrono::steady_clock::now();
    bwen_check_cert_x32(&prob, &cache, st_mix.beta, st_mix.theta, tol,
                        w2n.data(), &c32_out, &stats);
    auto t3 = std::chrono::steady_clock::now();
    f64 ms32 = std::chrono::duration<f64, std::milli>(t3 - t2).count();
    if (ms32 < cert32_ms) {
      cert32_ms = ms32;
    }
  }
  bwen_x32_cache_free(&cache);

  /* 5. Independent verification via bwen_check_bytes (flags = 1) */
  f64 ind_gap = 0.0;
  u64 ind_err = 0ULL;
  bool ind_ok = independent_check_bytes(pbuf, st_mix.beta, st_mix.theta,
                                        prob.n, prob.p, tol,
                                        &ind_gap, &ind_err);
  EXPECT_TRUE(ind_ok && ind_gap <= tol, name);

  f64 inact_pass = (stats.inactive_cols > 0ULL)
                       ? 100.0 * (f64)stats.f32_certified_inactive_cols /
                             (f64)stats.inactive_cols
                       : 100.0;
  f64 sp_1s = f64_best_ms / mix_1s_best_ms;
  f64 sp_c = f64_best_ms / mix_c_best_ms;
  f64 sp_cert = cert64_ms / cert32_ms;

  std::printf(
      "%-22s | %4llu x %4llu | %7.2f | %7.2f (%4.2fx) | %7.2f (%4.2fx) | "
      "%5.2f/%5.2f (%4.1fx) | %6.2f%% | %.2e\n",
      name, (unsigned long long)prob.n, (unsigned long long)prob.p,
      f64_best_ms, mix_1s_best_ms, sp_1s, mix_c_best_ms, sp_c,
      cert64_ms, cert32_ms, sp_cert, inact_pass, ind_gap);
}

}  // namespace

int main(int argc, char **argv) {
  int reps = 3;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--quick") == 0) {
      reps = 1;
    }
  }

  std::printf("=== Mixed-Precision Unit Tests ===\n");
  test_extreme_scale_pow2(1e100, "extreme_scale_1e100");
  test_extreme_scale_pow2(1e-100, "extreme_scale_1e-100");
  test_asymmetric_lambda_fallback();
  test_tight_box();
  test_tier2_group_sgl();
  test_tier2_elitist_argmax_pruning();
  test_rf1_mixed_prec_regressions();
  test_c0_bwen_solver_f32();

  std::printf("\n=== Real .bwn1 Dataset Benchmark (tol=1e-10, reps=%d) ===\n",
              reps);
  std::printf(
      "%-22s | %11s | %7s | %15s | %15s | %19s | %7s | %s\n",
      "Dataset", "n x p", "f64 ms", "mix1s ms (spd)", "mixC ms (spd)",
      "cert64/32 (spd)", "f32 in%", "ind gap_hi");
  std::printf(
      "------------------------------------------------------------------------"
      "---------------------------------------------------\n");

  const std::string real_dir =
      "/usr/local/google/home/andreser/.gemini/jetski/brain/"
      "986b5e19-3115-4852-bcef-9ed4110ae792/scratch/bench_suite/datasets/real";
  const char *datasets[] = {
      "gisette_1k_r0p10",
      "gisette_1k_r0p01",
      "madelon_r0p10",
      "madelon_r0p01",
      "leukemia_r0p10",
      "leukemia_r0p01",
      "duke_r0p01",
      "rcv1_1kx5k_r0p10",
      "cpusmall_poly2_r0p01",
  };
  for (const char *ds : datasets) {
    bench_real_dataset(real_dir, ds, reps);
  }

  if (g_failures != 0) {
    std::fprintf(stderr, "\nFAILED with %d errors!\n", g_failures);
    return 1;
  }
  std::printf("\nALL TESTS & BENCHMARKS PASSED (0 failures).\n");
  return 0;
}
