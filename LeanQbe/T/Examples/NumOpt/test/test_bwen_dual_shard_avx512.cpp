/*
 * test_bwen_dual_shard_avx512.cpp - ASan + UBSan + -Werror parity, multi-core,
 * hostile tampered-shard rejection, and v8f64 tests for bwen_dual_shard_avx512.h.
 *
 * Compile & run (sanitized):
 *   g++ -std=c++17 -O2 -march=native -Wall -Wextra -Werror \
 *       -fsanitize=address,undefined -pthread \
 *       -I../Interval -I../Src/c0 -I../Src/Stage1Untrusted/c0 -I../../../Frontend/C0 \
 *       test_bwen_dual_shard.cpp -o /tmp/test_bwen_dual_shard && /tmp/test_bwen_dual_shard
 */

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#include "bwen_checker.h"
#define BWEN_DS_FORCE_V8 1
#include "bwen_dual_shard_avx512.h"
#include "bwen_solver.h"
#include "bwen_verified_solver.h"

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

struct TestProb {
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

  void init_basic(u64 n_, u64 p_, u64 seed) {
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
    u64 k = (p < 8ULL) ? p : (p / 16ULL);
    if (k == 0ULL) { k = 1ULL; }
    if (k > 24ULL) { k = 24ULL; }
    for (u64 j = 0; j < k; ++j) {
      f64 coeff = ((j & 1ULL) == 0ULL ? 1.5 : -1.2);
      for (u64 i = 0; i < n; ++i) {
        y[i] += X[j * n + i] * coeff;
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] += 0.1 * rng.normal() * inv_sn;
    }
  }

  f64 max_xty() const {
    f64 m = 0.0;
    for (u64 j = 0; j < p; ++j) {
      f64 v = 0.0;
      for (u64 i = 0; i < n; ++i) { v += X[j * n + i] * y[i]; }
      if (std::fabs(v) > m) { m = std::fabs(v); }
    }
    return m;
  }

  void set_groups(const std::vector<u32> &ptrs, const std::vector<u32> &kinds,
                  const std::vector<f64> &ws) {
    n_groups = kinds.size();
    group_ptr = ptrs;
    group_kind = kinds;
    group_w = ws;
  }

  void set_uniform_groups(u64 ng, u32 kind, f64 weight) {
    n_groups = ng;
    group_ptr.resize(ng + 1);
    group_kind.assign(ng, kind);
    group_w.assign(ng, weight);
    for (u64 g = 0; g <= ng; ++g) {
      group_ptr[g] = (u32)((g * p) / ng);
    }
  }

  std::vector<u8> pack_bytes() const {
    u64 total = bwen_ds_prob_bytes_size(n, p, n_groups);
    std::vector<u8> buf(total, 0u);
    bwen_ds_wr_u64(buf.data(), 0ULL, BWEN_DS_WIRE_MAGIC);
    bwen_ds_wr_u64(buf.data(), 8ULL, BWEN_DS_WIRE_VERSION);
    bwen_ds_wr_u64(buf.data(), 16ULL, n);
    bwen_ds_wr_u64(buf.data(), 24ULL, p);
    bwen_ds_wr_u64(buf.data(), 32ULL, n_groups);
    bwen_ds_wr_u64(buf.data(), 40ULL, 0ULL);
    bwen_ds_wr_u64(buf.data(), 48ULL, 0ULL);
    bwen_ds_wr_u64(buf.data(), 56ULL, total);

    u64 off = BWEN_DS_WIRE_HDR_BYTES;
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
      std::memcpy(buf.data() + off, group_ptr.data(), (n_groups + 1ULL) * sizeof(u32));
      off += bwen_ds_align8((n_groups + 1ULL) * sizeof(u32));
      std::memcpy(buf.data() + off, group_kind.data(), n_groups * sizeof(u32));
      off += bwen_ds_align8(n_groups * sizeof(u32));
      put_f64(group_w);
    }
    return buf;
  }
};

struct Stage1Solution {
  std::vector<f64> beta;
  std::vector<f64> theta;
  f64 D_lo = iv_ninf();
  f64 P_hi = iv_pinf();
  f64 gap_hi = iv_pinf();
  u64 screened = 0;
  bool ok = false;
};

Stage1Solution solve_stage1(const std::vector<u8> &prob_buf, u64 n, u64 p, u64 ng, f64 tol) {
  Stage1Solution sol;
  std::vector<u8> aux(24ULL, 0u);
  bwen_wr_f64(aux.data(), 0ULL, tol);
  bwen_wr_u64(aux.data(), 8ULL, 10000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL);
  u64 wlen = bwen_solver_work_bytes(n, p, ng, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 rc = bwen_solve_and_check_bytes(prob_buf.data(), prob_buf.size(),
                                      aux.data(), aux.size(),
                                      work.data(), work.size());
  sol.ok = (rc == 1ULL);
  sol.D_lo = bwen_rd_f64(work.data(), 8ULL);
  sol.P_hi = bwen_rd_f64(work.data(), 16ULL);
  sol.gap_hi = bwen_rd_f64(work.data(), 24ULL);
  sol.screened = bwen_rd_u64(work.data(), 40ULL);
  sol.beta.resize(p);
  sol.theta.resize(n);
  std::memcpy(sol.beta.data(), work.data() + BWEN_OUT_HDR_BYTES, p * 8ULL);
  std::memcpy(sol.theta.data(), work.data() + BWEN_OUT_HDR_BYTES + p * 8ULL, n * 8ULL);
  return sol;
}

std::vector<u8> pack_cert_buf(f64 tol, u64 flags, const std::vector<f64> &beta,
                              const std::vector<f64> &theta) {
  std::vector<u8> buf(16ULL + (beta.size() + theta.size()) * 8ULL, 0u);
  bwen_ds_wr_f64(buf.data(), 0ULL, tol);
  bwen_ds_wr_u64(buf.data(), 8ULL, flags);
  std::memcpy(buf.data() + 16ULL, beta.data(), beta.size() * 8ULL);
  std::memcpy(buf.data() + 16ULL + beta.size() * 8ULL, theta.data(), theta.size() * 8ULL);
  return buf;
}

std::vector<u8> pack_worker_req(u64 s0, u64 s1, u64 flags, f64 rad_hi,
                                const std::vector<f64> &beta,
                                const std::vector<f64> &theta) {
  std::vector<u8> buf(BWEN_DS_REQ_HDR_BYTES + (beta.size() + theta.size()) * 8ULL, 0u);
  bwen_ds_wr_u64(buf.data(), 0ULL, s0);
  bwen_ds_wr_u64(buf.data(), 8ULL, s1);
  bwen_ds_wr_u64(buf.data(), 16ULL, flags);
  bwen_ds_wr_f64(buf.data(), 24ULL, rad_hi);
  std::memcpy(buf.data() + BWEN_DS_REQ_HDR_BYTES, beta.data(), beta.size() * 8ULL);
  std::memcpy(buf.data() + BWEN_DS_REQ_HDR_BYTES + beta.size() * 8ULL,
              theta.data(), theta.size() * 8ULL);
  return buf;
}

std::vector<u8> pack_reduce_req(f64 tol, u64 mode_flag,
                                const std::vector<std::vector<u8>> &shard_hdrs,
                                const std::vector<f64> &beta,
                                const std::vector<f64> &theta) {
  u64 ns = shard_hdrs.size();
  u64 sh_bytes = ns * BWEN_DS_SHARD_HDR_BYTES;
  std::vector<u8> buf(BWEN_DS_RED_HDR_BYTES + sh_bytes + (beta.size() + theta.size()) * 8ULL, 0u);
  bwen_ds_wr_f64(buf.data(), 0ULL, tol);
  bwen_ds_wr_u64(buf.data(), 8ULL, ns);
  bwen_ds_wr_u64(buf.data(), 16ULL, mode_flag);
  for (u64 t = 0; t < ns; ++t) {
    std::memcpy(buf.data() + BWEN_DS_RED_HDR_BYTES + t * BWEN_DS_SHARD_HDR_BYTES,
                shard_hdrs[t].data(), BWEN_DS_SHARD_HDR_BYTES);
  }
  std::memcpy(buf.data() + BWEN_DS_RED_HDR_BYTES + sh_bytes, beta.data(), beta.size() * 8ULL);
  std::memcpy(buf.data() + BWEN_DS_RED_HDR_BYTES + sh_bytes + beta.size() * 8ULL,
              theta.data(), theta.size() * 8ULL);
  return buf;
}

bool run_multicore_check(const std::vector<u8> &prob_buf, u64 n, u64 p, u64 ng,
                         f64 tol, u64 n_threads, u64 mode_flag, u64 extra_flags, f64 rad_hi,
                         const std::vector<f64> &beta, const std::vector<f64> &theta,
                         std::vector<u8> &red_work_out) {
  u64 target_n = (mode_flag == BWEN_DS_FLAG_COL_MODE) ? p : ((ng == 0ULL) ? 1ULL : ng);
  u64 T = (n_threads > target_n) ? target_n : n_threads;
  if (T == 0ULL) { T = 1ULL; }

  std::vector<std::vector<u8>> shard_hdrs(T, std::vector<u8>(BWEN_DS_SHARD_HDR_BYTES, 0u));
  std::vector<u64> rcs(T, 0ULL);
  std::vector<std::thread> threads;
  threads.reserve(T);

  for (u64 t = 0; t < T; ++t) {
    u64 s0 = (t * target_n) / T;
    u64 s1 = ((t + 1ULL) * target_n) / T;
    threads.emplace_back([&, t, s0, s1]() {
      auto req = pack_worker_req(s0, s1, mode_flag | extra_flags, rad_hi, beta, theta);
      u64 wlen = bwen_dual_shard_worker_work_bytes(p, mode_flag | extra_flags);
      std::vector<u8> work(wlen, 0u);
      rcs[t] = bwen_dual_shard_v8_worker_bytes(prob_buf.data(), prob_buf.size(),
                                            req.data(), req.size(),
                                            work.data(), work.size());
      std::memcpy(shard_hdrs[t].data(), work.data(), BWEN_DS_SHARD_HDR_BYTES);
    });
  }
  for (auto &th : threads) { th.join(); }
  for (u64 t = 0; t < T; ++t) {
    if (rcs[t] != 1ULL) { return false; }
  }

  auto red_req = pack_reduce_req(tol, mode_flag, shard_hdrs, beta, theta);
  red_work_out.assign(bwen_dual_shard_reduce_work_bytes(n), 0u);
  u64 rrc = bwen_dual_shard_v8_reduce_bytes(prob_buf.data(), prob_buf.size(),
                                         red_req.data(), red_req.size(),
                                         red_work_out.data(), red_work_out.size());
  return rrc == 1ULL;
}

void test_iv_dot4_and_norm_edge_cases() {
  u64 lens[] = {0, 1, 2, 3, 4, 5, 7, 8, 13, 64, 127, 128, 257};
  Rng rng(42ULL);
  for (u64 n : lens) {
    std::vector<f64> X(4ULL * (n == 0 ? 1 : n), 0.0);
    std::vector<f64> th(n == 0 ? 1 : n, 0.0);
    for (u64 i = 0; i < n; ++i) { th[i] = rng.normal(); }
    for (u64 k = 0; k < 4ULL; ++k) {
      for (u64 i = 0; i < n; ++i) { X[k * n + i] = rng.normal(); }
    }
    f64 s4[4] = {0}, a2_4[4] = {0};
    bool ok = iv_dot4_and_norm_f64_v8(X.data(), th.data(), n, s4, a2_4);
    EXPECT(ok, "iv_dot4_and_norm_f64 failed on finite input");
    for (u64 k = 0; k < 4ULL; ++k) {
      f64 lo = 0.0, hi = 0.0, nlo = 0.0, nhi = 0.0;
      EXPECT(iv_dot_f64(X.data() + k * n, th.data(), n, &lo, &hi), "iv_dot_f64");
      EXPECT(iv_norm2_sq_f64(X.data() + k * n, n, &nlo, &nhi), "iv_norm2_sq_f64");
      EXPECT(a2_4[k] >= 0.0, "a2_4 non-negative");
      EXPECT(std::fabs(s4[k] - 0.5 * (lo + hi)) <= 1e-10 * (1.0 + std::fabs(hi)), "dot accuracy");
      EXPECT(std::fabs(a2_4[k] - 0.5 * (nlo + nhi)) <= 1e-10 * (1.0 + nhi), "norm accuracy");
    }
  }
  /* Inject NaN into each of the 4 columns and into theta */
  u64 n = 19ULL;
  std::vector<f64> X(4ULL * n, 1.0), th(n, 1.0);
  f64 s4[4], a2_4[4];
  for (u64 k = 0; k < 4ULL; ++k) {
    for (u64 pos : {0ULL, 3ULL, 15ULL, 18ULL}) {
      X[k * n + pos] = iv_qnan();
      EXPECT(!iv_dot4_and_norm_f64_v8(X.data(), th.data(), n, s4, a2_4), "NaN col rejected");
      X[k * n + pos] = iv_pinf();
      EXPECT(!iv_dot4_and_norm_f64_v8(X.data(), th.data(), n, s4, a2_4), "Inf col rejected");
      X[k * n + pos] = 1.0;
    }
  }
  th[17] = iv_qnan();
  EXPECT(!iv_dot4_and_norm_f64_v8(X.data(), th.data(), n, s4, a2_4), "NaN theta rejected");
  th[17] = 1.0;
  EXPECT(!iv_dot4_and_norm_f64_v8(X.data(), th.data(), IV64_DOT_MAX_N, s4, a2_4),
         "huge n rejected");
}

void verify_problem_all_modes(const TestProb &tp, f64 tol, bool expect_screen_match) {
  auto prob_buf = tp.pack_bytes();
  auto sol = solve_stage1(prob_buf, tp.n, tp.p, tp.n_groups, tol);
  EXPECT(sol.ok, "Stage-1 solve succeeded");

  /* Reference bwen_check_bytes (flags = 1) */
  auto cert1 = pack_cert_buf(tol, 1ULL, sol.beta, sol.theta);
  std::vector<u8> ref_work(bwen_check_work_bytes(tp.n), 0u);
  u64 ref_rc = bwen_check_bytes(prob_buf.data(), prob_buf.size(),
                                cert1.data(), cert1.size(),
                                ref_work.data(), ref_work.size());
  EXPECT(ref_rc == 1ULL, "bwen_check_bytes certified");

  /* Single-call fused checker (flags = 1: no screen) */
  std::vector<u8> s1_work(bwen_dual_shard_single_work_bytes(tp.n, tp.p, 1ULL), 0u);
  u64 s1_rc = bwen_dual_shard_v8_check_single_bytes(prob_buf.data(), prob_buf.size(),
                                                 cert1.data(), cert1.size(),
                                                 s1_work.data(), s1_work.size());
  EXPECT(s1_rc == 1ULL, "single_bytes (f=1) certified");
  f64 s1_dlo = bwen_ds_rd_f64(s1_work.data(), 8ULL);
  f64 s1_phi = bwen_ds_rd_f64(s1_work.data(), 16ULL);
  f64 s1_gap = bwen_ds_rd_f64(s1_work.data(), 24ULL);
  EXPECT(s1_dlo <= s1_phi && s1_gap >= 0.0 && s1_gap <= tol, "single_bytes (f=1) bounds valid");

  /* Single-call fused checker (flags = 3: with zero-extra-X-read cached screening!) */
  auto cert3 = pack_cert_buf(tol, 3ULL, sol.beta, sol.theta);
  std::vector<u8> s3_work(bwen_dual_shard_single_work_bytes(tp.n, tp.p, 3ULL), 0u);
  u64 s3_rc = bwen_dual_shard_v8_check_single_bytes(prob_buf.data(), prob_buf.size(),
                                                 cert3.data(), cert3.size(),
                                                 s3_work.data(), s3_work.size());
  EXPECT(s3_rc == 1ULL, "single_bytes (f=3) certified");
  EXPECT(bwen_ds_rd_u64(s3_work.data(), 8ULL) == bwen_ds_rd_u64(s1_work.data(), 8ULL),
         "f=1 and f=3 D_lo bit-identical");
  EXPECT(bwen_ds_rd_u64(s3_work.data(), 16ULL) == bwen_ds_rd_u64(s1_work.data(), 16ULL),
         "f=1 and f=3 P_hi bit-identical");
  u64 s3_scr = bwen_ds_rd_u64(s3_work.data(), 40ULL);
  if (expect_screen_match) {
    /* Compare directly against ground-truth bwen_cert_screen on the exact same (beta, theta) */
    BwenProb prob_ref{};
    BwenCertOut out_ref{};
    EXPECT(bwen_parse_prob_bytes(prob_buf.data(), prob_buf.size(), &prob_ref), "parse ref prob");
    std::vector<f64> w2n(2ULL * tp.n, 0.0);
    EXPECT(bwen_check_cert(&prob_ref, sol.beta.data(), sol.theta.data(), tol,
                           w2n.data(), &out_ref), "ref check_cert");
    std::vector<f64> cnorm(tp.p, 0.0);
    for (u64 j = 0; j < tp.p; ++j) {
      f64 lo = 0.0, hi = 0.0;
      EXPECT(iv_norm2_sq_f64(prob_ref.X + j * tp.n, tp.n, &lo, &hi), "ref norm");
      cnorm[j] = f64_sqrt_hi(hi);
    }
    std::vector<u8> ref_scr(tp.p, BWEN_SCREEN_ACTIVE);
    u64 vscr = bwen_cert_screen(&prob_ref, sol.theta.data(), cnorm.data(),
                                ref_scr.data(), &out_ref);
    /* Cached screening uses identical formulas (CS dot radius differs by <= 1e-12) */
    u64 diff = (s3_scr >= vscr) ? (s3_scr - vscr) : (vscr - s3_scr);
    EXPECT(diff <= 2ULL, "cached screening matches bwen_cert_screen");
  }

  /* Multi-core sharded check across T = 1, 2, 4, 8 threads */
  u64 mode = (tp.n_groups == 0ULL) ? BWEN_DS_FLAG_COL_MODE : 0ULL;
  for (u64 T : {1ULL, 2ULL, 4ULL, 8ULL}) {
    std::vector<u8> rwork;
    bool ok_mc = run_multicore_check(prob_buf, tp.n, tp.p, tp.n_groups, tol, T, mode,
                                     0ULL, iv_pinf(), sol.beta, sol.theta, rwork);
    EXPECT(ok_mc, "multi-core sharded check certified");
    f64 rd_gap = bwen_ds_rd_f64(rwork.data(), 24ULL);
    EXPECT(rd_gap >= 0.0 && rd_gap <= tol, "multi-core gap_hi <= tol");
  }

  /* Also test inline worker screening in col-shard mode when rad_hi is passed */
  if (tp.n_groups == 0ULL) {
    f64 rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, s1_gap));
    std::vector<u8> rwork;
    bool ok_scr = run_multicore_check(prob_buf, tp.n, tp.p, 0ULL, tol, 4ULL,
                                      BWEN_DS_FLAG_COL_MODE, BWEN_DS_FLAG_SCREEN, rad_hi,
                                      sol.beta, sol.theta, rwork);
    EXPECT(ok_scr, "multi-core inline worker screening certified");
    u64 mc_scr = bwen_ds_rd_u64(rwork.data(), 40ULL);
    EXPECT(mc_scr == s3_scr, "multi-core inline screening count == single cached screening count");
  }
}

void test_tier1_lasso_odd_dims() {
  TestProb tp;
  tp.init_basic(53ULL, 203ULL, 101ULL); /* non-multiples of 4 for both n and p */
  f64 lam = 0.15 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);
  verify_problem_all_modes(tp, 1e-10, true);
}

void test_tier1_enet_box_weighted() {
  TestProb tp;
  tp.init_basic(81ULL, 197ULL, 202ULL);
  f64 lam = 0.08 * tp.max_xty();
  for (u64 j = 0; j < tp.p; ++j) {
    tp.lam_pos[j] = lam * (0.7 + 0.05 * (f64)(j % 7ULL));
    tp.lam_neg[j] = lam * (1.2 - 0.04 * (f64)(j % 5ULL));
    tp.rho[j] = (j % 3ULL == 0ULL) ? 0.05 : 0.0;
    if (j % 4ULL == 0ULL) { tp.lo[j] = 0.0; tp.hi[j] = 1.5; }
    else if (j % 4ULL == 1ULL) { tp.lo[j] = -0.8; tp.hi[j] = 0.8; }
    else if (j % 4ULL == 2ULL) { tp.lo[j] = 0.0; tp.hi[j] = 0.0; } /* fixed zero */
  }
  verify_problem_all_modes(tp, 1e-10, true);
}

void test_tier2_elitist_pure_and_general() {
  /* Pure Elitist with varied group sizes (1, 3, 4, 5, 10) */
  TestProb tp;
  tp.init_basic(65ULL, 93ULL, 303ULL);
  f64 lam = 0.05 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);
  std::vector<u32> ptrs = {0, 1, 4, 8, 13, 23, 33, 47, 60, 75, 93};
  std::vector<u32> kinds(10, BWEN_DS_KIND_ELITIST);
  std::vector<f64> ws(10, 0.08 * tp.max_xty());
  tp.set_groups(ptrs, kinds, ws);
  verify_problem_all_modes(tp, 1e-10, true);

  /* General Elitist (rho > 0 + finite box) */
  for (u64 j = 0; j < tp.p; ++j) {
    tp.rho[j] = 0.03;
    tp.lo[j] = -2.0;
    tp.hi[j] = 2.0;
  }
  verify_problem_all_modes(tp, 1e-10, true);
}

void test_tier2_sgl_pure_and_general() {
  /* Pure Group-SGL */
  TestProb tp;
  tp.init_basic(70ULL, 120ULL, 404ULL);
  f64 m = tp.max_xty();
  tp.lam_pos.assign(tp.p, 0.06 * m);
  tp.lam_neg.assign(tp.p, 0.06 * m);
  tp.set_uniform_groups(15ULL, BWEN_DS_KIND_GROUP_SGL, 0.25 * m);
  verify_problem_all_modes(tp, 1e-10, true);

  /* General Group-SGL (rho > 0 + box, with BOTH nonzero and zero beta_g groups!) */
  for (u64 j = 0; j < tp.p; ++j) {
    tp.rho[j] = 0.02;
    tp.lo[j] = -3.0;
    tp.hi[j] = 3.0;
  }
  verify_problem_all_modes(tp, 1e-10, true);
}

void test_tier2_mixed_kinds() {
  TestProb tp;
  tp.init_basic(60ULL, 80ULL, 505ULL);
  f64 m = tp.max_xty();
  tp.lam_pos.assign(tp.p, 0.1 * m);
  tp.lam_neg.assign(tp.p, 0.1 * m);
  std::vector<u32> ptrs = {0, 10, 20, 30, 40, 50, 60, 70, 80};
  std::vector<u32> kinds = {
    BWEN_DS_KIND_BWEN, BWEN_DS_KIND_ELITIST, BWEN_DS_KIND_GROUP_SGL, BWEN_DS_KIND_BWEN,
    BWEN_DS_KIND_ELITIST, BWEN_DS_KIND_GROUP_SGL, BWEN_DS_KIND_ELITIST, BWEN_DS_KIND_GROUP_SGL
  };
  std::vector<f64> ws = {0.0, 0.06 * m, 0.2 * m, 0.0, 0.05 * m, 0.25 * m, 0.0, 0.0};
  tp.set_groups(ptrs, kinds, ws);
  verify_problem_all_modes(tp, 1e-10, true);
}

void test_hostile_tampered_shards() {
  TestProb tp;
  tp.init_basic(45ULL, 61ULL, 606ULL);
  f64 lam = 0.15 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);
  auto prob_buf = tp.pack_bytes();
  auto sol = solve_stage1(prob_buf, tp.n, tp.p, 0ULL, 1e-10);
  EXPECT(sol.ok, "base solve ok");

  /* Produce 4 valid worker headers */
  const u64 T = 4ULL;
  std::vector<std::vector<u8>> hdrs(T, std::vector<u8>(BWEN_DS_SHARD_HDR_BYTES, 0u));
  for (u64 t = 0; t < T; ++t) {
    u64 s0 = (t * tp.p) / T;
    u64 s1 = ((t + 1ULL) * tp.p) / T;
    auto req = pack_worker_req(s0, s1, BWEN_DS_FLAG_COL_MODE, iv_pinf(), sol.beta, sol.theta);
    std::vector<u8> work(bwen_dual_shard_worker_work_bytes(tp.p, BWEN_DS_FLAG_COL_MODE), 0u);
    u64 rc = bwen_dual_shard_v8_worker_bytes(prob_buf.data(), prob_buf.size(),
                                          req.data(), req.size(), work.data(), work.size());
    EXPECT(rc == 1ULL, "valid worker ok");
    std::memcpy(hdrs[t].data(), work.data(), BWEN_DS_SHARD_HDR_BYTES);
  }

  auto try_reduce = [&](const std::vector<std::vector<u8>> &hs, f64 tol, u64 mode) -> u64 {
    auto rreq = pack_reduce_req(tol, mode, hs, sol.beta, sol.theta);
    std::vector<u8> rwork(bwen_dual_shard_reduce_work_bytes(tp.n), 0u);
    return bwen_dual_shard_v8_reduce_bytes(prob_buf.data(), prob_buf.size(),
                                        rreq.data(), rreq.size(),
                                        rwork.data(), rwork.size());
  };

  /* Baseline valid */
  EXPECT(try_reduce(hdrs, 1e-10, BWEN_DS_FLAG_COL_MODE) == 1ULL, "baseline reduce passes");

  /* 1. Gap between shard 1 and shard 2 */
  {
    auto bad = hdrs;
    u64 s0 = bwen_ds_rd_u64(bad[2].data(), 8ULL);
    bwen_ds_wr_u64(bad[2].data(), 8ULL, s0 + 1ULL);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "gap rejected");
  }
  /* 2. Overlap between shard 1 and shard 2 */
  {
    auto bad = hdrs;
    u64 s0 = bwen_ds_rd_u64(bad[2].data(), 8ULL);
    bwen_ds_wr_u64(bad[2].data(), 8ULL, s0 - 1ULL);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "overlap rejected");
  }
  /* 3. Missing prefix (starts at 1) */
  {
    auto bad = hdrs;
    bwen_ds_wr_u64(bad[0].data(), 8ULL, 1ULL);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "missing prefix rejected");
  }
  /* 4. Missing tail (ends at p-1) */
  {
    auto bad = hdrs;
    bwen_ds_wr_u64(bad[T - 1].data(), 16ULL, tp.p - 1ULL);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "missing tail rejected");
  }
  /* 5. Empty shard (s0 == s1) */
  {
    auto bad = hdrs;
    u64 s0 = bwen_ds_rd_u64(bad[1].data(), 8ULL);
    bwen_ds_wr_u64(bad[1].data(), 16ULL, s0);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "empty shard rejected");
  }
  /* 6. Status == 0 on one worker */
  {
    auto bad = hdrs;
    bwen_ds_wr_u64(bad[1].data(), 0ULL, 0ULL);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "failed worker rejected");
  }
  /* 7. Mode mismatch */
  {
    auto bad = hdrs;
    bwen_ds_wr_u64(bad[0].data(), 24ULL, 0ULL);
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "mode mismatch rejected");
  }
  /* 8. NaN / +Inf in partial_conj_hi or partial_reg_hi */
  {
    auto bad = hdrs;
    bwen_ds_wr_f64(bad[2].data(), 32ULL, iv_qnan());
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "NaN conj rejected");
    bwen_ds_wr_f64(bad[2].data(), 32ULL, iv_pinf());
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "Inf conj rejected");
    bad = hdrs;
    bwen_ds_wr_f64(bad[2].data(), 40ULL, iv_qnan());
    EXPECT(try_reduce(bad, 1e-10, BWEN_DS_FLAG_COL_MODE) == 0ULL, "NaN reg rejected");
  }
  /* 9. Poisoned NaN inside X[:, j] caught by worker AND single-call (both vec4 & tail col!) */
  for (u64 bad_col : {0ULL, 3ULL, 30ULL, 60ULL}) {
    auto bad_prob = prob_buf;
    u64 off_x = BWEN_DS_WIRE_HDR_BYTES + (bad_col * tp.n + (tp.n - 1ULL)) * 8ULL;
    bwen_ds_wr_f64(bad_prob.data(), off_x, iv_qnan());

    auto cert1 = pack_cert_buf(1e-10, 1ULL, sol.beta, sol.theta);
    std::vector<u8> sw(bwen_dual_shard_single_work_bytes(tp.n, tp.p, 1ULL), 0u);
    EXPECT(bwen_dual_shard_v8_check_single_bytes(bad_prob.data(), bad_prob.size(),
                                              cert1.data(), cert1.size(),
                                              sw.data(), sw.size()) == 0ULL,
           "single rejects NaN in X");

    std::vector<u8> rw;
    EXPECT(!run_multicore_check(bad_prob, tp.n, tp.p, 0ULL, 1e-10, 4ULL,
                                BWEN_DS_FLAG_COL_MODE, 0ULL, iv_pinf(),
                                sol.beta, sol.theta, rw),
           "multicore rejects NaN in X");
  }
  /* 10. Out-of-box beta rejected by worker, reducer, and single-call */
  {
    TestProb tp_box = tp;
    tp_box.lo.assign(tp.p, 0.0);
    auto bp = tp_box.pack_bytes();
    auto bad_beta = sol.beta;
    bad_beta[5] = -0.25;
    auto cert1 = pack_cert_buf(1e-10, 1ULL, bad_beta, sol.theta);
    std::vector<u8> sw(bwen_dual_shard_single_work_bytes(tp.n, tp.p, 1ULL), 0u);
    EXPECT(bwen_dual_shard_v8_check_single_bytes(bp.data(), bp.size(),
                                              cert1.data(), cert1.size(),
                                              sw.data(), sw.size()) == 0ULL,
           "single rejects out-of-box beta");
    auto wreq = pack_worker_req(0ULL, tp.p, BWEN_DS_FLAG_COL_MODE, iv_pinf(), bad_beta, sol.theta);
    std::vector<u8> ww(bwen_dual_shard_worker_work_bytes(tp.p, BWEN_DS_FLAG_COL_MODE), 0u);
    EXPECT(bwen_dual_shard_v8_worker_bytes(bp.data(), bp.size(),
                                        wreq.data(), wreq.size(),
                                        ww.data(), ww.size()) == 0ULL,
           "worker rejects out-of-box beta");
  }
  /* 11. Unsatisfiable tol = 0.0 on perturbed beta rejected */
  {
    auto pert_beta = sol.beta;
    pert_beta[0] += 0.05;
    auto cert1 = pack_cert_buf(0.0, 1ULL, pert_beta, sol.theta);
    std::vector<u8> sw(bwen_dual_shard_single_work_bytes(tp.n, tp.p, 1ULL), 0u);
    EXPECT(bwen_dual_shard_v8_check_single_bytes(prob_buf.data(), prob_buf.size(),
                                              cert1.data(), cert1.size(),
                                              sw.data(), sw.size()) == 0ULL,
           "single rejects tol=0 gap");
    EXPECT(bwen_ds_rd_u64(sw.data(), 32ULL) == BWEN_DS_ERR_GAP_ABOVE_TOL,
           "err_code == GAP_ABOVE_TOL");
  }
}

void run_quick_bench() {
  std::printf("\n--- Quick Throughput Benchmark (host C++) ---\n");
  struct Shape { const char *name; u64 n; u64 p; u64 ng; u32 kind; };
  Shape shapes[] = {
    {"LASSO_500x4000", 500, 4000, 0, BWEN_DS_KIND_BWEN},
    {"LASSO_1000x5000", 1000, 5000, 0, BWEN_DS_KIND_BWEN},
    {"LASSO_2000x10000", 2000, 10000, 0, BWEN_DS_KIND_BWEN},
    {"ELITIST_500x4000", 500, 4000, 400, BWEN_DS_KIND_ELITIST},
    {"SGL_500x4000", 500, 4000, 400, BWEN_DS_KIND_GROUP_SGL},
  };
  for (const auto &sh : shapes) {
    TestProb tp;
    tp.init_basic(sh.n, sh.p, 777ULL);
    f64 m = tp.max_xty();
    tp.lam_pos.assign(sh.p, 0.15 * m);
    tp.lam_neg.assign(sh.p, 0.15 * m);
    if (sh.ng > 0ULL) {
      tp.set_uniform_groups(sh.ng, sh.kind, (sh.kind == BWEN_DS_KIND_ELITIST ? 0.05 : 0.25) * m);
    }
    auto prob_buf = tp.pack_bytes();
    auto sol = solve_stage1(prob_buf, sh.n, sh.p, sh.ng, 1e-10);
    if (!sol.ok) {
      std::fprintf(stderr, "bench %s: stage1 failed!\n", sh.name);
      std::exit(1);
    }
    auto cert1 = pack_cert_buf(1e-10, 1ULL, sol.beta, sol.theta);
    auto cert3 = pack_cert_buf(1e-10, 3ULL, sol.beta, sol.theta);

    std::vector<u8> cw(bwen_check_work_bytes(sh.n), 0u);
    std::vector<u8> sw1(bwen_dual_shard_single_work_bytes(sh.n, sh.p, 1ULL), 0u);
    std::vector<u8> sw3(bwen_dual_shard_single_work_bytes(sh.n, sh.p, 3ULL), 0u);
    std::vector<u8> vaux(24ULL + (sh.p + sh.n) * 8ULL, 0u);
    bwen_wr_f64(vaux.data(), 0ULL, 1e-10);
    bwen_wr_u64(vaux.data(), 8ULL, 100ULL);
    bwen_wr_u64(vaux.data(), 16ULL, 0ULL);
    std::memcpy(vaux.data() + 24ULL, sol.beta.data(), sh.p * 8ULL);
    std::memcpy(vaux.data() + 24ULL + sh.p * 8ULL, sol.theta.data(), sh.n * 8ULL);
    std::vector<u8> vw(bwen_vsolv_work_bytes(sh.n, sh.p, sh.ng), 0u);

    auto time_best = [&](const char *tag, auto fn, int reps) -> double {
      double best = 1e30;
      for (int r = 0; r < reps; ++r) {
        auto t0 = std::chrono::steady_clock::now();
        u64 rc = fn();
        auto t1 = std::chrono::steady_clock::now();
        if (rc != 1ULL) {
          std::fprintf(stderr, "bench %s [%s] failed (rc=%llu)!\n",
                       sh.name, tag, (unsigned long long)rc);
          std::exit(1);
        }
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        if (ms < best) { best = ms; }
      }
      return best;
    };

    double chk_ms = time_best("chk", [&]() {
      return bwen_check_bytes(prob_buf.data(), prob_buf.size(),
                              cert1.data(), cert1.size(), cw.data(), cw.size());
    }, 5);
    double vsolv_ms = time_best("vsolv", [&]() {
      return bwen_vsolv_solve_and_check_bytes(prob_buf.data(), prob_buf.size(),
                                              vaux.data(), vaux.size(), vw.data(), vw.size());
    }, 5);
    double ds1_ms = time_best("ds1", [&]() {
      return bwen_dual_shard_v8_check_single_bytes(prob_buf.data(), prob_buf.size(),
                                                cert1.data(), cert1.size(), sw1.data(), sw1.size());
    }, 5);
    double ds3_ms = time_best("ds3", [&]() {
      return bwen_dual_shard_v8_check_single_bytes(prob_buf.data(), prob_buf.size(),
                                                cert3.data(), cert3.size(), sw3.data(), sw3.size());
    }, 5);
    u64 mode = (sh.ng == 0ULL) ? BWEN_DS_FLAG_COL_MODE : 0ULL;
    std::vector<u8> rw;
    double mc8_ms = time_best("mc8", [&]() -> u64 {
      return run_multicore_check(prob_buf, sh.n, sh.p, sh.ng, 1e-10, 8ULL, mode,
                                 0ULL, iv_pinf(), sol.beta, sol.theta, rw) ? 1ULL : 0ULL;
    }, 5);

    std::printf("  %-18s: chk=%.3fms  vsolv=%.3fms  ds1T(f=1)=%.3fms "
                "(%.2fx vs chk, %.2fx vs vsolv)  "
                "ds1T(f=3)=%.3fms  ds8T=%.3fms (%.2fx vs vsolv)\n",
                sh.name, chk_ms, vsolv_ms, ds1_ms, chk_ms / ds1_ms, vsolv_ms / ds1_ms,
                ds3_ms, mc8_ms, vsolv_ms / mc8_ms);
  }
}

}  // namespace

int main(int argc, char **argv) {
  RUN_TEST(test_iv_dot4_and_norm_edge_cases);
  RUN_TEST(test_tier1_lasso_odd_dims);
  RUN_TEST(test_tier1_enet_box_weighted);
  RUN_TEST(test_tier2_elitist_pure_and_general);
  RUN_TEST(test_tier2_sgl_pure_and_general);
  RUN_TEST(test_tier2_mixed_kinds);
  RUN_TEST(test_hostile_tampered_shards);

  std::printf("\nSummary: %d passed, %d failed\n", g_pass, g_fail);
  if (g_fail != 0) { return 1; }
  if (argc > 1 && std::string(argv[1]) == "--bench") {
    run_quick_bench();
  }
  return 0;
}
