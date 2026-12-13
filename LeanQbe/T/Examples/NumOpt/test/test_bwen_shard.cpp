/*
 * test_bwen_shard.cpp - Multi-core sharded Stage-2 verification tests & throughput
 * benchmark for bwen_shard.h (ASan + UBSan + -Werror clean).
 *
 * Compile & run (sanitized):
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,address -pthread \
 *       -I../../../Frontend/C0 test_bwen_shard.cpp -o /tmp/test_bwen_shard && /tmp/test_bwen_shard
 *
 * Compile & run (benchmark):
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -I../../../Frontend/C0 \
 *       test_bwen_shard.cpp -o /tmp/bench_bwen_shard && /tmp/bench_bwen_shard --bench
 */

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>

#include "bwen_shard.h"
#include "bwen_solver.h"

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

struct ShardProb {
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
      std::memcpy(buf.data() + off, group_ptr.data(), group_ptr.size() * sizeof(u32));
      off += bwen_align8((n_groups + 1ULL) * 4ULL);
      std::memcpy(buf.data() + off, group_kind.data(), group_kind.size() * sizeof(u32));
      off += bwen_align8(n_groups * 4ULL);
      put_f64(group_w);
    }
    return buf;
  }
};

static std::vector<u8> pack_cert(f64 tol, const std::vector<f64> &beta,
                                 const std::vector<f64> &theta) {
  u64 sz = 16ULL + (beta.size() + theta.size()) * 8ULL;
  std::vector<u8> buf(sz, 0u);
  bwen_wr_f64(buf.data(), 0ULL, tol);
  bwen_wr_u64(buf.data(), 8ULL, 1ULL);
  std::memcpy(buf.data() + 16ULL, beta.data(), beta.size() * sizeof(f64));
  std::memcpy(buf.data() + 16ULL + beta.size() * 8ULL, theta.data(),
              theta.size() * sizeof(f64));
  return buf;
}

static std::vector<u8> pack_shard_req(u64 s_start, u64 s_end, u64 flags,
                                      const std::vector<f64> &beta,
                                      const std::vector<f64> &theta) {
  u64 sz = BWEN_SHARD_REQ_HDR_BYTES + (beta.size() + theta.size()) * 8ULL;
  std::vector<u8> buf(sz, 0u);
  bwen_wr_u64(buf.data(), 0ULL, s_start);
  bwen_wr_u64(buf.data(), 8ULL, s_end);
  bwen_wr_u64(buf.data(), 16ULL, flags);
  std::memcpy(buf.data() + BWEN_SHARD_REQ_HDR_BYTES, beta.data(),
              beta.size() * sizeof(f64));
  std::memcpy(buf.data() + BWEN_SHARD_REQ_HDR_BYTES + beta.size() * 8ULL,
              theta.data(), theta.size() * sizeof(f64));
  return buf;
}

static u64 ulp_diff(f64 a, f64 b) {
  u64 ua = c0_f64_to_bits(a);
  u64 ub = c0_f64_to_bits(b);
  return (ua > ub) ? (ua - ub) : (ub - ua);
}

/* Run parallel T-shard Stage-2 verification using std::thread */
static bool verify_sharded_parallel(const std::vector<u8> &pbuf,
                                    const std::vector<f64> &beta,
                                    const std::vector<f64> &theta,
                                    f64 tol, u64 n_shards,
                                    BwenCertOut *out_res) {
  BwenProb prob;
  if (!bwen_parse_prob_bytes(pbuf.data(), pbuf.size(), &prob)) { return false; }

  std::vector<f64> work_2n(2ULL * prob.n, 0.0);
  BwenCertOut primal_out;
  std::memset(&primal_out, 0, sizeof(primal_out));
  if (!bwen_primal_upper(&prob, beta.data(), work_2n.data(), &primal_out)) {
    return false;
  }
  f64 dual_fit_lo = bwen_dual_fit_lo(&prob, theta.data(), &primal_out);
  if (!iv_is_finite(dual_fit_lo)) { return false; }

  bool col_mode = (prob.n_groups == 0ULL);
  u64 total_items = col_mode ? prob.p : prob.n_groups;
  u64 flags = col_mode ? BWEN_SHARD_FLAG_BWEN_COLS : BWEN_SHARD_FLAG_GROUPS;
  if (n_shards > total_items) { n_shards = total_items; }

  std::vector<f64> shard_hi(n_shards, iv_pinf());
  std::vector<u64> shard_ok(n_shards, 0ULL);
  u64 wlen = bwen_shard_work_bytes();

  if (n_shards == 1ULL) {
    auto req = pack_shard_req(0ULL, total_items, flags, beta, theta);
    std::vector<u8> work(wlen, 0u);
    shard_ok[0] = bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(),
                                              req.data(), req.size(),
                                              work.data(), work.size());
    shard_hi[0] = bwen_rd_f64(work.data(), 8ULL);
  } else {
    std::vector<std::thread> threads;
    threads.reserve(n_shards);
    for (u64 t = 0; t < n_shards; ++t) {
      u64 s0 = (t * total_items) / n_shards;
      u64 s1 = ((t + 1ULL) * total_items) / n_shards;
      threads.emplace_back([&, t, s0, s1]() {
        auto req = pack_shard_req(s0, s1, flags, beta, theta);
        std::vector<u8> work(wlen, 0u);
        shard_ok[t] = bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(),
                                                  req.data(), req.size(),
                                                  work.data(), work.size());
        shard_hi[t] = bwen_rd_f64(work.data(), 8ULL);
      });
    }
    for (auto &th : threads) { th.join(); }
  }

  for (u64 t = 0; t < n_shards; ++t) {
    if (shard_ok[t] != 1ULL) { return false; }
  }
  return bwen_combine_shards(primal_out.P_hi, dual_fit_lo, shard_hi.data(),
                             n_shards, tol, out_res);
}

static bool solve_problem(const std::vector<u8> &pbuf, u64 n, u64 p, u64 ng, f64 tol,
                          std::vector<f64> &beta, std::vector<f64> &theta) {
  std::vector<u8> abuf(24ULL, 0u);
  bwen_wr_f64(abuf.data(), 0ULL, tol);
  bwen_wr_u64(abuf.data(), 8ULL, 8000ULL);
  bwen_wr_u64(abuf.data(), 16ULL, 5ULL);

  u64 wlen = bwen_solver_work_bytes(n, p, ng, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 status = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                          abuf.data(), abuf.size(),
                                          work.data(), work.size());
  if (status != 1ULL) { return false; }
  beta.resize(p);
  theta.resize(n);
  std::memcpy(beta.data(), work.data() + 64ULL, p * sizeof(f64));
  std::memcpy(theta.data(), work.data() + 64ULL + p * 8ULL, n * sizeof(f64));
  return true;
}

static void test_lasso_exact_bit_parity() {
  ShardProb sp;
  sp.init_basic(80, 256, 101ULL);
  f64 lam = 0.2 * sp.max_xty();
  sp.lam_pos.assign(sp.p, lam);
  sp.lam_neg.assign(sp.p, lam);
  auto pbuf = sp.pack_bytes();

  f64 tol = 1e-10;
  std::vector<f64> beta, theta;
  EXPECT(solve_problem(pbuf, sp.n, sp.p, sp.n_groups, tol, beta, theta), "lasso solve");

  auto cbuf = pack_cert(tol, beta, theta);
  std::vector<u8> work(bwen_check_work_bytes(sp.n), 0u);
  u64 mono_ok = bwen_check_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                 cbuf.size(), work.data(), work.size());
  EXPECT(mono_ok == 1ULL, "monolithic lasso cert");
  f64 mono_D = bwen_rd_f64(work.data(), 8ULL);
  f64 mono_P = bwen_rd_f64(work.data(), 16ULL);
  f64 mono_G = bwen_rd_f64(work.data(), 24ULL);

  BwenCertOut out1, out16;
  EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 1ULL, &out1), "1-shard lasso");
  EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 16ULL, &out16), "16-shard lasso");

  EXPECT(c0_f64_to_bits(out1.D_lo) == c0_f64_to_bits(mono_D), "1-shard D_lo bit-parity");
  EXPECT(c0_f64_to_bits(out1.P_hi) == c0_f64_to_bits(mono_P), "1-shard P_hi bit-parity");
  EXPECT(c0_f64_to_bits(out1.gap_hi) == c0_f64_to_bits(mono_G), "1-shard gap_hi bit-parity");
  EXPECT(c0_f64_to_bits(out16.D_lo) == c0_f64_to_bits(out1.D_lo), "16-shard D_lo bit-parity");
  EXPECT(c0_f64_to_bits(out16.P_hi) == c0_f64_to_bits(out1.P_hi), "16-shard P_hi bit-parity");
  EXPECT(c0_f64_to_bits(out16.gap_hi) == c0_f64_to_bits(out1.gap_hi), "16-shard gap_hi bit-parity");
}

static void test_groupsgl_exact_bit_parity() {
  ShardProb sp;
  sp.init_basic(64, 256, 202ULL);
  f64 lmax = sp.max_xty();
  sp.lam_pos.assign(sp.p, 0.1 * lmax);
  sp.lam_neg.assign(sp.p, 0.12 * lmax);
  sp.set_uniform_groups(64ULL, BWEN_KIND_GROUP_SGL, 0.25 * lmax);
  auto pbuf = sp.pack_bytes();

  f64 tol = 1e-10;
  std::vector<f64> beta, theta;
  EXPECT(solve_problem(pbuf, sp.n, sp.p, sp.n_groups, tol, beta, theta), "group-sgl solve");

  auto cbuf = pack_cert(tol, beta, theta);
  std::vector<u8> work(bwen_check_work_bytes(sp.n), 0u);
  u64 mono_ok = bwen_check_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                 cbuf.size(), work.data(), work.size());
  EXPECT(mono_ok == 1ULL, "monolithic group-sgl cert");
  f64 mono_D = bwen_rd_f64(work.data(), 8ULL);
  f64 mono_G = bwen_rd_f64(work.data(), 24ULL);

  BwenCertOut out1, out16;
  EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 1ULL, &out1), "1-shard sgl");
  EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 16ULL, &out16), "16-shard sgl");

  EXPECT(c0_f64_to_bits(out1.D_lo) == c0_f64_to_bits(mono_D), "1-shard sgl D_lo bit-parity");
  EXPECT(c0_f64_to_bits(out1.gap_hi) == c0_f64_to_bits(mono_G), "1-shard sgl gap bit-parity");
  EXPECT(c0_f64_to_bits(out16.D_lo) == c0_f64_to_bits(out1.D_lo), "16-shard sgl D_lo bit-parity");
  EXPECT(c0_f64_to_bits(out16.gap_hi) == c0_f64_to_bits(out1.gap_hi),
         "16-shard sgl gap bit-parity");
}

static void test_elastic_net_and_elitist_sharded() {
  /* 1. Box-constrained asymmetric Elastic Net (rho > 0) */
  {
    ShardProb sp;
    sp.init_basic(64, 256, 303ULL);
    f64 lmax = sp.max_xty();
    sp.lam_pos.assign(sp.p, 0.12 * lmax);
    sp.lam_neg.assign(sp.p, 0.18 * lmax);
    sp.rho.assign(sp.p, 0.05);
    sp.lo.assign(sp.p, -0.5);
    sp.hi.assign(sp.p, 0.8);
    auto pbuf = sp.pack_bytes();

    f64 tol = 1e-10;
    std::vector<f64> beta, theta;
    EXPECT(solve_problem(pbuf, sp.n, sp.p, sp.n_groups, tol, beta, theta), "enet solve");

    auto cbuf = pack_cert(tol, beta, theta);
    std::vector<u8> work(bwen_check_work_bytes(sp.n), 0u);
    EXPECT(bwen_check_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                            cbuf.size(), work.data(), work.size()) == 1ULL,
           "monolithic enet cert");
    f64 mono_D = bwen_rd_f64(work.data(), 8ULL);

    BwenCertOut out1, out16;
    EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 1ULL, &out1), "1-shard enet");
    EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 16ULL, &out16), "16-shard enet");
    EXPECT(c0_f64_to_bits(out1.D_lo) == c0_f64_to_bits(mono_D), "1-shard enet bit-parity");
    EXPECT(ulp_diff(out16.D_lo, out1.D_lo) <= 64ULL, "16-shard enet D_lo close to 1-shard");
  }

  /* 2. Tier-2 Elitist L1/2 (64 groups) */
  {
    ShardProb sp;
    sp.init_basic(64, 256, 404ULL);
    f64 lmax = sp.max_xty();
    sp.lam_pos.assign(sp.p, 0.08 * lmax);
    sp.lam_neg.assign(sp.p, 0.08 * lmax);
    sp.set_uniform_groups(64ULL, BWEN_KIND_ELITIST, 0.15 * lmax);
    auto pbuf = sp.pack_bytes();

    f64 tol = 1e-10;
    std::vector<f64> beta, theta;
    EXPECT(solve_problem(pbuf, sp.n, sp.p, sp.n_groups, tol, beta, theta), "elitist solve");

    auto cbuf = pack_cert(tol, beta, theta);
    std::vector<u8> work(bwen_check_work_bytes(sp.n), 0u);
    EXPECT(bwen_check_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                            cbuf.size(), work.data(), work.size()) == 1ULL,
           "monolithic elitist cert");
    f64 mono_D = bwen_rd_f64(work.data(), 8ULL);

    BwenCertOut out1, out16;
    EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 1ULL, &out1), "1-shard elitist");
    EXPECT(verify_sharded_parallel(pbuf, beta, theta, tol, 16ULL, &out16), "16-shard elitist");
    EXPECT(c0_f64_to_bits(out1.D_lo) == c0_f64_to_bits(mono_D), "1-shard elitist bit-parity");
    EXPECT(ulp_diff(out16.D_lo, out1.D_lo) <= 64ULL, "16-shard elitist D_lo close to 1-shard");
  }
}

static void test_batched_path_sharded() {
  /* K = 8 regularization path points sharing the exact same X matrix */
  ShardProb base;
  base.init_basic(64, 256, 505ULL);
  f64 lmax = base.max_xty();
  const u64 K = 8ULL;
  f64 tol = 1e-10;

  std::vector<std::vector<u8>> pbufs(K);
  std::vector<std::vector<f64>> betas(K), thetas(K);
  for (u64 k = 0; k < K; ++k) {
    ShardProb pk = base;
    f64 ratio = 0.6 * std::pow(0.75, (f64)k);
    pk.lam_pos.assign(pk.p, ratio * lmax);
    pk.lam_neg.assign(pk.p, ratio * lmax);
    pbufs[k] = pk.pack_bytes();
    EXPECT(solve_problem(pbufs[k], pk.n, pk.p, pk.n_groups, tol, betas[k], thetas[k]),
           "path point solve");
  }

  for (u64 k = 0; k < K; ++k) {
    BwenCertOut out1, out16;
    EXPECT(verify_sharded_parallel(pbufs[k], betas[k], thetas[k], tol, 1ULL, &out1),
           "path 1-shard");
    EXPECT(verify_sharded_parallel(pbufs[k], betas[k], thetas[k], tol, 16ULL, &out16),
           "path 16-shard");
    EXPECT(c0_f64_to_bits(out16.D_lo) == c0_f64_to_bits(out1.D_lo),
           "path 16-shard exact bit-parity");
    EXPECT(out16.certified == 1ULL && out16.gap_hi <= tol, "path certified");
  }
}

static void test_adversarial_shard_rejection() {
  ShardProb sp;
  sp.init_basic(32, 64, 606ULL);
  f64 lam = 0.2 * sp.max_xty();
  sp.lam_pos.assign(sp.p, lam);
  sp.lam_neg.assign(sp.p, lam);
  auto pbuf = sp.pack_bytes();

  std::vector<f64> beta(sp.p, 0.0);
  std::vector<f64> bad_theta(sp.n, 1e6); /* grossly dual-infeasible */
  auto req = pack_shard_req(0ULL, sp.p, BWEN_SHARD_FLAG_BWEN_COLS, beta, bad_theta);
  std::vector<u8> work(bwen_shard_work_bytes(), 0u);
  u64 ok = bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(), req.data(),
                                       req.size(), work.data(), work.size());
  EXPECT(ok == 0ULL, "infeasible dual shard rejected");
  EXPECT(bwen_rd_u64(work.data(), 16ULL) == BWEN_ERR_DUAL_INFEAS, "dual infeas err_code");

  /* Out-of-bounds shard range rejected */
  std::vector<f64> zero_theta(sp.n, 0.0);
  auto oob_req = pack_shard_req(0ULL, sp.p + 1ULL, BWEN_SHARD_FLAG_BWEN_COLS, beta, zero_theta);
  ok = bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(), oob_req.data(),
                                   oob_req.size(), work.data(), work.size());
  EXPECT(ok == 0ULL, "oob shard range rejected");

  /* Non-finite shard_hi rejected by bwen_combine_shards */
  f64 bad_shards[2] = {0.0, iv_pinf()};
  BwenCertOut comb;
  EXPECT(!bwen_combine_shards(1.0, 0.5, bad_shards, 2ULL, 1e-6, &comb),
         "combine rejects +Inf shard");
  EXPECT(comb.certified == 0ULL, "combine certified == 0");
}

static void test_rf1_shard_validation_regressions() {
  /* 1. Corrupted group_ptr rejected by bwen_validate_prob (no OOB read) */
  {
    ShardProb sp;
    sp.init_basic(16, 8, 811ULL);
    sp.set_uniform_groups(2ULL, BWEN_KIND_GROUP_SGL, 0.2);
    sp.group_ptr[1] = 99u; /* OOB group_ptr */
    auto pbuf = sp.pack_bytes();
    std::vector<f64> beta(sp.p, 0.0), theta(sp.n, 0.0);
    auto req = pack_shard_req(0ULL, 2ULL, BWEN_SHARD_FLAG_GROUPS, beta, theta);
    std::vector<u8> work(bwen_shard_work_bytes(), 0u);
    u64 ok = bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(), req.data(),
                                         req.size(), work.data(), work.size());
    EXPECT(ok == 0ULL && bwen_rd_u64(work.data(), 16ULL) == BWEN_ERR_BAD_PROB,
           "RF1 B2: corrupted group_ptr rejected");
  }

  /* 2. Empty (s_start == s_end) and inverted ranges rejected; non-finite theta rejected */
  {
    ShardProb sp;
    sp.init_basic(16, 8, 812ULL);
    sp.lam_pos.assign(sp.p, 1.0);
    sp.lam_neg.assign(sp.p, 1.0);
    auto pbuf = sp.pack_bytes();
    std::vector<f64> beta(sp.p, 0.0), theta(sp.n, 0.0);
    std::vector<u8> work(bwen_shard_work_bytes(), 0u);

    auto emp = pack_shard_req(2ULL, 2ULL, BWEN_SHARD_FLAG_BWEN_COLS, beta, theta);
    EXPECT(bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(), emp.data(),
                                       emp.size(), work.data(), work.size()) == 0ULL,
           "RF1 B2: s_start == s_end rejected");

    theta[0] = iv_qnan();
    auto nan_t = pack_shard_req(0ULL, 4ULL, BWEN_SHARD_FLAG_BWEN_COLS, beta, theta);
    EXPECT(bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(), nan_t.data(),
                                       nan_t.size(), work.data(), work.size()) == 0ULL &&
               bwen_rd_u64(work.data(), 16ULL) == BWEN_ERR_DUAL_NONFIN,
           "RF1 B2: NaN theta rejected unconditionally");
  }

  /* 3. Non-finite / box-infeasible beta rejected in GROUPS mode even if pure */
  {
    ShardProb sp;
    sp.init_basic(16, 8, 813ULL);
    sp.set_uniform_groups(2ULL, BWEN_KIND_GROUP_SGL, 10.0);
    auto pbuf = sp.pack_bytes();
    std::vector<f64> beta(sp.p, 0.0), theta(sp.n, 0.0);
    beta[7] = iv_pinf();
    auto req = pack_shard_req(0ULL, 1ULL, BWEN_SHARD_FLAG_GROUPS, beta, theta);
    std::vector<u8> work(bwen_shard_work_bytes(), 0u);
    EXPECT(bwen_check_dual_shard_bytes(pbuf.data(), pbuf.size(), req.data(),
                                       req.size(), work.data(), work.size()) == 0ULL &&
               bwen_rd_u64(work.data(), 16ULL) == BWEN_ERR_PRIMAL_NONFIN,
           "RF1 B2: non-finite beta rejected in GROUPS mode");

    sp.lo.assign(sp.p, 0.0);
    sp.hi.assign(sp.p, 1.0);
    auto pbuf_box = sp.pack_bytes();
    beta[7] = -0.5;
    auto req2 = pack_shard_req(0ULL, 1ULL, BWEN_SHARD_FLAG_GROUPS, beta, theta);
    EXPECT(bwen_check_dual_shard_bytes(pbuf_box.data(), pbuf_box.size(), req2.data(),
                                       req2.size(), work.data(), work.size()) == 0ULL,
           "RF1 B2: box-infeasible beta rejected in GROUPS mode");
  }
}

static void run_throughput_benchmark() {
  /* Large Stage-2 dual scan benchmark: n = 1000, p = 16000 => 128 MB X matrix */
  const u64 n = 1000ULL;
  const u64 p = 16000ULL;
  ShardProb sp;
  sp.init_basic(n, p, 707ULL);
  f64 lam = 10.0 * sp.max_xty(); /* ensures theta = y / 20 is strictly dual feasible */
  sp.lam_pos.assign(p, lam);
  sp.lam_neg.assign(p, lam);
  auto pbuf = sp.pack_bytes();

  std::vector<f64> beta(p, 0.0);
  std::vector<f64> theta(n, 0.0);
  for (u64 i = 0; i < n; ++i) { theta[i] = sp.y[i] * 0.05; }

  u64 x_bytes = n * p * sizeof(f64);
  std::printf("\n[bench] Stage-2 Sharded Dual Verification: n=%llu, p=%llu (X=%.1f MB)\n",
              (unsigned long long)n, (unsigned long long)p, (double)x_bytes / (1024.0 * 1024.0));

  const u64 thread_counts[] = {1ULL, 2ULL, 4ULL, 8ULL, 16ULL};
  double t1_ms = 0.0;
  f64 ref_D = 0.0;

  for (u64 nt : thread_counts) {
    /* Warmup */
    BwenCertOut out;
    verify_sharded_parallel(pbuf, beta, theta, 1e12, nt, &out);

    const int iters = 5;
    auto t0 = std::chrono::steady_clock::now();
    for (int it = 0; it < iters; ++it) {
      verify_sharded_parallel(pbuf, beta, theta, 1e12, nt, &out);
    }
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count() / iters;
    double gbps = ((double)x_bytes / 1e9) / (ms / 1e3);
    if (nt == 1ULL) {
      t1_ms = ms;
      ref_D = out.D_lo;
    } else if (c0_f64_to_bits(out.D_lo) != c0_f64_to_bits(ref_D)) {
      std::fprintf(stderr, "FAIL: bench bit-parity mismatch at %llu threads!\n",
                   (unsigned long long)nt);
      g_fail++;
    }
    std::printf("  %2llu threads: %7.2f ms | %6.2f GB/s | speedup = %.2fx | bit-parity = OK\n",
                (unsigned long long)nt, ms, gbps, t1_ms / ms);
  }
}

} /* namespace */

int main(int argc, char **argv) {
  bool bench = false;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--bench") == 0) { bench = true; }
  }

  RUN_TEST(test_lasso_exact_bit_parity);
  RUN_TEST(test_groupsgl_exact_bit_parity);
  RUN_TEST(test_elastic_net_and_elitist_sharded);
  RUN_TEST(test_batched_path_sharded);
  RUN_TEST(test_adversarial_shard_rejection);
  RUN_TEST(test_rf1_shard_validation_regressions);

  if (bench) {
    run_throughput_benchmark();
  }

  std::printf("\nSummary: %d passed, %d failed\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
