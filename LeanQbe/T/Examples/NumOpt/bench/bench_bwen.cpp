/*
 * bench_bwen.cpp - Performance & certification benchmark for bwen_solver.h
 * across Tier 1 (BWEN) and Tier 2 (ELITIST_L12, GROUP_SGL_L2) problems up to
 * (n=200, p=2000) and (n=500, p=500).
 *
 * Compile & run:
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -I../../../Frontend/C0 \
 *       bench_bwen.cpp -o /tmp/bench_bwen && /tmp/bench_bwen
 */

#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

#include "bwen_solver.h"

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
    return std::sqrt(-2.0 * std::log(u1)) * std::cos(6.28318530717958647692 * u2);
  }
};

struct BenchProb {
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

  void build(u64 n_, u64 p_, u64 seed, f64 corr, u64 nnz_true) {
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
    if (corr == 0.0) {
      for (u64 j = 0; j < p; ++j) {
        for (u64 i = 0; i < n; ++i) { X[j * n + i] = rng.normal() * inv_sn; }
      }
    } else {
      f64 s = std::sqrt(1.0 - corr * corr);
      for (u64 i = 0; i < n; ++i) {
        f64 prev = rng.normal();
        X[i] = prev * inv_sn;
        for (u64 j = 1; j < p; ++j) {
          prev = corr * prev + s * rng.normal();
          X[j * n + i] = prev * inv_sn;
        }
      }
    }
    u64 k = (nnz_true < p) ? nnz_true : p;
    for (u64 j = 0; j < k; ++j) {
      f64 c = ((j & 1ULL) == 0ULL ? 1.5 : -1.2) * (1.0 + 0.25 * (f64)(j % 4ULL));
      for (u64 i = 0; i < n; ++i) { y[i] += X[j * n + i] * c; }
    }
    for (u64 i = 0; i < n; ++i) { y[i] += 0.1 * rng.normal() * inv_sn; }
  }

  f64 max_xty() const {
    f64 m = 0.0;
    for (u64 j = 0; j < p; ++j) {
      f64 v = bwen_fast_dot(X.data() + j * n, y.data(), n);
      if (std::fabs(v) > m) { m = std::fabs(v); }
    }
    return m;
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

void run_bench_case(const char *label, const BenchProb &bp, f64 tol,
                    u32 m = 5u, u64 max_iters = 5000ULL, int reps = 3) {
  std::vector<u8> pbuf = bp.pack_bytes();
  std::vector<u8> abuf(24ULL, 0u);
  bwen_wr_f64(abuf.data(), 0ULL, tol);
  bwen_wr_u64(abuf.data(), 8ULL, max_iters);
  bwen_wr_u64(abuf.data(), 16ULL, (u64)m);

  u64 wlen = bwen_solver_work_bytes(bp.n, bp.p, bp.n_groups, m);
  std::vector<u8> work(wlen, 0u);

  f64 best_ms = 1e30;
  u64 status = 0ULL;
  u64 iters = 0ULL;
  u64 screened = 0ULL;
  f64 gap_hi = 0.0;

  for (int r = 0; r < reps; ++r) {
    auto t0 = std::chrono::steady_clock::now();
    status = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                        abuf.data(), abuf.size(),
                                        work.data(), work.size());
    auto t1 = std::chrono::steady_clock::now();
    f64 ms = std::chrono::duration<f64, std::milli>(t1 - t0).count();
    if (ms < best_ms) { best_ms = ms; }
    gap_hi = bwen_rd_f64(work.data(), 24ULL);
    iters = bwen_rd_u64(work.data(), 32ULL);
    screened = bwen_rd_u64(work.data(), 40ULL);
  }

  f64 sc_pct = 100.0 * (f64)screened / (f64)bp.p;
  std::printf("%-34s | %4llu x %4llu | m=%u | %8.2f ms | %5llu it | gap=%.2e | scr=%5.1f%% | %s\n",
              label, (unsigned long long)bp.n, (unsigned long long)bp.p, m,
              best_ms, (unsigned long long)iters, gap_hi, sc_pct,
              (status == 1ULL) ? "CERT" : "FAIL");
}

}  // namespace

int main() {
  std::printf("=== NumOpt BWEN/Elitist/SGL Benchmark (g++ -O3, certified duality gap) ===\n");
  std::printf("%-34s | %11s | %3s | %11s | %8s | %12s | %10s | %s\n",
              "Case", "n x p", "AA", "Best Time", "Iters", "Cert gap_hi", "Screened", "Stat");
  std::printf("--------------------------------------------------"
              "------------------------------------------------------\n");

  /* 1. LASSO (n=100, p=500) */
  {
    BenchProb bp;
    bp.build(100, 500, 11ULL, 0.0, 20);
    f64 lam = 0.15 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    run_bench_case("LASSO iid (lam=0.15*lmax)", bp, 1e-10, 5u);
  }

  /* 2. LASSO (n=200, p=2000) iid */
  {
    BenchProb bp;
    bp.build(200, 2000, 22ULL, 0.0, 25);
    f64 lam = 0.20 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    run_bench_case("LASSO iid (lam=0.20*lmax)", bp, 1e-10, 5u);
  }

  /* 3. LASSO (n=200, p=2000) correlated r=0.80: Anderson m=5 vs Monotone m=0 */
  {
    BenchProb bp;
    bp.build(200, 2000, 33ULL, 0.80, 25);
    f64 lam = 0.20 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    run_bench_case("LASSO corr=0.80 (AA m=5)", bp, 1e-10, 5u);
    run_bench_case("LASSO corr=0.80 (Monotone m=0)", bp, 1e-10, 0u);
  }

  /* 4. LASSO (n=500, p=500) correlated r=0.70 */
  {
    BenchProb bp;
    bp.build(500, 500, 44ULL, 0.70, 40);
    f64 lam = 0.15 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    run_bench_case("LASSO corr=0.70 (AA m=5)", bp, 1e-10, 5u);
    run_bench_case("LASSO corr=0.70 (Monotone m=0)", bp, 1e-10, 0u);
  }

  /* 5. Elastic Net (n=200, p=2000) & (n=500, p=500) */
  {
    BenchProb bp;
    bp.build(200, 2000, 55ULL, 0.60, 30);
    f64 lam = 0.15 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    bp.rho.assign(bp.p, 0.10);
    run_bench_case("ElasticNet corr=0.60", bp, 1e-10, 5u);
  }
  {
    BenchProb bp;
    bp.build(500, 500, 56ULL, 0.60, 40);
    f64 lam = 0.10 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    bp.rho.assign(bp.p, 0.10);
    run_bench_case("ElasticNet corr=0.60", bp, 1e-10, 5u);
  }

  /* 6. Box-LASSO (n=200, p=2000) */
  {
    BenchProb bp;
    bp.build(200, 2000, 66ULL, 0.40, 30);
    f64 lam = 0.12 * bp.max_xty();
    bp.lam_pos.assign(bp.p, lam);
    bp.lam_neg.assign(bp.p, lam);
    bp.lo.assign(bp.p, -0.5);
    bp.hi.assign(bp.p, 0.5);
    run_bench_case("Box-LASSO [-0.5, 0.5]", bp, 1e-10, 5u);
  }

  /* 7. Elitist LASSO (n=200, p=1000, 100 groups x 10) */
  {
    BenchProb bp;
    bp.build(200, 1000, 77ULL, 0.30, 30);
    bp.n_groups = 100ULL;
    bp.group_ptr.resize(bp.n_groups + 1ULL);
    bp.group_kind.assign(bp.n_groups, BWEN_KIND_ELITIST);
    bp.group_w.assign(bp.n_groups, 0.25);
    for (u64 g = 0; g <= bp.n_groups; ++g) { bp.group_ptr[g] = (u32)(g * 10ULL); }
    run_bench_case("Elitist L12 (100x10)", bp, 1e-10, 5u);
  }

  /* 8. Group LASSO (n=200, p=2000, 400 groups x 5) */
  {
    BenchProb bp;
    bp.build(200, 2000, 88ULL, 0.30, 25);
    bp.n_groups = 400ULL;
    bp.group_ptr.resize(bp.n_groups + 1ULL);
    bp.group_kind.assign(bp.n_groups, BWEN_KIND_GROUP_SGL);
    bp.group_w.assign(bp.n_groups, 0.35 * bp.max_xty());
    for (u64 g = 0; g <= bp.n_groups; ++g) { bp.group_ptr[g] = (u32)(g * 5ULL); }
    run_bench_case("Group LASSO (400x5)", bp, 1e-10, 5u);
  }

  /* 9. Sparse-Group LASSO (n=200, p=2000, 400 groups x 5) */
  {
    BenchProb bp;
    bp.build(200, 2000, 99ULL, 0.30, 25);
    f64 m = bp.max_xty();
    bp.lam_pos.assign(bp.p, 0.12 * m);
    bp.lam_neg.assign(bp.p, 0.12 * m);
    bp.n_groups = 400ULL;
    bp.group_ptr.resize(bp.n_groups + 1ULL);
    bp.group_kind.assign(bp.n_groups, BWEN_KIND_GROUP_SGL);
    bp.group_w.assign(bp.n_groups, 0.20 * m);
    for (u64 g = 0; g <= bp.n_groups; ++g) { bp.group_ptr[g] = (u32)(g * 5ULL); }
    run_bench_case("Sparse-Group LASSO (400x5)", bp, 1e-10, 5u);
  }

  return 0;
}
