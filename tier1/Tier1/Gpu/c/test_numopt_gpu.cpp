/*
 * test_numopt_gpu.cpp - Comprehensive ASan/UBSan verification suite for
 * Wave 4B Portable Zero-TCB Vulkan Compute Stage-1 Backend (`tier1/Tier1/Gpu/`).
 *
 * Tests:
 *   1. Runtime dlopen("libvulkan.so.1") probe, Arch A/B1/B3 dispatch policy,
 *      and graceful CPU fallback on headless hosts.
 *   2. SELL-32-sigma Wave32 packing & SpMV/SpMV-T bit-parity against exact CSC
 *      across Zipf-skewed sparse matrices.
 *   3. Exact Wave32 bitonic-sort ELITIST_L12 prox against reference
 *      `bwen_solver.h` + KKT optimality conditions.
 *   4. Adversarial GPU fault injection (NaN, Inf, +-1e200, box-violating,
 *      wrong support) fed into `bwen_verified_solver.h` (`warm_start = 2u`)
 *      proving 100% fail-closed rollback & certified convergence.
 */

#include "numopt_gpu_abi.h"

#include "../../../../LeanQbe/T/Examples/NumOpt/Cpp/bwen_solver.h"
#include "../../../../LeanQbe/T/Examples/NumOpt/Cpp/bwen_verified_solver.h"

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>

#define CHECK(cond)                                                          \
  do {                                                                       \
    if (!(cond)) {                                                           \
      std::fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, #cond); \
      std::exit(1);                                                          \
    }                                                                        \
  } while (0)

/* Deterministic xorshift64* PRNG for reproducible tests */
static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_next_u64() {
  uint64_t x = rng_state;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  rng_state = x;
  return x * 0x2545F4914F6CDD1DULL;
}
static double rng_uniform(double lo, double hi) {
  double u = static_cast<double>(rng_next_u64() >> 11) * (1.0 / 9007199254740992.0);
  return lo + (hi - lo) * u;
}

/* Helper: serialize a BwenProb into an 8-byte-aligned BWN1 wire buffer */
static std::vector<uint8_t> encode_bwn1(
    uint64_t n, uint64_t p, uint64_t n_groups,
    const std::vector<double> &X,
    const std::vector<double> &y,
    const std::vector<double> &lam_pos,
    const std::vector<double> &lam_neg,
    const std::vector<double> &rho,
    const std::vector<double> &lo,
    const std::vector<double> &hi,
    const std::vector<uint32_t> &group_ptr = {},
    const std::vector<uint32_t> &group_kind = {},
    const std::vector<double> &group_w = {}) {
  uint64_t sz = bwen_prob_bytes_size(n, p, n_groups);
  CHECK(sz > 0ULL);
  std::vector<uint8_t> buf(static_cast<size_t>(sz), 0u);
  bwen_wr_u64(buf.data(), 0ULL, BWEN_WIRE_MAGIC);
  bwen_wr_u64(buf.data(), 8ULL, BWEN_WIRE_VERSION);
  bwen_wr_u64(buf.data(), 16ULL, n);
  bwen_wr_u64(buf.data(), 24ULL, p);
  bwen_wr_u64(buf.data(), 32ULL, n_groups);
  bwen_wr_u64(buf.data(), 56ULL, sz);

  size_t off = BWEN_WIRE_HDR_BYTES;
  auto put_f64_vec = [&](const std::vector<double> &v) {
    std::memcpy(buf.data() + off, v.data(), v.size() * sizeof(double));
    off += v.size() * sizeof(double);
  };
  put_f64_vec(X);
  put_f64_vec(y);
  put_f64_vec(lam_pos);
  put_f64_vec(lam_neg);
  put_f64_vec(rho);
  put_f64_vec(lo);
  put_f64_vec(hi);

  if (n_groups > 0ULL) {
    std::memcpy(buf.data() + off, group_ptr.data(), group_ptr.size() * sizeof(uint32_t));
    off += static_cast<size_t>(bwen_align8((n_groups + 1ULL) * 4ULL));
    std::memcpy(buf.data() + off, group_kind.data(), group_kind.size() * sizeof(uint32_t));
    off += static_cast<size_t>(bwen_align8(n_groups * 4ULL));
    std::memcpy(buf.data() + off, group_w.data(), group_w.size() * sizeof(double));
    off += static_cast<size_t>(n_groups * 8ULL);
  }
  CHECK(off == static_cast<size_t>(sz));
  return buf;
}

/* ========================================================================= */
/* Test 1: Vulkan dlopen Probe, Arch Dispatch Policy, & Graceful Fallback    */
/* ========================================================================= */
static void test_vulkan_probe_and_dispatch() {
  std::printf("[1/4] Testing dlopen Vulkan probe, dispatch policy, & graceful fallback...\n");

  NumOptGpuCaps caps;
  int has_vk = numopt_gpu_probe_caps(&caps);
  CHECK(has_vk == 0 || has_vk == 1);
  CHECK(caps.vulkan_available == static_cast<uint32_t>(has_vk));
  std::printf("      Host Vulkan probe: available=%u (device='%s')\n",
              caps.vulkan_available, has_vk ? caps.device_name : "none/headless");

  /* Verify dispatch policy with simulated Strix Halo caps */
  NumOptGpuCaps halo;
  std::memset(&halo, 0, sizeof(halo));
  halo.vulkan_available = 1u;
  halo.is_amd_rdna = 1u;
  halo.has_uma_coherent = 1u;
  halo.has_coop_matrix = 1u;
  halo.has_bfloat16 = 1u;
  halo.has_ext_mem_host = 1u;
  halo.subgroup_size = 32u;

  /* leukemia (72 x 7129 = 513k < 2M) -> CPU_ONLY */
  CHECK(numopt_gpu_select_arch(&halo, 72ULL, 7129ULL, 0ULL, 1u, 0u) ==
        NUMOPT_GPU_ARCH_CPU_ONLY);
  /* gisette_1k (1000 x 4716 = 4.7M >= 2M) -> ARCH_A_HYBRID */
  CHECK(numopt_gpu_select_arch(&halo, 1000ULL, 4716ULL, 0ULL, 1u, 0u) ==
        NUMOPT_GPU_ARCH_A_HYBRID);
  /* 50-pt batched path (500 x 1000 = 500k, K=50 >= 32) -> ARCH_B1_WMMA */
  CHECK(numopt_gpu_select_arch(&halo, 500ULL, 1000ULL, 0ULL, 50u, 0u) ==
        NUMOPT_GPU_ARCH_B1_WMMA);
  /* Sparse news20 (nnz = 10M >= 2M) -> ARCH_B3_SPARSE */
  CHECK(numopt_gpu_select_arch(&halo, 20000ULL, 1350000ULL, 10000000ULL, 1u, 0u) ==
        NUMOPT_GPU_ARCH_B3_SPARSE);
  /* Small sparse (nnz = 100k < 2M) -> CPU_ONLY */
  CHECK(numopt_gpu_select_arch(&halo, 2000ULL, 5000ULL, 100000ULL, 1u, 0u) ==
        NUMOPT_GPU_ARCH_CPU_ONLY);
  /* FORCE_CPU overrides everything */
  CHECK(numopt_gpu_select_arch(&halo, 10000ULL, 50000ULL, 0ULL, 50u,
                               NUMOPT_GPU_FLAG_FORCE_CPU) ==
        NUMOPT_GPU_ARCH_CPU_ONLY);
  /* Unavailable GPU always routes to CPU_ONLY */
  NumOptGpuCaps no_gpu;
  std::memset(&no_gpu, 0, sizeof(no_gpu));
  CHECK(numopt_gpu_select_arch(&no_gpu, 10000ULL, 50000ULL, 0ULL, 50u,
                               NUMOPT_GPU_FLAG_FORCE_GPU) ==
        NUMOPT_GPU_ARCH_CPU_ONLY);

  /* Graceful fallback on Stage-1 entrypoints */
  std::vector<double> X(4 * 3, 1.0), y(4, 1.0), lp(3, 0.1), ln(3, 0.1),
      rho(3, 0.0), lo(3, -10.0), hi(3, 10.0);
  auto prob_buf = encode_bwn1(4, 3, 0, X, y, lp, ln, rho, lo, hi);
  NumOptGpuCfg cfg;
  std::memset(&cfg, 0, sizeof(cfg));
  cfg.tol = 1e-10;
  cfg.flags = NUMOPT_GPU_FLAG_FORCE_CPU;
  std::vector<double> beta(3, 0.0), theta(4, 0.0);
  CHECK(numopt_gpu_solve_stage1_bwn1(prob_buf.data(), prob_buf.size(), &cfg,
                                     beta.data(), 3, theta.data(), 4) == 0);
  double scales[2] = {1.0, 0.5};
  std::vector<double> bpath(6, 0.0), tpath(8, 0.0);
  CHECK(numopt_gpu_solve_path_bwn1(prob_buf.data(), prob_buf.size(), scales, 2u,
                                   &cfg, bpath.data(), tpath.data()) == 0);

  std::printf("      PASS\n");
}

/* ========================================================================= */
/* Test 2: SELL-32-sigma Packing & SpMV Bit-Parity on Zipf-Skewed CSC        */
/* ========================================================================= */
static void run_sell32_zipf_case(uint32_t n, uint32_t p, uint32_t sigma) {
  /* Build a Zipf-skewed CSC matrix: column lengths follow power-law + zeros */
  std::vector<uint32_t> col_ptr(p + 1u, 0u);
  std::vector<uint32_t> row_idx;
  std::vector<double> val;

  for (uint32_t j = 0; j < p; ++j) {
    uint32_t clen = 0u;
    uint32_t r = static_cast<uint32_t>(rng_next_u64() % 100u);
    if (r < 5u) {
      clen = 0u; /* empty column */
    } else if (r < 10u) {
      clen = std::min(n, 40u + static_cast<uint32_t>(rng_next_u64() % 120u)); /* heavy hitter */
    } else {
      clen = std::min(n, 1u + static_cast<uint32_t>(rng_next_u64() % 8u)); /* sparse tail */
    }
    /* Pick distinct sorted row indices */
    std::vector<uint8_t> used(n, 0u);
    std::vector<uint32_t> rows;
    rows.reserve(clen);
    for (uint32_t k = 0; k < clen; ++k) {
      uint32_t row = static_cast<uint32_t>(rng_next_u64() % n);
      while (used[row]) {
        row = (row + 1u) % n;
      }
      used[row] = 1u;
      rows.push_back(row);
    }
    for (uint32_t row : rows) {
      row_idx.push_back(row);
      val.push_back(rng_uniform(-3.0, 3.0));
    }
    col_ptr[j + 1u] = static_cast<uint32_t>(row_idx.size());
  }

  NumOptSell32 sell;
  CHECK(numopt_gpu_pack_sell32(n, p, col_ptr.data(), row_idx.data(),
                               val.data(), sigma, &sell) == 1);
  CHECK(sell.n == n && sell.p == p);
  CHECK(sell.num_slices == (p + 31u) / 32u);
  CHECK(sell.total_slots % 32ULL == 0ULL);

  /* Verify col_perm / col_inv_perm bijection */
  for (uint32_t j = 0; j < p; ++j) {
    CHECK(sell.col_perm[j] < p);
    CHECK(sell.col_inv_perm[sell.col_perm[j]] == j);
  }

  /* Verify exact bit-for-bit parity on transpose SpMV: v = X^T * r */
  std::vector<double> r_vec(n);
  for (uint32_t i = 0; i < n; ++i) {
    r_vec[i] = rng_uniform(-2.0, 2.0);
  }
  std::vector<double> v_csc(p, 0.0), v_sell(p, 0.0);
  for (uint32_t j = 0; j < p; ++j) {
    double acc = 0.0;
    for (uint32_t k = col_ptr[j]; k < col_ptr[j + 1u]; ++k) {
      acc += val[k] * r_vec[row_idx[k]];
    }
    v_csc[j] = acc;
  }
  CHECK(numopt_gpu_spmv_t_sell32_ref(&sell, r_vec.data(), v_sell.data()) == 1);
  for (uint32_t j = 0; j < p; ++j) {
    /* Exact bit-for-bit match since per-column order of nnz is preserved! */
    CHECK(std::memcmp(&v_csc[j], &v_sell[j], sizeof(double)) == 0);
  }

  /* Verify forward SpMV: y = X * beta */
  std::vector<double> beta(p);
  for (uint32_t j = 0; j < p; ++j) {
    beta[j] = (j % 3u == 0u) ? rng_uniform(-1.5, 1.5) : 0.0;
  }
  std::vector<double> y_csc(n, 0.0), y_sell(n, 0.0);
  for (uint32_t j = 0; j < p; ++j) {
    if (beta[j] == 0.0) continue;
    for (uint32_t k = col_ptr[j]; k < col_ptr[j + 1u]; ++k) {
      y_csc[row_idx[k]] += val[k] * beta[j];
    }
  }
  CHECK(numopt_gpu_spmv_sell32_ref(&sell, beta.data(), y_sell.data()) == 1);
  for (uint32_t i = 0; i < n; ++i) {
    CHECK(std::fabs(y_csc[i] - y_sell[i]) <= 1e-12);
  }

  numopt_gpu_free_sell32(&sell);
}

static void test_sell32_zipf_parity() {
  std::printf("[2/4] Testing SELL-32-sigma packing & SpMV bit-parity on Zipf-skewed CSC...\n");
  run_sell32_zipf_case(257u, 100u, 64u);
  run_sell32_zipf_case(512u, 1025u, 512u);
  run_sell32_zipf_case(64u, 32u, 0u);
  std::printf("      PASS (exact bit-parity on X^T r and <=1e-12 on X beta)\n");
}

/* ========================================================================= */
/* Test 3: Exact Wave32 Bitonic-Sort ELITIST_L12 Prox vs bwen_solver.h       */
/* ========================================================================= */
static void run_elitist_prox_case(uint32_t m, double rho_const, double gw) {
  std::vector<double> v(m), lp(m), ln(m), b_gpu(m, 0.0);
  for (uint32_t j = 0; j < m; ++j) {
    v[j] = rng_uniform(-5.0, 5.0);
    lp[j] = rng_uniform(0.0, 0.8);
    ln[j] = rng_uniform(0.0, 0.8);
  }

  CHECK(numopt_gpu_prox_elitist_wave32_ref(v.data(), lp.data(), ln.data(),
                                           rho_const, gw, m, b_gpu.data()) == 1);

  /* 3a. Direct KKT optimality verification */
  double S = 0.0;
  for (uint32_t j = 0; j < m; ++j) {
    S += std::fabs(b_gpu[j]);
  }
  double c = 1.0 + rho_const;
  for (uint32_t j = 0; j < m; ++j) {
    if (b_gpu[j] > 0.0) {
      double res = c * b_gpu[j] + gw * S + lp[j] - v[j];
      CHECK(std::fabs(res) <= 1e-12);
    } else if (b_gpu[j] < 0.0) {
      double res = c * b_gpu[j] - gw * S - ln[j] - v[j];
      CHECK(std::fabs(res) <= 1e-12);
    } else {
      CHECK(v[j] <= lp[j] + gw * S + 1e-12);
      CHECK(-v[j] <= ln[j] + gw * S + 1e-12);
    }
  }

  /* 3b. Cross-check against reference bwen_solver.h with X = I_m, y = v */
  std::vector<double> X(static_cast<size_t>(m) * m, 0.0);
  for (uint32_t j = 0; j < m; ++j) {
    X[static_cast<size_t>(j) * m + j] = 1.0;
  }
  std::vector<double> rho(m, rho_const);
  const double pinf = std::numeric_limits<double>::infinity();
  std::vector<double> lo(m, -pinf), hi(m, pinf);
  std::vector<uint32_t> gptr = {0u, m};
  std::vector<uint32_t> gkind = {BWEN_KIND_ELITIST};
  std::vector<double> gw_vec = {gw};

  auto prob_buf = encode_bwn1(m, m, 1ULL, X, v, lp, ln, rho, lo, hi,
                              gptr, gkind, gw_vec);
  uint64_t wbytes = bwen_solver_work_bytes(m, m, 1ULL, 5u);
  CHECK(wbytes > 0ULL);
  std::vector<uint8_t> work(static_cast<size_t>(wbytes), 0u);
  alignas(8) uint8_t aux[24];
  bwen_wr_f64(aux, 0ULL, 1e-10);
  bwen_wr_u64(aux, 8ULL, 5000ULL);
  bwen_wr_u64(aux, 16ULL, 5ULL);

  uint64_t ok = bwen_solve_and_check_bytes(prob_buf.data(), prob_buf.size(),
                                           aux, sizeof(aux),
                                           work.data(), work.size());
  if (ok != 1ULL) {
    std::fprintf(stderr, "bwen_solve_and_check_bytes failed: m=%u rho=%.3f gw=%.3f "
                 "D_lo=%.3e P_hi=%.3e gap_hi=%.3e iters=%llu\n",
                 m, rho_const, gw,
                 bwen_rd_f64(work.data(), 8ULL),
                 bwen_rd_f64(work.data(), 16ULL),
                 bwen_rd_f64(work.data(), 24ULL),
                 static_cast<unsigned long long>(bwen_rd_u64(work.data(), 32ULL)));
  }
  CHECK(ok == 1ULL);

  double max_diff = 0.0;
  for (uint32_t j = 0; j < m; ++j) {
    double b_ref = bwen_rd_f64(work.data(), BWEN_OUT_HDR_BYTES + j * 8ULL);
    double d = std::fabs(b_gpu[j] - b_ref);
    if (d > max_diff) max_diff = d;
  }
  CHECK(max_diff <= 1e-6);
}

static void test_elitist_wave32_prox() {
  std::printf("[3/4] Testing exact Wave32 bitonic-sort ELITIST_L12 prox vs bwen_solver.h...\n");
  run_elitist_prox_case(1u, 0.0, 0.5);
  run_elitist_prox_case(7u, 0.2, 0.35);
  run_elitist_prox_case(16u, 0.0, 1.5);
  run_elitist_prox_case(32u, 0.1, 0.25);
  run_elitist_prox_case(32u, 0.0, 0.0);   /* gw = 0 edge case */
  run_elitist_prox_case(32u, 0.0, 10.0);  /* heavy sparsity */
  run_elitist_prox_case(48u, 0.15, 0.4);  /* len > 32 fallback */
  std::printf("      PASS (KKT <= 1e-12 & matches bwen_solver.h)\n");
}

/* ========================================================================= */
/* Test 4: Adversarial GPU Fault Injection -> Verified Stage-2 Rollback      */
/* ========================================================================= */
static void verify_fault_injection(const std::vector<uint8_t> &prob_buf,
                                   uint64_t n, uint64_t p, uint64_t n_groups,
                                   const std::vector<double> &lo,
                                   const std::vector<double> &hi,
                                   const std::vector<double> &bad_beta,
                                   const std::vector<double> &bad_theta,
                                   const char *fault_name) {
  size_t aux_len = 24u + static_cast<size_t>(p + n) * 8u;
  std::vector<uint8_t> aux(aux_len, 0u);
  bwen_wr_f64(aux.data(), 0ULL, 1e-10);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 0ULL);
  for (uint64_t j = 0; j < p; ++j) {
    bwen_wr_f64(aux.data(), 24ULL + j * 8ULL, bad_beta[j]);
  }
  for (uint64_t i = 0; i < n; ++i) {
    bwen_wr_f64(aux.data(), 24ULL + (p + i) * 8ULL, bad_theta[i]);
  }

  uint64_t wbytes = bwen_vsolv_work_bytes(n, p, n_groups);
  CHECK(wbytes > 0ULL);
  std::vector<uint8_t> work(static_cast<size_t>(wbytes), 0u);

  uint64_t cert = bwen_vsolv_solve_and_check_bytes(
      prob_buf.data(), prob_buf.size(),
      aux.data(), aux.size(),
      work.data(), work.size());
  CHECK(cert == 1ULL);

  double D_lo = bwen_rd_f64(work.data(), 8ULL);
  double P_hi = bwen_rd_f64(work.data(), 16ULL);
  double gap_hi = bwen_rd_f64(work.data(), 24ULL);
  uint64_t iters = bwen_rd_u64(work.data(), 32ULL);
  CHECK(std::isfinite(D_lo) && std::isfinite(P_hi) && std::isfinite(gap_hi));
  CHECK(D_lo <= P_hi + 1e-15);
  CHECK(gap_hi <= 1e-10);
  for (uint64_t j = 0; j < p; ++j) {
    double bj = bwen_rd_f64(work.data(), BWEN_OUT_HDR_BYTES + j * 8ULL);
    CHECK(std::isfinite(bj));
    CHECK(lo[j] <= bj && bj <= hi[j]);
  }
  std::printf("      [fault=%-18s] CERTIFIED (gap_hi=%.3e, iters=%llu)\n",
              fault_name, gap_hi, static_cast<unsigned long long>(iters));
}

static void test_adversarial_gpu_fault_injection() {
  std::printf("[4/4] Testing adversarial GPU fault injection (warm_start=2u -> Stage-2)...\n");

  const uint64_t n = 24ULL;
  const uint64_t p = 16ULL;
  std::vector<double> X(n * p), y(n), lp(p), ln(p), rho(p), lo(p), hi(p);
  for (uint64_t j = 0; j < p; ++j) {
    for (uint64_t i = 0; i < n; ++i) {
      X[j * n + i] = rng_uniform(-1.0, 1.0);
    }
    lp[j] = 0.3 + 0.05 * static_cast<double>(j % 4u);
    ln[j] = 0.25 + 0.05 * static_cast<double>((j + 1u) % 4u);
    rho[j] = 0.1;
    lo[j] = -1.5;
    hi[j] = 2.0;
  }
  for (uint64_t i = 0; i < n; ++i) {
    y[i] = 1.5 * X[0 * n + i] - 0.8 * X[5 * n + i] + rng_uniform(-0.1, 0.1);
  }

  /* Tier-2 mixed problem: [0..8) ELITIST_L12, [8..16) GROUP_SGL */
  std::vector<uint32_t> gptr = {0u, 8u, 16u};
  std::vector<uint32_t> gkind = {BWEN_KIND_ELITIST, BWEN_KIND_GROUP_SGL};
  std::vector<double> gw = {0.2, 0.3};
  auto prob_buf = encode_bwn1(n, p, 2ULL, X, y, lp, ln, rho, lo, hi,
                              gptr, gkind, gw);

  const double qnan = std::numeric_limits<double>::quiet_NaN();
  const double pinf = std::numeric_limits<double>::infinity();

  /* Fault 1: NaN */
  verify_fault_injection(prob_buf, n, p, 2ULL, lo, hi,
                         std::vector<double>(p, qnan),
                         std::vector<double>(n, qnan), "NaN");
  /* Fault 2: +Inf / -Inf */
  verify_fault_injection(prob_buf, n, p, 2ULL, lo, hi,
                         std::vector<double>(p, pinf),
                         std::vector<double>(n, -pinf), "+/-Inf");
  /* Fault 3: Extreme +-1e200 */
  verify_fault_injection(prob_buf, n, p, 2ULL, lo, hi,
                         std::vector<double>(p, 1e200),
                         std::vector<double>(n, -1e200), "+/-1e200");
  /* Fault 4: Box-infeasible */
  verify_fault_injection(prob_buf, n, p, 2ULL, lo, hi,
                         std::vector<double>(p, 99.0),
                         std::vector<double>(n, 0.0), "box-violating");
  /* Fault 5: Wrong support & poisoned dual */
  std::vector<double> wrong_b(p, 0.0), wrong_th(n, 50.0);
  wrong_b[3] = 1.8;
  wrong_b[11] = -1.2;
  verify_fault_injection(prob_buf, n, p, 2ULL, lo, hi,
                         wrong_b, wrong_th, "wrong-support");

  std::printf("      PASS (100%% fail-closed rollback & certified convergence)\n");
}

int main() {
  test_vulkan_probe_and_dispatch();
  test_sell32_zipf_parity();
  test_elitist_wave32_prox();
  test_adversarial_gpu_fault_injection();
  std::printf("ALL WAVE 4B GPU TESTS PASSED!\n");
  return 0;
}
