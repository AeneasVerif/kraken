/*
 * test_bwen_varpro_shift_apply.cpp - ASan + UBSan + -Wall -Wextra -Werror
 * verification tests for the verified opt-in Stage-2 1D Wavelength-Shift
 * Applier (bwen_varpro_shift_apply.h, SHF1) + E2E chaining with DualShard
 * and L0C1 checkers.
 *
 * Compile & run (sanitized):
 *   g++ -std=c++17 -O2 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
 *       -fno-omit-frame-pointer -I../../../Frontend/C0 -I../Interval \
 *       -I../Src/c0 -I../Src/Stage1Untrusted/c0 \
 *       test_bwen_varpro_shift_apply.cpp -o /tmp/test_shf1 -lm && /tmp/test_shf1
 */

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>

#include "bwen_varpro_shift_apply.h"
#include "bwen_dual_shard.h"
#include "bwen_solver.h"
#include "bwen_l0_card_fast.h"
#include "bwen_l0_card_checker.h"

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

static void wr_u64(std::vector<u8> &b, size_t off, u64 v) {
  std::memcpy(b.data() + off, &v, 8);
}
static void wr_f64(std::vector<u8> &b, size_t off, f64 v) {
  std::memcpy(b.data() + off, &v, 8);
}
static void wr_u32(std::vector<u8> &b, size_t off, u32 v) {
  std::memcpy(b.data() + off, &v, 4);
}
static u64 rd_u64(const u8 *b, size_t off) {
  u64 v = 0;
  std::memcpy(&v, b + off, 8);
  return v;
}
static f64 rd_f64(const u8 *b, size_t off) {
  f64 v = 0;
  std::memcpy(&v, b + off, 8);
  return v;
}

static std::vector<u8> make_shf1(u64 mode, f64 delta_hat, f64 delta_max,
                                 u64 magic = BWEN_SHF_SHF1_MAGIC,
                                 u64 ver = BWEN_SHF_SHF1_VERSION) {
  std::vector<u8> buf(BWEN_SHF_SHF1_HDR_BYTES, 0);
  wr_u64(buf, 0, magic);
  wr_u64(buf, 8, (ver & 0xFFFFFFFFULL) | (mode << 32ULL));
  wr_f64(buf, 16, delta_hat);
  wr_f64(buf, 24, delta_max);
  return buf;
}

static std::vector<u8> make_bwn1(u64 n, u64 p, const std::vector<f64> &X,
                                 const std::vector<f64> &y,
                                 const std::vector<f64> &lp,
                                 const std::vector<f64> &ln,
                                 const std::vector<f64> &rho,
                                 const std::vector<f64> &lo,
                                 const std::vector<f64> &hi,
                                 const std::vector<u32> &gptr = {},
                                 const std::vector<u32> &gkind = {},
                                 const std::vector<f64> &gw = {}) {
  u64 ng = static_cast<u64>(gw.size());
  u64 sz = BWEN_SHF_BWN1_HDR_BYTES + n * p * 8ULL + n * 8ULL + p * 40ULL;
  if (ng > 0ULL) {
    sz += bwen_shf_align8((ng + 1ULL) * 4ULL) + bwen_shf_align8(ng * 4ULL) +
          ng * 8ULL;
  }
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, BWEN_SHF_BWN1_MAGIC);
  wr_u64(buf, 8, BWEN_SHF_BWN1_VERSION);
  wr_u64(buf, 16, n);
  wr_u64(buf, 24, p);
  wr_u64(buf, 32, ng);
  wr_u64(buf, 40, 0ULL);
  wr_u64(buf, 48, 0ULL);
  wr_u64(buf, 56, sz);
  size_t off = BWEN_SHF_BWN1_HDR_BYTES;
  auto put_f = [&](const std::vector<f64> &v) {
    std::memcpy(buf.data() + off, v.data(), v.size() * 8);
    off += v.size() * 8;
  };
  put_f(X); put_f(y); put_f(lp); put_f(ln); put_f(rho); put_f(lo); put_f(hi);
  if (ng > 0ULL) {
    for (size_t i = 0; i < gptr.size(); ++i) wr_u32(buf, off + i * 4, gptr[i]);
    off += bwen_shf_align8((ng + 1ULL) * 4ULL);
    for (size_t i = 0; i < gkind.size(); ++i) wr_u32(buf, off + i * 4, gkind[i]);
    off += bwen_shf_align8(ng * 4ULL);
    put_f(gw);
  }
  return buf;
}

static double ref_eval_lin(const double *y, int64_t n, int64_t idx) {
  if (idx >= 0 && idx < n) return y[idx];
  if (idx < 0) return y[0] + static_cast<double>(idx) * (y[1] - y[0]);
  return y[n - 1] + static_cast<double>(idx - (n - 1)) * (y[n - 1] - y[n - 2]);
}

static std::vector<double> ref_shift_cr(const std::vector<double> &y,
                                        double s) {
  int64_t n = static_cast<int64_t>(y.size());
  int64_t k = static_cast<int64_t>(std::floor(s));
  double f = s - static_cast<double>(k);
  double f2 = f * f, f3 = f2 * f;
  double h[4] = {
      0.5 * (-f + 2.0 * f2 - f3),
      0.5 * (2.0 - 5.0 * f2 + 3.0 * f3),
      0.5 * (f + 4.0 * f2 - 3.0 * f3),
      0.5 * (-f2 + f3),
  };
  std::vector<double> out(y.size(), 0.0);
  for (int64_t i = 0; i < n; ++i) {
    out[static_cast<size_t>(i)] =
        h[0] * ref_eval_lin(y.data(), n, i + k - 1) +
        h[1] * ref_eval_lin(y.data(), n, i + k) +
        h[2] * ref_eval_lin(y.data(), n, i + k + 1) +
        h[3] * ref_eval_lin(y.data(), n, i + k + 2);
  }
  return out;
}

static void test_delta_zero_identity() {
  const u64 n = 16, p = 3;
  std::vector<f64> X(n * p), y(n);
  for (u64 k = 0; k < n * p; ++k) X[k] = 0.25 * static_cast<f64>(k) - 1.5;
  for (u64 i = 0; i < n; ++i) y[i] = std::sin(0.3 * static_cast<f64>(i)) + 2.0;
  std::vector<f64> lp(p, 0.1), ln(p, 0.2), rho(p, 0.05), lo(p, 0.0);
  std::vector<f64> hi(p, std::numeric_limits<f64>::infinity());
  std::vector<u32> gptr = {0u, 2u, 3u}, gkind = {0u, 2u};
  std::vector<f64> gw = {0.0, 0.3};
  auto prob = make_bwn1(n, p, X, y, lp, ln, rho, lo, hi, gptr, gkind, gw);

  for (u64 mode = 0; mode <= 1; ++mode) {
    auto shf = make_shf1(mode, 0.0, 2.5);
    std::vector<u8> work(BWEN_SHF_OUT_HDR_BYTES + prob.size(), 0xAA);
    u64 rc = bwen_varpro_shift_apply_bytes(
        prob.data(), prob.size(), shf.data(), shf.size(),
        work.data(), work.size());
    EXPECT(rc == 1ULL, "delta=0 must succeed");
    EXPECT(rd_u64(work.data(), 0) == 1ULL, "status == 1");
    EXPECT(rd_f64(work.data(), 8) == 0.0, "apply_y_err2_hi == 0.0");
    EXPECT(rd_f64(work.data(), 16) == 0.0, "max_row_err_hi == 0.0");
    EXPECT(rd_f64(work.data(), 24) == 0.0, "delta_hat == 0.0");
    EXPECT(rd_u64(work.data(), 32) == mode, "mode echoed");
    EXPECT(rd_u64(work.data(), 40) == n, "n echoed");
    EXPECT(rd_u64(work.data(), 48) == p, "p echoed");
    EXPECT(rd_u64(work.data(), 56) == prob.size(), "out_bwn1_len == plen");
    EXPECT(std::memcmp(work.data() + BWEN_SHF_OUT_HDR_BYTES,
                       prob.data(), prob.size()) == 0,
           "delta=0 must emit bit-exact BWN1 copy");
  }
}

static void test_affine_baseline_reproduction() {
  const u64 n = 20;
  const f64 c0 = 3.25, c1 = -0.75;
  std::vector<f64> y(n), y_out(n, 0.0);
  for (u64 i = 0; i < n; ++i) y[i] = c0 + c1 * static_cast<f64>(i);
  const f64 deltas[] = {0.0, 0.375, -0.375, 1.25, -2.625, 4.0, -4.0,
                        1e-16, -1e-16, std::ldexp(1.0, -54), -std::ldexp(1.0, -54)};
  for (f64 d : deltas) {
    f64 err_scratch[10] = {};
    bool ok = bwen_shf_apply_vec(
        y.data(), y_out.data(), n, d, BWEN_SHF_MODE_CATMULL_LIN_EXTRAP,
        err_scratch);
    EXPECT(ok, "affine catmull apply must succeed");
    f64 sum_e2 = 0.0, max_e = 0.0;
    for (u64 i = 0; i < n; ++i) {
      f64 exact = c0 + c1 * (static_cast<f64>(i) - d);
      f64 e = std::fabs(y_out[i] - exact);
      EXPECT(e <= 1e-12, "affine reproduction error must be near machine eps");
      EXPECT(e <= err_scratch[1] + 1e-15, "row err bounded by max_row_err_hi");
      sum_e2 += e * e;
      if (e > max_e) max_e = e;
    }
    EXPECT(sum_e2 <= err_scratch[0] + 1e-28, "l2^2 err bounded by err_pair[0]");
  }
}

static void test_linear_nonneg_and_linf_bounds() {
  const u64 n = 24;
  const f64 B = 5.5;
  std::vector<f64> y(n), y_out(n, -1.0);
  for (u64 i = 0; i < n; ++i) {
    y[i] = (i % 3 == 0) ? 0.0 : ((i % 5 == 0) ? B : (0.5 * B * (1.0 + std::sin(static_cast<f64>(i)))));
  }
  const f64 deltas[] = {-4.0, -2.3, -0.5, -1e-15, 0.0, 1e-15, 0.7, 3.1, 4.0};
  for (f64 d : deltas) {
    f64 err_scratch[10] = {};
    bool ok = bwen_shf_apply_vec(
        y.data(), y_out.data(), n, d, BWEN_SHF_MODE_LINEAR_CLAMP, err_scratch);
    EXPECT(ok, "linear clamp apply must succeed");
    for (u64 i = 0; i < n; ++i) {
      EXPECT(y_out[i] >= 0.0, "linear clamp preserves nonnegativity");
      EXPECT(y_out[i] <= B + 1e-15, "linear clamp preserves [0, B]");
    }
  }
}

static void test_catmull_vs_analytical_gaussian() {
  const u64 n = 64;
  const f64 mu = 31.0, sig = 5.5, delta = 0.65;
  std::vector<f64> y(n), y_out(n, 0.0);
  for (u64 i = 0; i < n; ++i) {
    f64 z = (static_cast<f64>(i) - mu) / sig;
    y[i] = std::exp(-0.5 * z * z);
  }
  f64 err_scratch[10] = {};
  bool ok = bwen_shf_apply_vec(
      y.data(), y_out.data(), n, delta, BWEN_SHF_MODE_CATMULL_LIN_EXTRAP,
      err_scratch);
  EXPECT(ok, "gaussian shift must succeed");
  auto ref = ref_shift_cr(y, -delta);
  f64 max_vs_ref = 0.0, max_vs_ana = 0.0;
  for (u64 i = 0; i < n; ++i) {
    f64 dr = std::fabs(y_out[i] - ref[i]);
    if (dr > max_vs_ref) max_vs_ref = dr;
    f64 z = (static_cast<f64>(i) - delta - mu) / sig;
    f64 ana = std::exp(-0.5 * z * z);
    f64 da = std::fabs(y_out[i] - ana);
    if (da > max_vs_ana) max_vs_ana = da;
  }
  EXPECT(max_vs_ref <= 1e-14, "matches reference Catmull-Rom to ~1e-14");
  EXPECT(max_vs_ana <= 1e-3, "accurately approximates analytical shifted Gaussian");
  EXPECT(err_scratch[1] <= 1e-12, "tight certified row error bound");
  EXPECT(err_scratch[0] <= 1e-22, "tight certified l2^2 error bound");
}

static void test_e2e_chain_dual_shard_and_l0c1() {
  const u64 n = 48, p = 4;
  const f64 true_delta = 0.75;
  const f64 centers[4] = {10.0, 20.0, 30.0, 38.0};
  std::vector<f64> X(n * p, 0.0), y_shifted_obs(n, 0.0);
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) {
      f64 z = (static_cast<f64>(i) - centers[j]) / 3.5;
      X[j * n + i] = std::exp(-0.5 * z * z);
    }
  }
  /* Observed y[i] = 2.0 * X_0(i + true_delta) + 1.5 * X_2(i + true_delta). */
  for (u64 i = 0; i < n; ++i) {
    f64 z0 = (static_cast<f64>(i) + true_delta - centers[0]) / 3.5;
    f64 z2 = (static_cast<f64>(i) + true_delta - centers[2]) / 3.5;
    y_shifted_obs[i] = 2.0 * std::exp(-0.5 * z0 * z0) +
                       1.5 * std::exp(-0.5 * z2 * z2);
  }
  std::vector<f64> lp(p, 0.01), ln(p, 0.01), rho(p, 0.02), lo(p, 0.0);
  std::vector<f64> hi(p, 10.0);
  auto prob = make_bwn1(n, p, X, y_shifted_obs, lp, ln, rho, lo, hi);
  auto shf = make_shf1(BWEN_SHF_MODE_CATMULL_LIN_EXTRAP, true_delta, 2.0);
  std::vector<u8> shf_work(BWEN_SHF_OUT_HDR_BYTES + prob.size(), 0);
  u64 rc_shf = bwen_varpro_shift_apply_bytes(
      prob.data(), prob.size(), shf.data(), shf.size(),
      shf_work.data(), shf_work.size());
  EXPECT(rc_shf == 1ULL, "SHF1 applier must succeed");
  const u8 *p_shifted = shf_work.data() + BWEN_SHF_OUT_HDR_BYTES;
  const u64 p_shifted_len = rd_u64(shf_work.data(), 56);
  EXPECT(p_shifted_len == prob.size(), "shifted BWN1 length matches");

  /* 1. Chain into verified Stage-2 DualShard convex checker! */
  std::vector<u8> aux(24ULL, 0u);
  wr_f64(aux, 0ULL, 1e-8);
  wr_u64(aux, 8ULL, 10000ULL);
  wr_u64(aux, 16ULL, 5ULL);
  std::vector<u8> s1_work(bwen_solver_work_bytes(n, p, 0ULL, 5u), 0u);
  u64 rc_s1 = bwen_solve_and_check_bytes(
      p_shifted, p_shifted_len, aux.data(), aux.size(),
      s1_work.data(), s1_work.size());
  EXPECT(rc_s1 == 1ULL, "Stage-1 convex solver must solve P_shifted");
  std::vector<f64> beta(p, 0.0), theta(n, 0.0);
  std::memcpy(beta.data(), s1_work.data() + BWEN_OUT_HDR_BYTES, p * 8ULL);
  std::memcpy(theta.data(), s1_work.data() + BWEN_OUT_HDR_BYTES + p * 8ULL, n * 8ULL);
  std::vector<u8> cert_ds(16 + (p + n) * 8, 0);
  wr_f64(cert_ds, 0, 1e-6);
  wr_u64(cert_ds, 8, BWEN_DS_FLAG_COL_MODE);
  std::memcpy(cert_ds.data() + 16, beta.data(), p * 8);
  std::memcpy(cert_ds.data() + 16 + p * 8, theta.data(), n * 8);
  std::vector<u8> ds_work(bwen_dual_shard_single_work_bytes(n, p, BWEN_DS_FLAG_COL_MODE), 0);
  u64 rc_ds = bwen_dual_shard_check_single_bytes(
      p_shifted, p_shifted_len, cert_ds.data(), cert_ds.size(),
      ds_work.data(), ds_work.size());
  EXPECT(rc_ds == 1ULL, "DualShard Stage-2 must certify P_shifted");
  EXPECT(rd_u64(ds_work.data(), 0) == 1ULL, "DualShard certified == 1");
  EXPECT(std::fabs(beta[0] - 2.0) < 0.08 && std::fabs(beta[2] - 1.5) < 0.08,
         "Recovered shifted amplitudes near (2.0, 1.5)");

  /* 2. Chain into verified Stage-2 L0C1 proof-tree checker + verify strict
   *    improvement over unshifted delta = 0! */
  auto run_l0c1 = [&](const u8 *pb, u64 plen, f64 &out_pHi, f64 &out_dLo) -> bool {
    std::vector<f64> lam0(p, 0.05);
    std::vector<u8> fcfg(L0_CARD_FAST_CFG_HDR + p * 8, 0);
    wr_f64(fcfg, 0, 1e-5);
    wr_u64(fcfg, 8, 20000ULL);
    wr_u64(fcfg, 16, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
                     L0_CARD_FAST_FLAG_EMIT_L0C1);
    wr_u64(fcfg, 24, 2ULL);
    wr_u64(fcfg, 32, 1ULL);
    std::memcpy(fcfg.data() + L0_CARD_FAST_CFG_HDR, lam0.data(), p * 8);
    u64 base = bwen_l0_card_fast_work_bytes(n, p, 2ULL, 1ULL);
    std::vector<u8> w1(base + 32ULL * 1024ULL * 1024ULL, 0);
    u64 rc1 = bwen_l0_card_fast_solve_bytes(pb, plen, fcfg.data(), fcfg.size(),
                                            w1.data(), w1.size());
    if (rc1 != 1ULL) {
      std::fprintf(stderr, "  l0c1 s1 failed rc1=%llu err=%llu\n",
                   (unsigned long long)rc1, (unsigned long long)rd_u64(w1.data(), 32));
      return false;
    }
    u64 clen = rd_u64(w1.data(), base);
    if (clen == 0ULL || base + 8ULL + clen > w1.size()) {
      std::fprintf(stderr, "  l0c1 bad clen=%llu\n", (unsigned long long)clen);
      return false;
    }
    std::vector<u8> cert(w1.data() + base + 8ULL, w1.data() + base + 8ULL + clen);
    u64 flags2 = rd_u64(cert.data(), 24);
    u64 m2 = (flags2 >> 8ULL) & 255ULL;
    u64 md2 = (flags2 >> 16ULL) & 65535ULL;
    u64 obbt_ex = ((flags2 & L0C1_FLAG_OBBT) != 0ULL) ? (p * 8ULL) : 0ULL;
    u64 w2b = l0c1_work_bytes(n, p, m2, md2) + obbt_ex;
    std::vector<u8> w2(w2b + 64ULL, 0);
    u64 rc2 = bwen_l0_card_check_bytes(pb, plen, cert.data(), cert.size(),
                                       w2.data(), w2b);
    if (rc2 != 1ULL) {
      std::fprintf(stderr, "  l0c1 s2 failed rc2=%llu err=%llu\n",
                   (unsigned long long)rc2, (unsigned long long)rd_u64(w2.data(), 32));
      return false;
    }
    out_dLo = rd_f64(w2.data(), 8);
    out_pHi = rd_f64(w2.data(), 16);
    return true;
  };
  f64 pHi_sh = 0.0, dLo_sh = 0.0, pHi_0 = 0.0, dLo_0 = 0.0;
  EXPECT(run_l0c1(p_shifted, p_shifted_len, pHi_sh, dLo_sh),
         "L0C1 Stage-2 must certify P_shifted");
  EXPECT(run_l0c1(prob.data(), prob.size(), pHi_0, dLo_0),
         "L0C1 Stage-2 must certify unshifted P(0)");
  EXPECT(pHi_sh < dLo_0,
         "Certified strict improvement: pool.pHi(delta_hat) < P_lo(0)");
}

static void test_hostile_rejections() {
  const u64 n = 8, p = 2;
  std::vector<f64> X(n * p, 1.0), y(n, 0.5);
  std::vector<f64> lp(p, 0.0), ln(p, 0.0), rho(p, 0.1), lo(p, 0.0), hi(p, 10.0);
  auto prob = make_bwn1(n, p, X, y, lp, ln, rho, lo, hi);
  auto shf = make_shf1(BWEN_SHF_MODE_CATMULL_LIN_EXTRAP, 0.5, 2.0);
  std::vector<u8> work(BWEN_SHF_OUT_HDR_BYTES + prob.size(), 0);
  const f64 qnan = std::numeric_limits<f64>::quiet_NaN();
  const f64 pinf = std::numeric_limits<f64>::infinity();
  const f64 ninf = -std::numeric_limits<f64>::infinity();

  auto check_rej = [&](const u8 *pb, u64 pl, const u8 *sb, u64 sl,
                       u8 *wb, u64 wl, const char *label) {
    u64 rc = bwen_varpro_shift_apply_bytes(pb, pl, sb, sl, wb, wl);
    EXPECT(rc == 0ULL, label);
    if (wb != nullptr && wl >= 64ULL && (reinterpret_cast<uintptr_t>(wb) & 7ULL) == 0ULL) {
      EXPECT(rd_u64(wb, 0) == 0ULL, "rejected status must be 0");
    }
  };

  /* |delta| > delta_max */
  auto s_over = make_shf1(1ULL, 2.1, 2.0);
  check_rej(prob.data(), prob.size(), s_over.data(), s_over.size(),
            work.data(), work.size(), "|delta| > delta_max rejected");
  auto s_over_neg = make_shf1(1ULL, -2.1, 2.0);
  check_rej(prob.data(), prob.size(), s_over_neg.data(), s_over_neg.size(),
            work.data(), work.size(), "|-delta| > delta_max rejected");

  /* delta_max > 4.0 and delta_max < 0 */
  auto s_dmax5 = make_shf1(1ULL, 0.5, 4.0001);
  check_rej(prob.data(), prob.size(), s_dmax5.data(), s_dmax5.size(),
            work.data(), work.size(), "delta_max > 4.0 rejected");
  auto s_dmax_neg = make_shf1(1ULL, 0.0, -0.1);
  check_rej(prob.data(), prob.size(), s_dmax_neg.data(), s_dmax_neg.size(),
            work.data(), work.size(), "delta_max < 0 rejected");

  /* NaN / Inf in delta_hat, delta_max */
  for (f64 bad : {qnan, pinf, ninf}) {
    auto sb1 = make_shf1(1ULL, bad, 2.0);
    check_rej(prob.data(), prob.size(), sb1.data(), sb1.size(),
              work.data(), work.size(), "non-finite delta_hat rejected");
    auto sb2 = make_shf1(1ULL, 0.0, bad);
    check_rej(prob.data(), prob.size(), sb2.data(), sb2.size(),
              work.data(), work.size(), "non-finite delta_max rejected");
  }

  /* Invalid mode >= 2, bad ver, bad magic */
  auto s_m2 = make_shf1(2ULL, 0.5, 2.0);
  check_rej(prob.data(), prob.size(), s_m2.data(), s_m2.size(),
            work.data(), work.size(), "mode >= 2 rejected");
  auto s_v2 = make_shf1(0ULL, 0.5, 2.0, BWEN_SHF_SHF1_MAGIC, 2ULL);
  check_rej(prob.data(), prob.size(), s_v2.data(), s_v2.size(),
            work.data(), work.size(), "ver != 1 rejected");
  auto s_mag = make_shf1(0ULL, 0.5, 2.0, 0x12345678ULL, 1ULL);
  check_rej(prob.data(), prob.size(), s_mag.data(), s_mag.size(),
            work.data(), work.size(), "bad SHF1 magic rejected");

  /* NaN / Inf in X and y */
  for (f64 bad : {qnan, pinf, ninf}) {
    auto Xb = X; Xb[3] = bad;
    auto pb = make_bwn1(n, p, Xb, y, lp, ln, rho, lo, hi);
    check_rej(pb.data(), pb.size(), shf.data(), shf.size(),
              work.data(), work.size(), "non-finite X rejected");
    auto yb = y; yb[4] = bad;
    auto pby = make_bwn1(n, p, X, yb, lp, ln, rho, lo, hi);
    check_rej(pby.data(), pby.size(), shf.data(), shf.size(),
              work.data(), work.size(), "non-finite y rejected");
  }

  /* n < 2 */
  auto p_n1 = make_bwn1(1ULL, 1ULL, {1.0}, {1.0}, {0.0}, {0.0}, {0.1}, {0.0}, {1.0});
  check_rej(p_n1.data(), p_n1.size(), shf.data(), shf.size(),
            work.data(), work.size(), "n < 2 rejected");

  /* Truncated / unaligned / NULL buffers */
  check_rej(prob.data(), prob.size() - 8, shf.data(), shf.size(),
            work.data(), work.size(), "truncated prob_buf rejected");
  check_rej(prob.data(), prob.size(), shf.data(), 24ULL,
            work.data(), work.size(), "truncated shf_buf rejected");
  check_rej(prob.data(), prob.size(), shf.data(), shf.size(),
            work.data(), BWEN_SHF_OUT_HDR_BYTES + prob.size() - 8,
            "undersized work rejected");
  std::vector<u8> unal_shf(40, 0);
  std::memcpy(unal_shf.data() + 1, shf.data(), 32);
  check_rej(prob.data(), prob.size(), unal_shf.data() + 1, 32ULL,
            work.data(), work.size(), "unaligned shf_buf rejected");
  check_rej(nullptr, prob.size(), shf.data(), shf.size(),
            work.data(), work.size(), "NULL prob_buf rejected");
  check_rej(prob.data(), prob.size(), nullptr, shf.size(),
            work.data(), work.size(), "NULL shf_buf rejected");
  check_rej(prob.data(), prob.size(), shf.data(), shf.size(),
            nullptr, work.size(), "NULL work rejected");
}

}  // namespace

int main() {
  RUN_TEST(test_delta_zero_identity);
  RUN_TEST(test_affine_baseline_reproduction);
  RUN_TEST(test_linear_nonneg_and_linf_bounds);
  RUN_TEST(test_catmull_vs_analytical_gaussian);
  RUN_TEST(test_e2e_chain_dual_shard_and_l0c1);
  RUN_TEST(test_hostile_rejections);
  std::printf("== test_bwen_varpro_shift_apply: %d passed, %d failed ==\n",
              g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
