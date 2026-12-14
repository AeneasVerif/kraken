/*
 * test_bwen.cpp - Comprehensive unit, variant, edge-case, and adversarial
 * certificate test suite for iv64.h, bwen_checker.h, and bwen_solver.h.
 *
 * Compile & run:
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,address \
 *       -I../../../Frontend/C0 test_bwen.cpp -o /tmp/test_bwen && /tmp/test_bwen
 */

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>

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

/* Deterministic SplitMix64 + Box-Muller Gaussian PRNG */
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

  void init_basic(u64 n_, u64 p_, u64 seed, f64 corr = 0.0) {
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
        for (u64 i = 0; i < n; ++i) {
          X[j * n + i] = rng.normal() * inv_sn;
        }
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
    /* Plant sparse ground truth + noise */
    u64 k = (p < 8ULL) ? p : (p / 8ULL);
    if (k == 0ULL) { k = 1ULL; }
    for (u64 j = 0; j < k; ++j) {
      f64 coeff = ((j & 1ULL) == 0ULL ? 1.5 : -1.2) * (1.0 + 0.3 * (f64)(j % 5ULL));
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

  /* Pack into canonical BWN1 8-byte-aligned byte vector */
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

struct SolveOut {
  u64 status = 0;
  f64 D_lo = 0.0;
  f64 P_hi = 0.0;
  f64 gap_hi = 0.0;
  u64 iters = 0;
  u64 screened = 0;
  std::vector<f64> beta;
  std::vector<f64> theta;
  std::vector<u8> screen;
};

SolveOut run_solve(const TestProb &tp, f64 tol, u64 max_iters = 8000ULL,
                   u32 m = 5u, bool enable_screen = true,
                   const std::vector<f64> *warm = nullptr) {
  std::vector<u8> pbuf = tp.pack_bytes();
  u64 alen = 24ULL + (warm != nullptr ? tp.p * 8ULL : 0ULL);
  std::vector<u8> abuf(alen, 0u);
  bwen_wr_f64(abuf.data(), 0ULL, tol);
  bwen_wr_u64(abuf.data(), 8ULL, max_iters);
  u64 fm = (u64)m | (enable_screen ? 0ULL : 0x100ULL);
  bwen_wr_u64(abuf.data(), 16ULL, fm);
  if (warm != nullptr) {
    std::memcpy(abuf.data() + 24ULL, warm->data(), tp.p * sizeof(f64));
  }

  u64 wlen = bwen_solver_work_bytes(tp.n, tp.p, tp.n_groups, m);
  std::vector<u8> work(wlen, 0u);

  SolveOut res;
  res.status = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                          abuf.data(), abuf.size(),
                                          work.data(), work.size());
  res.D_lo = bwen_rd_f64(work.data(), 8ULL);
  res.P_hi = bwen_rd_f64(work.data(), 16ULL);
  res.gap_hi = bwen_rd_f64(work.data(), 24ULL);
  res.iters = bwen_rd_u64(work.data(), 32ULL);
  res.screened = bwen_rd_u64(work.data(), 40ULL);

  res.beta.resize(tp.p);
  res.theta.resize(tp.n);
  res.screen.resize(tp.p);
  std::memcpy(res.beta.data(), work.data() + 64ULL, tp.p * sizeof(f64));
  std::memcpy(res.theta.data(), work.data() + 64ULL + tp.p * 8ULL, tp.n * sizeof(f64));
  std::memcpy(res.screen.data(), work.data() + 64ULL + (tp.p + tp.n) * 8ULL, tp.p);
  return res;
}

/* Independently check (beta, theta) via bwen_check_bytes (both explicit & auto-derived) */
u64 run_check_bytes(const TestProb &tp, const std::vector<f64> &beta,
                    const std::vector<f64> *theta, f64 tol,
                    f64 *gap_out = nullptr, u64 *err_out = nullptr) {
  std::vector<u8> pbuf = tp.pack_bytes();
  bool has_t = (theta != nullptr);
  u64 clen = 16ULL + tp.p * 8ULL + (has_t ? tp.n * 8ULL : 0ULL);
  std::vector<u8> cbuf(clen, 0u);
  bwen_wr_f64(cbuf.data(), 0ULL, tol);
  bwen_wr_u64(cbuf.data(), 8ULL, has_t ? 1ULL : 0ULL);
  std::memcpy(cbuf.data() + 16ULL, beta.data(), tp.p * sizeof(f64));
  if (has_t) {
    std::memcpy(cbuf.data() + 16ULL + tp.p * 8ULL, theta->data(), tp.n * sizeof(f64));
  }
  u64 wlen = bwen_check_work_bytes(tp.n);
  std::vector<u8> work(wlen, 0u);
  u64 ok = bwen_check_bytes(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                            work.data(), work.size());
  if (gap_out != nullptr) { *gap_out = bwen_rd_f64(work.data(), 24ULL); }
  if (err_out != nullptr) { *err_out = bwen_rd_u64(work.data(), 32ULL); }
  return ok;
}

/* ========================================================================= */
/* 1. iv64.h Unit Tests                                                      */
/* ========================================================================= */

void test_iv64_next_up_dn() {
  f64 vals[] = {
      0.0, -0.0, iv_eta(), -iv_eta(),
      c0_bits_to_f64(0x000FFFFFFFFFFFFFULL), /* max subnormal */
      c0_bits_to_f64(0x0010000000000000ULL), /* min normal */
      -c0_bits_to_f64(0x000FFFFFFFFFFFFFULL),
      -c0_bits_to_f64(0x0010000000000000ULL),
      0.5, 1.0, 2.0, -0.5, -1.0, -2.0, 3.14159265358979323846,
      c0_bits_to_f64(0x7FEFFFFFFFFFFFFFULL), /* +MAX_FINITE */
      c0_bits_to_f64(0xFFEFFFFFFFFFFFFFULL), /* -MAX_FINITE */
      iv_pinf(), iv_ninf()
  };
  for (f64 x : vals) {
    f64 up = f64_next_up(x);
    f64 dn = f64_next_dn(x);
    f64 ref_up = std::nextafter(x, std::numeric_limits<f64>::infinity());
    f64 ref_dn = std::nextafter(x, -std::numeric_limits<f64>::infinity());
    EXPECT(up == ref_up, "f64_next_up matches std::nextafter");
    EXPECT(dn == ref_dn, "f64_next_dn matches std::nextafter");
    if (iv_is_finite(x)) {
      EXPECT(dn < x && x < up, "strict bracketing around finite x");
    }
  }
  /* NaN fail-closed */
  EXPECT(iv_is_nan(f64_next_up(iv_qnan())), "next_up(NaN) is NaN");
  EXPECT(iv_is_nan(f64_next_dn(iv_qnan())), "next_dn(NaN) is NaN");
  EXPECT(iv_is_nan(f64_next_up(c0_bits_to_f64(0x7FF0000000000001ULL))), "next_up(sNaN) is NaN");
  EXPECT(!iv_is_finite(iv_pinf()) && !iv_is_finite(iv_ninf()) && !iv_is_finite(iv_qnan()),
         "iv_is_finite rejects Inf/NaN");
  EXPECT(iv_is_inf(iv_pinf()) && iv_is_inf(iv_ninf()) && !iv_is_inf(iv_qnan()),
         "iv_is_inf classification");
  EXPECT(c0_f64_to_bits(iv_abs(-0.0)) == 0ULL, "iv_abs(-0.0) == +0.0");
}

void test_iv64_ops_and_dot() {
  /* Outward rounding verified against long double */
  f64 xs[] = {0.0, -0.0, 1.0, -1.0, 1.0 / 3.0, -1.0 / 7.0, 1e-200, -1e-200,
              1e200, 2.0, 0.5, 1.0 + 1e-15};
  for (f64 a : xs) {
    for (f64 b : xs) {
      long double la = (long double)a;
      long double lb = (long double)b;
      long double add_e = la + lb;
      EXPECT((long double)f64_add_lo(a, b) <= add_e &&
             add_e <= (long double)f64_add_hi(a, b), "add enclosure");
      long double sub_e = la - lb;
      EXPECT((long double)f64_sub_lo(a, b) <= sub_e &&
             sub_e <= (long double)f64_sub_hi(a, b), "sub enclosure");
      long double mul_e = la * lb;
      if (std::isfinite((double)mul_e)) {
        EXPECT((long double)f64_mul_lo(a, b) <= mul_e &&
               mul_e <= (long double)f64_mul_hi(a, b), "mul enclosure");
      }
      if (b != 0.0) {
        long double div_e = la / lb;
        if (std::isfinite((double)div_e)) {
          EXPECT((long double)f64_div_lo(a, b) <= div_e &&
                 div_e <= (long double)f64_div_hi(a, b), "div enclosure");
        }
      } else {
        EXPECT(iv_is_nan(f64_div_lo(a, 0.0)) && iv_is_nan(f64_div_hi(a, 0.0)),
               "div by zero fails closed");
      }
    }
    if (a >= 0.0) {
      long double sq_e = std::sqrt((long double)a);
      EXPECT((long double)f64_sqrt_lo(a) <= sq_e &&
             sq_e <= (long double)f64_sqrt_hi(a), "sqrt enclosure");
    } else {
      EXPECT(iv_is_nan(f64_sqrt_lo(a)) && iv_is_nan(f64_sqrt_hi(a)),
             "sqrt(neg) fails closed");
    }
  }
  EXPECT(f64_sqrt_lo(0.0) == 0.0 && f64_sqrt_hi(0.0) == 0.0, "sqrt(0) exact 0");

  /* Certified dot product tests */
  f64 lo = 0.0, hi = 0.0;
  EXPECT(iv_dot_f64(nullptr, nullptr, 0ULL, &lo, &hi) && lo == 0.0 && hi == 0.0,
         "dot n=0");

  /* Catastrophic cancellation: 1e16 + 1 - 1e16 = 1.0 */
  f64 ca[3] = {1e16, 1.0, -1e16};
  f64 cb[3] = {1.0, 1.0, 1.0};
  EXPECT(iv_dot_f64(ca, cb, 3ULL, &lo, &hi), "cancellation dot finite");
  EXPECT(lo <= 1.0 && 1.0 <= hi, "cancellation dot encloses exact 1.0");

  /* Subnormal underflow product: 1e-200 * 1e-200 = 1e-400 > 0 */
  f64 sa[4] = {1e-200, 1e-200, 1e-200, 1e-200};
  f64 sb[4] = {1e-200, 1e-200, 1e-200, 1e-200};
  EXPECT(iv_dot_f64(sa, sb, 4ULL, &lo, &hi), "subnormal dot finite");
  EXPECT(lo <= 0.0 && hi >= 4.0 * iv_eta(), "subnormal dot retains n*eta margin");

  /* Exact zero shortcut */
  f64 za[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
  f64 zb[5] = {1.0, 2.0, 3.0, 4.0, 5.0};
  EXPECT(iv_dot_f64(za, zb, 5ULL, &lo, &hi) && lo == 0.0 && hi == 0.0,
         "exact zero dot");

  /* Random dot products across lengths 1..257 verified against long double */
  Rng rng(42ULL);
  u64 lens[] = {1, 2, 3, 4, 5, 7, 15, 16, 63, 128, 257};
  for (u64 n : lens) {
    std::vector<f64> a(n), b(n);
    long double exact = 0.0L;
    for (u64 i = 0; i < n; ++i) {
      a[i] = rng.normal();
      b[i] = rng.normal();
      exact += (long double)a[i] * (long double)b[i];
    }
    EXPECT(iv_dot_f64(a.data(), b.data(), n, &lo, &hi), "random dot ok");
    EXPECT((long double)lo <= exact && exact <= (long double)hi,
           "random dot encloses long double exact");
  }

  /* Fail-closed checks: NaN, Inf, overflow, huge n */
  f64 na[2] = {1.0, iv_qnan()};
  f64 nb[2] = {1.0, 1.0};
  EXPECT(!iv_dot_f64(na, nb, 2ULL, &lo, &hi) && lo == iv_ninf() && hi == iv_pinf(),
         "dot NaN fails closed");
  f64 oa[2] = {1e308, 1e308};
  f64 ob[2] = {10.0, -10.0};
  EXPECT(!iv_dot_f64(oa, ob, 2ULL, &lo, &hi), "dot overflow fails closed");
  EXPECT(!iv_dot_f64(za, zb, IV64_DOT_MAX_N, &lo, &hi), "dot n*u >= 0.25 fails closed");
}

/* ========================================================================= */
/* 2. Variant Suite (Tier 1 BWEN + Tier 2 Elitist / Group / SGL)             */
/* ========================================================================= */

void test_ordinary_lasso_and_screening() {
  TestProb tp;
  tp.init_basic(60, 120, 101ULL);
  f64 lam = 0.15 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);

  SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
  EXPECT(out.status == 1ULL, "LASSO certified at 1e-12");
  EXPECT(out.gap_hi <= 1e-12 && out.gap_hi >= 0.0, "LASSO gap_hi in [0, 1e-12]");
  EXPECT(out.screened > 50ULL, "Gap-Safe screening pruned >50 coords");

  /* Verify every screened coordinate truly matches optimal value */
  for (u64 j = 0; j < tp.p; ++j) {
    if (out.screen[j] == BWEN_SCREEN_ZERO) {
      EXPECT(out.beta[j] == 0.0, "screened zero coord has beta == 0");
    }
  }
  /* Verify independent checker in both explicit-theta and auto-derived modes */
  EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL,
         "independent explicit-theta check");
  EXPECT(run_check_bytes(tp, out.beta, nullptr, 1e-12) == 1ULL,
         "independent auto-derived-theta check");
}

void test_weighted_adaptive_lasso_extreme() {
  TestProb tp;
  tp.init_basic(50, 80, 202ULL);
  f64 base = 0.05 * tp.max_xty();
  /* Extreme 1e6 weight ratios + lam_j == 0 with box bounds */
  for (u64 j = 0; j < tp.p; ++j) {
    if (j < 5ULL) {
      /* lam_j = 0 with finite box bounds */
      tp.lam_pos[j] = 0.0;
      tp.lam_neg[j] = 0.0;
      tp.lo[j] = -1.5;
      tp.hi[j] = 1.5;
    } else if (j < 15ULL) {
      tp.lam_pos[j] = base * 1e-3;
      tp.lam_neg[j] = base * 1e-3;
    } else if (j < 45ULL) {
      tp.lam_pos[j] = base;
      tp.lam_neg[j] = base;
    } else {
      tp.lam_pos[j] = base * 1e3;
      tp.lam_neg[j] = base * 1e3;
    }
  }

  SolveOut out = run_solve(tp, 1e-11, 15000ULL, 5u, true);
  EXPECT(out.status == 1ULL, "Weighted LASSO 1e6 ratio + lam=0 box certified");
  EXPECT(out.gap_hi <= 1e-11, "Weighted LASSO gap_hi <= 1e-11");
  for (u64 j = 0; j < 5ULL; ++j) {
    EXPECT(out.beta[j] >= -1.5 && out.beta[j] <= 1.5, "lam=0 coords in box");
  }
  EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-11) == 1ULL,
         "Weighted LASSO independent check");
}

void test_box_lasso_and_saturation_screening() {
  TestProb tp;
  tp.init_basic(50, 60, 303ULL);
  f64 lam = 0.04 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);
  for (u64 j = 0; j < tp.p; ++j) {
    if (j == 0ULL) {
      /* Strictly positive box */
      tp.lo[j] = 0.2;
      tp.hi[j] = 0.6;
    } else if (j == 1ULL) {
      /* Strictly negative box */
      tp.lo[j] = -0.6;
      tp.hi[j] = -0.2;
    } else if (j == 2ULL) {
      /* Fixed variable */
      tp.lo[j] = 0.5;
      tp.hi[j] = 0.5;
    } else {
      tp.lo[j] = -0.35;
      tp.hi[j] = 0.35;
    }
  }

  SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
  EXPECT(out.status == 1ULL, "Box-LASSO certified at 1e-12");
  EXPECT(out.gap_hi <= 1e-12, "Box-LASSO gap_hi <= 1e-12");
  EXPECT(out.beta[2ULL] == 0.5, "fixed variable preserved");
  u64 sat_cnt = 0ULL;
  for (u64 j = 0; j < tp.p; ++j) {
    EXPECT(tp.lo[j] <= out.beta[j] && out.beta[j] <= tp.hi[j], "box feasible");
    if (out.screen[j] == BWEN_SCREEN_LO) {
      EXPECT(out.beta[j] == tp.lo[j], "screened LO equals lo[j]");
      sat_cnt++;
    } else if (out.screen[j] == BWEN_SCREEN_HI) {
      EXPECT(out.beta[j] == tp.hi[j], "screened HI equals hi[j]");
      sat_cnt++;
    }
  }
  EXPECT(sat_cnt > 0ULL, "box-saturation screening fired on saturated bounds");
  EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL,
         "Box-LASSO independent check");
}

void test_nn_lasso_nnls_and_bvls() {
  /* 1. Non-Negative LASSO */
  {
    TestProb tp;
    tp.init_basic(60, 80, 404ULL);
    f64 lam = 0.1 * tp.max_xty();
    tp.lam_pos.assign(tp.p, lam);
    tp.lam_neg.assign(tp.p, lam);
    tp.lo.assign(tp.p, 0.0);
    tp.hi.assign(tp.p, iv_pinf());

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL, "NN-LASSO certified at 1e-12");
    for (u64 j = 0; j < tp.p; ++j) { EXPECT(out.beta[j] >= 0.0, "NN-LASSO beta >= 0"); }
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "NN-LASSO check");
  }

  /* 2. Pure NNLS (lam = 0, lo = 0, hi = +Inf) */
  {
    TestProb tp;
    tp.init_basic(60, 25, 405ULL);
    tp.lam_pos.assign(tp.p, 0.0);
    tp.lam_neg.assign(tp.p, 0.0);
    tp.lo.assign(tp.p, 0.0);
    tp.hi.assign(tp.p, iv_pinf());

    SolveOut out = run_solve(tp, 1e-11, 10000ULL, 5u, true);
    EXPECT(out.status == 1ULL, "NNLS certified at 1e-11");
    EXPECT(out.gap_hi <= 1e-11, "NNLS gap_hi <= 1e-11");
    for (u64 j = 0; j < tp.p; ++j) { EXPECT(out.beta[j] >= 0.0, "NNLS beta >= 0"); }
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-11) == 1ULL, "NNLS check");
  }

  /* 3. BVLS (lam = 0, rho = 0, finite boxes) */
  {
    TestProb tp;
    tp.init_basic(60, 40, 406ULL);
    tp.lam_pos.assign(tp.p, 0.0);
    tp.lam_neg.assign(tp.p, 0.0);
    tp.lo.assign(tp.p, -0.4);
    tp.hi.assign(tp.p, 0.7);

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL, "BVLS certified at 1e-12");
    EXPECT(out.gap_hi <= 1e-12, "BVLS gap_hi <= 1e-12");
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "BVLS check");
  }
}

void test_elastic_net_ridge_and_asymmetric() {
  /* 1. Elastic Net (heterogeneous rho) */
  {
    TestProb tp;
    tp.init_basic(60, 100, 505ULL);
    f64 lam = 0.08 * tp.max_xty();
    tp.lam_pos.assign(tp.p, lam);
    tp.lam_neg.assign(tp.p, lam);
    for (u64 j = 0; j < tp.p; ++j) {
      tp.rho[j] = 0.05 + 0.02 * (f64)(j % 5ULL);
    }
    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Elastic Net certified 1e-12");
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "EN check");
  }

  /* 2. Ridge Regression (lam = 0, rho > 0) */
  {
    TestProb tp;
    tp.init_basic(50, 40, 506ULL);
    tp.rho.assign(tp.p, 0.25);
    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Ridge certified 1e-12");
    /* Verify KKT stationarity: X^T (y - X beta) - rho * beta == 0 */
    for (u64 j = 0; j < tp.p; ++j) {
      f64 dot = 0.0;
      for (u64 i = 0; i < tp.n; ++i) { dot += tp.X[j * tp.n + i] * out.theta[i]; }
      EXPECT(std::fabs(dot - 0.25 * out.beta[j]) < 1e-6, "Ridge KKT stationarity");
    }
  }

  /* 3. Asymmetric L1 */
  {
    TestProb tp;
    tp.init_basic(60, 90, 507ULL);
    f64 m = tp.max_xty();
    for (u64 j = 0; j < tp.p; ++j) {
      tp.lam_pos[j] = ((j & 1ULL) == 0ULL) ? (0.05 * m) : (0.30 * m);
      tp.lam_neg[j] = ((j & 1ULL) == 0ULL) ? (0.30 * m) : (0.05 * m);
    }
    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Asymmetric L1 certified 1e-12");
    EXPECT(run_check_bytes(tp, out.beta, nullptr, 1e-12) == 1ULL, "Asym L1 auto check");
  }
}

void test_elitist_lasso() {
  /* 1. Pure Elitist / Exclusive LASSO */
  {
    TestProb tp;
    tp.init_basic(60, 60, 606ULL);
    tp.n_groups = 12ULL;
    tp.group_ptr.resize(tp.n_groups + 1ULL);
    tp.group_kind.assign(tp.n_groups, BWEN_KIND_ELITIST);
    tp.group_w.assign(tp.n_groups, 0.25);
    for (u64 g = 0; g <= tp.n_groups; ++g) { tp.group_ptr[g] = (u32)(g * 5ULL); }

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Pure Elitist certified 1e-12");
    EXPECT(out.screened > 15ULL, "Elitist Gap-Safe screening pruned inactive coords");
    for (u64 j = 0; j < tp.p; ++j) {
      if (out.screen[j] == BWEN_SCREEN_ZERO) {
        EXPECT(out.beta[j] == 0.0, "screened Elitist coord has beta == 0");
      }
    }
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "Elitist check");
  }

  /* 2. Hybrid Elitist + per-coord asymmetric L1 + box bounds + ridge */
  {
    TestProb tp;
    tp.init_basic(50, 40, 607ULL);
    tp.n_groups = 8ULL;
    tp.group_ptr.resize(tp.n_groups + 1ULL);
    tp.group_kind.assign(tp.n_groups, BWEN_KIND_ELITIST);
    tp.group_w.assign(tp.n_groups, 0.15);
    for (u64 g = 0; g <= tp.n_groups; ++g) { tp.group_ptr[g] = (u32)(g * 5ULL); }
    for (u64 j = 0; j < tp.p; ++j) {
      tp.lam_pos[j] = 0.02;
      tp.lam_neg[j] = 0.05;
      tp.rho[j] = 0.05;
      tp.lo[j] = -0.8;
      tp.hi[j] = 0.8;
    }

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Hybrid Elitist certified 1e-12");
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "Hybrid Elitist check");
  }
}

void test_group_lasso_and_sgl() {
  /* 1. Pure Group LASSO (varying group sizes 1, 2, 4, 8) */
  {
    TestProb tp;
    tp.init_basic(60, 75, 707ULL);
    u32 sizes[] = {1, 2, 4, 8, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5};
    tp.n_groups = 16ULL;
    tp.group_ptr.resize(tp.n_groups + 1ULL);
    tp.group_kind.assign(tp.n_groups, BWEN_KIND_GROUP_SGL);
    tp.group_w.resize(tp.n_groups);
    u32 acc = 0u;
    f64 base = 0.25 * tp.max_xty();
    for (u64 g = 0; g < tp.n_groups; ++g) {
      tp.group_ptr[g] = acc;
      acc += sizes[g];
      tp.group_w[g] = base * std::sqrt((f64)sizes[g]);
    }
    tp.group_ptr[tp.n_groups] = acc;

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Group LASSO certified 1e-12");
    EXPECT(out.screened > 20ULL, "Group LASSO Gap-Safe screening pruned groups");
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "Group LASSO check");
    EXPECT(run_check_bytes(tp, out.beta, nullptr, 1e-12) == 1ULL, "Group LASSO auto check");
  }

  /* 2. Sparse-Group LASSO (both group L2 and per-coord L1) */
  {
    TestProb tp;
    tp.init_basic(60, 80, 708ULL);
    f64 m = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.08 * m);
    tp.lam_neg.assign(tp.p, 0.08 * m);
    tp.n_groups = 16ULL;
    tp.group_ptr.resize(tp.n_groups + 1ULL);
    tp.group_kind.assign(tp.n_groups, BWEN_KIND_GROUP_SGL);
    tp.group_w.assign(tp.n_groups, 0.15 * m);
    for (u64 g = 0; g <= tp.n_groups; ++g) { tp.group_ptr[g] = (u32)(g * 5ULL); }

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "SGL certified 1e-12");
    EXPECT(out.screened > 20ULL, "SGL Gap-Safe screening active");
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "SGL check");
    EXPECT(run_check_bytes(tp, out.beta, nullptr, 1e-12) == 1ULL, "SGL auto check");
  }

  /* 3. Box-Constrained Elastic SGL */
  {
    TestProb tp;
    tp.init_basic(50, 40, 709ULL);
    f64 m = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.04 * m);
    tp.lam_neg.assign(tp.p, 0.04 * m);
    tp.rho.assign(tp.p, 0.05);
    tp.lo.assign(tp.p, -0.5);
    tp.hi.assign(tp.p, 0.5);
    tp.n_groups = 8ULL;
    tp.group_ptr.resize(tp.n_groups + 1ULL);
    tp.group_kind.assign(tp.n_groups, BWEN_KIND_GROUP_SGL);
    tp.group_w.assign(tp.n_groups, 0.10 * m);
    for (u64 g = 0; g <= tp.n_groups; ++g) { tp.group_ptr[g] = (u32)(g * 5ULL); }

    SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Box Elastic SGL certified 1e-12");
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "Box Elastic SGL check");
  }
}

void test_mixed_multi_block() {
  TestProb tp;
  tp.init_basic(60, 45, 808ULL);
  f64 m = tp.max_xty();
  tp.n_groups = 3ULL;
  tp.group_ptr = {0u, 15u, 30u, 45u};
  tp.group_kind = {BWEN_KIND_BWEN, BWEN_KIND_ELITIST, BWEN_KIND_GROUP_SGL};
  tp.group_w = {0.0, 0.20, 0.15 * m};
  for (u64 j = 0; j < 15ULL; ++j) {
    tp.lam_pos[j] = 0.05 * m;
    tp.lam_neg[j] = 0.10 * m;
    tp.lo[j] = -0.6;
    tp.hi[j] = 1.0;
  }
  for (u64 j = 30ULL; j < 45ULL; ++j) {
    tp.lam_pos[j] = 0.04 * m;
    tp.lam_neg[j] = 0.04 * m;
  }

  SolveOut out = run_solve(tp, 1e-12, 8000ULL, 5u, true);
  EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Mixed BWEN+Elitist+SGL certified 1e-12");
  EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-12) == 1ULL, "Mixed check");
}

void test_correlated_rank_deficient_p_gt_n() {
  TestProb tp;
  tp.init_basic(40, 200, 909ULL, 0.90);
  /* Inject exact duplicate columns (col 1 == col 0, col 5 == col 4) */
  for (u64 i = 0; i < tp.n; ++i) {
    tp.X[1ULL * tp.n + i] = tp.X[0ULL * tp.n + i];
    tp.X[5ULL * tp.n + i] = tp.X[4ULL * tp.n + i];
  }
  f64 lam = 0.10 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);

  SolveOut out_aa = run_solve(tp, 1e-12, 10000ULL, 5u, true);
  SolveOut out_no = run_solve(tp, 1e-12, 20000ULL, 0u, true);
  EXPECT(out_aa.status == 1ULL && out_aa.gap_hi <= 1e-12, "Correlated p>>n AA certified 1e-12");
  EXPECT(out_no.status == 1ULL && out_no.gap_hi <= 1e-12,
         "Correlated p>>n monotone certified 1e-12");
  EXPECT(std::fabs(out_aa.P_hi - out_no.P_hi) < 1e-10, "AA and monotone match optimal P*");
  std::printf("  (correlated p>>n: AA iters=%llu vs monotone iters=%llu)\n",
              (unsigned long long)out_aa.iters, (unsigned long long)out_no.iters);
}

void test_edge_cases_and_warm_start() {
  /* 1. y == 0 (instant 0-iter certification) */
  {
    TestProb tp;
    tp.init_basic(30, 40, 1001ULL);
    tp.y.assign(tp.n, 0.0);
    tp.lam_pos.assign(tp.p, 0.1);
    tp.lam_neg.assign(tp.p, 0.1);
    SolveOut out = run_solve(tp, 0.0, 100ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi == 0.0 && out.iters == 0ULL,
           "y == 0 certifies exact 0.0 gap at iter 0");
  }

  /* 2. Zero columns in LASSO, NNLS, Group LASSO, and Elitist */
  {
    TestProb tp;
    tp.init_basic(40, 30, 1002ULL);
    for (u64 i = 0; i < tp.n; ++i) {
      tp.X[0ULL * tp.n + i] = 0.0;
      tp.X[10ULL * tp.n + i] = 0.0;
      tp.X[11ULL * tp.n + i] = 0.0;
    }
    tp.lam_pos.assign(tp.p, 0.1 * tp.max_xty());
    tp.lam_neg.assign(tp.p, 0.1 * tp.max_xty());
    SolveOut out = run_solve(tp, 1e-12, 5000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.beta[0ULL] == 0.0 && out.beta[10ULL] == 0.0,
           "Zero columns in LASSO handled cleanly");
  }

  /* 3. Subnormal inputs */
  {
    TestProb tp;
    tp.init_basic(16, 12, 1003ULL);
    for (f64 &v : tp.X) { v *= 1e-310; }
    for (f64 &v : tp.y) { v *= 1e-310; }
    tp.lam_pos.assign(tp.p, 1e-315);
    tp.lam_neg.assign(tp.p, 1e-315);
    SolveOut out = run_solve(tp, 1e-12, 2000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-12, "Subnormal problem certified");
  }

  /* 4. Warm-start via aux buffer */
  {
    TestProb tp;
    tp.init_basic(50, 80, 1004ULL);
    f64 lam = 0.12 * tp.max_xty();
    tp.lam_pos.assign(tp.p, lam);
    tp.lam_neg.assign(tp.p, lam);
    SolveOut cold = run_solve(tp, 1e-12, 8000ULL, 5u, true);
    EXPECT(cold.status == 1ULL, "cold solve ok");
    SolveOut warm = run_solve(tp, 1e-12, 8000ULL, 5u, true, &cold.beta);
    EXPECT(warm.status == 1ULL && warm.iters == 0ULL, "exact warm-start exits at iter 0");
  }
}

/* ========================================================================= */
/* 3. Hostile / Corrupted Certificate & Wire Format Rejection Tests          */
/* ========================================================================= */

void test_hostile_certificates_rejected() {
  TestProb tp;
  tp.init_basic(40, 50, 2001ULL);
  f64 lam = 0.12 * tp.max_xty();
  tp.lam_pos.assign(tp.p, lam);
  tp.lam_neg.assign(tp.p, lam);
  tp.lo[0ULL] = -0.2;
  tp.hi[0ULL] = 0.2;

  SolveOut good = run_solve(tp, 1e-12, 8000ULL, 5u, true);
  EXPECT(good.status == 1ULL, "baseline good cert ok");

  u64 err = 0ULL;
  f64 gap = 0.0;

  /* 1. Primal box violation */
  {
    std::vector<f64> bad_b = good.beta;
    bad_b[0ULL] = 0.2 + 1e-9;
    EXPECT(run_check_bytes(tp, bad_b, &good.theta, 1e-3, &gap, &err) == 0ULL &&
           err == BWEN_ERR_PRIMAL_INFEAS, "reject primal hi violation");
    bad_b[0ULL] = -0.2 - 1e-9;
    EXPECT(run_check_bytes(tp, bad_b, &good.theta, 1e-3, &gap, &err) == 0ULL &&
           err == BWEN_ERR_PRIMAL_INFEAS, "reject primal lo violation");
  }

  /* 2. NaN and Inf in beta and theta */
  {
    std::vector<f64> bad_b = good.beta;
    bad_b[3ULL] = iv_qnan();
    EXPECT(run_check_bytes(tp, bad_b, &good.theta, 1e-3, &gap, &err) == 0ULL,
           "reject NaN beta");
    bad_b[3ULL] = iv_pinf();
    EXPECT(run_check_bytes(tp, bad_b, &good.theta, 1e-3, &gap, &err) == 0ULL,
           "reject +Inf beta");

    std::vector<f64> bad_t = good.theta;
    bad_t[0ULL] = iv_qnan();
    EXPECT(run_check_bytes(tp, good.beta, &bad_t, 1e-3, &gap, &err) == 0ULL,
           "reject NaN theta");
    bad_t[0ULL] = iv_ninf();
    EXPECT(run_check_bytes(tp, good.beta, &bad_t, 1e-3, &gap, &err) == 0ULL,
           "reject -Inf theta");
  }

  /* 3. Dual infeasibility (inflate theta so |X_j^T theta| > lam) */
  {
    std::vector<f64> bad_t = good.theta;
    for (f64 &v : bad_t) { v *= 1.01; }
    EXPECT(run_check_bytes(tp, good.beta, &bad_t, 1e6, &gap, &err) == 0ULL &&
           err == BWEN_ERR_DUAL_INFEAS, "reject dual-infeasible LASSO theta");
  }

  /* 4. Dual infeasibility on Group LASSO (inflate theta so ||X_g^T theta||_2 > w_g) */
  {
    TestProb gp;
    gp.init_basic(40, 40, 2002ULL);
    gp.n_groups = 8ULL;
    gp.group_ptr = {0u, 5u, 10u, 15u, 20u, 25u, 30u, 35u, 40u};
    gp.group_kind.assign(8ULL, BWEN_KIND_GROUP_SGL);
    gp.group_w.assign(8ULL, 0.2 * gp.max_xty());
    SolveOut ggood = run_solve(gp, 1e-12);
    EXPECT(ggood.status == 1ULL, "group baseline ok");
    std::vector<f64> bad_t = ggood.theta;
    for (f64 &v : bad_t) { v *= 1.05; }
    EXPECT(run_check_bytes(gp, ggood.beta, &bad_t, 1e6, &gap, &err) == 0ULL &&
           err == BWEN_ERR_DUAL_INFEAS, "reject dual-infeasible Group LASSO theta");
  }

  /* 5. Suboptimal primal rejected when gap > tol */
  {
    std::vector<f64> zero_b(tp.p, 0.0);
    EXPECT(run_check_bytes(tp, zero_b, &good.theta, 1e-6, &gap, &err) == 0ULL &&
           err == BWEN_ERR_GAP_ABOVE_TOL && gap > 1e-6,
           "reject suboptimal primal");
  }

  /* 6. Negative / NaN tol rejected */
  EXPECT(run_check_bytes(tp, good.beta, &good.theta, -1e-12) == 0ULL, "reject neg tol");
  EXPECT(run_check_bytes(tp, good.beta, &good.theta, iv_qnan()) == 0ULL, "reject NaN tol");

  /* 7. Corrupted BWN1 wire buffers */
  {
    std::vector<u8> pbuf = tp.pack_bytes();
    std::vector<u8> cbuf(16ULL + (tp.p + tp.n) * 8ULL, 0u);
    bwen_wr_f64(cbuf.data(), 0ULL, 1e-6);
    bwen_wr_u64(cbuf.data(), 8ULL, 1ULL);
    std::memcpy(cbuf.data() + 16ULL, good.beta.data(), tp.p * 8ULL);
    std::memcpy(cbuf.data() + 16ULL + tp.p * 8ULL, good.theta.data(), tp.n * 8ULL);
    std::vector<u8> work(bwen_check_work_bytes(tp.n), 0u);

    /* Bad magic */
    std::vector<u8> bad = pbuf;
    bwen_wr_u64(bad.data(), 0ULL, 0xDEADBEEFULL);
    EXPECT(bwen_check_bytes(bad.data(), bad.size(), cbuf.data(), cbuf.size(),
                            work.data(), work.size()) == 0ULL, "reject bad magic");
    /* Truncated prob */
    EXPECT(bwen_check_bytes(pbuf.data(), pbuf.size() - 8ULL, cbuf.data(), cbuf.size(),
                            work.data(), work.size()) == 0ULL, "reject truncated prob");
    /* Too-small work buffer */
    EXPECT(bwen_check_bytes(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                            work.data(), 64ULL) == 0ULL, "reject tiny work buf");
    /* NaN inside X */
    bad = pbuf;
    bwen_wr_f64(bad.data(), BWEN_WIRE_HDR_BYTES, iv_qnan());
    EXPECT(bwen_check_bytes(bad.data(), bad.size(), cbuf.data(), cbuf.size(),
                            work.data(), work.size()) == 0ULL, "reject NaN in X");
    /* Negative lambda */
    TestProb bad_lam = tp;
    bad_lam.lam_pos[0ULL] = -0.1;
    EXPECT(run_check_bytes(bad_lam, good.beta, &good.theta, 1.0) == 0ULL,
           "reject negative lambda");
    /* Inverted box lo > hi */
    TestProb bad_box = tp;
    bad_box.lo[1ULL] = 2.0;
    bad_box.hi[1ULL] = 1.0;
    EXPECT(run_check_bytes(bad_box, good.beta, &good.theta, 1.0) == 0ULL,
           "reject lo > hi");
  }
}

void test_proposal_only_and_verified_stage2() {
  /* 1. Tier-1 LASSO: Stage-1 BWEN_FLAG_PROPOSAL_ONLY -> Stage-2 verified 0-cycle */
  TestProb tp;
  tp.init_basic(120, 300, 3101ULL, 0.6);
  f64 lmax = tp.max_xty();
  tp.lam_pos.assign(tp.p, 0.15 * lmax);
  tp.lam_neg.assign(tp.p, 0.15 * lmax);

  std::vector<u8> pbuf = tp.pack_bytes();
  std::vector<u8> aux(24ULL, 0u);
  bwen_wr_f64(aux.data(), 0ULL, 1e-10);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, BWEN_FLAG_PROPOSAL_ONLY | 5ULL);

  u64 wlen = bwen_solver_work_bytes(tp.n, tp.p, tp.n_groups, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 rc1 = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                       aux.data(), aux.size(),
                                       work.data(), work.size());
  EXPECT(rc1 == 1ULL, "proposal-only Stage-1 rc == 1");
  EXPECT(bwen_rd_u64(work.data(), 0ULL) == 1ULL, "proposal-only header status == 1");
  EXPECT(bwen_rd_u64(work.data(), 40ULL) == 0ULL, "proposal-only skips cert_screen");
  EXPECT(bwen_rd_f64(work.data(), 24ULL) <= 1e-10, "proposal-only gap <= tol");

  /* Feed Stage-1 (beta, theta) into closed Stage-2 verified solver (warm_start == 2u) */
  std::vector<u8> vaux(24ULL + (tp.p + tp.n) * 8ULL, 0u);
  bwen_wr_f64(vaux.data(), 0ULL, 1e-10);
  bwen_wr_u64(vaux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(vaux.data(), 16ULL, 0ULL);
  std::memcpy(vaux.data() + 24ULL, work.data() + BWEN_OUT_HDR_BYTES,
              (tp.p + tp.n) * 8ULL);
  std::vector<u8> vwork(bwen_vsolv_work_bytes(tp.n, tp.p, tp.n_groups), 0u);
  u64 rc2 = bwen_vsolv_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                             vaux.data(), vaux.size(),
                                             vwork.data(), vwork.size());
  EXPECT(rc2 == 1ULL, "Stage-2 verified solver certified proposal");
  EXPECT(bwen_rd_u64(vwork.data(), 32ULL) == 0ULL, "Stage-2 certified in 0 cycles");
  EXPECT(bwen_rd_f64(vwork.data(), 24ULL) <= 1e-10, "Stage-2 cert gap <= tol");
}

void test_persistent_gram_and_cov_aa() {
  /* Case A: abalone-like n >> p (512 x 48, correlated) */
  {
    TestProb tp;
    tp.init_basic(512, 48, 3201ULL, 0.85);
    f64 lmax = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.02 * lmax);
    tp.lam_neg.assign(tp.p, 0.02 * lmax);
    SolveOut out = run_solve(tp, 1e-10, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-10,
           "persistent Gram 512x48 certified");
    f64 gap = 0.0;
    u64 err = 0ULL;
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-10, &gap, &err) == 1ULL,
           "persistent Gram 512x48 independent check");
  }
  /* Case B: lowered n >= 64 gate (96 x 32, correlated) */
  {
    TestProb tp;
    tp.init_basic(96, 32, 3202ULL, 0.80);
    f64 lmax = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.05 * lmax);
    tp.lam_neg.assign(tp.p, 0.05 * lmax);
    SolveOut out = run_solve(tp, 1e-10, 8000ULL, 5u, true);
    EXPECT(out.status == 1ULL && out.gap_hi <= 1e-10,
           "persistent Gram 96x32 certified");
    f64 gap = 0.0;
    u64 err = 0ULL;
    EXPECT(run_check_bytes(tp, out.beta, &out.theta, 1e-10, &gap, &err) == 1ULL,
           "persistent Gram 96x32 independent check");
  }
}

void test_lazy_group_gram_sgl() {
  TestProb gp;
  gp.init_basic(200, 200, 3301ULL, 0.4);
  f64 lmax = gp.max_xty();
  gp.n_groups = 40ULL;
  gp.group_ptr.resize(41ULL);
  for (u64 g = 0ULL; g <= 40ULL; ++g) { gp.group_ptr[g] = (u32)(g * 5ULL); }
  gp.group_kind.assign(40ULL, BWEN_KIND_GROUP_SGL);
  gp.group_w.assign(40ULL, 0.25 * lmax);
  gp.lam_pos.assign(gp.p, 0.08 * lmax);
  gp.lam_neg.assign(gp.p, 0.08 * lmax);

  SolveOut fast_out = run_solve(gp, 1e-10, 8000ULL, 5u, true);
  SolveOut mono_out = run_solve(gp, 1e-10, 8000ULL, 0u, true);
  EXPECT(fast_out.status == 1ULL && fast_out.gap_hi <= 1e-10,
         "lazy group Gram SGL fast certified");
  EXPECT(mono_out.status == 1ULL && mono_out.gap_hi <= 1e-10,
         "lazy group Gram SGL mono certified");
  f64 max_diff = 0.0;
  for (u64 j = 0ULL; j < gp.p; ++j) {
    f64 d = std::fabs(fast_out.beta[j] - mono_out.beta[j]);
    if (d > max_diff) { max_diff = d; }
  }
  EXPECT(max_diff < 1e-4, "lazy group Gram SGL agrees with monotone solution");
}

void test_regularization_path_bytes() {
  TestProb tp;
  tp.init_basic(120, 300, 3401ULL, 0.6);
  f64 lmax = tp.max_xty();
  tp.lam_pos.assign(tp.p, lmax);
  tp.lam_neg.assign(tp.p, lmax);

  const f64 scales[6] = {0.80, 0.50, 0.30, 0.15, 0.08, 0.04};
  const u64 n_lams = 6ULL;
  std::vector<u8> pbuf = tp.pack_bytes();
  std::vector<u8> path_buf(32ULL + n_lams * 8ULL, 0u);
  bwen_wr_f64(path_buf.data(), 0ULL, 1e-10);
  bwen_wr_u64(path_buf.data(), 8ULL, 5000ULL);
  bwen_wr_u64(path_buf.data(), 16ULL, 5ULL);
  bwen_wr_u64(path_buf.data(), 24ULL, n_lams);
  for (u64 t = 0ULL; t < n_lams; ++t) {
    bwen_wr_f64(path_buf.data(), 32ULL + t * 8ULL, scales[t]);
  }

  u64 pwlen = bwen_path_work_bytes(tp.n, tp.p, tp.n_groups, 5u, n_lams);
  EXPECT(pwlen > 0ULL, "bwen_path_work_bytes > 0");
  std::vector<u8> work(pwlen, 0u);
  u64 n_cert = bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                     path_buf.data(), path_buf.size(),
                                     work.data(), work.size());
  EXPECT(n_cert == n_lams, "all 6 path points certified");

  u64 rec_bytes = BWEN_OUT_HDR_BYTES + tp.p * 8ULL;
  for (u64 t = 0ULL; t < n_lams; ++t) {
    const u8 *rec = work.data() + t * rec_bytes;
    EXPECT(bwen_rd_u64(rec, 0ULL) == 1ULL, "path point status == 1");
    EXPECT(bwen_rd_f64(rec, 24ULL) <= 1e-10, "path point gap_hi <= tol");
    TestProb pt = tp;
    pt.lam_pos.assign(pt.p, lmax * scales[t]);
    pt.lam_neg.assign(pt.p, lmax * scales[t]);
    std::vector<f64> bt(pt.p);
    std::memcpy(bt.data(), rec + BWEN_OUT_HDR_BYTES, pt.p * 8ULL);
    f64 gap = 0.0;
    u64 err = 0ULL;
    EXPECT(run_check_bytes(pt, bt, nullptr, 1e-10, &gap, &err) == 1ULL,
           "path point beta independently certified (flags=0)");
  }
}

void test_group_lasso_large_n_dual_cert() {
  /* Regression for L06_group (large n=500, pure Group LASSO, tol=1e-10):
   * verifies full-p dual feasibility + interval-safe nudge in both solve & PROPOSAL_ONLY. */
  TestProb gp;
  gp.init_basic(500, 1000, 3501ULL, 0.35);
  for (u64 i = 0ULL; i < gp.n; ++i) { gp.y[i] *= 0.5; }
  f64 lmax = gp.max_xty();
  gp.n_groups = 200ULL;
  gp.group_ptr.resize(201ULL);
  for (u64 g = 0ULL; g <= 200ULL; ++g) { gp.group_ptr[g] = (u32)(g * 5ULL); }
  gp.group_kind.assign(200ULL, BWEN_KIND_GROUP_SGL);
  gp.group_w.assign(200ULL, 0.30 * lmax);
  gp.lam_pos.assign(gp.p, 0.0);
  gp.lam_neg.assign(gp.p, 0.0);

  SolveOut out = run_solve(gp, 1e-10, 2000ULL, 5u, true);
  EXPECT(out.status == 1ULL && out.gap_hi <= 1e-10 && out.iters <= 400ULL,
         "large-n Group LASSO certified cleanly in <= 400 iters");
  f64 gap = 0.0;
  u64 err = 0ULL;
  EXPECT(run_check_bytes(gp, out.beta, &out.theta, 1e-10, &gap, &err) == 1ULL,
         "large-n Group LASSO explicit dual independently certified");

  /* PROPOSAL_ONLY must also output a strictly dual-feasible theta (0-cycle Stage-2) */
  std::vector<u8> pbuf = gp.pack_bytes();
  std::vector<u8> abuf(24ULL, 0u);
  bwen_wr_f64(abuf.data(), 0ULL, 1e-10);
  bwen_wr_u64(abuf.data(), 8ULL, 2000ULL);
  bwen_wr_u64(abuf.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
  u64 wlen = bwen_solver_work_bytes(gp.n, gp.p, gp.n_groups, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 rc = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                      abuf.data(), abuf.size(),
                                      work.data(), work.size());
  EXPECT(rc == 1ULL, "large-n Group LASSO PROPOSAL_ONLY succeeded");
  std::vector<f64> pbeta(gp.p);
  std::vector<f64> ptheta(gp.n);
  std::memcpy(pbeta.data(), work.data() + BWEN_OUT_HDR_BYTES, gp.p * 8ULL);
  std::memcpy(ptheta.data(), work.data() + BWEN_OUT_HDR_BYTES + gp.p * 8ULL, gp.n * 8ULL);
  EXPECT(run_check_bytes(gp, pbeta, &ptheta, 1e-10, &gap, &err) == 1ULL && gap <= 1e-10,
         "large-n Group LASSO PROPOSAL_ONLY theta passes 0-cycle check");
}

void test_r88_p0_12_malformed_proposal_only() {
  /* R88 P0-12: BWEN_FLAG_PROPOSAL_ONLY must still run bwen_validate_prob so
   * malformed group_ptr / group_kind / lo>hi / NaN fail closed (rc == 0) with 0 OOB. */
  TestProb gp;
  gp.init_basic(16, 12, 4101ULL);
  gp.n_groups = 3ULL;
  gp.group_ptr = {0u, 4u, 8u, 12u};
  gp.group_kind.assign(3ULL, BWEN_KIND_GROUP_SGL);
  gp.group_w.assign(3ULL, 0.2 * gp.max_xty());

  std::vector<u8> aux(24ULL, 0u);
  bwen_wr_f64(aux.data(), 0ULL, 1e-8);
  bwen_wr_u64(aux.data(), 8ULL, 500ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
  u64 wlen = bwen_solver_work_bytes(gp.n, gp.p, gp.n_groups, 5u);
  std::vector<u8> work(wlen, 0u);

  /* Case 1: group_ptr[1] = 0xFFFFFFFFu (32GB OOB if unvalidated) */
  {
    TestProb bad = gp;
    bad.group_ptr = {0u, 0xFFFFFFFFu, 8u, 12u};
    std::vector<u8> pbuf = bad.pack_bytes();
    u64 rc = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                        aux.data(), aux.size(),
                                        work.data(), work.size());
    EXPECT(rc == 0ULL && bwen_rd_u64(work.data(), 0ULL) == 0ULL,
           "P0-12: reject 0xFFFFFFFF group_ptr under PROPOSAL_ONLY");
  }
  /* Case 2: group_ptr[1] = 200 (> p = 12) */
  {
    TestProb bad = gp;
    bad.group_ptr = {0u, 200u, 200u, 12u};
    std::vector<u8> pbuf = bad.pack_bytes();
    u64 rc = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                        aux.data(), aux.size(),
                                        work.data(), work.size());
    EXPECT(rc == 0ULL, "P0-12: reject group_ptr > p under PROPOSAL_ONLY");
  }
  /* Case 3: invalid group_kind > 2 and inverted box lo > hi */
  {
    TestProb bad = gp;
    bad.group_kind[1ULL] = 99u;
    std::vector<u8> pbuf = bad.pack_bytes();
    EXPECT(bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                      aux.data(), aux.size(),
                                      work.data(), work.size()) == 0ULL,
           "P0-12: reject bad group_kind under PROPOSAL_ONLY");
    bad = gp;
    bad.lo[0ULL] = 5.0;
    bad.hi[0ULL] = 1.0;
    pbuf = bad.pack_bytes();
    EXPECT(bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                      aux.data(), aux.size(),
                                      work.data(), work.size()) == 0ULL,
           "P0-12: reject lo > hi under PROPOSAL_ONLY");
  }
  /* Case 4: path solver also rejects malformed group_ptr under PROPOSAL_ONLY */
  {
    TestProb bad = gp;
    bad.group_ptr = {0u, 0xFFFFFFFFu, 8u, 12u};
    std::vector<u8> pbuf = bad.pack_bytes();
    std::vector<u8> path_buf(40ULL, 0u);
    bwen_wr_f64(path_buf.data(), 0ULL, 1e-8);
    bwen_wr_u64(path_buf.data(), 8ULL, 500ULL);
    bwen_wr_u64(path_buf.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
    bwen_wr_u64(path_buf.data(), 24ULL, 1ULL);
    bwen_wr_f64(path_buf.data(), 32ULL, 1.0);
    u64 pwlen = bwen_path_work_bytes(bad.n, bad.p, bad.n_groups, 5u, 1ULL);
    std::vector<u8> pwork(pwlen, 0u);
    EXPECT(bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                 path_buf.data(), path_buf.size(),
                                 pwork.data(), pwork.size()) == 0ULL,
           "P0-12: path solver rejects 0xFFFFFFFF group_ptr under PROPOSAL_ONLY");
  }
}

void test_r88_p0_12_nan_in_x_proposal_only() {
  /* Hostile NaN/+Inf inside X under BWEN_FLAG_PROPOSAL_ONLY must fail closed via
   * bwen_precompute_norms_fused (both core and path entrypoints). */
  TestProb tp;
  tp.init_basic(20, 12, 4202ULL);
  tp.X[7ULL * tp.n + 13ULL] = iv_qnan();
  std::vector<u8> pbuf = tp.pack_bytes();

  std::vector<u8> aux(24ULL, 0u);
  bwen_wr_f64(aux.data(), 0ULL, 1e-8);
  bwen_wr_u64(aux.data(), 8ULL, 100ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
  u64 wlen = bwen_solver_work_bytes(tp.n, tp.p, tp.n_groups, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 rc_core = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                           aux.data(), aux.size(),
                                           work.data(), work.size());
  EXPECT(rc_core == 0ULL && bwen_rd_u64(work.data(), 0ULL) == 0ULL,
         "P0-12: NaN in X with PROPOSAL_ONLY fails closed in core (rc==0)");

  /* Also test +Inf in X on path entrypoint with PROPOSAL_ONLY */
  tp.X[7ULL * tp.n + 13ULL] = iv_pinf();
  pbuf = tp.pack_bytes();
  std::vector<u8> path_buf(40ULL, 0u);
  bwen_wr_f64(path_buf.data(), 0ULL, 1e-8);
  bwen_wr_u64(path_buf.data(), 8ULL, 100ULL);
  bwen_wr_u64(path_buf.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
  bwen_wr_u64(path_buf.data(), 24ULL, 1ULL);
  bwen_wr_f64(path_buf.data(), 32ULL, 1.0);
  u64 pwlen = bwen_path_work_bytes(tp.n, tp.p, tp.n_groups, 5u, 1ULL);
  std::vector<u8> pwork(pwlen, 0u);
  u64 rc_path = bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                      path_buf.data(), path_buf.size(),
                                      pwork.data(), pwork.size());
  EXPECT(rc_path == 0ULL,
         "P0-12: +Inf in X with PROPOSAL_ONLY fails closed in path (rc==0)");
}

void test_r88_p0_13_path_u64_overflow() {
  /* R88 P0-13: u64 arithmetic wraparound with n_lams = 2^61 must return 0 cleanly */
  u64 huge_lams = (1ULL << 61);
  EXPECT(bwen_path_work_bytes(16ULL, 12ULL, 0ULL, 5u, huge_lams) == 0ULL,
         "P0-13: bwen_path_work_bytes rejects 2^61 n_lams overflow");
  EXPECT(bwen_path_work_bytes(16ULL, 12ULL, 0ULL, 5u, (1ULL << 58)) == 0ULL,
         "P0-13: bwen_path_work_bytes rejects 2^58 n_lams overflow");
  EXPECT(bwen_solver_core_bytes(16ULL, 12ULL, huge_lams) == 0ULL,
         "P0-13: bwen_solver_core_bytes rejects huge n_groups");

  TestProb tp;
  tp.init_basic(16, 12, 4201ULL);
  std::vector<u8> pbuf = tp.pack_bytes();
  std::vector<u8> path_buf(32ULL, 0u); /* alen == 32, 32 + (1<<61)*8 wraps to 32! */
  bwen_wr_f64(path_buf.data(), 0ULL, 1e-8);
  bwen_wr_u64(path_buf.data(), 8ULL, 500ULL);
  bwen_wr_u64(path_buf.data(), 16ULL, 5ULL);
  bwen_wr_u64(path_buf.data(), 24ULL, huge_lams);
  u64 wlen = bwen_solver_work_bytes(tp.n, tp.p, tp.n_groups, 5u) + 4096ULL;
  std::vector<u8> work(wlen, 0u);
  EXPECT(bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                               path_buf.data(), path_buf.size(),
                               work.data(), work.size()) == 0ULL,
         "P0-13: bwen_solve_path_bytes rejects 2^61 n_lams wraparound");
}

void test_r88_p1_15_16_17_tiny_tight_inf_proposal() {
  /* R88 P1-15: Tiny-scale problem (1e-12 scale, lam <= 1e-15) must not collapse theta=0 */
  {
    TestProb tp;
    tp.init_basic(40, 20, 4301ULL, 0.3);
    for (u64 i = 0ULL; i < tp.n; ++i) { tp.y[i] *= 1e-12; }
    f64 lmax = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.05 * lmax);
    tp.lam_neg.assign(tp.p, 0.05 * lmax);
    EXPECT(tp.lam_pos[0ULL] > 0.0 && tp.lam_pos[0ULL] <= 1e-12,
           "P1-15: tiny-scale lam <= 1e-12");

    std::vector<u8> pbuf = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    f64 tol = 1e-28;
    bwen_wr_f64(aux.data(), 0ULL, tol);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
    u64 wlen = bwen_solver_work_bytes(tp.n, tp.p, tp.n_groups, 5u);
    std::vector<u8> work(wlen, 0u);
    u64 rc1 = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                         aux.data(), aux.size(),
                                         work.data(), work.size());
    EXPECT(rc1 == 1ULL, "P1-15: tiny-scale PROPOSAL_ONLY succeeded");
    f64 th_norm = 0.0;
    for (u64 i = 0ULL; i < tp.n; ++i) {
      f64 ti = bwen_rd_f64(work.data(), BWEN_OUT_HDR_BYTES + (tp.p + i) * 8ULL);
      th_norm += ti * ti;
    }
    EXPECT(th_norm > 0.0, "P1-15: tiny-scale theta did NOT collapse to 0");

    std::vector<u8> vaux(24ULL + (tp.p + tp.n) * 8ULL, 0u);
    bwen_wr_f64(vaux.data(), 0ULL, tol);
    bwen_wr_u64(vaux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(vaux.data(), 16ULL, 0ULL);
    std::memcpy(vaux.data() + 24ULL, work.data() + BWEN_OUT_HDR_BYTES,
                (tp.p + tp.n) * 8ULL);
    std::vector<u8> vwork(bwen_vsolv_work_bytes(tp.n, tp.p, tp.n_groups), 0u);
    u64 rc2 = bwen_vsolv_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                               vaux.data(), vaux.size(),
                                               vwork.data(), vwork.size());
    EXPECT(rc2 == 1ULL && bwen_rd_u64(vwork.data(), 32ULL) == 0ULL,
           "P1-15: tiny-scale PROPOSAL_ONLY passes Stage-2 in 0 cycles");
  }

  /* R88 P1-16: Mixed pzc==0 (rho[0]>0, rho[1..p-1]==0) with screening enabled
   * in PROPOSAL_ONLY mode must emit strictly dual-feasible theta (0-cycle Stage-2) */
  {
    TestProb tp;
    tp.init_basic(120, 300, 4302ULL, 0.5);
    f64 lmax = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.12 * lmax);
    tp.lam_neg.assign(tp.p, 0.12 * lmax);
    tp.rho[0ULL] = 0.05; /* forces pzc == 0u while coords 1..p-1 have rho == 0 */

    std::vector<u8> pbuf = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
    u64 wlen = bwen_solver_work_bytes(tp.n, tp.p, tp.n_groups, 5u);
    std::vector<u8> work(wlen, 0u);
    u64 rc1 = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                         aux.data(), aux.size(),
                                         work.data(), work.size());
    EXPECT(rc1 == 1ULL, "P1-16: mixed pzc==0 PROPOSAL_ONLY succeeded");

    std::vector<u8> vaux(24ULL + (tp.p + tp.n) * 8ULL, 0u);
    bwen_wr_f64(vaux.data(), 0ULL, 1e-10);
    bwen_wr_u64(vaux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(vaux.data(), 16ULL, 0ULL);
    std::memcpy(vaux.data() + 24ULL, work.data() + BWEN_OUT_HDR_BYTES,
                (tp.p + tp.n) * 8ULL);
    std::vector<u8> vwork(bwen_vsolv_work_bytes(tp.n, tp.p, tp.n_groups), 0u);
    u64 rc2 = bwen_vsolv_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                               vaux.data(), vaux.size(),
                                               vwork.data(), vwork.size());
    EXPECT(rc2 == 1ULL && bwen_rd_u64(vwork.data(), 32ULL) == 0ULL,
           "P1-16: mixed pzc==0 PROPOSAL_ONLY passes Stage-2 in 0 cycles");
  }

  /* R88 P1-17: NaN / +Inf duality gap must NEVER collapse to 0.0 */
  {
    EXPECT(!iv_is_finite(bwen_safe_gap(iv_pinf(), iv_qnan())) &&
           bwen_safe_gap(iv_pinf(), iv_qnan()) > 0.0,
           "P1-17: bwen_safe_gap(+Inf, NaN) == +Inf");
    EXPECT(!iv_is_finite(bwen_safe_gap(iv_pinf(), iv_pinf())) &&
           bwen_safe_gap(iv_pinf(), iv_pinf()) > 0.0,
           "P1-17: bwen_safe_gap(+Inf, +Inf) == +Inf");
    EXPECT(!iv_is_finite(bwen_safe_gap(iv_qnan(), 0.0)),
           "P1-17: bwen_safe_gap(NaN, 0) == +Inf");

    TestProb huge;
    huge.init_basic(16, 12, 4303ULL);
    for (u64 i = 0ULL; i < huge.n; ++i) { huge.y[i] = 1e200; }
    huge.lam_pos.assign(huge.p, 1.0);
    huge.lam_neg.assign(huge.p, 1.0);
    std::vector<u8> pbuf = huge.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-8);
    bwen_wr_u64(aux.data(), 8ULL, 100ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
    u64 wlen = bwen_solver_work_bytes(huge.n, huge.p, huge.n_groups, 5u);
    std::vector<u8> work(wlen, 0u);
    u64 rc = bwen_solve_and_check_bytes(pbuf.data(), pbuf.size(),
                                        aux.data(), aux.size(),
                                        work.data(), work.size());
    EXPECT(rc == 0ULL && bwen_rd_u64(work.data(), 0ULL) == 0ULL &&
           !(bwen_rd_f64(work.data(), 24ULL) <= 1.0),
           "P1-17: y=1e200 PROPOSAL_ONLY does NOT falsely succeed with gap=0");
  }
}

void test_r88_p1_18_sgl_tiny_norm_hessian() {
  /* R88 P1-18: SGL active-face polish & PCG with tiny ng_a ~ 1e-150 and single-coord
   * group (where sgl_inv3 = 1/ng_a^3 used to overflow and inv_n - sgl_inv3*b^2 -> -5.19e+33) */
  const u64 n = 20ULL;
  const u64 p = 24ULL;
  TestProb gp;
  gp.init_basic(n, p, 4401ULL);
  gp.n_groups = 6ULL;
  gp.group_ptr = {0u, 4u, 8u, 12u, 16u, 20u, 24u};
  gp.group_kind.assign(6ULL, BWEN_KIND_GROUP_SGL);
  gp.group_w.assign(6ULL, 1.0);
  gp.lam_pos.assign(p, 0.0);
  gp.lam_neg.assign(p, 0.0);

  BwenProb prob = {n, p, gp.n_groups, gp.X.data(), gp.y.data(),
                   gp.lam_pos.data(), gp.lam_neg.data(), gp.rho.data(),
                   gp.lo.data(), gp.hi.data(), gp.group_ptr.data(),
                   gp.group_kind.data(), gp.group_w.data()};
  u64 wlen = bwen_solver_work_bytes(n, p, gp.n_groups, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  BwenSolveState *st = (BwenSolveState *)(work.data() + hdr_and_out +
                                          bwen_align8(sizeof(BwenProb)) +
                                          bwen_align8(sizeof(BwenSolveCfg)));
  EXPECT(bwen_solve_init_state(&prob, work.data(), wlen, 5u, st),
         "P1-18: init state ok");
  for (u64 i = 0ULL; i < n; ++i) { st->r[i] = gp.y[i]; }
  EXPECT(bwen_precompute_norms_fused(&prob, st, NULL), "P1-18: precompute norms ok");
  for (u64 j = 0ULL; j < p; ++j) {
    st->screen[j] = BWEN_SCREEN_ACTIVE;
    st->beta[j] = 0.0;
  }
  /* Single-coord tiny-norm SGL group (3e-50 and 1e-150) + multi-coord tiny-norm (1e-150) */
  st->beta[0ULL] = 3e-50;
  st->beta[4ULL] = 1e-150;
  st->beta[8ULL] = 1e-150;
  st->beta[9ULL] = -1e-150;
  st->ws_list[0ULL] = 0ULL;
  st->ws_list[1ULL] = 1ULL;
  st->ws_list[2ULL] = 2ULL;
  st->ws_len = 3ULL;
  bwen_refresh_residual(&prob, st->beta, st->r);

  bwen_active_face_polish_res(&prob, st);
  for (u64 j = 0ULL; j < p; ++j) {
    EXPECT(iv_is_finite(st->beta[j]), "P1-18: polish beta finite at ng_a~1e-150");
  }
  bwen_active_face_pcg_res(&prob, st);
  for (u64 j = 0ULL; j < p; ++j) {
    EXPECT(iv_is_finite(st->beta[j]), "P1-18: PCG beta finite at ng_a~1e-150");
  }
}

void test_r93_p1_17_path_scale_overflow() {
  /* R93 P1-17: base_lp=[1e300], sc=1e100 under BWEN_FLAG_PROPOSAL_ONLY must fail closed */
  TestProb tp;
  tp.init_basic(8, 4, 9317ULL);
  tp.lam_pos.assign(tp.p, 1e300);
  tp.lam_neg.assign(tp.p, 1e300);
  std::vector<u8> pbuf = tp.pack_bytes();

  std::vector<u8> path_buf(40ULL, 0u);
  bwen_wr_f64(path_buf.data(), 0ULL, 1e-8);
  bwen_wr_u64(path_buf.data(), 8ULL, 100ULL);
  bwen_wr_u64(path_buf.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
  bwen_wr_u64(path_buf.data(), 24ULL, 1ULL);
  bwen_wr_f64(path_buf.data(), 32ULL, 1e100);

  u64 pwlen = bwen_path_work_bytes(tp.n, tp.p, tp.n_groups, 5u, 1ULL);
  EXPECT(pwlen > 0ULL, "P1-17: bwen_path_work_bytes > 0");
  std::vector<u8> work(pwlen, 0u);
  u64 rc = bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                 path_buf.data(), path_buf.size(),
                                 work.data(), work.size());
  u64 status = bwen_rd_u64(work.data(), 0ULL);
  f64 gap_hi = bwen_rd_f64(work.data(), 24ULL);
  EXPECT(rc == 0ULL, "R93 P1-17: scaled penalty overflow returns rc == 0");
  EXPECT(status == 0ULL && !iv_is_finite(gap_hi) && gap_hi > 0.0,
         "R93 P1-17: scaled penalty overflow writes status=0, gap_hi=+Inf");
}

void test_r93_p2_16_19_pzc_and_sgl_norm() {
  /* R93 P2-16: bwen_safe_pzc_alpha checks v[j]==0.0 (tiny lambda) & NaN v[j] */
  const u64 n = 4ULL;
  const u64 p = 2ULL;
  TestProb tp;
  tp.init_basic(n, p, 9316ULL);
  tp.lam_pos.assign(p, iv_eta());
  tp.lam_neg.assign(p, iv_eta());
  BwenProb prob = {n, p, 0ULL, tp.X.data(), tp.y.data(),
                   tp.lam_pos.data(), tp.lam_neg.data(), tp.rho.data(),
                   tp.lo.data(), tp.hi.data(), NULL, NULL, NULL};
  u64 wlen = bwen_solver_work_bytes(n, p, 0ULL, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  BwenSolveState *st = (BwenSolveState *)(work.data() + hdr_and_out +
                                          bwen_align8(sizeof(BwenProb)) +
                                          bwen_align8(sizeof(BwenSolveCfg)));
  EXPECT(bwen_solve_init_state(&prob, work.data(), wlen, 5u, st), "P2-16: init ok");
  for (u64 j = 0ULL; j < p; ++j) { st->col_norm_hi[j] = 1.0; }
  f64 v_zero[2] = {0.0, 0.0};
  f64 a_zero = bwen_safe_pzc_alpha(&prob, st, v_zero, 1.0, 1.0);
  EXPECT(a_zero == 0.0, "R93 P2-16: orthogonal col with lam < eta_f caps alpha=0");
  f64 v_nan[2] = {iv_qnan(), 0.0};
  f64 a_nan = bwen_safe_pzc_alpha(&prob, st, v_nan, 1.0, 1.0);
  EXPECT(a_nan == 0.0, "R93 P2-16: NaN v[j] fails closed to alpha=0");

  /* R95 P2-20: -err_c < v[j] < err_c unbounded-box edge & negative tau */
  f64 k_err = 3.0 * (f64)(n + 1ULL) * iv_u();
  f64 half_err = 0.5 * k_err;
  tp.lam_pos.assign(p, 0.0);
  tp.lam_neg.assign(p, 0.0);
  f64 v_neg_edge[2] = {-half_err, 0.0};
  f64 a_neg_edge = bwen_safe_pzc_alpha(&prob, st, v_neg_edge, 1.0, 1.0);
  EXPECT(a_neg_edge == 0.0,
         "R95 P2-20: hi=+Inf lam_pos=0 with -err_c < v[0] < 0 caps alpha=0");
  f64 v_pos_edge[2] = {half_err, 0.0};
  f64 a_pos_edge = bwen_safe_pzc_alpha(&prob, st, v_pos_edge, 1.0, 1.0);
  EXPECT(a_pos_edge == 0.0,
         "R95 P2-20: lo=-Inf lam_neg=0 with 0 < v[0] < err_c caps alpha=0");
  f64 v_neg_tau[2] = {0.0, 0.0};
  f64 a_neg_tau = bwen_safe_pzc_alpha(&prob, st, v_neg_tau, 1.0, -1.0);
  EXPECT(a_neg_tau == 0.0, "R95 P2-20: negative tau fails closed to alpha=0");

  /* R93 P2-19: bwen_sgl_cand_norm handles overflow & catastrophic cancellation */
  TestProb gp;
  gp.init_basic(n, p, 9319ULL);
  gp.n_groups = 1ULL;
  gp.group_ptr = {0u, 2u};
  gp.group_kind = {BWEN_KIND_GROUP_SGL};
  gp.group_w = {1.0};
  BwenProb gprob = {n, p, 1ULL, gp.X.data(), gp.y.data(),
                    gp.lam_pos.data(), gp.lam_neg.data(), gp.rho.data(),
                    gp.lo.data(), gp.hi.data(), gp.group_ptr.data(),
                    gp.group_kind.data(), gp.group_w.data()};
  EXPECT(bwen_solve_init_state(&gprob, work.data(), wlen, 5u, st), "P2-19: init ok");
  st->beta[0ULL] = 1e200;
  st->beta[1ULL] = 1e-10;
  st->beta_tmp[0ULL] = bwen_group_l2_norm(&gprob, st->beta, 0ULL);
  u64 f_idx[1] = {0ULL};
  f64 cand_cancel[1] = {0.0};
  f64 n_cancel = bwen_sgl_cand_norm(&gprob, st, f_idx, cand_cancel, 0ULL, 1ULL);
  EXPECT(iv_is_finite(n_cancel) && iv_abs(n_cancel - 1e-10) <= 1e-24,
         "R93 P2-19: overflow/cancellation fallback recovers exact residual norm 1e-10");

  /* R95 P2-21: subnormal s2_old (5e-162 -> s2_old ~ 2.5e-323) uses scaled fallback */
  st->beta[0ULL] = 5e-162;
  st->beta[1ULL] = 1e-162;
  st->beta_tmp[0ULL] = bwen_group_l2_norm(&gprob, st->beta, 0ULL);
  f64 cand_sub[1] = {3e-162};
  f64 n_sub = bwen_sgl_cand_norm(&gprob, st, f_idx, cand_sub, 0ULL, 1ULL);
  f64 want_sub = std::hypot(3e-162, 1e-162);
  EXPECT(iv_is_finite(n_sub) && iv_abs(n_sub - want_sub) <= 1e-14 * want_sub,
         "R95 P2-21: subnormal s2_old uses scaled fallback cleanly");
}

void test_r95_p2_22_path_gw_and_neg_sc_recovery() {
  /* R95 P2-22: base_gw overflow & negative-sc fail closed at t=1 and recover at t=2 */
  {
    TestProb tp;
    tp.init_basic(8, 4, 95222ULL);
    tp.lam_pos.assign(tp.p, 0.1);
    tp.lam_neg.assign(tp.p, 0.1);
    tp.n_groups = 1ULL;
    tp.group_ptr = {0u, 4u};
    tp.group_kind = {BWEN_KIND_GROUP_SGL};
    tp.group_w = {1e300};
    std::vector<u8> pbuf = tp.pack_bytes();

    std::vector<u8> path_buf(56ULL, 0u);
    bwen_wr_f64(path_buf.data(), 0ULL, 1e-8);
    bwen_wr_u64(path_buf.data(), 8ULL, 200ULL);
    bwen_wr_u64(path_buf.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
    bwen_wr_u64(path_buf.data(), 24ULL, 3ULL);
    bwen_wr_f64(path_buf.data(), 32ULL, 1.0);
    bwen_wr_f64(path_buf.data(), 40ULL, 1e100);
    bwen_wr_f64(path_buf.data(), 48ULL, 0.5);

    u64 pwlen = bwen_path_work_bytes(tp.n, tp.p, tp.n_groups, 5u, 3ULL);
    EXPECT(pwlen > 0ULL, "P2-22 gw: bwen_path_work_bytes > 0");
    std::vector<u8> work(pwlen, 0u);
    u64 rc = bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                   path_buf.data(), path_buf.size(),
                                   work.data(), work.size());
    u64 rec_bytes = BWEN_OUT_HDR_BYTES + tp.p * 8ULL;
    u64 st0 = bwen_rd_u64(work.data(), 0ULL);
    u64 st1 = bwen_rd_u64(work.data(), rec_bytes);
    f64 gap1 = bwen_rd_f64(work.data(), rec_bytes + 24ULL);
    u64 st2 = bwen_rd_u64(work.data(), 2ULL * rec_bytes);
    EXPECT(rc == 2ULL && st0 == 1ULL && st1 == 0ULL &&
           !iv_is_finite(gap1) && gap1 > 0.0 && st2 == 1ULL,
           "R95 P2-22: base_gw*sc overflow fails t=1 closed and recovers t=2");
  }
  {
    TestProb tp;
    tp.init_basic(8, 4, 95223ULL);
    tp.lam_pos.assign(tp.p, 0.2);
    tp.lam_neg.assign(tp.p, 0.2);
    std::vector<u8> pbuf = tp.pack_bytes();

    std::vector<u8> path_buf(56ULL, 0u);
    bwen_wr_f64(path_buf.data(), 0ULL, 1e-8);
    bwen_wr_u64(path_buf.data(), 8ULL, 200ULL);
    bwen_wr_u64(path_buf.data(), 16ULL, 5ULL | BWEN_FLAG_PROPOSAL_ONLY);
    bwen_wr_u64(path_buf.data(), 24ULL, 3ULL);
    bwen_wr_f64(path_buf.data(), 32ULL, 1.0);
    bwen_wr_f64(path_buf.data(), 40ULL, -1.0);
    bwen_wr_f64(path_buf.data(), 48ULL, 0.5);

    u64 pwlen = bwen_path_work_bytes(tp.n, tp.p, tp.n_groups, 5u, 3ULL);
    std::vector<u8> work(pwlen, 0u);
    u64 rc = bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                   path_buf.data(), path_buf.size(),
                                   work.data(), work.size());
    u64 rec_bytes = BWEN_OUT_HDR_BYTES + tp.p * 8ULL;
    u64 st0 = bwen_rd_u64(work.data(), 0ULL);
    u64 st1 = bwen_rd_u64(work.data(), rec_bytes);
    f64 gap1 = bwen_rd_f64(work.data(), rec_bytes + 24ULL);
    u64 st2 = bwen_rd_u64(work.data(), 2ULL * rec_bytes);
    EXPECT(rc == 2ULL && st0 == 1ULL && st1 == 0ULL &&
           !iv_is_finite(gap1) && gap1 > 0.0 && st2 == 1ULL,
           "R95 P2-22: negative sc fails t=1 closed and recovers t=2");
  }
}

void test_r100_p1_7_pzc_alpha_th_bounds() {
  /* R100 P1-7: bwen_safe_pzc_alpha_th unit mismatch + (+Inf -> qNaN) fail-open */
  const u64 n = 1ULL;
  const u64 p = 1ULL;
  TestProb tp;
  tp.init_basic(n, p, 10017ULL);
  tp.X[0] = 2.0000001;
  tp.lam_pos[0] = 1.0;
  tp.lam_neg[0] = 1.0;
  BwenProb prob = {n, p, 0ULL, tp.X.data(), tp.y.data(),
                   tp.lam_pos.data(), tp.lam_neg.data(), tp.rho.data(),
                   tp.lo.data(), tp.hi.data(), NULL, NULL, NULL};
  u64 wlen = bwen_solver_work_bytes(n, p, 0ULL, 5u);
  std::vector<u8> work(wlen, 0u);
  u64 hdr_and_out = BWEN_OUT_HDR_BYTES + p * 8ULL + n * 8ULL + bwen_align8(p);
  BwenSolveState *st = (BwenSolveState *)(work.data() + hdr_and_out +
                                          bwen_align8(sizeof(BwenProb)) +
                                          bwen_align8(sizeof(BwenSolveCfg)));
  EXPECT(bwen_solve_init_state(&prob, work.data(), wlen, 5u, st), "P1-7: init ok");

  /* 1. Under-shrink no-op when a_best < 1 (a_best=0.5, dot=2.0000001, lam=1.0) */
  st->col_norm_hi[0] = 2.0000002;
  f64 th1[1] = {1.0};
  f64 v1[1] = {2.0000001};
  f64 a1 = bwen_safe_pzc_alpha_th(&prob, st, th1, v1, 0.5, 1.0);
  EXPECT(a1 > 0.49 && a1 < 0.5 && a1 * 2.0000001 <= 1.0,
         "R100 P1-7: a_best < 1 shrinks below lam/dot_hi instead of under-shrink no-op");
  f64 af1 = bwen_fill_safe_pzc_theta(&prob, st, th1, v1, 0.5, 1.0);
  f64 d1_lo = 0.0, d1_hi = 0.0;
  EXPECT(af1 > 0.49 && af1 < 0.5 && iv_dot_f64(tp.X.data(), st->theta, 1ULL, &d1_lo, &d1_hi) &&
         d1_hi <= 1.0 && d1_lo >= -1.0,
         "R100 P1-7: bwen_fill_safe_pzc_theta satisfies |X^T theta| <= lam for a_best < 1");

  /* 1b. Symmetric negative direction (trig_n) */
  tp.X[0] = -2.0000001;
  f64 vn[1] = {-2.0000001};
  f64 an = bwen_safe_pzc_alpha_th(&prob, st, th1, vn, 0.5, 1.0);
  EXPECT(an > 0.49 && an < 0.5 && an * 2.0000001 <= 1.0,
         "R100 P1-7: trig_n a_best < 1 shrinks below lam/(-dot_lo)");

  /* 2. Avoid catastrophic over-shrink when a_best > 1 (100, dot=0.02 -> ~50, not 0.5) */
  tp.X[0] = 0.02;
  st->col_norm_hi[0] = 0.021;
  f64 v2[1] = {0.02};
  f64 a2 = bwen_safe_pzc_alpha_th(&prob, st, th1, v2, 100.0, 1.0);
  EXPECT(a2 > 49.99 && a2 <= 50.0 && a2 * 0.02 <= 1.0,
         "R100 P1-7: a_best=100, dot=0.02 shrinks to ~50 (not 0.5)");
  tp.X[0] = 0.005;
  st->col_norm_hi[0] = 0.006;
  f64 v2b[1] = {0.005};
  f64 a2b = bwen_safe_pzc_alpha_th(&prob, st, th1, v2b, 100.0, 1.0);
  EXPECT(a2b == 100.0, "R100 P1-7: a_best=100, dot=0.005 preserves 100.0");

  /* 3. Overflow (+Inf -> qNaN) fail-closed in bwen_safe_pzc_alpha_th and bwen_pzc_safe_ratio */
  tp.X[0] = 1e200;
  st->col_norm_hi[0] = 1e200;
  f64 v3[1] = {1e200};
  f64 a3 = bwen_safe_pzc_alpha_th(&prob, st, th1, v3, 1e200, 1.0);
  EXPECT(a3 == 0.0, "R100 P1-7: a_safe*tmp_hi = +Inf fails closed to 0.0 (no qNaN bypass)");
  tp.X[0] = -1e200;
  f64 v3n[1] = {-1e200};
  f64 a3n = bwen_safe_pzc_alpha_th(&prob, st, th1, v3n, 1e200, 1.0);
  EXPECT(a3n == 0.0, "R100 P1-7: trig_n a_safe*(-tmp_lo) = +Inf fails closed to 0.0");
  EXPECT(bwen_pzc_safe_ratio(iv_pinf(), 1.0, 1.0) == 0.0 &&
         bwen_pzc_safe_ratio(1.0, iv_pinf(), 1.0) == 0.0 &&
         bwen_pzc_safe_ratio(iv_qnan(), 1.0, 1.0) == 0.0 &&
         bwen_pzc_safe_ratio(2.0, 1.0, iv_pinf()) == 0.0,
         "R100 P1-7: bwen_pzc_safe_ratio fails closed to 0.0 on non-finite inputs");
}

static void test_rf1_stage1_b1_regressions() {
  /* 1. Intercept path (base_lp[0]==0 && base_ln[0]==0, rest=1.0) + signed Strong Rule + lo > 0 */
  {
    TestProb tp;
    tp.init_basic(12, 4, 9101ULL);
    tp.lam_pos = {0.0, 1.0, 1.0, 1.0};
    tp.lam_neg = {0.0, 2.5, 2.5, 2.5};
    tp.lo[0] = 0.25; /* forces all_zero_init == false at t == 0 */
    std::vector<f64> scales = {0.6, 0.2, 0.05};
    std::vector<u8> pbuf = tp.pack_bytes();
    u64 nl = scales.size();
    std::vector<u8> path_buf(32ULL + nl * 8ULL, 0u);
    bwen_wr_f64(path_buf.data(), 0ULL, 1e-10);
    bwen_wr_u64(path_buf.data(), 8ULL, 5000ULL);
    bwen_wr_u64(path_buf.data(), 16ULL, 5ULL);
    bwen_wr_u64(path_buf.data(), 24ULL, nl);
    for (u64 t = 0; t < nl; ++t) {
      bwen_wr_f64(path_buf.data(), 32ULL + t * 8ULL, scales[t]);
    }
    u64 pw = bwen_path_work_bytes(tp.n, tp.p, 0ULL, 5u, nl);
    std::vector<u8> work(pw, 0u);
    u64 n_cert = bwen_solve_path_bytes(pbuf.data(), pbuf.size(),
                                       path_buf.data(), path_buf.size(),
                                       work.data(), work.size());
    EXPECT(n_cert == nl, "RF1 B1: intercept + asymmetric + lo>0 path certifies all points");
    /* Verify t=2 matches single-point solve (intercept remained unpenalized!) */
    TestProb tp2 = tp;
    for (u64 j = 0; j < tp.p; ++j) {
      tp2.lam_pos[j] *= scales[2];
      tp2.lam_neg[j] *= scales[2];
    }
    std::vector<u8> pb2 = tp2.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> sw(bwen_solver_work_bytes(tp.n, tp.p, 0ULL, 5u), 0u);
    EXPECT(bwen_solve_and_check_bytes(pb2.data(), pb2.size(), aux.data(), aux.size(),
                                      sw.data(), sw.size()) == 1ULL,
           "RF1 B1: single-point intercept solve ok");
    u64 rec_off = 2ULL * (BWEN_OUT_HDR_BYTES + tp.p * 8ULL);
    f64 p_path = bwen_rd_f64(work.data(), rec_off + 16ULL);
    f64 p_sing = bwen_rd_f64(sw.data(), 16ULL);
    EXPECT(std::fabs(p_path - p_sing) < 1e-9,
           "RF1 B1: intercept path P_hi matches unpenalized-intercept single solve");
  }

  /* 2. GROUP_SGL spectral-norm [u, -u, 0.1 v] cancellation (dg=3 and dg=20) */
  for (u64 dg : {3ULL, 20ULL}) {
    u64 n = 32ULL, p = dg;
    TestProb tp;
    tp.init_basic(n, p, 9202ULL + dg);
    for (u64 i = 0; i < n; ++i) {
      f64 ui = (i % 2 == 0) ? 1.0 : -1.0;
      f64 vi = (i % 4 < 2) ? 0.1 : -0.1;
      tp.X[0 * n + i] = ui;
      tp.X[1 * n + i] = -ui;
      for (u64 k = 2; k < dg; ++k) { tp.X[k * n + i] = vi; }
      tp.y[i] = 2.0 * ui + 0.05 * vi;
    }
    tp.lam_pos.assign(p, 0.1);
    tp.lam_neg.assign(p, 0.1);
    tp.n_groups = 1ULL;
    tp.group_ptr = {0u, (u32)p};
    tp.group_kind = {BWEN_KIND_GROUP_SGL};
    tp.group_w = {0.5};
    BwenProb prob = {n, p, 1ULL, tp.X.data(), tp.y.data(),
                     tp.lam_pos.data(), tp.lam_neg.data(),
                     tp.rho.data(), tp.lo.data(), tp.hi.data(),
                     tp.group_ptr.data(), tp.group_kind.data(), tp.group_w.data()};
    u64 wlen = bwen_solver_work_bytes(n, p, 1ULL, 5u);
    std::vector<u8> work(wlen, 0u);
    BwenSolveState st;
    EXPECT(bwen_solve_init_state(&prob, work.data(), wlen, 5u, &st), "RF1 B1: sgl init");
    EXPECT(bwen_precompute_norms_fused(&prob, &st, NULL), "RF1 B1: sgl norms");
    f64 lg = bwen_compute_grp_lip(&prob, &st, 0ULL);
    /* True ||X_g||_2^2 >= 2 * n = 64; [1,...,1] alone gives ~0.04*n = 1.28 */
    EXPECT(lg >= 1.9 * (f64)n, "RF1 B1: GROUP_SGL lip detects [u, -u] dominant mode");
    std::vector<u8> pb = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> sw(wlen, 0u);
    EXPECT(bwen_solve_and_check_bytes(pb.data(), pb.size(), aux.data(), aux.size(),
                                      sw.data(), sw.size()) == 1ULL,
           "RF1 B1: [u, -u] GROUP_SGL solves and certifies");
  }

  /* 2b. [R111-P2-2] GROUP_SGL [u, 0, -u] (dg=3), [0, u, 0, -u] (dg=4), and dg=20 blind spot */
  for (u64 dg : {3ULL, 4ULL, 20ULL}) {
    u64 n = 32ULL, p = dg;
    TestProb tp;
    tp.init_basic(n, p, 9400ULL + dg);
    for (u64 i = 0; i < n; ++i) {
      f64 ui = (i % 2 == 0) ? 1.0 : -1.0;
      f64 vi = (i % 4 < 2) ? 0.05 : -0.05;
      for (u64 k = 0; k < dg; ++k) { tp.X[k * n + i] = vi; }
      if (dg == 3ULL) {
        tp.X[0 * n + i] = ui;
        tp.X[1 * n + i] = 0.0;
        tp.X[2 * n + i] = -ui;
      } else {
        tp.X[0 * n + i] = 0.0;
        tp.X[1 * n + i] = ui;
        tp.X[2 * n + i] = 0.0;
        tp.X[3 * n + i] = -ui;
      }
      tp.y[i] = 2.0 * ui + 0.02 * vi;
    }
    tp.lam_pos.assign(p, 0.1);
    tp.lam_neg.assign(p, 0.1);
    tp.n_groups = 1ULL;
    tp.group_ptr = {0u, (u32)p};
    tp.group_kind = {BWEN_KIND_GROUP_SGL};
    tp.group_w = {0.5};
    BwenProb prob = {n, p, 1ULL, tp.X.data(), tp.y.data(),
                     tp.lam_pos.data(), tp.lam_neg.data(),
                     tp.rho.data(), tp.lo.data(), tp.hi.data(),
                     tp.group_ptr.data(), tp.group_kind.data(), tp.group_w.data()};
    u64 wlen = bwen_solver_work_bytes(n, p, 1ULL, 5u);
    std::vector<u8> work(wlen, 0u);
    BwenSolveState st;
    EXPECT(bwen_solve_init_state(&prob, work.data(), wlen, 5u, &st), "R111 P2-2: sgl init");
    EXPECT(bwen_precompute_norms_fused(&prob, &st, NULL), "R111 P2-2: sgl norms");
    f64 lg = bwen_compute_grp_lip(&prob, &st, 0ULL);
    EXPECT(lg >= 1.9 * (f64)n, "R111 P2-2: GROUP_SGL lip detects [u, 0, -u] dominant mode");
    std::vector<u8> pb = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> sw(wlen, 0u);
    EXPECT(bwen_solve_and_check_bytes(pb.data(), pb.size(), aux.data(), aux.size(),
                                      sw.data(), sw.size()) == 1ULL,
           "R111 P2-2: [u, 0, -u] GROUP_SGL solves and certifies");
  }

  /* 3. Post-solve apply_screen_pins rollback keeps certified rc=1 */
  {
    TestProb tp;
    tp.init_basic(8, 4, 9303ULL);
    tp.lo.assign(4, 0.0);
    tp.hi.assign(4, 1.0);
    tp.lam_pos.assign(4, 0.05);
    tp.lam_neg.assign(4, 0.05);
    std::vector<u8> pb = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-12);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> sw(bwen_solver_work_bytes(8, 4, 0ULL, 5u), 0u);
    u64 ok = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux.data(), aux.size(),
                                        sw.data(), sw.size());
    EXPECT(ok == 1ULL && bwen_rd_u64(sw.data(), 0ULL) == 1ULL,
           "RF1 B1: box-pinned tight tol preserves certified rc=1");
  }
}

static void test_s3a_validate_avx2_and_gram4x4() {
  /* 1. AVX2 v4f64 finite validator rejects NaN/+Inf/-Inf at every lane & tail */
  TestProb tp;
  tp.init_basic(5, 7, 9401ULL); /* np = 35: 4 full 8-wide chunks + 3 scalar tail */
  BwenProb pr = {5ULL, 7ULL, 0ULL, tp.X.data(), tp.y.data(),
                 tp.lam_pos.data(), tp.lam_neg.data(), tp.rho.data(),
                 tp.lo.data(), tp.hi.data(), NULL, NULL, NULL};
  EXPECT(bwen_validate_prob_avx2(&pr), "valid 5x7 passes AVX2 validator");
  const u64 bad_pos[] = {0ULL, 1ULL, 2ULL, 3ULL, 4ULL, 5ULL, 6ULL, 7ULL, 15ULL, 32ULL, 34ULL};
  const f64 bad_vals[] = {iv_qnan(), iv_pinf(), iv_ninf()};
  for (u64 pos : bad_pos) {
    for (f64 bv : bad_vals) {
      f64 orig = tp.X[pos];
      tp.X[pos] = bv;
      EXPECT(!bwen_validate_prob_avx2(&pr), "non-finite X rejected by AVX2 validator");
      tp.X[pos] = orig;
    }
  }
  /* 2. 4x4 blocked active-face Gram build on 16-feature correlated SGL */
  TestProb sgl;
  sgl.init_basic(40, 24, 9402ULL);
  sgl.n_groups = 6;
  sgl.group_ptr = {0u, 4u, 8u, 12u, 16u, 20u, 24u};
  sgl.group_kind.assign(6, BWEN_KIND_GROUP_SGL);
  sgl.group_w.assign(6, 0.25);
  sgl.lam_pos.assign(24, 0.05);
  sgl.lam_neg.assign(24, 0.05);
  std::vector<u8> pb = sgl.pack_bytes();
  std::vector<u8> aux(24ULL, 0u);
  bwen_wr_f64(aux.data(), 0ULL, 1e-10);
  bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
  bwen_wr_u64(aux.data(), 16ULL, 5ULL);
  std::vector<u8> sw(bwen_solver_work_bytes(40, 24, 6ULL, 5u), 0u);
  u64 ok = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux.data(), aux.size(),
                                      sw.data(), sw.size());
  EXPECT(ok == 1ULL && bwen_rd_f64(sw.data(), 24ULL) <= 1e-10,
         "S3-A 4x4 blocked active-face Gram SGL certifies to 1e-10");
}

static void test_ct2_group_sgl_screen_and_cached_gram() {
  /* 1. Scale-normalized tolerance helper & opt-in BWEN_FLAG_SCALE_TOL contract */
  {
    f64 y_small[4] = {0.5, -0.5, 0.25, 0.25}; /* 0.5 * ||y||^2 = 0.3125 <= 1 */
    f64 y_large[4] = {6.0, -4.0, 2.0, -2.0};  /* 0.5 * ||y||^2 = 30.0 > 1 */
    EXPECT(bwen_scale_norm_tol(y_small, 4ULL, 1e-10) == 1e-10,
           "C-T2: scale_norm_tol preserves raw tol when 0.5||y||^2 <= 1");
    EXPECT(std::fabs(bwen_scale_norm_tol(y_large, 4ULL, 1e-10) - 3e-9) < 1e-18,
           "C-T2: scale_norm_tol scales by 0.5||y||^2 when > 1");
    TestProb tp;
    tp.init_basic(32, 20, 9501ULL);
    for (u64 i = 0; i < tp.n; ++i) { tp.y[i] *= 10.0; }
    f64 lmax = tp.max_xty();
    tp.lam_pos.assign(tp.p, 0.25 * lmax);
    tp.lam_neg.assign(tp.p, 0.25 * lmax);
    std::vector<u8> pb = tp.pack_bytes();
    f64 eff = bwen_scale_norm_tol(tp.y.data(), tp.n, 1e-10);
    EXPECT(eff > 1e-10, "C-T2: scaled y produces eff_tol > raw tol");
    std::vector<u8> aux_raw(24ULL, 0u), aux_sc(24ULL, 0u);
    bwen_wr_f64(aux_raw.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux_raw.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux_raw.data(), 16ULL, 5ULL);
    bwen_wr_f64(aux_sc.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux_sc.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux_sc.data(), 16ULL, 5ULL | BWEN_FLAG_SCALE_TOL);
    std::vector<u8> sw1(bwen_solver_work_bytes(tp.n, tp.p, 0ULL, 5u), 0u);
    std::vector<u8> sw2(bwen_solver_work_bytes(tp.n, tp.p, 0ULL, 5u), 0u);
    u64 ok1 = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux_raw.data(), aux_raw.size(),
                                         sw1.data(), sw1.size());
    u64 ok2 = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux_sc.data(), aux_sc.size(),
                                         sw2.data(), sw2.size());
    EXPECT(ok1 == 1ULL && bwen_rd_f64(sw1.data(), 24ULL) <= 1e-10,
           "C-T2: default raw tol contract stays <= 1e-10");
    EXPECT(ok2 == 1ULL && bwen_rd_f64(sw2.data(), 24ULL) <= eff,
           "C-T2: BWEN_FLAG_SCALE_TOL certifies <= eff_tol");
  }

  /* 2. Correlated Group-Lasso: cached G_g Jacobi-Newton + Ndiaye group screen + parity */
  {
    TestProb tp;
    tp.init_basic(80, 200, 9502ULL);
    for (u64 i = 0; i < tp.n; ++i) {
      for (u64 g = 0; g < 40ULL; ++g) {
        f64 base = tp.X[(g * 5ULL) * tp.n + i];
        for (u64 k = 1; k < 5ULL; ++k) {
          tp.X[(g * 5ULL + k) * tp.n + i] =
              0.92 * base + 0.39 * tp.X[(g * 5ULL + k) * tp.n + i];
        }
      }
    }
    tp.n_groups = 40ULL;
    tp.group_ptr.resize(41);
    for (u64 g = 0; g <= 40ULL; ++g) { tp.group_ptr[g] = static_cast<u32>(g * 5ULL); }
    tp.group_kind.assign(40, BWEN_KIND_GROUP_SGL);
    f64 lmax = tp.max_xty();
    tp.group_w.assign(40, 0.55 * lmax);
    tp.lam_pos.assign(200, 0.0);
    tp.lam_neg.assign(200, 0.0);
    std::vector<u8> pb = tp.pack_bytes();
    std::vector<u8> aux_aa(24ULL, 0u), aux_mo(24ULL, 0u);
    bwen_wr_f64(aux_aa.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux_aa.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux_aa.data(), 16ULL, 5ULL);
    bwen_wr_f64(aux_mo.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux_mo.data(), 8ULL, 10000ULL);
    bwen_wr_u64(aux_mo.data(), 16ULL, 0ULL);
    std::vector<u8> sw_aa(bwen_solver_work_bytes(80, 200, 40ULL, 5u), 0u);
    std::vector<u8> sw_mo(bwen_solver_work_bytes(80, 200, 40ULL, 0u), 0u);
    u64 ok_aa = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux_aa.data(), aux_aa.size(),
                                           sw_aa.data(), sw_aa.size());
    u64 ok_mo = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux_mo.data(), aux_mo.size(),
                                           sw_mo.data(), sw_mo.size());
    f64 p_aa = bwen_rd_f64(sw_aa.data(), 16ULL);
    f64 p_mo = bwen_rd_f64(sw_mo.data(), 16ULL);
    u64 scr_aa = bwen_rd_u64(sw_aa.data(), 40ULL);
    EXPECT(ok_aa == 1ULL && ok_mo == 1ULL && std::fabs(p_aa - p_mo) < 1e-8,
           "C-T2: correlated Group-Lasso cached Jacobi-Newton matches monotone P_hi");
    EXPECT(scr_aa >= 100ULL,
           "C-T2: correlated Group-Lasso Ndiaye screening drops >= 50% coords");
  }

  /* 3. Correlated SGL (dg=10 & dg=20): Gram-FISTA + fixed SGL WS-gap bisection + cert */
  {
    TestProb tp;
    tp.init_basic(90, 200, 9503ULL);
    for (u64 i = 0; i < tp.n; ++i) {
      for (u64 g = 0; g < 18ULL; ++g) {
        u64 g0 = (g < 16ULL) ? (g * 10ULL) : (160ULL + (g - 16ULL) * 20ULL);
        u64 dg = (g < 16ULL) ? 10ULL : 20ULL;
        f64 base = tp.X[g0 * tp.n + i];
        for (u64 k = 1; k < dg; ++k) {
          tp.X[(g0 + k) * tp.n + i] = 0.90 * base + 0.43 * tp.X[(g0 + k) * tp.n + i];
        }
      }
    }
    tp.n_groups = 18ULL;
    tp.group_ptr.resize(19);
    for (u64 g = 0; g <= 16ULL; ++g) { tp.group_ptr[g] = static_cast<u32>(g * 10ULL); }
    tp.group_ptr[17] = 180u;
    tp.group_ptr[18] = 200u;
    tp.group_kind.assign(18, BWEN_KIND_GROUP_SGL);
    f64 lmax = tp.max_xty();
    tp.group_w.assign(18, 0.35 * lmax);
    tp.lam_pos.assign(200, 0.15 * lmax);
    tp.lam_neg.assign(200, 0.15 * lmax);
    std::vector<u8> pb = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> sw(bwen_solver_work_bytes(90, 200, 18ULL, 5u), 0u);
    u64 ok = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux.data(), aux.size(),
                                        sw.data(), sw.size());
    EXPECT(ok == 1ULL && bwen_rd_f64(sw.data(), 24ULL) <= 1e-10,
           "C-T2: correlated SGL (dg=10 & dg=20) Gram-FISTA certifies <= 1e-10");
    /* Independent Stage-2 bwen_check_bytes verification */
    std::vector<u8> cbuf(16ULL + (200ULL + 90ULL) * 8ULL, 0u);
    bwen_wr_f64(cbuf.data(), 0ULL, 1e-10);
    bwen_wr_u64(cbuf.data(), 8ULL, 1ULL);
    std::memcpy(cbuf.data() + 16ULL, sw.data() + BWEN_OUT_HDR_BYTES, (200ULL + 90ULL) * 8ULL);
    std::vector<u8> cw(bwen_check_work_bytes(90ULL), 0u);
    u64 cok = bwen_check_bytes(pb.data(), pb.size(), cbuf.data(), cbuf.size(),
                               cw.data(), cw.size());
    EXPECT(cok == 1ULL && bwen_rd_f64(cw.data(), 24ULL) <= 1e-10,
           "C-T2: independent Stage-2 checker certifies SGL solution");
  }

  /* 4. R2 P1-4: dg = 20 zero-row-sum (contrast-coded/demeaned) SGL group */
  {
    TestProb tp;
    tp.init_basic(120, 60, 9504ULL);
    /* Make every 20-col group strictly zero-row-sum: G_g * (1,...,1) == 0! */
    for (u64 g = 0; g < 3ULL; ++g) {
      u64 g0 = g * 20ULL;
      for (u64 i = 0; i < tp.n; ++i) {
        f64 mean = 0.0;
        for (u64 k = 0; k < 20ULL; ++k) { mean += tp.X[(g0 + k) * tp.n + i]; }
        mean /= 20.0;
        for (u64 k = 0; k < 20ULL; ++k) { tp.X[(g0 + k) * tp.n + i] -= mean; }
      }
    }
    for (u64 i = 0; i < tp.n; ++i) {
      tp.y[i] = 2.0 * tp.X[0 * tp.n + i] - 1.5 * tp.X[1 * tp.n + i] + 0.1 * tp.y[i];
    }
    tp.n_groups = 3ULL;
    tp.group_ptr = {0u, 20u, 40u, 60u};
    tp.group_kind.assign(3, BWEN_KIND_GROUP_SGL);
    f64 lmax = tp.max_xty();
    tp.group_w.assign(3, 0.25 * lmax);
    tp.lam_pos.assign(60, 0.10 * lmax);
    tp.lam_neg.assign(60, 0.10 * lmax);
    std::vector<u8> pb = tp.pack_bytes();
    std::vector<u8> aux(24ULL, 0u);
    bwen_wr_f64(aux.data(), 0ULL, 1e-10);
    bwen_wr_u64(aux.data(), 8ULL, 5000ULL);
    bwen_wr_u64(aux.data(), 16ULL, 5ULL);
    std::vector<u8> sw(bwen_solver_work_bytes(120, 60, 3ULL, 5u), 0u);
    u64 ok = bwen_solve_and_check_bytes(pb.data(), pb.size(), aux.data(), aux.size(),
                                        sw.data(), sw.size());
    EXPECT(ok == 1ULL && bwen_rd_f64(sw.data(), 24ULL) <= 1e-10,
           "R2 P1-4: dg=20 zero-row-sum SGL group solves & certifies <= 1e-10");
    std::vector<u8> cbuf(16ULL + (60ULL + 120ULL) * 8ULL, 0u);
    bwen_wr_f64(cbuf.data(), 0ULL, 1e-10);
    bwen_wr_u64(cbuf.data(), 8ULL, 1ULL);
    std::memcpy(cbuf.data() + 16ULL, sw.data() + BWEN_OUT_HDR_BYTES, (60ULL + 120ULL) * 8ULL);
    std::vector<u8> cw(bwen_check_work_bytes(120ULL), 0u);
    u64 cok = bwen_check_bytes(pb.data(), pb.size(), cbuf.data(), cbuf.size(),
                               cw.data(), cw.size());
    EXPECT(cok == 1ULL && bwen_rd_f64(cw.data(), 24ULL) <= 1e-10,
           "R2 P1-4: Stage-2 checker certifies dg=20 zero-row-sum SGL");
  }
}

}  // namespace

int main() {
  std::printf("=== NumOpt C0++/C++17 Test Suite ===\n");
  RUN_TEST(test_iv64_next_up_dn);
  RUN_TEST(test_iv64_ops_and_dot);
  RUN_TEST(test_ordinary_lasso_and_screening);
  RUN_TEST(test_weighted_adaptive_lasso_extreme);
  RUN_TEST(test_box_lasso_and_saturation_screening);
  RUN_TEST(test_nn_lasso_nnls_and_bvls);
  RUN_TEST(test_elastic_net_ridge_and_asymmetric);
  RUN_TEST(test_elitist_lasso);
  RUN_TEST(test_group_lasso_and_sgl);
  RUN_TEST(test_mixed_multi_block);
  RUN_TEST(test_correlated_rank_deficient_p_gt_n);
  RUN_TEST(test_edge_cases_and_warm_start);
  RUN_TEST(test_hostile_certificates_rejected);
  RUN_TEST(test_proposal_only_and_verified_stage2);
  RUN_TEST(test_persistent_gram_and_cov_aa);
  RUN_TEST(test_lazy_group_gram_sgl);
  RUN_TEST(test_regularization_path_bytes);
  RUN_TEST(test_group_lasso_large_n_dual_cert);
  RUN_TEST(test_r88_p0_12_malformed_proposal_only);
  RUN_TEST(test_r88_p0_12_nan_in_x_proposal_only);
  RUN_TEST(test_r88_p0_13_path_u64_overflow);
  RUN_TEST(test_r88_p1_15_16_17_tiny_tight_inf_proposal);
  RUN_TEST(test_r88_p1_18_sgl_tiny_norm_hessian);
  RUN_TEST(test_r93_p1_17_path_scale_overflow);
  RUN_TEST(test_r93_p2_16_19_pzc_and_sgl_norm);
  RUN_TEST(test_r95_p2_22_path_gw_and_neg_sc_recovery);
  RUN_TEST(test_r100_p1_7_pzc_alpha_th_bounds);
  RUN_TEST(test_rf1_stage1_b1_regressions);
  RUN_TEST(test_s3a_validate_avx2_and_gram4x4);
  RUN_TEST(test_ct2_group_sgl_screen_and_cached_gram);

  std::printf("\nSummary: %d passed, %d failed\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
