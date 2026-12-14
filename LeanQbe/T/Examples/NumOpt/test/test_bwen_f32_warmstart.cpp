/*
 * test_bwen_f32_warmstart.cpp - ASan + UBSan + -O3 unit & parity tests for
 * bwen_f32_warmstart.h (Runtime-L3-Gated Hybrid f32 Warm-Start, C-F32) and
 * Reviewer-2 bwen_solver_f32.h hardening checks (P0-1, P1-5, P2-3).
 */

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>

#if defined(__linux__)
#include <dirent.h>
#endif

#include "bwen_dual_shard.h"
#include "bwen_f32_warmstart.h"

namespace {

static int g_pass = 0;
static int g_fail = 0;

#define EXPECT(cond, msg)                                                      \
  do {                                                                         \
    if (!(cond)) {                                                             \
      std::fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));   \
      ++g_fail;                                                                \
      return;                                                                  \
    }                                                                          \
  } while (0)

#define RUN_TEST(fn)                                                           \
  do {                                                                         \
    int before = g_fail;                                                       \
    fn();                                                                      \
    if (g_fail == before) {                                                    \
      ++g_pass;                                                                \
      std::printf("[PASS] %s\n", #fn);                                         \
    } else {                                                                   \
      std::printf("[FAIL] %s\n", #fn);                                         \
    }                                                                          \
  } while (0)

struct Rng {
  u64 s;
  explicit Rng(u64 seed) : s(seed) {}
  u64 next_u64() {
    u64 z = (s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
  }
  f64 uniform01() { return static_cast<f64>(next_u64() >> 11) * (1.0 / 9007199254740992.0); }
  f64 normal() {
    f64 u1 = std::max(1e-15, uniform01()), u2 = uniform01();
    return std::sqrt(-2.0 * std::log(u1)) * std::cos(6.28318530717958647692 * u2);
  }
};

struct OwnedProb {
  u64 n = 0, p = 0, n_groups = 0;
  std::vector<f64> X, y, lam_pos, lam_neg, rho, lo, hi, group_w;
  std::vector<u32> group_ptr, group_kind;

  BwenProb view() const {
    BwenProb pr{};
    pr.n = n; pr.p = p; pr.n_groups = n_groups;
    pr.X = X.data(); pr.y = y.data();
    pr.lam_pos = lam_pos.data(); pr.lam_neg = lam_neg.data();
    pr.rho = rho.data(); pr.lo = lo.data(); pr.hi = hi.data();
    pr.group_ptr = (n_groups > 0ULL) ? group_ptr.data() : nullptr;
    pr.group_kind = (n_groups > 0ULL) ? group_kind.data() : nullptr;
    pr.group_w = (n_groups > 0ULL) ? group_w.data() : nullptr;
    return pr;
  }

  double eff_tol(double base = 1e-9) const {
    double y2 = 0.0;
    for (u64 i = 0; i < n; ++i) { y2 += y[i] * y[i]; }
    return base * std::max(1.0, 0.5 * y2);
  }

  std::vector<uint64_t> pack_bwn1_words(u64 *byte_len_out) const {
    u64 total = bwen_prob_bytes_size(n, p, n_groups);
    *byte_len_out = total;
    std::vector<uint64_t> words((total + 7ULL) / 8ULL, 0ULL);
    u8 *b = reinterpret_cast<u8 *>(words.data());
    bwen_wr_u64(b, 0ULL, BWEN_WIRE_MAGIC);
    bwen_wr_u64(b, 8ULL, BWEN_WIRE_VERSION);
    bwen_wr_u64(b, 16ULL, n);
    bwen_wr_u64(b, 24ULL, p);
    bwen_wr_u64(b, 32ULL, n_groups);
    bwen_wr_u64(b, 40ULL, 0ULL);
    bwen_wr_u64(b, 48ULL, 0ULL);
    bwen_wr_u64(b, 56ULL, total);
    u64 off = BWEN_WIRE_HDR_BYTES;
    auto put = [&](const void *src, u64 bytes, u64 adv) {
      std::memcpy(b + off, src, static_cast<size_t>(bytes));
      off += adv;
    };
    put(X.data(), n * p * 8ULL, n * p * 8ULL);
    put(y.data(), n * 8ULL, n * 8ULL);
    put(lam_pos.data(), p * 8ULL, p * 8ULL);
    put(lam_neg.data(), p * 8ULL, p * 8ULL);
    put(rho.data(), p * 8ULL, p * 8ULL);
    put(lo.data(), p * 8ULL, p * 8ULL);
    put(hi.data(), p * 8ULL, p * 8ULL);
    if (n_groups > 0ULL) {
      put(group_ptr.data(), (n_groups + 1ULL) * 4ULL, bwen_align8((n_groups + 1ULL) * 4ULL));
      put(group_kind.data(), n_groups * 4ULL, bwen_align8(n_groups * 4ULL));
      put(group_w.data(), n_groups * 8ULL, n_groups * 8ULL);
    }
    return words;
  }
};

static OwnedProb make_prob(u64 n, u64 p, u64 seed, double corr, double lam_ratio) {
  OwnedProb op;
  op.n = n; op.p = p; op.n_groups = 0ULL;
  op.X.assign(static_cast<size_t>(n * p), 0.0);
  op.y.assign(static_cast<size_t>(n), 0.0);
  op.rho.assign(static_cast<size_t>(p), 0.0);
  op.lo.assign(static_cast<size_t>(p), iv_ninf());
  op.hi.assign(static_cast<size_t>(p), iv_pinf());
  Rng rng(seed);
  double inv_sn = 1.0 / std::sqrt(static_cast<double>(n));
  double sd = std::sqrt(std::max(0.0, 1.0 - corr * corr));
  for (u64 i = 0; i < n; ++i) {
    double prev = rng.normal();
    op.X[i] = prev * inv_sn;
    for (u64 j = 1; j < p; ++j) {
      prev = corr * prev + sd * rng.normal();
      op.X[j * n + i] = prev * inv_sn;
    }
  }
  for (u64 j = 0; j < std::min<u64>(8ULL, p); ++j) {
    double c = ((j & 1ULL) == 0ULL) ? 1.4 : -1.1;
    for (u64 i = 0; i < n; ++i) { op.y[i] += op.X[j * n + i] * c; }
  }
  for (u64 i = 0; i < n; ++i) { op.y[i] += 0.05 * rng.normal(); }
  double lmax = 0.0;
  for (u64 j = 0; j < p; ++j) {
    double s = 0.0;
    for (u64 i = 0; i < n; ++i) { s += op.X[j * n + i] * op.y[i]; }
    lmax = std::max(lmax, std::fabs(s));
  }
  op.lam_pos.assign(static_cast<size_t>(p), std::max(1e-4, lam_ratio * lmax));
  op.lam_neg = op.lam_pos;
  return op;
}

/* Independent Stage-2 exact f64 certification via bwen_dual_shard_check_single_bytes */
static u64 verify_stage2(const u8 *bwn1, u64 plen, u64 n, u64 p,
                         const u8 *s1_work, f64 tol) {
  u64 clen = 16ULL + (p + n) * 8ULL;
  std::vector<uint64_t> cbuf((clen + 7ULL) / 8ULL, 0ULL);
  u8 *cb = reinterpret_cast<u8 *>(cbuf.data());
  bwen_wr_f64(cb, 0ULL, tol);
  bwen_wr_u64(cb, 8ULL, 1ULL);
  std::memcpy(cb + 16ULL, s1_work + BWEN_OUT_HDR_BYTES, static_cast<size_t>((p + n) * 8ULL));
  u64 wlen = bwen_dual_shard_single_work_bytes(n, p, 0ULL) + 1024ULL;
  std::vector<uint64_t> work((wlen + 7ULL) / 8ULL, 0ULL);
  return bwen_dual_shard_check_single_bytes(bwn1, plen, cb, clen,
                                            reinterpret_cast<u8 *>(work.data()), wlen);
}

static u64 run_hybrid_and_certify(const OwnedProb &op, const BwenF32WarmConfig &cfg,
                                  bool proposal_only, BwenF32WarmStats *st_out) {
  u64 plen = 0ULL;
  auto pwords = op.pack_bwn1_words(&plen);
  const u8 *pbuf = reinterpret_cast<const u8 *>(pwords.data());
  double tol = op.eff_tol();
  uint64_t aux_words[3] = {0ULL, 0ULL, 0ULL};
  u8 *aux = reinterpret_cast<u8 *>(aux_words);
  bwen_wr_f64(aux, 0ULL, tol);
  bwen_wr_u64(aux, 8ULL, 4000ULL);
  bwen_wr_u64(aux, 16ULL, BWEN_AA_MAX_M | (proposal_only ? BWEN_FLAG_PROPOSAL_ONLY : 0ULL));
  u64 wlen = bwen_solver_work_bytes(op.n, op.p, op.n_groups, BWEN_AA_MAX_M);
  std::vector<uint64_t> work((wlen + 7ULL) / 8ULL, 0ULL);
  u8 *wb = reinterpret_cast<u8 *>(work.data());
  u64 s1 = bwen_solve_hybrid_f32_warmstart_bytes(pbuf, plen, aux, 24ULL, wb, wlen, &cfg, st_out);
  if (s1 != 1ULL) { return 0ULL; }
  return verify_stage2(pbuf, plen, op.n, op.p, wb, tol);
}

#if defined(__linux__)
static int count_open_fds() {
  DIR *d = ::opendir("/proc/self/fd");
  if (d == nullptr) { return -1; }
  int cnt = 0;
  while (::readdir(d) != nullptr) { ++cnt; }
  ::closedir(d);
  return cnt;
}
#endif

static u64 g_f32_hook_calls = 0ULL;
static u64 g_f64_hook_calls = 0ULL;
static u64 hook_f32(const u8 *pb, u64 pl, const u8 *ab, u64 al, u8 *w, u64 wl) {
  ++g_f32_hook_calls;
  return bwen_f32_solve_bytes(pb, pl, ab, al, w, wl);
}
static u64 hook_f64(const u8 *pb, u64 pl, const u8 *ab, u64 al, u8 *w, u64 wl) {
  ++g_f64_hook_calls;
  return bwen_solve_and_check_bytes(pb, pl, ab, al, w, wl);
}

static void test_l3_cache_parser_and_detection() {
  EXPECT(bwen_parse_cache_size_str("32768K\n") == (32ULL << 20), "32768K");
  EXPECT(bwen_parse_cache_size_str("  128M ") == (128ULL << 20), "128M");
  EXPECT(bwen_parse_cache_size_str("384MiB") == (384ULL << 20), "384MiB");
  EXPECT(bwen_parse_cache_size_str("1G") == (1ULL << 30), "1G");
  EXPECT(bwen_parse_cache_size_str("33554432") == (32ULL << 20), "raw bytes");
  EXPECT(bwen_parse_cache_size_str(nullptr) == 0ULL, "null");
  EXPECT(bwen_parse_cache_size_str("") == 0ULL, "empty");
  EXPECT(bwen_parse_cache_size_str("0K") == 0ULL, "zero");
  EXPECT(bwen_parse_cache_size_str("-32K") == 0ULL, "negative");
  EXPECT(bwen_parse_cache_size_str("32T") == 0ULL, "bad suffix");
  EXPECT(bwen_parse_cache_size_str("32K_junk") == 0ULL, "trailing junk");
  EXPECT(bwen_parse_cache_size_str("12.5M") == 0ULL, "decimal");
  EXPECT(bwen_parse_cache_size_str("18446744073709551616") == 0ULL, "u64 overflow");
  EXPECT(bwen_parse_cache_size_str("18014398509481984K") == 0ULL, "mult overflow");

#if defined(__linux__)
  int fd0 = count_open_fds();
#endif
  BwenL3CacheInfo c1{}, c2{};
  for (int k = 0; k < 8; ++k) { (void)bf32w_detect_l3_uncached(); }
  bwen_detect_l3_cache_info(&c1);
  c2 = bwen_detect_l3_cache_info(nullptr);
#if defined(__linux__)
  int fd1 = count_open_fds();
  EXPECT(fd0 < 0 || fd0 == fd1, "zero FD leaks across L3 sysfs scans");
#endif
  EXPECT(c1.l3_slice_bytes >= (256ULL << 10), "slice >= 256 KiB");
  EXPECT(c1.l3_socket_bytes >= c1.l3_slice_bytes, "socket >= slice");
  EXPECT(c1.l3_total_bytes >= c1.l3_socket_bytes, "total >= socket");
  EXPECT(c1.l3_socket_bytes == c2.l3_socket_bytes && c1.source == c2.source, "cached");
}

static void test_r2_f32_hardening_guards() {
  /* [R2 P1-5] aj == 0.0 on unbounded box must return clamped 0.0, never +-Inf */
  EXPECT(bf32_scalar_prox(2.5, 0.0, 0.1, 0.1, iv_ninf(), iv_pinf()) == 0.0, "prox +cj aj=0");
  EXPECT(bf32_scalar_prox(-2.5, 0.0, 0.1, 0.1, iv_ninf(), iv_pinf()) == 0.0, "prox -cj aj=0");
  EXPECT(bf32_scalar_prox(2.5, 0.0, 0.1, 0.1, 1.25, iv_pinf()) == 1.25, "prox lo>0 aj=0");

  OwnedProb op = make_prob(37ULL, 20ULL, 101ULL, 0.3, 0.15);
  /* Make column 0 identically zero with unbounded box and rho == 0 (aj == 0) */
  for (u64 i = 0; i < op.n; ++i) { op.X[i] = 0.0; }
  op.lam_pos[0] = 0.01; op.lam_neg[0] = 0.01;

  BwenProb pv = op.view();
  std::vector<u8> bwf1;
  bool scaled = false;
  EXPECT(bwen_pack_bwn1_to_bwf1(&pv, &bwf1, &scaled) && !scaled, "pack n=37");

  /* Non-finite X entries (NaN / Inf in both AVX2 body & scalar tail) rejected */
  for (u64 idx : {3ULL, 36ULL}) {
    OwnedProb bad_x = op;
    bad_x.X[idx] = std::numeric_limits<double>::quiet_NaN();
    BwenProb bv = bad_x.view();
    std::vector<u8> tmp_bwf1;
    EXPECT(!bwen_pack_bwn1_to_bwf1(&bv, &tmp_bwf1, nullptr), "NaN in X rejected");
    bad_x.X[idx] = iv_pinf();
    EXPECT(!bwen_pack_bwn1_to_bwf1(&bv, &tmp_bwf1, nullptr), "Inf in X rejected");
  }

  /* [R2 P0-1] Unaligned prob_buf rejected before any 64-bit header read */
  u64 plen = 0ULL;
  auto bwn1_w = op.pack_bwn1_words(&plen);
  std::vector<u8> unaligned_f(bwf1.size() + 8u, 0u);
  std::vector<u8> unaligned_d(static_cast<size_t>(plen + 8ULL), 0u);
  std::memcpy(unaligned_f.data() + 1u, bwf1.data(), bwf1.size());
  std::memcpy(unaligned_d.data() + 4u, bwn1_w.data(), static_cast<size_t>(plen));
  u64 fwlen = bwen_f32_solver_work_bytes(op.n, op.p, 0ULL);
  std::vector<uint64_t> fwork((fwlen + 7ULL) / 8ULL, 0ULL);
  u8 *fwb = reinterpret_cast<u8 *>(fwork.data());
  EXPECT(bwen_f32_solve_bytes(unaligned_f.data() + 1u, bwf1.size(), nullptr, 0ULL,
                              fwb, fwlen) == 0ULL, "unaligned BWF1 rejected");
  EXPECT(bwen_f32_polish_f64_bytes(unaligned_d.data() + 4u, plen, nullptr, 0ULL,
                                   fwb, fwlen) == 0ULL, "unaligned BWN1 rejected");

  /* [R2 P2-3] Non-zero / NaN SIMD tail padding in [n=37, n_pad=40) rejected */
  std::vector<u8> bad_pad = bwf1;
  float *x32_bad = reinterpret_cast<float *>(bad_pad.data() + BWEN_F32_HDR_BYTES);
  x32_bad[2ULL * 40ULL + 38ULL] = 1.0e-5f;
  EXPECT(bwen_f32_solve_bytes(bad_pad.data(), bad_pad.size(), nullptr, 0ULL,
                              fwb, fwlen) == 0ULL && bwen_rd_u64(fwb, 56ULL) == 0ULL,
         "non-zero tail padding rejected");
  x32_bad[2ULL * 40ULL + 38ULL] = std::numeric_limits<float>::quiet_NaN();
  EXPECT(bwen_f32_solve_bytes(bad_pad.data(), bad_pad.size(), nullptr, 0ULL,
                              fwb, fwlen) == 0ULL && bwen_rd_u64(fwb, 56ULL) == 0ULL,
         "NaN tail padding rejected");

  /* Zero-column aj==0 problem solves cleanly under FORCE and certifies Stage-2 */
  BwenF32WarmConfig cfg;
  cfg.mode = BWEN_F32_WARM_FORCE;
  BwenF32WarmStats st{};
  EXPECT(run_hybrid_and_certify(op, cfg, true, &st) == 1ULL && st.used_f32, "zero-col cert");
}

static void test_modes_families_and_prepacked() {
  /* 1. LASSO: OFF, AUTO (below 256MB -> skip), FORCE, pre-packed + hooks */
  OwnedProb lasso = make_prob(75ULL, 48ULL, 202ULL, 0.75, 0.08);
  BwenF32WarmStats st{};
  BwenF32WarmConfig cfg;

  cfg.mode = BWEN_F32_WARM_OFF;
  EXPECT(run_hybrid_and_certify(lasso, cfg, true, &st) == 1ULL, "LASSO OFF cert");
  EXPECT(!st.used_f32 && st.skip_reason == BWEN_F32_SKIP_MODE_OFF, "LASSO OFF skip");

  cfg.mode = BWEN_F32_WARM_AUTO;
  EXPECT(run_hybrid_and_certify(lasso, cfg, true, &st) == 1ULL, "LASSO AUTO below thr");
  EXPECT(!st.used_f32 && st.skip_reason == BWEN_F32_SKIP_BELOW_THRESHOLD, "below thr");

  std::vector<u8> pre;
  BwenProb lv = lasso.view();
  EXPECT(bwen_pack_bwn1_to_bwf1(&lv, &pre, nullptr), "prepack LASSO");
  cfg.mode = BWEN_F32_WARM_FORCE;
  cfg.prepacked_bwf1 = pre.data();
  cfg.prepacked_bwf1_len = pre.size();
  cfg.f32_solve_fn = hook_f32;
  cfg.f64_solve_fn = hook_f64;
  g_f32_hook_calls = 0ULL; g_f64_hook_calls = 0ULL;
  EXPECT(run_hybrid_and_certify(lasso, cfg, false, &st) == 1ULL, "prepacked + hooks cert");
  EXPECT(st.used_f32 && st.pack_ms == 0.0 && g_f32_hook_calls == 1ULL &&
         g_f64_hook_calls >= 1ULL, "prepacked zero pack_ms & hooks invoked");

  /* 2. Elastic-Net (rho > 0): AUTO skips (HAS_RHO), FORCE runs & certifies */
  OwnedProb enet = make_prob(64ULL, 40ULL, 303ULL, 0.8, 0.06);
  std::fill(enet.rho.begin(), enet.rho.end(), 0.25);
  BwenF32WarmConfig c_auto; c_auto.mode = BWEN_F32_WARM_AUTO;
  c_auto.cache_threshold_bytes = 1024ULL;
  EXPECT(run_hybrid_and_certify(enet, c_auto, true, &st) == 1ULL, "ENet AUTO cert");
  EXPECT(!st.used_f32 && st.skip_reason == BWEN_F32_SKIP_HAS_RHO, "ENet AUTO skip rho");
  BwenF32WarmConfig c_force; c_force.mode = BWEN_F32_WARM_FORCE;
  EXPECT(run_hybrid_and_certify(enet, c_force, true, &st) == 1ULL && st.used_f32, "ENet FORCE");

  /* 3. Group-SGL (ng > 0): AUTO skips (HAS_GROUPS), FORCE runs & certifies */
  OwnedProb sgl = make_prob(60ULL, 32ULL, 404ULL, 0.5, 0.05);
  sgl.n_groups = 8ULL;
  sgl.group_ptr.resize(9u);
  for (u32 g = 0; g <= 8u; ++g) { sgl.group_ptr[g] = g * 4u; }
  sgl.group_kind.assign(8u, BWEN_KIND_GROUP_SGL);
  sgl.group_w.assign(8u, 0.25);
  EXPECT(run_hybrid_and_certify(sgl, c_auto, true, &st) == 1ULL, "SGL AUTO cert");
  EXPECT(!st.used_f32 && st.skip_reason == BWEN_F32_SKIP_HAS_GROUPS, "SGL AUTO skip ng");
  EXPECT(run_hybrid_and_certify(sgl, c_force, true, &st) == 1ULL && st.used_f32, "SGL FORCE");

  /* 4. Boxed / NNLS (0 <= beta_j <= 0.6, lam = 0): FORCE certifies Stage-2 */
  OwnedProb nnls = make_prob(70ULL, 36ULL, 505ULL, 0.6, 0.0);
  std::fill(nnls.lam_pos.begin(), nnls.lam_pos.end(), 0.0);
  std::fill(nnls.lam_neg.begin(), nnls.lam_neg.end(), 0.0);
  std::fill(nnls.lo.begin(), nnls.lo.end(), 0.0);
  std::fill(nnls.hi.begin(), nnls.hi.end(), 0.6);
  EXPECT(run_hybrid_and_certify(nnls, c_force, true, &st) == 1ULL && st.used_f32, "NNLS FORCE");
}

static void test_extreme_scale_pow2_columns() {
  OwnedProb ex = make_prob(67ULL, 24ULL, 606ULL, 0.4, 0.10);
  /* Rescale columns 0..3 by 1e30 (beta ~ 1e-30) and columns 4..7 by 1e-30 (beta ~ 1e30) */
  for (u64 j = 0; j < 4ULL; ++j) {
    for (u64 i = 0; i < ex.n; ++i) { ex.X[j * ex.n + i] *= 1.0e30; }
    ex.lam_pos[j] *= 1.0e30; ex.lam_neg[j] *= 1.0e30;
  }
  for (u64 j = 4ULL; j < 8ULL; ++j) {
    for (u64 i = 0; i < ex.n; ++i) { ex.X[j * ex.n + i] *= 1.0e-30; }
    ex.lam_pos[j] *= 1.0e-30; ex.lam_neg[j] *= 1.0e-30;
  }
  BwenProb ev = ex.view();
  std::vector<u8> bwf1;
  bool used_scale = false;
  EXPECT(bwen_pack_bwn1_to_bwf1(&ev, &bwf1, &used_scale) && used_scale, "pow2 scale triggered");
  u64 n_pad = (ex.n + 3ULL) & ~3ULL;
  u64 sc_off = BWEN_F32_HDR_BYTES + bf32_align8(n_pad * ex.p * 4ULL) +
               ex.n * 8ULL + 5ULL * ex.p * 8ULL;
  for (u64 j = 0; j < ex.p; ++j) {
    u64 sbits = bf32_rd_u64(bwf1.data(), sc_off + j * 8ULL);
    EXPECT((sbits & 0xFFFFFFFFFFFFFULL) == 0ULL, "col_scale[j] is exact power of 2");
  }
  BwenF32WarmConfig cfg;
  cfg.mode = BWEN_F32_WARM_AUTO;
  cfg.cache_threshold_bytes = 4096ULL;
  cfg.probe_iters = 0ULL;
  BwenF32WarmStats st{};
  EXPECT(run_hybrid_and_certify(ex, cfg, true, &st) == 1ULL, "extreme 1e+-30 Stage-2 cert");
  EXPECT(st.used_f32 && st.used_col_scale, "extreme used_f32 & used_col_scale");
}

static void test_dynamic_stall_trigger_probe() {
  BwenF32WarmConfig cfg;
  cfg.mode = BWEN_F32_WARM_AUTO;
  cfg.cache_threshold_bytes = 32768ULL; /* 32 KiB < X_bytes (122.9 KiB) */
  cfg.probe_iters = 5ULL;

  /* (A) Fast-converging sparse problem -> 5-iter probe skips BWF1 packing */
  OwnedProb fast_p = make_prob(96ULL, 160ULL, 707ULL, 0.05, 0.55);
  BwenF32WarmStats st_fast{};
  EXPECT(run_hybrid_and_certify(fast_p, cfg, true, &st_fast) == 1ULL, "probe fast cert");
  EXPECT(st_fast.probe_ms > 0.0 && !st_fast.used_f32 && st_fast.pack_ms == 0.0,
         "fast probe skipped f32 packing");
  EXPECT(st_fast.skip_reason == BWEN_F32_SKIP_PROBE_CONVERGED ||
         st_fast.skip_reason == BWEN_F32_SKIP_PROBE_SCREENED, "probe skip reason");

  /* (B) Slow ill-conditioned Toeplitz (corr=0.97, low lam) -> probe triggers f32 */
  OwnedProb slow_p = make_prob(96ULL, 160ULL, 808ULL, 0.97, 0.002);
  BwenF32WarmStats st_slow{};
  EXPECT(run_hybrid_and_certify(slow_p, cfg, true, &st_slow) == 1ULL, "probe slow cert");
  EXPECT(st_slow.probe_ms > 0.0 && st_slow.used_f32 &&
         st_slow.skip_reason == BWEN_F32_SKIP_NONE && st_slow.pack_ms > 0.0,
         "ill-conditioned probe triggered f32 warm-start");
}

}  // namespace

int main() {
  RUN_TEST(test_l3_cache_parser_and_detection);
  RUN_TEST(test_r2_f32_hardening_guards);
  RUN_TEST(test_modes_families_and_prepacked);
  RUN_TEST(test_extreme_scale_pow2_columns);
  RUN_TEST(test_dynamic_stall_trigger_probe);
  std::printf("== test_bwen_f32_warmstart: %d passed, %d failed ==\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
