#ifndef LEANQBE_NUMOPT_BWEN_F32_WARMSTART_H
#define LEANQBE_NUMOPT_BWEN_F32_WARMSTART_H

/*
 * bwen_f32_warmstart.h - Runtime-L3-Gated Hybrid f32 Warm-Start Driver (C-F32).
 *
 * Self-contained C++17 / POSIX Stage-1 untrusted wrapper combining:
 *   1. Zero-leak, cached runtime L3 cache topology detection
 *      (bwen_detect_l3_cache_info & pure bwen_parse_cache_size_str).
 *   2. 1-pass lossless power-of-2 auto-scaled BWN1 -> BWF1 packer
 *      (bwen_pack_bwn1_to_bwf1, zero f32 overflow/underflow via s_j = 2^e_j).
 *   3. Dynamic stall-trigger f64 probe + coarse f32(tol=1e-4, cap=300) ->
 *      warm-started full f64 bwen_solve_and_check_bytes hybrid driver
 *      (bwen_solve_hybrid_f32_warmstart_bytes) with pluggable JIT hooks.
 */

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#if defined(__linux__)
#include <dirent.h>
#include <unistd.h>
#elif defined(__unix__) || defined(__APPLE__)
#include <unistd.h>
#endif

#include "bwen_mixed_prec.h"
#include "bwen_solver.h"
#include "bwen_solver_f32.h"

#define BWEN_F32_FALLBACK_L3_BYTES  (32ULL << 20)  /* 32 MiB conservative fallback */
#define BWEN_F32_MIN_AUTO_THR_BYTES (256ULL << 20) /* 256 MiB auto-threshold floor */

enum BwenL3CacheSource : uint32_t {
  BWEN_L3_SRC_FALLBACK = 0u,
  BWEN_L3_SRC_SYSFS    = 1u,
  BWEN_L3_SRC_SYSCONF  = 2u,
};

struct BwenL3CacheInfo {
  uint64_t l3_slice_bytes;
  uint64_t l3_socket_bytes;
  uint64_t l3_total_bytes;
  uint32_t source;
};

enum BwenF32WarmMode : uint32_t {
  BWEN_F32_WARM_OFF   = 0u,
  BWEN_F32_WARM_AUTO  = 1u,
  BWEN_F32_WARM_FORCE = 2u,
};

enum BwenF32WarmSkipReason : uint32_t {
  BWEN_F32_SKIP_NONE             = 0u,
  BWEN_F32_SKIP_MODE_OFF         = 1u,
  BWEN_F32_SKIP_CALLER_WARM      = 2u,
  BWEN_F32_SKIP_HAS_GROUPS       = 3u,
  BWEN_F32_SKIP_HAS_RHO          = 4u,
  BWEN_F32_SKIP_BELOW_THRESHOLD  = 5u,
  BWEN_F32_SKIP_PROBE_CONVERGED  = 6u,
  BWEN_F32_SKIP_PROBE_SCREENED   = 7u,
  BWEN_F32_SKIP_PACK_OR_F32_FAIL = 8u,
};

typedef u64 (*BwenBytesSolveFn)(const u8 *prob_buf, u64 plen, const u8 *aux_buf,
                                u64 alen, u8 *work, u64 wlen);

struct BwenF32WarmConfig {
  BwenF32WarmMode mode = BWEN_F32_WARM_AUTO;
  uint64_t cache_threshold_bytes = 0ULL; /* 0 = max(2 * l3_socket_bytes, 256 MiB) */
  uint64_t probe_iters = 5ULL;           /* 0 disables dynamic stall-trigger probe */
  double f32_tol_mult = 1e4;
  double f32_tol_floor = 1e-4;
  uint64_t f32_max_iters = 300ULL;
  const uint8_t *prepacked_bwf1 = nullptr;
  uint64_t prepacked_bwf1_len = 0ULL;
  BwenBytesSolveFn f32_solve_fn = nullptr;
  BwenBytesSolveFn f64_solve_fn = nullptr;
};

struct BwenF32WarmStats {
  bool used_f32 = false;
  BwenF32WarmSkipReason skip_reason = BWEN_F32_SKIP_NONE;
  uint64_t detected_l3_slice_bytes = 0ULL;
  uint64_t detected_l3_socket_bytes = 0ULL;
  uint64_t detected_l3_total_bytes = 0ULL;
  uint64_t threshold_bytes = 0ULL;
  uint64_t x_bytes = 0ULL;
  uint64_t probe_screened_cols = 0ULL;
  bool used_col_scale = false;
  double pack_ms = 0.0;
  double probe_ms = 0.0;
  double f32_ms = 0.0;
  double f64_ms = 0.0;
  uint64_t s1_rc = 0ULL;
};

static inline const char *bwen_f32_warm_skip_reason_str(BwenF32WarmSkipReason r) {
  switch (r) {
    case BWEN_F32_SKIP_NONE:             return "none";
    case BWEN_F32_SKIP_MODE_OFF:         return "mode_off";
    case BWEN_F32_SKIP_CALLER_WARM:      return "caller_warm_beta";
    case BWEN_F32_SKIP_HAS_GROUPS:       return "has_groups";
    case BWEN_F32_SKIP_HAS_RHO:          return "has_l2_rho";
    case BWEN_F32_SKIP_BELOW_THRESHOLD:  return "below_l3_threshold";
    case BWEN_F32_SKIP_PROBE_CONVERGED:  return "probe_converged";
    case BWEN_F32_SKIP_PROBE_SCREENED:   return "probe_screened_fits_l3";
    case BWEN_F32_SKIP_PACK_OR_F32_FAIL: return "pack_or_f32_fallback";
  }
  return "unknown";
}

static inline double bf32w_now_ms(void) {
  using clk = std::chrono::steady_clock;
  return std::chrono::duration<double, std::milli>(clk::now().time_since_epoch()).count();
}

/* 1. Runtime L3 Cache Topology Detection & Pure Size-String Parser */
static inline bool bf32w_is_space(char c) {
  return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static inline uint64_t bwen_parse_cache_size_str(const char *s) {
  if (s == nullptr) { return 0ULL; }
  const char *p = s;
  while (bf32w_is_space(*p)) { ++p; }
  if (*p < '0' || *p > '9') { return 0ULL; }
  uint64_t val = 0ULL;
  while (*p >= '0' && *p <= '9') {
    uint64_t d = static_cast<uint64_t>(*p - '0');
    if (val > (UINT64_MAX - d) / 10ULL) { return 0ULL; }
    val = val * 10ULL + d;
    ++p;
  }
  if (val == 0ULL) { return 0ULL; }
  uint64_t mult = 1ULL;
  char u = *p;
  if (u == 'k' || u == 'K' || u == 'm' || u == 'M' || u == 'g' || u == 'G') {
    if (u == 'k' || u == 'K') { mult = 1024ULL; }
    else if (u == 'm' || u == 'M') { mult = 1024ULL * 1024ULL; }
    else { mult = 1024ULL * 1024ULL * 1024ULL; }
    ++p;
    if (*p == 'i' || *p == 'I') {
      if (p[1] != 'b' && p[1] != 'B') { return 0ULL; }
      p += 2;
    } else if (*p == 'b' || *p == 'B') { ++p; }
  } else if (u == 'b' || u == 'B') { ++p; }
  while (bf32w_is_space(*p)) { ++p; }
  if (*p != '\0' || val > UINT64_MAX / mult) { return 0ULL; }
  return val * mult;
}

#if defined(__linux__)
static inline bool bf32w_read_first_line(const char *path, char *buf, size_t cap) {
  if (cap == 0u) { return false; }
  FILE *fp = std::fopen(path, "r");
  if (fp == nullptr) { return false; }
  char *ok = std::fgets(buf, static_cast<int>(cap), fp);
  std::fclose(fp);
  if (ok == nullptr) { return false; }
  size_t len = std::strlen(buf);
  while (len > 0u && bf32w_is_space(buf[len - 1u])) { buf[--len] = '\0'; }
  return len > 0u;
}

static inline bool bf32w_parse_pkg_id(const char *path, int *pkg_out) {
  char buf[64];
  if (!bf32w_read_first_line(path, buf, sizeof(buf))) { return false; }
  char *endp = nullptr;
  long v = std::strtol(buf, &endp, 10);
  if (endp == buf || *endp != '\0' || v < 0 || v > 65535) { return false; }
  *pkg_out = static_cast<int>(v);
  return true;
}
#endif

static inline BwenL3CacheInfo bf32w_detect_l3_uncached(void) {
#if defined(__linux__)
  DIR *dir = ::opendir("/sys/devices/system/cpu");
  if (dir != nullptr) {
    uint64_t slice0 = 0ULL;
    int pkg0 = 0;
    bool have_ref = false;
    char sbuf[128];
    if (bf32w_read_first_line("/sys/devices/system/cpu/cpu0/cache/index3/size",
                              sbuf, sizeof(sbuf))) {
      slice0 = bwen_parse_cache_size_str(sbuf);
      if (slice0 > 0ULL) {
        (void)bf32w_parse_pkg_id(
            "/sys/devices/system/cpu/cpu0/topology/physical_package_id", &pkg0);
        have_ref = true;
      }
    }
    struct Domain { int pkg; std::string shared; uint64_t bytes; };
    std::vector<Domain> domains;
    struct dirent *ent = nullptr;
    while ((ent = ::readdir(dir)) != nullptr) {
      const char *nm = ent->d_name;
      if (nm[0] != 'c' || nm[1] != 'p' || nm[2] != 'u' || nm[3] < '0' || nm[3] > '9') { continue; }
      bool digits = true;
      for (const char *q = nm + 3; *q != '\0'; ++q) {
        if (*q < '0' || *q > '9') { digits = false; break; }
      }
      if (!digits) { continue; }
      char path[512];
      std::snprintf(path, sizeof(path), "/sys/devices/system/cpu/%s/cache/index3/level", nm);
      if (bf32w_read_first_line(path, sbuf, sizeof(sbuf)) && std::strcmp(sbuf, "3") != 0) {
        continue;
      }
      std::snprintf(path, sizeof(path), "/sys/devices/system/cpu/%s/cache/index3/size", nm);
      if (!bf32w_read_first_line(path, sbuf, sizeof(sbuf))) { continue; }
      uint64_t sz = bwen_parse_cache_size_str(sbuf);
      if (sz == 0ULL) { continue; }
      int pkg = 0;
      std::snprintf(path, sizeof(path),
                    "/sys/devices/system/cpu/%s/topology/physical_package_id", nm);
      (void)bf32w_parse_pkg_id(path, &pkg);
      if (!have_ref) { slice0 = sz; pkg0 = pkg; have_ref = true; }
      std::snprintf(path, sizeof(path),
                    "/sys/devices/system/cpu/%s/cache/index3/shared_cpu_list", nm);
      std::string key = bf32w_read_first_line(path, sbuf, sizeof(sbuf))
                            ? std::string(sbuf) : std::string(nm);
      bool dup = false;
      for (const auto &d : domains) { if (d.shared == key) { dup = true; break; } }
      if (!dup) { domains.push_back({pkg, std::move(key), sz}); }
    }
    ::closedir(dir);
    if (have_ref && slice0 > 0ULL && !domains.empty()) {
      uint64_t sock_b = 0ULL, tot_b = 0ULL;
      for (const auto &d : domains) {
        if (tot_b <= UINT64_MAX - d.bytes) { tot_b += d.bytes; }
        if (d.pkg == pkg0 && sock_b <= UINT64_MAX - d.bytes) { sock_b += d.bytes; }
      }
      if (sock_b < slice0) { sock_b = slice0; }
      if (tot_b < sock_b) { tot_b = sock_b; }
      return {slice0, sock_b, tot_b, BWEN_L3_SRC_SYSFS};
    }
  }
#endif
#if defined(_SC_LEVEL3_CACHE_SIZE)
  long sc = ::sysconf(_SC_LEVEL3_CACHE_SIZE);
  if (sc > 0L) {
    uint64_t b = static_cast<uint64_t>(sc);
    return {b, b, b, BWEN_L3_SRC_SYSCONF};
  }
#endif
  return {BWEN_F32_FALLBACK_L3_BYTES, BWEN_F32_FALLBACK_L3_BYTES,
          BWEN_F32_FALLBACK_L3_BYTES, BWEN_L3_SRC_FALLBACK};
}

static inline BwenL3CacheInfo bwen_detect_l3_cache_info(BwenL3CacheInfo *out = nullptr) {
  static const BwenL3CacheInfo kCached = bf32w_detect_l3_uncached();
  if (out != nullptr) { *out = kCached; }
  return kCached;
}

/* 2. Lossless Power-of-2 Auto-Scaled BWN1 -> BWF1 Packer */
static inline bool bwen_pack_bwn1_to_bwf1(const BwenProb *pr, std::vector<uint8_t> *out_bwf1,
                                          bool *used_col_scale_out = nullptr) {
  if (used_col_scale_out != nullptr) { *used_col_scale_out = false; }
  if (pr == nullptr || out_bwf1 == nullptr || !bwen_validate_prob_meta(pr)) { return false; }
  const uint64_t n = pr->n, p = pr->p, ng = pr->n_groups;
  const uint64_t n_pad = (n + 3ULL) & ~3ULL;
  const uint64_t sz_unscaled = bwen_f32_prob_bytes_size(n, p, ng, 0ULL);
  const uint64_t sz_scaled = bwen_f32_prob_bytes_size(n, p, ng, BWEN_F32_FLAG_SCALE);
  if (sz_unscaled == 0ULL || sz_scaled == 0ULL) { return false; }
  out_bwf1->assign(static_cast<size_t>(sz_scaled), 0u);
  if ((reinterpret_cast<uintptr_t>(out_bwf1->data()) & 7ULL) != 0ULL) {
    out_bwf1->clear();
    return false;
  }
  const double scale_hi = c0_bits_to_f64(BWEN_X32_SCALE_HI_BITS); /* 2^60  */
  const double scale_lo = c0_bits_to_f64(BWEN_X32_SCALE_LO_BITS); /* 2^-60 */
  float *X32 = reinterpret_cast<float *>(out_bwf1->data() + BWEN_F32_HDR_BYTES);
  std::vector<double> scales;
  bool any_scaled = false;

  for (uint64_t j = 0ULL; j < p; ++j) {
    const double *col = pr->X + j * n;
    float *dst = X32 + j * n_pad;
    double max_abs = 0.0;
    uint64_t nonfin_bits = 0ULL;
    uint64_t i = 0ULL;
#if defined(__AVX2__)
    const __m256d vabs = _mm256_castsi256_pd(_mm256_set1_epi64x(0x7FFFFFFFFFFFFFFFLL));
    __m256d vmax0 = _mm256_setzero_pd(), vmax1 = _mm256_setzero_pd();
    __m256d vnf = _mm256_setzero_pd();
    const uint64_t n8 = n & ~7ULL;
    while (i < n8) {
      __m256d v0 = _mm256_loadu_pd(col + i);
      __m256d v1 = _mm256_loadu_pd(col + i + 4ULL);
      _mm_storeu_ps(dst + i, _mm256_cvtpd_ps(v0));
      _mm_storeu_ps(dst + i + 4ULL, _mm256_cvtpd_ps(v1));
      vmax0 = _mm256_max_pd(vmax0, _mm256_and_pd(v0, vabs));
      vmax1 = _mm256_max_pd(vmax1, _mm256_and_pd(v1, vabs));
      vnf = _mm256_or_pd(vnf, _mm256_or_pd(_mm256_sub_pd(v0, v0), _mm256_sub_pd(v1, v1)));
      i += 8ULL;
    }
    __m256d vmax = _mm256_max_pd(vmax0, vmax1);
    alignas(32) double mbuf[4];
    alignas(32) uint64_t nfbuf[4];
    _mm256_store_pd(mbuf, vmax);
    _mm256_store_si256(reinterpret_cast<__m256i *>(nfbuf),
                       _mm256_castpd_si256(_mm256_and_pd(vnf, vabs)));
    max_abs = std::max(std::max(mbuf[0], mbuf[1]), std::max(mbuf[2], mbuf[3]));
    nonfin_bits = (nfbuf[0] | nfbuf[1]) | (nfbuf[2] | nfbuf[3]);
#endif
    while (i < n) {
      double x = col[i];
      uint64_t b = c0_f64_to_bits(x) & IV64_ABS_MASK;
      if (b >= IV64_EXP_MASK) { nonfin_bits |= b; }
      double ax = c0_bits_to_f64(b);
      if (ax > max_abs) { max_abs = ax; }
      dst[i] = static_cast<float>(x);
      ++i;
    }
    if (nonfin_bits != 0ULL) {
      out_bwf1->clear();
      return false;
    }
    for (uint64_t k = n; k < n_pad; ++k) { dst[k] = 0.0f; }
    if (max_abs > 0.0 && (max_abs < scale_lo || max_abs > scale_hi)) {
      if (!any_scaled) { scales.assign(static_cast<size_t>(p), 1.0); any_scaled = true; }
      double sj = 1.0, inv_sj = 1.0;
      bwen_pow2_scale_for_max(max_abs, &sj, &inv_sj);
      scales[static_cast<size_t>(j)] = sj;
      for (uint64_t i = 0ULL; i < n; ++i) { dst[i] = static_cast<float>(col[i] * inv_sj); }
    }
  }

  const uint64_t flags = any_scaled ? BWEN_F32_FLAG_SCALE : 0ULL;
  const uint64_t total = any_scaled ? sz_scaled : sz_unscaled;
  if (!any_scaled) { out_bwf1->resize(static_cast<size_t>(sz_unscaled)); }
  uint8_t *buf = out_bwf1->data();
  bf32_wr_u64(buf, 0ULL, BWEN_F32_MAGIC);
  bf32_wr_u64(buf, 8ULL, BWEN_F32_VER);
  bf32_wr_u64(buf, 16ULL, n);
  bf32_wr_u64(buf, 24ULL, p);
  bf32_wr_u64(buf, 32ULL, ng);
  bf32_wr_u64(buf, 40ULL, n_pad);
  bf32_wr_u64(buf, 48ULL, flags);
  bf32_wr_u64(buf, 56ULL, total);

  uint64_t off = BWEN_F32_HDR_BYTES + bf32_align8(n_pad * p * 4ULL);
  std::memcpy(buf + off, pr->y, static_cast<size_t>(n * 8ULL));       off += n * 8ULL;
  std::memcpy(buf + off, pr->lam_pos, static_cast<size_t>(p * 8ULL)); off += p * 8ULL;
  std::memcpy(buf + off, pr->lam_neg, static_cast<size_t>(p * 8ULL)); off += p * 8ULL;
  std::memcpy(buf + off, pr->rho, static_cast<size_t>(p * 8ULL));     off += p * 8ULL;
  std::memcpy(buf + off, pr->lo, static_cast<size_t>(p * 8ULL));      off += p * 8ULL;
  std::memcpy(buf + off, pr->hi, static_cast<size_t>(p * 8ULL));      off += p * 8ULL;
  if (any_scaled) {
    std::memcpy(buf + off, scales.data(), static_cast<size_t>(p * 8ULL));
    off += p * 8ULL;
  }
  if (ng > 0ULL) {
    std::memcpy(buf + off, pr->group_ptr, static_cast<size_t>((ng + 1ULL) * 4ULL));
    off += bf32_align8((ng + 1ULL) * 4ULL);
    std::memcpy(buf + off, pr->group_kind, static_cast<size_t>(ng * 4ULL));
    off += bf32_align8(ng * 4ULL);
    std::memcpy(buf + off, pr->group_w, static_cast<size_t>(ng * 8ULL));
    off += ng * 8ULL;
  }
  if (off != total) { out_bwf1->clear(); return false; }
  if (used_col_scale_out != nullptr) { *used_col_scale_out = any_scaled; }
  return true;
}

/* 3. Hybrid f32(tol=1e-4, cap=300) -> Warm Full f64 Driver */
static inline u64 bf32w_run_warm_f64(BwenBytesSolveFn fn64, const u8 *prob_buf, u64 plen,
                                     u64 p, f64 eff_tol, u64 max_iters, u64 base_fm,
                                     bool caller_proposal_only, const f64 *warm_beta,
                                     u8 *work, u64 wlen, double *f64_ms_accum) {
  const u64 warm_alen = 24ULL + p * 8ULL;
  std::vector<uint64_t> warm_words(static_cast<size_t>(warm_alen / 8ULL), 0ULL);
  uint8_t *waux = reinterpret_cast<uint8_t *>(warm_words.data());
  bwen_wr_f64(waux, 0ULL, eff_tol);
  bwen_wr_u64(waux, 8ULL, max_iters);
  u64 fm1 = caller_proposal_only ? (base_fm | BWEN_FLAG_PROPOSAL_ONLY)
                                 : (base_fm & ~BWEN_FLAG_PROPOSAL_ONLY);
  bwen_wr_u64(waux, 16ULL, fm1);
  std::memcpy(waux + 24ULL, warm_beta, static_cast<size_t>(p * 8ULL));
  double t0 = bf32w_now_ms();
  u64 rc = fn64(prob_buf, plen, waux, warm_alen, work, wlen);
  *f64_ms_accum += bf32w_now_ms() - t0;
  if (rc == 0ULL && caller_proposal_only) {
    bwen_wr_u64(waux, 16ULL, base_fm & ~BWEN_FLAG_PROPOSAL_ONLY);
    if (bwen_rd_u64(work, 56ULL) == p) {
      std::memcpy(waux + 24ULL, work + BWEN_OUT_HDR_BYTES, static_cast<size_t>(p * 8ULL));
    }
    double t1 = bf32w_now_ms();
    rc = fn64(prob_buf, plen, waux, warm_alen, work, wlen);
    *f64_ms_accum += bf32w_now_ms() - t1;
  }
  return rc;
}

static inline u64 bwen_solve_hybrid_f32_warmstart_bytes(
    const u8 *prob_buf, u64 plen, const u8 *aux_buf, u64 alen, u8 *work, u64 wlen,
    const BwenF32WarmConfig *cfg = nullptr, BwenF32WarmStats *stats_out = nullptr) {
  BwenF32WarmConfig c = (cfg != nullptr) ? *cfg : BwenF32WarmConfig{};
  BwenBytesSolveFn fn32 = (c.f32_solve_fn != nullptr) ? c.f32_solve_fn : bwen_f32_solve_bytes;
  BwenBytesSolveFn fn64 =
      (c.f64_solve_fn != nullptr) ? c.f64_solve_fn : bwen_solve_and_check_bytes;
  BwenL3CacheInfo l3 = bwen_detect_l3_cache_info(nullptr);
  uint64_t auto_thr = std::max(2ULL * l3.l3_socket_bytes, BWEN_F32_MIN_AUTO_THR_BYTES);
  uint64_t thr = (c.cache_threshold_bytes > 0ULL) ? c.cache_threshold_bytes : auto_thr;

  BwenF32WarmStats st{};
  st.detected_l3_slice_bytes = l3.l3_slice_bytes;
  st.detected_l3_socket_bytes = l3.l3_socket_bytes;
  st.detected_l3_total_bytes = l3.l3_total_bytes;
  st.threshold_bytes = thr;

  auto finish = [&](u64 rc) -> u64 {
    st.s1_rc = rc;
    if (stats_out != nullptr) { *stats_out = st; }
    return rc;
  };
  auto run_direct_f64 = [&](BwenF32WarmSkipReason reason) -> u64 {
    st.skip_reason = reason;
    double t0 = bf32w_now_ms();
    u64 rc = fn64(prob_buf, plen, aux_buf, alen, work, wlen);
    st.f64_ms += bf32w_now_ms() - t0;
    return finish(rc);
  };

  BwenProb prob{};
  if (work == nullptr || wlen < BWEN_OUT_HDR_BYTES ||
      ((reinterpret_cast<uintptr_t>(work) | wlen) & 7ULL) != 0ULL ||
      (alen > 0ULL &&
       (aux_buf == nullptr || ((reinterpret_cast<uintptr_t>(aux_buf) | alen) & 7ULL) != 0ULL)) ||
      !bwen_parse_prob_bytes(prob_buf, plen, &prob)) {
    return run_direct_f64(BWEN_F32_SKIP_PACK_OR_F32_FAIL);
  }
  const u64 n = prob.n, p = prob.p, ng = prob.n_groups;
  st.x_bytes = n * p * 8ULL;

  f64 eff_tol = (alen >= 8ULL) ? bwen_rd_f64(aux_buf, 0ULL) : 1e-10;
  u64 max_iters = (alen >= 16ULL && bwen_rd_u64(aux_buf, 8ULL) > 0ULL)
                      ? bwen_rd_u64(aux_buf, 8ULL) : 5000ULL;
  const u64 caller_fm =
      (alen >= 24ULL) ? bwen_rd_u64(aux_buf, 16ULL) : static_cast<u64>(BWEN_AA_MAX_M);
  const bool caller_proposal_only = ((caller_fm & BWEN_FLAG_PROPOSAL_ONLY) != 0ULL);
  const bool caller_has_warm = (alen >= 24ULL + p * 8ULL);
  if (!iv_is_finite(eff_tol) || !(eff_tol >= 0.0)) {
    return run_direct_f64(BWEN_F32_SKIP_PACK_OR_F32_FAIL);
  }

  u32 m_req = static_cast<u32>(caller_fm & 0xFFULL);
  if (m_req > BWEN_AA_MAX_M) { m_req = BWEN_AA_MAX_M; }
  if (wlen < bwen_solver_work_bytes(n, p, ng, m_req)) { m_req = 0u; }
  const u64 base_fm =
      (caller_fm & ~(0xFFULL | BWEN_FLAG_PROPOSAL_ONLY)) | static_cast<u64>(m_req);
  const double tol_mult =
      (iv_is_finite(c.f32_tol_mult) && c.f32_tol_mult > 0.0) ? c.f32_tol_mult : 1e4;
  const double tol_floor =
      (iv_is_finite(c.f32_tol_floor) && c.f32_tol_floor > 0.0) ? c.f32_tol_floor : 1e-4;
  const double f32_tol = std::max(tol_floor, eff_tol * tol_mult);

  if (c.mode == BWEN_F32_WARM_OFF) { return run_direct_f64(BWEN_F32_SKIP_MODE_OFF); }

  bool have_probe_beta = false;
  std::vector<f64> probe_beta;
  if (c.mode == BWEN_F32_WARM_AUTO) {
    if (caller_has_warm) { return run_direct_f64(BWEN_F32_SKIP_CALLER_WARM); }
    if (ng > 0ULL) { return run_direct_f64(BWEN_F32_SKIP_HAS_GROUPS); }
    for (u64 j = 0ULL; j < p; ++j) {
      if (!(prob.rho[j] == 0.0)) { return run_direct_f64(BWEN_F32_SKIP_HAS_RHO); }
    }
    if (st.x_bytes <= thr) { return run_direct_f64(BWEN_F32_SKIP_BELOW_THRESHOLD); }

    const bool has_prepacked =
        (c.prepacked_bwf1 != nullptr && c.prepacked_bwf1_len >= BWEN_F32_HDR_BYTES);
    if (!has_prepacked && c.probe_iters > 0ULL &&
        wlen >= bwen_solver_work_bytes(n, p, ng, m_req)) {
      const u64 p_iters = std::min<u64>(c.probe_iters, max_iters);
      uint64_t p_aux_words[3] = {0ULL, 0ULL, 0ULL};
      uint8_t *p_aux = reinterpret_cast<uint8_t *>(p_aux_words);
      bwen_wr_f64(p_aux, 0ULL, eff_tol);
      bwen_wr_u64(p_aux, 8ULL, p_iters);
      bwen_wr_u64(p_aux, 16ULL, base_fm | BWEN_FLAG_PROPOSAL_ONLY);
      double tp0 = bf32w_now_ms();
      u64 rc_probe = fn64(prob_buf, plen, p_aux, 24ULL, work, wlen);
      st.probe_ms = bf32w_now_ms() - tp0;

      if (bwen_rd_u64(work, 56ULL) == p) {
        const f64 probe_gap = bwen_rd_f64(work, 24ULL);
        const u8 *scr = work + BWEN_OUT_HDR_BYTES + (p + n) * 8ULL;
        u64 n_scr = 0ULL;
        for (u64 j = 0ULL; j < p; ++j) { if (scr[j] != BWEN_SCREEN_ACTIVE) { ++n_scr; } }
        st.probe_screened_cols = n_scr;
        const u64 active_x_bytes = n * (p - n_scr) * 8ULL;
        probe_beta.resize(static_cast<size_t>(p));
        std::memcpy(probe_beta.data(), work + BWEN_OUT_HDR_BYTES, static_cast<size_t>(p * 8ULL));
        have_probe_beta = true;

        const bool probe_conv =
            (rc_probe != 0ULL) || (iv_is_finite(probe_gap) && probe_gap <= f32_tol);
        const bool probe_scr_fit = (n_scr * 4ULL > 3ULL * p) || (active_x_bytes <= thr);
        if (probe_conv || probe_scr_fit) {
          st.skip_reason = probe_conv ? BWEN_F32_SKIP_PROBE_CONVERGED
                                      : BWEN_F32_SKIP_PROBE_SCREENED;
          if (rc_probe != 0ULL && caller_proposal_only &&
              iv_is_finite(probe_gap) && probe_gap <= eff_tol) {
            return finish(rc_probe);
          }
          const u64 rem = (max_iters > p_iters) ? (max_iters - p_iters) : 1ULL;
          u64 rc = bf32w_run_warm_f64(fn64, prob_buf, plen, p, eff_tol, rem, base_fm,
                                      caller_proposal_only, probe_beta.data(),
                                      work, wlen, &st.f64_ms);
          return finish(rc);
        }
      }
    }
  }

  std::vector<uint8_t> packed_bwf1;
  const uint8_t *bwf1_ptr = nullptr;
  uint64_t bwf1_len = 0ULL;
  if (c.prepacked_bwf1 != nullptr && c.prepacked_bwf1_len >= BWEN_F32_HDR_BYTES) {
    bwf1_ptr = c.prepacked_bwf1;
    bwf1_len = c.prepacked_bwf1_len;
    if ((reinterpret_cast<uintptr_t>(bwf1_ptr) & 7ULL) == 0ULL &&
        bf32_rd_u64(bwf1_ptr, 0ULL) == BWEN_F32_MAGIC) {
      st.used_col_scale = ((bf32_rd_u64(bwf1_ptr, 48ULL) & BWEN_F32_FLAG_SCALE) != 0ULL);
    }
  } else {
    double tk0 = bf32w_now_ms();
    bool ok_pack = bwen_pack_bwn1_to_bwf1(&prob, &packed_bwf1, &st.used_col_scale);
    st.pack_ms = bf32w_now_ms() - tk0;
    if (!ok_pack) {
      if (have_probe_beta) {
        st.skip_reason = BWEN_F32_SKIP_PACK_OR_F32_FAIL;
        u64 rc = bf32w_run_warm_f64(fn64, prob_buf, plen, p, eff_tol, max_iters, base_fm,
                                    caller_proposal_only, probe_beta.data(),
                                    work, wlen, &st.f64_ms);
        return finish(rc);
      }
      return run_direct_f64(BWEN_F32_SKIP_PACK_OR_F32_FAIL);
    }
    bwf1_ptr = packed_bwf1.data();
    bwf1_len = static_cast<uint64_t>(packed_bwf1.size());
  }

  const u64 f32_wlen = bwen_f32_solver_work_bytes(n, p, ng);
  const u64 f32_cap = (c.f32_max_iters > 0ULL) ? c.f32_max_iters : 300ULL;
  std::vector<f64> warm_beta(static_cast<size_t>(p), 0.0);
  bool f32_ok = false;
  if (f32_wlen >= BWEN_F32_OUT_BYTES) {
    std::vector<uint64_t> f32_work(static_cast<size_t>((f32_wlen + 7ULL) / 8ULL), 0ULL);
    uint8_t *fw_bytes = reinterpret_cast<uint8_t *>(f32_work.data());
    uint64_t faux_words[2] = {0ULL, 0ULL};
    uint8_t *faux = reinterpret_cast<uint8_t *>(faux_words);
    bf32_wr_f64(faux, 0ULL, f32_tol);
    bf32_wr_u64(faux, 8ULL, f32_cap);
    double tf0 = bf32w_now_ms();
    (void)fn32(bwf1_ptr, bwf1_len, faux, 16ULL, fw_bytes, f32_wlen);
    st.f32_ms = bf32w_now_ms() - tf0;
    if (bwen_rd_u64(fw_bytes, 56ULL) == p) {
      std::memcpy(warm_beta.data(), fw_bytes + BWEN_F32_OUT_BYTES, static_cast<size_t>(p * 8ULL));
      f32_ok = true;
    }
  }
  packed_bwf1.clear();
  packed_bwf1.shrink_to_fit();

  if (!f32_ok) {
    if (have_probe_beta) {
      st.skip_reason = BWEN_F32_SKIP_PACK_OR_F32_FAIL;
      u64 rc = bf32w_run_warm_f64(fn64, prob_buf, plen, p, eff_tol, max_iters, base_fm,
                                  caller_proposal_only, probe_beta.data(),
                                  work, wlen, &st.f64_ms);
      return finish(rc);
    }
    return run_direct_f64(BWEN_F32_SKIP_PACK_OR_F32_FAIL);
  }

  st.used_f32 = true;
  st.skip_reason = BWEN_F32_SKIP_NONE;
  u64 rc = bf32w_run_warm_f64(fn64, prob_buf, plen, p, eff_tol, max_iters, base_fm,
                              caller_proposal_only, warm_beta.data(), work, wlen, &st.f64_ms);
  return finish(rc);
}

#endif /* LEANQBE_NUMOPT_BWEN_F32_WARMSTART_H */
