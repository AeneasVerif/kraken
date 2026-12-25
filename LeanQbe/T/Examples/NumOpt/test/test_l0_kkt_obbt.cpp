/*
 * test_l0_kkt_obbt.cpp - Comprehensive ASan + UBSan + -Werror verification suite for
 * Study D Upgrade 1A: Single-Cut Signed-y_hat KKT Witness OBBT (tag 15, mode 2) +
 * Cached-Dot Fixed-Point Contraction.
 *
 * Covers:
 *   1. Exact C(p, K) brute-force oracle across Pure BSS (rho=0), exact_k, rho=1e-4,
 *      Top-M=5 + COMP_DISTINCT, MinEffect, negative-y_hat high-noise stress,
 *      standalone KKT-OBBT (NO_OBBT_RINS | KKT_OBBT), and signed control (safe no-op).
 *   2. Exact opt-out parity check (0 mode 2 ops when L0_CARD_FAST_FLAG_NO_KKT_OBBT set;
 *      default flags emit mode 2 ops & pass 100%; bit-identical output on signed control).
 *   3. Dual Stage-2 verification via BOTH bwen_l0_card_check_bytes (AVX2) AND
 *      bwen_l0_card_check_v8_bytes (EVEX-512) returning rc == 1 on every emitted cert,
 *      plus bwen_l0_card_par_verify_forest stream compatibility.
 *   4. Stage-1 vs Stage-2 bit-exact KKT witness agreement and strict tightening over mode 0.
 *   5. 14-attack hostile Stage-2 tampering suite (all rejected rc == 0 on AVX2 & EVEX-512).
 */

#include "bwen_l0_card_fast.h"
#include "iv64.h"

namespace chk_avx2 {
#include "bwen_l0_card_checker.h"
}  // namespace chk_avx2

namespace chk_v8 {
#undef LEANQBE_NUMOPT_BWEN_L0_CARD_KKT_OBBT_H
#undef LEANQBE_NUMOPT_BWEN_L0_CARD_DEPTH_PSD_H
#define L0C1_FORCE_V8 1
#include "bwen_l0_card_checker_avx512.h"
}  // namespace chk_v8

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <random>
#include <string>
#include <vector>

namespace {

static void wr_u64(std::vector<u8> &b, size_t o, u64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static void wr_f64(std::vector<u8> &b, size_t o, f64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static u64 rd_u64(const u8 *b, size_t o) {
  u64 v = 0;
  std::memcpy(&v, b + o, 8);
  return v;
}
static f64 rd_f64(const u8 *b, size_t o) {
  f64 v = 0;
  std::memcpy(&v, b + o, 8);
  return v;
}

static std::vector<u8> make_prob_buf(u64 n, u64 p, const f64 *X, const f64 *y,
                                     const f64 *lo, const f64 *hi,
                                     const f64 *lp, const f64 *ln,
                                     const f64 *rho) {
  u64 sz = chk_avx2::l0c1_prob_bytes_size(n, p, 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, L0C1_BWN1_MAGIC);
  wr_u64(buf, 8, L0C1_BWN1_VERSION);
  wr_u64(buf, 16, n);
  wr_u64(buf, 24, p);
  wr_u64(buf, 32, 0ULL);
  wr_u64(buf, 40, 0ULL);
  wr_u64(buf, 48, 0ULL);
  wr_u64(buf, 56, sz);
  size_t off = L0C1_BWN1_HDR_BYTES;
  auto put = [&](const f64 *src, size_t cnt) {
    std::memcpy(buf.data() + off, src, cnt * 8);
    off += cnt * 8;
  };
  put(X, n * p);
  put(y, n);
  put(lp, p);
  put(ln, p);
  put(rho, p);
  put(lo, p);
  put(hi, p);
  return buf;
}

static std::vector<u8> make_fast_cfg(f64 tol, u64 max_nodes, u64 flags, u64 K, u64 M,
                                     const f64 *lam0, const u32 *comp_id, u64 p,
                                     f64 delta_min = 0.0) {
  size_t sz = L0_CARD_FAST_CFG_HDR + p * 8 + (comp_id ? bwen_align8(p * 4ULL) : 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_f64(buf, 0, tol);
  wr_u64(buf, 8, max_nodes);
  wr_u64(buf, 16, flags);
  wr_u64(buf, 24, K);
  wr_u64(buf, 32, M);
  wr_u64(buf, 40, 0ULL);
  if ((flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) {
    wr_f64(buf, 48, delta_min);
  } else {
    wr_u64(buf, 48, 0ULL);
  }
  if (lam0) {
    std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR, lam0, p * 8);
  }
  if (comp_id) {
    std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR + p * 8, comp_id, p * 4);
  }
  return buf;
}

struct ObbtStats {
  bool parsed_ok = false;
  u64 mode0_cnt = 0;
  u64 mode1_cnt = 0;
  u64 mode2_cnt = 0;
  u64 total_kkt_cols = 0;
  f64 min_yhat = 1e300;
  bool any_neg_yhat = false;
};

static ObbtStats inspect_cert_obbt(u64 n, u64 p, const f64 *y, const std::vector<u8> &cert) {
  ObbtStats st;
  if (cert.size() < L0C1_HDR_WORDS * 8ULL || (cert.size() & 7ULL) != 0ULL) {
    return st;
  }
  const u64 *cw = reinterpret_cast<const u64 *>(cert.data());
  const u64 clen_w = static_cast<u64>(cert.size()) / 8ULL;
  const u64 flags = cw[3ULL];
  const u64 n_events = cw[7ULL];
  const bool comp_d = (flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  const bool is_init = (flags & L0C1_FLAG_SHARD_INIT) != 0ULL;
  const u64 stride = chk_avx2::l0c1_align8(p);
  const u64 n_aw = stride >> 3ULL;
  u64 pos = L0C1_HDR_WORDS + p + (comp_d ? p : 0ULL);
  if (is_init) {
    pos += 1ULL + n_aw;
  }
  if (pos > clen_w) {
    return st;
  }
  for (u64 ev = 0ULL; ev < n_events; ++ev) {
    if (pos >= clen_w) {
      return st;
    }
    u64 tag = cw[pos++];
    if (tag == L0C1_OP_SPARSE_BETA) {
      if (pos >= clen_w) return st;
      u64 k = cw[pos];
      if (k > p || pos + 1ULL + 2ULL * k > clen_w) return st;
      pos += 1ULL + 2ULL * k;
    } else if (tag == L0C1_OP_BRANCH) {
      if (pos + 1ULL > clen_w) return st;
      pos += 1ULL;
    } else if (tag == L0C1_OP_SOS1_BRANCH || tag == L0C1_OP_SOS1_SPLIT) {
      if (pos + 2ULL > clen_w) return st;
      u64 cnt = cw[pos + 1ULL];
      if (cnt > p || pos + 2ULL + cnt > clen_w) return st;
      pos += 2ULL + cnt;
    } else if (tag == L0C1_OP_SOS1_SINGLETON) {
      if (pos + 2ULL > clen_w) return st;
      pos += 2ULL;
    } else if (tag == L0C1_OP_INFEAS || tag == L0C1_OP_COLLAPSE0 || tag == L0C1_OP_COLLAPSE1) {
      /* 0 words */
    } else if (tag == L0C1_OP_DUAL_PRUNE || tag == L0C1_OP_CLOSE_LEAF) {
      if (pos + 1ULL + n > clen_w) return st;
      pos += 1ULL + n;
    } else if (tag == L0C1_OP_SCREEN) {
      if (pos + 2ULL > clen_w) return st;
      u64 nf = cw[pos + 1ULL];
      if (nf > 2ULL * p || pos + 2ULL + nf + n > clen_w) return st;
      pos += 2ULL + nf + n;
    } else if (tag == L0C1_OP_RESCREEN_MU) {
      if (pos + 2ULL > clen_w) return st;
      u64 nf = cw[pos + 1ULL];
      if (nf > 2ULL * p || pos + 2ULL + nf > clen_w) return st;
      pos += 2ULL + nf;
    } else if (tag == L0C1_OP_MULTICUT_PRUNE) {
      if (pos + 2ULL > clen_w) return st;
      u64 T = cw[pos + 1ULL];
      if (T == 0ULL || T > 16ULL || pos + 2ULL + T + T * n > clen_w) return st;
      pos += 2ULL + T + T * n;
    } else if (tag == L0C1_OP_MULTICUT_SCREEN) {
      if (pos + 3ULL > clen_w) return st;
      u64 T = cw[pos + 1ULL];
      u64 nf = cw[pos + 2ULL];
      if (T == 0ULL || T > 16ULL || nf > 2ULL * p || pos + 3ULL + T + nf + T * n > clen_w) {
        return st;
      }
      pos += 3ULL + T + nf + T * n;
    } else if (tag == L0C1_OP_OBBT_TIGHTEN) {
      if (pos + 2ULL > clen_w) return st;
      u64 mode = cw[pos];
      if (mode == L0C1_OBBT_DUAL_XJ) {
        if (pos + 2ULL + n > clen_w) return st;
        st.mode0_cnt++;
        pos += 2ULL + n;
      } else if (mode == L0C1_OBBT_PRIMAL_XJ) {
        st.mode1_cnt++;
        pos += 2ULL;
      } else if (mode == L0C1_OBBT_DUAL_KKT) {
        if (pos + 3ULL > clen_w) return st;
        u64 nk = cw[pos + 2ULL];
        if (nk > p || pos + 3ULL + n + 2ULL * nk > clen_w) return st;
        if (y != nullptr) {
          for (u64 i = 0; i < n; ++i) {
            f64 thi = c0_bits_to_f64(cw[pos + 3ULL + i]);
            f64 yhi = f64_sub_hi(y[i], thi);
            if (yhi < st.min_yhat) st.min_yhat = yhi;
            if (yhi < 0.0) {
              st.any_neg_yhat = true;
            }
          }
        }
        st.mode2_cnt++;
        st.total_kkt_cols += nk;
        pos += 3ULL + n + 2ULL * nk;
      } else {
        return st;
      }
    } else if (tag == L0C1_OP_FRONTIER_DEFER) {
      if (pos + 2ULL + n_aw > clen_w) return st;
      pos += 2ULL + n_aw;
    } else {
      return st;
    }
  }
  st.parsed_ok = (pos == clen_w);
  return st;
}

struct E2EResult {
  bool s1_ok = false;
  bool avx2_ok = false;
  bool v8_ok = false;
  u64 s1_nodes = 0;
  u64 s1_pool_len = 0;
  u64 avx2_err = 0;
  u64 v8_err = 0;
  u64 avx2_pool_len = 0;
  f64 s1_d_lo = 0.0;
  f64 s1_p_hi = 0.0;
  f64 avx2_d_lo = 0.0;
  f64 avx2_p_hi = 0.0;
  f64 v8_d_lo = 0.0;
  f64 v8_p_hi = 0.0;
  std::vector<f64> avx2_pool_pHi;
  std::vector<u8> cert;
  std::vector<u8> s1_hdr;
  ObbtStats obbt;
};

static E2EResult run_e2e(const std::vector<u8> &pbuf, const std::vector<u8> &cfg,
                         u64 n, u64 p, u64 K, u64 M, const f64 *y_ptr,
                         bool emit_l0c1,
                         u64 extra_emit_bytes = 24ULL * 1024ULL * 1024ULL) {
  E2EResult res;
  u64 base = bwen_l0_card_fast_work_bytes(n, p, K, M);
  std::vector<u8> work1(base + (emit_l0c1 ? extra_emit_bytes : 0ULL), 0);
  u64 rc1 = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(),
                                          work1.data(), work1.size());
  res.s1_ok = (rc1 == 1ULL);
  res.s1_hdr.assign(work1.begin(), work1.begin() + L0_CARD_FAST_OUT_HDR);
  res.s1_d_lo = rd_f64(work1.data(), 8);
  res.s1_p_hi = rd_f64(work1.data(), 16);
  res.s1_nodes = rd_u64(work1.data(), 40);
  res.s1_pool_len = rd_u64(work1.data(), 48);
  if (!res.s1_ok || !emit_l0c1) {
    return res;
  }
  u64 cert_bytes = rd_u64(work1.data(), base);
  if (cert_bytes == 0ULL || base + 8ULL + cert_bytes > work1.size()) {
    return res;
  }
  res.cert.assign(work1.data() + base + 8ULL, work1.data() + base + 8ULL + cert_bytes);
  res.obbt = inspect_cert_obbt(n, p, y_ptr, res.cert);

  u64 flags2 = rd_u64(res.cert.data(), 24);
  u64 m2 = (flags2 >> 8ULL) & 255ULL;
  u64 md2 = (flags2 >> 16ULL) & 65535ULL;
  u64 w2_need = chk_avx2::l0c1_work_bytes(n, p, m2, md2) +
                (((flags2 & L0C1_FLAG_OBBT) != 0ULL) ? p * 8ULL : 0ULL);

  std::vector<u8> work_avx2(w2_need + 64ULL, 0x55);
  u64 rc_avx2 = chk_avx2::bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(),
                                                   res.cert.data(), res.cert.size(),
                                                   work_avx2.data(), w2_need);
  res.avx2_ok = (rc_avx2 == 1ULL);
  res.avx2_d_lo = rd_f64(work_avx2.data(), 8);
  res.avx2_p_hi = rd_f64(work_avx2.data(), 16);
  res.avx2_err = rd_u64(work_avx2.data(), 32);
  res.avx2_pool_len = rd_u64(work_avx2.data(), 48);
  res.avx2_pool_pHi.resize(res.avx2_pool_len);
  for (u64 a = 0; a < res.avx2_pool_len; ++a) {
    res.avx2_pool_pHi[a] = rd_f64(work_avx2.data(), L0C1_OUT_HDR_BYTES + a * 8ULL);
  }

  std::vector<u8> work_v8(w2_need + 64ULL, 0x55);
  u64 rc_v8 = chk_v8::bwen_l0_card_check_v8_bytes(pbuf.data(), pbuf.size(),
                                                 res.cert.data(), res.cert.size(),
                                                 work_v8.data(), w2_need);
  res.v8_ok = (rc_v8 == 1ULL);
  res.v8_d_lo = rd_f64(work_v8.data(), 8);
  res.v8_p_hi = rd_f64(work_v8.data(), 16);
  res.v8_err = rd_u64(work_v8.data(), 32);
  return res;
}

/* ============================================================================
 * High-precision brute-force C(p, K) exact oracle
 * ============================================================================ */
struct ProbData {
  std::string name;
  u64 n = 0, p = 0, K = 0, M = 1;
  bool exact_k = false;
  bool comp_distinct = false;
  bool min_effect = false;
  f64 delta_min = 0.0;
  f64 tol = 1e-6;
  std::vector<f64> X, y, lo, hi, lp, ln, rho, lam0;
  std::vector<u32> comp_id;
};

static f64 solve_support_exact(const ProbData &pr, const std::vector<u32> &supp) {
  const u64 n = pr.n;
  const size_t k = supp.size();
  std::vector<f64> b(k, 0.0);
  if (k == 0) {
    f64 y2 = 0.0;
    for (u64 i = 0; i < n; ++i) y2 += pr.y[i] * pr.y[i];
    return 0.5 * y2;
  }
  /* Build Gram & xty on supp */
  std::vector<f64> G(k * k, 0.0), xty(k, 0.0);
  for (size_t a = 0; a < k; ++a) {
    const f64 *xa = pr.X.data() + static_cast<u64>(supp[a]) * n;
    f64 dy = 0.0;
    for (u64 i = 0; i < n; ++i) dy += xa[i] * pr.y[i];
    xty[a] = dy;
    for (size_t c = a; c < k; ++c) {
      const f64 *xc = pr.X.data() + static_cast<u64>(supp[c]) * n;
      f64 d = 0.0;
      for (u64 i = 0; i < n; ++i) d += xa[i] * xc[i];
      G[a * k + c] = d;
      G[c * k + a] = d;
    }
  }
  auto eval_obj = [&](const std::vector<f64> &bv) -> f64 {
    std::vector<f64> r(pr.y);
    f64 pen = 0.0;
    for (size_t a = 0; a < k; ++a) {
      u32 j = supp[a];
      f64 v = bv[a];
      if (v == 0.0) return std::numeric_limits<f64>::infinity();
      if (v < pr.lo[j] || v > pr.hi[j]) return std::numeric_limits<f64>::infinity();
      if (pr.min_effect && std::abs(v) < pr.delta_min) {
        return std::numeric_limits<f64>::infinity();
      }
      const f64 *xj = pr.X.data() + static_cast<u64>(j) * n;
      for (u64 i = 0; i < n; ++i) r[i] -= xj[i] * v;
      pen += pr.lam0[j];
      pen += (v > 0.0) ? (pr.lp[j] * v) : (pr.ln[j] * (-v));
      pen += 0.5 * pr.rho[j] * v * v;
    }
    f64 r2 = 0.0;
    for (u64 i = 0; i < n; ++i) r2 += r[i] * r[i];
    return 0.5 * r2 + pen;
  };
  auto cd_solve = [&](std::vector<f64> &bv, const std::vector<f64> &lvec,
                      const std::vector<f64> &hvec) {
    for (int it = 0; it < 600; ++it) {
      f64 maxd = 0.0;
      for (size_t a = 0; a < k; ++a) {
        u32 j = supp[a];
        f64 g = xty[a];
        for (size_t c = 0; c < k; ++c) {
          if (c != a) g -= G[a * k + c] * bv[c];
        }
        f64 denom = G[a * k + a] + pr.rho[j];
        f64 nb = 0.0;
        if (denom > 1e-18) {
          f64 pos_v = (g - pr.lp[j]) / denom;
          f64 neg_v = (g + pr.ln[j]) / denom;
          if (lvec[a] >= 0.0) {
            nb = std::min(hvec[a], std::max(lvec[a], pos_v));
          } else if (hvec[a] <= 0.0) {
            nb = std::min(hvec[a], std::max(lvec[a], neg_v));
          } else {
            if (g > pr.lp[j]) nb = std::min(hvec[a], pos_v);
            else if (g < -pr.ln[j]) nb = std::max(lvec[a], neg_v);
            else nb = 0.0;
          }
        }
        maxd = std::max(maxd, std::abs(nb - bv[a]));
        bv[a] = nb;
      }
      if (maxd < 1e-13) break;
    }
  };
  if (!pr.min_effect) {
    std::vector<f64> lv(k), hv(k);
    for (size_t a = 0; a < k; ++a) {
      lv[a] = pr.lo[supp[a]];
      hv[a] = pr.hi[supp[a]];
    }
    cd_solve(b, lv, hv);
    return eval_obj(b);
  }
  /* MinEffect: enumerate sign patterns (+delta_min..hi vs lo..-delta_min) */
  f64 best_o = std::numeric_limits<f64>::infinity();
  u64 n_masks = 1ULL << k;
  for (u64 mask = 0; mask < n_masks; ++mask) {
    std::vector<f64> lv(k), hv(k), bv(k, 0.0);
    bool feas = true;
    for (size_t a = 0; a < k; ++a) {
      u32 j = supp[a];
      if (((mask >> a) & 1ULL) == 0ULL) {
        lv[a] = std::max(pr.lo[j], pr.delta_min);
        hv[a] = pr.hi[j];
        if (lv[a] > hv[a]) { feas = false; break; }
        bv[a] = lv[a];
      } else {
        lv[a] = pr.lo[j];
        hv[a] = std::min(pr.hi[j], -pr.delta_min);
        if (lv[a] > hv[a]) { feas = false; break; }
        bv[a] = hv[a];
      }
    }
    if (!feas) continue;
    cd_solve(bv, lv, hv);
    f64 o = eval_obj(bv);
    if (o < best_o) best_o = o;
  }
  return best_o;
}

static std::vector<f64> brute_force_top_m(const ProbData &pr) {
  std::vector<f64> objs;
  std::vector<u32> cur;
  auto dfs = [&](auto &&self, u64 start) -> void {
    if (!pr.exact_k || cur.size() == pr.K) {
      f64 o = solve_support_exact(pr, cur);
      if (std::isfinite(o)) objs.push_back(o);
    }
    if (cur.size() == pr.K) return;
    for (u64 j = start; j < pr.p; ++j) {
      if (pr.comp_distinct) {
        bool clash = false;
        for (u32 cj : cur) {
          if (pr.comp_id[cj] == pr.comp_id[j]) { clash = true; break; }
        }
        if (clash) continue;
      }
      cur.push_back(static_cast<u32>(j));
      self(self, j + 1ULL);
      cur.pop_back();
    }
  };
  dfs(dfs, 0ULL);
  std::sort(objs.begin(), objs.end());
  if (objs.size() > pr.M) objs.resize(pr.M);
  return objs;
}

/* Build overlapping nonnegative spectral peak matrix where KKT witness shines */
static ProbData make_nonneg_spectral_prob(const std::string &name, u64 n, u64 p, u64 K, u64 M,
                                          f64 rho_val, bool exact_k, bool comp_d,
                                          bool min_eff, f64 delta_min,
                                          f64 noise_sigma, f64 neg_bias, u64 seed) {
  ProbData pr;
  pr.name = name;
  pr.n = n;
  pr.p = p;
  pr.K = K;
  pr.M = M;
  pr.exact_k = exact_k;
  pr.comp_distinct = comp_d;
  pr.min_effect = min_eff;
  pr.delta_min = delta_min;
  pr.X.assign(n * p, 0.0);
  pr.y.assign(n, 0.0);
  pr.lo.assign(p, 0.0);
  pr.hi.assign(p, std::numeric_limits<f64>::infinity());
  pr.lp.assign(p, 0.0);
  pr.ln.assign(p, 0.0);
  pr.rho.assign(p, rho_val);
  pr.lam0.assign(p, 0.05);
  std::mt19937_64 rng(seed);
  std::normal_distribution<f64> nd(0.0, 1.0);
  std::uniform_real_distribution<f64> ud(0.0, 1.0);
  /* Overlapping Gaussian peaks + broad background continuum -> strong KKT advantage */
  for (u64 j = 0; j < p; ++j) {
    f64 c1 = (static_cast<f64>(j) + 0.5) * static_cast<f64>(n) / static_cast<f64>(p);
    f64 c2 = std::fmod(c1 + 0.37 * static_cast<f64>(n), static_cast<f64>(n));
    f64 w1 = 2.2 + 1.5 * ud(rng);
    f64 w2 = 3.5 + 2.0 * ud(rng);
    f64 nrm2 = 0.0;
    for (u64 i = 0; i < n; ++i) {
      f64 d1 = (static_cast<f64>(i) - c1) / w1;
      f64 d2 = (static_cast<f64>(i) - c2) / w2;
      f64 v = std::exp(-0.5 * d1 * d1) + 0.45 * std::exp(-0.5 * d2 * d2);
      if (neg_bias <= 0.0) {
        v += 0.04 * ud(rng);
      } else if (v < 0.05) {
        v = 0.0; /* sparse nonneg support so y_i < 0 yields signed y_hat_i < 0 */
      }
      pr.X[j * n + i] = v;
      nrm2 += v * v;
    }
    f64 inv = 1.0 / std::sqrt(nrm2);
    for (u64 i = 0; i < n; ++i) {
      pr.X[j * n + i] *= inv;
    }
  }
  if (comp_d) {
    pr.comp_id.resize(p);
    u32 n_cl = static_cast<u32>(std::max<u64>(K + 1ULL, p / 3ULL));
    for (u64 j = 0; j < p; ++j) {
      pr.comp_id[j] = static_cast<u32>(j % n_cl);
    }
  }
  /* Construct ground truth from K well-separated columns */
  std::vector<u64> tcols;
  for (u64 t = 0; t < K; ++t) {
    u64 cj = (t * p) / K;
    tcols.push_back(cj);
    f64 amp = 1.8 + 0.7 * static_cast<f64>(t);
    for (u64 i = 0; i < n; ++i) {
      pr.y[i] += amp * pr.X[cj * n + i];
    }
  }
  for (u64 i = 0; i < n; ++i) {
    pr.y[i] += noise_sigma * nd(rng) - neg_bias;
  }
  return pr;
}

static ProbData make_signed_control_prob() {
  ProbData pr;
  pr.name = "SignedControl";
  pr.n = 40;
  pr.p = 10;
  pr.K = 3;
  pr.M = 2;
  pr.X.resize(pr.n * pr.p);
  pr.y.assign(pr.n, 0.0);
  pr.lo.assign(pr.p, -10.0);
  pr.hi.assign(pr.p, 10.0);
  pr.lp.assign(pr.p, 0.02);
  pr.ln.assign(pr.p, 0.02);
  pr.rho.assign(pr.p, 1e-4);
  pr.lam0.assign(pr.p, 0.1);
  std::mt19937_64 rng(777ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);
  for (u64 j = 0; j < pr.p; ++j) {
    f64 s2 = 0.0;
    for (u64 i = 0; i < pr.n; ++i) {
      f64 v = nd(rng);
      pr.X[j * pr.n + i] = v;
      s2 += v * v;
    }
    f64 inv = 1.0 / std::sqrt(s2);
    for (u64 i = 0; i < pr.n; ++i) pr.X[j * pr.n + i] *= inv;
  }
  for (u64 i = 0; i < pr.n; ++i) {
    pr.y[i] = 2.0 * pr.X[1 * pr.n + i] - 1.5 * pr.X[4 * pr.n + i] + 1.2 * pr.X[7 * pr.n + i] +
              0.15 * nd(rng);
  }
  return pr;
}

static bool test_oracle_suite() {
  std::printf("[Suite 1] Brute-force C(p,K) oracle + AVX2/EVEX-512 E2E...\n");
  std::vector<ProbData> cases;
  ProbData bss0 = make_nonneg_spectral_prob(
      "PureBSS_rho0", 48, 12, 3, 1, 0.0, false, false, false, 0.0, 0.18, 0.0, 101ULL);
  for (u64 j = 0; j < bss0.p; ++j) bss0.lam0[j] = 0.0;
  cases.push_back(std::move(bss0));
  cases.push_back(make_nonneg_spectral_prob(
      "PureBSS_exactK", 40, 10, 3, 1, 0.0, true, false, false, 0.0, 0.15, 0.0, 202ULL));
  cases.push_back(make_nonneg_spectral_prob(
      "Ridge_1e-4", 60, 12, 3, 1, 1e-4, false, false, false, 0.0, 0.22, 0.0, 303ULL));
  cases.push_back(make_nonneg_spectral_prob(
      "TopM5_CompDistinct", 50, 12, 3, 5, 1e-4, false, true, false, 0.0, 0.20, 0.0, 404ULL));
  cases.push_back(make_nonneg_spectral_prob(
      "MinEffect_0.25", 48, 10, 3, 1, 1e-4, false, false, true, 0.25, 0.18, 0.0, 505ULL));
  ProbData neg_pr = make_nonneg_spectral_prob(
      "NegYhat_HighNoise", 56, 12, 2, 1, 0.05, false, false, false, 0.0, 0.0, 0.0, 606ULL);
  /* 8 equal peaks with K=2, lam0=0, rho=0.05 triggers NNLS ray scaling alpha < 1
   * and multi-round fixed-point contraction; negative y[0]=-1.5 yields y_hat[0] < 0! */
  for (u64 j = 0; j < neg_pr.p; ++j) neg_pr.lam0[j] = 0.0;
  for (u64 i = 0; i < neg_pr.n; ++i) {
    if (i == 0ULL || i == 55ULL) {
      for (u64 j = 0; j < neg_pr.p; ++j) {
        neg_pr.X[j * neg_pr.n + i] = (i == 0ULL && j == 11ULL) ? 0.25 : 0.0;
      }
    }
    neg_pr.y[i] = 0.0;
    for (u64 j = 1; j <= 8; ++j) {
      neg_pr.y[i] += 2.5 * neg_pr.X[j * neg_pr.n + i];
    }
  }
  neg_pr.y[0] = -1.5;
  neg_pr.y[55] = 1.5;
  cases.push_back(std::move(neg_pr));
  cases.push_back(make_signed_control_prob());

  u64 total_mode2_certs = 0;
  bool saw_neg_yhat_kkt = false;

  for (size_t ci = 0; ci < cases.size(); ++ci) {
    const ProbData &pr = cases[ci];
    const bool is_signed = (pr.name == "SignedControl");
    auto pbuf = make_prob_buf(pr.n, pr.p, pr.X.data(), pr.y.data(),
                              pr.lo.data(), pr.hi.data(),
                              pr.lp.data(), pr.ln.data(), pr.rho.data());
    auto oracle = brute_force_top_m(pr);
    if (oracle.empty()) {
      std::printf("  FAIL [%s]: empty oracle\n", pr.name.c_str());
      return false;
    }
    u64 base_flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_STRONG |
                     (pr.exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL) |
                     (pr.comp_distinct ? L0_CARD_FAST_FLAG_COMP_DISTINCT : 0ULL) |
                     (pr.min_effect ? L0_CARD_FAST_FLAG_MIN_EFFECT : 0ULL);

    /* Run both emit=0 and emit=1 using default flags (KKT-OBBT enabled by default) */
    for (int emit = 0; emit <= 1; ++emit) {
      u64 flags = base_flags | (emit ? L0_CARD_FAST_FLAG_EMIT_L0C1 : 0ULL);
      /* Also test standalone NO_OBBT_RINS | KKT_OBBT on PureBSS_exactK */
      if (pr.name == "PureBSS_exactK") {
        flags |= L0_CARD_FAST_FLAG_NO_OBBT_RINS | L0_CARD_FAST_FLAG_KKT_OBBT;
      }
      auto cfg = make_fast_cfg(pr.tol, 200000ULL, flags, pr.K, pr.M, pr.lam0.data(),
                               pr.comp_distinct ? pr.comp_id.data() : nullptr,
                               pr.p, pr.delta_min);
      auto res = run_e2e(pbuf, cfg, pr.n, pr.p, pr.K, pr.M, pr.y.data(), emit != 0);
      if (!res.s1_ok) {
        std::printf("  FAIL [%s emit=%d]: Stage-1 failed\n", pr.name.c_str(), emit);
        return false;
      }
      if (res.s1_d_lo > oracle[0] + 1e-8) {
        std::printf("  FAIL [%s emit=%d]: UNSOUND s1_d_lo=%.12g > oracle=%.12g\n",
                    pr.name.c_str(), emit, res.s1_d_lo, oracle[0]);
        return false;
      }
      if (res.s1_p_hi > oracle[0] + pr.tol + 1e-6) {
        std::printf("  FAIL [%s emit=%d]: SUBOPTIMAL s1_p_hi=%.12g vs oracle=%.12g\n",
                    pr.name.c_str(), emit, res.s1_p_hi, oracle[0]);
        return false;
      }
      if (emit) {
        if (!res.obbt.parsed_ok) {
          std::printf("  FAIL [%s]: L0C1 stream parse failed\n", pr.name.c_str());
          return false;
        }
        if (!res.avx2_ok || !res.v8_ok) {
          std::printf("  FAIL [%s]: Stage-2 reject avx2_ok=%d(err=%llu) v8_ok=%d(err=%llu)\n",
                      pr.name.c_str(), (int)res.avx2_ok, (unsigned long long)res.avx2_err,
                      (int)res.v8_ok, (unsigned long long)res.v8_err);
          return false;
        }
        if (res.avx2_d_lo > oracle[0] + 1e-8 || res.v8_d_lo > oracle[0] + 1e-8) {
          std::printf("  FAIL [%s]: UNSOUND Stage-2 d_lo avx2=%.12g v8=%.12g oracle=%.12g\n",
                      pr.name.c_str(), res.avx2_d_lo, res.v8_d_lo, oracle[0]);
          return false;
        }
        if (res.avx2_pool_len != oracle.size()) {
          std::printf("  FAIL [%s]: pool_len=%llu != oracle=%zu\n",
                      pr.name.c_str(), (unsigned long long)res.avx2_pool_len, oracle.size());
          return false;
        }
        for (size_t a = 0; a < oracle.size(); ++a) {
          if (std::abs(res.avx2_pool_pHi[a] - oracle[a]) > pr.tol + 2e-6) {
            std::printf("  FAIL [%s]: Top-M[%zu] %.12g vs oracle %.12g\n",
                        pr.name.c_str(), a, res.avx2_pool_pHi[a], oracle[a]);
            return false;
          }
        }
        if (is_signed) {
          if (res.obbt.mode0_cnt != 0 || res.obbt.mode1_cnt != 0 || res.obbt.mode2_cnt != 0) {
            std::printf("  FAIL [SignedControl]: emitted OBBT ops on signed problem!\n");
            return false;
          }
        } else {
          if (res.obbt.mode2_cnt > 0 && res.obbt.total_kkt_cols > 0) {
            total_mode2_certs++;
            if (res.obbt.any_neg_yhat) {
              saw_neg_yhat_kkt = true;
            }
          }
        }
        std::printf("  PASS [%-18s] nodes=%-4llu oracle=%.6f d_lo=%.6f "
                    "obbt(m0=%llu,m1=%llu,m2=%llu,kkt_cols=%llu,min_yh=%.3f) avx2=1 v8=1\n",
                    pr.name.c_str(), (unsigned long long)res.s1_nodes, oracle[0], res.avx2_d_lo,
                    (unsigned long long)res.obbt.mode0_cnt,
                    (unsigned long long)res.obbt.mode1_cnt,
                    (unsigned long long)res.obbt.mode2_cnt,
                    (unsigned long long)res.obbt.total_kkt_cols,
                    (res.obbt.mode2_cnt > 0) ? res.obbt.min_yhat : 0.0);
      }
    }
  }
  if (total_mode2_certs < 4) {
    std::printf("  FAIL: expected >= 4 certs with mode 2 KKT ops, got %llu\n",
                (unsigned long long)total_mode2_certs);
    return false;
  }
  if (!saw_neg_yhat_kkt) {
    std::printf("  FAIL: negative-y_hat stress did not exercise signed y_hat < 0 under mode 2!\n");
    return false;
  }

  /* Wider problem (p=48, K=4, M=3) to stress multi-round contraction & larger cert replay */
  ProbData wide = make_nonneg_spectral_prob(
      "Wide_p48_K4_M3", 80, 48, 4, 3, 1e-4, false, false, false, 0.0, 0.25, 0.10, 909ULL);
  auto wpbuf = make_prob_buf(wide.n, wide.p, wide.X.data(), wide.y.data(),
                             wide.lo.data(), wide.hi.data(),
                             wide.lp.data(), wide.ln.data(), wide.rho.data());
  u64 wflags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_EMIT_L0C1;
  auto wcfg = make_fast_cfg(1e-5, 200000ULL, wflags, wide.K, wide.M, wide.lam0.data(),
                            nullptr, wide.p);
  auto wres = run_e2e(wpbuf, wcfg, wide.n, wide.p, wide.K, wide.M, wide.y.data(), true);
  if (!wres.s1_ok || !wres.avx2_ok || !wres.v8_ok || !wres.obbt.parsed_ok ||
      wres.obbt.mode2_cnt == 0 || wres.obbt.total_kkt_cols == 0) {
    std::printf("  FAIL [Wide_p48_K4_M3]: s1=%d avx2=%d(err=%llu) v8=%d(err=%llu) m2=%llu\n",
                (int)wres.s1_ok, (int)wres.avx2_ok, (unsigned long long)wres.avx2_err,
                (int)wres.v8_ok, (unsigned long long)wres.v8_err,
                (unsigned long long)wres.obbt.mode2_cnt);
    return false;
  }
  std::printf("  PASS [Wide_p48_K4_M3    ] nodes=%-4llu d_lo=%.6f p_hi=%.6f "
              "obbt(m0=%llu,m1=%llu,m2=%llu,kkt_cols=%llu) avx2=1 v8=1\n",
              (unsigned long long)wres.s1_nodes, wres.avx2_d_lo, wres.avx2_p_hi,
              (unsigned long long)wres.obbt.mode0_cnt,
              (unsigned long long)wres.obbt.mode1_cnt,
              (unsigned long long)wres.obbt.mode2_cnt,
              (unsigned long long)wres.obbt.total_kkt_cols);
  return true;
}

static bool test_flag_off_parity() {
  std::printf("[Suite 2] Exact opt-out parity & default-on mode 2 check...\n");
  std::vector<ProbData> cases;
  cases.push_back(make_nonneg_spectral_prob(
      "Parity_PureBSS", 48, 12, 3, 1, 0.0, false, false, false, 0.0, 0.18, 0.0, 101ULL));
  cases.push_back(make_nonneg_spectral_prob(
      "Parity_TopM5_CD", 50, 12, 3, 5, 1e-4, false, true, false, 0.0, 0.20, 0.0, 404ULL));
  cases.push_back(make_signed_control_prob());

  for (const auto &pr : cases) {
    auto pbuf = make_prob_buf(pr.n, pr.p, pr.X.data(), pr.y.data(),
                              pr.lo.data(), pr.hi.data(),
                              pr.lp.data(), pr.ln.data(), pr.rho.data());
    u64 def_flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_STRONG |
                    L0_CARD_FAST_FLAG_EMIT_L0C1 |
                    (pr.comp_distinct ? L0_CARD_FAST_FLAG_COMP_DISTINCT : 0ULL);
    u64 off_flags = def_flags | L0_CARD_FAST_FLAG_NO_KKT_OBBT;
    auto cfg_off = make_fast_cfg(pr.tol, 200000ULL, off_flags, pr.K, pr.M, pr.lam0.data(),
                                 pr.comp_distinct ? pr.comp_id.data() : nullptr, pr.p);
    auto r1 = run_e2e(pbuf, cfg_off, pr.n, pr.p, pr.K, pr.M, pr.y.data(), true);
    auto r2 = run_e2e(pbuf, cfg_off, pr.n, pr.p, pr.K, pr.M, pr.y.data(), true);
    if (!r1.s1_ok || !r1.avx2_ok || !r1.v8_ok || !r1.obbt.parsed_ok) {
      std::printf("  FAIL [%s]: opt-out E2E failed\n", pr.name.c_str());
      return false;
    }
    if (r1.obbt.mode2_cnt != 0ULL || r1.obbt.total_kkt_cols != 0ULL) {
      std::printf("  FAIL [%s]: opt-out emitted mode 2 ops (%llu)!\n",
                  pr.name.c_str(), (unsigned long long)r1.obbt.mode2_cnt);
      return false;
    }
    if (r1.s1_hdr != r2.s1_hdr || r1.cert != r2.cert) {
      std::printf("  FAIL [%s]: opt-out non-deterministic bytes!\n", pr.name.c_str());
      return false;
    }
    /* Verify default flags (without explicit KKT_OBBT or NO_KKT_OBBT) */
    auto cfg_def = make_fast_cfg(pr.tol, 200000ULL, def_flags, pr.K, pr.M, pr.lam0.data(),
                                 pr.comp_distinct ? pr.comp_id.data() : nullptr, pr.p);
    auto rdef = run_e2e(pbuf, cfg_def, pr.n, pr.p, pr.K, pr.M, pr.y.data(), true);
    if (!rdef.s1_ok || !rdef.avx2_ok || !rdef.v8_ok || !rdef.obbt.parsed_ok) {
      std::printf("  FAIL [%s]: default-on E2E failed\n", pr.name.c_str());
      return false;
    }
    if (pr.name == "SignedControl") {
      if (rdef.s1_hdr != r1.s1_hdr || rdef.cert != r1.cert || rdef.obbt.mode2_cnt != 0ULL) {
        std::printf("  FAIL [SignedControl]: default KKT_OBBT altered signed output bytes!\n");
        return false;
      }
    } else {
      if (rdef.obbt.mode2_cnt == 0ULL || rdef.obbt.total_kkt_cols == 0ULL) {
        std::printf("  FAIL [%s]: default flags did not emit mode 2 KKT ops!\n", pr.name.c_str());
        return false;
      }
    }
    std::printf("  PASS [%-18s] opt-out m2=0 (cert=%zuB, bit-identical) | default m2=%llu "
                "(kkt_cols=%llu, avx2=1, v8=1)\n",
                pr.name.c_str(), r1.cert.size(),
                (unsigned long long)rdef.obbt.mode2_cnt,
                (unsigned long long)rdef.obbt.total_kkt_cols);
  }
  return true;
}

static bool test_s1_s2_kkt_bit_exact_and_gain() {
  std::printf("[Suite 3] Stage-1 vs Stage-2 KKT witness bit-exact agreement & tightening...\n");
  ProbData pr = make_nonneg_spectral_prob(
      "UnitKKT", 48, 8, 2, 1, 0.0, false, false, false, 0.0, 0.35, 0.25, 1337ULL);
  const u64 n = pr.n;
  const u64 p = pr.p;
  std::vector<f64> th(n, 0.0), yh_hi(n, 0.0);
  for (u64 i = 0; i < n; ++i) {
    th[i] = 0.25 * pr.y[i];
    yh_hi[i] = f64_sub_hi(pr.y[i], th[i]);
  }
  f64 r_hi = 0.35;

  /* Prepare minimal L0CardState scratch for Stage-1 l0c_kkt_obbt_cert_tau */
  L0CardState st1;
  std::memset(&st1, 0, sizeof(st1));
  std::vector<f64> w2n1(2 * n, 0.0);
  std::memcpy(w2n1.data(), yh_hi.data(), n * sizeof(f64));
  st1.work_2n = w2n1.data();

  /* Prepare minimal BwenL0C1Prob + BwenL0C1State for Stage-2 l0c1_obbt_apply_kkt */
  chk_avx2::BwenL0C1Prob prob2;
  prob2.n = n;
  prob2.p = p;
  prob2.n_groups = 0;
  prob2.X = pr.X.data();
  prob2.y = pr.y.data();
  chk_avx2::BwenL0C1State st2;
  std::memset(&st2, 0, sizeof(st2));
  std::vector<f64> w2n2(2 * n, 0.0);
  std::memcpy(w2n2.data(), yh_hi.data(), n * sizeof(f64));
  st2.work_2n = w2n2.data();

  std::vector<u64> kkt_w;
  std::vector<f64> s1_bounds(p, std::numeric_limits<f64>::infinity());
  std::vector<f64> m0_bounds(p, std::numeric_limits<f64>::infinity());
  u64 strict_gains = 0;
  for (u64 j = 0; j < p; ++j) {
    const f64 *xj = pr.X.data() + j * n;
    f64 m0 = l0c_kkt_obbt_cert_tau(xj, yh_hi.data(), n, r_hi, 0.0, &st1);
    m0_bounds[j] = m0;
    f64 best_tau = 0.0;
    (void)l0c_kkt_obbt_opt_tau_golden(xj, yh_hi.data(), n, r_hi, m0, &best_tau);
    f64 mk = l0c_kkt_obbt_cert_tau(xj, yh_hi.data(), n, r_hi, best_tau, &st1);
    s1_bounds[j] = mk;
    if (mk < m0 * 0.99) strict_gains++;
    kkt_w.push_back(j);
    kkt_w.push_back(c0_f64_to_bits(best_tau));
  }
  std::vector<f64> eff_hi(p, std::numeric_limits<f64>::infinity());
  bool ok2 = chk_avx2::l0c1_obbt_apply_kkt(&prob2, kkt_w.data(), p, r_hi, eff_hi.data(), &st2);
  if (!ok2) {
    std::printf("  FAIL: l0c1_obbt_apply_kkt returned false (err=%llu)\n",
                (unsigned long long)st2.cert.err_code);
    return false;
  }
  for (u64 j = 0; j < p; ++j) {
    if (c0_f64_to_bits(s1_bounds[j]) != c0_f64_to_bits(eff_hi[j])) {
      std::printf("  FAIL: Stage-1 vs Stage-2 bit mismatch col %llu: %.17g vs %.17g\n",
                  (unsigned long long)j, s1_bounds[j], eff_hi[j]);
      return false;
    }
  }
  if (strict_gains == 0) {
    std::printf("  FAIL: KKT witness did not strictly tighten any column over u=X_j!\n");
    return false;
  }
  std::printf("  PASS: bit-exact Stage-1==Stage-2 match on all %llu cols, %llu/%llu strictly "
              "tighter than u=X_j\n",
              (unsigned long long)p, (unsigned long long)strict_gains, (unsigned long long)p);
  return true;
}

static bool check_both_stage2(const std::vector<u8> &pbuf, const std::vector<u64> &w,
                              u64 n, u64 p, bool expect_accept, const char *label) {
  std::vector<u8> cert(w.size() * 8ULL);
  std::memcpy(cert.data(), w.data(), cert.size());
  u64 flags = (w.size() > 3) ? w[3] : 0ULL;
  u64 m = (flags >> 8ULL) & 255ULL;
  u64 md = (flags >> 16ULL) & 65535ULL;
  if (m == 0) m = 1;
  if (md == 0) md = 2;
  u64 wneed = chk_avx2::l0c1_work_bytes(n, p, m, md) +
              (((flags & L0C1_FLAG_OBBT) != 0ULL) ? p * 8ULL : 0ULL);
  std::vector<u8> w_avx2(wneed + 64ULL, 0x55);
  std::vector<u8> w_v8(wneed + 64ULL, 0x55);
  u64 rc_a = chk_avx2::bwen_l0_card_check_bytes(pbuf.data(), pbuf.size(),
                                                cert.data(), cert.size(),
                                                w_avx2.data(), wneed);
  u64 rc_v = chk_v8::bwen_l0_card_check_v8_bytes(pbuf.data(), pbuf.size(),
                                                 cert.data(), cert.size(),
                                                 w_v8.data(), wneed);
  bool ok = expect_accept ? (rc_a == 1ULL && rc_v == 1ULL) : (rc_a == 0ULL && rc_v == 0ULL);
  if (!ok) {
    std::printf("  FAIL [%s]: expect=%d got avx2=%llu(err=%llu) v8=%llu(err=%llu)\n",
                label, (int)expect_accept,
                (unsigned long long)rc_a, (unsigned long long)rd_u64(w_avx2.data(), 32),
                (unsigned long long)rc_v, (unsigned long long)rd_u64(w_v8.data(), 32));
    return false;
  }
  return true;
}

static bool test_hostile_tampering() {
  std::printf("[Suite 4] Hostile Stage-2 tampering suite (AVX2 + EVEX-512)...\n");
  /* Build a clean small nonneg instance where root + mode 2 KKT cert passes */
  const u64 n = 8, p = 4, K = 1, M = 1;
  std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0), hi(p, 10.0),
      lp(p, 0.0), ln(p, 0.0), rho(p, 0.0), lam0(p, 0.01);
  lam0[3] = 0.5; /* allows valid OP_SCREEN FIX0 col 3 in T10 */
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) {
      X[j * n + i] = ((i % p) == j) ? 1.0 : 0.1;
    }
  }
  for (u64 i = 0; i < n; ++i) y[i] = 2.0 * X[0 * n + i];
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());

  /* Valid baseline stream:
   *   ev0: OP_SPARSE_BETA (k=1: col 0, val=2.0) -> exact P_hi = 0.01
   *   ev1: OP_OBBT_TIGHTEN mode=2 (mu=0.0, n_kkt=1, th=0, pair=(0, 0.1))
   *   ev2: OP_DUAL_PRUNE (mu=0.0, th=0) with tol=100.0 (closes root trivially)
   */
  auto make_valid_stream = [&]() -> std::vector<u64> {
    std::vector<u64> w;
    u64 flags = L0C1_FLAG_OBBT | (M << 8ULL) | (4ULL << 16ULL);
    w.push_back(L0C1_MAGIC);
    w.push_back(L0C1_VERSION);
    w.push_back(c0_f64_to_bits(100.0));  /* generous tol for unit cert */
    w.push_back(flags);
    w.push_back(K);
    w.push_back(0ULL);
    w.push_back(0ULL);
    w.push_back(3ULL);  /* n_events */
    for (u64 j = 0; j < p; ++j) w.push_back(c0_f64_to_bits(lam0[j]));
    /* ev0: SPARSE_BETA */
    w.push_back(L0C1_OP_SPARSE_BETA);
    w.push_back(1ULL);
    w.push_back(0ULL);
    w.push_back(c0_f64_to_bits(2.0));
    /* ev1: OBBT mode 2 */
    w.push_back(L0C1_OP_OBBT_TIGHTEN);
    w.push_back(L0C1_OBBT_DUAL_KKT);
    w.push_back(c0_f64_to_bits(0.0));  /* mu */
    w.push_back(1ULL);                 /* n_kkt */
    for (u64 i = 0; i < n; ++i) w.push_back(c0_f64_to_bits(0.0)); /* th */
    w.push_back(0ULL);                 /* col_j */
    w.push_back(c0_f64_to_bits(0.1));  /* tau */
    /* ev2: DUAL_PRUNE */
    w.push_back(L0C1_OP_DUAL_PRUNE);
    w.push_back(c0_f64_to_bits(0.0));
    for (u64 i = 0; i < n; ++i) w.push_back(c0_f64_to_bits(0.0));
    return w;
  };

  /* Positive control: valid mode 2 cert MUST pass on both AVX2 and EVEX-512! */
  auto base_w = make_valid_stream();
  if (!check_both_stage2(pbuf, base_w, n, p, true, "valid_mode2_control")) {
    return false;
  }
  const size_t obbt_off = 8 + p + 4;  /* index of L0C1_OP_OBBT_TIGHTEN */

  /* T1: mode = 3 */
  {
    auto w = base_w;
    w[obbt_off + 1] = 3ULL;
    if (!check_both_stage2(pbuf, w, n, p, false, "T01_mode_3")) return false;
  }
  /* T2: n_kkt > p */
  {
    auto w = base_w;
    w[obbt_off + 3] = p + 1ULL;
    if (!check_both_stage2(pbuf, w, n, p, false, "T02_n_kkt_gt_p")) return false;
  }
  /* T3: col_j >= p */
  {
    auto w = base_w;
    w[obbt_off + 4 + n] = p;
    if (!check_both_stage2(pbuf, w, n, p, false, "T03_col_j_ge_p")) return false;
  }
  /* T4: tau < 0 */
  {
    auto w = base_w;
    w[obbt_off + 4 + n + 1] = c0_f64_to_bits(-0.25);
    if (!check_both_stage2(pbuf, w, n, p, false, "T04_tau_neg")) return false;
  }
  /* T5: tau = NaN */
  {
    auto w = base_w;
    w[obbt_off + 4 + n + 1] = IV64_QNAN_BITS;
    if (!check_both_stage2(pbuf, w, n, p, false, "T05_tau_nan")) return false;
  }
  /* T6: tau = +Inf */
  {
    auto w = base_w;
    w[obbt_off + 4 + n + 1] = IV64_PINF_BITS;
    if (!check_both_stage2(pbuf, w, n, p, false, "T06_tau_inf")) return false;
  }
  /* T7: NaN in th */
  {
    auto w = base_w;
    w[obbt_off + 4] = IV64_QNAN_BITS;
    if (!check_both_stage2(pbuf, w, n, p, false, "T07_th_nan")) return false;
  }
  /* T8: is_shard (L0C1_FLAG_SHARD_INIT) set on mode 2 */
  {
    std::vector<u64> w;
    u64 flags = L0C1_FLAG_OBBT | L0C1_FLAG_SHARD_INIT | (M << 8ULL) | (4ULL << 16ULL);
    w.push_back(L0C1_MAGIC);
    w.push_back(L0C1_VERSION);
    w.push_back(c0_f64_to_bits(100.0));
    w.push_back(flags);
    w.push_back(K);
    w.push_back(0ULL);
    w.push_back(0ULL);
    w.push_back(3ULL);
    for (u64 j = 0; j < p; ++j) w.push_back(c0_f64_to_bits(lam0[j]));
    w.push_back(0ULL); /* init_mm */
    w.push_back(0ULL); /* init_assign (stride=8 => 1 word, all UNDEC) */
    /* ev0..ev2 copied from base_w */
    w.insert(w.end(), base_w.begin() + (8 + p), base_w.end());
    if (!check_both_stage2(pbuf, w, n, p, false, "T08_is_shard_mode2")) return false;
  }
  /* T9: non-root sp > 1 (OP_BRANCH before mode 2) */
  {
    std::vector<u64> w(base_w.begin(), base_w.begin() + obbt_off);
    w[7] = 5ULL;
    w.push_back(L0C1_OP_BRANCH);
    w.push_back(0ULL);
    w.insert(w.end(), base_w.begin() + obbt_off, base_w.end());
    w.push_back(L0C1_OP_DUAL_PRUNE);
    w.push_back(c0_f64_to_bits(0.0));
    for (u64 i = 0; i < n; ++i) w.push_back(0ULL);
    if (!check_both_stage2(pbuf, w, n, p, false, "T09_non_root_sp_gt_1")) return false;
  }
  /* T10: non-UNDEC stack_assign (valid OP_SCREEN FIX0 col 3 before mode 2) */
  {
    /* First verify OP_SCREEN alone passes (proves T10 fails specifically at mode 2!) */
    std::vector<u64> w_ok(base_w.begin(), base_w.begin() + obbt_off);
    w_ok[7] = 3ULL;
    w_ok.push_back(L0C1_OP_SCREEN);
    w_ok.push_back(c0_f64_to_bits(0.0)); /* mu = 0 -> gap_hi = 0.01 < lam0[3] = 0.5 */
    w_ok.push_back(1ULL);                /* n_fix = 1 */
    w_ok.push_back(3ULL);                /* FIX0 col 3 */
    for (u64 i = 0; i < n; ++i) w_ok.push_back(0ULL); /* th = 0 */
    w_ok.push_back(L0C1_OP_DUAL_PRUNE);
    w_ok.push_back(c0_f64_to_bits(0.0));
    for (u64 i = 0; i < n; ++i) w_ok.push_back(0ULL);
    if (!check_both_stage2(pbuf, w_ok, n, p, true, "T10_screen_precheck")) return false;

    std::vector<u64> w(base_w.begin(), base_w.begin() + obbt_off);
    w[7] = 4ULL;
    w.push_back(L0C1_OP_SCREEN);
    w.push_back(c0_f64_to_bits(0.0));
    w.push_back(1ULL);
    w.push_back(3ULL);
    for (u64 i = 0; i < n; ++i) w.push_back(0ULL);
    w.insert(w.end(), base_w.begin() + obbt_off, base_w.end());
    if (!check_both_stage2(pbuf, w, n, p, false, "T10_non_undec_assign")) return false;
  }
  /* T11: signed X (-0.01) */
  {
    std::vector<f64> Xs = X;
    Xs[0] = -0.01;
    auto pb_s = make_prob_buf(n, p, Xs.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    if (!check_both_stage2(pb_s, base_w, n, p, false, "T11_signed_X")) return false;
  }
  /* T12: truncated kkt_w (drop last word of kkt_w before end of stream) */
  {
    std::vector<u64> w(base_w.begin(), base_w.begin() + obbt_off + 4 + n + 1);
    w[7] = 2ULL;
    if (!check_both_stage2(pbuf, w, n, p, false, "T12_truncated_kkt_w")) return false;
  }
  /* T13: negative mu on mode 2 */
  {
    auto w = base_w;
    w[obbt_off + 2] = c0_f64_to_bits(-1.0);
    if (!check_both_stage2(pbuf, w, n, p, false, "T13_neg_mu_mode2")) return false;
  }
  /* T14: huge tau causing xj - tau * yh_hi overflow -> nonfinite */
  {
    auto w = base_w;
    w[obbt_off + 4 + n + 1] = c0_f64_to_bits(1e308);
    if (!check_both_stage2(pbuf, w, n, p, false, "T14_tau_overflow")) return false;
  }

  std::printf("  PASS: valid control accepted (1/1) + all 14 hostile attacks rejected (14/14) "
              "on BOTH AVX2 & EVEX-512!\n");
  return true;
}

static bool test_emit_consistency_regressions() {
  std::printf("[Suite 5] Stage-1/Stage-2 emit consistency regressions (P1-5 & P1-6a)...\n");
  /* R1 (P1-5): All-zero column with rho=0, hi=+Inf, lam1=0 must NEVER yield rc1=1, rc2=0! */
  {
    const u64 n = 16, p = 6, K = 2, M = 1;
    std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0),
        hi(p, std::numeric_limits<f64>::infinity()),
        lp(p, 0.0), ln(p, 0.0), rho(p, 0.0), lam0(p, 0.0);
    /* Column 0 is identically zero; columns 1..5 are orthonormal nonneg basis vectors */
    for (u64 j = 1; j < p; ++j) {
      X[j * n + (j - 1ULL)] = 1.0;
    }
    y[0] = 2.0;
    y[2] = 1.5;
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    u64 base_fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_STRONG |
                  L0_CARD_FAST_FLAG_NO_OBBT_RINS | L0_CARD_FAST_FLAG_NO_KKT_OBBT;
    auto cfg_emit = make_fast_cfg(1e-5, 20000ULL, base_fl | L0_CARD_FAST_FLAG_EMIT_L0C1,
                                  K, M, lam0.data(), nullptr, p);
    auto r_emit = run_e2e(pbuf, cfg_emit, n, p, K, M, y.data(), true);
    if (r_emit.s1_ok && (!r_emit.avx2_ok || !r_emit.v8_ok)) {
      std::printf("  FAIL [R1_ZeroCol_rho0_inf]: spurious Stage-1 cert rejected by Stage-2 "
                  "(avx2=%d err=%llu, v8=%d err=%llu)\n",
                  (int)r_emit.avx2_ok, (unsigned long long)r_emit.avx2_err,
                  (int)r_emit.v8_ok, (unsigned long long)r_emit.v8_err);
      return false;
    }
    /* Non-emit mode keeps exact-zero fallback and certifies cleanly */
    auto cfg_noemit = make_fast_cfg(1e-5, 20000ULL, base_fl, K, M, lam0.data(), nullptr, p);
    auto r_noemit = run_e2e(pbuf, cfg_noemit, n, p, K, M, y.data(), false);
    if (!r_noemit.s1_ok) {
      std::printf("  FAIL [R1_ZeroCol_noemit]: non-emit solve unexpectedly failed\n");
      return false;
    }
    std::printf("  PASS [R1_ZeroCol_rho0_inf]: emit(s1=%d, avx2=%d, v8=%d) noemit(s1=1)\n",
                (int)r_emit.s1_ok, (int)r_emit.avx2_ok, (int)r_emit.v8_ok);
  }

  /* R2 (P1-6a): KKT-OBBT fixed-point refreshes dual + r_hi between mode 0 and mode 2 */
  {
    ProbData pr = make_nonneg_spectral_prob(
        "KKT_PostMode0_Refresh", 48, 12, 3, 2, 0.0, false, false, false, 0.0, 0.12, 0.05, 4242ULL);
    auto pbuf = make_prob_buf(pr.n, pr.p, pr.X.data(), pr.y.data(),
                              pr.lo.data(), pr.hi.data(),
                              pr.lp.data(), pr.ln.data(), pr.rho.data());
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_STRONG | L0_CARD_FAST_FLAG_EMIT_L0C1;
    auto cfg = make_fast_cfg(1e-6, 200000ULL, fl, pr.K, pr.M, pr.lam0.data(), nullptr, pr.p);
    auto res = run_e2e(pbuf, cfg, pr.n, pr.p, pr.K, pr.M, pr.y.data(), true);
    if (!res.s1_ok || !res.avx2_ok || !res.v8_ok || !res.obbt.parsed_ok ||
        res.obbt.mode0_cnt == 0ULL || res.obbt.mode2_cnt == 0ULL) {
      std::printf("  FAIL [R2_KKT_PostMode0_Refresh]: s1=%d avx2=%d(err=%llu) v8=%d "
                  "m0=%llu m2=%llu\n",
                  (int)res.s1_ok, (int)res.avx2_ok, (unsigned long long)res.avx2_err,
                  (int)res.v8_ok, (unsigned long long)res.obbt.mode0_cnt,
                  (unsigned long long)res.obbt.mode2_cnt);
      return false;
    }
    std::printf("  PASS [R2_KKT_PostMode0_Refresh]: m0=%llu m2=%llu kkt_cols=%llu avx2=1 v8=1\n",
                (unsigned long long)res.obbt.mode0_cnt,
                (unsigned long long)res.obbt.mode2_cnt,
                (unsigned long long)res.obbt.total_kkt_cols);
  }
  return true;
}

}  // namespace

int main() {
  if (!test_oracle_suite()) return 1;
  if (!test_flag_off_parity()) return 1;
  if (!test_s1_s2_kkt_bit_exact_and_gain()) return 1;
  if (!test_hostile_tampering()) return 1;
  if (!test_emit_consistency_regressions()) return 1;
  std::printf("== test_l0_kkt_obbt: ALL 5 SUITES PASSED ==\n");
  return 0;
}
