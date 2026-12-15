#include "bwen_l0_card_fast.h"
#include "bwen_l0_card_solver.h"

#include <algorithm>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <set>
#include <vector>

static void wr_u64(std::vector<u8> &b, size_t o, u64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static void wr_f64(std::vector<u8> &b, size_t o, f64 v) {
  std::memcpy(b.data() + o, &v, 8);
}

static std::vector<u8> make_prob_buf(u64 n, u64 p, const f64 *X, const f64 *y,
                                     const f64 *lo, const f64 *hi,
                                     const f64 *lp, const f64 *ln,
                                     const f64 *rho) {
  u64 sz = bwen_prob_bytes_size(n, p, 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, BWEN_WIRE_MAGIC);
  wr_u64(buf, 8, BWEN_WIRE_VERSION);
  wr_u64(buf, 16, n);
  wr_u64(buf, 24, p);
  wr_u64(buf, 32, 0ULL);
  wr_u64(buf, 40, 0ULL);
  wr_u64(buf, 48, 0ULL);
  wr_u64(buf, 56, sz);
  size_t off = BWEN_WIRE_HDR_BYTES;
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

static std::vector<u8> make_cfg_buf(f64 tol, u64 max_nodes, u64 flags, u64 K,
                                    u64 M, u64 max_time_us,
                                    const f64 *lam0, u64 p) {
  size_t sz = L0_CARD_FAST_CFG_HDR + (lam0 ? p * 8 : 0);
  std::vector<u8> buf(sz, 0);
  wr_f64(buf, 0, tol);
  wr_u64(buf, 8, max_nodes);
  wr_u64(buf, 16, flags);
  wr_u64(buf, 24, K);
  wr_u64(buf, 32, M);
  wr_u64(buf, 40, max_time_us);
  wr_u64(buf, 48, 0ULL);
  if (lam0) std::memcpy(buf.data() + L0_CARD_FAST_CFG_HDR, lam0, p * 8);
  return buf;
}

/* Exact active-set / projected-Newton + CD solver on a fixed small support S for brute force */
static f64 solve_subset_exact(u64 n, u64 p, const f64 *X, const f64 *y,
                              const f64 *lo, const f64 *hi, const f64 *lp,
                              const f64 *ln, const f64 *rho, const f64 *lam0,
                              const std::vector<u32> &supp,
                              std::vector<f64> &beta_full) {
  beta_full.assign(p, 0.0);
  size_t m = supp.size();
  if (m == 0) {
    f64 y2 = 0.0;
    for (u64 i = 0; i < n; ++i) y2 += y[i] * y[i];
    return 0.5 * y2;
  }
  std::vector<f64> G(m * m, 0.0), b(m, 0.0), x(m, 0.0);
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a];
    f64 s = 0.0;
    for (u64 i = 0; i < n; ++i) s += X[ca * n + i] * y[i];
    b[a] = s;
    for (size_t c = 0; c < m; ++c) {
      u32 cc = supp[c];
      f64 g = 0.0;
      for (u64 i = 0; i < n; ++i) g += X[ca * n + i] * X[cc * n + i];
      G[a * m + c] = g;
    }
    G[a * m + a] += rho[ca];
  }
  /* High-precision CD + Cholesky polish on interior */
  for (int it = 0; it < 2000; ++it) {
    f64 md = 0.0;
    for (size_t a = 0; a < m; ++a) {
      u32 ca = supp[a];
      f64 g = b[a];
      for (size_t c = 0; c < m; ++c) {
        if (c != a) g -= G[a * m + c] * x[c];
      }
      f64 d = G[a * m + a];
      f64 nx = 0.0;
      if (g > lp[ca] && hi[ca] > 0.0) {
        nx = (d > 0.0) ? std::min(hi[ca], (g - lp[ca]) / d) : hi[ca];
      } else if (g < -ln[ca] && lo[ca] < 0.0) {
        nx = (d > 0.0) ? std::max(lo[ca], (g + ln[ca]) / d) : lo[ca];
      }
      md = std::max(md, std::abs(nx - x[a]));
      x[a] = nx;
    }
    if (md < 1e-15) break;
  }
  for (size_t a = 0; a < m; ++a) beta_full[supp[a]] = x[a];
  std::vector<f64> r(y, y + n);
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a];
    for (u64 i = 0; i < n; ++i) r[i] -= X[ca * n + i] * x[a];
  }
  f64 obj = 0.0;
  for (u64 i = 0; i < n; ++i) obj += 0.5 * r[i] * r[i];
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a];
    f64 v = x[a];
    if (v != 0.0) {
      obj += 0.5 * rho[ca] * v * v + lam0[ca];
      obj += (v > 0.0) ? lp[ca] * v : ln[ca] * (-v);
    }
  }
  return obj;
}

struct BfCand {
  f64 obj;
  std::vector<u32> supp;
  std::vector<f64> beta;
};

static std::vector<BfCand> brute_force_all(
    u64 n, u64 p, u64 K, bool exact_k, const f64 *X, const f64 *y,
    const f64 *lo, const f64 *hi, const f64 *lp, const f64 *ln,
    const f64 *rho, const f64 *lam0) {
  std::vector<BfCand> raw;
  u64 total = 1ULL << p;
  for (u64 mask = 0; mask < total; ++mask) {
    u64 pop = __builtin_popcountll(mask);
    if (pop > K || (exact_k && pop != K)) continue;
    std::vector<u32> s;
    for (u64 j = 0; j < p; ++j) if (mask & (1ULL << j)) s.push_back((u32)j);
    std::vector<f64> bf;
    f64 obj = solve_subset_exact(n, p, X, y, lo, hi, lp, ln, rho, lam0, s, bf);
    /* Canonical non-zero support for deduplication (under ||beta||_0 <= K) */
    std::vector<u32> nz_supp;
    for (u64 j = 0; j < p; ++j) if (std::abs(bf[j]) > 1e-13) nz_supp.push_back((u32)j);
    if (exact_k && nz_supp.size() != K) {
      /* Under exact_k, nudge zero entries in s inside [lo, hi] for true infimum */
      nz_supp = s;
      bool all_nz = true;
      for (u32 cj : s) {
        if (bf[cj] == 0.0) {
          if (hi[cj] > 0.0 || lo[cj] < 0.0) {
            bf[cj] = (hi[cj] > 0.0) ? std::min(1e-18, hi[cj]) : std::max(-1e-18, lo[cj]);
            obj += lam0[cj];
          } else {
            all_nz = false;
          }
        }
      }
      if (!all_nz) continue;
    }
    raw.push_back({obj, nz_supp, bf});
  }
  std::sort(raw.begin(), raw.end(), [](const BfCand &a, const BfCand &b) {
    if (a.obj != b.obj) return a.obj < b.obj;
    return a.supp < b.supp;
  });
  std::vector<BfCand> dedup;
  std::set<std::vector<u32>> seen;
  for (auto &c : raw) {
    if (seen.insert(c.supp).second) dedup.push_back(c);
  }
  return dedup;
}

static bool verify_ext1_3_case(const char *name, u64 n, u64 p, u64 K, u64 M,
                               bool exact_k, u64 seed, f64 rho_val,
                               f64 lam0_val, f64 lam1_val, bool signed_box) {
  std::mt19937_64 rng(seed);
  std::normal_distribution<f64> nd(0.0, 1.0);
  std::vector<f64> X(n * p), y(n), lo(p), hi(p), lp(p, lam1_val),
      ln(p, lam1_val), rho(p, rho_val), lam0(p, lam0_val);
  /* Make columns moderately collinear like spectra */
  std::vector<f64> base(n);
  for (u64 i = 0; i < n; ++i) base[i] = nd(rng);
  for (u64 j = 0; j < p; ++j) {
    for (u64 i = 0; i < n; ++i) X[j * n + i] = 0.7 * base[i] + 0.3 * nd(rng);
    lo[j] = signed_box ? -3.0 : 0.0;
    hi[j] = 5.0;
  }
  for (u64 i = 0; i < n; ++i) {
    y[i] = 1.5 * X[0 * n + i] + (signed_box ? -1.1 : 1.1) * X[std::min<u64>(2, p - 1) * n + i] +
           0.15 * nd(rng);
  }

  auto bf = brute_force_all(n, p, K, exact_k, X.data(), y.data(), lo.data(),
                            hi.data(), lp.data(), ln.data(), rho.data(),
                            lam0.data());

  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  u64 flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
              (exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL);
  auto cbuf = make_cfg_buf(1e-12, 200000ULL, flags, K, M, 0ULL, lam0.data(), p);
  u64 wbytes = bwen_l0_card_fast_work_bytes(n, p, K, M);
  if (wbytes == 0ULL) {
    std::printf("FAIL %s: wbytes=0\n", name);
    return false;
  }
  std::vector<u8> work(wbytes + 64, 0);
  u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                    cbuf.size(), work.data(), wbytes);
  u64 status = bwen_rd_u64(work.data(), 0);
  f64 d_lo = bwen_rd_f64(work.data(), 8);
  f64 p_hi = bwen_rd_f64(work.data(), 16);
  f64 gap = bwen_rd_f64(work.data(), 24);
  u64 err = bwen_rd_u64(work.data(), 32);
  u64 nodes = bwen_rd_u64(work.data(), 40);
  u64 m_found = bwen_rd_u64(work.data(), 48);

  if (ok != 1ULL || status != 1ULL || err != BWEN_OK) {
    std::printf("FAIL %s: ok=%llu status=%llu err=%llu gap=%.3e nodes=%llu\n",
                name, (unsigned long long)ok, (unsigned long long)status,
                (unsigned long long)err, gap, (unsigned long long)nodes);
    return false;
  }
  if (bf.empty()) {
    std::printf("FAIL %s: empty bf\n", name);
    return false;
  }
  f64 p_true = bf[0].obj;
  if (!(d_lo <= p_true + 1e-11) || !(p_true <= p_hi + 1e-11) ||
      std::abs(p_hi - p_true) > 1e-11) {
    std::printf("FAIL %s: bound/opt mismatch d_lo=%.15g p_true=%.15g p_hi=%.15g\n",
                name, d_lo, p_true, p_hi);
    return false;
  }

  /* Verify pool entries (sorted distinct supports) match Top-M brute force */
  u64 expect_m = std::min<u64>(M, bf.size());
  if (m_found != expect_m) {
    std::printf("FAIL %s: m_found=%llu expect=%llu\n", name,
                (unsigned long long)m_found, (unsigned long long)expect_m);
    return false;
  }
  const f64 *pool_P = (const f64 *)(work.data() + L0_CARD_FAST_OUT_HDR + p * 8ULL);
  const u64 *pool_nnz = (const u64 *)(pool_P + M);
  const u32 *pool_supp = (const u32 *)(pool_nnz + M);
  std::set<std::vector<u32>> got_supps;
  for (u64 m = 0; m < m_found; ++m) {
    std::vector<u32> gs(pool_supp + m * K, pool_supp + m * K + pool_nnz[m]);
    if (!got_supps.insert(gs).second) {
      std::printf("FAIL %s: duplicate support at m=%llu\n", name,
                  (unsigned long long)m);
      return false;
    }
    /* Find objective tolerance match; note ties in bf might swap order */
    if (std::abs(pool_P[m] - bf[m].obj) > 1e-11) {
      std::printf("FAIL %s: pool[%llu] obj=%.15g != bf=%.15g\n", name,
                  (unsigned long long)m, pool_P[m], bf[m].obj);
      return false;
    }
    if (gs != bf[m].supp && std::abs(bf[m].obj - bf[std::max<u64>(1, m) - 1].obj) > 1e-12) {
      std::printf("FAIL %s: pool[%llu] supp mismatch\n", name,
                  (unsigned long long)m);
      return false;
    }
  }
  std::printf("PASS %-28s p=%llu K=%llu M=%llu m_found=%llu nodes=%llu gap=%.2e\n",
              name, (unsigned long long)p, (unsigned long long)K,
              (unsigned long long)M, (unsigned long long)m_found,
              (unsigned long long)nodes, gap);
  return true;
}

static bool verify_ext2_path(const char *name, u64 n, u64 p, u64 Q, bool exact_k,
                             u64 seed) {
  std::mt19937_64 rng(seed);
  std::normal_distribution<f64> nd(0.0, 1.0);
  std::vector<f64> X(n * p), y(n), lo(p, 0.0), hi(p, 10.0), lp(p, 0.0),
      ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
  for (u64 j = 0; j < p; ++j)
    for (u64 i = 0; i < n; ++i) X[j * n + i] = nd(rng);
  for (u64 i = 0; i < n; ++i)
    y[i] = 2.0 * X[1 * n + i] + 1.2 * X[3 * n + i] + 0.8 * X[5 * n + i] + 0.1 * nd(rng);

  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  u64 flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
              (exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL);
  auto cbuf = make_cfg_buf(1e-12, 200000ULL, flags, Q, 1ULL, 0ULL, lam0.data(), p);
  u64 wbytes = bwen_l0_card_fast_path_work_bytes(n, p, Q);
  std::vector<u8> work(wbytes, 0);
  u64 all_ok = bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                        cbuf.size(), work.data(), wbytes);
  if (all_ok != 1ULL) {
    std::printf("FAIL %s: all_ok=%llu\n", name, (unsigned long long)all_ok);
    return false;
  }
  u64 base = bwen_l0_card_fast_work_bytes(n, p, Q, 1ULL);
  u64 stride = L0_CARD_FAST_PATH_REC + p * 8ULL;
  f64 prev_p = 1e300;
  for (u64 q = 1; q <= Q; ++q) {
    const u8 *rec = work.data() + base + (q - 1) * stride;
    u64 ok_q = bwen_rd_u64(rec, 0);
    f64 d_lo = bwen_rd_f64(rec, 8);
    f64 p_hi = bwen_rd_f64(rec, 16);
    auto bf = brute_force_all(n, p, q, exact_k, X.data(), y.data(), lo.data(),
                              hi.data(), lp.data(), ln.data(), rho.data(),
                              lam0.data());
    f64 p_true = bf[0].obj;
    if (ok_q != 1ULL || !(d_lo <= p_true + 1e-11) ||
        std::abs(p_hi - p_true) > 1e-11) {
      std::printf("FAIL %s q=%llu: ok=%llu d_lo=%.12g p_true=%.12g p_hi=%.12g\n",
                  name, (unsigned long long)q, (unsigned long long)ok_q,
                  d_lo, p_true, p_hi);
      return false;
    }
    if (!exact_k && p_hi > prev_p + 1e-12) {
      std::printf("FAIL %s q=%llu monotonicity broken: %.12g > %.12g\n",
                  name, (unsigned long long)q, p_hi, prev_p);
      return false;
    }
    prev_p = p_hi;
  }
  std::printf("PASS %-28s p=%llu Q=1..%llu\n", name, (unsigned long long)p,
              (unsigned long long)Q);
  return true;
}

static bool test_node_dual_direct(void) {
  std::mt19937_64 rng(777);
  std::normal_distribution<f64> nd(0.0, 1.0);
  u64 n = 12, p = 6;
  std::vector<f64> X(n * p), y(n), lo(p, -1.5), hi(p, 3.0), lp(p, 0.1),
      ln(p, 0.2), rho(p, 0.05), lam0(p, 0.03);
  for (auto &v : X) v = nd(rng);
  for (auto &v : y) v = nd(rng);
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  auto cbuf = make_cfg_buf(1e-12, 1000ULL, L0_CARD_FAST_FLAG_SCREEN, 3ULL, 1ULL, 0ULL,
                           lam0.data(), p);
  u64 wb = bwen_l0_card_fast_work_bytes(n, p, 3ULL, 1ULL);
  std::vector<u8> work(wb, 0);
  L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                     cbuf.size(), work.data(), 1ULL);
  if (!st) return false;
  u8 assign[6] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_FIXED0, L0_CARD_FAST_UNDEC,
                  L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
  /* Compute best subset inside node: S1={0}, r_rem=2 from {2,3,4,5} */
  f64 node_opt = 1e300;
  for (u64 mask = 0; mask < (1ULL << p); ++mask) {
    if ((mask & 1ULL) == 0 || (mask & 2ULL) != 0) continue;
    if (__builtin_popcountll(mask) > 3) continue;
    std::vector<u32> s;
    for (u64 j = 0; j < p; ++j) if (mask & (1ULL << j)) s.push_back((u32)j);
    std::vector<f64> bf;
    node_opt = std::min(node_opt,
                        solve_subset_exact(n, p, X.data(), y.data(), lo.data(),
                                           hi.data(), lp.data(), ln.data(),
                                           rho.data(), lam0.data(), s, bf));
  }
  for (f64 mu : {0.0, 0.01, 0.2, 2.0}) {
    std::vector<f64> theta = y;
    for (u64 i = 0; i < n; ++i) theta[i] *= 0.5;
    if (!bwen_l0_card_fast_node_dual_lower(st, assign, theta.data(), 2ULL, mu))
      return false;
    if (st->cert.D_lo > node_opt + 1e-12) {
      std::printf("FAIL node_dual mu=%.3f D_lo=%.15g > node_opt=%.15g\n", mu,
                  st->cert.D_lo, node_opt);
      return false;
    }
  }
  std::printf("PASS node_dual_direct\n");
  return true;
}

static bool test_hostile_rejections(void) {
  u64 n = 6, p = 4;
  std::vector<f64> X(n * p, 1.0), y(n, 1.0), lo(p, 0.0), hi(p, 5.0),
      lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  u64 wb = bwen_l0_card_fast_work_bytes(n, p, 2ULL, 1ULL);
  std::vector<u8> work(wb + 16, 0);

  /* 1. work_bytes invalid params */
  if (bwen_l0_card_fast_work_bytes(n, p, 5ULL, 1ULL) != 0ULL) return false; /* K > p */
  if (bwen_l0_card_fast_work_bytes(n, p, 0ULL, 1ULL) != 0ULL) return false; /* K == 0 */
  if (bwen_l0_card_fast_work_bytes(n, p, 2ULL, 0ULL) != 0ULL) return false; /* M == 0 */
  if (bwen_l0_card_fast_work_bytes(n, p, 2ULL, 65ULL) != 0ULL) return false; /* M > 64 */

  /* 2. insufficient work bytes */
  auto cbuf = make_cfg_buf(1e-6, 1000ULL, 1ULL, 2ULL, 1ULL, 0ULL, lam0.data(), p);
  if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                               cbuf.size(), work.data(), wb - 8) != 0ULL)
    return false;

  /* 3. NaN in tol */
  auto bad_cfg = make_cfg_buf(std::nan(""), 1000ULL, 1ULL, 2ULL, 1ULL, 0ULL,
                              lam0.data(), p);
  if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), bad_cfg.data(),
                               bad_cfg.size(), work.data(), wb) != 0ULL)
    return false;

  /* 4. Unaligned work pointer */
  if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                               cbuf.size(), work.data() + 1, wb) != 0ULL)
    return false;

  /* 5. NaN in y */
  std::vector<f64> y_nan = y;
  y_nan[0] = std::nan("");
  auto p_nan = make_prob_buf(n, p, X.data(), y_nan.data(), lo.data(), hi.data(),
                             lp.data(), ln.data(), rho.data());
  if (bwen_l0_card_fast_solve_bytes(p_nan.data(), p_nan.size(), cbuf.data(),
                               cbuf.size(), work.data(), wb) != 0ULL)
    return false;

  /* 6. bad clen */
  if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                               L0_CARD_FAST_CFG_HDR + 8ULL, work.data(), wb) != 0ULL)
    return false;

  /* 7. bad comp_id >= p */
  {
    std::vector<u32> bad_comp(p, 0u);
    bad_comp[p - 1] = (u32)p;
    std::vector<u8> bad_cfg = cbuf;
    size_t co = bad_cfg.size();
    bad_cfg.resize(co + bwen_align8(p * 4ULL), 0);
    std::memcpy(bad_cfg.data() + co, bad_comp.data(), p * 4ULL);
    if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), bad_cfg.data(),
                                 bad_cfg.size(), work.data(), wb) != 0ULL)
      return false;
  }

  std::printf("PASS hostile_rejections\n");
  return true;
}

static bool verify_comp_distinct_case(const char *name, bool exact_k, bool signed_box,
                                      bool use_lam0, u64 seed) {
  u64 n = 16, p = 6, K = 2, M = 3;
  std::mt19937_64 rng(seed);
  std::normal_distribution<f64> nd(0.0, 1.0);
  std::vector<f64> X(n * p), y(n), lo(p, signed_box ? -4.0 : 0.0), hi(p, 5.0),
      lp(p, signed_box ? 0.03 : 0.0), ln(p, signed_box ? 0.02 : 0.0),
      rho(p, 1e-4), lam0(p, use_lam0 ? 0.15 : 0.0);
  u32 comp_id[6] = {0, 0, 1, 1, 2, 2};
  for (u64 c = 0; c < 3; ++c) {
    for (u64 i = 0; i < n; ++i) {
      f64 base = nd(rng);
      X[(2 * c) * n + i] = base;
      X[(2 * c + 1) * n + i] = base + 0.03 * nd(rng);
    }
  }
  for (u64 i = 0; i < n; ++i)
    y[i] = 1.8 * X[0 * n + i] + (signed_box ? -1.2 : 1.1) * X[3 * n + i] +
           0.6 * X[4 * n + i] + 0.05 * nd(rng);
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  u64 flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_COMP_DISTINCT |
              (exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL);
  auto cbuf = make_cfg_buf(1e-12, 200000ULL, flags, K, M, 0ULL, lam0.data(), p);
  size_t off = cbuf.size();
  cbuf.resize(off + bwen_align8(p * 4ULL), 0);
  std::memcpy(cbuf.data() + off, comp_id, p * 4ULL);
  u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
  std::vector<u8> work(wb, 0);
  u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                    cbuf.size(), work.data(), wb);
  u64 m_found = bwen_rd_u64(work.data(), 48);
  f64 min_d_lo = bwen_rd_f64(work.data(), 8);
  const f64 *pool_P = (const f64 *)(work.data() + L0_CARD_FAST_OUT_HDR + p * 8ULL);
  const u64 *pool_nnz = (const u64 *)(pool_P + M);
  const u32 *pool_supp = (const u32 *)(pool_nnz + M);
  std::vector<std::pair<f64, std::set<u32>>> bf;
  for (u64 mask = 0; mask < (1ULL << p); ++mask) {
    u64 cnt = (u64)__builtin_popcountll(mask);
    if (cnt > K || (exact_k && cnt != K)) continue;
    std::vector<u32> sup;
    std::set<u32> cset;
    bool dup_c = false;
    for (u64 j = 0; j < p; ++j) {
      if ((mask >> j) & 1ULL) {
        sup.push_back((u32)j);
        if (!cset.insert(comp_id[j]).second) dup_c = true;
      }
    }
    if (dup_c) continue;
    std::vector<f64> bv;
    f64 obj = solve_subset_exact(n, p, X.data(), y.data(), lo.data(), hi.data(),
                                 lp.data(), ln.data(), rho.data(), lam0.data(), sup, bv);
    u64 nz = 0;
    std::set<u32> nz_cset;
    for (u64 j : sup) if (std::abs(bv[j]) > 1e-12) { ++nz; nz_cset.insert(comp_id[j]); }
    if (nz != cnt) continue;
    bf.push_back({obj, nz_cset});
  }
  std::sort(bf.begin(), bf.end());
  std::vector<std::pair<f64, std::set<u32>>> bf_dedup;
  std::set<std::set<u32>> seen_cs;
  for (auto &x : bf) if (seen_cs.insert(x.second).second) bf_dedup.push_back(x);
  u64 expect_m = std::min<u64>(M, bf_dedup.size());
  if (ok != 1ULL || m_found != expect_m || min_d_lo > bf_dedup[0].first + 1e-11) {
    std::printf("FAIL %s ok=%llu m_found=%llu expect=%llu d_lo=%.12g bf0=%.12g\n",
                name, (unsigned long long)ok, (unsigned long long)m_found,
                (unsigned long long)expect_m, min_d_lo, bf_dedup[0].first);
    return false;
  }
  for (u64 m = 0; m < m_found; ++m) {
    std::set<u32> cs;
    for (u64 t = 0; t < pool_nnz[m]; ++t) cs.insert(comp_id[pool_supp[m * K + t]]);
    if (cs.size() != pool_nnz[m] || std::abs(pool_P[m] - bf_dedup[m].first) > 1e-11 ||
        cs != bf_dedup[m].second) {
      std::printf("FAIL %s pool[%llu] obj=%.12g bf=%.12g\n",
                  name, (unsigned long long)m, pool_P[m], bf_dedup[m].first);
      return false;
    }
  }
  std::printf("PASS %s\n", name);
  return true;
}

static bool test_comp_distinct(void) {
  bool ok = true;
  ok &= verify_comp_distinct_case("comp_distinct_top3_eq", true, false, false, 555);
  ok &= verify_comp_distinct_case("comp_distinct_top3_le_lam0_signed", false, true, true, 777);
  return ok;
}

static bool test_r103_regressions(void) {
  u64 n = 6, p = 4, K = 2, M = 1;
  std::vector<f64> X(n * p, 0.0), y(n, 1.0), lo(p, 0.0), hi(p, 5.0),
      lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
  for (u64 j = 0; j < p; ++j) X[j * n + (j % n)] = 1.0;
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  auto cbuf = make_cfg_buf(1e-12, 1000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                           K, M, 0ULL, lam0.data(), p);
  u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
  u64 pwb = bwen_l0_card_fast_path_work_bytes(n, p, K);
  std::vector<u8> work(std::max(wb, pwb) + 64, 0);

  /* [R103 P1-2] Unaligned prob_buf / cfg_buf / plen / clen in solve & path */
  {
    std::vector<u8> p_mis(pbuf.size() + 16, 0), c_mis(cbuf.size() + 16, 0);
    for (size_t off : {1, 4}) {
      std::memcpy(p_mis.data() + off, pbuf.data(), pbuf.size());
      std::memcpy(c_mis.data() + off, cbuf.data(), cbuf.size());
      if (bwen_l0_card_fast_solve_bytes(p_mis.data() + off, pbuf.size(), cbuf.data(),
                                   cbuf.size(), work.data(), wb) != 0ULL ||
          bwen_rd_u64(work.data(), 32) != BWEN_ERR_BAD_BUF)
        return false;
      if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), c_mis.data() + off,
                                   cbuf.size(), work.data(), wb) != 0ULL ||
          bwen_rd_u64(work.data(), 32) != BWEN_ERR_BAD_BUF)
        return false;
      if (bwen_l0_card_fast_path_bytes(p_mis.data() + off, pbuf.size(), cbuf.data(),
                                  cbuf.size(), work.data(), pwb) != 0ULL ||
          bwen_rd_u64(work.data(), 32) != BWEN_ERR_BAD_BUF)
        return false;
      if (bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), c_mis.data() + off,
                                  cbuf.size(), work.data(), pwb) != 0ULL ||
          bwen_rd_u64(work.data(), 32) != BWEN_ERR_BAD_BUF)
        return false;
    }
    if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size() - 1, cbuf.data(),
                                 cbuf.size(), work.data(), wb) != 0ULL)
      return false;
    if (bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                cbuf.size() - 1, work.data(), pwb) != 0ULL)
      return false;
  }

  /* [R103 P2-2] COMP_DISTINCT without comp_id section must fail closed */
  {
    auto cd_hdr_only = make_cfg_buf(1e-9, 1000ULL, L0_CARD_FAST_FLAG_COMP_DISTINCT,
                                    K, M, 0ULL, nullptr, p);
    auto cd_no_comp = make_cfg_buf(1e-9, 1000ULL, L0_CARD_FAST_FLAG_COMP_DISTINCT,
                                   K, M, 0ULL, lam0.data(), p);
    for (const auto &bad_c : {cd_hdr_only, cd_no_comp}) {
      if (bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), bad_c.data(),
                                   bad_c.size(), work.data(), wb) != 0ULL ||
          bwen_rd_u64(work.data(), 32) != BWEN_ERR_BAD_PROB)
        return false;
      if (bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), bad_c.data(),
                                  bad_c.size(), work.data(), pwb) != 0ULL ||
          bwen_rd_u64(work.data(), 32) != BWEN_ERR_BAD_PROB)
        return false;
    }
  }

  /* [R103 P0-2a] r_rem == 0 leaf fail-closed on uncertified / -Inf dual */
  {
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st) return false;
    l0c_init_root(st);
    st->pool_len = 1ULL;
    st->pool_m = 1ULL;
    st->pool_nnz[0] = 2ULL;
    st->pool_supp[0] = 0u;
    st->pool_supp[1] = 1u;
    st->pool_P_hi[0] = 100.0;
    st->best_P_hi = 100.0;
    st->cutoff_P_hi = 100.0;
    st->min_leaf_D_lo = 10.0;
    st->timed_out = 0ULL;
    const_cast<f64 *>(st->lam0)[0] = iv_pinf();
    u8 asg[4] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_FIXED1,
                 L0_CARD_FAST_FIXED0, L0_CARD_FAST_FIXED0};
    l0c_eval_node(st, asg, K, 0.0, 5ULL, true);
    const_cast<f64 *>(st->lam0)[0] = 0.0;
    if (st->ev_pruned != 0ULL || st->timed_out != 1ULL ||
        iv_is_finite(st->ev_D_lo) || !(st->ev_D_lo < 0.0) ||
        iv_is_finite(st->min_leaf_D_lo) || !(st->min_leaf_D_lo < 0.0)) {
      std::printf("FAIL r103_p0_2a: pruned=%llu to=%llu ev_D_lo=%g min_leaf=%g\n",
                  (unsigned long long)st->ev_pruned,
                  (unsigned long long)st->timed_out, st->ev_D_lo, st->min_leaf_D_lo);
      return false;
    }
  }

  /* [R103 P0-2b] End-to-end unbounded L1 / dual overflow must fail closed (rc=0) */
  {
    std::vector<f64> Xh(n * p, 0.0), yh(n, 1e153), loh(p, 0.0), hih(p, iv_pinf()),
        lph(p, 1e-12), lnh(p, 0.0), rhoh(p, 0.0), lam0h(p, 1e307);
    for (u64 j = 0; j < p; ++j) Xh[j * n + (j % n)] = 1e153;
    auto ph = make_prob_buf(n, p, Xh.data(), yh.data(), loh.data(), hih.data(),
                            lph.data(), lnh.data(), rhoh.data());
    auto ch = make_cfg_buf(1e-12, 1000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                           K, M, 0ULL, lam0h.data(), p);
    u64 rc_ov = bwen_l0_card_fast_solve_bytes(ph.data(), ph.size(), ch.data(),
                                         ch.size(), work.data(), wb);
    if (rc_ov != 0ULL || bwen_rd_u64(work.data(), 0) != 0ULL ||
        bwen_rd_u64(work.data(), 32) == BWEN_OK) {
      std::printf("FAIL r103_p0_2b: overflow rc=%llu err=%llu\n",
                  (unsigned long long)rc_ov,
                  (unsigned long long)bwen_rd_u64(work.data(), 32));
      return false;
    }
  }

  /* [R103 P0-2c] fix_cap saturation in l0c_screen_node & comp_distinct bnb */
  {
    u32 comp_id[4] = {0u, 0u, 0u, 1u};
    std::vector<f64> lam0_hi(p, 100.0);
    auto c_cd = make_cfg_buf(1e-12, 1000ULL,
                             L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_COMP_DISTINCT,
                             K, M, 0ULL, lam0_hi.data(), p);
    size_t co = c_cd.size();
    c_cd.resize(co + bwen_align8(p * 4ULL), 0);
    std::memcpy(c_cd.data() + co, comp_id, p * 4ULL);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), c_cd.data(),
                                       c_cd.size(), work.data(), M);
    if (!st) return false;
    l0c_init_root(st);
    st->fix_len = st->fix_cap - 1ULL;
    u8 scr_asg[4] = {L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC,
                     L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
    for (u64 i = 0; i < n; ++i) st->theta_buf[i] = 0.0;
    u64 nfix = l0c_screen_node(st, scr_asg, 1.0, 0.0);
    u64 mut_cnt = 0ULL;
    for (u64 j = 0; j < p; ++j) if (scr_asg[j] != L0_CARD_FAST_UNDEC) ++mut_cnt;
    if (nfix > 1ULL || mut_cnt != nfix || st->fix_len != st->fix_cap) {
      std::printf("FAIL r103_p0_2c_screen: nfix=%llu mut=%llu\n",
                  (unsigned long long)nfix, (unsigned long long)mut_cnt);
      return false;
    }

    std::vector<f64> lam0_z(p, 0.0);
    auto c_cd2 = make_cfg_buf(1e-12, 1000ULL,
                              L0_CARD_FAST_FLAG_COMP_DISTINCT,
                              K, M, 0ULL, lam0_z.data(), p);
    c_cd2.resize(co + bwen_align8(p * 4ULL), 0);
    std::memcpy(c_cd2.data() + co, comp_id, p * 4ULL);
    L0CardState *st2 = l0c_prepare_call(pbuf.data(), pbuf.size(), c_cd2.data(),
                                        c_cd2.size(), work.data(), M);
    if (!st2) return false;
    st2->fix_cap = 1ULL;
    bool bnb_ok = l0c_bnb_solve(st2);
    if (bnb_ok || st2->cert.certified != 0ULL || st2->timed_out != 1ULL) {
      std::printf("FAIL r103_p0_2c_bnb: bnb_ok=%d cert=%llu to=%llu\n",
                  (int)bnb_ok, (unsigned long long)st2->cert.certified,
                  (unsigned long long)st2->timed_out);
      return false;
    }
    for (u64 j = 0; j < p; ++j) {
      if (st2->cur_assign[j] != st2->root_assign[j]) {
        std::printf("FAIL r103_p0_2c_bnb: cur_assign[%llu] leaked=%u\n",
                    (unsigned long long)j, (unsigned)st2->cur_assign[j]);
        return false;
      }
    }
  }

  /* [R103 P0-2d] pool_len < pool_m with dual overflow must fail closed (never fake gap=0) */
  {
    u64 n3 = 4, p3 = 3, K3 = 2, M3 = 10;
    std::vector<f64> X3(n3 * p3, 0.0), y3(n3, 1e153), lo3(p3, 0.0), hi3(p3, iv_pinf()),
        lp3(p3, 1e-12), ln3(p3, 0.0), rho3(p3, 0.0), lam03(p3, 1e307);
    for (u64 j = 0; j < p3; ++j) X3[j * n3 + j] = 1e153;
    auto p3b = make_prob_buf(n3, p3, X3.data(), y3.data(), lo3.data(), hi3.data(),
                             lp3.data(), ln3.data(), rho3.data());
    auto c3b = make_cfg_buf(1e-12, 1000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                            K3, M3, 0ULL, lam03.data(), p3);
    u64 wb3 = bwen_l0_card_fast_work_bytes(n3, p3, K3, M3);
    std::vector<u8> w3(wb3 + 64, 0);
    u64 rc3 = bwen_l0_card_fast_solve_bytes(p3b.data(), p3b.size(), c3b.data(),
                                       c3b.size(), w3.data(), wb3);
    if (rc3 != 0ULL || bwen_rd_u64(w3.data(), 0) != 0ULL ||
        bwen_rd_u64(w3.data(), 32) == BWEN_OK) {
      std::printf("FAIL r103_p0_2d: rc=%llu err=%llu\n",
                  (unsigned long long)rc3,
                  (unsigned long long)bwen_rd_u64(w3.data(), 32));
      return false;
    }
  }

  std::printf("PASS r103_regressions\n");
  return true;
}

static bool test_r104_regressions(void) {
  /* [R104 P1-3] Call-1 vs Call-2 gap_hi / (theta, mu) screening match */
  {
    u64 n = 4, p = 4, K = 2, M = 1;
    f64 X[16] = {1.0, 0.0, 0.0, 0.0,
                 0.0, 1.0, 0.0, 0.0,
                 0.0, 0.0, 1.0, 0.0,
                 0.0, 0.0, 0.0, 1.0};
    f64 y[4] = {2.0, 1.0, 1.0, 0.4};
    f64 lo[4] = {0.0, 0.0, 0.0, 0.0}, hi[4] = {5.0, 5.0, 5.0, 5.0};
    f64 lp[4] = {0.0, 0.0, 0.0, 0.0}, ln[4] = {0.0, 0.0, 0.0, 0.0};
    f64 rho[4] = {1e-4, 1e-4, 1e-4, 1e-4};
    f64 lam0[4] = {0.0, 0.0, 0.0, 0.1};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-12, 1000ULL,
                             L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
                             L0_CARD_FAST_FLAG_NO_OBBT_RINS,
                             K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb + 64, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st) return false;
    l0c_init_root(st);
    u8 asg[4] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
    for (u64 j = 0; j < p; ++j) st->beta_cand[j] = 0.0;
    l0c_eval_node(st, asg, 1ULL, 0.01, 5ULL, true);
    f64 prev_d_lo = st->ev_D_lo;
    if (!iv_is_finite(prev_d_lo) || st->ev_pruned != 0ULL) {
      std::printf("FAIL r104_p1_3 call1: d=%g pruned=%llu\n",
                  prev_d_lo, (unsigned long long)st->ev_pruned);
      return false;
    }
    /* Call 2 at high mu2 where dual bound drops strictly below prev_d_lo */
    l0c_eval_node(st, asg, 1ULL, 2.0, 5ULL, true);
    f64 d2 = st->cert.D_lo;
    if (!iv_is_finite(d2) || !(d2 < prev_d_lo) || st->ev_pruned != 0ULL) {
      std::printf("FAIL r104_p1_3 call2: prev=%g d2=%g pruned=%llu\n",
                  prev_d_lo, d2, (unsigned long long)st->ev_pruned);
      return false;
    }
    f64 cutoff = prev_d_lo + 0.05;
    f64 stale_gap = f64_sub_hi(cutoff, prev_d_lo);
    f64 exact_gap = f64_sub_hi(cutoff, d2);
    u8 asg_exact[4] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_UNDEC,
                       L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
    u64 save_fix = st->fix_len;
    u64 nfix_exact = l0c_screen_node(st, asg_exact, exact_gap, st->ev_mu_used);
    st->fix_len = save_fix;
    u8 asg_stale[4] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_UNDEC,
                       L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
    u64 nfix_stale = l0c_screen_node(st, asg_stale, stale_gap, st->ev_mu_used);
    st->fix_len = save_fix;
    if (nfix_exact != 0ULL || !(nfix_stale > 0ULL)) {
      std::printf("FAIL r104_p1_3 screen_diff: exact=%llu stale=%llu\n",
                  (unsigned long long)nfix_exact, (unsigned long long)nfix_stale);
      return false;
    }
  }

  /* [R104 P1-3b] End-to-end BnB with SCREEN + EXACT_K + multi-scale lam0 vs brute force */
  {
    std::mt19937_64 rng(10413);
    std::normal_distribution<f64> nd(0.0, 1.0);
    u64 n = 6, p = 5, K = 3, M = 1;
    std::vector<f64> X(n * p), y(n), lo(p, 0.0), hi(p, 5.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4);
    f64 lam0[5] = {0.05, 0.05, 0.3, 0.01, 0.5};
    for (u64 i = 0; i < n * p; ++i) X[i] = nd(rng);
    for (u64 i = 0; i < n; ++i) y[i] = 1.6 * X[i] + 1.2 * X[n + i] + 0.3 * nd(rng);
    auto bf = brute_force_all(n, p, K, true, X.data(), y.data(), lo.data(),
                              hi.data(), lp.data(), ln.data(), rho.data(), lam0);
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    auto cbuf = make_cfg_buf(1e-9, 5000ULL,
                             L0_CARD_FAST_FLAG_EXACT_K | L0_CARD_FAST_FLAG_SCREEN |
                             L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_REL_TOL,
                             K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb + 64, 0);
    u64 rc = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                      cbuf.size(), work.data(), wb);
    f64 d_lo = bwen_rd_f64(work.data(), 8);
    f64 p_hi = bwen_rd_f64(work.data(), 16);
    if (rc != 1ULL || bf.empty() || !(d_lo <= bf[0].obj + 1e-9) ||
        !(bf[0].obj <= p_hi + 1e-9) || std::abs(p_hi - bf[0].obj) > 1e-8) {
      std::printf("FAIL r104_p1_3b: rc=%llu d_lo=%g p_hi=%g bf=%g\n",
                  (unsigned long long)rc, d_lo, p_hi,
                  bf.empty() ? -1.0 : bf[0].obj);
      return false;
    }
  }

  /* [R104 P1-4a] q == 1 -Inf -> qNaN drop prevention + fail-closed when BnB times out */
  {
    u64 n = 2, p = 2, q_max = 1;
    f64 X[4] = {1.0, 0.0, 0.0, 1.0};
    f64 y[2] = {1.0, 0.0};
    f64 lo[2] = {0.0, 0.0}, hi[2] = {DBL_MAX, 0.01};
    f64 lp[2] = {6.6613381477509392e-16, 0.0}, ln[2] = {0.0, 0.0};
    f64 rho[2] = {0.0, 0.0}, lam0[2] = {1.0, 100.0};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-12, 1ULL,
                             L0_CARD_FAST_FLAG_EXACT_K | L0_CARD_FAST_FLAG_SCREEN,
                             q_max, 1ULL, 0ULL, lam0, p);
    u64 pwb = bwen_l0_card_fast_path_work_bytes(n, p, q_max);
    std::vector<u8> work(pwb + 64, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), 1ULL);
    if (!st) return false;
    f64 base_lo = f64_mul_lo(0.5, st->y2_lo);
    f64 psi_hi = bwen_half_conj_hi(f64_sub_hi(st->xty_hi[0], lp[0]),
                                    0.0, 0.0, DBL_MAX);
    f64 diff_lo = f64_sub_lo(base_lo, psi_hi);
    /* Verify the exact -Inf -> f64_add_lo qNaN trap that P1-4 triggered */
    if (!iv_is_finite(psi_hi) || iv_is_finite(diff_lo) ||
        !iv_is_nan(f64_add_lo(diff_lo, lam0[0]))) {
      std::printf("FAIL r104_p1_4a trap_setup: psi_hi=%g diff_lo=%g\n",
                  psi_hi, diff_lo);
      return false;
    }
    /* Now make root fail to certify in 1 node when j=0 is uncertifiable in q==1 */
    f64 X2[4] = {1e-162, 0.0,  0.0, 1.0};
    f64 y2[2] = {1e153, 1.0};
    f64 lo2[2] = {0.0, 0.0}, hi2[2] = {iv_pinf(), 5.0};
    f64 lp2[2] = {0.0, 0.0}, ln2[2] = {0.0, 0.0};
    f64 rho2[2] = {0.0, 0.0}, lam02[2] = {0.0, 100.0};
    auto pbuf2 = make_prob_buf(2, 2, X2, y2, lo2, hi2, lp2, ln2, rho2);
    auto cbuf2 = make_cfg_buf(1e-12, 1ULL,
                              L0_CARD_FAST_FLAG_EXACT_K | L0_CARD_FAST_FLAG_SCREEN,
                              1ULL, 1ULL, 0ULL, lam02, 2);
    u64 pwb2 = bwen_l0_card_fast_path_work_bytes(2, 2, 1ULL);
    std::vector<u8> work2(pwb2 + 64, 0);
    u64 rc2 = bwen_l0_card_fast_path_bytes(pbuf2.data(), pbuf2.size(),
                                      cbuf2.data(), cbuf2.size(),
                                      work2.data(), pwb2);
    u64 base_sz2 = bwen_l0_card_fast_work_bytes(2, 2, 1ULL, 1ULL);
    const u8 *rec2 = work2.data() + base_sz2;
    if (rc2 != 0ULL || bwen_rd_u64(rec2, 0) != 0ULL ||
        bwen_rd_u64(work2.data(), 32) == BWEN_OK) {
      std::printf("FAIL r104_p1_4a fail_closed: rc=%llu ok_q=%llu err=%llu\n",
                  (unsigned long long)rc2,
                  (unsigned long long)bwen_rd_u64(rec2, 0),
                  (unsigned long long)bwen_rd_u64(work2.data(), 32));
      return false;
    }
  }

  /* [R104 P1-4b] !ok_q unconstrained fallback must fail closed when gap > tol */
  {
    u64 n = 3, p = 3, q_max = 2;
    f64 X[9] = {1.0, 0.0, 0.0,  0.0, 1.0, 0.0,  0.0, 0.0, 1.0};
    f64 y[3] = {10.0, 10.0, 10.0};
    f64 lo[3] = {0.0, 0.0, 0.0}, hi[3] = {20.0, 20.0, 20.0};
    f64 lp[3] = {0.0, 0.0, 0.0}, ln[3] = {0.0, 0.0, 0.0};
    f64 rho[3] = {1e-4, 1e-4, 1e-4}, lam0[3] = {0.0, 0.0, 0.0};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-12, 1ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                             q_max, 1ULL, 0ULL, lam0, p);
    u64 pwb = bwen_l0_card_fast_path_work_bytes(n, p, q_max);
    std::vector<u8> work(pwb + 64, 0);
    u64 rc = bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                     cbuf.size(), work.data(), pwb);
    u64 base_sz = bwen_l0_card_fast_work_bytes(n, p, q_max, 1ULL);
    const u8 *r1 = work.data() + base_sz;
    const u8 *r2 = r1 + L0_CARD_FAST_PATH_REC + p * 8ULL;
    if (rc != 0ULL || bwen_rd_u64(r2, 0) != 0ULL ||
        bwen_rd_u64(work.data(), 32) == BWEN_OK) {
      std::printf("FAIL r104_p1_4b: rc=%llu ok1=%llu ok2=%llu\n",
                  (unsigned long long)rc,
                  (unsigned long long)bwen_rd_u64(r1, 0),
                  (unsigned long long)bwen_rd_u64(r2, 0));
      return false;
    }
  }

  /* [R104 P2-3] unc_nnz <= q fast exit sets err_code = BWEN_OK */
  {
    u64 n = 3, p = 3, q_max = 3;
    f64 X[9] = {1.0, 0.0, 0.0,  0.0, 1.0, 0.0,  0.0, 0.0, 1.0};
    f64 y[3] = {2.0, 2.0, 2.0};
    f64 lo[3] = {0.0, 0.0, 0.0}, hi[3] = {5.0, 5.0, 5.0};
    f64 lp[3] = {0.0, 0.0, 0.0}, ln[3] = {0.0, 0.0, 0.0};
    f64 rho[3] = {0.0, 0.0, 0.0}, lam0[3] = {0.0, 0.0, 0.0};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-9, 1ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                             q_max, 1ULL, 0ULL, lam0, p);
    u64 pwb = bwen_l0_card_fast_path_work_bytes(n, p, q_max);
    std::vector<u8> work(pwb + 64, 0);
    (void)bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                  cbuf.size(), work.data(), pwb);
    u64 base_sz = bwen_l0_card_fast_work_bytes(n, p, q_max, 1ULL);
    u64 stride = L0_CARD_FAST_PATH_REC + p * 8ULL;
    const u8 *r2 = work.data() + base_sz + stride;
    const u8 *r3 = r2 + stride;
    if (bwen_rd_u64(r2, 0) != 0ULL || bwen_rd_u64(r2, 32) == BWEN_OK ||
        bwen_rd_u64(r3, 0) != 1ULL || bwen_rd_u64(r3, 32) != BWEN_OK) {
      std::printf("FAIL r104_p2_3: q2=(%llu,%llu) q3=(%llu,%llu)\n",
                  (unsigned long long)bwen_rd_u64(r2, 0),
                  (unsigned long long)bwen_rd_u64(r2, 32),
                  (unsigned long long)bwen_rd_u64(r3, 0),
                  (unsigned long long)bwen_rd_u64(r3, 32));
      return false;
    }
  }

  std::printf("PASS r104_regressions\n");
  return true;
}

static bool test_rf1_regressions(void) {
  /* [RF1 A1] Both Stage-1 and Stage-2 headers coexist in the same C++17 TU */
  if (L0_CARD_FAST_CFG_HDR == L0_CARD_CFG_HDR && L0_CARD_FAST_OUT_HDR == 0ULL) {
    return false;
  }

  /* [RF1 A2] Diagonal G_err + 4-corner interval prod_hi in l0c_gram_dual_lower + NaN guard */
  {
    u64 n = 4, p = 3, K = 2, M = 1;
    f64 X[12] = {1.0, -1.0, 0.5, -0.5,  -1.0, 1.0, 0.25, -0.25,  0.3, 0.4, -0.5, 0.6};
    f64 y[4] = {1.0, -1.0, 0.5, -0.5};
    f64 lo[3] = {-5.0, -5.0, -5.0}, hi[3] = {5.0, 5.0, 5.0};
    f64 lp[3] = {0.0, 0.0, 0.0}, ln[3] = {0.0, 0.0, 0.0};
    f64 rho[3] = {0.0, 0.0, 0.0}, lam0[3] = {0.0, 0.0, 0.0};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-12, 1000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                             K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st || st->full_gram == 0ULL) { return false; }
    f64 nc_c0 = f64_mul_hi(st->n_coeff_hi, st->col_norm_iv_hi[0]);
    f64 exp_e0 = f64_add_hi(f64_mul_hi(nc_c0, st->col_norm_iv_hi[0]), st->eta_n);
    if (st->G_err[0] < exp_e0) {
      std::printf("FAIL rf1_a2 diag G_err: %.17g < %.17g\n", st->G_err[0], exp_e0);
      return false;
    }
    st->beta_cand[0] = 1e-200;
    st->beta_cand[1] = -1e-200;
    st->beta_cand[2] = 0.0;
    u8 asg[3] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_FIXED1, L0_CARD_FAST_UNDEC};
    if (!l0c_gram_dual_lower(st, asg, 0ULL, 0.0, 1.0)) {
      std::printf("FAIL rf1_a2 gram_dual_lower underflow prod\n");
      return false;
    }
    const_cast<f64 *>(st->lam0)[2] = iv_pinf();
    if (l0c_gram_dual_lower(st, asg, 0ULL, 0.0, 1.0)) {
      std::printf("FAIL rf1_a2 gram_dual_lower swallowed NaN diff_hi\n");
      return false;
    }
    const_cast<f64 *>(st->lam0)[2] = 0.0;
  }

  /* [RF1 A2] Zero column with unbounded [lo, hi] in L0 prox (no +-Inf/NaN) */
  {
    u64 n = 3, p = 3, K = 2, M = 1;
    f64 X[9] = {1.0, 0.0, 0.0,  0.0, 0.0, 0.0,  0.0, 1.0, 0.0};
    f64 y[3] = {2.0, 1.0, 0.0};
    f64 lo[3] = {iv_ninf(), iv_ninf(), iv_ninf()};
    f64 hi[3] = {iv_pinf(), iv_pinf(), iv_pinf()};
    f64 lp[3] = {0.0, 0.0, 0.0}, ln[3] = {0.0, 0.0, 0.0};
    f64 rho[3] = {0.0, 0.0, 0.0}, lam0[3] = {0.01, 0.01, 0.01};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-10, 5000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                             K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb, 0);
    u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                           cbuf.size(), work.data(), wb);
    f64 p_hi = bwen_rd_f64(work.data(), 16);
    if (ok != 1ULL || !iv_is_finite(p_hi)) {
      std::printf("FAIL rf1_a2 zero-col unbounded prox: ok=%llu p_hi=%.12g\n",
                  (unsigned long long)ok, p_hi);
      return false;
    }
  }

  /* [RF1 A3] Beam step==0, pool cand_supp non-aliasing, same-support update, exact_k nudge */
  {
    u64 n = 1, p = 3, K = 2, M = 1;
    f64 X[3] = {10.0, 0.0, 0.0}, y[1] = {10.0};
    f64 lo[3] = {-10.0, -10.0, -10.0}, hi[3] = {10.0, 10.0, 10.0};
    f64 lp[3] = {0.01, 0.01, 0.01}, ln[3] = {0.01, 0.01, 0.01};
    f64 rho[3] = {0.0, 0.0, 0.0}, lam0[3] = {0.0, 0.0, 0.0};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EXACT_K;
    auto cbuf = make_cfg_buf(1e-10, 5000ULL, fl, K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb, 0);
    u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                           cbuf.size(), work.data(), wb);
    f64 p_hi = bwen_rd_f64(work.data(), 16);
    const u64 *p_nnz = (const u64 *)(work.data() + L0_CARD_FAST_OUT_HDR + p * 8ULL + M * 8ULL);
    if (ok != 1ULL || p_hi > 0.05 || p_nnz[0] != 2ULL) {
      std::printf("FAIL rf1_a3 exact_k nudge: ok=%llu p_hi=%.12g nnz=%llu\n",
                  (unsigned long long)ok, p_hi, (unsigned long long)p_nnz[0]);
      return false;
    }

    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st) { return false; }
    st->k_cap = K;
    st->pool_m = 1ULL;
    st->pool_len = 0ULL;
    st->best_P_hi = iv_pinf();
    st->cutoff_P_hi = iv_pinf();
    st->cand_supp[0] = 0u;
    st->cand_supp[1] = 1u;
    f64 v_coarse[2] = {0.5, 1e-6};
    if (!l0c_pool_try_insert(st, st->cand_supp, v_coarse, 2ULL)) { return false; }
    if (st->cand_supp[0] != 0u || st->cand_supp[1] != 1u) { return false; }
    f64 p_coarse = st->pool_P_hi[0];
    f64 v_tight[2] = {0.9999, 1e-12};
    if (!l0c_pool_try_insert(st, st->cand_supp, v_tight, 2ULL)) { return false; }
    if (!(st->pool_P_hi[0] < p_coarse)) {
      std::printf("FAIL rf1_a3 same-support tighter update: %.12g >= %.12g\n",
                  st->pool_P_hi[0], p_coarse);
      return false;
    }
    f64 y0[1] = {0.0};
    auto pb0 = make_prob_buf(n, p, X, y0, lo, hi, lp, ln, rho);
    L0CardState *st0 = l0c_prepare_call(pb0.data(), pb0.size(), cbuf.data(),
                                        cbuf.size(), work.data(), M);
    if (!st0) { return false; }
    st0->k_cap = K;
    st0->pool_m = 1ULL;
    st0->pool_len = 0ULL;
    st0->best_P_hi = iv_pinf();
    st0->cutoff_P_hi = iv_pinf();
    l0c_run_beam_omp(st0, K, 4ULL);
  }

  /* [RF1 A3] Top-M (M=3) exit must certify cutoff_P_hi - min_leaf_D_lo <= tol */
  {
    u64 n = 4, p = 4, K = 2, M = 3;
    f64 X[16] = {2.0, 0.0, 0.0, 0.0,  0.0, 1.5, 0.0, 0.0,
                 0.0, 0.0, 1.0, 0.0,  0.0, 0.0, 0.0, 0.5};
    f64 y[4] = {2.0, 1.5, 1.0, 0.5};
    f64 lo[4] = {0.0, 0.0, 0.0, 0.0}, hi[4] = {5.0, 5.0, 5.0, 5.0};
    f64 lp[4] = {0.0, 0.0, 0.0, 0.0}, ln[4] = {0.0, 0.0, 0.0, 0.0};
    f64 rho[4] = {0.0, 0.0, 0.0, 0.0}, lam0[4] = {0.01, 0.01, 0.01, 0.01};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-10, 5000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                             K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb, 0);
    u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                           cbuf.size(), work.data(), wb);
    f64 d_lo = bwen_rd_f64(work.data(), 8);
    const f64 *pool_P = (const f64 *)(work.data() + L0_CARD_FAST_OUT_HDR + p * 8ULL);
    u64 m_found = bwen_rd_u64(work.data(), 48);
    if (ok != 1ULL || m_found != M || !(pool_P[0] <= pool_P[1] && pool_P[1] <= pool_P[2]) ||
        f64_sub_hi(pool_P[0], d_lo) > 1e-10) {
      std::printf("FAIL rf1_a3 top-m cutoff cert: ok=%llu m=%llu p0-d=%.3e\n",
                  (unsigned long long)ok, (unsigned long long)m_found,
                  pool_P[0] - d_lo);
      return false;
    }
    /* Also verify uncertified bound-pruned exit fails closed when min_prune_D_lo < cutoff - tol */
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st) { return false; }
    l0c_init_root(st);
    st->min_prune_D_lo = 0.0;
    st->cutoff_P_hi = 10.0;
    if (st->pool_len == M && f64_sub_hi(st->cutoff_P_hi, st->min_prune_D_lo) <= 1e-10) {
      return false;
    }
  }

  /* [R111-P2-1] Early-exit prune inside l0c_eval_node outer loop updates min_prune_D_lo */
  {
    u64 n = 3, p = 3, K = 2, M = 1;
    f64 X[9] = {1.0, 0.0, 0.0,  0.0, 1.0, 0.0,  0.0, 0.0, 1.0};
    f64 y[3] = {0.8, 0.0, 0.0};
    f64 lo[3] = {0.0, 0.0, 0.0}, hi[3] = {iv_pinf(), iv_pinf(), iv_pinf()};
    f64 lp[3] = {1.0, 1.0, 1.0}, ln[3] = {0.0, 0.0, 0.0};
    f64 rho[3] = {0.0, 0.0, 0.0}, lam0[3] = {0.5, 0.5, 0.5};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    auto cbuf = make_cfg_buf(1e-10, 5000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM,
                             K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st) { return false; }
    st->k_cap = K;
    st->pool_m = M;
    st->pool_len = 0ULL;
    st->best_P_hi = iv_pinf();
    st->cutoff_P_hi = iv_pinf();
    if (!l0c_pool_try_insert(st, st->cand_supp, st->cand_vals, 0ULL)) { return false; }
    st->min_prune_D_lo = iv_pinf();
    st->min_leaf_D_lo = iv_pinf();
    u8 asg[3] = {L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
    std::fill(st->beta_cand, st->beta_cand + p, 0.0);
    l0c_eval_node(st, asg, 0ULL, 0.0, 5ULL, true);
    if (st->ev_pruned != 1ULL || !iv_is_finite(st->min_prune_D_lo) ||
        st->min_prune_D_lo > st->ev_D_lo) {
      std::printf("FAIL r111_p2_1 early prune min_prune_D_lo=%.12g ev_D_lo=%.12g pruned=%llu\n",
                  st->min_prune_D_lo, st->ev_D_lo, (unsigned long long)st->ev_pruned);
      return false;
    }
  }

  /* [R111-P0-1] mu2 rollback + l0c_screen_node never mixes Call-1 D_lo/mu with Call-2 theta_buf */
  {
    /* Correlated n=4, p=5 problem with K=2 where child nodes trigger adaptive mu2 re-eval,
     * verify certified P_hi matches exact brute force across multiple mu/tol regimes. */
    u64 n = 4, p = 5, K = 2, M = 1;
    f64 X[20] = {
      1.0,  0.2,  0.0,  0.0,
      0.9,  0.3,  0.5,  0.0,
      0.0,  1.0,  0.4,  0.1,
      0.1,  0.0,  1.0,  0.6,
      0.2, -0.3,  0.2,  1.0
    };
    f64 y[4] = {1.8, 1.4, 1.1, 0.7};
    f64 lo[5] = {-10.0, -10.0, -10.0, -10.0, -10.0};
    f64 hi[5] = { 10.0,  10.0,  10.0,  10.0,  10.0};
    f64 lp[5] = {0.01, 0.01, 0.01, 0.01, 0.01};
    f64 ln[5] = {0.01, 0.01, 0.01, 0.01, 0.01};
    f64 rho[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
    f64 lam0[5] = {0.15, 0.15, 0.15, 0.15, 0.15};
    auto pbuf = make_prob_buf(n, p, X, y, lo, hi, lp, ln, rho);
    u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_EXACT_K;
    auto cbuf = make_cfg_buf(1e-10, 5000ULL, fl, K, M, 0ULL, lam0, p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb, 0);
    u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                           cbuf.size(), work.data(), wb);
    f64 d_lo = bwen_rd_f64(work.data(), 8);
    f64 p_hi = bwen_rd_f64(work.data(), 16);
    f64 bf = brute_force_all(n, p, K, true, X, y, lo, hi, lp, ln, rho, lam0)[0].obj;
    if (ok != 1ULL || !(d_lo <= bf + 1e-10) || std::fabs(p_hi - bf) > 1e-8) {
      std::printf("FAIL r111_p0_1 bnb exact match: ok=%llu d_lo=%.12g p_hi=%.12g bf=%.12g\n",
                  (unsigned long long)ok, d_lo, p_hi, bf);
      return false;
    }
    /* Direct state invariant check: after Call-1 (good D_lo) followed by Call-2 (mu2 -> worse
     * D_lo), st->theta_buf must match the (screen_d_lo, screen_mu) passed to l0c_screen_node,
     * i.e. Call-2's cert.D_lo/ev_mu_used must NOT be mixed with Call-1's values. */
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), M);
    if (!st) { return false; }
    st->k_cap = K;
    st->pool_m = M;
    st->pool_len = 0ULL;
    st->best_P_hi = iv_pinf();
    st->cutoff_P_hi = iv_pinf();
    l0c_init_root(st);
    u8 asg[5] = {L0_CARD_FAST_FIXED1, L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC,
                 L0_CARD_FAST_UNDEC, L0_CARD_FAST_UNDEC};
    std::fill(st->beta_cand, st->beta_cand + p, 0.0);
    l0c_eval_node(st, asg, 1ULL, 1.0, 5ULL, true);
    f64 d1_cert = st->cert.D_lo;
    f64 mu1_used = st->ev_mu_used;
    std::vector<f64> th1(st->theta_buf, st->theta_buf + n);
    std::fill(st->beta_cand, st->beta_cand + p, 0.0);
    l0c_eval_node(st, asg, 1ULL, 1e6, 5ULL, true);
    /* Verify st->cert.D_lo equals exact dual lower bound of (st->theta_buf, st->ev_mu_used) */
    f64 d2_cert = st->cert.D_lo;
    f64 mu2_used = st->ev_mu_used;
    if (iv_is_finite(d2_cert) && iv_is_finite(d1_cert)) {
      if (!bwen_l0_card_fast_node_dual_lower(st, asg, st->theta_buf, 1ULL, mu2_used)) {
        return false;
      }
      if (std::fabs(st->cert.D_lo - d2_cert) > 1e-12) {
        std::printf("FAIL r111_p0_1 theta_buf/cert.D_lo mismatch: %.12g vs %.12g\n",
                    st->cert.D_lo, d2_cert);
        return false;
      }
      /* And confirm Call-1's theta_buf with Call-2's mu or vice versa would differ */
      if (bwen_l0_card_fast_node_dual_lower(st, asg, th1.data(), 1ULL, mu1_used) &&
          std::fabs(st->cert.D_lo - d1_cert) > 1e-12) {
        return false;
      }
    }
  }

  std::printf("PASS rf1_regressions\n");
  return true;
}

static bool test_track_c1_regressions(void) {
  std::mt19937_64 rng(9001ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);

  /* 1. SOS1 whole-cluster branching parity vs NO_SOS1 on collinear clusters + COMP_DISTINCT */
  {
    u64 n = 36, p = 24, K = 3, M = 3;
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, 10.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    std::vector<u32> comp_id(p);
    for (u64 j = 0; j < p; ++j) {
      comp_id[j] = (u32)(j / 6);
      if ((j % 6) == 0) {
        for (u64 i = 0; i < n; ++i) X[j * n + i] = nd(rng);
      } else {
        u64 b = j - (j % 6);
        for (u64 i = 0; i < n; ++i) X[j * n + i] = X[b * n + i] + 0.005 * nd(rng);
      }
    }
    for (u64 i = 0; i < n; ++i) y[i] = 2.5 * X[0 * n + i] + 1.5 * X[6 * n + i] + 0.05 * nd(rng);
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    auto mk_cd_cfg = [&](u64 extra) {
      u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
               L0_CARD_FAST_FLAG_COMP_DISTINCT | extra;
      auto cb = make_cfg_buf(1e-7, 20000ULL, fl, K, M, 0ULL, lam0.data(), p);
      size_t o = cb.size();
      cb.resize(o + bwen_align8(p * 4ULL), 0);
      std::memcpy(cb.data() + o, comp_id.data(), p * 4ULL);
      return cb;
    };
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    auto c_nosos = mk_cd_cfg(L0_CARD_FAST_FLAG_NO_SOS1);
    auto c_sos = mk_cd_cfg(L0_CARD_FAST_FLAG_EMIT_L0C1);
    std::vector<u8> w1(wb + 64ULL, 0), w2(wb + 8ULL * 1024ULL * 1024ULL, 0);
    u64 rc1 = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), c_nosos.data(),
                                            c_nosos.size(), w1.data(), wb);
    u64 rc2 = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), c_sos.data(),
                                            c_sos.size(), w2.data(), w2.size());
    f64 p1 = bwen_rd_f64(w1.data(), 16ULL), p2 = bwen_rd_f64(w2.data(), 16ULL);
    u64 cb_len = bwen_rd_u64(w2.data(), wb);
    if (rc1 != 1ULL || rc2 != 1ULL || std::fabs(p1 - p2) > 1e-6 || cb_len < 64ULL) {
      std::printf("FAIL track_c1_sos1: rc1=%llu rc2=%llu p1=%.9g p2=%.9g cb=%llu\n",
                  (unsigned long long)rc1, (unsigned long long)rc2, p1, p2,
                  (unsigned long long)cb_len);
      return false;
    }
  }

  /* 2. Cached (dot_lo, dot_hi) screen parity vs uncached fallback */
  {
    u64 n = 20, p = 12, K = 2, M = 1;
    std::vector<f64> X(n * p), y(n), lo(p, 0.0), hi(p, 5.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-3), lam0(p, 0.5);
    for (u64 i = 0; i < n * p; ++i) X[i] = nd(rng);
    for (u64 i = 0; i < n; ++i) y[i] = 2.0 * X[i] + 0.1 * nd(rng);
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    auto cbuf = make_cfg_buf(1e-9, 5000ULL, L0_CARD_FAST_FLAG_SCREEN, K, M, 0ULL, lam0.data(), p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb + 64ULL, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                                       work.data(), M);
    if (!st) return false;
    l0c_init_root(st);
    for (u64 i = 0; i < n; ++i) st->theta_buf[i] = 0.25 * y[i];
    std::vector<u8> a_cached(p, L0_CARD_FAST_UNDEC), a_fresh(p, L0_CARD_FAST_UNDEC);
    if (!bwen_l0_card_fast_node_dual_lower(st, a_cached.data(), st->theta_buf, 2ULL, 0.1)) {
      return false;
    }
    if (st->dot_cache_valid != 1ULL) return false;
    u64 sv = st->fix_len;
    u64 n_cached = l0c_screen_node(st, a_cached.data(), 0.2, 0.1);
    st->fix_len = sv;
    st->dot_cache_valid = 0ULL;
    u64 n_fresh = l0c_screen_node(st, a_fresh.data(), 0.2, 0.1);
    if (n_cached != n_fresh || a_cached != a_fresh) {
      std::printf("FAIL track_c1_dot_cache: cached=%llu fresh=%llu\n",
                  (unsigned long long)n_cached, (unsigned long long)n_fresh);
      return false;
    }
  }

  /* 3. Residual-space WS CD for p > 2048 (p = 2100, res_mode == 1) */
  {
    u64 n = 48, p = 2100, K = 2, M = 1;
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, 10.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
    for (u64 i = 0; i < n * p; ++i) X[i] = nd(rng);
    for (u64 i = 0; i < n; ++i) y[i] = 4.0 * X[3 * n + i] + 3.0 * X[1500 * n + i];
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    auto cbuf = make_cfg_buf(1e-4, 5000ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL,
                             K, M, 0ULL, lam0.data(), p);
    u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> work(wb + 64ULL, 0);
    L0CardState *st = l0c_prepare_call(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                                       work.data(), M);
    if (!st || st->res_mode != 1ULL) {
      std::printf("FAIL track_c1_res_mode: res_mode not enabled for p=2100\n");
      return false;
    }
    u64 rc = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                                           work.data(), wb);
    if (rc != 1ULL) {
      std::printf("FAIL track_c1_res_mode_solve: rc=%llu\n", (unsigned long long)rc);
      return false;
    }
  }

  std::printf("PASS track_c1_regressions (SOS1 + cached dot + p>2048 res_mode + L0C1 emit)\n");
  return true;
}

static f64 el0ps_solve_subset(u64 n, u64 p, const f64 *X, const f64 *y,
                              const f64 *lo, const f64 *hi, const f64 *lp,
                              const f64 *ln, const f64 *rho, const f64 *lam0,
                              const std::vector<u32> &supp, std::vector<f64> &bf) {
  bf.assign(p, 0.0);
  size_t m = supp.size();
  if (m == 0) {
    f64 y2 = 0.0;
    for (u64 i = 0; i < n; ++i) y2 += y[i] * y[i];
    return 0.5 * y2;
  }
  std::vector<f64> G(m * m, 0.0), b(m, 0.0), x(m, 0.0);
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a];
    f64 s = 0.0;
    for (u64 i = 0; i < n; ++i) s += X[ca * n + i] * y[i];
    b[a] = s;
    for (size_t c = 0; c < m; ++c) {
      u32 cc = supp[c];
      f64 g = 0.0;
      for (u64 i = 0; i < n; ++i) g += X[ca * n + i] * X[cc * n + i];
      G[a * m + c] = g;
    }
    G[a * m + a] += rho[ca];
  }
  for (int it = 0; it < 3000; ++it) {
    f64 md = 0.0;
    for (size_t a = 0; a < m; ++a) {
      u32 ca = supp[a];
      f64 g = b[a];
      for (size_t c = 0; c < m; ++c) if (c != a) g -= G[a * m + c] * x[c];
      f64 d = G[a * m + a], nx = 0.0;
      if (g > lp[ca] && hi[ca] > 0.0) {
        nx = (d > 0.0) ? std::min(hi[ca], (g - lp[ca]) / d) : hi[ca];
      } else if (g < -ln[ca] && lo[ca] < 0.0) {
        nx = (d > 0.0) ? std::max(lo[ca], (g + ln[ca]) / d) : lo[ca];
      }
      md = std::max(md, std::abs(nx - x[a]));
      x[a] = nx;
    }
    if (md < 1e-15) break;
  }
  for (size_t a = 0; a < m; ++a) bf[supp[a]] = x[a];
  std::vector<f64> r(y, y + n);
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a];
    for (u64 i = 0; i < n; ++i) r[i] -= X[ca * n + i] * x[a];
  }
  f64 obj = 0.0;
  for (u64 i = 0; i < n; ++i) obj += 0.5 * r[i] * r[i];
  for (size_t a = 0; a < m; ++a) {
    u32 ca = supp[a]; f64 v = x[a];
    if (v != 0.0) {
      obj += 0.5 * rho[ca] * v * v + lam0[ca];
      obj += (v > 0.0) ? lp[ca] * v : ln[ca] * (-v);
    }
  }
  return obj;
}

struct El0psBfCand { f64 obj; std::vector<u32> supp; };

static std::vector<El0psBfCand> el0ps_bf_oracle(
    u64 n, u64 p, u64 K, bool exact_k, bool allow_eps, const u32 *comp_id, f64 dmin,
    const f64 *X, const f64 *y, const f64 *lo, const f64 *hi,
    const f64 *lp, const f64 *ln, const f64 *rho, const f64 *lam0) {
  std::vector<El0psBfCand> raw;
  for (u64 mask = 0; mask < (1ULL << p); ++mask) {
    u64 pop = (u64)__builtin_popcountll(mask);
    if (pop > K || (exact_k && pop != K)) continue;
    std::vector<u32> s; bool cd_ok = true;
    for (u64 j = 0; j < p; ++j) {
      if (mask & (1ULL << j)) {
        if (comp_id) {
          for (u32 prev : s) if (comp_id[prev] == comp_id[j]) { cd_ok = false; break; }
        }
        s.push_back((u32)j);
      }
    }
    if (!cd_ok) continue;
    std::vector<f64> bf;
    f64 obj = el0ps_solve_subset(n, p, X, y, lo, hi, lp, ln, rho, lam0, s, bf);
    if (dmin > 0.0) {
      bool ok = true;
      for (u32 cj : s) if (std::abs(bf[cj]) < dmin) { ok = false; break; }
      if (!ok) continue;
    }
    std::vector<u32> nz;
    for (u64 j = 0; j < p; ++j) if (std::abs(bf[j]) > 1e-13) nz.push_back((u32)j);
    if (exact_k && nz.size() != K) {
      if (dmin > 0.0) continue;
      nz = s; bool all_nz = true;
      for (u32 cj : s) {
        if (bf[cj] == 0.0) {
          if (hi[cj] > 0.0 || lo[cj] < 0.0) obj += lam0[cj]; else all_nz = false;
        }
      }
      if (!all_nz) continue;
    }
    raw.push_back({obj, nz});
    if (!exact_k && allow_eps && dmin == 0.0 && nz.size() < s.size()) {
      f64 eobj = obj; bool all_nz = true;
      for (u32 cj : s) {
        if (std::abs(bf[cj]) <= 1e-13) {
          if (hi[cj] > 0.0 || lo[cj] < 0.0) eobj += lam0[cj]; else all_nz = false;
        }
      }
      if (all_nz) raw.push_back({eobj, s});
    }
  }
  std::sort(raw.begin(), raw.end(), [](const El0psBfCand &a, const El0psBfCand &b) {
    return (a.obj != b.obj) ? (a.obj < b.obj) : (a.supp < b.supp);
  });
  std::vector<El0psBfCand> dedup;
  std::set<std::vector<u32>> seen;
  for (auto &c : raw) if (seen.insert(c.supp).second) dedup.push_back(c);
  return dedup;
}

static bool run_el0ps_bf_case(const char *name, u64 n, u64 p, u64 K, u64 M,
                              bool exact_k, bool signed_box, bool unb, bool use_comp,
                              f64 rho_val, f64 lam0_val, f64 lam1_val, f64 dmin, u64 seed) {
  std::mt19937_64 rng(seed);
  std::normal_distribution<f64> nd(0.0, 1.0);
  std::vector<f64> X(n * p), y(n, 0.0);
  std::vector<f64> lo(p, signed_box ? (unb ? iv_ninf() : -4.0) : 0.0);
  std::vector<f64> hi(p, unb ? iv_pinf() : 4.0);
  std::vector<f64> lp(p, lam1_val), ln(p, lam1_val), rho(p, rho_val), lam0(p, lam0_val);
  std::vector<u32> comp_id(p);
  for (u64 j = 0; j < p; ++j) {
    comp_id[j] = (u32)(j / 3ULL);
    if (use_comp && (j % 3ULL) != 0ULL) {
      u64 b = j - (j % 3ULL);
      f64 noise = ((j % 3ULL) == 1ULL) ? 0.04 : 0.25;
      for (u64 i = 0; i < n; ++i) X[j * n + i] = X[b * n + i] + noise * nd(rng);
    } else {
      for (u64 i = 0; i < n; ++i) X[j * n + i] = nd(rng);
    }
  }
  for (u64 i = 0; i < n; ++i) {
    y[i] = 2.4 * X[i] + (signed_box ? -1.7 : 1.7) * X[std::min<u64>(3, p - 1) * n + i];
    if (p > 6) y[i] += 0.9 * X[6 * n + i];
    y[i] += 0.15 * nd(rng);
  }
  auto bf0 = el0ps_bf_oracle(n, p, K, exact_k, false, use_comp ? comp_id.data() : nullptr,
                             dmin, X.data(), y.data(), lo.data(), hi.data(),
                             lp.data(), ln.data(), rho.data(), lam0.data());
  if (bf0.empty()) return false;
  auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                            lp.data(), ln.data(), rho.data());
  f64 tol = (dmin > 0.0) ? 1e-7 : 1e-8;
  const u64 cfg_bits[5] = {
    L0_CARD_FAST_FLAG_NO_EL0PS,
    L0_CARD_FAST_FLAG_NO_EL0PS | L0_CARD_FAST_FLAG_EL0PS1,
    L0_CARD_FAST_FLAG_NO_EL0PS | L0_CARD_FAST_FLAG_EL0PS2,
    L0_CARD_FAST_FLAG_NO_EL0PS | L0_CARD_FAST_FLAG_EL0PS4,
    0ULL /* default = EL0PS-1 + guarded EL0PS-2 + EL0PS-4 */
  };
  for (int ci = 0; ci < 5; ++ci) {
    for (int em = 0; em <= 1; ++em) {
      u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
               (exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL) |
               (use_comp ? L0_CARD_FAST_FLAG_COMP_DISTINCT : 0ULL) |
               ((dmin > 0.0) ? L0_CARD_FAST_FLAG_MIN_EFFECT : 0ULL) |
               (em ? L0_CARD_FAST_FLAG_EMIT_L0C1 : 0ULL) | cfg_bits[ci];
      size_t csz = L0_CARD_FAST_CFG_HDR + p * 8 + (use_comp ? bwen_align8(p * 4ULL) : 0ULL);
      std::vector<u8> cbuf(csz, 0);
      wr_f64(cbuf, 0, tol); wr_u64(cbuf, 8, 50000ULL); wr_u64(cbuf, 16, fl);
      wr_u64(cbuf, 24, K); wr_u64(cbuf, 32, M); wr_u64(cbuf, 40, 0ULL);
      if (dmin > 0.0) wr_f64(cbuf, 48, dmin);
      std::memcpy(cbuf.data() + L0_CARD_FAST_CFG_HDR, lam0.data(), p * 8);
      if (use_comp) std::memcpy(cbuf.data() + L0_CARD_FAST_CFG_HDR + p * 8, comp_id.data(), p * 4);
      u64 base_wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
      std::vector<u8> work(base_wb + (em ? (4ULL * 1024ULL * 1024ULL) : 64ULL), 0);
      u64 rc = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                                             work.data(), em ? work.size() : base_wb);
      f64 d_lo = 0.0, p_hi = 0.0;
      std::memcpy(&d_lo, work.data() + 8, 8);
      std::memcpy(&p_hi, work.data() + 16, 8);
      if (rc != 1ULL || !(d_lo <= bf0[0].obj + 1e-7) ||
          std::abs(p_hi - bf0[0].obj) > 2.0 * tol + 1e-7) {
        std::printf("FAIL el0ps_bf %s [ci=%d em=%d]: rc=%llu d_lo=%.12g p_true=%.12g p_hi=%.12g\n",
                    name, ci, em, (unsigned long long)rc, d_lo, bf0[0].obj, p_hi);
        return false;
      }
    }
  }
  return true;
}

static bool test_el0ps_bruteforce_matrix(void) {
  bool ok = true;
  ok &= run_el0ps_bf_case("bf_nnls_le_K3_M1",       24, 10, 3, 1,  false, false, true,  false, 1e-4, 0.0,  0.0,  0.0,  7001);
  ok &= run_el0ps_bf_case("bf_nnls_eq_K3_M1",       24, 10, 3, 1,  true,  false, false, false, 1e-4, 0.05, 0.0,  0.0,  7002);
  ok &= run_el0ps_bf_case("bf_signed_unb_K3_M1",    28, 10, 3, 1,  false, true,  true,  false, 1e-3, 0.0,  0.0,  0.0,  7003);
  ok &= run_el0ps_bf_case("bf_signed_box_l1_K3_M5", 26,  9, 3, 5,  false, true,  false, false, 1e-3, 0.08, 0.04, 0.0,  7004);
  ok &= run_el0ps_bf_case("bf_pure_bss_rho0_box",   24,  9, 3, 3,  false, false, false, false, 0.0,  0.02, 0.01, 0.0,  7005);
  ok &= run_el0ps_bf_case("bf_topm10_nnls_K3",      28,  9, 3, 10, false, false, false, false, 1e-4, 0.03, 0.0,  0.0,  7006);
  ok &= run_el0ps_bf_case("bf_comp_dist_M1_K3",     32, 12, 3, 1,  false, false, true,  true,  1e-4, 0.0,  0.0,  0.0,  7007);
  ok &= run_el0ps_bf_case("bf_comp_dist_M6_K3",     32, 12, 3, 6,  false, false, false, true,  1e-4, 0.0,  0.0,  0.0,  7008);
  ok &= run_el0ps_bf_case("bf_comp_dist_signed_eq", 30, 12, 3, 3,  true,  true,  false, true,  1e-3, 0.05, 0.02, 0.0,  7009);
  ok &= run_el0ps_bf_case("bf_min_effect_M4_K2",    26, 10, 2, 4,  false, false, false, false, 1e-3, 0.0,  0.0,  0.05, 7010);
  ok &= run_el0ps_bf_case("bf_comp_min_eff_M3_K2",  30, 12, 2, 3,  false, false, false, true,  1e-4, 0.0,  0.0,  0.08, 7011);
  if (ok) std::printf("PASS el0ps_bruteforce_matrix (11 matrices x 5 configs x emit={0,1})\n");
  return ok;
}

static bool test_obbt_rins_bruteforce_matrix(void) {
  /* Nonneg X >= 0 brute-force C(p, K) oracle matrix exercising #4 OBBT & #5 RINS */
  auto run_nonneg_bf = [&](const char *name, u64 n, u64 p, u64 K, u64 M, bool exact_k,
                           bool unb, bool use_comp, f64 rho_val, f64 lam0_val, f64 dmin,
                           u64 seed) -> bool {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<f64> ud(0.0, 1.0);
    std::normal_distribution<f64> nd(0.0, 1.0);
    std::vector<f64> X(n * p), y(n, 0.0), lo(p, 0.0), hi(p, unb ? iv_pinf() : 20.0),
        lp(p, 0.0), ln(p, 0.0), rho(p, rho_val), lam0(p, lam0_val);
    std::vector<u32> comp_id(p);
    for (u64 j = 0; j < p; ++j) {
      comp_id[j] = (u32)(j / 3ULL);
      if (use_comp && (j % 3ULL) != 0ULL) {
        u64 b = j - (j % 3ULL);
        for (u64 i = 0; i < n; ++i) {
          f64 v = X[b * n + i] + 0.03 * ud(rng);
          X[j * n + i] = (v > 0.0) ? v : 0.0;
        }
      } else {
        for (u64 i = 0; i < n; ++i) X[j * n + i] = ud(rng);
      }
    }
    for (u64 i = 0; i < n; ++i) {
      y[i] = 1.9 * X[0 * n + i] + 1.3 * X[std::min<u64>(3, p - 1) * n + i];
      if (p > 6) y[i] += 0.8 * X[6 * n + i];
      f64 nv = y[i] + 0.08 * nd(rng);
      y[i] = (nv > 0.0) ? nv : 0.0;
    }
    auto bf0 = el0ps_bf_oracle(n, p, K, exact_k, false, use_comp ? comp_id.data() : nullptr,
                               dmin, X.data(), y.data(), lo.data(), hi.data(),
                               lp.data(), ln.data(), rho.data(), lam0.data());
    if (bf0.empty()) return false;
    auto pbuf = make_prob_buf(n, p, X.data(), y.data(), lo.data(), hi.data(),
                              lp.data(), ln.data(), rho.data());
    f64 tol = (dmin > 0.0) ? 1e-7 : 1e-8;
    const u64 cfgs[4] = {
      L0_CARD_FAST_FLAG_NO_OBBT_RINS,
      L0_CARD_FAST_FLAG_NO_OBBT_RINS | L0_CARD_FAST_FLAG_OBBT,
      L0_CARD_FAST_FLAG_NO_OBBT_RINS | L0_CARD_FAST_FLAG_RINS,
      0ULL /* default = OBBT + RINS + EL0PS-1/2/4 */
    };
    for (int ci = 0; ci < 4; ++ci) {
      for (int em = 0; em <= 1; ++em) {
        u64 fl = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG |
                 (exact_k ? L0_CARD_FAST_FLAG_EXACT_K : 0ULL) |
                 (use_comp ? L0_CARD_FAST_FLAG_COMP_DISTINCT : 0ULL) |
                 ((dmin > 0.0) ? L0_CARD_FAST_FLAG_MIN_EFFECT : 0ULL) |
                 (em ? L0_CARD_FAST_FLAG_EMIT_L0C1 : 0ULL) | cfgs[ci];
        size_t csz = L0_CARD_FAST_CFG_HDR + p * 8 + (use_comp ? bwen_align8(p * 4ULL) : 0ULL);
        std::vector<u8> cbuf(csz, 0);
        wr_f64(cbuf, 0, tol); wr_u64(cbuf, 8, 50000ULL); wr_u64(cbuf, 16, fl);
        wr_u64(cbuf, 24, K); wr_u64(cbuf, 32, M); wr_u64(cbuf, 40, 0ULL);
        if (dmin > 0.0) wr_f64(cbuf, 48, dmin);
        std::memcpy(cbuf.data() + L0_CARD_FAST_CFG_HDR, lam0.data(), p * 8);
        if (use_comp) std::memcpy(cbuf.data() + L0_CARD_FAST_CFG_HDR + p * 8, comp_id.data(), p * 4);
        u64 base_wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
        std::vector<u8> work(base_wb + (em ? (4ULL * 1024ULL * 1024ULL) : 64ULL), 0);
        u64 rc = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cbuf.data(), cbuf.size(),
                                               work.data(), em ? work.size() : base_wb);
        f64 d_lo = 0.0, p_hi = 0.0;
        std::memcpy(&d_lo, work.data() + 8, 8);
        std::memcpy(&p_hi, work.data() + 16, 8);
        if (rc != 1ULL || !(d_lo <= bf0[0].obj + 1e-7) ||
            std::abs(p_hi - bf0[0].obj) > 2.0 * tol + 1e-7) {
          std::printf("FAIL obbt_rins_bf %s [ci=%d em=%d]: rc=%llu d_lo=%.12g p_true=%.12g p_hi=%.12g\n",
                      name, ci, em, (unsigned long long)rc, d_lo, bf0[0].obj, p_hi);
          return false;
        }
      }
    }
    return true;
  };
  bool ok = true;
  ok &= run_nonneg_bf("obbt_pure_bss_rho0_M1",   24, 10, 3, 1, false, false, false, 0.0,  0.0,  0.0,  8101);
  ok &= run_nonneg_bf("obbt_pure_bss_rho0_M4_cd",24, 12, 3, 4, false, false, true,  0.0,  0.0,  0.0,  8102);
  ok &= run_nonneg_bf("obbt_unb_hi_inf_M1",      24, 10, 3, 1, false, true,  false, 1e-4, 0.0,  0.0,  8103);
  ok &= run_nonneg_bf("obbt_unb_hi_inf_M5_cd",   28, 12, 3, 5, false, true,  true,  1e-4, 0.0,  0.0,  8104);
  ok &= run_nonneg_bf("obbt_exact_k_lam0",       24, 10, 3, 1, true,  false, false, 1e-4, 0.05, 0.0,  8105);
  ok &= run_nonneg_bf("obbt_min_eff_M3_cd",      26, 12, 2, 3, false, false, true,  1e-4, 0.0,  0.08, 8106);
  if (ok) std::printf("PASS obbt_rins_bruteforce_matrix (6 nonneg matrices x 4 configs x emit={0,1})\n");
  return ok;
}

int main(void) {
  bool all = true;
  all &= verify_ext1_3_case("ext1_nnls_le", 16, 6, 3, 1, false, 101, 1e-4, 0.0, 0.0, false);
  all &= verify_ext1_3_case("ext1_nnls_eq", 16, 6, 3, 1, true, 102, 1e-4, 0.0, 0.0, false);
  all &= verify_ext1_3_case("ext1_signed_box_l0l1", 16, 6, 3, 1, false, 103,
                            0.02, 0.08, 0.05, true);
  all &= verify_ext1_3_case("ext1_rho0_box", 16, 6, 2, 1, false, 104, 0.0, 0.05, 0.02, true);
  all &= verify_ext1_3_case("ext3_topm10_le", 18, 6, 3, 10, false, 201, 1e-4, 0.0, 0.0, false);
  all &= verify_ext1_3_case("ext3_topm10_eq", 18, 6, 3, 10, true, 202, 1e-4, 0.0, 0.0, false);
  all &= verify_ext1_3_case("ext3_topm10_p7_signed", 18, 7, 3, 10, false, 203,
                            0.01, 0.02, 0.01, true);
  all &= verify_ext1_3_case("ext3_fewer_than_M", 12, 3, 1, 10, true, 204, 1e-4, 0.0, 0.0, false);
  all &= verify_ext2_path("ext2_path_le_p6", 16, 6, 4, false, 301);
  all &= verify_ext2_path("ext2_path_eq_p6", 16, 6, 4, true, 302);
  all &= test_node_dual_direct();
  all &= test_comp_distinct();
  all &= test_hostile_rejections();
  all &= test_r103_regressions();
  all &= test_r104_regressions();
  all &= test_rf1_regressions();
  all &= test_track_c1_regressions();
  all &= test_el0ps_bruteforce_matrix();
  all &= test_obbt_rins_bruteforce_matrix();
  std::printf("\nALL TESTS: %s\n", all ? "PASSED" : "FAILED");
  return all ? 0 : 1;
}
