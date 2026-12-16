#include "bwen_spectral_cond.h"
#include "bwen_dual_shard.h"
#include "bwen_l0_card_fast.h"
#include "bwen_l0_card_checker.h"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <random>
#include <vector>

static void wr_u64(std::vector<u8> &b, size_t o, u64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static void wr_f64(std::vector<u8> &b, size_t o, f64 v) {
  std::memcpy(b.data() + o, &v, 8);
}
static u64 rd_u64(const u8 *b, size_t o) {
  u64 v = 0; std::memcpy(&v, b + o, 8); return v;
}
static f64 rd_f64(const u8 *b, size_t o) {
  f64 v = 0; std::memcpy(&v, b + o, 8); return v;
}

static std::vector<u8> make_bwn1(u64 n, u64 p, const f64 *X, const f64 *y,
                                 const f64 *lo, const f64 *hi,
                                 const f64 *lp, const f64 *ln,
                                 const f64 *rho) {
  u64 sz = bwen_sc_prob_bytes_size(n, p, 0ULL);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, BWEN_SC_BWN1_MAGIC);
  wr_u64(buf, 8, BWEN_SC_BWN1_VERSION);
  wr_u64(buf, 16, n);
  wr_u64(buf, 24, p);
  wr_u64(buf, 32, 0ULL);
  wr_u64(buf, 40, 0ULL);
  wr_u64(buf, 48, 0ULL);
  wr_u64(buf, 56, sz);
  size_t off = BWEN_SC_HDR_BYTES;
  auto put = [&](const f64 *src, size_t cnt) {
    std::memcpy(buf.data() + off, src, cnt * 8);
    off += cnt * 8;
  };
  put(X, n * p); put(y, n); put(lp, p); put(ln, p);
  put(rho, p); put(lo, p); put(hi, p);
  return buf;
}

static std::vector<u8> make_spc1(u64 n, u64 b, u64 flags, f64 cap_ratio,
                                 f64 tol_chol, const f64 *L_band,
                                 const f64 *w, const f64 *M_band) {
  u64 sz = bwen_sc_cond_bytes_size(n, b, flags);
  std::vector<u8> buf(sz, 0);
  wr_u64(buf, 0, BWEN_SC_SPC1_MAGIC);
  wr_u64(buf, 8, BWEN_SC_SPC1_VERSION);
  wr_u64(buf, 16, n);
  wr_u64(buf, 24, b);
  wr_u64(buf, 32, flags);
  wr_f64(buf, 40, cap_ratio);
  wr_f64(buf, 48, tol_chol);
  wr_u64(buf, 56, sz);
  size_t off = BWEN_SC_HDR_BYTES;
  size_t band_n = static_cast<size_t>((b + 1ULL) * n);
  std::memcpy(buf.data() + off, L_band, band_n * 8);
  off += band_n * 8;
  if ((flags & BWEN_SC_FLAG_HAS_WEIGHTS) != 0ULL && w != nullptr) {
    std::memcpy(buf.data() + off, w, static_cast<size_t>(n) * 8);
    off += static_cast<size_t>(n) * 8;
  }
  if ((flags & BWEN_SC_FLAG_HAS_NORMAL) != 0ULL && M_band != nullptr) {
    std::memcpy(buf.data() + off, M_band, band_n * 8);
  }
  return buf;
}

static std::vector<u8> make_spc2(u64 mode_flags, u64 m, u64 deg, u64 ar_q,
                                 f64 alpha, f64 sigma_cap, f64 delta,
                                 const std::vector<f64> *sig = nullptr,
                                 const std::vector<f64> *rn = nullptr,
                                 const std::vector<f64> *dark = nullptr,
                                 u64 n_dark = 0ULL,
                                 const std::vector<f64> *grid = nullptr) {
  u64 mf = mode_flags;
  u64 r_len = rn ? rn->size() : 0ULL;
  if (sig) { mf |= BWEN_SC_CFG_HAS_SIGMA; }
  if (rn) { mf |= BWEN_SC_CFG_HAS_RN; }
  if (dark) { mf |= BWEN_SC_CFG_HAS_DARK; }
  if (grid) { mf |= BWEN_SC_CFG_HAS_GRID; }
  size_t sz = BWEN_SC_HDR_BYTES;
  if (sig) { sz += sig->size() * 8; }
  if (rn) { sz += rn->size() * 8; }
  if (dark) { sz += dark->size() * 8; }
  if (grid) { sz += grid->size() * 8; }
  std::vector<u8> buf(sz, 0);
  u64 mdq = (m & 255ULL) | ((deg & 255ULL) << 8ULL) |
            ((ar_q & 255ULL) << 16ULL) | ((n_dark & 65535ULL) << 24ULL) |
            ((r_len & 65535ULL) << 40ULL);
  wr_u64(buf, 0, BWEN_SC_SPC2_MAGIC);
  wr_u64(buf, 8, BWEN_SC_SPC2_VERSION);
  wr_u64(buf, 16, mf);
  wr_u64(buf, 24, mdq);
  wr_f64(buf, 32, alpha);
  wr_f64(buf, 40, sigma_cap);
  wr_f64(buf, 48, delta);
  wr_u64(buf, 56, sz);
  size_t off = BWEN_SC_HDR_BYTES;
  auto putv = [&](const std::vector<f64> *v) {
    if (v && !v->empty()) {
      std::memcpy(buf.data() + off, v->data(), v->size() * 8);
      off += v->size() * 8;
    }
  };
  putv(sig); putv(rn); putv(dark); putv(grid);
  return buf;
}

static bool test_elementary_math() {
  f64 max_exp_rel = 0.0;
  f64 max_sin_err = 0.0;
  f64 max_cos_err = 0.0;
  for (int i = -400; i <= 400; ++i) {
    f64 x = static_cast<f64>(i) * 0.173;
    f64 er = std::abs(bwen_sc_exp(x) - std::exp(x)) / std::max(std::exp(x), 1e-300);
    max_exp_rel = std::max(max_exp_rel, er);
    f64 se = std::abs(bwen_sc_sin_cos(x, 0ULL) - std::sin(x));
    f64 ce = std::abs(bwen_sc_sin_cos(x, 1ULL) - std::cos(x));
    max_sin_err = std::max(max_sin_err, se);
    max_cos_err = std::max(max_cos_err, ce);
  }
  if (max_exp_rel > 5e-15 || max_sin_err > 5e-15 || max_cos_err > 5e-15) {
    std::printf("FAIL elementary_math: exp=%.3e sin=%.3e cos=%.3e\n",
                max_exp_rel, max_sin_err, max_cos_err);
    return false;
  }
  std::printf("PASS elementary_math          exp=%.2e sin=%.2e cos=%.2e\n",
              max_exp_rel, max_sin_err, max_cos_err);
  return true;
}

static bool test_stopband_and_nullspace() {
  std::vector<f64> scr(2048, 0.0);
  /* 1. Schmid MS (m=16, deg=4, alpha=4) stopband <= -70 dB */
  const u64 m_sb = 16ULL;
  const u64 L_sb = 2ULL * m_sb + 1ULL;
  std::vector<f64> k012_sb(3 * L_sb, 0.0);
  if (!bwen_sc_ms_deriv_kernels(m_sb | (4ULL << 8ULL), 4.0, 1.0,
                                k012_sb.data(), scr.data())) {
    std::printf("FAIL stopband_ms: deriv_kernels failed\n");
    return false;
  }
  const int nfreq = 4096;
  bool seen_zero = false;
  f64 sb_max = 0.0;
  for (int fi = 0; fi < nfreq; ++fi) {
    f64 om = BWEN_SC_PI * static_cast<f64>(fi) / static_cast<f64>(nfreq - 1);
    f64 H = 0.0;
    for (u64 t = 0; t < L_sb; ++t) {
      f64 u = static_cast<f64>(t) - static_cast<f64>(m_sb);
      H += k012_sb[t] * std::cos(om * u);
    }
    if (H < 0.0) { seen_zero = true; }
    if (seen_zero) { sb_max = std::max(sb_max, std::abs(H)); }
  }
  f64 sb_db = 20.0 * std::log10(std::max(sb_max, 1e-16));
  if (sb_db > -69.5) {
    std::printf("FAIL stopband_ms: sb_db=%.2f dB (expected <= -70 dB)\n", sb_db);
    return false;
  }
  /* Also verify MS1 (m=12, deg=4, alpha=4) <= -66 dB */
  const u64 m_ms1 = 12ULL;
  const u64 L_ms1 = 2ULL * m_ms1 + 1ULL;
  std::vector<f64> k0_ms1(L_ms1, 0.0);
  if (!bwen_sc_ms_smooth_kernel(m_ms1, 4ULL, 4.0, 1ULL, k0_ms1.data(), scr.data())) {
    std::printf("FAIL stopband_ms1\n");
    return false;
  }
  seen_zero = false;
  f64 sb1 = 0.0;
  for (int fi = 0; fi < nfreq; ++fi) {
    f64 om = BWEN_SC_PI * static_cast<f64>(fi) / static_cast<f64>(nfreq - 1);
    f64 H = 0.0;
    for (u64 t = 0; t < L_ms1; ++t) {
      H += k0_ms1[t] * std::cos(om * (static_cast<f64>(t) - static_cast<f64>(m_ms1)));
    }
    if (H < 0.0) { seen_zero = true; }
    if (seen_zero) { sb1 = std::max(sb1, std::abs(H)); }
  }
  f64 sb1_db = 20.0 * std::log10(std::max(sb1, 1e-16));
  if (sb1_db > -66.0) {
    std::printf("FAIL stopband_ms1: sb1_db=%.2f dB\n", sb1_db);
    return false;
  }

  /* 2. Exact polynomial nullspace on ALL rows including boundaries */
  const u64 n = 120ULL, m = 8ULL, w = 2ULL * m + 1ULL;
  std::vector<f64> grid(n);
  for (u64 i = 0; i < n; ++i) { grid[i] = 380.0 + 3.0 * static_cast<f64>(i); }
  std::vector<f64> k012(3 * w, 0.0), ext_lr(2 * m * (m + 1), 0.0);
  std::vector<f64> F0(n * w, 0.0), F1(n * w, 0.0), F2(n * w, 0.0);
  if (!bwen_sc_ms_deriv_kernels(m | (4ULL << 8ULL), 4.0, 3.0, k012.data(), scr.data()) ||
      !bwen_sc_build_edge_extrap(grid.data(), n, m, ext_lr.data(), scr.data()) ||
      !bwen_sc_compose_filter(k012.data(), ext_lr.data(), n, m, F0.data()) ||
      !bwen_sc_compose_filter(k012.data() + w, ext_lr.data(), n, m, F1.data()) ||
      !bwen_sc_compose_filter(k012.data() + 2 * w, ext_lr.data(), n, m, F2.data())) {
    std::printf("FAIL nullspace_build\n");
    return false;
  }
  auto apply_F = [&](const std::vector<f64> &F, const std::vector<f64> &v) {
    std::vector<f64> out(n, 0.0);
    for (u64 i = 0; i < n; ++i) {
      u64 j0 = (i > m) ? (i - m) : 0ULL;
      u64 j1 = std::min<u64>(n, i + m + 1ULL);
      for (u64 j = j0; j < j1; ++j) {
        out[i] += F[i * w + (j + m - i)] * v[j];
      }
    }
    return out;
  };
  std::vector<f64> ones(n, 1.0);
  auto f0_1 = apply_F(F0, ones);
  auto f1_1 = apply_F(F1, ones);
  auto f1_l = apply_F(F1, grid);
  auto f2_1 = apply_F(F2, ones);
  auto f2_l = apply_F(F2, grid);
  f64 e01 = 0.0, e11 = 0.0, e1l = 0.0, e21 = 0.0, e2l = 0.0;
  for (u64 i = 0; i < n; ++i) {
    e01 = std::max(e01, std::abs(f0_1[i] - 1.0));
    e11 = std::max(e11, std::abs(f1_1[i]));
    e1l = std::max(e1l, std::abs(f1_l[i] - 1.0));
    e21 = std::max(e21, std::abs(f2_1[i]));
    e2l = std::max(e2l, std::abs(f2_l[i]));
  }
  if (e01 > 1e-13 || e11 > 1e-13 || e1l > 1e-12 || e21 > 1e-13 || e2l > 1e-12) {
    std::printf("FAIL nullspace: e01=%.2e e11=%.2e e1l=%.2e e21=%.2e e2l=%.2e\n",
                e01, e11, e1l, e21, e2l);
    return false;
  }
  std::printf("PASS stopband_and_nullspace   MS=%.2fdB MS1=%.2fdB F1*1=%.1e F2*lam=%.1e\n",
              sb_db, sb1_db, e11, e2l);
  return true;
}

static bool test_compression_and_cap_and_ar8() {
  std::mt19937_64 rng(20261214ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);
  const u64 n = 96ULL, m = 6ULL, w = 2ULL * m + 1ULL;
  std::vector<f64> scr(4096, 0.0), k012(3 * w, 0.0), ext_lr(2 * m * (m + 1), 0.0);
  std::vector<f64> F_stack(3 * n * w, 0.0), W_stack(3 * n, 0.0);
  if (!bwen_sc_ms_deriv_kernels(m | (4ULL << 8ULL), 4.0, 1.0, k012.data(), scr.data()) ||
      !bwen_sc_build_edge_extrap(nullptr, n, m, ext_lr.data(), scr.data())) {
    return false;
  }
  for (u64 k = 0; k < 3; ++k) {
    if (!bwen_sc_compose_filter(k012.data() + k * w, ext_lr.data(), n, m,
                                F_stack.data() + k * n * w)) {
      return false;
    }
    for (u64 i = 0; i < n; ++i) {
      W_stack[k * n + i] = (k == 0 ? 1.0 : (k == 1 ? 0.5 : 0.25)) * (1.0 + 0.1 * std::sin(0.1 * i));
    }
  }
  const u64 b = 2ULL * m;
  std::vector<f64> M_band((b + 1) * n, 0.0), L_band((b + 1) * n, 0.0);
  if (!bwen_sc_form_normal_and_chol(F_stack.data(), W_stack.data(),
                                    n | (m << 32ULL) | (3ULL << 40ULL),
                                    1e-6, M_band.data(), L_band.data())) {
    std::printf("FAIL compression: form_normal_and_chol\n");
    return false;
  }
  f64 chol_err = 0.0;
  if (!bwen_sc_check_chol_banded(L_band.data(), M_band.data(), n | (b << 32ULL),
                                 1e-10, &chol_err)) {
    std::printf("FAIL compression: check_chol_banded\n");
    return false;
  }
  /* Verify exact quadratic form ||L^T r||_2^2 == sum_k ||W_k F_k r||_2^2 + delta ||r||_2^2 */
  std::vector<f64> r(n), Ltr(n);
  for (u64 i = 0; i < n; ++i) { r[i] = nd(rng); }
  f64 err_pair[2] = {0.0, 0.0};
  if (!bwen_sc_apply_vec_banded(L_band.data(), nullptr, r.data(), Ltr.data(),
                                n | (b << 32ULL), err_pair)) {
    return false;
  }
  f64 lhs = 0.0, rhs = 0.0;
  for (u64 i = 0; i < n; ++i) { lhs += Ltr[i] * Ltr[i]; rhs += 1e-6 * r[i] * r[i]; }
  for (u64 k = 0; k < 3; ++k) {
    const f64 *Fk = F_stack.data() + k * n * w;
    const f64 *Wk = W_stack.data() + k * n;
    for (u64 i = 0; i < n; ++i) {
      u64 j0 = (i > m) ? (i - m) : 0ULL;
      u64 j1 = std::min<u64>(n, i + m + 1ULL);
      f64 fv = 0.0;
      for (u64 j = j0; j < j1; ++j) { fv += Fk[i * w + (j + m - i)] * r[j]; }
      f64 wfv = Wk[i] * fv;
      rhs += wfv * wfv;
    }
  }
  f64 rel = std::abs(lhs - rhs) / std::max(lhs, 1e-30);
  if (rel > 1e-13 || chol_err > 1e-11) {
    std::printf("FAIL compression: rel=%.3e chol_err=%.3e\n", rel, chol_err);
    return false;
  }

  /* 2.5x D_sigma cap + blind impulsive spike mask */
  std::vector<f64> sig_in(n, 1.0), y_sp(n, 0.0), sig_mask(2 * n, 0.0), sp_scr(3 * n, 0.0);
  for (u64 i = 0; i < n; ++i) {
    sig_in[i] = (i % 15 == 0) ? 30.0 : ((i % 17 == 0) ? 0.05 : 1.0);
    f64 d = static_cast<f64>(i) - 48.0;
    y_sp[i] = std::exp(-0.004 * d * d) + 0.02 * nd(rng);
  }
  y_sp[20] += 12.0;
  y_sp[71] -= 10.0;
  if (!bwen_sc_cap_sigma_and_spikes(y_sp.data(), sig_in.data(),
                                    n | (1ULL << 32ULL), 2.5,
                                    sig_mask.data(), sp_scr.data())) {
    return false;
  }
  f64 smin = 1e9, smax = 0.0;
  u64 masked = 0;
  for (u64 i = 0; i < n; ++i) {
    smin = std::min(smin, sig_mask[i]);
    smax = std::max(smax, sig_mask[i]);
    if (sig_mask[n + i] == 0.0) { ++masked; }
  }
  if (smin < 0.499 || smax > 2.501 || sig_mask[n + 20] != 0.0 ||
      sig_mask[n + 71] != 0.0 || masked > 4ULL) {
    std::printf("FAIL cap_and_spike: smin=%.3f smax=%.3f masked=%llu\n",
                smin, smax, (unsigned long long)masked);
    return false;
  }

  /* AR(8) Levinson-Durbin exact AR(2) check */
  const f64 phi1 = 0.7, phi2 = -0.2;
  std::vector<f64> rn(16, 0.0);
  rn[0] = 1.0;
  rn[1] = phi1 / (1.0 - phi2);
  for (size_t k = 2; k < rn.size(); ++k) { rn[k] = phi1 * rn[k - 1] + phi2 * rn[k - 2]; }
  std::vector<f64> ar_a(72, 0.0), ar_inv_v(16, 0.0);
  if (!bwen_sc_ar_levinson_durbin(rn.data(), 8ULL, ar_a.data(), ar_inv_v.data())) {
    return false;
  }
  /* AR(2) coefficients in row 8 should recover (-phi1, -phi2, 0, ..., 0) */
  if (std::abs(ar_a[8 * 8 + 0] - (-phi1)) > 1e-12 ||
      std::abs(ar_a[8 * 8 + 1] - (-phi2)) > 1e-12 ||
      std::abs(ar_a[8 * 8 + 2]) > 1e-12) {
    std::printf("FAIL ar8: a0=%.6f a1=%.6f a2=%.6f\n",
                ar_a[64], ar_a[65], ar_a[66]);
    return false;
  }

  /* Sharp-line guard: sharp impulse library triggers bypass, smooth Gaussians do not */
  const u64 ps = 8ULL;
  std::vector<f64> X_sharp(n * ps, 0.0), X_smooth(n * ps, 0.0), sx(32, 0.0);
  for (u64 j = 0; j < ps; ++j) {
    X_sharp[j * n + (10 + j * 9)] = 1.0;
    for (u64 i = 0; i < n; ++i) {
      f64 d = static_cast<f64>(i) - (15.0 + 9.0 * static_cast<f64>(j));
      X_smooth[j * n + i] = std::exp(-d * d / 80.0);
    }
  }
  if (bwen_sc_sharp_and_psd(X_sharp.data(), n, ps, sx.data()) != 1ULL ||
      bwen_sc_sharp_and_psd(X_smooth.data(), n, ps, sx.data()) != 0ULL) {
    std::printf("FAIL sharp_guard\n");
    return false;
  }

  std::printf("PASS compression_cap_ar8      quad_rel=%.2e chol_hi=%.2e spikes=%llu/2\n",
              rel, chol_err, (unsigned long long)masked);
  return true;
}

static bool test_hostile_rejections() {
  const u64 n = 16ULL, p = 4ULL, b = 2ULL;
  std::vector<f64> X(n * p, 0.5), y(n, 1.0), lo(p, 0.0), hi(p, 10.0),
      lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4);
  auto pbuf = make_bwn1(n, p, X.data(), y.data(), lo.data(), hi.data(),
                        lp.data(), ln.data(), rho.data());
  std::vector<f64> L((b + 1) * n, 0.0), M((b + 1) * n, 0.0), w(n, 1.0);
  for (u64 j = 0; j < n; ++j) { L[j] = 1.0; M[j] = 1.0; }
  u64 fl = BWEN_SC_FLAG_HAS_WEIGHTS | BWEN_SC_FLAG_HAS_NORMAL | BWEN_SC_FLAG_CHECK_CAP;
  auto cbuf = make_spc1(n, b, fl, 2.5, 1e-10, L.data(), w.data(), M.data());
  std::vector<u8> work(BWEN_SC_OUT_HDR_BYTES + pbuf.size() + 64, 0);

  /* Baseline valid call must PASS */
  if (bwen_spectral_apply_banded_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), work.size()) != 1ULL) {
    std::printf("FAIL hostile: baseline valid rejected\n");
    return false;
  }
  /* 1. Bad BWN1 magic */
  {
    auto bad = pbuf;
    wr_u64(bad, 0, 0xDEADBEEFULL);
    if (bwen_spectral_apply_banded_bytes(bad.data(), bad.size(), cbuf.data(),
                                         cbuf.size(), work.data(), work.size()) != 0ULL) {
      std::printf("FAIL hostile: bad_bwn1_magic accepted\n");
      return false;
    }
  }
  /* 2. Bad SPC1 magic */
  {
    auto bad = cbuf;
    wr_u64(bad, 0, 0x12345678ULL);
    if (bwen_spectral_apply_banded_bytes(pbuf.data(), pbuf.size(), bad.data(),
                                         bad.size(), work.data(), work.size()) != 0ULL) {
      std::printf("FAIL hostile: bad_spc1_magic accepted\n");
      return false;
    }
  }
  /* 3. NaN in X */
  {
    auto bad = pbuf;
    wr_f64(bad, BWEN_SC_HDR_BYTES + 16, std::numeric_limits<f64>::quiet_NaN());
    if (bwen_spectral_apply_banded_bytes(bad.data(), bad.size(), cbuf.data(),
                                         cbuf.size(), work.data(), work.size()) != 0ULL) {
      std::printf("FAIL hostile: NaN_X accepted\n");
      return false;
    }
  }
  /* 4. Negative weight */
  {
    auto wbad = w;
    wbad[3] = -0.1;
    auto bad = make_spc1(n, b, fl, 2.5, 1e-10, L.data(), wbad.data(), M.data());
    if (bwen_spectral_apply_banded_bytes(pbuf.data(), pbuf.size(), bad.data(),
                                         bad.size(), work.data(), work.size()) != 0ULL) {
      std::printf("FAIL hostile: neg_weight accepted\n");
      return false;
    }
  }
  /* 5. Cap violation (> 2.5x dynamic range) */
  {
    auto wbad = w;
    wbad[0] = 1.0;
    wbad[1] = 2.6;
    auto bad = make_spc1(n, b, fl, 2.5, 1e-10, L.data(), wbad.data(), M.data());
    if (bwen_spectral_apply_banded_bytes(pbuf.data(), pbuf.size(), bad.data(),
                                         bad.size(), work.data(), work.size()) != 0ULL) {
      std::printf("FAIL hostile: cap_violation accepted\n");
      return false;
    }
  }
  /* 6. Corrupt Cholesky factor (||L L^T - M||_F > tol_chol) */
  {
    auto Lbad = L;
    Lbad[5] = 1.5;
    auto bad = make_spc1(n, b, fl, 2.5, 1e-6, Lbad.data(), w.data(), M.data());
    if (bwen_spectral_apply_banded_bytes(pbuf.data(), pbuf.size(), bad.data(),
                                         bad.size(), work.data(), work.size()) != 0ULL) {
      std::printf("FAIL hostile: corrupt_cholesky accepted\n");
      return false;
    }
  }
  /* 7. Work buffer too small */
  if (bwen_spectral_apply_banded_bytes(pbuf.data(), pbuf.size(), cbuf.data(),
                                       cbuf.size(), work.data(), 64ULL) != 0ULL) {
    std::printf("FAIL hostile: short_work accepted\n");
    return false;
  }
  /* 8. Corrupt SPC2 magic */
  {
    auto cfg = make_spc2(BWEN_SC_MODE_MS_012, 4, 4, 4, 4.0, 2.5, 0.0);
    wr_u64(cfg, 0, 0xBADULL);
    std::vector<u8> w2(bwen_spectral_cond_work_bytes(pbuf.size(), n, p, 4) + 64, 0);
    if (bwen_spectral_cond_apply_bytes(pbuf.data(), pbuf.size(), cfg.data(),
                                       cfg.size(), w2.data(), w2.size()) != 0ULL) {
      std::printf("FAIL hostile: bad_spc2_magic accepted\n");
      return false;
    }
  }
  std::printf("PASS hostile_rejections       8/8 hostile cases rejected\n");
  return true;
}

static bool test_e2e_composition() {
  std::mt19937_64 rng(20261215ULL);
  std::normal_distribution<f64> nd(0.0, 1.0);
  const u64 n = 64ULL, p = 10ULL;
  std::vector<f64> X(n * p, 0.0), y(n, 0.0), lo(p, 0.0), hi(p, 10.0),
      lp(p, 0.0), ln(p, 0.0), rho(p, 1e-4), lam0(p, 0.0);
  for (u64 j = 0; j < p; ++j) {
    f64 ctr = 6.0 + 5.5 * static_cast<f64>(j);
    for (u64 i = 0; i < n; ++i) {
      f64 d = static_cast<f64>(i) - ctr;
      X[j * n + i] = std::exp(-d * d / 18.0);
    }
  }
  /* Planted 2-sparse truth + colored 1/f^2 drift + cosmic spike */
  f64 drift = 0.0;
  for (u64 i = 0; i < n; ++i) {
    drift += 0.03 * nd(rng);
    y[i] = 1.8 * X[2 * n + i] + 1.1 * X[7 * n + i] + drift + 0.02 * nd(rng);
  }
  y[33] += 8.0;

  /* Build 8 empirical dark frames (B=8 >= 5 gates AR(8)!) */
  const u64 B = 8ULL;
  std::vector<f64> dark(n * B, 0.0);
  for (u64 f = 0; f < B; ++f) {
    f64 dr = 0.0;
    for (u64 i = 0; i < n; ++i) {
      dr = 0.9 * dr + 0.05 * nd(rng);
      dark[f * n + i] = dr + 0.02 * nd(rng);
    }
  }
  auto pbuf = make_bwn1(n, p, X.data(), y.data(), lo.data(), hi.data(),
                        lp.data(), ln.data(), rho.data());

  /* Test ALL 3 modes: MS_012, AR8_MS (with B=8 dark frames), and AR8 fallback (B=0) */
  u64 modes[3] = {
    BWEN_SC_MODE_MS_012 | BWEN_SC_CFG_SPIKE_MASK | BWEN_SC_CFG_SHARP_GUARD |
        BWEN_SC_CFG_PRES_SCALE,
    BWEN_SC_MODE_AR8_MS | BWEN_SC_CFG_SPIKE_MASK | BWEN_SC_CFG_SHARP_GUARD |
        BWEN_SC_CFG_PRES_SCALE,
    BWEN_SC_MODE_AR8 | BWEN_SC_CFG_SPIKE_MASK | BWEN_SC_CFG_PRES_SCALE
  };
  for (int mi = 0; mi < 3; ++mi) {
    auto cfg = (mi == 1)
        ? make_spc2(modes[mi], 6, 4, 6, 4.0, 2.5, 1e-6, nullptr, nullptr, &dark, B)
        : make_spc2(modes[mi], 6, 4, 6, 4.0, 2.5, 1e-6);
    u64 wneed = bwen_spectral_cond_work_bytes(pbuf.size(), n, p, 6);
    std::vector<u8> work(wneed + 64, 0);
    u64 rc = bwen_spectral_cond_apply_bytes(pbuf.data(), pbuf.size(),
                                            cfg.data(), cfg.size(),
                                            work.data(), work.size());
    if (rc != 1ULL || rd_u64(work.data(), 0) != 1ULL ||
        rd_u64(work.data(), 32) != BWEN_SC_OK ||
        rd_u64(work.data(), 40) != BWEN_SC_OUT_HDR_BYTES ||
        rd_u64(work.data(), 48) != pbuf.size()) {
      std::printf("FAIL e2e mode %d: cond rc=%llu err=%llu\n", mi,
                  (unsigned long long)rc, (unsigned long long)rd_u64(work.data(), 32));
      return false;
    }
    f64 chol_hi = rd_f64(work.data(), 8);
    f64 ax_hi = rd_f64(work.data(), 16);
    f64 ay_hi = rd_f64(work.data(), 24);
    if (chol_hi > 1e-9 || ax_hi > 1e-10 || ay_hi > 1e-10) {
      std::printf("FAIL e2e mode %d: errs chol=%.2e ax=%.2e ay=%.2e\n",
                  mi, chol_hi, ax_hi, ay_hi);
      return false;
    }
    std::vector<u8> cond_bwn1(work.data() + BWEN_SC_OUT_HDR_BYTES,
                              work.data() + BWEN_SC_OUT_HDR_BYTES + pbuf.size());

    /* (A) Compose directly into verified bwen_l0_card_fast_solve_bytes -> bwen_l0_card_check_bytes */
    u64 K = 2ULL, M = 3ULL;
    u64 fl_l0 = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_GRAM |
                L0_CARD_FAST_FLAG_EMIT_L0C1;
    std::vector<u8> l0cfg(L0_CARD_FAST_CFG_HDR + p * 8, 0);
    wr_f64(l0cfg, 0, 1e-7);
    wr_u64(l0cfg, 8, 20000ULL);
    wr_u64(l0cfg, 16, fl_l0);
    wr_u64(l0cfg, 24, K);
    wr_u64(l0cfg, 32, M);
    u64 base = bwen_l0_card_fast_work_bytes(n, p, K, M);
    std::vector<u8> w_s1(base + 32ULL * 1024ULL * 1024ULL, 0);
    u64 rc1 = bwen_l0_card_fast_solve_bytes(cond_bwn1.data(), cond_bwn1.size(),
                                            l0cfg.data(), l0cfg.size(),
                                            w_s1.data(), w_s1.size());
    u64 cbytes = rd_u64(w_s1.data(), base);
    if (rc1 != 1ULL || cbytes == 0ULL) {
      std::printf("FAIL e2e mode %d: stage1 L0 failed rc1=%llu\n",
                  mi, (unsigned long long)rc1);
      return false;
    }
    std::vector<u8> cert(w_s1.data() + base + 8, w_s1.data() + base + 8 + cbytes);
    u64 flags2 = rd_u64(cert.data(), 24);
    u64 m2 = (flags2 >> 8ULL) & 255ULL;
    u64 md2 = (flags2 >> 16ULL) & 65535ULL;
    u64 obbt_ex = ((flags2 & L0C1_FLAG_OBBT) != 0ULL) ? (p * 8ULL) : 0ULL;
    u64 w2_need = l0c1_work_bytes(n, p, m2, md2) + obbt_ex;
    std::vector<u8> w_s2(w2_need + 64, 0);
    u64 rc2 = bwen_l0_card_check_bytes(cond_bwn1.data(), cond_bwn1.size(),
                                       cert.data(), cert.size(),
                                       w_s2.data(), w2_need);
    if (rc2 != 1ULL) {
      std::printf("FAIL e2e mode %d: bwen_l0_card_check_bytes failed err=%llu\n",
                  mi, (unsigned long long)rd_u64(w_s2.data(), 32));
      return false;
    }

    /* (B) Compose directly into verified bwen_dual_shard_check_single_bytes (convex NNLS)! */
    if (mi == 0) {
      /* Extract beta from L0 pool[0] or compute simple convex solution on cond_bwn1 */
      const f64 *Xc = reinterpret_cast<const f64 *>(cond_bwn1.data() + BWEN_SC_HDR_BYTES);
      const f64 *yc = reinterpret_cast<const f64 *>(cond_bwn1.data() + BWEN_SC_HDR_BYTES + n * p * 8);
      std::vector<f64> beta(p, 0.0), r_c(n, 0.0);
      for (u64 i = 0; i < n; ++i) { r_c[i] = yc[i]; }
      for (int it = 0; it < 2000; ++it) {
        for (u64 j = 0; j < p; ++j) {
          f64 g = 0.0, h = rho[j];
          for (u64 i = 0; i < n; ++i) {
            f64 xij = Xc[j * n + i];
            g += xij * r_c[i];
            h += xij * xij;
          }
          f64 old_b = beta[j];
          f64 new_b = std::max(0.0, std::min(10.0, (g + old_b * (h - rho[j])) / h));
          f64 db = new_b - old_b;
          if (db != 0.0) {
            beta[j] = new_b;
            for (u64 i = 0; i < n; ++i) { r_c[i] -= db * Xc[j * n + i]; }
          }
        }
      }
      std::vector<u8> dcert(16 + (p + n) * 8, 0);
      wr_f64(dcert, 0, 1e-4);
      wr_u64(dcert, 8, 1ULL);
      std::memcpy(dcert.data() + 16, beta.data(), p * 8);
      std::memcpy(dcert.data() + 16 + p * 8, r_c.data(), n * 8);
      u64 dsw = bwen_dual_shard_single_work_bytes(n, p, 1ULL);
      std::vector<u8> w_ds(dsw + 64, 0);
      u64 rc_ds = bwen_dual_shard_check_single_bytes(cond_bwn1.data(), cond_bwn1.size(),
                                                     dcert.data(), dcert.size(),
                                                     w_ds.data(), w_ds.size());
      if (rc_ds != 1ULL) {
        std::printf("FAIL e2e convex dual_shard: rc=%llu err=%llu gap=%.3e\n",
                    (unsigned long long)rc_ds, (unsigned long long)rd_u64(w_ds.data(), 32),
                    rd_f64(w_ds.data(), 24));
        return false;
      }
      std::printf("PASS e2e_dual_shard_convex    gap_hi=%.2e chol_hi=%.2e\n",
                  rd_f64(w_ds.data(), 24), chol_hi);
    }
    std::printf("PASS e2e_l0_card_mode_%d       chol_hi=%.2e ax_hi=%.2e ay_hi=%.2e pool=%llu\n",
                mi, chol_hi, ax_hi, ay_hi, (unsigned long long)rd_u64(w_s2.data(), 48));
  }
  return true;
}

int main() {
  if (!test_elementary_math()) { return 1; }
  if (!test_stopband_and_nullspace()) { return 1; }
  if (!test_compression_and_cap_and_ar8()) { return 1; }
  if (!test_hostile_rejections()) { return 1; }
  if (!test_e2e_composition()) { return 1; }
  std::printf("ALL test_bwen_spectral_cond TESTS PASSED\n");
  return 0;
}
