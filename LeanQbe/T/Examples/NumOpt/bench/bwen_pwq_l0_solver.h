#ifndef LEANQBE_NUMOPT_BWEN_PWQ_L0_SOLVER_H
#define LEANQBE_NUMOPT_BWEN_PWQ_L0_SOLVER_H

/*
 * bwen_pwq_l0_solver.h - Stage-1 Exact Generalized Piecewise-Quadratic (PWQ)
 * L0-Cardinality Branch-and-Bound Solver + PWQ1/PWC1 Binary Serialization +
 * Blind Flat-Top Plateau Detector (AutoPlateau) + Blind Residual Skew/Kurtosis Gate.
 *
 * Unified per-channel data fidelity on residual r_i = y_i - (X * beta)_i:
 *   f_i^*(theta_i) = (1 / (2 w_{+,i})) [theta_i]_+^2
 *                  + (1 / (2 w_{-,i})) [theta_i]_-^2,  theta_i in [d_lo_i, d_hi_i]
 *
 * Certificates are serialized into PWQ1/PWC1 binary wire format and verified
 * zero-trust by the LeanQbe C0 Stage-2 checker `bwen_pwq_l0_check_bytes`.
 */

#include "bwen_pwq_l0_checker.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <queue>
#include <utility>
#include <vector>

namespace bwen_pwq {

static constexpr u64 MAX_K = 64ULL;
static constexpr u64 MAX_M = PWQ1_MAX_M;
static constexpr u64 MAX_WS = 64ULL;
static constexpr u64 MAX_TREE_NODES = 131072ULL;

enum PwqEventOp : u8 {
  EV_BRANCH_BIN = 1u, EV_BRANCH_SOS1 = 2u, EV_SPLIT_SOS1 = 3u, EV_SING_SOS1 = 4u,
  EV_INFEAS = 5u, EV_SCREEN = 6u, EV_DUAL_PRUNE = 7u, EV_CLOSE_LEAF = 8u,
};

struct PwqProblem {
  u64 n = 0ULL, p = 0ULL;
  const f64 *X = nullptr, *y = nullptr;
  const f64 *w_pos = nullptr, *w_neg = nullptr, *d_lo = nullptr, *d_hi = nullptr;
  const f64 *lam_pos = nullptr, *lam_neg = nullptr, *rho = nullptr;
  const f64 *lo = nullptr, *hi = nullptr, *lam0 = nullptr;
  const u32 *comp_id = nullptr;
};

struct PwqConfig {
  u64 K = 5ULL, M = 20ULL;
  f64 rel_tol = 1e-4, delta_min = 0.0;
  u64 max_nodes = 200000ULL, timeout_us = 2500000ULL;
  bool exact_k = false, comp_distinct = false, min_effect = false;
  bool use_obbt = true, use_screening = true, emit_cert = true, verify_stage2 = true;
};

struct PwqPoolEntry {
  f64 P_hi = 0.0;
  std::vector<u32> supp;
  std::vector<f64> vals;
};

struct PwqScrOp {
  u8 kind = (u8)PWQ1_SCR_KIND_FIX0, aux_g = 0u;
  u32 arg = 0u;
};

struct PwqCertEvent {
  u8 op = EV_INFEAS, mp_g = 0u;
  bool need_collapse0 = false;
  u32 arg0 = 0u;
  f64 mu = 0.0;
  std::vector<f64> theta;
  std::vector<u32> cols;
  std::vector<PwqScrOp> scr_ops;
};

struct PwqCert {
  u64 K = 0ULL, M = 0ULL, max_depth = 2ULL;
  f64 tol_abs = 0.0, rel_tol = 1e-4, delta_min = 0.0;
  bool exact_k = false, comp_distinct = false, min_effect = false, obbt_used = false;
  std::vector<PwqPoolEntry> pre_obbt_pool, pool;
  std::vector<PwqCertEvent> events;
};

struct PwqCheckOut {
  bool ok = false;
  u64 err_code = PWQ1_OK, leaves_checked = 0ULL, pool_len = 0ULL, pool_M = 0ULL;
  f64 D_lo = -std::numeric_limits<f64>::infinity();
  f64 P_hi = std::numeric_limits<f64>::infinity();
  f64 gap_hi = std::numeric_limits<f64>::infinity();
};

struct PwqResult {
  bool certified = false, stage2_ok = false, timed_out = false, obbt_used = false;
  u64 stage2_err = PWQ1_OK, stage2_leaves = 0ULL, nodes = 0ULL;
  f64 obj = std::numeric_limits<f64>::infinity();
  f64 lb = -std::numeric_limits<f64>::infinity();
  f64 rel_gap = 1.0, solve_ms = 0.0, check_ms = 0.0;
  f64 stage2_D_lo = -std::numeric_limits<f64>::infinity();
  f64 stage2_P_hi = std::numeric_limits<f64>::infinity();
  f64 stage2_gap_hi = std::numeric_limits<f64>::infinity();
  std::vector<PwqPoolEntry> pool;
  PwqCert cert;
  std::vector<u8> prob_bytes, cert_bytes;
};

struct PwqNormProb {
  u64 n = 0ULL, p = 0ULL, n_comps = 0ULL;
  const f64 *X = nullptr, *y = nullptr;
  std::vector<f64> w_pos, w_neg, d_lo, d_hi, lam_pos, lam_neg, rho, lo, hi, lam0;
  std::vector<u32> comp_id;
  bool has_finite_cap = false, obbt_neg_unbounded = true;
};

struct PlateauDetectResult {
  std::vector<u8> mask;
  u64 n_flagged = 0ULL;
  int kind = 0;  // 0=none, 1=od_guard, 2=exact_tie, 3=noisy_plateau
};

struct ResidualGateResult {
  bool triggered = false;
  f64 skew0 = 0.0, z_skew0 = 0.0, skew_hp = 0.0, z_skew_hp = 0.0;
  f64 kurt0 = 0.0, d2_kurt = 0.0, mad_hp = 0.0;
};

namespace detail {

inline f64 vec_median(std::vector<f64> v) {
  if (v.empty()) return 0.0;
  const size_t n = v.size(), mid = n / 2U;
  std::nth_element(v.begin(), v.begin() + (ptrdiff_t)mid, v.end());
  f64 hi = v[mid];
  if ((n & 1U) == 1U) return hi;
  return 0.5 * (*std::max_element(v.begin(), v.begin() + (ptrdiff_t)mid) + hi);
}

inline f64 vec_std(const f64 *v, size_t n) {
  if (n == 0U) return 0.0;
  f64 m = 0.0, s2 = 0.0;
  for (size_t i = 0U; i < n; ++i) m += v[i];
  m /= (f64)n;
  for (size_t i = 0U; i < n; ++i) { const f64 d = v[i] - m; s2 += d * d; }
  return std::sqrt(s2 / (f64)n);
}

inline bool fit_quad_intercept(const f64 xs[6], const f64 ys[6], f64 &c0_out) {
  f64 A[3][3] = {{0.0}}, b[3] = {0.0}, sol[3] = {0.0};
  for (int k = 0; k < 6; ++k) {
    const f64 x = xs[k], phi[3] = {1.0, x, x * x};
    for (int r = 0; r < 3; ++r) {
      b[r] += phi[r] * ys[k];
      for (int c = 0; c < 3; ++c) A[r][c] += phi[r] * phi[c];
    }
  }
  for (int col = 0; col < 3; ++col) {
    int piv = col;
    for (int r = col + 1; r < 3; ++r) if (std::fabs(A[r][col]) > std::fabs(A[piv][col])) piv = r;
    if (std::fabs(A[piv][col]) < 1e-18) return false;
    if (piv != col) {
      for (int c = col; c < 3; ++c) std::swap(A[piv][c], A[col][c]);
      std::swap(b[piv], b[col]);
    }
    for (int r = col + 1; r < 3; ++r) {
      const f64 f = A[r][col] / A[col][col];
      for (int c = col; c < 3; ++c) A[r][c] -= f * A[col][c];
      b[r] -= f * b[col];
    }
  }
  for (int r = 2; r >= 0; --r) {
    f64 s = b[r];
    for (int c = r + 1; c < 3; ++c) s -= A[r][c] * sol[c];
    sol[r] = s / A[r][r];
  }
  if (!std::isfinite(sol[0])) return false;
  c0_out = sol[0];
  return true;
}

inline void sample_moments(const f64 *v, size_t n, f64 &skew, f64 &kurt, f64 &sd) {
  skew = 0.0; kurt = 0.0; sd = 0.0;
  if (n == 0U) return;
  f64 mean = 0.0, s2 = 0.0;
  for (size_t i = 0U; i < n; ++i) mean += v[i];
  mean /= (f64)n;
  for (size_t i = 0U; i < n; ++i) { const f64 d = v[i] - mean; s2 += d * d; }
  s2 /= (f64)n;
  if (!(s2 > 1e-24)) return;
  sd = std::sqrt(s2);
  const f64 inv_s = 1.0 / sd;
  f64 m3 = 0.0, m4 = 0.0;
  for (size_t i = 0U; i < n; ++i) {
    const f64 z = (v[i] - mean) * inv_s, z2 = z * z;
    m3 += z2 * z; m4 += z2 * z2;
  }
  skew = m3 / (f64)n;
  kurt = m4 / (f64)n - 3.0;
}

inline bool materialize_prob(const PwqProblem &in, bool comp_distinct, PwqNormProb &out) {
  if (!in.X || !in.y || in.n == 0ULL || in.p == 0ULL ||
      in.n > PWQ1_MAX_DIM || in.p > PWQ1_MAX_P) return false;
  const u64 n = in.n, p = in.p;
  out.n = n; out.p = p; out.X = in.X; out.y = in.y;
  out.w_pos.resize((size_t)n); out.w_neg.resize((size_t)n);
  out.d_lo.resize((size_t)n); out.d_hi.resize((size_t)n);
  out.has_finite_cap = false; out.obbt_neg_unbounded = true;
  for (u64 i = 0ULL; i < n; ++i) {
    if (!iv_is_finite(in.y[i])) return false;
    const f64 wp = in.w_pos ? in.w_pos[i] : 1.0, wn = in.w_neg ? in.w_neg[i] : 1.0;
    if (!iv_is_finite(wp) || !(wp >= 0.0) || !iv_is_finite(wn) || !(wn >= 0.0)) return false;
    const f64 dl = in.d_lo ? in.d_lo[i] : ((wn > 0.0) ? iv_ninf() : 0.0);
    const f64 dh = in.d_hi ? in.d_hi[i] : ((wp > 0.0) ? iv_pinf() : 0.0);
    if (iv_is_nan(dl) || iv_is_nan(dh) || !(dl <= 0.0) || !(dh >= 0.0)) return false;
    if ((wp == 0.0 && dh != 0.0) || (wn == 0.0 && dl != 0.0)) return false;
    if (wp > 0.0 && iv_is_finite(dh)) out.has_finite_cap = true;
    if (wn > 0.0 && iv_is_finite(dl)) { out.has_finite_cap = true; out.obbt_neg_unbounded = false; }
    out.w_pos[i] = wp; out.w_neg[i] = wn; out.d_lo[i] = dl; out.d_hi[i] = dh;
  }
  out.lam_pos.resize((size_t)p); out.lam_neg.resize((size_t)p); out.rho.resize((size_t)p);
  out.lo.resize((size_t)p); out.hi.resize((size_t)p); out.lam0.resize((size_t)p);
  out.comp_id.resize((size_t)p);
  u64 max_c = 0ULL;
  for (u64 j = 0ULL; j < p; ++j) {
    const f64 lp = in.lam_pos ? in.lam_pos[j] : 0.0, ln = in.lam_neg ? in.lam_neg[j] : 0.0;
    const f64 rj = in.rho ? in.rho[j] : 0.0, lj = in.lo ? in.lo[j] : 0.0;
    const f64 hj = in.hi ? in.hi[j] : iv_pinf(), l0 = in.lam0 ? in.lam0[j] : 0.0;
    if (!iv_is_finite(lp) || !(lp >= 0.0) || !iv_is_finite(ln) || !(ln >= 0.0) ||
        !iv_is_finite(rj) || !(rj >= 0.0) || !iv_is_finite(l0) || !(l0 >= 0.0)) return false;
    if (iv_is_nan(lj) || iv_is_nan(hj) || lj == iv_pinf() || hj == iv_ninf() ||
        !(lj <= 0.0 && 0.0 <= hj)) return false;
    out.lam_pos[j] = lp; out.lam_neg[j] = ln; out.rho[j] = rj;
    out.lo[j] = lj; out.hi[j] = hj; out.lam0[j] = l0;
    if (comp_distinct) {
      if (!in.comp_id || (u64)in.comp_id[j] >= p) return false;
      out.comp_id[j] = in.comp_id[j];
      if ((u64)in.comp_id[j] + 1ULL > max_c) max_c = (u64)in.comp_id[j] + 1ULL;
    } else {
      out.comp_id[j] = (u32)j;
    }
  }
  out.n_comps = comp_distinct ? max_c : p;
  return !comp_distinct || out.n_comps > 0ULL;
}

inline BwenPwqProb make_c0_prob_view(const PwqNormProb &prob, const f64 *hi_eff) {
  BwenPwqProb vp;
  vp.n = prob.n; vp.p = prob.p; vp.X = prob.X; vp.y = prob.y;
  vp.w_pos = prob.w_pos.data(); vp.w_neg = prob.w_neg.data();
  vp.d_lo = prob.d_lo.data(); vp.d_hi = prob.d_hi.data();
  vp.lam_pos = prob.lam_pos.data(); vp.lam_neg = prob.lam_neg.data();
  vp.rho = prob.rho.data(); vp.lo = prob.lo.data(); vp.hi = hi_eff;
  return vp;
}

inline bool sparse_primal_upper_hi(const PwqNormProb &prob, const f64 *hi_eff,
                                   const PwqPoolEntry &ent, u64 K, bool exact_k,
                                   bool comp_distinct, bool min_effect, f64 delta_min,
                                   f64 &p_hi_out, u64 &err_out) {
  const u64 k = (u64)ent.supp.size();
  if (ent.vals.size() != ent.supp.size() || k > K || k > prob.p || (exact_k && k != K)) {
    err_out = PWQ1_ERR_PRIMAL_INFEAS; return false;
  }
  f64 pen_hi = 0.0;
  for (u64 r = 0ULL; r < k; ++r) {
    const u64 idx = (u64)ent.supp[r];
    const f64 val = ent.vals[r];
    if (idx >= prob.p || (r > 0ULL && idx <= (u64)ent.supp[r - 1ULL]) ||
        !iv_is_finite(val) || val == 0.0 || !(prob.lo[idx] <= val && val <= hi_eff[idx]) ||
        (min_effect && !(iv_abs(val) >= delta_min))) {
      err_out = PWQ1_ERR_PRIMAL_INFEAS; return false;
    }
    if (comp_distinct) {
      const u32 cc = prob.comp_id[idx];
      for (u64 r0 = 0ULL; r0 < r; ++r0) {
        if (prob.comp_id[ent.supp[r0]] == cc) { err_out = PWQ1_ERR_PRIMAL_INFEAS; return false; }
      }
    }
    const f64 lin = (val > 0.0) ? f64_mul_hi(prob.lam_pos[idx], val)
                                : f64_mul_hi(prob.lam_neg[idx], -val);
    const f64 quad = f64_mul_hi(0.5, f64_mul_hi(prob.rho[idx], f64_mul_hi(val, val)));
    pen_hi = f64_add_hi(pen_hi, f64_add_hi(prob.lam0[idx], f64_add_hi(lin, quad)));
    if (!iv_is_finite(pen_hi)) { err_out = PWQ1_ERR_PRIMAL_NONFIN; return false; }
  }
  const u64 n = prob.n;
  f64 data_hi = 0.0;
  for (u64 i = 0ULL; i < n; ++i) {
    f64 r_lo = prob.y[i], r_hi = prob.y[i];
    for (u64 r = 0ULL; r < k; ++r) {
      const f64 xij = prob.X[(u64)ent.supp[r] * n + i], val = ent.vals[r];
      if (!iv_is_finite(xij)) { err_out = PWQ1_ERR_BAD_PROB; return false; }
      r_lo = f64_sub_lo(r_lo, f64_mul_hi(xij, val));
      r_hi = f64_sub_hi(r_hi, f64_mul_lo(xij, val));
      if (!iv_is_finite(r_lo) || !iv_is_finite(r_hi)) { err_out = PWQ1_ERR_PRIMAL_NONFIN; return false; }
    }
    const f64 fl = pwq1_point_f_hi(r_lo, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
    const f64 fh = pwq1_point_f_hi(r_hi, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
    data_hi = f64_add_hi(data_hi, iv_max(fl, fh));
    if (!iv_is_finite(data_hi)) { err_out = PWQ1_ERR_PRIMAL_NONFIN; return false; }
  }
  const f64 p_hi = f64_add_hi(data_hi, pen_hi);
  if (!iv_is_finite(p_hi)) { err_out = PWQ1_ERR_PRIMAL_NONFIN; return false; }
  p_hi_out = p_hi; err_out = PWQ1_OK; return true;
}

inline bool compute_iv_col_norms(const PwqNormProb &prob, std::vector<f64> &col_norm_hi,
                                 f64 &n_coeff_hi, f64 &eta_n) {
  const u64 n = prob.n, p = prob.p;
  const f64 nf = (f64)n, nu_hi = f64_mul_hi(nf, iv_u()), denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) return false;
  n_coeff_hi = f64_div_hi(nu_hi, denom_lo);
  eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  if (!iv_is_finite(n_coeff_hi) || !iv_is_finite(eta_n)) return false;
  col_norm_hi.resize((size_t)p);
  for (u64 j = 0ULL; j < p; ++j) {
    f64 lo_s = 0.0, hi_s = 0.0;
    if (!iv_norm2_sq_f64(prob.X + j * n, n, &lo_s, &hi_s)) return false;
    const f64 cn = f64_sqrt_hi(hi_s);
    if (!iv_is_finite(cn)) return false;
    col_norm_hi[j] = cn;
  }
  return true;
}

inline bool eval_node_dual_bound_iv(const PwqNormProb &prob, const f64 *hi_eff,
                                    const f64 *col_norm_hi, f64 n_coeff_hi, f64 eta_n,
                                    const u8 *assign, u64 must_mask, u64 K, bool comp_distinct,
                                    f64 dmin, f64 mu, const f64 *theta, f64 &d_lo_out,
                                    std::vector<f64> *cj_out, std::vector<f64> *dhp_out,
                                    f64 *mp_max_out, u64 *mp_cnt_out, u64 &err_out) {
  if (!iv_is_finite(mu) || !(mu >= 0.0)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
  const u64 n = prob.n, p = prob.p;
  f64 conj_f_hi = 0.0;
  for (u64 i = 0ULL; i < n; ++i) {
    const f64 ti = theta[i];
    if (!iv_is_finite(ti) || !(ti >= prob.d_lo[i]) || !(ti <= prob.d_hi[i])) {
      err_out = PWQ1_ERR_DUAL_INFEAS; return false;
    }
    if (ti != 0.0) {
      const f64 w = (ti > 0.0) ? prob.w_pos[i] : prob.w_neg[i];
      if (!(w > 0.0)) { err_out = PWQ1_ERR_DUAL_INFEAS; return false; }
      const f64 den_lo = f64_mul_lo(2.0, w);
      if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
      conj_f_hi = f64_add_hi(conj_f_hi, f64_div_hi(f64_mul_hi(ti, ti), den_lo));
      if (!iv_is_finite(conj_f_hi)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
    }
  }
  f64 yt_lo = 0.0, yt_hi = 0.0, tt_lo = 0.0, tt_hi = 0.0;
  if (!iv_dot_f64(prob.y, theta, n, &yt_lo, &yt_hi) ||
      !iv_norm2_sq_f64(theta, n, &tt_lo, &tt_hi)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
  const f64 dual_fit_lo = f64_sub_lo(yt_lo, conj_f_hi);
  const f64 ct_hi = f64_mul_hi(n_coeff_hi, f64_sqrt_hi(tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(ct_hi)) {
    err_out = PWQ1_ERR_DUAL_NONFIN; return false;
  }

  const BwenPwqProb vp = make_c0_prob_view(prob, hi_eff);
  std::vector<f64> cl_g(comp_distinct ? (size_t)prob.n_comps : 0U, 0.0);
  f64 mp_max_loc[64]; u64 mp_cnt_loc[64];
  f64 *mp_max = mp_max_out ? mp_max_out : mp_max_loc;
  u64 *mp_cnt = mp_cnt_out ? mp_cnt_out : mp_cnt_loc;
  if (must_mask != 0ULL) {
    for (u64 g = 0ULL; g < 64ULL; ++g) { mp_max[g] = iv_ninf(); mp_cnt[g] = 0ULL; }
  }
  if (cj_out) cj_out->assign((size_t)p, 0.0);
  if (dhp_out) dhp_out->assign((size_t)p, 0.0);

  u64 k1 = 0ULL; f64 fix_lam0 = 0.0, conj_hi = 0.0;
  for (u64 j = 0ULL; j < p; ++j) {
    const u8 ast = assign[j];
    if (ast == PWQ1_FIXED0) continue;
    const f64 err_hi = f64_add_hi(f64_mul_hi(col_norm_hi[j], ct_hi), eta_n);
    f64 v_lo = 0.0, v_hi = 0.0;
    if (!iv_dot_norm_f64(prob.X + j * n, theta, n, err_hi, &v_lo, &v_hi)) {
      err_out = PWQ1_ERR_DUAL_NONFIN; return false;
    }
    f64 cj = pwq1_coord_conj_hi(&vp, j, v_lo, v_hi, dmin);
    if (ast != PWQ1_FIXED1 && cj == iv_ninf()) cj = 0.0;
    if (!iv_is_finite(cj)) { err_out = PWQ1_ERR_DUAL_INFEAS; return false; }
    if (cj_out) (*cj_out)[j] = cj;
    if (ast == PWQ1_FIXED1) {
      ++k1; fix_lam0 = f64_add_lo(fix_lam0, prob.lam0[j]); conj_hi = f64_add_hi(conj_hi, cj);
    } else if (ast >= PWQ1_MP_BASE) {
      const u64 g = (u64)(ast - PWQ1_MP_BASE);
      if (g >= 64ULL) { err_out = PWQ1_ERR_BAD_CERT; return false; }
      const f64 gj_hi = f64_sub_hi(cj, prob.lam0[j]);
      if (!iv_is_finite(gj_hi)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
      if (mp_cnt[g] == 0ULL || gj_hi > mp_max[g]) mp_max[g] = gj_hi;
      ++mp_cnt[g];
      if (!comp_distinct) {
        const f64 dh = f64_sub_hi(cj, f64_add_lo(prob.lam0[j], mu));
        if (!iv_is_finite(dh)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
        if (dh > 0.0) conj_hi = f64_add_hi(conj_hi, dh);
      }
    } else {
      const f64 dh = f64_sub_hi(cj, f64_add_lo(prob.lam0[j], mu));
      if (!iv_is_finite(dh)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
      const f64 dhp = (dh > 0.0) ? dh : 0.0;
      if (dhp_out) (*dhp_out)[j] = dhp;
      if (dhp > 0.0) {
        if (comp_distinct) { if (dhp > cl_g[prob.comp_id[j]]) cl_g[prob.comp_id[j]] = dhp; }
        else conj_hi = f64_add_hi(conj_hi, dhp);
      }
    }
    if (!iv_is_finite(fix_lam0) || !iv_is_finite(conj_hi)) {
      err_out = PWQ1_ERR_DUAL_NONFIN; return false;
    }
  }
  if (k1 > K) { err_out = PWQ1_ERR_BAD_CERT; return false; }
  if (K > k1 && mu > 0.0) conj_hi = f64_add_hi(conj_hi, f64_mul_hi((f64)(K - k1), mu));
  if (comp_distinct) {
    for (u64 c = 0ULL; c < prob.n_comps; ++c) if (cl_g[c] > 0.0) conj_hi = f64_add_hi(conj_hi, cl_g[c]);
  }
  f64 bonus_lo = 0.0;
  if (must_mask != 0ULL) {
    for (u64 g = 0ULL; g < 64ULL; ++g) {
      if (((must_mask >> g) & 1ULL) == 0ULL) continue;
      if (mp_cnt[g] == 0ULL) { err_out = PWQ1_ERR_BAD_CERT; return false; }
      const f64 mg = mp_max[g];
      if (!iv_is_finite(mg)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
      if (mg < mu) {
        const f64 bg = f64_sub_lo(mu, mg);
        if (!iv_is_finite(bg)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
        if (bg > 0.0) bonus_lo = f64_add_lo(bonus_lo, bg);
      } else if (comp_distinct && mg > mu) {
        const f64 eg = f64_sub_hi(mg, mu);
        if (!iv_is_finite(eg)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
        if (eg > 0.0) conj_hi = f64_add_hi(conj_hi, eg);
      }
    }
  }
  d_lo_out = f64_sub_lo(f64_add_lo(dual_fit_lo, f64_add_lo(fix_lam0, bonus_lo)), conj_hi);
  if (!iv_is_finite(d_lo_out)) { err_out = PWQ1_ERR_DUAL_NONFIN; return false; }
  err_out = PWQ1_OK; return true;
}

inline bool apply_primal_pwq_obbt_iv(const PwqNormProb &prob, f64 P_cut_hi,
                                     std::vector<f64> &hi_eff, u64 &n_tightened) {
  n_tightened = 0ULL;
  if (!prob.obbt_neg_unbounded || !iv_is_finite(P_cut_hi) || !(P_cut_hi >= 0.0)) return false;
  const u64 n = prob.n, p = prob.p;
  for (u64 j = 0ULL; j < p; ++j) if (!iv_is_finite(prob.lo[j]) || !(prob.lo[j] >= 0.0)) return false;
  for (u64 k = 0ULL; k < n * p; ++k) if (!iv_is_finite(prob.X[k]) || !(prob.X[k] >= 0.0)) return false;
  const f64 r_hi = f64_sqrt_hi(f64_mul_hi(2.0, P_cut_hi));
  if (!iv_is_finite(r_hi)) return false;
  for (u64 j = 0ULL; j < p; ++j) {
    const f64 *xj = prob.X + j * n;
    f64 a_lo = 0.0, a_hi = 0.0, b_hi = 0.0;
    bool ok = true;
    for (u64 i = 0ULL; i < n; ++i) {
      const f64 wn = prob.w_neg[i], xij = xj[i];
      if (wn > 0.0 && xij > 0.0) {
        a_lo = f64_add_lo(a_lo, f64_mul_lo(wn, f64_mul_lo(xij, xij)));
        a_hi = f64_add_hi(a_hi, f64_mul_hi(wn, f64_mul_hi(xij, xij)));
        const f64 wx_lo = f64_mul_lo(wn, xij), wx_hi = f64_mul_hi(wn, xij), yi = prob.y[i];
        b_hi = f64_add_hi(b_hi, (yi >= 0.0) ? f64_mul_hi(wx_hi, yi) : f64_mul_hi(wx_lo, yi));
        if (!iv_is_finite(a_lo) || !iv_is_finite(a_hi) || !iv_is_finite(b_hi)) { ok = false; break; }
      }
    }
    if (ok && a_lo > 1e-18) {
      const f64 num = f64_add_hi(b_hi, f64_mul_hi(f64_sqrt_hi(a_hi), r_hi));
      if (iv_is_finite(num) && num >= 0.0) {
        const f64 hi_n = f64_div_hi(num, a_lo);
        if (iv_is_finite(hi_n) && hi_n >= 0.0 && hi_n < hi_eff[j]) { hi_eff[j] = hi_n; ++n_tightened; }
      }
    }
  }
  return true;
}

inline void push_u64(std::vector<u8> &buf, u64 v) {
  const size_t pos = buf.size(); buf.resize(pos + 8U); std::memcpy(buf.data() + pos, &v, 8U);
}
inline void push_f64(std::vector<u8> &buf, f64 v) { push_u64(buf, c0_f64_to_bits(v)); }

}  // namespace detail

/* Blind AutoPlateau rail-clipping detector */
inline PlateauDetectResult detect_flat_top_plateaus(const f64 *y, u64 n, f64 od_guard = 1.2) {
  PlateauDetectResult out;
  out.mask.assign((size_t)n, 0u);
  if (!y || n < 16ULL) return out;
  f64 y_max = -std::numeric_limits<f64>::infinity();
  for (u64 i = 0ULL; i < n; ++i) {
    if (!std::isfinite(y[i])) return out;
    if (y[i] > y_max) y_max = y[i];
  }
  if (!std::isfinite(y_max) || y_max < od_guard) { out.kind = 1; return out; }

  const f64 exact_tol = std::max(1e-6 * y_max, 1e-8);
  u64 exact_cnt = 0ULL;
  for (u64 i = 0ULL; i < n; ++i) if ((y_max - y[i]) <= exact_tol) ++exact_cnt;
  if (exact_cnt >= 2ULL) {
    for (u64 i = 0ULL; i < n; ++i) if ((y_max - y[i]) <= exact_tol) out.mask[i] = 1u;
    out.n_flagged = exact_cnt; out.kind = 2; return out;
  }

  std::vector<f64> d2_all, d2_nontop;
  d2_all.reserve((size_t)(n - 2ULL)); d2_nontop.reserve((size_t)(n - 2ULL));
  for (u64 i = 0ULL; i + 2ULL < n; ++i) {
    const f64 d = y[i] - 2.0 * y[i + 1ULL] + y[i + 2ULL];
    d2_all.push_back(d);
    if (y[i + 1ULL] < 0.92 * y_max) d2_nontop.push_back(d);
  }
  const std::vector<f64> &d2_use = (d2_nontop.size() >= 16U) ? d2_nontop : d2_all;
  const f64 med_d2 = detail::vec_median(d2_use);
  std::vector<f64> abs_dev(d2_use.size());
  for (size_t i = 0U; i < d2_use.size(); ++i) abs_dev[i] = std::fabs(d2_use[i] - med_d2);
  const f64 sig_hf = std::max(1.4826 * detail::vec_median(abs_dev) / std::sqrt(6.0), 1e-6);

  const f64 band_tol = std::min(0.045 * y_max, std::max(3.5 * std::min(sig_hf, 0.015 * y_max), 0.015 * y_max));
  std::vector<std::pair<u64, u64>> runs, confirmed;
  for (u64 i = 0ULL; i < n; ) {
    if (y[i] >= y_max - band_tol) {
      u64 j = i + 1ULL;
      while (j < n && y[j] >= y_max - band_tol) ++j;
      runs.emplace_back(i, j); i = j;
    } else ++i;
  }

  for (const auto &ab : runs) {
    const u64 a = ab.first, b = ab.second, L = b - a;
    if (L < 3ULL) continue;
    std::vector<f64> plat(y + a, y + b);
    const f64 y_plat = detail::vec_median(plat), s_plat = detail::vec_std(plat.data(), plat.size());
    if (s_plat > std::max(2.0 * sig_hf, 0.012 * y_max)) continue;
    if (L >= 6ULL) {
      std::vector<f64> d2_p((size_t)(L - 2ULL));
      for (u64 k = 0ULL; k + 2ULL < L; ++k) d2_p[k] = plat[k] - 2.0 * plat[k + 1ULL] + plat[k + 2ULL];
      const f64 mp = detail::vec_median(d2_p);
      for (f64 &v : d2_p) v = std::fabs(v - mp);
      if (1.4826 * detail::vec_median(d2_p) / std::sqrt(6.0) < 0.35 * sig_hf && s_plat <= 0.012 * y_max) {
        confirmed.push_back(ab); continue;
      }
    }
    const f64 mid = 0.5 * (f64)(a + b - 1ULL);
    f64 sl_L = 0.0, sl_R = 0.0, ext_L = y_plat, ext_R = y_plat;
    if (a >= 3ULL) { sl_L = 0.5 * (y[a - 1ULL] - y[a - 3ULL]); ext_L = y[a - 1ULL] + sl_L * (mid - (f64)(a - 1ULL)); }
    if (b + 3ULL <= n) { sl_R = 0.5 * (y[b + 2ULL] - y[b]); ext_R = y[b] - sl_R * ((f64)b - mid); }
    const f64 min_sl = std::max(2.5 * sig_hf, 0.008 * y_max);
    if (a >= 3ULL && b + 3ULL <= n) {
      if (sl_L > min_sl && (-sl_R) > min_sl) {
        const f64 xs[6] = {(f64)(a - 3ULL) - mid, (f64)(a - 2ULL) - mid, (f64)(a - 1ULL) - mid,
                           (f64)b - mid, (f64)(b + 1ULL) - mid, (f64)(b + 2ULL) - mid};
        const f64 ys[6] = {y[a - 3ULL], y[a - 2ULL], y[a - 1ULL], y[b], y[b + 1ULL], y[b + 2ULL]};
        f64 y_qp = y_plat;
        if (detail::fit_quad_intercept(xs, ys, y_qp) &&
            (y_qp - y_plat) > std::max(4.0 * sig_hf, 0.04 * y_max) &&
            (std::min(ext_L, ext_R) - y_plat) > std::max(5.0 * sig_hf, 0.05 * y_max)) confirmed.push_back(ab);
      }
    } else if ((a < 3ULL && b + 3ULL <= n && (-sl_R) > min_sl && (ext_R - y_plat) > std::max(6.0 * sig_hf, 0.08 * y_max)) ||
               (b + 3ULL > n && a >= 3ULL && sl_L > min_sl && (ext_L - y_plat) > std::max(6.0 * sig_hf, 0.08 * y_max))) {
      confirmed.push_back(ab);
    }
  }

  if (confirmed.empty() && runs.size() >= 2U) {
    std::vector<std::pair<u64, u64>> sep;
    const f64 pk_tol = std::min(0.015 * y_max, std::max(2.5 * sig_hf, 0.008 * y_max));
    for (const auto &ab : runs) {
      f64 pk = y[ab.first];
      for (u64 k = ab.first + 1ULL; k < ab.second; ++k) pk = std::max(pk, y[k]);
      if (y_max - pk <= pk_tol) {
        if (sep.empty()) sep.push_back(ab);
        else if (ab.first > sep.back().second) {
          f64 vmin = y[sep.back().second];
          for (u64 k = sep.back().second + 1ULL; k < ab.first; ++k) vmin = std::min(vmin, y[k]);
          if (vmin < 0.75 * y_max) sep.push_back(ab);
        }
      }
    }
    if (sep.size() >= 2U) {
      f64 t_min = iv_pinf(), t_max = iv_ninf();
      bool any_flat = false;
      for (const auto &ab : sep) {
        f64 pk = y[ab.first];
        for (u64 k = ab.first + 1ULL; k < ab.second; ++k) pk = std::max(pk, y[k]);
        t_min = std::min(t_min, pk); t_max = std::max(t_max, pk);
        if ((ab.second - ab.first) >= 2ULL &&
            detail::vec_std(y + ab.first, (size_t)(ab.second - ab.first)) <= std::max(1.8 * sig_hf, 0.010)) {
          any_flat = true;
        }
      }
      if ((t_max - t_min) <= std::min(0.012 * y_max, std::max(2.5 * sig_hf, 0.008)) &&
          (sep.size() >= 3U || any_flat)) confirmed = sep;
    }
  }

  if (!confirmed.empty()) {
    std::vector<f64> pvals;
    for (const auto &ab : confirmed) {
      for (u64 k = ab.first; k < ab.second; ++k) { pvals.push_back(y[k]); out.mask[k] = 1u; }
    }
    const f64 y_rail = detail::vec_median(pvals);
    const f64 rail_tol = std::min(0.03 * y_max, std::max(2.5 * sig_hf, 0.008));
    u64 cnt = 0ULL;
    for (u64 i = 0ULL; i < n; ++i) {
      if (y[i] >= y_rail - rail_tol) out.mask[i] = 1u;
      if (out.mask[i] != 0u) ++cnt;
    }
    out.n_flagged = cnt; out.kind = 3;
  }
  return out;
}

/* Blind residual skewness / excess-kurtosis gate */
inline ResidualGateResult eval_residual_skew_kurt_gate(const f64 *r0, u64 n) {
  ResidualGateResult out;
  if (!r0 || n < 6ULL) return out;
  f64 sd0 = 0.0, kurt_hp = 0.0, sd_hp = 0.0, sk_d2 = 0.0, sd_d2 = 0.0;
  detail::sample_moments(r0, (size_t)n, out.skew0, out.kurt0, sd0);
  const u64 hw = std::max<u64>(15ULL, n / 25ULL);
  std::vector<f64> cs((size_t)(n + 1ULL), 0.0), r_hp((size_t)n), d2((size_t)(n - 2ULL));
  for (u64 i = 0ULL; i < n; ++i) cs[i + 1ULL] = cs[i] + r0[i];
  for (u64 i = 0ULL; i < n; ++i) {
    const u64 lo = (i > hw) ? (i - hw) : 0ULL, hi = std::min<u64>(n, i + hw + 1ULL);
    r_hp[i] = r0[i] - (cs[hi] - cs[lo]) / (f64)(hi - lo);
  }
  detail::sample_moments(r_hp.data(), r_hp.size(), out.skew_hp, kurt_hp, sd_hp);
  for (u64 i = 0ULL; i + 2ULL < n; ++i) d2[i] = r0[i] - 2.0 * r0[i + 1ULL] + r0[i + 2ULL];
  detail::sample_moments(d2.data(), d2.size(), sk_d2, out.d2_kurt, sd_d2);
  const f64 med_hp = detail::vec_median(r_hp);
  std::vector<f64> adev(r_hp.size());
  for (size_t i = 0U; i < r_hp.size(); ++i) adev[i] = std::fabs(r_hp[i] - med_hp);
  out.mad_hp = std::max(1.4826 * detail::vec_median(adev), 1e-12);
  const f64 se_skew = std::sqrt(6.0 / std::max((f64)n, 6.0));
  out.z_skew0 = out.skew0 / se_skew;
  out.z_skew_hp = out.skew_hp / se_skew;
  out.triggered = (out.z_skew0 > 4.5 && out.skew0 > 0.45) ||
                  (out.z_skew_hp > 4.5 && out.skew_hp > 0.45) ||
                  ((out.kurt0 > 3.5 || out.d2_kurt > 4.5) && std::max(out.skew0, out.skew_hp) > 0.25);
  return out;
}

/* PWQ1 / PWC1 wire serialization & Stage-2 C0 invocation */
inline std::vector<u8> serialize_pwq1_prob(const PwqNormProb &prob) {
  const u64 n = prob.n, p = prob.p, sz = pwq1_prob_bytes_size(n, p);
  if (sz == 0ULL) return {};
  std::vector<u8> buf((size_t)sz, 0u);
  pwq1_wr_u64(buf.data(), 0ULL, PWQ1_PROB_MAGIC);
  pwq1_wr_u64(buf.data(), 8ULL, PWQ1_PROB_VERSION);
  pwq1_wr_u64(buf.data(), 16ULL, n); pwq1_wr_u64(buf.data(), 24ULL, p);
  pwq1_wr_u64(buf.data(), 56ULL, sz);
  size_t off = PWQ1_PROB_HDR_BYTES;
  auto put = [&](const f64 *src, u64 cnt) {
    std::memcpy(buf.data() + off, src, (size_t)(cnt * 8ULL)); off += (size_t)(cnt * 8ULL);
  };
  put(prob.X, n * p); put(prob.y, n); put(prob.w_pos.data(), n); put(prob.w_neg.data(), n);
  put(prob.d_lo.data(), n); put(prob.d_hi.data(), n); put(prob.lam_pos.data(), p);
  put(prob.lam_neg.data(), p); put(prob.rho.data(), p); put(prob.lo.data(), p); put(prob.hi.data(), p);
  return buf;
}

inline std::vector<u8> serialize_pwq1_prob(const PwqProblem &prob_in, bool comp_distinct = false) {
  PwqNormProb norm;
  return detail::materialize_prob(prob_in, comp_distinct, norm) ? serialize_pwq1_prob(norm) : std::vector<u8>{};
}

inline std::vector<u8> serialize_pwc1_cert(const PwqNormProb &prob, const PwqCert &cert) {
  const u64 n = prob.n, p = prob.p;
  if (n == 0ULL || p == 0ULL || cert.M == 0ULL || cert.M > PWQ1_MAX_M) return {};
  const u64 max_d = std::min<u64>(std::max<u64>(cert.max_depth, 1ULL), p + 2ULL);
  u64 flags = ((cert.M & 255ULL) << 8ULL) | ((max_d & 65535ULL) << 16ULL);
  if (cert.exact_k) flags |= PWQ1_FLAG_EXACT_K;
  if (cert.comp_distinct) flags |= PWQ1_FLAG_COMP_DISTINCT;
  if (cert.min_effect) flags |= PWQ1_FLAG_MIN_EFFECT;
  if (cert.obbt_used) flags |= PWQ1_FLAG_OBBT;

  std::vector<u8> body;
  u64 n_events = 0ULL;
  auto emit_sparse = [&](const PwqPoolEntry &pe) {
    detail::push_u64(body, PWQ1_OP_SPARSE_BETA);
    detail::push_u64(body, (u64)pe.supp.size());
    for (size_t r = 0U; r < pe.supp.size(); ++r) {
      detail::push_u64(body, (u64)pe.supp[r]); detail::push_f64(body, pe.vals[r]);
    }
    ++n_events;
  };
  if (cert.obbt_used) {
    for (const auto &pe : cert.pre_obbt_pool) emit_sparse(pe);
    detail::push_u64(body, PWQ1_OP_OBBT); ++n_events;
  }
  for (const auto &pe : cert.pool) emit_sparse(pe);

  for (const auto &ev : cert.events) {
    if (ev.op == EV_BRANCH_BIN) {
      detail::push_u64(body, PWQ1_OP_BRANCH); detail::push_u64(body, (u64)ev.arg0); ++n_events;
    } else if (ev.op == EV_BRANCH_SOS1 || ev.op == EV_SPLIT_SOS1) {
      detail::push_u64(body, (ev.op == EV_BRANCH_SOS1) ? PWQ1_OP_SOS1_BRANCH : PWQ1_OP_SOS1_SPLIT);
      detail::push_u64(body, (u64)ev.mp_g); detail::push_u64(body, (u64)ev.cols.size());
      for (u32 c : ev.cols) detail::push_u64(body, (u64)c);
      ++n_events;
    } else if (ev.op == EV_SING_SOS1) {
      detail::push_u64(body, PWQ1_OP_SOS1_SINGLETON);
      detail::push_u64(body, (u64)ev.mp_g); detail::push_u64(body, (u64)ev.arg0); ++n_events;
    } else if (ev.op == EV_INFEAS) {
      detail::push_u64(body, PWQ1_OP_INFEAS); ++n_events;
    } else if (ev.op == EV_DUAL_PRUNE) {
      detail::push_u64(body, PWQ1_OP_DUAL_PRUNE); detail::push_f64(body, ev.mu);
      for (u64 i = 0ULL; i < n; ++i) detail::push_f64(body, ev.theta[i]);
      ++n_events;
    } else if (ev.op == EV_CLOSE_LEAF) {
      if (ev.need_collapse0) { detail::push_u64(body, PWQ1_OP_COLLAPSE0); ++n_events; }
      detail::push_u64(body, PWQ1_OP_CLOSE_LEAF); detail::push_f64(body, 0.0);
      for (u64 i = 0ULL; i < n; ++i) detail::push_f64(body, ev.theta[i]);
      ++n_events;
    } else if (ev.op == EV_SCREEN) {
      detail::push_u64(body, PWQ1_OP_SCREEN); detail::push_f64(body, ev.mu);
      detail::push_u64(body, (u64)ev.scr_ops.size());
      for (const auto &so : ev.scr_ops) {
        u64 arg_w = (u64)so.arg;
        if (so.kind == (u8)PWQ1_SCR_KIND_MP_COMP) arg_w = (arg_w & 0xFFFFULL) | (((u64)so.aux_g & 0xFFFFULL) << 16ULL);
        detail::push_u64(body, ((u64)so.kind << 32ULL) | arg_w);
      }
      for (u64 i = 0ULL; i < n; ++i) detail::push_f64(body, ev.theta[i]);
      ++n_events;
    }
  }

  std::vector<u8> out;
  out.reserve((size_t)((PWC1_HDR_WORDS + p + (cert.comp_distinct ? p : 0ULL)) * 8ULL) + body.size());
  detail::push_u64(out, PWC1_MAGIC); detail::push_u64(out, PWC1_VERSION);
  detail::push_f64(out, cert.tol_abs); detail::push_u64(out, flags); detail::push_u64(out, cert.K);
  detail::push_u64(out, cert.min_effect ? c0_f64_to_bits(cert.delta_min) : 0ULL);
  detail::push_u64(out, cert.comp_distinct ? prob.n_comps : 0ULL); detail::push_u64(out, n_events);
  for (u64 j = 0ULL; j < p; ++j) detail::push_f64(out, prob.lam0[j]);
  if (cert.comp_distinct) for (u64 j = 0ULL; j < p; ++j) detail::push_u64(out, (u64)prob.comp_id[j]);
  out.insert(out.end(), body.begin(), body.end());
  return out;
}

inline PwqCheckOut check_pwq_l0_bytes(const std::vector<u8> &prob_buf, const std::vector<u8> &cert_buf) {
  PwqCheckOut out;
  if (prob_buf.size() < PWQ1_PROB_HDR_BYTES || cert_buf.size() < PWC1_HDR_WORDS * 8ULL) {
    out.err_code = PWQ1_ERR_BAD_BUF; return out;
  }
  const u64 n = pwq1_rd_u64(prob_buf.data(), 16ULL), p = pwq1_rd_u64(prob_buf.data(), 24ULL);
  const u64 flags = pwq1_rd_u64(cert_buf.data(), 24ULL);
  const u64 need = pwq1_work_bytes(n, p, (flags >> 8ULL) & 255ULL, (flags >> 16ULL) & 65535ULL);
  const u64 wlen = (need >= PWQ1_OUT_HDR_BYTES) ? need : PWQ1_OUT_HDR_BYTES;
  std::vector<u8> work((size_t)wlen, 0u);
  const u64 rc = bwen_pwq_l0_check_bytes(prob_buf.data(), (u64)prob_buf.size(),
                                         cert_buf.data(), (u64)cert_buf.size(), work.data(), wlen);
  out.ok = (rc == 1ULL);
  out.D_lo = c0_bits_to_f64(pwq1_rd_u64(work.data(), 8ULL));
  out.P_hi = c0_bits_to_f64(pwq1_rd_u64(work.data(), 16ULL));
  out.gap_hi = c0_bits_to_f64(pwq1_rd_u64(work.data(), 24ULL));
  out.err_code = pwq1_rd_u64(work.data(), 32ULL);
  out.leaves_checked = pwq1_rd_u64(work.data(), 40ULL);
  out.pool_len = pwq1_rd_u64(work.data(), 48ULL);
  out.pool_M = pwq1_rd_u64(work.data(), 56ULL);
  return out;
}

namespace solver_detail {

inline f64 dot_n(const f64 *a, const f64 *b, u64 n) {
  f64 s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
  u64 i = 0ULL, n4 = n & ~3ULL;
  for (; i < n4; i += 4ULL) {
    s0 += a[i] * b[i]; s1 += a[i + 1ULL] * b[i + 1ULL];
    s2 += a[i + 2ULL] * b[i + 2ULL]; s3 += a[i + 3ULL] * b[i + 3ULL];
  }
  f64 s = (s0 + s1) + (s2 + s3);
  for (; i < n; ++i) s += a[i] * b[i];
  return s;
}

inline void dot4_cols(const f64 *X, const u32 idx4[4], const f64 *v, u64 n, f64 out4[4]) {
  const f64 *x0 = X + (u64)idx4[0] * n, *x1 = X + (u64)idx4[1] * n;
  const f64 *x2 = X + (u64)idx4[2] * n, *x3 = X + (u64)idx4[3] * n;
  f64 s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
  for (u64 i = 0ULL; i < n; ++i) {
    const f64 vi = v[i]; s0 += x0[i] * vi; s1 += x1[i] * vi; s2 += x2[i] * vi; s3 += x3[i] * vi;
  }
  out4[0] = s0; out4[1] = s1; out4[2] = s2; out4[3] = s3;
}

inline f64 pwq_eval_f(f64 r, f64 wp, f64 wn, f64 dl, f64 dh) {
  if (r >= 0.0) {
    if (wp == 0.0) return 0.0;
    return (wp * r <= dh) ? (0.5 * wp * r * r) : (dh * r - 0.5 * dh * dh / wp);
  }
  if (wn == 0.0) return 0.0;
  return (wn * r >= dl) ? (0.5 * wn * r * r) : (dl * r - 0.5 * dl * dl / wn);
}

inline f64 pwq_deriv_f(f64 r, f64 wp, f64 wn, f64 dl, f64 dh) {
  if (r >= 0.0) return (wp == 0.0) ? 0.0 : std::min(wp * r, dh);
  return (wn == 0.0) ? 0.0 : std::max(wn * r, dl);
}

inline f64 pwq_curv_f(f64 r, f64 wp, f64 wn, f64 dl, f64 dh) {
  if (r > 0.0) return (wp > 0.0 && wp * r < dh) ? wp : 0.0;
  if (r < 0.0) return (wn > 0.0 && wn * r > dl) ? wn : 0.0;
  return (wp > 0.0 && wn > 0.0) ? (0.5 * (wp + wn)) : std::max(wp, wn);
}

inline f64 pwq_eval_f_star(f64 th, f64 wp, f64 wn) {
  if (th > 0.0) return (wp > 0.0) ? (0.5 * th * th / wp) : iv_pinf();
  if (th < 0.0) return (wn > 0.0) ? (0.5 * th * th / wn) : iv_pinf();
  return 0.0;
}

inline bool chol_solve(const f64 *A, const f64 *b, u64 m, f64 *x, f64 *L) {
  if (m == 0ULL) return true;
  if (m == 1ULL) { if (!(A[0] > 1e-18)) return false; x[0] = b[0] / A[0]; return std::isfinite(x[0]); }
  for (u64 i = 0ULL; i < m; ++i) {
    for (u64 j = 0ULL; j <= i; ++j) {
      f64 s = A[i * m + j];
      for (u64 t = 0ULL; t < j; ++t) s -= L[i * m + t] * L[j * m + t];
      if (i == j) { if (!(s > 1e-16)) return false; L[i * m + i] = std::sqrt(s); }
      else L[i * m + j] = s / L[j * m + j];
    }
  }
  for (u64 i = 0ULL; i < m; ++i) {
    f64 s = b[i]; for (u64 j = 0ULL; j < i; ++j) s -= L[i * m + j] * x[j];
    x[i] = s / L[i * m + i];
  }
  for (u64 ii = m; ii > 0ULL; --ii) {
    const u64 i = ii - 1ULL;
    f64 s = x[i]; for (u64 j = i + 1ULL; j < m; ++j) s -= L[j * m + i] * x[j];
    x[i] = s / L[i * m + i];
    if (!std::isfinite(x[i])) return false;
  }
  return true;
}

inline f64 prox_box_l1(f64 g, f64 diag, f64 lp, f64 ln, f64 lo, f64 hi) {
  if (!(diag > 1e-18)) return iv_clamp(0.0, lo, hi);
  if (g > lp && hi > 0.0) return std::min((g - lp) / diag, hi);
  if (g < -ln && lo < 0.0) return std::max((g + ln) / diag, lo);
  return iv_clamp(0.0, lo, hi);
}

inline void solve_small_box_qp(const f64 *H, const f64 *b, u64 m, const f64 *lp, const f64 *ln,
                               const f64 *lo, const f64 *hi, bool pure_nnls, f64 *u) {
  if (m == 0ULL) return;
  if (m == 1ULL) { u[0] = prox_box_l1(b[0], H[0], lp[0], ln[0], lo[0], hi[0]); return; }
  f64 L[MAX_WS * MAX_WS];
  if (pure_nnls) {
    bool in_set[MAX_WS]; u32 act[MAX_WS]; f64 sol[MAX_WS], rhs_p[MAX_WS], GP[MAX_WS * MAX_WS];
    for (u64 i = 0ULL; i < m; ++i) { in_set[i] = true; u[i] = lo[i]; }
    bool ok = true;
    for (u64 it = 0ULL; it < 4ULL * m + 16ULL; ++it) {
      u64 pc = 0ULL;
      for (u64 i = 0ULL; i < m; ++i) if (in_set[i]) act[pc++] = (u32)i;
      if (pc > 0ULL) {
        if (pc == m) { if (!chol_solve(H, b, m, sol, L)) { ok = false; break; } }
        else {
          for (u64 a = 0ULL; a < pc; ++a) {
            rhs_p[a] = b[act[a]];
            for (u64 c = 0ULL; c < pc; ++c) GP[a * pc + c] = H[act[a] * m + act[c]];
          }
          if (!chol_solve(GP, rhs_p, pc, sol, L)) { ok = false; break; }
        }
      }
      bool all_feas = true;
      for (u64 a = 0ULL; a < pc; ++a) if (sol[a] <= lo[act[a]] || sol[a] > hi[act[a]]) { all_feas = false; break; }
      if (all_feas) {
        for (u64 i = 0ULL; i < m; ++i) u[i] = lo[i];
        for (u64 a = 0ULL; a < pc; ++a) u[act[a]] = sol[a];
        u64 best_add = m; f64 min_g = -1e-11;
        for (u64 i = 0ULL; i < m; ++i) if (!in_set[i]) {
          f64 gr = -b[i]; for (u64 j = 0ULL; j < m; ++j) gr += H[i * m + j] * u[j];
          if (gr < min_g) { min_g = gr; best_add = i; }
        }
        if (best_add >= m) break;
        in_set[best_add] = true;
      } else {
        bool hit_hi = false;
        for (u64 a = 0ULL; a < pc; ++a) if (sol[a] > hi[act[a]]) { hit_hi = true; break; }
        if (hit_hi) { ok = false; break; }
        f64 alpha = 1.0; u64 drop = m;
        for (u64 a = 0ULL; a < pc; ++a) {
          const u32 ia = act[a];
          if (sol[a] <= lo[ia]) {
            const f64 den = u[ia] - sol[a], stp = (den > 1e-18) ? ((u[ia] - lo[ia]) / den) : 0.0;
            if (stp < alpha) { alpha = stp; drop = ia; }
          }
        }
        alpha = iv_clamp(alpha, 0.0, 1.0);
        for (u64 a = 0ULL; a < pc; ++a) {
          const u32 ia = act[a];
          f64 nv = u[ia] + alpha * (sol[a] - u[ia]);
          if (nv <= lo[ia] + 1e-15) { nv = lo[ia]; in_set[ia] = false; }
          u[ia] = nv;
        }
        if (drop < m) { u[drop] = lo[drop]; in_set[drop] = false; }
      }
    }
    if (ok) {
      bool valid = true;
      for (u64 i = 0ULL; i < m; ++i) {
        if (!std::isfinite(u[i]) || u[i] < lo[i] - 1e-12 || u[i] > hi[i] + 1e-12) { valid = false; break; }
        u[i] = iv_clamp(u[i], lo[i], hi[i]);
      }
      if (valid) return;
    }
  }
  f64 grad[MAX_WS];
  for (u64 i = 0ULL; i < m; ++i) u[i] = iv_clamp(u[i], lo[i], hi[i]);
  for (u64 i = 0ULL; i < m; ++i) {
    f64 g = b[i]; for (u64 j = 0ULL; j < m; ++j) g -= H[i * m + j] * u[j];
    grad[i] = g;
  }
  for (u64 sw = 0ULL; sw < 120ULL; ++sw) {
    f64 md = 0.0;
    for (u64 i = 0ULL; i < m; ++i) {
      const f64 ob = u[i], diag = H[i * m + i];
      const f64 nb = prox_box_l1(grad[i] + diag * ob, diag, lp[i], ln[i], lo[i], hi[i]), d = nb - ob;
      if (d != 0.0) {
        u[i] = nb; for (u64 j = 0ULL; j < m; ++j) grad[j] -= d * H[i * m + j];
        md = std::max(md, std::fabs(d));
      }
    }
    if (md < 1e-13) break;
  }
}

struct SolverState {
  PwqNormProb prob;
  PwqConfig cfg;
  std::vector<f64> hi_eff, col_norm_hi, col_L;
  f64 n_coeff_hi = 0.0, eta_n = 0.0;
  bool has_unbounded_l1 = false, obbt_used = false, has_multi_comp = false, timed_out = false;
  std::vector<u32> comp_off, comp_cols, surv;
  std::vector<f64> r_buf, th_buf, h_buf, xb_buf, c_buf, xth, g_scores, cl_g;
  std::vector<f64> tau_pos, slope_pos, tau_neg, slope_neg;
  std::vector<PwqPoolEntry> pre_obbt_pool, pool;
  f64 best_P_hi = iv_pinf(), cutoff_P_hi = iv_pinf();
  std::chrono::steady_clock::time_point t_start;
  u64 nodes_explored = 0ULL, max_tree_depth = 1ULL;

  struct TreeNode {
    f64 D_lo = -std::numeric_limits<f64>::infinity(), mu_hint = 0.0, cert_mu = 0.0, scr_mu = 0.0;
    u64 must_mask = 0ULL;
    u32 parent = 0xFFFFFFFFu, child0 = 0xFFFFFFFFu, child1 = 0xFFFFFFFFu;
    u32 bvar = 0xFFFFFFFFu, next_bvar = 0xFFFFFFFFu;
    u16 depth = 0u;
    u8 k1 = 0u, kind = 0u, mp_g = 0u;
    bool need_collapse0 = false, has_screen = false;
    std::vector<f64> cert_theta, scr_theta;
    std::vector<u32> branch_cols;
    std::vector<u8> assign_snap;
    std::vector<PwqScrOp> scr_ops;
  };
  std::vector<TreeNode> nodes;

  bool time_exceeded() const {
    if (cfg.timeout_us == 0ULL) return false;
    return (u64)std::chrono::duration_cast<std::chrono::microseconds>(
               std::chrono::steady_clock::now() - t_start).count() >= cfg.timeout_us;
  }
  f64 tol_eff(f64 ref_p) const { return f64_mul_hi(cfg.rel_tol, iv_max(1.0, iv_abs(ref_p))); }
  void refresh_unbounded() {
    has_unbounded_l1 = false;
    for (u64 j = 0ULL; j < prob.p; ++j) {
      if (prob.rho[j] == 0.0 && (!iv_is_finite(prob.lo[j]) || !iv_is_finite(hi_eff[j]))) {
        has_unbounded_l1 = true; break;
      }
    }
  }

  f64 eval_supp_obj(const u32 *supp, const f64 *vals, u64 m, f64 *r_out = nullptr) const {
    const u64 n = prob.n; f64 fsum = 0.0, pen = 0.0;
    for (u64 i = 0ULL; i < n; ++i) {
      f64 pred = 0.0;
      for (u64 a = 0ULL; a < m; ++a) pred += prob.X[(u64)supp[a] * n + i] * vals[a];
      const f64 ri = prob.y[i] - pred;
      if (r_out) r_out[i] = ri;
      fsum += pwq_eval_f(ri, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
    }
    for (u64 a = 0ULL; a < m; ++a) {
      const u32 j = supp[a]; const f64 v = vals[a];
      if (v != 0.0) {
        pen += prob.lam0[j] + ((v > 0.0) ? (prob.lam_pos[j] * v) : (prob.lam_neg[j] * (-v))) +
               0.5 * prob.rho[j] * v * v;
      }
    }
    return fsum + pen;
  }

  f64 solve_active_pwq(const u32 *supp, u64 m, f64 *u_out, bool enforce_dmin = false) {
    if (m == 0ULL) return eval_supp_obj(nullptr, nullptr, 0ULL);
    if (m > MAX_WS) return iv_pinf();
    const u64 n = prob.n;
    f64 lp[MAX_WS], ln[MAX_WS], lo_b[MAX_WS], hi_b[MAX_WS], L_loc[MAX_WS];
    bool can_pos[MAX_WS], can_neg[MAX_WS];
    const f64 dm = (enforce_dmin && cfg.min_effect) ? cfg.delta_min : 0.0;
    for (u64 a = 0ULL; a < m; ++a) {
      const u32 j = supp[a];
      u_out[a] = 0.0;
      lp[a] = prob.lam_pos[j]; ln[a] = prob.lam_neg[j]; lo_b[a] = prob.lo[j]; hi_b[a] = hi_eff[j];
      L_loc[a] = col_L[j] + prob.rho[j];
      can_pos[a] = (dm > 0.0) ? (hi_b[a] >= std::max(lo_b[a], dm) && hi_b[a] > 0.0) : (hi_b[a] >= 0.0);
      can_neg[a] = (dm > 0.0) ? (lo_b[a] <= std::min(hi_b[a], -dm) && lo_b[a] < 0.0) : (lo_b[a] <= 0.0);
      if (dm > 0.0) {
        if (!can_pos[a] && !can_neg[a]) return iv_pinf();
        if (can_pos[a] && !can_neg[a]) lo_b[a] = std::max(lo_b[a], dm);
        else if (!can_pos[a] && can_neg[a]) hi_b[a] = std::min(hi_b[a], -dm);
        if (lo_b[a] > hi_b[a]) return iv_pinf();
      }
    }
    auto solve_box = [&](const f64 *lb, const f64 *hb, f64 *u) -> f64 {
      bool loc_nnls = true;
      for (u64 a = 0ULL; a < m; ++a) {
        if (lp[a] != 0.0 || ln[a] != 0.0 || lb[a] < 0.0) loc_nnls = false;
        u[a] = iv_clamp(u[a], lb[a], hb[a]);
      }
      auto cd_sw = [&](int n_sw, f64 tol_d) -> f64 {
        f64 md = 0.0;
        for (int sw = 0; sw < n_sw; ++sw) {
          md = 0.0;
          for (u64 a = 0ULL; a < m; ++a) {
            const u32 j = supp[a]; const f64 *xj = prob.X + (u64)j * n;
            f64 ga = 0.0;
            for (u64 i = 0ULL; i < n; ++i) ga += xj[i] * pwq_deriv_f(r_buf[i], prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
            const f64 ob = u[a], nb = prox_box_l1(col_L[j] * ob + ga, L_loc[a], lp[a], ln[a], lb[a], hb[a]), d = nb - ob;
            if (d != 0.0) { u[a] = nb; for (u64 i = 0ULL; i < n; ++i) r_buf[i] -= d * xj[i]; md = std::max(md, std::fabs(d)); }
          }
          if (md < tol_d) break;
        }
        return md;
      };
      f64 H[MAX_WS * MAX_WS], rhs[MAX_WS], u_cand[MAX_WS], u_try[MAX_WS];
      f64 cur_obj = eval_supp_obj(supp, u, m, r_buf.data());
      for (int it = 0; it < 28; ++it) {
        f64 tr = 0.0;
        for (u64 i = 0ULL; i < n; ++i) {
          const f64 ri = r_buf[i], thi = pwq_deriv_f(ri, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
          const f64 hv = pwq_curv_f(ri, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
          th_buf[i] = thi; h_buf[i] = hv; c_buf[i] = hv * (prob.y[i] - ri) + thi;
        }
        for (u64 a = 0ULL; a < m; ++a) {
          const f64 *xa = prob.X + (u64)supp[a] * n;
          rhs[a] = dot_n(xa, c_buf.data(), n);
          for (u64 b = a; b < m; ++b) {
            const f64 *xb = prob.X + (u64)supp[b] * n;
            f64 s = 0.0; for (u64 i = 0ULL; i < n; ++i) s += h_buf[i] * xa[i] * xb[i];
            H[a * m + b] = H[b * m + a] = s;
          }
          H[a * m + a] += prob.rho[supp[a]]; tr += H[a * m + a];
        }
        const f64 lm = 1e-12 * std::max(tr / (f64)m, 1.0);
        for (u64 a = 0ULL; a < m; ++a) { H[a * m + a] += lm; u_cand[a] = u[a]; }
        solve_small_box_qp(H, rhs, m, lp, ln, lb, hb, loc_nnls, u_cand);
        f64 max_d = 0.0, scale_u = 1.0;
        for (u64 a = 0ULL; a < m; ++a) { max_d = std::max(max_d, std::fabs(u_cand[a] - u[a])); scale_u = std::max(scale_u, std::fabs(u[a])); }
        if (max_d <= 1e-13 * scale_u) break;
        f64 alpha = 1.0; bool accepted = false;
        for (int ls = 0; ls < 16; ++ls) {
          for (u64 a = 0ULL; a < m; ++a) u_try[a] = iv_clamp(u[a] + alpha * (u_cand[a] - u[a]), lb[a], hb[a]);
          const f64 f_try = eval_supp_obj(supp, u_try, m, xb_buf.data());
          if (f_try <= cur_obj + 1e-14 * (1.0 + std::fabs(cur_obj))) {
            if (f_try < cur_obj) {
              cur_obj = f_try; for (u64 a = 0ULL; a < m; ++a) u[a] = u_try[a];
              std::memcpy(r_buf.data(), xb_buf.data(), (size_t)(n * sizeof(f64)));
              accepted = true; break;
            }
            if (ls == 0 && max_d <= 1e-10 * scale_u) { accepted = true; break; }
          }
          alpha *= 0.5;
        }
        if (!accepted) {
          const f64 md_cd = cd_sw(24, 1e-13 * scale_u);
          cur_obj = eval_supp_obj(supp, u, m, r_buf.data());
          if (md_cd < 1e-12 * scale_u) break;
        }
      }
      return cur_obj;
    };

    f64 cur_obj = solve_box(lo_b, hi_b, u_out);
    if (dm > 0.0) {
      int sgn[MAX_WS], cur_sg[MAX_WS]; bool was_viol[MAX_WS], any_viol = false;
      for (u64 a = 0ULL; a < m; ++a) {
        was_viol[a] = (std::fabs(u_out[a]) < dm);
        if (was_viol[a]) {
          any_viol = true; const u32 j = supp[a];
          const f64 vp = std::max(prob.lo[j], dm), vn = std::min(hi_eff[j], -dm);
          u_out[a] = vp; const f64 fp = eval_supp_obj(supp, u_out, m);
          u_out[a] = vn; const f64 fn = eval_supp_obj(supp, u_out, m);
          sgn[a] = (fp <= fn) ? 1 : -1; u_out[a] = (fp <= fn) ? vp : vn;
        } else sgn[a] = (u_out[a] >= 0.0) ? 1 : -1;
      }
      auto eval_sg = [&](const int *sg, f64 *u_dst) -> f64 {
        f64 ls[MAX_WS], hs[MAX_WS];
        for (u64 a = 0ULL; a < m; ++a) {
          const u32 j = supp[a];
          ls[a] = (sg[a] > 0) ? std::max(prob.lo[j], dm) : prob.lo[j];
          hs[a] = (sg[a] > 0) ? hi_eff[j] : std::min(hi_eff[j], -dm);
          if (ls[a] > hs[a]) return iv_pinf();
          u_dst[a] = (sg[a] > 0) ? ls[a] : hs[a];
        }
        return solve_box(ls, hs, u_dst);
      };
      if (any_viol) cur_obj = eval_sg(sgn, u_out);
      u64 bdy[MAX_WS], nb = 0ULL;
      for (u64 a = 0ULL; a < m; ++a) if (can_pos[a] && can_neg[a] && (was_viol[a] || std::fabs(u_out[a]) <= dm * (1.0 + 1e-6))) bdy[nb++] = a;
      if (nb > 0ULL) {
        f64 best_u[MAX_WS], cand_u[MAX_WS];
        for (u64 a = 0ULL; a < m; ++a) { best_u[a] = u_out[a]; cur_sg[a] = sgn[a]; }
        if (nb <= 4ULL) {
          for (u64 mk = 1ULL; mk < (1ULL << nb); ++mk) {
            int tsg[MAX_WS];
            for (u64 a = 0ULL; a < m; ++a) tsg[a] = sgn[a];
            for (u64 k = 0ULL; k < nb; ++k) if (((mk >> k) & 1ULL) != 0ULL) tsg[bdy[k]] = -tsg[bdy[k]];
            const f64 ft = eval_sg(tsg, cand_u);
            if (ft < cur_obj) { cur_obj = ft; for (u64 a = 0ULL; a < m; ++a) best_u[a] = cand_u[a]; }
          }
        } else {
          for (int ps = 0; ps < 2; ++ps) {
            bool imp = false;
            for (u64 k = 0ULL; k < nb; ++k) {
              cur_sg[bdy[k]] = -cur_sg[bdy[k]];
              const f64 ft = eval_sg(cur_sg, cand_u);
              if (ft < cur_obj - 1e-13 * (1.0 + std::fabs(cur_obj))) {
                cur_obj = ft; for (u64 a = 0ULL; a < m; ++a) best_u[a] = cand_u[a]; imp = true;
              } else cur_sg[bdy[k]] = -cur_sg[bdy[k]];
            }
            if (!imp) break;
          }
        }
        for (u64 a = 0ULL; a < m; ++a) u_out[a] = best_u[a];
        cur_obj = eval_supp_obj(supp, u_out, m, r_buf.data());
      }
    }
    return cur_obj;
  }

  bool try_insert_pool(const u32 *supp_in, const f64 *vals_in, u64 m_in) {
    PwqPoolEntry ent;
    std::vector<std::pair<u32, f64>> pairs;
    pairs.reserve((size_t)m_in);
    for (u64 a = 0ULL; a < m_in; ++a) {
      if (vals_in[a] != 0.0 && (!cfg.min_effect || std::fabs(vals_in[a]) >= cfg.delta_min)) {
        pairs.emplace_back(supp_in[a], vals_in[a]);
      }
    }
    if ((cfg.exact_k && pairs.size() != cfg.K) || pairs.size() > cfg.K) return false;
    std::sort(pairs.begin(), pairs.end(), [](const auto &a, const auto &b) { return a.first < b.first; });
    for (size_t i = 0U; i < pairs.size(); ++i) {
      if (i > 0U && pairs[i].first == pairs[i - 1U].first) return false;
      ent.supp.push_back(pairs[i].first); ent.vals.push_back(pairs[i].second);
    }
    u64 err = PWQ1_OK; f64 p_hi = iv_pinf();
    if (!detail::sparse_primal_upper_hi(prob, hi_eff.data(), ent, cfg.K, cfg.exact_k,
                                        cfg.comp_distinct, cfg.min_effect,
                                        cfg.min_effect ? cfg.delta_min : 0.0, p_hi, err)) return false;
    ent.P_hi = p_hi;
    for (size_t i = 0U; i < pool.size(); ++i) {
      if (pool[i].supp == ent.supp) {
        if (!(p_hi < pool[i].P_hi)) return false;
        pool[i] = std::move(ent);
        std::sort(pool.begin(), pool.end(), [](const PwqPoolEntry &a, const PwqPoolEntry &b) { return a.P_hi < b.P_hi; });
        best_P_hi = pool.front().P_hi;
        cutoff_P_hi = (pool.size() == cfg.M) ? pool.back().P_hi : iv_pinf();
        return true;
      }
    }
    if (pool.size() == cfg.M && !(p_hi < pool.back().P_hi)) return false;
    if (pool.size() == cfg.M) pool.back() = std::move(ent);
    else pool.push_back(std::move(ent));
    std::sort(pool.begin(), pool.end(), [](const PwqPoolEntry &a, const PwqPoolEntry &b) { return a.P_hi < b.P_hi; });
    best_P_hi = pool.front().P_hi;
    cutoff_P_hi = (pool.size() == cfg.M) ? pool.back().P_hi : iv_pinf();
    return true;
  }

  void compute_xth_surv(const u8 *assign) {
    const u64 n = prob.n, ps = (u64)surv.size();
    u32 idx4[4]; f64 out4[4]; u64 b = 0ULL;
    for (u64 si = 0ULL; si < ps; ++si) {
      const u32 j = surv[si];
      if (assign && assign[j] == PWQ1_FIXED0) { xth[j] = 0.0; continue; }
      idx4[b++] = j;
      if (b == 4ULL) {
        dot4_cols(prob.X, idx4, th_buf.data(), n, out4);
        xth[idx4[0]] = out4[0]; xth[idx4[1]] = out4[1]; xth[idx4[2]] = out4[2]; xth[idx4[3]] = out4[3];
        b = 0ULL;
      }
    }
    for (u64 t = 0ULL; t < b; ++t) xth[idx4[t]] = dot_n(prob.X + (u64)idx4[t] * n, th_buf.data(), n);
  }

  void run_root_heuristics() {
    const u64 n = prob.n, p = prob.p, K = cfg.K;
    if (!cfg.exact_k) try_insert_pool(nullptr, nullptr, 0ULL);
    auto build_th = [&]() {
      for (u64 i = 0ULL; i < n; ++i) th_buf[i] = pwq_deriv_f(r_buf[i], prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
    };
    auto col_score = [&](u32 j) -> f64 {
      const f64 v = xth[j], den = std::sqrt(std::max(col_L[j] + prob.rho[j], 1e-18));
      f64 sc = 0.0;
      if (v > prob.lam_pos[j] && hi_eff[j] > 0.0) sc = std::max(sc, (v - prob.lam_pos[j]) / den);
      if (-v > prob.lam_neg[j] && prob.lo[j] < 0.0) sc = std::max(sc, (-v - prob.lam_neg[j]) / den);
      return sc;
    };
    auto gather_top = [&](const std::vector<u8> &uc, const std::vector<u8> &ucomp, u32 excl, size_t mk) {
      std::vector<std::pair<f64, u32>> cands;
      if (cfg.comp_distinct) {
        std::vector<f64> bs((size_t)prob.n_comps, -1.0);
        std::vector<u32> bc((size_t)prob.n_comps, 0xFFFFFFFFu);
        for (u32 j : surv) {
          if (uc[j] || j == excl || ucomp[prob.comp_id[j]]) continue;
          const f64 sc = col_score(j);
          if ((sc > 0.0 || cfg.exact_k) && sc > bs[prob.comp_id[j]]) { bs[prob.comp_id[j]] = sc; bc[prob.comp_id[j]] = j; }
        }
        for (u64 cid = 0ULL; cid < prob.n_comps; ++cid) if (bc[cid] != 0xFFFFFFFFu) cands.emplace_back(bs[cid], bc[cid]);
      } else {
        for (u32 j : surv) {
          if (uc[j] || j == excl) continue;
          const f64 sc = col_score(j);
          if (sc > 0.0 || cfg.exact_k) cands.emplace_back(sc, j);
        }
      }
      const size_t kt = std::min<size_t>(cands.size(), mk);
      if (kt == 0U) return std::vector<u32>{};
      std::partial_sort(cands.begin(), cands.begin() + (ptrdiff_t)kt, cands.end(),
                        [](const auto &a, const auto &b) { return a.first > b.first; });
      std::vector<u32> out(kt);
      for (size_t i = 0U; i < kt; ++i) out[i] = cands[i].second;
      return out;
    };
    auto run_omp = [&](int first_rk, bool l2_grad) {
      std::vector<u32> supp; std::vector<f64> vals;
      std::vector<u8> uc((size_t)p, 0u), ucomp((size_t)prob.n_comps, 0u);
      std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
      for (u64 step = 0ULL; step < K; ++step) {
        if (l2_grad) std::memcpy(th_buf.data(), r_buf.data(), (size_t)(n * sizeof(f64)));
        else build_th();
        compute_xth_surv(nullptr);
        auto top_c = gather_top(uc, ucomp, 0xFFFFFFFFu, (step == 0ULL) ? 10U : 8U);
        if (top_c.empty()) break;
        u32 pick = top_c[0];
        if (step == 0ULL && first_rk > 0) {
          if ((size_t)first_rk < top_c.size()) pick = top_c[(size_t)first_rk]; else break;
        } else if (!l2_grad && top_c.size() > 1U) {
          f64 bf = iv_pinf(), u_loc[MAX_WS];
          std::vector<u32> ts = supp; ts.push_back(0u);
          for (size_t c = 0U; c < std::min<size_t>(top_c.size(), 8U); ++c) {
            ts.back() = top_c[c];
            const f64 f = solve_active_pwq(ts.data(), ts.size(), u_loc, cfg.exact_k);
            if (std::isfinite(f)) try_insert_pool(ts.data(), u_loc, ts.size());
            if (f < bf) { bf = f; pick = top_c[c]; }
          }
        }
        supp.push_back(pick); uc[pick] = 1u; if (cfg.comp_distinct) ucomp[prob.comp_id[pick]] = 1u;
        vals.resize(supp.size());
        const f64 f_omp = solve_active_pwq(supp.data(), supp.size(), vals.data(), cfg.exact_k);
        if (std::isfinite(f_omp)) {
          try_insert_pool(supp.data(), vals.data(), supp.size());
          eval_supp_obj(supp.data(), vals.data(), supp.size(), r_buf.data());
        } else {
          std::fill(vals.begin(), vals.end(), 0.0);
          std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
        }
      }
      return supp;
    };
    auto polish_1swap = [&](std::vector<u32> supp, int max_sw) {
      if (supp.empty()) return supp;
      f64 u_cur[MAX_WS], best_f = solve_active_pwq(supp.data(), supp.size(), u_cur, cfg.exact_k);
      if (std::isfinite(best_f)) try_insert_pool(supp.data(), u_cur, supp.size());
      for (int sw = 0; sw < max_sw && !time_exceeded(); ++sw) {
        bool imp = false;
        for (size_t pos = 0U; pos < supp.size(); ++pos) {
          std::vector<u32> base; std::vector<u8> uc((size_t)p, 0u), ucomp((size_t)prob.n_comps, 0u);
          for (size_t a = 0U; a < supp.size(); ++a) if (a != pos) {
            base.push_back(supp[a]); uc[supp[a]] = 1u; if (cfg.comp_distinct) ucomp[prob.comp_id[supp[a]]] = 1u;
          }
          f64 u_b[MAX_WS];
          if (!base.empty()) {
            const f64 fb = solve_active_pwq(base.data(), base.size(), u_b, cfg.exact_k);
            if (std::isfinite(fb)) eval_supp_obj(base.data(), u_b, base.size(), r_buf.data());
            else std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
          } else std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
          build_th(); compute_xth_surv(nullptr);
          auto top_c = gather_top(uc, ucomp, supp[pos], 20U);
          if (cfg.comp_distinct) {
            const u32 cid = prob.comp_id[supp[pos]];
            std::vector<std::pair<f64, u32>> reps;
            for (u32 k = comp_off[cid]; k < comp_off[cid + 1ULL]; ++k) if (comp_cols[k] != supp[pos]) reps.emplace_back(col_score(comp_cols[k]), comp_cols[k]);
            const size_t kr = std::min<size_t>(reps.size(), 4U);
            if (kr > 0U) {
              std::partial_sort(reps.begin(), reps.begin() + (ptrdiff_t)kr, reps.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
              for (size_t i = 0U; i < kr; ++i) if (std::find(top_c.begin(), top_c.end(), reps[i].second) == top_c.end()) top_c.push_back(reps[i].second);
            }
          }
          if (top_c.empty()) continue;
          base.push_back(0u); u32 best_j = supp[pos];
          for (u32 cj : top_c) {
            base.back() = cj;
            const f64 f = solve_active_pwq(base.data(), base.size(), u_cur, cfg.exact_k);
            if (std::isfinite(f)) try_insert_pool(base.data(), u_cur, base.size());
            if (f < best_f - 1e-12 * (1.0 + std::fabs(best_f))) { best_f = f; best_j = cj; imp = true; }
          }
          if (best_j != supp[pos]) supp[pos] = best_j;
        }
        if (!imp) break;
      }
      return supp;
    };

    auto s0 = polish_1swap(run_omp(0, false), 4);
    auto s_l2 = run_omp(0, true);
    if (s_l2 != s0) (void)polish_1swap(s_l2, 2);
    for (int rk = 1; rk <= 3 && !time_exceeded(); ++rk) (void)polish_1swap(run_omp(rk, false), 2);
    if (!pool.empty() && !time_exceeded()) (void)polish_1swap(pool.front().supp, 3);
    if (!pool.empty() && pool.front().supp.size() >= 2U && !time_exceeded()) {
      std::vector<u32> cands;
      for (const auto &pe : pool) for (u32 j : pe.supp) cands.push_back(j);
      std::sort(cands.begin(), cands.end());
      cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
      if (cands.size() > 24U) cands.resize(24U);
      std::vector<u32> best_s = pool.front().supp;
      f64 u_tmp[MAX_WS], best_f = solve_active_pwq(best_s.data(), best_s.size(), u_tmp, cfg.exact_k);
      bool imp2 = false;
      for (size_t a = 0U; a < best_s.size() && !imp2 && !time_exceeded(); ++a) {
        for (size_t b = a + 1U; b < best_s.size() && !imp2 && !time_exceeded(); ++b) {
          std::vector<u32> base; std::vector<u8> uc((size_t)prob.n_comps, 0u);
          for (size_t t = 0U; t < best_s.size(); ++t) if (t != a && t != b) {
            base.push_back(best_s[t]); if (cfg.comp_distinct) uc[prob.comp_id[best_s[t]]] = 1u;
          }
          base.push_back(0u); base.push_back(0u);
          for (size_t i1 = 0U; i1 < cands.size() && !time_exceeded(); ++i1) {
            const u32 j1 = cands[i1];
            if ((cfg.comp_distinct && uc[prob.comp_id[j1]]) || std::find(base.begin(), base.end() - 2, j1) != base.end() - 2) continue;
            for (size_t i2 = i1 + 1U; i2 < cands.size(); ++i2) {
              const u32 j2 = cands[i2];
              if ((cfg.comp_distinct && (uc[prob.comp_id[j2]] || prob.comp_id[j1] == prob.comp_id[j2])) ||
                  std::find(base.begin(), base.end() - 2, j2) != base.end() - 2) continue;
              base[base.size() - 2U] = j1; base[base.size() - 1U] = j2;
              const f64 f = solve_active_pwq(base.data(), base.size(), u_tmp, cfg.exact_k);
              if (std::isfinite(f)) try_insert_pool(base.data(), u_tmp, base.size());
              if (f < best_f - 1e-11 * (1.0 + std::fabs(best_f))) { best_f = f; best_s = base; imp2 = true; break; }
            }
          }
        }
      }
      if (imp2) (void)polish_1swap(best_s, 2);
    }
  }

  void update_persp_col(u32 j, f64 mu) {
    const f64 leff = prob.lam0[j] + mu, rj = prob.rho[j];
    auto set_half = [&](f64 lam1, f64 bound, f64 &tau, f64 &sl) {
      if (leff == 0.0 || bound <= 0.0) { tau = 0.0; sl = lam1; }
      else if (rj == 0.0) { tau = bound; sl = iv_is_finite(bound) ? (lam1 + leff / bound) : lam1; }
      else {
        const f64 t = std::sqrt(2.0 * leff / rj);
        if (iv_is_finite(bound) && t > bound) { tau = bound; sl = lam1 + leff / bound + 0.5 * rj * bound; }
        else { tau = t; sl = lam1 + std::sqrt(2.0 * leff * rj); }
      }
    };
    set_half(prob.lam_pos[j], hi_eff[j], tau_pos[j], slope_pos[j]);
    set_half(prob.lam_neg[j], -prob.lo[j], tau_neg[j], slope_neg[j]);
  }

  f64 persp_prox_1d(u32 j, u8 ast, f64 cj, f64 g, f64 mu) const {
    if (ast == PWQ1_FIXED0) return 0.0;
    const f64 rj = prob.rho[j], lp = prob.lam_pos[j], ln = prob.lam_neg[j], lj = prob.lo[j], hj = hi_eff[j];
    if (ast == PWQ1_FIXED1 || (prob.lam0[j] == 0.0 && mu == 0.0)) {
      const f64 lo_e = (cfg.min_effect && ast == PWQ1_FIXED1 && lj >= 0.0) ? std::max(lj, cfg.delta_min) : lj;
      return prox_box_l1(g, cj + rj, lp, ln, lo_e, hj);
    }
    if (!(cj + rj > 1e-18)) return iv_clamp(0.0, lj, hj);
    if (g > slope_pos[j] && hj > 0.0) {
      const f64 tp = tau_pos[j];
      if (cj > 1e-18 && (g - slope_pos[j]) <= cj * tp) return std::min((g - slope_pos[j]) / cj, hj);
      if (tp < hj && (cj + rj) > 1e-18) return std::min(std::max((g - lp) / (cj + rj), tp), hj);
      return iv_is_finite(hj) ? hj : 0.0;
    }
    if (g < -slope_neg[j] && lj < 0.0) {
      const f64 gt = -g, tn = tau_neg[j], nb = -lj;
      if (cj > 1e-18 && (gt - slope_neg[j]) <= cj * tn) return -std::min((gt - slope_neg[j]) / cj, nb);
      if (tn < nb && (cj + rj) > 1e-18) return -std::min(std::max((gt - ln) / (cj + rj), tn), nb);
      return iv_is_finite(lj) ? lj : 0.0;
    }
    return 0.0;
  }

  f64 fast_psi(u32 j, f64 v, bool is_fixed1) const {
    const f64 dmin = cfg.min_effect ? cfg.delta_min : 0.0;
    const f64 rj = prob.rho[j], lj = prob.lo[j], hj = hi_eff[j];
    const f64 a_pos = std::max(std::max(lj, 0.0), dmin), a_neg = std::max(std::max(-hj, 0.0), dmin);
    const bool hp = (dmin > 0.0) ? (hj >= a_pos && hj > 0.0) : (hj >= 0.0);
    const bool hn = (dmin > 0.0) ? ((-lj) >= a_neg && lj < 0.0) : (lj <= 0.0);
    if (!hp && !hn) return is_fixed1 ? iv_ninf() : 0.0;
    auto hc = [&](f64 bc, f64 a, f64 b) -> f64 {
      if (b == 0.0) return 0.0;
      if (rj == 0.0) return (!iv_is_finite(b)) ? ((bc > 0.0) ? iv_pinf() : bc * a) : ((bc >= 0.0) ? bc * b : bc * a);
      if (bc <= rj * a) return (a == 0.0) ? 0.0 : (bc * a - 0.5 * rj * a * a);
      if (iv_is_finite(b) && bc >= rj * b) return bc * b - 0.5 * rj * b * b;
      return 0.5 * bc * bc / rj;
    };
    return std::max(hp ? hc(v - prob.lam_pos[j], a_pos, hj) : iv_ninf(),
                    hn ? hc(-v - prob.lam_neg[j], a_neg, -lj) : iv_ninf());
  }

  f64 select_mu_topr(const u8 *assign, u64 r_rem) {
    if (r_rem == 0ULL) return 0.0;
    std::vector<f64> vals;
    if (cfg.comp_distinct) {
      vals.reserve((size_t)prob.n_comps);
      for (u64 c = 0ULL; c < prob.n_comps; ++c) if (cl_g[c] > 0.0) vals.push_back(cl_g[c]);
    } else {
      vals.reserve(surv.size());
      for (u32 j : surv) if ((assign[j] == PWQ1_UNDEC || assign[j] >= PWQ1_MP_BASE) && g_scores[j] > 0.0) vals.push_back(g_scores[j]);
    }
    if (vals.size() <= r_rem) return 0.0;
    std::nth_element(vals.begin(), vals.begin() + (ptrdiff_t)r_rem, vals.end(), std::greater<f64>());
    return std::max(0.0, vals[r_rem]);
  }

  void solve_ws_persp_pwq(const u8 *assign, const u32 *ws, u64 m, f64 *bw, f64 mu) {
    if (m == 0ULL) return;
    const u64 n = prob.n;
    for (u64 a = 0ULL; a < m; ++a) update_persp_col(ws[a], mu);
    std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
    for (u64 a = 0ULL; a < m; ++a) if (bw[a] != 0.0) {
      const f64 *xa = prob.X + (u64)ws[a] * n, ba = bw[a];
      for (u64 i = 0ULL; i < n; ++i) r_buf[i] -= ba * xa[i];
    }
    auto cd_res = [&](int n_sw) {
      for (int sw = 0; sw < n_sw; ++sw) {
        f64 md = 0.0;
        for (u64 a = 0ULL; a < m; ++a) {
          const u32 j = ws[a]; const f64 *xj = prob.X + (u64)j * n;
          f64 gj = 0.0;
          for (u64 i = 0ULL; i < n; ++i) gj += xj[i] * pwq_deriv_f(r_buf[i], prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
          const f64 ob = bw[a], nb = persp_prox_1d(j, assign[j], col_L[j], col_L[j] * ob + gj, mu), d = nb - ob;
          if (d != 0.0) { bw[a] = nb; for (u64 i = 0ULL; i < n; ++i) r_buf[i] -= d * xj[i]; md = std::max(md, std::fabs(d)); }
        }
        if (md < 1e-11) break;
      }
    };
    cd_res(4);
    f64 H[MAX_WS * MAX_WS], rhs[MAX_WS], bw_act[MAX_WS], wgrad[MAX_WS];
    u32 act_pos[MAX_WS];
    for (int outer = 0; outer < 4; ++outer) {
      u64 ac = 0ULL;
      for (u64 a = 0ULL; a < m; ++a) if (bw[a] != 0.0 || assign[ws[a]] == PWQ1_FIXED1) act_pos[ac++] = (u32)a;
      if (ac == 0ULL || ac > 24ULL) { cd_res(4); break; }
      for (u64 i = 0ULL; i < n; ++i) {
        const f64 ri = r_buf[i], hv = pwq_curv_f(ri, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
        h_buf[i] = hv; c_buf[i] = hv * (prob.y[i] - ri) + pwq_deriv_f(ri, prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
      }
      for (u64 a = 0ULL; a < ac; ++a) {
        const f64 *xa = prob.X + (u64)ws[act_pos[a]] * n;
        rhs[a] = dot_n(xa, c_buf.data(), n); bw_act[a] = bw[act_pos[a]];
        for (u64 b = a; b < ac; ++b) {
          const f64 *xb = prob.X + (u64)ws[act_pos[b]] * n;
          f64 s = 0.0; for (u64 i = 0ULL; i < n; ++i) s += h_buf[i] * xa[i] * xb[i];
          H[a * ac + b] = H[b * ac + a] = s;
        }
        if (H[a * ac + a] < 1e-12) H[a * ac + a] += 1e-12;
      }
      for (u64 a = 0ULL; a < ac; ++a) { f64 g = rhs[a]; for (u64 b = 0ULL; b < ac; ++b) g -= H[a * ac + b] * bw_act[b]; wgrad[a] = g; }
      for (int sw = 0; sw < 20; ++sw) {
        f64 md = 0.0;
        for (u64 a = 0ULL; a < ac; ++a) {
          const f64 ob = bw_act[a], diag = H[a * ac + a];
          const f64 nb = persp_prox_1d(ws[act_pos[a]], assign[ws[act_pos[a]]], diag, wgrad[a] + diag * ob, mu), d = nb - ob;
          if (d != 0.0) { bw_act[a] = nb; for (u64 b = 0ULL; b < ac; ++b) wgrad[b] -= d * H[a * ac + b]; md = std::max(md, std::fabs(d)); }
        }
        if (md < 1e-12) break;
      }
      f64 max_d = 0.0;
      for (u64 a = 0ULL; a < ac; ++a) {
        const f64 d = bw_act[a] - bw[act_pos[a]]; max_d = std::max(max_d, std::fabs(d));
        if (d != 0.0) {
          bw[act_pos[a]] = bw_act[a];
          const f64 *xa = prob.X + (u64)ws[act_pos[a]] * n;
          for (u64 i = 0ULL; i < n; ++i) r_buf[i] -= d * xa[i];
        }
      }
      if (max_d < 1e-10) break;
      cd_res(2);
    }
  }

  struct NodeEval {
    bool pruned = false, infeas = false, close_leaf = false, need_collapse0 = false, has_screen = false;
    f64 D_lo = -std::numeric_limits<f64>::infinity(), mu_out = 0.0, scr_mu = 0.0;
    u32 bvar = 0xFFFFFFFFu; u64 k1_out = 0ULL;
    std::vector<f64> cert_theta, scr_theta;
    std::vector<PwqScrOp> scr_ops;
  };

  void shrink_unbounded_l1_theta(f64 *th, const u8 *asgn) const {
    if (!has_unbounded_l1) return;
    const u64 n = prob.n, p = prob.p;
    f64 tt_lo = 0.0, tt_hi = 0.0;
    if (!iv_norm2_sq_f64(th, n, &tt_lo, &tt_hi)) return;
    const f64 ct_hi = f64_mul_hi(n_coeff_hi, f64_sqrt_hi(tt_hi));
    if (!iv_is_finite(ct_hi)) return;
    f64 a_safe = 1.0;
    auto cap_side = [&](f64 val, f64 lam, f64 err_hi) {
      if (f64_sub_hi(val, lam) <= 0.0) return;
      const f64 den = f64_add_hi(val, f64_mul_hi(4.0, err_hi));
      if (lam > 0.0 && iv_is_finite(den) && den > 0.0) {
        const f64 r = f64_div_lo(f64_next_dn(lam), den);
        if (iv_is_finite(r) && r >= 0.0) a_safe = std::min(a_safe, r * (1.0 - 1e-12));
      } else a_safe = 0.0;
    };
    for (u64 j = 0ULL; j < p; ++j) {
      if (asgn[j] == PWQ1_FIXED0 || prob.rho[j] != 0.0) continue;
      const bool up = !iv_is_finite(hi_eff[j]), un = !iv_is_finite(prob.lo[j]);
      if (!up && !un) continue;
      const f64 err_hi = f64_add_hi(f64_mul_hi(col_norm_hi[j], ct_hi), eta_n);
      f64 v_lo = 0.0, v_hi = 0.0;
      if (!iv_dot_norm_f64(prob.X + j * n, th, n, err_hi, &v_lo, &v_hi)) continue;
      if (up) cap_side(v_hi, prob.lam_pos[j], err_hi);
      if (un) cap_side(-v_lo, prob.lam_neg[j], err_hi);
    }
    if (a_safe < 1.0) {
      a_safe = std::max(0.0, a_safe);
      for (u64 i = 0ULL; i < n; ++i) th[i] = iv_clamp(a_safe * th[i], prob.d_lo[i], prob.d_hi[i]);
    }
  }

  NodeEval eval_node(std::vector<u8> &assign, u64 &must_mask, f64 mu_hint, bool is_root) {
    NodeEval ev;
    const u64 n = prob.n, p = prob.p, K = cfg.K;
    const f64 dmin = cfg.min_effect ? cfg.delta_min : 0.0;
    u64 n_undec_cur = 0ULL;

    auto check_feas = [&]() -> bool {
      u64 k1 = 0ULL, n_und = 0ULL, n_avail = 0ULL, mp_c[64] = {0ULL};
      std::vector<u8> cav(cfg.comp_distinct ? (size_t)prob.n_comps : 0U, 0u);
      for (u32 j : surv) {
        const u8 ast = assign[j];
        if (ast != PWQ1_FIXED0) {
          if (cfg.comp_distinct) { if (!cav[prob.comp_id[j]]) { cav[prob.comp_id[j]] = 1u; ++n_avail; } }
          else ++n_avail;
        }
        if (ast == PWQ1_FIXED1) {
          ++k1;
          if (cfg.min_effect) { if (prob.lo[j] > -dmin && hi_eff[j] < dmin) return false; }
          else if (prob.lo[j] == 0.0 && hi_eff[j] == 0.0) return false;
        } else if (ast >= PWQ1_MP_BASE) {
          const u64 g = (u64)(ast - PWQ1_MP_BASE); if (g < 64ULL) ++mp_c[g];
        } else if (ast == PWQ1_UNDEC) ++n_und;
      }
      ev.k1_out = k1; n_undec_cur = n_und;
      if (k1 + (u64)__builtin_popcountll(must_mask) > K) return false;
      for (u64 g = 0ULL; g < 64ULL; ++g) if (((must_mask >> g) & 1ULL) != 0ULL && mp_c[g] == 0ULL) return false;
      return !cfg.exact_k || n_avail >= K;
    };

    auto solve_closed_leaf = [&]() {
      ev.need_collapse0 = (ev.k1_out == K && n_undec_cur > 0ULL);
      std::vector<u32> f1;
      for (u64 j = 0ULL; j < p; ++j) if (assign[j] == PWQ1_FIXED1) f1.push_back((u32)j);
      f64 u_leaf[MAX_WS];
      if (!f1.empty()) {
        const f64 f_leaf = solve_active_pwq(f1.data(), f1.size(), u_leaf, true);
        if (std::isfinite(f_leaf)) {
          try_insert_pool(f1.data(), u_leaf, f1.size());
          if (!cfg.min_effect) {
            bool any_z = false;
            for (size_t a = 0U; a < f1.size(); ++a) if (u_leaf[a] == 0.0) any_z = true;
            if (any_z) {
              f64 u_eps[MAX_WS]; bool ok = true;
              for (size_t a = 0U; a < f1.size(); ++a) {
                if (u_leaf[a] != 0.0) u_eps[a] = u_leaf[a];
                else if (hi_eff[f1[a]] > 0.0) u_eps[a] = std::min(1e-11, hi_eff[f1[a]]);
                else if (prob.lo[f1[a]] < 0.0) u_eps[a] = std::max(-1e-11, prob.lo[f1[a]]);
                else { ok = false; break; }
              }
              if (ok) try_insert_pool(f1.data(), u_eps, f1.size());
            }
          }
          eval_supp_obj(f1.data(), u_leaf, f1.size(), r_buf.data());
        } else {
          std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
        }
      } else {
        if (!cfg.exact_k) try_insert_pool(nullptr, nullptr, 0ULL);
        std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
      }
      for (u64 i = 0ULL; i < n; ++i) th_buf[i] = pwq_deriv_f(r_buf[i], prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
      std::vector<u8> la((size_t)p, PWQ1_FIXED0);
      for (u32 j : f1) la[j] = PWQ1_FIXED1;
      f64 d_lo = iv_ninf(); u64 err = PWQ1_OK;
      bool ok_d = false;
      for (int att = 0; att < 3; ++att) {
        if (has_unbounded_l1) shrink_unbounded_l1_theta(th_buf.data(), la.data());
        err = PWQ1_OK;
        ok_d = detail::eval_node_dual_bound_iv(
            prob, hi_eff.data(), col_norm_hi.data(), n_coeff_hi, eta_n, la.data(), 0ULL, K,
            cfg.comp_distinct, dmin, 0.0, th_buf.data(), d_lo, nullptr, nullptr, nullptr, nullptr, err);
        if (ok_d || !has_unbounded_l1 || err != PWQ1_ERR_DUAL_INFEAS) break;
      }
      ev.D_lo = ok_d ? d_lo : iv_ninf(); ev.mu_out = 0.0;
      ev.cert_theta.assign(th_buf.data(), th_buf.data() + n);
      f64 leaf_cut = (pool.size() == cfg.M) ? cutoff_P_hi : iv_pinf();
      for (const auto &pe : pool) if (pe.supp == f1) { leaf_cut = pe.P_hi; break; }
      if (ok_d && iv_is_finite(leaf_cut) && f64_sub_hi(leaf_cut, d_lo) <= tol_eff(leaf_cut)) {
        ev.pruned = true; ev.close_leaf = true;
      }
    };

    if (!check_feas()) { ev.infeas = true; ev.pruned = true; return ev; }
    if (must_mask == 0ULL && (ev.k1_out == K || n_undec_cur == 0ULL)) { solve_closed_leaf(); return ev; }

    std::vector<u32> ws; std::vector<u8> in_ws((size_t)p, 0u);
    auto add_ws = [&](u32 j) { if (ws.size() < MAX_WS && !in_ws[j] && assign[j] != PWQ1_FIXED0) { in_ws[j] = 1u; ws.push_back(j); } };
    for (u32 j : surv) if (assign[j] == PWQ1_FIXED1) add_ws(j);
    if (!pool.empty()) for (u32 j : pool.front().supp) add_ws(j);
    std::vector<f64> bw(ws.size(), 0.0);
    {
      std::vector<u32> f1;
      for (u32 j : ws) if (assign[j] == PWQ1_FIXED1) f1.push_back(j);
      if (!f1.empty()) {
        f64 u_f1[MAX_WS];
        const f64 ff1 = solve_active_pwq(f1.data(), f1.size(), u_f1, false);
        if (std::isfinite(ff1)) {
          eval_supp_obj(f1.data(), u_f1, f1.size(), r_buf.data());
          for (size_t a = 0U; a < f1.size(); ++a) for (size_t b = 0U; b < ws.size(); ++b) if (ws[b] == f1[a]) bw[b] = u_f1[a];
        } else std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
      } else std::memcpy(r_buf.data(), prob.y, (size_t)(n * sizeof(f64)));
    }
    for (u64 i = 0ULL; i < n; ++i) th_buf[i] = pwq_deriv_f(r_buf[i], prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
    compute_xth_surv(assign.data());
    {
      std::vector<std::pair<f64, u32>> sc;
      for (u32 j : surv) if (assign[j] != PWQ1_FIXED0 && !in_ws[j]) {
        const f64 psi = fast_psi(j, xth[j], false) - prob.lam0[j];
        if (psi > 0.0) sc.emplace_back(psi, j);
      }
      const size_t ka = std::min<size_t>(sc.size(), (size_t)std::max<u64>(2ULL * K, 12ULL));
      if (ka > 0U) {
        std::partial_sort(sc.begin(), sc.begin() + (ptrdiff_t)ka, sc.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
        for (size_t i = 0U; i < ka; ++i) add_ws(sc[i].second);
      }
    }
    bw.resize(ws.size(), 0.0);

    const u64 r_rem = K - ev.k1_out;
    f64 mu = (mu_hint > 0.0 && iv_is_finite(mu_hint)) ? mu_hint : 0.0;
    if (mu == 0.0) {
      if (cfg.comp_distinct) std::fill(cl_g.begin(), cl_g.end(), 0.0);
      for (u32 j : surv) {
        g_scores[j] = 0.0;
        if (assign[j] == PWQ1_UNDEC || assign[j] >= PWQ1_MP_BASE) {
          const f64 gv = std::max(0.0, fast_psi(j, xth[j], false) - prob.lam0[j]);
          g_scores[j] = gv;
          if (cfg.comp_distinct && assign[j] == PWQ1_UNDEC && gv > cl_g[prob.comp_id[j]]) cl_g[prob.comp_id[j]] = gv;
        }
      }
      mu = select_mu_topr(assign.data(), r_rem);
    }

    auto eval_fast_d = [&](f64 a_sc, f64 yth0, f64 fstar0, f64 &mu_o) -> f64 {
      if (cfg.comp_distinct) std::fill(cl_g.begin(), cl_g.end(), 0.0);
      f64 mp_m[64]; u64 mp_c[64];
      if (must_mask != 0ULL) for (u64 g = 0ULL; g < 64ULL; ++g) { mp_m[g] = iv_ninf(); mp_c[g] = 0ULL; }
      f64 fix_l0 = 0.0, fix_c = 0.0;
      for (u32 j : surv) {
        g_scores[j] = 0.0; const u8 ast = assign[j];
        if (ast == PWQ1_FIXED0) continue;
        const f64 psi = fast_psi(j, a_sc * xth[j], ast == PWQ1_FIXED1);
        if (!iv_is_finite(psi)) { mu_o = 0.0; return iv_ninf(); }
        if (ast == PWQ1_FIXED1) { fix_l0 += prob.lam0[j]; fix_c += psi; }
        else {
          const f64 gv = psi - prob.lam0[j], gp = (gv > 0.0) ? gv : 0.0;
          g_scores[j] = gp;
          if (ast >= PWQ1_MP_BASE) {
            const u64 g = (u64)(ast - PWQ1_MP_BASE);
            if (g < 64ULL) { if (mp_c[g] == 0ULL || gv > mp_m[g]) mp_m[g] = gv; ++mp_c[g]; }
          } else if (cfg.comp_distinct && gp > cl_g[prob.comp_id[j]]) cl_g[prob.comp_id[j]] = gp;
        }
      }
      const f64 ma = select_mu_topr(assign.data(), r_rem); mu_o = ma;
      f64 exc = 0.0, bonus = 0.0;
      if (cfg.comp_distinct) { for (u64 c = 0ULL; c < prob.n_comps; ++c) if (cl_g[c] > ma) exc += cl_g[c] - ma; }
      else { for (u32 j : surv) if ((assign[j] == PWQ1_UNDEC || assign[j] >= PWQ1_MP_BASE) && g_scores[j] > ma) exc += g_scores[j] - ma; }
      if (must_mask != 0ULL) for (u64 g = 0ULL; g < 64ULL; ++g) if (((must_mask >> g) & 1ULL) != 0ULL && mp_c[g] > 0ULL) {
        if (mp_m[g] < ma) bonus += ma - mp_m[g]; else if (cfg.comp_distinct && mp_m[g] > ma) exc += mp_m[g] - ma;
      }
      return a_sc * yth0 - a_sc * a_sc * fstar0 + fix_l0 + bonus - fix_c - (f64)r_rem * ma - exc;
    };

    f64 best_fast_d = iv_ninf(), best_mu = mu;
    std::vector<f64> best_theta((size_t)n, 0.0);
    for (int rd = 0; rd < (is_root ? 7 : 4); ++rd) {
      solve_ws_persp_pwq(assign.data(), ws.data(), ws.size(), bw.data(), mu);
      for (u64 i = 0ULL; i < n; ++i) th_buf[i] = pwq_deriv_f(r_buf[i], prob.w_pos[i], prob.w_neg[i], prob.d_lo[i], prob.d_hi[i]);
      compute_xth_surv(assign.data());
      f64 a_max = 2.0;
      if (prob.has_finite_cap) {
        for (u64 i = 0ULL; i < n; ++i) {
          if (th_buf[i] > 0.0 && iv_is_finite(prob.d_hi[i])) a_max = std::min(a_max, prob.d_hi[i] / th_buf[i]);
          else if (th_buf[i] < 0.0 && iv_is_finite(prob.d_lo[i])) a_max = std::min(a_max, prob.d_lo[i] / th_buf[i]);
        }
        a_max = std::max(0.0, a_max * (1.0 - 1e-12));
      }
      if (has_unbounded_l1) {
        const f64 ct_est = n_coeff_hi * std::sqrt(std::max(0.0, dot_n(th_buf.data(), th_buf.data(), n)));
        for (u32 j : surv) if (assign[j] != PWQ1_FIXED0 && prob.rho[j] == 0.0) {
          const f64 err_j = col_norm_hi[j] * ct_est + eta_n;
          if (!iv_is_finite(hi_eff[j]) && xth[j] + 4.0 * err_j > 0.0) a_max = std::min(a_max, prob.lam_pos[j] / (xth[j] + 4.0 * err_j));
          if (!iv_is_finite(prob.lo[j]) && -xth[j] + 4.0 * err_j > 0.0) a_max = std::min(a_max, prob.lam_neg[j] / (-xth[j] + 4.0 * err_j));
        }
        a_max = std::max(0.0, a_max * (1.0 - 1e-12));
      }
      const f64 yth0 = dot_n(prob.y, th_buf.data(), n);
      f64 fstar0 = 0.0;
      for (u64 i = 0ULL; i < n; ++i) fstar0 += pwq_eval_f_star(th_buf[i], prob.w_pos[i], prob.w_neg[i]);
      f64 mu1 = 0.0, best_a = std::min(1.0, a_max), best_da = eval_fast_d(best_a, yth0, fstar0, mu1), best_mu_a = mu1;
      if (a_max > 1e-12) {
        const f64 gr = 0.6180339887498949;
        f64 lo_a = 0.0, hi_a = a_max, ca = hi_a - gr * hi_a, da = gr * hi_a, muc = 0.0, mud = 0.0;
        f64 fc = eval_fast_d(ca, yth0, fstar0, muc), fd = eval_fast_d(da, yth0, fstar0, mud);
        if (fc > best_da) { best_da = fc; best_a = ca; best_mu_a = muc; }
        if (fd > best_da) { best_da = fd; best_a = da; best_mu_a = mud; }
        for (int gs = 0; gs < 12; ++gs) {
          if (fc < fd) {
            lo_a = ca; ca = da; fc = fd; muc = mud; da = lo_a + gr * (hi_a - lo_a);
            fd = eval_fast_d(da, yth0, fstar0, mud);
            if (fd > best_da) { best_da = fd; best_a = da; best_mu_a = mud; }
          } else {
            hi_a = da; da = ca; fd = fc; mud = muc; ca = hi_a - gr * (hi_a - lo_a);
            fc = eval_fast_d(ca, yth0, fstar0, muc);
            if (fc > best_da) { best_da = fc; best_a = ca; best_mu_a = muc; }
          }
        }
      }
      if (best_da > best_fast_d) {
        best_fast_d = best_da; best_mu = best_mu_a;
        for (u64 i = 0ULL; i < n; ++i) best_theta[i] = iv_clamp(best_a * th_buf[i], prob.d_lo[i], prob.d_hi[i]);
      }
      const f64 ref_p = (pool.size() == cfg.M) ? cutoff_P_hi : iv_pinf();
      if (iv_is_finite(ref_p) && iv_is_finite(best_fast_d) && (ref_p - best_fast_d) <= tol_eff(ref_p)) break;
      f64 mu_ws = best_mu_a;
      (void)eval_fast_d(std::min(1.0, a_max), yth0, fstar0, mu_ws);
      std::vector<std::pair<f64, u32>> viol;
      for (u32 j : surv) if (!in_ws[j] && assign[j] != PWQ1_FIXED0 && g_scores[j] > mu_ws * 1.001 + 1e-12) viol.emplace_back(g_scores[j], j);
      bool added = false;
      if (!viol.empty() && ws.size() < MAX_WS) {
        const size_t ka = std::min<size_t>(viol.size(), std::min<size_t>(8U, MAX_WS - ws.size()));
        std::partial_sort(viol.begin(), viol.begin() + (ptrdiff_t)ka, viol.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
        for (size_t i = 0U; i < ka; ++i) { add_ws(viol[i].second); added = true; }
        bw.resize(ws.size(), 0.0);
      }
      const f64 mu_prev = mu; mu = 0.5 * mu + 0.5 * best_mu_a;
      if (!added && std::fabs(mu - mu_prev) <= 1e-4 * (1.0 + mu)) break;
    }

    f64 best_d_lo = iv_ninf(), best_mp_max[64] = {0.0}; u64 best_mp_cnt[64] = {0ULL}, err = PWQ1_OK;
    std::vector<f64> best_cj, best_dhp;
    {
      f64 d_lo = iv_ninf();
      for (int att = 0; att < 2; ++att) {
        err = PWQ1_OK;
        if (detail::eval_node_dual_bound_iv(prob, hi_eff.data(), col_norm_hi.data(), n_coeff_hi, eta_n,
                                            assign.data(), must_mask, K, cfg.comp_distinct, dmin,
                                            best_mu, best_theta.data(), d_lo, &best_cj, &best_dhp,
                                            best_mp_max, best_mp_cnt, err)) {
          best_d_lo = d_lo; break;
        }
        if (!has_unbounded_l1 || err != PWQ1_ERR_DUAL_INFEAS) break;
        shrink_unbounded_l1_theta(best_theta.data(), assign.data());
      }
    }
    auto try_prune = [&]() -> bool {
      const f64 ref_p = (pool.size() == cfg.M) ? cutoff_P_hi : iv_pinf();
      if (iv_is_finite(ref_p) && iv_is_finite(best_d_lo) && f64_sub_hi(ref_p, best_d_lo) <= tol_eff(ref_p)) {
        ev.pruned = true; ev.D_lo = best_d_lo; ev.mu_out = best_mu; ev.cert_theta = std::move(best_theta);
        return true;
      }
      return false;
    };
    if (try_prune()) return ev;

    {
      std::vector<std::pair<f64, u32>> rc;
      for (size_t a = 0U; a < ws.size(); ++a) {
        if (assign[ws[a]] == PWQ1_FIXED1) rc.emplace_back(1e30 + std::fabs(bw[a]), ws[a]);
        else if (std::fabs(bw[a]) > 1e-10) rc.emplace_back(std::fabs(bw[a]), ws[a]);
      }
      if (!rc.empty()) {
        std::sort(rc.begin(), rc.end(), [](const auto &a, const auto &b) { return a.first > b.first; });
        std::vector<u32> sp; std::vector<u8> uc((size_t)prob.n_comps, 0u);
        for (const auto &pr : rc) {
          if (sp.size() >= K) break;
          if (cfg.comp_distinct && uc[prob.comp_id[pr.second]]) continue;
          sp.push_back(pr.second); if (cfg.comp_distinct) uc[prob.comp_id[pr.second]] = 1u;
        }
        if (!sp.empty()) {
          f64 u_rnd[MAX_WS];
          const f64 f_rnd = solve_active_pwq(sp.data(), sp.size(), u_rnd, cfg.exact_k);
          if (std::isfinite(f_rnd)) try_insert_pool(sp.data(), u_rnd, sp.size());
        }
      }
    }
    if (try_prune()) return ev;

    if (cfg.use_screening && pool.size() == cfg.M && iv_is_finite(best_d_lo) && best_cj.size() == (size_t)p) {
      const f64 raw_gap = f64_sub_hi(cutoff_P_hi, best_d_lo);
      if (iv_is_finite(raw_gap)) {
        const f64 gap_hi = (raw_gap > 0.0) ? raw_gap : 0.0;
        std::vector<PwqScrOp> ops; const u64 mm0 = must_mask;
        for (u32 j : surv) if (assign[j] == PWQ1_UNDEC) {
          const f64 sum_hi = f64_add_hi(best_cj[j], gap_hi), thr_lo = f64_add_lo(prob.lam0[j], best_mu);
          if (iv_is_finite(sum_hi) && iv_is_finite(thr_lo) && sum_hi < thr_lo) {
            assign[j] = PWQ1_FIXED0; ops.push_back(PwqScrOp{(u8)PWQ1_SCR_KIND_FIX0, 0u, j});
          }
        }
        if (!cfg.comp_distinct) {
          for (u32 j : surv) if (assign[j] == PWQ1_UNDEC && best_dhp[j] > gap_hi) {
            assign[j] = PWQ1_FIXED1; ops.push_back(PwqScrOp{(u8)PWQ1_SCR_KIND_FIX1, 0u, j});
          }
        } else {
          for (u64 cid = 0ULL; cid < prob.n_comps; ++cid) {
            const u32 c0 = comp_off[cid], c1 = comp_off[cid + 1ULL];
            bool has_act = false; u64 ucnt = 0ULL; u32 best_j = 0xFFFFFFFFu; f64 d1 = 0.0, d2 = 0.0;
            for (u32 k = c0; k < c1; ++k) {
              const u32 j = comp_cols[k];
              if (assign[j] == PWQ1_FIXED1 || assign[j] >= PWQ1_MP_BASE) { has_act = true; break; }
              if (assign[j] == PWQ1_UNDEC) {
                ++ucnt;
                if (best_dhp[j] > d1) { d2 = d1; d1 = best_dhp[j]; best_j = j; }
                else if (best_dhp[j] > d2) d2 = best_dhp[j];
              }
            }
            if (has_act || ucnt == 0ULL || best_j == 0xFFFFFFFFu) continue;
            const f64 adv_lo = f64_sub_lo(d1, d2);
            if (iv_is_finite(adv_lo) && adv_lo > gap_hi) {
              assign[best_j] = PWQ1_FIXED1;
              for (u32 k = c0; k < c1; ++k) if (comp_cols[k] != best_j) assign[comp_cols[k]] = PWQ1_FIXED0;
              ops.push_back(PwqScrOp{(u8)PWQ1_SCR_KIND_FIX1, 0u, best_j});
            } else if (ucnt >= 2ULL && d1 > gap_hi) {
              u64 fg = 64ULL;
              for (u64 g = 0ULL; g < 64ULL; ++g) if (((must_mask >> g) & 1ULL) == 0ULL) { fg = g; break; }
              if (fg < 64ULL) {
                const u8 tag = (u8)(PWQ1_MP_BASE + fg);
                for (u32 k = c0; k < c1; ++k) if (assign[comp_cols[k]] == PWQ1_UNDEC) assign[comp_cols[k]] = tag;
                must_mask |= (1ULL << fg);
                ops.push_back(PwqScrOp{(u8)PWQ1_SCR_KIND_MP_COMP, (u8)fg, (u32)cid});
              }
            }
          }
          if (mm0 != 0ULL) for (u32 j : surv) if (assign[j] >= PWQ1_MP_BASE) {
            const u64 g = (u64)(assign[j] - PWQ1_MP_BASE);
            if (g >= 64ULL || ((mm0 >> g) & 1ULL) == 0ULL || best_mp_cnt[g] == 0ULL) continue;
            const f64 gj_hi = f64_sub_hi(best_cj[j], prob.lam0[j]), adv_lo = f64_sub_lo(best_mp_max[g], gj_hi);
            if (iv_is_finite(gj_hi) && iv_is_finite(adv_lo) && adv_lo > gap_hi) {
              assign[j] = PWQ1_FIXED0; ops.push_back(PwqScrOp{(u8)PWQ1_SCR_KIND_MP_DOM0, 0u, j});
            }
          }
        }
        if (!ops.empty()) {
          ev.has_screen = true; ev.scr_mu = best_mu; ev.scr_theta = best_theta; ev.scr_ops = std::move(ops);
          if (!check_feas()) { ev.infeas = true; ev.pruned = true; return ev; }
          if (is_root) {
            std::vector<u32> ns; for (u32 j : surv) if (assign[j] != PWQ1_FIXED0) ns.push_back(j);
            surv = std::move(ns);
          }
          if (must_mask == 0ULL && (ev.k1_out == K || n_undec_cur == 0ULL)) { solve_closed_leaf(); return ev; }
        }
      }
    }

    u32 bvar = 0xFFFFFFFFu;
    if (must_mask != 0ULL) for (u32 j : surv) if (assign[j] >= PWQ1_MP_BASE) { bvar = j; break; }
    if (bvar == 0xFFFFFFFFu) {
      f64 best_sc = -1.0;
      for (size_t a = 0U; a < ws.size(); ++a) if (assign[ws[a]] == PWQ1_UNDEC) {
        const f64 sc = std::fabs(bw[a]) * std::sqrt(std::max(col_L[ws[a]], 1e-12)) + (best_cj.size() == p ? best_cj[ws[a]] : 0.0);
        if (sc > best_sc) { best_sc = sc; bvar = ws[a]; }
      }
      if (bvar == 0xFFFFFFFFu) for (u32 j : surv) if (assign[j] == PWQ1_UNDEC) {
        const f64 sc = (best_cj.size() == p) ? best_cj[j] : 0.0;
        if (sc > best_sc) { best_sc = sc; bvar = j; }
      }
    }
    ev.D_lo = best_d_lo; ev.mu_out = best_mu; ev.bvar = bvar; ev.cert_theta = std::move(best_theta);
    return ev;
  }

  void emit_tree_dfs(u32 root_nid, u64 root_depth, std::vector<PwqCertEvent> &out_ev) {
    std::vector<std::pair<u32, u64>> stk;
    stk.emplace_back(root_nid, root_depth);
    while (!stk.empty()) {
      const auto [nid, depth] = stk.back();
      stk.pop_back();
      if (depth > max_tree_depth) max_tree_depth = depth;
      const TreeNode &nd = nodes[nid];
      if (nd.has_screen) {
        PwqCertEvent se; se.op = EV_SCREEN; se.mu = nd.scr_mu; se.theta = nd.scr_theta; se.scr_ops = nd.scr_ops;
        out_ev.push_back(std::move(se));
      }
      if (nd.kind == 2u) { PwqCertEvent e; e.op = EV_INFEAS; out_ev.push_back(std::move(e)); }
      else if (nd.kind == 7u) { PwqCertEvent e; e.op = EV_CLOSE_LEAF; e.need_collapse0 = nd.need_collapse0; e.theta = nd.cert_theta; out_ev.push_back(std::move(e)); }
      else if (nd.kind == 1u) { PwqCertEvent e; e.op = EV_DUAL_PRUNE; e.mu = nd.cert_mu; e.theta = nd.cert_theta; out_ev.push_back(std::move(e)); }
      else if (nd.kind == 3u) {
        PwqCertEvent e; e.op = EV_BRANCH_BIN; e.arg0 = nd.bvar; out_ev.push_back(std::move(e));
        stk.emplace_back(nd.child1, depth); stk.emplace_back(nd.child0, depth + 1ULL);
      } else if (nd.kind == 4u || nd.kind == 5u) {
        PwqCertEvent e; e.op = (nd.kind == 4u) ? EV_BRANCH_SOS1 : EV_SPLIT_SOS1; e.mp_g = nd.mp_g; e.cols = nd.branch_cols;
        out_ev.push_back(std::move(e));
        stk.emplace_back(nd.child1, depth); stk.emplace_back(nd.child0, depth + 1ULL);
      } else if (nd.kind == 6u) {
        PwqCertEvent e; e.op = EV_SING_SOS1; e.mp_g = nd.mp_g; e.arg0 = nd.bvar;
        out_ev.push_back(std::move(e));
        stk.emplace_back(nd.child0, depth);
      }
    }
  }
};

}  // namespace solver_detail

inline PwqResult solve_pwq_l0(const PwqProblem &prob_in, const PwqConfig &cfg) {
  PwqResult res;
  const auto t0 = std::chrono::steady_clock::now();
  solver_detail::SolverState st;
  st.cfg = cfg; st.t_start = t0;
  if (!detail::materialize_prob(prob_in, cfg.comp_distinct, st.prob)) {
    res.solve_ms = std::chrono::duration<f64, std::milli>(std::chrono::steady_clock::now() - t0).count();
    return res;
  }
  const u64 n = st.prob.n, p = st.prob.p;
  if (cfg.K == 0ULL || cfg.K > p || cfg.K > MAX_K || cfg.M == 0ULL || cfg.M > MAX_M) return res;
  if (!iv_is_finite(cfg.rel_tol) || !(cfg.rel_tol >= 0.0)) return res;
  if (cfg.min_effect && (!iv_is_finite(cfg.delta_min) || !(cfg.delta_min > 0.0))) return res;
  st.hi_eff = st.prob.hi;
  if (!detail::compute_iv_col_norms(st.prob, st.col_norm_hi, st.n_coeff_hi, st.eta_n)) return res;

  st.col_L.resize((size_t)p);
  for (u64 j = 0ULL; j < p; ++j) {
    const f64 *xj = st.prob.X + j * n; f64 lj = 0.0;
    for (u64 i = 0ULL; i < n; ++i) lj += std::max(st.prob.w_pos[i], st.prob.w_neg[i]) * xj[i] * xj[i];
    st.col_L[j] = lj;
  }
  st.refresh_unbounded();

  st.comp_off.assign((size_t)(st.prob.n_comps + 1ULL), 0u);
  for (u64 j = 0ULL; j < p; ++j) ++st.comp_off[st.prob.comp_id[j] + 1u];
  for (u64 c = 0ULL; c < st.prob.n_comps; ++c) {
    if (st.comp_off[c + 1ULL] >= 2u) st.has_multi_comp = true;
    st.comp_off[c + 1ULL] += st.comp_off[c];
  }
  st.comp_cols.resize((size_t)p);
  std::vector<u32> cur_off = st.comp_off;
  for (u64 j = 0ULL; j < p; ++j) st.comp_cols[cur_off[st.prob.comp_id[j]]++] = (u32)j;

  st.surv.resize((size_t)p); for (u64 j = 0ULL; j < p; ++j) st.surv[j] = (u32)j;
  st.r_buf.resize((size_t)n, 0.0); st.th_buf.resize((size_t)n, 0.0);
  st.h_buf.resize((size_t)n, 0.0); st.xb_buf.resize((size_t)n, 0.0); st.c_buf.resize((size_t)n, 0.0);
  st.xth.resize((size_t)p, 0.0); st.g_scores.resize((size_t)p, 0.0);
  st.cl_g.resize((size_t)st.prob.n_comps, 0.0);
  st.tau_pos.resize((size_t)p, 0.0); st.slope_pos.resize((size_t)p, 0.0);
  st.tau_neg.resize((size_t)p, 0.0); st.slope_neg.resize((size_t)p, 0.0);

  st.run_root_heuristics();

  if (cfg.use_obbt && st.pool.size() == cfg.M && iv_is_finite(st.cutoff_P_hi)) {
    u64 nt = 0ULL; std::vector<f64> hi_cand = st.hi_eff;
    if (detail::apply_primal_pwq_obbt_iv(st.prob, st.cutoff_P_hi, hi_cand, nt) && nt > 0ULL) {
      bool all_ok = true;
      for (const auto &pe : st.pool) {
        for (size_t a = 0U; a < pe.supp.size(); ++a) if (!(pe.vals[a] <= hi_cand[pe.supp[a]])) { all_ok = false; break; }
        if (!all_ok) break;
      }
      if (all_ok) { st.pre_obbt_pool = st.pool; st.hi_eff = std::move(hi_cand); st.obbt_used = true; st.refresh_unbounded(); }
    }
  }

  const bool want_cert = cfg.emit_cert || cfg.verify_stage2;
  std::vector<u8> root_assign((size_t)p, PWQ1_UNDEC); u64 root_mm = 0ULL;
  st.nodes_explored = 1ULL;
  auto rev = st.eval_node(root_assign, root_mm, 0.0, true);

  solver_detail::SolverState::TreeNode rn;
  rn.D_lo = rev.D_lo; rn.mu_hint = rev.mu_out; rn.must_mask = root_mm;
  rn.next_bvar = rev.bvar; rn.k1 = (u8)rev.k1_out; rn.need_collapse0 = rev.need_collapse0;
  if (want_cert) {
    rn.has_screen = rev.has_screen; rn.scr_mu = rev.scr_mu; rn.scr_theta = std::move(rev.scr_theta);
    rn.scr_ops = std::move(rev.scr_ops); rn.cert_mu = rev.mu_out; rn.cert_theta = std::move(rev.cert_theta);
  }
  f64 min_leaf_D_lo = iv_pinf(), min_open_lb = iv_pinf();
  bool any_open_unbounded = false, hit_limit = false;
  auto record_open_lb = [&](f64 lb) {
    if (iv_is_finite(lb)) { if (lb < min_open_lb) min_open_lb = lb; }
    else any_open_unbounded = true;
  };

  if (rev.pruned) {
    rn.kind = rev.infeas ? 2u : (rev.close_leaf ? 7u : 1u);
    if (!rev.infeas && iv_is_finite(rev.D_lo)) min_leaf_D_lo = rev.D_lo;
    st.nodes.push_back(std::move(rn));
  } else if (rev.bvar >= p) {
    rn.kind = 0u; st.nodes.push_back(std::move(rn));
    record_open_lb(rev.D_lo); hit_limit = true; st.timed_out = true;
  } else {
    rn.assign_snap = std::move(root_assign);
    st.nodes.push_back(std::move(rn));
    using HeapItem = std::pair<f64, u32>;
    std::priority_queue<HeapItem, std::vector<HeapItem>, std::greater<HeapItem>> pq;
    pq.push({st.nodes[0].D_lo, 0u});

    while (!pq.empty()) {
      if (st.nodes_explored >= cfg.max_nodes || st.nodes.size() + 2U >= MAX_TREE_NODES || st.time_exceeded()) {
        hit_limit = true; st.timed_out = true; break;
      }
      const auto [pop_lb, nid] = pq.top(); pq.pop();
      const f64 ref_p = (st.pool.size() == cfg.M) ? st.cutoff_P_hi : iv_pinf();
      if (iv_is_finite(ref_p) && iv_is_finite(pop_lb) && f64_sub_hi(ref_p, pop_lb) <= st.tol_eff(ref_p)) {
        st.nodes[nid].kind = 1u; st.nodes[nid].assign_snap.clear();
        if (pop_lb < min_leaf_D_lo) min_leaf_D_lo = pop_lb;
        continue;
      }
      const std::vector<u8> par_assign = st.nodes[nid].assign_snap;
      const u64 par_mm = st.nodes[nid].must_mask;
      const f64 par_mu = st.nodes[nid].mu_hint;
      const u16 par_depth = st.nodes[nid].depth;
      u32 bvar = st.nodes[nid].next_bvar;
      st.nodes[nid].assign_snap.clear(); st.nodes[nid].assign_snap.shrink_to_fit();

      if (bvar >= p || (par_assign[bvar] != PWQ1_UNDEC && par_assign[bvar] < PWQ1_MP_BASE)) {
        bvar = 0xFFFFFFFFu;
        for (u32 j : st.surv) {
          if (par_assign[j] >= PWQ1_MP_BASE) { bvar = j; break; }
          if (bvar == 0xFFFFFFFFu && par_assign[j] == PWQ1_UNDEC) bvar = j;
        }
      }
      if (bvar >= p) { record_open_lb(pop_lb); hit_limit = true; st.timed_out = true; break; }

      u8 bkind = 3u, sos_g = 0u; u32 b_arg = bvar;
      std::vector<u32> mp_members, bcols;
      if (par_assign[bvar] >= PWQ1_MP_BASE) {
        sos_g = (u8)(par_assign[bvar] - PWQ1_MP_BASE);
        for (u32 j : st.surv) if (par_assign[j] == par_assign[bvar]) mp_members.push_back(j);
        if (mp_members.size() <= 1U) { bkind = 6u; b_arg = mp_members.empty() ? bvar : mp_members[0]; }
        else { bkind = 5u; bcols.assign(mp_members.begin(), mp_members.begin() + (ptrdiff_t)(mp_members.size() / 2U)); }
      } else if (cfg.comp_distinct && st.has_multi_comp) {
        const u32 cid = st.prob.comp_id[bvar];
        std::vector<u32> u_cols; bool has_act = false;
        for (u32 k = st.comp_off[cid]; k < st.comp_off[cid + 1ULL]; ++k) {
          const u32 j = st.comp_cols[k];
          if (par_assign[j] == PWQ1_UNDEC) u_cols.push_back(j);
          else if (par_assign[j] == PWQ1_FIXED1 || par_assign[j] >= PWQ1_MP_BASE) has_act = true;
        }
        u64 fg = 64ULL;
        for (u64 g = 0ULL; g < 64ULL; ++g) if (((par_mm >> g) & 1ULL) == 0ULL) { fg = g; break; }
        if (u_cols.size() >= 2U && !has_act && fg < 64ULL) { bkind = 4u; sos_g = (u8)fg; b_arg = cid; bcols = std::move(u_cols); }
      }
      st.nodes[nid].kind = bkind; st.nodes[nid].bvar = b_arg; st.nodes[nid].mp_g = sos_g; st.nodes[nid].branch_cols = bcols;

      for (int side = 0; side < ((bkind == 6u) ? 1 : 2); ++side) {
        std::vector<u8> ca = par_assign; u64 cmm = par_mm;
        if (bkind == 3u) {
          if (side == 0) {
            ca[bvar] = PWQ1_FIXED1;
            if (cfg.comp_distinct) {
              const u32 cid = st.prob.comp_id[bvar];
              for (u32 k = st.comp_off[cid]; k < st.comp_off[cid + 1ULL]; ++k) if (st.comp_cols[k] != bvar) ca[st.comp_cols[k]] = PWQ1_FIXED0;
            }
          } else ca[bvar] = PWQ1_FIXED0;
        } else if (bkind == 4u) {
          const u8 tag = (u8)(PWQ1_MP_BASE + sos_g);
          for (u32 j : bcols) ca[j] = (side == 0) ? tag : PWQ1_FIXED0;
          if (side == 0) cmm |= (1ULL << sos_g);
        } else if (bkind == 5u) {
          const size_t half = mp_members.size() / 2U;
          if (side == 0) { for (size_t i = half; i < mp_members.size(); ++i) ca[mp_members[i]] = cfg.comp_distinct ? PWQ1_FIXED0 : PWQ1_UNDEC; }
          else { for (size_t i = 0U; i < half; ++i) ca[mp_members[i]] = PWQ1_FIXED0; }
        } else { ca[b_arg] = PWQ1_FIXED1; cmm &= ~(1ULL << sos_g); }

        ++st.nodes_explored;
        auto cev = st.eval_node(ca, cmm, par_mu, false);
        const u32 cid_node = (u32)st.nodes.size();
        if (side == 0) st.nodes[nid].child0 = cid_node; else st.nodes[nid].child1 = cid_node;

        solver_detail::SolverState::TreeNode cn;
        cn.parent = nid; cn.depth = (u16)(par_depth + 1u); cn.D_lo = cev.D_lo; cn.mu_hint = cev.mu_out;
        cn.must_mask = cmm; cn.next_bvar = cev.bvar; cn.k1 = (u8)cev.k1_out; cn.need_collapse0 = cev.need_collapse0;
        if (want_cert) {
          cn.has_screen = cev.has_screen; cn.scr_mu = cev.scr_mu; cn.scr_theta = std::move(cev.scr_theta);
          cn.scr_ops = std::move(cev.scr_ops); cn.cert_mu = cev.mu_out; cn.cert_theta = std::move(cev.cert_theta);
        }
        if (cev.pruned) {
          cn.kind = cev.infeas ? 2u : (cev.close_leaf ? 7u : 1u);
          if (!cev.infeas && iv_is_finite(cev.D_lo) && cev.D_lo < min_leaf_D_lo) min_leaf_D_lo = cev.D_lo;
          st.nodes.push_back(std::move(cn));
        } else {
          cn.kind = 0u; cn.assign_snap = std::move(ca);
          const f64 lb_push = cn.D_lo; st.nodes.push_back(std::move(cn)); pq.push({lb_push, cid_node});
        }
      }
    }
    if (!pq.empty()) {
      record_open_lb(pq.top().first);
      hit_limit = true;
    }
  }

  f64 lb_final = iv_ninf();
  if (!any_open_unbounded) {
    const f64 cand_lb = std::min(min_leaf_D_lo, min_open_lb);
    if (iv_is_finite(cand_lb)) lb_final = cand_lb;
  }
  const bool cert_ok = (!hit_limit && !st.timed_out && !st.pool.empty() &&
                        iv_is_finite(st.best_P_hi) && iv_is_finite(lb_final));
  res.certified = cert_ok; res.timed_out = st.timed_out; res.obbt_used = st.obbt_used;
  res.obj = st.best_P_hi; res.lb = lb_final;
  res.rel_gap = (iv_is_finite(st.best_P_hi) && iv_is_finite(lb_final))
                    ? (std::max(0.0, st.best_P_hi - lb_final) / std::max(1.0, std::fabs(st.best_P_hi))) : 1.0;
  res.nodes = st.nodes_explored; res.pool = st.pool;
  res.solve_ms = std::chrono::duration<f64, std::milli>(std::chrono::steady_clock::now() - t0).count();

  if (want_cert && cert_ok) {
    const f64 cut_final = st.pool.back().P_hi;
    res.cert.K = cfg.K; res.cert.M = cfg.M; res.cert.rel_tol = cfg.rel_tol;
    res.cert.tol_abs = st.tol_eff(cut_final); res.cert.delta_min = cfg.delta_min;
    res.cert.exact_k = cfg.exact_k; res.cert.comp_distinct = cfg.comp_distinct;
    res.cert.min_effect = cfg.min_effect; res.cert.obbt_used = st.obbt_used;
    res.cert.pre_obbt_pool = std::move(st.pre_obbt_pool); res.cert.pool = st.pool;
    st.max_tree_depth = 1ULL;
    st.emit_tree_dfs(0u, 1ULL, res.cert.events);
    res.cert.max_depth = st.max_tree_depth;
    res.prob_bytes = serialize_pwq1_prob(st.prob);
    res.cert_bytes = serialize_pwc1_cert(st.prob, res.cert);
    if (cfg.verify_stage2) {
      const auto tc0 = std::chrono::steady_clock::now();
      const PwqCheckOut chk = check_pwq_l0_bytes(res.prob_bytes, res.cert_bytes);
      res.check_ms = std::chrono::duration<f64, std::milli>(std::chrono::steady_clock::now() - tc0).count();
      res.stage2_ok = chk.ok; res.stage2_err = chk.err_code; res.stage2_leaves = chk.leaves_checked;
      res.stage2_D_lo = chk.D_lo; res.stage2_P_hi = chk.P_hi; res.stage2_gap_hi = chk.gap_hi;
    }
  }
  return res;
}

}  // namespace bwen_pwq

#endif  // LEANQBE_NUMOPT_BWEN_PWQ_L0_SOLVER_H
