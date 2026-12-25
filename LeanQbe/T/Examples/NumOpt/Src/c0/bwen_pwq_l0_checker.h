#ifndef LEANQBE_NUMOPT_BWEN_PWQ_L0_CHECKER_H
#define LEANQBE_NUMOPT_BWEN_PWQ_L0_CHECKER_H

/*
 * bwen_pwq_l0_checker.h - Verified Stage-2 C0 Generalized Piecewise-Quadratic (PWQ)
 * L0-Cardinality proof-tree checker (asymmetric expectile, rail-clipped Tobit, and
 * Huber-capped data fidelity; EXACT_K, COMP_DISTINCT, MIN_EFFECT, Top-M, PWQ_OBBT).
 * Includes ONLY iv64.h (0 libm transcendentals). Strict C0, <= 100 cols.
 */

#include "iv64.h"

#define PWQ1_PROB_MAGIC 0x31515750ULL /* "PWQ1" little-endian */
#define PWQ1_PROB_VERSION 1ULL
#define PWQ1_PROB_HDR_BYTES 64ULL
#define PWQ1_OUT_HDR_BYTES 64ULL
#define PWQ1_MAX_DIM 1048576ULL
#define PWQ1_MAX_P 16384ULL
#define PWQ1_MAX_M 64ULL

#define PWC1_MAGIC 0x31435750ULL /* "PWC1" little-endian */
#define PWC1_VERSION 1ULL
#define PWC1_HDR_WORDS 8ULL

#define PWQ1_FLAG_EXACT_K 1ULL
#define PWQ1_FLAG_COMP_DISTINCT 2ULL
#define PWQ1_FLAG_MIN_EFFECT 4ULL
#define PWQ1_FLAG_OBBT 8ULL

#define PWQ1_OP_SPARSE_BETA 1ULL
#define PWQ1_OP_BRANCH 2ULL
#define PWQ1_OP_SOS1_BRANCH 3ULL
#define PWQ1_OP_SOS1_SPLIT 4ULL
#define PWQ1_OP_SOS1_SINGLETON 5ULL
#define PWQ1_OP_INFEAS 6ULL
#define PWQ1_OP_COLLAPSE0 7ULL
#define PWQ1_OP_COLLAPSE1 8ULL
#define PWQ1_OP_DUAL_PRUNE 9ULL
#define PWQ1_OP_CLOSE_LEAF 10ULL
#define PWQ1_OP_SCREEN 11ULL
#define PWQ1_OP_OBBT 12ULL

#define PWQ1_SCR_KIND_FIX0 0ULL
#define PWQ1_SCR_KIND_FIX1 1ULL
#define PWQ1_SCR_KIND_MP_COMP 2ULL
#define PWQ1_SCR_KIND_MP_DOM0 3ULL

#define PWQ1_UNDEC 0u
#define PWQ1_FIXED0 1u
#define PWQ1_FIXED1 2u
#define PWQ1_MP_BASE 3u

#define PWQ1_OK 0ULL
#define PWQ1_ERR_BAD_PROB 1ULL
#define PWQ1_ERR_PRIMAL_INFEAS 2ULL
#define PWQ1_ERR_PRIMAL_NONFIN 3ULL
#define PWQ1_ERR_DUAL_INFEAS 4ULL
#define PWQ1_ERR_DUAL_NONFIN 5ULL
#define PWQ1_ERR_GAP_ABOVE_TOL 6ULL
#define PWQ1_ERR_BAD_BUF 7ULL
#define PWQ1_ERR_BAD_CERT 8ULL

typedef struct {
  u64 n; u64 p;
  const f64 *X; const f64 *y;
  const f64 *w_pos; const f64 *w_neg;
  const f64 *d_lo; const f64 *d_hi;
  const f64 *lam_pos; const f64 *lam_neg;
  const f64 *rho; const f64 *lo; const f64 *hi;
} BwenPwqProb;

typedef struct {
  u64 certified; f64 D_lo; f64 P_hi; f64 gap_hi;
  u64 err_code; f64 tmp_lo; f64 tmp_hi;
} BwenPwqOut;

typedef struct {
  BwenPwqOut cert;
  f64 *pool_pHi; f64 *pool_beta;
  f64 *work_2n; f64 *col_norm_hi; u8 *col_norm_ok;
  u8 *stack_assign; u64 *stack_mm;
  f64 *cl_g; f64 *mp_max; u64 *mp_cnt;
  f64 *cj_buf; f64 *dhp_buf; f64 *tmp_beta; f64 *eff_hi;
  u64 flags; u64 card_K; u64 pool_M; u64 max_depth; u64 n_comps; u64 n_events;
  u64 stride; u64 pool_len; u64 sp; u64 cur_pos; u64 leaves_checked;
  f64 delta_min; f64 n_coeff_hi; f64 eta_n; f64 min_D_lo;
  f64 cur_dual_fit; f64 cur_ct_hi;
} BwenPwqState;

static inline u64 pwq1_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *w = (const u64 *)(p + off);
  return *w;
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void pwq1_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *w = (u64 *)(p + off);
  *w = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline void pwq1_wr_f64(u8 *p, u64 off, f64 v) {
  pwq1_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 pwq1_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

/* 1. Exact PWQ1 problem buffer byte size (0 on invalid dims) */
BWEN_FN u64 pwq1_prob_bytes_size(u64 n, u64 p) {
  if (n == 0ULL || p == 0ULL || n > PWQ1_MAX_DIM || p > PWQ1_MAX_P) {
    return 0ULL;
  }
  return PWQ1_PROB_HDR_BYTES + n * p * 8ULL + n * 40ULL + p * 40ULL;
}

/* 2. Exact 8-byte-aligned scratch size for bwen_pwq_l0_check_bytes (0 on invalid dims) */
BWEN_FN u64 pwq1_work_bytes(u64 n, u64 p, u64 pool_m, u64 max_depth) {
  if (n == 0ULL || p == 0ULL || pool_m == 0ULL || max_depth == 0ULL ||
      n > PWQ1_MAX_DIM || p > PWQ1_MAX_P || pool_m > PWQ1_MAX_M ||
      max_depth > p + 2ULL) {
    return 0ULL;
  }
  u64 stride = pwq1_align8(p);
  u64 sz = PWQ1_OUT_HDR_BYTES;
  sz = sz + pool_m * 8ULL;                           /* pool_pHi */
  sz = sz + pool_m * p * 8ULL;                       /* pool_beta */
  sz = sz + pwq1_align8((u64)sizeof(BwenPwqProb));   /* prob */
  sz = sz + pwq1_align8((u64)sizeof(BwenPwqState));  /* st */
  sz = sz + 2ULL * n * 8ULL;                         /* work_2n */
  sz = sz + p * 8ULL;                                /* col_norm_hi */
  sz = sz + stride;                                  /* col_norm_ok */
  sz = sz + max_depth * stride;                      /* stack_assign */
  sz = sz + max_depth * 8ULL;                        /* stack_mm */
  sz = sz + p * 8ULL;                                /* cl_g */
  sz = sz + 64ULL * 8ULL + 64ULL * 8ULL;             /* mp_max + mp_cnt */
  sz = sz + 4ULL * p * 8ULL;                         /* cj_buf, dhp_buf, tmp_beta, eff_hi */
  return sz;
}

/* 3. Parse PWQ1 problem header and populate BwenPwqProb pointers */
BWEN_FN bool pwq1_parse_prob_bytes(const u8 *buf, u64 blen, BwenPwqProb *prob) {
  if (buf == NULL || prob == NULL || blen < PWQ1_PROB_HDR_BYTES) { return false; }
  if ((((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  u64 magic = pwq1_rd_u64(buf, 0ULL);
  u64 ver = pwq1_rd_u64(buf, 8ULL);
  u64 n = pwq1_rd_u64(buf, 16ULL);
  u64 p = pwq1_rd_u64(buf, 24ULL);
  u64 ng = pwq1_rd_u64(buf, 32ULL);
  u64 flags = pwq1_rd_u64(buf, 40ULL);
  u64 resv = pwq1_rd_u64(buf, 48ULL);
  u64 total = pwq1_rd_u64(buf, 56ULL);
  if (magic != PWQ1_PROB_MAGIC || ver != PWQ1_PROB_VERSION ||
      ng != 0ULL || flags != 0ULL || resv != 0ULL) { return false; }
  u64 expect = pwq1_prob_bytes_size(n, p);
  if (expect == 0ULL || total != expect || blen != expect) { return false; }
  u64 off = PWQ1_PROB_HDR_BYTES;
  prob->n = n; prob->p = p;
  prob->X = (const f64 *)(buf + off); off = off + n * p * 8ULL;
  prob->y = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->w_pos = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->w_neg = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->d_lo = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->d_hi = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->lam_pos = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->lam_neg = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->rho = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->lo = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->hi = (const f64 *)(buf + off);
  return true;
}

/* 4. O(n + p) PWQ1 problem, lam0, and comp_id validation */
BWEN_FN bool pwq1_validate_prob(const BwenPwqProb *prob, const f64 *lam0,
                                const u64 *comp_id, u64 n_comps, u64 flags) {
  if (prob == NULL || lam0 == NULL) { return false; }
  u64 n = prob->n; u64 p = prob->p;
  if (n == 0ULL || p == 0ULL || n > PWQ1_MAX_DIM || p > PWQ1_MAX_P) { return false; }
  bool comp_d = (flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  if (comp_d) {
    if (comp_id == NULL || n_comps == 0ULL || n_comps > p) { return false; }
  } else {
    if (n_comps != 0ULL) { return false; }
  }
  u64 i = 0ULL;
  while (i < n) {
    f64 yi = prob->y[i]; f64 wp = prob->w_pos[i]; f64 wn = prob->w_neg[i];
    f64 dl = prob->d_lo[i]; f64 dh = prob->d_hi[i];
    if (!iv_is_finite(yi)) { return false; }
    if (!iv_is_finite(wp) || !(wp >= 0.0)) { return false; }
    if (!iv_is_finite(wn) || !(wn >= 0.0)) { return false; }
    if (iv_is_nan(dl) || iv_is_nan(dh) || !(dl <= 0.0) || !(dh >= 0.0)) { return false; }
    if (wp == 0.0 && dh != 0.0) { return false; }
    if (wn == 0.0 && dl != 0.0) { return false; }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j];
    f64 rj = prob->rho[j]; f64 lj = prob->lo[j]; f64 hj = prob->hi[j];
    f64 l0 = lam0[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0)) { return false; }
    if (!iv_is_finite(ln) || !(ln >= 0.0)) { return false; }
    if (!iv_is_finite(rj) || !(rj >= 0.0)) { return false; }
    if (iv_is_nan(lj) || iv_is_nan(hj)) { return false; }
    if (lj == iv_pinf() || hj == iv_ninf()) { return false; }
    if (!(lj <= 0.0 && 0.0 <= hj)) { return false; }
    if (!iv_is_finite(l0) || !(l0 >= 0.0)) { return false; }
    if (comp_d && comp_id[j] >= n_comps) { return false; }
    j = j + 1ULL;
  }
  return true;
}

/* 5. Outward-rounded upper bound on per-channel PWQ loss f_i(r) */
BWEN_FN f64 pwq1_point_f_hi(f64 r, f64 wp, f64 wn, f64 dl, f64 dh) {
  if (!iv_is_finite(r)) { return iv_pinf(); }
  if (r == 0.0) { return 0.0; }
  if (r > 0.0) {
    if (wp == 0.0) { return 0.0; }
    f64 q_hi = f64_mul_hi(0.5, f64_mul_hi(wp, f64_mul_hi(r, r)));
    if (iv_is_finite(dh) && f64_mul_lo(wp, r) >= dh) {
      f64 lin_hi = f64_mul_hi(dh, r);
      f64 den_hi = f64_mul_hi(2.0, wp);
      f64 sub_lo = f64_div_lo(f64_mul_lo(dh, dh), den_hi);
      f64 ell_hi = f64_sub_hi(lin_hi, sub_lo);
      if (iv_is_finite(ell_hi)) { return iv_min(q_hi, ell_hi); }
    }
    return q_hi;
  }
  if (wn == 0.0) { return 0.0; }
  f64 u = -r;
  f64 d = -dl;
  f64 q_hi = f64_mul_hi(0.5, f64_mul_hi(wn, f64_mul_hi(u, u)));
  if (iv_is_finite(d) && f64_mul_lo(wn, u) >= d) {
    f64 lin_hi = f64_mul_hi(d, u);
    f64 den_hi = f64_mul_hi(2.0, wn);
    f64 sub_lo = f64_div_lo(f64_mul_lo(d, d), den_hi);
    f64 ell_hi = f64_sub_hi(lin_hi, sub_lo);
    if (iv_is_finite(ell_hi)) { return iv_min(q_hi, ell_hi); }
  }
  return q_hi;
}

/* 6. Rigorous upper bound on sup_{z in [a, b]} (bar_c * z - 0.5 * rho_j * z^2) */
BWEN_FN f64 pwq1_half_conj_hi(f64 bar_c, f64 rho_j, f64 a, f64 b) {
  if (!iv_is_finite(bar_c) || !iv_is_finite(rho_j) || !(rho_j >= 0.0) ||
      !iv_is_finite(a) || iv_is_nan(b) || !(a >= 0.0) || !(a <= b)) {
    return iv_pinf();
  }
  if (b == 0.0) { return 0.0; }
  if (rho_j == 0.0) {
    if (!iv_is_finite(b)) {
      if (bar_c > 0.0) { return iv_pinf(); }
      if (a == 0.0) { return 0.0; }
      return f64_mul_hi(bar_c, a);
    }
    if (bar_c >= 0.0) { return f64_mul_hi(bar_c, b); }
    if (a == 0.0) { return 0.0; }
    return f64_mul_hi(bar_c, a);
  }
  f64 ra_lo = f64_mul_lo(rho_j, a);
  if (iv_is_finite(ra_lo) && bar_c <= ra_lo) {
    if (a == 0.0) { return 0.0; }
    f64 lin_hi = f64_mul_hi(bar_c, a);
    f64 quad_lo = f64_mul_lo(0.5, f64_mul_lo(rho_j, f64_mul_lo(a, a)));
    return f64_sub_hi(lin_hi, quad_lo);
  }
  if (iv_is_finite(b)) {
    f64 rb_hi = f64_mul_hi(rho_j, b);
    if (iv_is_finite(rb_hi) && bar_c >= rb_hi) {
      f64 lin_hi = f64_mul_hi(bar_c, b);
      f64 quad_lo = f64_mul_lo(0.5, f64_mul_lo(rho_j, f64_mul_lo(b, b)));
      return f64_sub_hi(lin_hi, quad_lo);
    }
  }
  f64 two_rho_lo = f64_mul_lo(2.0, rho_j);
  if (!iv_is_finite(two_rho_lo) || !(two_rho_lo > 0.0)) { return iv_pinf(); }
  return f64_div_hi(f64_mul_hi(bar_c, bar_c), two_rho_lo);
}

/* 7. Rigorous upper bound on per-coordinate conjugate omega_j^*(v_j) with dmin */
BWEN_FN f64 pwq1_coord_conj_hi(const BwenPwqProb *prob, u64 j,
                               f64 v_lo, f64 v_hi, f64 dmin) {
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi)) { return iv_pinf(); }
  f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j]; f64 lj = prob->lo[j]; f64 hj = prob->hi[j];
  f64 a_pos = iv_max((lj > 0.0) ? lj : 0.0, dmin);
  f64 a_neg = iv_max((hj < 0.0) ? -hj : 0.0, dmin);
  bool has_pos = (dmin > 0.0) ? (hj >= a_pos && hj > 0.0) : (hj >= 0.0);
  bool has_neg = (dmin > 0.0) ? ((-lj) >= a_neg && lj < 0.0) : (lj <= 0.0);
  if (!has_pos && !has_neg) { return iv_ninf(); }
  f64 psi_pos = iv_ninf();
  f64 psi_neg = iv_ninf();
  if (has_pos) {
    psi_pos = pwq1_half_conj_hi(f64_sub_hi(v_hi, lp), rj, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    psi_neg = pwq1_half_conj_hi(f64_sub_hi(-v_lo, ln), rj, a_neg, -lj);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) { return iv_max(psi_pos, psi_neg); }
  return has_pos ? psi_pos : psi_neg;
}

/* 8. O(n * k) sparse primal feasibility & outward-rounded upper bound P_hi >= P_pwq(beta) */
BWEN_FN bool pwq1_sparse_primal_upper(const BwenPwqProb *prob, const f64 *lam0,
                                      const u64 *comp_id, const u64 *cert_w,
                                      u64 clen_w, BwenPwqState *st) {
  u64 pos = st->cur_pos;
  if (pos >= clen_w) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
  u64 k = cert_w[pos];
  pos = pos + 1ULL;
  u64 n = prob->n; u64 p = prob->p; u64 K = st->card_K;
  bool exact_k = (st->flags & PWQ1_FLAG_EXACT_K) != 0ULL;
  bool comp_d = (st->flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  bool min_eff = (st->flags & PWQ1_FLAG_MIN_EFFECT) != 0ULL;
  if (k > K || k > p || (exact_k && k != K)) {
    st->cert.err_code = PWQ1_ERR_PRIMAL_INFEAS; return false;
  }
  if (pos + 2ULL * k > clen_w) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
  f64 *r_lo = st->work_2n;
  f64 *r_hi = st->work_2n + n;
  u64 i = 0ULL;
  while (i < n) {
    f64 yi = prob->y[i];
    r_lo[i] = yi; r_hi[i] = yi;
    i = i + 1ULL;
  }
  u64 jz = 0ULL;
  while (jz < p) { st->tmp_beta[jz] = 0.0; jz = jz + 1ULL; }
  f64 pen_hi = 0.0;
  u64 r = 0ULL;
  while (r < k) {
    u64 idx = cert_w[pos + 2ULL * r];
    f64 val = c0_bits_to_f64(cert_w[pos + 2ULL * r + 1ULL]);
    if (idx >= p) { st->cert.err_code = PWQ1_ERR_PRIMAL_INFEAS; return false; }
    if (r > 0ULL && idx <= cert_w[pos + 2ULL * (r - 1ULL)]) {
      st->cert.err_code = PWQ1_ERR_PRIMAL_INFEAS; return false;
    }
    if (!iv_is_finite(val) || val == 0.0 ||
        !(prob->lo[idx] <= val && val <= prob->hi[idx])) {
      st->cert.err_code = PWQ1_ERR_PRIMAL_INFEAS; return false;
    }
    if (min_eff && !(iv_abs(val) >= st->delta_min)) {
      st->cert.err_code = PWQ1_ERR_PRIMAL_INFEAS; return false;
    }
    if (comp_d) {
      u64 c_cur = comp_id[idx];
      u64 r0 = 0ULL;
      while (r0 < r) {
        if (comp_id[cert_w[pos + 2ULL * r0]] == c_cur) {
          st->cert.err_code = PWQ1_ERR_PRIMAL_INFEAS; return false;
        }
        r0 = r0 + 1ULL;
      }
    }
    st->tmp_beta[idx] = val;
    const f64 *xj = prob->X + idx * n;
    i = 0ULL;
    while (i < n) {
      f64 xij = xj[i];
      if (!iv_is_finite(xij)) { st->cert.err_code = PWQ1_ERR_BAD_PROB; return false; }
      f64 p_lo = f64_mul_lo(xij, val);
      f64 p_hi = f64_mul_hi(xij, val);
      f64 nl = f64_sub_lo(r_lo[i], p_hi);
      f64 nh = f64_sub_hi(r_hi[i], p_lo);
      if (!iv_is_finite(nl) || !iv_is_finite(nh)) {
        st->cert.err_code = PWQ1_ERR_PRIMAL_NONFIN; return false;
      }
      r_lo[i] = nl; r_hi[i] = nh;
      i = i + 1ULL;
    }
    f64 lin = (val > 0.0) ? f64_mul_hi(prob->lam_pos[idx], val)
                          : f64_mul_hi(prob->lam_neg[idx], -val);
    f64 quad = f64_mul_hi(0.5, f64_mul_hi(prob->rho[idx], f64_mul_hi(val, val)));
    pen_hi = f64_add_hi(pen_hi, f64_add_hi(lam0[idx], f64_add_hi(lin, quad)));
    if (!iv_is_finite(pen_hi)) { st->cert.err_code = PWQ1_ERR_PRIMAL_NONFIN; return false; }
    r = r + 1ULL;
  }
  f64 data_hi = 0.0;
  i = 0ULL;
  while (i < n) {
    f64 wp = prob->w_pos[i]; f64 wn = prob->w_neg[i];
    f64 dl = prob->d_lo[i]; f64 dh = prob->d_hi[i];
    f64 fl = pwq1_point_f_hi(r_lo[i], wp, wn, dl, dh);
    f64 fh = pwq1_point_f_hi(r_hi[i], wp, wn, dl, dh);
    data_hi = f64_add_hi(data_hi, iv_max(fl, fh));
    if (!iv_is_finite(data_hi)) { st->cert.err_code = PWQ1_ERR_PRIMAL_NONFIN; return false; }
    i = i + 1ULL;
  }
  f64 p_hi = f64_add_hi(data_hi, pen_hi);
  if (!iv_is_finite(p_hi)) { st->cert.err_code = PWQ1_ERR_PRIMAL_NONFIN; return false; }
  st->cert.P_hi = p_hi;
  st->cur_pos = pos + 2ULL * k;
  return true;
}

/* 9. Verified sorted pairwise-distinct Top-M pool insertion / same-support update */
BWEN_FN u64 pwq1_pool_insert(BwenPwqState *st, const f64 *beta,
                             f64 p_hi, u64 p, u64 M) {
  u64 len = st->pool_len;
  if (M == 0ULL || len > M || !iv_is_finite(p_hi)) { return len; }
  u64 match_idx = len;
  u64 a = 0ULL;
  while (a < len) {
    const f64 *pb = st->pool_beta + a * p;
    bool same = true;
    u64 j = 0ULL;
    while (j < p) {
      bool z1 = (beta[j] == 0.0);
      bool z2 = (pb[j] == 0.0);
      if (z1 != z2) { same = false; }
      j = j + 1ULL;
    }
    if (same && match_idx == len) { match_idx = a; }
    a = a + 1ULL;
  }
  u64 new_len = len;
  u64 pos = 0ULL;
  if (match_idx < len) {
    if (!(p_hi < st->pool_pHi[match_idx])) { return len; }
    pos = match_idx;
  } else if (len == M) {
    if (!(p_hi < st->pool_pHi[M - 1ULL])) { return len; }
    new_len = M;
    pos = M - 1ULL;
  } else {
    new_len = len + 1ULL;
    pos = len;
  }
  while (pos > 0ULL && p_hi <= st->pool_pHi[pos - 1ULL]) {
    st->pool_pHi[pos] = st->pool_pHi[pos - 1ULL];
    f64 *dst = st->pool_beta + pos * p;
    const f64 *src = st->pool_beta + (pos - 1ULL) * p;
    u64 j = 0ULL;
    while (j < p) { dst[j] = src[j]; j = j + 1ULL; }
    pos = pos - 1ULL;
  }
  st->pool_pHi[pos] = p_hi;
  f64 *out_b = st->pool_beta + pos * p;
  u64 j = 0ULL;
  while (j < p) { out_b[j] = beta[j]; j = j + 1ULL; }
  st->pool_len = new_len;
  return new_len;
}

/* 10. Outward-rounded PWQ dual fit: <y, theta>_lo - sum_i f_i^*(theta_i)_hi */
BWEN_FN bool pwq1_dual_fit_lo(const BwenPwqProb *prob, const f64 *th, BwenPwqState *st) {
  u64 n = prob->n;
  f64 conj_f_hi = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 ti = th[i];
    if (!iv_is_finite(ti) || !(ti >= prob->d_lo[i]) || !(ti <= prob->d_hi[i])) {
      st->cert.err_code = PWQ1_ERR_DUAL_INFEAS; return false;
    }
    if (ti > 0.0) {
      f64 wp = prob->w_pos[i];
      if (!(wp > 0.0)) { st->cert.err_code = PWQ1_ERR_DUAL_INFEAS; return false; }
      f64 den_lo = f64_mul_lo(2.0, wp);
      if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) {
        st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
      }
      conj_f_hi = f64_add_hi(conj_f_hi, f64_div_hi(f64_mul_hi(ti, ti), den_lo));
    } else if (ti < 0.0) {
      f64 wn = prob->w_neg[i];
      if (!(wn > 0.0)) { st->cert.err_code = PWQ1_ERR_DUAL_INFEAS; return false; }
      f64 den_lo = f64_mul_lo(2.0, wn);
      if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) {
        st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
      }
      conj_f_hi = f64_add_hi(conj_f_hi, f64_div_hi(f64_mul_hi(ti, ti), den_lo));
    }
    if (!iv_is_finite(conj_f_hi)) {
      st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
    }
    i = i + 1ULL;
  }
  if (!iv_dot_f64(prob->y, th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
  }
  f64 yt_lo = st->cert.tmp_lo;
  if (!iv_norm2_sq_f64(th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
    st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
  }
  f64 dual_fit = f64_sub_lo(yt_lo, conj_f_hi);
  f64 ct_hi = f64_mul_hi(st->n_coeff_hi, f64_sqrt_hi(st->cert.tmp_hi));
  if (!iv_is_finite(dual_fit) || !iv_is_finite(ct_hi)) {
    st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
  }
  st->cur_dual_fit = dual_fit;
  st->cur_ct_hi = ct_hi;
  return true;
}

/* 11. Single-node PWQ dual lower bound D_lo on stack top (fills cj_buf & dhp_buf) */
BWEN_FN bool pwq1_eval_dual_top(const BwenPwqProb *prob, const f64 *lam0,
                                const u64 *comp_id, f64 mu, const f64 *th,
                                BwenPwqState *st) {
  if (!iv_is_finite(mu) || !(mu >= 0.0)) {
    st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
  }
  if (!pwq1_dual_fit_lo(prob, th, st)) { return false; }
  u64 n = prob->n; u64 p = prob->p; u64 K = st->card_K;
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm = st->stack_mm[st->sp - 1ULL];
  bool comp_d = (st->flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  f64 dmin = ((st->flags & PWQ1_FLAG_MIN_EFFECT) != 0ULL) ? st->delta_min : 0.0;
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; }
  }
  if (mm != 0ULL) {
    u64 g = 0ULL;
    while (g < 64ULL) { st->mp_max[g] = iv_ninf(); st->mp_cnt[g] = 0ULL; g = g + 1ULL; }
  }
  u64 k1 = 0ULL; f64 fix_lam0 = 0.0; f64 conj_hi = 0.0;
  u64 j = 0ULL;
  while (j < p) {
    u8 ast = top[j];
    st->cj_buf[j] = 0.0; st->dhp_buf[j] = 0.0;
    if (ast != PWQ1_FIXED0) {
      const f64 *xj = prob->X + j * n;
      if (st->col_norm_ok[j] == 0u) {
        if (!iv_norm2_sq_f64(xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          st->cert.err_code = PWQ1_ERR_BAD_PROB; return false;
        }
        f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
        if (!iv_is_finite(cn_hi)) { st->cert.err_code = PWQ1_ERR_BAD_PROB; return false; }
        st->col_norm_hi[j] = cn_hi; st->col_norm_ok[j] = 1u;
      }
      f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_hi[j], st->cur_ct_hi), st->eta_n);
      if (!iv_dot_norm_f64(xj, th, n, err_hi, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
      }
      f64 cj = pwq1_coord_conj_hi(prob, j, st->cert.tmp_lo, st->cert.tmp_hi, dmin);
      if (ast != PWQ1_FIXED1 && cj == iv_ninf()) { cj = 0.0; }
      if (!iv_is_finite(cj)) { st->cert.err_code = PWQ1_ERR_DUAL_INFEAS; return false; }
      st->cj_buf[j] = cj;
      if (ast == PWQ1_FIXED1) {
        k1 = k1 + 1ULL;
        fix_lam0 = f64_add_lo(fix_lam0, lam0[j]);
        conj_hi = f64_add_hi(conj_hi, cj);
      } else if (ast >= PWQ1_MP_BASE) {
        u64 g = (u64)(ast - PWQ1_MP_BASE);
        if (g >= 64ULL) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
        f64 gj_hi = f64_sub_hi(cj, lam0[j]);
        if (!iv_is_finite(gj_hi)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
        if (st->mp_cnt[g] == 0ULL || gj_hi > st->mp_max[g]) { st->mp_max[g] = gj_hi; }
        st->mp_cnt[g] = st->mp_cnt[g] + 1ULL;
        if (!comp_d) {
          f64 dh = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
          if (!iv_is_finite(dh)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
          if (dh > 0.0) { conj_hi = f64_add_hi(conj_hi, dh); }
        }
      } else {
        f64 dh = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
        if (!iv_is_finite(dh)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
        f64 dhp = (dh > 0.0) ? dh : 0.0;
        st->dhp_buf[j] = dhp;
        if (dhp > 0.0) {
          if (comp_d) {
            u64 cid = comp_id[j];
            if (dhp > st->cl_g[cid]) { st->cl_g[cid] = dhp; }
          } else {
            conj_hi = f64_add_hi(conj_hi, dhp);
          }
        }
      }
      if (!iv_is_finite(fix_lam0) || !iv_is_finite(conj_hi)) {
        st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
      }
    }
    j = j + 1ULL;
  }
  if (k1 > K) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
  if (K > k1 && mu > 0.0) { conj_hi = f64_add_hi(conj_hi, f64_mul_hi((f64)(K - k1), mu)); }
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->cl_g[c] > 0.0) { conj_hi = f64_add_hi(conj_hi, st->cl_g[c]); }
      c = c + 1ULL;
    }
  }
  f64 bonus_lo = 0.0;
  if (mm != 0ULL) {
    u64 g = 0ULL;
    while (g < 64ULL) {
      if (((mm >> g) & 1ULL) != 0ULL) {
        if (st->mp_cnt[g] == 0ULL) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
        f64 mg = st->mp_max[g];
        if (!iv_is_finite(mg)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
        if (mg < mu) {
          f64 bg = f64_sub_lo(mu, mg);
          if (!iv_is_finite(bg)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
          if (bg > 0.0) { bonus_lo = f64_add_lo(bonus_lo, bg); }
        } else if (comp_d && mg > mu) {
          f64 eg = f64_sub_hi(mg, mu);
          if (!iv_is_finite(eg)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
          if (eg > 0.0) { conj_hi = f64_add_hi(conj_hi, eg); }
        }
      }
      g = g + 1ULL;
    }
  }
  f64 d_lo = f64_sub_lo(f64_add_lo(st->cur_dual_fit, f64_add_lo(fix_lam0, bonus_lo)), conj_hi);
  if (!iv_is_finite(d_lo)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
  st->cert.D_lo = d_lo;
  return true;
}

/* 12. Direct single-leaf dual prune / close-leaf step (tags 9, 10) */
BWEN_FN bool pwq1_step_dual_leaf(const BwenPwqProb *prob, const f64 *lam0,
                                 const u64 *comp_id, const u64 *cert_w,
                                 u64 clen_w, BwenPwqState *st) {
  u64 pos = st->cur_pos; u64 n = prob->n; u64 p = prob->p;
  if (st->sp == 0ULL || pos == 0ULL || pos + 1ULL + n > clen_w) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  u64 tag = cert_w[pos - 1ULL];
  f64 mu = c0_bits_to_f64(cert_w[pos]);
  if (!iv_is_finite(mu) || !(mu >= 0.0)) {
    st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
  }
  const f64 *th = (const f64 *)(cert_w + pos + 1ULL);
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm = st->stack_mm[st->sp - 1ULL];
  f64 cut = 0.0;
  f64 mu_use = mu;
  if (tag == PWQ1_OP_DUAL_PRUNE) {
    if (st->pool_len != st->pool_M) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
    cut = st->pool_pHi[st->pool_M - 1ULL];
  } else {
    if (mm != 0ULL || st->pool_len == 0ULL) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    u64 j = 0ULL;
    while (j < p) {
      if (top[j] != PWQ1_FIXED0 && top[j] != PWQ1_FIXED1) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      j = j + 1ULL;
    }
    u64 hit_a = st->pool_len;
    u64 a = 0ULL;
    while (a < st->pool_len) {
      const f64 *pb = st->pool_beta + a * p;
      bool cons = true;
      j = 0ULL;
      while (j < p) {
        if (top[j] == PWQ1_FIXED0 && pb[j] != 0.0) { cons = false; }
        if (top[j] == PWQ1_FIXED1 && pb[j] == 0.0) { cons = false; }
        j = j + 1ULL;
      }
      if (cons && hit_a == st->pool_len) { hit_a = a; }
      a = a + 1ULL;
    }
    if (hit_a < st->pool_len) {
      cut = st->pool_pHi[hit_a];
    } else if (st->pool_len == st->pool_M) {
      cut = st->pool_pHi[st->pool_M - 1ULL];
    } else {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    mu_use = 0.0;
  }
  if (!pwq1_eval_dual_top(prob, lam0, comp_id, mu_use, th, st)) { return false; }
  f64 d_lo = st->cert.D_lo;
  f64 tol = c0_bits_to_f64(cert_w[2ULL]);
  f64 gap_hi = f64_sub_hi(cut, d_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi <= tol)) {
    st->cert.err_code = PWQ1_ERR_GAP_ABOVE_TOL; return false;
  }
  if (st->leaves_checked == 0ULL || d_lo < st->min_D_lo) { st->min_D_lo = d_lo; }
  st->leaves_checked = st->leaves_checked + 1ULL;
  st->sp = st->sp - 1ULL;
  st->cur_pos = pos + 1ULL + n;
  return true;
}

/* 13. Verified safe screening on stack top (tag 11: FIX0/FIX1/MP_COMP/MP_DOM0) */
BWEN_FN bool pwq1_step_screen(const BwenPwqProb *prob, const f64 *lam0,
                              const u64 *comp_id, const u64 *cert_w,
                              u64 clen_w, BwenPwqState *st) {
  u64 pos = st->cur_pos; u64 n = prob->n; u64 p = prob->p;
  if (st->sp == 0ULL || st->pool_len != st->pool_M || pos + 2ULL > clen_w) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  f64 mu = c0_bits_to_f64(cert_w[pos]);
  u64 n_fix = cert_w[pos + 1ULL];
  pos = pos + 2ULL;
  if (!iv_is_finite(mu) || !(mu >= 0.0)) {
    st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false;
  }
  if (n_fix == 0ULL || n_fix > 2ULL * p || pos + n_fix + n > clen_w) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  const u64 *fix_ops = cert_w + pos;
  const f64 *th = (const f64 *)(cert_w + pos + n_fix);
  if (!pwq1_eval_dual_top(prob, lam0, comp_id, mu, th, st)) { return false; }
  f64 raw_gap = f64_sub_hi(st->pool_pHi[st->pool_M - 1ULL], st->cert.D_lo);
  if (!iv_is_finite(raw_gap)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
  f64 gap_hi = (raw_gap > 0.0) ? raw_gap : 0.0;
  u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm0 = st->stack_mm[st->sp - 1ULL]; u64 mm = mm0;
  bool comp_d = (st->flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  u64 r = 0ULL;
  while (r < n_fix) {
    u64 op_w = fix_ops[r]; u64 kind = op_w >> 32ULL; u64 arg = op_w & 0xFFFFFFFFULL;
    if (kind == PWQ1_SCR_KIND_FIX0) {
      if (arg >= p || top[arg] != PWQ1_UNDEC) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      f64 sum_hi = f64_add_hi(st->cj_buf[arg], gap_hi);
      f64 thr_lo = f64_add_lo(lam0[arg], mu);
      if (!iv_is_finite(sum_hi) || !iv_is_finite(thr_lo) || !(sum_hi < thr_lo)) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      top[arg] = PWQ1_FIXED0;
    } else if (kind == PWQ1_SCR_KIND_FIX1) {
      if (arg >= p || top[arg] != PWQ1_UNDEC) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      f64 dh = st->dhp_buf[arg];
      if (!comp_d) {
        if (!(dh > gap_hi)) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
        top[arg] = PWQ1_FIXED1;
      } else {
        u64 cid = comp_id[arg]; f64 sec_hi = 0.0; u64 j = 0ULL;
        while (j < p) {
          if (comp_id[j] == cid) {
            if (top[j] == PWQ1_FIXED1 || top[j] >= PWQ1_MP_BASE) {
              st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
            }
            if (j != arg && top[j] == PWQ1_UNDEC && st->dhp_buf[j] > sec_hi) {
              sec_hi = st->dhp_buf[j];
            }
          }
          j = j + 1ULL;
        }
        f64 adv_lo = f64_sub_lo(dh, sec_hi);
        if (!iv_is_finite(adv_lo) || !(adv_lo > gap_hi)) {
          st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
        }
        top[arg] = PWQ1_FIXED1; j = 0ULL;
        while (j < p) {
          if (j != arg && comp_id[j] == cid) { top[j] = PWQ1_FIXED0; }
          j = j + 1ULL;
        }
      }
    } else if (kind == PWQ1_SCR_KIND_MP_COMP) {
      u64 cid = arg & 0xFFFFULL; u64 g = (arg >> 16ULL) & 0xFFFFULL;
      if (!comp_d || cid >= st->n_comps || g >= 64ULL || ((mm >> g) & 1ULL) != 0ULL) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      u64 u_cnt = 0ULL; f64 best_dh = 0.0; u64 j = 0ULL;
      while (j < p) {
        if (comp_id[j] == cid) {
          if (top[j] == PWQ1_FIXED1 || top[j] >= PWQ1_MP_BASE) {
            st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
          }
          if (top[j] == PWQ1_UNDEC) {
            u_cnt = u_cnt + 1ULL;
            if (st->dhp_buf[j] > best_dh) { best_dh = st->dhp_buf[j]; }
          }
        }
        j = j + 1ULL;
      }
      if (u_cnt < 2ULL || !(best_dh > gap_hi)) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      u8 mtag = (u8)(PWQ1_MP_BASE + g); j = 0ULL;
      while (j < p) {
        if (comp_id[j] == cid && top[j] == PWQ1_UNDEC) { top[j] = mtag; }
        j = j + 1ULL;
      }
      mm = mm | (1ULL << g); st->stack_mm[st->sp - 1ULL] = mm;
    } else if (kind == PWQ1_SCR_KIND_MP_DOM0) {
      if (!comp_d || arg >= p || top[arg] < PWQ1_MP_BASE) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      u64 g = (u64)(top[arg] - PWQ1_MP_BASE);
      if (g >= 64ULL || ((mm0 >> g) & 1ULL) == 0ULL || st->mp_cnt[g] == 0ULL) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      f64 gj_hi = f64_sub_hi(st->cj_buf[arg], lam0[arg]);
      f64 adv_lo = f64_sub_lo(st->mp_max[g], gj_hi);
      if (!iv_is_finite(gj_hi) || !iv_is_finite(adv_lo) || !(adv_lo > gap_hi)) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      top[arg] = PWQ1_FIXED0;
    } else {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    r = r + 1ULL;
  }
  st->cur_pos = pos + n_fix + n;
  return true;
}

/* 14. Binary branch & SOS1 cluster branch / split / singleton steps (tags 2..5) */
BWEN_FN bool pwq1_step_branch_sos1(u64 p, const u64 *comp_id, const u64 *cert_w,
                                   u64 clen_w, u64 tag, BwenPwqState *st) {
  bool comp_d = (st->flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  u64 stride = st->stride;
  if (tag == PWQ1_OP_BRANCH) {
    if (st->sp == 0ULL || st->sp >= st->max_depth || st->cur_pos >= clen_w) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    u64 bv = cert_w[st->cur_pos]; st->cur_pos = st->cur_pos + 1ULL;
    u8 *c0 = st->stack_assign + (st->sp - 1ULL) * stride;
    u8 *c1 = st->stack_assign + st->sp * stride;
    if (bv >= p || c0[bv] != PWQ1_UNDEC) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    u64 j = 0ULL;
    while (j < p) { c1[j] = c0[j]; j = j + 1ULL; }
    st->stack_mm[st->sp] = st->stack_mm[st->sp - 1ULL];
    c0[bv] = PWQ1_FIXED0; c1[bv] = PWQ1_FIXED1;
    if (comp_d) {
      u64 cid = comp_id[bv]; j = 0ULL;
      while (j < p) {
        if (j != bv && comp_id[j] == cid) {
          if (c1[j] == PWQ1_FIXED1 || c1[j] >= PWQ1_MP_BASE) {
            st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
          }
          c1[j] = PWQ1_FIXED0;
        }
        j = j + 1ULL;
      }
    }
    st->sp = st->sp + 1ULL;
    return true;
  }
  if (tag == PWQ1_OP_SOS1_SINGLETON) {
    if (st->sp == 0ULL || st->cur_pos + 2ULL > clen_w) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    u64 g = cert_w[st->cur_pos]; u64 idx = cert_w[st->cur_pos + 1ULL];
    st->cur_pos = st->cur_pos + 2ULL;
    u64 mm0 = st->stack_mm[st->sp - 1ULL];
    u8 *top = st->stack_assign + (st->sp - 1ULL) * stride;
    u8 mtag = (u8)(PWQ1_MP_BASE + g);
    if (g >= 64ULL || ((mm0 >> g) & 1ULL) == 0ULL || idx >= p || top[idx] != mtag) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    u64 j = 0ULL;
    while (j < p) {
      if (j != idx && top[j] == mtag) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      j = j + 1ULL;
    }
    top[idx] = PWQ1_FIXED1;
    st->stack_mm[st->sp - 1ULL] = mm0 & ~(1ULL << g);
    return true;
  }
  if (st->sp == 0ULL || st->sp >= st->max_depth || st->cur_pos + 2ULL > clen_w) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  u64 g = cert_w[st->cur_pos]; u64 cnt = cert_w[st->cur_pos + 1ULL];
  st->cur_pos = st->cur_pos + 2ULL;
  u64 mm0 = st->stack_mm[st->sp - 1ULL];
  if (g >= 64ULL || cnt == 0ULL || cnt > p || st->cur_pos + cnt > clen_w) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  u8 *c0 = st->stack_assign + (st->sp - 1ULL) * stride;
  u8 *c1 = st->stack_assign + st->sp * stride;
  u8 mtag = (u8)(PWQ1_MP_BASE + g);
  u64 j = 0ULL;
  while (j < p) { c1[j] = c0[j]; j = j + 1ULL; }
  if (tag == PWQ1_OP_SOS1_BRANCH) {
    if (((mm0 >> g) & 1ULL) != 0ULL) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
    u64 cid0 = 0ULL; u64 r = 0ULL;
    while (r < cnt) {
      u64 idx = cert_w[st->cur_pos + r];
      if (idx >= p || c1[idx] != PWQ1_UNDEC) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      if (comp_d) {
        if (r == 0ULL) { cid0 = comp_id[idx]; }
        else if (comp_id[idx] != cid0) {
          st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
        }
      }
      c0[idx] = PWQ1_FIXED0; c1[idx] = mtag;
      r = r + 1ULL;
    }
    st->stack_mm[st->sp] = mm0 | (1ULL << g);
  } else {
    if (((mm0 >> g) & 1ULL) == 0ULL) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
    u64 r = 0ULL;
    while (r < cnt) {
      u64 idx = cert_w[st->cur_pos + r];
      if (idx >= p || c0[idx] != mtag) {
        st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
      }
      c0[idx] = PWQ1_FIXED0; c1[idx] = 255u;
      r = r + 1ULL;
    }
    u8 repl = comp_d ? (u8)PWQ1_FIXED0 : (u8)PWQ1_UNDEC;
    j = 0ULL;
    while (j < p) {
      if (c1[j] == mtag) { c1[j] = repl; }
      else if (c1[j] == 255u) { c1[j] = mtag; }
      j = j + 1ULL;
    }
    st->stack_mm[st->sp] = mm0;
  }
  st->sp = st->sp + 1ULL;
  st->cur_pos = st->cur_pos + cnt;
  return true;
}

/* 15. Infeasibility & collapse-0 / collapse-1 step (tags 6..8) */
BWEN_FN bool pwq1_step_infeas_collapse(const BwenPwqProb *prob, const u64 *comp_id,
                                       u64 tag, BwenPwqState *st) {
  if (st->sp == 0ULL) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
  u64 p = prob->p; u64 K = st->card_K;
  bool exact_k = (st->flags & PWQ1_FLAG_EXACT_K) != 0ULL;
  bool comp_d = (st->flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  bool min_eff = (st->flags & PWQ1_FLAG_MIN_EFFECT) != 0ULL;
  u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 mm = st->stack_mm[st->sp - 1ULL];
  if (tag == PWQ1_OP_INFEAS) {
    u64 k1 = 0ULL; u64 n_avail = 0ULL; bool box_inf = false;
    u64 g = 0ULL;
    while (g < 64ULL) { st->mp_cnt[g] = 0ULL; g = g + 1ULL; }
    if (comp_d) {
      u64 c = 0ULL;
      while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; }
    }
    u64 j = 0ULL;
    while (j < p) {
      u8 s = top[j];
      if (s != PWQ1_FIXED0) {
        if (comp_d) {
          u64 cid = comp_id[j];
          if (st->cl_g[cid] == 0.0) { st->cl_g[cid] = 1.0; n_avail = n_avail + 1ULL; }
        } else {
          n_avail = n_avail + 1ULL;
        }
      }
      if (s == PWQ1_FIXED1) {
        k1 = k1 + 1ULL;
        if (min_eff) {
          if (prob->lo[j] > -st->delta_min && prob->hi[j] < st->delta_min) { box_inf = true; }
        } else if (prob->lo[j] == 0.0 && prob->hi[j] == 0.0) { box_inf = true; }
      } else if (s >= PWQ1_MP_BASE) {
        u64 mg = (u64)(s - PWQ1_MP_BASE);
        if (mg < 64ULL) { st->mp_cnt[mg] = st->mp_cnt[mg] + 1ULL; }
      }
      j = j + 1ULL;
    }
    u64 mp_act = 0ULL; bool empty_mp = false;
    g = 0ULL;
    while (g < 64ULL) {
      if (((mm >> g) & 1ULL) != 0ULL) {
        mp_act = mp_act + 1ULL;
        if (st->mp_cnt[g] == 0ULL) { empty_mp = true; }
      }
      g = g + 1ULL;
    }
    if (!box_inf && !empty_mp && !(k1 + mp_act > K) && !(exact_k && (n_avail < K))) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    st->sp = st->sp - 1ULL;
    return true;
  }
  if (tag == PWQ1_OP_COLLAPSE0) {
    u64 k1 = 0ULL; u64 mp_act = 0ULL;
    u64 g = 0ULL;
    while (g < 64ULL) { if (((mm >> g) & 1ULL) != 0ULL) { mp_act = mp_act + 1ULL; } g = g + 1ULL; }
    u64 j = 0ULL;
    while (j < p) { if (top[j] == PWQ1_FIXED1) { k1 = k1 + 1ULL; } j = j + 1ULL; }
    if (k1 + mp_act != K) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
    j = 0ULL;
    while (j < p) { if (top[j] == PWQ1_UNDEC) { top[j] = PWQ1_FIXED0; } j = j + 1ULL; }
    return true;
  }
  if (!exact_k || mm != 0ULL) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
  u64 k1 = 0ULL; u64 n_und = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (top[j] == PWQ1_FIXED1) { k1 = k1 + 1ULL; }
    else if (top[j] == PWQ1_UNDEC) { n_und = n_und + 1ULL; }
    else if (top[j] >= PWQ1_MP_BASE) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
    j = j + 1ULL;
  }
  if (k1 + n_und != K) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
  j = 0ULL;
  while (j < p) { if (top[j] == PWQ1_UNDEC) { top[j] = PWQ1_FIXED1; } j = j + 1ULL; }
  return true;
}

/* 16. Strict-root nonnegative PWQ primal-sphere OBBT step (tag 12) */
BWEN_FN bool pwq1_step_obbt(const BwenPwqProb *prob, BwenPwqState *st) {
  u64 n = prob->n; u64 p = prob->p;
  if ((st->flags & PWQ1_FLAG_OBBT) == 0ULL || st->sp != 1ULL ||
      st->leaves_checked != 0ULL || st->pool_len != st->pool_M ||
      st->stack_mm[0ULL] != 0ULL) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  u64 j = 0ULL;
  while (j < p) {
    if (st->stack_assign[j] != PWQ1_UNDEC) {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    if (!iv_is_finite(prob->lo[j]) || !(prob->lo[j] >= 0.0)) {
      st->cert.err_code = PWQ1_ERR_BAD_PROB; return false;
    }
    j = j + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n) {
    if (prob->w_neg[i] > 0.0 && prob->d_lo[i] != iv_ninf()) {
      st->cert.err_code = PWQ1_ERR_BAD_PROB; return false;
    }
    i = i + 1ULL;
  }
  u64 tot = n * p; u64 k = 0ULL;
  while (k < tot) {
    if (!iv_is_finite(prob->X[k]) || !(prob->X[k] >= 0.0)) {
      st->cert.err_code = PWQ1_ERR_BAD_PROB; return false;
    }
    k = k + 1ULL;
  }
  f64 p_cut = st->pool_pHi[st->pool_M - 1ULL];
  if (!iv_is_finite(p_cut) || !(p_cut >= 0.0)) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  f64 r_hi = f64_sqrt_hi(f64_mul_hi(2.0, p_cut));
  if (!iv_is_finite(r_hi)) { st->cert.err_code = PWQ1_ERR_DUAL_NONFIN; return false; }
  j = 0ULL;
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    f64 a_lo = 0.0; f64 a_hi = 0.0; f64 b_hi = 0.0;
    bool ok = true;
    i = 0ULL;
    while (i < n) {
      f64 wn = prob->w_neg[i];
      f64 xij = xj[i];
      if (wn > 0.0 && xij > 0.0) {
        f64 x2_lo = f64_mul_lo(xij, xij);
        f64 x2_hi = f64_mul_hi(xij, xij);
        a_lo = f64_add_lo(a_lo, f64_mul_lo(wn, x2_lo));
        a_hi = f64_add_hi(a_hi, f64_mul_hi(wn, x2_hi));
        f64 wx_lo = f64_mul_lo(wn, xij);
        f64 wx_hi = f64_mul_hi(wn, xij);
        f64 yi = prob->y[i];
        f64 term_hi = (yi >= 0.0) ? f64_mul_hi(wx_hi, yi) : f64_mul_hi(wx_lo, yi);
        b_hi = f64_add_hi(b_hi, term_hi);
        if (!iv_is_finite(a_lo) || !iv_is_finite(a_hi) || !iv_is_finite(b_hi)) {
          ok = false; break;
        }
      }
      i = i + 1ULL;
    }
    if (ok && a_lo > 1e-18) {
      f64 num = f64_add_hi(b_hi, f64_mul_hi(f64_sqrt_hi(a_hi), r_hi));
      if (iv_is_finite(num) && num >= 0.0) {
        f64 hi_n = f64_div_hi(num, a_lo);
        if (iv_is_finite(hi_n) && hi_n >= 0.0 && hi_n < st->eff_hi[j]) {
          st->eff_hi[j] = hi_n;
        }
      }
    }
    j = j + 1ULL;
  }
  return true;
}

/* 17. Single-pass DFS PWC1 proof-tree stream verifier */
BWEN_FN bool pwq1_replay_stream(const BwenPwqProb *prob, const f64 *lam0,
                                const u64 *comp_id, const u64 *cert_w,
                                u64 clen_w, BwenPwqState *st) {
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) { st->stack_assign[j] = PWQ1_UNDEC; j = j + 1ULL; }
  st->stack_mm[0ULL] = 0ULL;
  st->sp = 1ULL;
  u64 ev = 0ULL;
  while (ev < st->n_events) {
    if (st->cur_pos >= clen_w) { st->cert.err_code = PWQ1_ERR_BAD_CERT; return false; }
    u64 tag = cert_w[st->cur_pos];
    st->cur_pos = st->cur_pos + 1ULL;
    if (tag == PWQ1_OP_SPARSE_BETA) {
      if (!pwq1_sparse_primal_upper(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
      (void)pwq1_pool_insert(st, st->tmp_beta, st->cert.P_hi, p, st->pool_M);
    } else if (tag == PWQ1_OP_BRANCH || tag == PWQ1_OP_SOS1_BRANCH ||
               tag == PWQ1_OP_SOS1_SPLIT || tag == PWQ1_OP_SOS1_SINGLETON) {
      if (!pwq1_step_branch_sos1(p, comp_id, cert_w, clen_w, tag, st)) { return false; }
    } else if (tag == PWQ1_OP_INFEAS || tag == PWQ1_OP_COLLAPSE0 ||
               tag == PWQ1_OP_COLLAPSE1) {
      if (!pwq1_step_infeas_collapse(prob, comp_id, tag, st)) { return false; }
    } else if (tag == PWQ1_OP_DUAL_PRUNE || tag == PWQ1_OP_CLOSE_LEAF) {
      if (!pwq1_step_dual_leaf(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
    } else if (tag == PWQ1_OP_SCREEN) {
      if (!pwq1_step_screen(prob, lam0, comp_id, cert_w, clen_w, st)) { return false; }
    } else if (tag == PWQ1_OP_OBBT) {
      if (!pwq1_step_obbt(prob, st)) { return false; }
    } else {
      st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
    }
    ev = ev + 1ULL;
  }
  if (st->cur_pos != clen_w || st->sp != 0ULL || st->pool_len == 0ULL ||
      st->leaves_checked == 0ULL || !iv_is_finite(st->min_D_lo)) {
    st->cert.err_code = PWQ1_ERR_BAD_CERT; return false;
  }
  return true;
}

/* 18. Canonical 6-arg verified PWC1 proof-tree checker entrypoint */
BWEN_FN u64 bwen_pwq_l0_check_bytes(const u8 *prob_buf, u64 plen,
                                    const u8 *cert_buf, u64 clen,
                                    u8 *work, u64 wlen) {
  if (work == NULL || wlen < PWQ1_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  pwq1_wr_u64(work, 0ULL, 0ULL); pwq1_wr_f64(work, 8ULL, iv_ninf());
  pwq1_wr_f64(work, 16ULL, iv_pinf()); pwq1_wr_f64(work, 24ULL, iv_pinf());
  pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_BUF); pwq1_wr_u64(work, 40ULL, 0ULL);
  pwq1_wr_u64(work, 48ULL, 0ULL); pwq1_wr_u64(work, 56ULL, 0ULL);
  if (prob_buf == NULL || cert_buf == NULL || plen < PWQ1_PROB_HDR_BYTES ||
      clen < PWC1_HDR_WORDS * 8ULL || (((u64)prob_buf | plen) & 7ULL) != 0ULL ||
      (((u64)cert_buf | clen) & 7ULL) != 0ULL) { return 0ULL; }
  const u64 *cw = (const u64 *)cert_buf;
  u64 clen_w = clen / 8ULL;
  u64 magic = cw[0ULL]; u64 ver = cw[1ULL];
  f64 tol = c0_bits_to_f64(cw[2ULL]);
  u64 flags = cw[3ULL]; u64 K = cw[4ULL];
  f64 dmin = c0_bits_to_f64(cw[5ULL]);
  u64 n_comps = cw[6ULL]; u64 n_events = cw[7ULL];
  if (magic != PWC1_MAGIC || ver != PWC1_VERSION ||
      !iv_is_finite(tol) || !(tol >= 0.0) ||
      (flags & 0xFFFFFFFF000000F0ULL) != 0ULL) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_CERT); return 0ULL;
  }
  u64 pool_M = (flags >> 8ULL) & 255ULL;
  u64 max_depth = (flags >> 16ULL) & 65535ULL;
  bool comp_d = (flags & PWQ1_FLAG_COMP_DISTINCT) != 0ULL;
  bool min_eff = (flags & PWQ1_FLAG_MIN_EFFECT) != 0ULL;
  bool has_obbt = (flags & PWQ1_FLAG_OBBT) != 0ULL;
  if (min_eff) {
    if (!iv_is_finite(dmin) || !(dmin > 0.0)) {
      pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_CERT); return 0ULL;
    }
  } else if (cw[5ULL] != 0ULL) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_CERT); return 0ULL;
  }
  u64 n = pwq1_rd_u64(prob_buf, 16ULL);
  u64 p = pwq1_rd_u64(prob_buf, 24ULL);
  u64 need = pwq1_work_bytes(n, p, pool_M, max_depth);
  if (need == 0ULL || K > p || wlen < need) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_BUF); return 0ULL;
  }
  u64 hdr_tail = PWC1_HDR_WORDS + p + (comp_d ? p : 0ULL);
  if (clen_w < hdr_tail) { pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_CERT); return 0ULL; }
  u64 stride = pwq1_align8(p);
  u64 off = PWQ1_OUT_HDR_BYTES;
  f64 *pool_pHi = (f64 *)(work + off); off = off + pool_M * 8ULL;
  f64 *pool_beta = (f64 *)(work + off); off = off + pool_M * p * 8ULL;
  BwenPwqProb *prob = (BwenPwqProb *)(work + off);
  off = off + pwq1_align8((u64)sizeof(BwenPwqProb));
  if (!pwq1_parse_prob_bytes(prob_buf, plen, prob)) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_PROB); return 0ULL;
  }
  const f64 *lam0 = (const f64 *)(cert_buf + PWC1_HDR_WORDS * 8ULL);
  const u64 *comp_id = comp_d ? (cw + PWC1_HDR_WORDS + p) : NULL;
  if (!pwq1_validate_prob(prob, lam0, comp_id, n_comps, flags)) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_PROB); return 0ULL;
  }
  BwenPwqState *st = (BwenPwqState *)(work + off);
  off = off + pwq1_align8((u64)sizeof(BwenPwqState));
  st->pool_pHi = pool_pHi; st->pool_beta = pool_beta;
  st->work_2n = (f64 *)(work + off); off = off + 2ULL * n * 8ULL;
  st->col_norm_hi = (f64 *)(work + off); off = off + p * 8ULL;
  st->col_norm_ok = work + off; off = off + stride;
  st->stack_assign = work + off; off = off + max_depth * stride;
  st->stack_mm = (u64 *)(work + off); off = off + max_depth * 8ULL;
  st->cl_g = (f64 *)(work + off); off = off + p * 8ULL;
  st->mp_max = (f64 *)(work + off); off = off + 64ULL * 8ULL;
  st->mp_cnt = (u64 *)(work + off); off = off + 64ULL * 8ULL;
  st->cj_buf = (f64 *)(work + off); off = off + p * 8ULL;
  st->dhp_buf = (f64 *)(work + off); off = off + p * 8ULL;
  st->tmp_beta = (f64 *)(work + off); off = off + p * 8ULL;
  st->eff_hi = (f64 *)(work + off);
  if (has_obbt) {
    u64 jj = 0ULL;
    while (jj < p) { st->eff_hi[jj] = prob->hi[jj]; jj = jj + 1ULL; }
    prob->hi = st->eff_hi;
  }
  f64 nf = (f64)n; f64 nu_hi = f64_mul_hi(nf, iv_u()); f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_DUAL_NONFIN); return 0ULL;
  }
  st->n_coeff_hi = f64_div_hi(nu_hi, denom_lo);
  st->eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  if (!iv_is_finite(st->n_coeff_hi) || !iv_is_finite(st->eta_n)) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_DUAL_NONFIN); return 0ULL;
  }
  st->flags = flags; st->card_K = K; st->pool_M = pool_M; st->max_depth = max_depth;
  st->n_comps = n_comps; st->n_events = n_events; st->stride = stride; st->pool_len = 0ULL;
  st->sp = 0ULL; st->cur_pos = hdr_tail; st->leaves_checked = 0ULL;
  st->delta_min = dmin; st->min_D_lo = iv_pinf();
  st->cert.certified = 0ULL; st->cert.err_code = PWQ1_OK;
  u64 j = 0ULL;
  while (j < p) { st->col_norm_ok[j] = 0u; j = j + 1ULL; }
  if (!pwq1_replay_stream(prob, lam0, comp_id, cw, clen_w, st)) {
    pwq1_wr_u64(work, 32ULL, st->cert.err_code); return 0ULL;
  }
  j = 0ULL;
  while (j < p) {
    if (st->col_norm_ok[j] == 0u &&
        !iv_norm2_sq_f64(prob->X + j * n, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      pwq1_wr_u64(work, 32ULL, PWQ1_ERR_BAD_PROB); return 0ULL;
    }
    j = j + 1ULL;
  }
  f64 best_p = st->pool_pHi[0ULL]; f64 gap_hi = f64_sub_hi(best_p, st->min_D_lo);
  if (!iv_is_finite(best_p) || !iv_is_finite(gap_hi)) {
    pwq1_wr_u64(work, 32ULL, PWQ1_ERR_DUAL_NONFIN); return 0ULL;
  }
  if (gap_hi < 0.0) { gap_hi = 0.0; }
  pwq1_wr_u64(work, 0ULL, 1ULL); pwq1_wr_f64(work, 8ULL, st->min_D_lo);
  pwq1_wr_f64(work, 16ULL, best_p); pwq1_wr_f64(work, 24ULL, gap_hi);
  pwq1_wr_u64(work, 32ULL, PWQ1_OK); pwq1_wr_u64(work, 40ULL, st->leaves_checked);
  pwq1_wr_u64(work, 48ULL, st->pool_len); pwq1_wr_u64(work, 56ULL, pool_M);
  return 1ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_PWQ_L0_CHECKER_H */
