#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_KKT_OBBT_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_KKT_OBBT_H

/*
 * bwen_l0_card_kkt_obbt.h - Study D Upgrade 1A: Single-cut signed-y_hat KKT witness OBBT
 * extension (mode 2 = L0C1_OBBT_DUAL_KKT on existing L0C1_OP_OBBT_TIGHTEN tag 15).
 *
 * Noninvasive standalone header included right before l0c1_step_obbt in both
 * bwen_l0_card_checker.h and bwen_l0_card_checker_avx512.h (0 BwenL0C1State changes,
 * 0 extra workspace bytes). Strict LeanQbe C0: <= 6 args/fn, 0 recursion, 0 malloc,
 * 0 for loops, 0 &local, 0 local arrays, 0 struct copies, braced if/while, <= 100 cols.
 */

/* 17c-1. Apply n_kkt KKT nonnegative witnesses u_i = max(0, X_ij - tau * yh_hi[i]) */
BWEN_FN bool l0c1_obbt_apply_kkt(const BwenL0C1Prob *prob, const u64 *kkt_w,
                                 u64 n_kkt, f64 r_hi, f64 *eff_hi,
                                 BwenL0C1State *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  const f64 *yh_hi = st->work_2n;
  f64 *u = st->work_2n + n;
  u64 k = 0ULL;
  while (k < n_kkt) {
    u64 j = kkt_w[2ULL * k];
    f64 tau = c0_bits_to_f64(kkt_w[2ULL * k + 1ULL]);
    if (j >= p || !iv_is_finite(tau) || !(tau >= 0.0)) {
      st->cert.err_code = L0C1_ERR_BAD_CERT;
      return false;
    }
    const f64 *xj = prob->X + j * n;
    u64 i = 0ULL;
    while (i < n) {
      f64 v = xj[i] - tau * yh_hi[i];
      if (!iv_is_finite(v)) {
        st->cert.err_code = L0C1_ERR_DUAL_NONFIN;
        return false;
      }
      u[i] = (v > 0.0) ? v : 0.0;
      i = i + 1ULL;
    }
    if (!iv_dot_f64(u, xj, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN;
      return false;
    }
    f64 ux_lo = st->cert.tmp_lo;
    if (!iv_norm2_sq_f64(u, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN;
      return false;
    }
    f64 u2_hi = st->cert.tmp_hi;
    if (!iv_dot_f64(u, yh_hi, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN;
      return false;
    }
    f64 uy_hi = st->cert.tmp_hi;
    if (ux_lo > 1e-18) {
      f64 unorm_hi = f64_sqrt_hi(u2_hi);
      f64 num_hi = f64_add_hi(uy_hi, f64_mul_hi(unorm_hi, r_hi));
      f64 hi_n = f64_div_hi(num_hi, ux_lo);
      if (iv_is_finite(hi_n)) {
        if (hi_n < 0.0) {
          hi_n = 0.0;
        }
        if (hi_n < eff_hi[j]) {
          eff_hi[j] = hi_n;
        }
      }
    }
    k = k + 1ULL;
  }
  return true;
}

/* 17c-2. Strict-root single-cut signed-y_hat KKT OBBT step (tag 15, mode 2) */
BWEN_FN bool l0c1_step_obbt_kkt(const BwenL0C1Prob *prob, const f64 *lam0,
                                const u64 *comp_id, const u64 *cert_w,
                                u64 clen_w, BwenL0C1State *st) {
  u64 pos = st->cur_pos;
  u64 n = prob->n;
  u64 p = prob->p;
  if ((st->flags & L0C1_FLAG_SHARD_INIT) != 0ULL || pos + 3ULL > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT;
    return false;
  }
  f64 mu = c0_bits_to_f64(cert_w[pos + 1ULL]);
  u64 n_kkt = cert_w[pos + 2ULL];
  if (!iv_is_finite(mu) || !(mu >= 0.0) || n_kkt > p ||
      pos + 3ULL + n + 2ULL * n_kkt > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT;
    return false;
  }
  const f64 *th = (const f64 *)(cert_w + pos + 3ULL);
  if (!l0c1_obbt_dual_radius(prob, lam0, comp_id, th, mu, st)) {
    return false;
  }
  f64 r_hi = st->cert.tmp_hi;
  f64 *yh_hi = st->work_2n;
  u64 i = 0ULL;
  while (i < n) {
    f64 yhi = f64_sub_hi(prob->y[i], th[i]);
    if (!iv_is_finite(yhi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN;
      return false;
    }
    yh_hi[i] = yhi;
    i = i + 1ULL;
  }
  if (!l0c1_obbt_apply_kkt(prob, cert_w + pos + 3ULL + n, n_kkt, r_hi,
                           st->tmp_beta + p, st)) {
    return false;
  }
  st->cur_pos = pos + 3ULL + n + 2ULL * n_kkt;
  return true;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_KKT_OBBT_H */
