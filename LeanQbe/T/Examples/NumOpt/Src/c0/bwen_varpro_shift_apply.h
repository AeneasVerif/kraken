#ifndef LEANQBE_NUMOPT_BWEN_VARPRO_SHIFT_APPLY_H
#define LEANQBE_NUMOPT_BWEN_VARPRO_SHIFT_APPLY_H

/*
 * bwen_varpro_shift_apply.h - Verified opt-in Stage-2 1D Wavelength-Shift
 * Applier (SHF1) for BWN1 problems (Certify-Don't-Verify WP-5).
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args/fn, 0 recursion, 0 malloc,
 * 0 local arrays, 0 &local, 0 libm, <= 100 cols.
 *
 * 32-byte 8-byte-aligned SHF1 certificate:
 *   word 0 (off  0): magic     = 0x31464853ULL ("SHF1" little-endian)
 *   word 1 (off  8): ver_mode  = (ver & 0xFFFFFFFFULL) | (mode << 32ULL)
 *                    ver = 1ULL, mode in {0 = LINEAR_CLAMP, 1 = CATMULL_LIN_EXTRAP}
 *   word 2 (off 16): delta_hat (f64, finite, |delta_hat| <= delta_max)
 *   word 3 (off 24): delta_max (f64, finite, 0.0 <= delta_max <= 4.0)
 *
 * 64-byte certified output header (work[0..63]) + P_shifted BWN1 (work[64..64+plen-1]):
 *   word 0 (off  0): status (1ULL = certified, 0ULL = rejected)
 *   word 1 (off  8): apply_y_err2_hi (f64, ||y_out - T_{-delta} y||_2^2 <= err2_hi)
 *   word 2 (off 16): max_row_err_hi  (f64, ||y_out - T_{-delta} y||_inf <= max_err_hi)
 *   word 3 (off 24): delta_hat (f64, verbatim from SHF1)
 *   word 4 (off 32): mode      (u64, verbatim from SHF1; err_code on status == 0)
 *   word 5 (off 40): n         (u64, P.n)
 *   word 6 (off 48): p         (u64, P.p)
 *   word 7 (off 56): out_bwn1_len (u64, plen)
 */

#include "iv64.h"

#define BWEN_SHF_BWN1_MAGIC        0x314E5742ULL /* "BWN1" */
#define BWEN_SHF_BWN1_VERSION      1ULL
#define BWEN_SHF_BWN1_HDR_BYTES    64ULL
#define BWEN_SHF_SHF1_MAGIC        0x31464853ULL /* "SHF1" */
#define BWEN_SHF_SHF1_VERSION      1ULL
#define BWEN_SHF_SHF1_HDR_BYTES    32ULL
#define BWEN_SHF_OUT_HDR_BYTES     64ULL
#define BWEN_SHF_MAX_DIM           1048576ULL

#define BWEN_SHF_MODE_LINEAR_CLAMP       0ULL
#define BWEN_SHF_MODE_CATMULL_LIN_EXTRAP 1ULL

#define BWEN_SHF_KIND_GROUP_SGL    2u

#define BWEN_SHF_ERR_BAD_BUF       1ULL
#define BWEN_SHF_ERR_BAD_PROB      2ULL
#define BWEN_SHF_ERR_BAD_SHF       3ULL
#define BWEN_SHF_ERR_NONFIN_OUT    4ULL

static inline u64 bwen_shf_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void bwen_shf_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline f64 bwen_shf_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(bwen_shf_rd_u64(p, off));
}

static inline void bwen_shf_wr_f64(u8 *p, u64 off, f64 v) {
  bwen_shf_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 bwen_shf_align8(u64 x) { return (x + 7ULL) & ~7ULL; }

static inline void bwen_shf_write_err(u8 *work, u64 wlen, u64 code) {
  if (work != NULL && wlen >= BWEN_SHF_OUT_HDR_BYTES &&
      (((u64)work) & 7ULL) == 0ULL) {
    bwen_shf_wr_u64(work, 0ULL, 0ULL);
    bwen_shf_wr_f64(work, 8ULL, iv_pinf());
    bwen_shf_wr_f64(work, 16ULL, iv_pinf());
    bwen_shf_wr_f64(work, 24ULL, iv_pinf());
    bwen_shf_wr_u64(work, 32ULL, code);
    bwen_shf_wr_u64(work, 40ULL, 0ULL);
    bwen_shf_wr_u64(work, 48ULL, 0ULL);
    bwen_shf_wr_u64(work, 56ULL, 0ULL);
  }
}

/* 1. Outward-rounded 4-tap stencil weights [w4_lo[t], w4_hi[t]] (t = 0..3). */
BWEN_FN bool bwen_shf_weights(f64 f, u64 mode, f64 *w4_lo, f64 *w4_hi) {
  if (w4_lo == NULL || w4_hi == NULL || !iv_is_finite(f) ||
      !(f >= 0.0) || !(f < 1.0) || mode > 1ULL) {
    return false;
  }
  if (f == 0.0) {
    w4_lo[0ULL] = 0.0; w4_hi[0ULL] = 0.0;
    w4_lo[1ULL] = 1.0; w4_hi[1ULL] = 1.0;
    w4_lo[2ULL] = 0.0; w4_hi[2ULL] = 0.0;
    w4_lo[3ULL] = 0.0; w4_hi[3ULL] = 0.0;
    return true;
  }
  if (mode == BWEN_SHF_MODE_LINEAR_CLAMP) {
    f64 olo = f64_sub_lo(1.0, f);
    f64 ohi = f64_sub_hi(1.0, f);
    if (!iv_is_finite(olo) || !iv_is_finite(ohi)) { return false; }
    if (olo < 0.0) { olo = 0.0; }
    w4_lo[0ULL] = 0.0; w4_hi[0ULL] = 0.0;
    w4_lo[1ULL] = olo; w4_hi[1ULL] = ohi;
    w4_lo[2ULL] = f;   w4_hi[2ULL] = f;
    w4_lo[3ULL] = 0.0; w4_hi[3ULL] = 0.0;
    return true;
  }
  f64 f2_lo = f64_mul_lo(f, f);
  f64 f2_hi = f64_mul_hi(f, f);
  if (f2_lo < 0.0) { f2_lo = 0.0; }
  f64 f3_lo = f64_mul_lo(f2_lo, f);
  f64 f3_hi = f64_mul_hi(f2_hi, f);
  if (f3_lo < 0.0) { f3_lo = 0.0; }
  f64 t0_lo = f64_sub_lo(f64_sub_lo(f64_mul_lo(2.0, f2_lo), f), f3_hi);
  f64 t0_hi = f64_sub_hi(f64_sub_hi(f64_mul_hi(2.0, f2_hi), f), f3_lo);
  f64 t1_lo = f64_sub_lo(f64_add_lo(2.0, f64_mul_lo(3.0, f3_lo)), f64_mul_hi(5.0, f2_hi));
  f64 t1_hi = f64_sub_hi(f64_add_hi(2.0, f64_mul_hi(3.0, f3_hi)), f64_mul_lo(5.0, f2_lo));
  f64 t2_lo = f64_sub_lo(f64_add_lo(f, f64_mul_lo(4.0, f2_lo)), f64_mul_hi(3.0, f3_hi));
  f64 t2_hi = f64_sub_hi(f64_add_hi(f, f64_mul_hi(4.0, f2_hi)), f64_mul_lo(3.0, f3_lo));
  f64 t3_lo = f64_sub_lo(f3_lo, f2_hi);
  f64 t3_hi = f64_sub_hi(f3_hi, f2_lo);
  w4_lo[0ULL] = f64_mul_lo(0.5, t0_lo); w4_hi[0ULL] = f64_mul_hi(0.5, t0_hi);
  w4_lo[1ULL] = f64_mul_lo(0.5, t1_lo); w4_hi[1ULL] = f64_mul_hi(0.5, t1_hi);
  w4_lo[2ULL] = f64_mul_lo(0.5, t2_lo); w4_hi[2ULL] = f64_mul_hi(0.5, t2_hi);
  w4_lo[3ULL] = f64_mul_lo(0.5, t3_lo); w4_hi[3ULL] = f64_mul_hi(0.5, t3_hi);
  if (!iv_is_finite(w4_lo[0ULL]) || !iv_is_finite(w4_hi[0ULL]) ||
      !iv_is_finite(w4_lo[1ULL]) || !iv_is_finite(w4_hi[1ULL]) ||
      !iv_is_finite(w4_lo[2ULL]) || !iv_is_finite(w4_hi[2ULL]) ||
      !iv_is_finite(w4_lo[3ULL]) || !iv_is_finite(w4_hi[3ULL])) {
    return false;
  }
  return true;
}

/*
 * 2. Certified 4-tap 1D shift y_out = T_{-delta} y_in with outward-rounded
 *    interval tracking: ||y_out - T_{-delta} y_in||_2^2 <= err_pair[0] and
 *    ||y_out - T_{-delta} y_in||_inf <= err_pair[1].
 *    Caller supplies 10 f64 slots at err_pair: [0..1] outputs, [2..9] scratch.
 */
BWEN_FN bool bwen_shf_apply_vec(const f64 *y_in, f64 *y_out, u64 n,
                                f64 delta, u64 mode, f64 *err_pair) {
  if (y_in == NULL || y_out == NULL || err_pair == NULL ||
      n < 2ULL || n > BWEN_SHF_MAX_DIM || mode > 1ULL ||
      !iv_is_finite(delta) || !(iv_abs(delta) <= 4.0)) {
    return false;
  }
  u64 chk = 0ULL;
  while (chk < n) {
    if (!iv_is_finite(y_in[chk])) { return false; }
    chk = chk + 1ULL;
  }
  if (delta == 0.0) {
    u64 k = 0ULL;
    while (k < n) {
      y_out[k] = y_in[k];
      k = k + 1ULL;
    }
    err_pair[0ULL] = 0.0;
    err_pair[1ULL] = 0.0;
    return true;
  }
  f64 s = -delta;
  bool neg = (s < 0.0);
  f64 a = neg ? -s : s;
  u64 m = 0ULL;
  f64 f = a;
  if (a >= 4.0) { m = 4ULL; f = 0.0; }
  else if (a >= 3.0) { m = 3ULL; f = a - 3.0; }
  else if (a >= 2.0) { m = 2ULL; f = a - 2.0; }
  else if (a >= 1.0) { m = 1ULL; f = a - 1.0; }
  if (!iv_is_finite(f) || !(f >= 0.0) || !(f < 1.0)) { return false; }
  f64 *w4_lo = err_pair + 2ULL;
  f64 *w4_hi = err_pair + 6ULL;
  if (!bwen_shf_weights(f, mode, w4_lo, w4_hi)) { return false; }
  f64 err2_hi = 0.0;
  f64 max_err_hi = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    f64 acc_lo = 0.0;
    f64 acc_hi = 0.0;
    u64 t = 0ULL;
    while (t < 4ULL) {
      u64 idx_b = neg ? (i + 9ULL - m - t) : (i + m + t + 7ULL);
      f64 vl = 0.0;
      f64 vh = 0.0;
      if (idx_b >= 8ULL && idx_b < n + 8ULL) {
        vl = y_in[idx_b - 8ULL];
        vh = vl;
      } else if (mode == BWEN_SHF_MODE_LINEAR_CLAMP) {
        vl = (idx_b < 8ULL) ? y_in[0ULL] : y_in[n - 1ULL];
        vh = vl;
      } else if (idx_b < 8ULL) {
        f64 d = (f64)(8ULL - idx_b);
        f64 sl_lo = f64_sub_lo(y_in[1ULL], y_in[0ULL]);
        f64 sl_hi = f64_sub_hi(y_in[1ULL], y_in[0ULL]);
        vl = f64_sub_lo(y_in[0ULL], f64_mul_hi(d, sl_hi));
        vh = f64_sub_hi(y_in[0ULL], f64_mul_lo(d, sl_lo));
      } else {
        f64 d = (f64)(idx_b - n - 7ULL);
        f64 sr_lo = f64_sub_lo(y_in[n - 1ULL], y_in[n - 2ULL]);
        f64 sr_hi = f64_sub_hi(y_in[n - 1ULL], y_in[n - 2ULL]);
        vl = f64_add_lo(y_in[n - 1ULL], f64_mul_lo(d, sr_lo));
        vh = f64_add_hi(y_in[n - 1ULL], f64_mul_hi(d, sr_hi));
      }
      f64 wl = w4_lo[t];
      f64 wh = w4_hi[t];
      f64 p00_lo = f64_mul_lo(wl, vl); f64 p00_hi = f64_mul_hi(wl, vl);
      f64 p01_lo = f64_mul_lo(wl, vh); f64 p01_hi = f64_mul_hi(wl, vh);
      f64 p10_lo = f64_mul_lo(wh, vl); f64 p10_hi = f64_mul_hi(wh, vl);
      f64 p11_lo = f64_mul_lo(wh, vh); f64 p11_hi = f64_mul_hi(wh, vh);
      if (!iv_is_finite(p00_lo) || !iv_is_finite(p00_hi) ||
          !iv_is_finite(p01_lo) || !iv_is_finite(p01_hi) ||
          !iv_is_finite(p10_lo) || !iv_is_finite(p10_hi) ||
          !iv_is_finite(p11_lo) || !iv_is_finite(p11_hi)) {
        return false;
      }
      f64 p_lo = p00_lo;
      if (p01_lo < p_lo) { p_lo = p01_lo; }
      if (p10_lo < p_lo) { p_lo = p10_lo; }
      if (p11_lo < p_lo) { p_lo = p11_lo; }
      f64 p_hi = p00_hi;
      if (p01_hi > p_hi) { p_hi = p01_hi; }
      if (p10_hi > p_hi) { p_hi = p10_hi; }
      if (p11_hi > p_hi) { p_hi = p11_hi; }
      acc_lo = f64_add_lo(acc_lo, p_lo);
      acc_hi = f64_add_hi(acc_hi, p_hi);
      if (!iv_is_finite(acc_lo) || !iv_is_finite(acc_hi)) { return false; }
      t = t + 1ULL;
    }
    f64 mid = 0.5 * (acc_lo + acc_hi);
    f64 e1 = f64_sub_hi(mid, acc_lo);
    f64 e2 = f64_sub_hi(acc_hi, mid);
    if (!iv_is_finite(mid) || !iv_is_finite(e1) || !iv_is_finite(e2)) {
      return false;
    }
    f64 ei = (e1 > e2) ? e1 : e2;
    if (ei < 0.0) { ei = 0.0; }
    f64 ei2 = f64_mul_hi(ei, ei);
    err2_hi = f64_add_hi(err2_hi, ei2);
    if (ei > max_err_hi) { max_err_hi = ei; }
    if (!iv_is_finite(ei2) || !iv_is_finite(err2_hi)) { return false; }
    y_out[i] = mid;
    i = i + 1ULL;
  }
  err_pair[0ULL] = err2_hi;
  err_pair[1ULL] = max_err_hi;
  return true;
}

/* 3. EXPORT: Verified BWN1 + SHF1 validation, verbatim X/reg/box/groups copy,
 *    certified y -> T_{-delta} y shift, and 64-byte header + P_shifted emitter. */
BWEN_FN u64 bwen_varpro_shift_apply_bytes(const u8 *prob_buf, u64 plen,
                                          const u8 *shf_buf, u64 slen,
                                          u8 *work, u64 wlen) {
  if (prob_buf == NULL || shf_buf == NULL || work == NULL ||
      (((((u64)prob_buf) | ((u64)shf_buf) | ((u64)work)) & 7ULL) != 0ULL) ||
      (plen & 7ULL) != 0ULL || plen < BWEN_SHF_BWN1_HDR_BYTES ||
      slen != BWEN_SHF_SHF1_HDR_BYTES ||
      wlen < BWEN_SHF_OUT_HDR_BYTES || wlen - BWEN_SHF_OUT_HDR_BYTES < plen) {
    bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_BUF);
    return 0ULL;
  }
  u64 n = bwen_shf_rd_u64(prob_buf, 16ULL);
  u64 p = bwen_shf_rd_u64(prob_buf, 24ULL);
  u64 ng = bwen_shf_rd_u64(prob_buf, 32ULL);
  if (bwen_shf_rd_u64(prob_buf, 0ULL) != BWEN_SHF_BWN1_MAGIC ||
      bwen_shf_rd_u64(prob_buf, 8ULL) != BWEN_SHF_BWN1_VERSION ||
      bwen_shf_rd_u64(prob_buf, 40ULL) != 0ULL ||
      n < 2ULL || n > BWEN_SHF_MAX_DIM || p == 0ULL || p > BWEN_SHF_MAX_DIM ||
      ng > p) {
    bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 np = n * p;
  u64 pexpect = BWEN_SHF_BWN1_HDR_BYTES + np * 8ULL + n * 8ULL + p * 40ULL;
  if (ng > 0ULL) {
    pexpect = pexpect + bwen_shf_align8((ng + 1ULL) * 4ULL) +
              bwen_shf_align8(ng * 4ULL) + ng * 8ULL;
  }
  if (bwen_shf_rd_u64(prob_buf, 56ULL) != pexpect || plen != pexpect) {
    bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 vm = bwen_shf_rd_u64(shf_buf, 8ULL);
  u64 shf_ver = vm & 0xFFFFFFFFULL;
  u64 mode = vm >> 32ULL;
  f64 delta_hat = bwen_shf_rd_f64(shf_buf, 16ULL);
  f64 delta_max = bwen_shf_rd_f64(shf_buf, 24ULL);
  if (bwen_shf_rd_u64(shf_buf, 0ULL) != BWEN_SHF_SHF1_MAGIC ||
      shf_ver != BWEN_SHF_SHF1_VERSION || mode > 1ULL ||
      !iv_is_finite(delta_hat) || !iv_is_finite(delta_max) ||
      !(delta_max >= 0.0) || !(delta_max <= 4.0) ||
      !(iv_abs(delta_hat) <= delta_max)) {
    bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_SHF);
    return 0ULL;
  }
  u8 *out_bwn1 = work + BWEN_SHF_OUT_HDR_BYTES;
  const f64 *X_in = (const f64 *)(prob_buf + BWEN_SHF_BWN1_HDR_BYTES);
  f64 *X_out = (f64 *)(out_bwn1 + BWEN_SHF_BWN1_HDR_BYTES);
  u64 xk = 0ULL;
  while (xk < np) {
    f64 xv = X_in[xk];
    if (!iv_is_finite(xv)) {
      bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_PROB);
      return 0ULL;
    }
    X_out[xk] = xv;
    xk = xk + 1ULL;
  }
  u64 off_lp = BWEN_SHF_BWN1_HDR_BYTES + np * 8ULL + n * 8ULL;
  const f64 *lam_pos = (const f64 *)(prob_buf + off_lp);
  const f64 *lam_neg = (const f64 *)(prob_buf + off_lp + p * 8ULL);
  const f64 *rho = (const f64 *)(prob_buf + off_lp + 2ULL * p * 8ULL);
  const f64 *lo = (const f64 *)(prob_buf + off_lp + 3ULL * p * 8ULL);
  const f64 *hi = (const f64 *)(prob_buf + off_lp + 4ULL * p * 8ULL);
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = lam_pos[j];
    f64 ln = lam_neg[j];
    f64 rj = rho[j];
    f64 lj = lo[j];
    f64 hj = hi[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0) ||
        !iv_is_finite(ln) || !(ln >= 0.0) ||
        !iv_is_finite(rj) || !(rj >= 0.0) ||
        iv_is_nan(lj) || iv_is_nan(hj) || !(lj <= hj) ||
        lj == iv_pinf() || hj == iv_ninf()) {
      bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_PROB);
      return 0ULL;
    }
    j = j + 1ULL;
  }
  if (ng > 0ULL) {
    u64 off_gp = off_lp + 5ULL * p * 8ULL;
    u64 off_gk = off_gp + bwen_shf_align8((ng + 1ULL) * 4ULL);
    u64 off_gw = off_gk + bwen_shf_align8(ng * 4ULL);
    const u32 *gptr = (const u32 *)(prob_buf + off_gp);
    const u32 *gkind = (const u32 *)(prob_buf + off_gk);
    const f64 *gw = (const f64 *)(prob_buf + off_gw);
    if ((u64)gptr[0ULL] != 0ULL || (u64)gptr[ng] != p) {
      bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_PROB);
      return 0ULL;
    }
    u64 g = 0ULL;
    while (g < ng) {
      u64 g0 = (u64)gptr[g];
      u64 g1 = (u64)gptr[g + 1ULL];
      f64 w_g = gw[g];
      if (!(g0 < g1) || g1 > p || gkind[g] > BWEN_SHF_KIND_GROUP_SGL ||
          !iv_is_finite(w_g) || !(w_g >= 0.0)) {
        bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_BAD_PROB);
        return 0ULL;
      }
      g = g + 1ULL;
    }
  }
  u64 off = off_lp;
  while (off < plen) {
    bwen_shf_wr_u64(out_bwn1, off, bwen_shf_rd_u64(prob_buf, off));
    off = off + 8ULL;
  }
  const f64 *y_in = (const f64 *)(prob_buf + BWEN_SHF_BWN1_HDR_BYTES + np * 8ULL);
  f64 *y_out = (f64 *)(out_bwn1 + BWEN_SHF_BWN1_HDR_BYTES + np * 8ULL);
  f64 *err_pair = (f64 *)work;
  if (!bwen_shf_apply_vec(y_in, y_out, n, delta_hat, mode, err_pair)) {
    bwen_shf_write_err(work, wlen, BWEN_SHF_ERR_NONFIN_OUT);
    return 0ULL;
  }
  f64 apply_y_err2_hi = err_pair[0ULL];
  f64 max_row_err_hi = err_pair[1ULL];
  u64 hw = 0ULL;
  while (hw < 8ULL) {
    bwen_shf_wr_u64(out_bwn1, hw * 8ULL, bwen_shf_rd_u64(prob_buf, hw * 8ULL));
    hw = hw + 1ULL;
  }
  bwen_shf_wr_u64(work, 0ULL, 1ULL);
  bwen_shf_wr_f64(work, 8ULL, apply_y_err2_hi);
  bwen_shf_wr_f64(work, 16ULL, max_row_err_hi);
  bwen_shf_wr_f64(work, 24ULL, delta_hat);
  bwen_shf_wr_u64(work, 32ULL, mode);
  bwen_shf_wr_u64(work, 40ULL, n);
  bwen_shf_wr_u64(work, 48ULL, p);
  bwen_shf_wr_u64(work, 56ULL, plen);
  return 1ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_VARPRO_SHIFT_APPLY_H */
