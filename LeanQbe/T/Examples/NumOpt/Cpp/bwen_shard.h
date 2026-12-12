#ifndef LEANQBE_NUMOPT_BWEN_SHARD_H
#define LEANQBE_NUMOPT_BWEN_SHARD_H

/*
 * bwen_shard.h - C0-compatible sharded Stage-2 dual conjugate verifier and
 * sound shard combiner matching LeanQbe.T.Examples.NumOpt.Spec.WireShard.
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, <= 100 cols.
 */

#include "bwen_checker.h"

#define BWEN_SHARD_REQ_HDR_BYTES  24ULL
#define BWEN_SHARD_OUT_HDR_BYTES  32ULL
#define BWEN_SHARD_FLAG_GROUPS    0ULL
#define BWEN_SHARD_FLAG_BWEN_COLS 1ULL

/* Compute certified dual fit lower bound: <y, theta>_lo - 0.5 * ||theta||_2^2_hi */
BWEN_FN f64 bwen_dual_fit_lo(const BwenProb *prob, const f64 *theta,
                             BwenCertOut *out) {
  u64 n = prob->n;
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      return iv_ninf();
    }
    i = i + 1ULL;
  }
  if (!iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    return iv_ninf();
  }
  f64 yt_lo = out->tmp_lo;
  if (!iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    return iv_ninf();
  }
  f64 tt_hi = out->tmp_hi;
  f64 fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(fit_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    return iv_ninf();
  }
  out->err_code = BWEN_OK;
  return fit_lo;
}

/* Sum certified block conjugate upper bounds over group shard [g_start, g_end) */
BWEN_FN f64 bwen_dual_shard_conj_hi(const BwenProb *prob, u64 g_start, u64 g_end,
                                    const f64 *beta, const f64 *theta,
                                    BwenCertOut *out) {
  u64 ng = bwen_eff_n_groups(prob);
  if (g_start >= g_end || g_end > ng) {
    out->err_code = BWEN_ERR_BAD_BUF;
    return iv_pinf();
  }
  if (!iv_norm2_sq_f64(theta, prob->n, &out->tmp_lo, &out->tmp_hi)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    return iv_pinf();
  }
  f64 tau_hi = f64_sqrt_hi(out->tmp_hi);
  f64 shard_hi = 0.0;
  u64 g = g_start;
  while (g < g_end) {
    f64 og_hi = bwen_group_conj_hi(prob, g, beta, theta, out, tau_hi);
    if (!iv_is_finite(og_hi)) {
      out->err_code = BWEN_ERR_DUAL_INFEAS;
      return iv_pinf();
    }
    shard_hi = f64_add_hi(shard_hi, og_hi);
    if (!iv_is_finite(shard_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      return iv_pinf();
    }
    g = g + 1ULL;
  }
  out->err_code = BWEN_OK;
  return shard_hi;
}

/* Sum certified per-coordinate conjugate upper bounds for pure BWEN (n_groups == 0) */
BWEN_FN f64 bwen_dual_shard_cols_hi(const BwenProb *prob, u64 j_start, u64 j_end,
                                    const f64 *theta, BwenCertOut *out) {
  if (prob->n_groups != 0ULL || j_start >= j_end || j_end > prob->p) {
    out->err_code = BWEN_ERR_BAD_BUF;
    return iv_pinf();
  }
  u64 n = prob->n;
  f64 shard_hi = 0.0;
  u64 j = j_start;
  while (j < j_end) {
    const f64 *xj = prob->X + j * n;
    if (!iv_dot_f64(xj, theta, n, &out->tmp_lo, &out->tmp_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      return iv_pinf();
    }
    f64 cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
    if (!iv_is_finite(cj)) {
      out->err_code = BWEN_ERR_DUAL_INFEAS;
      return iv_pinf();
    }
    shard_hi = f64_add_hi(shard_hi, cj);
    if (!iv_is_finite(shard_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      return iv_pinf();
    }
    j = j + 1ULL;
  }
  out->err_code = BWEN_OK;
  return shard_hi;
}

/* Minimum scratch bytes needed by bwen_check_dual_shard_bytes */
BWEN_FN u64 bwen_shard_work_bytes(void) {
  return BWEN_SHARD_OUT_HDR_BYTES +
         bwen_align8((u64)sizeof(BwenProb)) +
         bwen_align8((u64)sizeof(BwenCertOut));
}

/*
 * Canonical 6-arg C0 byte-buffer entrypoint for a single dual shard:
 *   req_buf layout:
 *     [0..8)   : s_start (g_start if flags == 0, j_start if flags == 1)
 *     [8..16)  : s_end   (g_end   if flags == 0, j_end   if flags == 1)
 *     [16..24) : flags   (0 = group shard, 1 = pure-BWEN column shard)
 *     [24..24+8*p)       : beta[p]
 *     [24+8*p..24+8*(p+n)) : theta[n]
 *   work[0..32) output header:
 *     [0] status (1 = ok), [8] shard_hi (f64), [16] err_code, [24] n_items
 *   Returns 1ULL iff shard conjugate upper bound is finite, else 0ULL.
 */
BWEN_FN u64 bwen_check_dual_shard_bytes(const u8 *prob_buf, u64 plen,
                                        const u8 *req_buf, u64 rlen,
                                        u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_SHARD_OUT_HDR_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 0ULL);
  bwen_wr_f64(work, 8ULL, iv_pinf());
  bwen_wr_u64(work, 16ULL, BWEN_ERR_BAD_BUF);
  bwen_wr_u64(work, 24ULL, 0ULL);

  if (prob_buf == NULL || req_buf == NULL || rlen < BWEN_SHARD_REQ_HDR_BYTES ||
      (((u64)req_buf | rlen) & 7ULL) != 0ULL || wlen < bwen_shard_work_bytes()) {
    return 0ULL;
  }

  u64 off = BWEN_SHARD_OUT_HDR_BYTES;
  BwenProb *prob = (BwenProb *)(work + off);
  off = off + bwen_align8((u64)sizeof(BwenProb));
  BwenCertOut *out = (BwenCertOut *)(work + off);
  out->err_code = BWEN_OK;

  if (!bwen_parse_prob_bytes(prob_buf, plen, prob) || !bwen_validate_prob(prob)) {
    bwen_wr_u64(work, 16ULL, BWEN_ERR_BAD_PROB);
    return 0ULL;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  if (rlen != BWEN_SHARD_REQ_HDR_BYTES + (p + n) * 8ULL) {
    return 0ULL;
  }

  u64 s_start = bwen_rd_u64(req_buf, 0ULL);
  u64 s_end = bwen_rd_u64(req_buf, 8ULL);
  u64 flags = bwen_rd_u64(req_buf, 16ULL);
  if (s_start >= s_end) {
    return 0ULL;
  }
  const f64 *beta = (const f64 *)(req_buf + BWEN_SHARD_REQ_HDR_BYTES);
  const f64 *theta = (const f64 *)(req_buf + BWEN_SHARD_REQ_HDR_BYTES + p * 8ULL);
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) {
      bwen_wr_u64(work, 16ULL, BWEN_ERR_DUAL_NONFIN);
      return 0ULL;
    }
    i = i + 1ULL;
  }

  f64 shard_hi = iv_pinf();
  if (flags == BWEN_SHARD_FLAG_GROUPS) {
    u64 j = 0ULL;
    while (j < p) {
      f64 bj = beta[j];
      if (!iv_is_finite(bj) || bj < prob->lo[j] || bj > prob->hi[j]) {
        bwen_wr_u64(work, 16ULL, BWEN_ERR_PRIMAL_NONFIN);
        return 0ULL;
      }
      j = j + 1ULL;
    }
    shard_hi = bwen_dual_shard_conj_hi(prob, s_start, s_end, beta, theta, out);
  } else if (flags == BWEN_SHARD_FLAG_BWEN_COLS) {
    shard_hi = bwen_dual_shard_cols_hi(prob, s_start, s_end, theta, out);
  } else {
    out->err_code = BWEN_ERR_BAD_BUF;
  }

  if (!iv_is_finite(shard_hi)) {
    bwen_wr_u64(work, 16ULL, out->err_code);
    return 0ULL;
  }
  bwen_wr_u64(work, 0ULL, 1ULL);
  bwen_wr_f64(work, 8ULL, shard_hi);
  bwen_wr_u64(work, 16ULL, BWEN_OK);
  bwen_wr_u64(work, 24ULL, s_end - s_start);
  return 1ULL;
}

/*
 * Combine certified P_hi, dual_fit_lo, and T per-shard conjugate upper bounds
 * shard_hi[0..n_shards) into the final certified BwenCertOut (matching
 * unified_weak_duality_of_shards in WireShard.lean).
 */
BWEN_FN bool bwen_combine_shards(f64 P_hi, f64 dual_fit_lo,
                                 const f64 *shard_hi, u64 n_shards,
                                 f64 tol, BwenCertOut *out) {
  if (out == NULL) { return false; }
  out->D_lo = iv_ninf();
  out->P_hi = P_hi;
  out->gap_hi = iv_pinf();
  out->rad_hi = iv_pinf();
  out->certified = 0ULL;
  out->err_code = BWEN_OK;

  if (shard_hi == NULL || n_shards == 0ULL) {
    out->err_code = BWEN_ERR_BAD_BUF;
    return false;
  }
  if (!iv_is_finite(tol) || !(tol >= 0.0)) {
    out->err_code = BWEN_ERR_BAD_PROB;
    return false;
  }
  if (!iv_is_finite(P_hi)) {
    out->err_code = BWEN_ERR_PRIMAL_NONFIN;
    return false;
  }
  if (!iv_is_finite(dual_fit_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    return false;
  }

  f64 omega_star_hi = 0.0;
  u64 t = 0ULL;
  while (t < n_shards) {
    f64 ct = shard_hi[t];
    if (!iv_is_finite(ct)) {
      out->err_code = BWEN_ERR_DUAL_INFEAS;
      return false;
    }
    omega_star_hi = f64_add_hi(omega_star_hi, ct);
    if (!iv_is_finite(omega_star_hi)) {
      out->err_code = BWEN_ERR_DUAL_NONFIN;
      return false;
    }
    t = t + 1ULL;
  }

  f64 D_lo = f64_sub_lo(dual_fit_lo, omega_star_hi);
  if (!iv_is_finite(D_lo)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    return false;
  }
  out->D_lo = D_lo;

  f64 gap_hi = f64_sub_hi(P_hi, D_lo);
  if (!iv_is_finite(gap_hi) || !(gap_hi >= 0.0)) {
    out->err_code = BWEN_ERR_DUAL_NONFIN;
    out->gap_hi = iv_pinf();
    return false;
  }
  out->gap_hi = gap_hi;
  out->rad_hi = f64_sqrt_hi(f64_mul_hi(2.0, gap_hi));
  if (gap_hi <= tol) {
    out->certified = 1ULL;
    out->err_code = BWEN_OK;
    return true;
  }
  out->err_code = BWEN_ERR_GAP_ABOVE_TOL;
  return false;
}

#endif /* LEANQBE_NUMOPT_BWEN_SHARD_H */
