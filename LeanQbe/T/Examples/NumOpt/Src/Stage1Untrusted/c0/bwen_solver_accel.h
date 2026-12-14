#ifndef LEANQBE_NUMOPT_BWEN_SOLVER_ACCEL_H
#define LEANQBE_NUMOPT_BWEN_SOLVER_ACCEL_H

/* Fast-tier acceleration helpers (Cholesky, Celer dual extrap, WS-AA, persistent Gram). */

/* Structural + O(n + p + ng) validation (skips scalar O(np) X scan) */
BWEN_FN bool bwen_validate_prob_struct(const BwenProb *prob) {
  if (prob == NULL) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > BWEN_MAX_DIM) { return false; }
  if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) { return false; }
  if (prob->X == NULL || prob->y == NULL || prob->lam_pos == NULL ||
      prob->lam_neg == NULL || prob->rho == NULL ||
      prob->lo == NULL || prob->hi == NULL) { return false; }
  u64 i = 0ULL;
  while (i < n) { if (!iv_is_finite(prob->y[i])) { return false; } i = i + 1ULL; }
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = prob->lam_pos[j];
    f64 ln = prob->lam_neg[j];
    f64 rj = prob->rho[j];
    f64 lj = prob->lo[j];
    f64 hj = prob->hi[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0) || !iv_is_finite(ln) || !(ln >= 0.0) ||
        !iv_is_finite(rj) || !(rj >= 0.0)) { return false; }
    if (iv_is_nan(lj) || iv_is_nan(hj) || !(lj <= hj) ||
        lj == iv_pinf() || hj == iv_ninf()) { return false; }
    j = j + 1ULL;
  }
  if (prob->n_groups > 0ULL) {
    if (prob->n_groups > p || prob->group_ptr == NULL ||
        prob->group_kind == NULL || prob->group_w == NULL) { return false; }
    if ((u64)prob->group_ptr[0ULL] != 0ULL) { return false; }
    u64 g = 0ULL;
    while (g < prob->n_groups) {
      u64 g0 = (u64)prob->group_ptr[g];
      u64 g1 = (u64)prob->group_ptr[g + 1ULL];
      if (!(g0 < g1) || g1 > p) { return false; }
      if (prob->group_kind[g] > BWEN_KIND_GROUP_SGL) { return false; }
      f64 gw = prob->group_w[g];
      if (!iv_is_finite(gw) || !(gw >= 0.0)) { return false; }
      g = g + 1ULL;
    }
    if ((u64)prob->group_ptr[prob->n_groups] != p) { return false; }
  }
  return true;
}

/* 4-wide AVX2 v4f64 finite validation of X (zero cross-domain vmovq / branch) */
BWEN_FN bool bwen_validate_prob_avx2(const BwenProb *prob) {
  if (!bwen_validate_prob_struct(prob)) { return false; }
  u64 np = prob->n * prob->p;
  const f64 *x = prob->X;
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  v4f64 vz = c0_v4f64_zero();
  v4f64 a0 = c0_v4f64_zero();
  v4f64 a1 = c0_v4f64_zero();
  u64 np8 = np & ~7ULL;
  while (i < np8) {
    a0 = c0_v4f64_fma(vz, c0_v4f64_loadu(x + i), a0);
    a1 = c0_v4f64_fma(vz, c0_v4f64_loadu(x + i + 4ULL), a1);
    i = i + 8ULL;
  }
  u64 np4 = np & ~3ULL;
  while (i < np4) { a0 = c0_v4f64_fma(vz, c0_v4f64_loadu(x + i), a0); i = i + 4ULL; }
  if (!iv_is_finite(c0_v4f64_hsum(c0_v4f64_add(a0, a1)))) { return false; }
#endif
  while (i < np) { if (!iv_is_finite(x[i])) { return false; } i = i + 1ULL; }
  return true;
}

/* Fused 4-column norm2 + dot(X_j, r) in ONE pass over X_base[0..4*n-1] and r[0..n-1] */
static inline void bwen_fast_norm2_dot4(const f64 *X_base, const f64 *r, u64 n,
                                        f64 *n2_out, f64 *dot_out) {
  const f64 *x0 = X_base;
  const f64 *x1 = X_base + n;
  const f64 *x2 = X_base + 2ULL * n;
  const f64 *x3 = X_base + 3ULL * n;
  u64 i = 0ULL;
  f64 q0 = 0.0;
  f64 q1 = 0.0;
  f64 q2 = 0.0;
  f64 q3 = 0.0;
  f64 s0 = 0.0;
  f64 s1 = 0.0;
  f64 s2 = 0.0;
  f64 s3 = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 16ULL) {
    v4f64 vq0 = c0_v4f64_zero();
    v4f64 vq1 = c0_v4f64_zero();
    v4f64 vq2 = c0_v4f64_zero();
    v4f64 vq3 = c0_v4f64_zero();
    v4f64 vs0 = c0_v4f64_zero();
    v4f64 vs1 = c0_v4f64_zero();
    v4f64 vs2 = c0_v4f64_zero();
    v4f64 vs3 = c0_v4f64_zero();
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 vr = c0_v4f64_loadu(r + i);
      v4f64 vx0 = c0_v4f64_loadu(x0 + i);
      v4f64 vx1 = c0_v4f64_loadu(x1 + i);
      v4f64 vx2 = c0_v4f64_loadu(x2 + i);
      v4f64 vx3 = c0_v4f64_loadu(x3 + i);
      vq0 = c0_v4f64_fma(vx0, vx0, vq0);
      vs0 = c0_v4f64_fma(vx0, vr, vs0);
      vq1 = c0_v4f64_fma(vx1, vx1, vq1);
      vs1 = c0_v4f64_fma(vx1, vr, vs1);
      vq2 = c0_v4f64_fma(vx2, vx2, vq2);
      vs2 = c0_v4f64_fma(vx2, vr, vs2);
      vq3 = c0_v4f64_fma(vx3, vx3, vq3);
      vs3 = c0_v4f64_fma(vx3, vr, vs3);
      i = i + 4ULL;
    }
    q0 = c0_v4f64_hsum(vq0);
    q1 = c0_v4f64_hsum(vq1);
    q2 = c0_v4f64_hsum(vq2);
    q3 = c0_v4f64_hsum(vq3);
    s0 = c0_v4f64_hsum(vs0);
    s1 = c0_v4f64_hsum(vs1);
    s2 = c0_v4f64_hsum(vs2);
    s3 = c0_v4f64_hsum(vs3);
  }
#endif
  while (i < n) {
    f64 ri = r[i];
    f64 v0 = x0[i];
    f64 v1 = x1[i];
    f64 v2 = x2[i];
    f64 v3 = x3[i];
    q0 = q0 + v0 * v0;
    s0 = s0 + v0 * ri;
    q1 = q1 + v1 * v1;
    s1 = s1 + v1 * ri;
    q2 = q2 + v2 * v2;
    s2 = s2 + v2 * ri;
    q3 = q3 + v3 * v3;
    s3 = s3 + v3 * ri;
    i = i + 1ULL;
  }
  n2_out[0ULL] = q0;
  n2_out[1ULL] = q1;
  n2_out[2ULL] = q2;
  n2_out[3ULL] = q3;
  dot_out[0ULL] = s0;
  dot_out[1ULL] = s1;
  dot_out[2ULL] = s2;
  dot_out[3ULL] = s3;
}

/* Precompute column norms (optionally fused with v_out = X^T r) and group Frobenius norms */
BWEN_FN bool bwen_precompute_norms_fused(const BwenProb *prob,
                                         BwenSolveState *st,
                                         f64 *xy_out) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 nu_hi = f64_mul_hi((f64)(n + 1ULL), iv_u());
  f64 two_nu_hi = f64_mul_hi(2.0, nu_hi);
  f64 den_lo = f64_sub_lo(1.0, two_nu_hi);
  if (!iv_is_finite(den_lo) || !(den_lo > 0.0)) { return false; }
  f64 eta_n = f64_mul_hi((f64)n, iv_eta());

  u64 j = 0ULL;
  if (xy_out != NULL) {
    while (j + 4ULL <= p) {
      bwen_fast_norm2_dot4(prob->X + j * n, st->r, n, st->col_norm2 + j, xy_out + j);
      u64 q = 0ULL;
      while (q < 4ULL) {
        f64 c2 = st->col_norm2[j + q];
        if (!iv_is_finite(c2) || c2 < 0.0) { return false; }
        f64 c2_hi = f64_add_hi(f64_div_hi(c2, den_lo), eta_n);
        st->col_norm_hi[j + q] = f64_sqrt_hi(c2_hi);
        if (!iv_is_finite(st->col_norm_hi[j + q])) { return false; }
        q = q + 1ULL;
      }
      j = j + 4ULL;
    }
  }
  while (j < p) {
    const f64 *xj = prob->X + j * n;
    if (xy_out != NULL) {
      bwen_fast_dot2(xj, xj, st->r, n, st->col_norm2 + j, xy_out + j);
    } else {
      st->col_norm2[j] = bwen_fast_dot(xj, xj, n);
    }
    f64 c2 = st->col_norm2[j];
    if (!iv_is_finite(c2) || c2 < 0.0) { return false; }
    f64 c2_hi = f64_add_hi(f64_div_hi(c2, den_lo), eta_n);
    st->col_norm_hi[j] = f64_sqrt_hi(c2_hi);
    if (!iv_is_finite(st->col_norm_hi[j])) { return false; }
    j = j + 1ULL;
  }

  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 frob = 0.0;
    j = g0;
    while (j < g1) { frob = frob + st->col_norm2[j]; j = j + 1ULL; }
    st->grp_frob[g] = frob;
    if ((kd == BWEN_KIND_GROUP_SGL || kd == BWEN_KIND_ELITIST) &&
        (g1 - g0) >= 2ULL && frob > 0.0) {
      st->grp_lip[g] = -1.0;
    } else {
      st->grp_lip[g] = frob;
    }
    g = g + 1ULL;
  }
  return true;
}

BWEN_FN bool bwen_precompute_norms(const BwenProb *prob,
                                   BwenSolveState *st) {
  return bwen_precompute_norms_fused(prob, st, NULL);
}

/* In-place small SPD Cholesky solve A * x = b (m <= BWEN_AA_MAX_M) */
BWEN_FN bool bwen_chol_solve(f64 *A, f64 *b, f64 *x, u64 m) {
  u64 i = 0ULL;
  while (i < m) {
    u64 j = 0ULL;
    while (j <= i) {
      f64 sum = A[i * m + j];
      u64 k = 0ULL;
      while (k < j) { sum = sum - A[i * m + k] * A[j * m + k]; k = k + 1ULL; }
      if (i == j) {
        if (!iv_is_finite(sum) || !(sum > 1e-30)) { return false; }
        A[i * m + i] = c0_f64_sqrt(sum);
      } else {
        A[i * m + j] = sum / A[j * m + j];
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < m) {
    f64 sum = b[i];
    u64 k = 0ULL;
    while (k < i) { sum = sum - A[i * m + k] * x[k]; k = k + 1ULL; }
    x[i] = sum / A[i * m + i];
    if (!iv_is_finite(x[i])) { return false; }
    i = i + 1ULL;
  }
  i = m;
  while (i > 0ULL) {
    i = i - 1ULL;
    f64 sum = x[i];
    u64 k = i + 1ULL;
    while (k < m) { sum = sum - A[k * m + i] * x[k]; k = k + 1ULL; }
    x[i] = sum / A[i * m + i];
    if (!iv_is_finite(x[i])) { return false; }
  }
  return true;
}

/* Overflow/NaN-safe RN duality gap: non-finite P or D never collapses to 0.0 */
static inline f64 bwen_safe_gap(f64 P, f64 D) {
  if (!iv_is_finite(P) || !iv_is_finite(D)) { return iv_pinf(); }
  return (P > D) ? (P - D) : 0.0;
}

/* Fast RN-even conjugate helpers for single-pass outer gap evaluation */
BWEN_FN f64 bwen_half_conj_rn(f64 c, f64 rj, f64 a, f64 b) {
  if (b == 0.0) { return 0.0; }
  if (rj == 0.0) {
    if (!iv_is_finite(b)) {
      if (c > 0.0) { return iv_pinf(); }
      return (a == 0.0) ? 0.0 : c * a;
    }
    if (c >= 0.0) { return c * b; }
    return (a == 0.0) ? 0.0 : c * a;
  }
  if (c <= rj * a) { return (a == 0.0) ? 0.0 : (c * a - 0.5 * rj * a * a); }
  if (iv_is_finite(b) && c >= rj * b) { return c * b - 0.5 * rj * b * b; }
  return (c * c) / (2.0 * rj);
}

BWEN_FN f64 bwen_coord_conj_rn(const BwenProb *prob, u64 j, f64 v) {
  f64 lp = prob->lam_pos[j];
  f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j];
  f64 lj = prob->lo[j];
  f64 hj = prob->hi[j];
  bool hp = (hj >= 0.0);
  bool hn = (lj <= 0.0);
  f64 pp = iv_ninf();
  f64 pn = iv_ninf();
  if (hp) {
    f64 ap = (lj > 0.0) ? lj : 0.0;
    pp = bwen_half_conj_rn(v - lp, rj, ap, hj);
  }
  if (hn) {
    f64 an = (hj < 0.0) ? -hj : 0.0;
    pn = bwen_half_conj_rn(-v - ln, rj, an, -lj);
  }
  if (hp && hn) { return iv_max(pp, pn); }
  return hp ? pp : pn;
}

/* Classify prob: b0=zero_conj, b1=zero_lam_unb, b2=hybrid_grp */
BWEN_FN u32 bwen_classify_prob(const BwenProb *prob) {
  bool pzc = true;
  bool zero_lam_unb = false;
  bool hybrid_grp = false;
  u64 p = prob->p;
  u64 j = 0ULL;
  while (j < p) {
    if (prob->rho[j] > 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0 ||
        (iv_is_finite(prob->lo[j]) && prob->lo[j] < 0.0) ||
        (iv_is_finite(prob->hi[j]) && prob->hi[j] > 0.0)) {
      pzc = false;
    }
    j = j + 1ULL;
  }
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0) {
          if ((!iv_is_finite(prob->hi[j]) && prob->lam_pos[j] == 0.0) ||
              (!iv_is_finite(prob->lo[j]) && prob->lam_neg[j] == 0.0)) {
            zero_lam_unb = true;
          }
        }
        j = j + 1ULL;
      }
    } else {
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) { pzc = false; }
      if (!bwen_group_is_pure(prob, g0, g1)) { hybrid_grp = true; }
    }
    g = g + 1ULL;
  }
  u32 mask = 0u;
  if (pzc) { mask = mask | 1u; }
  if (zero_lam_unb) { mask = mask | 2u; }
  if (hybrid_grp) { mask = mask | 4u; }
  return mask;
}

/* Evaluate RN-even dual objective D(alpha * th) from precomputed v, y^T th, ||th||^2 */
BWEN_FN f64 bwen_dual_from_alpha_stats(const BwenProb *prob, const f64 *v,
                                       f64 yt, f64 tt, f64 alpha, u32 pzc) {
  if (!iv_is_finite(yt) || !iv_is_finite(tt) ||
      !iv_is_finite(alpha) || !(alpha >= 0.0)) {
    return iv_ninf();
  }
  f64 df = alpha * yt - 0.5 * alpha * alpha * tt;
  if (!iv_is_finite(df)) { return iv_ninf(); }
  if (pzc != 0u) { return df; }
  u64 ng = bwen_eff_n_groups(prob);
  f64 om = 0.0;
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        f64 cj = bwen_coord_conj_rn(prob, j, alpha * v[j]);
        if (!iv_is_finite(cj)) { return iv_ninf(); }
        om = om + cj;
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_ELITIST) {
      f64 mv = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 av = alpha * v[j];
        f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                    -av - prob->lam_neg[j]));
        if (sj > mv) { mv = sj; }
        j = j + 1ULL;
      }
      om = om + (mv * mv) / (2.0 * gw);
    }
    g = g + 1ULL;
  }
  f64 D = df - om;
  return iv_is_finite(D) ? D : iv_ninf();
}

BWEN_FN f64 bwen_eval_dual_at_alpha(const BwenProb *prob, const f64 *th,
                                    const f64 *v, f64 alpha, u32 pzc) {
  u64 n = prob->n;
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);
  return bwen_dual_from_alpha_stats(prob, v, yt, tt, alpha, pzc);
}

/* Exact dual alpha bisection for pure SGL/Group-Lasso block g over v[g0..g1) */
BWEN_FN f64 bwen_sgl_group_alpha(const BwenProb *prob, u64 g,
                                 const f64 *v, f64 cur_a) {
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 gw = bwen_grp_weight(prob, g);
  f64 sq = 0.0;
  bool any_lam = false;
  u64 j = g0;
  while (j < g1) {
    if (prob->lam_pos[j] > 0.0 || prob->lam_neg[j] > 0.0) { any_lam = true; }
    f64 av = cur_a * v[j];
    f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j], -av - prob->lam_neg[j]));
    sq = sq + sj * sj;
    j = j + 1ULL;
  }
  f64 sn = c0_f64_sqrt(sq);
  if (!(sn > gw) || !(sn > 0.0)) { return cur_a; }
  if (!any_lam) {
    f64 ag = cur_a * (gw / sn);
    return (ag < cur_a) ? ag : cur_a;
  }
  f64 alo = cur_a * (gw / sn);
  f64 ahi = cur_a;
  u32 bi = 0u;
  while (bi < 46u) {
    f64 mid = 0.5 * (alo + ahi);
    f64 msq = 0.0;
    j = g0;
    while (j < g1) {
      f64 av = mid * v[j];
      f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j], -av - prob->lam_neg[j]));
      msq = msq + sj * sj;
      j = j + 1ULL;
    }
    if (c0_f64_sqrt(msq) <= gw) { alo = mid; } else { ahi = mid; }
    bi = bi + 1u;
  }
  return alo;
}

/* Single-pass RN-even dual scaling & evaluation from precomputed v, y^T th, ||th||^2 */
BWEN_FN f64 bwen_dual_from_v_stats(const BwenProb *prob, const f64 *v,
                                   f64 yt, f64 tt, u32 pzc,
                                   BwenSolveState *st) {
  if (!iv_is_finite(yt) || !iv_is_finite(tt)) {
    st->alpha_tmp = 0.0;
    return iv_ninf();
  }
  u64 ng = bwen_eff_n_groups(prob);
  f64 alpha = 1.0;
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0) {
          f64 vj = v[j];
          if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
            f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : (prob->lam_pos[j] / vj);
            if (aj < alpha) { alpha = aj; }
          }
          if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
            f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : (prob->lam_neg[j] / (-vj));
            if (aj < alpha) { alpha = aj; }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && bwen_group_is_pure(prob, g0, g1)) {
      alpha = bwen_sgl_group_alpha(prob, g, v, alpha);
    }
    g = g + 1ULL;
  }

  if (!(alpha > 0.0)) { alpha = 0.0; }
  if (pzc != 0u && tt > 0.0) {
    f64 a_opt = yt / tt;
    if (a_opt < 0.0) {
      alpha = 0.0;
    } else if (a_opt < alpha) {
      alpha = a_opt;
    }
  }
  st->alpha_tmp = alpha;
  return bwen_dual_from_alpha_stats(prob, v, yt, tt, alpha, pzc);
}

/* Single-pass RN-even dual scaling & evaluation from precomputed v = X^T th */
BWEN_FN f64 bwen_dual_from_v(const BwenProb *prob, const f64 *th,
                             const f64 *v, u32 pzc, BwenSolveState *st) {
  u64 n = prob->n;
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);
  return bwen_dual_from_v_stats(prob, v, yt, tt, pzc, st);
}

/* Celer dual extrapolation history push */
BWEN_FN void bwen_dual_hist_push(BwenSolveState *st, u64 n, u64 p) {
  u32 dk = st->dual_k_cap;
  if (dk == 0u || st->extra_pool == NULL) { return; }
  f64 *r_hist = (f64 *)(st->extra_pool + bwen_pool_dual_off(p) + n * 8ULL);
  u32 cap = dk + 1u;
  if (st->r_hist_len >= cap) {
    u32 s = 0u;
    while (s + 1u < cap) {
      f64 *dst = r_hist + (u64)s * n;
      const f64 *src = r_hist + (u64)(s + 1u) * n;
      u64 i = 0ULL;
      while (i < n) { dst[i] = src[i]; i = i + 1ULL; }
      s = s + 1u;
    }
    st->r_hist_len = cap - 1u;
  }
  f64 *dst = r_hist + (u64)st->r_hist_len * n;
  u64 i = 0ULL;
  while (i < n) { dst[i] = st->r[i]; i = i + 1ULL; }
  st->r_hist_len = st->r_hist_len + 1u;
}

/* Celer dual extrapolation: solve (U^T U + reg*I) z = 1 -> theta_ext = sum c_k r_k */
BWEN_FN bool bwen_build_dual_extrap(BwenSolveState *st, u64 n, u64 p) {
  if (st->dual_k_cap == 0u || st->r_hist_len < 3u || st->aa_mat == NULL) { return false; }
  u64 k = (u64)(st->r_hist_len - 1u);
  if (k > (u64)st->dual_k_cap) { k = (u64)st->dual_k_cap; }
  u64 doff = bwen_pool_dual_off(p);
  f64 *theta_ext = (f64 *)(st->extra_pool + doff);
  const f64 *r_hist = theta_ext + n;
  f64 *M = st->aa_mat;
  f64 *rhs = st->aa_mat + 25ULL;
  f64 *z = st->aa_mat + 30ULL;

  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < k) {
    rhs[a] = 1.0;
    const f64 *ra0 = r_hist + a * n;
    const f64 *ra1 = r_hist + (a + 1ULL) * n;
    u64 b = 0ULL;
    while (b <= a) {
      const f64 *rb0 = r_hist + b * n;
      const f64 *rb1 = r_hist + (b + 1ULL) * n;
      f64 s = 0.0;
      u64 i = 0ULL;
      while (i < n) { s = s + (ra1[i] - ra0[i]) * (rb1[i] - rb0[i]); i = i + 1ULL; }
      M[a * k + b] = s;
      M[b * k + a] = s;
      b = b + 1ULL;
    }
    tr = tr + M[a * k + a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(tr) || !(tr > 0.0)) { return false; }
  f64 reg = 1e-11 * (tr / (f64)k) + 1e-18;
  a = 0ULL;
  while (a < k) { M[a * k + a] = M[a * k + a] + reg; a = a + 1ULL; }
  if (!bwen_chol_solve(M, rhs, z, k)) { return false; }
  f64 zsum = 0.0;
  a = 0ULL;
  while (a < k) { zsum = zsum + z[a]; a = a + 1ULL; }
  if (!iv_is_finite(zsum) || iv_abs(zsum) < 1e-14) { return false; }
  u64 i = 0ULL;
  while (i < n) { theta_ext[i] = 0.0; i = i + 1ULL; }
  a = 0ULL;
  while (a < k) {
    f64 ca = z[a] / zsum;
    bwen_fast_axpy(theta_ext, r_hist + (a + 1ULL) * n, ca, n);
    a = a + 1ULL;
  }
  return true;
}

/* Compact Working-Set-ONLY Primal Anderson push (dim d <= aa_max_dim) */
BWEN_FN void bwen_ws_aa_push(const BwenProb *prob, BwenSolveState *st, u64 d) {
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_x = (f64 *)(st->extra_pool + base);
  f64 *aa_g = aa_x + mp1 * d;
  f64 *aa_prev = aa_g + mp1 * d;

  u32 cap = st->aa_cap + 1u;
  if (st->aa_len >= cap) {
    u32 s = 0u;
    while (s + 1u < cap) {
      f64 *dx = aa_x + (u64)s * d;
      const f64 *sx = aa_x + (u64)(s + 1u) * d;
      f64 *dg = aa_g + (u64)s * d;
      const f64 *sg = aa_g + (u64)(s + 1u) * d;
      u64 k = 0ULL;
      while (k < d) {
        dx[k] = sx[k];
        dg[k] = sg[k];
        k = k + 1ULL;
      }
      s = s + 1u;
    }
    st->aa_len = cap - 1u;
  }
  u64 slot = (u64)st->aa_len;
  f64 *dx = aa_x + slot * d;
  f64 *dg = aa_g + slot * d;
  u64 k = 0ULL;
  if (prob->n_groups == 0ULL && st->ws_list != NULL) {
    while (k < d) {
      u64 j = st->ws_list[k];
      dx[k] = aa_prev[k];
      dg[k] = st->beta[j] - aa_prev[k];
      k = k + 1ULL;
    }
  } else {
    u64 j = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        dx[k] = aa_prev[k];
        dg[k] = st->beta[j] - aa_prev[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  st->aa_len = st->aa_len + 1u;
}

/* Per-coordinate BWEN penalty: lam_pos*b+ + lam_neg*b- + 0.5*rho*b^2 */
static inline f64 bwen_coord_pen(const BwenProb *prob, u64 j, f64 b) {
  f64 pen = 0.0;
  if (b > 0.0) {
    pen = prob->lam_pos[j] * b;
  } else if (b < 0.0) {
    pen = prob->lam_neg[j] * (-b);
  }
  if (prob->rho[j] > 0.0 && b != 0.0) { pen = pen + 0.5 * prob->rho[j] * b * b; }
  return pen;
}

/* Solve compact Anderson system and write unprojected candidate to cand[0..d-1] */
BWEN_FN bool bwen_ws_aa_solve_cand(const BwenProb *prob, BwenSolveState *st,
                                   u64 d) {
  if (st->aa_len < 2u || d == 0ULL || st->aa_mat == NULL) { return false; }
  u64 m = (u64)(st->aa_len - 1u);
  if (m > (u64)st->aa_cap) { m = (u64)st->aa_cap; }
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_x = (f64 *)(st->extra_pool + base);
  f64 *aa_g = aa_x + mp1 * d;
  f64 *aa_prev = aa_g + mp1 * d;
  f64 *cand = aa_prev + d;

  const f64 *g_last = aa_g + m * d;
  f64 *H = st->aa_mat;
  f64 *rhs = st->aa_mat + 25ULL;
  f64 *gam = st->aa_mat + 30ULL;

  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    const f64 *ga0 = aa_g + a * d;
    const f64 *ga1 = aa_g + (a + 1ULL) * d;
    f64 ra = 0.0;
    u64 k = 0ULL;
    while (k < d) { ra = ra + (ga1[k] - ga0[k]) * g_last[k]; k = k + 1ULL; }
    rhs[a] = ra;
    u64 b = 0ULL;
    while (b <= a) {
      const f64 *gb0 = aa_g + b * d;
      const f64 *gb1 = aa_g + (b + 1ULL) * d;
      f64 hab = 0.0;
      k = 0ULL;
      while (k < d) { hab = hab + (ga1[k] - ga0[k]) * (gb1[k] - gb0[k]); k = k + 1ULL; }
      H[a * m + b] = hab;
      H[b * m + a] = hab;
      b = b + 1ULL;
    }
    tr = tr + H[a * m + a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(tr) || !(tr > 0.0)) {
    st->aa_len = 0u;
    return false;
  }
  f64 reg = 1e-10 * (tr / (f64)m) + 1e-18;
  a = 0ULL;
  while (a < m) { H[a * m + a] = H[a * m + a] + reg; a = a + 1ULL; }
  if (!bwen_chol_solve(H, rhs, gam, m)) {
    st->aa_len = 0u;
    return false;
  }

  bool ws_idx = (prob->n_groups == 0ULL && st->ws_list != NULL);
  u64 k = 0ULL;
  if (ws_idx) {
    while (k < d) { cand[k] = st->beta[st->ws_list[k]]; k = k + 1ULL; }
  } else {
    u64 j = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        cand[k] = st->beta[j];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  a = 0ULL;
  while (a < m) {
    f64 gk = gam[a];
    const f64 *xa0 = aa_x + a * d;
    const f64 *xa1 = aa_x + (a + 1ULL) * d;
    const f64 *ga0 = aa_g + a * d;
    const f64 *ga1 = aa_g + (a + 1ULL) * d;
    k = 0ULL;
    while (k < d) {
      f64 df = (xa1[k] - xa0[k]) + (ga1[k] - ga0[k]);
      cand[k] = cand[k] - gk * df;
      k = k + 1ULL;
    }
    a = a + 1ULL;
  }
  return true;
}

/* O(|W| * |A|) Gram-space safeguarded Primal Anderson step (zero length-n ops!) */
BWEN_FN bool bwen_ws_aa_step_cov(const BwenProb *prob, BwenSolveState *st,
                                 u64 d, u64 cov_cap, u64 act_len) {
  if (!bwen_ws_aa_solve_cand(prob, st, d)) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * d;
  f64 *cand = aa_prev + d;

  f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
  f64 *grad_act = G_act + cov_cap * cov_cap;
  f64 *cand_grad = grad_act + cov_cap;
  u64 *act_list = (u64 *)(cand_grad + cov_cap);
  f64 *xy = (f64 *)(act_list + cov_cap);
  const u32 *act_slot = (const u32 *)(xy + p);

  u64 t = 0ULL;
  while (t < act_len) { cand_grad[t] = grad_act[t]; t = t + 1ULL; }
  f64 pen_diff = 0.0;
  u64 k = 0ULL;
  while (k < d) {
    u64 j = st->ws_list[k];
    f64 cj = cand[k];
    if (!iv_is_finite(cj)) {
      st->aa_len = 0u;
      return false;
    }
    u8 sc = st->screen[j];
    if (sc == BWEN_SCREEN_ZERO) {
      cj = 0.0;
    } else if (sc == BWEN_SCREEN_LO) {
      cj = prob->lo[j];
    } else if (sc == BWEN_SCREEN_HI) {
      cj = prob->hi[j];
    } else {
      cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
    }
    cand[k] = cj;
    f64 ob = st->beta[j];
    f64 diff = cj - ob;
    if (diff != 0.0) {
      u64 s = (u64)act_slot[j];
      bwen_fast_axpy(cand_grad, G_act + s * cov_cap, -diff, act_len);
      pen_diff = pen_diff + (bwen_coord_pen(prob, j, cj) -
                             bwen_coord_pen(prob, j, ob));
    }
    k = k + 1ULL;
  }
  f64 quad_diff = 0.0;
  k = 0ULL;
  while (k < d) {
    u64 j = st->ws_list[k];
    f64 diff = cand[k] - st->beta[j];
    if (diff != 0.0) {
      u64 s = (u64)act_slot[j];
      quad_diff = quad_diff + diff * (grad_act[s] + cand_grad[s]);
    }
    k = k + 1ULL;
  }
  f64 delta_p = -0.5 * quad_diff + pen_diff;
  if (iv_is_finite(delta_p) && delta_p < 0.0) {
    k = 0ULL;
    while (k < d) { st->beta[st->ws_list[k]] = cand[k]; k = k + 1ULL; }
    t = 0ULL;
    while (t < act_len) { grad_act[t] = cand_grad[t]; t = t + 1ULL; }
    return true;
  }
  st->aa_len = 0u;
  return false;
}

/* Compact Working-Set-ONLY Primal Anderson safeguarded step (residual space) */
BWEN_FN bool bwen_ws_aa_step(const BwenProb *prob, BwenSolveState *st, u64 d) {
  if (!bwen_ws_aa_solve_cand(prob, st, d)) { return false; }
  u64 n = prob->n;
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * d;
  f64 *cand = aa_prev + d;
  bool ws_idx = (prob->n_groups == 0ULL && st->ws_list != NULL);

  u64 i = 0ULL;
  while (i < n) { st->r_tmp[i] = st->r[i]; i = i + 1ULL; }
  f64 p_base = bwen_eval_primal_fast(prob, st->beta, st->r);

  u64 k = 0ULL;
  if (ws_idx) {
    while (k < d) {
      u64 j = st->ws_list[k];
      f64 cj = cand[k];
      if (!iv_is_finite(cj)) {
        st->aa_len = 0u;
        return false;
      }
      u8 sc = st->screen[j];
      if (sc == BWEN_SCREEN_ZERO) {
        cj = 0.0;
      } else if (sc == BWEN_SCREEN_LO) {
        cj = prob->lo[j];
      } else if (sc == BWEN_SCREEN_HI) {
        cj = prob->hi[j];
      } else {
        cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
      }
      cand[k] = cj;
      f64 diff = cj - st->beta[j];
      if (diff != 0.0) { bwen_fast_axpy(st->r_tmp, prob->X + j * n, -diff, n); }
      aa_prev[k] = st->beta[j];
      k = k + 1ULL;
    }
    k = 0ULL;
    while (k < d) { st->beta[st->ws_list[k]] = cand[k]; k = k + 1ULL; }
  } else {
    u64 j = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        f64 cj = cand[k];
        if (!iv_is_finite(cj)) {
          st->aa_len = 0u;
          return false;
        }
        u8 sc = st->screen[j];
        if (sc == BWEN_SCREEN_ZERO) {
          cj = 0.0;
        } else if (sc == BWEN_SCREEN_LO) {
          cj = prob->lo[j];
        } else if (sc == BWEN_SCREEN_HI) {
          cj = prob->hi[j];
        } else {
          cj = iv_clamp(cj, prob->lo[j], prob->hi[j]);
        }
        cand[k] = cj;
        f64 diff = cj - st->beta[j];
        if (diff != 0.0) { bwen_fast_axpy(st->r_tmp, prob->X + j * n, -diff, n); }
        aa_prev[k] = st->beta[j];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
    j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        st->beta[j] = cand[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  f64 p_cand = bwen_eval_primal_fast(prob, st->beta, st->r_tmp);
  if (iv_is_finite(p_cand) && iv_is_finite(p_base) && p_cand < p_base) {
    i = 0ULL;
    while (i < n) { st->r[i] = st->r_tmp[i]; i = i + 1ULL; }
    return true;
  }
  if (ws_idx) {
    k = 0ULL;
    while (k < d) { st->beta[st->ws_list[k]] = aa_prev[k]; k = k + 1ULL; }
  } else {
    u64 j = 0ULL;
    k = 0ULL;
    while (j < prob->p && k < d) {
      if (st->ws_coord[j] != 0u) {
        st->beta[j] = aa_prev[k];
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  st->aa_len = 0u;
  return false;
}

/* Incrementally append newly entering ws_list coords to persistent G_act and sync grad_act */
BWEN_FN u64 bwen_cov_sync_ws(const BwenProb *prob, BwenSolveState *st,
                             u64 cov_cap, u64 act_len, u32 grad_from_vr) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 wl = st->ws_len;
  f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
  f64 *grad_act = G_act + cov_cap * cov_cap;
  f64 *cand_grad = grad_act + cov_cap;
  u64 *act_list = (u64 *)(cand_grad + cov_cap);
  f64 *xy = (f64 *)(act_list + cov_cap);
  u32 *act_slot = (u32 *)(xy + p);

  u64 k = 0ULL;
  while (k < wl) {
    u64 j = st->ws_list[k];
    if (act_slot[j] == 0xFFFFFFFFu) {
      u64 s = act_len;
      act_slot[j] = (u32)s;
      act_list[s] = j;
      const f64 *xs = prob->X + j * n;
      G_act[s * cov_cap + s] = st->col_norm2[j];
      u64 t = 0ULL;
      while (t < s) {
        u64 jt = act_list[t];
        f64 g = bwen_fast_dot(xs, prob->X + jt * n, n);
        G_act[s * cov_cap + t] = g;
        G_act[t * cov_cap + s] = g;
        t = t + 1ULL;
      }
      act_len = act_len + 1ULL;
    }
    k = k + 1ULL;
  }

  u64 s = 0ULL;
  while (s < act_len) {
    u64 j = act_list[s];
    if (grad_from_vr != 0u && st->screen[j] == BWEN_SCREEN_ACTIVE) {
      grad_act[s] = st->v_r[j];
    } else if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      grad_act[s] = bwen_fast_dot(prob->X + j * n, st->r, n);
    } else {
      grad_act[s] = 0.0;
    }
    s = s + 1ULL;
  }
  return act_len;
}

/* Single inner CD sweep over ws_list using persistent G_act; returns max_obj_chg */
BWEN_FN f64 bwen_sweep_ws_cov(const BwenProb *prob, BwenSolveState *st,
                              u64 cov_cap, u64 act_len) {
  u64 wl = st->ws_len;
  f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, prob->n, prob->p));
  f64 *grad_act = G_act + cov_cap * cov_cap;
  f64 *cand_grad = grad_act + cov_cap;
  u64 *act_list = (u64 *)(cand_grad + cov_cap);
  f64 *xy = (f64 *)(act_list + cov_cap);
  const u32 *act_slot = (const u32 *)(xy + prob->p);

  f64 max_obj_chg = 0.0;
  u64 k = 0ULL;
  while (k < wl) {
    u64 j = st->ws_list[k];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      u64 s = (u64)act_slot[j];
      f64 ob = st->beta[j];
      f64 lj2 = st->col_norm2[j];
      f64 aj = lj2 + prob->rho[j];
      f64 cj = grad_act[s] + lj2 * ob;
      f64 nb = bwen_scalar_prox_step(cj, aj, prob->lam_pos[j],
                                     prob->lam_neg[j], prob->lo[j], prob->hi[j]);
      f64 d = nb - ob;
      if (d != 0.0) {
        st->beta[j] = nb;
        bwen_fast_axpy(grad_act, G_act + s * cov_cap, -d, act_len);
        f64 oc = aj * d * d;
        if (oc > max_obj_chg) { max_obj_chg = oc; }
      }
    }
    k = k + 1ULL;
  }
  return max_obj_chg;
}

/* Single inner CD/BCD sweep over compact ws_list using residual r */
BWEN_FN f64 bwen_sweep_ws_res(const BwenProb *prob, BwenSolveState *st) {
  u64 wl = st->ws_len;
  f64 md = 0.0;
  if (prob->n_groups == 0ULL) {
    u64 s = 0ULL;
    while (s < wl) {
      f64 d = bwen_update_coord_bwen(prob, st, st->ws_list[s]);
      if (d > md) { md = d; }
      s = s + 1ULL;
    }
    return md;
  }
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u32 kd = bwen_grp_kind(prob, g);
    f64 d = 0.0;
    if (kd == BWEN_KIND_BWEN || kd == BWEN_KIND_ELITIST) {
      d = bwen_update_group_elitist(prob, st, g, 0u);
    } else {
      d = bwen_update_group_sgl(prob, st, g, 0u);
    }
    if (d > md) { md = d; }
    s = s + 1ULL;
  }
  return md;
}

/* Evaluate working-set subproblem duality gap (O(n * |W|)) for Celer inner stopping */
BWEN_FN f64 bwen_ws_gap(const BwenProb *prob, BwenSolveState *st,
                        const f64 *th, u32 pzc) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
  if (!iv_is_finite(P)) { return iv_pinf(); }
  f64 a = 1.0;
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);
  if (!iv_is_finite(yt) || !iv_is_finite(tt)) { return iv_pinf(); }

  if (prob->n_groups == 0ULL) {
    u64 s = 0ULL;
    while (s < wl) {
      u64 j = st->ws_list[s];
      f64 vj = bwen_fast_dot(prob->X + j * n, th, n);
      st->beta_tmp[s] = vj;
      if (prob->rho[j] == 0.0) {
        if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
          f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
          if (aj < a) { a = aj; }
        }
        if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
          f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
          if (aj < a) { a = aj; }
        }
      }
      s = s + 1ULL;
    }
    if (!(a > 0.0)) { a = 0.0; }
    if (pzc != 0u && tt > 0.0) {
      f64 ao = yt / tt;
      if (ao < 0.0) {
        a = 0.0;
      } else if (ao < a) {
        a = ao;
      }
    }
    f64 df = a * yt - 0.5 * a * a * tt;
    if (pzc != 0u) { return bwen_safe_gap(P, df); }
    f64 om = 0.0;
    s = 0ULL;
    while (s < wl) {
      f64 cj = bwen_coord_conj_rn(prob, st->ws_list[s], a * st->beta_tmp[s]);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      om = om + cj;
      s = s + 1ULL;
    }
    f64 D = df - om;
    return bwen_safe_gap(P, D);
  }

  /* Grouped working-set dual (4-col AVX2 + exact SGL bisection) */
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    u64 j = g0;
    while (j + 4ULL <= g1) {
      bwen_fast_dot4(prob->X + j * n, n, th, st->beta_tmp + j);
      j = j + 4ULL;
    }
    while (j < g1) { st->beta_tmp[j] = bwen_fast_dot(prob->X + j * n, th, n); j = j + 1ULL; }
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0) {
          f64 vj = st->beta_tmp[j];
          if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
            f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
            if (aj < a) { a = aj; }
          }
          if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
            f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
            if (aj < a) { a = aj; }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
      a = bwen_sgl_group_alpha(prob, g, st->beta_tmp, a);
    }
    s = s + 1ULL;
  }
  if (!(a > 0.0)) { a = 0.0; }
  if (pzc != 0u && tt > 0.0) {
    f64 ao = yt / tt;
    if (ao < 0.0) {
      a = 0.0;
    } else if (ao < a) {
      a = ao;
    }
  }
  f64 df = a * yt - 0.5 * a * a * tt;
  if (pzc != 0u) { return bwen_safe_gap(P, df); }
  f64 om = 0.0;
  s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        f64 cj = bwen_coord_conj_rn(prob, j, a * st->beta_tmp[j]);
        if (!iv_is_finite(cj)) { return iv_pinf(); }
        om = om + cj;
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_ELITIST) {
      f64 mv = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 av = a * st->beta_tmp[j];
        f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                    -av - prob->lam_neg[j]));
        if (sj > mv) { mv = sj; }
        j = j + 1ULL;
      }
      om = om + (mv * mv) / (2.0 * gw);
    }
    s = s + 1ULL;
  }
  f64 D = df - om;
  return bwen_safe_gap(P, D);
}

/* C0-strict O(p) bounded top-K working set expansion from ALREADY-computed st->v_r */
BWEN_FN void bwen_expand_working_set(const BwenProb *prob,
                                     BwenSolveState *st, u64 outer) {
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  bool pure_bwen = (prob->n_groups == 0ULL);
  u64 n_units = pure_bwen ? p : ng;
  u8 *in_ws = pure_bwen ? st->ws_coord : st->ws_grp;
  f64 *viol = st->beta_tmp;

  f64 max_v = 0.0;
  u64 n_act = 0ULL;
  u64 n_cand = 0ULL;
  u64 u = 0ULL;
  while (u < n_units) {
    bool is_act = false;
    bool any_unscr = false;
    if (pure_bwen) {
      if (st->screen[u] == BWEN_SCREEN_ACTIVE) {
        any_unscr = true;
        f64 base = iv_clamp(0.0, prob->lo[u], prob->hi[u]);
        is_act = (st->beta[u] != base);
      }
    } else {
      u64 g0 = bwen_grp_start(prob, u);
      u64 g1 = bwen_grp_end(prob, u);
      u64 j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) { any_unscr = true; }
        f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        if (st->beta[j] != base) { is_act = true; }
        j = j + 1ULL;
      }
    }
    if (!any_unscr) {
      in_ws[u] = 0u;
      viol[u] = 0.0;
    } else if (is_act) {
      in_ws[u] = 1u;
      viol[u] = 0.0;
      n_act = n_act + 1ULL;
    } else if (in_ws[u] == 0u || (!pure_bwen && outer > 0ULL)) {
      f64 vl = 0.0;
      if (pure_bwen) {
        f64 lj2 = st->col_norm2[u];
        f64 cj = st->v_r[u] + lj2 * st->beta[u];
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[u],
                                       prob->lam_pos[u], prob->lam_neg[u],
                                       prob->lo[u], prob->hi[u]);
        vl = iv_abs(nb - st->beta[u]) * c0_f64_sqrt(lj2 + prob->rho[u]);
      } else {
        u64 g0 = bwen_grp_start(prob, u);
        u64 g1 = bwen_grp_end(prob, u);
        u32 kd = bwen_grp_kind(prob, u);
        f64 gw = bwen_grp_weight(prob, u);
        if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
          f64 sq = 0.0;
          u64 j = g0;
          while (j < g1) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
              f64 sj = iv_max(0.0, iv_max(st->v_r[j] - prob->lam_pos[j],
                                          -st->v_r[j] - prob->lam_neg[j]));
              sq = sq + sj * sj;
            }
            j = j + 1ULL;
          }
          f64 sn = c0_f64_sqrt(sq);
          vl = (sn > gw) ? (sn - gw) : 0.0;
        } else {
          u64 j = g0;
          while (j < g1) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
              f64 sj = iv_max(0.0, iv_max(st->v_r[j] - prob->lam_pos[j],
                                          -st->v_r[j] - prob->lam_neg[j]));
              if (sj > vl) { vl = sj; }
            }
            j = j + 1ULL;
          }
        }
      }
      if (in_ws[u] == 0u) {
        viol[u] = vl;
        if (vl > 0.0) {
          n_cand = n_cand + 1ULL;
          if (vl > max_v) { max_v = vl; }
        }
      } else {
        /* Mark inactive non-violating group for pruning (vl == 0 -> -1.0) */
        viol[u] = (vl <= 0.0) ? -1.0 : 0.0;
      }
    } else {
      viol[u] = 0.0;
    }
    u = u + 1ULL;
  }

  /* Prune inactive non-violating coords/groups on outer > 0 to keep WS tight */
  if (outer > 0ULL && n_act > 0ULL) {
    if (pure_bwen) {
      u = 0ULL;
      while (u < n_units) {
        f64 base = iv_clamp(0.0, prob->lo[u], prob->hi[u]);
        if (in_ws[u] != 0u && st->beta[u] == base) {
          f64 lj2 = st->col_norm2[u];
          f64 nb = bwen_scalar_prox_step(st->v_r[u] + lj2 * base, lj2 + prob->rho[u],
                                         prob->lam_pos[u], prob->lam_neg[u],
                                         prob->lo[u], prob->hi[u]);
          if (nb == base) { in_ws[u] = 0u; }
        }
        u = u + 1ULL;
      }
    } else {
      u = 0ULL;
      while (u < n_units) {
        if (in_ws[u] != 0u && viol[u] < 0.0) { in_ws[u] = 0u; viol[u] = 0.0; }
        u = u + 1ULL;
      }
    }
  }

  u64 k_add = pure_bwen ? ((n_act > 32ULL) ? n_act : 32ULL)
                        : ((n_act > 16ULL) ? n_act : 16ULL);
  if (outer == 0ULL) {
    u64 init_k = pure_bwen ? ((prob->n / 4ULL > 48ULL) ? prob->n / 4ULL : 48ULL)
                           : ((ng / 20ULL > 24ULL) ? ng / 20ULL : 24ULL);
    if (!pure_bwen) {
      bool any_elit = false;
      u64 gg = 0ULL;
      while (gg < ng) {
        if (bwen_grp_kind(prob, gg) == BWEN_KIND_ELITIST &&
            bwen_grp_weight(prob, gg) > 0.0) {
          any_elit = true;
          break;
        }
        gg = gg + 1ULL;
      }
      if (any_elit) { init_k = ng; }
    }
    if (pure_bwen && p <= 256ULL) { init_k = n_units; }
    if (pure_bwen && prob->n >= 4ULL * p && p <= BWEN_COV_MAX_CAP) {
      init_k = (p < 16ULL) ? p : 16ULL;
    } else if (init_k > 128ULL && pure_bwen && p > 256ULL) {
      init_k = 128ULL;
    }
    k_add = (init_k < n_units) ? init_k : n_units;
  }

  if (n_cand > 0ULL && max_v > 0.0) {
    f64 thr = 0.0;
    if (n_cand > k_add) {
      f64 lo_t = 0.0;
      f64 hi_t = max_v;
      u32 bi = 0u;
      while (bi < 18u) {
        f64 mid = 0.5 * (lo_t + hi_t);
        u64 cnt = 0ULL;
        u = 0ULL;
        while (u < n_units) {
          if (viol[u] >= mid) { cnt = cnt + 1ULL; }
          u = u + 1ULL;
        }
        if (cnt > k_add) {
          lo_t = mid;
        } else {
          hi_t = mid;
        }
        bi = bi + 1u;
      }
      thr = hi_t;
    }
    u64 added = 0ULL;
    u = 0ULL;
    while (u < n_units && added < k_add) {
      if (viol[u] > 0.0 && viol[u] >= thr) {
        in_ws[u] = 1u;
        added = added + 1ULL;
      }
      u = u + 1ULL;
    }
    if (added == 0ULL) {
      u = 0ULL;
      while (u < n_units && added < k_add) {
        if (viol[u] >= 0.5 * max_v) {
          in_ws[u] = 1u;
          added = added + 1ULL;
        }
        u = u + 1ULL;
      }
    }
  }

  u64 wl = 0ULL;
  u = 0ULL;
  while (u < n_units) {
    if (in_ws[u] != 0u) {
      st->ws_list[wl] = u;
      wl = wl + 1ULL;
    }
    u = u + 1ULL;
  }
  if (wl == 0ULL) {
    u = 0ULL;
    while (u < n_units) {
      if (!pure_bwen || st->screen[u] == BWEN_SCREEN_ACTIVE) {
        in_ws[u] = 1u;
        st->ws_list[wl] = u;
        wl = wl + 1ULL;
      }
      u = u + 1ULL;
    }
  }
  st->ws_len = wl;
}

/* Snap any newly certified screened coordinates to their exact optimal pin values */
BWEN_FN bool bwen_apply_screen_pins(const BwenProb *prob,
                                    BwenSolveState *st) {
  u64 n = prob->n;
  u64 p = prob->p;
  bool any_changed = false;
  u64 j = 0ULL;
  while (j < p) {
    u8 sc = st->screen[j];
    if (sc != BWEN_SCREEN_ACTIVE) {
      f64 target = 0.0;
      if (sc == BWEN_SCREEN_LO) {
        target = prob->lo[j];
      } else if (sc == BWEN_SCREEN_HI) {
        target = prob->hi[j];
      }
      f64 diff = target - st->beta[j];
      if (diff != 0.0) {
        st->beta[j] = target;
        bwen_fast_axpy(st->r, prob->X + j * n, -diff, n);
        any_changed = true;
      }
    }
    j = j + 1ULL;
  }
  return any_changed;
}

/* Fast Gap-Safe screening inside untrusted solver loop (0 extra dot products!) */
BWEN_FN bool bwen_fast_screen(const BwenProb *prob, BwenSolveState *st,
                              const f64 *v_best, f64 a_best,
                              f64 global_gap, f64 P) {
  if (!iv_is_finite(global_gap) || !iv_is_finite(a_best)) { return false; }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  f64 pad = 1e-12 * iv_max(1.0, iv_abs(P));
  f64 rad = c0_f64_sqrt(2.0 * (global_gap + pad)) * 1.002 + 1e-12;
  if (!iv_is_finite(rad)) { return false; }
  bool changed_r = false;

  if (prob->n_groups == 0ULL) {
    u64 j = 0ULL;
    while (j < p) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 lj = prob->lo[j];
        f64 hj = prob->hi[j];
        if (lj == hj) {
          st->screen[j] = (lj == 0.0) ? BWEN_SCREEN_ZERO : BWEN_SCREEN_LO;
          f64 diff = lj - st->beta[j];
          if (diff != 0.0) {
            bwen_fast_axpy(st->r, prob->X + j * n, -diff, n);
            st->beta[j] = lj;
            changed_r = true;
          }
        } else {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          f64 lp = prob->lam_pos[j];
          f64 ln = prob->lam_neg[j];
          f64 rj = prob->rho[j];
          if (lj <= 0.0 && 0.0 <= hj &&
              (vj + d < lp || hj <= 0.0) &&
              (vj - d > -ln || lj >= 0.0)) {
            st->screen[j] = BWEN_SCREEN_ZERO;
            if (st->beta[j] != 0.0) {
              bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
              st->beta[j] = 0.0;
              changed_r = true;
            }
          } else if (iv_is_finite(lj)) {
            f64 base_l = (lj >= 0.0) ? lp : -ln;
            f64 thr_lo = base_l + rj * lj;
            f64 margin_l = 1e-12 * iv_max(1.0, iv_abs(thr_lo));
            if (vj + d < thr_lo - margin_l) {
              st->screen[j] = BWEN_SCREEN_LO;
              f64 diff = lj - st->beta[j];
              if (diff != 0.0) {
                bwen_fast_axpy(st->r, prob->X + j * n, -diff, n);
                st->beta[j] = lj;
                changed_r = true;
              }
            }
          }
          if (st->screen[j] == BWEN_SCREEN_ACTIVE && iv_is_finite(hj)) {
            f64 base_h = (hj <= 0.0) ? -ln : lp;
            f64 thr_hi = base_h + rj * hj;
            f64 margin_h = 1e-12 * iv_max(1.0, iv_abs(thr_hi));
            if (vj - d > thr_hi + margin_h) {
              st->screen[j] = BWEN_SCREEN_HI;
              f64 diff = hj - st->beta[j];
              if (diff != 0.0) {
                bwen_fast_axpy(st->r, prob->X + j * n, -diff, n);
                st->beta[j] = hj;
                changed_r = true;
              }
            }
          }
        }
      }
      j = j + 1ULL;
    }
    return changed_r;
  }

  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0 && a_best > 0.0) {
      /* Ndiaye (2016) Group Gap-Safe: ||ST(X_g^T th, lam)||_2 + ||X_g||_ub * rad < gw */
      f64 gsq = 0.0;
      bool ok0 = true;
      bool any_act = false;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) { ok0 = false; }
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          any_act = true;
          f64 vj = a_best * v_best[j];
          f64 sj = iv_max(0.0, iv_max(vj - prob->lam_pos[j], -vj - prob->lam_neg[j]));
          gsq = gsq + sj * sj;
        }
        j = j + 1ULL;
      }
      if (any_act && ok0) {
        f64 gb_sq = (st->grp_lip[g] > 0.0) ? st->grp_lip[g] : st->grp_frob[g];
        f64 g_ub = c0_f64_sqrt(gb_sq) * (1.0 + 1e-12);
        if (c0_f64_sqrt(gsq) + g_ub * rad < gw) {
          j = g0;
          while (j < g1) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
              st->screen[j] = BWEN_SCREEN_ZERO;
              if (st->beta[j] != 0.0) {
                bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
                st->beta[j] = 0.0;
                changed_r = true;
              }
            }
            j = j + 1ULL;
          }
        } else {
          j = g0;
          while (j < g1) {
            if (st->screen[j] == BWEN_SCREEN_ACTIVE &&
                (prob->lam_pos[j] > 0.0 || prob->lam_neg[j] > 0.0)) {
              f64 vj = a_best * v_best[j];
              f64 d = st->col_norm_hi[j] * rad;
              if (vj + d < prob->lam_pos[j] && vj - d > -prob->lam_neg[j]) {
                st->screen[j] = BWEN_SCREEN_ZERO;
                if (st->beta[j] != 0.0) {
                  bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
                  st->beta[j] = 0.0;
                  changed_r = true;
                }
              }
            }
            j = j + 1ULL;
          }
        }
      }
    } else if (kd == BWEN_KIND_ELITIST && gw > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
      f64 mg_lo = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 vj = a_best * v_best[j];
        f64 d = st->col_norm_hi[j] * rad;
        f64 lb = iv_max(0.0, iv_max((vj - d) - prob->lam_pos[j],
                                    -(vj + d) - prob->lam_neg[j]));
        if (lb > mg_lo) { mg_lo = lb; }
        j = j + 1ULL;
      }
      j = g0;
      while (j < g1) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          if ((vj + d) - prob->lam_pos[j] < mg_lo &&
              -(vj - d) - prob->lam_neg[j] < mg_lo) {
            st->screen[j] = BWEN_SCREEN_ZERO;
            if (st->beta[j] != 0.0) {
              bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
              st->beta[j] = 0.0;
              changed_r = true;
            }
          }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }
  return changed_r;
}

/* Active-face support/sign hash: returns (cnt << 48) | (fnv1a_48 & mask) */
BWEN_FN u64 bwen_face_hash_and_count(const BwenProb *prob,
                                     const BwenSolveState *st) {
  u64 wl = st->ws_len;
  u64 h = 1469598103934665603ULL;
  u64 cnt = 0ULL;
  if (prob->n_groups == 0ULL) {
    u64 k = 0ULL;
    while (k < wl) {
      u64 j = st->ws_list[k];
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 bj = st->beta[j];
        if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
          u64 tag = (j << 1ULL) | ((bj > 0.0) ? 1ULL : 0ULL);
          h = (h ^ tag) * 1099511628211ULL;
          cnt = cnt + 1ULL;
        }
      }
      k = k + 1ULL;
    }
    return (cnt << 48ULL) | (h & 0x0000FFFFFFFFFFFFULL);
  }
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u64 j = g0;
    while (j < g1) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 bj = st->beta[j];
        if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
          u64 tag = (j << 1ULL) | ((bj > 0.0) ? 1ULL : 0ULL);
          h = (h ^ tag) * 1099511628211ULL;
          cnt = cnt + 1ULL;
        }
      }
      j = j + 1ULL;
    }
    s = s + 1ULL;
  }
  return (cnt << 48ULL) | (h & 0x0000FFFFFFFFFFFFULL);
}

/* Cholesky solve with upper-triangle restore & jitter fallback (1e-14, 1e-10, 1e-7) */
BWEN_FN bool bwen_chol_solve_face(const f64 *diag, f64 *H, f64 *rhs,
                                  f64 *delta, u64 m) {
  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < m) { tr = tr + diag[a]; a = a + 1ULL; }
  f64 avg_d = (m > 0ULL) ? (tr / (f64)m) : 1.0;
  if (!iv_is_finite(avg_d) || !(avg_d > 0.0)) { avg_d = 1.0; }
  u32 att = 0u;
  while (att < 3u) {
    f64 eps = (att == 0u) ? 1e-14 : ((att == 1u) ? 1e-10 : 1e-7);
    f64 reg = eps * avg_d + eps;
    a = 0ULL;
    while (a < m) {
      u64 b = 0ULL;
      while (b < a) { H[a * m + b] = H[b * m + a]; b = b + 1ULL; }
      H[a * m + a] = diag[a] + reg;
      a = a + 1ULL;
    }
    if (bwen_chol_solve(H, rhs, delta, m)) { return true; }
    att = att + 1u;
  }
  return false;
}

/* Active-face Cholesky subspace polish in persistent Gram space (O(m^3), zero len-n ops!) */
BWEN_FN bool bwen_active_face_polish_cov(const BwenProb *prob, BwenSolveState *st,
                                         u64 cov_cap, u64 act_len) {
  u64 n = prob->n;
  u64 p = prob->p;
  u64 wl = st->ws_len;
  u64 max_m = (n < 160ULL) ? n : 160ULL;
  u64 m = 0ULL;
  u64 k = 0ULL;
  while (k < wl) {
    u64 j = st->ws_list[k];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 bj = st->beta[j];
      if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) { m = m + 1ULL; }
    }
    k = k + 1ULL;
  }
  if (m == 0ULL || m > max_m) { return false; }

  u64 need = (m * m + 5ULL * m) * 8ULL;
  u64 work_bytes = 2ULL * n * 8ULL;
  u64 aa_off = bwen_pool_aa_off(prob, st);
  u64 aa_bytes = (st->extra_bytes > aa_off) ? (st->extra_bytes - aa_off) : 0ULL;
  f64 *buf = NULL;
  if (work_bytes >= need) {
    buf = st->work_2n;
  } else if (aa_bytes >= need) {
    buf = (f64 *)(st->extra_pool + aa_off);
    st->aa_len = 0u;
  } else {
    return false;
  }

  f64 *H = buf;
  f64 *rhs = H + m * m;
  f64 *delta = rhs + m;
  f64 *diag = delta + m;
  u64 *f_idx = (u64 *)(diag + m);

  f64 *G_act = (f64 *)(st->extra_pool + bwen_pool_cov_off(st, n, p));
  f64 *grad_act = G_act + cov_cap * cov_cap;
  f64 *cand_grad = grad_act + cov_cap;
  u64 *act_list = (u64 *)(cand_grad + cov_cap);
  f64 *xy = (f64 *)(act_list + cov_cap);
  const u32 *act_slot = (const u32 *)(xy + p);

  u64 a = 0ULL;
  k = 0ULL;
  while (k < wl && a < m) {
    u64 j = st->ws_list[k];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 bj = st->beta[j];
      if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
        f_idx[a] = j;
        a = a + 1ULL;
      }
    }
    k = k + 1ULL;
  }

  a = 0ULL;
  while (a < m) {
    u64 ja = f_idx[a];
    u64 sa = (u64)act_slot[ja];
    f64 bj = st->beta[ja];
    f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
    rhs[a] = grad_act[sa] - prob->rho[ja] * bj - lam_s;
    diag[a] = st->col_norm2[ja] + prob->rho[ja];
    u64 b = 0ULL;
    while (b < a) {
      u64 sb = (u64)act_slot[f_idx[b]];
      H[b * m + a] = G_act[sa * cov_cap + sb];
      b = b + 1ULL;
    }
    a = a + 1ULL;
  }

  bool improved = false;
  u32 max_con = (m <= 64ULL) ? 12u : 8u;
  u32 con = 0u;
  while (con < max_con && m > 0ULL) {
    if (!bwen_chol_solve_face(diag, H, rhs, delta, m)) { break; }

    f64 t_min = 1.0;
    u64 hit_a = m;
    f64 hit_val = 0.0;
    bool ok_fin = true;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 b0 = st->beta[ja];
      f64 b1 = b0 + delta[a];
      if (!iv_is_finite(b1)) {
        ok_fin = false;
        break;
      }
      f64 lo_eff = (b0 > 0.0) ? iv_max(0.0, prob->lo[ja]) : prob->lo[ja];
      f64 hi_eff = (b0 < 0.0) ? ((0.0 < prob->hi[ja]) ? 0.0 : prob->hi[ja]) : prob->hi[ja];
      if (b1 < lo_eff && b0 >= lo_eff) {
        f64 tc = (b0 - lo_eff) / (b0 - b1);
        if (tc < t_min) {
          t_min = tc;
          hit_a = a;
          hit_val = lo_eff;
        }
      } else if (b1 > hi_eff && b0 <= hi_eff) {
        f64 tc = (hi_eff - b0) / (b1 - b0);
        if (tc < t_min) {
          t_min = tc;
          hit_a = a;
          hit_val = hi_eff;
        }
      }
      a = a + 1ULL;
    }

    bool step_ok = false;
    u32 ls = 0u;
    while (ls < 2u && !step_ok) {
      f64 step = (ls == 0u && ok_fin) ? t_min : 0.5;
      u64 t = 0ULL;
      while (t < act_len) { cand_grad[t] = grad_act[t]; t = t + 1ULL; }
      f64 pen_diff = 0.0;
      bool ls_fin = true;
      a = 0ULL;
      while (a < m) {
        u64 ja = f_idx[a];
        f64 ob = st->beta[ja];
        f64 cj = (ls == 0u && a == hit_a) ? hit_val : (ob + step * delta[a]);
        if (!iv_is_finite(cj)) {
          ls_fin = false;
          break;
        }
        cj = iv_clamp(cj, prob->lo[ja], prob->hi[ja]);
        rhs[a] = cj;
        f64 diff = cj - ob;
        if (diff != 0.0) {
          u64 sa = (u64)act_slot[ja];
          bwen_fast_axpy(cand_grad, G_act + sa * cov_cap, -diff, act_len);
          pen_diff = pen_diff + (bwen_coord_pen(prob, ja, cj) -
                                 bwen_coord_pen(prob, ja, ob));
        }
        a = a + 1ULL;
      }
      if (ls_fin) {
        f64 quad_diff = 0.0;
        a = 0ULL;
        while (a < m) {
          u64 ja = f_idx[a];
          f64 diff = rhs[a] - st->beta[ja];
          if (diff != 0.0) {
            u64 sa = (u64)act_slot[ja];
            quad_diff = quad_diff + diff * (grad_act[sa] + cand_grad[sa]);
          }
          a = a + 1ULL;
        }
        f64 delta_p = -0.5 * quad_diff + pen_diff;
        if (iv_is_finite(delta_p) && delta_p < 0.0) {
          a = 0ULL;
          while (a < m) { st->beta[f_idx[a]] = rhs[a]; a = a + 1ULL; }
          t = 0ULL;
          while (t < act_len) { grad_act[t] = cand_grad[t]; t = t + 1ULL; }
          st->aa_len = 0u;
          step_ok = true;
          improved = true;
        }
      }
      ls = ls + 1u;
    }
    if (!step_ok || ls > 1u || hit_a >= m || m <= 1ULL || con + 1u >= max_con) { break; }
    u64 m_new = m - 1ULL;
    u64 ii = 0ULL;
    while (ii < m_new) {
      u64 isrc = (ii < hit_a) ? ii : (ii + 1ULL);
      u64 jj = ii + 1ULL;
      while (jj < m_new) {
        u64 jsrc = (jj < hit_a) ? jj : (jj + 1ULL);
        H[ii * m_new + jj] = H[isrc * m + jsrc];
        jj = jj + 1ULL;
      }
      ii = ii + 1ULL;
    }
    ii = hit_a;
    while (ii < m_new) {
      f_idx[ii] = f_idx[ii + 1ULL];
      diag[ii] = diag[ii + 1ULL];
      ii = ii + 1ULL;
    }
    m = m_new;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      u64 sa = (u64)act_slot[ja];
      f64 bj = st->beta[ja];
      f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
      rhs[a] = grad_act[sa] - prob->rho[ja] * bj - lam_s;
      a = a + 1ULL;
    }
    con = con + 1u;
  }
  return improved;
}

/* Overflow/underflow-safe group L2 norm and unit-coordinate helpers for SGL face polish */
static inline f64 bwen_group_l2_norm(const BwenProb *prob, const f64 *beta, u64 g) {
  u64 g0 = bwen_grp_start(prob, g);
  u64 g1 = bwen_grp_end(prob, g);
  f64 mx = 0.0;
  u64 j = g0;
  while (j < g1) {
    f64 aj = iv_abs(beta[j]);
    if (aj > mx) { mx = aj; }
    j = j + 1ULL;
  }
  if (!(mx > 0.0) || !iv_is_finite(mx)) { return 0.0; }
  f64 sq = 0.0;
  j = g0;
  while (j < g1) {
    f64 t = beta[j] / mx;
    sq = sq + t * t;
    j = j + 1ULL;
  }
  return mx * c0_f64_sqrt(sq);
}

static inline f64 bwen_unit_coord(f64 x, f64 norm) {
  if (!(norm > 0.0)) { return 0.0; }
  f64 u = x / norm;
  if (u > 1.0) { return 1.0; }
  if (u < -1.0) { return -1.0; }
  return u;
}

/* Overflow/cancellation-safe SGL candidate group L2 norm over active slice [a, b) */
static inline f64 bwen_sgl_cand_norm(const BwenProb *prob, const BwenSolveState *st,
                                     const u64 *f_idx, const f64 *cand,
                                     u64 a, u64 b) {
  u64 lo = 0ULL;
  u64 hi = bwen_eff_n_groups(prob);
  u64 j0 = f_idx[a];
  while (lo + 1ULL < hi) {
    u64 mid = lo + (hi - lo) / 2ULL;
    if ((u64)prob->group_ptr[mid] <= j0) {
      lo = mid;
    } else {
      hi = mid;
    }
  }
  f64 s_old = st->beta_tmp[lo];
  f64 s2_old = s_old * s_old;
  f64 sq_new = s2_old;
  u64 k = a;
  while (k < b) {
    f64 ck = cand[k];
    f64 ob = st->beta[f_idx[k]];
    sq_new = sq_new + (ck * ck - ob * ob);
    k = k + 1ULL;
  }
  if (iv_is_finite(s2_old) && s2_old >= 1e-290 &&
      iv_is_finite(sq_new) && sq_new > 1e-4 * s2_old) {
    return c0_f64_sqrt(sq_new);
  }
  u64 g0 = bwen_grp_start(prob, lo);
  u64 g1 = bwen_grp_end(prob, lo);
  f64 mx = 0.0;
  u64 j = g0;
  k = a;
  while (j < g1) {
    f64 xj = (k < b && f_idx[k] == j) ? cand[k] : st->beta[j];
    if (k < b && f_idx[k] == j) { k = k + 1ULL; }
    if (!iv_is_finite(xj)) { return iv_pinf(); }
    f64 aj = iv_abs(xj);
    if (aj > mx) { mx = aj; }
    j = j + 1ULL;
  }
  if (!(mx > 0.0)) { return 0.0; }
  f64 sq = 0.0;
  j = g0;
  k = a;
  while (j < g1) {
    f64 xj = (k < b && f_idx[k] == j) ? cand[k] : st->beta[j];
    if (k < b && f_idx[k] == j) { k = k + 1ULL; }
    f64 t = xj / mx;
    sq = sq + t * t;
    j = j + 1ULL;
  }
  return mx * c0_f64_sqrt(sq);
}

/* Matrix-free Active-Face Preconditioned Conjugate Gradient (Tier 1 & Elitist) */
BWEN_FN bool bwen_active_face_pcg_res(const BwenProb *prob, BwenSolveState *st) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  bool has_grp = (prob->n_groups > 0ULL);
  u64 m = 0ULL;
  if (!has_grp) {
    u64 k = 0ULL;
    while (k < wl) {
      u64 j = st->ws_list[k];
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 bj = st->beta[j];
        if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) { m = m + 1ULL; }
      }
      k = k + 1ULL;
    }
  } else {
    u64 s = 0ULL;
    while (s < wl) {
      u64 g = st->ws_list[s];
      u32 kd = bwen_grp_kind(prob, g);
      f64 gw = bwen_grp_weight(prob, g);
      u64 g0 = bwen_grp_start(prob, g);
      u64 g1 = bwen_grp_end(prob, g);
      f64 sg_sum = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 bj = st->beta[j];
        sg_sum = sg_sum + iv_abs(bj);
        if (st->screen[j] == BWEN_SCREEN_ACTIVE && bj != 0.0 &&
            bj > prob->lo[j] && bj < prob->hi[j]) {
          m = m + 1ULL;
        }
        j = j + 1ULL;
      }
      if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
        st->beta_tmp[g] = bwen_group_l2_norm(prob, st->beta, g);
      } else {
        st->beta_tmp[g] = sg_sum;
      }
      s = s + 1ULL;
    }
  }
  if (m == 0ULL) { return false; }

  u64 words = (has_grp ? 8ULL : 7ULL) * m;
  u64 need = words * 8ULL;
  u64 work_bytes = 2ULL * n * 8ULL;
  u64 aa_off = bwen_pool_aa_off(prob, st);
  u64 aa_bytes = (st->extra_bytes > aa_off) ? (st->extra_bytes - aa_off) : 0ULL;
  f64 *buf = NULL;
  if (work_bytes >= need) {
    buf = st->work_2n;
  } else if (aa_bytes >= need) {
    buf = (f64 *)(st->extra_pool + aa_off);
    st->aa_len = 0u;
  } else {
    return false;
  }

  f64 *delta = buf;
  f64 *r_cg = delta + m;
  f64 *z_cg = r_cg + m;
  f64 *p_cg = z_cg + m;
  f64 *Ap_cg = p_cg + m;
  f64 *invM = Ap_cg + m;
  u64 *f_idx = (u64 *)(invM + m);
  u64 *f_grp = has_grp ? (f_idx + m) : NULL;

  u64 a = 0ULL;
  if (!has_grp) {
    u64 k = 0ULL;
    while (k < wl && a < m) {
      u64 j = st->ws_list[k];
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 bj = st->beta[j];
        if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
          f_idx[a] = j;
          a = a + 1ULL;
        }
      }
      k = k + 1ULL;
    }
  } else {
    u64 s = 0ULL;
    while (s < wl && a < m) {
      u64 g = st->ws_list[s];
      u32 kd = bwen_grp_kind(prob, g);
      f64 gw = bwen_grp_weight(prob, g);
      bool is_grp_pen = (kd == BWEN_KIND_ELITIST || kd == BWEN_KIND_GROUP_SGL);
      u64 g_tag = (is_grp_pen && gw > 0.0) ? g : 0xFFFFFFFFFFFFFFFFULL;
      u64 g0 = bwen_grp_start(prob, g);
      u64 g1 = bwen_grp_end(prob, g);
      u64 j = g0;
      while (j < g1 && a < m) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 bj = st->beta[j];
          if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
            f_idx[a] = j;
            f_grp[a] = g_tag;
            a = a + 1ULL;
          }
        }
        j = j + 1ULL;
      }
      s = s + 1ULL;
    }
  }

  f64 rz_old = 0.0;
  f64 r0_norm2 = 0.0;
  a = 0ULL;
  while (a < m) {
    u64 ja = f_idx[a];
    f64 bj = st->beta[ja];
    f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
    f64 gw_a = 0.0;
    f64 elit_g = 0.0;
    if (has_grp && f_grp[a] != 0xFFFFFFFFFFFFFFFFULL) {
      u64 ga = f_grp[a];
      gw_a = bwen_grp_weight(prob, ga);
      if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
        f64 ng_a = st->beta_tmp[ga];
        if (ng_a > 0.0) {
          f64 u_a = bwen_unit_coord(bj, ng_a);
          elit_g = gw_a * u_a;
          f64 inv_n = gw_a / ng_a;
          if (iv_is_finite(inv_n)) {
            f64 om = (1.0 - iv_abs(u_a)) * (1.0 + iv_abs(u_a));
            gw_a = inv_n * om;
          } else {
            gw_a = 0.0;
          }
        } else {
          gw_a = 0.0;
        }
      } else {
        f64 sg = (bj > 0.0) ? 1.0 : -1.0;
        elit_g = gw_a * sg * st->beta_tmp[ga];
      }
    }
    f64 ra = bwen_fast_dot(prob->X + ja * n, st->r, n) - prob->rho[ja] * bj - lam_s - elit_g;
    f64 da = st->col_norm2[ja] + prob->rho[ja] + gw_a + 1e-12;
    f64 im = 1.0 / da;
    delta[a] = 0.0;
    r_cg[a] = ra;
    z_cg[a] = im * ra;
    p_cg[a] = z_cg[a];
    invM[a] = im;
    rz_old = rz_old + ra * z_cg[a];
    r0_norm2 = r0_norm2 + ra * ra;
    a = a + 1ULL;
  }
  if (!iv_is_finite(rz_old) || !(rz_old > 0.0) || !(r0_norm2 > 1e-30)) { return false; }

  u64 max_cg = (prob->p <= 256ULL) ? (m + 2ULL) : (has_grp ? 28ULL : 32ULL);
  u64 cg_it = 0ULL;
  while (cg_it < max_cg) {
    u64 i = 0ULL;
    while (i < n) { st->r_tmp[i] = 0.0; i = i + 1ULL; }
    a = 0ULL;
    while (a + 4ULL <= m) {
      const f64 *x0 = prob->X + f_idx[a] * n;
      const f64 *x1 = prob->X + f_idx[a + 1ULL] * n;
      const f64 *x2 = prob->X + f_idx[a + 2ULL] * n;
      const f64 *x3 = prob->X + f_idx[a + 3ULL] * n;
      f64 p0 = p_cg[a];
      f64 p1 = p_cg[a + 1ULL];
      f64 p2 = p_cg[a + 2ULL];
      f64 p3 = p_cg[a + 3ULL];
      f64 *u = st->r_tmp;
      i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
      if (n >= 16ULL) {
        v4f64 vp0 = c0_v4f64_splat(p0);
        v4f64 vp1 = c0_v4f64_splat(p1);
        v4f64 vp2 = c0_v4f64_splat(p2);
        v4f64 vp3 = c0_v4f64_splat(p3);
        u64 n4 = n & ~3ULL;
        while (i < n4) {
          v4f64 vu = c0_v4f64_loadu(u + i);
          vu = c0_v4f64_fma(vp0, c0_v4f64_loadu(x0 + i), vu);
          vu = c0_v4f64_fma(vp1, c0_v4f64_loadu(x1 + i), vu);
          vu = c0_v4f64_fma(vp2, c0_v4f64_loadu(x2 + i), vu);
          vu = c0_v4f64_fma(vp3, c0_v4f64_loadu(x3 + i), vu);
          c0_v4f64_storeu(u + i, vu);
          i = i + 4ULL;
        }
      }
      while (i < n) {
        f64 ui = u[i];
        ui = c0_f64_fma(p0, x0[i], ui);
        ui = c0_f64_fma(p1, x1[i], ui);
        ui = c0_f64_fma(p2, x2[i], ui);
        ui = c0_f64_fma(p3, x3[i], ui);
        u[i] = ui;
        i = i + 1ULL;
      }
#else
      while (i < n) {
        u[i] = u[i] + p0 * x0[i] + p1 * x1[i] + p2 * x2[i] + p3 * x3[i];
        i = i + 1ULL;
      }
#endif
      a = a + 4ULL;
    }
    while (a < m) {
      if (p_cg[a] != 0.0) { bwen_fast_axpy(st->r_tmp, prob->X + f_idx[a] * n, p_cg[a], n); }
      a = a + 1ULL;
    }
    a = 0ULL;
    while (a + 4ULL <= m) {
      const f64 *x0 = prob->X + f_idx[a] * n;
      const f64 *x1 = prob->X + f_idx[a + 1ULL] * n;
      const f64 *x2 = prob->X + f_idx[a + 2ULL] * n;
      const f64 *x3 = prob->X + f_idx[a + 3ULL] * n;
      const f64 *u = st->r_tmp;
      f64 s0 = 0.0;
      f64 s1 = 0.0;
      f64 s2 = 0.0;
      f64 s3 = 0.0;
      i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
      if (n >= 16ULL) {
        v4f64 a0 = c0_v4f64_zero();
        v4f64 a1 = c0_v4f64_zero();
        v4f64 a2 = c0_v4f64_zero();
        v4f64 a3 = c0_v4f64_zero();
        u64 n4 = n & ~3ULL;
        while (i < n4) {
          v4f64 vu = c0_v4f64_loadu(u + i);
          a0 = c0_v4f64_fma(vu, c0_v4f64_loadu(x0 + i), a0);
          a1 = c0_v4f64_fma(vu, c0_v4f64_loadu(x1 + i), a1);
          a2 = c0_v4f64_fma(vu, c0_v4f64_loadu(x2 + i), a2);
          a3 = c0_v4f64_fma(vu, c0_v4f64_loadu(x3 + i), a3);
          i = i + 4ULL;
        }
        s0 = c0_v4f64_hsum(a0);
        s1 = c0_v4f64_hsum(a1);
        s2 = c0_v4f64_hsum(a2);
        s3 = c0_v4f64_hsum(a3);
      }
      while (i < n) {
        f64 ui = u[i];
        s0 = c0_f64_fma(x0[i], ui, s0);
        s1 = c0_f64_fma(x1[i], ui, s1);
        s2 = c0_f64_fma(x2[i], ui, s2);
        s3 = c0_f64_fma(x3[i], ui, s3);
        i = i + 1ULL;
      }
#else
      while (i < n) {
        f64 ui = u[i];
        s0 = s0 + x0[i] * ui;
        s1 = s1 + x1[i] * ui;
        s2 = s2 + x2[i] * ui;
        s3 = s3 + x3[i] * ui;
        i = i + 1ULL;
      }
#endif
      Ap_cg[a] = s0 + prob->rho[f_idx[a]] * p_cg[a];
      Ap_cg[a + 1ULL] = s1 + prob->rho[f_idx[a + 1ULL]] * p_cg[a + 1ULL];
      Ap_cg[a + 2ULL] = s2 + prob->rho[f_idx[a + 2ULL]] * p_cg[a + 2ULL];
      Ap_cg[a + 3ULL] = s3 + prob->rho[f_idx[a + 3ULL]] * p_cg[a + 3ULL];
      a = a + 4ULL;
    }
    while (a < m) {
      u64 ja = f_idx[a];
      Ap_cg[a] = bwen_fast_dot(prob->X + ja * n, st->r_tmp, n) + prob->rho[ja] * p_cg[a];
      a = a + 1ULL;
    }
    if (has_grp) {
      a = 0ULL;
      while (a < m) {
        u64 ga = f_grp[a];
        if (ga == 0xFFFFFFFFFFFFFFFFULL) {
          a = a + 1ULL;
        } else {
          f64 gw = bwen_grp_weight(prob, ga);
          if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
            f64 ng_a = st->beta_tmp[ga];
            f64 inv_n = (ng_a > 0.0) ? (gw / ng_a) : 0.0;
            u64 b = a;
            if (ng_a > 0.0 && iv_is_finite(inv_n)) {
              f64 udot = 0.0;
              while (b < m && f_grp[b] == ga) {
                f64 u_b = bwen_unit_coord(st->beta[f_idx[b]], ng_a);
                udot = udot + u_b * p_cg[b];
                b = b + 1ULL;
              }
              if (b > a + 1ULL) {
                u64 c = a;
                while (c < b) {
                  f64 u_c = bwen_unit_coord(st->beta[f_idx[c]], ng_a);
                  Ap_cg[c] = Ap_cg[c] + inv_n * (p_cg[c] - udot * u_c);
                  c = c + 1ULL;
                }
              } else {
                f64 u_a = bwen_unit_coord(st->beta[f_idx[a]], ng_a);
                f64 om = (1.0 - iv_abs(u_a)) * (1.0 + iv_abs(u_a));
                Ap_cg[a] = Ap_cg[a] + inv_n * om * p_cg[a];
              }
            } else {
              while (b < m && f_grp[b] == ga) {
                b = b + 1ULL;
              }
            }
            a = b;
          } else {
            f64 sdot = 0.0;
            u64 b = a;
            while (b < m && f_grp[b] == ga) {
              f64 sg = (st->beta[f_idx[b]] > 0.0) ? 1.0 : -1.0;
              sdot = sdot + sg * p_cg[b];
              b = b + 1ULL;
            }
            f64 wdot = gw * sdot;
            u64 c = a;
            while (c < b) {
              f64 sg = (st->beta[f_idx[c]] > 0.0) ? 1.0 : -1.0;
              Ap_cg[c] = Ap_cg[c] + wdot * sg;
              c = c + 1ULL;
            }
            a = b;
          }
        }
      }
    }
    f64 pAp = bwen_fast_dot(p_cg, Ap_cg, m);
    if (!iv_is_finite(pAp) || !(pAp > 1e-30)) { break; }
    f64 alpha = rz_old / pAp;
    if (!iv_is_finite(alpha) || !(alpha > 0.0)) { break; }
    f64 r_norm2 = 0.0;
    a = 0ULL;
    while (a < m) {
      delta[a] = delta[a] + alpha * p_cg[a];
      f64 nr = r_cg[a] - alpha * Ap_cg[a];
      r_cg[a] = nr;
      r_norm2 = r_norm2 + nr * nr;
      a = a + 1ULL;
    }
    if (!iv_is_finite(r_norm2) || r_norm2 <= 1e-24 * r0_norm2) { break; }
    f64 rz_new = 0.0;
    a = 0ULL;
    while (a < m) {
      f64 za = invM[a] * r_cg[a];
      z_cg[a] = za;
      rz_new = rz_new + r_cg[a] * za;
      a = a + 1ULL;
    }
    if (!iv_is_finite(rz_new) || !(rz_new > 0.0)) { break; }
    f64 beta_cg = rz_new / rz_old;
    a = 0ULL;
    while (a < m) { p_cg[a] = z_cg[a] + beta_cg * p_cg[a]; a = a + 1ULL; }
    rz_old = rz_new;
    cg_it = cg_it + 1ULL;
  }

  f64 t_min = 1.0;
  u64 hit_a = m;
  f64 hit_val = 0.0;
  a = 0ULL;
  while (a < m) {
    u64 ja = f_idx[a];
    f64 b0 = st->beta[ja];
    f64 b1 = b0 + delta[a];
    if (!iv_is_finite(b1)) { return false; }
    f64 lo_eff = (b0 > 0.0) ? iv_max(0.0, prob->lo[ja]) : prob->lo[ja];
    f64 hi_eff = (b0 < 0.0) ? ((0.0 < prob->hi[ja]) ? 0.0 : prob->hi[ja]) : prob->hi[ja];
    if (b1 < lo_eff && b0 >= lo_eff) {
      f64 tc = (b0 - lo_eff) / (b0 - b1);
      if (tc < t_min) {
        t_min = tc;
        hit_a = a;
        hit_val = lo_eff;
      }
    } else if (b1 > hi_eff && b0 <= hi_eff) {
      f64 tc = (hi_eff - b0) / (b1 - b0);
      if (tc < t_min) {
        t_min = tc;
        hit_a = a;
        hit_val = hi_eff;
      }
    }
    a = a + 1ULL;
  }

  u32 ls = 0u;
  u32 max_ls = (hit_a < m) ? 3u : 2u;
  while (ls < max_ls) {
    u64 i = 0ULL;
    while (i < n) { st->r_tmp[i] = 0.0; i = i + 1ULL; }
    f64 pen_diff = 0.0;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 ob = st->beta[ja];
      f64 lo_eff = (ob > 0.0) ? iv_max(0.0, prob->lo[ja]) : prob->lo[ja];
      f64 hi_eff = (ob < 0.0) ? ((0.0 < prob->hi[ja]) ? 0.0 : prob->hi[ja]) : prob->hi[ja];
      f64 cj = ob;
      if (ls == 0u && hit_a < m) {
        cj = iv_clamp(ob + delta[a], lo_eff, hi_eff);
      } else {
        f64 step = (ls == max_ls - 1u) ? (0.5 * t_min) : t_min;
        cj = (a == hit_a && ls < max_ls - 1u) ? hit_val : iv_clamp(ob + step * delta[a],
                                                                    lo_eff, hi_eff);
      }
      z_cg[a] = cj;
      f64 diff = cj - ob;
      if (diff != 0.0) {
        bwen_fast_axpy(st->r_tmp, prob->X + ja * n, diff, n);
        pen_diff = pen_diff + (bwen_coord_pen(prob, ja, cj) -
                               bwen_coord_pen(prob, ja, ob));
      }
      a = a + 1ULL;
    }
    if (has_grp) {
      a = 0ULL;
      while (a < m) {
        u64 ga = f_grp[a];
        if (ga == 0xFFFFFFFFFFFFFFFFULL) {
          a = a + 1ULL;
        } else {
          f64 gw = bwen_grp_weight(prob, ga);
          f64 s_old = st->beta_tmp[ga];
          if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
            u64 b = a;
            while (b < m && f_grp[b] == ga) {
              b = b + 1ULL;
            }
            f64 n_new = bwen_sgl_cand_norm(prob, st, f_idx, z_cg, a, b);
            pen_diff = pen_diff + gw * (n_new - s_old);
            a = b;
          } else {
            f64 s_new = s_old;
            u64 b = a;
            while (b < m && f_grp[b] == ga) {
              s_new = s_new + (iv_abs(z_cg[b]) - iv_abs(st->beta[f_idx[b]]));
              b = b + 1ULL;
            }
            if (s_new < 0.0) { s_new = 0.0; }
            pen_diff = pen_diff + 0.5 * gw * (s_new - s_old) * (s_new + s_old);
            a = b;
          }
        }
      }
    }
    f64 uu = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
    f64 ru = bwen_fast_dot(st->r, st->r_tmp, n);
    f64 delta_p = 0.5 * uu - ru + pen_diff;
    if (iv_is_finite(delta_p) && delta_p < 0.0) {
      a = 0ULL;
      while (a < m) { st->beta[f_idx[a]] = z_cg[a]; a = a + 1ULL; }
      bwen_fast_axpy(st->r, st->r_tmp, -1.0, n);
      st->aa_len = 0u;
      return true;
    }
    ls = ls + 1u;
  }
  return false;
}

/* 2x4 register-blocked Gram micro-kernel: out8[r*4+c] = <X[f[a+r]], X[f[b+c]]> */
static inline void bwen_fast_gram_2x4(const f64 *X, const u64 *f_idx, u64 n,
                                      u64 a, u64 b, f64 *out8) {
  const f64 *xa0 = X + f_idx[a] * n;
  const f64 *xa1 = X + f_idx[a + 1ULL] * n;
  const f64 *xb0 = X + f_idx[b] * n;
  const f64 *xb1 = X + f_idx[b + 1ULL] * n;
  const f64 *xb2 = X + f_idx[b + 2ULL] * n;
  const f64 *xb3 = X + f_idx[b + 3ULL] * n;
  u64 i = 0ULL;
  f64 s00 = 0.0;
  f64 s01 = 0.0;
  f64 s02 = 0.0;
  f64 s03 = 0.0;
  f64 s10 = 0.0;
  f64 s11 = 0.0;
  f64 s12 = 0.0;
  f64 s13 = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 16ULL) {
    v4f64 c00 = c0_v4f64_zero();
    v4f64 c01 = c0_v4f64_zero();
    v4f64 c02 = c0_v4f64_zero();
    v4f64 c03 = c0_v4f64_zero();
    v4f64 c10 = c0_v4f64_zero();
    v4f64 c11 = c0_v4f64_zero();
    v4f64 c12 = c0_v4f64_zero();
    v4f64 c13 = c0_v4f64_zero();
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 va0 = c0_v4f64_loadu(xa0 + i);
      v4f64 va1 = c0_v4f64_loadu(xa1 + i);
      v4f64 vb0 = c0_v4f64_loadu(xb0 + i);
      c00 = c0_v4f64_fma(va0, vb0, c00);
      c10 = c0_v4f64_fma(va1, vb0, c10);
      v4f64 vb1 = c0_v4f64_loadu(xb1 + i);
      c01 = c0_v4f64_fma(va0, vb1, c01);
      c11 = c0_v4f64_fma(va1, vb1, c11);
      v4f64 vb2 = c0_v4f64_loadu(xb2 + i);
      c02 = c0_v4f64_fma(va0, vb2, c02);
      c12 = c0_v4f64_fma(va1, vb2, c12);
      v4f64 vb3 = c0_v4f64_loadu(xb3 + i);
      c03 = c0_v4f64_fma(va0, vb3, c03);
      c13 = c0_v4f64_fma(va1, vb3, c13);
      i = i + 4ULL;
    }
    s00 = c0_v4f64_hsum(c00);
    s01 = c0_v4f64_hsum(c01);
    s02 = c0_v4f64_hsum(c02);
    s03 = c0_v4f64_hsum(c03);
    s10 = c0_v4f64_hsum(c10);
    s11 = c0_v4f64_hsum(c11);
    s12 = c0_v4f64_hsum(c12);
    s13 = c0_v4f64_hsum(c13);
  }
#endif
  while (i < n) {
    f64 a0 = xa0[i];
    f64 a1 = xa1[i];
    f64 b0 = xb0[i];
    f64 b1 = xb1[i];
    f64 b2 = xb2[i];
    f64 b3 = xb3[i];
    s00 = s00 + a0 * b0;
    s10 = s10 + a1 * b0;
    s01 = s01 + a0 * b1;
    s11 = s11 + a1 * b1;
    s02 = s02 + a0 * b2;
    s12 = s12 + a1 * b2;
    s03 = s03 + a0 * b3;
    s13 = s13 + a1 * b3;
    i = i + 1ULL;
  }
  out8[0ULL] = s00;
  out8[1ULL] = s01;
  out8[2ULL] = s02;
  out8[3ULL] = s03;
  out8[4ULL] = s10;
  out8[5ULL] = s11;
  out8[6ULL] = s12;
  out8[7ULL] = s13;
}

static inline f64 bwen_face_grp_hess(const BwenProb *prob, const BwenSolveState *st,
                                     const u64 *f_idx, u64 ga, u64 a, u64 b) {
  f64 gw_a = bwen_grp_weight(prob, ga);
  if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
    f64 ng_a = st->beta_tmp[ga];
    if (ng_a > 0.0) {
      f64 inv_n = gw_a / ng_a;
      if (iv_is_finite(inv_n)) {
        f64 u_a = bwen_unit_coord(st->beta[f_idx[a]], ng_a);
        f64 u_b = bwen_unit_coord(st->beta[f_idx[b]], ng_a);
        return -(inv_n * u_a) * u_b;
      }
    }
    return 0.0;
  }
  f64 s_a = (st->beta[f_idx[a]] > 0.0) ? 1.0 : -1.0;
  f64 s_b = (st->beta[f_idx[b]] > 0.0) ? 1.0 : -1.0;
  return gw_a * s_a * s_b;
}

/* Active-face Cholesky subspace polish (4x4 blocked Gram, PCG fallback) */
BWEN_FN bool bwen_active_face_polish_res(const BwenProb *prob, BwenSolveState *st) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  bool has_grp = (prob->n_groups > 0ULL);
  u64 m = 0ULL;
  if (!has_grp) {
    u64 k = 0ULL;
    while (k < wl) {
      u64 j = st->ws_list[k];
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 bj = st->beta[j];
        if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) { m = m + 1ULL; }
      }
      k = k + 1ULL;
    }
  } else {
    u64 s = 0ULL;
    while (s < wl) {
      u64 g = st->ws_list[s];
      u32 kd = bwen_grp_kind(prob, g);
      f64 gw = bwen_grp_weight(prob, g);
      u64 g0 = bwen_grp_start(prob, g);
      u64 g1 = bwen_grp_end(prob, g);
      f64 sg_sum = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 bj = st->beta[j];
        sg_sum = sg_sum + iv_abs(bj);
        if (st->screen[j] == BWEN_SCREEN_ACTIVE && bj != 0.0 &&
            bj > prob->lo[j] && bj < prob->hi[j]) {
          m = m + 1ULL;
        }
        j = j + 1ULL;
      }
      if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
        st->beta_tmp[g] = bwen_group_l2_norm(prob, st->beta, g);
      } else {
        st->beta_tmp[g] = sg_sum;
      }
      s = s + 1ULL;
    }
  }
  if (m == 0ULL) { return false; }

  u64 max_m = 192ULL;
  if (!has_grp && n < max_m) { max_m = n; }
  u64 need = (m * m + (has_grp ? 6ULL : 5ULL) * m) * 8ULL;
  u64 work_bytes = 2ULL * n * 8ULL;
  u64 aa_off = bwen_pool_aa_off(prob, st);
  u64 aa_bytes = (st->extra_bytes > aa_off) ? (st->extra_bytes - aa_off) : 0ULL;
  f64 *buf = NULL;
  if (m <= max_m) {
    if (work_bytes >= need) { buf = st->work_2n; }
    else if (aa_bytes >= need) {
      buf = (f64 *)(st->extra_pool + aa_off);
      st->aa_len = 0u;
    }
  }
  if (buf == NULL) { return bwen_active_face_pcg_res(prob, st); }

  f64 *H = buf;
  f64 *rhs = H + m * m;
  f64 *delta = rhs + m;
  f64 *diag = delta + m;
  u64 *f_idx = (u64 *)(diag + m);
  u64 *f_grp = has_grp ? (f_idx + m) : NULL;

  u64 a = 0ULL;
  if (!has_grp) {
    u64 k = 0ULL;
    while (k < wl && a < m) {
      u64 j = st->ws_list[k];
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 bj = st->beta[j];
        if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
          f_idx[a] = j;
          a = a + 1ULL;
        }
      }
      k = k + 1ULL;
    }
  } else {
    u64 s = 0ULL;
    while (s < wl && a < m) {
      u64 g = st->ws_list[s];
      u32 kd = bwen_grp_kind(prob, g);
      f64 gw = bwen_grp_weight(prob, g);
      bool is_grp_pen = (kd == BWEN_KIND_ELITIST || kd == BWEN_KIND_GROUP_SGL);
      u64 g_tag = (is_grp_pen && gw > 0.0) ? g : 0xFFFFFFFFFFFFFFFFULL;
      u64 g0 = bwen_grp_start(prob, g);
      u64 g1 = bwen_grp_end(prob, g);
      u64 j = g0;
      while (j < g1 && a < m) {
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 bj = st->beta[j];
          if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
            f_idx[a] = j;
            f_grp[a] = g_tag;
            a = a + 1ULL;
          }
        }
        j = j + 1ULL;
      }
      s = s + 1ULL;
    }
  }

  a = 0ULL;
  while (a < m) {
    u64 ja = f_idx[a];
    const f64 *xa = prob->X + ja * n;
    f64 bj = st->beta[ja];
    f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
    f64 gw_a = 0.0;
    f64 elit_g = 0.0;
    u64 ga = has_grp ? f_grp[a] : 0xFFFFFFFFFFFFFFFFULL;
    if (ga != 0xFFFFFFFFFFFFFFFFULL) {
      gw_a = bwen_grp_weight(prob, ga);
      if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
        f64 ng_a = st->beta_tmp[ga];
        if (ng_a > 0.0) {
          f64 sgl_u = bwen_unit_coord(bj, ng_a);
          elit_g = gw_a * sgl_u;
          f64 inv_n = gw_a / ng_a;
          if (iv_is_finite(inv_n)) {
            f64 om = (1.0 - iv_abs(sgl_u)) * (1.0 + iv_abs(sgl_u));
            gw_a = inv_n * om;
          } else {
            gw_a = 0.0;
          }
        } else {
          gw_a = 0.0;
        }
      } else {
        f64 s_a = (bj > 0.0) ? 1.0 : -1.0;
        elit_g = gw_a * s_a * st->beta_tmp[ga];
      }
    }
    rhs[a] = bwen_fast_dot(xa, st->r, n) - prob->rho[ja] * bj - lam_s - elit_g;
    diag[a] = st->col_norm2[ja] + prob->rho[ja] + gw_a;
    a = a + 1ULL;
  }

  /* 4x4 blocked AVX2 Gram build (two L1-hot 2x4 tiles per 4x4 block) */
  u64 a0 = 0ULL;
  while (a0 + 4ULL <= m) {
    u64 b0 = 0ULL;
    while (b0 + 4ULL <= a0) {
      u64 h = 0ULL;
      while (h < 4ULL) {
        bwen_fast_gram_2x4(prob->X, f_idx, n, a0 + h, b0, delta);
        u64 r = 0ULL;
        while (r < 2ULL) {
          u64 ar = a0 + h + r;
          u64 ga = has_grp ? f_grp[ar] : 0xFFFFFFFFFFFFFFFFULL;
          u64 c = 0ULL;
          while (c < 4ULL) {
            u64 bc = b0 + c;
            f64 g = delta[r * 4ULL + c];
            if (ga != 0xFFFFFFFFFFFFFFFFULL && f_grp[bc] == ga) {
              g = g + bwen_face_grp_hess(prob, st, f_idx, ga, ar, bc);
            }
            H[bc * m + ar] = g;
            c = c + 1ULL;
          }
          r = r + 1ULL;
        }
        h = h + 2ULL;
      }
      b0 = b0 + 4ULL;
    }
    u64 r = 1ULL;
    while (r < 4ULL) {
      u64 ar = a0 + r;
      u64 ga = has_grp ? f_grp[ar] : 0xFFFFFFFFFFFFFFFFULL;
      const f64 *xar = prob->X + f_idx[ar] * n;
      u64 c = 0ULL;
      while (c < r) {
        u64 bc = a0 + c;
        f64 g = bwen_fast_dot(xar, prob->X + f_idx[bc] * n, n);
        if (ga != 0xFFFFFFFFFFFFFFFFULL && f_grp[bc] == ga) {
          g = g + bwen_face_grp_hess(prob, st, f_idx, ga, ar, bc);
        }
        H[bc * m + ar] = g;
        c = c + 1ULL;
      }
      r = r + 1ULL;
    }
    a0 = a0 + 4ULL;
  }
  while (a0 < m) {
    u64 ga = has_grp ? f_grp[a0] : 0xFFFFFFFFFFFFFFFFULL;
    const f64 *xa = prob->X + f_idx[a0] * n;
    u64 b = 0ULL;
    while (b < a0) {
      f64 g = bwen_fast_dot(xa, prob->X + f_idx[b] * n, n);
      if (ga != 0xFFFFFFFFFFFFFFFFULL && f_grp[b] == ga) {
        g = g + bwen_face_grp_hess(prob, st, f_idx, ga, a0, b);
      }
      H[b * m + a0] = g;
      b = b + 1ULL;
    }
    a0 = a0 + 1ULL;
  }

  bool improved = false;
  u32 max_con = (m <= 64ULL) ? 12u : 8u;
  u32 con = 0u;
  while (con < max_con && m > 0ULL) {
    if (!bwen_chol_solve_face(diag, H, rhs, delta, m)) { break; }

    f64 t_min = 1.0;
    u64 hit_a = m;
    f64 hit_val = 0.0;
    bool ok_fin = true;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 b0 = st->beta[ja];
      f64 b1 = b0 + delta[a];
      if (!iv_is_finite(b1)) {
        ok_fin = false;
        break;
      }
      f64 lo_eff = (b0 > 0.0) ? iv_max(0.0, prob->lo[ja]) : prob->lo[ja];
      f64 hi_eff = (b0 < 0.0) ? ((0.0 < prob->hi[ja]) ? 0.0 : prob->hi[ja]) : prob->hi[ja];
      if (b1 < lo_eff && b0 >= lo_eff) {
        f64 tc = (b0 - lo_eff) / (b0 - b1);
        if (tc < t_min) {
          t_min = tc;
          hit_a = a;
          hit_val = lo_eff;
        }
      } else if (b1 > hi_eff && b0 <= hi_eff) {
        f64 tc = (hi_eff - b0) / (b1 - b0);
        if (tc < t_min) {
          t_min = tc;
          hit_a = a;
          hit_val = hi_eff;
        }
      }
      a = a + 1ULL;
    }

    bool step_ok = false;
    u32 ls = 0u;
    while (ls < 2u && !step_ok) {
      f64 step = (ls == 0u && ok_fin) ? t_min : 0.5;
      u64 i = 0ULL;
      while (i < n) { st->r_tmp[i] = 0.0; i = i + 1ULL; }
      f64 pen_diff = 0.0;
      bool ls_fin = true;
      a = 0ULL;
      while (a < m) {
        u64 ja = f_idx[a];
        f64 ob = st->beta[ja];
        f64 cj = (ls == 0u && a == hit_a) ? hit_val : (ob + step * delta[a]);
        if (!iv_is_finite(cj)) {
          ls_fin = false;
          break;
        }
        cj = iv_clamp(cj, prob->lo[ja], prob->hi[ja]);
        rhs[a] = cj;
        f64 diff = cj - ob;
        if (diff != 0.0) {
          bwen_fast_axpy(st->r_tmp, prob->X + ja * n, diff, n);
          pen_diff = pen_diff + (bwen_coord_pen(prob, ja, cj) -
                                 bwen_coord_pen(prob, ja, ob));
        }
        a = a + 1ULL;
      }
      if (ls_fin && has_grp) {
        a = 0ULL;
        while (a < m) {
          u64 ga = f_grp[a];
          if (ga == 0xFFFFFFFFFFFFFFFFULL) {
            a = a + 1ULL;
          } else {
            f64 gw = bwen_grp_weight(prob, ga);
            f64 s_old = st->beta_tmp[ga];
            if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
              u64 b = a;
              while (b < m && f_grp[b] == ga) {
                b = b + 1ULL;
              }
              f64 n_new = bwen_sgl_cand_norm(prob, st, f_idx, rhs, a, b);
              pen_diff = pen_diff + gw * (n_new - s_old);
              a = b;
            } else {
              f64 s_new = s_old;
              u64 b = a;
              while (b < m && f_grp[b] == ga) {
                s_new = s_new + (iv_abs(rhs[b]) - iv_abs(st->beta[f_idx[b]]));
                b = b + 1ULL;
              }
              if (s_new < 0.0) { s_new = 0.0; }
              pen_diff = pen_diff + 0.5 * gw * (s_new - s_old) * (s_new + s_old);
              a = b;
            }
          }
        }
      }
      if (ls_fin) {
        f64 uu = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
        f64 ru = bwen_fast_dot(st->r, st->r_tmp, n);
        f64 delta_p = 0.5 * uu - ru + pen_diff;
        if (iv_is_finite(delta_p) && delta_p < 0.0) {
          if (has_grp) {
            a = 0ULL;
            while (a < m) {
              u64 ga = f_grp[a];
              if (ga == 0xFFFFFFFFFFFFFFFFULL) {
                a = a + 1ULL;
              } else {
                f64 s_old = st->beta_tmp[ga];
                if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
                  u64 b = a;
                  while (b < m && f_grp[b] == ga) {
                    b = b + 1ULL;
                  }
                  st->beta_tmp[ga] = bwen_sgl_cand_norm(prob, st, f_idx, rhs, a, b);
                  a = b;
                } else {
                  f64 s_new = s_old;
                  u64 b = a;
                  while (b < m && f_grp[b] == ga) {
                    s_new = s_new + (iv_abs(rhs[b]) - iv_abs(st->beta[f_idx[b]]));
                    b = b + 1ULL;
                  }
                  if (s_new < 0.0) { s_new = 0.0; }
                  st->beta_tmp[ga] = s_new;
                  a = b;
                }
              }
            }
          }
          a = 0ULL;
          while (a < m) { st->beta[f_idx[a]] = rhs[a]; a = a + 1ULL; }
          bwen_fast_axpy(st->r, st->r_tmp, -1.0, n);
          st->aa_len = 0u;
          step_ok = true;
          improved = true;
        }
      }
      ls = ls + 1u;
    }
    if (!step_ok || ls > 1u || hit_a >= m || m <= 1ULL || con + 1u >= max_con) { break; }
    u64 m_new = m - 1ULL;
    u64 ii = 0ULL;
    while (ii < m_new) {
      u64 isrc = (ii < hit_a) ? ii : (ii + 1ULL);
      u64 jj = ii + 1ULL;
      while (jj < m_new) {
        u64 jsrc = (jj < hit_a) ? jj : (jj + 1ULL);
        H[ii * m_new + jj] = H[isrc * m + jsrc];
        jj = jj + 1ULL;
      }
      ii = ii + 1ULL;
    }
    ii = hit_a;
    while (ii < m_new) {
      f_idx[ii] = f_idx[ii + 1ULL];
      diag[ii] = diag[ii + 1ULL];
      if (has_grp) { f_grp[ii] = f_grp[ii + 1ULL]; }
      ii = ii + 1ULL;
    }
    m = m_new;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 bj = st->beta[ja];
      f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
      f64 elit_g = 0.0;
      if (has_grp && f_grp[a] != 0xFFFFFFFFFFFFFFFFULL) {
        u64 ga = f_grp[a];
        f64 gw_a = bwen_grp_weight(prob, ga);
        if (bwen_grp_kind(prob, ga) == BWEN_KIND_GROUP_SGL) {
          f64 ng_a = st->beta_tmp[ga];
          elit_g = (ng_a > 0.0) ? (gw_a * bwen_unit_coord(bj, ng_a)) : 0.0;
        } else {
          f64 s_a = (bj > 0.0) ? 1.0 : -1.0;
          elit_g = gw_a * s_a * st->beta_tmp[ga];
        }
      }
      rhs[a] = bwen_fast_dot(prob->X + ja * n, st->r, n) - prob->rho[ja] * bj - lam_s - elit_g;
      a = a + 1ULL;
    }
    con = con + 1u;
  }
  return improved;
}

static inline f64 bwen_pzc_safe_ratio(f64 v_bd, f64 lam, f64 cur) {
  if (!iv_is_finite(v_bd) || !iv_is_finite(lam) || !iv_is_finite(cur)) { return 0.0; }
  if (!(f64_sub_hi(v_bd, lam) > 0.0)) { return cur; }
  f64 rj = (lam > 0.0 && v_bd > 0.0)
               ? f64_next_dn(f64_next_dn(f64_div_lo(lam, v_bd)))
               : 0.0;
  if (!iv_is_finite(rj)) { return 0.0; }
  return (rj < cur) ? ((rj > 0.0) ? rj : 0.0) : cur;
}

static inline f64 bwen_pzc_safe_alpha_bound(f64 dot_hi, f64 lam, f64 a_cur) {
  if (!iv_is_finite(dot_hi) || !iv_is_finite(lam) || !iv_is_finite(a_cur) || !(a_cur > 0.0)) {
    return 0.0;
  }
  f64 prod_hi = f64_mul_hi(a_cur, dot_hi);
  if (!iv_is_finite(prod_hi)) { return 0.0; }
  if (!(f64_sub_hi(prod_hi, lam) > 0.0)) { return a_cur; }
  f64 aj = (lam > 0.0 && dot_hi > 0.0)
               ? f64_next_dn(f64_next_dn(f64_div_lo(lam, dot_hi)))
               : 0.0;
  if (!iv_is_finite(aj)) { return 0.0; }
  return (aj < a_cur) ? ((aj > 0.0) ? aj : 0.0) : a_cur;
}

static inline f64 bwen_pzc_cons_aj(f64 denom, f64 eta_f, f64 lam, f64 cur) {
  f64 aj = (lam > eta_f && denom > 0.0) ? f64_next_dn((lam - eta_f) / denom) : 0.0;
  if (!iv_is_finite(aj)) { return 0.0; }
  return (aj < cur) ? ((aj > 0.0) ? aj : 0.0) : cur;
}

/* Interval-safe dual scaling factor using ||X_j||_2 bounds + exact iv_dot_f64 on boundary */
static inline f64 bwen_safe_pzc_alpha_th(const BwenProb *prob, BwenSolveState *st,
                                         const f64 *th, const f64 *v,
                                         f64 a_best, f64 tau) {
  if (!iv_is_finite(a_best) || !(a_best > 0.0) || !iv_is_finite(tau) || !(tau >= 0.0)) {
    return 0.0;
  }
  u64 n = prob->n;
  f64 k_err = 3.0 * (f64)(n + 1ULL) * iv_u();
  f64 eta_f = 4.0 * (f64)(n + 1ULL) * iv_eta();
  f64 a_safe = a_best;
  u64 ng = bwen_eff_n_groups(prob);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] == 0.0) {
          f64 vj = v[j];
          f64 err_c = k_err * st->col_norm_hi[j] * tau;
          if (!iv_is_finite(vj) || !iv_is_finite(err_c)) { return 0.0; }
          f64 denom_p = vj + err_c;
          f64 denom_n = (-vj) + err_c;
          bool trig_p = !iv_is_finite(prob->hi[j]) &&
                        (!iv_is_finite(denom_p) || a_safe * denom_p + eta_f > prob->lam_pos[j]);
          bool trig_n = !iv_is_finite(prob->lo[j]) &&
                        (!iv_is_finite(denom_n) || a_safe * denom_n + eta_f > prob->lam_neg[j]);
          if (trig_p || trig_n) {
            if (th != NULL) {
              if (!iv_dot_f64(prob->X + j * n, th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
                return 0.0;
              }
              if (trig_p) {
                a_safe = bwen_pzc_safe_alpha_bound(st->cert.tmp_hi, prob->lam_pos[j], a_safe);
              }
              if (trig_n) {
                a_safe = bwen_pzc_safe_alpha_bound(-st->cert.tmp_lo, prob->lam_neg[j], a_safe);
              }
              if (!(a_safe > 0.0)) { return 0.0; }
            } else {
              if (trig_p) { a_safe = bwen_pzc_cons_aj(denom_p, eta_f, prob->lam_pos[j], a_safe); }
              if (trig_n) { a_safe = bwen_pzc_cons_aj(denom_n, eta_f, prob->lam_neg[j], a_safe); }
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && bwen_group_is_pure(prob, g0, g1)) {
      f64 csq = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 err_j = k_err * st->col_norm_hi[j] * (a_safe * tau) + eta_f;
        f64 av = a_safe * v[j];
        f64 sp = (av + err_j) - prob->lam_pos[j];
        f64 sn = (-av + err_j) - prob->lam_neg[j];
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        csq = csq + sj * sj;
        j = j + 1ULL;
      }
      if (!iv_is_finite(csq) || c0_f64_sqrt(csq) > gw) {
        f64 alo = 0.0;
        f64 ahi = a_safe;
        u32 bi = 0u;
        while (bi < 48u) {
          f64 mid = 0.5 * (alo + ahi);
          if (mid <= alo || mid >= ahi) { break; }
          f64 msq = 0.0;
          j = g0;
          while (j < g1) {
            f64 err_j = k_err * st->col_norm_hi[j] * (mid * tau) + eta_f;
            f64 av = mid * v[j];
            f64 sp = (av + err_j) - prob->lam_pos[j];
            f64 sn = (-av + err_j) - prob->lam_neg[j];
            f64 sj = iv_max(0.0, iv_max(sp, sn));
            msq = msq + sj * sj;
            j = j + 1ULL;
          }
          if (iv_is_finite(msq) && c0_f64_sqrt(msq) <= gw) {
            alo = mid;
          } else {
            ahi = mid;
          }
          bi = bi + 1u;
        }
        a_safe = f64_next_dn(alo);
        if (!(a_safe > 0.0)) { a_safe = 0.0; }
      }
    }
    g = g + 1ULL;
  }
  return a_safe;
}

static inline f64 bwen_safe_pzc_alpha(const BwenProb *prob, BwenSolveState *st,
                                      const f64 *v, f64 a_best, f64 tau) {
  return bwen_safe_pzc_alpha_th(prob, st, NULL, v, a_best, tau);
}

/* Form st->theta = a_p * th and verify boundary columns against iv_dot_f64 rounding */
static inline f64 bwen_fill_safe_pzc_theta(const BwenProb *prob, BwenSolveState *st,
                                           const f64 *th, const f64 *v,
                                           f64 a_best, f64 tau) {
  if (th == NULL) { return 0.0; }
  u64 n = prob->n;
  f64 a_p = bwen_safe_pzc_alpha_th(prob, st, th, v, a_best, tau);
  u64 i = 0ULL;
  while (i < n) { st->theta[i] = a_p * th[i]; i = i + 1ULL; }
  if (!(a_p > 0.0)) { return a_p; }
  u64 ng = bwen_eff_n_groups(prob);
  f64 k_err = 4.0 * (f64)(n + 1ULL) * iv_u();
  f64 eta_f = 4.0 * (f64)(n + 1ULL) * iv_eta();
  u32 rt = 0u;
  while (rt < 3u) {
    f64 scale = 1.0;
    u64 g = 0ULL;
    while (g < ng && scale > 0.0) {
      u32 kd = bwen_grp_kind(prob, g);
      f64 gw = bwen_grp_weight(prob, g);
      if (kd == BWEN_KIND_BWEN || gw == 0.0) {
        u64 j = bwen_grp_start(prob, g);
        u64 g1 = bwen_grp_end(prob, g);
        while (j < g1) {
          if (prob->rho[j] == 0.0) {
            f64 vj = v[j];
            f64 ec = k_err * st->col_norm_hi[j] * tau;
            bool tp = !iv_is_finite(prob->hi[j]) &&
                      (!iv_is_finite(ec) || a_p * (vj + ec) + eta_f > prob->lam_pos[j]);
            bool tn = !iv_is_finite(prob->lo[j]) &&
                      (!iv_is_finite(ec) || a_p * (-vj + ec) + eta_f > prob->lam_neg[j]);
            if (tp || tn) {
              if (!iv_dot_f64(prob->X + j * n, st->theta, n,
                              &st->cert.tmp_lo, &st->cert.tmp_hi)) {
                scale = 0.0;
                break;
              }
              if (tp) { scale = bwen_pzc_safe_ratio(st->cert.tmp_hi, prob->lam_pos[j], scale); }
              if (tn) { scale = bwen_pzc_safe_ratio(-st->cert.tmp_lo, prob->lam_neg[j], scale); }
            }
          }
          j = j + 1ULL;
        }
      }
      g = g + 1ULL;
    }
    if (scale >= 1.0) { break; }
    a_p = (a_p * scale > 0.0) ? (a_p * scale) : 0.0;
    i = 0ULL;
    while (i < n) { st->theta[i] = a_p * th[i]; i = i + 1ULL; }
    if (a_p == 0.0) { break; }
    rt = rt + 1u;
  }
  return a_p;
}

/* Fast-path active-set Cholesky solver for small-p pure BWEN (p <= 256, !use_exact_dual) */
BWEN_FN bool bwen_small_p_solve(const BwenProb *prob, const BwenSolveCfg *cfg,
                                BwenSolveState *st, u32 pzc) {
  u64 n = prob->n;
  u64 p = prob->p;
  f64 tol_int = ((cfg->enable_screen & 2u) != 0u) ? (0.2 * cfg->tol) : (0.5 * cfg->tol);
  f64 tol_floor = (cfg->tol > 0.0) ? iv_min(1e-15, 1e-4 * cfg->tol) : 0.0;
  u64 wl = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
    f64 lj2 = st->col_norm2[j];
    f64 cj = st->v_r[j] + lj2 * base;
    f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[j], prob->lam_pos[j],
                                   prob->lam_neg[j], prob->lo[j], prob->hi[j]);
    if (nb != base || st->beta[j] != base) {
      st->ws_coord[j] = 1u;
      st->ws_list[wl] = j;
      wl = wl + 1ULL;
    } else {
      st->ws_coord[j] = 0u;
    }
    j = j + 1ULL;
  }
  if (wl == 0ULL) { return false; }
  st->ws_len = wl;

  u64 max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters;
  f64 P0 = bwen_eval_primal_fast(prob, st->beta, st->r);
  f64 D0 = bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
  f64 g0 = bwen_safe_gap(P0, D0);
  if (g0 <= tol_int) {
    f64 tau0 = c0_f64_sqrt(bwen_fast_dot(st->r, st->r, n));
    f64 a_s0 = bwen_fill_safe_pzc_theta(prob, st, st->r, st->v_r, st->alpha_tmp, tau0);
    if ((cfg->enable_screen & 2u) != 0u) {
      f64 D_s0 = (a_s0 == st->alpha_tmp)
                     ? D0
                     : bwen_eval_dual_at_alpha(prob, st->r, st->v_r, a_s0, pzc);
      f64 g_s0 = bwen_safe_gap(P0, D_s0);
      if (iv_is_finite(P0) && iv_is_finite(D_s0) && g_s0 <= 0.85 * cfg->tol) {
        st->cert.D_lo = D_s0;
        st->cert.P_hi = P0;
        st->cert.gap_hi = g_s0;
        st->cert.rad_hi = iv_pinf();
        st->cert.certified = 1ULL;
        st->cert.screened_count = 0ULL;
        st->cert.err_code = BWEN_OK;
        return true;
      }
    } else if (bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                         st->work_2n, &st->cert)) {
      return true;
    }
  }
  u32 ep = 0u;
  while (ep < 10u && st->iters < max_iters) {
    u32 max_sw = (ep == 0u) ? 4u : 2u;
    u32 sw = 0u;
    while (sw < max_sw && st->iters < max_iters) {
      f64 md = bwen_sweep_ws_res(prob, st);
      st->iters = st->iters + 1ULL;
      if (md == 0.0) { break; }
      sw = sw + 1u;
    }
    bwen_active_face_polish_res(prob, st);
    f64 P = bwen_eval_primal_fast(prob, st->beta, st->r);
    j = 0ULL;
    while (j + 4ULL <= p) {
      bwen_fast_dot4(prob->X + j * n, n, st->r, st->v_r + j);
      j = j + 4ULL;
    }
    while (j < p) { st->v_r[j] = bwen_fast_dot(prob->X + j * n, st->r, n); j = j + 1ULL; }
    f64 D = bwen_dual_from_v(prob, st->r, st->v_r, pzc, st);
    f64 gap = bwen_safe_gap(P, D);
    if (gap <= tol_int) {
      f64 tau = c0_f64_sqrt(bwen_fast_dot(st->r, st->r, n));
      f64 a_safe = bwen_fill_safe_pzc_theta(prob, st, st->r, st->v_r, st->alpha_tmp, tau);
      if ((cfg->enable_screen & 2u) != 0u) {
        f64 D_s = (a_safe == st->alpha_tmp)
                      ? D
                      : bwen_eval_dual_at_alpha(prob, st->r, st->v_r, a_safe, pzc);
        f64 gap_s = bwen_safe_gap(P, D_s);
        if (iv_is_finite(P) && iv_is_finite(D_s) && gap_s <= 0.85 * cfg->tol) {
          st->cert.D_lo = D_s;
          st->cert.P_hi = P;
          st->cert.gap_hi = gap_s;
          st->cert.rad_hi = iv_pinf();
          st->cert.certified = 1ULL;
          st->cert.screened_count = 0ULL;
          st->cert.err_code = BWEN_OK;
          return true;
        }
      } else if (bwen_check_cert_validated(prob, st->beta, st->theta, cfg->tol,
                                           st->work_2n, &st->cert)) {
        return true;
      }
      tol_int = iv_max(tol_floor, tol_int * 0.2);
    }
    bool added = false;
    j = 0ULL;
    while (j < p) {
      if (st->ws_coord[j] == 0u) {
        f64 lj2 = st->col_norm2[j];
        f64 cj = st->v_r[j] + lj2 * st->beta[j];
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[j], prob->lam_pos[j],
                                       prob->lam_neg[j], prob->lo[j], prob->hi[j]);
        if (nb != st->beta[j]) {
          st->ws_coord[j] = 1u;
          st->ws_list[wl] = j;
          wl = wl + 1ULL;
          added = true;
        }
      }
      j = j + 1ULL;
    }
    if (!added && gap > tol_int) { bwen_refresh_residual(prob, st->beta, st->r); }
    st->ws_len = wl;
    ep = ep + 1u;
  }
  j = 0ULL;
  while (j < p) { st->ws_coord[j] = 0u; j = j + 1ULL; }
  return false;
}


#endif /* LEANQBE_NUMOPT_BWEN_SOLVER_ACCEL_H */
