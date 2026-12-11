#ifndef LEANQBE_NUMOPT_BWEN_SOLVER_ACCEL_H
#define LEANQBE_NUMOPT_BWEN_SOLVER_ACCEL_H

/* Fast-tier acceleration helpers (Cholesky, Celer dual extrap, WS-AA, persistent Gram). */

/* In-place small SPD Cholesky solve A * x = b (m <= BWEN_AA_MAX_M) */
BWEN_FN bool bwen_chol_solve(f64 *A, f64 *b, f64 *x, u64 m) {
  u64 i = 0ULL;
  while (i < m) {
    u64 j = 0ULL;
    while (j <= i) {
      f64 sum = A[i * m + j];
      u64 k = 0ULL;
      while (k < j) {
        sum = sum - A[i * m + k] * A[j * m + k];
        k = k + 1ULL;
      }
      if (i == j) {
        if (!iv_is_finite(sum) || !(sum > 1e-30)) {
          return false;
        }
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
    while (k < i) {
      sum = sum - A[i * m + k] * x[k];
      k = k + 1ULL;
    }
    x[i] = sum / A[i * m + i];
    if (!iv_is_finite(x[i])) {
      return false;
    }
    i = i + 1ULL;
  }
  i = m;
  while (i > 0ULL) {
    i = i - 1ULL;
    f64 sum = x[i];
    u64 k = i + 1ULL;
    while (k < m) {
      sum = sum - A[k * m + i] * x[k];
      k = k + 1ULL;
    }
    x[i] = sum / A[i * m + i];
    if (!iv_is_finite(x[i])) {
      return false;
    }
  }
  return true;
}

/* Fast RN-even conjugate helpers for single-pass outer gap evaluation */
BWEN_FN f64 bwen_half_conj_rn(f64 c, f64 rj, f64 a, f64 b) {
  if (b == 0.0) {
    return 0.0;
  }
  if (rj == 0.0) {
    if (!iv_is_finite(b)) {
      if (c > 0.0) {
        return iv_pinf();
      }
      return (a == 0.0) ? 0.0 : c * a;
    }
    if (c >= 0.0) {
      return c * b;
    }
    return (a == 0.0) ? 0.0 : c * a;
  }
  if (c <= rj * a) {
    return (a == 0.0) ? 0.0 : (c * a - 0.5 * rj * a * a);
  }
  if (iv_is_finite(b) && c >= rj * b) {
    return c * b - 0.5 * rj * b * b;
  }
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
  if (hp && hn) {
    return iv_max(pp, pn);
  }
  return hp ? pp : pn;
}

/* Classify problem structure once at start of bwen_solve_core:
 *   bit 0: pure_zero_conj (Omega* == 0 on dual domain)
 *   bit 1: has_zero_lam_unb (unbounded zero-lambda NNLS-style coords)
 *   bit 2: has_hybrid_grp (Tier-2 Elitist/Group/SGL with rho>0 or finite box) */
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
      if (kd == BWEN_KIND_ELITIST && gw > 0.0) {
        pzc = false;
      }
      if (!bwen_group_is_pure(prob, g0, g1)) {
        hybrid_grp = true;
      }
    }
    g = g + 1ULL;
  }
  u32 mask = 0u;
  if (pzc) {
    mask = mask | 1u;
  }
  if (zero_lam_unb) {
    mask = mask | 2u;
  }
  if (hybrid_grp) {
    mask = mask | 4u;
  }
  return mask;
}

/* Single-pass RN-even dual scaling & evaluation from precomputed v, y^T th, ||th||^2 */
BWEN_FN f64 bwen_dual_from_v_stats(const BwenProb *prob, const f64 *v,
                                   f64 yt, f64 tt, u32 pzc,
                                   BwenSolveState *st) {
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
            if (aj < alpha) {
              alpha = aj;
            }
          }
          if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
            f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : (prob->lam_neg[j] / (-vj));
            if (aj < alpha) {
              alpha = aj;
            }
          }
        }
        j = j + 1ULL;
      }
    } else if (kd == BWEN_KIND_GROUP_SGL && bwen_group_is_pure(prob, g0, g1)) {
      f64 sq = 0.0;
      bool any_lam = false;
      u64 j = g0;
      while (j < g1) {
        if (prob->lam_pos[j] > 0.0 || prob->lam_neg[j] > 0.0) {
          any_lam = true;
        }
        f64 sp = v[j] - prob->lam_pos[j];
        f64 sn = -v[j] - prob->lam_neg[j];
        f64 sj = iv_max(0.0, iv_max(sp, sn));
        sq = sq + sj * sj;
        j = j + 1ULL;
      }
      f64 sn_val = c0_f64_sqrt(sq);
      if (sn_val > gw) {
        if (!any_lam) {
          f64 ag = gw / sn_val;
          if (ag < alpha) {
            alpha = ag;
          }
        } else {
          f64 csq = 0.0;
          j = g0;
          while (j < g1) {
            f64 av = alpha * v[j];
            f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                        -av - prob->lam_neg[j]));
            csq = csq + sj * sj;
            j = j + 1ULL;
          }
          if (c0_f64_sqrt(csq) > gw) {
            f64 alo = gw / sn_val;
            f64 ahi = alpha;
            u32 bi = 0u;
            while (bi < 46u) {
              f64 mid = 0.5 * (alo + ahi);
              f64 msq = 0.0;
              j = g0;
              while (j < g1) {
                f64 av = mid * v[j];
                f64 sj = iv_max(0.0, iv_max(av - prob->lam_pos[j],
                                            -av - prob->lam_neg[j]));
                msq = msq + sj * sj;
                j = j + 1ULL;
              }
              if (c0_f64_sqrt(msq) <= gw) {
                alo = mid;
              } else {
                ahi = mid;
              }
              bi = bi + 1u;
            }
            alpha = alo;
          }
        }
      }
    }
    g = g + 1ULL;
  }

  if (!(alpha > 0.0)) {
    alpha = 0.0;
  }
  if (pzc != 0u && tt > 0.0) {
    f64 a_opt = yt / tt;
    if (a_opt < 0.0) {
      alpha = 0.0;
    } else if (a_opt < alpha) {
      alpha = a_opt;
    }
  }
  st->alpha_tmp = alpha;
  f64 df = alpha * yt - 0.5 * alpha * alpha * tt;
  if (pzc != 0u) {
    return df;
  }

  f64 om = 0.0;
  g = 0ULL;
  while (g < ng) {
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    if (kd == BWEN_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        f64 cj = bwen_coord_conj_rn(prob, j, alpha * v[j]);
        if (!iv_is_finite(cj)) {
          return iv_ninf();
        }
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
        if (sj > mv) {
          mv = sj;
        }
        j = j + 1ULL;
      }
      om = om + (mv * mv) / (2.0 * gw);
    }
    g = g + 1ULL;
  }
  return df - om;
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
  if (dk == 0u || st->extra_pool == NULL) {
    return;
  }
  f64 *r_hist = (f64 *)(st->extra_pool + bwen_pool_dual_off(p) + n * 8ULL);
  u32 cap = dk + 1u;
  if (st->r_hist_len >= cap) {
    u32 s = 0u;
    while (s + 1u < cap) {
      f64 *dst = r_hist + (u64)s * n;
      const f64 *src = r_hist + (u64)(s + 1u) * n;
      u64 i = 0ULL;
      while (i < n) {
        dst[i] = src[i];
        i = i + 1ULL;
      }
      s = s + 1u;
    }
    st->r_hist_len = cap - 1u;
  }
  f64 *dst = r_hist + (u64)st->r_hist_len * n;
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = st->r[i];
    i = i + 1ULL;
  }
  st->r_hist_len = st->r_hist_len + 1u;
}

/* Celer dual extrapolation: solve (U^T U + reg*I) z = 1 -> theta_ext = sum c_k r_k */
BWEN_FN bool bwen_build_dual_extrap(BwenSolveState *st, u64 n, u64 p) {
  if (st->dual_k_cap == 0u || st->r_hist_len < 3u || st->aa_mat == NULL) {
    return false;
  }
  u64 k = (u64)(st->r_hist_len - 1u);
  if (k > (u64)st->dual_k_cap) {
    k = (u64)st->dual_k_cap;
  }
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
      while (i < n) {
        s = s + (ra1[i] - ra0[i]) * (rb1[i] - rb0[i]);
        i = i + 1ULL;
      }
      M[a * k + b] = s;
      M[b * k + a] = s;
      b = b + 1ULL;
    }
    tr = tr + M[a * k + a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(tr) || !(tr > 0.0)) {
    return false;
  }
  f64 reg = 1e-11 * (tr / (f64)k) + 1e-18;
  a = 0ULL;
  while (a < k) {
    M[a * k + a] = M[a * k + a] + reg;
    a = a + 1ULL;
  }
  if (!bwen_chol_solve(M, rhs, z, k)) {
    return false;
  }
  f64 zsum = 0.0;
  a = 0ULL;
  while (a < k) {
    zsum = zsum + z[a];
    a = a + 1ULL;
  }
  if (!iv_is_finite(zsum) || iv_abs(zsum) < 1e-14) {
    return false;
  }
  u64 i = 0ULL;
  while (i < n) {
    theta_ext[i] = 0.0;
    i = i + 1ULL;
  }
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
  if (prob->rho[j] > 0.0 && b != 0.0) {
    pen = pen + 0.5 * prob->rho[j] * b * b;
  }
  return pen;
}

/* Solve compact Anderson system and write unprojected candidate to cand[0..d-1] */
BWEN_FN bool bwen_ws_aa_solve_cand(const BwenProb *prob, BwenSolveState *st,
                                   u64 d) {
  if (st->aa_len < 2u || d == 0ULL || st->aa_mat == NULL) {
    return false;
  }
  u64 m = (u64)(st->aa_len - 1u);
  if (m > (u64)st->aa_cap) {
    m = (u64)st->aa_cap;
  }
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
    while (k < d) {
      ra = ra + (ga1[k] - ga0[k]) * g_last[k];
      k = k + 1ULL;
    }
    rhs[a] = ra;
    u64 b = 0ULL;
    while (b <= a) {
      const f64 *gb0 = aa_g + b * d;
      const f64 *gb1 = aa_g + (b + 1ULL) * d;
      f64 hab = 0.0;
      k = 0ULL;
      while (k < d) {
        hab = hab + (ga1[k] - ga0[k]) * (gb1[k] - gb0[k]);
        k = k + 1ULL;
      }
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
  while (a < m) {
    H[a * m + a] = H[a * m + a] + reg;
    a = a + 1ULL;
  }
  if (!bwen_chol_solve(H, rhs, gam, m)) {
    st->aa_len = 0u;
    return false;
  }

  bool ws_idx = (prob->n_groups == 0ULL && st->ws_list != NULL);
  u64 k = 0ULL;
  if (ws_idx) {
    while (k < d) {
      cand[k] = st->beta[st->ws_list[k]];
      k = k + 1ULL;
    }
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
  if (!bwen_ws_aa_solve_cand(prob, st, d)) {
    return false;
  }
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
  while (t < act_len) {
    cand_grad[t] = grad_act[t];
    t = t + 1ULL;
  }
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
    while (k < d) {
      st->beta[st->ws_list[k]] = cand[k];
      k = k + 1ULL;
    }
    t = 0ULL;
    while (t < act_len) {
      grad_act[t] = cand_grad[t];
      t = t + 1ULL;
    }
    return true;
  }
  st->aa_len = 0u;
  return false;
}

/* Compact Working-Set-ONLY Primal Anderson safeguarded step (residual space) */
BWEN_FN bool bwen_ws_aa_step(const BwenProb *prob, BwenSolveState *st, u64 d) {
  if (!bwen_ws_aa_solve_cand(prob, st, d)) {
    return false;
  }
  u64 n = prob->n;
  u64 base = bwen_pool_aa_off(prob, st);
  u64 mp1 = (u64)st->aa_cap + 1ULL;
  f64 *aa_prev = (f64 *)(st->extra_pool + base) + 2ULL * mp1 * d;
  f64 *cand = aa_prev + d;
  bool ws_idx = (prob->n_groups == 0ULL && st->ws_list != NULL);

  u64 i = 0ULL;
  while (i < n) {
    st->r_tmp[i] = st->r[i];
    i = i + 1ULL;
  }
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
      if (diff != 0.0) {
        bwen_fast_axpy(st->r_tmp, prob->X + j * n, -diff, n);
      }
      aa_prev[k] = st->beta[j];
      k = k + 1ULL;
    }
    k = 0ULL;
    while (k < d) {
      st->beta[st->ws_list[k]] = cand[k];
      k = k + 1ULL;
    }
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
        if (diff != 0.0) {
          bwen_fast_axpy(st->r_tmp, prob->X + j * n, -diff, n);
        }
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
    while (i < n) {
      st->r[i] = st->r_tmp[i];
      i = i + 1ULL;
    }
    return true;
  }
  if (ws_idx) {
    k = 0ULL;
    while (k < d) {
      st->beta[st->ws_list[k]] = aa_prev[k];
      k = k + 1ULL;
    }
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
        if (oc > max_obj_chg) {
          max_obj_chg = oc;
        }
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
      if (d > md) {
        md = d;
      }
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
    if (d > md) {
      md = d;
    }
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
  f64 a = 1.0;
  f64 yt = bwen_fast_dot(prob->y, th, n);
  f64 tt = bwen_fast_dot(th, th, n);

  if (prob->n_groups == 0ULL) {
    u64 s = 0ULL;
    while (s < wl) {
      u64 j = st->ws_list[s];
      f64 vj = bwen_fast_dot(prob->X + j * n, th, n);
      st->beta_tmp[s] = vj;
      if (prob->rho[j] == 0.0) {
        if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
          f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
          if (aj < a) {
            a = aj;
          }
        }
        if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
          f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
          if (aj < a) {
            a = aj;
          }
        }
      }
      s = s + 1ULL;
    }
    if (!(a > 0.0)) {
      a = 0.0;
    }
    if (pzc != 0u && tt > 0.0) {
      f64 ao = yt / tt;
      if (ao < 0.0) {
        a = 0.0;
      } else if (ao < a) {
        a = ao;
      }
    }
    f64 df = a * yt - 0.5 * a * a * tt;
    if (pzc != 0u) {
      return (P > df) ? (P - df) : 0.0;
    }
    f64 om = 0.0;
    s = 0ULL;
    while (s < wl) {
      f64 cj = bwen_coord_conj_rn(prob, st->ws_list[s], a * st->beta_tmp[s]);
      if (!iv_is_finite(cj)) {
        return iv_pinf();
      }
      om = om + cj;
      s = s + 1ULL;
    }
    f64 D = df - om;
    return (P > D) ? (P - D) : 0.0;
  }

  /* Grouped working-set dual */
  u64 s = 0ULL;
  while (s < wl) {
    u64 g = st->ws_list[s];
    u64 g0 = bwen_grp_start(prob, g);
    u64 g1 = bwen_grp_end(prob, g);
    u32 kd = bwen_grp_kind(prob, g);
    f64 gw = bwen_grp_weight(prob, g);
    f64 sq = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 vj = bwen_fast_dot(prob->X + j * n, th, n);
      st->beta_tmp[j] = vj;
      if (kd == BWEN_KIND_BWEN || gw == 0.0) {
        if (prob->rho[j] == 0.0) {
          if (!iv_is_finite(prob->hi[j]) && vj > prob->lam_pos[j]) {
            f64 aj = (prob->lam_pos[j] == 0.0) ? 0.0 : prob->lam_pos[j] / vj;
            if (aj < a) {
              a = aj;
            }
          }
          if (!iv_is_finite(prob->lo[j]) && -vj > prob->lam_neg[j]) {
            f64 aj = (prob->lam_neg[j] == 0.0) ? 0.0 : prob->lam_neg[j] / (-vj);
            if (aj < a) {
              a = aj;
            }
          }
        }
      } else if (kd == BWEN_KIND_GROUP_SGL) {
        f64 sj = iv_max(0.0, iv_max(vj - prob->lam_pos[j],
                                    -vj - prob->lam_neg[j]));
        sq = sq + sj * sj;
      }
      j = j + 1ULL;
    }
    if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
      f64 sn = c0_f64_sqrt(sq);
      if (sn > gw && sn > 0.0) {
        f64 ag = gw / sn;
        if (ag < a) {
          a = ag;
        }
      }
    }
    s = s + 1ULL;
  }
  if (!(a > 0.0)) {
    a = 0.0;
  }
  if (pzc != 0u && tt > 0.0) {
    f64 ao = yt / tt;
    if (ao < 0.0) {
      a = 0.0;
    } else if (ao < a) {
      a = ao;
    }
  }
  f64 df = a * yt - 0.5 * a * a * tt;
  if (pzc != 0u) {
    return (P > df) ? (P - df) : 0.0;
  }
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
        if (!iv_is_finite(cj)) {
          return iv_pinf();
        }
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
        if (sj > mv) {
          mv = sj;
        }
        j = j + 1ULL;
      }
      om = om + (mv * mv) / (2.0 * gw);
    }
    s = s + 1ULL;
  }
  f64 D = df - om;
  return (P > D) ? (P - D) : 0.0;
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
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          any_unscr = true;
        }
        f64 base = iv_clamp(0.0, prob->lo[j], prob->hi[j]);
        if (st->beta[j] != base) {
          is_act = true;
        }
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
    } else if (in_ws[u] == 0u) {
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
              if (sj > vl) {
                vl = sj;
              }
            }
            j = j + 1ULL;
          }
        }
      }
      viol[u] = vl;
      if (vl > 0.0) {
        n_cand = n_cand + 1ULL;
        if (vl > max_v) {
          max_v = vl;
        }
      }
    } else {
      viol[u] = 0.0;
    }
    u = u + 1ULL;
  }

  /* Prune inactive non-violating coords on outer > 0 to keep working set tight */
  if (outer > 0ULL && pure_bwen && n_act > 0ULL) {
    u = 0ULL;
    while (u < n_units) {
      f64 base = iv_clamp(0.0, prob->lo[u], prob->hi[u]);
      if (in_ws[u] != 0u && st->beta[u] == base) {
        f64 lj2 = st->col_norm2[u];
        f64 cj = st->v_r[u] + lj2 * base;
        f64 nb = bwen_scalar_prox_step(cj, lj2 + prob->rho[u],
                                       prob->lam_pos[u], prob->lam_neg[u],
                                       prob->lo[u], prob->hi[u]);
        if (nb == base) {
          in_ws[u] = 0u;
        }
      }
      u = u + 1ULL;
    }
  }

  u64 k_add = pure_bwen ? ((n_act > 32ULL) ? n_act : 32ULL)
                        : ((n_act > 16ULL) ? n_act : 16ULL);
  if (outer == 0ULL) {
    u64 init_k = pure_bwen ? ((prob->n / 4ULL > 48ULL) ? prob->n / 4ULL : 48ULL)
                           : ((ng / 10ULL > 24ULL) ? ng / 10ULL : 24ULL);
    if (pure_bwen && prob->n >= 4ULL * p && p <= BWEN_COV_MAX_CAP) {
      init_k = (p < 16ULL) ? p : 16ULL;
    } else if (init_k > 128ULL && pure_bwen) {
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
          if (viol[u] >= mid) {
            cnt = cnt + 1ULL;
          }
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
  if (!iv_is_finite(global_gap) || !iv_is_finite(a_best)) {
    return false;
  }
  u64 n = prob->n;
  u64 p = prob->p;
  u64 ng = bwen_eff_n_groups(prob);
  f64 pad = 1e-12 * iv_max(1.0, iv_abs(P));
  f64 rad = c0_f64_sqrt(2.0 * (global_gap + pad)) * 1.002 + 1e-12;
  if (!iv_is_finite(rad)) {
    return false;
  }
  bool changed_r = false;

  if (prob->n_groups == 0ULL) {
    u64 j = 0ULL;
    while (j < p) {
      if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
        f64 lj = prob->lo[j];
        f64 hj = prob->hi[j];
        if (lj == hj && lj == 0.0) {
          st->screen[j] = BWEN_SCREEN_ZERO;
        } else if (lj <= 0.0 && 0.0 <= hj) {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          if ((vj + d < prob->lam_pos[j] || hj <= 0.0) &&
              (vj - d > -prob->lam_neg[j] || lj >= 0.0)) {
            st->screen[j] = BWEN_SCREEN_ZERO;
            if (st->beta[j] != 0.0) {
              bwen_fast_axpy(st->r, prob->X + j * n, st->beta[j], n);
              st->beta[j] = 0.0;
              changed_r = true;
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
    if (kd == BWEN_KIND_GROUP_SGL && gw > 0.0) {
      f64 gsq = 0.0;
      bool ok0 = true;
      u64 j = g0;
      while (j < g1) {
        if (prob->rho[j] != 0.0 || prob->lo[j] > 0.0 || prob->hi[j] < 0.0) {
          ok0 = false;
        }
        if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
          f64 vj = a_best * v_best[j];
          f64 d = st->col_norm_hi[j] * rad;
          f64 sj = iv_max(0.0, iv_max((vj + d) - prob->lam_pos[j],
                                      -(vj - d) - prob->lam_neg[j]));
          gsq = gsq + sj * sj;
        }
        j = j + 1ULL;
      }
      if (ok0 && c0_f64_sqrt(gsq) < gw) {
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
      }
    } else if (kd == BWEN_KIND_ELITIST && gw > 0.0 && bwen_group_is_pure(prob, g0, g1)) {
      f64 mg_lo = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 vj = a_best * v_best[j];
        f64 d = st->col_norm_hi[j] * rad;
        f64 lb = iv_max(0.0, iv_max((vj - d) - prob->lam_pos[j],
                                    -(vj + d) - prob->lam_neg[j]));
        if (lb > mg_lo) {
          mg_lo = lb;
        }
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

/* Cholesky solve with upper-triangle restore & jitter fallback (1e-14, 1e-10, 1e-7) */
BWEN_FN bool bwen_chol_solve_face(const BwenProb *prob, const BwenSolveState *st,
                                  f64 *H, f64 *rhs, f64 *delta, u64 m) {
  const u64 *f_idx = (const u64 *)(delta + m);
  f64 tr = 0.0;
  u64 a = 0ULL;
  while (a < m) {
    u64 ja = f_idx[a];
    tr = tr + st->col_norm2[ja] + prob->rho[ja];
    a = a + 1ULL;
  }
  f64 avg_d = (m > 0ULL) ? (tr / (f64)m) : 1.0;
  if (!iv_is_finite(avg_d) || !(avg_d > 0.0)) {
    avg_d = 1.0;
  }
  u32 att = 0u;
  while (att < 3u) {
    f64 eps = (att == 0u) ? 1e-14 : ((att == 1u) ? 1e-10 : 1e-7);
    f64 reg = eps * avg_d + eps;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      if (att > 0u) {
        u64 b = 0ULL;
        while (b < a) {
          H[a * m + b] = H[b * m + a];
          b = b + 1ULL;
        }
      }
      H[a * m + a] = st->col_norm2[ja] + prob->rho[ja] + reg;
      a = a + 1ULL;
    }
    if (bwen_chol_solve(H, rhs, delta, m)) {
      return true;
    }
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
      if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
        m = m + 1ULL;
      }
    }
    k = k + 1ULL;
  }
  if (m == 0ULL || m > max_m) {
    return false;
  }

  u64 need = (m * m + 3ULL * m) * 8ULL;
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
  u64 *f_idx = (u64 *)(delta + m);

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
    u64 b = 0ULL;
    while (b < a) {
      u64 sb = (u64)act_slot[f_idx[b]];
      f64 g = G_act[sa * cov_cap + sb];
      H[a * m + b] = g;
      H[b * m + a] = g;
      b = b + 1ULL;
    }
    a = a + 1ULL;
  }

  if (!bwen_chol_solve_face(prob, st, H, rhs, delta, m)) {
    return false;
  }

  u32 ls = 0u;
  while (ls < 2u) {
    f64 step = (ls == 0u) ? 1.0 : 0.5;
    u64 t = 0ULL;
    while (t < act_len) {
      cand_grad[t] = grad_act[t];
      t = t + 1ULL;
    }
    f64 pen_diff = 0.0;
    bool ok_fin = true;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 ob = st->beta[ja];
      f64 cj = ob + step * delta[a];
      if (!iv_is_finite(cj)) {
        ok_fin = false;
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
    if (ok_fin) {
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
        while (a < m) {
          st->beta[f_idx[a]] = rhs[a];
          a = a + 1ULL;
        }
        t = 0ULL;
        while (t < act_len) {
          grad_act[t] = cand_grad[t];
          t = t + 1ULL;
        }
        st->aa_len = 0u;
        return true;
      }
    }
    ls = ls + 1u;
  }
  return false;
}

/* Active-face Cholesky subspace polish in residual space (exact monotone safeguard) */
BWEN_FN bool bwen_active_face_polish_res(const BwenProb *prob, BwenSolveState *st) {
  u64 n = prob->n;
  u64 wl = st->ws_len;
  u64 max_m = (n < 160ULL) ? n : 160ULL;
  u64 m = 0ULL;
  u64 k = 0ULL;
  while (k < wl) {
    u64 j = st->ws_list[k];
    if (st->screen[j] == BWEN_SCREEN_ACTIVE) {
      f64 bj = st->beta[j];
      if (bj != 0.0 && bj > prob->lo[j] && bj < prob->hi[j]) {
        m = m + 1ULL;
      }
    }
    k = k + 1ULL;
  }
  if (m == 0ULL || m > max_m) {
    return false;
  }

  u64 need = (m * m + 3ULL * m) * 8ULL;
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
  u64 *f_idx = (u64 *)(delta + m);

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
    const f64 *xa = prob->X + ja * n;
    f64 bj = st->beta[ja];
    f64 lam_s = (bj > 0.0) ? prob->lam_pos[ja] : (-prob->lam_neg[ja]);
    rhs[a] = bwen_fast_dot(xa, st->r, n) - prob->rho[ja] * bj - lam_s;
    u64 b = 0ULL;
    while (b < a) {
      f64 g = bwen_fast_dot(xa, prob->X + f_idx[b] * n, n);
      H[a * m + b] = g;
      H[b * m + a] = g;
      b = b + 1ULL;
    }
    a = a + 1ULL;
  }

  if (!bwen_chol_solve_face(prob, st, H, rhs, delta, m)) {
    return false;
  }

  u32 ls = 0u;
  while (ls < 2u) {
    f64 step = (ls == 0u) ? 1.0 : 0.5;
    u64 i = 0ULL;
    while (i < n) {
      st->r_tmp[i] = 0.0;
      i = i + 1ULL;
    }
    f64 pen_diff = 0.0;
    bool ok_fin = true;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 ob = st->beta[ja];
      f64 cj = ob + step * delta[a];
      if (!iv_is_finite(cj)) {
        ok_fin = false;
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
    if (ok_fin) {
      f64 uu = bwen_fast_dot(st->r_tmp, st->r_tmp, n);
      f64 ru = bwen_fast_dot(st->r, st->r_tmp, n);
      f64 delta_p = 0.5 * uu - ru + pen_diff;
      if (iv_is_finite(delta_p) && delta_p < 0.0) {
        a = 0ULL;
        while (a < m) {
          st->beta[f_idx[a]] = rhs[a];
          a = a + 1ULL;
        }
        bwen_fast_axpy(st->r, st->r_tmp, -1.0, n);
        st->aa_len = 0u;
        return true;
      }
    }
    ls = ls + 1u;
  }
  return false;
}


#endif /* LEANQBE_NUMOPT_BWEN_SOLVER_ACCEL_H */
