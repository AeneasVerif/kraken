#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_DEPTH_PSD_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_DEPTH_PSD_H

/*
 * bwen_l0_card_depth_psd.h - Standalone Stage-2 C0 Depth-Triggered Subspace SDD AM-GM PSD Lifting
 * (Upgrade 1B: OP_NODE_PSD tag 18, OP_PSD_PRUNE tag 19, OP_PSD_MC_PRUNE tag 20,
 * OP_PSD_SCREEN tag 21; R1 P1-5 rb_hi via l0c1_half_conj_hi).
 *
 * Noninvasive design: 0 bytes added to BwenL0C1State (312 B) and 0 extra work bytes when
 * L0C1_FLAG_NODE_PSD (64) is unset. Strict C0: <= 6 args/fn, 0 local arrays, 0 &local, <= 100 cols.
 */

#define L0C1_FLAG_NODE_PSD    64ULL
#define L0C1_MAX_PSD_M        512ULL
#define L0C1_OP_NODE_PSD      18ULL
#define L0C1_OP_PSD_PRUNE     19ULL
#define L0C1_OP_PSD_MC_PRUNE  20ULL
#define L0C1_OP_PSD_SCREEN    21ULL

typedef struct {
  u32 *cols;
  f64 *L;
  f64 *L_norm_hi;
  f64 *rho_eff;
  f64 *row_err;
  f64 *xty_lo;
  f64 *xty_hi;
  f64 *eta_buf;
  u64 m_cap;
  u64 active;
  u64 owner_sp;
  u64 m;
  u64 y2_ok;
  f64 y2_lo;
  u64 fix_off;
  u64 n_fix;
  u64 next_pos;
  u64 pad0;
} BwenL0C1PsdState;

static inline BwenL0C1PsdState *l0c1_get_psd(const BwenL0C1Prob *prob,
                                             const BwenL0C1State *st) {
  if ((st->flags & L0C1_FLAG_NODE_PSD) == 0ULL) { return NULL; }
  u64 off_f64 = prob->p + (((st->flags & L0C1_FLAG_OBBT) != 0ULL) ? prob->p : 0ULL);
  return (BwenL0C1PsdState *)(st->tmp_beta + off_f64);
}

static inline void l0c1_psd_pop_scope(const BwenL0C1State *st, BwenL0C1PsdState *psd) {
  if (psd != NULL && psd->active != 0ULL && st->sp < psd->owner_sp) {
    psd->active = 0ULL;
  }
}

/* 1. Exact 8-byte-aligned extra workspace tail when L0C1_FLAG_NODE_PSD is set */
BWEN_FN u64 l0c1_psd_extra_bytes(u64 n, u64 p) {
  u64 hdr = l0c1_align8((u64)sizeof(BwenL0C1PsdState));
  u64 mc = (n < L0C1_MAX_PSD_M) ? n : L0C1_MAX_PSD_M;
  if (p < mc) { mc = p; }
  if (mc < 2ULL) { return hdr; }
  u64 sz = hdr;
  sz = sz + l0c1_align8(mc * 4ULL);
  sz = sz + mc * mc * 8ULL;
  sz = sz + 6ULL * mc * 8ULL;
  return sz;
}

/* 2. Initialize BwenL0C1PsdState and carve its 8 backing arrays from workspace tail */
BWEN_FN void l0c1_psd_init(u8 *tail, u64 n, u64 p) {
  BwenL0C1PsdState *psd = (BwenL0C1PsdState *)tail;
  psd->cols = NULL;
  psd->L = NULL;
  psd->L_norm_hi = NULL;
  psd->rho_eff = NULL;
  psd->row_err = NULL;
  psd->xty_lo = NULL;
  psd->xty_hi = NULL;
  psd->eta_buf = NULL;
  psd->m_cap = 0ULL;
  psd->active = 0ULL;
  psd->owner_sp = 0ULL;
  psd->m = 0ULL;
  psd->y2_ok = 0ULL;
  psd->y2_lo = 0.0;
  psd->fix_off = 0ULL;
  psd->n_fix = 0ULL;
  psd->next_pos = 0ULL;
  psd->pad0 = 0ULL;
  u64 mc = (n < L0C1_MAX_PSD_M) ? n : L0C1_MAX_PSD_M;
  if (p < mc) { mc = p; }
  if (mc >= 2ULL) {
    u64 off = l0c1_align8((u64)sizeof(BwenL0C1PsdState));
    psd->m_cap = mc;
    psd->cols = (u32 *)(tail + off); off = off + l0c1_align8(mc * 4ULL);
    psd->L = (f64 *)(tail + off); off = off + mc * mc * 8ULL;
    psd->L_norm_hi = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->rho_eff = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->row_err = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->xty_lo = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->xty_hi = (f64 *)(tail + off); off = off + mc * 8ULL;
    psd->eta_buf = (f64 *)(tail + off);
  }
}

/* 3. Outward-rounded 1D conjugate with lifted ridge rho_eff (R1 P1-5 via l0c1_half_conj_hi) */
BWEN_FN f64 l0c1_coord_conj_hi_rho(const BwenL0C1Prob *prob, u64 j, f64 rho_eff,
                                   f64 v_lo, f64 v_hi) {
  if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi) ||
      !iv_is_finite(rho_eff) || !(rho_eff >= 0.0)) {
    return iv_pinf();
  }
  f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j];
  f64 lj = prob->lo[j]; f64 hj = prob->hi[j];
  bool has_pos = (hj >= 0.0);
  bool has_neg = (lj <= 0.0);
  f64 psi_pos = iv_ninf();
  f64 psi_neg = iv_ninf();
  if (has_pos) {
    f64 a_pos = (lj > 0.0) ? lj : 0.0;
    psi_pos = l0c1_half_conj_hi(f64_sub_hi(v_hi, lp), rho_eff, a_pos, hj);
    if (!iv_is_finite(psi_pos)) { return iv_pinf(); }
  }
  if (has_neg) {
    f64 a_neg = (hj < 0.0) ? -hj : 0.0;
    psi_neg = l0c1_half_conj_hi(f64_sub_hi(-v_lo, ln), rho_eff, a_neg, -lj);
    if (!iv_is_finite(psi_neg)) { return iv_pinf(); }
  }
  if (has_pos && has_neg) { return iv_max(psi_pos, psi_neg); }
  return has_pos ? psi_pos : psi_neg;
}

/* 4a. 1-pass outward-rounded SDD AM-GM residual check: rho_eff[a] = rho + B_diag - row_err >= 0 */
BWEN_FN bool l0c1_psd_check_sdd(const BwenL0C1Prob *prob, BwenL0C1State *st,
                                BwenL0C1PsdState *psd, f64 m_coeff, f64 m_eta) {
  u64 n = prob->n;
  u64 m = psd->m;
  u64 a = 0ULL;
  while (a < m) {
    u64 ca = (u64)psd->cols[a];
    const f64 *xa = prob->X + ca * n;
    const f64 *la = psd->L + a * m;
    f64 nc_ga = f64_mul_hi(st->n_coeff_hi, st->col_norm_hi[ca]);
    f64 mc_la = f64_mul_hi(m_coeff, psd->L_norm_hi[a]);
    u64 b = a;
    while (b < m) {
      u64 cb = (u64)psd->cols[b];
      f64 g_err = f64_add_hi(f64_mul_hi(nc_ga, st->col_norm_hi[cb]), st->eta_n);
      if (!iv_dot_norm_f64(xa, prob->X + cb * n, n, g_err,
                           &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
      }
      f64 g_lo = st->cert.tmp_lo; f64 g_hi = st->cert.tmp_hi;
      f64 m_err = f64_add_hi(f64_mul_hi(mc_la, psd->L_norm_hi[b]), m_eta);
      if (!iv_dot_norm_f64(la, psd->L + b * m, a + 1ULL, m_err,
                           &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
      }
      f64 m_lo = st->cert.tmp_lo; f64 m_hi = st->cert.tmp_hi;
      f64 b_ab = (a == b) ? psd->rho_eff[a] : 0.0;
      f64 d_lo = f64_sub_lo(f64_sub_lo(g_lo, b_ab), m_hi);
      f64 d_hi = f64_sub_hi(f64_sub_hi(g_hi, b_ab), m_lo);
      f64 e_ab = iv_max(iv_abs(d_lo), iv_abs(d_hi));
      if (!iv_is_finite(e_ab)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
      psd->row_err[a] = f64_add_hi(psd->row_err[a], e_ab);
      if (b > a) { psd->row_err[b] = f64_add_hi(psd->row_err[b], e_ab); }
      b = b + 1ULL;
    }
    a = a + 1ULL;
  }
  a = 0ULL;
  while (a < m) {
    u64 ca = (u64)psd->cols[a];
    f64 r_eff = f64_sub_lo(f64_add_lo(prob->rho[ca], psd->rho_eff[a]), psd->row_err[a]);
    if (!iv_is_finite(r_eff) || !(r_eff >= 0.0)) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    psd->rho_eff[a] = r_eff;
    a = a + 1ULL;
  }
  return true;
}

/* 4b. Verify OP_NODE_PSD (tag 18): parse subspace S, B_diag, L and certify SDD AM-GM split */
BWEN_FN bool l0c1_step_node_psd(const BwenL0C1Prob *prob, const u64 *cert_w,
                                u64 clen_w, BwenL0C1State *st, BwenL0C1PsdState *psd) {
  u64 pos = st->cur_pos;
  u64 n = prob->n; u64 p = prob->p;
  if (psd == NULL || (st->flags & L0C1_FLAG_NODE_PSD) == 0ULL ||
      psd->active != 0ULL || st->sp == 0ULL || st->tile_cnt != 0ULL ||
      psd->m_cap < 2ULL) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 m = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (top[j] != L0C1_FIXED0) {
      if (m >= psd->m_cap) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
      psd->cols[m] = (u32)j;
      m = m + 1ULL;
    }
    j = j + 1ULL;
  }
  if (m < 2ULL || m > n || m > L0C1_MAX_PSD_M) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 tri = (m * (m + 1ULL)) / 2ULL;
  if (pos + m + tri > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  if (psd->y2_ok == 0ULL) {
    if (!iv_norm2_sq_f64(prob->y, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
    }
    psd->y2_lo = st->cert.tmp_lo;
    psd->y2_ok = 1ULL;
  }
  u64 a = 0ULL;
  while (a < m) {
    u64 col = (u64)psd->cols[a];
    const f64 *xc = prob->X + col * n;
    if (st->col_norm_ok[col] == 0u) {
      if (!iv_norm2_sq_f64(xc, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
        st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
      }
      f64 cn_hi = f64_sqrt_hi(st->cert.tmp_hi);
      if (!iv_is_finite(cn_hi)) { st->cert.err_code = L0C1_ERR_BAD_PROB; return false; }
      st->col_norm_hi[col] = cn_hi;
      st->col_norm_ok[col] = 1u;
    }
    if (!iv_dot_f64(xc, prob->y, n, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_BAD_PROB; return false;
    }
    psd->xty_lo[a] = st->cert.tmp_lo;
    psd->xty_hi[a] = st->cert.tmp_hi;
    f64 bd = c0_bits_to_f64(cert_w[pos + a]);
    if (!iv_is_finite(bd)) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    psd->rho_eff[a] = bd;
    psd->row_err[a] = 0.0;
    a = a + 1ULL;
  }
  pos = pos + m;
  a = 0ULL;
  while (a < m) {
    f64 *la = psd->L + a * m;
    u64 b = 0ULL;
    while (b <= a) {
      f64 v = c0_bits_to_f64(cert_w[pos]); pos = pos + 1ULL;
      if (!iv_is_finite(v)) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
      la[b] = v;
      b = b + 1ULL;
    }
    while (b < m) { la[b] = 0.0; b = b + 1ULL; }
    if (!iv_norm2_sq_f64(la, a + 1ULL, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    f64 ln_hi = f64_sqrt_hi(st->cert.tmp_hi);
    if (!iv_is_finite(ln_hi)) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
    psd->L_norm_hi[a] = ln_hi;
    a = a + 1ULL;
  }
  f64 mf = (f64)m;
  f64 m_nu = f64_mul_hi(mf, iv_u());
  f64 m_den = f64_sub_lo(1.0, m_nu);
  if (!iv_is_finite(m_den) || !(m_den > 0.0)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  f64 m_coeff = f64_div_hi(m_nu, m_den);
  f64 m_eta = f64_div_hi(f64_mul_hi(mf, iv_eta()), m_den);
  if (!iv_is_finite(m_coeff) || !iv_is_finite(m_eta)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  psd->m = m;
  if (!l0c1_psd_check_sdd(prob, st, psd, m_coeff, m_eta)) { return false; }
  psd->active = 1ULL;
  psd->owner_sp = st->sp;
  st->cur_pos = pos;
  return true;
}

/* 5. Fill st->cj_buf & SCR_FIT/SCR_MU for OP_PSD_PRUNE (19), MC_PRUNE (20), SCREEN (21) */
BWEN_FN bool l0c1_psd_fill_cj(const BwenL0C1Prob *prob, const u64 *cert_w, u64 clen_w,
                              u64 tag, BwenL0C1State *st, BwenL0C1PsdState *psd) {
  u64 pos = st->cur_pos;
  u64 p = prob->p;
  bool is_mc = (tag == L0C1_OP_PSD_MC_PRUNE);
  bool is_scr = (tag == L0C1_OP_PSD_SCREEN);
  if (psd == NULL || (st->flags & L0C1_FLAG_NODE_PSD) == 0ULL ||
      st->sp == 0ULL || st->pool_len != st->pool_M ||
      psd->active == 0ULL || st->sp < psd->owner_sp) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  u64 m = psd->m;
  u64 hdr_w = is_scr ? 3ULL : (is_mc ? 2ULL : 1ULL);
  if (pos + hdr_w > clen_w) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  f64 mu = c0_bits_to_f64(cert_w[pos]);
  u64 T = (is_mc || is_scr) ? cert_w[pos + 1ULL] : 1ULL;
  u64 n_fix = is_scr ? cert_w[pos + 2ULL] : 0ULL;
  pos = pos + hdr_w;
  bool has_w = (is_mc || is_scr);
  u64 w_cnt = has_w ? T : 0ULL;
  if (!iv_is_finite(mu) || !(mu >= 0.0) || T == 0ULL || T > L0C1_TILE_B ||
      (is_scr && (n_fix == 0ULL || n_fix > 2ULL * p)) ||
      pos + w_cnt + n_fix + T * m > clen_w) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  const u8 *top = st->stack_assign + (st->sp - 1ULL) * st->stride;
  u64 ai = 0ULL;
  u64 jj = 0ULL;
  while (jj < p) {
    if (ai < m && (u64)psd->cols[ai] == jj) {
      ai = ai + 1ULL;
    } else if (top[jj] != L0C1_FIXED0) {
      st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
    }
    st->cj_buf[jj] = 0.0;
    jj = jj + 1ULL;
  }
  if (ai != m) { st->cert.err_code = L0C1_ERR_BAD_CERT; return false; }
  const u64 *w_ints = has_w ? (cert_w + pos) : NULL;
  const u64 *eta_w = cert_w + pos + w_cnt + n_fix;
  f64 mf = (f64)m;
  f64 m_nu = f64_mul_hi(mf, iv_u());
  f64 m_den = f64_sub_lo(1.0, m_nu);
  if (!iv_is_finite(m_den) || !(m_den > 0.0)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  f64 m_coeff = f64_div_hi(m_nu, m_den);
  f64 m_eta = f64_div_hi(f64_mul_hi(mf, iv_eta()), m_den);
  if (!iv_is_finite(m_coeff) || !iv_is_finite(m_eta)) {
    st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
  }
  f64 w_scale = c0_bits_to_f64(L0C1_WEIGHT_SCALE_BITS);
  f64 bar_fit = 0.0;
  u64 m_sum = 0ULL;
  u64 t = 0ULL;
  while (t < T) {
    f64 wt = 1.0;
    if (has_w) {
      u64 mt = w_ints[t];
      if (mt == 0ULL || mt > L0C1_WEIGHT_ONE || L0C1_WEIGHT_ONE - m_sum < mt) {
        st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
      }
      m_sum = m_sum + mt;
      wt = (f64)mt * w_scale;
    }
    const u64 *src_e = eta_w + t * m;
    u64 k = 0ULL;
    while (k < m) {
      f64 ek = c0_bits_to_f64(src_e[k]);
      if (!iv_is_finite(ek)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
      psd->eta_buf[k] = ek;
      k = k + 1ULL;
    }
    if (!iv_norm2_sq_f64(psd->eta_buf, m, &st->cert.tmp_lo, &st->cert.tmp_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    f64 e2_hi = st->cert.tmp_hi;
    f64 fit_t = f64_sub_lo(f64_mul_lo(0.5, psd->y2_lo), f64_mul_hi(0.5, e2_hi));
    f64 ct_hi = f64_mul_hi(m_coeff, f64_sqrt_hi(e2_hi));
    if (!iv_is_finite(fit_t) || !iv_is_finite(ct_hi)) {
      st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
    }
    bar_fit = has_w ? f64_add_lo(bar_fit, f64_mul_lo(wt, fit_t)) : fit_t;
    if (!iv_is_finite(bar_fit)) { st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false; }
    u64 a = 0ULL;
    while (a < m) {
      u64 ca = (u64)psd->cols[a];
      if (top[ca] != L0C1_FIXED0) {
        f64 err = f64_add_hi(f64_mul_hi(psd->L_norm_hi[a], ct_hi), m_eta);
        if (!iv_dot_norm_f64(psd->L + a * m, psd->eta_buf, a + 1ULL, err,
                             &st->cert.tmp_lo, &st->cert.tmp_hi)) {
          st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
        }
        f64 a_lo = f64_sub_lo(psd->xty_lo[a], st->cert.tmp_hi);
        f64 a_hi = f64_sub_hi(psd->xty_hi[a], st->cert.tmp_lo);
        f64 cj_t = l0c1_coord_conj_hi_rho(prob, ca, psd->rho_eff[a], a_lo, a_hi);
        if (!iv_is_finite(cj_t)) { st->cert.err_code = L0C1_ERR_DUAL_INFEAS; return false; }
        st->cj_buf[ca] = has_w ? f64_add_hi(st->cj_buf[ca], f64_mul_hi(wt, cj_t)) : cj_t;
        if (!iv_is_finite(st->cj_buf[ca])) {
          st->cert.err_code = L0C1_ERR_DUAL_NONFIN; return false;
        }
      }
      a = a + 1ULL;
    }
    t = t + 1ULL;
  }
  if (has_w && m_sum != L0C1_WEIGHT_ONE) {
    st->cert.err_code = L0C1_ERR_BAD_CERT; return false;
  }
  st->tile_f64[L0C1_TF_SCR_FIT] = bar_fit;
  st->tile_f64[L0C1_TF_SCR_MU] = mu;
  psd->fix_off = pos + w_cnt;
  psd->n_fix = n_fix;
  psd->next_pos = pos + w_cnt + n_fix + T * m;
  return true;
}

/* 6. Finish OP_PSD_PRUNE (19) or OP_PSD_MC_PRUNE (20): gap check, min_D_lo, pop stack */
BWEN_FN bool l0c1_psd_finish_prune(f64 tol, BwenL0C1State *st, BwenL0C1PsdState *psd) {
  f64 d_lo = st->cert.D_lo;
  if (!(st->tile_f64[L0C1_TF_SCR_GAP] <= tol)) {
    st->cert.err_code = L0C1_ERR_GAP_ABOVE_TOL; return false;
  }
  if (st->leaves_checked == 0ULL || d_lo < st->min_D_lo) { st->min_D_lo = d_lo; }
  st->leaves_checked = st->leaves_checked + 1ULL;
  st->sp = st->sp - 1ULL;
  l0c1_psd_pop_scope(st, psd);
  return true;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_DEPTH_PSD_H */
