#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_F32_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_F32_H
/*
 * bwen_l0_card_fast_f32.h - Strict-C0 Stage-1 f32-storage (BWF1) exact L0-Card
 * (Ext 1), Rashomon Top-M (Ext 3), COMP_DISTINCT, & MinEffectFeas Branch-and-Bound
 * solver using verified c0_v4f64_loadu_f32 (vcvtps2pd ymm, [mem_128]) + vfmadd231pd
 * widening kernels and standard L0C1 proof-tree emission for exact f64 Stage-2
 * certification under bwenL0CardCheckerImg / bwenL0CardCheckerAvx512Img.
 *
 * Halves X storage (48 MB -> 24 MB on OpenSpecy p=2000) to fit Zen 3/Genoa L3.
 * Strict LeanQbe C0: <= 6 args/fn, 0 recursion, 0 malloc, 0 for, 0 &local,
 * 0 local arrays, 0 scalar f32 loads/casts (0 cvtss2sd), braced if/while, <= 100 cols.
 */
#include "iv64.h"
#define L0F32_BWF1_MAGIC          0x31465742ULL /* "BWF1" little-endian */
#define L0F32_BWF1_VER            1ULL
#define L0F32_BWF1_HDR_BYTES      64ULL
#define L0F32_BWF1_FLAG_SCALE     1ULL
#define L0F32_CFG_HDR_BYTES       56ULL
#define L0F32_OUT_HDR_BYTES       64ULL
#define L0F_MAX_DIM             1048576ULL
#define L0F_MAX_P               16384ULL
#define L0F_MAX_K               64ULL
#define L0F_MAX_M               64ULL
#define L0F_MAX_WS              64ULL
#define L0F_MAX_TREE            65536ULL
#define L0F_MAX_FIX             262144ULL
#define L0F_DEFN           200000ULL
#define L0F32_FLAG_SCREEN 1ULL
#define L0F32_FLAG_EXACT_K 2ULL
#define L0F32_FLAG_REL_TOL 4ULL
#define L0F32_FLAG_COMP_DISTINCT 32ULL
#define L0F32_FLAG_EMIT_L0C1 128ULL
#define L0F32_FLAG_MIN_EFFECT 256ULL
#define L0F_UND 0u
#define L0F_FX0 1u
#define L0F_FX1 2u
#define L0F_K_OPEN 0u
#define L0F_K_PRUNED 1u
#define L0F_K_CLOSED_LEAF 2u
#define L0F_K_INFEAS 3u
#define L0F_K_BRANCH 4u
#define L0F_C1_MAGIC 0x3143304CULL
#define L0F_C1_VER 1ULL
#define L0F_C1_FLAG_EXACT_K 1ULL
#define L0F_C1_FLAG_COMP_DIST 2ULL
#define L0F_C1_FLAG_MIN_EFF 4ULL
#define L0F_OP_SPARSE_BETA 1ULL
#define L0F_OP_BRANCH 2ULL
#define L0F_OP_INFEAS 6ULL
#define L0F_OP_COLLAPSE0 7ULL
#define L0F_OP_COLLAPSE1 8ULL
#define L0F_OP_DUAL_PRUNE 9ULL
#define L0F_OP_CLOSE_LEAF 10ULL
#define L0F_OP_SCREEN 11ULL
#define L0F_QEPS 2.0e-7
typedef struct {
  u64 n; u64 p; u64 n_groups; u64 n_pad;
  const f32 *X32;
  const f64 *y; const f64 *lam_pos; const f64 *lam_neg;
  const f64 *rho; const f64 *lo; const f64 *hi;
} L0fProb;
typedef struct {
  f64 D_lo; f64 mu_hint;
  u32 parent; u32 bvar;
  u16 depth; u8 bval; u8 k1; u32 pad0;
} L0fNode;
typedef struct {
  u32 child0; u32 child1; u32 theta_slot; u32 bvar;
  u8 kind; u8 collapse_op; u16 pad0;
} L0fMeta;
typedef struct {
  const L0fProb *prob; const f64 *lam0; const u32 *comp_id;
  f64 tol; f64 tol_abs; f64 delta_min;
  u64 max_nodes; u64 flags; u64 k_cap; u64 pool_m; u64 n_comps;
  u64 p_stride; u64 n_pad;
  f64 y2; f64 n_coeff_hi; f64 f32_coeff_hi; f64 eta_n;
  f64 best_phi; f64 cut_phi; f64 min_D_lo;
  u64 plen; u64 n_exp;
  f64 *bbest; f64 *pphi; u64 *pnnz; u32 *psupp; f64 *pvals;
  f64 *lam0_buf; f64 *y_pad; f64 *r_pad; f64 *th_pad;
  f64 *cn2; f64 *cn_hi; f64 *xty; f64 *xtr;
  f64 *cj_buf; f64 *g_scores; f64 *cl_g; f64 *bcand;
  u32 *surv; u64 p_surv;
  u8 *r_asn; u8 *c_asn; u8 *in_act;
  u32 *ws_idx; f64 *ws_bw; f64 *ws_grad; f64 *G_ws; f64 *qp_rhs;
  u32 *cs1; f64 *cv1; u32 *cs2; f64 *cv2;
  u32 *tmp4_idx; f64 *tmp4; f64 *top_heap;
  L0fNode *tree; u64 tree_cap; u64 tree_len;
  u32 *heap_id; f64 *heap_key; u64 heap_len;
  u32 *fix_vars; u64 fix_cap; u64 fix_len; u32 *path_buf;
  u64 em_on; u8 *c1_ptr; u64 c1_cap; u64 c1_len;
  L0fMeta *em_m; f64 *em_th; u64 em_tcap; u64 em_tlen;
  u32 *em_dfs; u64 em_dcap;
  u32 rscr_theta; u32 rscr_off; u32 rscr_len; u32 tmp_u32;
  f64 ev_D_lo; f64 ev_mu; f64 ev_z_sum; u64 ev_pr; u32 ev_bv; u32 pad_ev;
  f64 tmp_a; f64 tmp_b;
} L0fSt;
static inline u64 l0f_align8(u64 x) { return (x + 7ULL) & ~7ULL; }
static inline u32 l0f_rd_u32(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  return ((const u32 *)(p + off))[0];
#else
  u32 v = 0u;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}
static inline u64 l0f_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  return ((const u64 *)(p + off))[0];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}
static inline void l0f_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  ((u64 *)(p + off))[0] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}
static inline f64 l0f_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(l0f_rd_u64(p, off));
}
static inline void l0f_wr_f64(u8 *p, u64 off, f64 v) {
  l0f_wr_u64(p, off, c0_f64_to_bits(v));
}
/* 1. Fused vcvtps2pd ymm, [mem_128] + vfmadd231pd kernels (0 cvtss2sd) */
BWEN_FN f64 l0f_dot(const f32 *x32, const f64 *v, u64 n_pad) {
  v4f64 a0 = c0_v4f64_zero(); v4f64 a1 = c0_v4f64_zero();
  u64 i = 0ULL; u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(x32 + i), c0_v4f64_loadu(v + i), a0);
    a1 = c0_v4f64_fma(c0_v4f64_loadu_f32(x32 + i + 4ULL), c0_v4f64_loadu(v + i + 4ULL), a1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(x32 + i), c0_v4f64_loadu(v + i), a0);
    i = i + 4ULL;
  }
  return c0_v4f64_hsum(c0_v4f64_add(a0, a1));
}
BWEN_FN void l0f_dot4_idx(const f32 *X32, const u32 *idx4, const f64 *v,
                            u64 n_pad, f64 *out4) {
  const f32 *x0 = X32 + (u64)idx4[0] * n_pad;
  const f32 *x1 = X32 + (u64)idx4[1] * n_pad;
  const f32 *x2 = X32 + (u64)idx4[2] * n_pad;
  const f32 *x3 = X32 + (u64)idx4[3] * n_pad;
  v4f64 a0 = c0_v4f64_zero(); v4f64 a1 = c0_v4f64_zero();
  v4f64 a2 = c0_v4f64_zero(); v4f64 a3 = c0_v4f64_zero();
  u64 i = 0ULL;
  while (i < n_pad) {
    v4f64 vv = c0_v4f64_loadu(v + i);
    a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(x0 + i), vv, a0);
    a1 = c0_v4f64_fma(c0_v4f64_loadu_f32(x1 + i), vv, a1);
    a2 = c0_v4f64_fma(c0_v4f64_loadu_f32(x2 + i), vv, a2);
    a3 = c0_v4f64_fma(c0_v4f64_loadu_f32(x3 + i), vv, a3);
    i = i + 4ULL;
  }
  out4[0] = c0_v4f64_hsum(a0); out4[1] = c0_v4f64_hsum(a1);
  out4[2] = c0_v4f64_hsum(a2); out4[3] = c0_v4f64_hsum(a3);
}
BWEN_FN f64 l0f_dot_col_col(const f32 *xa, const f32 *xb, u64 n_pad) {
  v4f64 a0 = c0_v4f64_zero(); v4f64 a1 = c0_v4f64_zero();
  u64 i = 0ULL; u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(xa + i), c0_v4f64_loadu_f32(xb + i), a0);
    a1 = c0_v4f64_fma(c0_v4f64_loadu_f32(xa + i + 4ULL),
                      c0_v4f64_loadu_f32(xb + i + 4ULL), a1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(xa + i), c0_v4f64_loadu_f32(xb + i), a0);
    i = i + 4ULL;
  }
  return c0_v4f64_hsum(c0_v4f64_add(a0, a1));
}
BWEN_FN void l0f_norm2_xty(const f32 *x32, const f64 *y_pad, u64 n_pad,
                             f64 *n2_out, f64 *xty_out) {
  v4f64 vn0 = c0_v4f64_zero(); v4f64 vn1 = c0_v4f64_zero();
  v4f64 vd0 = c0_v4f64_zero(); v4f64 vd1 = c0_v4f64_zero();
  u64 i = 0ULL; u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    v4f64 x0 = c0_v4f64_loadu_f32(x32 + i);
    vn0 = c0_v4f64_fma(x0, x0, vn0);
    vd0 = c0_v4f64_fma(x0, c0_v4f64_loadu(y_pad + i), vd0);
    v4f64 x1 = c0_v4f64_loadu_f32(x32 + i + 4ULL);
    vn1 = c0_v4f64_fma(x1, x1, vn1);
    vd1 = c0_v4f64_fma(x1, c0_v4f64_loadu(y_pad + i + 4ULL), vd1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    v4f64 x0 = c0_v4f64_loadu_f32(x32 + i);
    vn0 = c0_v4f64_fma(x0, x0, vn0);
    vd0 = c0_v4f64_fma(x0, c0_v4f64_loadu(y_pad + i), vd0);
    i = i + 4ULL;
  }
  n2_out[0] = c0_v4f64_hsum(c0_v4f64_add(vn0, vn1));
  xty_out[0] = c0_v4f64_hsum(c0_v4f64_add(vd0, vd1));
}
BWEN_FN void l0f_axpy(f64 *r_pad, const f32 *x32, f64 alpha, u64 n_pad) {
  v4f64 va = c0_v4f64_splat(alpha);
  u64 i = 0ULL; u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    c0_v4f64_storeu(r_pad + i,
      c0_v4f64_fma(va, c0_v4f64_loadu_f32(x32 + i), c0_v4f64_loadu(r_pad + i)));
    c0_v4f64_storeu(r_pad + i + 4ULL,
      c0_v4f64_fma(va, c0_v4f64_loadu_f32(x32 + i + 4ULL), c0_v4f64_loadu(r_pad + i + 4ULL)));
    i = i + 8ULL;
  }
  while (i < n_pad) {
    c0_v4f64_storeu(r_pad + i,
      c0_v4f64_fma(va, c0_v4f64_loadu_f32(x32 + i), c0_v4f64_loadu(r_pad + i)));
    i = i + 4ULL;
  }
}
BWEN_FN f64 l0f_dot_f64(const f64 *a, const f64 *b, u64 n_pad) {
  v4f64 a0 = c0_v4f64_zero(); v4f64 a1 = c0_v4f64_zero();
  u64 i = 0ULL; u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    a0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), a0);
    a1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL), c0_v4f64_loadu(b + i + 4ULL), a1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    a0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), a0);
    i = i + 4ULL;
  }
  return c0_v4f64_hsum(c0_v4f64_add(a0, a1));
}
/* 2. BWF1 Wire Format Sizing, Parsing, & Scratch Allocation */
BWEN_FN u64 bwen_l0_card_f32_prob_bytes(u64 n, u64 p, u64 ng, u64 flags) {
  if (n == 0ULL || p == 0ULL || ng != 0ULL || n > L0F_MAX_DIM ||
      p > L0F_MAX_P || flags != 0ULL) {
    return 0ULL;
  }
  u64 n_pad = (n + 3ULL) & ~3ULL;
  return L0F32_BWF1_HDR_BYTES + l0f_align8(n_pad * p * 4ULL) + n * 8ULL + p * 40ULL;
}
BWEN_FN bool l0f_parse_bwf1(const u8 *buf, u64 blen, L0fProb *prob) {
  if (buf == NULL || prob == NULL || blen < L0F32_BWF1_HDR_BYTES ||
      (((u64)buf | blen) & 7ULL) != 0ULL) { return false; }
  if (l0f_rd_u64(buf, 0ULL) != L0F32_BWF1_MAGIC ||
      l0f_rd_u64(buf, 8ULL) != L0F32_BWF1_VER) { return false; }
  u64 n = l0f_rd_u64(buf, 16ULL); u64 p = l0f_rd_u64(buf, 24ULL);
  u64 ng = l0f_rd_u64(buf, 32ULL); u64 n_pad = l0f_rd_u64(buf, 40ULL);
  u64 flags = l0f_rd_u64(buf, 48ULL); u64 total = l0f_rd_u64(buf, 56ULL);
  if (ng != 0ULL || flags != 0ULL || n_pad != ((n + 3ULL) & ~3ULL)) { return false; }
  u64 expect = bwen_l0_card_f32_prob_bytes(n, p, ng, flags);
  if (expect == 0ULL || total != expect || blen != expect) { return false; }
  u64 off = L0F32_BWF1_HDR_BYTES;
  const f32 *x32 = (const f32 *)(buf + off);
  if (n_pad > n) {
    u64 j = 0ULL;
    while (j < p) {
      u64 i = n;
      while (i < n_pad) {
        if ((l0f_rd_u32(buf, off + (j * n_pad + i) * 4ULL) & 0x7FFFFFFFu) != 0u) {
          return false;
        }
        i = i + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  prob->n = n; prob->p = p; prob->n_groups = 0ULL; prob->n_pad = n_pad;
  prob->X32 = x32; off = off + l0f_align8(n_pad * p * 4ULL);
  prob->y = (const f64 *)(buf + off); off = off + n * 8ULL;
  prob->lam_pos = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->lam_neg = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->rho = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->lo = (const f64 *)(buf + off); off = off + p * 8ULL;
  prob->hi = (const f64 *)(buf + off);
  return true;
}
BWEN_FN u64 bwen_l0_card_f32_work_bytes(u64 n, u64 p, u64 k_cap, u64 pool_m) {
  if (n == 0ULL || p == 0ULL || n > L0F_MAX_DIM || p > L0F_MAX_P ||
      k_cap == 0ULL || k_cap > p || k_cap > L0F_MAX_K ||
      pool_m == 0ULL || pool_m > L0F_MAX_M) { return 0ULL; }
  u64 n_pad = (n + 3ULL) & ~3ULL; u64 ps = l0f_align8(p);
  u64 sz = L0F32_OUT_HDR_BYTES + p * 8ULL + pool_m * 16ULL +
    l0f_align8(pool_m * k_cap * 4ULL) + pool_m * k_cap * 8ULL +
    l0f_align8((u64)sizeof(L0fProb)) + l0f_align8((u64)sizeof(L0fSt)) +
    3ULL * n_pad * 8ULL + 9ULL * p * 8ULL + l0f_align8(p * 4ULL) + 3ULL * ps +
    l0f_align8(L0F_MAX_WS * 4ULL) + 3ULL * L0F_MAX_WS * 8ULL +
    L0F_MAX_WS * L0F_MAX_WS * 8ULL +
    2ULL * l0f_align8((L0F_MAX_K + 4ULL) * 4ULL) + 2ULL * (L0F_MAX_K + 4ULL) * 8ULL +
    64ULL + (L0F_MAX_K + 4ULL) * 8ULL +
    L0F_MAX_TREE * l0f_align8((u64)sizeof(L0fNode)) +
    l0f_align8(L0F_MAX_TREE * 4ULL) + L0F_MAX_TREE * 8ULL +
    l0f_align8(L0F_MAX_FIX * 4ULL) + l0f_align8(L0F_MAX_TREE * 4ULL);
  return sz;
}
/* 3. Outward-Rounded Coordinate Conjugate, Primal Upper, & Pool Manager */
BWEN_FN f64 l0f_half_conj_hi(f64 v_hi, f64 lam, f64 rho, f64 cap) {
  if (!iv_is_finite(v_hi) || !iv_is_finite(lam) || !iv_is_finite(rho) ||
      !(lam >= 0.0) || !(rho >= 0.0) || !(cap >= 0.0)) { return iv_pinf(); }
  f64 g_hi = f64_sub_hi(v_hi, lam);
  if (!iv_is_finite(g_hi)) { return iv_pinf(); }
  if (!(g_hi > 0.0) || cap == 0.0) { return 0.0; }
  if (rho == 0.0) { return iv_is_finite(cap) ? f64_mul_hi(cap, g_hi) : iv_pinf(); }
  if (!iv_is_finite(cap) || g_hi <= f64_mul_lo(rho, cap)) {
    return f64_div_hi(f64_mul_hi(g_hi, g_hi), f64_mul_lo(2.0, rho));
  }
  return f64_sub_hi(f64_mul_hi(cap, g_hi),
                    f64_mul_lo(0.5, f64_mul_lo(rho, f64_mul_lo(cap, cap))));
}
BWEN_FN f64 l0f_coord_conj_hi(const L0fProb *prob, u64 j, f64 v_lo, f64 v_hi) {
  f64 lo_j = prob->lo[j]; f64 hi_j = prob->hi[j];
  f64 lp = prob->lam_pos[j]; f64 ln = prob->lam_neg[j]; f64 rho = prob->rho[j];
  f64 pos = (hi_j > 0.0) ? l0f_half_conj_hi(v_hi, lp, rho, hi_j) : 0.0;
  f64 neg = (lo_j < 0.0) ? l0f_half_conj_hi(-v_lo, ln, rho, -lo_j) : 0.0;
  f64 mx = (pos > neg) ? pos : neg;
  if (lo_j > 0.0) {
    f64 base = f64_sub_hi(f64_mul_hi(lo_j, f64_sub_hi(v_hi, lp)),
                          f64_mul_lo(0.5, f64_mul_lo(rho, f64_mul_lo(lo_j, lo_j))));
    if (base > mx) { mx = base; }
  }
  if (hi_j < 0.0) {
    f64 ah = -hi_j;
    f64 base = f64_sub_hi(f64_mul_hi(ah, f64_sub_hi(-v_lo, ln)),
                          f64_mul_lo(0.5, f64_mul_lo(rho, f64_mul_lo(ah, ah))));
    if (base > mx) { mx = base; }
  }
  return mx;
}
BWEN_FN f64 l0f_fast_psi(const L0fProb *prob, u64 j, f64 g) {
  f64 rho = prob->rho[j]; f64 best = 0.0;
  if (prob->hi[j] > 0.0) {
    f64 gp = g - prob->lam_pos[j];
    if (gp > 0.0) {
      f64 cap = prob->hi[j];
      f64 val = (rho > 0.0 && (!iv_is_finite(cap) || gp <= rho * cap))
        ? (0.5 * gp * gp / rho) : (cap * gp - 0.5 * rho * cap * cap);
      if (val > best) { best = val; }
    }
  }
  if (prob->lo[j] < 0.0) {
    f64 gn = -g - prob->lam_neg[j];
    if (gn > 0.0) {
      f64 cap = -prob->lo[j];
      f64 val = (rho > 0.0 && (!iv_is_finite(cap) || gn <= rho * cap))
        ? (0.5 * gn * gn / rho) : (cap * gn - 0.5 * rho * cap * cap);
      if (val > best) { best = val; }
    }
  }
  return best;
}
BWEN_FN bool l0f_comp_conflict(const L0fSt *st, const u32 *supp, u64 m, u32 cand) {
  if ((st->flags & L0F32_FLAG_COMP_DISTINCT) == 0ULL || st->comp_id == NULL) { return false; }
  u32 cid = st->comp_id[cand]; u64 k = 0ULL;
  while (k < m) { if (st->comp_id[supp[k]] == cid) { return true; } k = k + 1ULL; }
  return false;
}
BWEN_FN bool l0f_sparse_primal_upper(L0fSt *st, const u32 *supp,
                                       const f64 *vals, u64 m, f64 *out_p_hi) {
  const L0fProb *prob = st->prob; u64 n_pad = st->n_pad;
  bool exact_k = (st->flags & L0F32_FLAG_EXACT_K) != 0ULL;
  bool min_eff = (st->flags & L0F32_FLAG_MIN_EFFECT) != 0ULL && st->delta_min > 0.0;
  if (m > st->k_cap || (exact_k && m != st->k_cap)) { return false; }
  u64 i = 0ULL;
  while (i < n_pad) { st->r_pad[i] = st->y_pad[i]; i = i + 1ULL; }
  f64 pen_hi = 0.0; f64 delta_r = 0.0; u64 k = 0ULL;
  while (k < m) {
    u64 j = (u64)supp[k]; f64 bv = vals[k];
    if (j >= prob->p || !iv_is_finite(bv) || bv == 0.0) { return false; }
    if (bv < prob->lo[j] || bv > prob->hi[j]) { return false; }
    if (min_eff && iv_abs(bv) < st->delta_min) { return false; }
    u64 q = 0ULL;
    while (q < k) {
      if (supp[q] == supp[k]) { return false; }
      if ((st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL &&
          st->comp_id != NULL && st->comp_id[supp[q]] == st->comp_id[j]) { return false; }
      q = q + 1ULL;
    }
    l0f_axpy(st->r_pad, prob->X32 + j * n_pad, -bv, n_pad);
    f64 l1 = (bv > 0.0) ? f64_mul_hi(prob->lam_pos[j], bv)
                        : f64_mul_hi(prob->lam_neg[j], -bv);
    f64 l2 = f64_mul_hi(0.5, f64_mul_hi(prob->rho[j], f64_mul_hi(bv, bv)));
    pen_hi = f64_add_hi(pen_hi, f64_add_hi(st->lam0[j], f64_add_hi(l1, l2)));
    delta_r = f64_add_hi(delta_r,
      f64_mul_hi(L0F_QEPS, f64_mul_hi(st->cn_hi[j], iv_abs(bv))));
    k = k + 1ULL;
  }
  f64 r2 = l0f_dot_f64(st->r_pad, st->r_pad, n_pad);
  if (!iv_is_finite(r2) || r2 < 0.0) { return false; }
  f64 r_norm_hi = f64_sqrt_hi(f64_add_hi(
    f64_mul_hi(f64_add_hi(1.0, f64_mul_hi(2.0, st->n_coeff_hi)), r2), st->eta_n));
  f64 r_tot_hi = f64_add_hi(r_norm_hi, f64_add_hi(delta_r, 1e-12));
  f64 tot_hi = f64_add_hi(f64_mul_hi(0.5, f64_mul_hi(r_tot_hi, r_tot_hi)), pen_hi);
  if (!iv_is_finite(tot_hi)) { return false; }
  out_p_hi[0] = tot_hi;
  return true;
}
BWEN_FN bool l0f_supp_eq(const u32 *a, u64 na, const u32 *b, u64 nb) {
  if (na != nb) { return false; }
  u64 i = 0ULL;
  while (i < na) {
    bool found = false; u64 j = 0ULL;
    while (j < nb) { if (a[i] == b[j]) { found = true; break; } j = j + 1ULL; }
    if (!found) { return false; }
    i = i + 1ULL;
  }
  return true;
}
BWEN_FN bool l0f_pool_try_insert(L0fSt *st, const u32 *supp,
                                   const f64 *vals, u64 m) {
  if (!l0f_sparse_primal_upper(st, supp, vals, m, &st->tmp_a)) { return false; }
  f64 p_hi = st->tmp_a; u64 len = st->plen; u64 M = st->pool_m; u64 kc = st->k_cap;
  u64 match = len; u64 a = 0ULL;
  while (a < len) {
    if (l0f_supp_eq(supp, m, st->psupp + a * kc, st->pnnz[a])) { match = a; break; }
    a = a + 1ULL;
  }
  u64 new_len = len; u64 pos = 0ULL;
  if (match < len) {
    if (!(p_hi < st->pphi[match])) { return false; }
    pos = match;
  } else if (len == M) {
    if (!(p_hi < st->pphi[M - 1ULL])) { return false; }
    pos = M - 1ULL; new_len = M;
  } else {
    pos = len; new_len = len + 1ULL;
  }
  while (pos > 0ULL && p_hi < st->pphi[pos - 1ULL]) {
    st->pphi[pos] = st->pphi[pos - 1ULL];
    st->pnnz[pos] = st->pnnz[pos - 1ULL];
    u64 r = 0ULL;
    while (r < kc) {
      st->psupp[pos * kc + r] = st->psupp[(pos - 1ULL) * kc + r];
      st->pvals[pos * kc + r] = st->pvals[(pos - 1ULL) * kc + r];
      r = r + 1ULL;
    }
    pos = pos - 1ULL;
  }
  st->pphi[pos] = p_hi; st->pnnz[pos] = m;
  u32 *ds = st->psupp + pos * kc;
  f64 *dv = st->pvals + pos * kc;
  u64 r = 0ULL;
  while (r < m) {
    u32 cj = supp[r]; f64 cv = vals[r]; u64 p0 = r;
    while (p0 > 0ULL && ds[p0 - 1ULL] > cj) {
      ds[p0] = ds[p0 - 1ULL]; dv[p0] = dv[p0 - 1ULL]; p0 = p0 - 1ULL;
    }
    ds[p0] = cj; dv[p0] = cv; r = r + 1ULL;
  }
  st->plen = new_len; st->best_phi = st->pphi[0];
  if (new_len == M) { st->cut_phi = st->pphi[M - 1ULL]; }
  if (pos == 0ULL) {
    u64 j = 0ULL;
    while (j < st->prob->p) { st->bbest[j] = 0.0; j = j + 1ULL; }
    r = 0ULL;
    while (r < m) { st->bbest[ds[r]] = dv[r]; r = r + 1ULL; }
  }
  return true;
}
/* 4. Active-Support Exact Box-QP Solver (via f32 vcvtps2pd Gram) */
BWEN_FN f64 l0f_prox_box(const L0fProb *prob, u64 j, f64 g, f64 diag) {
  if (diag <= 0.0) { return 0.0; }
  f64 b = 0.0;
  if (g > prob->lam_pos[j]) { b = (g - prob->lam_pos[j]) / diag; }
  else if (g < -prob->lam_neg[j]) { b = (g + prob->lam_neg[j]) / diag; }
  if (b < prob->lo[j]) { b = prob->lo[j]; }
  if (b > prob->hi[j]) { b = prob->hi[j]; }
  return b;
}
BWEN_FN f64 l0f_solve_active_qp(L0fSt *st, const u32 *supp, u64 m, f64 *x_out) {
  const L0fProb *prob = st->prob; u64 n_pad = st->n_pad;
  if (m == 0ULL) { return 0.5 * st->y2; }
  u64 i = 0ULL;
  while (i < m) {
    u64 ci = (u64)supp[i]; const f32 *xi = prob->X32 + ci * n_pad;
    st->qp_rhs[i] = st->xty[ci]; x_out[i] = 0.0;
    u64 j = i;
    while (j < m) {
      u64 cj = (u64)supp[j];
      f64 gij = (i == j) ? (st->cn2[ci] + prob->rho[ci])
                         : l0f_dot_col_col(xi, prob->X32 + cj * n_pad, n_pad);
      st->G_ws[i * m + j] = gij; st->G_ws[j * m + i] = gij;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 it = 0ULL;
  while (it < 160ULL) {
    f64 max_diff = 0.0; i = 0ULL;
    while (i < m) {
      u64 ci = (u64)supp[i]; const f64 *gi = st->G_ws + i * m;
      f64 dot_gx = 0.0; u64 l = 0ULL;
      while (l < m) { dot_gx = c0_f64_fma(gi[l], x_out[l], dot_gx); l = l + 1ULL; }
      f64 diag = gi[i];
      f64 nb = l0f_prox_box(prob, ci, st->qp_rhs[i] - dot_gx + diag * x_out[i], diag);
      f64 diff = iv_abs(nb - x_out[i]);
      if (diff > max_diff) { max_diff = diff; }
      x_out[i] = nb; i = i + 1ULL;
    }
    if (max_diff <= 1e-13) { break; }
    it = it + 1ULL;
  }
  f64 quad = 0.0; f64 lin = 0.0; i = 0ULL;
  while (i < m) {
    u64 ci = (u64)supp[i]; f64 xi = x_out[i]; const f64 *gi = st->G_ws + i * m;
    f64 gx = 0.0; u64 l = 0ULL;
    while (l < m) { gx = c0_f64_fma(gi[l], x_out[l], gx); l = l + 1ULL; }
    quad = quad + 0.5 * xi * gx; lin = lin + st->qp_rhs[i] * xi;
    if (xi > 0.0) { lin = lin - prob->lam_pos[ci] * xi; }
    else if (xi < 0.0) { lin = lin - prob->lam_neg[ci] * (-xi); }
    if (xi != 0.0) { quad = quad + st->lam0[ci]; }
    i = i + 1ULL;
  }
  return 0.5 * st->y2 + quad - lin;
}
BWEN_FN void l0f_offer_supp(L0fSt *st, const u32 *supp, u64 m) {
  (void)l0f_solve_active_qp(st, supp, m, st->cv1);
  u64 k_nz = 0ULL; u64 i = 0ULL;
  while (i < m) {
    if (st->cv1[i] != 0.0) {
      st->cs2[k_nz] = supp[i]; st->cv2[k_nz] = st->cv1[i];
      k_nz = k_nz + 1ULL;
    }
    i = i + 1ULL;
  }
  (void)l0f_pool_try_insert(st, st->cs2, st->cv2, k_nz);
}
BWEN_FN void l0f_grad_from_supp(L0fSt *st, const u32 *supp, const f64 *vals, u64 m) {
  const L0fProb *prob = st->prob; u64 n_pad = st->n_pad;
  u64 i = 0ULL;
  while (i < n_pad) { st->r_pad[i] = st->y_pad[i]; i = i + 1ULL; }
  u64 k = 0ULL;
  while (k < m) {
    if (vals[k] != 0.0) {
      l0f_axpy(st->r_pad, prob->X32 + (u64)supp[k] * n_pad, -vals[k], n_pad);
    }
    k = k + 1ULL;
  }
  u64 ps = st->p_surv; u64 s = 0ULL;
  while (s + 4ULL <= ps) {
    st->tmp4_idx[0] = st->surv[s]; st->tmp4_idx[1] = st->surv[s + 1ULL];
    st->tmp4_idx[2] = st->surv[s + 2ULL]; st->tmp4_idx[3] = st->surv[s + 3ULL];
    l0f_dot4_idx(prob->X32, st->tmp4_idx, st->r_pad, n_pad, st->tmp4);
    st->xtr[st->tmp4_idx[0]] = st->tmp4[0]; st->xtr[st->tmp4_idx[1]] = st->tmp4[1];
    st->xtr[st->tmp4_idx[2]] = st->tmp4[2]; st->xtr[st->tmp4_idx[3]] = st->tmp4[3];
    s = s + 4ULL;
  }
  while (s < ps) {
    u32 j = st->surv[s];
    st->xtr[j] = l0f_dot(prob->X32 + (u64)j * n_pad, st->r_pad, n_pad);
    s = s + 1ULL;
  }
}
/* 5. Fast OMP + 1-Swap Primal Heuristic (fills Top-M pool before B&B) */
BWEN_FN void l0f_run_heuristics(L0fSt *st) {
  const L0fProb *prob = st->prob; u64 p = prob->p; u64 kc = st->k_cap;
  bool exact_k = (st->flags & L0F32_FLAG_EXACT_K) != 0ULL;
  if (!exact_k) { (void)l0f_pool_try_insert(st, st->cs1, st->cv1, 0ULL); }
  u64 j = 0ULL;
  while (j < p) { st->in_act[j] = 0u; st->xtr[j] = st->xty[j]; j = j + 1ULL; }
  u64 m = 0ULL;
  while (m < kc) {
    u64 best_j = p; f64 best_sc = -1e300; j = 0ULL;
    while (j < p) {
      if (st->in_act[j] == 0u && !l0f_comp_conflict(st, st->cs1, m, (u32)j)) {
        f64 sc = l0f_fast_psi(prob, j, st->xtr[j]) - st->lam0[j];
        if (sc > best_sc) { best_sc = sc; best_j = j; }
      }
      j = j + 1ULL;
    }
    if (best_j >= p) { break; }
    st->in_act[best_j] = 1u; st->cs1[m] = (u32)best_j; m = m + 1ULL;
    l0f_offer_supp(st, st->cs1, m);
    l0f_grad_from_supp(st, st->cs1, st->cv1, m);
  }
  u64 round = 0ULL;
  while (round < 4ULL && m > 0ULL) {
    bool improved = false;
    f64 cur_obj = l0f_solve_active_qp(st, st->cs1, m, st->cv1);
    l0f_grad_from_supp(st, st->cs1, st->cv1, m);
    u64 n_top = 0ULL; u64 max_top = (st->pool_m > 1ULL) ? 12ULL : 6ULL;
    j = 0ULL;
    while (j < p) {
      if (st->in_act[j] == 0u) {
        f64 sc = l0f_fast_psi(prob, j, st->xtr[j]) - st->lam0[j];
        if (n_top < max_top) {
          st->ws_idx[n_top] = (u32)j; st->ws_grad[n_top] = sc; n_top = n_top + 1ULL;
        } else {
          u64 wi = 0ULL; u64 k = 1ULL;
          while (k < n_top) { if (st->ws_grad[k] < st->ws_grad[wi]) { wi = k; } k = k + 1ULL; }
          if (sc > st->ws_grad[wi]) { st->ws_idx[wi] = (u32)j; st->ws_grad[wi] = sc; }
        }
      }
      j = j + 1ULL;
    }
    u64 slot = 0ULL;
    while (slot < m) {
      u32 old_j = st->cs1[slot]; u64 ci = 0ULL;
      while (ci < n_top) {
        u32 cand = st->ws_idx[ci]; st->cs1[slot] = cand;
        bool bad = false;
        if ((st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL && st->comp_id != NULL) {
          u64 q = 0ULL;
          while (q < m) {
            if (q != slot && st->comp_id[st->cs1[q]] == st->comp_id[cand]) {
              bad = true; break;
            }
            q = q + 1ULL;
          }
        }
        if (!bad) {
          f64 obj = l0f_solve_active_qp(st, st->cs1, m, st->cv2);
          l0f_offer_supp(st, st->cs1, m);
          if (obj + 1e-12 < cur_obj) {
            cur_obj = obj; st->in_act[old_j] = 0u; st->in_act[cand] = 1u;
            old_j = cand; improved = true;
          } else { st->cs1[slot] = old_j; }
        } else { st->cs1[slot] = old_j; }
        ci = ci + 1ULL;
      }
      slot = slot + 1ULL;
    }
    if (!improved) { break; }
    round = round + 1ULL;
  }
  if (st->plen < st->pool_m && !exact_k) {
    j = 0ULL;
    while (j < p && st->plen < st->pool_m) {
      st->cs2[0] = (u32)j;
      l0f_offer_supp(st, st->cs2, 1ULL);
      j = j + 1ULL;
    }
  }
}
/* 6. Dual Lower Bound, Optimal mu Selection, & Safe Screening (f32 -> f64) */
static inline u64 l0f_topk_push(f64 *h, u64 cnt, u64 k_need, f64 v) {
  if (cnt < k_need) { h[cnt] = v; return cnt + 1ULL; }
  u64 mi = 0ULL; u64 t = 1ULL;
  while (t < cnt) { if (h[t] < h[mi]) { mi = t; } t = t + 1ULL; }
  if (v > h[mi]) { h[mi] = v; }
  return cnt;
}
BWEN_FN f64 l0f_select_mu(L0fSt *st, const u8 *assign, u64 r_rem) {
  if (r_rem == 0ULL) { return 0.0; }
  bool comp_d = (st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL &&
                st->comp_id != NULL && st->n_comps > 0ULL;
  u64 k_need = r_rem + 1ULL;
  if (k_need > L0F_MAX_K + 2ULL) { k_need = L0F_MAX_K + 2ULL; }
  u64 cnt = 0ULL;
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->cl_g[c] > 0.0) { cnt = l0f_topk_push(st->top_heap, cnt, k_need, st->cl_g[c]); }
      c = c + 1ULL;
    }
  } else {
    u64 s = 0ULL;
    while (s < st->p_surv) {
      u32 j = st->surv[s];
      if (assign[j] == L0F_UND && st->g_scores[j] > 0.0) {
        cnt = l0f_topk_push(st->top_heap, cnt, k_need, st->g_scores[j]);
      }
      s = s + 1ULL;
    }
  }
  if (cnt < k_need) { return 0.0; }
  f64 mn = st->top_heap[0]; u64 t = 1ULL;
  while (t < cnt) { if (st->top_heap[t] < mn) { mn = st->top_heap[t]; } t = t + 1ULL; }
  return (mn > 0.0) ? mn : 0.0;
}
BWEN_FN f64 l0f_cert_dual_lower(L0fSt *st, const u8 *assign, u64 k1,
                                  const f64 *th_pad, f64 *mu_io) {
  const L0fProb *prob = st->prob;
  u64 n = prob->n; u64 p = prob->p; u64 n_pad = st->n_pad;
  bool comp_d = (st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL &&
                st->comp_id != NULL && st->n_comps > 0ULL;
  if (k1 > st->k_cap) { return iv_pinf(); }
  if (!iv_dot_f64(prob->y, th_pad, n, &st->tmp_a, &st->tmp_b)) { return iv_ninf(); }
  f64 yt_lo = st->tmp_a;
  if (!iv_norm2_sq_f64(th_pad, n, &st->tmp_a, &st->tmp_b)) { return iv_ninf(); }
  f64 tt_hi = st->tmp_b;
  f64 dual_fit = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  f64 ct_hi = f64_mul_hi(st->f32_coeff_hi, f64_sqrt_hi(tt_hi));
  if (!iv_is_finite(dual_fit) || !iv_is_finite(ct_hi)) { return iv_ninf(); }
  u64 act_cnt = 0ULL; u64 j = 0ULL;
  while (j < p) {
    if (assign[j] != L0F_FX0) {
      st->tmp4_idx[act_cnt] = (u32)j; act_cnt = act_cnt + 1ULL;
      if (act_cnt == 4ULL) {
        l0f_dot4_idx(prob->X32, st->tmp4_idx, th_pad, n_pad, st->tmp4);
        u64 q = 0ULL;
        while (q < 4ULL) {
          u64 cj = (u64)st->tmp4_idx[q]; f64 s = st->tmp4[q];
          f64 err_hi = f64_add_hi(f64_mul_hi(st->cn_hi[cj], ct_hi), st->eta_n);
          f64 cv = l0f_coord_conj_hi(prob, cj, f64_sub_lo(s, err_hi), f64_add_hi(s, err_hi));
          if (!iv_is_finite(cv)) { return iv_ninf(); }
          st->cj_buf[cj] = cv; q = q + 1ULL;
        }
        act_cnt = 0ULL;
      }
    } else { st->cj_buf[j] = 0.0; }
    j = j + 1ULL;
  }
  u64 q = 0ULL;
  while (q < act_cnt) {
    u64 cj = (u64)st->tmp4_idx[q];
    f64 s = l0f_dot(prob->X32 + cj * n_pad, th_pad, n_pad);
    f64 err_hi = f64_add_hi(f64_mul_hi(st->cn_hi[cj], ct_hi), st->eta_n);
    f64 cv = l0f_coord_conj_hi(prob, cj, f64_sub_lo(s, err_hi), f64_add_hi(s, err_hi));
    if (!iv_is_finite(cv)) { return iv_ninf(); }
    st->cj_buf[cj] = cv; q = q + 1ULL;
  }
  if (comp_d) { u64 c = 0ULL; while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; } }
  j = 0ULL;
  while (j < p) {
    if (assign[j] == L0F_UND) {
      f64 gj = f64_sub_hi(st->cj_buf[j], st->lam0[j]);
      f64 gp = (gj > 0.0) ? gj : 0.0;
      st->g_scores[j] = gp;
      if (comp_d && gp > st->cl_g[st->comp_id[j]]) { st->cl_g[st->comp_id[j]] = gp; }
    } else { st->g_scores[j] = 0.0; }
    j = j + 1ULL;
  }
  u64 r_rem = st->k_cap - k1;
  f64 mu = (r_rem > 0ULL) ? l0f_select_mu(st, assign, r_rem) : 0.0;
  if (!iv_is_finite(mu) || mu < 0.0) { mu = 0.0; }
  mu_io[0] = mu;
  f64 fix_lam0 = 0.0;
  f64 conj_hi = (r_rem > 0ULL && mu > 0.0) ? f64_mul_hi((f64)r_rem, mu) : 0.0;
  if (comp_d) { u64 c = 0ULL; while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; } }
  j = 0ULL;
  while (j < p) {
    u8 ast = assign[j];
    if (ast == L0F_FX1) {
      fix_lam0 = f64_add_lo(fix_lam0, st->lam0[j]);
      conj_hi = f64_add_hi(conj_hi, st->cj_buf[j]);
    } else if (ast == L0F_UND) {
      f64 dh = f64_sub_hi(st->cj_buf[j], f64_add_lo(st->lam0[j], mu));
      if (!iv_is_finite(dh)) { return iv_ninf(); }
      if (dh > 0.0) {
        if (comp_d) {
          u32 cid = st->comp_id[j];
          if (dh > st->cl_g[cid]) { st->cl_g[cid] = dh; }
        } else { conj_hi = f64_add_hi(conj_hi, dh); }
      }
    }
    j = j + 1ULL;
  }
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->cl_g[c] > 0.0) { conj_hi = f64_add_hi(conj_hi, st->cl_g[c]); }
      c = c + 1ULL;
    }
  }
  f64 d_lo = f64_sub_lo(f64_add_lo(dual_fit, fix_lam0), conj_hi);
  return iv_is_finite(d_lo) ? d_lo : iv_ninf();
}
BWEN_FN void l0f_eval_node(L0fSt *st, const u8 *assign, u64 k1,
                             f64 mu_hint, u64 ws_iters) {
  const L0fProb *prob = st->prob; u64 p = prob->p; u64 n_pad = st->n_pad;
  bool comp_d = (st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL && st->comp_id != NULL;
  u64 ws_len = 0ULL; u64 j = 0ULL;
  while (j < p) {
    st->in_act[j] = 0u;
    if (assign[j] == L0F_FX0) { st->bcand[j] = 0.0; }
    else if (assign[j] == L0F_FX1 && ws_len < L0F_MAX_WS) {
      st->ws_idx[ws_len] = (u32)j; st->in_act[j] = 1u; ws_len = ws_len + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 fix_cnt = ws_len;
  u64 max_und = (L0F_MAX_WS > fix_cnt) ? (L0F_MAX_WS - fix_cnt) : 0ULL;
  if (max_und > 16ULL) { max_und = 16ULL; }
  u64 n_und = 0ULL; u64 s = 0ULL;
  while (s < st->p_surv && max_und > 0ULL) {
    u32 cj = st->surv[s];
    if (assign[cj] == L0F_UND) {
      f64 sc = l0f_fast_psi(prob, cj, st->xty[cj]) - st->lam0[cj];
      if (st->bcand[cj] != 0.0) { sc = sc + 1e9; }
      if (n_und < max_und) {
        st->ws_idx[fix_cnt + n_und] = cj; st->ws_grad[fix_cnt + n_und] = sc;
        n_und = n_und + 1ULL;
      } else {
        u64 mi = 0ULL; u64 t = 1ULL;
        while (t < n_und) {
          if (st->ws_grad[fix_cnt + t] < st->ws_grad[fix_cnt + mi]) { mi = t; }
          t = t + 1ULL;
        }
        if (sc > st->ws_grad[fix_cnt + mi]) {
          st->ws_idx[fix_cnt + mi] = cj; st->ws_grad[fix_cnt + mi] = sc;
        }
      }
    }
    s = s + 1ULL;
  }
  u64 u0 = 0ULL;
  while (u0 < n_und) { st->in_act[st->ws_idx[fix_cnt + u0]] = 1u; u0 = u0 + 1ULL; }
  ws_len = fix_cnt + n_und;
  f64 mu_use = (mu_hint > 0.0) ? mu_hint : 0.0;
  f64 d_lo = iv_ninf(); f64 best_mu = mu_use; bool pruned_now = false;
  u64 i = 0ULL; u64 ws_rd = 0ULL;
  while (ws_rd < 3ULL) {
    i = 0ULL;
    while (i < ws_len) {
      u64 ci = (u64)st->ws_idx[i];
      st->ws_bw[i] = (assign[ci] == L0F_FX0) ? 0.0 : st->bcand[ci];
      const f32 *xi = prob->X32 + ci * n_pad;
      u64 l = i;
      while (l < ws_len) {
        u64 cl = (u64)st->ws_idx[l];
        f64 g = (i == l) ? st->cn2[ci]
                         : l0f_dot_col_col(xi, prob->X32 + cl * n_pad, n_pad);
        st->G_ws[i * ws_len + l] = g; st->G_ws[l * ws_len + i] = g;
        l = l + 1ULL;
      }
      i = i + 1ULL;
    }
    u64 it = 0ULL;
    while (it < ws_iters * 14ULL && ws_len > 0ULL) {
      f64 max_chg = 0.0; i = 0ULL;
      while (i < ws_len) {
        u64 ci = (u64)st->ws_idx[i]; const f64 *gi = st->G_ws + i * ws_len;
        f64 dot_gx = 0.0; u64 l = 0ULL;
        while (l < ws_len) { dot_gx = c0_f64_fma(gi[l], st->ws_bw[l], dot_gx); l = l + 1ULL; }
        f64 g = st->xty[ci] - dot_gx + gi[i] * st->ws_bw[i];
        f64 rho = prob->rho[ci]; f64 nb = 0.0;
        if (assign[ci] == L0F_FX1) {
          nb = l0f_prox_box(prob, ci, g, gi[i] + rho);
        } else {
          f64 thr = st->lam0[ci] + mu_use;
          if (thr > 0.0 && gi[i] > 0.0) {
            f64 hj = prob->hi[ci]; f64 lj = prob->lo[ci]; f64 diag = gi[i] + rho;
            f64 t_u = (rho > 0.0) ? c0_f64_sqrt(2.0 * thr / rho) : iv_pinf();
            if (hj > 0.0) {
              f64 tp = (t_u < hj) ? t_u : hj;
              f64 sp = prob->lam_pos[ci] + ((rho > 0.0 && tp == t_u)
                ? c0_f64_sqrt(2.0 * rho * thr) : (0.5 * rho * tp + thr / tp));
              if (g > sp) {
                f64 bp = (g - sp) / gi[i];
                f64 bq = (diag > 0.0) ? ((g - prob->lam_pos[ci]) / diag) : hj;
                nb = (tp < hj && bp > tp) ? bq : bp;
                if (nb > hj) { nb = hj; }
              }
            }
            if (nb == 0.0 && lj < 0.0) {
              f64 nc = -lj; f64 tn = (t_u < nc) ? t_u : nc;
              f64 sn = prob->lam_neg[ci] + ((rho > 0.0 && tn == t_u)
                ? c0_f64_sqrt(2.0 * rho * thr) : (0.5 * rho * tn + thr / tn));
              if (g < -sn) {
                f64 gt = -g; f64 bp = (gt - sn) / gi[i];
                f64 bq = (diag > 0.0) ? ((gt - prob->lam_neg[ci]) / diag) : nc;
                f64 u = (tn < nc && bp > tn) ? bq : bp;
                if (u > nc) { u = nc; }
                nb = -u;
              }
            }
          } else { nb = l0f_prox_box(prob, ci, g, gi[i] + rho); }
        }
        f64 ch = iv_abs(nb - st->ws_bw[i]);
        if (ch > max_chg) { max_chg = ch; }
        st->ws_bw[i] = nb; i = i + 1ULL;
      }
      if (max_chg <= 1e-11) { break; }
      it = it + 1ULL;
    }
    i = 0ULL; while (i < n_pad) { st->th_pad[i] = st->y_pad[i]; i = i + 1ULL; }
    u64 k_cand = 0ULL; i = 0ULL;
    while (i < ws_len) {
      u32 ci = st->ws_idx[i]; f64 bv = st->ws_bw[i];
      st->bcand[ci] = bv;
      if (bv != 0.0) {
        l0f_axpy(st->th_pad, prob->X32 + (u64)ci * n_pad, -bv, n_pad);
        if (k_cand < st->k_cap && !l0f_comp_conflict(st, st->cs1, k_cand, ci)) {
          st->cs1[k_cand] = ci; k_cand = k_cand + 1ULL;
        }
      }
      i = i + 1ULL;
    }
    if (k_cand > 0ULL && k_cand <= st->k_cap) { l0f_offer_supp(st, st->cs1, k_cand); }
    st->tmp_a = mu_use;
    d_lo = l0f_cert_dual_lower(st, assign, k1, st->th_pad, &st->tmp_a);
    best_mu = st->tmp_a;
    if (st->plen == st->pool_m && iv_is_finite(d_lo) && iv_is_finite(st->cut_phi)) {
      f64 g0 = f64_sub_hi(st->cut_phi, d_lo);
      if (iv_is_finite(g0) && g0 <= st->tol_abs) { pruned_now = true; break; }
    }
    if (ws_rd + 1ULL >= 3ULL || ws_len >= L0F_MAX_WS) { break; }
    /* Add up to 8 worst KKT violators (g_scores[j] > best_mu) into working set */
    u64 add_cap = L0F_MAX_WS - ws_len;
    if (add_cap > 8ULL) { add_cap = 8ULL; }
    u64 added = 0ULL; f64 vthr = best_mu * 1.001 + 1e-12;
    s = 0ULL;
    while (s < st->p_surv) {
      u32 cj = st->surv[s];
      if (assign[cj] == L0F_UND && st->in_act[cj] == 0u && st->g_scores[cj] > vthr) {
        f64 sc = st->g_scores[cj];
        if (added < add_cap) {
          st->ws_idx[ws_len + added] = cj; st->ws_grad[ws_len + added] = sc;
          added = added + 1ULL;
        } else {
          u64 mi = 0ULL; u64 t = 1ULL;
          while (t < added) {
            if (st->ws_grad[ws_len + t] < st->ws_grad[ws_len + mi]) { mi = t; }
            t = t + 1ULL;
          }
          if (sc > st->ws_grad[ws_len + mi]) {
            st->ws_idx[ws_len + mi] = cj; st->ws_grad[ws_len + mi] = sc;
          }
        }
      }
      s = s + 1ULL;
    }
    if (added == 0ULL) { break; }
    u64 a0 = 0ULL;
    while (a0 < added) { st->in_act[st->ws_idx[ws_len + a0]] = 1u; a0 = a0 + 1ULL; }
    ws_len = ws_len + added;
    ws_rd = ws_rd + 1ULL;
  }
  f64 z_sum = (f64)k1;
  i = 0ULL;
  while (i < ws_len) {
    u32 ci = st->ws_idx[i]; f64 ab = iv_abs(st->ws_bw[i]);
    if (assign[ci] == L0F_UND && ab > 0.0) {
      f64 rho = prob->rho[ci]; f64 thr = st->lam0[ci] + mu_use;
      f64 cap = (st->ws_bw[i] > 0.0) ? prob->hi[ci] : -prob->lo[ci];
      f64 t_u = (rho > 0.0 && thr > 0.0) ? c0_f64_sqrt(2.0 * thr / rho) : cap;
      f64 tp = (t_u < cap) ? t_u : cap;
      f64 zi = (tp > 0.0 && iv_is_finite(tp)) ? (ab / tp) : 1.0;
      if (zi > 1.0) { zi = 1.0; }
      z_sum = z_sum + zi;
    }
    i = i + 1ULL;
  }
  st->ev_z_sum = z_sum;
  if (!pruned_now && iv_is_finite(d_lo)) {
    f64 yt = l0f_dot_f64(st->y_pad, st->th_pad, n_pad);
    f64 tt = l0f_dot_f64(st->th_pad, st->th_pad, n_pad);
    if (iv_is_finite(yt) && iv_is_finite(tt) && tt > 1e-18) {
      f64 alpha = (yt - (yt - 0.5 * tt - d_lo)) / tt;
      if (alpha > 0.01 && alpha < 0.98) {
        i = 0ULL; while (i < n_pad) { st->r_pad[i] = alpha * st->th_pad[i]; i = i + 1ULL; }
        st->tmp_a = best_mu * alpha;
        f64 d_sc = l0f_cert_dual_lower(st, assign, k1, st->r_pad, &st->tmp_a);
        if (iv_is_finite(d_sc) && d_sc > d_lo) {
          d_lo = d_sc; best_mu = st->tmp_a;
          i = 0ULL; while (i < n_pad) { st->th_pad[i] = st->r_pad[i]; i = i + 1ULL; }
        } else {
          st->tmp_a = best_mu;
          d_lo = l0f_cert_dual_lower(st, assign, k1, st->th_pad, &st->tmp_a);
          best_mu = st->tmp_a;
        }
      }
    }
  }
  st->ev_D_lo = d_lo; st->ev_mu = best_mu; st->ev_pr = 0ULL;
  if (st->plen == st->pool_m && iv_is_finite(d_lo) && iv_is_finite(st->cut_phi)) {
    f64 gap_hi = f64_sub_hi(st->cut_phi, d_lo);
    if (iv_is_finite(gap_hi) && gap_hi <= st->tol_abs) { st->ev_pr = 1ULL; }
  }
  u32 best_bv = (u32)p; f64 best_bs = -1.0; j = 0ULL;
  while (j < p) {
    if (assign[j] == L0F_UND) {
      f64 ab = iv_abs(st->bcand[j]);
      f64 sc = (ab > 0.0) ? (1e12 + ab * st->cn_hi[j]) : st->g_scores[j];
      if (comp_d) { sc = sc + 1e-6 * st->cl_g[st->comp_id[j]]; }
      if (sc > best_bs) { best_bs = sc; best_bv = (u32)j; }
    }
    j = j + 1ULL;
  }
  st->ev_bv = best_bv;
}
/* 7. Min-Heap, Tree Reconstruction, & L0C1 Proof-Tree Emitter */
BWEN_FN u32 l0f_save_theta(L0fSt *st, f64 mu, const f64 *th_pad) {
  if (st->em_on == 0ULL || st->em_tlen >= st->em_tcap) {
    return 0xFFFFFFFFu;
  }
  u64 n = st->prob->n; u32 slot = (u32)st->em_tlen;
  st->em_tlen = st->em_tlen + 1ULL;
  f64 *dst = st->em_th + (u64)slot * (n + 1ULL);
  dst[0] = mu;
  u64 i = 0ULL;
  while (i < n) { dst[1ULL + i] = th_pad[i]; i = i + 1ULL; }
  return slot;
}
BWEN_FN void l0f_init_em_m(L0fSt *st, u32 nid) {
  if (st->em_on == 0ULL || (u64)nid >= st->tree_cap) { return; }
  L0fMeta *em = st->em_m + nid;
  em->child0 = 0xFFFFFFFFu; em->child1 = 0xFFFFFFFFu;
  em->theta_slot = 0xFFFFFFFFu; em->bvar = 0u;
  em->kind = L0F_K_OPEN; em->collapse_op = 0u; em->pad0 = 0u;
}
BWEN_FN void l0f_heap_push(L0fSt *st, u32 nid, f64 key) {
  if (st->heap_len >= st->tree_cap) { return; }
  u64 idx = st->heap_len; st->heap_len = idx + 1ULL;
  st->heap_id[idx] = nid; st->heap_key[idx] = key;
  while (idx > 0ULL) {
    u64 par = (idx - 1ULL) / 2ULL;
    if (st->heap_key[par] <= st->heap_key[idx]) { break; }
    u32 tid = st->heap_id[par]; f64 tk = st->heap_key[par];
    st->heap_id[par] = st->heap_id[idx]; st->heap_key[par] = st->heap_key[idx];
    st->heap_id[idx] = tid; st->heap_key[idx] = tk;
    idx = par;
  }
}
BWEN_FN u32 l0f_heap_pop(L0fSt *st) {
  u32 top = st->heap_id[0]; st->heap_len = st->heap_len - 1ULL;
  if (st->heap_len == 0ULL) { return top; }
  st->heap_id[0] = st->heap_id[st->heap_len];
  st->heap_key[0] = st->heap_key[st->heap_len];
  u64 idx = 0ULL;
  while (true) {
    u64 l = 2ULL * idx + 1ULL; u64 r = l + 1ULL; u64 sm = idx;
    if (l < st->heap_len && st->heap_key[l] < st->heap_key[sm]) { sm = l; }
    if (r < st->heap_len && st->heap_key[r] < st->heap_key[sm]) { sm = r; }
    if (sm == idx) { break; }
    u32 tid = st->heap_id[idx]; f64 tk = st->heap_key[idx];
    st->heap_id[idx] = st->heap_id[sm]; st->heap_key[idx] = st->heap_key[sm];
    st->heap_id[sm] = tid; st->heap_key[sm] = tk;
    idx = sm;
  }
  return top;
}
BWEN_FN u64 l0f_reconstruct(L0fSt *st, u32 nid) {
  u64 p = st->prob->p;
  bool comp_d = (st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL && st->comp_id != NULL;
  u64 j = 0ULL;
  while (j < p) { st->c_asn[j] = st->r_asn[j]; j = j + 1ULL; }
  u64 plen = 0ULL; u32 cur = nid;
  while (cur != 0xFFFFFFFFu && plen < st->tree_cap) {
    st->path_buf[plen] = cur; plen = plen + 1ULL; cur = st->tree[cur].parent;
  }
  while (plen > 0ULL) {
    plen = plen - 1ULL; u32 id = st->path_buf[plen];
    const L0fNode *nd = st->tree + id;
    if (nd->parent != 0xFFFFFFFFu) {
      u32 bv = nd->bvar; st->c_asn[bv] = nd->bval;
      if (comp_d && nd->bval == L0F_FX1) {
        u32 cid = st->comp_id[bv]; j = 0ULL;
        while (j < p) {
          if (j != (u64)bv && st->comp_id[j] == cid) { st->c_asn[j] = L0F_FX0; }
          j = j + 1ULL;
        }
      }
    }
  }
  u64 k1 = 0ULL; j = 0ULL;
  while (j < p) { if (st->c_asn[j] == L0F_FX1) { k1 = k1 + 1ULL; } j = j + 1ULL; }
  return k1;
}
BWEN_FN u32 l0f_try_screen(L0fSt *st, u8 *assign, f64 d_lo, f64 mu) {
  if ((st->flags & L0F32_FLAG_SCREEN) == 0ULL || st->plen != st->pool_m) { return 0u; }
  if (st->em_on != 0ULL && st->em_tlen >= st->em_tcap) { return 0u; }
  if (!iv_is_finite(d_lo) || !iv_is_finite(st->cut_phi)) { return 0u; }
  f64 gap_hi = f64_sub_hi(st->cut_phi, d_lo);
  if (!iv_is_finite(gap_hi)) { return 0u; }
  if (gap_hi < 0.0) { gap_hi = 0.0; }
  u64 start = st->fix_len; u64 p = st->prob->p; u64 j = 0ULL;
  while (j < p) {
    if (assign[j] == L0F_UND) {
      f64 sum_hi = f64_add_hi(st->cj_buf[j], gap_hi);
      f64 thr_lo = f64_add_lo(st->lam0[j], mu);
      if (iv_is_finite(sum_hi) && iv_is_finite(thr_lo) && sum_hi < thr_lo &&
          st->fix_len < st->fix_cap) {
        assign[j] = L0F_FX0;
        st->fix_vars[st->fix_len] = (u32)j;
        st->fix_len = st->fix_len + 1ULL;
      }
    }
    j = j + 1ULL;
  }
  st->tmp_u32 = (u32)start;
  return (u32)(st->fix_len - start);
}
static inline u64 l0f_wr_theta(u64 *w, u64 pos, const f64 *th, u64 n) {
  u64 i = 0ULL;
  while (i < n) { w[pos] = c0_f64_to_bits(th[1ULL + i]); pos = pos + 1ULL; i = i + 1ULL; }
  return pos;
}
BWEN_FN void l0f_eval_child(L0fSt *st, u32 cid, u32 nid, u32 bv, u8 bval, u64 ck1) {
  st->tree[cid].parent = nid; st->tree[cid].bvar = bv; st->tree[cid].bval = bval;
  st->tree[cid].depth = (u16)(st->tree[nid].depth + 1u); st->tree[cid].k1 = (u8)ck1;
  st->n_exp = st->n_exp + 1ULL;
  f64 mh = st->tree[nid].mu_hint;
  l0f_eval_node(st, st->c_asn, ck1, mh, 4ULL);
  st->tree[cid].D_lo = st->ev_D_lo; st->tree[cid].mu_hint = mh;
  if (st->ev_pr != 0ULL) {
    if (st->ev_D_lo < st->min_D_lo) { st->min_D_lo = st->ev_D_lo; }
    if (st->em_on != 0ULL) {
      st->em_m[cid].theta_slot = l0f_save_theta(st, st->ev_mu, st->th_pad);
      st->em_m[cid].kind = L0F_K_PRUNED;
    }
  } else { l0f_heap_push(st, cid, st->ev_D_lo); }
}
BWEN_FN bool l0f_emit_l0c1(L0fSt *st) {
  if (st->em_on == 0ULL || st->c1_ptr == NULL ||
      st->c1_cap < 72ULL || st->plen == 0ULL || st->tree_len == 0ULL) {
    return false;
  }
  u64 n = st->prob->n; u64 p = st->prob->p;
  u64 cap_w = (st->c1_cap - 8ULL) / 8ULL;
  u64 *w = (u64 *)(st->c1_ptr + 8ULL);
  bool exact_k = (st->flags & L0F32_FLAG_EXACT_K) != 0ULL;
  bool comp_d = (st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL &&
                st->comp_id != NULL && st->n_comps > 0ULL;
  bool min_eff = (st->flags & L0F32_FLAG_MIN_EFFECT) != 0ULL && st->delta_min > 0.0;
  u64 pos = 8ULL;
  if (pos + p + (comp_d ? p : 0ULL) > cap_w) { return false; }
  u64 j = 0ULL;
  while (j < p) { w[pos] = c0_f64_to_bits(st->lam0[j]); pos = pos + 1ULL; j = j + 1ULL; }
  if (comp_d) {
    j = 0ULL;
    while (j < p) { w[pos] = (u64)st->comp_id[j]; pos = pos + 1ULL; j = j + 1ULL; }
  }
  u64 n_events = 0ULL; u64 m = 0ULL;
  while (m < st->plen) {
    u64 k = st->pnnz[m];
    if (pos + 2ULL + 2ULL * k > cap_w) { return false; }
    w[pos] = L0F_OP_SPARSE_BETA; pos = pos + 1ULL;
    w[pos] = k; pos = pos + 1ULL;
    u64 r = 0ULL;
    while (r < k) {
      w[pos] = (u64)st->psupp[m * st->k_cap + r]; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(st->pvals[m * st->k_cap + r]); pos = pos + 1ULL;
      r = r + 1ULL;
    }
    n_events = n_events + 1ULL; m = m + 1ULL;
  }
  if (st->rscr_len > 0u && st->rscr_theta != 0xFFFFFFFFu) {
    u64 nf = (u64)st->rscr_len;
    if (pos + 3ULL + nf + n > cap_w) { return false; }
    const f64 *th = st->em_th + (u64)st->rscr_theta * (n + 1ULL);
    w[pos] = L0F_OP_SCREEN; pos = pos + 1ULL;
    w[pos] = c0_f64_to_bits(th[0]); pos = pos + 1ULL;
    w[pos] = nf; pos = pos + 1ULL;
    u64 fi = 0ULL;
    while (fi < nf) {
      w[pos] = (u64)st->fix_vars[(u64)st->rscr_off + fi]; pos = pos + 1ULL;
      fi = fi + 1ULL;
    }
    pos = l0f_wr_theta(w, pos, th, n);
    n_events = n_events + 1ULL;
  }
  if (st->em_dcap < 2ULL) { return false; }
  u64 dsp = 1ULL; u64 max_depth = 1ULL; st->em_dfs[0] = 0u;
  while (dsp > 0ULL) {
    if (dsp > max_depth) { max_depth = dsp; }
    dsp = dsp - 1ULL; u32 nid = st->em_dfs[dsp];
    if ((u64)nid >= st->tree_len) { return false; }
    const L0fMeta *em = st->em_m + nid;
    if (em->collapse_op == 1u) {
      if (pos + 1ULL > cap_w) { return false; }
      w[pos] = L0F_OP_COLLAPSE0; pos = pos + 1ULL; n_events = n_events + 1ULL;
    } else if (em->collapse_op == 2u) {
      if (pos + 1ULL > cap_w) { return false; }
      w[pos] = L0F_OP_COLLAPSE1; pos = pos + 1ULL; n_events = n_events + 1ULL;
    }
    if (em->kind == L0F_K_INFEAS) {
      if (pos + 1ULL > cap_w) { return false; }
      w[pos] = L0F_OP_INFEAS; pos = pos + 1ULL; n_events = n_events + 1ULL;
    } else if (em->kind == L0F_K_CLOSED_LEAF) {
      if (em->theta_slot == 0xFFFFFFFFu || pos + 2ULL + n > cap_w) { return false; }
      const f64 *th = st->em_th + (u64)em->theta_slot * (n + 1ULL);
      u64 k1_leaf = l0f_reconstruct(st, nid);
      if (em->collapse_op == 1u) {
        j = 0ULL;
        while (j < p) {
          if (st->c_asn[j] == L0F_UND) { st->c_asn[j] = L0F_FX0; }
          j = j + 1ULL;
        }
      } else if (em->collapse_op == 2u) {
        j = 0ULL;
        while (j < p) {
          if (st->c_asn[j] == L0F_UND) {
            st->c_asn[j] = L0F_FX1; k1_leaf = k1_leaf + 1ULL;
          }
          j = j + 1ULL;
        }
      }
      u64 hit_m = st->plen; u64 mi = 0ULL;
      while (mi < st->plen) {
        if (st->pnnz[mi] == k1_leaf) {
          bool ok_m = true; u64 r = 0ULL;
          while (r < k1_leaf) {
            if (st->c_asn[st->psupp[mi * st->k_cap + r]] != L0F_FX1) {
              ok_m = false; break;
            }
            r = r + 1ULL;
          }
          if (ok_m) { hit_m = mi; break; }
        }
        mi = mi + 1ULL;
      }
      if (hit_m < st->plen) {
        w[pos] = L0F_OP_CLOSE_LEAF; pos = pos + 1ULL; w[pos] = hit_m; pos = pos + 1ULL;
      } else {
        w[pos] = L0F_OP_DUAL_PRUNE; pos = pos + 1ULL;
        w[pos] = c0_f64_to_bits(0.0); pos = pos + 1ULL;
      }
      pos = l0f_wr_theta(w, pos, th, n);
      n_events = n_events + 1ULL;
    } else if (em->kind == L0F_K_OPEN || em->kind == L0F_K_PRUNED) {
      if (em->theta_slot == 0xFFFFFFFFu || pos + 2ULL + n > cap_w) { return false; }
      const f64 *th = st->em_th + (u64)em->theta_slot * (n + 1ULL);
      w[pos] = L0F_OP_DUAL_PRUNE; pos = pos + 1ULL;
      w[pos] = c0_f64_to_bits(th[0]); pos = pos + 1ULL;
      pos = l0f_wr_theta(w, pos, th, n);
      n_events = n_events + 1ULL;
    } else if (em->kind == L0F_K_BRANCH) {
      if (pos + 2ULL > cap_w || dsp + 2ULL > st->em_dcap) { return false; }
      w[pos] = L0F_OP_BRANCH; pos = pos + 1ULL;
      w[pos] = (u64)em->bvar; pos = pos + 1ULL; n_events = n_events + 1ULL;
      st->em_dfs[dsp] = em->child1; dsp = dsp + 1ULL;
      st->em_dfs[dsp] = em->child0; dsp = dsp + 1ULL;
      if (dsp > max_depth) { max_depth = dsp; }
    } else { return false; }
  }
  if (max_depth > p + 2ULL) { max_depth = p + 2ULL; }
  u64 hdr_flags = (exact_k ? L0F_C1_FLAG_EXACT_K : 0ULL) |
                  (comp_d ? L0F_C1_FLAG_COMP_DIST : 0ULL) |
                  (min_eff ? L0F_C1_FLAG_MIN_EFF : 0ULL) |
                  (st->pool_m << 8ULL) | (max_depth << 16ULL);
  w[0] = L0F_C1_MAGIC; w[1] = L0F_C1_VER;
  w[2] = c0_f64_to_bits(st->tol_abs); w[3] = hdr_flags;
  w[4] = st->k_cap; w[5] = c0_f64_to_bits(min_eff ? st->delta_min : 0.0);
  w[6] = comp_d ? st->n_comps : 0ULL; w[7] = n_events;
  st->c1_len = pos * 8ULL;
  l0f_wr_u64(st->c1_ptr, 0ULL, st->c1_len);
  return true;
}
/* 8. Best-First Branch-and-Bound Core & Canonical 6-Arg Entrypoint */
BWEN_FN void l0f_close_leaf(L0fSt *st, u32 nid, const u8 *assign, u64 k1) {
  const L0fProb *prob = st->prob; u64 p = prob->p; u64 n_pad = st->n_pad;
  bool exact_k = (st->flags & L0F32_FLAG_EXACT_K) != 0ULL;
  bool min_eff = (st->flags & L0F32_FLAG_MIN_EFFECT) != 0ULL && st->delta_min > 0.0;
  if (k1 > st->k_cap || (exact_k && k1 != st->k_cap)) {
    if (st->em_on != 0ULL) { st->em_m[nid].kind = L0F_K_INFEAS; }
    return;
  }
  u64 m = 0ULL; u64 j = 0ULL;
  while (j < p) {
    if (assign[j] == L0F_FX1) {
      if ((min_eff && prob->lo[j] > -st->delta_min && prob->hi[j] < st->delta_min) ||
          (!min_eff && prob->lo[j] == 0.0 && prob->hi[j] == 0.0)) {
        if (st->em_on != 0ULL) { st->em_m[nid].kind = L0F_K_INFEAS; }
        return;
      }
      st->cs1[m] = (u32)j; m = m + 1ULL;
    }
    j = j + 1ULL;
  }
  (void)l0f_solve_active_qp(st, st->cs1, m, st->cv1);
  u64 i = 0ULL;
  while (i < n_pad) { st->th_pad[i] = st->y_pad[i]; i = i + 1ULL; }
  u64 k_nz = 0ULL; u64 r = 0ULL;
  while (r < m) {
    f64 bv = st->cv1[r];
    if (bv != 0.0) {
      l0f_axpy(st->th_pad, prob->X32 + (u64)st->cs1[r] * n_pad, -bv, n_pad);
      st->cs2[k_nz] = st->cs1[r]; st->cv2[k_nz] = bv;
      k_nz = k_nz + 1ULL;
    }
    r = r + 1ULL;
  }
  (void)l0f_pool_try_insert(st, st->cs2, st->cv2, k_nz);
  if ((exact_k || st->pool_m > 1ULL) && k_nz < m) {
    u64 nm = 0ULL; r = 0ULL;
    while (r < m) {
      u64 ci = (u64)st->cs1[r]; f64 bv = st->cv1[r];
      if (bv == 0.0 || (min_eff && iv_abs(bv) < st->delta_min)) {
        f64 sc = 1.0 + st->cn2[ci] + prob->rho[ci] + iv_abs(st->xty[ci]);
        f64 eps = (1e-12 * ((st->tol > 0.0 && st->tol < 1.0) ? st->tol : 1e-6)) / sc;
        if (!(eps > 0.0)) { eps = 1e-300; }
        if (min_eff && eps < st->delta_min) { eps = st->delta_min; }
        if (prob->hi[ci] > 0.0 && eps <= prob->hi[ci]) { bv = eps; }
        else if (prob->lo[ci] < 0.0 && -eps >= prob->lo[ci]) { bv = -eps; }
      }
      st->cs2[nm] = (u32)ci; st->cv2[nm] = bv; nm = nm + 1ULL;
      r = r + 1ULL;
    }
    if (nm == m) { (void)l0f_pool_try_insert(st, st->cs2, st->cv2, nm); }
  }
  st->tmp_a = 0.0;
  f64 d_lo = l0f_cert_dual_lower(st, assign, k1, st->th_pad, &st->tmp_a);
  if (iv_is_finite(d_lo) && d_lo < st->min_D_lo) { st->min_D_lo = d_lo; }
  if (st->em_on != 0ULL) {
    st->em_m[nid].theta_slot = l0f_save_theta(st, 0.0, st->th_pad);
    st->em_m[nid].kind = L0F_K_CLOSED_LEAF;
  }
}
BWEN_FN bool l0f_bnb_solve(L0fSt *st) {
  const L0fProb *prob = st->prob;
  u64 n = prob->n; u64 p = prob->p; u64 n_pad = st->n_pad;
  bool exact_k = (st->flags & L0F32_FLAG_EXACT_K) != 0ULL;
  bool comp_d = (st->flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL && st->comp_id != NULL;
  bool min_eff = (st->flags & L0F32_FLAG_MIN_EFFECT) != 0ULL && st->delta_min > 0.0;
  u64 i = 0ULL;
  while (i < n) { st->y_pad[i] = prob->y[i]; i = i + 1ULL; }
  while (i < n_pad) { st->y_pad[i] = 0.0; i = i + 1ULL; }
  st->y2 = l0f_dot_f64(st->y_pad, st->y_pad, n_pad);
  if (!iv_is_finite(st->y2)) { return false; }
  f64 nf = (f64)n; f64 nu_hi = f64_mul_hi(nf, iv_u());
  f64 denom_lo = f64_sub_lo(1.0, nu_hi);
  if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) { return false; }
  st->n_coeff_hi = f64_div_hi(nu_hi, denom_lo);
  st->f32_coeff_hi = f64_add_hi(st->n_coeff_hi, L0F_QEPS);
  st->eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
  u64 j = 0ULL;
  while (j < p) {
    l0f_norm2_xty(prob->X32 + j * n_pad, st->y_pad, n_pad, &st->tmp_a, &st->tmp_b);
    if (!iv_is_finite(st->tmp_a) || !iv_is_finite(st->tmp_b)) { return false; }
    st->cn2[j] = st->tmp_a;
    f64 cn_hi = f64_sqrt_hi(f64_add_hi(f64_mul_hi(1.0001, st->tmp_a), st->eta_n));
    if (!iv_is_finite(cn_hi)) { return false; }
    st->cn_hi[j] = cn_hi; st->xty[j] = st->tmp_b; st->xtr[j] = st->tmp_b;
    st->r_asn[j] = L0F_UND; st->bbest[j] = 0.0; st->bcand[j] = 0.0;
    st->surv[j] = (u32)j; j = j + 1ULL;
  }
  st->p_surv = p; st->plen = 0ULL;
  st->best_phi = iv_pinf(); st->cut_phi = iv_pinf(); st->min_D_lo = iv_pinf();
  st->tree_len = 0ULL; st->heap_len = 0ULL; st->fix_len = 0ULL; st->n_exp = 0ULL;
  st->rscr_theta = 0xFFFFFFFFu; st->rscr_off = 0u; st->rscr_len = 0u;
  l0f_run_heuristics(st);
  if (st->plen == 0ULL || !iv_is_finite(st->best_phi)) { return false; }
  f64 bsc = (iv_abs(st->best_phi) > 1.0) ? iv_abs(st->best_phi) : 1.0;
  st->tol_abs = ((st->flags & L0F32_FLAG_REL_TOL) != 0ULL) ? f64_mul_hi(st->tol, bsc) : st->tol;
  if (!iv_is_finite(st->tol_abs) || st->tol_abs < 0.0) { st->tol_abs = 0.0; }
  /* Tune optimal root dual multiplier mu via z_sum bisection */
  f64 mu_est = (st->best_phi > 1e-12) ? (st->best_phi / (f64)st->k_cap)
                                      : (1e-6 * (1.0 + st->y2) / (f64)st->k_cap);
  f64 root_d = iv_ninf(); f64 root_mu = mu_est; f64 root_cd_mu = mu_est;
  f64 lo_mu = 0.0; f64 hi_mu = iv_pinf(); f64 cur_mu = mu_est;
  u64 rstep = 0ULL;
  while (rstep < 10ULL) {
    j = 0ULL; while (j < p) { st->bcand[j] = st->bbest[j]; j = j + 1ULL; }
    l0f_eval_node(st, st->r_asn, 0ULL, cur_mu, 6ULL);
    if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > root_d) {
      root_d = st->ev_D_lo; root_mu = st->ev_mu; root_cd_mu = cur_mu;
      i = 0ULL; while (i < n_pad) { st->r_pad[i] = st->th_pad[i]; i = i + 1ULL; }
    }
    if (st->ev_pr != 0ULL) { break; }
    if (st->ev_z_sum > (f64)st->k_cap) {
      lo_mu = cur_mu;
      cur_mu = iv_is_finite(hi_mu) ? c0_f64_sqrt(lo_mu * hi_mu) : (cur_mu * 4.0);
    } else {
      hi_mu = cur_mu;
      cur_mu = (lo_mu > 0.0) ? c0_f64_sqrt(lo_mu * hi_mu) : (cur_mu * 0.25);
    }
    if (lo_mu > 0.0 && iv_is_finite(hi_mu) && hi_mu <= lo_mu * 1.25) { break; }
    rstep = rstep + 1ULL;
  }
  if (st->ev_pr == 0ULL && iv_is_finite(root_d)) {
    i = 0ULL; while (i < n_pad) { st->th_pad[i] = st->r_pad[i]; i = i + 1ULL; }
    st->tmp_a = root_mu;
    root_d = l0f_cert_dual_lower(st, st->r_asn, 0ULL, st->th_pad, &st->tmp_a);
    root_mu = st->tmp_a;
  }
  if (st->ev_pr == 0ULL) {
    u32 r_len = l0f_try_screen(st, st->r_asn, root_d, root_mu);
    if (r_len > 0u) {
      st->rscr_theta = l0f_save_theta(st, root_mu, st->th_pad);
      st->rscr_off = st->tmp_u32; st->rscr_len = r_len;
      u64 ns = 0ULL; j = 0ULL;
      while (j < p) {
        if (st->r_asn[j] != L0F_FX0) { st->surv[ns] = (u32)j; ns = ns + 1ULL; }
        j = j + 1ULL;
      }
      st->p_surv = ns;
      l0f_eval_node(st, st->r_asn, 0ULL, root_cd_mu, 6ULL);
      root_d = st->ev_D_lo; root_mu = st->ev_mu;
    }
  }
  st->tree_len = 1ULL; st->n_exp = 1ULL;
  st->tree[0].D_lo = root_d; st->tree[0].mu_hint = root_cd_mu;
  st->tree[0].parent = 0xFFFFFFFFu; st->tree[0].bvar = 0u;
  st->tree[0].depth = 0u; st->tree[0].bval = 0u; st->tree[0].k1 = 0u;
  l0f_init_em_m(st, 0u);
  if (st->ev_pr != 0ULL) {
    st->min_D_lo = root_d;
    if (st->em_on != 0ULL) {
      st->em_m[0].theta_slot = l0f_save_theta(st, root_mu, st->th_pad);
      st->em_m[0].kind = L0F_K_PRUNED;
    }
    return true;
  }
  l0f_heap_push(st, 0u, root_d);
  while (st->heap_len > 0ULL) {
    if (st->n_exp >= st->max_nodes || st->tree_len + 2ULL >= st->tree_cap) {
      return false;
    }
    u32 nid = l0f_heap_pop(st); f64 nd_d = st->tree[nid].D_lo;
    if (st->em_on == 0ULL && st->plen == st->pool_m &&
        iv_is_finite(nd_d) && iv_is_finite(st->cut_phi)) {
      f64 gap_hi = f64_sub_hi(st->cut_phi, nd_d);
      if (iv_is_finite(gap_hi) && gap_hi <= st->tol_abs) {
        if (nd_d < st->min_D_lo) { st->min_D_lo = nd_d; }
        continue;
      }
    }
    u64 k1 = l0f_reconstruct(st, nid);
    u64 n_und = 0ULL; bool box_inf = false; j = 0ULL;
    while (j < p) {
      u8 s = st->c_asn[j];
      if (s == L0F_FX1) {
        if ((min_eff && prob->lo[j] > -st->delta_min && prob->hi[j] < st->delta_min) ||
            (!min_eff && prob->lo[j] == 0.0 && prob->hi[j] == 0.0)) { box_inf = true; }
      } else if (s == L0F_UND) { n_und = n_und + 1ULL; }
      j = j + 1ULL;
    }
    if (box_inf || k1 > st->k_cap || (exact_k && k1 + n_und < st->k_cap)) {
      if (st->em_on != 0ULL) { st->em_m[nid].kind = L0F_K_INFEAS; }
      continue;
    }
    if (k1 == st->k_cap && n_und > 0ULL) {
      j = 0ULL;
      while (j < p) {
        if (st->c_asn[j] == L0F_UND) { st->c_asn[j] = L0F_FX0; }
        j = j + 1ULL;
      }
      n_und = 0ULL;
      if (st->em_on != 0ULL) { st->em_m[nid].collapse_op = 1u; }
    } else if (exact_k && k1 + n_und == st->k_cap && n_und > 0ULL) {
      j = 0ULL;
      while (j < p) {
        if (st->c_asn[j] == L0F_UND) { st->c_asn[j] = L0F_FX1; }
        j = j + 1ULL;
      }
      k1 = st->k_cap; n_und = 0ULL;
      if (st->em_on != 0ULL) { st->em_m[nid].collapse_op = 2u; }
    }
    if (n_und == 0ULL) { l0f_close_leaf(st, nid, st->c_asn, k1); continue; }
    l0f_eval_node(st, st->c_asn, k1, st->tree[nid].mu_hint, 4ULL);
    if (st->ev_pr != 0ULL) {
      if (st->ev_D_lo < st->min_D_lo) { st->min_D_lo = st->ev_D_lo; }
      if (st->em_on != 0ULL) {
        st->em_m[nid].theta_slot = l0f_save_theta(st, st->ev_mu, st->th_pad);
        st->em_m[nid].kind = L0F_K_PRUNED;
      }
      continue;
    }
    u32 bv = st->ev_bv;
    if ((u64)bv >= p || st->c_asn[bv] != L0F_UND) {
      j = 0ULL;
      while (j < p) {
        if (st->c_asn[j] == L0F_UND) { bv = (u32)j; break; }
        j = j + 1ULL;
      }
      if ((u64)bv >= p) { l0f_close_leaf(st, nid, st->c_asn, k1); continue; }
    }
    u32 c0 = (u32)st->tree_len; u32 c1 = c0 + 1u; st->tree_len = st->tree_len + 2ULL;
    l0f_init_em_m(st, c0); l0f_init_em_m(st, c1);
    if (st->em_on != 0ULL) {
      st->em_m[nid].kind = L0F_K_BRANCH; st->em_m[nid].bvar = bv;
      st->em_m[nid].child0 = c0; st->em_m[nid].child1 = c1;
    }
    st->c_asn[bv] = L0F_FX1;
    if (comp_d) {
      u32 cid = st->comp_id[bv]; j = 0ULL;
      while (j < p) {
        if (j != (u64)bv && st->comp_id[j] == cid) { st->c_asn[j] = L0F_FX0; }
        j = j + 1ULL;
      }
    }
    l0f_eval_child(st, c0, nid, bv, L0F_FX1, k1 + 1ULL);
    (void)l0f_reconstruct(st, nid);
    st->c_asn[bv] = L0F_FX0;
    l0f_eval_child(st, c1, nid, bv, L0F_FX0, k1);
  }
  return true;
}
BWEN_FN u64 bwen_l0_card_f32_solve_bytes(const u8 *prob_buf, u64 plen,
                                         const u8 *cfg_buf, u64 clen,
                                         u8 *work, u64 wlen) {
  if (work == NULL || wlen < L0F32_OUT_HDR_BYTES || (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  l0f_wr_u64(work, 0ULL, 0ULL); l0f_wr_f64(work, 8ULL, iv_ninf());
  l0f_wr_f64(work, 16ULL, iv_pinf()); l0f_wr_f64(work, 24ULL, iv_pinf());
  l0f_wr_u64(work, 32ULL, 7ULL); l0f_wr_u64(work, 40ULL, 0ULL);
  l0f_wr_u64(work, 48ULL, 0ULL); l0f_wr_u64(work, 56ULL, 0ULL);
  if (prob_buf == NULL || plen < L0F32_BWF1_HDR_BYTES ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL || cfg_buf == NULL ||
      clen < L0F32_CFG_HDR_BYTES || (((u64)cfg_buf | clen) & 7ULL) != 0ULL) { return 0ULL; }
  f64 tol = l0f_rd_f64(cfg_buf, 0ULL); u64 max_nodes = l0f_rd_u64(cfg_buf, 8ULL);
  u64 flags = l0f_rd_u64(cfg_buf, 16ULL); u64 k_cap = l0f_rd_u64(cfg_buf, 24ULL);
  u64 pool_m = l0f_rd_u64(cfg_buf, 32ULL);
  f64 dmin = ((flags & L0F32_FLAG_MIN_EFFECT) != 0ULL) ? l0f_rd_f64(cfg_buf, 48ULL) : 0.0;
  if (!iv_is_finite(tol) || tol < 0.0) { return 0ULL; }
  if (max_nodes == 0ULL) { max_nodes = L0F_DEFN; }
  if (pool_m == 0ULL) { pool_m = 1ULL; }
  u64 n = l0f_rd_u64(prob_buf, 16ULL); u64 p = l0f_rd_u64(prob_buf, 24ULL);
  u64 base = bwen_l0_card_f32_work_bytes(n, p, k_cap, pool_m);
  if (base == 0ULL || wlen < base) { return 0ULL; }
  u64 n_pad = (n + 3ULL) & ~3ULL; u64 ps = l0f_align8(p); u64 off = L0F32_OUT_HDR_BYTES;
  f64 *bbest = (f64 *)(work + off); off = off + p * 8ULL;
  f64 *pphi = (f64 *)(work + off); off = off + pool_m * 8ULL;
  u64 *pnnz = (u64 *)(work + off); off = off + pool_m * 8ULL;
  u32 *psupp = (u32 *)(work + off); off = off + l0f_align8(pool_m * k_cap * 4ULL);
  f64 *pvals = (f64 *)(work + off); off = off + pool_m * k_cap * 8ULL;
  L0fProb *prob = (L0fProb *)(work + off);
  off = off + l0f_align8((u64)sizeof(L0fProb));
  L0fSt *st = (L0fSt *)(work + off);
  off = off + l0f_align8((u64)sizeof(L0fSt));
  if (!l0f_parse_bwf1(prob_buf, plen, prob)) { l0f_wr_u64(work, 32ULL, 1ULL); return 0ULL; }
  st->prob = prob; st->tol = tol; st->delta_min = dmin; st->max_nodes = max_nodes;
  st->flags = flags; st->k_cap = k_cap; st->pool_m = pool_m; st->p_stride = ps; st->n_pad = n_pad;
  st->bbest = bbest; st->pphi = pphi;
  st->pnnz = pnnz; st->psupp = psupp; st->pvals = pvals;
  st->y_pad = (f64 *)(work + off); off = off + n_pad * 8ULL;
  st->r_pad = (f64 *)(work + off); off = off + n_pad * 8ULL;
  st->th_pad = (f64 *)(work + off); off = off + n_pad * 8ULL;
  st->lam0_buf = (f64 *)(work + off); off = off + p * 8ULL;
  st->cn2 = (f64 *)(work + off); off = off + p * 8ULL;
  st->cn_hi = (f64 *)(work + off); off = off + p * 8ULL;
  st->xty = (f64 *)(work + off); off = off + p * 8ULL;
  st->xtr = (f64 *)(work + off); off = off + p * 8ULL;
  st->cj_buf = (f64 *)(work + off); off = off + p * 8ULL;
  st->g_scores = (f64 *)(work + off); off = off + p * 8ULL;
  st->cl_g = (f64 *)(work + off); off = off + p * 8ULL;
  st->bcand = (f64 *)(work + off); off = off + p * 8ULL;
  st->surv = (u32 *)(work + off); off = off + l0f_align8(p * 4ULL);
  st->r_asn = work + off; off = off + ps;
  st->c_asn = work + off; off = off + ps;
  st->in_act = work + off; off = off + ps;
  st->ws_idx = (u32 *)(work + off); off = off + l0f_align8(L0F_MAX_WS * 4ULL);
  st->ws_bw = (f64 *)(work + off); off = off + L0F_MAX_WS * 8ULL;
  st->ws_grad = (f64 *)(work + off); off = off + L0F_MAX_WS * 8ULL;
  st->qp_rhs = (f64 *)(work + off); off = off + L0F_MAX_WS * 8ULL;
  st->G_ws = (f64 *)(work + off); off = off + L0F_MAX_WS * L0F_MAX_WS * 8ULL;
  st->cs1 = (u32 *)(work + off); off = off + l0f_align8((L0F_MAX_K + 4ULL) * 4ULL);
  st->cs2 = (u32 *)(work + off); off = off + l0f_align8((L0F_MAX_K + 4ULL) * 4ULL);
  st->cv1 = (f64 *)(work + off); off = off + (L0F_MAX_K + 4ULL) * 8ULL;
  st->cv2 = (f64 *)(work + off); off = off + (L0F_MAX_K + 4ULL) * 8ULL;
  st->tmp4_idx = (u32 *)(work + off); off = off + 32ULL;
  st->tmp4 = (f64 *)(work + off); off = off + 32ULL;
  st->top_heap = (f64 *)(work + off); off = off + (L0F_MAX_K + 4ULL) * 8ULL;
  st->tree = (L0fNode *)(work + off);
  off = off + L0F_MAX_TREE * l0f_align8((u64)sizeof(L0fNode));
  st->heap_id = (u32 *)(work + off); off = off + l0f_align8(L0F_MAX_TREE * 4ULL);
  st->heap_key = (f64 *)(work + off); off = off + L0F_MAX_TREE * 8ULL;
  st->fix_vars = (u32 *)(work + off); off = off + l0f_align8(L0F_MAX_FIX * 4ULL);
  st->path_buf = (u32 *)(work + off);
  st->tree_cap = L0F_MAX_TREE; st->fix_cap = L0F_MAX_FIX;
  if (clen >= L0F32_CFG_HDR_BYTES + p * 8ULL) {
    st->lam0 = (const f64 *)(cfg_buf + L0F32_CFG_HDR_BYTES);
  } else {
    u64 j = 0ULL; while (j < p) { st->lam0_buf[j] = 0.0; j = j + 1ULL; }
    st->lam0 = st->lam0_buf;
  }
  st->comp_id = NULL; st->n_comps = 0ULL;
  if ((flags & L0F32_FLAG_COMP_DISTINCT) != 0ULL &&
      clen >= L0F32_CFG_HDR_BYTES + p * 8ULL + l0f_align8(p * 4ULL)) {
    st->comp_id = (const u32 *)(cfg_buf + L0F32_CFG_HDR_BYTES + p * 8ULL);
    u64 nc = 0ULL; u64 j = 0ULL;
    while (j < p) {
      if ((u64)st->comp_id[j] + 1ULL > nc) { nc = (u64)st->comp_id[j] + 1ULL; }
      j = j + 1ULL;
    }
    if (nc > p) { return 0ULL; }
    st->n_comps = nc;
  }
  st->em_on = 0ULL; st->c1_ptr = NULL; st->c1_cap = 0ULL;
  st->c1_len = 0ULL; st->em_tlen = 0ULL;
  if ((flags & L0F32_FLAG_EMIT_L0C1) != 0ULL && wlen > base + 4096ULL) {
    u64 extra = wlen - base;
    u64 meta_sz = L0F_MAX_TREE * l0f_align8((u64)sizeof(L0fMeta));
    u64 dfs_sz = l0f_align8((p + 16ULL) * 4ULL);
    if (extra > meta_sz + dfs_sz + 8192ULL) {
      u64 rem = extra - meta_sz - dfs_sz;
      u64 cert_cap = (rem / 2ULL) & ~7ULL;
      u64 th_slots = ((rem - cert_cap) & ~7ULL) / ((n + 1ULL) * 8ULL);
      if (cert_cap >= 1024ULL && th_slots >= 4ULL) {
        st->c1_ptr = work + base; st->c1_cap = cert_cap;
        l0f_wr_u64(st->c1_ptr, 0ULL, 0ULL);
        u64 eo = base + cert_cap;
        st->em_m = (L0fMeta *)(work + eo); eo = eo + meta_sz;
        st->em_dfs = (u32 *)(work + eo); eo = eo + dfs_sz;
        st->em_dcap = p + 16ULL;
        st->em_th = (f64 *)(work + eo); st->em_tcap = th_slots;
        st->em_on = 1ULL;
      }
    }
  }
  bool ok = l0f_bnb_solve(st);
  if (ok && st->em_on != 0ULL && !l0f_emit_l0c1(st)) { ok = false; }
  f64 gap_hi = (iv_is_finite(st->best_phi) && iv_is_finite(st->min_D_lo))
    ? f64_sub_hi(st->best_phi, st->min_D_lo) : iv_pinf();
  if (gap_hi < 0.0) { gap_hi = 0.0; }
  l0f_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  l0f_wr_f64(work, 8ULL, st->min_D_lo);
  l0f_wr_f64(work, 16ULL, st->best_phi);
  l0f_wr_f64(work, 24ULL, gap_hi);
  l0f_wr_u64(work, 32ULL, ok ? 0ULL : 6ULL);
  l0f_wr_u64(work, 40ULL, st->n_exp);
  l0f_wr_u64(work, 48ULL, st->plen);
  l0f_wr_u64(work, 56ULL, st->c1_len);
  return ok ? 1ULL : 0ULL;
}
#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_F32_H */
