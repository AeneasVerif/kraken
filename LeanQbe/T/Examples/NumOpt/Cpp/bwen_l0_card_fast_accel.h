#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_ACCEL_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_ACCEL_H

/*
 * bwen_l0_card_fast_accel.h - Stage-1 C0++/C++17 accelerated Branch-and-Bound helpers for:
 *   Ext 1: Cardinality-capped / exact-cardinality L0-BWEN (||beta||_0 <= K or == K)
 *   Ext 2: Exact cardinality regularization paths (q = 1..Q_max)
 *   Ext 3: Single-pass Best-M diverse Rashomon pool (pool_M in [1, 64])
 *
 * Strict LeanQbe C0 rules: <= 6 args/fn, 0 `for`, 0 recursion, 0 heap alloc,
 * 0 `&local`, 0 local arrays, no f64 in multi-return tuples, <= 100 cols.
 */

#include "bwen_checker.h"

#if !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
#include <time.h>
#endif

#define L0_CARD_FAST_MAX_P        16384ULL
#define L0_CARD_FAST_MAX_K        64ULL
#define L0_CARD_FAST_MAX_M        64ULL
#define L0_CARD_FAST_GRAM_P       256ULL
#define L0_CARD_FAST_CACHE_COLS   512ULL
#define L0_CARD_FAST_MAX_WS       64ULL
#define L0_CARD_FAST_MAX_TREE     131072ULL
#define L0_CARD_FAST_MAX_FIX      524288ULL
#define L0_CARD_FAST_DEF_NODES    200000ULL
#define L0_CARD_FAST_CFG_HDR      56ULL
#define L0_CARD_FAST_OUT_HDR      64ULL
#define L0_CARD_FAST_PATH_REC     64ULL

#define L0_CARD_FAST_FLAG_SCREEN        1ULL
#define L0_CARD_FAST_FLAG_EXACT_K       2ULL
#define L0_CARD_FAST_FLAG_REL_TOL       4ULL
#define L0_CARD_FAST_FLAG_GRAM          8ULL
#define L0_CARD_FAST_FLAG_STRONG        16ULL
#define L0_CARD_FAST_FLAG_COMP_DISTINCT 32ULL

#define L0_CARD_FAST_UNDEC        0u
#define L0_CARD_FAST_FIXED0       1u
#define L0_CARD_FAST_FIXED1       2u

typedef struct {
 f64 D_lo;
 f64 mu_hint;
 u32 parent;
 u32 bvar;
 u32 next_bvar;
 u32 fix_off;
 u16 fix_len;
 u8 bval;
 u8 k1;
} L0CardTreeNode;

typedef struct {
 u32 var;
 u32 val;
} L0CardFixOp;

typedef struct {
 BwenCertOut cert;
 const BwenProb *prob;
 const f64 *lam0;
 const u32 *comp_id;
 f64 tol;
 u64 max_nodes;
 u64 flags;
 u64 k_cap;
 u64 pool_m;
 u64 max_time_us;
 u64 start_us;
 u64 p_stride;
 u64 full_gram;
 u64 cache_cap;
 u64 cache_used;
 u64 cache_clock;
 u64 has_unbounded_l1;
 u64 is_pure_nnls;
 f64 y2;
 f64 y2_lo;
 f64 y2_hi;
 f64 n_coeff_hi;
 f64 eta_n;
 f64 *beta_best;
 f64 *pool_P_hi;
 u64 *pool_nnz;
 u32 *pool_supp;
 f64 *pool_vals;
 u64 pool_len;
 f64 best_P_hi;
 f64 cutoff_P_hi;
 f64 min_D_lo;
 f64 min_leaf_D_lo;
 f64 min_prune_D_lo;
 f64 max_gap_hi;
 f64 unc_D_lo;
 u64 unc_nnz;
 u64 nodes_explored;
 u64 timed_out;
 f64 *lam0_buf;
 f64 *col_norm2;
 f64 *col_norm2_lo;
 f64 *col_norm_iv_hi;
 f64 *xty;
 f64 *xty_lo;
 f64 *xty_hi;
 f64 *G_mat;
 f64 *G_err;
 u32 *slot_col;
 u64 *slot_stamp;
 i32 *col_to_slot;
 f64 *work_2n;
 f64 *r_buf;
 f64 *theta_buf;
 f64 *beta_cand;
 f64 *beta_tmp;
 f64 *beta_unc;
 f64 *xtr;
 f64 *g_scores;
 f64 *cl_g;
 u32 *surv;
 u64 n_comps;
 u64 p_surv;
 u64 surv_compacted;
 f64 *tau_pos;
 f64 *tau_neg;
 f64 *slope_pos;
 f64 *slope_neg;
 u8 *root_assign;
 u8 *cur_assign;
 u8 *in_ws;
 u8 *in_act;
 u8 *vis_flag;
 u32 *ws_idx;
 f64 *ws_bw;
 f64 *ws_grad;
 f64 *G_ws;
 f64 *chol_L;
 f64 *qp_rhs;
 f64 *qp_sol;
 f64 *qp_cur;
 u32 *qp_act;
 u32 *qp_in;
 u32 *sb_cands;
 f64 *sb_scores;
 f64 *sb_grad0;
 f64 *top_heap;
 u32 *cand_supp;
 f64 *cand_vals;
 u32 *cand_supp2;
 f64 *cand_vals2;
 u32 *pool_supp_tmp;
 f64 *pool_vals_tmp;
 u32 *best_supp;
 u32 *beam_supp;
 u32 *next_beam_supp;
 f64 *beam_obj;
 u32 *persp_cands;
 u64 persp_cands_len;
 u64 prev_supp_len;
 f64 *tmp4;
 f64 ev_D_fast;
 f64 ev_D_lo;
 f64 ev_mu_used;
 f64 ev_alpha;
 f64 ev_z_sum;
 u64 ev_pruned;
 u64 ev_ws_len;
 u64 ev_bvar;
 L0CardTreeNode *tree_nodes;
 u64 tree_cap;
 u64 tree_len;
 f64 *heap_lb;
 u32 *heap_nid;
 u64 heap_len;
 L0CardFixOp *fix_ops;
 u64 fix_cap;
 u64 fix_len;
} L0CardState;

static inline u64 l0c_now_us(void) {
#if !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
 struct timespec ts;
 clock_gettime(CLOCK_MONOTONIC, &ts);
 return (u64)ts.tv_sec * 1000000ULL + (u64)(ts.tv_nsec / 1000ULL);
#else
 return 0ULL;
#endif
}

static inline u64 l0c_time_exceeded(const L0CardState *st) {
 if (st->max_time_us == 0ULL) { return 0ULL; }
 u64 now = l0c_now_us();
 if (now >= st->start_us && (now - st->start_us) >= st->max_time_us) { return 1ULL; }
 return 0ULL;
}

static inline f64 l0c_tol_eff(const L0CardState *st, f64 ref_val) {
 if ((st->flags & L0_CARD_FAST_FLAG_REL_TOL) == 0ULL) { return st->tol; }
 f64 mag = iv_abs(ref_val);
 f64 scale = (mag > 1.0) ? mag : 1.0;
 return st->tol * scale;
}

BWEN_FN void l0c_topk_push(L0CardState *st, u64 *cnt_io, u64 cap, u32 id, f64 sc) {
 u64 cnt = *cnt_io;
 if (cnt < cap) {
  st->sb_cands[cnt] = id;
  st->sb_scores[cnt] = sc;
  cnt = cnt + 1ULL;
  *cnt_io = cnt;
 } else if (cap > 0ULL && sc > st->sb_scores[cap - 1ULL]) {
  st->sb_cands[cap - 1ULL] = id;
  st->sb_scores[cap - 1ULL] = sc;
 } else {
  return;
 }
 u64 pos = cnt - 1ULL;
 while (pos > 0ULL && st->sb_scores[pos] > st->sb_scores[pos - 1ULL]) {
  f64 ts = st->sb_scores[pos];
  u32 tc = st->sb_cands[pos];
  st->sb_scores[pos] = st->sb_scores[pos - 1ULL];
  st->sb_cands[pos] = st->sb_cands[pos - 1ULL];
  st->sb_scores[pos - 1ULL] = ts;
  st->sb_cands[pos - 1ULL] = tc;
  pos = pos - 1ULL;
 }
}

/* 1. Exact 8-byte aligned scratch buffer size for solve_bytes */
BWEN_FN u64 bwen_l0_card_fast_work_bytes(u64 n, u64 p, u64 k_max, u64 pool_m) {
 if (n == 0ULL || p == 0ULL || n > BWEN_MAX_DIM || p > L0_CARD_FAST_MAX_P) { return 0ULL; }
 if (k_max == 0ULL || k_max > p || k_max > L0_CARD_FAST_MAX_K) { return 0ULL; }
 if (pool_m == 0ULL || pool_m > L0_CARD_FAST_MAX_M) { return 0ULL; }
 if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) { return 0ULL; }
 u64 ps = bwen_align8(p);
 u64 sz = L0_CARD_FAST_OUT_HDR;
 sz = sz + p * 8ULL + pool_m * 16ULL;
 sz = sz + bwen_align8(pool_m * k_max * 4ULL) + pool_m * k_max * 8ULL;
 sz = sz + bwen_align8((u64)sizeof(BwenProb)) + bwen_align8((u64)sizeof(L0CardState));
 sz = sz + 7ULL * p * 8ULL;
 if (p <= L0_CARD_FAST_GRAM_P) {
  sz = sz + 2ULL * p * p * 8ULL;
 } else {
  sz = sz + L0_CARD_FAST_CACHE_COLS * p * 8ULL;
  sz = sz + bwen_align8(L0_CARD_FAST_CACHE_COLS * 4ULL) + L0_CARD_FAST_CACHE_COLS * 8ULL;
  sz = sz + bwen_align8(p * 4ULL);
 }
 sz = sz + 4ULL * n * 8ULL + 12ULL * p * 8ULL + 5ULL * ps;
 sz = sz + 15ULL * L0_CARD_FAST_MAX_WS * 8ULL;
 sz = sz + 2ULL * L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS * 8ULL;
 sz = sz + (L0_CARD_FAST_MAX_K + 4ULL) * 8ULL;
 sz = sz + 7ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
 sz = sz + 16ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
 sz = sz + L0_CARD_FAST_MAX_TREE * (u64)sizeof(L0CardTreeNode);
 sz = sz + L0_CARD_FAST_MAX_TREE * 16ULL;
 sz = sz + L0_CARD_FAST_MAX_FIX * (u64)sizeof(L0CardFixOp);
 return sz;
}

/* 2. Exact 8-byte aligned scratch buffer size for path_bytes (q = 1..q_max) */
BWEN_FN u64 bwen_l0_card_fast_path_work_bytes(u64 n, u64 p, u64 q_max) {
 u64 base = bwen_l0_card_fast_work_bytes(n, p, q_max, 1ULL);
 if (base == 0ULL) { return 0ULL; }
 return base + q_max * (L0_CARD_FAST_PATH_REC + p * 8ULL);
}

/* 3. Fast 3-tier SIMD dot product */
BWEN_FN f64 l0c_dot(const f64 *a, const f64 *b, u64 n) {
 f64 s = 0.0;
 u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
 if (n >= 16ULL) {
  v4f64 acc0 = c0_v4f64_zero();
  v4f64 acc1 = c0_v4f64_zero();
  u64 n8 = n & ~7ULL;
  while (i < n8) {
   acc0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc0);
   acc1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL), c0_v4f64_loadu(b + i + 4ULL), acc1);
   i = i + 8ULL;
  }
  v4f64 acc = c0_v4f64_add(acc0, acc1);
  u64 n4 = n & ~3ULL;
  while (i < n4) {
   acc = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), acc);
   i = i + 4ULL;
  }
  s = c0_v4f64_hsum(acc);
 }
 while (i < n) { s = c0_f64_fma(a[i], b[i], s); i = i + 1ULL; }
#else
 f64 s0 = 0.0; f64 s1 = 0.0;
 u64 n2 = n & ~1ULL;
 while (i < n2) {
  s0 = s0 + a[i] * b[i];
  s1 = s1 + a[i + 1ULL] * b[i + 1ULL];
  i = i + 2ULL;
 }
 s = s0 + s1;
 while (i < n) { s = s + a[i] * b[i]; i = i + 1ULL; }
#endif
 return s;
}

/* 4. Fused 4-column dot product against y/r */
BWEN_FN void l0c_dot4(const f64 *x_base, const f64 *y, u64 n, f64 *out4) {
 const f64 *x0 = x_base; const f64 *x1 = x_base + n;
 const f64 *x2 = x_base + 2ULL * n; const f64 *x3 = x_base + 3ULL * n;
 u64 i = 0ULL;
 f64 d0 = 0.0; f64 d1 = 0.0; f64 d2 = 0.0; f64 d3 = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
 if (n >= 16ULL) {
  v4f64 v0 = c0_v4f64_zero(); v4f64 v1 = c0_v4f64_zero();
  v4f64 v2 = c0_v4f64_zero(); v4f64 v3 = c0_v4f64_zero();
  u64 n4 = n & ~3ULL;
  while (i < n4) {
   v4f64 vy = c0_v4f64_loadu(y + i);
   v0 = c0_v4f64_fma(c0_v4f64_loadu(x0 + i), vy, v0);
   v1 = c0_v4f64_fma(c0_v4f64_loadu(x1 + i), vy, v1);
   v2 = c0_v4f64_fma(c0_v4f64_loadu(x2 + i), vy, v2);
   v3 = c0_v4f64_fma(c0_v4f64_loadu(x3 + i), vy, v3);
   i = i + 4ULL;
  }
  d0 = c0_v4f64_hsum(v0); d1 = c0_v4f64_hsum(v1);
  d2 = c0_v4f64_hsum(v2); d3 = c0_v4f64_hsum(v3);
 }
 while (i < n) {
  f64 yi = y[i];
  d0 = c0_f64_fma(x0[i], yi, d0); d1 = c0_f64_fma(x1[i], yi, d1);
  d2 = c0_f64_fma(x2[i], yi, d2); d3 = c0_f64_fma(x3[i], yi, d3);
  i = i + 1ULL;
 }
#else
 while (i < n) {
  f64 yi = y[i];
  d0 = d0 + x0[i] * yi; d1 = d1 + x1[i] * yi;
  d2 = d2 + x2[i] * yi; d3 = d3 + x3[i] * yi;
  i = i + 1ULL;
 }
#endif
 out4[0] = d0; out4[1] = d1; out4[2] = d2; out4[3] = d3;
}

/* Vectorized RN-even outward-rounded dot product matching iv_dot_f64 bounds */
BWEN_FN bool l0c_iv_dot_f64(const f64 *a, const f64 *b, u64 n, f64 *lo_out, f64 *hi_out) {
 if (n == 0ULL) { *lo_out = 0.0; *hi_out = 0.0; return true; }
 if (n >= IV64_DOT_MAX_N) { *lo_out = iv_ninf(); *hi_out = iv_pinf(); return false; }
 f64 s = 0.0;
 f64 abs_s = 0.0;
 u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
 if (n >= 16ULL) {
  v4f64 vs0 = c0_v4f64_zero(); v4f64 vs1 = c0_v4f64_zero();
  v4f64 va0 = c0_v4f64_zero(); v4f64 va1 = c0_v4f64_zero();
  u64 n8 = n & ~7ULL;
  while (i < n8) {
   v4f64 p0 = c0_v4f64_mul(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i));
   v4f64 p1 = c0_v4f64_mul(c0_v4f64_loadu(a + i + 4ULL), c0_v4f64_loadu(b + i + 4ULL));
   vs0 = c0_v4f64_add(vs0, p0);
   vs1 = c0_v4f64_add(vs1, p1);
   va0 = c0_v4f64_add(va0, c0_v4f64_abs(p0));
   va1 = c0_v4f64_add(va1, c0_v4f64_abs(p1));
   i = i + 8ULL;
  }
  v4f64 vs = c0_v4f64_add(vs0, vs1);
  v4f64 va = c0_v4f64_add(va0, va1);
  u64 n4 = n & ~3ULL;
  while (i < n4) {
   v4f64 p0 = c0_v4f64_mul(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i));
   vs = c0_v4f64_add(vs, p0);
   va = c0_v4f64_add(va, c0_v4f64_abs(p0));
   i = i + 4ULL;
  }
  s = c0_v4f64_hsum(vs);
  abs_s = c0_v4f64_hsum(va);
 }
#else
 f64 s0 = 0.0; f64 s1 = 0.0; f64 a0 = 0.0; f64 a1 = 0.0;
 u64 n2 = n & ~1ULL;
 while (i < n2) {
  f64 p0 = a[i] * b[i]; f64 p1 = a[i + 1ULL] * b[i + 1ULL];
  s0 = s0 + p0; s1 = s1 + p1;
  a0 = a0 + iv_abs(p0); a1 = a1 + iv_abs(p1);
  i = i + 2ULL;
 }
 s = s0 + s1; abs_s = a0 + a1;
#endif
 while (i < n) {
  f64 pi = a[i] * b[i];
  s = s + pi;
  abs_s = abs_s + iv_abs(pi);
  i = i + 1ULL;
 }
 if (!iv_is_finite(s) || !iv_is_finite(abs_s)) {
  *lo_out = iv_ninf(); *hi_out = iv_pinf(); return false;
 }
 if (abs_s == 0.0) {
  bool exact_zero = true;
  u64 k = 0ULL;
  while (k < n) {
   if (a[k] != 0.0 && b[k] != 0.0) { exact_zero = false; break; }
   k = k + 1ULL;
  }
  if (exact_zero) { *lo_out = 0.0; *hi_out = 0.0; return true; }
 }
 f64 nf = (f64)n;
 f64 nu_hi = f64_mul_hi(nf, iv_u());
 f64 denom_lo = f64_sub_lo(1.0, f64_mul_hi(2.0, nu_hi));
 if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) {
  *lo_out = iv_ninf(); *hi_out = iv_pinf(); return false;
 }
 f64 coeff_hi = f64_div_hi(nu_hi, denom_lo);
 f64 err_hi = f64_add_hi(f64_mul_hi(coeff_hi, abs_s), f64_mul_hi(nf, iv_eta()));
 f64 lo = f64_sub_lo(s, err_hi);
 f64 hi = f64_add_hi(s, err_hi);
 if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
  *lo_out = iv_ninf(); *hi_out = iv_pinf(); return false;
 }
 *lo_out = lo; *hi_out = hi;
 return true;
}

BWEN_FN bool l0c_iv_norm2_sq_f64(const f64 *a, u64 n, f64 *lo_out, f64 *hi_out) {
 if (!l0c_iv_dot_f64(a, a, n, lo_out, hi_out)) { return false; }
 if (*lo_out < 0.0) { *lo_out = 0.0; }
 return true;
}

BWEN_FN bool l0c_iv_dot_norm_f64(const f64 *a, const f64 *b, u64 n,
                                 f64 err_hi, f64 *lo_out, f64 *hi_out) {
 if (n == 0ULL) { *lo_out = 0.0; *hi_out = 0.0; return true; }
 if (n >= IV64_DOT_MAX_N || !iv_is_finite(err_hi) || !(err_hi >= 0.0)) {
  *lo_out = iv_ninf(); *hi_out = iv_pinf(); return false;
 }
 f64 s = l0c_dot(a, b, n);
 f64 lo = f64_sub_lo(s, err_hi);
 f64 hi = f64_add_hi(s, err_hi);
 if (!iv_is_finite(lo) || !iv_is_finite(hi)) {
  *lo_out = iv_ninf(); *hi_out = iv_pinf(); return false;
 }
 *lo_out = lo; *hi_out = hi;
 return true;
}

BWEN_FN bool l0c_validate_prob(const BwenProb *prob, const f64 *lam0) {
 if (!bwen_validate_prob(prob) || prob->n_groups != 0ULL ||
   prob->p > L0_CARD_FAST_MAX_P || lam0 == NULL) {
  return false;
 }
 u64 p = prob->p;
 u64 j = 0ULL;
 while (j < p) {
  if (!(prob->lo[j] <= 0.0 && 0.0 <= prob->hi[j])) { return false; }
  if (!iv_is_finite(lam0[j]) || !(lam0[j] >= 0.0)) { return false; }
  j = j + 1ULL;
 }
 return true;
}

static inline f64 l0c_fast_psi(const BwenProb *prob, u64 j, f64 s) {
 f64 lp = prob->lam_pos[j];
 f64 ln = prob->lam_neg[j];
 f64 rj = prob->rho[j];
 f64 lj = prob->lo[j];
 f64 hj = prob->hi[j];
 f64 best = 0.0;
 if (hj > 0.0 && s > lp) {
  f64 c = s - lp;
  if (rj == 0.0) {
   best = iv_is_finite(hj) ? (c * hj) : iv_pinf();
  } else if (iv_is_finite(hj) && c >= rj * hj) {
   best = c * hj - 0.5 * rj * hj * hj;
  } else {
   best = (c * c) / (2.0 * rj);
  }
 }
 f64 neg_b = -lj;
 if (neg_b > 0.0 && -s > ln) {
  f64 c = -s - ln;
  f64 v = 0.0;
  if (rj == 0.0) {
   v = iv_is_finite(neg_b) ? (c * neg_b) : iv_pinf();
  } else if (iv_is_finite(neg_b) && c >= rj * neg_b) {
   v = c * neg_b - 0.5 * rj * neg_b * neg_b;
  } else {
   v = (c * c) / (2.0 * rj);
  }
  if (v > best) { best = v; }
 }
 return best;
}

BWEN_FN f64 l0c_half_conj_lo(f64 bar_c_lo, f64 rho_j, f64 a, f64 b) {
 if (!iv_is_finite(bar_c_lo) || !iv_is_finite(rho_j) || !(rho_j >= 0.0) ||
   !iv_is_finite(a) || iv_is_nan(b) || !(a >= 0.0) || !(a <= b) || b == 0.0) {
  return 0.0;
 }
 if (rho_j == 0.0) {
  if (bar_c_lo <= 0.0) { return (a == 0.0) ? 0.0 : f64_mul_lo(bar_c_lo, a); }
  return iv_is_finite(b) ? f64_mul_lo(bar_c_lo, b) : iv_pinf();
 }
 f64 ra_hi = f64_mul_hi(rho_j, a);
 if (iv_is_finite(ra_hi) && bar_c_lo <= ra_hi) {
  if (a == 0.0) { return 0.0; }
  f64 d = f64_sub_lo(f64_mul_lo(bar_c_lo, a),
            f64_mul_hi(0.5, f64_mul_hi(rho_j, f64_mul_hi(a, a))));
  return (d > 0.0) ? d : 0.0;
 }
 if (iv_is_finite(b)) {
  f64 rb_lo = f64_mul_lo(rho_j, b);
  if (iv_is_finite(rb_lo) && bar_c_lo >= rb_lo) {
   f64 d = f64_sub_lo(f64_mul_lo(bar_c_lo, b),
             f64_mul_hi(0.5, f64_mul_hi(rho_j, f64_mul_hi(b, b))));
   return (d > 0.0) ? d : 0.0;
  }
 }
 if (bar_c_lo <= 0.0) { return 0.0; }
 f64 two_rho_hi = f64_mul_hi(2.0, rho_j);
 if (!iv_is_finite(two_rho_hi) || !(two_rho_hi > 0.0)) { return 0.0; }
 return f64_div_lo(f64_mul_lo(bar_c_lo, bar_c_lo), two_rho_hi);
}

BWEN_FN f64 l0c_coord_conj_lo_p(const BwenProb *prob, u64 j, f64 v_lo, f64 v_hi) {
 if (!iv_is_finite(v_lo) || !iv_is_finite(v_hi)) { return 0.0; }
 f64 best = 0.0;
 if (prob->hi[j] >= 0.0) {
  f64 a_pos = (prob->lo[j] > 0.0) ? prob->lo[j] : 0.0;
  f64 p_lo = l0c_half_conj_lo(f64_sub_lo(v_lo, prob->lam_pos[j]),
                prob->rho[j], a_pos, prob->hi[j]);
  if (p_lo > best) { best = p_lo; }
 }
 if (prob->lo[j] <= 0.0) {
  f64 a_neg = (prob->hi[j] < 0.0) ? -prob->hi[j] : 0.0;
  f64 n_lo = l0c_half_conj_lo(f64_sub_lo(-v_hi, prob->lam_neg[j]),
                prob->rho[j], a_neg, -prob->lo[j]);
  if (n_lo > best) { best = n_lo; }
 }
 return best;
}

BWEN_FN bool bwen_l0_card_fast_primal_upper(const BwenProb *prob, const f64 *lam0,
                    const f64 *beta, f64 *work_2n,
                    BwenCertOut *out) {
 if (!bwen_primal_upper(prob, beta, work_2n, out)) { return false; }
 u64 p = prob->p;
 f64 l0_hi = 0.0;
 u64 j = 0ULL;
 while (j < p) {
  if (beta[j] != 0.0 && lam0[j] > 0.0) { l0_hi = f64_add_hi(l0_hi, lam0[j]); }
  j = j + 1ULL;
 }
 f64 p_hi = f64_add_hi(out->P_hi, l0_hi);
 if (!iv_is_finite(p_hi)) {
  out->err_code = BWEN_ERR_PRIMAL_NONFIN;
  out->P_hi = iv_pinf();
  return false;
 }
 out->P_hi = p_hi;
 return true;
}

BWEN_FN f64 l0c_select_mu_topr(L0CardState *st, const u8 *assign, u64 r_rem) {
 if (r_rem == 0ULL) { return 0.0; }
 bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
               (st->comp_id != NULL) && (st->n_comps > 0ULL);
 u64 k_keep = r_rem + 1ULL;
 f64 *h = st->top_heap;
 u64 hlen = 0ULL;
 u64 n_free = 0ULL;
 u64 lim = comp_d ? st->n_comps : st->p_surv;
 u64 si = 0ULL;
 while (si < lim) {
  bool is_free = comp_d ? (st->cl_g[si] >= 0.0) : (assign[st->surv[si]] == L0_CARD_FAST_UNDEC);
  if (is_free) {
   n_free = n_free + 1ULL;
   f64 gv = comp_d ? st->cl_g[si] : st->g_scores[st->surv[si]];
   if (hlen < k_keep) {
    u64 idx = hlen;
    h[idx] = gv;
    hlen = hlen + 1ULL;
    while (idx > 0ULL) {
     u64 par = (idx - 1ULL) >> 1;
     if (h[par] <= h[idx]) { break; }
     f64 tmp = h[par]; h[par] = h[idx]; h[idx] = tmp; idx = par;
    }
   } else if (gv > h[0]) {
    h[0] = gv;
    u64 idx = 0ULL;
    while (true) {
     u64 l = (idx << 1) + 1ULL; u64 r = l + 1ULL; u64 sm = idx;
     if (l < hlen && h[l] < h[sm]) { sm = l; }
     if (r < hlen && h[r] < h[sm]) { sm = r; }
     if (sm == idx) { break; }
     f64 tmp = h[idx]; h[idx] = h[sm]; h[sm] = tmp; idx = sm;
    }
   }
  }
  si = si + 1ULL;
 }
 if (n_free <= r_rem || hlen < k_keep) { return 0.0; }
 return (h[0] > 0.0) ? h[0] : 0.0;
}

/* Exact mu-shifted TopSum_r outward-rounded dual lower bound */
BWEN_FN bool bwen_l0_card_fast_node_dual_lower(L0CardState *st, const u8 *assign,
                     const f64 *theta, u64 r_rem, f64 mu) {
 const BwenProb *prob = st->prob;
 const f64 *lam0 = st->lam0;
 BwenCertOut *out = &st->cert;
 u64 n = prob->n;
 if (!iv_is_finite(mu) || !(mu >= 0.0)) { out->D_lo = iv_ninf(); return false; }
 u64 i = 0ULL;
 while (i < n) {
  if (!iv_is_finite(theta[i])) { out->D_lo = iv_ninf(); return false; }
  i = i + 1ULL;
 }
 if (!l0c_iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
  out->D_lo = iv_ninf();
  return false;
 }
 f64 yt_lo = out->tmp_lo;
 if (!l0c_iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
  out->D_lo = iv_ninf();
  return false;
 }
 f64 tt_hi = out->tmp_hi;
 f64 tau_hi = f64_sqrt_hi(tt_hi);
 f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
 if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
  out->D_lo = iv_ninf();
  return false;
 }
 f64 coeff_tau_hi = f64_mul_hi(st->n_coeff_hi, tau_hi);
 bool fast_cs = iv_is_finite(coeff_tau_hi) && iv_is_finite(st->eta_n);
 f64 fixed_lam0_lo = 0.0;
 f64 conj_hi = (r_rem > 0ULL && mu > 0.0) ? f64_mul_hi((f64)r_rem, mu) : 0.0;
 if (!iv_is_finite(conj_hi)) { out->D_lo = iv_ninf(); return false; }
 bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
               (st->comp_id != NULL) && (st->n_comps > 0ULL);
 if (comp_d) {
  u64 c = 0ULL;
  while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; }
 }
 u64 si = 0ULL;
 while (si < st->p_surv) {
  u64 j = (u64)st->surv[si];
  u8 ast = assign[j];
  if (ast != L0_CARD_FAST_FIXED0) {
   const f64 *xj = prob->X + j * n;
   f64 cj = iv_pinf();
   bool have_cj = false;
   if (fast_cs) {
    f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[j], coeff_tau_hi), st->eta_n);
    if (iv_is_finite(err_hi) &&
      l0c_iv_dot_norm_f64(xj, theta, n, err_hi, &out->tmp_lo, &out->tmp_hi)) {
     if (ast == L0_CARD_FAST_UNDEC &&
       out->tmp_hi <= prob->lam_pos[j] && -out->tmp_lo <= prob->lam_neg[j]) {
      cj = 0.0; have_cj = true;
     } else {
      cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
      if (iv_is_finite(cj)) { have_cj = true; }
     }
    }
   }
   if (!have_cj) {
    if (!l0c_iv_dot_f64(xj, theta, n, &out->tmp_lo, &out->tmp_hi)) {
     out->D_lo = iv_ninf(); return false;
    }
    cj = bwen_coord_conj_hi_p(prob, j, out->tmp_lo, out->tmp_hi);
    if (!iv_is_finite(cj)) { out->D_lo = iv_ninf(); return false; }
   }
   if (ast == L0_CARD_FAST_FIXED1) {
    fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j]);
    conj_hi = f64_add_hi(conj_hi, cj);
   } else if (cj > 0.0) {
    f64 diff_hi = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
    if (!iv_is_finite(diff_hi)) { out->D_lo = iv_ninf(); return false; }
    if (diff_hi > 0.0) {
     if (comp_d) {
      u32 cid = st->comp_id[j];
      if (diff_hi > st->cl_g[cid]) { st->cl_g[cid] = diff_hi; }
     } else { conj_hi = f64_add_hi(conj_hi, diff_hi); }
    }
   }
   if (!iv_is_finite(fixed_lam0_lo) || !iv_is_finite(conj_hi)) {
    out->D_lo = iv_ninf(); return false;
   }
  }
  si = si + 1ULL;
 }
 if (comp_d) {
  u64 c = 0ULL;
  while (c < st->n_comps) {
   if (st->cl_g[c] > 0.0) {
    conj_hi = f64_add_hi(conj_hi, st->cl_g[c]);
    if (!iv_is_finite(conj_hi)) { out->D_lo = iv_ninf(); return false; }
   }
   c = c + 1ULL;
  }
 }
 f64 d_lo = f64_sub_lo(f64_add_lo(dual_fit_lo, fixed_lam0_lo), conj_hi);
 if (!iv_is_finite(d_lo)) { out->D_lo = iv_ninf(); return false; }
 out->D_lo = d_lo;
 return true;
}

BWEN_FN bool l0c_init_precomp(L0CardState *st) {
 const BwenProb *prob = st->prob;
 u64 n = prob->n;
 u64 p = prob->p;
 BwenCertOut *out = &st->cert;
 f64 nf = (f64)n;
 f64 nu_hi = f64_mul_hi(nf, iv_u());
 f64 denom_lo = f64_sub_lo(1.0, nu_hi);
 if (!iv_is_finite(denom_lo) || !(denom_lo > 0.0)) { return false; }
 st->n_coeff_hi = f64_div_hi(nu_hi, denom_lo);
 st->eta_n = f64_div_hi(f64_mul_hi(nf, iv_eta()), denom_lo);
 if (!iv_is_finite(st->n_coeff_hi) || !iv_is_finite(st->eta_n)) { return false; }
 if (!l0c_iv_norm2_sq_f64(prob->y, n, &out->tmp_lo, &out->tmp_hi)) { return false; }
 st->y2_lo = out->tmp_lo;
 st->y2_hi = out->tmp_hi;
 st->y2 = l0c_dot(prob->y, prob->y, n);
 st->has_unbounded_l1 = 0ULL;
 st->is_pure_nnls = 1ULL;
 u64 j = 0ULL;
 while (j < p) {
  const f64 *xj = prob->X + j * n;
  if (!l0c_iv_norm2_sq_f64(xj, n, &out->tmp_lo, &out->tmp_hi)) { return false; }
  st->col_norm2[j] = l0c_dot(xj, xj, n);
  st->col_norm2_lo[j] = out->tmp_lo;
  st->col_norm_iv_hi[j] = f64_sqrt_hi(out->tmp_hi);
  if (!l0c_iv_dot_f64(xj, prob->y, n, &out->tmp_lo, &out->tmp_hi)) { return false; }
  st->xty_lo[j] = out->tmp_lo;
  st->xty_hi[j] = out->tmp_hi;
  st->xty[j] = l0c_dot(xj, prob->y, n);
  if (prob->rho[j] == 0.0 && (!iv_is_finite(prob->lo[j]) || !iv_is_finite(prob->hi[j]))) {
   st->has_unbounded_l1 = 1ULL;
  }
  if (prob->lam_pos[j] != 0.0 || prob->lam_neg[j] != 0.0 ||
    prob->lo[j] < 0.0 || iv_is_finite(prob->hi[j])) {
   st->is_pure_nnls = 0ULL;
  }
  j = j + 1ULL;
 }
 st->cache_used = 0ULL;
 st->cache_clock = 0ULL;
 if (st->full_gram != 0ULL) {
  u64 i = 0ULL;
  while (i < p) {
   const f64 *xi = prob->X + i * n;
   f64 *gi = st->G_mat + i * p;
   f64 *ei = st->G_err + i * p;
   gi[i] = st->col_norm2[i];
   f64 nc_ci = f64_mul_hi(st->n_coeff_hi, st->col_norm_iv_hi[i]);
   ei[i] = f64_add_hi(f64_mul_hi(nc_ci, st->col_norm_iv_hi[i]), st->eta_n);
   j = i + 1ULL;
   while (j + 4ULL <= p) {
    l0c_dot4(prob->X + j * n, xi, n, st->tmp4);
    u64 t = 0ULL;
    while (t < 4ULL) {
     u64 c = j + t;
     f64 er = f64_add_hi(f64_mul_hi(nc_ci, st->col_norm_iv_hi[c]), st->eta_n);
     gi[c] = st->tmp4[t];
     st->G_mat[c * p + i] = st->tmp4[t];
     ei[c] = er;
     st->G_err[c * p + i] = er;
     t = t + 1ULL;
    }
    j = j + 4ULL;
   }
   while (j < p) {
    f64 d = l0c_dot(xi, prob->X + j * n, n);
    f64 er = f64_add_hi(f64_mul_hi(nc_ci, st->col_norm_iv_hi[j]), st->eta_n);
    gi[j] = d;
    st->G_mat[j * p + i] = d;
    ei[j] = er;
    st->G_err[j * p + i] = er;
    j = j + 1ULL;
   }
   i = i + 1ULL;
  }
 } else {
  j = 0ULL;
  while (j < p) { st->col_to_slot[j] = -1; j = j + 1ULL; }
  j = 0ULL;
  while (j < st->cache_cap) {
   st->slot_col[j] = 0xFFFFFFFFu;
   st->slot_stamp[j] = 0ULL;
   j = j + 1ULL;
  }
 }
 return true;
}

BWEN_FN const f64 *l0c_ensure_gram_col_miss(L0CardState *st, u64 col) {
 u64 p = st->prob->p;
 u64 use_slot = 0ULL;
 if (st->cache_used < st->cache_cap) {
  use_slot = st->cache_used;
  st->cache_used = st->cache_used + 1ULL;
 } else {
  u64 best_stamp = st->slot_stamp[0];
  u64 s = 1ULL;
  while (s < st->cache_cap) {
   if (st->slot_stamp[s] < best_stamp) { best_stamp = st->slot_stamp[s]; use_slot = s; }
   s = s + 1ULL;
  }
  if (st->slot_col[use_slot] < (u32)p) { st->col_to_slot[st->slot_col[use_slot]] = -1; }
 }
 st->slot_col[use_slot] = (u32)col;
 st->slot_stamp[use_slot] = st->cache_clock;
 st->col_to_slot[col] = (i32)use_slot;
 f64 *dst = st->G_mat + use_slot * p;
 u64 n = st->prob->n;
 const f64 *xk = st->prob->X + col * n;
 if (st->surv_compacted != 0ULL) {
  u64 si = 0ULL;
  while (si < st->p_surv) {
   u64 c = (u64)st->surv[si];
   if (c == col) { dst[c] = st->col_norm2[c]; }
   else if (st->col_to_slot[c] >= 0) {
    dst[c] = st->G_mat[(u64)st->col_to_slot[c] * p + col];
   } else { dst[c] = l0c_dot(st->prob->X + c * n, xk, n); }
   si = si + 1ULL;
  }
 } else {
  u64 j = 0ULL;
  while (j + 4ULL <= p) {
   if (st->col_to_slot[j] < 0 && st->col_to_slot[j + 1ULL] < 0 &&
     st->col_to_slot[j + 2ULL] < 0 && st->col_to_slot[j + 3ULL] < 0 &&
     !(j <= col && col < j + 4ULL)) {
    l0c_dot4(st->prob->X + j * n, xk, n, st->tmp4);
    dst[j] = st->tmp4[0]; dst[j + 1ULL] = st->tmp4[1];
    dst[j + 2ULL] = st->tmp4[2]; dst[j + 3ULL] = st->tmp4[3];
    j = j + 4ULL;
   } else {
    u64 t = 0ULL;
    while (t < 4ULL) {
     u64 c = j + t;
     if (c == col) { dst[c] = st->col_norm2[c]; }
     else if (st->col_to_slot[c] >= 0) {
      dst[c] = st->G_mat[(u64)st->col_to_slot[c] * p + col];
     } else { dst[c] = l0c_dot(st->prob->X + c * n, xk, n); }
     t = t + 1ULL;
    }
    j = j + 4ULL;
   }
  }
  while (j < p) {
   if (j == col) { dst[j] = st->col_norm2[j]; }
   else if (st->col_to_slot[j] >= 0) { dst[j] = st->G_mat[(u64)st->col_to_slot[j] * p + col]; }
   else { dst[j] = l0c_dot(st->prob->X + j * n, xk, n); }
   j = j + 1ULL;
  }
 }
 return dst;
}

static inline const f64 *l0c_ensure_gram_col(L0CardState *st, u64 col) {
 u64 p = st->prob->p;
 if (st->full_gram != 0ULL) { return st->G_mat + col * p; }
 i32 sl = st->col_to_slot[col];
 st->cache_clock = st->cache_clock + 1ULL;
 if (sl >= 0) {
  st->slot_stamp[(u64)sl] = st->cache_clock;
  return st->G_mat + (u64)sl * p;
 }
 return l0c_ensure_gram_col_miss(st, col);
}

BWEN_FN bool l0c_gram_dual_lower(L0CardState *st, const u8 *assign,
                 u64 r_rem, f64 mu, f64 alpha) {
 if (st->full_gram == 0ULL || !iv_is_finite(alpha) || !(alpha >= 0.0) ||
   !iv_is_finite(mu) || !(mu >= 0.0)) { return false; }
 const BwenProb *prob = st->prob;
 const f64 *lam0 = st->lam0;
 u64 p = prob->p;
 u64 m = 0ULL;
 u64 j = 0ULL;
 while (j < p) {
  if (st->beta_cand[j] != 0.0) {
   if (m >= L0_CARD_FAST_MAX_WS) { return false; }
   st->ws_idx[m] = (u32)j;
   st->ws_bw[m] = st->beta_cand[j];
   m = m + 1ULL;
  }
  j = j + 1ULL;
 }
 f64 yr_lo = st->y2_lo;
 f64 r2_hi = st->y2_hi;
 u64 a = 0ULL;
 while (a < m) {
  u64 ca = (u64)st->ws_idx[a];
  f64 ba = st->ws_bw[a];
  f64 p_lo = f64_mul_lo(ba, (ba >= 0.0) ? st->xty_lo[ca] : st->xty_hi[ca]);
  f64 p_hi = f64_mul_hi(ba, (ba >= 0.0) ? st->xty_hi[ca] : st->xty_lo[ca]);
  yr_lo = f64_sub_lo(yr_lo, p_hi);
  r2_hi = f64_sub_hi(r2_hi, f64_mul_lo(2.0, p_lo));
  const f64 *ga = st->G_mat + ca * p;
  const f64 *ea = st->G_err + ca * p;
  u64 b = 0ULL;
  while (b < m) {
   u64 cb = (u64)st->ws_idx[b];
   f64 bb = st->ws_bw[b];
   f64 g_lo = f64_sub_lo(ga[cb], ea[cb]);
   f64 g_hi = f64_add_hi(ga[cb], ea[cb]);
   f64 prod_hi = f64_mul_hi(ba, bb);
   f64 prod_lo = f64_mul_lo(ba, bb);
   f64 t0 = iv_max(f64_mul_hi(prod_lo, g_lo), f64_mul_hi(prod_lo, g_hi));
   f64 t1 = iv_max(f64_mul_hi(prod_hi, g_lo), f64_mul_hi(prod_hi, g_hi));
   f64 term_hi = iv_max(t0, t1);
   r2_hi = f64_add_hi(r2_hi, term_hi);
   b = b + 1ULL;
  }
  a = a + 1ULL;
 }
 if (r2_hi < 0.0) { r2_hi = 0.0; }
 f64 dual_fit_lo = f64_sub_lo(f64_mul_lo(alpha, yr_lo),
   f64_mul_hi(0.5, f64_mul_hi(f64_mul_hi(alpha, alpha), r2_hi)));
 if (!iv_is_finite(dual_fit_lo)) { return false; }
 f64 fixed_lam0_lo = 0.0;
 f64 conj_hi = (r_rem > 0ULL && mu > 0.0) ? f64_mul_hi((f64)r_rem, mu) : 0.0;
 bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
               (st->comp_id != NULL) && (st->n_comps > 0ULL);
 if (comp_d) {
  u64 c = 0ULL;
  while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; }
 }
 j = 0ULL;
 while (j < p) {
  u8 ast = assign[j];
  if (ast != L0_CARD_FAST_FIXED0) {
   f64 v_lo = st->xty_lo[j];
   f64 v_hi = st->xty_hi[j];
   const f64 *gj = st->G_mat + j * p;
   const f64 *ej = st->G_err + j * p;
   a = 0ULL;
   while (a < m) {
    u64 ca = (u64)st->ws_idx[a];
    f64 ba = st->ws_bw[a];
    f64 g_lo = f64_sub_lo(gj[ca], ej[ca]);
    f64 g_hi = f64_add_hi(gj[ca], ej[ca]);
    if (ba >= 0.0) {
     v_lo = f64_sub_lo(v_lo, f64_mul_hi(ba, g_hi));
     v_hi = f64_sub_hi(v_hi, f64_mul_lo(ba, g_lo));
    } else {
     v_lo = f64_sub_lo(v_lo, f64_mul_hi(ba, g_lo));
     v_hi = f64_sub_hi(v_hi, f64_mul_lo(ba, g_hi));
    }
    a = a + 1ULL;
   }
   f64 cj = bwen_coord_conj_hi_p(prob, j, f64_mul_lo(alpha, v_lo), f64_mul_hi(alpha, v_hi));
   if (!iv_is_finite(cj)) { return false; }
   if (ast == L0_CARD_FAST_FIXED1) {
    fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j]);
    conj_hi = f64_add_hi(conj_hi, cj);
   } else {
    f64 diff_hi = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
    if (!iv_is_finite(diff_hi)) { return false; }
    if (diff_hi > 0.0) {
     if (comp_d) {
      u32 cid = st->comp_id[j];
      if (diff_hi > st->cl_g[cid]) { st->cl_g[cid] = diff_hi; }
     } else { conj_hi = f64_add_hi(conj_hi, diff_hi); }
    }
   }
   if (!iv_is_finite(fixed_lam0_lo) || !iv_is_finite(conj_hi)) { return false; }
  }
  j = j + 1ULL;
 }
 if (comp_d) {
  u64 c = 0ULL;
  while (c < st->n_comps) {
   if (st->cl_g[c] > 0.0) {
    conj_hi = f64_add_hi(conj_hi, st->cl_g[c]);
    if (!iv_is_finite(conj_hi)) { return false; }
   }
   c = c + 1ULL;
  }
 }
 f64 d_lo = f64_sub_lo(f64_add_lo(dual_fit_lo, fixed_lam0_lo), conj_hi);
 if (!iv_is_finite(d_lo)) { return false; }
 st->cert.D_lo = d_lo;
 return true;
}

BWEN_FN bool l0c_chol_solve(const f64 *G_m, const f64 *rhs_m, u64 m,
              f64 *x_m, f64 *L_m) {
 if (m == 0ULL) { return true; }
 u64 i = 0ULL;
  while (i < m) {
   f64 *li = L_m + i * m;
   const f64 *gi = G_m + i * m;
   u64 j = 0ULL;
   while (j <= i) {
    f64 sum = gi[j];
    const f64 *lj = L_m + j * m;
    u64 k = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
    if (j >= 8ULL) {
     v4f64 vsum = c0_v4f64_zero();
     u64 j4 = j & ~3ULL;
     while (k < j4) {
      vsum = c0_v4f64_fma(c0_v4f64_loadu(li + k), c0_v4f64_loadu(lj + k), vsum);
      k = k + 4ULL;
     }
     sum = sum - c0_v4f64_hsum(vsum);
    }
    while (k < j) { sum = c0_f64_fma(-li[k], lj[k], sum); k = k + 1ULL; }
#else
    while (k < j) { sum = sum - li[k] * lj[k]; k = k + 1ULL; }
#endif
    if (i == j) {
     if (!iv_is_finite(sum) || !(sum > 1e-15)) { return false; }
     li[j] = c0_f64_sqrt(sum);
    } else {
     li[j] = sum / lj[j];
    }
    j = j + 1ULL;
   }
   i = i + 1ULL;
  }
  i = 0ULL;
  while (i < m) {
   const f64 *li = L_m + i * m;
   f64 sum = rhs_m[i];
   u64 k = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
   if (i >= 8ULL) {
    v4f64 vsum = c0_v4f64_zero();
    u64 i4 = i & ~3ULL;
    while (k < i4) {
     vsum = c0_v4f64_fma(c0_v4f64_loadu(li + k), c0_v4f64_loadu(x_m + k), vsum);
     k = k + 4ULL;
    }
    sum = sum - c0_v4f64_hsum(vsum);
   }
   while (k < i) { sum = c0_f64_fma(-li[k], x_m[k], sum); k = k + 1ULL; }
#else
   while (k < i) { sum = sum - li[k] * x_m[k]; k = k + 1ULL; }
#endif
   x_m[i] = sum / li[i];
   i = i + 1ULL;
  }
  i = m;
  while (i > 0ULL) {
   i = i - 1ULL;
   f64 sum = x_m[i];
   u64 k = i + 1ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
   while (k < m) { sum = c0_f64_fma(-L_m[k * m + i], x_m[k], sum); k = k + 1ULL; }
#else
   while (k < m) { sum = sum - L_m[k * m + i] * x_m[k]; k = k + 1ULL; }
#endif
   x_m[i] = sum / L_m[i * m + i];
   if (!iv_is_finite(x_m[i])) { return false; }
  }
 return true;
}

static inline f64 l0c_prox_fixed1(const BwenProb *prob, u64 j, f64 cj, f64 g) {
 f64 denom = cj + prob->rho[j];
 if (!(denom > 0.0)) { return iv_clamp(0.0, prob->lo[j], prob->hi[j]); }
 if (g > prob->lam_pos[j] && prob->hi[j] > 0.0) {
  f64 x = (g - prob->lam_pos[j]) / denom;
  return (x > prob->hi[j]) ? prob->hi[j] : x;
 }
 if (g < -prob->lam_neg[j] && prob->lo[j] < 0.0) {
  f64 x = (g + prob->lam_neg[j]) / denom;
  return (x < prob->lo[j]) ? prob->lo[j] : x;
 }
 return iv_clamp(0.0, prob->lo[j], prob->hi[j]);
}

BWEN_FN f64 l0c_ws_gram_obj(const L0CardState *st, const u32 *supp, const f64 *x_out, u64 m) {
 const BwenProb *prob = st->prob;
 const f64 *G = st->G_ws;
 f64 lin = 0.0;
 f64 quad = 0.0;
 f64 pen = 0.0;
 u64 i = 0ULL;
 while (i < m) {
  f64 xi = x_out[i];
  u64 ci = (u64)supp[i];
  if (xi != 0.0) {
   lin = lin + xi * st->qp_rhs[i];
   pen = pen + ((xi > 0.0) ? (prob->lam_pos[ci] * xi) : (prob->lam_neg[ci] * (-xi)));
   const f64 *gi = G + i * m;
   f64 gx = 0.0;
   u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
   if (m >= 8ULL) {
    v4f64 vg = c0_v4f64_zero();
    u64 m4 = m & ~3ULL;
    while (l < m4) {
     vg = c0_v4f64_fma(c0_v4f64_loadu(gi + l), c0_v4f64_loadu(x_out + l), vg);
     l = l + 4ULL;
    }
    gx = c0_v4f64_hsum(vg);
   }
   while (l < m) { gx = c0_f64_fma(gi[l], x_out[l], gx); l = l + 1ULL; }
#else
   while (l < m) { gx = gx + gi[l] * x_out[l]; l = l + 1ULL; }
#endif
   quad = quad + xi * gx;
  }
  i = i + 1ULL;
 }
 f64 obj = 0.5 * st->y2 - lin + 0.5 * quad + pen;
 return (obj > 0.0) ? obj : 0.0;
}

BWEN_FN void l0c_grad_from_supp(L0CardState *st, const u32 *supp, const f64 *vals, u64 m) {
 u64 ps = st->p_surv;
 f64 *xtr = st->xtr;
 const f64 *xty = st->xty;
 u64 si = 0ULL;
 if (st->surv_compacted == 0ULL) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (ps >= 16ULL) {
   u64 p4 = ps & ~3ULL;
   while (si < p4) {
    c0_v4f64_storeu(xtr + si, c0_v4f64_loadu(xty + si));
    si = si + 4ULL;
   }
  }
#endif
  while (si < ps) { xtr[si] = xty[si]; si = si + 1ULL; }
  u64 t = 0ULL;
  while (t < m) {
   f64 bv = vals[t];
   if (bv != 0.0) {
    const f64 *gk = l0c_ensure_gram_col(st, (u64)supp[t]);
    si = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
    if (ps >= 16ULL) {
     v4f64 vb = c0_v4f64_splat(-bv);
     u64 p8 = ps & ~7ULL;
     while (si < p8) {
      c0_v4f64_storeu(xtr + si,
       c0_v4f64_fma(vb, c0_v4f64_loadu(gk + si), c0_v4f64_loadu(xtr + si)));
      c0_v4f64_storeu(xtr + si + 4ULL,
       c0_v4f64_fma(vb, c0_v4f64_loadu(gk + si + 4ULL), c0_v4f64_loadu(xtr + si + 4ULL)));
      si = si + 8ULL;
     }
     u64 p4 = ps & ~3ULL;
     while (si < p4) {
      c0_v4f64_storeu(xtr + si,
       c0_v4f64_fma(vb, c0_v4f64_loadu(gk + si), c0_v4f64_loadu(xtr + si)));
      si = si + 4ULL;
     }
    }
    while (si < ps) { xtr[si] = c0_f64_fma(-bv, gk[si], xtr[si]); si = si + 1ULL; }
#else
    while (si < ps) { xtr[si] = xtr[si] - bv * gk[si]; si = si + 1ULL; }
#endif
   }
   t = t + 1ULL;
  }
  return;
 }
 while (si < ps) {
  u64 j = (u64)st->surv[si];
  xtr[j] = xty[j];
  si = si + 1ULL;
 }
 u64 t = 0ULL;
 while (t < m) {
  f64 bv = vals[t];
  if (bv != 0.0) {
   const f64 *gk = l0c_ensure_gram_col(st, (u64)supp[t]);
   si = 0ULL;
   while (si < ps) {
    u64 j = (u64)st->surv[si];
    xtr[j] = xtr[j] - bv * gk[j];
    si = si + 1ULL;
   }
  }
  t = t + 1ULL;
 }
}

BWEN_FN f64 l0c_solve_active_qp(L0CardState *st, const u32 *supp, u64 m, f64 *x_out) {
 if (m == 0ULL) { return 0.5 * st->y2; }
 if (m > L0_CARD_FAST_MAX_WS) { return iv_pinf(); }
 const BwenProb *prob = st->prob;
 f64 *G = st->G_ws;
 f64 *b = st->qp_rhs;
 u64 i = 0ULL;
 while (i < m) {
  u64 ci = (u64)supp[i];
  const f64 *gi = l0c_ensure_gram_col(st, ci);
  b[i] = st->xty[ci];
  x_out[i] = 0.0;
  f64 *row = G + i * m;
  u64 j = 0ULL;
  while (j < m) { row[j] = gi[supp[j]]; j = j + 1ULL; }
  row[i] = row[i] + prob->rho[ci];
  i = i + 1ULL;
 }
 if (st->is_pure_nnls != 0ULL) {
  i = 0ULL;
  while (i < m) { st->qp_in[i] = 1u; i = i + 1ULL; }
  u64 max_it = 4ULL * m + 16ULL;
  u64 it = 0ULL;
  bool chol_ok = true;
  while (it < max_it) {
   u64 p_cnt = 0ULL;
   u64 k = 0ULL;
   while (k < m) {
    if (st->qp_in[k] != 0u) { st->qp_act[p_cnt] = (u32)k; p_cnt = p_cnt + 1ULL; }
    k = k + 1ULL;
   }
   if (p_cnt > 0ULL) {
    if (p_cnt == m) {
     if (!l0c_chol_solve(G, b, m, st->qp_sol, st->chol_L)) { chol_ok = false; break; }
    } else {
     f64 *GP = st->G_ws + m * m;
     if (m * m + p_cnt * p_cnt > L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS) {
      chol_ok = false;
      break;
     }
     u64 a = 0ULL;
     while (a < p_cnt) {
      u64 ia = (u64)st->qp_act[a];
      st->qp_cur[a] = b[ia];
      u64 c = 0ULL;
      while (c < p_cnt) { GP[a * p_cnt + c] = G[ia * m + st->qp_act[c]]; c = c + 1ULL; }
      a = a + 1ULL;
     }
     if (!l0c_chol_solve(GP, st->qp_cur, p_cnt, st->qp_sol, st->chol_L)) {
      chol_ok = false;
      break;
     }
    }
   }
   bool all_pos = true;
   k = 0ULL;
   while (k < p_cnt) {
    if (st->qp_sol[k] <= 0.0) { all_pos = false; break; }
    k = k + 1ULL;
   }
   if (all_pos) {
    k = 0ULL;
    while (k < m) { x_out[k] = 0.0; k = k + 1ULL; }
    k = 0ULL;
    while (k < p_cnt) { x_out[st->qp_act[k]] = st->qp_sol[k]; k = k + 1ULL; }
    u64 best_add = m;
    f64 min_grad = -1e-11;
    k = 0ULL;
    while (k < m) {
     if (st->qp_in[k] == 0u) {
      f64 grad = -b[k];
      const f64 *gk = G + k * m;
      u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
      if (m >= 8ULL) {
       v4f64 vg = c0_v4f64_zero();
       u64 m4 = m & ~3ULL;
       while (l < m4) {
        vg = c0_v4f64_fma(c0_v4f64_loadu(gk + l), c0_v4f64_loadu(x_out + l), vg);
        l = l + 4ULL;
       }
       grad = grad + c0_v4f64_hsum(vg);
      }
      while (l < m) { grad = c0_f64_fma(gk[l], x_out[l], grad); l = l + 1ULL; }
#else
      while (l < m) { grad = grad + gk[l] * x_out[l]; l = l + 1ULL; }
#endif
      if (grad < min_grad) { min_grad = grad; best_add = k; }
     }
     k = k + 1ULL;
    }
    if (best_add >= m) { break; }
    st->qp_in[best_add] = 1u;
   } else {
    f64 alpha = 1e300;
    u64 drop_idx = m;
    k = 0ULL;
    while (k < p_cnt) {
     if (st->qp_sol[k] <= 0.0) {
      u64 pk = (u64)st->qp_act[k];
      f64 denom = x_out[pk] - st->qp_sol[k];
      f64 a = (denom > 1e-18) ? (x_out[pk] / denom) : 0.0;
      if (a < alpha) { alpha = a; drop_idx = pk; }
     }
     k = k + 1ULL;
    }
    if (alpha < 0.0) { alpha = 0.0; }
    if (alpha > 1.0) { alpha = 1.0; }
    k = 0ULL;
    while (k < p_cnt) {
     u64 pk = (u64)st->qp_act[k];
     f64 nv = x_out[pk] + alpha * (st->qp_sol[k] - x_out[pk]);
     if (nv <= 1e-15) { nv = 0.0; st->qp_in[pk] = 0u; }
     x_out[pk] = nv;
     k = k + 1ULL;
    }
    if (drop_idx < m) { x_out[drop_idx] = 0.0; st->qp_in[drop_idx] = 0u; }
   }
   it = it + 1ULL;
  }
  if (chol_ok) {
   return l0c_ws_gram_obj(st, supp, x_out, m);
  }
 }
 /* General box + L1 + L2 fallback / Gram CD + interior Cholesky polish */
 i = 0ULL;
 while (i < m) { st->ws_grad[i] = b[i]; x_out[i] = 0.0; i = i + 1ULL; }
 u64 sw = 0ULL;
 while (sw < 80ULL) {
  f64 md = 0.0;
  i = 0ULL;
  while (i < m) {
   u64 ci = (u64)supp[i];
   f64 ob = x_out[i];
   f64 g = st->ws_grad[i] + st->col_norm2[ci] * ob;
   f64 nb = l0c_prox_fixed1(prob, ci, st->col_norm2[ci], g);
   f64 d = nb - ob;
   if (d != 0.0) {
    x_out[i] = nb;
    const f64 *gi = G + i * m;
    u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
    if (m >= 8ULL) {
     v4f64 vd = c0_v4f64_splat(-d);
     u64 m4 = m & ~3ULL;
     while (l < m4) {
      c0_v4f64_storeu(st->ws_grad + l,
       c0_v4f64_fma(vd, c0_v4f64_loadu(gi + l), c0_v4f64_loadu(st->ws_grad + l)));
      l = l + 4ULL;
     }
    }
    while (l < m) { st->ws_grad[l] = c0_f64_fma(-d, gi[l], st->ws_grad[l]); l = l + 1ULL; }
#else
    while (l < m) { st->ws_grad[l] = st->ws_grad[l] - d * gi[l]; l = l + 1ULL; }
#endif
    st->ws_grad[i] = st->ws_grad[i] + d * prob->rho[ci];
    if (iv_abs(d) > md) { md = iv_abs(d); }
   }
   i = i + 1ULL;
  }
  if (md < 1e-13) { break; }
  sw = sw + 1ULL;
 }
 u64 int_cnt = 0ULL;
 i = 0ULL;
 while (i < m) {
  u64 ci = (u64)supp[i];
  if (x_out[i] != 0.0 && x_out[i] > prob->lo[ci] && x_out[i] < prob->hi[ci]) {
   st->qp_act[int_cnt] = (u32)i;
   int_cnt = int_cnt + 1ULL;
  }
  i = i + 1ULL;
 }
 if (int_cnt > 0ULL && m * m + int_cnt * int_cnt <= L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS) {
  f64 *GP = st->G_ws + m * m;
  u64 a = 0ULL;
  while (a < int_cnt) {
   u64 ia = (u64)st->qp_act[a];
   u64 ca = (u64)supp[ia];
   f64 rhs_a = b[ia] - ((x_out[ia] > 0.0) ? prob->lam_pos[ca] : -prob->lam_neg[ca]);
   u64 l = 0ULL;
   while (l < m) {
    u64 cl = (u64)supp[l];
    if (x_out[l] == prob->lo[cl] || x_out[l] == prob->hi[cl]) {
     rhs_a = rhs_a - G[ia * m + l] * x_out[l];
    }
    l = l + 1ULL;
   }
   st->qp_cur[a] = rhs_a;
   u64 c = 0ULL;
   while (c < int_cnt) { GP[a * int_cnt + c] = G[ia * m + st->qp_act[c]]; c = c + 1ULL; }
   a = a + 1ULL;
  }
  if (l0c_chol_solve(GP, st->qp_cur, int_cnt, st->qp_sol, st->chol_L)) {
   bool ok_sign = true;
   a = 0ULL;
   while (a < int_cnt) {
    u64 ia = (u64)st->qp_act[a];
    u64 ca = (u64)supp[ia];
    f64 nv = st->qp_sol[a];
    if ((x_out[ia] > 0.0 && nv <= 0.0) || (x_out[ia] < 0.0 && nv >= 0.0) ||
      nv < prob->lo[ca] || nv > prob->hi[ca]) { ok_sign = false; break; }
    a = a + 1ULL;
   }
   if (ok_sign) {
    a = 0ULL;
    while (a < int_cnt) { x_out[st->qp_act[a]] = st->qp_sol[a]; a = a + 1ULL; }
   }
  }
 }
 return l0c_ws_gram_obj(st, supp, x_out, m);
}

BWEN_FN void l0c_update_persp_params(L0CardState *st, f64 mu) {
 const BwenProb *prob = st->prob;
 u64 p = prob->p;
 u64 j = 0ULL;
 while (j < p) {
  f64 leff = st->lam0[j] + mu;
  f64 lp = prob->lam_pos[j];
  f64 ln = prob->lam_neg[j];
  f64 rj = prob->rho[j];
  f64 lj = prob->lo[j];
  f64 hj = prob->hi[j];
  if (leff == 0.0 || hj <= 0.0) {
   st->tau_pos[j] = 0.0; st->slope_pos[j] = lp;
  } else if (rj == 0.0) {
   st->tau_pos[j] = hj;
   st->slope_pos[j] = iv_is_finite(hj) ? (lp + leff / hj) : lp;
  } else {
   f64 tp = c0_f64_sqrt(2.0 * leff / rj);
   if (iv_is_finite(hj) && tp > hj) {
    st->tau_pos[j] = hj; st->slope_pos[j] = lp + leff / hj + 0.5 * rj * hj;
   } else {
    st->tau_pos[j] = tp; st->slope_pos[j] = lp + c0_f64_sqrt(2.0 * leff * rj);
   }
  }
  f64 neg_b = -lj;
  if (leff == 0.0 || neg_b <= 0.0) {
   st->tau_neg[j] = 0.0; st->slope_neg[j] = ln;
  } else if (rj == 0.0) {
   st->tau_neg[j] = neg_b;
   st->slope_neg[j] = iv_is_finite(neg_b) ? (ln + leff / neg_b) : ln;
  } else {
   f64 tn = c0_f64_sqrt(2.0 * leff / rj);
   if (iv_is_finite(neg_b) && tn > neg_b) {
    st->tau_neg[j] = neg_b; st->slope_neg[j] = ln + leff / neg_b + 0.5 * rj * neg_b;
   } else {
    st->tau_neg[j] = tn; st->slope_neg[j] = ln + c0_f64_sqrt(2.0 * leff * rj);
   }
  }
  j = j + 1ULL;
 }
}

static inline f64 l0c_persp_prox(const L0CardState *st, u64 j, u8 ast, f64 g, f64 mu) {
 if (ast == L0_CARD_FAST_FIXED0) { return 0.0; }
 const BwenProb *prob = st->prob;
 if (ast == L0_CARD_FAST_FIXED1 || (st->lam0[j] == 0.0 && mu == 0.0)) {
  return l0c_prox_fixed1(prob, j, st->col_norm2[j], g);
 }
 f64 cj = st->col_norm2[j];
 f64 rj = prob->rho[j];
 if (!(cj + rj > 0.0)) { return iv_clamp(0.0, prob->lo[j], prob->hi[j]); }
 f64 sp = st->slope_pos[j];
 f64 hj = prob->hi[j];
 if (g > sp && hj > 0.0) {
  f64 tp = st->tau_pos[j];
  if (cj > 0.0 && (g - sp) <= cj * tp) {
   f64 x = (g - sp) / cj;
   return (x > hj) ? hj : x;
  }
  if (tp < hj && (cj + rj) > 0.0) {
   f64 x = (g - prob->lam_pos[j]) / (cj + rj);
   if (x < tp) { x = tp; }
   return (x > hj) ? hj : x;
  }
  return iv_is_finite(hj) ? hj : 0.0;
 }
 f64 sn = st->slope_neg[j];
 f64 lj = prob->lo[j];
 if (g < -sn && lj < 0.0) {
  f64 gt = -g;
  f64 tn = st->tau_neg[j];
  f64 neg_b = -lj;
  if (cj > 0.0 && (gt - sn) <= cj * tn) {
   f64 u = (gt - sn) / cj;
   return -((u > neg_b) ? neg_b : u);
  }
  if (tn < neg_b && (cj + rj) > 0.0) {
   f64 u = (gt - prob->lam_neg[j]) / (cj + rj);
   if (u < tn) { u = tn; }
   return -((u > neg_b) ? neg_b : u);
  }
  return iv_is_finite(lj) ? lj : 0.0;
 }
 return 0.0;
}

BWEN_FN void l0c_cd_ws_sweeps(L0CardState *st, const u8 *assign, u64 m, f64 mu, u64 n_sw) {
 f64 *G = st->G_ws;
 u64 sw = 0ULL;
 while (sw < n_sw) {
  f64 md = 0.0;
  u64 k = 0ULL;
  while (k < m) {
   u64 ck = (u64)st->ws_idx[k];
   f64 ob = st->ws_bw[k];
   f64 g = st->ws_grad[k] + st->col_norm2[ck] * ob;
   f64 nb = l0c_persp_prox(st, ck, assign[ck], g, mu);
   f64 d = nb - ob;
   if (d != 0.0) {
    st->ws_bw[k] = nb;
    const f64 *row = G + k * m;
    u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
    if (m >= 8ULL) {
     v4f64 vd = c0_v4f64_splat(-d);
     u64 m4 = m & ~3ULL;
     while (l < m4) {
      c0_v4f64_storeu(st->ws_grad + l,
       c0_v4f64_fma(vd, c0_v4f64_loadu(row + l), c0_v4f64_loadu(st->ws_grad + l)));
      l = l + 4ULL;
     }
    }
    while (l < m) { st->ws_grad[l] = c0_f64_fma(-d, row[l], st->ws_grad[l]); l = l + 1ULL; }
#else
    while (l < m) { st->ws_grad[l] = st->ws_grad[l] - d * row[l]; l = l + 1ULL; }
#endif
    if (iv_abs(d) > md) { md = iv_abs(d); }
   }
   k = k + 1ULL;
  }
  if (md < 1e-12) { break; }
  sw = sw + 1ULL;
 }
}

BWEN_FN void l0c_solve_ws_persp(L0CardState *st, const u8 *assign, u64 m, f64 mu) {
 if (m == 0ULL) { return; }
 const BwenProb *prob = st->prob;
 f64 *G = st->G_ws;
 u64 k = 0ULL;
 while (k < m) {
  u64 ck = (u64)st->ws_idx[k];
  const f64 *gk = l0c_ensure_gram_col(st, ck);
  st->ws_bw[k] = st->beta_cand[ck];
  f64 *row = G + k * m;
  u64 l = 0ULL;
  while (l < m) { row[l] = gk[st->ws_idx[l]]; l = l + 1ULL; }
  k = k + 1ULL;
 }
 k = 0ULL;
 while (k < m) {
  u64 ck = (u64)st->ws_idx[k];
  f64 g = st->xty[ck];
  const f64 *row = G + k * m;
  u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (m >= 8ULL) {
   v4f64 vg = c0_v4f64_zero();
   u64 m4 = m & ~3ULL;
   while (l < m4) {
    vg = c0_v4f64_fma(c0_v4f64_loadu(row + l), c0_v4f64_loadu(st->ws_bw + l), vg);
    l = l + 4ULL;
   }
   g = g - c0_v4f64_hsum(vg);
  }
  while (l < m) { g = c0_f64_fma(-row[l], st->ws_bw[l], g); l = l + 1ULL; }
#else
  while (l < m) { g = g - row[l] * st->ws_bw[l]; l = l + 1ULL; }
#endif
  st->ws_grad[k] = g;
  k = k + 1ULL;
 }
 l0c_cd_ws_sweeps(st, assign, m, mu, 4ULL);
 u64 nt = 0ULL;
 while (nt < 2ULL) {
  u64 ac = 0ULL;
  k = 0ULL;
  while (k < m) {
   u64 ck = (u64)st->ws_idx[k];
   if (assign[ck] != L0_CARD_FAST_FIXED0 &&
     (st->ws_bw[k] != 0.0 || assign[ck] == L0_CARD_FAST_FIXED1) &&
     st->ws_bw[k] > prob->lo[ck] && st->ws_bw[k] < prob->hi[ck]) {
    st->qp_act[ac] = (u32)k;
    ac = ac + 1ULL;
   }
   k = k + 1ULL;
  }
  if (ac > 0ULL && m * m + ac * ac <= L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS) {
   f64 *GP = G + m * m;
   u64 a = 0ULL;
   while (a < ac) {
    u64 ka = (u64)st->qp_act[a];
    u64 ca = (u64)st->ws_idx[ka];
    f64 ba = st->ws_bw[ka];
    bool is_pos = (ba > 0.0) || (ba == 0.0 && st->ws_grad[ka] >= 0.0);
    bool is_lin = false;
    f64 lin_pen = is_pos ? prob->lam_pos[ca] : -prob->lam_neg[ca];
    if (assign[ca] == L0_CARD_FAST_UNDEC && (st->lam0[ca] > 0.0 || mu > 0.0)) {
     if (is_pos && ba <= st->tau_pos[ca]) { is_lin = true; lin_pen = st->slope_pos[ca]; }
     else if (!is_pos && (-ba) <= st->tau_neg[ca]) {
      is_lin = true; lin_pen = -st->slope_neg[ca];
     }
    }
    f64 rhs_a = st->xty[ca] - lin_pen;
    u64 l = 0ULL;
    while (l < m) {
     u64 cl = (u64)st->ws_idx[l];
     f64 bl = st->ws_bw[l];
     if (bl != 0.0 && (bl == prob->lo[cl] || bl == prob->hi[cl])) {
      rhs_a = rhs_a - G[ka * m + l] * bl;
     }
     l = l + 1ULL;
    }
    st->qp_rhs[a] = rhs_a;
    u64 b = 0ULL;
    while (b < ac) { GP[a * ac + b] = G[ka * m + st->qp_act[b]]; b = b + 1ULL; }
    GP[a * ac + a] = GP[a * ac + a] + (is_lin ? 1e-12 : prob->rho[ca]);
    a = a + 1ULL;
   }
   if (l0c_chol_solve(GP, st->qp_rhs, ac, st->qp_sol, st->chol_L)) {
    f64 alpha = 1.0;
    a = 0ULL;
    while (a < ac) {
     u64 ka = (u64)st->qp_act[a];
     u64 ca = (u64)st->ws_idx[ka];
     f64 cur = st->ws_bw[ka];
     f64 nxt = st->qp_sol[a];
     if (cur > 0.0 && nxt < 0.0) {
      f64 s = cur / (cur - nxt);
      if (s < alpha) { alpha = s; }
     } else if (cur < 0.0 && nxt > 0.0) {
      f64 s = (-cur) / (nxt - cur);
      if (s < alpha) { alpha = s; }
     } else if (cur == 0.0 && ((nxt < 0.0 && prob->lo[ca] >= 0.0) ||
                  (nxt > 0.0 && prob->hi[ca] <= 0.0))) {
      alpha = 0.0;
     }
     if (iv_is_finite(prob->lo[ca]) && nxt < prob->lo[ca] && cur > prob->lo[ca]) {
      f64 s = (cur - prob->lo[ca]) / (cur - nxt);
      if (s < alpha) { alpha = s; }
     }
     if (iv_is_finite(prob->hi[ca]) && nxt > prob->hi[ca] && cur < prob->hi[ca]) {
      f64 s = (prob->hi[ca] - cur) / (nxt - cur);
      if (s < alpha) { alpha = s; }
     }
     a = a + 1ULL;
    }
    if (alpha > 0.0) {
     a = 0ULL;
     while (a < ac) {
      u64 ka = (u64)st->qp_act[a];
      u64 ca = (u64)st->ws_idx[ka];
      st->ws_bw[ka] = iv_clamp(st->ws_bw[ka] + alpha * (st->qp_sol[a] - st->ws_bw[ka]),
                   prob->lo[ca], prob->hi[ca]);
      a = a + 1ULL;
     }
     k = 0ULL;
     while (k < m) {
      f64 g = st->xty[st->ws_idx[k]];
      const f64 *row = G + k * m;
      u64 l = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
      if (m >= 8ULL) {
       v4f64 vg = c0_v4f64_zero();
       u64 m4 = m & ~3ULL;
       while (l < m4) {
        vg = c0_v4f64_fma(c0_v4f64_loadu(row + l), c0_v4f64_loadu(st->ws_bw + l), vg);
        l = l + 4ULL;
       }
       g = g - c0_v4f64_hsum(vg);
      }
      while (l < m) { g = c0_f64_fma(-row[l], st->ws_bw[l], g); l = l + 1ULL; }
#else
      while (l < m) { g = g - row[l] * st->ws_bw[l]; l = l + 1ULL; }
#endif
      st->ws_grad[k] = g;
      k = k + 1ULL;
     }
    }
   }
  }
  l0c_cd_ws_sweeps(st, assign, m, mu, 5ULL);
  nt = nt + 1ULL;
 }
 k = 0ULL;
 while (k < m) { st->beta_cand[st->ws_idx[k]] = st->ws_bw[k]; k = k + 1ULL; }
}

BWEN_FN void l0c_compute_xtr(L0CardState *st, const u8 *assign, u64 ws_len,
               f64 *ytr_out, f64 *r2_out) {
 u64 ps = st->p_surv;
 f64 *xtr = st->xtr;
 const f64 *xty = st->xty;
 u64 si = 0ULL;
 if (st->surv_compacted == 0ULL) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (ps >= 16ULL) {
   u64 p4 = ps & ~3ULL;
   while (si < p4) {
    c0_v4f64_storeu(xtr + si, c0_v4f64_loadu(xty + si));
    si = si + 4ULL;
   }
  }
#endif
  while (si < ps) { xtr[si] = xty[si]; si = si + 1ULL; }
  u64 k = 0ULL;
  while (k < ws_len) {
   u64 ck = (u64)st->ws_idx[k];
   f64 bk = st->beta_cand[ck];
   if (bk != 0.0) {
    const f64 *gk = l0c_ensure_gram_col(st, ck);
    si = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
    if (ps >= 16ULL) {
     v4f64 vb = c0_v4f64_splat(-bk);
     u64 p8 = ps & ~7ULL;
     while (si < p8) {
      c0_v4f64_storeu(xtr + si,
       c0_v4f64_fma(vb, c0_v4f64_loadu(gk + si), c0_v4f64_loadu(xtr + si)));
      c0_v4f64_storeu(xtr + si + 4ULL,
       c0_v4f64_fma(vb, c0_v4f64_loadu(gk + si + 4ULL), c0_v4f64_loadu(xtr + si + 4ULL)));
      si = si + 8ULL;
     }
     u64 p4 = ps & ~3ULL;
     while (si < p4) {
      c0_v4f64_storeu(xtr + si,
       c0_v4f64_fma(vb, c0_v4f64_loadu(gk + si), c0_v4f64_loadu(xtr + si)));
      si = si + 4ULL;
     }
    }
    while (si < ps) { xtr[si] = c0_f64_fma(-bk, gk[si], xtr[si]); si = si + 1ULL; }
#else
    while (si < ps) { xtr[si] = xtr[si] - bk * gk[si]; si = si + 1ULL; }
#endif
   }
   k = k + 1ULL;
  }
 } else {
  while (si < ps) { u64 j = (u64)st->surv[si]; xtr[j] = xty[j]; si = si + 1ULL; }
  u64 k = 0ULL;
  while (k < ws_len) {
   u64 ck = (u64)st->ws_idx[k];
   f64 bk = st->beta_cand[ck];
   if (bk != 0.0) {
    const f64 *gk = l0c_ensure_gram_col(st, ck);
    si = 0ULL;
    while (si < ps) {
     u64 j = (u64)st->surv[si];
     xtr[j] = xtr[j] - bk * gk[j];
     si = si + 1ULL;
    }
   }
   k = k + 1ULL;
  }
 }
 f64 b_xty = 0.0;
 f64 b_Gb = 0.0;
 u64 k = 0ULL;
 while (k < ws_len) {
  u64 ck = (u64)st->ws_idx[k];
  f64 bk = st->beta_cand[ck];
  if (bk != 0.0) {
   b_xty = b_xty + bk * xty[ck];
   b_Gb = b_Gb + bk * (xty[ck] - xtr[ck]);
  }
  k = k + 1ULL;
 }
 si = 0ULL;
 while (si < ps) {
  u64 j = (u64)st->surv[si];
  if (assign[j] == L0_CARD_FAST_FIXED0) { xtr[j] = 0.0; }
  si = si + 1ULL;
 }
 *ytr_out = st->y2 - b_xty;
 f64 r2 = st->y2 - 2.0 * b_xty + b_Gb;
 *r2_out = (r2 > 0.0) ? r2 : 0.0;
}

BWEN_FN f64 l0c_eval_fast_dual(L0CardState *st, const u8 *assign, u64 r_rem,
                f64 ytr, f64 r2, f64 *mu_out, f64 *alpha_out) {
 const BwenProb *prob = st->prob;
 u64 ps = st->p_surv;
 f64 alpha = 1.0;
 if (st->has_unbounded_l1 != 0ULL) {
  u64 si = 0ULL;
  while (si < ps) {
   u64 j = (u64)st->surv[si];
   if (assign[j] != L0_CARD_FAST_FIXED0 && prob->rho[j] == 0.0) {
    f64 s = st->xtr[j];
    if (!iv_is_finite(prob->hi[j]) && s > prob->lam_pos[j]) {
     f64 a = prob->lam_pos[j] / s;
     if (a < alpha) { alpha = a; }
    }
    if (!iv_is_finite(prob->lo[j]) && -s > prob->lam_neg[j]) {
     f64 a = prob->lam_neg[j] / (-s);
     if (a < alpha) { alpha = a; }
    }
   }
   si = si + 1ULL;
  }
  if (alpha < 1.0) { alpha = alpha * (1.0 - 1e-12); }
  if (alpha < 0.0) { alpha = 0.0; }
 }
 bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
               (st->comp_id != NULL) && (st->n_comps > 0ULL);
 if (comp_d) {
  u64 c = 0ULL;
  while (c < st->n_comps) { st->cl_g[c] = -1.0; c = c + 1ULL; }
 }
 f64 fixed_conj = 0.0;
 f64 fixed_lam0 = 0.0;
 u64 si = 0ULL;
 while (si < ps) {
  u64 j = (u64)st->surv[si];
  u8 ast = assign[j];
  st->g_scores[j] = 0.0;
  if (ast != L0_CARD_FAST_FIXED0) {
   f64 psi = l0c_fast_psi(prob, j, alpha * st->xtr[j]);
   if (!iv_is_finite(psi)) { *mu_out = 0.0; *alpha_out = alpha; return iv_ninf(); }
   if (ast == L0_CARD_FAST_FIXED1) {
    fixed_lam0 = fixed_lam0 + st->lam0[j];
    fixed_conj = fixed_conj + psi;
   } else {
    f64 g = psi - st->lam0[j];
    f64 gp = (g > 0.0) ? g : 0.0;
    st->g_scores[j] = gp;
    if (comp_d) {
     u32 cid = st->comp_id[j];
     if (gp > st->cl_g[cid]) { st->cl_g[cid] = gp; }
    }
   }
  }
  si = si + 1ULL;
 }
 f64 mu_opt = l0c_select_mu_topr(st, assign, r_rem);
 f64 sum_excess = 0.0;
 if (comp_d) {
  u64 c = 0ULL;
  while (c < st->n_comps) {
   if (st->cl_g[c] > mu_opt) { sum_excess = sum_excess + (st->cl_g[c] - mu_opt); }
   c = c + 1ULL;
  }
 } else {
  si = 0ULL;
  while (si < ps) {
   u64 j = (u64)st->surv[si];
   if (assign[j] == L0_CARD_FAST_UNDEC && st->g_scores[j] > mu_opt) {
    sum_excess = sum_excess + (st->g_scores[j] - mu_opt);
   }
   si = si + 1ULL;
  }
 }
 f64 d1 = alpha * ytr - 0.5 * alpha * alpha * r2 + fixed_lam0 - fixed_conj -
      (f64)r_rem * mu_opt - sum_excess;
 if (st->has_unbounded_l1 == 0ULL && ytr > 0.0 && alpha == 1.0 && st->is_pure_nnls != 0ULL) {
  f64 denom = r2 + 2.0 * (fixed_conj + (f64)r_rem * mu_opt + sum_excess);
  if (denom > 1e-30) {
   f64 a_ray = ytr / denom;
   if (a_ray > 0.0 && a_ray < 10.0) {
    f64 d_ray = 0.5 * ytr * a_ray;
    bool zero_l0 = true;
    si = 0ULL;
    while (si < ps) {
     if (st->lam0[st->surv[si]] > 0.0) { zero_l0 = false; break; }
     si = si + 1ULL;
    }
    if (zero_l0 && d_ray > d1) {
     d1 = d_ray;
     alpha = a_ray;
     mu_opt = mu_opt * a_ray * a_ray;
    }
   }
  }
 }
 *mu_out = mu_opt;
 *alpha_out = alpha;
 return d1;
}

BWEN_FN void l0c_build_residual(L0CardState *st, u64 ws_len) {
 u64 n = st->prob->n;
 f64 *rb = st->r_buf;
 const f64 *yb = st->prob->y;
 u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
 if (n >= 16ULL) {
  u64 n4 = n & ~3ULL;
  while (i < n4) { c0_v4f64_storeu(rb + i, c0_v4f64_loadu(yb + i)); i = i + 4ULL; }
 }
#endif
 while (i < n) { rb[i] = yb[i]; i = i + 1ULL; }
 u64 k = 0ULL;
 while (k < ws_len) {
  u64 ck = (u64)st->ws_idx[k];
  f64 bk = st->beta_cand[ck];
  if (bk != 0.0) {
   const f64 *xj = st->prob->X + ck * n;
   i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
   if (n >= 16ULL) {
    v4f64 vb = c0_v4f64_splat(-bk);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
     c0_v4f64_storeu(rb + i,
      c0_v4f64_fma(vb, c0_v4f64_loadu(xj + i), c0_v4f64_loadu(rb + i)));
     c0_v4f64_storeu(rb + i + 4ULL,
      c0_v4f64_fma(vb, c0_v4f64_loadu(xj + i + 4ULL), c0_v4f64_loadu(rb + i + 4ULL)));
     i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
     c0_v4f64_storeu(rb + i,
      c0_v4f64_fma(vb, c0_v4f64_loadu(xj + i), c0_v4f64_loadu(rb + i)));
     i = i + 4ULL;
    }
   }
   while (i < n) { rb[i] = c0_f64_fma(-bk, xj[i], rb[i]); i = i + 1ULL; }
#else
   while (i < n) { rb[i] = rb[i] - bk * xj[i]; i = i + 1ULL; }
#endif
  }
  k = k + 1ULL;
 }
}

BWEN_FN bool l0c_certify_node_dual(L0CardState *st, const u8 *assign, u64 r_rem,
                  f64 mu, f64 alpha, u64 ws_len) {
 f64 cutoff = st->cutoff_P_hi;
 f64 tol_eff = l0c_tol_eff(st, cutoff);
 if (st->full_gram != 0ULL && l0c_gram_dual_lower(st, assign, r_rem, mu, alpha)) {
  if (st->cert.D_lo > st->ev_D_lo) { st->ev_D_lo = st->cert.D_lo; }
  f64 gap_hi = f64_sub_hi(cutoff, st->cert.D_lo);
  if (iv_is_finite(gap_hi) && gap_hi <= tol_eff) { return true; }
 }
 l0c_build_residual(st, ws_len);
 u64 n = st->prob->n;
 u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
 if (n >= 16ULL) {
  v4f64 va = c0_v4f64_splat(alpha);
  u64 n4 = n & ~3ULL;
  while (i < n4) {
   c0_v4f64_storeu(st->theta_buf + i, c0_v4f64_mul(va, c0_v4f64_loadu(st->r_buf + i)));
   i = i + 4ULL;
  }
 }
#endif
 while (i < n) { st->theta_buf[i] = alpha * st->r_buf[i]; i = i + 1ULL; }
 if (bwen_l0_card_fast_node_dual_lower(st, assign, st->theta_buf, r_rem, mu)) {
  if (st->cert.D_lo > st->ev_D_lo) { st->ev_D_lo = st->cert.D_lo; }
  f64 gap_hi = f64_sub_hi(cutoff, st->cert.D_lo);
  if (iv_is_finite(gap_hi) && gap_hi <= tol_eff) { return true; }
 }
 return false;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_ACCEL_H */
