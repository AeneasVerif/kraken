#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_ACCEL_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_ACCEL_H

/*
 * bwen_l0_card_fast_accel.h - Part 1 of 7 for Stage-1 fast exact L0-Card / Path / Top-M:
 *   Constants, state structs, sizing, SIMD 4-column dot kernels, cached outward-rounded
 *   node dual lower bound (with COMP_DISTINCT cluster-max & SOS1 MUST_PICK bonus),
 *   precomputation, and CSR SOS1 collinear-cluster builder.
 */

#include "bwen_checker.h"

#if !defined(LEANQBE_C0) && !defined(__LEANQBE_C0__)
#include <time.h>
#endif

#define L0_CARD_FAST_MAX_P        16384ULL
#define L0_CARD_FAST_MAX_K        64ULL
#define L0_CARD_FAST_MAX_M        64ULL
#define L0_CARD_FAST_GRAM_P       256ULL
#define L0_CARD_FAST_RES_P        2048ULL
#define L0_CARD_FAST_CACHE_COLS   512ULL
#define L0_CARD_FAST_MAX_WS       64ULL
#define L0_CARD_FAST_MAX_CUTS     16ULL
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
#define L0_CARD_FAST_FLAG_NO_SOS1       64ULL
#define L0_CARD_FAST_FLAG_EMIT_L0C1     128ULL
#define L0_CARD_FAST_FLAG_MIN_EFFECT    256ULL
#define L0_CARD_FAST_FLAG_EL0PS1        512ULL
#define L0_CARD_FAST_FLAG_EL0PS2        1024ULL
#define L0_CARD_FAST_FLAG_EL0PS4        4096ULL
#define L0_CARD_FAST_FLAG_NO_EL0PS      8192ULL
#define L0_CARD_FAST_FLAG_OBBT          16384ULL
#define L0_CARD_FAST_FLAG_RINS          32768ULL
#define L0_CARD_FAST_FLAG_NO_OBBT_RINS  65536ULL
#define L0_CARD_FAST_FLAG_KKT_OBBT      131072ULL
#define L0_CARD_FAST_FLAG_DEPTH_PSD     262144ULL
#define L0_CARD_FAST_FLAG_NO_KKT_OBBT   524288ULL
#define L0_PSD_MAX_M                    512ULL
#define L0_PSD_MAX_CTXS                 16ULL
#define L0_PSD_NO_CTX                   255u

#ifndef L0_CARD_FAST_DEFAULT_EL0PS_FLAGS
#define L0_CARD_FAST_DEFAULT_EL0PS_FLAGS \
  (L0_CARD_FAST_FLAG_EL0PS1 | L0_CARD_FAST_FLAG_EL0PS2 | L0_CARD_FAST_FLAG_EL0PS4)
#endif
#ifndef L0_CARD_FAST_DEFAULT_STAGE4_FLAGS
#define L0_CARD_FAST_DEFAULT_STAGE4_FLAGS \
  (L0_CARD_FAST_FLAG_OBBT | L0_CARD_FAST_FLAG_RINS | L0_CARD_FAST_FLAG_KKT_OBBT)
#endif

#define L0_CARD_FAST_UNDEC        0u
#define L0_CARD_FAST_FIXED0       1u
#define L0_CARD_FAST_FIXED1       2u
#define L0_CARD_FAST_MP_BASE      3u

/* Fix-op value tags (stored in L0CardFixOp.val):
 *   0..2: single-coord assign (var = col index)
 *   3:    OP_SLICE_FIX0   (var = (lo << 16) | len in sos_cols)
 *   4..67: OP_SLICE_MP(g = val - 4) (var = (lo << 16) | len in sos_cols)
 *   68:   OP_SLICE_UNDEC  (var = (lo << 16) | len in sos_cols)
 */
#define L0_CARD_OP_SLICE_FIX0     3u
#define L0_CARD_OP_SLICE_MP_BASE  4u
#define L0_CARD_OP_SLICE_UNDEC    68u
#define L0_CARD_OP_COMP_MP_BASE   70u
#define L0_CARD_OP_MP_DOM0        134u

/* Tree-node branch kinds for L0C1 emission */
#define L0_NODE_KIND_OPEN         0u
#define L0_NODE_KIND_PRUNED       1u
#define L0_NODE_KIND_CLOSED_LEAF  2u
#define L0_NODE_KIND_INFEAS       3u
#define L0_NODE_KIND_BRANCH_BIN   4u
#define L0_NODE_KIND_BRANCH_SOS1  5u
#define L0_NODE_KIND_SPLIT_SOS1   6u
#define L0_NODE_KIND_SING_SOS1    7u
#define L0_NODE_KIND_MC_PRUNED    8u
#define L0_NODE_KIND_PSD_PRUNED   9u
#define L0_NODE_KIND_PSD_MC_PRUNED 10u

/* Emit screening record kinds */
#define L0_EMIT_SCR_SINGLE        1u
#define L0_EMIT_SCR_RESCREEN      2u
#define L0_EMIT_SCR_MULTICUT      3u
#define L0_EMIT_SCR_PSD           5u

/* L0C1 wire tags (must match bwen_l0_card_checker.h verbatim) */
#define L0C1_WIRE_MAGIC           0x3143304CULL
#define L0C1_WIRE_VERSION         1ULL
#define L0C1_FLAG_EXACT_K         1ULL
#define L0C1_FLAG_COMP_DISTINCT   2ULL
#define L0C1_FLAG_MIN_EFFECT      4ULL
#define L0C1_FLAG_OBBT            8ULL
#define L0C1_FLAG_NODE_PSD        64ULL
#define L0C1_OP_SPARSE_BETA       1ULL
#define L0C1_OP_BRANCH            2ULL
#define L0C1_OP_SOS1_BRANCH       3ULL
#define L0C1_OP_SOS1_SPLIT        4ULL
#define L0C1_OP_SOS1_SINGLETON    5ULL
#define L0C1_OP_INFEAS            6ULL
#define L0C1_OP_COLLAPSE0         7ULL
#define L0C1_OP_COLLAPSE1         8ULL
#define L0C1_OP_DUAL_PRUNE        9ULL
#define L0C1_OP_CLOSE_LEAF        10ULL
#define L0C1_OP_SCREEN            11ULL
#define L0C1_OP_RESCREEN_MU       12ULL
#define L0C1_OP_MULTICUT_PRUNE    13ULL
#define L0C1_OP_MULTICUT_SCREEN   14ULL
#define L0C1_OP_OBBT_TIGHTEN      15ULL
#define L0C1_OP_NODE_PSD          18ULL
#define L0C1_OP_PSD_PRUNE         19ULL
#define L0C1_OP_PSD_MC_PRUNE      20ULL
#define L0C1_OP_PSD_SCREEN        21ULL
#define L0C1_OBBT_DUAL_XJ         0ULL
#define L0C1_OBBT_PRIMAL_XJ       1ULL
#define L0C1_OBBT_DUAL_KKT        2ULL
#define L0_CARD_FAST_MAX_OBBT     32ULL

#define L0C1_SCR_KIND_FIX0        0ULL
#define L0C1_SCR_KIND_FIX1        1ULL
#define L0C1_SCR_KIND_MP_COMP     2ULL
#define L0C1_SCR_KIND_MP_DOM0     3ULL
#define L0C1_WEIGHT_ONE           (1ULL << 48ULL)
#define L0C1_WEIGHT_SCALE_BITS    0x3CF0000000000000ULL

typedef struct {
  f64 D_lo;
  f64 mu_hint;
  u64 must_mask;
  u32 parent;
  u32 bvar;
  u32 next_bvar;
  u32 fix_off;
  u32 mp_lo;
  u16 mp_len;
  u16 fix_len;
  u16 depth;
  u8  bval;
  u8  k1;
  u8  bkind;
  u8  mp_g;
  u16 pad0;
} L0CardTreeNode;

typedef struct {
  u32 var;
  u32 val;
} L0CardFixOp;

typedef struct {
  f64 mu;
  u32 next;
  u32 theta_slot;
  u32 fix_off;
  u32 fix_len;
  u32 mc_w_off;
  u8  scr_kind;
  u8  mc_T;
  u8  psd_ctx;
  u8  pad0;
} L0CardEmitScr;

typedef struct {
  f64 mc_mu;
  u32 child0;
  u32 child1;
  u32 theta_slot;
  u32 scr_head;
  u32 scr_tail;
  u32 mc_w_off;
  u32 b_aux0;
  u32 b_aux1;
  u32 pool_idx;
  u8  kind;
  u8  collapse_op;
  u8  mp_g;
  u8  mc_T;
} L0CardEmitMeta;

typedef struct {
  u32 owner_nid;
  u32 m;
  u32 col_off;
  u32 mat_off;
  f64 mu_hint;
  u8  needed;
  u8  pad0;
  u16 pad1;
  u32 pad2;
} L0CardPsdCtx;

typedef struct {
  u32 scr_head;
  u32 scr_tail;
  u32 eta_off;
  u8  owner_ctx;
  u8  use_ctx;
  u8  is_mc;
  u8  pad0;
} L0CardEmitPsdMeta;

typedef struct {
  L0CardPsdCtx *ctxs;
  u16 *node_tried_m;
  u8  *node_ctx_id;
  u32 *cols_arena;
  f64 *mat_arena;
  f64 *U_scratch;
  f64 *mc_etas;
  f64 *mc_c_hi;
  f64 *mc_fit_lo;
  f64 *eta_tmp;
  f64 *a_lo;
  f64 *a_hi;
  f64 *tmp_beta;
  f64 *tmp_grad;
  f64 *tmp_tau_p;
  f64 *tmp_tau_n;
  f64 *tmp_slp_p;
  f64 *tmp_slp_n;
  f64 *tmp_best_eta;
  f64 *tmp_cur_eta;
  f64 *tmp_best_cb;
  f64 *tmp_mu_grid;
  L0CardEmitPsdMeta *emit_meta;
  f64 *emit_etas;
  u64 emit_eta_cap;
  u64 emit_eta_len;
  u64 m_cap;
  u64 col_cap;
  u64 col_len;
  u64 mat_cap;
  u64 mat_len;
  u64 ctx_cnt;
  u64 big_interior_tries;
  f64 cert_mu_out;
  f64 cert_d_lo_out;
  f64 cert_fit_lo_out;
  f64 best_d;
  f64 best_mu;
  f64 best_fit;
  u64 best_T;
  u64 best_is_mc;
  f64 ev_mu;
  u32 ev_eta_off;
  u32 ev_mc_T;
  u32 ev_mc_w_off;
  u32 root_scr_head;
  u32 root_scr_tail;
  u32 ev_scr_head;
  u32 ev_scr_tail;
  u16 last_tried_m;
  u8  root_ctx;
  u8  ev_use_ctx;
  u8  ev_is_mc;
  u8  cur_child_ctx;
  u8  cur_child_owner;
  u8  pad0;
  u16 cur_child_tried;
  u16 pad1;
  u32 sv_scr_head;
  u32 sv_scr_tail;
  u64 th_save_len;
  f64 build_max_rho;
  u64 eligible_nodes;
  u64 attempts;
  u64 inits;
  u64 root_init;
  u64 depth_inits;
  u64 evals;
  u64 prunes;
  u64 screens;
  i64 first_depth;
  u64 first_m;
  u64 min_m;
  f64 setup_ms;
} L0CardFastPsd;

typedef struct {
  BwenCertOut cert;
  const BwenProb *prob;
  const f64 *lam0;
  const u32 *comp_id;
  f64 tol;
  f64 delta_min;
  u64 max_nodes;
  u64 flags;
  u64 k_cap;
  u64 pool_m;
  u64 max_time_us;
  u64 start_us;
  u64 p_stride;
  u64 full_gram;
  u64 res_mode;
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
  f64 *r_prev;
  f64 *theta_buf;
  u64 r_prev_valid;
  f64 *beta_cand;
  f64 *beta_tmp;
  f64 *beta_unc;
  f64 *xtr;
  f64 *g_scores;
  f64 *cl_g;
  f64 *dot_lo;
  f64 *dot_hi;
  u64 dot_cache_hash;
  u64 dot_cache_valid;
  u32 *surv;
  u64 n_comps;
  u64 p_surv;
  u64 surv_compacted;
  /* SOS1 whole-cluster CSR */
  u32 *sos_comp_id;
  u32 *sos_off;
  u32 *sos_cols;
  u64 n_sos_comps;
  u64 has_sos_multi;
  /* Pseudocost tables (reliability branching for p <= 256) */
  f64 *pc_sum0;
  f64 *pc_sum1;
  u32 *pc_cnt0;
  u32 *pc_cnt1;
  f64 *tau_pos;
  f64 *tau_neg;
  f64 *slope_pos;
  f64 *slope_neg;
  u8  *root_assign;
  u8  *cur_assign;
  u8  *in_ws;
  u8  *in_act;
  u8  *vis_flag;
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
  f64 *mp_max;
  u32 *mp_cnt;
  u32 *tmp4_idx;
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
  f64 cert_mu;
  f64 cert_fit_lo;
  f64 ev_alpha;
  f64 ev_z_sum;
  u64 ev_pruned;
  u64 ev_ws_len;
  u64 ev_bvar;
  u64 ev_depth;
  u64 cur_must_mask;
  u64 root_must_mask;
  f64 root_D_lo_stat;
  u64 root_psurv_stat;
  u64 root_k1_stat;
  u64 ev_pool_hit;
  u64 allow_mid_simprune;
  u64 ev_k1_out;
  u64 ev_mc_T;
  f64 ev_mc_mu;
  u64 mc_seed_len;
  u64 mc_vlen;
  u64 mc_r_rem;
  u32 ev_scr_head;
  u32 ev_scr_tail;
  u32 ev_mc_th_slot;
  u32 ev_mc_w_off;
  u32 scr_th_slot;
  u32 scr_mc_w_off;
  u32 mc_forbid_col;
  u32 scr_mc_T;
  const f64 *mc_w_ptr;
  /* EL0PS-4 Kelley multi-cut buffers (EL0PS-3 intentionally skipped per ablation) */
  f64 *mc_thetas;
  f64 *mc_c_hi;
  f64 *mc_bar_c;
  f64 *mc_fit_lo;
  f64 *mc_w;
  f64 *mc_best_w;
  f64 *mc_grad_w;
  u64 *mc_w_int;
  u32 *mc_cands;
  u32 *mc_cl_best;
  u32 *mc_oa_supp;
  u32 *mc_oa_len;
  L0CardTreeNode *tree_nodes;
  u64 tree_cap;
  u64 tree_len;
  f64 *heap_lb;
  u32 *heap_nid;
  u64 heap_len;
  L0CardFixOp *fix_ops;
  u64 fix_cap;
  u64 fix_len;
  /* Optional L0C1 emission buffers (carved from work tail when EMIT_L0C1 set) */
  u64 emit_enabled;
  u8  *l0c1_out_ptr;
  u64 l0c1_out_cap;
  u64 l0c1_out_bytes;
  L0CardEmitMeta *emit_meta;
  f64 *emit_thetas;
  u64 emit_theta_cap;
  u64 emit_theta_len;
  u32 *emit_dfs_stack;
  u64 emit_dfs_cap;
  L0CardEmitScr *emit_scrs;
  u64 emit_scr_cap;
  u64 emit_scr_len;
  u64 *emit_mc_weights;
  u64 emit_mc_w_cap;
  u64 emit_mc_w_len;
  u32 root_scr_head;
  u32 root_scr_tail;
  /* Stage-4 Approved #4 Nonneg OBBT + #5 RINS scratch (0 local arrays!) */
  BwenProb *prob_mut;
  const f64 *orig_hi;
  f64 *obbt_hi;
  u64 *obbt_emit_mode;
  f64 *obbt_emit_mu;
  u32 *obbt_emit_th_slot;
  u64 *obbt_pool_nnz;
  u32 *obbt_pool_supp;
  f64 *obbt_pool_vals;
  f64 *rins_G;
  u32 *rins_pool;
  f64 *rins_grad;
  u8  *rins_in_s;
  u32 *rins_u32;
  f64 *rins_f64;
  u64 obbt_nonneg_ok;
  u64 obbt_emit_cnt;
  u64 obbt_tightened_cnt;
  u64 obbt_pool_len;
  f64 obbt_P_cut;
  f64 obbt_best_P_hi;
  u64 rins_improvements;
  /* Optional Study D 1A KKT-OBBT emit arena (NULL / 0 when flag unset) */
  u32 *obbt_emit_kkt_off;
  u32 *obbt_emit_kkt_len;
  u32 *emit_kkt_col;
  f64 *emit_kkt_tau;
  u64 emit_kkt_cap;
  u64 emit_kkt_len;
  /* Optional Upgrade 1B DepthPSD state (NULL & 0 extra bytes when DEPTH_PSD unset) */
  L0CardFastPsd *psd;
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

static inline u64 l0c_hash_vec(const f64 *v, u64 n) {
  u64 h = 0x9E3779B97F4A7C15ULL ^ n;
  u64 i = 0ULL;
  while (i < n) {
    u64 b = c0_f64_to_bits(v[i]);
    h = (h ^ b) * 0xBF58476D1CE4E5B9ULL;
    h = h ^ (h >> 31ULL);
    i = i + 1ULL;
  }
  return h;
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
  } else if (p <= L0_CARD_FAST_RES_P) {
    sz = sz + L0_CARD_FAST_CACHE_COLS * p * 8ULL;
    sz = sz + bwen_align8(L0_CARD_FAST_CACHE_COLS * 4ULL) + L0_CARD_FAST_CACHE_COLS * 8ULL;
    sz = sz + bwen_align8(p * 4ULL);
  }
  /* work_2n(2n) + r_buf(n) + r_prev(n) + theta_buf(n) = 5n */
  sz = sz + 5ULL * n * 8ULL;
  /* beta_cand, beta_tmp, beta_unc, xtr, g_scores, cl_g, dot_lo, dot_hi,
     tau_pos, tau_neg, slope_pos, slope_neg, pc_sum0, pc_sum1, surv, persp_cands (16 * p * 8) */
  sz = sz + 16ULL * p * 8ULL;
  /* sos_comp_id(p*4), sos_off((p+1)*4), sos_cols(p*4), pc_cnt0(p*4), pc_cnt1(p*4) */
  sz = sz + bwen_align8(p * 4ULL) + bwen_align8((p + 1ULL) * 4ULL) + bwen_align8(p * 4ULL);
  sz = sz + bwen_align8(p * 4ULL) + bwen_align8(p * 4ULL);
  sz = sz + 5ULL * ps;
  sz = sz + 15ULL * L0_CARD_FAST_MAX_WS * 8ULL;
  sz = sz + 2ULL * L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS * 8ULL;
  /* top_heap + mp_max(64) + mp_cnt(64) + tmp4_idx(8) */
  sz = sz + (L0_CARD_FAST_MAX_K + 4ULL) * 8ULL + 64ULL * 8ULL + 64ULL * 4ULL + 32ULL;
  sz = sz + 7ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  sz = sz + 16ULL * (L0_CARD_FAST_MAX_K + 2ULL) * 8ULL;
  sz = sz + L0_CARD_FAST_MAX_TREE * (u64)sizeof(L0CardTreeNode);
  sz = sz + L0_CARD_FAST_MAX_TREE * 16ULL;
  sz = sz + L0_CARD_FAST_MAX_FIX * (u64)sizeof(L0CardFixOp);
  /* EL0PS-4 Kelley multi-cut scratch buffers */
  sz = sz + L0_CARD_FAST_MAX_CUTS * n * 8ULL;                               /* mc_thetas */
  sz = sz + L0_CARD_FAST_MAX_CUTS * p * 8ULL;                               /* mc_c_hi */
  sz = sz + p * 8ULL;                                                       /* mc_bar_c */
  sz = sz + 5ULL * L0_CARD_FAST_MAX_CUTS * 8ULL;                            /* fit,w,bw,gw,w_int */
  sz = sz + bwen_align8(p * 4ULL);                                          /* mc_cands */
  sz = sz + bwen_align8(p * 4ULL);                                          /* mc_cl_best */
  sz = sz + bwen_align8(L0_CARD_FAST_MAX_CUTS * (L0_CARD_FAST_MAX_K + 2ULL) * 4ULL); /* oa_supp */
  sz = sz + bwen_align8(L0_CARD_FAST_MAX_CUTS * 4ULL);                      /* mc_oa_len */
  /* Stage-4 #4 OBBT + #5 RINS scratch (0 local arrays) */
  sz = sz + p * 8ULL;                                                       /* obbt_hi */
  sz = sz + L0_CARD_FAST_MAX_OBBT * 16ULL + bwen_align8(L0_CARD_FAST_MAX_OBBT * 4ULL);
  sz = sz + pool_m * 8ULL + bwen_align8(pool_m * k_max * 4ULL) + pool_m * k_max * 8ULL;
  sz = sz + 64ULL * 64ULL * 8ULL + bwen_align8(64ULL * 4ULL) + 64ULL * 8ULL + 64ULL;
  sz = sz + bwen_align8((14ULL * (L0_CARD_FAST_MAX_K + 2ULL) + 32ULL) * 4ULL);
  sz = sz + (2ULL * (L0_CARD_FAST_MAX_K + 2ULL) + 32ULL) * 8ULL;
  return sz;
}

/* 1b. Exact extra workspace bytes when L0_CARD_FAST_FLAG_DEPTH_PSD is set (0 when unset) */
BWEN_FN u64 bwen_l0_card_fast_psd_extra_bytes(u64 n, u64 p) {
  u64 sz = bwen_align8((u64)sizeof(L0CardFastPsd));
  sz = sz + bwen_align8(L0_PSD_MAX_CTXS * (u64)sizeof(L0CardPsdCtx));
  sz = sz + bwen_align8(L0_CARD_FAST_MAX_TREE * 2ULL);
  sz = sz + bwen_align8(L0_CARD_FAST_MAX_TREE);
  u64 mc = (n < L0_PSD_MAX_M) ? n : L0_PSD_MAX_M;
  if (p < mc) { mc = p; }
  if (mc < 2ULL) { return sz; }
  u64 col_cap = L0_PSD_MAX_CTXS * mc;
  u64 mat_cap = L0_PSD_MAX_CTXS * (2ULL * mc * mc + 4ULL * mc);
  if (mat_cap > 1048576ULL) { mat_cap = 1048576ULL; }
  u64 min_mat = 2ULL * mc * mc + 6ULL * mc;
  if (mat_cap < min_mat) { mat_cap = min_mat; }
  sz = sz + bwen_align8(col_cap * 4ULL);
  sz = sz + mat_cap * 8ULL;
  sz = sz + mc * mc * 8ULL;
  sz = sz + L0_CARD_FAST_MAX_CUTS * mc * 8ULL;
  sz = sz + L0_CARD_FAST_MAX_CUTS * mc * 8ULL;
  sz = sz + L0_CARD_FAST_MAX_CUTS * 8ULL;
  sz = sz + 13ULL * mc * 8ULL + 16ULL * 8ULL;
  return sz;
}

/* 1c. Flag-aware exact 8-byte aligned scratch buffer size for solve_bytes */
BWEN_FN u64 bwen_l0_card_fast_work_bytes_flags(u64 n, u64 p, u64 k_max,
                                               u64 pool_m, u64 flags) {
  u64 base = bwen_l0_card_fast_work_bytes(n, p, k_max, pool_m);
  if (base == 0ULL) { return 0ULL; }
  if ((flags & L0_CARD_FAST_FLAG_DEPTH_PSD) != 0ULL) {
    return base + bwen_l0_card_fast_psd_extra_bytes(n, p);
  }
  return base;
}

/* 2. Exact 8-byte aligned scratch buffer size for path_bytes (q = 1..q_max) */
BWEN_FN u64 bwen_l0_card_fast_path_work_bytes(u64 n, u64 p, u64 q_max) {
  u64 base = bwen_l0_card_fast_work_bytes(n, p, q_max, 1ULL);
  if (base == 0ULL) { return 0ULL; }
  return base + q_max * (L0_CARD_FAST_PATH_REC + p * 8ULL);
}

/* 3. Fast SIMD dot product */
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

/* 4. Fused contiguous 4-column dot product against y/r */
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

/* 5. Fused indexed 4-column dot product against y/theta (works across non-contiguous survivors!) */
BWEN_FN void l0c_dot4_indexed(const f64 *X, const u32 *cols4, const f64 *y,
                              u64 n, f64 *out4) {
  const f64 *x0 = X + (u64)cols4[0] * n;
  const f64 *x1 = X + (u64)cols4[1] * n;
  const f64 *x2 = X + (u64)cols4[2] * n;
  const f64 *x3 = X + (u64)cols4[3] * n;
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
  u64 mp_act = 0ULL;
  if (st->cur_must_mask != 0ULL) {
    u64 g = 0ULL;
    while (g < 64ULL) {
      if (((st->cur_must_mask >> g) & 1ULL) != 0ULL) { mp_act = mp_act + 1ULL; }
      g = g + 1ULL;
    }
  }
  u64 r_out = (r_rem > mp_act) ? (r_rem - mp_act) : 0ULL;
  if (r_rem == 0ULL) { return 0.0; }
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  u64 k_keep = r_out + 1ULL;
  f64 *h = st->top_heap;
  u64 hlen = 0ULL;
  u64 n_free = 0ULL;
  u64 lim = comp_d ? st->n_comps : st->p_surv;
  u64 si = 0ULL;
  while (si < lim) {
    bool is_free = comp_d ? (st->cl_g[si] >= 0.0)
                          : (assign[st->surv[si]] == L0_CARD_FAST_UNDEC);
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
  if (n_free <= r_out || hlen < k_keep) { return 0.0; }
  return (h[0] > 0.0) ? h[0] : 0.0;
}

/* Helper: accumulate one column's certified dual contribution */
BWEN_FN bool l0c_dual_accum_col(L0CardState *st, u64 j, u8 ast, f64 cj,
                                f64 mu, f64 *acc_io) {
  const f64 *lam0 = st->lam0;
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  if (ast == L0_CARD_FAST_FIXED1) {
    acc_io[0] = f64_add_lo(acc_io[0], lam0[j]);
    acc_io[1] = f64_add_hi(acc_io[1], cj);
  } else if (ast >= L0_CARD_FAST_MP_BASE) {
    u64 g = (u64)(ast - L0_CARD_FAST_MP_BASE);
    if (g >= 64ULL) { return false; }
    f64 gj_hi = f64_sub_hi(cj, lam0[j]);
    if (!iv_is_finite(gj_hi)) { return false; }
    if (st->mp_cnt[g] == 0u || gj_hi > st->mp_max[g]) { st->mp_max[g] = gj_hi; }
    st->mp_cnt[g] = st->mp_cnt[g] + 1u;
    if (!comp_d && cj > 0.0) {
      f64 diff_hi = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
      if (!iv_is_finite(diff_hi)) { return false; }
      if (diff_hi > 0.0) { acc_io[1] = f64_add_hi(acc_io[1], diff_hi); }
    }
  } else if (cj > 0.0) {
    f64 diff_hi = f64_sub_hi(cj, f64_add_lo(lam0[j], mu));
    if (!iv_is_finite(diff_hi)) { return false; }
    if (diff_hi > 0.0) {
      if (comp_d) {
        u32 cid = st->comp_id[j];
        if (diff_hi > st->cl_g[cid]) { st->cl_g[cid] = diff_hi; }
      } else {
        acc_io[1] = f64_add_hi(acc_io[1], diff_hi);
      }
    }
  }
  return iv_is_finite(acc_io[0]) && iv_is_finite(acc_io[1]);
}

/* Exact mu-shifted TopSum_r outward-rounded dual lower bound:
 *   - 4-column vectorized l0c_dot4_indexed (cuts cert_xtheta_ms by ~2x!)
 *   - Caches (dot_lo[j], dot_hi[j]) + theta hash for 0-cost l0c_screen_node!
 *   - Supports COMP_DISTINCT cluster-max & SOS1 MUST_PICK dual bonus!
 */
BWEN_FN bool bwen_l0_card_fast_node_dual_lower(L0CardState *st, const u8 *assign,
                                              const f64 *theta, u64 r_rem, f64 mu) {
  const BwenProb *prob = st->prob;
  BwenCertOut *out = &st->cert;
  u64 n = prob->n;
  st->dot_cache_valid = 0ULL;
  if (!iv_is_finite(mu) || !(mu >= 0.0)) { out->D_lo = iv_ninf(); return false; }
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(theta[i])) { out->D_lo = iv_ninf(); return false; }
    i = i + 1ULL;
  }
  if (!l0c_iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->D_lo = iv_ninf(); return false;
  }
  f64 yt_lo = out->tmp_lo;
  if (!l0c_iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)) {
    out->D_lo = iv_ninf(); return false;
  }
  f64 tt_hi = out->tmp_hi;
  f64 tau_hi = f64_sqrt_hi(tt_hi);
  f64 dual_fit_lo = f64_sub_lo(yt_lo, f64_mul_hi(0.5, tt_hi));
  if (!iv_is_finite(dual_fit_lo) || !iv_is_finite(tau_hi)) {
    out->D_lo = iv_ninf(); return false;
  }
  f64 coeff_tau_hi = f64_mul_hi(st->n_coeff_hi, tau_hi);
  bool fast_cs = iv_is_finite(coeff_tau_hi) && iv_is_finite(st->eta_n);
  f64 *acc_io = st->tmp4 + 8ULL;
  acc_io[0] = 0.0;
  acc_io[1] = (r_rem > 0ULL && mu > 0.0) ? f64_mul_hi((f64)r_rem, mu) : 0.0;
  if (!iv_is_finite(acc_io[1])) { out->D_lo = iv_ninf(); return false; }
  bool comp_d = ((st->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                (st->comp_id != NULL) && (st->n_comps > 0ULL);
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) { st->cl_g[c] = 0.0; c = c + 1ULL; }
  }
  u64 g = 0ULL;
  while (g < 64ULL) { st->mp_cnt[g] = 0u; st->mp_max[g] = iv_ninf(); g = g + 1ULL; }
  u64 b_cnt = 0ULL;
  u64 si = 0ULL;
  while (si < st->p_surv) {
    u64 j = (u64)st->surv[si];
    u8 ast = assign[j];
    if (ast == L0_CARD_FAST_FIXED0) {
      st->dot_lo[j] = iv_qnan();
      st->dot_hi[j] = iv_qnan();
      st->mc_bar_c[j] = 0.0;
    } else if (fast_cs) {
      st->tmp4_idx[b_cnt] = (u32)j;
      b_cnt = b_cnt + 1ULL;
      if (b_cnt == 4ULL) {
        l0c_dot4_indexed(prob->X, st->tmp4_idx, theta, n, st->tmp4);
        u64 t = 0ULL;
        while (t < 4ULL) {
          u64 cj_idx = (u64)st->tmp4_idx[t];
          u8 cast = assign[cj_idx];
          f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[cj_idx], coeff_tau_hi),
                                  st->eta_n);
          f64 vlo = iv_is_finite(err_hi) ? f64_sub_lo(st->tmp4[t], err_hi) : iv_ninf();
          f64 vhi = iv_is_finite(err_hi) ? f64_add_hi(st->tmp4[t], err_hi) : iv_pinf();
          f64 cj = iv_pinf();
          bool have_cj = false;
          if (iv_is_finite(vlo) && iv_is_finite(vhi)) {
            if (cast == L0_CARD_FAST_UNDEC &&
                f64_sub_hi(vhi, prob->lam_pos[cj_idx]) <= 0.0 &&
                f64_sub_hi(-vlo, prob->lam_neg[cj_idx]) <= 0.0) {
              cj = 0.0; have_cj = true;
            } else {
              cj = bwen_coord_conj_hi_p(prob, cj_idx, vlo, vhi);
              if (iv_is_finite(cj)) { have_cj = true; }
            }
          }
          if (!have_cj) {
            if (st->emit_enabled != 0ULL) {
              out->D_lo = iv_ninf(); return false;
            }
            if (!l0c_iv_dot_f64(prob->X + cj_idx * n, theta, n, &vlo, &vhi)) {
              out->D_lo = iv_ninf(); return false;
            }
            cj = bwen_coord_conj_hi_p(prob, cj_idx, vlo, vhi);
            if (!iv_is_finite(cj)) { out->D_lo = iv_ninf(); return false; }
          }
          st->dot_lo[cj_idx] = vlo;
          st->dot_hi[cj_idx] = vhi;
          st->mc_bar_c[cj_idx] = cj;
          if (!l0c_dual_accum_col(st, cj_idx, cast, cj, mu, acc_io)) {
            out->D_lo = iv_ninf(); return false;
          }
          t = t + 1ULL;
        }
        b_cnt = 0ULL;
      }
    } else {
      f64 vlo = 0.0; f64 vhi = 0.0;
      if (!l0c_iv_dot_f64(prob->X + j * n, theta, n, &vlo, &vhi)) {
        out->D_lo = iv_ninf(); return false;
      }
      f64 cj = bwen_coord_conj_hi_p(prob, j, vlo, vhi);
      if (!iv_is_finite(cj)) { out->D_lo = iv_ninf(); return false; }
      st->dot_lo[j] = vlo;
      st->dot_hi[j] = vhi;
      st->mc_bar_c[j] = cj;
      if (!l0c_dual_accum_col(st, j, ast, cj, mu, acc_io)) {
        out->D_lo = iv_ninf(); return false;
      }
    }
    si = si + 1ULL;
  }
  /* Flush tail (< 4 active columns) */
  u64 t = 0ULL;
  while (t < b_cnt) {
    u64 cj_idx = (u64)st->tmp4_idx[t];
    u8 cast = assign[cj_idx];
    const f64 *xj = prob->X + cj_idx * n;
    f64 err_hi = f64_add_hi(f64_mul_hi(st->col_norm_iv_hi[cj_idx], coeff_tau_hi), st->eta_n);
    f64 vlo = 0.0; f64 vhi = 0.0;
    f64 cj = iv_pinf();
    bool have_cj = false;
    if (iv_is_finite(err_hi) && l0c_iv_dot_norm_f64(xj, theta, n, err_hi, &vlo, &vhi)) {
      if (cast == L0_CARD_FAST_UNDEC &&
          f64_sub_hi(vhi, prob->lam_pos[cj_idx]) <= 0.0 &&
          f64_sub_hi(-vlo, prob->lam_neg[cj_idx]) <= 0.0) {
        cj = 0.0; have_cj = true;
      } else {
        cj = bwen_coord_conj_hi_p(prob, cj_idx, vlo, vhi);
        if (iv_is_finite(cj)) { have_cj = true; }
      }
    }
    if (!have_cj) {
      if (st->emit_enabled != 0ULL) {
        out->D_lo = iv_ninf(); return false;
      }
      if (!l0c_iv_dot_f64(xj, theta, n, &vlo, &vhi)) { out->D_lo = iv_ninf(); return false; }
      cj = bwen_coord_conj_hi_p(prob, cj_idx, vlo, vhi);
      if (!iv_is_finite(cj)) { out->D_lo = iv_ninf(); return false; }
    }
    st->dot_lo[cj_idx] = vlo;
    st->dot_hi[cj_idx] = vhi;
    st->mc_bar_c[cj_idx] = cj;
    if (!l0c_dual_accum_col(st, cj_idx, cast, cj, mu, acc_io)) {
      out->D_lo = iv_ninf(); return false;
    }
    t = t + 1ULL;
  }
  if (comp_d) {
    u64 c = 0ULL;
    while (c < st->n_comps) {
      if (st->cl_g[c] > 0.0) {
        acc_io[1] = f64_add_hi(acc_io[1], st->cl_g[c]);
        if (!iv_is_finite(acc_io[1])) { out->D_lo = iv_ninf(); return false; }
      }
      c = c + 1ULL;
    }
  }
  /* Add MUST_PICK group contributions:
   *   - If max_{j in G} g_j < mu: bonus_lo += f64_sub_lo(mu, max_g) >= 0!
   *   - Under COMP_DISTINCT, if max_g > mu: conj_hi += f64_sub_hi(max_g, mu)!
   */
  f64 bonus_lo = 0.0;
  g = 0ULL;
  while (g < 64ULL) {
    if (st->mp_cnt[g] > 0u) {
      f64 mg = st->mp_max[g];
      if (!iv_is_finite(mg)) { out->D_lo = iv_ninf(); return false; }
      if (mg < mu) {
        f64 b_g = f64_sub_lo(mu, mg);
        if (!iv_is_finite(b_g)) { out->D_lo = iv_ninf(); return false; }
        if (b_g > 0.0) { bonus_lo = f64_add_lo(bonus_lo, b_g); }
      } else if (comp_d && mg > mu) {
        f64 e_g = f64_sub_hi(mg, mu);
        if (!iv_is_finite(e_g)) { out->D_lo = iv_ninf(); return false; }
        if (e_g > 0.0) { acc_io[1] = f64_add_hi(acc_io[1], e_g); }
      }
      if (!iv_is_finite(bonus_lo) || !iv_is_finite(acc_io[1])) {
        out->D_lo = iv_ninf(); return false;
      }
    }
    g = g + 1ULL;
  }
  f64 d_lo = f64_sub_lo(f64_add_lo(dual_fit_lo, f64_add_lo(acc_io[0], bonus_lo)), acc_io[1]);
  if (!iv_is_finite(d_lo)) { out->D_lo = iv_ninf(); return false; }
  out->D_lo = d_lo;
  st->cert_fit_lo = dual_fit_lo;
  st->dot_cache_hash = l0c_hash_vec(theta, n);
  st->dot_cache_valid = 1ULL;
  return true;
}

/* Build CSR (sos_off, sos_cols, sos_comp_id) for SOS1 whole-cluster branching.
 * Uses caller comp_id if provided; else auto-detects corr > 0.99 collinear clusters
 * for p > 64 using a 4-probe Rademacher sketch + exact neighbor cosine verification.
 */
BWEN_FN void l0c_build_sos1_clusters(L0CardState *st) {
  const BwenProb *prob = st->prob;
  u64 n = prob->n;
  u64 p = prob->p;
  st->has_sos_multi = 0ULL;
  if (st->comp_id != NULL && st->n_comps > 0ULL) {
    u64 j = 0ULL;
    while (j < p) { st->sos_comp_id[j] = st->comp_id[j]; j = j + 1ULL; }
    st->n_sos_comps = st->n_comps;
  } else if (p > 64ULL && (st->flags & L0_CARD_FAST_FLAG_NO_SOS1) == 0ULL) {
    /* Fast O(n * p) 2-probe sketch (g_scores, cl_g) + bounded neighbor cosine >= 0.99 (< 5 ms!) */
    f64 inv_sn = 1.0 / c0_f64_sqrt((f64)n);
    u64 j = 0ULL;
    while (j < p) {
      const f64 *xj = prob->X + j * n;
      f64 norm_j = c0_f64_sqrt(st->col_norm2[j]);
      f64 inv_n = (norm_j > 1e-18) ? (inv_sn / norm_j) : 0.0;
      f64 s0 = 0.0; f64 s1 = 0.0;
      u64 i = 0ULL;
      while (i < n) {
        f64 xij = xj[i];
        u64 m0 = (i * 2654435761ULL) ^ (i >> 3ULL);
        u64 m1 = (i * 2246822519ULL) ^ (i >> 5ULL);
        s0 = s0 + (((m0 & 1ULL) == 0ULL) ? xij : -xij);
        s1 = s1 + (((m1 & 1ULL) == 0ULL) ? xij : -xij);
        i = i + 1ULL;
      }
      if (s0 < 0.0) { s0 = -s0; s1 = -s1; }
      st->g_scores[j] = s0 * inv_n;
      st->cl_g[j] = s1 * inv_n;
      st->surv[j] = (u32)j;
      st->sos_comp_id[j] = 0xFFFFFFFFu;
      j = j + 1ULL;
    }
    u64 gap = p >> 1ULL;
    while (gap > 0ULL) {
      u64 i = gap;
      while (i < p) {
        u32 tmp_id = st->surv[i];
        f64 key = st->g_scores[tmp_id];
        u64 k = i;
        while (k >= gap && st->g_scores[st->surv[k - gap]] > key) {
          st->surv[k] = st->surv[k - gap];
          k = k - gap;
        }
        st->surv[k] = tmp_id;
        i = i + 1ULL;
      }
      gap = gap >> 1ULL;
    }
    /* Greedy representative clustering: 2-probe filter rejects > 98% of non-twins in O(1)! */
    u32 next_cid = 0u;
    u64 a = 0ULL;
    while (a < p) {
      u32 ja = st->surv[a];
      if (st->sos_comp_id[ja] == 0xFFFFFFFFu) {
        u32 cid = next_cid;
        next_cid = next_cid + 1u;
        st->sos_comp_id[ja] = cid;
        f64 na = c0_f64_sqrt(st->col_norm2[ja]);
        if (na > 1e-18) {
          const f64 *xa = prob->X + (u64)ja * n;
          f64 ka0 = st->g_scores[ja];
          f64 ka1 = st->cl_g[ja];
          u64 b = a + 1ULL;
          u64 checks = 0ULL;
          while (b < p && checks < 256ULL) {
            u32 jb = st->surv[b];
            if (st->g_scores[jb] - ka0 > 0.145) { break; }
            if (st->sos_comp_id[jb] == 0xFFFFFFFFu && iv_abs(st->cl_g[jb] - ka1) <= 0.145) {
              f64 nb = c0_f64_sqrt(st->col_norm2[jb]);
              if (nb > 1e-18) {
                checks = checks + 1ULL;
                f64 d = l0c_dot(xa, prob->X + (u64)jb * n, n);
                if (iv_abs(d) >= 0.99 * na * nb) {
                  st->sos_comp_id[jb] = cid;
                }
              }
            }
            b = b + 1ULL;
          }
        }
      }
      a = a + 1ULL;
    }
    st->n_sos_comps = (u64)next_cid;
    j = 0ULL;
    while (j < p) { st->surv[j] = (u32)j; st->cl_g[j] = 0.0; j = j + 1ULL; }
  } else {
    u64 j = 0ULL;
    while (j < p) { st->sos_comp_id[j] = (u32)j; j = j + 1ULL; }
    st->n_sos_comps = p;
  }
  /* Build CSR sos_off[n_sos_comps + 1] and sos_cols[p] */
  u64 nc = st->n_sos_comps;
  u64 c = 0ULL;
  while (c <= nc) { st->sos_off[c] = 0u; c = c + 1ULL; }
  u64 j = 0ULL;
  while (j < p) {
    u32 cid = st->sos_comp_id[j];
    st->sos_off[(u64)cid + 1ULL] = st->sos_off[(u64)cid + 1ULL] + 1u;
    j = j + 1ULL;
  }
  c = 0ULL;
  while (c < nc) {
    if (st->sos_off[c + 1ULL] >= 2u) { st->has_sos_multi = 1ULL; }
    st->sos_off[c + 1ULL] = st->sos_off[c + 1ULL] + st->sos_off[c];
    c = c + 1ULL;
  }
  /* Scatter into sos_cols using pc_cnt0 temporarily as write cursor */
  c = 0ULL;
  while (c < nc) { st->pc_cnt0[c] = st->sos_off[c]; c = c + 1ULL; }
  j = 0ULL;
  while (j < p) {
    u32 cid = st->sos_comp_id[j];
    u32 pos = st->pc_cnt0[cid];
    st->sos_cols[pos] = (u32)j;
    st->pc_cnt0[cid] = pos + 1u;
    j = j + 1ULL;
  }
  /* Sort members within each multi-member cluster by descending |xty[j]| / ||X_j|| */
  c = 0ULL;
  while (c < nc) {
    u64 lo = (u64)st->sos_off[c];
    u64 hi = (u64)st->sos_off[c + 1ULL];
    if (hi > lo + 1ULL) {
      u64 len = hi - lo;
      u64 gap = len >> 1ULL;
      while (gap > 0ULL) {
        u64 i = gap;
        while (i < len) {
          u32 cj = st->sos_cols[lo + i];
          f64 nj = c0_f64_sqrt(st->col_norm2[cj] + 1e-18);
          f64 sc = iv_abs(st->xty[cj]) / nj;
          u64 k = i;
          while (k >= gap) {
            u32 prev = st->sos_cols[lo + k - gap];
            f64 psc = iv_abs(st->xty[prev]) / c0_f64_sqrt(st->col_norm2[prev] + 1e-18);
            if (psc >= sc) { break; }
            st->sos_cols[lo + k] = prev;
            k = k - gap;
          }
          st->sos_cols[lo + k] = cj;
          i = i + 1ULL;
        }
        gap = gap >> 1ULL;
      }
    }
    c = c + 1ULL;
  }
  /* Zero pseudocost counters */
  j = 0ULL;
  while (j < p) {
    st->pc_sum0[j] = 0.0; st->pc_sum1[j] = 0.0;
    st->pc_cnt0[j] = 0u;  st->pc_cnt1[j] = 0u;
    j = j + 1ULL;
  }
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
  st->dot_cache_valid = 0ULL;
  st->r_prev_valid = 0ULL;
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
    st->dot_lo[j] = iv_qnan();
    st->dot_hi[j] = iv_qnan();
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
  } else if (st->res_mode == 0ULL) {
    j = 0ULL;
    while (j < p) { st->col_to_slot[j] = -1; j = j + 1ULL; }
    j = 0ULL;
    while (j < st->cache_cap) {
      st->slot_col[j] = 0xFFFFFFFFu;
      st->slot_stamp[j] = 0ULL;
      j = j + 1ULL;
    }
  }
  l0c_build_sos1_clusters(st);
  return true;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_FAST_ACCEL_H */
