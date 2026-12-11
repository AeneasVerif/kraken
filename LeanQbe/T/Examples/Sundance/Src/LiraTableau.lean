/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Std.Alloc.Src.Header
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.LiraTableau`: Sparse Dynamic LIRA Tableau & Equality Elimination (`P1-5`)

Data-pure, acyclic `C0++` sparse CSR/row-column Simplex tableau, slack-form cache, bound-provenance
registry, and Gaussian equality eliminator built strictly over:
- Merged `Std.BigNum` (`BiPool`, `BigRat`, `QDelta`, 63-bit inline fast path, `bi_*`/`br_*`/`qd_*`
  — **zero** duplicated `BigInt`/`BigRat`/`QDelta` arithmetic!).
- Merged `Std.Alloc` (`C0Heap`, `c0_heap_init`, `c0_malloc`, `c0_calloc`, `c0_realloc`, `c0_free`,
  `c0_zero_words`, `c0_copy_bytes` — dynamic sparse rows and column watch lists).

Maintains sorted ascending `col_var` rows for $O(\text{nnz})$ 2-pointer row merges and Bland's
minimum-index pivoting, substitutes currently-basic variables during incremental slack creation,
and tracks exact rational provenance multipliers across equality elimination so Farkas witnesses
always verify against the original un-eliminated hypotheses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.LiraTableau

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_5_tableau.hpp" "
#ifndef SUNDANCE_P1_5_TABLEAU_HPP
#define SUNDANCE_P1_5_TABLEAU_HPP

#include \"c0_alloc_internal.h\"
#include \"c0_std_bignum.h\"

extern \"C\" {
u64 c0_heap_init(u64 pool_base, u64 pool_cap);
u64 c0_malloc(C0Heap *h, u64 sz);
void c0_free(C0Heap *h, u64 p);
u64 c0_calloc(C0Heap *h, u64 nmemb, u64 esz);
u64 c0_realloc(C0Heap *h, u64 p, u64 new_sz);
void c0_zero_words(u64 dst, u64 nbytes);
void c0_copy_bytes(u64 dst, u64 src, u64 nbytes);

u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
u64 bi_is_neg(BiPool *pool, u64 a);
u64 bi_limb_len(BiPool *pool, u64 a);
u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
u64 bi_from_i64(BiPool *pool, i64 x);
i64 bi_cmp(BiPool *pool, u64 a, u64 b);
u64 bi_neg(BiPool *pool, u64 a);
u64 bi_add(BiPool *pool, u64 a, u64 b);
u64 bi_sub(BiPool *pool, u64 a, u64 b);
u64 bi_mul(BiPool *pool, u64 a, u64 b);
u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
u64 bi_gcd(BiPool *pool, u64 a, u64 b);

u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
u64 br_from_i64(BiPool *pool, BigRat *out, i64 x);
u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);
u64 br_floor(BiPool *pool, BigRat *a);

u64 qd_add(BiPool *pool, QDelta *out, QDelta *a, QDelta *b);
u64 qd_sub(BiPool *pool, QDelta *out, QDelta *a, QDelta *b);
i64 qd_cmp(BiPool *pool, QDelta *a, QDelta *b);
u64 qd_mul_rat(BiPool *pool, QDelta *out, QDelta *a, BigRat *k);
u64 qd_floor(BiPool *pool, QDelta *a);
}

namespace sundance::lira {

static constexpr u32 LIRA_NONE      = 0xFFFFFFFFu;
static constexpr u32 HYP_LE         = 0u;
static constexpr u32 HYP_LT         = 1u;
static constexpr u32 HYP_EQ         = 2u;
static constexpr u32 HYP_FLAG_ORIG  = 0u;
static constexpr u32 HYP_FLAG_BB_UB = 1u;
static constexpr u32 HYP_FLAG_BB_LB = 2u;

static constexpr u64 LIRA_UNKNOWN   = 0ULL;
static constexpr u64 LIRA_SAT       = 10ULL;
static constexpr u64 LIRA_UNSAT     = 20ULL;

static constexpr i64 IDL_COEFF_LIM  = 1000000000000000LL;
static constexpr i64 IDL_DIST_LIM   = 100000000000000000LL;
static constexpr i64 IDL_EPS_LIM    = 100000000LL;

struct IdlEdge {
  i64 weight;
  i32 strict_eps;
  i32 mult_sgn;
  u32 src;
  u32 dst;
  u32 hyp_id;
  u32 next_adj;
};

struct LiraHyp {
  u64 const_bi;
  u64 orig_const_bi;
  u32 kind;          u32 term_off;      u32 n_terms;
  u32 orig_term_off; u32 orig_n_terms;  i32 lit;
  u32 dag_tid;       u32 flags;
};

struct ProvEntry { BigRat mult; u32 orig_hyp; u32 pad; };

struct EqElimRule {
  BigRat const_rat;
  u32 elim_var; u32 hyp_id; u32 rhs_off; u32 rhs_len;
};

struct BoundUndo {
  QDelta old_bound;
  BigRat old_mult;
  u32 var_id; u32 side_and_has; u32 old_hyp; u32 pad;
};

_Static_assert(sizeof(LiraHyp) == 48, \"LiraHyp must be 48B\");
_Static_assert(sizeof(ProvEntry) == 24, \"ProvEntry must be 24B\");
_Static_assert(sizeof(EqElimRule) == 32, \"EqElimRule must be 32B\");
_Static_assert(sizeof(BoundUndo) == 64, \"BoundUndo must be 64B\");
_Static_assert(sizeof(IdlEdge) == 32, \"IdlEdge must be 32B\");

struct LiraTableau {
  C0Heap *heap;      BiPool *pool;
  u64 bi_buf_ptr;    u64 bi_total_words;
  u32 oom_flag;      u32 is_inexact;

  u32 n_orig_vars;   u32 n_vars;        u32 cap_vars;
  u8 *var_is_int;    u8 *var_is_basic;  u8 *var_is_elim;   u8 *var_is_shared;
  u8 *var_is_orig;
  u32 *var_dag_tid;  u32 *var_row;

  QDelta *val;       BigRat *model_val;
  u8 *has_lb;        u8 *has_ub;
  QDelta *lb;        QDelta *ub;
  u32 *lb_hyp;       u32 *ub_hyp;
  BigRat *lb_mult;   BigRat *ub_mult;

  u64 *col_rows;     u32 *col_len;      u32 *col_cap;

  u32 n_rows;        u32 cap_rows;
  u32 *row_basic;    u32 *row_len;      u32 *row_cap;
  u64 *row_cols;     u64 *row_coeffs;

  u32 n_slacks;      u32 cap_slacks;
  u32 *slack_var;    u32 *slack_def_off; u32 *slack_def_len;
  u32 n_slack_defs;  u32 cap_slack_defs;
  u32 *slack_def_vars; BigRat *slack_def_rats;
  u32 cap_slack_ht;  u32 *slack_ht_head; u32 *slack_ht_next;

  u32 n_hyps;        u32 cap_hyps;      LiraHyp *hyps;
  u32 n_hyp_terms;   u32 cap_hyp_terms; u32 *hyp_vars;     u64 *hyp_coeffs;

  u32 *prov_off;     u32 *prov_len;     u32 *hyp_assert_idx;
  u32 n_prov;        u32 cap_prov;      ProvEntry *prov_pool;

  u32 n_elim;        u32 cap_elim;      EqElimRule *elim_rules;
  u32 n_elim_terms;  u32 cap_elim_terms;
  u32 *elim_vars;    BigRat *elim_rats;

  u32 trail_len;     u32 cap_trail;     BoundUndo *bound_trail;
  u32 decision_level; u32 cap_levels;   u32 *level_lim;

  u32 has_conflict;  u32 conflict_basic_var;
  u32 n_conf;        u32 cap_conf;
  u32 *conf_hyps;    BigRat *conf_weights;
  u32 allow_cutsat;  u32 has_gcd_conflict;
  u64 gcd_div_bi;

  BigRat *rat_scr;   QDelta *qd_scr;    u64 *limb_scr;
  u32 cap_merge;     u32 *merge_cols;   BigRat *merge_rats;
  u32 *merge_cols2;  BigRat *merge_rats2;
  u32 cap_col_snap;  u32 *col_snap;

  u32 idl_mode;      u32 idl_has_strict;
  u32 idl_pot_dirty; u32 idl_stamp_gen;
  u32 idl_n_nodes;   u32 idl_cap_nodes;
  i64 *idl_d;        i64 *idl_eps;
  u32 *idl_adj_head; u32 *idl_pred_node;
  u32 *idl_pred_edge; u32 *idl_hop_len;
  u32 *idl_seen_stamp; u32 *idl_undo_nodes;
  i64 *idl_undo_d;   i64 *idl_undo_eps;
  u32 *idl_queue;    u8  *idl_in_q;

  u32 idl_trail_len; u32 idl_checked_len;
  u32 idl_cap_trail; u32 idl_cap_levels;
  u32 *idl_trail;    u32 *idl_trail_eoff;
  u8  *idl_trail_ecnt; u32 *idl_level_lim;

  u32 idl_n_edges;   u32 idl_cap_edges;
  IdlEdge *idl_edges;
  u32 idl_lfk_meta[4];

  u64 stat_pivots;   u64 stat_conflicts;
};

static inline void br_set_zero(BigRat *r) {
  r->num = BI_ZERO;
  r->den = BI_ONE;
}

static inline void br_set_one(BigRat *r) {
  r->num = BI_ONE;
  r->den = BI_ONE;
}

static inline void br_copy(BigRat *dst, const BigRat *src) {
  dst->num = src->num;
  dst->den = src->den;
}

static inline bool br_is_zero(const BigRat *r) {
  return r->num == BI_ZERO;
}

static inline bool br_is_neg(BiPool *pool, const BigRat *r) {
  return r->num != BI_ZERO && bi_is_neg(pool, r->num) != 0ULL;
}

static inline bool br_is_pos(BiPool *pool, const BigRat *r) {
  return r->num != BI_ZERO && bi_is_neg(pool, r->num) == 0ULL;
}

static inline bool br_neg(BiPool *pool, BigRat *out, const BigRat *a) {
  if (a->num == BI_ZERO) {
    out->num = BI_ZERO;
    out->den = BI_ONE;
    return true;
  }
  u64 nn = bi_neg(pool, a->num);
  if (nn == BI_OOM) { return false; }
  out->num = nn;
  out->den = a->den;
  return true;
}

static inline void qd_set_zero(QDelta *q) {
  br_set_zero(&q->rat);
  br_set_zero(&q->inf);
}

static inline void qd_copy(QDelta *dst, const QDelta *src) {
  br_copy(&dst->rat, &src->rat);
  br_copy(&dst->inf, &src->inf);
}

static inline bool qd_is_zero(const QDelta *q) {
  return q->rat.num == BI_ZERO && q->inf.num == BI_ZERO;
}

static inline bool qd_is_exact_int(const QDelta *q) {
  return q->rat.den == BI_ONE && q->inf.num == BI_ZERO;
}

static inline u64 grow_arr(C0Heap *h, u64 old_p, u32 old_cap, u32 new_cap, u64 esz) {
  u64 np = c0_calloc(h, static_cast<u64>(new_cap), esz);
  if (np == 0ULL) { return 0ULL; }
  if (old_p != 0ULL) {
    if (old_cap > 0u) { c0_copy_bytes(np, old_p, static_cast<u64>(old_cap) * esz); }
    c0_free(h, old_p);
  }
  return np;
}

static inline bool lira_ensure_bipool(LiraTableau *tab, u64 min_free) {
  BiPool *p = tab->pool;
  if (p->cap >= p->len && p->cap - p->len >= min_free) { return true; }
  u64 new_cap = (p->cap < 4096ULL) ? 4096ULL : (p->cap * 2ULL);
  while (new_cap - p->len < min_free) { new_cap = new_cap * 2ULL; }
  u64 np = c0_malloc(tab->heap, new_cap * 8ULL);
  if (np == 0ULL) { return false; }
  if (p->len > 0ULL) { c0_copy_bytes(np, p->limbs, p->len * 8ULL); }
  if (tab->bi_buf_ptr == 0ULL) { c0_free(tab->heap, p->limbs); }
  tab->bi_buf_ptr = 0ULL;
  p->limbs = np;
  p->cap = new_cap;
  return true;
}

LiraTableau *lira_tab_init(u8 *pool_buf, u64 pool_cap, u32 init_vars, u32 init_rows);
bool lira_tab_ensure_vars(LiraTableau *tab, u32 need_vars);
bool lira_tab_ensure_rows(LiraTableau *tab, u32 need_rows);
bool lira_tab_ensure_merge(LiraTableau *tab, u32 need_len);
bool lira_idl_ensure_nodes(LiraTableau *tab, u32 need_nodes);
bool lira_idl_ensure_trail(LiraTableau *tab, u32 need_trail);
bool lira_idl_ensure_levels(LiraTableau *tab, u32 need_lvls);
bool lira_idl_ensure_edges(LiraTableau *tab, u32 need_edges);
u32 lira_tab_add_var_full(LiraTableau *tab, u8 is_int, u32 dag_tid, u8 is_shared, u8 is_orig);
u32 lira_tab_add_var(LiraTableau *tab, u8 is_int, u32 dag_tid, u8 is_shared);

bool lira_col_add_row(LiraTableau *tab, u32 col_var, u32 row_idx);
void lira_col_rem_row(LiraTableau *tab, u32 col_var, u32 row_idx);
bool lira_row_find_coeff(const LiraTableau *tab, u32 row_idx, u32 col_var, BigRat *out);
bool lira_row_set_sorted(LiraTableau *tab, u32 row_idx,
                         const u32 *cols, BigRat *coeffs, u32 len);
u32 lira_merge_scaled_rows(LiraTableau *tab,
                           const u32 *c1, BigRat *r1, u32 n1, u32 skip_col1,
                           const u32 *c2, BigRat *r2, u32 n2, BigRat *scale2,
                           u32 *out_cols, BigRat *out_rats);
bool lira_pivot_row_algebra(LiraTableau *tab, u32 row_r, u32 entering_nb);
u32 lira_intern_slack(LiraTableau *tab, const u32 *vars, BigRat *rats, u32 n_terms);

u32 lira_register_hyp(LiraTableau *tab, u32 kind, u64 const_bi,
                      const u32 *vars, const u64 *coeffs_bi, u32 n_terms,
                      i32 lit, u32 dag_tid, u32 flags);
bool lira_eq_elim_step(LiraTableau *tab, u32 eq_hyp_id);
bool lira_eq_elim_subst_hyp(LiraTableau *tab, u32 rule_idx, u32 target_hyp_id);
bool lira_apply_active_eq_elims(LiraTableau *tab, u32 hyp_id);
bool lira_eq_elim_reconstruct_model(LiraTableau *tab);
bool lira_accum_orig_provenance(LiraTableau *tab, u32 hyp_id, BigRat *weight);

} // namespace sundance::lira

#endif
"

cpp0_decl! (wf := true, prune_inline := true) lira_tab_mem "
#include \"sundance_p1_5_tableau.hpp\"

namespace sundance::lira {

bool lira_tab_ensure_merge(LiraTableau *tab, u32 need_len) {
  if (need_len <= tab->cap_merge) { return true; }
  u32 oc = tab->cap_merge;
  u32 nc = (oc < 32u) ? 32u : oc;
  while (nc < need_len) { nc = nc * 2u; }
  C0Heap *h = tab->heap;
  u64 mc1 = grow_arr(h, reinterpret_cast<u64>(tab->merge_cols), oc, nc, 4ULL);
  if (mc1 == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->merge_cols = reinterpret_cast<u32 *>(mc1);
  u64 mr1 = grow_arr(h, reinterpret_cast<u64>(tab->merge_rats), oc, nc, sizeof(BigRat));
  if (mr1 == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->merge_rats = reinterpret_cast<BigRat *>(mr1);
  u64 mc2 = grow_arr(h, reinterpret_cast<u64>(tab->merge_cols2), oc, nc, 4ULL);
  if (mc2 == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->merge_cols2 = reinterpret_cast<u32 *>(mc2);
  u64 mr2 = grow_arr(h, reinterpret_cast<u64>(tab->merge_rats2), oc, nc, sizeof(BigRat));
  if (mr2 == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->merge_rats2 = reinterpret_cast<BigRat *>(mr2);
  tab->cap_merge = nc;
  return true;
}

bool lira_tab_ensure_vars(LiraTableau *tab, u32 need_vars) {
  if (need_vars <= tab->cap_vars) { return true; }
  u32 oc = tab->cap_vars;
  u32 nc = (oc < 32u) ? 32u : oc;
  while (nc < need_vars) { nc = nc * 2u; }
  C0Heap *h = tab->heap;

  u64 p_int = grow_arr(h, reinterpret_cast<u64>(tab->var_is_int), oc, nc, 1ULL);
  if (p_int == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_is_int = reinterpret_cast<u8 *>(p_int);
  u64 p_bas = grow_arr(h, reinterpret_cast<u64>(tab->var_is_basic), oc, nc, 1ULL);
  if (p_bas == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_is_basic = reinterpret_cast<u8 *>(p_bas);
  u64 p_elm = grow_arr(h, reinterpret_cast<u64>(tab->var_is_elim), oc, nc, 1ULL);
  if (p_elm == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_is_elim = reinterpret_cast<u8 *>(p_elm);
  u64 p_shr = grow_arr(h, reinterpret_cast<u64>(tab->var_is_shared), oc, nc, 1ULL);
  if (p_shr == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_is_shared = reinterpret_cast<u8 *>(p_shr);
  u64 p_org = grow_arr(h, reinterpret_cast<u64>(tab->var_is_orig), oc, nc, 1ULL);
  if (p_org == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_is_orig = reinterpret_cast<u8 *>(p_org);
  u64 p_tid = grow_arr(h, reinterpret_cast<u64>(tab->var_dag_tid), oc, nc, 4ULL);
  if (p_tid == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_dag_tid = reinterpret_cast<u32 *>(p_tid);
  u64 p_row = grow_arr(h, reinterpret_cast<u64>(tab->var_row), oc, nc, 4ULL);
  if (p_row == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->var_row = reinterpret_cast<u32 *>(p_row);
  u64 p_val = grow_arr(h, reinterpret_cast<u64>(tab->val), oc, nc, sizeof(QDelta));
  if (p_val == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->val = reinterpret_cast<QDelta *>(p_val);
  u64 p_mod = grow_arr(h, reinterpret_cast<u64>(tab->model_val), oc, nc, sizeof(BigRat));
  if (p_mod == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->model_val = reinterpret_cast<BigRat *>(p_mod);
  u64 p_hlb = grow_arr(h, reinterpret_cast<u64>(tab->has_lb), oc, nc, 1ULL);
  if (p_hlb == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->has_lb = reinterpret_cast<u8 *>(p_hlb);
  u64 p_hub = grow_arr(h, reinterpret_cast<u64>(tab->has_ub), oc, nc, 1ULL);
  if (p_hub == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->has_ub = reinterpret_cast<u8 *>(p_hub);
  u64 p_lb  = grow_arr(h, reinterpret_cast<u64>(tab->lb), oc, nc, sizeof(QDelta));
  if (p_lb == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->lb = reinterpret_cast<QDelta *>(p_lb);
  u64 p_ub  = grow_arr(h, reinterpret_cast<u64>(tab->ub), oc, nc, sizeof(QDelta));
  if (p_ub == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->ub = reinterpret_cast<QDelta *>(p_ub);
  u64 p_lbh = grow_arr(h, reinterpret_cast<u64>(tab->lb_hyp), oc, nc, 4ULL);
  if (p_lbh == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->lb_hyp = reinterpret_cast<u32 *>(p_lbh);
  u64 p_ubh = grow_arr(h, reinterpret_cast<u64>(tab->ub_hyp), oc, nc, 4ULL);
  if (p_ubh == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->ub_hyp = reinterpret_cast<u32 *>(p_ubh);
  u64 p_lbm = grow_arr(h, reinterpret_cast<u64>(tab->lb_mult), oc, nc, sizeof(BigRat));
  if (p_lbm == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->lb_mult = reinterpret_cast<BigRat *>(p_lbm);
  u64 p_ubm = grow_arr(h, reinterpret_cast<u64>(tab->ub_mult), oc, nc, sizeof(BigRat));
  if (p_ubm == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->ub_mult = reinterpret_cast<BigRat *>(p_ubm);
  u64 p_cr  = grow_arr(h, reinterpret_cast<u64>(tab->col_rows), oc, nc, 8ULL);
  if (p_cr == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->col_rows = reinterpret_cast<u64 *>(p_cr);
  u64 p_cl  = grow_arr(h, reinterpret_cast<u64>(tab->col_len), oc, nc, 4ULL);
  if (p_cl == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->col_len = reinterpret_cast<u32 *>(p_cl);
  u64 p_cc  = grow_arr(h, reinterpret_cast<u64>(tab->col_cap), oc, nc, 4ULL);
  if (p_cc == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->col_cap = reinterpret_cast<u32 *>(p_cc);
  tab->cap_vars = nc;
  return lira_tab_ensure_merge(tab, nc + 8u);
}

bool lira_tab_ensure_rows(LiraTableau *tab, u32 need_rows) {
  if (need_rows <= tab->cap_rows) { return true; }
  u32 oc = tab->cap_rows;
  u32 nc = (oc < 32u) ? 32u : oc;
  while (nc < need_rows) { nc = nc * 2u; }
  C0Heap *h = tab->heap;

  u64 p_rb = grow_arr(h, reinterpret_cast<u64>(tab->row_basic), oc, nc, 4ULL);
  if (p_rb == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->row_basic = reinterpret_cast<u32 *>(p_rb);
  u64 p_rl = grow_arr(h, reinterpret_cast<u64>(tab->row_len), oc, nc, 4ULL);
  if (p_rl == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->row_len = reinterpret_cast<u32 *>(p_rl);
  u64 p_rc = grow_arr(h, reinterpret_cast<u64>(tab->row_cap), oc, nc, 4ULL);
  if (p_rc == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->row_cap = reinterpret_cast<u32 *>(p_rc);
  u64 p_cl = grow_arr(h, reinterpret_cast<u64>(tab->row_cols), oc, nc, 8ULL);
  if (p_cl == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->row_cols = reinterpret_cast<u64 *>(p_cl);
  u64 p_cf = grow_arr(h, reinterpret_cast<u64>(tab->row_coeffs), oc, nc, 8ULL);
  if (p_cf == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->row_coeffs = reinterpret_cast<u64 *>(p_cf);
  if (nc + 8u > tab->cap_col_snap) {
    u64 p_sn = grow_arr(h, reinterpret_cast<u64>(tab->col_snap),
                        tab->cap_col_snap, nc + 8u, 4ULL);
    if (p_sn == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->col_snap = reinterpret_cast<u32 *>(p_sn);
    tab->cap_col_snap = nc + 8u;
  }
  tab->cap_rows = nc;
  return true;
}

bool lira_idl_ensure_nodes(LiraTableau *tab, u32 need_nodes) {
  if (need_nodes < tab->idl_cap_nodes) { return true; }
  u32 oc = tab->idl_cap_nodes;
  u32 nc = (oc < 32u) ? 32u : oc;
  while (nc <= need_nodes) { nc = nc * 2u; }
  C0Heap *h = tab->heap;
  u64 pd = grow_arr(h, reinterpret_cast<u64>(tab->idl_d), oc, nc, 8ULL);
  if (pd == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_d = reinterpret_cast<i64 *>(pd);
  u64 pe = grow_arr(h, reinterpret_cast<u64>(tab->idl_eps), oc, nc, 8ULL);
  if (pe == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_eps = reinterpret_cast<i64 *>(pe);
  u64 pa = grow_arr(h, reinterpret_cast<u64>(tab->idl_adj_head), oc, nc, 4ULL);
  if (pa == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_adj_head = reinterpret_cast<u32 *>(pa);
  u64 pn = grow_arr(h, reinterpret_cast<u64>(tab->idl_pred_node), oc, nc, 4ULL);
  if (pn == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_pred_node = reinterpret_cast<u32 *>(pn);
  u64 pg = grow_arr(h, reinterpret_cast<u64>(tab->idl_pred_edge), oc, nc, 4ULL);
  if (pg == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_pred_edge = reinterpret_cast<u32 *>(pg);
  u64 ph = grow_arr(h, reinterpret_cast<u64>(tab->idl_hop_len), oc, nc, 4ULL);
  if (ph == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_hop_len = reinterpret_cast<u32 *>(ph);
  u64 ps = grow_arr(h, reinterpret_cast<u64>(tab->idl_seen_stamp), oc, nc, 4ULL);
  if (ps == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_seen_stamp = reinterpret_cast<u32 *>(ps);
  u64 pun = grow_arr(h, reinterpret_cast<u64>(tab->idl_undo_nodes), oc, nc, 4ULL);
  if (pun == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_undo_nodes = reinterpret_cast<u32 *>(pun);
  u64 pud = grow_arr(h, reinterpret_cast<u64>(tab->idl_undo_d), oc, nc, 8ULL);
  if (pud == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_undo_d = reinterpret_cast<i64 *>(pud);
  u64 pue = grow_arr(h, reinterpret_cast<u64>(tab->idl_undo_eps), oc, nc, 8ULL);
  if (pue == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_undo_eps = reinterpret_cast<i64 *>(pue);
  u64 pq = grow_arr(h, reinterpret_cast<u64>(tab->idl_queue), oc, nc, 4ULL);
  if (pq == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_queue = reinterpret_cast<u32 *>(pq);
  u64 piq = grow_arr(h, reinterpret_cast<u64>(tab->idl_in_q), oc, nc, 1ULL);
  if (piq == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_in_q = reinterpret_cast<u8 *>(piq);
  for (u32 i = oc; i < nc; i = i + 1u) {
    tab->idl_adj_head[i] = LIRA_NONE;
    tab->idl_pred_edge[i] = LIRA_NONE;
  }
  tab->idl_cap_nodes = nc;
  return true;
}

bool lira_idl_ensure_trail(LiraTableau *tab, u32 need_trail) {
  if (need_trail <= tab->idl_cap_trail) { return true; }
  u32 oc = tab->idl_cap_trail;
  u32 nc = (oc < 64u) ? 64u : oc;
  while (nc < need_trail) { nc = nc * 2u; }
  C0Heap *h = tab->heap;
  u64 pt = grow_arr(h, reinterpret_cast<u64>(tab->idl_trail), oc, nc, 4ULL);
  if (pt == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_trail = reinterpret_cast<u32 *>(pt);
  u64 po = grow_arr(h, reinterpret_cast<u64>(tab->idl_trail_eoff), oc, nc, 4ULL);
  if (po == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_trail_eoff = reinterpret_cast<u32 *>(po);
  u64 pc = grow_arr(h, reinterpret_cast<u64>(tab->idl_trail_ecnt), oc, nc, 1ULL);
  if (pc == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_trail_ecnt = reinterpret_cast<u8 *>(pc);
  tab->idl_cap_trail = nc;
  return true;
}

bool lira_idl_ensure_levels(LiraTableau *tab, u32 need_lvls) {
  if (need_lvls <= tab->idl_cap_levels) { return true; }
  u32 oc = tab->idl_cap_levels;
  u32 nc = (oc < 64u) ? 64u : oc;
  while (nc < need_lvls) { nc = nc * 2u; }
  u64 pl = grow_arr(tab->heap, reinterpret_cast<u64>(tab->idl_level_lim), oc, nc, 4ULL);
  if (pl == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_level_lim = reinterpret_cast<u32 *>(pl);
  tab->idl_cap_levels = nc;
  return true;
}

bool lira_idl_ensure_edges(LiraTableau *tab, u32 need_edges) {
  if (need_edges <= tab->idl_cap_edges) { return true; }
  u32 oc = tab->idl_cap_edges;
  u32 nc = (oc < 64u) ? 64u : oc;
  while (nc < need_edges) { nc = nc * 2u; }
  u64 pe = grow_arr(tab->heap, reinterpret_cast<u64>(tab->idl_edges), oc, nc, sizeof(IdlEdge));
  if (pe == 0ULL) { tab->oom_flag = 1u; return false; }
  tab->idl_edges = reinterpret_cast<IdlEdge *>(pe);
  tab->idl_cap_edges = nc;
  return true;
}

LiraTableau *lira_tab_init(u8 *pool_buf, u64 pool_cap, u32 init_vars, u32 init_rows) {
  u64 h_addr = c0_heap_init(reinterpret_cast<u64>(pool_buf), pool_cap);
  if (h_addr == 0ULL) { return nullptr; }
  C0Heap *h = reinterpret_cast<C0Heap *>(h_addr);

  u64 tab_addr = c0_calloc(h, 1ULL, sizeof(LiraTableau));
  u64 bp_addr  = c0_calloc(h, 1ULL, sizeof(BiPool));
  if (tab_addr == 0ULL || bp_addr == 0ULL) { return nullptr; }

  LiraTableau *tab = reinterpret_cast<LiraTableau *>(tab_addr);
  tab->heap = h;
  tab->pool = reinterpret_cast<BiPool *>(bp_addr);

  u64 avail_bytes = h->data_end - h->data_base;
  u64 bi_bytes = avail_bytes >> 2;
  if (bi_bytes < 32768ULL) { bi_bytes = 32768ULL; }
  if (bi_bytes > (avail_bytes >> 1)) { bi_bytes = avail_bytes >> 1; }
  u64 bi_words = bi_bytes >> 3;
  u64 scr_words = bi_words >> 2;
  if (scr_words > 8192ULL) { scr_words = 8192ULL; }
  if (scr_words < 512ULL && bi_words >= 1024ULL) { scr_words = 512ULL; }

  u64 bi_buf = c0_malloc(h, bi_words * 8ULL);
  if (bi_buf == 0ULL) { return nullptr; }
  if (bi_pool_init(tab->pool, reinterpret_cast<u64 *>(bi_buf), bi_words, scr_words) == 0ULL) {
    return nullptr;
  }
  tab->bi_buf_ptr = bi_buf;
  tab->bi_total_words = bi_words;

  u64 r_scr = c0_calloc(h, 64ULL, sizeof(BigRat));
  u64 q_scr = c0_calloc(h, 32ULL, sizeof(QDelta));
  u64 l_scr = c0_calloc(h, 1056ULL, 8ULL);
  if (r_scr == 0ULL || q_scr == 0ULL || l_scr == 0ULL) { return nullptr; }
  tab->rat_scr = reinterpret_cast<BigRat *>(r_scr);
  tab->qd_scr = reinterpret_cast<QDelta *>(q_scr);
  tab->limb_scr = reinterpret_cast<u64 *>(l_scr);

  u32 iv = (init_vars < 32u) ? 32u : init_vars;
  u32 ir = (init_rows < 32u) ? 32u : init_rows;
  if (!lira_tab_ensure_vars(tab, iv)) { return nullptr; }
  if (!lira_tab_ensure_rows(tab, ir)) { return nullptr; }

  tab->cap_hyps = 64u;
  tab->cap_hyp_terms = 256u;
  tab->cap_prov = 128u;
  tab->cap_slacks = 32u;
  tab->cap_slack_defs = 128u;
  tab->cap_slack_ht = 128u;
  tab->cap_elim = 32u;
  tab->cap_elim_terms = 128u;
  tab->cap_trail = 128u;
  tab->cap_levels = 64u;
  tab->cap_conf = 64u;

  tab->hyps = reinterpret_cast<LiraHyp *>(c0_calloc(h, tab->cap_hyps, sizeof(LiraHyp)));
  tab->hyp_vars = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_hyp_terms, 4ULL));
  tab->hyp_coeffs = reinterpret_cast<u64 *>(c0_calloc(h, tab->cap_hyp_terms, 8ULL));
  tab->prov_off = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_hyps, 4ULL));
  tab->prov_len = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_hyps, 4ULL));
  tab->hyp_assert_idx = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_hyps, 4ULL));
  tab->prov_pool = reinterpret_cast<ProvEntry *>(c0_calloc(h, tab->cap_prov, sizeof(ProvEntry)));
  tab->slack_var = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_slacks, 4ULL));
  tab->slack_def_off = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_slacks, 4ULL));
  tab->slack_def_len = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_slacks, 4ULL));
  tab->slack_def_vars = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_slack_defs, 4ULL));
  tab->slack_def_rats = reinterpret_cast<BigRat *>(
      c0_calloc(h, tab->cap_slack_defs, sizeof(BigRat)));
  tab->slack_ht_head = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_slack_ht, 4ULL));
  tab->slack_ht_next = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_slacks, 4ULL));
  tab->elim_rules = reinterpret_cast<EqElimRule *>(
      c0_calloc(h, tab->cap_elim, sizeof(EqElimRule)));
  tab->elim_vars = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_elim_terms, 4ULL));
  tab->elim_rats = reinterpret_cast<BigRat *>(c0_calloc(h, tab->cap_elim_terms, sizeof(BigRat)));
  tab->bound_trail = reinterpret_cast<BoundUndo *>(c0_calloc(h, tab->cap_trail, sizeof(BoundUndo)));
  tab->level_lim = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_levels, 4ULL));
  tab->conf_hyps = reinterpret_cast<u32 *>(c0_calloc(h, tab->cap_conf, 4ULL));
  tab->conf_weights = reinterpret_cast<BigRat *>(c0_calloc(h, tab->cap_conf, sizeof(BigRat)));

  if (tab->hyps == nullptr || tab->hyp_vars == nullptr || tab->hyp_coeffs == nullptr ||
      tab->prov_off == nullptr || tab->prov_len == nullptr || tab->hyp_assert_idx == nullptr ||
      tab->prov_pool == nullptr || tab->slack_var == nullptr || tab->slack_def_off == nullptr ||
      tab->slack_def_len == nullptr || tab->slack_def_vars == nullptr ||
      tab->slack_def_rats == nullptr || tab->slack_ht_head == nullptr ||
      tab->slack_ht_next == nullptr || tab->elim_rules == nullptr ||
      tab->elim_vars == nullptr || tab->elim_rats == nullptr ||
      tab->bound_trail == nullptr || tab->level_lim == nullptr ||
      tab->conf_hyps == nullptr || tab->conf_weights == nullptr) {
    return nullptr;
  }
  for (u32 i = 0u; i < tab->cap_slack_ht; i = i + 1u) {
    tab->slack_ht_head[i] = LIRA_NONE;
  }
  tab->idl_mode = 1u;
  tab->idl_stamp_gen = 1u;
  return tab;
}

u32 lira_tab_add_var_full(LiraTableau *tab, u8 is_int, u32 dag_tid, u8 is_shared, u8 is_orig) {
  if (!lira_tab_ensure_vars(tab, tab->n_vars + 1u)) { return LIRA_NONE; }
  u32 v = tab->n_vars;
  tab->n_vars = v + 1u;
  if (is_orig != static_cast<u8>(0u)) {
    tab->n_orig_vars = tab->n_orig_vars + 1u;
  }
  tab->var_is_int[v] = is_int;
  tab->var_is_basic[v] = static_cast<u8>(0u);
  tab->var_is_elim[v] = static_cast<u8>(0u);
  tab->var_is_shared[v] = is_shared;
  tab->var_is_orig[v] = is_orig;
  tab->var_dag_tid[v] = dag_tid;
  tab->var_row[v] = LIRA_NONE;
  qd_set_zero(&tab->val[v]);
  br_set_zero(&tab->model_val[v]);
  tab->has_lb[v] = static_cast<u8>(0u);
  tab->has_ub[v] = static_cast<u8>(0u);
  qd_set_zero(&tab->lb[v]);
  qd_set_zero(&tab->ub[v]);
  tab->lb_hyp[v] = LIRA_NONE;
  tab->ub_hyp[v] = LIRA_NONE;
  br_set_zero(&tab->lb_mult[v]);
  br_set_zero(&tab->ub_mult[v]);
  tab->col_rows[v] = 0ULL;
  tab->col_len[v] = 0u;
  tab->col_cap[v] = 0u;
  return v;
}

u32 lira_tab_add_var(LiraTableau *tab, u8 is_int, u32 dag_tid, u8 is_shared) {
  return lira_tab_add_var_full(tab, is_int, dag_tid, is_shared, static_cast<u8>(1u));
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_tab_core "
#include \"sundance_p1_5_tableau.hpp\"

namespace sundance::lira {

bool lira_col_add_row(LiraTableau *tab, u32 col_var, u32 row_idx) {
  u32 len = tab->col_len[col_var];
  u32 *arr = reinterpret_cast<u32 *>(tab->col_rows[col_var]);
  if (len >= tab->col_cap[col_var]) {
    u32 nc = (tab->col_cap[col_var] == 0u) ? 8u : (tab->col_cap[col_var] * 2u);
    u64 np = c0_realloc(tab->heap, tab->col_rows[col_var], static_cast<u64>(nc) * 4ULL);
    if (np == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->col_rows[col_var] = np;
    tab->col_cap[col_var] = nc;
    arr = reinterpret_cast<u32 *>(np);
  }
  arr[len] = row_idx;
  tab->col_len[col_var] = len + 1u;
  return true;
}

void lira_col_rem_row(LiraTableau *tab, u32 col_var, u32 row_idx) {
  u32 len = tab->col_len[col_var];
  u32 *arr = reinterpret_cast<u32 *>(tab->col_rows[col_var]);
  for (u32 i = 0u; i < len; i = i + 1u) {
    if (arr[i] == row_idx) {
      arr[i] = arr[len - 1u];
      tab->col_len[col_var] = len - 1u;
      return;
    }
  }
}

bool lira_row_find_coeff(const LiraTableau *tab, u32 row_idx, u32 col_var, BigRat *out) {
  u32 len = tab->row_len[row_idx];
  const u32 *cols = reinterpret_cast<const u32 *>(tab->row_cols[row_idx]);
  const BigRat *rats = reinterpret_cast<const BigRat *>(tab->row_coeffs[row_idx]);
  u32 lo = 0u;
  u32 hi = len;
  while (lo < hi) {
    u32 mid = lo + ((hi - lo) >> 1u);
    u32 mv = cols[mid];
    if (mv == col_var) {
      br_copy(out, &rats[mid]);
      return true;
    }
    if (mv < col_var) {
      lo = mid + 1u;
    } else {
      hi = mid;
    }
  }
  br_set_zero(out);
  return false;
}

bool lira_row_set_sorted(LiraTableau *tab, u32 row_idx,
                         const u32 *cols, BigRat *coeffs, u32 len) {
  u32 old_len = tab->row_len[row_idx];
  if (len > tab->row_cap[row_idx]) {
    u32 nc = (tab->row_cap[row_idx] < 8u) ? 8u : tab->row_cap[row_idx];
    while (nc < len) { nc = nc * 2u; }
    u64 nc_p = c0_realloc(tab->heap, tab->row_cols[row_idx], static_cast<u64>(nc) * 4ULL);
    if (nc_p == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->row_cols[row_idx] = nc_p;
    u64 nr_p = c0_realloc(tab->heap, tab->row_coeffs[row_idx],
                          static_cast<u64>(nc) * sizeof(BigRat));
    if (nr_p == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->row_coeffs[row_idx] = nr_p;
    tab->row_cap[row_idx] = nc;
  }
  u32 *dst_c = reinterpret_cast<u32 *>(tab->row_cols[row_idx]);
  BigRat *dst_r = reinterpret_cast<BigRat *>(tab->row_coeffs[row_idx]);
  u32 oi = 0u;
  u32 ni = 0u;
  while (oi < old_len || ni < len) {
    if (oi < old_len && ni < len && dst_c[oi] == cols[ni]) {
      oi = oi + 1u;
      ni = ni + 1u;
    } else if (ni >= len || (oi < old_len && dst_c[oi] < cols[ni])) {
      lira_col_rem_row(tab, dst_c[oi], row_idx);
      oi = oi + 1u;
    } else {
      if (!lira_col_add_row(tab, cols[ni], row_idx)) { return false; }
      ni = ni + 1u;
    }
  }
  for (u32 i = 0u; i < len; i = i + 1u) {
    dst_c[i] = cols[i];
    br_copy(&dst_r[i], &coeffs[i]);
  }
  tab->row_len[row_idx] = len;
  return true;
}

u32 lira_merge_scaled_rows(LiraTableau *tab,
                           const u32 *c1, BigRat *r1, u32 n1, u32 skip_col1,
                           const u32 *c2, BigRat *r2, u32 n2, BigRat *scale2,
                           u32 *out_cols, BigRat *out_rats) {
  BiPool *pool = tab->pool;
  BigRat *tmp_prod = &tab->rat_scr[0];
  BigRat *tmp_sum  = &tab->rat_scr[1];
  u32 i = 0u;
  u32 j = 0u;
  u32 k = 0u;
  while (i < n1 || j < n2) {
    if (i < n1 && c1[i] == skip_col1) { i = i + 1u; continue; }
    if (j >= n2 || (i < n1 && c1[i] < c2[j])) {
      if (!br_is_zero(&r1[i])) {
        out_cols[k] = c1[i];
        br_copy(&out_rats[k], &r1[i]);
        k = k + 1u;
      }
      i = i + 1u;
    } else if (i >= n1 || c2[j] < c1[i]) {
      if (br_mul(pool, tmp_prod, &r2[j], scale2) == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
      if (!br_is_zero(tmp_prod)) {
        out_cols[k] = c2[j];
        br_copy(&out_rats[k], tmp_prod);
        k = k + 1u;
      }
      j = j + 1u;
    } else {
      if (br_mul(pool, tmp_prod, &r2[j], scale2) == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
      if (br_add(pool, tmp_sum, &r1[i], tmp_prod) == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
      if (!br_is_zero(tmp_sum)) {
        out_cols[k] = c1[i];
        br_copy(&out_rats[k], tmp_sum);
        k = k + 1u;
      }
      i = i + 1u;
      j = j + 1u;
    }
  }
  return k;
}

bool lira_pivot_row_algebra(LiraTableau *tab, u32 row_r, u32 entering_nb) {
  if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
  BiPool *pool = tab->pool;
  u32 leaving_b = tab->row_basic[row_r];
  BigRat *a_re     = &tab->rat_scr[2];
  BigRat *inv_a    = &tab->rat_scr[3];
  BigRat *neg_inva = &tab->rat_scr[4];
  BigRat *one_rat  = &tab->rat_scr[5];
  BigRat *row_fac  = &tab->rat_scr[6];

  if (!lira_row_find_coeff(tab, row_r, entering_nb, a_re) || br_is_zero(a_re)) { return false; }
  br_set_one(one_rat);
  if (br_div(pool, inv_a, one_rat, a_re) == 0ULL) { tab->oom_flag = 1u; return false; }
  if (!br_neg(pool, neg_inva, inv_a)) { tab->oom_flag = 1u; return false; }

  u32 r_len = tab->row_len[row_r];
  if (!lira_tab_ensure_merge(tab, r_len + 4u)) { return false; }
  const u32 *r_cols = reinterpret_cast<const u32 *>(tab->row_cols[row_r]);
  BigRat *r_rats = reinterpret_cast<BigRat *>(tab->row_coeffs[row_r]);

  u32 new_r_len = 0u;
  bool inserted_b = false;
  for (u32 i = 0u; i < r_len; i = i + 1u) {
    u32 c = r_cols[i];
    if (c == entering_nb) { continue; }
    if (!inserted_b && leaving_b < c) {
      tab->merge_cols[new_r_len] = leaving_b;
      br_copy(&tab->merge_rats[new_r_len], inv_a);
      new_r_len = new_r_len + 1u;
      inserted_b = true;
    }
    if (br_mul(pool, &tab->merge_rats[new_r_len], &r_rats[i], neg_inva) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
    tab->merge_cols[new_r_len] = c;
    new_r_len = new_r_len + 1u;
  }
  if (!inserted_b) {
    tab->merge_cols[new_r_len] = leaving_b;
    br_copy(&tab->merge_rats[new_r_len], inv_a);
    new_r_len = new_r_len + 1u;
  }

  u32 snap_n = tab->col_len[entering_nb];
  if (snap_n > tab->cap_col_snap) {
    u32 nsc = (tab->cap_col_snap < 32u) ? 32u : tab->cap_col_snap;
    while (nsc < snap_n) { nsc = nsc * 2u; }
    u64 p_sn = grow_arr(tab->heap, reinterpret_cast<u64>(tab->col_snap),
                        tab->cap_col_snap, nsc, 4ULL);
    if (p_sn == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->col_snap = reinterpret_cast<u32 *>(p_sn);
    tab->cap_col_snap = nsc;
  }
  const u32 *col_arr = reinterpret_cast<const u32 *>(tab->col_rows[entering_nb]);
  for (u32 s = 0u; s < snap_n; s = s + 1u) { tab->col_snap[s] = col_arr[s]; }
  tab->col_len[entering_nb] = 0u;

  if (!lira_row_set_sorted(tab, row_r, tab->merge_cols, tab->merge_rats, new_r_len)) {
    return false;
  }
  tab->row_basic[row_r] = entering_nb;
  tab->var_is_basic[leaving_b] = static_cast<u8>(0u);
  tab->var_row[leaving_b] = LIRA_NONE;
  tab->var_is_basic[entering_nb] = static_cast<u8>(1u);
  tab->var_row[entering_nb] = row_r;

  const u32 *piv_cols = reinterpret_cast<const u32 *>(tab->row_cols[row_r]);
  BigRat *piv_rats = reinterpret_cast<BigRat *>(tab->row_coeffs[row_r]);
  u32 piv_len = tab->row_len[row_r];

  for (u32 s = 0u; s < snap_n; s = s + 1u) {
    u32 ri = tab->col_snap[s];
    if (ri == row_r) { continue; }
    if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
    if (!lira_row_find_coeff(tab, ri, entering_nb, row_fac) || br_is_zero(row_fac)) { continue; }
    u32 i_len = tab->row_len[ri];
    if (!lira_tab_ensure_merge(tab, i_len + piv_len + 4u)) { return false; }
    const u32 *i_cols = reinterpret_cast<const u32 *>(tab->row_cols[ri]);
    BigRat *i_rats = reinterpret_cast<BigRat *>(tab->row_coeffs[ri]);
    u32 merged_n = lira_merge_scaled_rows(tab, i_cols, i_rats, i_len, entering_nb,
                                          piv_cols, piv_rats, piv_len, row_fac,
                                          tab->merge_cols, tab->merge_rats);
    if (merged_n == LIRA_NONE) { return false; }
    if (!lira_row_set_sorted(tab, ri, tab->merge_cols, tab->merge_rats, merged_n)) {
      return false;
    }
  }
  tab->stat_pivots = tab->stat_pivots + 1ULL;
  return true;
}

static inline u32 lira_slack_hash(const u32 *vars, u32 n_terms) {
  u32 h = n_terms * 2654435761u;
  for (u32 k = 0u; k < n_terms; k = k + 1u) {
    h = (h ^ (vars[k] + 0x9E3779B9u)) * 2654435761u;
  }
  return h ^ (h >> 16u);
}

u32 lira_intern_slack(LiraTableau *tab, const u32 *vars, BigRat *rats, u32 n_terms) {
  if (n_terms == 0u) { return LIRA_NONE; }
  if (!lira_ensure_bipool(tab, static_cast<u64>(n_terms) * 64ULL + 4096ULL)) {
    tab->oom_flag = 1u;
    return LIRA_NONE;
  }
  BiPool *pool = tab->pool;
  for (u32 k = 0u; k < n_terms; k = k + 1u) {
    if (vars[k] >= tab->n_vars) { return LIRA_NONE; }
  }
  u32 hval = lira_slack_hash(vars, n_terms);
  u32 ht_b = hval & (tab->cap_slack_ht - 1u);
  for (u32 s = tab->slack_ht_head[ht_b]; s != LIRA_NONE; s = tab->slack_ht_next[s]) {
    if (tab->slack_def_len[s] != n_terms) { continue; }
    u32 off = tab->slack_def_off[s];
    bool same = true;
    for (u32 k = 0u; k < n_terms; k = k + 1u) {
      if (tab->slack_def_vars[off + k] != vars[k]) { same = false; break; }
      const BigRat *sr = &tab->slack_def_rats[off + k];
      if (sr->num == rats[k].num && sr->den == rats[k].den) { continue; }
      i64 cmp = br_cmp(pool, &tab->slack_def_rats[off + k], &rats[k]);
      if (cmp == -2) { tab->oom_flag = 1u; return LIRA_NONE; }
      if (cmp != 0) { same = false; break; }
    }
    if (same) { return tab->slack_var[s]; }
  }

  if (tab->n_slacks >= tab->cap_slacks) {
    u32 oc = tab->cap_slacks;
    u32 nc = oc * 2u;
    u64 p_sv = grow_arr(tab->heap, reinterpret_cast<u64>(tab->slack_var), oc, nc, 4ULL);
    if (p_sv == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->slack_var = reinterpret_cast<u32 *>(p_sv);
    u64 p_so = grow_arr(tab->heap, reinterpret_cast<u64>(tab->slack_def_off), oc, nc, 4ULL);
    if (p_so == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->slack_def_off = reinterpret_cast<u32 *>(p_so);
    u64 p_sl = grow_arr(tab->heap, reinterpret_cast<u64>(tab->slack_def_len), oc, nc, 4ULL);
    if (p_sl == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->slack_def_len = reinterpret_cast<u32 *>(p_sl);
    u64 p_sn = grow_arr(tab->heap, reinterpret_cast<u64>(tab->slack_ht_next), oc, nc, 4ULL);
    if (p_sn == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->slack_ht_next = reinterpret_cast<u32 *>(p_sn);
    tab->cap_slacks = nc;
  }
  if ((tab->n_slacks + 1u) * 2u > tab->cap_slack_ht) {
    u32 nht = tab->cap_slack_ht * 2u;
    u64 p_ht = c0_malloc(tab->heap, static_cast<u64>(nht) * 4ULL);
    if (p_ht == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    u32 *nh = reinterpret_cast<u32 *>(p_ht);
    for (u32 b = 0u; b < nht; b = b + 1u) { nh[b] = LIRA_NONE; }
    u32 nmask = nht - 1u;
    for (u32 s = 0u; s < tab->n_slacks; s = s + 1u) {
      u32 hs = lira_slack_hash(&tab->slack_def_vars[tab->slack_def_off[s]],
                               tab->slack_def_len[s]);
      u32 b = hs & nmask;
      tab->slack_ht_next[s] = nh[b];
      nh[b] = s;
    }
    c0_free(tab->heap, reinterpret_cast<u64>(tab->slack_ht_head));
    tab->slack_ht_head = nh;
    tab->cap_slack_ht = nht;
  }
  if (tab->n_slack_defs + n_terms > tab->cap_slack_defs) {
    u32 oc = tab->cap_slack_defs;
    u32 nc = oc * 2u;
    while (nc < tab->n_slack_defs + n_terms) { nc = nc * 2u; }
    u64 p_dv = grow_arr(tab->heap, reinterpret_cast<u64>(tab->slack_def_vars), oc, nc, 4ULL);
    if (p_dv == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->slack_def_vars = reinterpret_cast<u32 *>(p_dv);
    u64 p_dr = grow_arr(tab->heap, reinterpret_cast<u64>(tab->slack_def_rats),
                        oc, nc, sizeof(BigRat));
    if (p_dr == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->slack_def_rats = reinterpret_cast<BigRat *>(p_dr);
    tab->cap_slack_defs = nc;
  }

  // Snapshot `vars`/`rats` BEFORE `lira_tab_add_var_full` (which may reallocate `merge_*2`).
  u32 s_idx = tab->n_slacks;
  u32 d_off = tab->n_slack_defs;
  for (u32 k = 0u; k < n_terms; k = k + 1u) {
    tab->slack_def_vars[d_off + k] = vars[k];
    br_copy(&tab->slack_def_rats[d_off + k], &rats[k]);
  }

  u32 sv = lira_tab_add_var_full(tab, static_cast<u8>(0u), LIRA_NONE,
                                 static_cast<u8>(0u), static_cast<u8>(0u));
  if (sv == LIRA_NONE || !lira_tab_ensure_rows(tab, tab->n_rows + 1u)) { return LIRA_NONE; }

  // Express sv strictly in terms of CURRENTLY non-basic variables!
  u32 cur_len = 0u;
  BigRat *one_scale = &tab->rat_scr[7];
  BigRat *c_scale   = &tab->rat_scr[8];
  br_set_one(one_scale);
  for (u32 k = 0u; k < n_terms; k = k + 1u) {
    if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return LIRA_NONE; }
    u32 vj = tab->slack_def_vars[d_off + k];
    br_copy(c_scale, &tab->slack_def_rats[d_off + k]);
    if (tab->var_is_basic[vj] == static_cast<u8>(0u)) {
      tab->col_snap[0u] = vj;
      if (!lira_tab_ensure_merge(tab, cur_len + 4u)) { return LIRA_NONE; }
      u32 next_len = lira_merge_scaled_rows(tab, tab->merge_cols, tab->merge_rats,
                                            cur_len, LIRA_NONE,
                                            tab->col_snap, c_scale, 1u, one_scale,
                                            tab->merge_cols2, tab->merge_rats2);
      if (next_len == LIRA_NONE) { return LIRA_NONE; }
      for (u32 m = 0u; m < next_len; m = m + 1u) {
        tab->merge_cols[m] = tab->merge_cols2[m];
        br_copy(&tab->merge_rats[m], &tab->merge_rats2[m]);
      }
      cur_len = next_len;
    } else {
      u32 rb = tab->var_row[vj];
      u32 b_len = tab->row_len[rb];
      if (!lira_tab_ensure_merge(tab, cur_len + b_len + 4u)) { return LIRA_NONE; }
      const u32 *b_cols = reinterpret_cast<const u32 *>(tab->row_cols[rb]);
      BigRat *b_rats = reinterpret_cast<BigRat *>(tab->row_coeffs[rb]);
      u32 next_len = lira_merge_scaled_rows(tab, tab->merge_cols, tab->merge_rats,
                                            cur_len, LIRA_NONE,
                                            b_cols, b_rats, b_len, c_scale,
                                            tab->merge_cols2, tab->merge_rats2);
      if (next_len == LIRA_NONE) { return LIRA_NONE; }
      for (u32 m = 0u; m < next_len; m = m + 1u) {
        tab->merge_cols[m] = tab->merge_cols2[m];
        br_copy(&tab->merge_rats[m], &tab->merge_rats2[m]);
      }
      cur_len = next_len;
    }
  }

  u32 r_idx = tab->n_rows;
  tab->n_rows = r_idx + 1u;
  tab->row_basic[r_idx] = sv;
  tab->row_len[r_idx] = 0u;
  tab->row_cap[r_idx] = 0u;
  tab->row_cols[r_idx] = 0ULL;
  tab->row_coeffs[r_idx] = 0ULL;
  tab->var_is_basic[sv] = static_cast<u8>(1u);
  tab->var_row[sv] = r_idx;
  if (!lira_row_set_sorted(tab, r_idx, tab->merge_cols, tab->merge_rats, cur_len)) {
    return LIRA_NONE;
  }

  if (!lira_ensure_bipool(tab, static_cast<u64>(cur_len) * 32ULL + 1024ULL)) {
    tab->oom_flag = 1u;
    return LIRA_NONE;
  }
  QDelta *acc = &tab->qd_scr[0];
  QDelta *term_qd = &tab->qd_scr[1];
  qd_set_zero(acc);
  const u32 *fc = reinterpret_cast<const u32 *>(tab->row_cols[r_idx]);
  BigRat *fr = reinterpret_cast<BigRat *>(tab->row_coeffs[r_idx]);
  for (u32 m = 0u; m < cur_len; m = m + 1u) {
    if (qd_mul_rat(pool, term_qd, &tab->val[fc[m]], &fr[m]) == 0ULL) {
      tab->oom_flag = 1u;
      return LIRA_NONE;
    }
    if (qd_add(pool, acc, acc, term_qd) == 0ULL) {
      tab->oom_flag = 1u;
      return LIRA_NONE;
    }
  }
  qd_copy(&tab->val[sv], acc);
  tab->slack_var[s_idx] = sv;
  tab->slack_def_off[s_idx] = d_off;
  tab->slack_def_len[s_idx] = n_terms;
  u32 ins_b = hval & (tab->cap_slack_ht - 1u);
  tab->slack_ht_next[s_idx] = tab->slack_ht_head[ins_b];
  tab->slack_ht_head[ins_b] = s_idx;
  tab->n_slacks = s_idx + 1u;
  tab->n_slack_defs = d_off + n_terms;
  return sv;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_tab_eqelim "
#include \"sundance_p1_5_tableau.hpp\"

namespace sundance::lira {

u32 lira_register_hyp(LiraTableau *tab, u32 kind, u64 const_bi,
                      const u32 *vars, const u64 *coeffs_bi, u32 n_terms,
                      i32 lit, u32 dag_tid, u32 flags) {
  if (!lira_ensure_bipool(tab, static_cast<u64>(n_terms) * 16ULL + 512ULL)) {
    tab->oom_flag = 1u;
    return LIRA_NONE;
  }
  BiPool *pool = tab->pool;
  if (tab->n_hyps >= tab->cap_hyps) {
    u32 oc = tab->cap_hyps;
    u32 nc = oc * 2u;
    C0Heap *h = tab->heap;
    u64 ph = grow_arr(h, reinterpret_cast<u64>(tab->hyps), oc, nc, sizeof(LiraHyp));
    if (ph == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->hyps = reinterpret_cast<LiraHyp *>(ph);
    u64 po = grow_arr(h, reinterpret_cast<u64>(tab->prov_off), oc, nc, 4ULL);
    if (po == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->prov_off = reinterpret_cast<u32 *>(po);
    u64 pl = grow_arr(h, reinterpret_cast<u64>(tab->prov_len), oc, nc, 4ULL);
    if (pl == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->prov_len = reinterpret_cast<u32 *>(pl);
    u64 pa = grow_arr(h, reinterpret_cast<u64>(tab->hyp_assert_idx), oc, nc, 4ULL);
    if (pa == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->hyp_assert_idx = reinterpret_cast<u32 *>(pa);
    tab->cap_hyps = nc;
  }
  if (!lira_tab_ensure_merge(tab, n_terms + 4u)) { return LIRA_NONE; }
  for (u32 i = 0u; i < n_terms; i = i + 1u) {
    tab->merge_cols[i] = vars[i];
    tab->merge_rats[i].num = coeffs_bi[i];
    tab->merge_rats[i].den = BI_ONE;
  }
  // Insertion-sort by ascending var_id and combine duplicates
  for (u32 i = 1u; i < n_terms; i = i + 1u) {
    u32 cv = tab->merge_cols[i];
    u64 cc = tab->merge_rats[i].num;
    u32 j = i;
    while (j > 0u && tab->merge_cols[j - 1u] > cv) {
      tab->merge_cols[j] = tab->merge_cols[j - 1u];
      tab->merge_rats[j].num = tab->merge_rats[j - 1u].num;
      j = j - 1u;
    }
    tab->merge_cols[j] = cv;
    tab->merge_rats[j].num = cc;
  }
  u32 clean_n = 0u;
  for (u32 i = 0u; i < n_terms; i = i + 1u) {
    u32 cv = tab->merge_cols[i];
    u64 cc = tab->merge_rats[i].num;
    if (cc == BI_ZERO) { continue; }
    if (clean_n > 0u && tab->merge_cols[clean_n - 1u] == cv) {
      u64 s = bi_add(pool, tab->merge_rats[clean_n - 1u].num, cc);
      if (s == BI_OOM) { tab->oom_flag = 1u; return LIRA_NONE; }
      if (s == BI_ZERO) {
        clean_n = clean_n - 1u;
      } else {
        tab->merge_rats[clean_n - 1u].num = s;
      }
    } else {
      tab->merge_cols[clean_n] = cv;
      tab->merge_rats[clean_n].num = cc;
      clean_n = clean_n + 1u;
    }
  }

  if (tab->n_hyp_terms + clean_n > tab->cap_hyp_terms) {
    u32 oc = tab->cap_hyp_terms;
    u32 nc = oc * 2u;
    while (nc < tab->n_hyp_terms + clean_n) { nc = nc * 2u; }
    C0Heap *h = tab->heap;
    u64 pv = grow_arr(h, reinterpret_cast<u64>(tab->hyp_vars), oc, nc, 4ULL);
    if (pv == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->hyp_vars = reinterpret_cast<u32 *>(pv);
    u64 pc = grow_arr(h, reinterpret_cast<u64>(tab->hyp_coeffs), oc, nc, 8ULL);
    if (pc == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->hyp_coeffs = reinterpret_cast<u64 *>(pc);
    tab->cap_hyp_terms = nc;
  }
  if (tab->n_prov + 1u > tab->cap_prov) {
    u32 oc = tab->cap_prov;
    u32 nc = oc * 2u;
    u64 pp = grow_arr(tab->heap, reinterpret_cast<u64>(tab->prov_pool),
                      oc, nc, sizeof(ProvEntry));
    if (pp == 0ULL) { tab->oom_flag = 1u; return LIRA_NONE; }
    tab->prov_pool = reinterpret_cast<ProvEntry *>(pp);
    tab->cap_prov = nc;
  }

  u32 hid = tab->n_hyps;
  u32 toff = tab->n_hyp_terms;
  for (u32 i = 0u; i < clean_n; i = i + 1u) {
    tab->hyp_vars[toff + i] = tab->merge_cols[i];
    tab->hyp_coeffs[toff + i] = tab->merge_rats[i].num;
  }
  tab->n_hyp_terms = toff + clean_n;

  tab->hyps[hid].const_bi = const_bi;
  tab->hyps[hid].orig_const_bi = const_bi;
  tab->hyps[hid].kind = kind;
  tab->hyps[hid].term_off = toff;
  tab->hyps[hid].n_terms = clean_n;
  tab->hyps[hid].orig_term_off = toff;
  tab->hyps[hid].orig_n_terms = clean_n;
  tab->hyps[hid].lit = lit;
  tab->hyps[hid].dag_tid = dag_tid;
  tab->hyps[hid].flags = flags;
  tab->hyp_assert_idx[hid] = LIRA_NONE;

  u32 poff = tab->n_prov;
  br_set_one(&tab->prov_pool[poff].mult);
  tab->prov_pool[poff].orig_hyp = hid;
  tab->prov_pool[poff].pad = 0u;
  tab->prov_off[hid] = poff;
  tab->prov_len[hid] = 1u;
  tab->n_prov = poff + 1u;
  tab->n_hyps = hid + 1u;
  return hid;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_tab_eq_ops "
#include \"sundance_p1_5_tableau.hpp\"

namespace sundance::lira {

bool lira_eq_elim_step(LiraTableau *tab, u32 eq_hyp_id) {
  if (eq_hyp_id >= tab->n_hyps) { return false; }
  LiraHyp *eh = &tab->hyps[eq_hyp_id];
  if (eh->kind != HYP_EQ || eh->n_terms == 0u) { return false; }
  if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
  BiPool *pool = tab->pool;

  bool all_int = true;
  for (u32 i = 0u; i < eh->n_terms; i = i + 1u) {
    u32 v = tab->hyp_vars[eh->term_off + i];
    if (tab->var_is_int[v] == static_cast<u8>(0u)) { all_int = false; }
  }

  u32 piv_pos = LIRA_NONE;
  for (u32 i = 0u; i < eh->n_terms; i = i + 1u) {
    u32 v = tab->hyp_vars[eh->term_off + i];
    u64 c = tab->hyp_coeffs[eh->term_off + i];
    if (tab->var_is_elim[v] != static_cast<u8>(0u)) { continue; }
    if (tab->var_is_int[v] == static_cast<u8>(0u)) {
      piv_pos = i;
      break;
    }
    if (all_int && (c == BI_ONE || c == BI_NEG_ONE)) {
      piv_pos = i;
      break;
    }
  }
  if (piv_pos == LIRA_NONE) { return false; }

  u32 pvar = tab->hyp_vars[eh->term_off + piv_pos];
  u64 pcoeff = tab->hyp_coeffs[eh->term_off + piv_pos];
  u32 rhs_n = eh->n_terms - 1u;

  if (tab->n_elim >= tab->cap_elim) {
    u32 oc = tab->cap_elim;
    u32 nc = oc * 2u;
    u64 pr = grow_arr(tab->heap, reinterpret_cast<u64>(tab->elim_rules),
                      oc, nc, sizeof(EqElimRule));
    if (pr == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->elim_rules = reinterpret_cast<EqElimRule *>(pr);
    tab->cap_elim = nc;
  }
  if (tab->n_elim_terms + rhs_n > tab->cap_elim_terms) {
    u32 oc = tab->cap_elim_terms;
    u32 nc = oc * 2u;
    while (nc < tab->n_elim_terms + rhs_n) { nc = nc * 2u; }
    C0Heap *h = tab->heap;
    u64 pv = grow_arr(h, reinterpret_cast<u64>(tab->elim_vars), oc, nc, 4ULL);
    if (pv == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->elim_vars = reinterpret_cast<u32 *>(pv);
    u64 pr = grow_arr(h, reinterpret_cast<u64>(tab->elim_rats), oc, nc, sizeof(BigRat));
    if (pr == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->elim_rats = reinterpret_cast<BigRat *>(pr);
    tab->cap_elim_terms = nc;
  }

  u64 neg_c0 = bi_neg(pool, eh->const_bi);
  if (neg_c0 == BI_OOM) { tab->oom_flag = 1u; return false; }
  u32 ridx = tab->n_elim;
  if (br_normalize(pool, &tab->elim_rules[ridx].const_rat, neg_c0, pcoeff) == 0ULL) {
    tab->oom_flag = 1u;
    return false;
  }
  u32 roff = tab->n_elim_terms;
  u32 k = 0u;
  for (u32 i = 0u; i < eh->n_terms; i = i + 1u) {
    if (i == piv_pos) { continue; }
    u64 neg_ci = bi_neg(pool, tab->hyp_coeffs[eh->term_off + i]);
    if (neg_ci == BI_OOM) { tab->oom_flag = 1u; return false; }
    tab->elim_vars[roff + k] = tab->hyp_vars[eh->term_off + i];
    if (br_normalize(pool, &tab->elim_rats[roff + k], neg_ci, pcoeff) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
    k = k + 1u;
  }
  tab->elim_rules[ridx].elim_var = pvar;
  tab->elim_rules[ridx].hyp_id = eq_hyp_id;
  tab->elim_rules[ridx].rhs_off = roff;
  tab->elim_rules[ridx].rhs_len = rhs_n;
  tab->n_elim = ridx + 1u;
  tab->n_elim_terms = roff + rhs_n;
  tab->var_is_elim[pvar] = static_cast<u8>(1u);
  return true;
}

bool lira_eq_elim_subst_hyp(LiraTableau *tab, u32 rule_idx, u32 target_hyp_id) {
  if (rule_idx >= tab->n_elim || target_hyp_id >= tab->n_hyps) { return false; }
  EqElimRule *er = &tab->elim_rules[rule_idx];
  u32 eq_hid = er->hyp_id;
  if (target_hyp_id == eq_hid) { return true; }
  LiraHyp *th = &tab->hyps[target_hyp_id];
  LiraHyp *eh = &tab->hyps[eq_hid];
  u32 pvar = er->elim_var;

  u64 beta = BI_ZERO;
  for (u32 i = 0u; i < th->n_terms; i = i + 1u) {
    if (tab->hyp_vars[th->term_off + i] == pvar) {
      beta = tab->hyp_coeffs[th->term_off + i];
      break;
    }
  }
  if (beta == BI_ZERO) { return true; }

  u64 cp = BI_ZERO;
  for (u32 i = 0u; i < eh->n_terms; i = i + 1u) {
    if (tab->hyp_vars[eh->term_off + i] == pvar) {
      cp = tab->hyp_coeffs[eh->term_off + i];
      break;
    }
  }
  if (cp == BI_ZERO) { return false; }
  if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
  BiPool *pool = tab->pool;
  bool cp_neg = bi_is_neg(pool, cp) != 0ULL;
  u64 m_pos = cp_neg ? bi_neg(pool, cp) : cp;
  u64 neg_s_beta = cp_neg ? beta : bi_neg(pool, beta);
  if (m_pos == BI_OOM || neg_s_beta == BI_OOM) { tab->oom_flag = 1u; return false; }

  u64 c0_a = bi_mul(pool, m_pos, th->const_bi);
  u64 c0_b = bi_mul(pool, neg_s_beta, eh->const_bi);
  if (c0_a == BI_OOM || c0_b == BI_OOM) { tab->oom_flag = 1u; return false; }
  u64 new_c0 = bi_add(pool, c0_a, c0_b);
  if (new_c0 == BI_OOM) { tab->oom_flag = 1u; return false; }

  u32 max_n = th->n_terms + eh->n_terms + 2u;
  if (!lira_tab_ensure_merge(tab, max_n)) { return false; }
  u32 ti = 0u;
  u32 ei = 0u;
  u32 out_k = 0u;
  while (ti < th->n_terms || ei < eh->n_terms) {
    u32 tv = (ti < th->n_terms) ? tab->hyp_vars[th->term_off + ti] : LIRA_NONE;
    u32 ev = (ei < eh->n_terms) ? tab->hyp_vars[eh->term_off + ei] : LIRA_NONE;
    if (tv == pvar) { ti = ti + 1u; continue; }
    if (ev == pvar) { ei = ei + 1u; continue; }
    if (tv < ev) {
      u64 pr = bi_mul(pool, m_pos, tab->hyp_coeffs[th->term_off + ti]);
      if (pr == BI_OOM) { tab->oom_flag = 1u; return false; }
      if (pr != BI_ZERO) {
        tab->merge_cols[out_k] = tv;
        tab->merge_rats[out_k].num = pr;
        out_k = out_k + 1u;
      }
      ti = ti + 1u;
    } else if (ev < tv) {
      u64 pr = bi_mul(pool, neg_s_beta, tab->hyp_coeffs[eh->term_off + ei]);
      if (pr == BI_OOM) { tab->oom_flag = 1u; return false; }
      if (pr != BI_ZERO) {
        tab->merge_cols[out_k] = ev;
        tab->merge_rats[out_k].num = pr;
        out_k = out_k + 1u;
      }
      ei = ei + 1u;
    } else {
      u64 p1 = bi_mul(pool, m_pos, tab->hyp_coeffs[th->term_off + ti]);
      u64 p2 = bi_mul(pool, neg_s_beta, tab->hyp_coeffs[eh->term_off + ei]);
      if (p1 == BI_OOM || p2 == BI_OOM) { tab->oom_flag = 1u; return false; }
      u64 sm = bi_add(pool, p1, p2);
      if (sm == BI_OOM) { tab->oom_flag = 1u; return false; }
      if (sm != BI_ZERO) {
        tab->merge_cols[out_k] = tv;
        tab->merge_rats[out_k].num = sm;
        out_k = out_k + 1u;
      }
      ti = ti + 1u;
      ei = ei + 1u;
    }
  }

  if (tab->n_hyp_terms + out_k > tab->cap_hyp_terms) {
    u32 oc = tab->cap_hyp_terms;
    u32 nc = oc * 2u;
    while (nc < tab->n_hyp_terms + out_k) { nc = nc * 2u; }
    C0Heap *h = tab->heap;
    u64 pv = grow_arr(h, reinterpret_cast<u64>(tab->hyp_vars), oc, nc, 4ULL);
    if (pv == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->hyp_vars = reinterpret_cast<u32 *>(pv);
    u64 pc = grow_arr(h, reinterpret_cast<u64>(tab->hyp_coeffs), oc, nc, 8ULL);
    if (pc == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->hyp_coeffs = reinterpret_cast<u64 *>(pc);
    tab->cap_hyp_terms = nc;
  }
  u32 new_toff = tab->n_hyp_terms;
  for (u32 k = 0u; k < out_k; k = k + 1u) {
    tab->hyp_vars[new_toff + k] = tab->merge_cols[k];
    tab->hyp_coeffs[new_toff + k] = tab->merge_rats[k].num;
  }
  tab->n_hyp_terms = new_toff + out_k;
  th->const_bi = new_c0;
  th->term_off = new_toff;
  th->n_terms = out_k;

  u32 tp_len = tab->prov_len[target_hyp_id];
  u32 ep_len = tab->prov_len[eq_hid];
  if (tab->n_prov + tp_len + ep_len > tab->cap_prov) {
    u32 oc = tab->cap_prov;
    u32 nc = oc * 2u;
    while (nc < tab->n_prov + tp_len + ep_len) { nc = nc * 2u; }
    u64 pp = grow_arr(tab->heap, reinterpret_cast<u64>(tab->prov_pool),
                      oc, nc, sizeof(ProvEntry));
    if (pp == 0ULL) { tab->oom_flag = 1u; return false; }
    tab->prov_pool = reinterpret_cast<ProvEntry *>(pp);
    tab->cap_prov = nc;
  }
  BigRat *m_rat = &tab->rat_scr[12];
  BigRat *e_rat = &tab->rat_scr[13];
  m_rat->num = m_pos;
  m_rat->den = BI_ONE;
  e_rat->num = neg_s_beta;
  e_rat->den = BI_ONE;

  u32 tp_off = tab->prov_off[target_hyp_id];
  u32 ep_off = tab->prov_off[eq_hid];
  u32 np_off = tab->n_prov;
  u32 np_len = 0u;
  for (u32 i = 0u; i < tp_len; i = i + 1u) {
    if (br_mul(pool, &tab->prov_pool[np_off + np_len].mult,
               &tab->prov_pool[tp_off + i].mult, m_rat) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
    tab->prov_pool[np_off + np_len].orig_hyp = tab->prov_pool[tp_off + i].orig_hyp;
    tab->prov_pool[np_off + np_len].pad = 0u;
    np_len = np_len + 1u;
  }
  for (u32 j = 0u; j < ep_len; j = j + 1u) {
    u32 oh = tab->prov_pool[ep_off + j].orig_hyp;
    BigRat *scaled_e = &tab->rat_scr[14];
    if (br_mul(pool, scaled_e, &tab->prov_pool[ep_off + j].mult, e_rat) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
    bool merged = false;
    for (u32 i = 0u; i < np_len; i = i + 1u) {
      if (tab->prov_pool[np_off + i].orig_hyp == oh) {
        if (br_add(pool, &tab->prov_pool[np_off + i].mult,
                   &tab->prov_pool[np_off + i].mult, scaled_e) == 0ULL) {
          tab->oom_flag = 1u;
          return false;
        }
        merged = true;
        break;
      }
    }
    if (!merged && !br_is_zero(scaled_e)) {
      br_copy(&tab->prov_pool[np_off + np_len].mult, scaled_e);
      tab->prov_pool[np_off + np_len].orig_hyp = oh;
      tab->prov_pool[np_off + np_len].pad = 0u;
      np_len = np_len + 1u;
    }
  }
  tab->prov_off[target_hyp_id] = np_off;
  tab->prov_len[target_hyp_id] = np_len;
  tab->n_prov = np_off + np_len;
  return true;
}

bool lira_apply_active_eq_elims(LiraTableau *tab, u32 hyp_id) {
  for (u32 r = 0u; r < tab->n_elim; r = r + 1u) {
    if (!lira_eq_elim_subst_hyp(tab, r, hyp_id)) { return false; }
  }
  LiraHyp *h = &tab->hyps[hyp_id];
  for (u32 i = 0u; i < h->n_terms; i = i + 1u) {
    if (tab->var_is_elim[tab->hyp_vars[h->term_off + i]] != static_cast<u8>(0u)) {
      return false;
    }
  }
  return true;
}

bool lira_eq_elim_reconstruct_model(LiraTableau *tab) {
  if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
  BiPool *pool = tab->pool;
  BigRat *acc = &tab->rat_scr[9];
  BigRat *prd = &tab->rat_scr[10];
  u32 idx = tab->n_elim;
  while (idx > 0u) {
    idx = idx - 1u;
    EqElimRule *er = &tab->elim_rules[idx];
    br_copy(acc, &er->const_rat);
    for (u32 j = 0u; j < er->rhs_len; j = j + 1u) {
      u32 rv = tab->elim_vars[er->rhs_off + j];
      if (br_mul(pool, prd, &tab->elim_rats[er->rhs_off + j], &tab->model_val[rv]) == 0ULL) {
        tab->oom_flag = 1u;
        return false;
      }
      if (br_add(pool, acc, acc, prd) == 0ULL) { tab->oom_flag = 1u; return false; }
    }
    br_copy(&tab->model_val[er->elim_var], acc);
  }
  return true;
}

bool lira_accum_orig_provenance(LiraTableau *tab, u32 hyp_id, BigRat *weight) {
  if (hyp_id >= tab->n_hyps || br_is_zero(weight)) { return true; }
  if (!lira_ensure_bipool(tab, 4096ULL)) { tab->oom_flag = 1u; return false; }
  BiPool *pool = tab->pool;
  BigRat *scaled = &tab->rat_scr[11];
  u32 poff = tab->prov_off[hyp_id];
  u32 plen = tab->prov_len[hyp_id];
  for (u32 p = 0u; p < plen; p = p + 1u) {
    u32 oh = tab->prov_pool[poff + p].orig_hyp;
    if (br_mul(pool, scaled, weight, &tab->prov_pool[poff + p].mult) == 0ULL) {
      tab->oom_flag = 1u;
      return false;
    }
    if (br_is_zero(scaled)) { continue; }
    bool found = false;
    for (u32 c = 0u; c < tab->n_conf; c = c + 1u) {
      if (tab->conf_hyps[c] == oh) {
        if (br_add(pool, &tab->conf_weights[c], &tab->conf_weights[c], scaled) == 0ULL) {
          tab->oom_flag = 1u;
          return false;
        }
        found = true;
        break;
      }
    }
    if (!found) {
      if (tab->n_conf >= tab->cap_conf) {
        u32 oc = tab->cap_conf;
        u32 nc = oc * 2u;
        C0Heap *h = tab->heap;
        u64 ph = grow_arr(h, reinterpret_cast<u64>(tab->conf_hyps), oc, nc, 4ULL);
        if (ph == 0ULL) { tab->oom_flag = 1u; return false; }
        tab->conf_hyps = reinterpret_cast<u32 *>(ph);
        u64 pw = grow_arr(h, reinterpret_cast<u64>(tab->conf_weights), oc, nc, sizeof(BigRat));
        if (pw == 0ULL) { tab->oom_flag = 1u; return false; }
        tab->conf_weights = reinterpret_cast<BigRat *>(pw);
        tab->cap_conf = nc;
      }
      u32 pos = tab->n_conf;
      tab->conf_hyps[pos] = oh;
      br_copy(&tab->conf_weights[pos], scaled);
      tab->n_conf = pos + 1u;
    }
  }
  return true;
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.LiraTableau`. -/
def liraTableauFns : List Fn :=
  lira_tab_mem_fns ++ lira_tab_core_fns ++ lira_tab_eqelim_fns ++ lira_tab_eq_ops_fns

theorem liraTableauFns_wf : ∀ f ∈ liraTableauFns, f.Wf := by
  intro f hf
  simp only [liraTableauFns, List.mem_append] at hf
  rcases hf with ((h | h) | h) | h
  · exact lira_tab_mem_fns_wf f h
  · exact lira_tab_core_fns_wf f h
  · exact lira_tab_eqelim_fns_wf f h
  · exact lira_tab_eq_ops_fns_wf f h

end

#guard liraTableauFns.length > 0
#guard (liraTableauFns.map Fn.name).eraseDups.length == liraTableauFns.length

end LeanQbe.T.Examples.Sundance.Src.LiraTableau
