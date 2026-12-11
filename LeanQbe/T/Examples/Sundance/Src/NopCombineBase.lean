/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Examples.Sundance.Src.Header
public import LeanQbe.T.Examples.Sundance.Src.Arena
public import LeanQbe.T.Examples.Sundance.Src.Parser
public import LeanQbe.T.Examples.Sundance.Src.LiraTableau
public import LeanQbe.T.Examples.Sundance.Src.LraSimplex
public import LeanQbe.T.Examples.Sundance.Src.LiraBb
public import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Std.Alloc.Src.Header
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Examples.Sundance.Src.Header
meta import LeanQbe.T.Examples.Sundance.Src.Arena
meta import LeanQbe.T.Examples.Sundance.Src.Parser
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.NopCombineBase`: Nelson-Oppen Workspace, Clauses & Translator (`NopCombine` Pt 1)

Shared `sundance_nop_combine.hpp` header, workspace memory/affine helpers (`nop_base`),
2WL SAT clause/CPCP core (`nop_clauses`), and DAG support/translation (`nop_trans_a`, `nop_trans_b`)
supporting `LIRA + ARRAY + UF + DT + QUANT`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.NopCombine

open LeanQbe.T LeanQbe.T.Frontend.C0.Cpp LeanQbe.T.Std.Alloc.Src LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src.Header LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit

@[expose] public section

cpp0_header! "sundance_nop_combine.hpp" "
#ifndef SUNDANCE_NOP_COMBINE_HPP
#define SUNDANCE_NOP_COMBINE_HPP
#include \"sundance_parser.hpp\"
#include \"c0_std_bignum.h\"
#if !defined(SUNDANCE_P1_5_FARKAS_HPP) && !defined(SUNDANCE_LIRA_SMT2_WS_HPP)
namespace sundance::lira {
struct LiraStepEmitReq { const u64 *prob_lits; const u32 *var_tid_map;
  u32 aux_base_off, allow_ord1, arith_sort, n_prob_lits; };
struct LiraCpcpCloseReq { const u32 *var_to_tid, *cl_off, *cl_len; const i32 *cl_lits;
  const u32 *step_words; const u8 *pre_aux;
  u32 false_tid, n_vars, n_clauses, n_steps, n_step_words, pre_aux_len; };
} // namespace sundance::lira
#endif
extern \"C\" {
u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
u64 bi_from_i64(BiPool *pool, i64 x); u64 bi_is_neg(BiPool *pool, u64 a);
u64 bi_neg(BiPool *pool, u64 a); u64 bi_add(BiPool *pool, u64 a, u64 b);
u64 bi_sub(BiPool *pool, u64 a, u64 b); u64 bi_mul(BiPool *pool, u64 a, u64 b);
u64 bi_gcd(BiPool *pool, u64 a, u64 b); u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
u64 br_normalize(BiPool *p, BigRat *o, u64 n, u64 d);
u64 br_add(BiPool *p, BigRat *o, BigRat *a, BigRat *b);
u64 br_sub(BiPool *p, BigRat *o, BigRat *a, BigRat *b);
u64 br_mul(BiPool *p, BigRat *o, BigRat *a, BigRat *b);
u64 br_div(BiPool *p, BigRat *o, BigRat *a, BigRat *b);
i64 br_cmp(BiPool *p, BigRat *a, BigRat *b); u64 br_floor(BiPool *p, BigRat *a);
u64 sundance_lira_ctx_new(u8 *p, u64 cap, u32 md, u32 mn, u32 mp);
void sundance_lira_enable_cutsat(u64 h, u32 en); void sundance_lira_mark_var_vmap(u64 h, u32 v);
u64 sundance_lira_get_pool(u64 h); u32 sundance_lira_ensure_pool(u64 h, u64 min_free);
u32 sundance_lira_add_var(u64 h, u32 is_int, u32 dag_tid, u32 is_shared);
u32 sundance_lira_add_hyp_bignum(u64 h, u32 k, u64 c0, const u32 *v, const u64 *c, u32 nt);
void sundance_lira_set_hyp_meta(u64 h, u32 hyp_id, i32 lit, u32 dag_tid);
u32 sundance_lira_push(u64 h); void sundance_lira_backtrack(u64 h, u32 lvl);
u32 sundance_lira_assert_hyp(u64 h, u32 hyp_id); u64 sundance_lira_check_lira(u64 h);
u32 sundance_lira_get_model_bignum(u64 h, u32 var_id, u64 *out_nd2);
u32 sundance_lira_extract_conflict_lits(u64 h, i32 *out_lits, u32 max_lits);
u32 sundance_lira_get_bb_split_mags(u64 h, u64 *out_mags, u32 max_mags);
u64 sundance_lira_emit_step_aux(u64 h, u8 *d, u64 c,
                                const sundance::lira::LiraStepEmitReq *r, u32 *o);
u32 sundance_lira_get_bb_node(u64 h, u32 idx, u32 *out5, u64 *out_mag);
u64 sundance_lira_emit_bb_leaf_aux(u64 h, u32 i, u8 *d, u64 c,
                                   const sundance::lira::LiraStepEmitReq *r, u32 *o);
u32 sundance_lira_unpack_rat_limbs(u64 h, const BigRat *v, u64 *nd, u64 *dd, u32 cap, u32 *m3);
u64 sundance_lira_close_cpcp_lrat(C0Heap *h, const sundance::lira::LiraCpcpCloseReq *r,
                                  u8 *out_cert, u64 out_cap); }
namespace sundance::nop {
static constexpr u32 NOP_NONE = 0xFFFFFFFFu; static constexpr u32 HYP_EQ = 2u;
static constexpr u32 HYP_LE = 0u; static constexpr u32 HYP_LT = 1u;
static constexpr u32 BV_PURE = 0u; static constexpr u32 BV_ARITH = 1u;
static constexpr u64 NOP_UNKNOWN = 0ULL; static constexpr u64 NOP_SAT = 10ULL;
static constexpr u64 NOP_UNSAT = 20ULL;  static constexpr u32 STEP_ASSUME = 0x0001u;
static constexpr u32 STEP_PUSH   = 0x0003u;   static constexpr u32 STEP_POP      = 0x0004u;
static constexpr u32 STEP_SUB_CC = 0x0082u;   static constexpr u32 STEP_SUB_LFK  = 0x0084u;
static constexpr u32 STEP_SUB_ART = 0x0088u;  static constexpr u32 STEP_ARR_ROW  = 0x00B0u;
static constexpr u32 STEP_ARR_ROW1 = 0x00B2u; static constexpr u32 STEP_ARR_EXT  = 0x00B3u;
static constexpr u32 STEP_INST = 0x00C0u;     static constexpr u32 STEP_SKOL     = 0x00C1u;
static constexpr u32 STEP_DT_SPLIT = 0x00D0u; static constexpr u32 STEP_DT_INJ    = 0x00D1u;
static constexpr u32 STEP_DT_CLASH = 0x00D2u; static constexpr u32 STEP_DT_SEL    = 0x00D3u;
static constexpr u32 STEP_DT_TEST  = 0x00D4u; static constexpr u32 STEP_DT_CYCLE  = 0x00D6u;
static constexpr u32 STEP_DT_CONSEQ = 0x00D8u;
static constexpr u32 DEDUP_INST = 1u; static constexpr u32 DEDUP_ROW1 = 2u;
static constexpr u32 DEDUP_ROW2 = 3u; static constexpr u32 DEDUP_CONG = 4u;
static constexpr u32 DEDUP_EXT  = 5u; static constexpr u32 DEDUP_CC   = 6u;
static constexpr u32 DEDUP_NEQ  = 7u; static constexpr u32 DEDUP_DIST = 8u;
static constexpr u32 DEDUP_DT_SPLIT  = 10u; static constexpr u32 DEDUP_DT_CONSEQ = 11u;
static constexpr u32 DEDUP_DT_CLASH  = 12u; static constexpr u32 DEDUP_DT_INJ    = 13u;
static constexpr u32 DEDUP_DT_SEL    = 14u; static constexpr u32 DEDUP_DT_TEST   = 15u;
static constexpr u32 DEDUP_DT_CYC    = 16u; static constexpr u32 DEDUP_EQ_TRANS  = 17u;
struct NopAffTerm { BigRat c; u32 var, pad; }; struct NopAffForm { BigRat c; u32 off, len; };
struct NopBVar { u32 tid, pos_hyp, neg_hyp, kind; }; struct NopClause { u32 off, len; };
struct NopQuantRec { u32 q_tid, body_tid, bsym_off, nv, is_exists, has_nested, pat_off, n_pats; };
struct NopSelRec { u32 sel_tid, arr_tid, idx_tid, arr_sort; };
struct NopStoRec { u32 sto_tid, base_tid, idx_tid, val_tid, arr_sort, pad; };
struct NopConRec { u32 con_tid, val_tid, arr_sort, pad; };
struct NopEqRec  { u32 lhs_tid, rhs_tid, bv, sort_kind; };
struct NopDistRec { u32 tid, bv, prem_step, is_bin; };
struct NopAppRec { u32 tid, sym_id, arg_off, n_args; };
struct NopDedupSlot { u64 h1, h2; u32 kind, used, pad0, pad1; };
struct NopDtSort { u32 sort_id, first_ctor, n_ctors, is_rec; };
struct NopDtCtor { u32 csym, dt_idx, arity, sel_off; };
struct NopDtTestRec { u32 tid, csym, scrut_tid, bv; };
struct NopTrigRec { u32 q_idx, pat_off, n_pats, pad; };
static_assert(sizeof(NopAffTerm) == 24 && sizeof(NopAffForm) == 24, \"NopAff\");
static_assert(sizeof(NopBVar) == 16 && sizeof(NopClause) == 8, \"NopBVar\");
static_assert(sizeof(NopQuantRec) == 32 && sizeof(NopDedupSlot) == 32, \"NopSlot\");
static_assert(sizeof(NopDtSort) == 16 && sizeof(NopDtCtor) == 16, \"NopDt\");
static_assert(sizeof(NopDtTestRec) == 16 && sizeof(NopTrigRec) == 16, \"NopDtTest\");
struct NopWs {
  TermArena *arena; C0Heap *heap; BiPool *pool; u64 ctx_h, tmp_nd2[2];
  BigRat rat_zero, rat_one, rat_neg1, acc_c, br0, br1, br2, br3, br4, br5;
  u8  *aff_ready, *tr_done, *ana_seen, *lvar_is_int, *vis_scr;
  u32 *sym_to_bvar, *sym_to_lvar, *tid_to_lvar, *not_alias_bv; i32 *tid_to_lit;
  NopAffForm *aff; NopAffTerm *aff_terms, *acc_terms; NopBVar *bvars; NopClause *clauses;
  i32 *cl_lits, *conf_scr, *trail; i8 *assign, *saved_phase;
  u32 *var_lvl, *reason, *lvl_head, *var_act, *w_head, *w_next, *dec_heap, *dec_pos;
  u32 *dfs_scr, *tr_stk, *hyp_vars_scr, *aux_u32; u64 *hyp_bi_scr, *limb_scr;
  NopQuantRec *quants; NopTrigRec *trigs; u32 *q_bsyms, *q_pats;
  NopSelRec *arr_sels; NopStoRec *arr_stos; NopConRec *arr_cons;
  NopEqRec *eq_recs; NopDistRec *dists; NopAppRec *uf_apps; NopDedupSlot *dedup;
  u32 *sym_app_head, *app_next;
  NopDtSort *dt_sorts; NopDtCtor *dt_ctors; NopDtTestRec *dt_tests;
  u32 *dt_sel_syms, *dt_sel_sorts, *dt_terms;
  u32 *sym_to_ctor, *sym_to_sel_ctor, *sym_to_sel_fidx;
  u32 *dt_cls_ctor, *dt_cls_test, *dt_oc_col, *dt_oc_par;
  u32 *cands, *cand_sorts, *val_eid, *uf_parent; i32 *uf_edge_lit;
  u32 *rat_eids; u64 *rat_nums, *rat_dens;
  u32 *step_words, *base_cl_off, *base_cl_len; i32 *base_lits; u8 *cert_aux;
  u32 cap_tid_map, cap_aff, cap_t2lv, cap_na_bv, cap_t2lit, cap_tr_done, cap_vis;
  u32 n_sym_map, n_bvars, cap_bvars, n_lvars, cap_lvar_int;
  u32 n_clauses, cap_clauses, cap_wnext, n_cl_lits, cap_cl_lits;
  u32 n_aff_terms, cap_aff_terms, acc_len, cap_acc_terms;
  u32 cap_sat, trail_len, qhead, cur_lvl, prop_conf_cl, act_inc, rst_lim, confl_rst, heap_sz;
  u32 cap_conf_scr, cap_dfs_scr, cap_tr_stk, cap_aux_u32, cap_limb_scr, cap_hyp_v, cap_hyp_b;
  u32 n_quants, cap_quants, n_trigs, cap_trigs, n_q_bsyms, cap_q_bsyms, n_q_pats, cap_q_pats;
  u32 n_sels, cap_sels, n_stos, cap_stos, n_cons, cap_cons;
  u32 n_eqs, cap_eqs, n_dists, cap_dists, n_apps, cap_apps, cap_app_next;
  u32 n_arr_lemmas, arr_added, arr_def_out;
  u32 n_dt_sorts, cap_dt_sorts, n_dt_ctors, cap_dt_ctors;
  u32 n_dt_sels, cap_dt_sels, cap_dt_sels2, n_dt_tests, cap_dt_tests, n_dt_terms, cap_dt_terms;
  u32 cap_dt_cls_c, cap_dt_cls_t, cap_dt_oc_c, cap_dt_oc_p;
  u32 dedup_cap, dedup_used, n_cands, cap_cands, cap_csorts;
  u32 cap_veid, cap_ufp, cap_ufelit, n_rats, cap_rats, cap_rnum, cap_rden;
  u32 orig_nn, orig_na, max_loops, inst_rounds, total_insts, trig_cursor;
  u32 err, t_dirty, unsat_lvl0, saw_top_false, sat_incomplete, unprov_sat_only, need_sat_wit;
  u32 n_cpcp_steps, n_step_words, cap_step_words, n_cert_aux, cap_cert_aux;
  u32 top_false_steps, top_false_words, n_base_cl, cap_base_cl, cap_base_cl2;
  u32 n_base_lits, cap_base_lits;
  i32 lit_true, unit4[4], wit_scr[72];
  u32 u32_scr[80], bsym_scr[72], targ_scr[72], step_meta6[6], bb_info5[5], rat_meta3[3];
  u32 em_sv0[72], em_sv1[72], em_stk_p[64], em_stk_g[64], dt_cyc_p[16], dt_cyc_c[16];
  u32 qi_vs[4], qi_vc[4], qi_vi[4], qi_vl[128];
  u64 bb_mag_out, bb_mags_scr[128]; sundance::lira::LiraStepEmitReq step_req;
  sundance::lira::LiraCpcpCloseReq close_req;
};
static inline i32 bv_pos_lit(u32 bv) { return static_cast<i32>(bv + 1u); }
static inline i32 bv_neg_lit(u32 bv) { return -static_cast<i32>(bv + 1u); }
static inline u32 lit_to_bv(i32 l) { return static_cast<u32>((l < 0) ? (-l - 1) : (l - 1)); }
static inline u32 lit_wl_idx(i32 l) {
  u32 bv = lit_to_bv(l); return (l > 0) ? (bv << 1u) : ((bv << 1u) | 1u); }
static inline i8 lit_val(NopWs const *ws, i32 l) {
  i8 v = ws->assign[lit_to_bv(l)]; return (l > 0) ? v : static_cast<i8>(-v); }
static inline void br_copy(BigRat *d, const BigRat *s) { d->num = s->num; d->den = s->den; }
static inline u32 nop_nch(TermArena const *ar, u32 tid) {
  NodeRec const &nd = ar->nodes[tid];
  if (node_op(nd) == NodeOp::DT_TESTER) { return 1u; }
  ArityCode ac = node_arity(nd);
  if (ac == ArityCode::INLINE1) { return 1u; }
  if (ac == ArityCode::INLINE2) { return 2u; }
  if (ac == ArityCode::POOLED)  { return nd.a1; }
  return (ac == ArityCode::SYM_APP) ? (nd.a1 - 1u) : 0u; }
static inline u32 nop_ch(TermArena const *ar, u32 tid, u32 idx) {
  NodeRec const &nd = ar->nodes[tid];
  if (node_op(nd) == NodeOp::DT_TESTER) { return nd.a1; }
  ArityCode ac = node_arity(nd);
  if (ac == ArityCode::INLINE1) { return nd.a0; }
  if (ac == ArityCode::INLINE2) { return (idx == 0u) ? nd.a0 : nd.a1; }
  if (ac == ArityCode::SYM_APP) { return ar->pool[nd.a0 + 1u + idx]; }
  return ar->pool[nd.a0 + idx]; }
static inline bool is_arith_sid(TermArena const *ar, u32 sid) {
  return sid < ar->n_sorts && (ar->sorts[sid].kind == static_cast<u32>(SortKind::INT) ||
                               ar->sorts[sid].kind == static_cast<u32>(SortKind::REAL)); }
static inline u32 nop_uf_root(NopWs const *ws, u32 t) {
  u32 cur = t; while (ws->uf_parent[cur] != cur) { cur = ws->uf_parent[cur]; } return cur; }
static inline u32 nop_dt_term_ctor(NopWs const *ws, u32 tid) {
  TermArena const *ar = ws->arena;
  if (tid >= ar->n_nodes || ws->sym_to_ctor == nullptr) { return NOP_NONE; }
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  u32 sy = NOP_NONE;
  if (op == NodeOp::SYM_REF && node_arity(nd) == ArityCode::SYM_REF) { sy = nd.a0; }
  else if (op == NodeOp::SYM_APP && node_arity(nd) == ArityCode::SYM_APP && nd.a1 >= 2u) {
    sy = ar->pool[nd.a0]; }
  return (sy < ws->n_sym_map) ? ws->sym_to_ctor[sy] : NOP_NONE; }
u64  nop_grow_bytes(NopWs *ws, u64 ptr, u32 *cap, u32 need, u64 elem_sz);
bool nop_ensure_pool(NopWs *ws, u64 min_free); bool nop_ensure_tid_cap(NopWs *ws, u32 need_nn);
bool nop_ensure_conf_scr(NopWs *ws, u32 need); bool nop_ensure_aux_u32(NopWs *ws, u32 need);
bool nop_dedup_insert(NopWs *ws, u64 ka, u64 kb, u32 k);
bool nop_br_op(NopWs *ws, BigRat *out, const BigRat *a, const BigRat *b, u32 op);
bool nop_decode_lit_br(NopWs *ws, u32 tid, BigRat *out); void nop_acc_reset(NopWs *ws);
bool nop_acc_add_term(NopWs *ws, u32 v, const BigRat *c);
bool nop_acc_add_aff(NopWs *ws, u32 t, const BigRat *s);
bool nop_emit_aff_from_acc(NopWs *ws, u32 tid); bool nop_emit_var_aff(NopWs *ws, u32 tid, u32 lv);
u32  nop_acc_commit_hyp(NopWs *ws, u32 k, i32 l, u32 t);
u32  nop_mk_lvar(NopWs *ws, u32 t, u32 ii, u32 sh); bool nop_ensure_sat_cap(NopWs *ws);
void nop_heap_sift_up(NopWs *ws, u32 pos); void nop_heap_push(NopWs *ws, u32 bv);
u32  nop_heap_pop(NopWs *ws);
void nop_backtrack(NopWs *ws, u32 lvl); bool nop_enqueue(NopWs *ws, i32 lit, u32 ante);
u32  nop_new_bvar(NopWs *ws, u32 t, u32 ph, u32 nh, u32 k);
bool nop_add_clause(NopWs *ws, const i32 *l, u32 n);
bool nop_cpcp_push_step(NopWs *ws, u32 of, u32 c, u32 np, const u32 *pa, u32 na);
bool nop_cpcp_add_base_cl(NopWs *ws, const i32 *l, u32 n);
bool nop_cpcp_emit_cl(NopWs *ws, u32 op, u32 c, const i32 *l, u32 n);
bool nop_cpcp_cl2(NopWs *ws, u32 op, u32 c, i32 a, i32 b);
bool nop_cpcp_cl3(NopWs *ws, u32 op, u32 c, i32 a, i32 b, i32 c0);
bool nop_cpcp_emit_bool_const(NopWs *ws, u32 tid, i32 unit_lit, bool is_true);
bool nop_cpcp_emit_refl_cc(NopWs *ws, u32 u_tid, u32 eq_tid, i32 pos_lit);
bool nop_cpcp_emit_dist2_pos(NopWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le);
bool nop_cpcp_emit_dist2_neg(NopWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le);
bool nop_cpcp_emit_const_lfk(NopWs *ws, u32 tid, i32 unit_lit, bool ok);
u32  nop_mk_not_tid(NopWs *ws, u32 t); u32 nop_mk_or2_tid(NopWs *ws, u32 a, u32 b);
u32  nop_mk_or3_tid(NopWs *ws, u32 a, u32 b, u32 c); i32 nop_cpcp_pos_lit(NopWs *ws, u32 t);
bool nop_can_support_arena(NopWs *ws); u32 nop_mk_cmp_bvar(NopWs *ws, u32 t, u32 l, u32 r, bool s);
i32  nop_intern_eq_ready(NopWs *ws, u32 u, u32 v); i32 nop_mk_eq_lit(NopWs *ws, u32 u, u32 v);
bool nop_translate_subdag(NopWs *ws, u32 r); bool nop_term_is_closed(NopWs *ws, u32 r);
bool nop_emit_cc_diseq_step(NopWs *ws, u32 ps, u32 a, u32 b, i32 el);
bool nop_translate_initial(NopWs *ws); u32 nop_scan_qbody_flags(NopWs *ws, u32 r);
bool nop_load_dt_table(NopWs *ws);
bool nop_emit_uf_path_eq(NopWs *ws, u32 u_tid, u32 v_tid, i32 eq_uv);
bool nop_check_dt_model(NopWs *ws, bool do_final_splits);
u64  nop_emit_dtmd_header(NopWs *ws, u8 *dst, u64 cap);
bool nop_eval_aff_br(NopWs *ws, u32 t, BigRat *o); bool nop_build_model_eids(NopWs *ws);
bool nop_instantiate_round(NopWs *ws, u32 m); bool nop_check_neq_model(NopWs *ws);
bool nop_check_dist_model(NopWs *ws); bool nop_check_uf_model(NopWs *ws);
bool nop_arr_check_model(NopWs *ws); u64 nop_solve(NopWs *ws);
u64  nop_emit_ufmd_model(NopWs *ws, u8 *dst, u64 cap);
} // namespace sundance::nop
#endif
"

cpp0_decl! (wf := true, prune_inline := true) nop_base "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_ensure_pool(NopWs *ws, u64 min_free) {
  if (ws->pool == nullptr || sundance_lira_ensure_pool(ws->ctx_h, min_free) == 0u) {
    ws->err = 1u; return false; }
  return true; }
u64 nop_grow_bytes(NopWs *ws, u64 ptr, u32 *cap, u32 need, u64 elem_sz) {
  if (need <= *cap) { return ptr; }
  u32 oc = *cap; u32 nc = (oc == 0u) ? 256u : oc;
  while (nc < need) { nc = nc * 2u; }
  u64 ob = static_cast<u64>(oc) * elem_sz; u64 nb = static_cast<u64>(nc) * elem_sz;
  u64 np = sd_pages_realloc(ws->heap, ptr, ob, nb);
  if (np == 0ULL) { ws->err = 1u; return 0ULL; }
  u8 *dst = reinterpret_cast<u8 *>(np);
  for (u64 i = ob; i < nb; i = i + 1ULL) { dst[i] = static_cast<u8>(0u); }
  *cap = nc; return np; }
bool nop_ensure_tid_cap(NopWs *ws, u32 need_nn) {
  if (ws->err != 0u) { return false; }
  u32 w = need_nn + 16u; if (w <= ws->cap_tid_map) { return true; }
  u32 olv = ws->cap_t2lv; u32 ona = ws->cap_na_bv; u64 p = 0ULL;
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->tr_done), &ws->cap_tr_done, w, 1ULL);
  if (p == 0ULL) { return false; } ws->tr_done = reinterpret_cast<u8 *>(p);
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->aff), &ws->cap_aff, w, sizeof(NopAffForm));
  if (p == 0ULL) { return false; } ws->aff = reinterpret_cast<NopAffForm *>(p);
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->tid_to_lvar), &ws->cap_t2lv, w, 4ULL);
  if (p == 0ULL) { return false; } ws->tid_to_lvar = reinterpret_cast<u32 *>(p);
  for (u32 i = olv; i < ws->cap_t2lv; i = i + 1u) { ws->tid_to_lvar[i] = NOP_NONE; }
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->not_alias_bv), &ws->cap_na_bv, w, 4ULL);
  if (p == 0ULL) { return false; } ws->not_alias_bv = reinterpret_cast<u32 *>(p);
  for (u32 i = ona; i < ws->cap_na_bv; i = i + 1u) { ws->not_alias_bv[i] = NOP_NONE; }
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->tid_to_lit), &ws->cap_t2lit, w, 4ULL);
  if (p == 0ULL) { return false; } ws->tid_to_lit = reinterpret_cast<i32 *>(p);
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->vis_scr), &ws->cap_vis, w, 1ULL);
  if (p == 0ULL) { return false; } ws->vis_scr = reinterpret_cast<u8 *>(p);
  p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->aff_ready), &ws->cap_tid_map, w, 1ULL);
  if (p == 0ULL) { return false; } ws->aff_ready = reinterpret_cast<u8 *>(p); return true; }
bool nop_ensure_conf_scr(NopWs *ws, u32 need) {
  if (need <= ws->cap_conf_scr) { return true; }
  u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->conf_scr), &ws->cap_conf_scr, need, 4ULL);
  if (np == 0ULL) { return false; }
  ws->conf_scr = reinterpret_cast<i32 *>(np); return true; }
bool nop_ensure_aux_u32(NopWs *ws, u32 need) {
  if (need <= ws->cap_aux_u32) { return true; }
  u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->aux_u32), &ws->cap_aux_u32, need, 4ULL);
  if (np == 0ULL) { return false; }
  ws->aux_u32 = reinterpret_cast<u32 *>(np); return true; }
bool nop_dedup_insert(NopWs *ws, u64 key_a, u64 key_b, u32 kind) {
  if (ws->dedup_cap == 0u || (ws->dedup_used + 1u) * 10u >= ws->dedup_cap * 7u) {
    u32 oc = ws->dedup_cap; u32 nc = (oc == 0u) ? 1024u : (oc * 2u);
    u64 np = sd_pages_alloc(ws->heap, static_cast<u64>(nc) * sizeof(NopDedupSlot));
    if (np == 0ULL) { ws->err = 1u; return false; }
    NopDedupSlot *nd = reinterpret_cast<NopDedupSlot *>(np);
    for (u32 i = 0u; i < nc; i = i + 1u) { nd[i].used = 0u; }
    u32 nmask = nc - 1u;
    for (u32 i = 0u; i < oc; i = i + 1u) {
      if (ws->dedup[i].used == 0u) { continue; }
      u64 h = fx_mix64(fx_mix64(FX_SEED, ws->dedup[i].h1), ws->dedup[i].h2 ^ ws->dedup[i].kind);
      u32 s = static_cast<u32>(h) & nmask;
      while (nd[s].used != 0u) { s = (s + 1u) & nmask; }
      nd[s].h1 = ws->dedup[i].h1; nd[s].h2 = ws->dedup[i].h2;
      nd[s].kind = ws->dedup[i].kind; nd[s].used = 1u; }
    if (oc > 0u) {
      sd_pages_free(ws->heap, reinterpret_cast<u64>(ws->dedup),
                    static_cast<u64>(oc) * sizeof(NopDedupSlot)); }
    ws->dedup = nd; ws->dedup_cap = nc; }
  u32 mask = ws->dedup_cap - 1u;
  u64 h = fx_mix64(fx_mix64(FX_SEED, key_a), key_b ^ static_cast<u64>(kind));
  u32 slot = static_cast<u32>(h) & mask;
  while (ws->dedup[slot].used != 0u) {
    if (ws->dedup[slot].h1 == key_a && ws->dedup[slot].h2 == key_b &&
        ws->dedup[slot].kind == kind) { return false; }
    slot = (slot + 1u) & mask; }
  ws->dedup[slot].h1 = key_a; ws->dedup[slot].h2 = key_b;
  ws->dedup[slot].kind = kind; ws->dedup[slot].used = 1u; ws->dedup_used = ws->dedup_used + 1u;
  return true; }
bool nop_br_op(NopWs *ws, BigRat *out, const BigRat *a, const BigRat *b, u32 op) {
  if (!nop_ensure_pool(ws, 256ULL)) { return false; }
  ws->br3.num = a->num; ws->br3.den = a->den; ws->br4.num = b->num; ws->br4.den = b->den;
  u64 rc = (op == 0u) ? br_add(ws->pool, &ws->br5, &ws->br3, &ws->br4)
         : (op == 1u) ? br_sub(ws->pool, &ws->br5, &ws->br3, &ws->br4)
         : (op == 2u) ? br_mul(ws->pool, &ws->br5, &ws->br3, &ws->br4)
                      : br_div(ws->pool, &ws->br5, &ws->br3, &ws->br4);
  if (rc == 0ULL) {
    if (!nop_ensure_pool(ws, 4096ULL)) { return false; }
    rc = (op == 0u) ? br_add(ws->pool, &ws->br5, &ws->br3, &ws->br4)
       : (op == 1u) ? br_sub(ws->pool, &ws->br5, &ws->br3, &ws->br4)
       : (op == 2u) ? br_mul(ws->pool, &ws->br5, &ws->br3, &ws->br4)
                    : br_div(ws->pool, &ws->br5, &ws->br3, &ws->br4);
    if (rc == 0ULL) { ws->err = 1u; return false; } }
  out->num = ws->br5.num; out->den = ws->br5.den; return true; }
static u64 nop_pack_limbs(NopWs *ws, u64 neg, const u64 *src, u32 n) {
  if (n > ws->cap_limb_scr) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->limb_scr), &ws->cap_limb_scr, n, 8ULL);
    if (np == 0ULL) { return BI_OOM; }
    ws->limb_scr = reinterpret_cast<u64 *>(np); }
  for (u32 i = 0u; i < n; i = i + 1u) { ws->limb_scr[i] = src[i]; }
  if (!nop_ensure_pool(ws, static_cast<u64>(n) + 64ULL)) { return BI_OOM; }
  return bi_pack_limbs(ws->pool, neg, ws->limb_scr, static_cast<u64>(n)); }
bool nop_decode_lit_br(NopWs *ws, u32 tid, BigRat *out) {
  TermArena const *ar = ws->arena; NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (nd.a0 > ar->n_lits || nd.a1 > ar->n_lits - nd.a0) { return false; }
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG) {
    if (op == NodeOp::INT_NEG && nd.a1 == 0u) { return false; }
    if (nd.a1 == 0u) { out->num = BI_ZERO; out->den = BI_ONE; return true; }
    u64 h = nop_pack_limbs(ws, (op == NodeOp::INT_NEG) ? 1ULL : 0ULL, ar->lits + nd.a0, nd.a1);
    if (h == BI_OOM || (op == NodeOp::INT_NEG && h == BI_ZERO)) { return false; }
    out->num = h; out->den = BI_ONE; return true; }
  if (nd.a1 == 0u) { out->num = BI_ZERO; out->den = BI_ONE; return true; }
  if (nd.a1 < 3u) { return false; }
  const u64 *ls = ar->lits + nd.a0; u64 neg = ls[0] & 1ULL; u64 plen = ls[0] >> 1ULL;
  if (plen == 0ULL || plen >= static_cast<u64>(nd.a1) - 1ULL) { return false; }
  u32 pn = static_cast<u32>(plen); u32 qn = nd.a1 - 1u - pn;
  if (ls[pn] == 0ULL || ls[1u + pn + qn - 1u] == 0ULL) { return false; }
  u64 pp = nop_pack_limbs(ws, 0ULL, ls + 1u, pn);
  u64 qp = nop_pack_limbs(ws, 0ULL, ls + 1u + pn, qn);
  if (pp == BI_OOM || qp == BI_OOM || pp == BI_ZERO || qp == BI_ZERO ||
      !nop_ensure_pool(ws, static_cast<u64>(pn + qn) * 4ULL + 128ULL) ||
      bi_gcd(ws->pool, pp, qp) != BI_ONE) { return false; }
  u64 nb = (neg != 0ULL) ? bi_neg(ws->pool, pp) : pp;
  if (nb == BI_OOM) { ws->err = 1u; return false; }
  out->num = nb; out->den = qp; return true; }
void nop_acc_reset(NopWs *ws) { ws->acc_len = 0u; br_copy(&ws->acc_c, &ws->rat_zero); }
bool nop_acc_add_term(NopWs *ws, u32 var, const BigRat *coeff) {
  if (coeff->num == BI_ZERO) { return true; }
  for (u32 i = 0u; i < ws->acc_len; i = i + 1u) {
    if (ws->acc_terms[i].var != var) { continue; }
    if (!nop_br_op(ws, &ws->br0, &ws->acc_terms[i].c, coeff, 0u)) { return false; }
    if (ws->br0.num == BI_ZERO) {
      sundance_lira_mark_var_vmap(ws->ctx_h, var);
      u32 last = ws->acc_len - 1u;
      if (i != last) {
        ws->acc_terms[i].var = ws->acc_terms[last].var;
        br_copy(&ws->acc_terms[i].c, &ws->acc_terms[last].c); }
      ws->acc_len = last; } else { br_copy(&ws->acc_terms[i].c, &ws->br0); }
    return true; }
  if (ws->acc_len >= ws->cap_acc_terms) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->acc_terms),
                            &ws->cap_acc_terms, ws->acc_len + 1u, sizeof(NopAffTerm));
    if (np == 0ULL) { return false; }
    ws->acc_terms = reinterpret_cast<NopAffTerm *>(np); }
  u32 idx = ws->acc_len; ws->acc_terms[idx].var = var; ws->acc_terms[idx].pad = 0u;
  br_copy(&ws->acc_terms[idx].c, coeff); ws->acc_len = idx + 1u; return true; }
bool nop_acc_add_aff(NopWs *ws, u32 tid, const BigRat *scale) {
  NopAffForm const *f = &ws->aff[tid];
  if (!nop_br_op(ws, &ws->br0, &f->c, scale, 2u) ||
      !nop_br_op(ws, &ws->acc_c, &ws->acc_c, &ws->br0, 0u)) { return false; }
  if (scale->num == BI_ZERO) {
    for (u32 i = 0u; i < f->len; i += 1u) {
      sundance_lira_mark_var_vmap(ws->ctx_h, ws->aff_terms[f->off + i].var); }
    return true; }
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    NopAffTerm const *t = &ws->aff_terms[f->off + i];
    if (!nop_br_op(ws, &ws->br0, &t->c, scale, 2u) ||
        !nop_acc_add_term(ws, t->var, &ws->br0)) { return false; } }
  return true; }
bool nop_emit_aff_from_acc(NopWs *ws, u32 tid) {
  if (!nop_ensure_tid_cap(ws, tid + 1u)) { return false; }
  u32 need = ws->n_aff_terms + ws->acc_len;
  if (need > ws->cap_aff_terms) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->aff_terms),
                            &ws->cap_aff_terms, need, sizeof(NopAffTerm));
    if (np == 0ULL) { return false; }
    ws->aff_terms = reinterpret_cast<NopAffTerm *>(np); }
  u32 off = ws->n_aff_terms;
  for (u32 i = 0u; i < ws->acc_len; i = i + 1u) {
    ws->aff_terms[off + i].var = ws->acc_terms[i].var; ws->aff_terms[off + i].pad = 0u;
    br_copy(&ws->aff_terms[off + i].c, &ws->acc_terms[i].c); }
  ws->n_aff_terms = off + ws->acc_len; ws->aff[tid].off = off; ws->aff[tid].len = ws->acc_len;
  br_copy(&ws->aff[tid].c, &ws->acc_c); ws->aff_ready[tid] = static_cast<u8>(1u); return true; }
bool nop_emit_var_aff(NopWs *ws, u32 tid, u32 lv) {
  nop_acc_reset(ws);
  return nop_acc_add_term(ws, lv, &ws->rat_one) && nop_emit_aff_from_acc(ws, tid); }
u32 nop_mk_lvar(NopWs *ws, u32 tid, u32 is_int, u32 is_shared) {
  if (!nop_ensure_tid_cap(ws, tid + 1u)) { return NOP_NONE; }
  u32 lv = sundance_lira_add_var(ws->ctx_h, is_int, tid, is_shared);
  if (lv == NOP_NONE) { ws->err = 1u; return NOP_NONE; }
  if (lv >= ws->cap_lvar_int) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->lvar_is_int),
                            &ws->cap_lvar_int, lv + 1u, 1ULL);
    if (np == 0ULL) { return NOP_NONE; }
    ws->lvar_is_int = reinterpret_cast<u8 *>(np); }
  ws->lvar_is_int[lv] = static_cast<u8>(is_int != 0u ? 1u : 0u); ws->n_lvars = ws->n_lvars + 1u;
  if (ws->tid_to_lvar[tid] == NOP_NONE) { ws->tid_to_lvar[tid] = lv; }
  return lv; }
u32 nop_acc_commit_hyp(NopWs *ws, u32 kind, i32 lit, u32 tid) {
  TermArena const *ar = ws->arena; u32 nt = ws->acc_len;
  bool int_ok = (tid == NOP_NONE) ? (nt > 0u)
    : (tid < ar->n_nodes && nop_nch(ar, tid) >= 1u &&
       ar->nodes[nop_ch(ar, tid, 0u)].sort_id == ar->sid_int);
  if (kind == HYP_LT && ws->acc_c.den == BI_ONE && int_ok) {
    bool all_int = true;
    for (u32 i = 0u; i < nt; i = i + 1u) {
      u32 v = ws->acc_terms[i].var;
      if (v >= ws->cap_lvar_int || ws->lvar_is_int[v] == 0u ||
          ws->acc_terms[i].c.den != BI_ONE) { all_int = false; break; } }
    if (all_int) {
      if (!nop_br_op(ws, &ws->acc_c, &ws->acc_c, &ws->rat_one, 0u)) { return NOP_NONE; }
      kind = HYP_LE; } }
  if (nt > ws->cap_hyp_v) {
    u64 pv = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->hyp_vars_scr), &ws->cap_hyp_v, nt, 4ULL);
    if (pv == 0ULL) { return NOP_NONE; }
    ws->hyp_vars_scr = reinterpret_cast<u32 *>(pv); }
  if (nt > ws->cap_hyp_b) {
    u64 pb = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->hyp_bi_scr), &ws->cap_hyp_b, nt, 8ULL);
    if (pb == 0ULL) { return NOP_NONE; }
    ws->hyp_bi_scr = reinterpret_cast<u64 *>(pb); }
  if (!nop_ensure_pool(ws, static_cast<u64>(nt) * 32ULL + 1024ULL)) { return NOP_NONE; }
  u64 lcm_bi = ws->acc_c.den;
  for (u32 i = 0u; i < nt; i = i + 1u) {
    u64 d = ws->acc_terms[i].c.den;
    if (d == BI_ONE) { continue; }
    u64 g = bi_gcd(ws->pool, lcm_bi, d);
    u64 q = (g == BI_OOM) ? BI_OOM : bi_divmod(ws->pool, d, g, nullptr);
    lcm_bi = (q == BI_OOM) ? BI_OOM : bi_mul(ws->pool, lcm_bi, q);
    if (lcm_bi == BI_OOM) { ws->err = 1u; return NOP_NONE; } }
  u64 mc = bi_divmod(ws->pool, lcm_bi, ws->acc_c.den, nullptr);
  u64 c0_bi = (mc == BI_OOM) ? BI_OOM : bi_mul(ws->pool, ws->acc_c.num, mc);
  if (c0_bi == BI_OOM) { ws->err = 1u; return NOP_NONE; }
  for (u32 i = 0u; i < nt; i = i + 1u) {
    u64 m = bi_divmod(ws->pool, lcm_bi, ws->acc_terms[i].c.den, nullptr);
    u64 cb = (m == BI_OOM) ? BI_OOM : bi_mul(ws->pool, ws->acc_terms[i].c.num, m);
    if (cb == BI_OOM) { ws->err = 1u; return NOP_NONE; }
    ws->hyp_vars_scr[i] = ws->acc_terms[i].var; ws->hyp_bi_scr[i] = cb; }
  u32 hid = sundance_lira_add_hyp_bignum(ws->ctx_h, kind, c0_bi,
                                         ws->hyp_vars_scr, ws->hyp_bi_scr, nt);
  if (hid == NOP_NONE) { ws->err = 1u; return NOP_NONE; }
  sundance_lira_set_hyp_meta(ws->ctx_h, hid, lit, tid); return hid; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_clauses "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
static u64 nop_sat_ra(NopWs *ws, u64 ptr, u64 ob, u64 nb) {
  u64 p = sd_pages_realloc(ws->heap, ptr, ob, nb);
  if (p == 0ULL) { ws->err = 1u; } return p; }
bool nop_ensure_sat_cap(NopWs *ws) {
  if (ws->err != 0u) { return false; }
  u32 need = ws->n_bvars + 64u; if (need <= ws->cap_sat) { return true; }
  u32 oc = ws->cap_sat; u32 nc = (oc < 256u) ? 256u : oc; while (nc < need) { nc = nc * 2u; }
  u64 o = static_cast<u64>(oc); u64 n = static_cast<u64>(nc);
  u64 p0 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->assign), o, n);
  if (p0 != 0ULL) { ws->assign = reinterpret_cast<i8 *>(p0); } else { return false; }
  u64 p1 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->saved_phase), o, n);
  if (p1 != 0ULL) { ws->saved_phase = reinterpret_cast<i8 *>(p1); } else { return false; }
  u64 p2 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->ana_seen), o, n);
  if (p2 != 0ULL) { ws->ana_seen = reinterpret_cast<u8 *>(p2); } else { return false; }
  u64 p3 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->var_lvl), o * 4ULL, n * 4ULL);
  if (p3 != 0ULL) { ws->var_lvl = reinterpret_cast<u32 *>(p3); } else { return false; }
  u64 p4 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->reason), o * 4ULL, n * 4ULL);
  if (p4 != 0ULL) { ws->reason = reinterpret_cast<u32 *>(p4); } else { return false; }
  u64 p5 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->var_act), o * 4ULL, n * 4ULL);
  if (p5 != 0ULL) { ws->var_act = reinterpret_cast<u32 *>(p5); } else { return false; }
  u64 p6 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->trail), o * 4ULL, n * 4ULL);
  if (p6 != 0ULL) { ws->trail = reinterpret_cast<i32 *>(p6); } else { return false; }
  u64 olh = (oc == 0u) ? 0ULL : (o + 2ULL) * 4ULL;
  u64 p7 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->lvl_head), olh, (n + 2ULL) * 4ULL);
  if (p7 != 0ULL) { ws->lvl_head = reinterpret_cast<u32 *>(p7); } else { return false; }
  u64 p8 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->w_head), o * 8ULL, n * 8ULL);
  if (p8 != 0ULL) { ws->w_head = reinterpret_cast<u32 *>(p8); } else { return false; }
  u64 p9 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->dec_heap), o * 4ULL, n * 4ULL);
  if (p9 != 0ULL) { ws->dec_heap = reinterpret_cast<u32 *>(p9); } else { return false; }
  u64 p10 = nop_sat_ra(ws, reinterpret_cast<u64>(ws->dec_pos), o * 4ULL, n * 4ULL);
  if (p10 != 0ULL) { ws->dec_pos = reinterpret_cast<u32 *>(p10); } else { return false; }
  for (u32 i = oc; i < nc; i = i + 1u) {
    ws->assign[i] = static_cast<i8>(0); ws->saved_phase[i] = static_cast<i8>(0);
    ws->ana_seen[i] = static_cast<u8>(0u); ws->var_lvl[i] = 0u; ws->reason[i] = NOP_NONE;
    ws->var_act[i] = 0u; ws->w_head[i * 2u] = NOP_NONE; ws->w_head[i * 2u + 1u] = NOP_NONE;
    ws->dec_pos[i] = NOP_NONE; }
  ws->cap_sat = nc; return true; }
void nop_heap_sift_up(NopWs *ws, u32 pos) {
  u32 bv = ws->dec_heap[pos]; u32 act = ws->var_act[bv];
  while (pos > 0u) {
    u32 par = (pos - 1u) >> 1u; u32 pbv = ws->dec_heap[par];
    if (ws->var_act[pbv] >= act) { break; }
    ws->dec_heap[pos] = pbv; ws->dec_pos[pbv] = pos; pos = par; }
  ws->dec_heap[pos] = bv; ws->dec_pos[bv] = pos; }
void nop_heap_push(NopWs *ws, u32 bv) {
  if (ws->dec_pos[bv] != NOP_NONE) { return; }
  u32 pos = ws->heap_sz; ws->heap_sz = pos + 1u;
  ws->dec_heap[pos] = bv; ws->dec_pos[bv] = pos; nop_heap_sift_up(ws, pos); }
u32 nop_heap_pop(NopWs *ws) {
  u32 top = ws->dec_heap[0]; ws->dec_pos[top] = NOP_NONE;
  ws->heap_sz = ws->heap_sz - 1u;
  if (ws->heap_sz == 0u) { return top; }
  u32 bv = ws->dec_heap[ws->heap_sz]; u32 act = ws->var_act[bv]; u32 pos = 0u;
  while (true) {
    u32 l = (pos << 1u) + 1u; if (l >= ws->heap_sz) { break; }
    u32 r = l + 1u;
    u32 best = (r < ws->heap_sz && ws->var_act[ws->dec_heap[r]] > ws->var_act[ws->dec_heap[l]])
                 ? r : l;
    u32 bbv = ws->dec_heap[best];
    if (ws->var_act[bbv] <= act) { break; }
    ws->dec_heap[pos] = bbv; ws->dec_pos[bbv] = pos; pos = best; }
  ws->dec_heap[pos] = bv; ws->dec_pos[bv] = pos; return top; }
void nop_backtrack(NopWs *ws, u32 target_lvl) {
  if (target_lvl >= ws->cur_lvl) { return; }
  u32 stop = ws->lvl_head[target_lvl + 1u];
  while (ws->trail_len > stop) {
    ws->trail_len = ws->trail_len - 1u; i32 l = ws->trail[ws->trail_len]; u32 bv = lit_to_bv(l);
    ws->saved_phase[bv] = (l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    ws->assign[bv] = static_cast<i8>(0); ws->var_lvl[bv] = 0u; ws->reason[bv] = NOP_NONE;
    nop_heap_push(ws, bv); }
  if (ws->qhead > ws->trail_len) { ws->qhead = ws->trail_len; }
  ws->cur_lvl = target_lvl; sundance_lira_backtrack(ws->ctx_h, target_lvl); ws->t_dirty = 1u; }
bool nop_enqueue(NopWs *ws, i32 lit, u32 ante) {
  u32 bv = lit_to_bv(lit); i8 want = (lit > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
  if (ws->assign[bv] != static_cast<i8>(0)) { return ws->assign[bv] == want; }
  ws->assign[bv] = want; ws->var_lvl[bv] = ws->cur_lvl; ws->reason[bv] = ante;
  ws->trail[ws->trail_len] = lit; ws->trail_len = ws->trail_len + 1u; return true; }
u32 nop_new_bvar(NopWs *ws, u32 tid, u32 pos_hyp, u32 neg_hyp, u32 kind) {
  if (ws->err != 0u) { return NOP_NONE; }
  if (ws->n_bvars >= ws->cap_bvars) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->bvars),
                            &ws->cap_bvars, ws->n_bvars + 1u, sizeof(NopBVar));
    if (np == 0ULL) { return NOP_NONE; }
    ws->bvars = reinterpret_cast<NopBVar *>(np); }
  u32 bv = ws->n_bvars; ws->bvars[bv].tid = tid; ws->bvars[bv].pos_hyp = pos_hyp;
  ws->bvars[bv].neg_hyp = neg_hyp; ws->bvars[bv].kind = kind; ws->n_bvars = bv + 1u;
  if (!nop_ensure_sat_cap(ws)) { ws->n_bvars = bv; return NOP_NONE; }
  nop_heap_push(ws, bv);
  if (pos_hyp != NOP_NONE) { sundance_lira_set_hyp_meta(ws->ctx_h, pos_hyp, bv_pos_lit(bv), tid); }
  if (neg_hyp != NOP_NONE) { sundance_lira_set_hyp_meta(ws->ctx_h, neg_hyp, bv_neg_lit(bv), tid); }
  return bv; }
static inline void nop_watch_link(NopWs *ws, u32 cid, u32 slot, i32 lit) {
  u32 wi = lit_wl_idx(lit); u32 node = (cid << 1u) | slot;
  ws->w_next[node] = ws->w_head[wi]; ws->w_head[wi] = node; }
bool nop_add_clause(NopWs *ws, const i32 *lits, u32 nl) {
  if (!nop_ensure_sat_cap(ws)) { return false; }
  if (nl == 0u) { ws->unsat_lvl0 = 1u; return true; }
  if (ws->n_clauses >= ws->cap_clauses) {
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->clauses),
                            &ws->cap_clauses, ws->n_clauses + 1u, sizeof(NopClause));
    if (p0 == 0ULL) { return false; }
    ws->clauses = reinterpret_cast<NopClause *>(p0); }
  if ((ws->n_clauses + 1u) * 2u > ws->cap_wnext) {
    u64 pw = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->w_next),
                            &ws->cap_wnext, (ws->n_clauses + 1u) * 2u, 4ULL);
    if (pw == 0ULL) { return false; }
    ws->w_next = reinterpret_cast<u32 *>(pw); }
  if (ws->n_cl_lits + nl > ws->cap_cl_lits) {
    u64 pl = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cl_lits),
                            &ws->cap_cl_lits, ws->n_cl_lits + nl, 4ULL);
    if (pl == 0ULL) { return false; }
    ws->cl_lits = reinterpret_cast<i32 *>(pl); }
  u32 off = ws->n_cl_lits; u32 w = 0u;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    i32 l = lits[i]; bool dup = false;
    for (u32 j = 0u; j < w; j = j + 1u) {
      if (ws->cl_lits[off + j] == -l) { return true; }
      if (ws->cl_lits[off + j] == l) { dup = true; break; } }
    if (!dup) { ws->cl_lits[off + w] = l; w = w + 1u; } }
  u32 cid = ws->n_clauses; ws->clauses[cid].off = off; ws->clauses[cid].len = w;
  ws->n_cl_lits = off + w; ws->n_clauses = cid + 1u;
  if (w == 1u) {
    if (ws->cur_lvl > 0u) { nop_backtrack(ws, 0u); }
    if (!nop_enqueue(ws, ws->cl_lits[off], cid)) { ws->unsat_lvl0 = 1u; }
    return true; }
  for (u32 pos = 0u; pos < 2u; pos = pos + 1u) {
    u32 best = pos; i8 bv0 = lit_val(ws, ws->cl_lits[off + pos]);
    u32 blv = ws->var_lvl[lit_to_bv(ws->cl_lits[off + pos])];
    for (u32 j = pos + 1u; j < w; j = j + 1u) {
      i8 jv = lit_val(ws, ws->cl_lits[off + j]);
      u32 jlv = ws->var_lvl[lit_to_bv(ws->cl_lits[off + j])];
      if ((bv0 < 0 && jv >= 0) || (bv0 < 0 && jv < 0 && jlv > blv) || (bv0 == 0 && jv > 0)) {
        best = j; bv0 = jv; blv = jlv; } }
    if (best != pos) {
      i32 tmp = ws->cl_lits[off + pos];
      ws->cl_lits[off + pos] = ws->cl_lits[off + best]; ws->cl_lits[off + best] = tmp; } }
  nop_watch_link(ws, cid, 0u, ws->cl_lits[off]);
  nop_watch_link(ws, cid, 1u, ws->cl_lits[off + 1u]);
  i8 v0 = lit_val(ws, ws->cl_lits[off]); i8 v1 = lit_val(ws, ws->cl_lits[off + 1u]);
  if (v0 < 0) {
    u32 lv0 = ws->var_lvl[lit_to_bv(ws->cl_lits[off])];
    u32 lv1 = ws->var_lvl[lit_to_bv(ws->cl_lits[off + 1u])];
    if (lv0 == 0u) { ws->unsat_lvl0 = 1u; }
    else if (lv1 < lv0) { nop_backtrack(ws, lv1); nop_enqueue(ws, ws->cl_lits[off], cid); }
    else { nop_backtrack(ws, lv0 - 1u); }
  } else if (v0 == 0 && v1 < 0) {
    u32 lv1 = ws->var_lvl[lit_to_bv(ws->cl_lits[off + 1u])];
    if (lv1 < ws->cur_lvl) { nop_backtrack(ws, lv1); }
    if (!nop_enqueue(ws, ws->cl_lits[off], cid) && ws->cur_lvl == 0u) { ws->unsat_lvl0 = 1u; } }
  return true; }
bool nop_cpcp_push_step(NopWs *ws, u32 opc_flags, u32 concl,
                        u32 np, const u32 *prems_args, u32 na) {
  u32 need = ws->n_step_words + 4u + np + na;
  if (need > ws->cap_step_words) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->step_words),
                           &ws->cap_step_words, need, 4ULL);
    if (p == 0ULL) { return false; }
    ws->step_words = reinterpret_cast<u32 *>(p); }
  u32 pos = ws->n_step_words; ws->step_words[pos] = opc_flags; ws->step_words[pos + 1u] = concl;
  ws->step_words[pos + 2u] = np;   ws->step_words[pos + 3u] = na;
  for (u32 i = 0u; i < np + na; i = i + 1u) { ws->step_words[pos + 4u + i] = prems_args[i]; }
  ws->n_step_words = need; ws->n_cpcp_steps = ws->n_cpcp_steps + 1u; return true; }
bool nop_cpcp_add_base_cl(NopWs *ws, const i32 *lits, u32 nl) {
  if (ws->n_base_cl >= ws->cap_base_cl) {
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->base_cl_off),
                            &ws->cap_base_cl, ws->n_base_cl + 1u, 4ULL);
    u64 p1 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->base_cl_len),
                            &ws->cap_base_cl2, ws->n_base_cl + 1u, 4ULL);
    if (p0 == 0ULL || p1 == 0ULL) { return false; }
    ws->base_cl_off = reinterpret_cast<u32 *>(p0); ws->base_cl_len = reinterpret_cast<u32 *>(p1);
  }
  if (ws->n_base_lits + nl > ws->cap_base_lits) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->base_lits),
                           &ws->cap_base_lits, ws->n_base_lits + nl, 4ULL);
    if (p == 0ULL) { return false; }
    ws->base_lits = reinterpret_cast<i32 *>(p); }
  u32 off = ws->n_base_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { ws->base_lits[off + i] = lits[i]; }
  ws->n_base_lits = off + nl;
  ws->base_cl_off[ws->n_base_cl] = off; ws->base_cl_len[ws->n_base_cl] = nl;
  ws->n_base_cl = ws->n_base_cl + 1u; return true; }
bool nop_cpcp_emit_cl(NopWs *ws, u32 opc, u32 concl, const i32 *lits, u32 nl) {
  if (concl == NOP_NONE) { ws->err = 1u; return false; }
  return nop_cpcp_push_step(ws, opc, concl, 0u, nullptr, 0u) &&
         nop_cpcp_add_base_cl(ws, lits, nl) && nop_add_clause(ws, lits, nl); }
bool nop_cpcp_cl2(NopWs *ws, u32 opc, u32 concl, i32 a, i32 b) {
  ws->unit4[0] = a; ws->unit4[1] = b; return nop_cpcp_emit_cl(ws, opc, concl, ws->unit4, 2u); }
bool nop_cpcp_cl3(NopWs *ws, u32 opc, u32 concl, i32 a, i32 b, i32 c) {
  ws->unit4[0] = a; ws->unit4[1] = b; ws->unit4[2] = c;
  return nop_cpcp_emit_cl(ws, opc, concl, ws->unit4, 3u); }
u32 nop_mk_not_tid(NopWs *ws, u32 t) {
  auto r = arena_mk_not(*ws->arena, t);
  if (!r.is_ok()) { ws->err = 1u; return NOP_NONE; }
  u32 nt = r.value_unchecked(); return nop_ensure_tid_cap(ws, nt + 1u) ? nt : NOP_NONE; }
u32 nop_mk_or2_tid(NopWs *ws, u32 a, u32 b) {
  auto r = arena_mk_binary(*ws->arena, NodeOp::OR, a, b, ws->arena->sid_bool);
  if (!r.is_ok()) { ws->err = 1u; return NOP_NONE; }
  u32 ot = r.value_unchecked(); return nop_ensure_tid_cap(ws, ot + 1u) ? ot : NOP_NONE; }
u32 nop_mk_or3_tid(NopWs *ws, u32 a, u32 b, u32 c) {
  ws->u32_scr[0] = a; ws->u32_scr[1] = b; ws->u32_scr[2] = c;
  auto r = arena_mk_pooled(*ws->arena, NodeOp::OR, span<const u32>(ws->u32_scr, 3u),
                           ws->arena->sid_bool);
  if (!r.is_ok()) { ws->err = 1u; return NOP_NONE; }
  u32 ot = r.value_unchecked(); return nop_ensure_tid_cap(ws, ot + 1u) ? ot : NOP_NONE; }
static bool nop_ensure_cert_aux(NopWs *ws, u32 end_off) {
  if (end_off <= ws->cap_cert_aux) { return true; }
  u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                         &ws->cap_cert_aux, end_off, 1ULL);
  if (p == 0ULL) { return false; }
  ws->cert_aux = reinterpret_cast<u8 *>(p); return true; }
bool nop_cpcp_emit_bool_const(NopWs *ws, u32 tid, i32 unit_lit, bool is_true) {
  u32 concl = is_true ? tid : nop_mk_not_tid(ws, tid);
  if (concl == NOP_NONE) { ws->err = 1u; return false; }
  u32 n_bn = is_true ? 2u : 3u; u32 root = is_true ? 1u : 2u;
  u32 prog_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 prog_len = (8u + n_bn * 5u) * 4u;
  u32 tail_off = (prog_off + prog_len + 7u) & ~7u;
  u32 n_tmap = ((tid > concl) ? tid : concl) + 1u;
  u32 end_off = (tail_off + 16u + n_tmap * 4u + 7u) & ~7u;
  if (!nop_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *pp = ws->cert_aux + prog_off;
  write_u32_le(pp + 0ULL, 0x31505642u); write_u32_le(pp + 4ULL, 1u);
  write_u32_le(pp + 12ULL, n_bn);       write_u32_le(pp + 20ULL, root);
  write_u32_le(pp + 32ULL, 25u); write_u32_le(pp + 36ULL, 1u);
  write_u32_le(pp + 40ULL, is_true ? 1u : 0u);
  write_u32_le(pp + 52ULL, 26u); write_u32_le(pp + 56ULL, 1u);
  if (!is_true) {
    write_u32_le(pp + 72ULL, 26u); write_u32_le(pp + 76ULL, 1u); write_u32_le(pp + 80ULL, 1u); }
  u8 *tp = ws->cert_aux + tail_off;
  write_u32_le(tp + 4ULL, n_tmap);
  for (u32 i = 0u; i < n_tmap; i = i + 1u) {
    write_u32_le(tp + 16ULL + static_cast<u64>(i) * 4ULL, NOP_NONE); }
  write_u32_le(tp + 16ULL + static_cast<u64>(tid) * 4ULL, 0u);
  if (!is_true) { write_u32_le(tp + 16ULL + static_cast<u64>(concl) * 4ULL, 1u); }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = prog_off; ws->u32_scr[1] = prog_len;
  ws->unit4[0] = unit_lit;
  return nop_cpcp_push_step(ws, STEP_SUB_ART, concl, 0u, ws->u32_scr, 2u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 1u) && nop_add_clause(ws, ws->unit4, 1u); }
bool nop_cpcp_emit_refl_cc(NopWs *ws, u32 u_tid, u32 eq_tid, i32 pos_lit) {
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = 40u; u32 map_off = cc_off + cc_len;
  u32 end_off = (map_off + 4u + 7u) & ~7u;
  if (!nop_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, 1u);
  write_u32_le(cp + 28ULL, u_tid);      write_u32_le(ws->cert_aux + map_off, u_tid);
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = 1u; ws->unit4[0] = pos_lit;
  return nop_cpcp_push_step(ws, STEP_SUB_CC, eq_tid, 0u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 1u) && nop_add_clause(ws, ws->unit4, 1u); }
bool nop_cpcp_emit_dist2_pos(NopWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le) {
  u32 eq_tid = ws->bvars[lit_to_bv(le)].tid;
  u32 concl = nop_mk_or2_tid(ws, dist_tid, eq_tid);
  if (concl == NOP_NONE) { return false; }
  bool same = (a_tid == b_tid); u32 n_cc = same ? 1u : 2u; u32 neq = same ? 0u : 1u;
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * neq) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (!nop_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, neq);         write_u32_le(cp + 20ULL, same ? 0u : 1u);
  write_u32_le(cp + 28ULL, a_tid);      write_u32_le(mp + 0ULL, a_tid);
  if (!same) {
    write_u32_le(cp + 44ULL, b_tid);    write_u32_le(mp + 4ULL, b_tid);
    write_u32_le(cp + 60ULL, 1u); }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc; ws->unit4[0] = ld; ws->unit4[1] = le;
  return nop_cpcp_push_step(ws, STEP_SUB_CC, concl, 0u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 2u) && nop_add_clause(ws, ws->unit4, 2u); }
bool nop_cpcp_emit_dist2_neg(NopWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le) {
  TermArena *ar = ws->arena; u32 eq_tid = ws->bvars[lit_to_bv(le)].tid;
  u32 neq_tid = nop_mk_not_tid(ws, eq_tid); u32 ndist_tid = nop_mk_not_tid(ws, dist_tid);
  if (neq_tid == NOP_NONE || ndist_tid == NOP_NONE) { return false; }
  auto ir = arena_mk_binary(*ar, NodeOp::IMPLIES, dist_tid, neq_tid, ar->sid_bool);
  if (!ir.is_ok()) { ws->err = 1u; return false; }
  u32 imp_tid = ir.value_unchecked();
  if (!nop_ensure_tid_cap(ws, imp_tid + 2u)) { return false; }
  u32 nimp_tid = nop_mk_not_tid(ws, imp_tid);
  u32 cl_tid = (nimp_tid != NOP_NONE) ? nop_mk_or3_tid(ws, nimp_tid, ndist_tid, neq_tid) : NOP_NONE;
  u32 bv_imp = (cl_tid != NOP_NONE) ? nop_new_bvar(ws, imp_tid, NOP_NONE, NOP_NONE, BV_PURE)
                                    : NOP_NONE;
  if (bv_imp == NOP_NONE) { return false; }
  u32 s0 = ws->n_cpcp_steps;
  if (!nop_cpcp_push_step(ws, STEP_PUSH, dist_tid, 0u, nullptr, 0u)) { return false; }
  bool same = (a_tid == b_tid); u32 n_cc = same ? 1u : 2u; u32 neq = same ? 0u : 1u;
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * neq + 2u) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (!nop_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, neq);         write_u32_le(cp + 12ULL, 1u);
  write_u32_le(cp + 28ULL, a_tid);      write_u32_le(mp + 0ULL, a_tid);
  if (!same) {
    write_u32_le(cp + 44ULL, b_tid);    write_u32_le(mp + 4ULL, b_tid);
    write_u32_le(cp + 60ULL, 1u);       write_u32_le(cp + 68ULL, 1u); }
  ws->n_cert_aux = end_off; u32 s1 = ws->n_cpcp_steps;
  ws->u32_scr[0] = s0; ws->u32_scr[1] = cc_off; ws->u32_scr[2] = cc_len;
  ws->u32_scr[3] = map_off; ws->u32_scr[4] = n_cc;
  if (!nop_cpcp_push_step(ws, STEP_SUB_CC, neq_tid, 1u, ws->u32_scr, 4u)) { return false; }
  ws->u32_scr[0] = s1;
  if (!nop_cpcp_push_step(ws, STEP_POP, imp_tid, 1u, ws->u32_scr, 0u) ||
      !nop_cpcp_push_step(ws, 0x0044u, cl_tid, 0u, nullptr, 0u)) { return false; }
  i32 v_imp = bv_pos_lit(bv_imp);
  ws->unit4[0] = v_imp;
  if (!nop_cpcp_add_base_cl(ws, ws->unit4, 1u)) { return false; }
  ws->unit4[0] = -v_imp; ws->unit4[1] = -ld; ws->unit4[2] = -le;
  if (!nop_cpcp_add_base_cl(ws, ws->unit4, 3u)) { return false; }
  ws->unit4[0] = -ld; ws->unit4[1] = -le;
  return nop_add_clause(ws, ws->unit4, 2u); }
static bool nop_is_small_lfk_const(TermArena const *ar, u32 tid) {
  u32 nd_a0 = ar->nodes[tid].a0; u32 nd_a1 = ar->nodes[tid].a1;
  NodeOp op = node_op(ar->nodes[tid]);
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG) {
    if (nd_a1 == 0u) { return op == NodeOp::INT_POS; }
    if (nd_a1 != 1u) { return false; }
    u64 m = ar->lits[nd_a0];
    return !(op == NodeOp::INT_NEG && m == 0ULL) && m < 0x10000000000000ULL; }
  if (op == NodeOp::REAL_LIT) {
    if (nd_a1 == 0u) { return true; }
    if (nd_a1 != 3u) { return false; }
    u64 h = ar->lits[nd_a0]; u64 m = ar->lits[nd_a0 + 1u]; u64 d = ar->lits[nd_a0 + 2u];
    return (h == 2ULL || h == 3ULL) && m > 0ULL && m < 0x10000000000000ULL &&
           d > 0ULL && d < 0x04000000ULL; }
  return false; }
static u32 nop_collect_lfk_vmap(NopWs *ws, u32 root, u32 *vmap, u32 nv) {
  TermArena const *ar = ws->arena;
  if (ws->cap_dfs_scr < 64u) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, 64u, 4ULL);
    if (p == 0ULL) { return NOP_NONE; }
    ws->dfs_scr = reinterpret_cast<u32 *>(p); }
  ws->dfs_scr[0] = root; u32 sp = 1u; u32 steps = 0u;
  while (sp > 0u && steps < 4096u) {
    sp = sp - 1u; steps = steps + 1u; u32 u = ws->dfs_scr[sp];
    NodeOp op = node_op(ar->nodes[u]);
    if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
      if (!nop_is_small_lfk_const(ar, u)) { return NOP_NONE; }
      continue; }
    if (op == NodeOp::INT_ADD || op == NodeOp::REAL_ADD ||
        op == NodeOp::INT_SUB || op == NodeOp::REAL_SUB ||
        op == NodeOp::INT_NEG_OP || op == NodeOp::REAL_NEG_OP || op == NodeOp::TO_REAL) {
      u32 nc = nop_nch(ar, u);
      if (sp + nc > ws->cap_dfs_scr) {
        u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                               &ws->cap_dfs_scr, sp + nc + 16u, 4ULL);
        if (p == 0ULL) { return NOP_NONE; }
        ws->dfs_scr = reinterpret_cast<u32 *>(p); }
      for (u32 k = 0u; k < nc; k = k + 1u) { ws->dfs_scr[sp] = nop_ch(ar, u, k); sp = sp + 1u; }
      continue; }
    if (op == NodeOp::INT_MUL || op == NodeOp::REAL_MUL) {
      if (nop_nch(ar, u) != 2u) { return NOP_NONE; }
      u32 c0 = nop_ch(ar, u, 0u); u32 c1 = nop_ch(ar, u, 1u);
      bool s0 = nop_is_small_lfk_const(ar, c0); bool s1 = nop_is_small_lfk_const(ar, c1);
      if (!s0 && !s1) { return NOP_NONE; }
      if (sp + 2u > ws->cap_dfs_scr) {
        u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                               &ws->cap_dfs_scr, sp + 16u, 4ULL);
        if (p == 0ULL) { return NOP_NONE; }
        ws->dfs_scr = reinterpret_cast<u32 *>(p); }
      if (!s0) { ws->dfs_scr[sp] = c0; sp = sp + 1u; }
      if (!s1) { ws->dfs_scr[sp] = c1; sp = sp + 1u; }
      continue; }
    if (op == NodeOp::REAL_DIV || op == NodeOp::PURIFY) { return NOP_NONE; }
    bool found = false;
    for (u32 i = 0u; i < nv; i = i + 1u) { if (vmap[i] == u) { found = true; break; } }
    if (!found) {
      if (nv >= 60u) { return NOP_NONE; }
      vmap[nv] = u; nv = nv + 1u; } }
  return (sp == 0u) ? nv : NOP_NONE; }
bool nop_cpcp_emit_const_lfk(NopWs *ws, u32 tid, i32 unit_lit, bool ok) {
  TermArena const *ar = ws->arena;
  u32 lhs = ar->nodes[tid].a0; u32 rhs = ar->nodes[tid].a1;
  NodeOp op = node_op(ar->nodes[tid]); ArityCode ac = node_arity(ar->nodes[tid]);
  if (ac != ArityCode::INLINE2) { return false; }
  bool is_eq = (op == NodeOp::EQ);
  if (is_eq && ok) { return false; }
  bool is_strict = (op == NodeOp::INT_LT || op == NodeOp::REAL_LT ||
                    op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
  u32 asort = (ar->nodes[lhs].sort_id == ar->sid_real) ? 1u : 0u;
  u32 nv = 0u;
  if (lhs == rhs) {
    ws->u32_scr[0] = lhs; nv = 1u;
  } else {
    nv = nop_collect_lfk_vmap(ws, lhs, ws->u32_scr, 0u);
    if (nv == NOP_NONE) { return false; }
    nv = nop_collect_lfk_vmap(ws, rhs, ws->u32_scr, nv);
    if (nv == NOP_NONE) { return false; } }
  if (sundance_lira_unpack_rat_limbs(ws->ctx_h, &ws->acc_c, ws->limb_scr,
                                     ws->limb_scr + 256u, 256u, ws->rat_meta3) == 0u) {
    return false; }
  u32 c_neg = ws->rat_meta3[0]; u32 nn = ws->rat_meta3[1]; u32 dn = ws->rat_meta3[2];
  if (nn > 1u || dn != 1u) { return false; }
  u64 mag = (nn == 0u) ? 0ULL : ws->limb_scr[0];
  if (mag >= 0x10000000000000ULL || ws->limb_scr[256u] >= 0x04000000ULL) { return false; }
  u32 concl = ok ? tid : nop_mk_not_tid(ws, tid);
  if (concl == NOP_NONE) { return false; }
  u64 h0_kind = is_eq ? 2ULL : (ok ? (is_strict ? 0ULL : 1ULL) : (is_strict ? 1ULL : 0ULL));
  bool single_zero = (!is_eq && mag == 0ULL && h0_kind == 1ULL);
  if (!single_zero && mag == 0ULL) { return false; }
  u32 n_vars = 1u + nv; u32 n_hyps = single_zero ? 1u : 2u; u64 tot_t = single_zero ? 0ULL : 2ULL;
  u32 lp_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 lp_len = static_cast<u32>((2ULL + static_cast<u64>(n_hyps) + 2ULL * tot_t) * 8ULL);
  u32 lc_off = lp_off + lp_len; u32 lc_len = (2u + n_hyps) * 8u;
  u32 vm_off = (lc_off + lc_len + 7u) & ~7u;
  u32 end_off = (vm_off + (n_vars + 1u) * 4u + 7u) & ~7u;
  if (!nop_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *lp = ws->cert_aux + lp_off;
  write_u64_le(lp + 0ULL, 0x314B464CULL | (static_cast<u64>(n_vars) << 32ULL));
  write_u64_le(lp + 8ULL, static_cast<u64>(n_hyps) | (tot_t << 32ULL));
  u64 pos = 16ULL;
  if (single_zero) {
    write_u64_le(lp + pos, 1ULL);
  } else {
    i64 c0_val = (is_eq && c_neg != 0u) ? -static_cast<i64>(mag) : static_cast<i64>(mag);
    write_u64_le(lp + pos, h0_kind | (1ULL << 8ULL));
    write_u64_le(lp + pos + 8ULL, 0ULL);
    write_u64_le(lp + pos + 16ULL, static_cast<u64>(c0_val));
    pos = pos + 24ULL;
    write_u64_le(lp + pos, 1ULL | (1ULL << 8ULL));
    write_u64_le(lp + pos + 8ULL, 0ULL);
    write_u64_le(lp + pos + 16ULL, static_cast<u64>(-static_cast<i64>(mag))); }
  u8 *lc = ws->cert_aux + lc_off;
  write_u64_le(lc + 0ULL, static_cast<u64>(n_hyps) | (1ULL << 32ULL));
  write_u64_le(lc + 8ULL, 0ULL);
  i64 w0 = (is_eq && c_neg != 0u) ? -1LL : 1LL;
  write_u64_le(lc + 16ULL, static_cast<u64>(w0));
  if (!single_zero) { write_u64_le(lc + 24ULL, 1ULL); }
  u8 *vm = ws->cert_aux + vm_off;
  write_u32_le(vm + 0ULL, asort); write_u32_le(vm + 4ULL, 0u);
  for (u32 i = 0u; i < nv; i = i + 1u) {
    write_u32_le(vm + static_cast<u64>(2u + i) * 4ULL, ws->u32_scr[i]); }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = lp_off; ws->u32_scr[1] = lp_len;
  ws->u32_scr[2] = lc_off;  ws->u32_scr[3] = lc_len; ws->unit4[0] = unit_lit;
  return nop_cpcp_push_step(ws, STEP_SUB_LFK, concl, 0u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 1u) && nop_add_clause(ws, ws->unit4, 1u); }
i32 nop_cpcp_pos_lit(NopWs *ws, u32 tid) {
  if (!nop_ensure_tid_cap(ws, tid + 1u)) { return 0; }
  i32 l = ws->tid_to_lit[tid];
  if (l >= 0) { return l; }
  if (ws->not_alias_bv[tid] != NOP_NONE) { return bv_pos_lit(ws->not_alias_bv[tid]); }
  TermArena *ar = ws->arena; u32 inner = ws->bvars[lit_to_bv(l)].tid;
  auto f1r = arena_mk_binary(*ar, NodeOp::IMPLIES, inner, inner, ar->sid_bool);
  auto f2r = arena_mk_binary(*ar, NodeOp::IMPLIES, tid, tid, ar->sid_bool);
  if (!f1r.is_ok() || !f2r.is_ok()) { ws->err = 1u; return 0; }
  u32 f1 = f1r.value_unchecked(); u32 f2 = f2r.value_unchecked();
  u32 nf1 = nop_mk_not_tid(ws, f1); u32 nf2 = nop_mk_not_tid(ws, f2);
  u32 nnt = nop_mk_not_tid(ws, tid);
  u32 bv_f1 = nop_new_bvar(ws, f1, NOP_NONE, NOP_NONE, BV_PURE);
  u32 bv_f2 = nop_new_bvar(ws, f2, NOP_NONE, NOP_NONE, BV_PURE);
  u32 bv_nt = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
  if (nf1 == NOP_NONE || nf2 == NOP_NONE || nnt == NOP_NONE ||
      bv_f1 == NOP_NONE || bv_f2 == NOP_NONE || bv_nt == NOP_NONE) { return 0; }
  ws->not_alias_bv[tid] = bv_nt; i32 vf1 = bv_pos_lit(bv_f1); i32 vf2 = bv_pos_lit(bv_f2);
  i32 vnt = bv_pos_lit(bv_nt); i32 vin = -l;
  if (!nop_cpcp_cl2(ws, 0x0045u, nop_mk_or2_tid(ws, f1, inner), vf1, vin) ||
      !nop_cpcp_cl2(ws, 0x0046u, nop_mk_or2_tid(ws, f1, tid), vf1, -vin) ||
      !nop_cpcp_cl3(ws, 0x0044u, nop_mk_or3_tid(ws, nf1, tid, inner), -vf1, vnt, vin) ||
      !nop_cpcp_cl2(ws, 0x0045u, nop_mk_or2_tid(ws, f2, tid), vf2, vnt) ||
      !nop_cpcp_cl2(ws, 0x0046u, nop_mk_or2_tid(ws, f2, nnt), vf2, -vnt) ||
      !nop_cpcp_cl3(ws, 0x0044u, nop_mk_or3_tid(ws, nf2, nnt, tid), -vf2, -vnt, -vin)) { return 0; }
  return (ws->err == 0u) ? vnt : 0; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_trans_a "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_supported_node(TermArena const *ar, u32 tid) {
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd); ArityCode ac = node_arity(nd);
  if (nd.sort_id >= ar->n_sorts) { return false; }
  u32 sk = ar->sorts[nd.sort_id].kind;
  if (sk != static_cast<u32>(SortKind::BOOL) && sk != static_cast<u32>(SortKind::INT) &&
      sk != static_cast<u32>(SortKind::REAL) && sk != static_cast<u32>(SortKind::ARRAY) &&
      sk != static_cast<u32>(SortKind::USORT) && sk != static_cast<u32>(SortKind::DT)) {
    return false; }
  if (op == NodeOp::SYM_REF) {
    if (ac != ArityCode::SYM_REF || nd.a0 >= ar->n_syms) { return false; }
    SymKind yk = sym_kind(ar->syms[nd.a0]);
    return yk == SymKind::FUN || yk == SymKind::VAR ||
           (yk == SymKind::CTOR && sym_arity(ar->syms[nd.a0]) == 0u); }
  if (op == NodeOp::SYM_APP) {
    if (ac != ArityCode::SYM_APP || nd.a0 > ar->n_pool || nd.a1 > ar->n_pool - nd.a0 ||
        nd.a1 < 2u) { return false; }
    u32 sy = ar->pool[nd.a0];
    if (sy >= ar->n_syms) { return false; }
    SymKind yk = sym_kind(ar->syms[sy]);
    return (yk == SymKind::FUN || yk == SymKind::CTOR || yk == SymKind::SEL) &&
           sym_arity(ar->syms[sy]) == nd.a1 - 1u; }
  if (op == NodeOp::DT_TESTER) {
    return ac == ArityCode::INLINE2 && nd.a0 < ar->n_syms &&
           sym_kind(ar->syms[nd.a0]) == SymKind::CTOR && nd.a1 < tid; }
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) { return ac == ArityCode::INLINE0; }
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
    return ac == ArityCode::LITERAL; }
  if (op == NodeOp::NOT || op == NodeOp::PURIFY || op == NodeOp::TO_REAL ||
      op == NodeOp::INT_NEG_OP || op == NodeOp::REAL_NEG_OP ||
      op == NodeOp::INT_ABS || op == NodeOp::REAL_ABS || op == NodeOp::ARRAY_CONST) {
    return ac == ArityCode::INLINE1; }
  if (op == NodeOp::XOR || op == NodeOp::IMPLIES || op == NodeOp::EQ ||
      op == NodeOp::REAL_DIV || op == NodeOp::ARRAY_SELECT || op == NodeOp::ARRAY_DEQ_DIFF ||
      op == NodeOp::INT_LE || op == NodeOp::INT_LT || op == NodeOp::INT_GE ||
      op == NodeOp::INT_GT || op == NodeOp::REAL_LE || op == NodeOp::REAL_LT ||
      op == NodeOp::REAL_GE || op == NodeOp::REAL_GT) { return ac == ArityCode::INLINE2; }
  if (op == NodeOp::ITE || op == NodeOp::ARRAY_STORE) {
    return ac == ArityCode::POOLED && nd.a1 == 3u && nd.a0 + 3u <= ar->n_pool; }
  if (op == NodeOp::FORALL || op == NodeOp::EXISTS) {
    if (ac != ArityCode::POOLED || nd.a1 < 2u || nd.a1 > 73u ||
        nd.a0 + nd.a1 > ar->n_pool) { return false; }
    for (u32 k = 0u; k + 1u < nd.a1; k = k + 1u) {
      u32 vt = ar->pool[nd.a0 + k];
      if (vt >= tid || node_op(ar->nodes[vt]) != NodeOp::SYM_REF ||
          sym_kind(ar->syms[ar->nodes[vt].a0]) != SymKind::VAR) { return false; } }
    return ar->pool[nd.a0 + nd.a1 - 1u] < tid; }
  if (op == NodeOp::AND || op == NodeOp::OR || op == NodeOp::DISTINCT ||
      op == NodeOp::INT_ADD || op == NodeOp::INT_SUB || op == NodeOp::INT_MUL ||
      op == NodeOp::REAL_ADD || op == NodeOp::REAL_SUB || op == NodeOp::REAL_MUL) {
    u32 nc = nop_nch(ar, tid);
    return (ac == ArityCode::INLINE2 || (ac == ArityCode::POOLED && nd.a0 + nd.a1 <= ar->n_pool))
           && nc >= 1u; }
  return false; }
bool nop_can_support_arena(NopWs *ws) {
  TermArena const *ar = ws->arena;
  if (ar->n_lemmas != 0u || ar->n_nodes == 0u || !nop_ensure_tid_cap(ws, ar->n_nodes + 1u)) {
    return false; }
  for (u32 s = 0u; s < ar->n_sorts; s = s + 1u) {
    u32 sk = ar->sorts[s].kind;
    if (sk != static_cast<u32>(SortKind::BOOL) && sk != static_cast<u32>(SortKind::INT) &&
        sk != static_cast<u32>(SortKind::REAL) && sk != static_cast<u32>(SortKind::ARRAY) &&
        sk != static_cast<u32>(SortKind::USORT) && sk != static_cast<u32>(SortKind::DT)) {
      return false; } }
  for (u32 i = 0u; i < ar->n_nodes; i = i + 1u) { ws->vis_scr[i] = 0u; }
  u32 sp = 0u;
  for (u32 a = 0u; a < ar->n_asserts; a = a + 1u) {
    u32 root = ar->asserts[a];
    if (root >= ar->n_nodes) { return false; }
    if (ws->vis_scr[root] == 0u) {
      ws->vis_scr[root] = 1u;
      if (sp >= ws->cap_dfs_scr) {
        u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                               &ws->cap_dfs_scr, sp + 16u, 4ULL);
        if (p == 0ULL) { return false; }
        ws->dfs_scr = reinterpret_cast<u32 *>(p); }
      ws->dfs_scr[sp] = root; sp = sp + 1u; } }
  while (sp > 0u) {
    sp = sp - 1u; u32 cur = ws->dfs_scr[sp];
    if (!nop_supported_node(ar, cur)) { return false; }
    u32 nc = nop_nch(ar, cur);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = nop_ch(ar, cur, k);
      if (ch >= cur) { return false; }
      if (ws->vis_scr[ch] == 0u) {
        ws->vis_scr[ch] = 1u;
        if (sp >= ws->cap_dfs_scr) {
          u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                                 &ws->cap_dfs_scr, sp + 16u, 4ULL);
          if (p == 0ULL) { return false; }
          ws->dfs_scr = reinterpret_cast<u32 *>(p); }
        ws->dfs_scr[sp] = ch; sp = sp + 1u; } } }
  return true; }
u32 nop_scan_qbody_flags(NopWs *ws, u32 root_tid) {
  TermArena const *ar = ws->arena;
  if (!nop_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return 3u; }
  for (u32 i = 0u; i <= root_tid; i = i + 1u) { ws->vis_scr[i] = 0u; }
  if (ws->cap_dfs_scr < 16u) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, 64u, 4ULL);
    if (p == 0ULL) { return 3u; }
    ws->dfs_scr = reinterpret_cast<u32 *>(p); }
  ws->dfs_scr[0] = root_tid; ws->vis_scr[root_tid] = 1u; u32 sp = 1u; u32 fl = 0u;
  while (sp > 0u) {
    sp = sp - 1u; u32 u = ws->dfs_scr[sp]; NodeOp op = node_op(ar->nodes[u]);
    if (op == NodeOp::FORALL || op == NodeOp::EXISTS) { fl = fl | 1u; }
    u32 nc = nop_nch(ar, u);
    if (sp + nc > ws->cap_dfs_scr) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                             &ws->cap_dfs_scr, sp + nc + 16u, 4ULL);
      if (p == 0ULL) { return 3u; }
      ws->dfs_scr = reinterpret_cast<u32 *>(p); }
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = nop_ch(ar, u, k); NodeRec const &cn = ar->nodes[ch];
      if (node_op(cn) == NodeOp::SYM_REF && sym_kind(ar->syms[cn.a0]) == SymKind::VAR &&
          cn.sort_id != ar->sid_bool && op != NodeOp::SYM_APP) { fl = fl | 2u; }
      if (ws->vis_scr[ch] == 0u) { ws->vis_scr[ch] = 1u; ws->dfs_scr[sp] = ch; sp = sp + 1u; } } }
  return fl; }
bool nop_term_is_closed(NopWs *ws, u32 root_tid) {
  TermArena const *ar = ws->arena;
  if (root_tid >= ar->n_nodes || !nop_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
  for (u32 i = 0u; i <= root_tid; i = i + 1u) { ws->vis_scr[i] = 0u; }
  ws->dfs_scr[0] = root_tid; ws->vis_scr[root_tid] = 1u; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 u = ws->dfs_scr[sp]; NodeRec const &nd = ar->nodes[u];
    NodeOp op = node_op(nd);
    if (op == NodeOp::SYM_REF && sym_kind(ar->syms[nd.a0]) == SymKind::VAR) { return false; }
    if (op == NodeOp::FORALL || op == NodeOp::EXISTS) { return false; }
    u32 nc = nop_nch(ar, u);
    if (sp + nc > ws->cap_dfs_scr) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                             &ws->cap_dfs_scr, sp + nc + 16u, 4ULL);
      if (p == 0ULL) { return false; }
      ws->dfs_scr = reinterpret_cast<u32 *>(p); }
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = nop_ch(ar, u, k);
      if (ws->vis_scr[ch] == 0u) { ws->vis_scr[ch] = 1u; ws->dfs_scr[sp] = ch; sp = sp + 1u; } } }
  return true; }
static bool nop_pin_const_bvar(NopWs *ws, u32 tid, u32 bv, bool ok) {
  if (bv == NOP_NONE) { return false; }
  i32 ul = ok ? bv_pos_lit(bv) : bv_neg_lit(bv);
  ws->unit4[0] = ul;
  if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->unit4, 1u); }
  u32 nd_a0 = ws->arena->nodes[tid].a0; u32 nd_a1 = ws->arena->nodes[tid].a1;
  NodeOp op = node_op(ws->arena->nodes[tid]); ArityCode ac = node_arity(ws->arena->nodes[tid]);
  if (ok && op == NodeOp::EQ && ac == ArityCode::INLINE2 && nd_a0 == nd_a1) {
    return nop_cpcp_emit_refl_cc(ws, nd_a0, tid, ul); }
  if (nop_cpcp_emit_const_lfk(ws, tid, ul, ok)) { return true; }
  return nop_add_clause(ws, ws->unit4, 1u); }
u32 nop_mk_cmp_bvar(NopWs *ws, u32 tid, u32 lhs, u32 rhs, bool strict) {
  if (ws->aff_ready[lhs] == 0u || ws->aff_ready[rhs] == 0u) { return NOP_NONE; }
  nop_acc_reset(ws);
  if (!nop_acc_add_aff(ws, lhs, &ws->rat_one) ||
      !nop_acc_add_aff(ws, rhs, &ws->rat_neg1)) { return NOP_NONE; }
  if (ws->acc_len == 0u) {
    bool neg = (bi_is_neg(ws->pool, ws->acc_c.num) != 0ULL);
    bool ok = strict ? neg : (neg || ws->acc_c.num == BI_ZERO);
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    return nop_pin_const_bvar(ws, tid, bv, ok) ? bv : NOP_NONE; }
  u32 hp = nop_acc_commit_hyp(ws, strict ? HYP_LT : HYP_LE, 0, tid); nop_acc_reset(ws);
  if (!nop_acc_add_aff(ws, rhs, &ws->rat_one) ||
      !nop_acc_add_aff(ws, lhs, &ws->rat_neg1)) { return NOP_NONE; }
  u32 hn = nop_acc_commit_hyp(ws, strict ? HYP_LE : HYP_LT, 0, tid);
  return (hp == NOP_NONE || hn == NOP_NONE)
           ? NOP_NONE : nop_new_bvar(ws, tid, hp, hn, BV_ARITH); }
i32 nop_trans_bin_bool(NopWs *ws, u32 tid, NodeOp op) {
  TermArena *ar = ws->arena; u32 p = nop_ch(ar, tid, 0u); u32 q = nop_ch(ar, tid, 1u);
  i32 lp = ws->tid_to_lit[p]; i32 lq = ws->tid_to_lit[q];
  i32 pp = nop_cpcp_pos_lit(ws, p); i32 pq = nop_cpcp_pos_lit(ws, q);
  if (lp == 0 || lq == 0 || pp == 0 || pq == 0) { return 0; }
  u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
  u32 nf = nop_mk_not_tid(ws, tid); u32 np = nop_mk_not_tid(ws, p); u32 nq = nop_mk_not_tid(ws, q);
  if (bv == NOP_NONE || nf == NOP_NONE || np == NOP_NONE || nq == NOP_NONE) { return 0; }
  i32 v = bv_pos_lit(bv);
  if (op == NodeOp::IMPLIES) {
    if (!nop_cpcp_cl3(ws, 0x0044u, nop_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
        !nop_cpcp_cl2(ws, 0x0045u, nop_mk_or2_tid(ws, tid, p), v, lp) ||
        !nop_cpcp_cl2(ws, 0x0046u, nop_mk_or2_tid(ws, tid, nq), v, -pq)) { return 0; }
  } else if (op == NodeOp::EQ) {
    if (!nop_cpcp_cl3(ws, 0x0047u, nop_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
        !nop_cpcp_cl3(ws, 0x0048u, nop_mk_or3_tid(ws, nf, p, nq), -v, lp, -pq) ||
        !nop_cpcp_cl3(ws, 0x0049u, nop_mk_or3_tid(ws, tid, p, q), v, lp, lq) ||
        !nop_cpcp_cl3(ws, 0x004Au, nop_mk_or3_tid(ws, tid, np, nq), v, -pp, -pq)) { return 0; }
  } else if (op == NodeOp::XOR) {
    if (!nop_cpcp_cl3(ws, 0x004Bu, nop_mk_or3_tid(ws, nf, p, q), -v, lp, lq) ||
        !nop_cpcp_cl3(ws, 0x004Cu, nop_mk_or3_tid(ws, nf, np, nq), -v, -pp, -pq) ||
        !nop_cpcp_cl3(ws, 0x004Du, nop_mk_or3_tid(ws, tid, np, q), v, -pp, lq) ||
        !nop_cpcp_cl3(ws, 0x004Eu, nop_mk_or3_tid(ws, tid, p, nq), v, lp, -pq)) { return 0; }
  } else {
    u32 e = nop_ch(ar, tid, 2u); i32 le = ws->tid_to_lit[e]; i32 pe = nop_cpcp_pos_lit(ws, e);
    u32 ne = nop_mk_not_tid(ws, e);
    if (le == 0 || pe == 0 || ne == NOP_NONE ||
        !nop_cpcp_cl3(ws, 0x004Fu, nop_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
        !nop_cpcp_cl3(ws, 0x0050u, nop_mk_or3_tid(ws, nf, p, e), -v, lp, le) ||
        !nop_cpcp_cl3(ws, 0x0051u, nop_mk_or3_tid(ws, nf, q, e), -v, lq, le) ||
        !nop_cpcp_cl3(ws, 0x0052u, nop_mk_or3_tid(ws, tid, np, nq), v, -pp, -pq) ||
        !nop_cpcp_cl3(ws, 0x0053u, nop_mk_or3_tid(ws, tid, p, ne), v, lp, -pe) ||
        !nop_cpcp_cl3(ws, 0x0054u, nop_mk_or3_tid(ws, tid, nq, ne), v, -pq, -pe)) { return 0; } }
  ws->tid_to_lit[tid] = v; return (ws->err == 0u) ? v : 0; }
i32 nop_intern_eq_ready(NopWs *ws, u32 u_tid, u32 v_tid) {
  TermArena *ar = ws->arena;
  if (u_tid >= ar->n_nodes || v_tid >= ar->n_nodes ||
      ar->nodes[u_tid].sort_id != ar->nodes[v_tid].sort_id) { ws->err = 1u; return 0; }
  auto er = arena_mk_binary(*ar, NodeOp::EQ, u_tid, v_tid, ar->sid_bool);
  if (!er.is_ok()) { ws->err = 1u; return 0; }
  u32 eq_tid = er.value_unchecked();
  if (!nop_ensure_tid_cap(ws, eq_tid + 1u)) { return 0; }
  if (ws->tid_to_lit[eq_tid] != 0) { return ws->tid_to_lit[eq_tid]; }
  u32 csid = ar->nodes[u_tid].sort_id; u32 csk = ar->sorts[csid].kind;
  if (csid == ar->sid_bool) {
    i32 r = nop_trans_bin_bool(ws, eq_tid, NodeOp::EQ);
    if (r != 0) { ws->tr_done[eq_tid] = 1u; }
    return r; }
  u32 bv = NOP_NONE;
  if (is_arith_sid(ar, csid)) {
    if (ws->aff_ready[u_tid] == 0u || ws->aff_ready[v_tid] == 0u) { return 0; }
    nop_acc_reset(ws);
    if (!nop_acc_add_aff(ws, u_tid, &ws->rat_one) ||
        !nop_acc_add_aff(ws, v_tid, &ws->rat_neg1)) { return 0; }
    if (ws->acc_len == 0u) {
      bv = nop_new_bvar(ws, eq_tid, NOP_NONE, NOP_NONE, BV_PURE);
      if (!nop_pin_const_bvar(ws, eq_tid, bv, ws->acc_c.num == BI_ZERO)) { return 0; }
    } else {
      u32 hp = nop_acc_commit_hyp(ws, HYP_EQ, 0, eq_tid);
      if (hp == NOP_NONE) { return 0; }
      bv = nop_new_bvar(ws, eq_tid, hp, NOP_NONE, BV_ARITH); }
  } else {
    bv = nop_new_bvar(ws, eq_tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (u_tid == v_tid && !nop_pin_const_bvar(ws, eq_tid, bv, true)) { return 0; } }
  if (bv == NOP_NONE) { return 0; }
  if (ws->n_eqs >= ws->cap_eqs) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->eq_recs),
                           &ws->cap_eqs, ws->n_eqs + 1u, sizeof(NopEqRec));
    if (p == 0ULL) { return 0; }
    ws->eq_recs = reinterpret_cast<NopEqRec *>(p); }
  ws->eq_recs[ws->n_eqs].lhs_tid = u_tid; ws->eq_recs[ws->n_eqs].rhs_tid = v_tid;
  ws->eq_recs[ws->n_eqs].bv = bv; ws->eq_recs[ws->n_eqs].sort_kind = csk;
  ws->n_eqs = ws->n_eqs + 1u;
  i32 l = bv_pos_lit(bv); ws->tid_to_lit[eq_tid] = l; ws->tr_done[eq_tid] = 1u; return l; }
bool nop_reg_app_or_arr(NopWs *ws, u32 tid) {
  TermArena const *ar = ws->arena; NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (op == NodeOp::SYM_APP) {
    if (ws->n_apps >= ws->cap_apps) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->uf_apps),
                             &ws->cap_apps, ws->n_apps + 1u, sizeof(NopAppRec));
      if (p == 0ULL) { return false; }
      ws->uf_apps = reinterpret_cast<NopAppRec *>(p); }
    if (ws->n_apps >= ws->cap_app_next) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->app_next),
                             &ws->cap_app_next, ws->n_apps + 1u, 4ULL);
      if (p == 0ULL) { return false; }
      ws->app_next = reinterpret_cast<u32 *>(p); }
    u32 idx = ws->n_apps; u32 sy = ar->pool[nd.a0];
    ws->uf_apps[idx].tid = tid; ws->uf_apps[idx].sym_id = sy;
    ws->uf_apps[idx].arg_off = nd.a0 + 1u; ws->uf_apps[idx].n_args = nd.a1 - 1u;
    if (ws->sym_app_head != nullptr && sy < ws->n_sym_map) {
      ws->app_next[idx] = ws->sym_app_head[sy]; ws->sym_app_head[sy] = idx;
    } else { ws->app_next[idx] = NOP_NONE; }
    ws->n_apps = idx + 1u; } else if (op == NodeOp::ARRAY_SELECT) {
    if (ws->n_sels >= ws->cap_sels) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->arr_sels),
                             &ws->cap_sels, ws->n_sels + 1u, sizeof(NopSelRec));
      if (p == 0ULL) { return false; }
      ws->arr_sels = reinterpret_cast<NopSelRec *>(p); }
    ws->arr_sels[ws->n_sels].sel_tid = tid; ws->arr_sels[ws->n_sels].arr_tid = nd.a0;
    ws->arr_sels[ws->n_sels].idx_tid = nd.a1;
    ws->arr_sels[ws->n_sels].arr_sort = ar->nodes[nd.a0].sort_id; ws->n_sels = ws->n_sels + 1u;
  } else if (op == NodeOp::ARRAY_STORE) {
    if (ws->n_stos >= ws->cap_stos) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->arr_stos),
                             &ws->cap_stos, ws->n_stos + 1u, sizeof(NopStoRec));
      if (p == 0ULL) { return false; }
      ws->arr_stos = reinterpret_cast<NopStoRec *>(p); }
    ws->arr_stos[ws->n_stos].sto_tid = tid; ws->arr_stos[ws->n_stos].base_tid = ar->pool[nd.a0];
    ws->arr_stos[ws->n_stos].idx_tid = ar->pool[nd.a0 + 1u];
    ws->arr_stos[ws->n_stos].val_tid = ar->pool[nd.a0 + 2u];
    ws->arr_stos[ws->n_stos].arr_sort = nd.sort_id; ws->arr_stos[ws->n_stos].pad = 0u;
    ws->n_stos = ws->n_stos + 1u; } else if (op == NodeOp::ARRAY_CONST) {
    if (ws->n_cons >= ws->cap_cons) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->arr_cons),
                             &ws->cap_cons, ws->n_cons + 1u, sizeof(NopConRec));
      if (p == 0ULL) { return false; }
      ws->arr_cons = reinterpret_cast<NopConRec *>(p); }
    ws->arr_cons[ws->n_cons].con_tid = tid; ws->arr_cons[ws->n_cons].val_tid = nd.a0;
    ws->arr_cons[ws->n_cons].arr_sort = nd.sort_id; ws->arr_cons[ws->n_cons].pad = 0u;
    ws->n_cons = ws->n_cons + 1u; }
  return true; }
bool nop_link_ite_ready(NopWs *ws, u32 tid, u32 c, u32 t, u32 e) {
  i32 pc = nop_cpcp_pos_lit(ws, c);
  i32 eqt = nop_intern_eq_ready(ws, tid, t); i32 eqe = nop_intern_eq_ready(ws, tid, e);
  if (pc == 0 || eqt <= 0 || eqe <= 0) { return false; }
  ws->unit4[0] = -pc; ws->unit4[1] = eqt;
  if (!nop_add_clause(ws, ws->unit4, 2u)) { return false; }
  ws->unit4[0] = pc; ws->unit4[1] = eqe; return nop_add_clause(ws, ws->unit4, 2u); }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_trans_b "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_supported_node(TermArena const *ar, u32 tid);
i32  nop_trans_bin_bool(NopWs *ws, u32 tid, NodeOp op);
bool nop_reg_app_or_arr(NopWs *ws, u32 tid);
bool nop_link_ite_ready(NopWs *ws, u32 tid, u32 c, u32 t, u32 e);
static bool nop_reg_dt_term(NopWs *ws, u32 tid) {
  if (ws->n_dt_terms >= ws->cap_dt_terms) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_terms),
                           &ws->cap_dt_terms, ws->n_dt_terms + 1u, 4ULL);
    if (p == 0ULL) { return false; }
    ws->dt_terms = reinterpret_cast<u32 *>(p); }
  ws->dt_terms[ws->n_dt_terms] = tid; ws->n_dt_terms = ws->n_dt_terms + 1u; return true; }
static bool nop_reg_dt_tester(NopWs *ws, u32 tid, u32 csym, u32 scrut, u32 bv) {
  if (ws->n_dt_tests >= ws->cap_dt_tests) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_tests),
                           &ws->cap_dt_tests, ws->n_dt_tests + 1u, sizeof(NopDtTestRec));
    if (p == 0ULL) { return false; }
    ws->dt_tests = reinterpret_cast<NopDtTestRec *>(p); }
  u32 idx = ws->n_dt_tests; ws->dt_tests[idx].tid = tid; ws->dt_tests[idx].csym = csym;
  ws->dt_tests[idx].scrut_tid = scrut; ws->dt_tests[idx].bv = bv;
  ws->n_dt_tests = idx + 1u; return true; }
static bool nop_trans_arith_one(NopWs *ws, u32 tid) {
  TermArena *ar = ws->arena;
  u32 nd_a0 = ar->nodes[tid].a0; u32 nd_sid = ar->nodes[tid].sort_id;
  NodeOp op = node_op(ar->nodes[tid]);
  u32 is_int = (nd_sid == ar->sid_int) ? 1u : 0u;
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
    if (!nop_decode_lit_br(ws, tid, &ws->br1)) { return false; }
    nop_acc_reset(ws); br_copy(&ws->acc_c, &ws->br1); return nop_emit_aff_from_acc(ws, tid); }
  if (op == NodeOp::SYM_REF) {
    if (sym_kind(ar->syms[nd_a0]) != SymKind::FUN || nd_a0 >= ws->n_sym_map) { return false; }
    u32 lv = ws->sym_to_lvar[nd_a0];
    if (lv == NOP_NONE) {
      lv = nop_mk_lvar(ws, tid, is_int, 1u);
      if (lv == NOP_NONE) { return false; }
      ws->sym_to_lvar[nd_a0] = lv; }
    return nop_emit_var_aff(ws, tid, lv); }
  if (op == NodeOp::SYM_APP || op == NodeOp::ARRAY_SELECT || op == NodeOp::ARRAY_DEQ_DIFF) {
    if (!nop_reg_app_or_arr(ws, tid)) { return false; }
    u32 lv = nop_mk_lvar(ws, tid, is_int, 1u);
    return (lv != NOP_NONE) && nop_emit_var_aff(ws, tid, lv); }
  if (op == NodeOp::PURIFY || op == NodeOp::TO_REAL) {
    u32 c0 = nop_ch(ar, tid, 0u); nop_acc_reset(ws);
    return ws->aff_ready[c0] != 0u && nop_acc_add_aff(ws, c0, &ws->rat_one) &&
           nop_emit_aff_from_acc(ws, tid); }
  if (op == NodeOp::INT_NEG_OP || op == NodeOp::REAL_NEG_OP) {
    u32 c0 = nop_ch(ar, tid, 0u); nop_acc_reset(ws);
    return ws->aff_ready[c0] != 0u && nop_acc_add_aff(ws, c0, &ws->rat_neg1) &&
           nop_emit_aff_from_acc(ws, tid); }
  if (op == NodeOp::ITE) {
    u32 lv = nop_mk_lvar(ws, tid, is_int, 1u);
    if (lv == NOP_NONE || !nop_emit_var_aff(ws, tid, lv)) { return false; }
    ws->tr_done[tid] = 1u;
    return nop_link_ite_ready(ws, tid, nop_ch(ar, tid, 0u),
                              nop_ch(ar, tid, 1u), nop_ch(ar, tid, 2u)); }
  if (op == NodeOp::INT_ABS || op == NodeOp::REAL_ABS) {
    u32 c0 = nop_ch(ar, tid, 0u);
    auto zr = is_int ? arena_mk_int_u64(*ar, 0ULL, false)
                     : arena_mk_real_lit(*ar, false, 0ULL, 1ULL);
    if (!zr.is_ok()) { return false; }
    u32 zt = zr.value_unchecked();
    auto ng = arena_mk_unary(*ar, is_int ? NodeOp::INT_NEG_OP : NodeOp::REAL_NEG_OP,
                             c0, nd_sid);
    auto ge = arena_mk_binary(*ar, is_int ? NodeOp::INT_LE : NodeOp::REAL_LE,
                              zt, c0, ar->sid_bool);
    if (!ng.is_ok() || !ge.is_ok()) { return false; }
    u32 ng_t = ng.value_unchecked(); u32 ge_t = ge.value_unchecked();
    if (!nop_ensure_tid_cap(ws, ge_t + 2u)) { return false; }
    if (ws->tr_done[zt] == 0u) {
      nop_acc_reset(ws); if (!nop_emit_aff_from_acc(ws, zt)) { return false; }
      ws->tr_done[zt] = 1u; }
    if (ws->tr_done[ng_t] == 0u) {
      nop_acc_reset(ws);
      if (!nop_acc_add_aff(ws, c0, &ws->rat_neg1) || !nop_emit_aff_from_acc(ws, ng_t)) {
        return false; }
      ws->tr_done[ng_t] = 1u; }
    if (ws->tr_done[ge_t] == 0u) {
      u32 gbv = nop_mk_cmp_bvar(ws, ge_t, zt, c0, false);
      if (gbv == NOP_NONE) { return false; }
      ws->tid_to_lit[ge_t] = bv_pos_lit(gbv); ws->tr_done[ge_t] = 1u; }
    u32 lv = nop_mk_lvar(ws, tid, is_int, 1u);
    if (lv == NOP_NONE || !nop_emit_var_aff(ws, tid, lv)) { return false; }
    ws->tr_done[tid] = 1u; return nop_link_ite_ready(ws, tid, ge_t, c0, ng_t); }
  if (op == NodeOp::INT_MUL || op == NodeOp::REAL_MUL) {
    u32 nc = nop_nch(ar, tid); nop_acc_reset(ws);
    if (!nop_acc_add_aff(ws, nop_ch(ar, tid, 0u), &ws->rat_one)) { return false; }
    for (u32 i = 1u; i < nc; i = i + 1u) {
      u32 ch = nop_ch(ar, tid, i);
      if (ws->aff[ch].len == 0u) {
        br_copy(&ws->br1, &ws->aff[ch].c);
        if (!nop_br_op(ws, &ws->acc_c, &ws->acc_c, &ws->br1, 2u)) { return false; }
        if (ws->br1.num == BI_ZERO) {
          for (u32 j = 0u; j < ws->acc_len; j = j + 1u) {
            sundance_lira_mark_var_vmap(ws->ctx_h, ws->acc_terms[j].var); }
          ws->acc_len = 0u;
        } else {
          for (u32 j = 0u; j < ws->acc_len; j = j + 1u) {
            if (!nop_br_op(ws, &ws->acc_terms[j].c, &ws->acc_terms[j].c, &ws->br1, 2u)) {
              return false; } } } } else if (ws->acc_len == 0u) {
        br_copy(&ws->br1, &ws->acc_c); nop_acc_reset(ws);
        if (!nop_acc_add_aff(ws, ch, &ws->br1)) { return false; } } else { return false; } }
    return nop_emit_aff_from_acc(ws, tid); }
  if (op == NodeOp::REAL_DIV) {
    u32 c0 = nop_ch(ar, tid, 0u); u32 c1 = nop_ch(ar, tid, 1u);
    if (ws->aff[c1].len != 0u || ws->aff[c1].c.num == BI_ZERO) { return false; }
    nop_acc_reset(ws);
    return nop_br_op(ws, &ws->br1, &ws->rat_one, &ws->aff[c1].c, 3u) &&
           nop_acc_add_aff(ws, c0, &ws->br1) && nop_emit_aff_from_acc(ws, tid); }
  u32 nc = nop_nch(ar, tid); nop_acc_reset(ws);
  bool is_sub = (op == NodeOp::INT_SUB || op == NodeOp::REAL_SUB);
  if (is_sub && nc == 1u) {
    return nop_acc_add_aff(ws, nop_ch(ar, tid, 0u), &ws->rat_neg1) &&
           nop_emit_aff_from_acc(ws, tid); }
  for (u32 i = 0u; i < nc; i = i + 1u) {
    const BigRat *sc = (is_sub && i > 0u) ? &ws->rat_neg1 : &ws->rat_one;
    if (!nop_acc_add_aff(ws, nop_ch(ar, tid, i), sc)) { return false; } }
  return nop_emit_aff_from_acc(ws, tid); }
static bool nop_trans_and_or(NopWs *ws, u32 tid, bool is_and) {
  TermArena *ar = ws->arena; u32 nc = nop_nch(ar, tid);
  if (nc == 1u) { ws->tid_to_lit[tid] = ws->tid_to_lit[nop_ch(ar, tid, 0u)]; return true; }
  u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
  if (bv == NOP_NONE || !nop_ensure_conf_scr(ws, nc + 2u) ||
      !nop_ensure_aux_u32(ws, nc + 2u)) { return false; }
  i32 v = bv_pos_lit(bv); u32 nf = nop_mk_not_tid(ws, tid);
  ws->aux_u32[0] = is_and ? tid : nf; ws->conf_scr[0] = is_and ? v : -v;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    u32 ci = nop_ch(ar, tid, i); i32 lci = ws->tid_to_lit[ci];
    i32 pci = (lci == 0) ? 0 : nop_cpcp_pos_lit(ws, ci); u32 nci = nop_mk_not_tid(ws, ci);
    if (lci == 0 || pci == 0 || nci == NOP_NONE) { return false; }
    if (is_and) {
      if (!nop_cpcp_cl2(ws, 0x0040u, nop_mk_or2_tid(ws, nf, ci), -v, lci)) { return false; }
      ws->aux_u32[1u + i] = nci; ws->conf_scr[1u + i] = -pci; } else {
      if (!nop_cpcp_cl2(ws, 0x0043u, nop_mk_or2_tid(ws, tid, nci), v, -pci)) { return false; }
      ws->aux_u32[1u + i] = ci; ws->conf_scr[1u + i] = lci; } }
  auto br = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(ws->aux_u32, nc + 1u), ar->sid_bool);
  if (!br.is_ok()) { ws->err = 1u; return false; }
  u32 btid = br.value_unchecked();
  if (!nop_ensure_tid_cap(ws, btid + 1u) ||
      !nop_cpcp_emit_cl(ws, is_and ? 0x0041u : 0x0042u, btid, ws->conf_scr, nc + 1u)) {
    return false; }
  ws->tid_to_lit[tid] = v; return true; }
static bool nop_reg_quant(NopWs *ws, u32 tid) {
  for (u32 i = 0u; i < ws->n_quants; i = i + 1u) {
    if (ws->quants[i].q_tid == tid) { return true; } }
  TermArena const *ar = ws->arena; NodeRec const &nd = ar->nodes[tid];
  u32 nv = nd.a1 - 1u; u32 body = ar->pool[nd.a0 + nv];
  if (nv == 0u || nv > 72u) { return false; }
  for (u32 i = 0u; i < nv; i = i + 1u) {
    u32 si = ar->nodes[ar->pool[nd.a0 + i]].a0;
    for (u32 j = 0u; j < i; j = j + 1u) {
      if (ar->nodes[ar->pool[nd.a0 + j]].a0 == si) { return false; } } }
  if (ws->n_q_bsyms + nv > ws->cap_q_bsyms) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->q_bsyms),
                           &ws->cap_q_bsyms, ws->n_q_bsyms + nv, 4ULL);
    if (p == 0ULL) { return false; }
    ws->q_bsyms = reinterpret_cast<u32 *>(p); }
  u32 boff = ws->n_q_bsyms;
  for (u32 i = 0u; i < nv; i = i + 1u) {
    ws->q_bsyms[boff + i] = ar->nodes[ar->pool[nd.a0 + i]].a0; }
  ws->n_q_bsyms = boff + nv;
  u32 qfl = nop_scan_qbody_flags(ws, body);
  if (ws->n_quants >= ws->cap_quants) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->quants),
                           &ws->cap_quants, ws->n_quants + 1u, sizeof(NopQuantRec));
    if (p == 0ULL) { return false; }
    ws->quants = reinterpret_cast<NopQuantRec *>(p); }
  u32 qi = ws->n_quants; u32 first_poff = ws->n_q_pats; u32 first_np = 0u;
  if (ar->patterns != nullptr && ar->pat_pool != nullptr) {
    for (u32 i = 0u; i < ar->n_patterns; i = i + 1u) {
      if (ar->patterns[i].quant_tid == tid || ar->patterns[i].quant_body_tid == body) {
        u32 cnt = ar->patterns[i].n_pats;
        if (cnt >= 1u && cnt <= 4u && ar->patterns[i].pat_pool_off + cnt <= ar->n_pat_pool) {
          if (ws->n_q_pats + cnt > ws->cap_q_pats) {
            u64 pp = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->q_pats),
                                    &ws->cap_q_pats, ws->n_q_pats + cnt, 4ULL);
            if (pp == 0ULL) { return false; }
            ws->q_pats = reinterpret_cast<u32 *>(pp); }
          u32 poff = ws->n_q_pats;
          for (u32 k = 0u; k < cnt; k = k + 1u) {
            ws->q_pats[poff + k] = ar->pat_pool[ar->patterns[i].pat_pool_off + k]; }
          ws->n_q_pats = poff + cnt;
          if (first_np == 0u) { first_poff = poff; first_np = cnt; }
          if (ws->n_trigs >= ws->cap_trigs) {
            u64 tp = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->trigs),
                                    &ws->cap_trigs, ws->n_trigs + 1u, sizeof(NopTrigRec));
            if (tp == 0ULL) { return false; }
            ws->trigs = reinterpret_cast<NopTrigRec *>(tp); }
          u32 ti = ws->n_trigs; ws->trigs[ti].q_idx = qi; ws->trigs[ti].pat_off = poff;
          ws->trigs[ti].n_pats = cnt; ws->trigs[ti].pad = 0u; ws->n_trigs = ti + 1u; } } } }
  ws->quants[qi].q_tid = tid; ws->quants[qi].body_tid = body;
  ws->quants[qi].bsym_off = boff; ws->quants[qi].nv = nv;
  ws->quants[qi].is_exists = (node_op(nd) == NodeOp::EXISTS) ? 1u : 0u;
  ws->quants[qi].has_nested = qfl; ws->quants[qi].pat_off = first_poff;
  ws->quants[qi].n_pats = first_np; ws->n_quants = qi + 1u; return true; }
static bool nop_trans_bool_one(NopWs *ws, u32 tid) {
  TermArena *ar = ws->arena;
  u32 nd_a0 = ar->nodes[tid].a0; u32 nd_a1 = ar->nodes[tid].a1;
  NodeOp op = node_op(ar->nodes[tid]); ArityCode ac = node_arity(ar->nodes[tid]);
  if (op == NodeOp::PURIFY) { ws->tid_to_lit[tid] = ws->tid_to_lit[nd_a0]; return true; }
  if (op == NodeOp::NOT) {
    i32 p = nop_cpcp_pos_lit(ws, nop_ch(ar, tid, 0u));
    if (p == 0) { return false; }
    ws->tid_to_lit[tid] = -p; return true; }
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) {
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE) { return false; }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p;
    if (op == NodeOp::BOOL_TRUE) {
      ws->lit_true = p; ws->unit4[0] = p;
      return (ws->unprov_sat_only != 0u) ? nop_add_clause(ws, ws->unit4, 1u)
                                         : nop_cpcp_emit_bool_const(ws, tid, p, true); }
    ws->unit4[0] = -p;
    return (ws->unprov_sat_only != 0u) ? nop_add_clause(ws, ws->unit4, 1u)
                                       : nop_cpcp_emit_bool_const(ws, tid, -p, false); }
  if (op == NodeOp::SYM_REF) {
    if (sym_kind(ar->syms[nd_a0]) != SymKind::FUN || nd_a0 >= ws->n_sym_map) { return false; }
    u32 bv = ws->sym_to_bvar[nd_a0];
    if (bv == NOP_NONE) {
      bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
      if (bv == NOP_NONE) { return false; }
      ws->sym_to_bvar[nd_a0] = bv; }
    ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
  if (op == NodeOp::SYM_APP || op == NodeOp::ARRAY_SELECT) {
    if (!nop_reg_app_or_arr(ws, tid)) { return false; }
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE) { return false; }
    ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
  if (op == NodeOp::DT_TESTER) {
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE || !nop_reg_dt_tester(ws, tid, nd_a0, nd_a1, bv)) { return false; }
    ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
  if (op == NodeOp::FORALL || op == NodeOp::EXISTS) {
    if (!nop_reg_quant(ws, tid)) { return false; }
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE) { return false; }
    ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
  if (op == NodeOp::DISTINCT) {
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE) { return false; }
    if (ws->n_dists >= ws->cap_dists) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dists),
                             &ws->cap_dists, ws->n_dists + 1u, sizeof(NopDistRec));
      if (p == 0ULL) { return false; }
      ws->dists = reinterpret_cast<NopDistRec *>(p); }
    ws->dists[ws->n_dists].tid = tid; ws->dists[ws->n_dists].bv = bv;
    ws->dists[ws->n_dists].prem_step = NOP_NONE;
    ws->dists[ws->n_dists].is_bin = (ac == ArityCode::INLINE2) ? 1u : 0u;
    ws->n_dists = ws->n_dists + 1u; ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
  if (op == NodeOp::AND || op == NodeOp::OR) {
    return nop_trans_and_or(ws, tid, op == NodeOp::AND); }
  if (op == NodeOp::IMPLIES || op == NodeOp::XOR || op == NodeOp::ITE) {
    return nop_trans_bin_bool(ws, tid, op) != 0; }
  if (op == NodeOp::EQ) {
    return nop_intern_eq_ready(ws, nop_ch(ar, tid, 0u), nop_ch(ar, tid, 1u)) != 0; }
  bool strict = (op == NodeOp::INT_LT || op == NodeOp::REAL_LT ||
                 op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
  bool swap = (op == NodeOp::INT_GE || op == NodeOp::REAL_GE ||
               op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
  u32 bv = nop_mk_cmp_bvar(ws, tid, nop_ch(ar, tid, swap ? 1u : 0u),
                           nop_ch(ar, tid, swap ? 0u : 1u), strict);
  if (bv == NOP_NONE) { return false; }
  ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
bool nop_translate_subdag(NopWs *ws, u32 root_tid) {
  TermArena *ar = ws->arena;
  if (root_tid >= ar->n_nodes || !nop_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
  if (ws->tr_done[root_tid] != 0u) { return true; }
  if (ws->cap_tr_stk < 64u) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->tr_stk), &ws->cap_tr_stk, 64u, 4ULL);
    if (p == 0ULL) { return false; }
    ws->tr_stk = reinterpret_cast<u32 *>(p); }
  ws->tr_stk[0] = (root_tid << 1u); u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 item = ws->tr_stk[sp]; u32 tid = item >> 1u; u32 ph = item & 1u;
    if (!nop_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
    if (ws->tr_done[tid] != 0u) { continue; }
    u32 nd_a0 = ar->nodes[tid].a0; u32 sid = ar->nodes[tid].sort_id;
    NodeOp op = node_op(ar->nodes[tid]);
    if (ph == 0u) {
      if (!nop_supported_node(ar, tid)) { ws->err = 1u; return false; }
      u32 nc = (op == NodeOp::FORALL || op == NodeOp::EXISTS) ? 0u : nop_nch(ar, tid);
      if (sp + nc + 2u > ws->cap_tr_stk) {
        u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->tr_stk),
                               &ws->cap_tr_stk, sp + nc + 16u, 4ULL);
        if (p == 0ULL) { return false; }
        ws->tr_stk = reinterpret_cast<u32 *>(p); }
      ws->tr_stk[sp] = (tid << 1u) | 1u; sp = sp + 1u;
      for (u32 k = nc; k > 0u; k = k - 1u) {
        u32 ch = nop_ch(ar, tid, k - 1u);
        if (ws->tr_done[ch] == 0u) { ws->tr_stk[sp] = (ch << 1u); sp = sp + 1u; } } } else {
      if (sid == ar->sid_bool) {
        if (!nop_trans_bool_one(ws, tid)) { ws->err = 1u; return false; }
      } else if (is_arith_sid(ar, sid)) {
        if (!nop_trans_arith_one(ws, tid)) { ws->err = 1u; return false; } } else {
        if (op == NodeOp::SYM_REF) {
          SymKind yk = sym_kind(ar->syms[nd_a0]);
          if (yk != SymKind::FUN && yk != SymKind::CTOR) { ws->err = 1u; return false; } }
        if ((op == NodeOp::SYM_APP || op == NodeOp::ARRAY_SELECT || op == NodeOp::ARRAY_STORE ||
             op == NodeOp::ARRAY_CONST) && !nop_reg_app_or_arr(ws, tid)) { return false; }
        if (ar->sorts[sid].kind == static_cast<u32>(SortKind::DT) &&
            !nop_reg_dt_term(ws, tid)) { return false; }
        if (op == NodeOp::ITE) {
          ws->tr_done[tid] = 1u;
          if (!nop_link_ite_ready(ws, tid, nop_ch(ar, tid, 0u),
                                  nop_ch(ar, tid, 1u), nop_ch(ar, tid, 2u))) {
            ws->err = 1u; return false; } } }
      ws->tr_done[tid] = 1u; } }
  return ws->err == 0u; }
i32 nop_mk_eq_lit(NopWs *ws, u32 u_tid, u32 v_tid) {
  if (!nop_translate_subdag(ws, u_tid) || !nop_translate_subdag(ws, v_tid)) { return 0; }
  return nop_intern_eq_ready(ws, u_tid, v_tid); }
bool nop_emit_cc_diseq_step(NopWs *ws, u32 prem_step, u32 a_tid, u32 b_tid, i32 eq_lit) {
  if (eq_lit <= 0) { return false; }
  u32 neq_tid = nop_mk_not_tid(ws, ws->bvars[lit_to_bv(eq_lit)].tid);
  if (neq_tid == NOP_NONE) { return false; }
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u; u32 cc_len = (6u + 4u * 2u + 2u * 1u + 2u * 1u) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + 8u + 7u) & ~7u;
  if (end_off > ws->cap_cert_aux) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                           &ws->cap_cert_aux, end_off, 1ULL);
    if (p == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(p); }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL,  0x31304343u); write_u32_le(cp + 4ULL,  2u);
  write_u32_le(cp + 8ULL,  1u);          write_u32_le(cp + 12ULL, 1u);
  write_u32_le(cp + 16ULL, 0u);          write_u32_le(cp + 20ULL, 1u);
  write_u32_le(cp + 28ULL, a_tid);       write_u32_le(cp + 44ULL, b_tid);
  write_u32_le(cp + 60ULL, 1u);          write_u32_le(cp + 68ULL, 1u);
  write_u32_le(mp + 0ULL,  a_tid);       write_u32_le(mp + 4ULL,  b_tid);
  ws->n_cert_aux = end_off;
  ws->u32_scr[0] = prem_step; ws->u32_scr[1] = cc_off; ws->u32_scr[2] = cc_len;
  ws->u32_scr[3] = map_off;   ws->u32_scr[4] = 2u;     ws->unit4[0] = -eq_lit;
  return nop_cpcp_push_step(ws, STEP_SUB_CC, neq_tid, 1u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 1u) && nop_add_clause(ws, ws->unit4, 1u); }
bool nop_translate_initial(NopWs *ws) {
  TermArena *ar = ws->arena;
  for (u32 a = 0u; a < ws->orig_na; a = a + 1u) {
    if (!nop_translate_subdag(ws, ar->asserts[a])) { return false; } }
  for (u32 a = 0u; a < ws->orig_na; a = a + 1u) {
    u32 root = ar->asserts[a]; u32 step_idx = ws->n_cpcp_steps; ws->u32_scr[0] = a;
    if (!nop_cpcp_push_step(ws, STEP_ASSUME, root, 0u, ws->u32_scr, 1u)) { return false; }
    if (node_op(ar->nodes[root]) == NodeOp::BOOL_FALSE && ws->saw_top_false == 0u) {
      ws->saw_top_false = 1u; ws->top_false_steps = ws->n_cpcp_steps;
      ws->top_false_words = ws->n_step_words; }
    i32 lit = ws->tid_to_lit[root]; ws->unit4[0] = lit;
    if (lit == 0 || !nop_cpcp_add_base_cl(ws, ws->unit4, 1u) ||
        !nop_add_clause(ws, ws->unit4, 1u)) { return false; }
    if (node_op(ar->nodes[root]) == NodeOp::DISTINCT &&
        node_arity(ar->nodes[root]) == ArityCode::INLINE2) {
      u32 c0 = ar->nodes[root].a0; u32 c1 = ar->nodes[root].a1;
      if (ar->nodes[c0].sort_id != ar->sid_bool) {
        i32 eql = nop_mk_eq_lit(ws, c0, c1);
        if (eql <= 0 || !nop_emit_cc_diseq_step(ws, step_idx, c0, c1, eql)) { return false; } } }
  }
  return nop_translate_subdag(ws, ar->tid_false) &&
         nop_translate_subdag(ws, ar->tid_true) && (ws->err == 0u); }
} // namespace sundance::nop
"

def nopCombineBaseFns : List Fn :=
  nop_base_fns ++ nop_clauses_fns ++ nop_trans_a_fns ++ nop_trans_b_fns

end -- @[expose] public section

#guard nopCombineBaseFns.all (fun f => f.as.length <= 6)
#guard (nopCombineBaseFns.map Fn.name).eraseDups.length == nopCombineBaseFns.length

public section

private theorem base_append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem nopCombineBaseFns_wf : ∀ f ∈ nopCombineBaseFns, f.Wf :=
  base_append_wf (base_append_wf (base_append_wf nop_base_fns_wf nop_clauses_fns_wf)
    nop_trans_a_fns_wf) nop_trans_b_fns_wf

end -- public section

end LeanQbe.T.Examples.Sundance.Src.NopCombine
