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

/-! # `Sundance.Src.NopCombine`: Certified Nelson-Oppen `LIRA + ARRAY + UF + QUANT` (`SUN-W2-4`) -/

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
static constexpr u32 STEP_SUB_CC = 0x0082u;   static constexpr u32 STEP_ARR_ROW  = 0x00B0u;
static constexpr u32 STEP_ARR_ROW1 = 0x00B2u; static constexpr u32 STEP_ARR_EXT  = 0x00B3u;
static constexpr u32 STEP_INST = 0x00C0u;     static constexpr u32 STEP_SKOL     = 0x00C1u;
static constexpr u32 DEDUP_INST = 1u; static constexpr u32 DEDUP_ROW1 = 2u;
static constexpr u32 DEDUP_ROW2 = 3u; static constexpr u32 DEDUP_CONG = 4u;
static constexpr u32 DEDUP_EXT  = 5u; static constexpr u32 DEDUP_CC   = 6u;
static constexpr u32 DEDUP_NEQ  = 7u; static constexpr u32 DEDUP_DIST = 8u;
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
static_assert(sizeof(NopAffTerm) == 24 && sizeof(NopAffForm) == 24, \"NopAff\");
static_assert(sizeof(NopBVar) == 16 && sizeof(NopClause) == 8, \"NopBVar\");
static_assert(sizeof(NopQuantRec) == 32 && sizeof(NopDedupSlot) == 32, \"NopSlot\");
struct NopWs {
  TermArena *arena; C0Heap *heap; BiPool *pool; u64 ctx_h, tmp_nd2[2];
  BigRat rat_zero, rat_one, rat_neg1, acc_c, br0, br1, br2, br3, br4, br5;
  u8  *aff_ready, *tr_done, *ana_seen, *lvar_is_int, *vis_scr;
  u32 *sym_to_bvar, *sym_to_lvar, *tid_to_lvar, *not_alias_bv; i32 *tid_to_lit;
  NopAffForm *aff; NopAffTerm *aff_terms, *acc_terms; NopBVar *bvars; NopClause *clauses;
  i32 *cl_lits, *conf_scr, *trail; i8 *assign, *saved_phase;
  u32 *var_lvl, *reason, *lvl_head, *var_act, *w_head, *w_next;
  u32 *dfs_scr, *tr_stk, *hyp_vars_scr, *aux_u32; u64 *hyp_bi_scr, *limb_scr;
  NopQuantRec *quants; u32 *q_bsyms, *q_pats;
  NopSelRec *arr_sels; NopStoRec *arr_stos; NopConRec *arr_cons;
  NopEqRec *eq_recs; NopDistRec *dists; NopAppRec *uf_apps; NopDedupSlot *dedup;
  u32 *cands, *cand_sorts, *val_eid, *uf_parent; i32 *uf_edge_lit;
  u32 *rat_eids; u64 *rat_nums, *rat_dens;
  u32 *step_words, *base_cl_off, *base_cl_len; i32 *base_lits; u8 *cert_aux;
  u32 cap_tid_map, cap_aff, cap_t2lv, cap_na_bv, cap_t2lit, cap_tr_done, cap_vis;
  u32 n_sym_map, n_bvars, cap_bvars, n_lvars, cap_lvar_int;
  u32 n_clauses, cap_clauses, cap_wnext, n_cl_lits, cap_cl_lits;
  u32 n_aff_terms, cap_aff_terms, acc_len, cap_acc_terms;
  u32 cap_sat, trail_len, qhead, cur_lvl, prop_conf_cl, act_inc, rst_lim, confl_rst;
  u32 cap_conf_scr, cap_dfs_scr, cap_tr_stk, cap_aux_u32, cap_limb_scr, cap_hyp_v, cap_hyp_b;
  u32 n_quants, cap_quants, n_q_bsyms, cap_q_bsyms, n_q_pats, cap_q_pats;
  u32 n_sels, cap_sels, n_stos, cap_stos, n_cons, cap_cons;
  u32 n_eqs, cap_eqs, n_dists, cap_dists, n_apps, cap_apps, n_arr_lemmas, arr_added, arr_def_out;
  u32 dedup_cap, dedup_used, n_cands, cap_cands, cap_csorts;
  u32 cap_veid, cap_ufp, cap_ufelit, n_rats, cap_rats, cap_rnum, cap_rden;
  u32 orig_nn, orig_na, max_loops, inst_rounds, total_insts;
  u32 err, t_dirty, unsat_lvl0, saw_top_false, sat_incomplete, unprov_sat_only, need_sat_wit;
  u32 n_cpcp_steps, n_step_words, cap_step_words, n_cert_aux, cap_cert_aux;
  u32 top_false_steps, top_false_words, n_base_cl, cap_base_cl, cap_base_cl2;
  u32 n_base_lits, cap_base_lits;
  i32 lit_true, unit4[4], wit_scr[72];
  u32 u32_scr[24], bsym_scr[8], targ_scr[8], step_meta6[6], bb_info5[5], rat_meta3[3];
  u32 em_sv0[8], em_sv1[8], em_sv2[8], qi_vs[4], qi_vc[4], qi_vi[4], qi_vl[128];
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
  ArityCode ac = node_arity(ar->nodes[tid]);
  if (ac == ArityCode::INLINE1) { return 1u; }
  if (ac == ArityCode::INLINE2) { return 2u; }
  if (ac == ArityCode::POOLED)  { return ar->nodes[tid].a1; }
  return (ac == ArityCode::SYM_APP) ? (ar->nodes[tid].a1 - 1u) : 0u; }
static inline u32 nop_ch(TermArena const *ar, u32 tid, u32 idx) {
  ArityCode ac = node_arity(ar->nodes[tid]);
  if (ac == ArityCode::INLINE1) { return ar->nodes[tid].a0; }
  if (ac == ArityCode::INLINE2) { return (idx == 0u) ? ar->nodes[tid].a0 : ar->nodes[tid].a1; }
  if (ac == ArityCode::SYM_APP) { return ar->pool[ar->nodes[tid].a0 + 1u + idx]; }
  return ar->pool[ar->nodes[tid].a0 + idx]; }
static inline bool is_arith_sid(TermArena const *ar, u32 sid) {
  return sid < ar->n_sorts && (ar->sorts[sid].kind == static_cast<u32>(SortKind::INT) ||
                               ar->sorts[sid].kind == static_cast<u32>(SortKind::REAL)); }
static inline u32 nop_uf_root(NopWs const *ws, u32 t) {
  u32 cur = t; while (ws->uf_parent[cur] != cur) { cur = ws->uf_parent[cur]; } return cur; }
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
void nop_backtrack(NopWs *ws, u32 lvl); bool nop_enqueue(NopWs *ws, i32 lit, u32 ante);
u32  nop_new_bvar(NopWs *ws, u32 t, u32 ph, u32 nh, u32 k);
bool nop_add_clause(NopWs *ws, const i32 *l, u32 n);
bool nop_cpcp_push_step(NopWs *ws, u32 of, u32 c, u32 np, const u32 *pa, u32 na);
bool nop_cpcp_add_base_cl(NopWs *ws, const i32 *l, u32 n);
bool nop_cpcp_emit_cl(NopWs *ws, u32 op, u32 c, const i32 *l, u32 n);
bool nop_cpcp_cl2(NopWs *ws, u32 op, u32 c, i32 a, i32 b);
bool nop_cpcp_cl3(NopWs *ws, u32 op, u32 c, i32 a, i32 b, i32 c0);
bool nop_cpcp_assume_taut(NopWs *ws, u32 ft, const i32 *l, u32 n);
u32  nop_mk_not_tid(NopWs *ws, u32 t); u32 nop_mk_or2_tid(NopWs *ws, u32 a, u32 b);
u32  nop_mk_or3_tid(NopWs *ws, u32 a, u32 b, u32 c); i32 nop_cpcp_pos_lit(NopWs *ws, u32 t);
bool nop_can_support_arena(NopWs *ws); u32 nop_mk_cmp_bvar(NopWs *ws, u32 t, u32 l, u32 r, bool s);
i32  nop_intern_eq_ready(NopWs *ws, u32 u, u32 v); i32 nop_mk_eq_lit(NopWs *ws, u32 u, u32 v);
bool nop_translate_subdag(NopWs *ws, u32 r); bool nop_term_is_closed(NopWs *ws, u32 r);
bool nop_emit_cc_diseq_step(NopWs *ws, u32 ps, u32 a, u32 b, i32 el);
bool nop_translate_initial(NopWs *ws); u32 nop_scan_qbody_flags(NopWs *ws, u32 r);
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
  for (u32 i = oc; i < nc; i = i + 1u) {
    ws->assign[i] = static_cast<i8>(0); ws->saved_phase[i] = static_cast<i8>(0);
    ws->ana_seen[i] = static_cast<u8>(0u); ws->var_lvl[i] = 0u; ws->reason[i] = NOP_NONE;
    ws->var_act[i] = 0u; ws->w_head[i * 2u] = NOP_NONE; ws->w_head[i * 2u + 1u] = NOP_NONE; }
  ws->cap_sat = nc; return true; }
void nop_backtrack(NopWs *ws, u32 target_lvl) {
  if (target_lvl >= ws->cur_lvl) { return; }
  u32 stop = ws->lvl_head[target_lvl + 1u];
  while (ws->trail_len > stop) {
    ws->trail_len = ws->trail_len - 1u; i32 l = ws->trail[ws->trail_len]; u32 bv = lit_to_bv(l);
    ws->saved_phase[bv] = (l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    ws->assign[bv] = static_cast<i8>(0); ws->var_lvl[bv] = 0u; ws->reason[bv] = NOP_NONE; }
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
bool nop_cpcp_assume_taut(NopWs *ws, u32 formula_tid, const i32 *lits, u32 nl) {
  if (formula_tid == NOP_NONE) { ws->err = 1u; return false; }
  u32 aidx = ws->arena->n_asserts;
  if (!arena_add_assert(*ws->arena, formula_tid).is_ok()) { ws->err = 1u; return false; }
  ws->u32_scr[0] = aidx;
  return nop_cpcp_push_step(ws, STEP_ASSUME, formula_tid, 0u, ws->u32_scr, 1u) &&
         nop_cpcp_add_base_cl(ws, lits, nl) && nop_add_clause(ws, lits, nl); }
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
      sk != static_cast<u32>(SortKind::USORT)) { return false; }
  if (op == NodeOp::SYM_REF) {
    return ac == ArityCode::SYM_REF && nd.a0 < ar->n_syms &&
           (sym_kind(ar->syms[nd.a0]) == SymKind::FUN ||
            sym_kind(ar->syms[nd.a0]) == SymKind::VAR); }
  if (op == NodeOp::SYM_APP) {
    if (ac != ArityCode::SYM_APP || nd.a0 > ar->n_pool || nd.a1 > ar->n_pool - nd.a0 ||
        nd.a1 < 2u) { return false; }
    u32 sy = ar->pool[nd.a0];
    return sy < ar->n_syms && sym_kind(ar->syms[sy]) == SymKind::FUN &&
           sym_arity(ar->syms[sy]) == nd.a1 - 1u; }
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
    if (ac != ArityCode::POOLED || nd.a1 < 2u || nd.a1 > 17u ||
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
  if (ar->n_lemmas != 0u || ar->n_dt != 0u || ar->n_nodes == 0u ||
      !nop_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
  for (u32 s = 0u; s < ar->n_sorts; s = s + 1u) {
    u32 sk = ar->sorts[s].kind;
    if (sk != static_cast<u32>(SortKind::BOOL) && sk != static_cast<u32>(SortKind::INT) &&
        sk != static_cast<u32>(SortKind::REAL) && sk != static_cast<u32>(SortKind::ARRAY) &&
        sk != static_cast<u32>(SortKind::USORT)) { return false; } }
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
  u32 ft = ok ? tid : nop_mk_not_tid(ws, tid);
  if (bv == NOP_NONE || ft == NOP_NONE) { return false; }
  ws->unit4[0] = ok ? bv_pos_lit(bv) : bv_neg_lit(bv);
  return (ws->unprov_sat_only != 0u) ? nop_add_clause(ws, ws->unit4, 1u)
                                     : nop_cpcp_assume_taut(ws, ft, ws->unit4, 1u); }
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
    ws->uf_apps[ws->n_apps].tid = tid; ws->uf_apps[ws->n_apps].sym_id = ar->pool[nd.a0];
    ws->uf_apps[ws->n_apps].arg_off = nd.a0 + 1u; ws->uf_apps[ws->n_apps].n_args = nd.a1 - 1u;
    ws->n_apps = ws->n_apps + 1u; } else if (op == NodeOp::ARRAY_SELECT) {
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
  u32 nc_tid = nop_mk_not_tid(ws, c);
  if (pc == 0 || eqt <= 0 || eqe <= 0 || nc_tid == NOP_NONE) { return false; }
  u32 f1 = nop_mk_or2_tid(ws, nc_tid, ws->bvars[lit_to_bv(eqt)].tid);
  u32 f2 = nop_mk_or2_tid(ws, c, ws->bvars[lit_to_bv(eqe)].tid);
  ws->unit4[0] = -pc; ws->unit4[1] = eqt;
  if (!nop_cpcp_assume_taut(ws, f1, ws->unit4, 2u)) { return false; }
  ws->unit4[0] = pc; ws->unit4[1] = eqe; return nop_cpcp_assume_taut(ws, f2, ws->unit4, 2u); }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_trans_b "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_supported_node(TermArena const *ar, u32 tid);
i32  nop_trans_bin_bool(NopWs *ws, u32 tid, NodeOp op);
bool nop_reg_app_or_arr(NopWs *ws, u32 tid);
bool nop_link_ite_ready(NopWs *ws, u32 tid, u32 c, u32 t, u32 e);
static bool nop_trans_arith_one(NopWs *ws, u32 tid) {
  TermArena *ar = ws->arena; NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  u32 is_int = (nd.sort_id == ar->sid_int) ? 1u : 0u;
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
    if (!nop_decode_lit_br(ws, tid, &ws->br1)) { return false; }
    nop_acc_reset(ws); br_copy(&ws->acc_c, &ws->br1); return nop_emit_aff_from_acc(ws, tid); }
  if (op == NodeOp::SYM_REF) {
    if (sym_kind(ar->syms[nd.a0]) != SymKind::FUN || nd.a0 >= ws->n_sym_map) { return false; }
    u32 lv = ws->sym_to_lvar[nd.a0];
    if (lv == NOP_NONE) {
      lv = nop_mk_lvar(ws, tid, is_int, 1u);
      if (lv == NOP_NONE) { return false; }
      ws->sym_to_lvar[nd.a0] = lv; }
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
                             c0, nd.sort_id);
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
  if (nv == 0u || nv > 16u) { return false; }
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
  ws->n_q_bsyms = boff + nv; u32 poff = ws->n_q_pats; u32 npats = 0u;
  if (ar->patterns != nullptr && ar->pat_pool != nullptr) {
    for (u32 i = 0u; i < ar->n_patterns; i = i + 1u) {
      if (ar->patterns[i].quant_tid == tid || ar->patterns[i].quant_body_tid == body) {
        u32 cnt = ar->patterns[i].n_pats;
        if (cnt >= 1u && cnt <= 2u && npats == 0u &&
            ar->patterns[i].pat_pool_off + cnt <= ar->n_pat_pool) {
          if (ws->n_q_pats + cnt > ws->cap_q_pats) {
            u64 pp = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->q_pats),
                                    &ws->cap_q_pats, ws->n_q_pats + cnt, 4ULL);
            if (pp == 0ULL) { return false; }
            ws->q_pats = reinterpret_cast<u32 *>(pp); }
          for (u32 k = 0u; k < cnt; k = k + 1u) {
            ws->q_pats[poff + k] = ar->pat_pool[ar->patterns[i].pat_pool_off + k]; }
          ws->n_q_pats = poff + cnt; npats = cnt; } } } }
  u32 qfl = nop_scan_qbody_flags(ws, body);
  if (ws->n_quants >= ws->cap_quants) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->quants),
                           &ws->cap_quants, ws->n_quants + 1u, sizeof(NopQuantRec));
    if (p == 0ULL) { return false; }
    ws->quants = reinterpret_cast<NopQuantRec *>(p); }
  u32 qi = ws->n_quants; ws->quants[qi].q_tid = tid; ws->quants[qi].body_tid = body;
  ws->quants[qi].bsym_off = boff; ws->quants[qi].nv = nv;
  ws->quants[qi].is_exists = (node_op(nd) == NodeOp::EXISTS) ? 1u : 0u;
  ws->quants[qi].has_nested = qfl; ws->quants[qi].pat_off = poff; ws->quants[qi].n_pats = npats;
  ws->n_quants = qi + 1u; return true; }
static bool nop_trans_bool_one(NopWs *ws, u32 tid) {
  TermArena *ar = ws->arena; NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (op == NodeOp::PURIFY) { ws->tid_to_lit[tid] = ws->tid_to_lit[nd.a0]; return true; }
  if (op == NodeOp::NOT) {
    i32 p = nop_cpcp_pos_lit(ws, nop_ch(ar, tid, 0u));
    if (p == 0) { return false; }
    ws->tid_to_lit[tid] = -p; return true; }
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) {
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE) { return false; }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p;
    if (op == NodeOp::BOOL_TRUE) {
      ws->lit_true = p; ws->unit4[0] = p; return nop_cpcp_assume_taut(ws, tid, ws->unit4, 1u); }
    u32 nt = nop_mk_not_tid(ws, tid); ws->unit4[0] = -p;
    return nop_cpcp_assume_taut(ws, nt, ws->unit4, 1u); }
  if (op == NodeOp::SYM_REF) {
    if (sym_kind(ar->syms[nd.a0]) != SymKind::FUN || nd.a0 >= ws->n_sym_map) { return false; }
    u32 bv = ws->sym_to_bvar[nd.a0];
    if (bv == NOP_NONE) {
      bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
      if (bv == NOP_NONE) { return false; }
      ws->sym_to_bvar[nd.a0] = bv; }
    ws->tid_to_lit[tid] = bv_pos_lit(bv); return true; }
  if (op == NodeOp::SYM_APP || op == NodeOp::ARRAY_SELECT) {
    if (!nop_reg_app_or_arr(ws, tid)) { return false; }
    u32 bv = nop_new_bvar(ws, tid, NOP_NONE, NOP_NONE, BV_PURE);
    if (bv == NOP_NONE) { return false; }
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
    ws->dists[ws->n_dists].is_bin = (node_arity(nd) == ArityCode::INLINE2) ? 1u : 0u;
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
    NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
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
      u32 sid = nd.sort_id;
      if (sid == ar->sid_bool) {
        if (!nop_trans_bool_one(ws, tid)) { ws->err = 1u; return false; }
      } else if (is_arith_sid(ar, sid)) {
        if (!nop_trans_arith_one(ws, tid)) { ws->err = 1u; return false; } } else {
        if (op == NodeOp::SYM_REF && sym_kind(ar->syms[nd.a0]) != SymKind::FUN) {
          ws->err = 1u; return false; }
        if ((op == NodeOp::SYM_APP || op == NodeOp::ARRAY_SELECT || op == NodeOp::ARRAY_STORE ||
             op == NodeOp::ARRAY_CONST) && !nop_reg_app_or_arr(ws, tid)) { return false; }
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

cpp0_decl! (wf := true, prune_inline := true) nop_quant "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_eval_aff_br(NopWs *ws, u32 tid, BigRat *out) {
  NopAffForm const *f = &ws->aff[tid]; br_copy(out, &f->c);
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    NopAffTerm const *t = &ws->aff_terms[f->off + i];
    if (sundance_lira_get_model_bignum(ws->ctx_h, t->var, ws->tmp_nd2) == 0u) {
      ws->err = 1u; return false; }
    ws->br1.num = ws->tmp_nd2[0]; ws->br1.den = ws->tmp_nd2[1];
    if (!nop_br_op(ws, &ws->br2, &t->c, &ws->br1, 2u) ||
        !nop_br_op(ws, out, out, &ws->br2, 0u)) { return false; } }
  return true; }
static u32 nop_intern_model_rat(NopWs *ws, BigRat *br) {
  for (u32 k = 0u; k < ws->n_rats; k = k + 1u) {
    ws->br1.num = ws->rat_nums[k]; ws->br1.den = ws->rat_dens[k];
    i64 c = br_cmp(ws->pool, br, &ws->br1);
    if (c == -2) { ws->err = 1u; return NOP_NONE; }
    if (c == 0) { return ws->rat_eids[k]; } }
  if (ws->n_rats >= ws->cap_rats) {
    u32 want_r = ws->n_rats + 1u; u64 p = 0ULL;
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->rat_nums), &ws->cap_rnum, want_r, 8ULL);
    if (p == 0ULL) { return NOP_NONE; } ws->rat_nums = reinterpret_cast<u64 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->rat_dens), &ws->cap_rden, want_r, 8ULL);
    if (p == 0ULL) { return NOP_NONE; } ws->rat_dens = reinterpret_cast<u64 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->rat_eids), &ws->cap_rats, want_r, 4ULL);
    if (p == 0ULL) { return NOP_NONE; } ws->rat_eids = reinterpret_cast<u32 *>(p); }
  u32 idx = ws->n_rats; u32 eid = idx + 1u;
  ws->rat_eids[idx] = eid; ws->rat_nums[idx] = br->num; ws->rat_dens[idx] = br->den;
  ws->n_rats = idx + 1u; return eid; }
bool nop_build_model_eids(NopWs *ws) {
  if (ws->err != 0u) { return false; }
  TermArena const *ar = ws->arena; u32 nn = ar->n_nodes; u32 want = nn + 16u;
  if (want > ws->cap_veid) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->uf_parent), &ws->cap_ufp, want, 4ULL);
    if (p == 0ULL) { return false; } ws->uf_parent = reinterpret_cast<u32 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->uf_edge_lit), &ws->cap_ufelit, want, 4ULL);
    if (p == 0ULL) { return false; } ws->uf_edge_lit = reinterpret_cast<i32 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->val_eid), &ws->cap_veid, want, 4ULL);
    if (p == 0ULL) { return false; } ws->val_eid = reinterpret_cast<u32 *>(p); }
  ws->n_rats = 0u; ws->br0.num = BI_ZERO; ws->br0.den = BI_ONE;
  if (nop_intern_model_rat(ws, &ws->br0) == NOP_NONE) { return false; }
  for (u32 t = 0u; t < nn; t = t + 1u) {
    ws->val_eid[t] = NOP_NONE; ws->uf_parent[t] = t; ws->uf_edge_lit[t] = 0; }
  for (u32 i = 0u; i < ws->n_eqs; i = i + 1u) {
    u32 sk = ws->eq_recs[i].sort_kind; u32 bv = ws->eq_recs[i].bv;
    if ((sk != 4u && sk != 5u) || ws->assign[bv] <= 0) { continue; }
    u32 u = ws->eq_recs[i].lhs_tid; u32 v = ws->eq_recs[i].rhs_tid;
    if (nop_uf_root(ws, u) == nop_uf_root(ws, v)) { continue; }
    u32 cur = u; u32 prev = v; i32 plit = bv_pos_lit(bv);
    while (true) {
      u32 nxt = ws->uf_parent[cur]; i32 nlit = ws->uf_edge_lit[cur];
      ws->uf_parent[cur] = prev; ws->uf_edge_lit[cur] = plit;
      if (nxt == cur) { break; }
      prev = cur; plit = nlit; cur = nxt; } }
  for (u32 t = 0u; t < nn; t = t + 1u) {
    if (ws->tr_done[t] == 0u) { continue; }
    u32 sid = ar->nodes[t].sort_id;
    if (sid == ar->sid_bool) {
      i32 l = ws->tid_to_lit[t]; ws->val_eid[t] = (l != 0 && lit_val(ws, l) > 0) ? 1u : 0u;
    } else if (is_arith_sid(ar, sid)) {
      if (!nop_eval_aff_br(ws, t, &ws->br0)) { return false; }
      u32 eid = nop_intern_model_rat(ws, &ws->br0);
      if (eid == NOP_NONE) { return false; }
      ws->val_eid[t] = eid; } else { ws->val_eid[t] = 0x10000000u + nop_uf_root(ws, t); } }
  return true; }
static bool nop_push_cand(NopWs *ws, u32 tid) {
  TermArena const *ar = ws->arena;
  if (tid == NOP_NONE || tid >= ar->n_nodes || !nop_term_is_closed(ws, tid)) { return true; }
  if (!nop_translate_subdag(ws, tid)) { return false; }
  for (u32 i = 0u; i < ws->n_cands; i = i + 1u) { if (ws->cands[i] == tid) { return true; } }
  if (ws->n_cands >= ws->cap_cands) {
    u32 wc = ws->n_cands + 1u;
    u64 p1 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cand_sorts), &ws->cap_csorts, wc, 4ULL);
    if (p1 == 0ULL) { return false; } ws->cand_sorts = reinterpret_cast<u32 *>(p1);
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cands), &ws->cap_cands, wc, 4ULL);
    if (p0 == 0ULL) { return false; } ws->cands = reinterpret_cast<u32 *>(p0); }
  ws->cands[ws->n_cands] = tid; ws->cand_sorts[ws->n_cands] = ar->nodes[tid].sort_id;
  ws->n_cands = ws->n_cands + 1u; return true; }
static bool nop_collect_cands(NopWs *ws) {
  TermArena *ar = ws->arena; ws->n_cands = 0u;
  nop_push_cand(ws, ar->tid_false); nop_push_cand(ws, ar->tid_true);
  if (ar->sid_int != NOP_NONE) {
    auto z0 = arena_mk_int_u64(*ar, 0ULL, false); auto z1 = arena_mk_int_u64(*ar, 1ULL, false);
    auto zn = arena_mk_int_u64(*ar, 1ULL, true);  auto z2 = arena_mk_int_u64(*ar, 2ULL, false);
    if (z0.is_ok()) { nop_push_cand(ws, z0.value_unchecked()); }
    if (z1.is_ok()) { nop_push_cand(ws, z1.value_unchecked()); }
    if (zn.is_ok()) { nop_push_cand(ws, zn.value_unchecked()); }
    if (z2.is_ok()) { nop_push_cand(ws, z2.value_unchecked()); } }
  if (ar->sid_real != NOP_NONE) {
    auto r0 = arena_mk_real_lit(*ar, false, 0ULL, 1ULL);
    auto r1 = arena_mk_real_lit(*ar, false, 1ULL, 1ULL);
    auto rn = arena_mk_real_lit(*ar, true,  1ULL, 1ULL);
    auto rh = arena_mk_real_lit(*ar, false, 1ULL, 2ULL);
    if (r0.is_ok()) { nop_push_cand(ws, r0.value_unchecked()); }
    if (r1.is_ok()) { nop_push_cand(ws, r1.value_unchecked()); }
    if (rn.is_ok()) { nop_push_cand(ws, rn.value_unchecked()); }
    if (rh.is_ok()) { nop_push_cand(ws, rh.value_unchecked()); } }
  u32 snap_nn = ar->n_nodes;
  for (u32 pass = 0u; pass < 2u; pass = pass + 1u) {
    for (u32 t = 0u; t < snap_nn && ws->n_cands < 512u; t = t + 1u) {
      if (t >= ws->cap_tr_done || ws->tr_done[t] == 0u) { continue; }
      u32 sid = ar->nodes[t].sort_id; NodeOp op = node_op(ar->nodes[t]);
      if (sid == ar->sid_bool) { continue; }
      if (pass == 0u && t < ws->cap_veid) {
        bool dup = false;
        for (u32 k = 0u; k < ws->n_cands; k = k + 1u) {
          u32 ct = ws->cands[k];
          if (ws->cand_sorts[k] == sid && ct < ws->cap_veid &&
              ws->val_eid[ct] == ws->val_eid[t]) { dup = true; break; } }
        if (dup) { continue; } }
      nop_push_cand(ws, t);
      if (pass == 0u && sid == ar->sid_int &&
          (op == NodeOp::INT_POS || op == NodeOp::INT_NEG) && ar->nodes[t].a1 <= 1u) {
        u64 mag = (ar->nodes[t].a1 == 0u) ? 0ULL : ar->lits[ar->nodes[t].a0];
        if (mag < 0x100000000000ULL) {
          i64 v = (op == NodeOp::INT_NEG) ? -static_cast<i64>(mag) : static_cast<i64>(mag);
          for (i64 d = -1; d <= 1; d = d + 2) {
            i64 nv = v + d; bool ng = (nv < 0);
            auto ir = arena_mk_int_u64(*ar, ng ? static_cast<u64>(-nv) : static_cast<u64>(nv), ng);
            if (ir.is_ok()) { nop_push_cand(ws, ir.value_unchecked()); } } } } } }
  return nop_build_model_eids(ws); }
static i32 nop_find_bvar_idx(const u32 *bsyms, u32 nv, u32 sym_id) {
  for (u32 i = 0u; i < nv; i = i + 1u) { if (bsyms[i] == sym_id) { return static_cast<i32>(i); } }
  return -1; }
static bool nop_match_leaf(NopWs *ws, u32 pc, u32 gc, const u32 *bsyms, u32 nv) {
  TermArena const *ar = ws->arena; NodeRec const &pcn = ar->nodes[pc];
  if (node_op(pcn) == NodeOp::SYM_REF && sym_kind(ar->syms[pcn.a0]) == SymKind::VAR) {
    i32 bi = nop_find_bvar_idx(bsyms, nv, pcn.a0);
    if (bi < 0) { return false; }
    if (ws->targ_scr[bi] == NOP_NONE) { ws->targ_scr[bi] = gc; return true; }
    return ws->val_eid[ws->targ_scr[bi]] == ws->val_eid[gc]; }
  return pc < ws->cap_tr_done && ws->tr_done[pc] != 0u && ws->val_eid[pc] == ws->val_eid[gc]; }
static bool nop_match_pat_node(NopWs *ws, u32 pat_tid, u32 g_tid, const u32 *bsyms, u32 nv) {
  TermArena const *ar = ws->arena;
  NodeRec const &pn = ar->nodes[pat_tid]; NodeOp pop = node_op(pn);
  if (pn.sort_id != ar->nodes[g_tid].sort_id) { return false; }
  if ((pop == NodeOp::SYM_REF && sym_kind(ar->syms[pn.a0]) == SymKind::VAR) ||
      (pat_tid < ws->cap_tr_done && ws->tr_done[pat_tid] != 0u)) {
    return nop_match_leaf(ws, pat_tid, g_tid, bsyms, nv); }
  if (pop == NodeOp::SYM_APP) {
    u32 psy = ar->pool[pn.a0]; u32 pna = pn.a1 - 1u;
    for (u32 a = 0u; a < ws->n_apps; a = a + 1u) {
      NopAppRec const &ap = ws->uf_apps[a];
      if (ap.sym_id != psy || ap.n_args != pna ||
          (ap.tid != g_tid && ws->val_eid[ap.tid] != ws->val_eid[g_tid])) { continue; }
      for (u32 k = 0u; k < nv; k = k + 1u) { ws->em_sv1[k] = ws->targ_scr[k]; }
      bool ok = true;
      for (u32 m = 0u; m < pna && ok; m = m + 1u) {
        u32 pc = ar->pool[pn.a0 + 1u + m]; u32 gc = ar->pool[ap.arg_off + m];
        NodeRec const &pcn = ar->nodes[pc];
        if (nop_match_leaf(ws, pc, gc, bsyms, nv)) { continue; }
        if (node_op(pcn) == NodeOp::SYM_APP) {
          u32 csy = ar->pool[pcn.a0]; u32 cna = pcn.a1 - 1u; bool sub_ok = false;
          for (u32 b = 0u; b < ws->n_apps && !sub_ok; b = b + 1u) {
            NopAppRec const &bp = ws->uf_apps[b];
            if (bp.sym_id != csy || bp.n_args != cna ||
                ws->val_eid[bp.tid] != ws->val_eid[gc]) { continue; }
            for (u32 k = 0u; k < nv; k = k + 1u) { ws->em_sv2[k] = ws->targ_scr[k]; }
            sub_ok = true;
            for (u32 j = 0u; j < cna && sub_ok; j = j + 1u) {
              if (!nop_match_leaf(ws, ar->pool[pcn.a0 + 1u + j], ar->pool[bp.arg_off + j],
                                  bsyms, nv)) { sub_ok = false; } }
            if (!sub_ok) {
              for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv2[k]; } } }
          if (!sub_ok) { ok = false; } } else { ok = false; } }
      if (ok) { return true; }
      for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; } }
  } else if (pop == NodeOp::ARRAY_SELECT) {
    for (u32 s = 0u; s < ws->n_sels; s = s + 1u) {
      NopSelRec const &sr = ws->arr_sels[s];
      if (sr.sel_tid != g_tid && ws->val_eid[sr.sel_tid] != ws->val_eid[g_tid]) { continue; }
      for (u32 k = 0u; k < nv; k = k + 1u) { ws->em_sv1[k] = ws->targ_scr[k]; }
      if (nop_match_leaf(ws, pn.a0, sr.arr_tid, bsyms, nv) &&
          nop_match_leaf(ws, pn.a1, sr.idx_tid, bsyms, nv)) { return true; }
      for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; } } }
  return false; }
static bool nop_try_emit_inst(NopWs *ws, u32 qi, bool only_if_violated) {
  if (ws->err != 0u || qi >= ws->n_quants) { return false; }
  TermArena *ar = ws->arena;
  u32 nv = ws->quants[qi].nv; u32 q_tid = ws->quants[qi].q_tid;
  u32 q_boff = ws->quants[qi].bsym_off; u32 q_body = ws->quants[qi].body_tid;
  u32 q_ex = ws->quants[qi].is_exists; u32 q_nest = ws->quants[qi].has_nested;
  if (nv > 8u) { return false; }
  for (u32 k = 0u; k < nv; k = k + 1u) {
    u32 tk = ws->targ_scr[k]; u32 bsym = ws->q_bsyms[q_boff + k];
    if (tk == NOP_NONE || tk >= ar->n_nodes ||
        ar->nodes[tk].sort_id != ar->syms[bsym].ret_sort) { return false; }
    ws->bsym_scr[k] = bsym; }
  u64 h = fx_mix64(FX_SEED, static_cast<u64>(q_tid));
  for (u32 k = 0u; k < nv; k = k + 1u) { h = fx_mix64(h, static_cast<u64>(ws->targ_scr[k])); }
  auto sr = arena_subst_dag(*ar, q_body, ws->bsym_scr, ws->targ_scr, nv);
  if (!sr.is_ok()) { ws->err = 1u; return false; }
  u32 inst_tid = sr.value_unchecked();
  if (!nop_translate_subdag(ws, inst_tid) || ws->err != 0u) { return false; }
  if (inst_tid >= ws->cap_t2lit || q_tid >= ws->cap_t2lit) { return false; }
  i32 qlit = nop_cpcp_pos_lit(ws, q_tid); i32 ilit = ws->tid_to_lit[inst_tid];
  if (qlit == 0 || ilit == 0 || lit_to_bv(ilit) >= ws->cap_sat) { return false; }
  if (only_if_violated) {
    i8 iv = lit_val(ws, ilit);
    if ((q_ex == 0u && iv > 0) || (q_ex != 0u && iv < 0)) { return false; } }
  if (!nop_dedup_insert(ws, static_cast<u64>(q_tid), h, DEDUP_INST)) { return false; }
  ws->total_insts = ws->total_insts + 1u;
  if (ws->unprov_sat_only != 0u || (q_nest & 1u) != 0u) {
    ws->unprov_sat_only = 1u;
    ws->unit4[0] = (q_ex == 0u) ? -qlit : -nop_cpcp_pos_lit(ws, inst_tid);
    ws->unit4[1] = (q_ex == 0u) ? ilit : qlit; return nop_add_clause(ws, ws->unit4, 2u); }
  u32 opc = (q_ex == 0u) ? STEP_INST : STEP_SKOL; u32 concl = NOP_NONE;
  if (q_ex == 0u) {
    concl = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, q_tid), inst_tid);
    ws->unit4[0] = -qlit; ws->unit4[1] = ilit;
  } else {
    i32 p_inst = nop_cpcp_pos_lit(ws, inst_tid);
    if (p_inst == 0) { return false; }
    concl = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, inst_tid), q_tid);
    ws->unit4[0] = -p_inst; ws->unit4[1] = qlit; }
  ws->u32_scr[0] = q_tid;
  for (u32 k = 0u; k < nv; k = k + 1u) { ws->u32_scr[1u + k] = ws->targ_scr[k]; }
  return concl != NOP_NONE &&
         nop_cpcp_push_step(ws, opc, concl, 0u, ws->u32_scr, nv + 1u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 2u) && nop_add_clause(ws, ws->unit4, 2u); }
static void nop_auto_find_triggers(NopWs *ws, u32 qi) {
  if (ws->err != 0u || qi >= ws->n_quants) { return; }
  TermArena const *ar = ws->arena;
  u32 q_np = ws->quants[qi].n_pats; u32 q_nv = ws->quants[qi].nv;
  u32 q_body = ws->quants[qi].body_tid; u32 q_boff = ws->quants[qi].bsym_off;
  if (q_np > 0u || q_nv > 8u || q_body >= ar->n_nodes) { return; }
  u32 best_t = NOP_NONE; u32 best_cov = 0u;
  for (u32 t = 0u; t <= q_body; t = t + 1u) {
    NodeOp op = node_op(ar->nodes[t]);
    if (op != NodeOp::SYM_APP && op != NodeOp::ARRAY_SELECT) { continue; }
    u32 mask = 0u; bool other_var = false; u32 nc = nop_nch(ar, t);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = nop_ch(ar, t, k); NodeOp cop = node_op(ar->nodes[ch]);
      if (cop == NodeOp::SYM_REF && sym_kind(ar->syms[ar->nodes[ch].a0]) == SymKind::VAR) {
        i32 bi = nop_find_bvar_idx(ws->q_bsyms + q_boff, q_nv, ar->nodes[ch].a0);
        if (bi >= 0) { mask = mask | (1u << static_cast<u32>(bi)); } else { other_var = true; }
      } else if (cop == NodeOp::SYM_APP) {
        u32 snc = nop_nch(ar, ch);
        for (u32 j = 0u; j < snc; j = j + 1u) {
          u32 sc = nop_ch(ar, ch, j);
          if (node_op(ar->nodes[sc]) == NodeOp::SYM_REF &&
              sym_kind(ar->syms[ar->nodes[sc].a0]) == SymKind::VAR) {
            i32 bi2 = nop_find_bvar_idx(ws->q_bsyms + q_boff, q_nv, ar->nodes[sc].a0);
            if (bi2 >= 0) { mask = mask | (1u << static_cast<u32>(bi2)); }
            else { other_var = true; } } } } }
    if (other_var || mask == 0u) { continue; }
    u32 cov = 0u; for (u32 b = 0u; b < q_nv; b = b + 1u) { cov = cov + ((mask >> b) & 1u); }
    if (cov > best_cov) { best_cov = cov; best_t = t; } }
  if (best_t != NOP_NONE && best_cov == q_nv) {
    if (ws->n_q_pats >= ws->cap_q_pats) {
      u64 pp = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->q_pats),
                              &ws->cap_q_pats, ws->n_q_pats + 4u, 4ULL);
      if (pp == 0ULL) { return; }
      ws->q_pats = reinterpret_cast<u32 *>(pp); }
    ws->quants[qi].pat_off = ws->n_q_pats; ws->q_pats[ws->n_q_pats] = best_t;
    ws->n_q_pats = ws->n_q_pats + 1u; ws->quants[qi].n_pats = 1u; } }
bool nop_instantiate_round(NopWs *ws, u32 max_inst) {
  if (ws->n_quants == 0u || ws->err != 0u) { return false; }
  if (!nop_collect_cands(ws) || ws->err != 0u) { ws->sat_incomplete = 1u; return false; }
  TermArena *ar = ws->arena; u32 added = 0u; u32 nq_snap = ws->n_quants;
  ws->need_sat_wit = 0u; ws->sat_incomplete = 0u;
  for (u32 pass = 0u; pass < 2u && ws->err == 0u; pass = pass + 1u) {
    for (u32 qi = 0u; qi < nq_snap && added < max_inst && ws->err == 0u; qi = qi + 1u) {
      if (pass == 0u) { nop_auto_find_triggers(ws, qi); }
    if (ws->err != 0u) { break; }
    u32 q_tid = ws->quants[qi].q_tid; u32 q_body = ws->quants[qi].body_tid;
    u32 q_boff = ws->quants[qi].bsym_off; u32 q_nv = ws->quants[qi].nv;
    u32 q_ex = ws->quants[qi].is_exists; u32 q_nest = ws->quants[qi].has_nested;
    u32 q_poff = ws->quants[qi].pat_off; u32 q_np = ws->quants[qi].n_pats;
    if (q_tid >= ws->cap_t2lit) { continue; }
    i32 qlit = ws->tid_to_lit[q_tid];
    if (qlit == 0 || lit_to_bv(qlit) >= ws->cap_sat) { continue; }
    i8 qval = lit_val(ws, qlit);
    if (qval == 0) { ws->sat_incomplete = 1u; added = added + 1u; continue; }
    bool univ_pol = (q_ex == 0u && qval > 0) || (q_ex != 0u && qval < 0);
    if (!univ_pol) {
      if (pass == 0u && ((q_ex != 0u && qval > 0) || (q_ex == 0u && qval < 0))) {
        if (ws->unprov_sat_only == 0u) { ws->need_sat_wit = 1u; continue; }
        if (q_nv > 3u) { ws->sat_incomplete = 1u; continue; }
        bool ok_dom = true; u32 tot = 1u;
        for (u32 v = 0u; v < q_nv; v = v + 1u) {
          ws->qi_vs[v] = ar->syms[ws->q_bsyms[q_boff + v]].ret_sort; u32 c = 0u;
          for (u32 i = 0u; i < ws->n_cands && c < 12u; i = i + 1u) {
            if (ws->cand_sorts[i] == ws->qi_vs[v]) {
              ws->qi_vl[v * 32u + c] = ws->cands[i]; c = c + 1u; } }
          if (c == 0u) { ok_dom = false; break; }
          ws->qi_vc[v] = c; ws->qi_vi[v] = 0u; tot = tot * c; }
        if (!ok_dom || tot > 64u) { ws->sat_incomplete = 1u; continue; }
        bool already_sat = false; u32 clen = 1u; ws->wit_scr[0] = (q_ex != 0u) ? -qlit : qlit;
        for (u32 st = 0u; st < tot && ws->err == 0u; st = st + 1u) {
          for (u32 v = 0u; v < q_nv; v = v + 1u) {
            ws->bsym_scr[v] = ws->q_bsyms[q_boff + v];
            ws->targ_scr[v] = ws->qi_vl[v * 32u + ws->qi_vi[v]]; }
          auto sr = arena_subst_dag(*ar, q_body, ws->bsym_scr, ws->targ_scr, q_nv);
          if (!sr.is_ok() || !nop_translate_subdag(ws, sr.value_unchecked()) || ws->err != 0u) {
            ws->sat_incomplete = 1u; break; }
          u32 stid = sr.value_unchecked();
          i32 il = (stid < ws->cap_t2lit) ? ws->tid_to_lit[stid] : 0;
          if (il == 0 || lit_to_bv(il) >= ws->cap_sat) { ws->sat_incomplete = 1u; break; }
          i32 wlit = (q_ex != 0u) ? il : -il;
          if (lit_val(ws, wlit) > 0) { already_sat = true; break; }
          ws->wit_scr[clen] = wlit; clen = clen + 1u; u32 carry = 1u;
          for (u32 v = 0u; v < q_nv && carry != 0u; v = v + 1u) {
            ws->qi_vi[v] = ws->qi_vi[v] + 1u;
            if (ws->qi_vi[v] < ws->qi_vc[v]) { carry = 0u; } else { ws->qi_vi[v] = 0u; } } }
        if (!already_sat && ws->sat_incomplete == 0u) {
          u64 kh = static_cast<u64>(q_tid) | (static_cast<u64>(tot) << 32ULL);
          if (nop_dedup_insert(ws, kh, 0xABCDULL, DEDUP_INST)) {
            nop_add_clause(ws, ws->wit_scr, clen); added = added + 1u;
          } else { ws->sat_incomplete = 1u; } } }
      continue; }
      if (q_nest != 0u) {
        ws->sat_incomplete = 1u;
        if ((q_nest & 1u) != 0u && ws->unprov_sat_only == 0u) {
          ws->need_sat_wit = 1u; continue; } }
      if (q_nv > 8u) { ws->sat_incomplete = 1u; continue; }
      if (pass == 0u) {
        if (q_np < 1u || q_np > 2u) { continue; }
        u32 q_lim = added + 16u; if (q_lim > max_inst) { q_lim = max_inst; }
        u32 p0 = ws->q_pats[q_poff];
        u32 np0 = (node_op(ar->nodes[p0]) == NodeOp::ARRAY_SELECT) ? ws->n_sels : ws->n_apps;
        for (u32 a0 = 0u; a0 < np0 && added < q_lim && ws->err == 0u; a0 = a0 + 1u) {
          u32 g0 = (node_op(ar->nodes[p0]) == NodeOp::ARRAY_SELECT)
                     ? ws->arr_sels[a0].sel_tid : ws->uf_apps[a0].tid;
          for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = NOP_NONE; }
          if (!nop_match_pat_node(ws, p0, g0, ws->q_bsyms + q_boff, q_nv)) { continue; }
          if (q_np == 1u) {
            if (nop_try_emit_inst(ws, qi, ws->inst_rounds > 0u)) { added = added + 1u; }
          } else {
            u32 p1 = ws->q_pats[q_poff + 1u];
            u32 np1 = (node_op(ar->nodes[p1]) == NodeOp::ARRAY_SELECT) ? ws->n_sels : ws->n_apps;
            for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->em_sv0[k] = ws->targ_scr[k]; }
            for (u32 a1 = 0u; a1 < np1 && added < q_lim && ws->err == 0u; a1 = a1 + 1u) {
              for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv0[k]; }
              u32 g1 = (node_op(ar->nodes[p1]) == NodeOp::ARRAY_SELECT)
                         ? ws->arr_sels[a1].sel_tid : ws->uf_apps[a1].tid;
              if (nop_match_pat_node(ws, p1, g1, ws->q_bsyms + q_boff, q_nv)) {
                if (nop_try_emit_inst(ws, qi, true)) { added = added + 1u; } } } } }
      } else if (q_nv <= 4u && (q_np == 0u || added == 0u)) {
        bool ok_dom = true;
        u32 cap_per = (q_nv == 1u) ? 32u : ((q_nv == 2u) ? 12u : ((q_nv == 3u) ? 5u : 3u));
        bool inf_dom = false;
        for (u32 v = 0u; v < q_nv; v = v + 1u) {
          u32 vs = ar->syms[ws->q_bsyms[q_boff + v]].ret_sort; u32 c = 0u;
          if (vs != ar->sid_bool) { inf_dom = true; }
          for (u32 i = 0u; i < ws->n_cands && c < cap_per; i = i + 1u) {
            if (ws->cand_sorts[i] == vs) { ws->qi_vl[v * 32u + c] = ws->cands[i]; c = c + 1u; } }
          if (c == 0u) { ok_dom = false; break; }
          ws->qi_vc[v] = c; ws->qi_vi[v] = 0u; }
        if (q_np == 0u && inf_dom) { ws->sat_incomplete = 1u; }
        if (!ok_dom) { ws->sat_incomplete = 1u; continue; }
        u32 lim = 1u; for (u32 v = 0u; v < q_nv; v = v + 1u) { lim = lim * ws->qi_vc[v]; }
        u32 q_lim = added + 8u; if (q_lim > max_inst) { q_lim = max_inst; }
        u32 checked = 0u;
        for (u32 st = 0u; st < lim && added < q_lim && ws->err == 0u; st = st + 1u) {
          checked = checked + 1u;
          for (u32 v = 0u; v < q_nv; v = v + 1u) {
            ws->targ_scr[v] = ws->qi_vl[v * 32u + ws->qi_vi[v]]; }
          if (nop_try_emit_inst(ws, qi, true)) { added = added + 1u; }
          u32 carry = 1u;
          for (u32 v = 0u; v < q_nv && carry != 0u; v = v + 1u) {
            ws->qi_vi[v] = ws->qi_vi[v] + 1u;
            if (ws->qi_vi[v] < ws->qi_vc[v]) { carry = 0u; } else { ws->qi_vi[v] = 0u; } } }
        if (checked < lim) { ws->sat_incomplete = 1u; }
      } else if (q_nv > 4u && q_np == 0u) { ws->sat_incomplete = 1u; } } }
  if (ws->unprov_sat_only != 0u) { ws->sat_incomplete = 1u; }
  if (added > 0u) { ws->inst_rounds = ws->inst_rounds + 1u; }
  return added > 0u; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_theories "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_check_neq_model(NopWs *ws) {
  TermArena *ar = ws->arena; u32 snap_eq = ws->n_eqs; u32 added = 0u;
  for (u32 i = 0u; i < snap_eq && added < 32u; i = i + 1u) {
    u32 sk = ws->eq_recs[i].sort_kind; u32 bv = ws->eq_recs[i].bv;
    if ((sk != 1u && sk != 2u) || ws->assign[bv] >= 0) { continue; }
    u32 u = ws->eq_recs[i].lhs_tid; u32 v = ws->eq_recs[i].rhs_tid;
    if (ws->val_eid[u] != ws->val_eid[v]) { continue; }
    if (!nop_dedup_insert(ws, u, v, DEDUP_NEQ)) { continue; }
    NodeOp lt_op = (ar->nodes[u].sort_id == ar->sid_real) ? NodeOp::REAL_LT : NodeOp::INT_LT;
    auto lr = arena_mk_binary(*ar, lt_op, u, v, ar->sid_bool);
    auto gr = arena_mk_binary(*ar, lt_op, v, u, ar->sid_bool);
    if (!lr.is_ok() || !gr.is_ok()) { ws->err = 1u; return true; }
    u32 lt_t = lr.value_unchecked(); u32 gt_t = gr.value_unchecked();
    if (!nop_ensure_tid_cap(ws, gt_t + 2u)) { return true; }
    u32 blt = nop_mk_cmp_bvar(ws, lt_t, u, v, true);
    u32 bgt = nop_mk_cmp_bvar(ws, gt_t, v, u, true);
    if (blt == NOP_NONE || bgt == NOP_NONE) { ws->err = 1u; return true; }
    ws->tid_to_lit[lt_t] = bv_pos_lit(blt); ws->tr_done[lt_t] = 1u;
    ws->tid_to_lit[gt_t] = bv_pos_lit(bgt); ws->tr_done[gt_t] = 1u;
    u32 tri = nop_mk_or3_tid(ws, ws->bvars[bv].tid, lt_t, gt_t);
    ws->unit4[0] = bv_pos_lit(bv); ws->unit4[1] = bv_pos_lit(blt); ws->unit4[2] = bv_pos_lit(bgt);
    if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 3u); }
    else if (!nop_cpcp_assume_taut(ws, tri, ws->unit4, 3u)) { ws->err = 1u; return true; }
    added = added + 1u; }
  return added > 0u; }
bool nop_check_dist_model(NopWs *ws) {
  TermArena const *ar = ws->arena;
  for (u32 d = 0u; d < ws->n_dists; d = d + 1u) {
    u32 tid = ws->dists[d].tid; u32 bv = ws->dists[d].bv; u32 nc = nop_nch(ar, tid);
    if (ws->assign[bv] > 0) {
      for (u32 i = 0u; i < nc; i = i + 1u) {
        u32 ci = nop_ch(ar, tid, i);
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          u32 cj = nop_ch(ar, tid, j);
          if (ws->val_eid[ci] != ws->val_eid[cj]) { continue; }
          if (ws->unprov_sat_only == 0u) { ws->need_sat_wit = 1u; return false; }
          if (!nop_dedup_insert(ws, (static_cast<u64>(tid) << 32) | i, j, DEDUP_DIST)) { continue; }
          i32 eql = nop_mk_eq_lit(ws, ci, cj);
          if (eql == 0) { ws->err = 1u; return true; }
          ws->unit4[0] = bv_neg_lit(bv); ws->unit4[1] = -eql;
          nop_add_clause(ws, ws->unit4, 2u); return true; } }
    } else if (ws->assign[bv] < 0 && nc <= 16u) {
      bool any_eq = false;
      for (u32 i = 0u; i < nc && !any_eq; i = i + 1u) {
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          if (ws->val_eid[nop_ch(ar, tid, i)] == ws->val_eid[nop_ch(ar, tid, j)]) { any_eq = true; }
        } }
      if (any_eq) { continue; }
      if (ws->unprov_sat_only == 0u) { ws->need_sat_wit = 1u; return false; }
      if (!nop_dedup_insert(ws, tid, 0xDEADULL, DEDUP_DIST)) { continue; }
      u32 np = (nc * (nc - 1u)) / 2u;
      if (!nop_ensure_conf_scr(ws, np + 2u)) { return true; }
      ws->conf_scr[0] = bv_pos_lit(bv); u32 k = 1u;
      for (u32 i = 0u; i < nc; i = i + 1u) {
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          i32 eql = nop_mk_eq_lit(ws, nop_ch(ar, tid, i), nop_ch(ar, tid, j));
          if (eql == 0) { ws->err = 1u; return true; }
          ws->conf_scr[k] = eql; k = k + 1u; } }
      nop_add_clause(ws, ws->conf_scr, k); return true; } }
  return false; }
static bool nop_emit_cc_cong(NopWs *ws, u32 ia, u32 ib, const i32 *cl_lits, u32 clen) {
  TermArena *ar = ws->arena;
  NopAppRec const &a = ws->uf_apps[ia]; NopAppRec const &b = ws->uf_apps[ib];
  if (clen < 1u || a.n_args == 0u || a.n_args > 2u || !nop_ensure_aux_u32(ws, clen + 16u)) {
    ws->err = 1u; return false; }
  u32 *dtids = ws->aux_u32; u32 *leaves = ws->aux_u32 + clen; u32 *aidx = leaves + 6u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    i32 lk = cl_lits[k]; u32 atid = ws->bvars[lit_to_bv(lk)].tid;
    dtids[k] = (lk > 0) ? atid : nop_mk_not_tid(ws, atid);
    if (dtids[k] == NOP_NONE) { return false; } }
  u32 concl = (clen == 1u) ? dtids[0] : ((clen == 2u) ? nop_mk_or2_tid(ws, dtids[0], dtids[1])
                                                      : NOP_NONE);
  if (clen > 2u) {
    auto r = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, clen), ar->sid_bool);
    if (r.is_ok() && nop_ensure_tid_cap(ws, r.value_unchecked() + 1u)) {
      concl = r.value_unchecked(); } }
  if (concl == NOP_NONE) { return false; }
  u32 nl = 0u; u32 neq = 0u;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
    u32 la = NOP_NONE; u32 lb = NOP_NONE;
    for (u32 x = 0u; x < nl; x = x + 1u) {
      if (leaves[x] == ua) { la = x; }
      if (leaves[x] == ub) { lb = x; } }
    if (la == NOP_NONE) { la = nl; leaves[nl] = ua; nl = nl + 1u; }
    if (ub == ua) { lb = la; } else if (lb == NOP_NONE) { lb = nl; leaves[nl] = ub; nl += 1u; }
    aidx[m] = la; aidx[2u + m] = lb;
    if (la != lb) { neq = neq + 1u; } }
  u32 u_a = nl; u32 u_b = nl + 1u; u32 n_cc = nl + 2u; u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * neq) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (end_off > ws->cap_cert_aux) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                           &ws->cap_cert_aux, end_off, 1ULL);
    if (p == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(p); }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, neq);         write_u32_le(cp + 16ULL, u_a);
  write_u32_le(cp + 20ULL, u_b);
  for (u32 u = 0u; u < nl; u = u + 1u) {
    write_u32_le(cp + static_cast<u64>(6u + 4u * u + 1u) * 4ULL, leaves[u]);
    write_u32_le(mp + static_cast<u64>(u) * 4ULL, leaves[u]); }
  u8 *pa = cp + static_cast<u64>(6u + 4u * u_a) * 4ULL;
  write_u32_le(pa + 0ULL, a.n_args); write_u32_le(pa + 4ULL, a.sym_id);
  write_u32_le(pa + 8ULL, aidx[0]);  write_u32_le(pa + 12ULL, (a.n_args == 2u) ? aidx[1] : 0u);
  write_u32_le(mp + static_cast<u64>(u_a) * 4ULL, a.tid);
  u8 *pb = cp + static_cast<u64>(6u + 4u * u_b) * 4ULL;
  write_u32_le(pb + 0ULL, b.n_args); write_u32_le(pb + 4ULL, b.sym_id);
  write_u32_le(pb + 8ULL, aidx[2]);  write_u32_le(pb + 12ULL, (b.n_args == 2u) ? aidx[3] : 0u);
  write_u32_le(mp + static_cast<u64>(u_b) * 4ULL, b.tid); u32 ep = 6u + 4u * n_cc;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    if (aidx[m] != aidx[2u + m]) {
      write_u32_le(cp + static_cast<u64>(ep) * 4ULL, aidx[m]);
      write_u32_le(cp + static_cast<u64>(ep + 1u) * 4ULL, aidx[2u + m]); ep = ep + 2u; } }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc;
  return nop_cpcp_push_step(ws, STEP_SUB_CC, concl, 0u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, cl_lits, clen); }
bool nop_check_uf_model(NopWs *ws) {
  TermArena const *ar = ws->arena; u32 snap_app = ws->n_apps; u32 added = 0u;
  for (u32 i = 0u; i < snap_app && added < 32u; i = i + 1u) {
    NopAppRec const &a = ws->uf_apps[i];
    for (u32 j = i + 1u; j < snap_app && added < 32u; j = j + 1u) {
      NopAppRec const &b = ws->uf_apps[j];
      if (a.sym_id != b.sym_id || a.n_args != b.n_args ||
          ws->val_eid[a.tid] == ws->val_eid[b.tid]) { continue; }
      bool eq_args = true;
      for (u32 m = 0u; m < a.n_args; m = m + 1u) {
        if (ws->val_eid[ar->pool[a.arg_off + m]] != ws->val_eid[ar->pool[b.arg_off + m]]) {
          eq_args = false; break; } }
      if (!eq_args) { continue; }
      if (a.n_args > 2u && ws->unprov_sat_only == 0u) { ws->need_sat_wit = 1u; continue; }
      if (!nop_dedup_insert(ws, i, j, DEDUP_CC)) { continue; }
      if (!nop_ensure_conf_scr(ws, a.n_args + 2u)) { return true; }
      u32 clen = 0u;
      for (u32 m = 0u; m < a.n_args; m = m + 1u) {
        u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
        if (ua == ub) { continue; }
        i32 eql = nop_mk_eq_lit(ws, ua, ub);
        if (eql <= 0) { ws->err = 1u; return true; }
        ws->conf_scr[clen] = -eql; clen = clen + 1u; }
      i32 eqr = nop_mk_eq_lit(ws, a.tid, b.tid);
      if (eqr <= 0) { ws->err = 1u; return true; }
      ws->conf_scr[clen] = eqr; clen = clen + 1u;
      if (ws->unprov_sat_only == 0u && !nop_emit_cc_cong(ws, i, j, ws->conf_scr, clen)) {
        ws->err = 1u; return true; }
      nop_add_clause(ws, ws->conf_scr, clen); added = added + 1u; } }
  return added > 0u; }
static u32 nop_mk_select(NopWs *ws, u32 arr_tid, u32 idx_tid) {
  TermArena *ar = ws->arena; u32 asid = ar->nodes[arr_tid].sort_id;
  auto r = arena_mk_binary(*ar, NodeOp::ARRAY_SELECT, arr_tid, idx_tid, ar->sorts[asid].b);
  if (!r.is_ok()) { ws->err = 1u; return NOP_NONE; }
  u32 st = r.value_unchecked();
  if (!nop_translate_subdag(ws, st)) { return NOP_NONE; }
  return st; }
static bool nop_emit_arr_cl(NopWs *ws, u32 opc, i32 l0, i32 l1, u32 nl) {
  if (l0 == 0 || (nl > 1u && l1 == 0)) { ws->err = 1u; return false; }
  if (ws->n_arr_lemmas >= 32768u) { ws->sat_incomplete = 1u; return false; }
  ws->n_arr_lemmas = ws->n_arr_lemmas + 1u; ws->unit4[0] = l0; ws->unit4[1] = l1;
  if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->unit4, nl); }
  u32 t0 = ws->bvars[lit_to_bv(l0)].tid; u32 d0 = (l0 > 0) ? t0 : nop_mk_not_tid(ws, t0);
  if (nl == 1u) { return nop_cpcp_emit_cl(ws, opc, d0, ws->unit4, 1u); }
  u32 t1 = ws->bvars[lit_to_bv(l1)].tid; u32 d1 = (l1 > 0) ? t1 : nop_mk_not_tid(ws, t1);
  return nop_cpcp_emit_cl(ws, opc, nop_mk_or2_tid(ws, d0, d1), ws->unit4, 2u); }
static u32 nop_walk_arr_sel(NopWs *ws, u32 a_tid, u32 j_tid) {
  u32 cur = a_tid;
  while (cur < ws->cap_ufp && ws->uf_parent[cur] != cur && ws->arr_added < 128u) {
    u32 peer = ws->uf_parent[cur]; i32 elit = ws->uf_edge_lit[cur];
    if (elit == 0 || peer == cur) { break; }
    u32 sc = nop_mk_select(ws, cur, j_tid); u32 sp = nop_mk_select(ws, peer, j_tid);
    if (sc == NOP_NONE || sp == NOP_NONE) { return NOP_NONE; }
    if (nop_dedup_insert(ws, (sc < sp) ? sc : sp, (sc < sp) ? sp : sc, DEDUP_CONG)) {
      i32 eqs = nop_mk_eq_lit(ws, sc, sp);
      if (eqs <= 0 || !nop_emit_arr_cl(ws, STEP_ARR_ROW1, -elit, eqs, 2u)) { return NOP_NONE; }
      ws->arr_added = ws->arr_added + 1u; }
    cur = peer; }
  return cur; }
bool nop_arr_check_model(NopWs *ws) {
  if (ws->n_sels == 0u && ws->n_stos == 0u && ws->n_cons == 0u && ws->n_eqs == 0u) {
    return false; }
  TermArena *ar = ws->arena; ws->arr_added = 0u;
  u32 snap_nn = ar->n_nodes; u32 snap_sel = ws->n_sels;
  u32 snap_con = ws->n_cons; u32 snap_sto = ws->n_stos; u32 snap_eq = ws->n_eqs;
  for (u32 wi = 0u; wi < snap_sto && ws->arr_added < 128u; wi = wi + 1u) {
    u32 st = ws->arr_stos[wi].sto_tid; u32 it = ws->arr_stos[wi].idx_tid;
    u32 vt = ws->arr_stos[wi].val_tid; u32 sw = nop_mk_select(ws, st, it);
    if (sw != NOP_NONE && nop_dedup_insert(ws, sw, vt, DEDUP_ROW1)) {
      i32 eqv = nop_mk_eq_lit(ws, sw, vt);
      if (eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, eqv, 0, 1u)) {
        ws->arr_added = ws->arr_added + 1u; } } }
  u32 snap_app = ws->n_apps;
  for (u32 i = 0u; i < snap_app && ws->arr_added < 128u; i = i + 1u) {
    for (u32 j = i + 1u; j < snap_app && ws->arr_added < 128u; j = j + 1u) {
      NopAppRec const &a = ws->uf_apps[i]; NopAppRec const &b = ws->uf_apps[j];
      if (a.sym_id != b.sym_id || a.n_args != b.n_args) { continue; }
      for (u32 m = 0u; m < a.n_args; m = m + 1u) {
        u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
        if (ua != ub && ar->sorts[ar->nodes[ua].sort_id].kind == 4u &&
            ws->val_eid[ua] != ws->val_eid[ub] &&
            nop_dedup_insert(ws, (ua < ub) ? ua : ub, (ua < ub) ? ub : ua, 9u)) {
          if (nop_mk_eq_lit(ws, ua, ub) > 0) { ws->arr_added = ws->arr_added + 1u; } } } } }
  for (u32 si = 0u; si < ws->n_sels && ws->arr_added < 128u; si = si + 1u) {
    u32 sel_t = ws->arr_sels[si].sel_tid; u32 arr_t = ws->arr_sels[si].arr_tid;
    u32 j_t = ws->arr_sels[si].idx_tid;   u32 asort = ws->arr_sels[si].arr_sort;
    if (arr_t >= snap_nn || j_t >= snap_nn) { continue; }
    for (u32 ci = 0u; ci < snap_con && ws->arr_added < 128u; ci = ci + 1u) {
      if (ws->arr_cons[ci].arr_sort != asort ||
          ws->val_eid[arr_t] != ws->val_eid[ws->arr_cons[ci].con_tid]) { continue; }
      u32 ct = ws->arr_cons[ci].con_tid; u32 vt = ws->arr_cons[ci].val_tid;
      if (nop_walk_arr_sel(ws, arr_t, j_t) == NOP_NONE ||
          nop_walk_arr_sel(ws, ct, j_t) == NOP_NONE) { return true; }
      u32 sc = nop_mk_select(ws, ct, j_t);
      if (sc == NOP_NONE) { return true; }
      if ((sel_t >= snap_nn || sc >= snap_nn || ws->val_eid[sel_t] != ws->val_eid[vt]) &&
          nop_dedup_insert(ws, sc, vt, DEDUP_ROW1)) {
        i32 eqv = nop_mk_eq_lit(ws, sc, vt);
        if (eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, eqv, 0, 1u)) {
          ws->arr_added = ws->arr_added + 1u; } } }
    for (u32 wi = 0u; wi < snap_sto && ws->arr_added < 128u; wi = wi + 1u) {
      if (ws->arr_stos[wi].arr_sort != asort ||
          ws->val_eid[arr_t] != ws->val_eid[ws->arr_stos[wi].sto_tid]) { continue; }
      u32 st = ws->arr_stos[wi].sto_tid; u32 bt = ws->arr_stos[wi].base_tid;
      u32 it = ws->arr_stos[wi].idx_tid; u32 vt = ws->arr_stos[wi].val_tid;
      if (nop_walk_arr_sel(ws, arr_t, j_t) == NOP_NONE ||
          nop_walk_arr_sel(ws, st, j_t) == NOP_NONE) { return true; }
      u32 sw = nop_mk_select(ws, st, j_t);
      if (sw == NOP_NONE) { return true; }
      if (ws->val_eid[it] == ws->val_eid[j_t]) {
        if ((sel_t >= snap_nn || sw >= snap_nn || ws->val_eid[sel_t] != ws->val_eid[vt]) &&
            nop_dedup_insert(ws, sw, vt, DEDUP_ROW1)) {
          i32 eqv = nop_mk_eq_lit(ws, sw, vt);
          if (it == j_t) {
            if (eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, eqv, 0, 1u)) {
              ws->arr_added = ws->arr_added + 1u; }
          } else {
            i32 eqi = nop_mk_eq_lit(ws, it, j_t);
            if (eqi > 0 && eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, -eqi, eqv, 2u)) {
              ws->arr_added = ws->arr_added + 1u; } } } } else {
        u32 sr = nop_mk_select(ws, bt, j_t);
        if (sr == NOP_NONE) { return true; }
        if ((sel_t >= snap_nn || sr >= snap_nn || sw >= snap_nn ||
             ws->val_eid[sel_t] != ws->val_eid[sr]) &&
            nop_dedup_insert(ws, sw, sr, DEDUP_ROW2)) {
          i32 eqi = nop_mk_eq_lit(ws, it, j_t); i32 eqr = nop_mk_eq_lit(ws, sw, sr);
          if (eqi > 0 && eqr > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW, eqi, eqr, 2u)) {
            ws->arr_added = ws->arr_added + 1u; } } } } }
  for (u32 i = 0u; i < snap_sel && ws->arr_added < 128u; i = i + 1u) {
    for (u32 j = i + 1u; j < snap_sel && ws->arr_added < 128u; j = j + 1u) {
      NopSelRec const &s1 = ws->arr_sels[i]; NopSelRec const &s2 = ws->arr_sels[j];
      if (s1.arr_sort != s2.arr_sort || ws->val_eid[s1.arr_tid] != ws->val_eid[s2.arr_tid] ||
          ws->val_eid[s1.idx_tid] != ws->val_eid[s2.idx_tid] ||
          ws->val_eid[s1.sel_tid] == ws->val_eid[s2.sel_tid]) { continue; }
      u32 r = nop_walk_arr_sel(ws, s1.arr_tid, s1.idx_tid);
      if (r == NOP_NONE || nop_walk_arr_sel(ws, s2.arr_tid, s2.idx_tid) == NOP_NONE) {
        return true; }
      if (s1.idx_tid != s2.idx_tid) {
        u32 sr1 = nop_mk_select(ws, r, s1.idx_tid); u32 sr2 = nop_mk_select(ws, r, s2.idx_tid);
        if (sr1 == NOP_NONE || sr2 == NOP_NONE) { return true; }
        if (nop_dedup_insert(ws, (sr1 < sr2) ? sr1 : sr2, (sr1 < sr2) ? sr2 : sr1, DEDUP_CONG)) {
          i32 eqi = nop_mk_eq_lit(ws, s1.idx_tid, s2.idx_tid);
          i32 eqs = nop_mk_eq_lit(ws, sr1, sr2);
          if (eqi > 0 && eqs > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, -eqi, eqs, 2u)) {
            ws->arr_added = ws->arr_added + 1u; } } } } }
  for (u32 i = 0u; i < snap_eq && ws->arr_added < 128u; i = i + 1u) {
    if (ws->eq_recs[i].sort_kind != 4u || ws->assign[ws->eq_recs[i].bv] >= 0) { continue; }
    u32 a = ws->eq_recs[i].lhs_tid; u32 b = ws->eq_recs[i].rhs_tid;
    if (!nop_dedup_insert(ws, a, b, DEDUP_EXT)) { continue; }
    u32 asid = ar->nodes[a].sort_id;
    auto kr = arena_mk_binary(*ar, NodeOp::ARRAY_DEQ_DIFF, a, b, ar->sorts[asid].a);
    if (!kr.is_ok()) { ws->err = 1u; return true; }
    u32 kt = kr.value_unchecked();
    u32 sa = nop_mk_select(ws, a, kt); u32 sb = nop_mk_select(ws, b, kt);
    if (sa == NOP_NONE || sb == NOP_NONE) { return true; }
    i32 eqab = bv_pos_lit(ws->eq_recs[i].bv); i32 eqs = nop_mk_eq_lit(ws, sa, sb);
    if (eqs > 0 && nop_emit_arr_cl(ws, STEP_ARR_EXT, eqab, -eqs, 2u)) {
      ws->arr_added = ws->arr_added + 1u; } }
  return ws->arr_added > 0u; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_solver "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
static inline void nop_bump_act(NopWs *ws, u32 bv) {
  ws->var_act[bv] = ws->var_act[bv] + ws->act_inc;
  if (ws->var_act[bv] > 0x40000000u) {
    for (u32 i = 0u; i < ws->n_bvars; i = i + 1u) { ws->var_act[i] = ws->var_act[i] >> 1u; }
    ws->act_inc = (ws->act_inc >> 1u) | 1u; } }
static u32 nop_bcp_2wl(NopWs *ws) {
  ws->prop_conf_cl = NOP_NONE;
  if (ws->unsat_lvl0 != 0u) { return 3u; }
  while (ws->qhead < ws->trail_len) {
    i32 p = ws->trail[ws->qhead]; ws->qhead = ws->qhead + 1u;
    NopBVar const &b = ws->bvars[lit_to_bv(p)]; u32 hid = (p > 0) ? b.pos_hyp : b.neg_hyp;
    if (hid != NOP_NONE) {
      ws->t_dirty = 1u;
      if (sundance_lira_assert_hyp(ws->ctx_h, hid) == 0u) { return 1u; } }
    u32 fwl = lit_wl_idx(-p); u32 cur = ws->w_head[fwl]; u32 prev = NOP_NONE;
    while (cur != NOP_NONE) {
      u32 nxt = ws->w_next[cur]; u32 cid = cur >> 1u; u32 slot = cur & 1u;
      u32 off = ws->clauses[cid].off; u32 len = ws->clauses[cid].len;
      i32 other = ws->cl_lits[off + (slot ^ 1u)]; i8 oval = lit_val(ws, other);
      if (oval > 0) { prev = cur; cur = nxt; continue; }
      u32 rep = 0u;
      for (u32 k = 2u; k < len; k = k + 1u) {
        if (lit_val(ws, ws->cl_lits[off + k]) >= 0) { rep = k; break; } }
      if (rep != 0u) {
        if (prev == NOP_NONE) { ws->w_head[fwl] = nxt; } else { ws->w_next[prev] = nxt; }
        i32 nl = ws->cl_lits[off + rep];
        ws->cl_lits[off + rep] = ws->cl_lits[off + slot]; ws->cl_lits[off + slot] = nl;
        u32 wi = lit_wl_idx(nl); ws->w_next[cur] = ws->w_head[wi]; ws->w_head[wi] = cur;
        cur = nxt; continue; }
      prev = cur;
      if (oval < 0) { ws->prop_conf_cl = cid; return 2u; }
      nop_enqueue(ws, other, cid); cur = nxt; } }
  return 0u; }
static u32 nop_analyze(NopWs *ws, const i32 *init_lits, u32 n_init) {
  u32 max_lvl = 0u;
  for (u32 i = 0u; i < n_init; i = i + 1u) {
    u32 vl = ws->var_lvl[lit_to_bv(init_lits[i])]; if (vl > max_lvl) { max_lvl = vl; } }
  if (n_init == 0u || max_lvl == 0u) { return 1u; }
  if (max_lvl < ws->cur_lvl) { nop_backtrack(ws, max_lvl); }
  u32 out_len = 1u; u32 path_c = 0u;
  for (u32 i = 0u; i < ws->n_bvars; i = i + 1u) { ws->ana_seen[i] = 0u; }
  for (u32 i = 0u; i < n_init; i = i + 1u) {
    i32 l = init_lits[i]; u32 bv = lit_to_bv(l);
    if (ws->ana_seen[bv] == 0u) {
      ws->ana_seen[bv] = 1u; nop_bump_act(ws, bv);
      if (ws->var_lvl[bv] == max_lvl) { path_c = path_c + 1u; } else if (ws->var_lvl[bv] > 0u) {
        if (!nop_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = l; out_len = out_len + 1u; } } }
  u32 idx = ws->trail_len; i32 uip = 0;
  while (idx > 0u) {
    idx = idx - 1u; i32 p = ws->trail[idx]; u32 pv = lit_to_bv(p);
    if (ws->ana_seen[pv] == 0u) { continue; }
    ws->ana_seen[pv] = 0u; path_c = path_c - 1u; u32 rcl = ws->reason[pv];
    if (path_c == 0u || rcl == NOP_NONE) { uip = -p; break; }
    u32 roff = ws->clauses[rcl].off; u32 rlen = ws->clauses[rcl].len;
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      i32 q = ws->cl_lits[roff + k]; u32 qv = lit_to_bv(q);
      if (qv == pv || ws->ana_seen[qv] != 0u || ws->var_lvl[qv] == 0u) { continue; }
      ws->ana_seen[qv] = 1u; nop_bump_act(ws, qv);
      if (ws->var_lvl[qv] == max_lvl) { path_c = path_c + 1u; } else {
        if (!nop_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = q; out_len = out_len + 1u; } } }
  if (uip == 0 || !nop_ensure_conf_scr(ws, 1u)) { return 2u; }
  ws->conf_scr[0] = uip; ws->act_inc = ws->act_inc + (ws->act_inc >> 4u) + 1u;
  ws->confl_rst = ws->confl_rst + 1u; return nop_add_clause(ws, ws->conf_scr, out_len) ? 0u : 2u;
}
static bool nop_record_bb_leaves(NopWs *ws, const i32 *cl_lits, const u32 *base_dt, u32 nc) {
  TermArena *ar = ws->arena;
  u32 n_fn = sundance_lira_get_bb_node(ws->ctx_h, 0u, ws->bb_info5, &ws->bb_mag_out);
  if (n_fn < 2u || n_fn > 1024u || !nop_ensure_aux_u32(ws, 5u * n_fn + 2u * nc + 416u)) {
    return false; }
  u32 *sp_pos = ws->aux_u32; u32 *sp_neg = sp_pos + n_fn; u32 *sp_bv = sp_neg + n_fn;
  u32 *sp_l = sp_bv + n_fn;  u32 *sp_r = sp_l + n_fn;     u32 *dfs_n = sp_r + n_fn;
  u32 *dfs_p = dfs_n + 66u;  u32 *pth_n = dfs_p + 66u;    u32 *pth_d = pth_n + 66u;
  u32 *l_dt = pth_d + 66u;   i32 *l_cl = reinterpret_cast<i32 *>(l_dt + nc + 68u);
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (sundance_lira_get_bb_node(ws->ctx_h, i, ws->bb_info5, &ws->bb_mag_out) != n_fn) {
      return false; }
    if (ws->bb_info5[0] == 0u) { sp_l[i] = NOP_NONE; sp_r[i] = NOP_NONE; continue; }
    u32 vtid = ws->bb_info5[1]; u64 mag = ws->bb_mag_out;
    if (vtid >= ar->n_nodes || ws->bb_info5[2] >= i || ws->bb_info5[3] >= i ||
        ar->nodes[vtid].sort_id != ar->sid_int) { return false; }
    auto kr = arena_mk_int_u64(*ar, mag, (ws->bb_info5[4] != 0u) && (mag != 0ULL));
    if (!kr.is_ok()) { return false; }
    auto lr = arena_mk_binary(*ar, NodeOp::INT_LE, vtid, kr.value_unchecked(), ar->sid_bool);
    if (!lr.is_ok()) { return false; }
    u32 atid = lr.value_unchecked(); u32 ntid = nop_mk_not_tid(ws, atid);
    u32 bv = nop_new_bvar(ws, atid, NOP_NONE, NOP_NONE, BV_PURE);
    if (ntid == NOP_NONE || bv == NOP_NONE) { return false; }
    sp_pos[i] = atid; sp_neg[i] = ntid; sp_bv[i] = bv;
    sp_l[i] = ws->bb_info5[2]; sp_r[i] = ws->bb_info5[3]; }
  dfs_n[0] = n_fn - 1u; dfs_p[0] = 0u; u32 sp = 1u; u32 depth = 0u;
  while (sp > 0u) {
    u32 idx = dfs_n[sp - 1u]; u32 ph = dfs_p[sp - 1u];
    if (sp_l[idx] == NOP_NONE) {
      if (depth == 0u) { return false; }
      for (u32 j = 0u; j < nc; j = j + 1u) { l_dt[j] = base_dt[j]; l_cl[j] = cl_lits[j]; }
      for (u32 d = 0u; d < depth; d = d + 1u) {
        u32 sn = pth_n[d]; u32 sd = pth_d[d]; l_dt[nc + d] = (sd == 0u) ? sp_neg[sn] : sp_pos[sn];
        l_cl[nc + d] = (sd == 0u) ? bv_neg_lit(sp_bv[sn]) : bv_pos_lit(sp_bv[sn]); }
      u32 tcl = nc + depth;
      u32 lc = (tcl == 1u) ? l_dt[0] : ((tcl == 2u) ? nop_mk_or2_tid(ws, l_dt[0], l_dt[1])
                                                    : NOP_NONE);
      if (tcl > 2u) {
        auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(l_dt, tcl), ar->sid_bool);
        if (pr.is_ok() && nop_ensure_tid_cap(ws, pr.value_unchecked() + 1u)) {
          lc = pr.value_unchecked(); } }
      if (lc == NOP_NONE) { return false; }
      u32 need_aux = ws->n_cert_aux + 65536u;
      if (need_aux > ws->cap_cert_aux) {
        u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                                &ws->cap_cert_aux, need_aux, 1ULL);
        if (np == 0ULL) { return false; }
        ws->cert_aux = reinterpret_cast<u8 *>(np); }
      ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
      ws->step_req.aux_base_off = ws->n_cert_aux; ws->step_req.allow_ord1 = 0u;
      ws->step_req.arith_sort = 1u; ws->step_req.n_prob_lits = ar->n_lits;
      u64 w = sundance_lira_emit_bb_leaf_aux(ws->ctx_h, idx, ws->cert_aux + ws->n_cert_aux,
                                             static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                             &ws->step_req, ws->step_meta6);
      if (w == 0ULL) { return false; }
      ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
      if (!nop_cpcp_push_step(ws, ws->step_meta6[0], lc, 0u, &ws->step_meta6[2], ws->step_meta6[1])
          || !nop_cpcp_add_base_cl(ws, l_cl, tcl)) { return false; }
      sp = sp - 1u; } else if (ph == 0u) {
      if (depth >= 64u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 1u; pth_n[depth] = idx; pth_d[depth] = 0u; depth = depth + 1u;
      dfs_n[sp] = sp_l[idx]; dfs_p[sp] = 0u; sp = sp + 1u; } else if (ph == 1u) {
      if (depth == 0u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 2u; pth_n[depth - 1u] = idx; pth_d[depth - 1u] = 1u;
      dfs_n[sp] = sp_r[idx]; dfs_p[sp] = 0u; sp = sp + 1u;
    } else { depth = depth - 1u; sp = sp - 1u; } }
  return true; }
static bool nop_record_lira_conflict(NopWs *ws, const i32 *cl_lits, u32 nc) {
  if (ws->unprov_sat_only != 0u) { return true; }
  TermArena *ar = ws->arena;
  u32 n_mags = sundance_lira_get_bb_split_mags(ws->ctx_h, ws->bb_mags_scr, 128u);
  if (n_mags > 128u) { return false; }
  for (u32 i = 0u; i < n_mags; i = i + 1u) {
    u64 m = ws->bb_mags_scr[i]; bool found = false;
    for (u32 j = 0u; j < ar->n_lits; j = j + 1u) { if (ar->lits[j] == m) { found = true; break; } }
    if (!found) {
      u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ar->lits),
                              &ar->cap_lits, ar->n_lits + 1u, 8ULL);
      if (np == 0ULL) { return false; }
      ar->lits = reinterpret_cast<u64 *>(np);
      ar->lits[ar->n_lits] = m; ar->n_lits = ar->n_lits + 1u;
    } }
  u32 concl = NOP_NONE; u32 asort = 2u;
  if (!nop_ensure_conf_scr(ws, nc + 2u)) { return false; }
  u32 *dtids = reinterpret_cast<u32 *>(ws->conf_scr);
  if (nc == 0u) { concl = ar->tid_false; } else {
    for (u32 i = 0u; i < nc; i = i + 1u) {
      i32 l = cl_lits[i]; u32 atid = ws->bvars[lit_to_bv(l)].tid;
      if (atid == NOP_NONE || nop_nch(ar, atid) != 2u) { return false; }
      u32 cs = (ar->nodes[nop_ch(ar, atid, 0u)].sort_id == ar->sid_real) ? 1u : 0u;
      if (asort == 2u) { asort = cs; } else if (asort != cs) { asort = 1u; }
      dtids[i] = (l > 0) ? atid : nop_mk_not_tid(ws, atid);
      if (dtids[i] == NOP_NONE) { return false; } }
    if (nc == 1u) { concl = dtids[0]; }
    else if (nc == 2u) { concl = nop_mk_or2_tid(ws, dtids[0], dtids[1]); } else {
      auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, nc), ar->sid_bool);
      if (pr.is_ok() && nop_ensure_tid_cap(ws, pr.value_unchecked() + 1u)) {
        concl = pr.value_unchecked(); } } }
  if (concl == NOP_NONE) { return false; }
  u32 need_aux = ws->n_cert_aux + 65536u;
  if (need_aux > ws->cap_cert_aux) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                            &ws->cap_cert_aux, need_aux, 1ULL);
    if (np == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(np); }
  ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
  ws->step_req.aux_base_off = ws->n_cert_aux; ws->step_req.allow_ord1 = 1u;
  ws->step_req.arith_sort = asort; ws->step_req.n_prob_lits = ar->n_lits;
  u64 w = sundance_lira_emit_step_aux(ws->ctx_h, ws->cert_aux + ws->n_cert_aux,
                                      static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                      &ws->step_req, ws->step_meta6);
  if (w == 0ULL) { return nop_record_bb_leaves(ws, cl_lits, dtids, nc); }
  ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
  if (!nop_cpcp_push_step(ws, ws->step_meta6[0], concl, 0u,
                          &ws->step_meta6[2], ws->step_meta6[1])) { return false; }
  if (nc == 0u && ws->saw_top_false == 0u) {
    ws->saw_top_false = 1u; ws->top_false_steps = ws->n_cpcp_steps;
    ws->top_false_words = ws->n_step_words; }
  return (nc == 0u) ? true : nop_cpcp_add_base_cl(ws, cl_lits, nc); }
static u32 nop_learn_lira_conflict(NopWs *ws) {
  if (!nop_ensure_conf_scr(ws, 1024u)) { return 2u; }
  u32 nc = sundance_lira_extract_conflict_lits(ws->ctx_h, ws->conf_scr, ws->cap_conf_scr);
  if (nc == 0u && ws->cur_lvl != 0u) { return 2u; }
  if (nc > ws->cap_dfs_scr) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                           &ws->cap_dfs_scr, nc + 4u, 4ULL);
    if (p == 0ULL) { return 2u; }
    ws->dfs_scr = reinterpret_cast<u32 *>(p); }
  i32 *cp = reinterpret_cast<i32 *>(ws->dfs_scr);
  for (u32 i = 0u; i < nc; i = i + 1u) { cp[i] = ws->conf_scr[i]; }
  if (!nop_record_lira_conflict(ws, cp, nc)) { ws->unprov_sat_only = 1u; }
  return (ws->cur_lvl == 0u) ? 1u : nop_analyze(ws, cp, nc); }
u64 nop_solve(NopWs *ws) {
  ws->t_dirty = 1u;
  for (u32 loops = 0u; loops < ws->max_loops; loops = loops + 1u) {
    if (!nop_ensure_sat_cap(ws) || ws->err != 0u) { return NOP_UNKNOWN; }
    u32 pr = nop_bcp_2wl(ws);
    if (pr != 0u) {
      if (pr == 3u) { return (ws->unprov_sat_only == 0u) ? NOP_UNSAT : NOP_UNKNOWN; }
      u32 res = 2u;
      if (pr == 1u) {
        if (sundance_lira_check_lira(ws->ctx_h) != NOP_UNSAT) { return NOP_UNKNOWN; }
        res = nop_learn_lira_conflict(ws); } else {
        u32 ci = ws->prop_conf_cl;
        if (ci >= ws->n_clauses) { return NOP_UNKNOWN; }
        res = nop_analyze(ws, ws->cl_lits + ws->clauses[ci].off, ws->clauses[ci].len); }
      if (res == 1u || ws->unsat_lvl0 != 0u) {
        return (ws->unprov_sat_only == 0u && ws->err == 0u) ? NOP_UNSAT : NOP_UNKNOWN; }
      if (res == 2u) { return NOP_UNKNOWN; }
      continue; }
    if (ws->cur_lvl == 0u && ws->t_dirty != 0u) {
      ws->t_dirty = 0u; u64 rc0 = sundance_lira_check_lira(ws->ctx_h);
      if (rc0 == NOP_UNKNOWN) { return NOP_UNKNOWN; }
      if (rc0 == NOP_UNSAT) {
        nop_learn_lira_conflict(ws);
        return (ws->unprov_sat_only == 0u && ws->err == 0u) ? NOP_UNSAT : NOP_UNKNOWN; } }
    if (ws->confl_rst >= ws->rst_lim && ws->cur_lvl > 0u) {
      nop_backtrack(ws, 0u); ws->confl_rst = 0u;
      ws->rst_lim = ws->rst_lim + (ws->rst_lim >> 2u) + 64u; }
    u32 pick = NOP_NONE; u32 best_act = 0u;
    for (u32 bv = 0u; bv < ws->n_bvars; bv = bv + 1u) {
      if (ws->assign[bv] == 0 && (pick == NOP_NONE || ws->var_act[bv] > best_act)) {
        pick = bv; best_act = ws->var_act[bv]; } }
    if (pick != NOP_NONE) {
      if (sundance_lira_push(ws->ctx_h) == 0u) { return NOP_UNKNOWN; }
      ws->cur_lvl = ws->cur_lvl + 1u; ws->lvl_head[ws->cur_lvl] = ws->trail_len;
      i32 dlit = (ws->saved_phase[pick] > 0) ? bv_pos_lit(pick) : bv_neg_lit(pick);
      nop_enqueue(ws, dlit, NOP_NONE); continue; }
    if (ws->t_dirty != 0u) {
      ws->t_dirty = 0u; u64 rc = sundance_lira_check_lira(ws->ctx_h);
      if (rc == NOP_UNKNOWN) { return NOP_UNKNOWN; }
      if (rc == NOP_UNSAT) {
        u32 res = nop_learn_lira_conflict(ws);
        if (res == 1u || ws->unsat_lvl0 != 0u) {
          return (ws->unprov_sat_only == 0u && ws->err == 0u) ? NOP_UNSAT : NOP_UNKNOWN; }
        if (res == 2u) { return NOP_UNKNOWN; }
        continue; } }
    if (!nop_build_model_eids(ws)) { return NOP_UNKNOWN; }
    ws->need_sat_wit = 0u;
    bool c_neq = nop_check_neq_model(ws); bool c_dst = nop_check_dist_model(ws);
    bool c_uf  = nop_check_uf_model(ws);  bool c_arr = nop_arr_check_model(ws);
    if (c_neq || c_dst || c_uf || c_arr) {
      if (ws->err != 0u) { return NOP_UNKNOWN; }
      continue; }
    if (ws->inst_rounds < 48u) {
      if (nop_instantiate_round(ws, 128u)) {
        if (ws->err != 0u) { return NOP_UNKNOWN; }
        continue; }
    } else { ws->sat_incomplete = 1u; }
    if (ws->need_sat_wit != 0u && ws->unprov_sat_only == 0u) {
      ws->unprov_sat_only = 1u;
      if (ws->cur_lvl > 0u) { nop_backtrack(ws, 0u); }
      continue; }
    return (ws->sat_incomplete == 0u && ws->err == 0u) ? NOP_SAT : NOP_UNKNOWN; }
  return NOP_UNKNOWN; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_entry "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
static u64 nop_write_kind5(NopWs *ws, u32 eid, const BigRat *val, u8 *dst, u64 cap) {
  if (ws->cap_limb_scr < 512u) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->limb_scr), &ws->cap_limb_scr, 512u, 8ULL);
    if (np == 0ULL) { return 0ULL; }
    ws->limb_scr = reinterpret_cast<u64 *>(np); }
  if (val->num == BI_ZERO) {
    if (cap < 24ULL) { return 0ULL; }
    write_u32_le(dst + 0ULL, eid); write_u32_le(dst + 4ULL, 5u);
    write_u32_le(dst + 8ULL, 0u);  write_u32_le(dst + 12ULL, 1u);
    write_u64_le(dst + 16ULL, 1ULL); return 24ULL; }
  if (sundance_lira_unpack_rat_limbs(ws->ctx_h, val, ws->limb_scr,
                                     ws->limb_scr + 256u, 256u, ws->rat_meta3) == 0u) {
    return 0ULL; }
  u32 neg = ws->rat_meta3[0]; u32 nn = ws->rat_meta3[1]; u32 dn = ws->rat_meta3[2];
  u64 need = 16ULL + static_cast<u64>(nn + dn) * 8ULL;
  if (dn == 0u || need > cap) { return 0ULL; }
  write_u32_le(dst + 0ULL, eid); write_u32_le(dst + 4ULL, 5u);
  write_u32_le(dst + 8ULL, nn | (neg != 0u ? 0x80000000u : 0u)); write_u32_le(dst + 12ULL, dn);
  u64 off = 16ULL;
  for (u32 i = 0u; i < nn; i = i + 1u) {
    write_u64_le(dst + off, ws->limb_scr[i]); off = off + 8ULL; }
  for (u32 i = 0u; i < dn; i = i + 1u) {
    write_u64_le(dst + off, ws->limb_scr[256u + i]); off = off + 8ULL; }
  return off; }
static u64 nop_build_arr_pairs(NopWs *ws, u32 rep_root, u32 arr_sort) {
  TermArena const *ar = ws->arena; u32 isk = ar->sorts[ar->sorts[arr_sort].a].kind;
  u32 esk = ar->sorts[ar->sorts[arr_sort].b].kind; u32 max_d = ws->n_stos + 16u;
  if (isk == 4u || esk == 4u || !nop_ensure_aux_u32(ws, 8192u)) { return NOP_NONE; }
  if (max_d > ws->cap_dfs_scr) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, max_d, 4ULL);
    if (p == 0ULL) { return NOP_NONE; }
    ws->dfs_scr = reinterpret_cast<u32 *>(p); }
  u32 depth = 0u; u32 cur = rep_root;
  while (depth < max_d) {
    ws->dfs_scr[depth] = cur; depth = depth + 1u; u32 next_r = NOP_NONE;
    for (u32 wi = 0u; wi < ws->n_stos; wi = wi + 1u) {
      if (ws->arr_stos[wi].arr_sort == arr_sort &&
          nop_uf_root(ws, ws->arr_stos[wi].sto_tid) == cur) {
        u32 br = nop_uf_root(ws, ws->arr_stos[wi].base_tid); bool cyc = (br == cur);
        for (u32 d = 0u; d < depth && !cyc; d = d + 1u) {
          if (ws->dfs_scr[d] == br) { cyc = true; } }
        if (!cyc) { next_r = br; break; } } }
    if (next_r == NOP_NONE) { break; }
    cur = next_r; }
  u32 base_r = ws->dfs_scr[depth - 1u];
  u32 def_v = (esk == 0u) ? 0u : ((esk == 5u) ? 0x10000000u : 1u);
  for (u32 ci = 0u; ci < ws->n_cons; ci = ci + 1u) {
    if (ws->arr_cons[ci].arr_sort == arr_sort &&
        nop_uf_root(ws, ws->arr_cons[ci].con_tid) == base_r) {
      def_v = ws->val_eid[ws->arr_cons[ci].val_tid]; break; } }
  ws->arr_def_out = def_v; u32 np = 0u; u32 *pairs = ws->aux_u32;
  for (u32 step = depth; step > 0u; step = step - 1u) {
    u32 cr = ws->dfs_scr[step - 1u];
    if (step < depth) {
      u32 pr = ws->dfs_scr[step];
      for (u32 wi = 0u; wi < ws->n_stos; wi = wi + 1u) {
        if (ws->arr_stos[wi].arr_sort == arr_sort &&
            nop_uf_root(ws, ws->arr_stos[wi].sto_tid) == cr &&
            nop_uf_root(ws, ws->arr_stos[wi].base_tid) == pr) {
          u32 iv = ws->val_eid[ws->arr_stos[wi].idx_tid];
          u32 ev = ws->val_eid[ws->arr_stos[wi].val_tid]; u32 pos = np;
          for (u32 k = 0u; k < np; k = k + 1u) { if (pairs[k * 2u] == iv) { pos = k; break; } }
          if (pos == np && np < 4096u) { np = np + 1u; }
          if (pos < 4096u) { pairs[pos * 2u] = iv; pairs[pos * 2u + 1u] = ev; }
          break; } } }
    for (u32 si = 0u; si < ws->n_sels; si = si + 1u) {
      if (ws->arr_sels[si].arr_sort == arr_sort &&
          nop_uf_root(ws, ws->arr_sels[si].arr_tid) == cr) {
        u32 iv = ws->val_eid[ws->arr_sels[si].idx_tid];
        u32 ev = ws->val_eid[ws->arr_sels[si].sel_tid]; u32 pos = np;
        for (u32 k = 0u; k < np; k = k + 1u) { if (pairs[k * 2u] == iv) { pos = k; break; } }
        if (pos == np && np < 4096u) { np = np + 1u; }
        if (pos < 4096u) { pairs[pos * 2u] = iv; pairs[pos * 2u + 1u] = ev; } } } }
  return np; }
u64 nop_emit_ufmd_model(NopWs *ws, u8 *dst, u64 cap) {
  if (cap < 32ULL || !nop_build_model_eids(ws)) { return 0ULL; }
  TermArena const *ar = ws->arena; u64 pos = 16ULL; u32 n_ent = 0u;
  ws->br2.num = BI_ZERO; ws->br2.den = BI_ONE;
  for (u32 k = 0u; k < ws->n_rats; k = k + 1u) {
    ws->br0.num = ws->rat_nums[k]; ws->br0.den = ws->rat_dens[k];
    u64 w = nop_write_kind5(ws, ws->rat_eids[k], &ws->br0, dst + pos, cap - pos);
    if (w == 0ULL) { return 0ULL; }
    pos = pos + w; n_ent = n_ent + 1u;
    if (br_cmp(ws->pool, &ws->br0, &ws->br2) < 0) { br_copy(&ws->br2, &ws->br0); } }
  u64 fl = br_floor(ws->pool, &ws->br2); u64 step_neg = bi_from_i64(ws->pool, -1024LL);
  u64 cur_f = (fl != BI_OOM && step_neg != BI_OOM) ? bi_add(ws->pool, fl, step_neg) : BI_OOM;
  for (u32 f = 0u; f < 4u && cur_f != BI_OOM; f = f + 1u) {
    ws->br0.num = cur_f; ws->br0.den = BI_ONE;
    u64 w = nop_write_kind5(ws, 0x70000000u + f, &ws->br0, dst + pos, cap - pos);
    if (w == 0ULL) { return 0ULL; }
    pos = pos + w; n_ent = n_ent + 1u; cur_f = bi_add(ws->pool, cur_f, ws->rat_neg1.num); }
  for (u32 t = 0u; t < ws->orig_nn; t = t + 1u) {
    if (ws->tr_done[t] == 0u || ar->nodes[t].sort_id == ar->sid_bool) { continue; }
    if (pos + 16ULL > cap) { return 0ULL; }
    write_u32_le(dst + pos + 0ULL, t); write_u32_le(dst + pos + 4ULL, 4u);
    write_u32_le(dst + pos + 8ULL, ws->val_eid[t]);
    write_u32_le(dst + pos + 12ULL, ar->nodes[t].sort_id); pos = pos + 16ULL; n_ent = n_ent + 1u;
  }
  for (u32 s = 0u; s < ws->n_sym_map; s = s + 1u) {
    SymRec const &sy = ar->syms[s];
    if (sym_kind(sy) != SymKind::FUN) { continue; }
    u32 sa = sym_arity(sy); u32 rsk = ar->sorts[sy.ret_sort].kind;
    if (sa == 0u) {
      if (rsk == 4u) {
        u32 rep = 0u;
        for (u32 t = 0u; t < ws->orig_nn; t = t + 1u) {
          if (node_op(ar->nodes[t]) == NodeOp::SYM_REF && ar->nodes[t].a0 == s &&
              ws->tr_done[t] != 0u) { rep = nop_uf_root(ws, t); break; } }
        u64 np = nop_build_arr_pairs(ws, rep, sy.ret_sort);
        if (np == NOP_NONE || pos + 16ULL + np * 8ULL > cap) { return 0ULL; }
        write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 3u);
        write_u32_le(dst + pos + 8ULL, static_cast<u32>(np));
        write_u32_le(dst + pos + 12ULL, ws->arr_def_out); pos = pos + 16ULL;
        for (u32 k = 0u; k < static_cast<u32>(np); k = k + 1u) {
          write_u32_le(dst + pos, ws->aux_u32[k * 2u]);
          write_u32_le(dst + pos + 4ULL, ws->aux_u32[k * 2u + 1u]); pos = pos + 8ULL; }
      } else if (rsk == 0u) {
        if (pos + 16ULL > cap) { return 0ULL; }
        u32 bv = ws->sym_to_bvar[s]; u32 bval = (bv != NOP_NONE && ws->assign[bv] > 0) ? 1u : 0u;
        write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 0u);
        write_u32_le(dst + pos + 8ULL, bval); write_u32_le(dst + pos + 12ULL, 0u);
        pos = pos + 16ULL; } else {
        if (pos + 16ULL > cap) { return 0ULL; }
        u32 eid = (rsk == 5u) ? 0x10000000u : 1u;
        for (u32 t = 0u; t < ws->orig_nn; t = t + 1u) {
          if (node_op(ar->nodes[t]) == NodeOp::SYM_REF && ar->nodes[t].a0 == s &&
              ws->tr_done[t] != 0u) { eid = ws->val_eid[t]; break; } }
        write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 1u);
        write_u32_le(dst + pos + 8ULL, eid); write_u32_le(dst + pos + 12ULL, sy.ret_sort);
        pos = pos + 16ULL; }
      n_ent = n_ent + 1u; } else {
      u32 max_r = 0u;
      for (u32 i = 0u; i < ws->n_apps; i = i + 1u) {
        if (ws->uf_apps[i].sym_id == s && ws->uf_apps[i].n_args == sa) { max_r = max_r + 1u; } }
      if (max_r == 0u || !nop_ensure_aux_u32(ws, max_r * (sa + 1u) + 8u)) { continue; }
      u32 nrows = 0u;
      for (u32 pass = 0u; pass < 2u; pass = pass + 1u) {
        for (u32 i = 0u; i < ws->n_apps; i = i + 1u) {
          NopAppRec const &ap = ws->uf_apps[i];
          if (ap.sym_id != s || ap.n_args != sa) { continue; }
          u32 rv = ws->val_eid[ap.tid];
          if ((pass == 0u && rv != 0u) || (pass == 1u && rv == 0u)) { continue; }
          bool dup = false;
          for (u32 r = 0u; r < nrows; r = r + 1u) {
            bool same = true;
            for (u32 c = 0u; c < sa; c = c + 1u) {
              if (ws->aux_u32[r * (sa + 1u) + c] != ws->val_eid[ar->pool[ap.arg_off + c]]) {
                same = false; break; } }
            if (same) { dup = true; break; } }
          if (dup) { continue; }
          for (u32 c = 0u; c < sa; c = c + 1u) {
            ws->aux_u32[nrows * (sa + 1u) + c] = ws->val_eid[ar->pool[ap.arg_off + c]]; }
          ws->aux_u32[nrows * (sa + 1u) + sa] = rv; nrows = nrows + 1u; } }
      if (nrows == 0u || nrows > 0xFFFFu) { continue; }
      u64 rwords = static_cast<u64>(nrows) * static_cast<u64>(sa + 1u);
      u64 abytes = align8_u64(rwords * 4ULL);
      if (pos + 16ULL + abytes > cap) { return 0ULL; }
      write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 2u);
      write_u32_le(dst + pos + 8ULL, sa | (nrows << 16u));
      write_u32_le(dst + pos + 12ULL, sy.ret_sort); pos = pos + 16ULL;
      for (u64 z = 0ULL; z < abytes; z = z + 1ULL) { dst[pos + z] = 0u; }
      for (u64 w = 0ULL; w < rwords; w = w + 1ULL) {
        write_u32_le(dst + pos + w * 4ULL, ws->aux_u32[w]); }
      pos = pos + abytes; n_ent = n_ent + 1u; } }
  u64 tot = align8_u64(pos);
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  write_u32_le(dst + 0ULL, 0x444D4655u); write_u32_le(dst + 4ULL, 1u);
  write_u32_le(dst + 8ULL, n_ent);       write_u32_le(dst + 12ULL, static_cast<u32>(tot));
  return tot; }
static void nop_load_fe_patterns(TermArena *ar, const u8 *fe_ptr, u64 fe_len, u32 aoff) {
  if (aoff == 0u || static_cast<u64>(aoff) + 16ULL > fe_len) { return; }
  const u8 *ap = fe_ptr + aoff; u32 np = read_u32_le(ap + 0ULL); u32 npp = read_u32_le(ap + 4ULL);
  u64 p_end = 16ULL + static_cast<u64>(np) * 16ULL + align8_u64(static_cast<u64>(npp) * 4ULL);
  if (np == 0u || static_cast<u64>(aoff) + p_end > fe_len) { return; }
  const u32 *pool_src = reinterpret_cast<const u32 *>(ap + 16ULL + static_cast<u64>(np) * 16ULL);
  for (u32 i = 0u; i < np; i = i + 1u) {
    u64 eo = 16ULL + static_cast<u64>(i) * 16ULL;
    u32 qtid = read_u32_le(ap + eo + 0ULL); u32 btid = read_u32_le(ap + eo + 4ULL);
    u32 cnt  = read_u32_le(ap + eo + 8ULL); u32 poff = read_u32_le(ap + eo + 12ULL);
    if (cnt > 0u && cnt <= 4u && poff + cnt <= npp && btid < ar->n_nodes) {
      u32 mark = ar->n_patterns;
      if (arena_add_pattern(*ar, btid, span<const u32>(pool_src + poff, cnt)).is_ok() &&
          qtid < ar->n_nodes) { arena_stamp_quant_patterns(*ar, mark, btid, qtid); } } } }
extern \"C\" u64 sundance_nop_solve_fe_bytes(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                             u8 *out_ptr, u64 out_cap,
                                             u8 *work_ptr, u64 work_cap) {
  u64 fe_len = fe_len_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(fe_len_and_fuel >> 32ULL);
  if (fe_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr ||
      fe_len < 168ULL || out_cap < 128ULL || work_cap < 262144ULL) { return NOP_UNKNOWN; }
  if (read_u32_le(fe_ptr + 0ULL) != 1u) { return NOP_UNKNOWN; }
  u32 poff = read_u32_le(fe_ptr + 48ULL); u32 plen = read_u32_le(fe_ptr + 52ULL);
  u32 aoff = read_u32_le(fe_ptr + 100ULL);
  if (plen < 64u || static_cast<u64>(poff) + static_cast<u64>(plen) > fe_len) {
    return NOP_UNKNOWN; }
  u64 waddr = align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + 262144ULL) { return NOP_UNKNOWN; }
  u64 hcap = work_cap - pad;
  u64 arena_cap = (hcap / 2ULL) & ~4095ULL; u64 lira_cap = hcap - arena_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(waddr);
  if (sd_bump_init(bump, waddr + 64ULL, arena_cap - 64ULL) == 0u) { return NOP_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  NopWs *ws = reinterpret_cast<NopWs *>(sd_bump_zalloc(bump, sizeof(NopWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok() ||
      !load_prob_bytes(*ar, fe_ptr + poff, static_cast<u64>(plen)).is_ok()) {
    return NOP_UNKNOWN; }
  nop_load_fe_patterns(ar, fe_ptr, fe_len, aoff); ws->arena = ar; ws->heap = bump->heap;
  ws->orig_nn = ar->n_nodes; ws->orig_na = ar->n_asserts; ws->n_sym_map = ar->n_syms;
  u32 nsy_a = (ar->n_syms > 0u) ? ar->n_syms : 1u;
  ws->sym_to_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  ws->sym_to_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  if (ws->sym_to_bvar == nullptr || ws->sym_to_lvar == nullptr) { return NOP_UNKNOWN; }
  for (u32 i = 0u; i < nsy_a; i = i + 1u) {
    ws->sym_to_bvar[i] = NOP_NONE; ws->sym_to_lvar[i] = NOP_NONE; }
  if (!nop_can_support_arena(ws)) { return NOP_UNKNOWN; }
  auto fr0 = arena_mk_const0(*ar, NodeOp::BOOL_FALSE, ar->sid_bool);
  auto tr0 = arena_mk_const0(*ar, NodeOp::BOOL_TRUE, ar->sid_bool);
  if (!fr0.is_ok() || !tr0.is_ok()) { return NOP_UNKNOWN; }
  ar->tid_false = fr0.value_unchecked(); ar->tid_true = tr0.value_unchecked();
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(waddr + arena_cap), lira_cap,
                                    64u, 4096u, 8192u);
  if (ctx_h == 0ULL) { return NOP_UNKNOWN; }
  sundance_lira_enable_cutsat(ctx_h, 1u);
  ws->ctx_h = ctx_h; ws->pool = reinterpret_cast<BiPool *>(sundance_lira_get_pool(ctx_h));
  if (ws->pool == nullptr) { return NOP_UNKNOWN; }
  ws->rat_zero.num = BI_ZERO; ws->rat_zero.den = BI_ONE;
  ws->rat_one.num  = BI_ONE;  ws->rat_one.den  = BI_ONE;
  ws->rat_neg1.num = bi_from_i64(ws->pool, -1LL); ws->rat_neg1.den = BI_ONE;
  ws->act_inc = 1024u; ws->rst_lim = 256u;
  ws->max_loops = (fuel32 != 0u && fuel32 < 262144u) ? fuel32 : 262144u;
  if (!nop_translate_initial(ws)) { return NOP_UNKNOWN; }
  u64 verdict = nop_solve(ws);
  if (verdict != NOP_SAT && verdict != NOP_UNSAT) { return NOP_UNKNOWN; }
  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_ptr[i] = 0u; }
  u64 out_plen = 0ULL;
  if (verdict == NOP_SAT) {
    if (32ULL + static_cast<u64>(plen) >= out_cap) { return NOP_UNKNOWN; }
    for (u32 i = 0u; i < plen; i = i + 1u) { out_ptr[32u + i] = fe_ptr[poff + i]; }
    out_plen = static_cast<u64>(plen); } else {
    arena_mark_prob_end(*ar);
    auto pr = arena_serialize_prob(*ar, out_ptr + 32ULL, out_cap - 32ULL);
    if (!pr.is_ok()) { return NOP_UNKNOWN; }
    out_plen = pr.value_unchecked(); }
  u64 pay_off = align8_u64(32ULL + out_plen);
  if (pay_off >= out_cap) { return NOP_UNKNOWN; }
  for (u64 z = 32ULL + out_plen; z < pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  u8 *pay = out_ptr + pay_off; u64 pay_cap = out_cap - pay_off;
  if (verdict == NOP_SAT) {
    u64 mlen = nop_emit_ufmd_model(ws, pay, pay_cap);
    if (mlen == 0ULL) { return NOP_UNKNOWN; }
    write_u32_le(out_ptr + 0ULL, 0x52504353u); write_u32_le(out_ptr + 4ULL, 10u);
    write_u32_le(out_ptr + 8ULL, 32u); write_u32_le(out_ptr + 12ULL, static_cast<u32>(out_plen));
    write_u32_le(out_ptr + 16ULL, static_cast<u32>(pay_off));
    write_u32_le(out_ptr + 20ULL, static_cast<u32>(mlen)); return NOP_SAT; }
  u64 clen = 0ULL; u32 nst_out = ws->n_cpcp_steps;
  if (ws->saw_top_false != 0u) {
    u32 ns_f = ws->top_false_steps; u32 nw_f = ws->top_false_words; nst_out = ns_f;
    u64 c_ax = align8_u64(64ULL + static_cast<u64>(nw_f) * 4ULL);
    clen = align8_u64(c_ax + static_cast<u64>(ws->n_cert_aux));
    if (clen > pay_cap) { return NOP_UNKNOWN; }
    for (u64 z = 0ULL; z < clen; z = z + 1ULL) { pay[z] = 0u; }
    write_u32_le(pay + 0ULL, 0x50435043u); write_u32_le(pay + 4ULL, 1u);
    write_u32_le(pay + 28ULL, ns_f); write_u32_le(pay + 32ULL, nw_f);
    write_u32_le(pay + 40ULL, 65536u); write_u32_le(pay + 44ULL, ws->n_cert_aux);
    for (u32 i = 0u; i < nw_f; i = i + 1u) {
      write_u32_le(pay + 64ULL + static_cast<u64>(i) * 4ULL, ws->step_words[i]); }
    for (u32 b = 0u; b < ws->n_cert_aux; b = b + 1u) { pay[c_ax + b] = ws->cert_aux[b]; } } else {
    u32 *v2t = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(ws->n_bvars + 2u) * 4ULL, 8ULL));
    if (v2t == nullptr) { return NOP_UNKNOWN; }
    for (u32 b = 0u; b < ws->n_bvars; b = b + 1u) {
      u32 t = ws->bvars[b].tid; v2t[b + 1u] = (t < ar->n_nodes) ? t : ar->tid_false; }
    ws->close_req.var_to_tid = v2t; ws->close_req.cl_off = ws->base_cl_off;
    ws->close_req.cl_len = ws->base_cl_len; ws->close_req.cl_lits = ws->base_lits;
    ws->close_req.step_words = ws->step_words; ws->close_req.pre_aux = ws->cert_aux;
    ws->close_req.false_tid = ar->tid_false; ws->close_req.n_vars = ws->n_bvars;
    ws->close_req.n_clauses = ws->n_base_cl; ws->close_req.n_steps = ws->n_cpcp_steps;
    ws->close_req.n_step_words = ws->n_step_words; ws->close_req.pre_aux_len = ws->n_cert_aux;
    clen = sundance_lira_close_cpcp_lrat(ws->heap, &ws->close_req, pay, pay_cap);
    if (clen == 0ULL) { return NOP_UNKNOWN; }
    nst_out = ws->n_cpcp_steps + 1u; }
  write_u32_le(out_ptr + 0ULL, 0x52504353u); write_u32_le(out_ptr + 4ULL, 20u);
  write_u32_le(out_ptr + 8ULL, 32u); write_u32_le(out_ptr + 12ULL, static_cast<u32>(out_plen));
  write_u32_le(out_ptr + 16ULL, static_cast<u32>(pay_off));
  write_u32_le(out_ptr + 20ULL, static_cast<u32>(clen));
  write_u32_le(out_ptr + 24ULL, nst_out); write_u32_le(out_ptr + 28ULL, 1u); return NOP_UNSAT; }
} // namespace sundance::nop
"
def nopCombineFns : List Fn :=
  nop_base_fns ++ nop_clauses_fns ++ nop_trans_a_fns ++ nop_trans_b_fns ++
  nop_quant_fns ++ nop_theories_fns ++ nop_solver_fns ++ nop_entry_fns
end
#guard nopCombineFns.all (fun f => f.as.length <= 6)
#guard (nopCombineFns.map Fn.name).eraseDups.length == nopCombineFns.length
public section
private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)
theorem nopCombineFns_wf : ∀ f ∈ nopCombineFns, f.Wf :=
  append_wf (append_wf (append_wf (append_wf (append_wf (append_wf
    (append_wf nop_base_fns_wf nop_clauses_fns_wf) nop_trans_a_fns_wf) nop_trans_b_fns_wf)
    nop_quant_fns_wf) nop_theories_fns_wf) nop_solver_fns_wf) nop_entry_fns_wf
end
end LeanQbe.T.Examples.Sundance.Src.NopCombine
