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
# `Sundance.Src.LiraSmt2Base`: Workspace Header, `WsRat` & DAG Linearizer (`LiraSmt2` Part 1)

Shared `sundance_lira_smt2_ws.hpp` header, hybrid 63-bit/`BigRat` arithmetic (`lira_smt2_rat`),
affine accumulator & hypothesis committers (`lira_smt2_lin`), arithmetic linearizations
(`lira_smt2_ops`), and Boolean/UF congruence translators (`lira_smt2_bool`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.LiraSmt2

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src.Header
open LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit

@[expose] public section

cpp0_header! "sundance_lira_smt2_ws.hpp" "
#ifndef SUNDANCE_LIRA_SMT2_WS_HPP
#define SUNDANCE_LIRA_SMT2_WS_HPP

#include \"sundance_parser.hpp\"
#include \"c0_std_bignum.h\"

extern \"C\" {
u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
u64 bi_from_i64(BiPool *pool, i64 x); u64 bi_neg(BiPool *pool, u64 a);
u64 bi_mul(BiPool *pool, u64 a, u64 b); u64 bi_gcd(BiPool *pool, u64 a, u64 b);
u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b); u64 br_floor(BiPool *pool, BigRat *a);
u64 sundance_lira_ctx_new(u8 *p, u64 cap, u32 md, u32 mn, u32 mp);
u64 sundance_lira_get_pool(u64 ctx_h); u32 sundance_lira_ensure_pool(u64 ctx_h, u64 min_free);
u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared);
void sundance_lira_mark_var_vmap(u64 ctx_h, u32 var_id);
u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 k, i64 c0, const u32 *v, const i64 *c, u32 nt);
u32 sundance_lira_add_hyp_bignum(u64 ctx_h, u32 k, u64 c0, const u32 *v, const u64 *c, u32 nt);
void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid);
u32 sundance_lira_push(u64 ctx_h); void sundance_lira_backtrack(u64 ctx_h, u32 target_lvl);
u32 sundance_lira_assert_hyp(u64 ctx_h, u32 hyp_id);
u64 sundance_lira_check_lra(u64 ctx_h); u64 sundance_lira_check_lira(u64 ctx_h);
u32 sundance_lira_get_model_bignum(u64 ctx_h, u32 var_id, u64 *out_nd2);
u32 sundance_lira_extract_conflict_lits(u64 ctx_h, i32 *out_lits, u32 max_lits);
u64 sundance_lira_emit_witness(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1);
u32 sundance_lira_get_bb_split_mags(u64 ctx_h, u64 *out_mags, u32 max_mags);
}

namespace sundance::lira {

struct LiraStepEmitReq {
  const u64 *prob_lits; const u32 *var_tid_map;
  u32 aux_base_off, allow_ord1, arith_sort, n_prob_lits;
};
struct LiraCpcpCloseReq {
  const u32 *var_to_tid, *cl_off, *cl_len; const i32 *cl_lits;
  const u32 *step_words; const u8 *pre_aux;
  u32 false_tid, n_vars, n_clauses, n_steps, n_step_words, pre_aux_len;
};
} // namespace sundance::lira

extern \"C\" {
u64 sundance_lira_emit_step_aux(u64 ctx_h, u8 *aux_dst, u64 aux_cap,
                                const sundance::lira::LiraStepEmitReq *req, u32 *out_step6);
u32 sundance_lira_get_bb_node(u64 ctx_h, u32 node_idx, u32 *out_info5, u64 *out_mag);
u64 sundance_lira_emit_bb_leaf_aux(u64 ctx_h, u32 leaf_idx, u8 *aux_dst, u64 aux_cap,
                                   const sundance::lira::LiraStepEmitReq *req, u32 *out_step6);
u32 sundance_lira_unpack_rat_limbs(u64 ctx_h, const BigRat *val, u64 *num_dst, u64 *den_dst,
                                   u32 cap_limbs, u32 *out_meta3);
u64 sundance_lira_write_rat_entry(u64 ctx_h, u32 sym_and_sort, const BigRat *val,
                                  u8 *dst, u64 cap);
u64 sundance_lira_close_cpcp_lrat(C0Heap *heap, const sundance::lira::LiraCpcpCloseReq *req,
                                  u8 *out_cert, u64 out_cap);
u32 sundance_lira_get_conf_big_sum(u64 ctx_h, u32 *out_vtids, i64 *out_w,
                                   u32 max_v, i64 *out_ble);
u32 sundance_lira_subst_conf_taut(u64 ctx_h, u32 taut_hid);
}

namespace sundance::lira {
static constexpr u32 WS_NONE_U32 = 0xFFFFFFFFu;
static constexpr u32 HYP_LE = 0u; static constexpr u32 HYP_LT = 1u;
static constexpr u32 HYP_EQ = 2u; static constexpr u32 BV_PURE = 0u;
static constexpr u32 BV_ARITH = 1u; static constexpr u32 BV_GUARD = 2u;
static constexpr u64 LIRA_UNKNOWN = 0ULL; static constexpr u64 LIRA_SAT = 10ULL;
static constexpr u64 LIRA_UNSAT = 20ULL;
static constexpr u64 WS_I64_MAX_U = 0x7FFFFFFFFFFFFFFFULL;
static constexpr i64 WS_I64_MIN_S = static_cast<i64>(0x8000000000000000ULL);
struct LiraSmt2Cfg {
  u64 heap_cap, out_cap; u32 max_loops, max_bb_depth, max_bb_nodes, max_pivots;
};
struct WsRat { u64 w0; u64 w1; u32 is_big; u32 pad; };
struct AffTerm { WsRat c; u32 var; u32 pad; };
struct AffForm { u32 off; u32 len; WsRat c; };
struct BVarInfo { u32 tid; u32 pos_hyp; u32 neg_hyp; u32 kind; };
struct LVarInfo { u32 tid; u32 is_int; };
struct ClauseInfo { u32 off; u32 len; };
struct DivCacheEnt { u32 num_tid; u32 q_var; u32 r_var; u32 pad; WsRat d; };
struct SymAppEnt { u32 tid; u32 sym_id; u32 arg_off; u32 n_args; };
struct AckPair { u32 i; u32 j; };
struct EqPairEnt { u32 u_tid; u32 v_tid; u32 bv; u32 pad; };
struct UsortIteEnt { u32 ite_uid; u32 t_uid; u32 e_uid; i32 cond_lit; };
struct BigConstEnt { u32 tid; u32 lvar; u32 hyp_id; u32 pad; WsRat val; };
struct SmtLiraWs {
  TermArena *arena; C0Heap *heap; BiPool *pool;
  u64 ctx_h, tmp_nd0, tmp_nd1, u_scr;
  BigRat br_scr0, br_scr1, br_scr2;
  WsRat rat_zero, rat_one, rat_neg1, acc_c, r_scr[8];
  LiraSmt2Cfg cfg;
  u8 *reach, *aff_ready, *ana_seen, *nl_ok, *lvar_is_int;
  u32 *sym_to_bvar, *sym_to_lvar, *tid_to_lvar, *to_int_lvar;
  u32 *sym_to_uterm, *tid_to_uterm, *uterm_tid, *uterm_comp;
  i32 *tid_to_lit;
  AffForm *aff; BVarInfo *bvars; LVarInfo *lvars; ClauseInfo *clauses;
  i32 *cl_lits, *conf_scr, *trail; i8 *assign, *saved_phase;
  u32 *var_lvl, *reason, *lvl_head, *dfs_scr, *hyp_vars_scr;
  u32 *w_head, *w_next, *unit_cls, *activity;
  i64 *hyp_i64_scr; u64 *hyp_bi_scr, *limb_scr;
  AffTerm *aff_terms, *acc_terms; DivCacheEnt *divs;
  SymAppEnt *sym_apps; AckPair *ack_pairs; EqPairEnt *eq_pairs, *usort_eqs;
  UsortIteEnt *usort_ites; BigConstEnt *big_consts;
  WsRat *nl_vals; i32 unit3[4];
  u32 n_bvars, cap_bvars, n_lvars, cap_lvars, n_clauses, cap_clauses;
  u32 n_cl_lits, cap_cl_lits, n_aff_terms, cap_aff_terms, acc_len, cap_acc_terms;
  u32 cap_limb_scr, cap_hyp_vars, cap_hyp_i64, cap_hyp_bi, n_divs, cap_divs;
  u32 n_sym_apps, cap_sym_apps, n_ack_pairs, cap_ack_pairs, n_eq_pairs, cap_eq_pairs;
  u32 use_ufmd, n_uterms, cap_uterms, n_usort_eqs, cap_usort_eqs, n_usort_ites, cap_usort_ites;
  u32 n_big_consts, cap_big_consts, cap_tid_map, orig_ns;
  u32 cap_sat, trail_len, qhead, bcp_qhead, n_watched_cl, cap_w_next;
  u32 n_unit_cls, cap_unit_cls, act_inc;
  u32 cur_lvl, prop_conf_cl, cap_conf_scr, cap_dfs_scr;
  u32 cap_lvar_is_int, err, has_nl, nl_incomplete, cpcp_unprovable, t_dirty;
  u32 cpcp_mode, orig_nsy, orig_nn, orig_np, orig_nl, orig_na, saw_top_false, top_false_steps;
  u32 top_false_words, n_cpcp_steps;
  u32 n_step_words, cap_step_words, n_cert_aux, cap_cert_aux, cap_aux_u32;
  u32 n_base_cl, cap_base_cl, cap_base_cl2, n_base_lits, cap_base_lits;
  u32 *step_words, *base_cl_off, *base_cl_len, *not_alias_bv, *aux_u32;
  i32 *base_lits;
  u8  *cert_aux;
  u32 u32_scr[8];
  u32 step_meta6[6];
  u32 bb_info5[5];
  u32 rat_meta3[3];
  u64 bb_mag_out;
  i64 i64_scr[2];
  LiraStepEmitReq step_req;
  LiraCpcpCloseReq close_req;
};

static_assert(sizeof(LiraSmt2Cfg) == 32, \"LiraSmt2Cfg\");
static_assert(sizeof(WsRat) == 24, \"WsRat\");
static_assert(sizeof(AffTerm) == 32, \"AffTerm\");
static_assert(sizeof(AffForm) == 32, \"AffForm\");
static_assert(sizeof(BVarInfo) == 16, \"BVarInfo\");

static inline i32 bv_pos_lit(u32 bv) { return static_cast<i32>(bv + 1u); }
static inline i32 bv_neg_lit(u32 bv) { return -static_cast<i32>(bv + 1u); }
static inline u32 lit_to_bv(i32 l) { return static_cast<u32>((l < 0) ? (-l - 1) : (l - 1)); }
static inline void ws_rat_zero(WsRat *r) {
  r->w0 = 0ULL; r->w1 = 1ULL; r->is_big = 0u; r->pad = 0u;
}
static inline void ws_rat_copy(WsRat *d, const WsRat *s) {
  d->w0 = s->w0; d->w1 = s->w1; d->is_big = s->is_big; d->pad = 0u;
}
static inline bool ws_rat_is_zero(const WsRat *r) {
  return (r->is_big == 0u) ? (r->w0 == 0ULL) : (r->w0 == BI_ZERO);
}
static inline bool ws_rat_is_int(const WsRat *r) {
  return (r->is_big == 0u) ? (r->w1 == 1ULL) : (r->w1 == BI_ONE);
}
static inline u32 node_nch(TermArena const *ar, u32 tid) {
  ArityCode ac = node_arity(ar->nodes[tid]);
  if (ac == ArityCode::INLINE1) { return 1u; }
  if (ac == ArityCode::INLINE2) { return 2u; }
  return (ac == ArityCode::POOLED) ? ar->nodes[tid].a1 : 0u;
}
static inline u32 node_ch(TermArena const *ar, u32 tid, u32 idx) {
  ArityCode ac = node_arity(ar->nodes[tid]);
  if (ac == ArityCode::INLINE1) { return ar->nodes[tid].a0; }
  if (ac == ArityCode::INLINE2) { return (idx == 0u) ? ar->nodes[tid].a0 : ar->nodes[tid].a1; }
  return ar->pool[ar->nodes[tid].a0 + idx];
}
static inline bool is_arith_sort(TermArena const *ar, u32 sid) {
  return (sid < ar->n_sorts) &&
         (ar->sorts[sid].kind == static_cast<u32>(SortKind::INT) ||
          ar->sorts[sid].kind == static_cast<u32>(SortKind::REAL));
}
static inline bool is_usort(TermArena const *ar, u32 sid) {
  return (sid < ar->n_sorts) &&
         (ar->sorts[sid].kind == static_cast<u32>(SortKind::USORT));
}
static inline bool is_val_sort(TermArena const *ar, u32 sid) {
  return (sid == ar->sid_bool) || is_arith_sort(ar, sid) || is_usort(ar, sid);
}

void ws_rat_set_i64_pair(SmtLiraWs *ws, WsRat *out, i64 n, i64 d);
bool ws_rat_to_bigrat(SmtLiraWs *ws, const WsRat *a, BigRat *out);
void ws_rat_from_handles(SmtLiraWs *ws, u64 num_bi, u64 den_bi, WsRat *out);
bool ws_rat_neg(SmtLiraWs *ws, WsRat *out, const WsRat *a);
bool ws_rat_add(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b);
bool ws_rat_sub(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b);
bool ws_rat_mul(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b);
bool ws_rat_div(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b);
i64  ws_rat_cmp(SmtLiraWs *ws, const WsRat *a, const WsRat *b);
bool ws_decode_int_lit(SmtLiraWs *ws, u32 tid, WsRat *out);
bool ws_decode_real_lit(SmtLiraWs *ws, u32 tid, WsRat *out);
u64  ws_grow_bytes(SmtLiraWs *ws, u64 ptr, u32 *cap, u32 need, u64 elem_sz);
bool ws_ensure_tid_cap(SmtLiraWs *ws, u32 need);
bool ws_ensure_conf_scr(SmtLiraWs *ws, u32 need);
bool ws_ensure_pool(SmtLiraWs *ws, u64 min_free);
void ws_acc_reset(SmtLiraWs *ws);
bool ws_acc_add_term(SmtLiraWs *ws, u32 var, const WsRat *coeff);
bool ws_acc_add_aff(SmtLiraWs *ws, u32 tid, const WsRat *scale);
u32  ws_acc_commit_hyp(SmtLiraWs *ws, u32 kind, i32 lit, u32 tid);
u32  ws_reg_bin_hyp(SmtLiraWs *ws, u32 kind, u32 va, const WsRat *ca, const WsRat *c0);
bool ws_emit_aff_from_acc(SmtLiraWs *ws, u32 tid);
bool ws_emit_var_aff(SmtLiraWs *ws, u32 tid, u32 lv);
u32  ws_new_bvar(SmtLiraWs *ws, u32 tid, u32 pos_hyp, u32 neg_hyp, u32 kind);
bool ws_add_clause(SmtLiraWs *ws, const i32 *lits, u32 nl);
bool ws_add_cl1(SmtLiraWs *ws, i32 l0);
bool ws_add_cl2(SmtLiraWs *ws, i32 l0, i32 l1);
bool ws_add_cl3(SmtLiraWs *ws, i32 l0, i32 l1, i32 l2);
bool ws_can_support_arena(SmtLiraWs *ws);
bool ws_push_sym_app(SmtLiraWs *ws, u32 tid, u32 sym_id, u32 arg_off, u32 n_args);
u32  ws_mk_uterm(SmtLiraWs *ws, u32 tid);
bool ws_translate_usort_node(SmtLiraWs *ws, u32 tid);
u32  ws_mk_usort_eq_atom(SmtLiraWs *ws, u32 u_tid, u32 v_tid, u32 eq_tid_opt);
bool ws_check_usort_eqs(SmtLiraWs *ws);
u32  ws_mk_lvar(SmtLiraWs *ws, u32 tid, u32 is_int, u32 is_shared);
u32  ws_get_or_mk_to_int_lvar(SmtLiraWs *ws, u32 r_tid);
bool ws_linearize_ite_arith(SmtLiraWs *ws, u32 tid, u32 c, u32 t, u32 e);
bool ws_linearize_abs(SmtLiraWs *ws, u32 tid, u32 c0);
bool ws_linearize_divmod(SmtLiraWs *ws, u32 tid, u32 num_tid, u32 den_tid,
                         const WsRat *d, bool is_div);
bool ws_node_const_rat(SmtLiraWs *ws, u32 tid, WsRat *out);
bool ws_translate_arith_node(SmtLiraWs *ws, u32 tid);
i32  ws_translate_bool_node(SmtLiraWs *ws, u32 tid);
u32  ws_mk_cmp_bvar(SmtLiraWs *ws, u32 tid, u32 lhs, u32 rhs, bool strict);
u32  ws_mk_cpcp_arith_eq_bvar(SmtLiraWs *ws, u32 u_tid, u32 v_tid, u32 eq_tid_opt);
u32  ws_mk_arith_eq_atom(SmtLiraWs *ws, u32 u_tid, u32 v_tid);
bool ws_link_ite_cpcp(SmtLiraWs *ws, u32 tid, u32 c, u32 t, u32 e);
i32  ws_mk_cpcp_bool_eq_lit(SmtLiraWs *ws, u32 p, u32 q);
i32  ws_mk_equiv_pair(SmtLiraWs *ws, i32 a, i32 b);
i32  ws_mk_any_eq_lit(SmtLiraWs *ws, u32 ua, u32 ub);
bool ws_init_arrays(SmtLiraWs *ws, TermArena *ar);
bool ws_get_model_rat(SmtLiraWs *ws, u32 lv, WsRat *out);
bool ws_eval_aff_model(SmtLiraWs *ws, u32 tid, WsRat *out);
bool ws_check_uf_congruence(SmtLiraWs *ws);
bool ws_verify_nl_model(SmtLiraWs *ws);
bool ws_translate_problem(SmtLiraWs *ws);
u64  ws_solve(SmtLiraWs *ws, u8 *out_buf, u64 out_cap);

bool ws_load_src_or_fe(TermArena *ar, const u8 *src, u64 raw_len, u32 qplus1);
bool ws_cpcp_push_step(SmtLiraWs *ws, u32 opc_flags, u32 concl, u32 na, const u32 *args);
bool ws_cpcp_push_step_full(SmtLiraWs *ws, u32 opc_flags, u32 concl,
                            u32 np, const u32 *prems_args, u32 na);
bool ws_cpcp_push_prem1_arg1(SmtLiraWs *ws, u32 opc, u32 concl, u32 prem0, u32 arg0);
bool ws_cpcp_add_base_cl(SmtLiraWs *ws, const i32 *lits, u32 nl);
bool ws_ensure_aux_u32(SmtLiraWs *ws, u32 need);
bool ws_cpcp_emit_cl(SmtLiraWs *ws, u32 opc, u32 concl, const i32 *lits, u32 nl);
bool ws_cpcp_cl2(SmtLiraWs *ws, u32 opc, u32 concl, i32 a, i32 b);
bool ws_cpcp_cl3(SmtLiraWs *ws, u32 opc, u32 concl, i32 a, i32 b, i32 c);
bool ws_cpcp_emit_bool_const(SmtLiraWs *ws, u32 tid, i32 unit_lit, bool is_true);
bool ws_cpcp_emit_refl_cc(SmtLiraWs *ws, u32 u_tid, u32 eq_tid, i32 pos_lit);
bool ws_cpcp_emit_dist2_pos(SmtLiraWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le);
bool ws_cpcp_emit_dist2_neg(SmtLiraWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le);
bool ws_cpcp_emit_eq_lt_excl_lfk(SmtLiraWs *ws, u32 eq_tid, u32 lt_tid,
                                 u32 u_tid, u32 v_tid, u32 is_gt);
u32  ws_mk_not_tid(SmtLiraWs *ws, u32 t);
u32  ws_mk_or2_tid(SmtLiraWs *ws, u32 a, u32 b);
u32  ws_mk_or3_tid(SmtLiraWs *ws, u32 a, u32 b, u32 c);
i32  ws_cpcp_pos_lit(SmtLiraWs *ws, u32 tid);
i32  ws_cpcp_translate_bool_node(SmtLiraWs *ws, u32 tid);
bool ws_cpcp_emit_assertions(SmtLiraWs *ws);
bool ws_cpcp_record_theory_conflict(SmtLiraWs *ws, const i32 *cl_lits, u32 nc);
bool ws_cpcp_check_neq_model(SmtLiraWs *ws);
u64  ws_cpcp_finalize(SmtLiraWs *ws, u64 verdict, u8 *out_buf, u64 out_cap);

} // namespace sundance::lira
#endif
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_rat "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

static inline u64 abs_i64_u(i64 x) {
  return (x < 0) ? (0ULL - static_cast<u64>(x)) : static_cast<u64>(x);
}
static inline u64 gcd_u64_rat(u64 a, u64 b) {
  while (b != 0ULL) { u64 t = a % b; a = b; b = t; }
  return a;
}
static inline bool add_i64_ok(i64 a, i64 b) {
  u64 ua = static_cast<u64>(a); u64 ub = static_cast<u64>(b); u64 ur = ua + ub;
  return (((~(ua ^ ub) & (ua ^ ur)) >> 63ULL) == 0ULL) && (ur != 0x8000000000000000ULL);
}
static inline bool mul_i64_ok(i64 a, i64 b) {
  if (a == 0 || b == 0) { return true; }
  if (a == WS_I64_MIN_S || b == WS_I64_MIN_S) { return false; }
  return abs_i64_u(a) <= WS_I64_MAX_U / abs_i64_u(b);
}

bool ws_ensure_pool(SmtLiraWs *ws, u64 min_free) {
  if (ws->pool == nullptr || sundance_lira_ensure_pool(ws->ctx_h, min_free) == 0u) {
    ws->err = 1u; return false;
  }
  return true;
}

u64 ws_grow_bytes(SmtLiraWs *ws, u64 ptr, u32 *cap, u32 need, u64 elem_sz) {
  if (need <= *cap) { return ptr; }
  u32 oc = *cap;
  u64 min_e = 4096ULL / elem_sz;
  u32 nc = (oc == 0u) ? static_cast<u32>((min_e > 64ULL) ? min_e : 64ULL) : oc;
  while (nc < need) { nc = nc * 2u; }
  u64 ob = static_cast<u64>(oc) * elem_sz; u64 nb = static_cast<u64>(nc) * elem_sz;
  u64 np = sd_pages_realloc(ws->heap, ptr, ob, nb);
  if (np == 0ULL) { ws->err = 1u; return 0ULL; }
  u8 *dst = reinterpret_cast<u8 *>(np);
  for (u64 i = ob; i < nb; i = i + 1ULL) { dst[i] = static_cast<u8>(0u); }
  *cap = nc;
  return np;
}

void ws_rat_from_handles(SmtLiraWs *ws, u64 num_bi, u64 den_bi, WsRat *out) {
  if (num_bi == BI_OOM || den_bi == BI_OOM || den_bi == BI_ZERO) {
    ws->err = 1u; ws_rat_zero(out); return;
  }
  if (((num_bi & 1ULL) != 0ULL) && ((den_bi & 1ULL) != 0ULL)) {
    out->w0 = (num_bi >> 1ULL) | (num_bi & BI_SIGN_BIT);
    out->w1 = (den_bi >> 1ULL) | (den_bi & BI_SIGN_BIT);
    out->is_big = 0u; out->pad = 0u;
    return;
  }
  out->w0 = num_bi; out->w1 = den_bi; out->is_big = 1u; out->pad = 0u;
}

bool ws_rat_to_bigrat(SmtLiraWs *ws, const WsRat *a, BigRat *out) {
  if (!ws_ensure_pool(ws, 16ULL)) { return false; }
  if (a->is_big != 0u) { out->num = a->w0; out->den = a->w1; return true; }
  out->num = bi_from_i64(ws->pool, static_cast<i64>(a->w0));
  out->den = bi_from_i64(ws->pool, static_cast<i64>(a->w1));
  if (out->num == BI_OOM || out->den == BI_OOM) { ws->err = 1u; return false; }
  return true;
}

void ws_rat_set_i64_pair(SmtLiraWs *ws, WsRat *out, i64 n, i64 d) {
  if (d == 0) { ws->err = 1u; ws_rat_zero(out); return; }
  if (n == 0) { ws_rat_zero(out); return; }
  if (n != WS_I64_MIN_S && d != WS_I64_MIN_S) {
    bool neg = ((n < 0) != (d < 0));
    u64 mn = abs_i64_u(n); u64 md = abs_i64_u(d);
    u64 g = gcd_u64_rat(mn, md);
    mn = mn / g; md = md / g;
    out->w0 = static_cast<u64>(neg ? -static_cast<i64>(mn) : static_cast<i64>(mn));
    out->w1 = md; out->is_big = 0u; out->pad = 0u;
    return;
  }
  if (!ws_ensure_pool(ws, 64ULL)) { return; }
  u64 hn = bi_from_i64(ws->pool, n); u64 hd = bi_from_i64(ws->pool, d);
  if (hn == BI_OOM || hd == BI_OOM || br_normalize(ws->pool, &ws->br_scr0, hn, hd) == 0ULL) {
    ws->err = 1u; return;
  }
  ws_rat_from_handles(ws, ws->br_scr0.num, ws->br_scr0.den, out);
}

static bool ws_rat_big_bin(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b, u32 op) {
  if (!ws_rat_to_bigrat(ws, a, &ws->br_scr0) || !ws_rat_to_bigrat(ws, b, &ws->br_scr1) ||
      !ws_ensure_pool(ws, 256ULL)) { return false; }
  u64 rc = (op == 0u) ? br_add(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1)
         : (op == 1u) ? br_sub(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1)
         : (op == 2u) ? br_mul(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1)
                      : br_div(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1);
  if (rc == 0ULL) {
    if (!ws_ensure_pool(ws, 4096ULL)) { return false; }
    rc = (op == 0u) ? br_add(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1)
       : (op == 1u) ? br_sub(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1)
       : (op == 2u) ? br_mul(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1)
                    : br_div(ws->pool, &ws->br_scr2, &ws->br_scr0, &ws->br_scr1);
    if (rc == 0ULL) { ws->err = 1u; return false; }
  }
  ws_rat_from_handles(ws, ws->br_scr2.num, ws->br_scr2.den, out);
  return ws->err == 0u;
}

bool ws_rat_neg(SmtLiraWs *ws, WsRat *out, const WsRat *a) {
  if (a->is_big == 0u && static_cast<i64>(a->w0) != WS_I64_MIN_S) {
    out->w0 = static_cast<u64>(-static_cast<i64>(a->w0));
    out->w1 = a->w1; out->is_big = 0u; out->pad = 0u;
    return true;
  }
  if (!ws_rat_to_bigrat(ws, a, &ws->br_scr0) || !ws_ensure_pool(ws, 64ULL)) { return false; }
  u64 nn = bi_neg(ws->pool, ws->br_scr0.num);
  if (nn == BI_OOM) { ws->err = 1u; return false; }
  ws_rat_from_handles(ws, nn, ws->br_scr0.den, out);
  return ws->err == 0u;
}

bool ws_rat_add(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b) {
  if (ws_rat_is_zero(a)) { ws_rat_copy(out, b); return true; }
  if (ws_rat_is_zero(b)) { ws_rat_copy(out, a); return true; }
  if (a->is_big == 0u && b->is_big == 0u) {
    i64 n1 = static_cast<i64>(a->w0); i64 d1 = static_cast<i64>(a->w1);
    i64 n2 = static_cast<i64>(b->w0); i64 d2 = static_cast<i64>(b->w1);
    u64 g = gcd_u64_rat(static_cast<u64>(d1), static_cast<u64>(d2));
    i64 d1p = d1 / static_cast<i64>(g); i64 d2p = d2 / static_cast<i64>(g);
    if (mul_i64_ok(n1, d2p) && mul_i64_ok(n2, d1p) &&
        add_i64_ok(n1 * d2p, n2 * d1p) && mul_i64_ok(d1p, d2)) {
      ws_rat_set_i64_pair(ws, out, n1 * d2p + n2 * d1p, d1p * d2);
      return ws->err == 0u;
    }
  }
  return ws_rat_big_bin(ws, out, a, b, 0u);
}

bool ws_rat_sub(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b) {
  return ws_rat_neg(ws, &ws->r_scr[7], b) && ws_rat_add(ws, out, a, &ws->r_scr[7]);
}

bool ws_rat_mul(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b) {
  if (ws_rat_is_zero(a) || ws_rat_is_zero(b)) { ws_rat_zero(out); return true; }
  if (a->is_big == 0u && b->is_big == 0u) {
    i64 n1 = static_cast<i64>(a->w0); i64 d1 = static_cast<i64>(a->w1);
    i64 n2 = static_cast<i64>(b->w0); i64 d2 = static_cast<i64>(b->w1);
    u64 g1 = gcd_u64_rat(abs_i64_u(n1), static_cast<u64>(d2));
    u64 g2 = gcd_u64_rat(abs_i64_u(n2), static_cast<u64>(d1));
    i64 a1 = n1 / static_cast<i64>(g1); i64 a2 = n2 / static_cast<i64>(g2);
    i64 b1 = d1 / static_cast<i64>(g2); i64 b2 = d2 / static_cast<i64>(g1);
    if (mul_i64_ok(a1, a2) && mul_i64_ok(b1, b2)) {
      ws_rat_set_i64_pair(ws, out, a1 * a2, b1 * b2);
      return ws->err == 0u;
    }
  }
  return ws_rat_big_bin(ws, out, a, b, 2u);
}

bool ws_rat_div(SmtLiraWs *ws, WsRat *out, const WsRat *a, const WsRat *b) {
  if (ws_rat_is_zero(b)) { ws->err = 1u; return false; }
  if (ws_rat_is_zero(a)) { ws_rat_zero(out); return true; }
  if (a->is_big == 0u && b->is_big == 0u) {
    ws_rat_set_i64_pair(ws, &ws->r_scr[6], static_cast<i64>(b->w1), static_cast<i64>(b->w0));
    return (ws->err == 0u) && ws_rat_mul(ws, out, a, &ws->r_scr[6]);
  }
  return ws_rat_big_bin(ws, out, a, b, 3u);
}

i64 ws_rat_cmp(SmtLiraWs *ws, const WsRat *a, const WsRat *b) {
  if (a->is_big == 0u && b->is_big == 0u && a->w1 == b->w1) {
    i64 an = static_cast<i64>(a->w0); i64 bn = static_cast<i64>(b->w0);
    return (an < bn) ? -1 : ((an > bn) ? 1 : 0);
  }
  if (!ws_rat_to_bigrat(ws, a, &ws->br_scr0) || !ws_rat_to_bigrat(ws, b, &ws->br_scr1)) {
    return -2;
  }
  i64 c = br_cmp(ws->pool, &ws->br_scr0, &ws->br_scr1);
  if (c == -2) { ws->err = 1u; }
  return c;
}

static u64 ws_pack_const_limbs(SmtLiraWs *ws, u64 neg, const u64 *src, u32 n) {
  if (n > ws->cap_limb_scr) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->limb_scr),
                           &ws->cap_limb_scr, n, 8ULL);
    if (np == 0ULL) { return BI_OOM; }
    ws->limb_scr = reinterpret_cast<u64 *>(np);
  }
  for (u32 i = 0u; i < n; i = i + 1u) { ws->limb_scr[i] = src[i]; }
  if (!ws_ensure_pool(ws, static_cast<u64>(n) + 64ULL)) { return BI_OOM; }
  return bi_pack_limbs(ws->pool, neg, ws->limb_scr, static_cast<u64>(n));
}

bool ws_decode_int_lit(SmtLiraWs *ws, u32 tid, WsRat *out) {
  TermArena const *ar = ws->arena;
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (nd.a0 > ar->n_lits || nd.a1 > ar->n_lits - nd.a0) { return false; }
  if (op == NodeOp::INT_NEG && nd.a1 == 0u) { return false; }
  if (nd.a1 == 0u) { ws_rat_zero(out); return true; }
  const u64 *ls = ar->lits + nd.a0;
  if (nd.a1 == 1u && ls[0] <= WS_I64_MAX_U) {
    i64 val = (op == NodeOp::INT_NEG) ? -static_cast<i64>(ls[0]) : static_cast<i64>(ls[0]);
    if (op == NodeOp::INT_NEG && val == 0) { return false; }
    ws_rat_set_i64_pair(ws, out, val, 1);
    return ws->err == 0u;
  }
  u64 h = ws_pack_const_limbs(ws, (op == NodeOp::INT_NEG) ? 1ULL : 0ULL, ls, nd.a1);
  if (h == BI_OOM || (op == NodeOp::INT_NEG && h == BI_ZERO)) { return false; }
  ws_rat_from_handles(ws, h, BI_ONE, out);
  return ws->err == 0u;
}

bool ws_decode_real_lit(SmtLiraWs *ws, u32 tid, WsRat *out) {
  TermArena const *ar = ws->arena;
  NodeRec const &nd = ar->nodes[tid];
  if (nd.a0 > ar->n_lits || nd.a1 > ar->n_lits - nd.a0) { return false; }
  if (nd.a1 == 0u) { ws_rat_zero(out); return true; }
  if (nd.a1 < 3u) { return false; }
  const u64 *ls = ar->lits + nd.a0;
  u64 neg = ls[0] & 1ULL; u64 plen = ls[0] >> 1ULL;
  if (plen == 0ULL || plen >= static_cast<u64>(nd.a1) - 1ULL) { return false; }
  u32 p_n = static_cast<u32>(plen); u32 q_n = nd.a1 - 1u - p_n;
  const u64 *ps = ls + 1u; const u64 *qs = ps + p_n;
  if (ps[p_n - 1u] == 0ULL || qs[q_n - 1u] == 0ULL) { return false; }
  u64 p_pos = ws_pack_const_limbs(ws, 0ULL, ps, p_n);
  u64 q_pos = ws_pack_const_limbs(ws, 0ULL, qs, q_n);
  if (p_pos == BI_OOM || q_pos == BI_OOM || p_pos == BI_ZERO || q_pos == BI_ZERO) { return false; }
  if (!ws_ensure_pool(ws, static_cast<u64>(p_n + q_n) * 4ULL + 128ULL)) { return false; }
  if (bi_gcd(ws->pool, p_pos, q_pos) != BI_ONE) { return false; }
  u64 num_bi = (neg != 0ULL) ? bi_neg(ws->pool, p_pos) : p_pos;
  if (num_bi == BI_OOM) { ws->err = 1u; return false; }
  ws_rat_from_handles(ws, num_bi, q_pos, out);
  return ws->err == 0u;
}

bool ws_ensure_tid_cap(SmtLiraWs *ws, u32 need) {
  if (need <= ws->cap_tid_map) { return true; }
  u32 oc = ws->cap_tid_map; u32 nc = (oc < 256u) ? 256u : oc;
  while (nc < need) { nc = nc * 2u; }
  u64 ob = static_cast<u64>(oc); u64 nb = static_cast<u64>(nc);
  u64 p0 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->aff),
                            ob * sizeof(AffForm), nb * sizeof(AffForm));
  if (p0 == 0ULL) { ws->err = 1u; return false; }
  ws->aff = reinterpret_cast<AffForm *>(p0);
  u64 p1 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->aff_ready), ob, nb);
  if (p1 == 0ULL) { ws->err = 1u; return false; }
  ws->aff_ready = reinterpret_cast<u8 *>(p1);
  u64 p2 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->tid_to_lit), ob * 4ULL, nb * 4ULL);
  if (p2 == 0ULL) { ws->err = 1u; return false; }
  ws->tid_to_lit = reinterpret_cast<i32 *>(p2);
  u64 p3 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->tid_to_lvar), ob * 4ULL, nb * 4ULL);
  if (p3 == 0ULL) { ws->err = 1u; return false; }
  ws->tid_to_lvar = reinterpret_cast<u32 *>(p3);
  u64 p4 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->tid_to_uterm),
                            ob * 4ULL, nb * 4ULL);
  if (p4 == 0ULL) { ws->err = 1u; return false; }
  ws->tid_to_uterm = reinterpret_cast<u32 *>(p4);
  u64 p5 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->to_int_lvar), ob * 4ULL, nb * 4ULL);
  if (p5 == 0ULL) { ws->err = 1u; return false; }
  ws->to_int_lvar = reinterpret_cast<u32 *>(p5);
  u64 p6 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->not_alias_bv),
                            ob * 4ULL, nb * 4ULL);
  if (p6 == 0ULL) { ws->err = 1u; return false; }
  ws->not_alias_bv = reinterpret_cast<u32 *>(p6);
  for (u32 i = oc; i < nc; i = i + 1u) {
    ws->aff[i].off = 0u; ws->aff[i].len = 0u; ws_rat_zero(&ws->aff[i].c);
    ws->aff_ready[i] = 0u; ws->tid_to_lit[i] = 0;
    ws->tid_to_lvar[i] = WS_NONE_U32; ws->tid_to_uterm[i] = WS_NONE_U32;
    ws->to_int_lvar[i] = WS_NONE_U32; ws->not_alias_bv[i] = WS_NONE_U32;
  }
  ws->cap_tid_map = nc;
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_lin "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

bool ws_ensure_conf_scr(SmtLiraWs *ws, u32 need) {
  if (need <= ws->cap_conf_scr) { return true; }
  u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->conf_scr),
                         &ws->cap_conf_scr, need, 4ULL);
  if (np == 0ULL) { return false; }
  ws->conf_scr = reinterpret_cast<i32 *>(np);
  return true;
}

void ws_acc_reset(SmtLiraWs *ws) { ws->acc_len = 0u; ws_rat_zero(&ws->acc_c); }

bool ws_acc_add_term(SmtLiraWs *ws, u32 var, const WsRat *coeff) {
  if (ws_rat_is_zero(coeff)) { return true; }
  for (u32 i = 0u; i < ws->acc_len; i = i + 1u) {
    if (ws->acc_terms[i].var != var) { continue; }
    if (!ws_rat_add(ws, &ws->r_scr[0], &ws->acc_terms[i].c, coeff)) { return false; }
    if (ws_rat_is_zero(&ws->r_scr[0])) {
      if (ws->cpcp_mode != 0u) { sundance_lira_mark_var_vmap(ws->ctx_h, var); }
      u32 last = ws->acc_len - 1u;
      if (i != last) {
        ws->acc_terms[i].var = ws->acc_terms[last].var;
        ws_rat_copy(&ws->acc_terms[i].c, &ws->acc_terms[last].c);
      }
      ws->acc_len = last;
    } else {
      ws_rat_copy(&ws->acc_terms[i].c, &ws->r_scr[0]);
    }
    return true;
  }
  if (ws->acc_len >= ws->cap_acc_terms) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->acc_terms),
                           &ws->cap_acc_terms, ws->acc_len + 1u, sizeof(AffTerm));
    if (np == 0ULL) { return false; }
    ws->acc_terms = reinterpret_cast<AffTerm *>(np);
  }
  u32 idx = ws->acc_len;
  ws->acc_terms[idx].var = var; ws->acc_terms[idx].pad = 0u;
  ws_rat_copy(&ws->acc_terms[idx].c, coeff);
  ws->acc_len = idx + 1u;
  return true;
}

bool ws_acc_add_aff(SmtLiraWs *ws, u32 tid, const WsRat *scale) {
  AffForm const *f = &ws->aff[tid];
  if (!ws_rat_mul(ws, &ws->r_scr[0], &f->c, scale) ||
      !ws_rat_add(ws, &ws->r_scr[1], &ws->acc_c, &ws->r_scr[0])) { return false; }
  ws_rat_copy(&ws->acc_c, &ws->r_scr[1]);
  if (ws_rat_is_zero(scale)) {
    for (u32 i = 0u; i < f->len && ws->cpcp_mode != 0u; i = i + 1u) {
      sundance_lira_mark_var_vmap(ws->ctx_h, ws->aff_terms[f->off + i].var);
    }
    return true;
  }
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    AffTerm const *t = &ws->aff_terms[f->off + i];
    if (!ws_rat_mul(ws, &ws->r_scr[0], &t->c, scale) ||
        !ws_acc_add_term(ws, t->var, &ws->r_scr[0])) { return false; }
  }
  return true;
}

bool ws_emit_aff_from_acc(SmtLiraWs *ws, u32 tid) {
  u32 need = ws->n_aff_terms + ws->acc_len;
  if (need > ws->cap_aff_terms) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->aff_terms),
                           &ws->cap_aff_terms, need, sizeof(AffTerm));
    if (np == 0ULL) { return false; }
    ws->aff_terms = reinterpret_cast<AffTerm *>(np);
  }
  u32 off = ws->n_aff_terms;
  for (u32 i = 0u; i < ws->acc_len; i = i + 1u) {
    ws->aff_terms[off + i].var = ws->acc_terms[i].var; ws->aff_terms[off + i].pad = 0u;
    ws_rat_copy(&ws->aff_terms[off + i].c, &ws->acc_terms[i].c);
  }
  ws->n_aff_terms = off + ws->acc_len;
  ws->aff[tid].off = off; ws->aff[tid].len = ws->acc_len;
  ws_rat_copy(&ws->aff[tid].c, &ws->acc_c);
  ws->aff_ready[tid] = static_cast<u8>(1u);
  return true;
}

bool ws_emit_var_aff(SmtLiraWs *ws, u32 tid, u32 lv) {
  ws_acc_reset(ws);
  return ws_acc_add_term(ws, lv, &ws->rat_one) && ws_emit_aff_from_acc(ws, tid);
}

static u32 ws_commit_hyp_bignum(SmtLiraWs *ws, u32 kind, i32 lit, u32 tid) {
  u32 nt = ws->acc_len;
  if (nt > ws->cap_hyp_bi) {
    u64 pb = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->hyp_bi_scr),
                           &ws->cap_hyp_bi, nt, 8ULL);
    if (pb == 0ULL) { return WS_NONE_U32; }
    ws->hyp_bi_scr = reinterpret_cast<u64 *>(pb);
  }
  if (!ws_ensure_pool(ws, static_cast<u64>(nt) * 32ULL + 1024ULL) ||
      !ws_rat_to_bigrat(ws, &ws->acc_c, &ws->br_scr0)) { return WS_NONE_U32; }
  u64 c0_num = ws->br_scr0.num; u64 c0_den = ws->br_scr0.den; u64 lcm_bi = c0_den;
  for (u32 i = 0u; i < nt; i = i + 1u) {
    if (!ws_rat_to_bigrat(ws, &ws->acc_terms[i].c, &ws->br_scr1)) { return WS_NONE_U32; }
    if (ws->br_scr1.den == BI_ONE) { continue; }
    u64 g = bi_gcd(ws->pool, lcm_bi, ws->br_scr1.den);
    u64 q = (g == BI_OOM) ? BI_OOM : bi_divmod(ws->pool, ws->br_scr1.den, g, nullptr);
    lcm_bi = (q == BI_OOM) ? BI_OOM : bi_mul(ws->pool, lcm_bi, q);
    if (lcm_bi == BI_OOM) { ws->err = 1u; return WS_NONE_U32; }
  }
  u64 mul_c = bi_divmod(ws->pool, lcm_bi, c0_den, nullptr);
  u64 c0_bi = (mul_c == BI_OOM) ? BI_OOM : bi_mul(ws->pool, c0_num, mul_c);
  if (c0_bi == BI_OOM) { ws->err = 1u; return WS_NONE_U32; }
  for (u32 i = 0u; i < nt; i = i + 1u) {
    if (!ws_rat_to_bigrat(ws, &ws->acc_terms[i].c, &ws->br_scr1)) { return WS_NONE_U32; }
    u64 m = bi_divmod(ws->pool, lcm_bi, ws->br_scr1.den, nullptr);
    u64 cb = (m == BI_OOM) ? BI_OOM : bi_mul(ws->pool, ws->br_scr1.num, m);
    if (cb == BI_OOM) { ws->err = 1u; return WS_NONE_U32; }
    ws->hyp_vars_scr[i] = ws->acc_terms[i].var; ws->hyp_bi_scr[i] = cb;
  }
  u32 hid = sundance_lira_add_hyp_bignum(ws->ctx_h, kind, c0_bi,
                                         ws->hyp_vars_scr, ws->hyp_bi_scr, nt);
  if (hid == WS_NONE_U32) { ws->err = 1u; return WS_NONE_U32; }
  sundance_lira_set_hyp_meta(ws->ctx_h, hid, lit, tid);
  return hid;
}

u32 ws_acc_commit_hyp(SmtLiraWs *ws, u32 kind, i32 lit, u32 tid) {
  TermArena const *ar = ws->arena;
  u32 nt = ws->acc_len;
  bool int_ok = (tid != WS_NONE_U32)
    ? (tid < ar->n_nodes && node_nch(ar, tid) >= 1u &&
       ar->nodes[node_ch(ar, tid, 0u)].sort_id == ar->sid_int)
    : (nt > 0u);
  if (kind == HYP_LT && ws_rat_is_int(&ws->acc_c) && int_ok) {
    bool all_int = true;
    for (u32 i = 0u; i < nt; i = i + 1u) {
      u32 v = ws->acc_terms[i].var;
      if (v >= ws->cap_lvar_is_int || ws->lvar_is_int[v] == static_cast<u8>(0u) ||
          !ws_rat_is_int(&ws->acc_terms[i].c)) {
        all_int = false; break;
      }
    }
    if (all_int) {
      if (!ws_rat_add(ws, &ws->acc_c, &ws->acc_c, &ws->rat_one)) { return WS_NONE_U32; }
      kind = HYP_LE;
    }
  }
  if (nt > ws->cap_hyp_vars) {
    u64 pv = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->hyp_vars_scr),
                           &ws->cap_hyp_vars, nt, 4ULL);
    if (pv == 0ULL) { return WS_NONE_U32; }
    ws->hyp_vars_scr = reinterpret_cast<u32 *>(pv);
  }
  bool fast_ok = (nt <= 512u) && (ws->acc_c.is_big == 0u);
  i64 lcm = static_cast<i64>(ws->acc_c.w1);
  for (u32 i = 0u; i < nt && fast_ok; i = i + 1u) {
    i64 d = static_cast<i64>(ws->acc_terms[i].c.w1);
    if (ws->acc_terms[i].c.is_big != 0u || lcm <= 0 || d <= 0) { fast_ok = false; break; }
    u64 a = static_cast<u64>(lcm); u64 b = static_cast<u64>(d);
    while (b != 0ULL) { u64 t = a % b; a = b; b = t; }
    u64 step = static_cast<u64>(d) / a;
    if (static_cast<u64>(lcm) > WS_I64_MAX_U / step) { fast_ok = false; break; }
    lcm = static_cast<i64>(static_cast<u64>(lcm) * step);
  }
  if (fast_ok) {
    if (nt > ws->cap_hyp_i64) {
      u64 pi = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->hyp_i64_scr),
                             &ws->cap_hyp_i64, nt, 8ULL);
      if (pi == 0ULL) { return WS_NONE_U32; }
      ws->hyp_i64_scr = reinterpret_cast<i64 *>(pi);
    }
    i64 c0 = 0; i64 cn = static_cast<i64>(ws->acc_c.w0);
    u64 uc = (cn < 0) ? (0ULL - static_cast<u64>(cn)) : static_cast<u64>(cn);
    u64 mc = static_cast<u64>(lcm / static_cast<i64>(ws->acc_c.w1));
    if (uc != 0ULL && uc > WS_I64_MAX_U / mc) { fast_ok = false; }
    else { u64 p = uc * mc; c0 = (cn < 0) ? -static_cast<i64>(p) : static_cast<i64>(p); }
    for (u32 i = 0u; i < nt && fast_ok; i = i + 1u) {
      i64 an = static_cast<i64>(ws->acc_terms[i].c.w0);
      u64 ua = (an < 0) ? (0ULL - static_cast<u64>(an)) : static_cast<u64>(an);
      u64 ma = static_cast<u64>(lcm / static_cast<i64>(ws->acc_terms[i].c.w1));
      if (ua != 0ULL && ua > WS_I64_MAX_U / ma) { fast_ok = false; break; }
      u64 ap = ua * ma;
      ws->hyp_vars_scr[i] = ws->acc_terms[i].var;
      ws->hyp_i64_scr[i] = (an < 0) ? -static_cast<i64>(ap) : static_cast<i64>(ap);
    }
    if (fast_ok) {
      u32 hid = sundance_lira_add_hyp_i64(ws->ctx_h, kind, c0,
                                          ws->hyp_vars_scr, ws->hyp_i64_scr, nt);
      if (hid == WS_NONE_U32) { ws->err = 1u; return WS_NONE_U32; }
      sundance_lira_set_hyp_meta(ws->ctx_h, hid, lit, tid);
      return hid;
    }
  }
  return ws_commit_hyp_bignum(ws, kind, lit, tid);
}

u32 ws_reg_bin_hyp(SmtLiraWs *ws, u32 kind, u32 va, const WsRat *ca, const WsRat *c0) {
  ws_acc_reset(ws); ws_rat_copy(&ws->acc_c, c0);
  if (va != WS_NONE_U32 && !ws_acc_add_term(ws, va, ca)) { return WS_NONE_U32; }
  return ws_acc_commit_hyp(ws, kind, 0, WS_NONE_U32);
}

u32 ws_new_bvar(SmtLiraWs *ws, u32 tid, u32 pos_hyp, u32 neg_hyp, u32 kind) {
  if (ws->n_bvars >= ws->cap_bvars) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->bvars),
                           &ws->cap_bvars, ws->n_bvars + 1u, sizeof(BVarInfo));
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->bvars = reinterpret_cast<BVarInfo *>(np);
  }
  u32 bv = ws->n_bvars;
  ws->bvars[bv].tid = tid; ws->bvars[bv].pos_hyp = pos_hyp;
  ws->bvars[bv].neg_hyp = neg_hyp; ws->bvars[bv].kind = kind;
  ws->n_bvars = bv + 1u;
  if (pos_hyp != WS_NONE_U32) {
    sundance_lira_set_hyp_meta(ws->ctx_h, pos_hyp, bv_pos_lit(bv), tid);
  }
  if (neg_hyp != WS_NONE_U32) {
    sundance_lira_set_hyp_meta(ws->ctx_h, neg_hyp, bv_neg_lit(bv), tid);
  }
  return bv;
}

bool ws_add_clause(SmtLiraWs *ws, const i32 *lits, u32 nl) {
  if (ws->n_clauses >= ws->cap_clauses) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->clauses),
                           &ws->cap_clauses, ws->n_clauses + 1u, sizeof(ClauseInfo));
    if (np == 0ULL) { return false; }
    ws->clauses = reinterpret_cast<ClauseInfo *>(np);
  }
  if (ws->n_cl_lits + nl > ws->cap_cl_lits) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->cl_lits),
                           &ws->cap_cl_lits, ws->n_cl_lits + nl, 4ULL);
    if (np == 0ULL) { return false; }
    ws->cl_lits = reinterpret_cast<i32 *>(np);
  }
  u32 off = ws->n_cl_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { ws->cl_lits[off + i] = lits[i]; }
  ws->n_cl_lits = off + nl;
  ws->clauses[ws->n_clauses].off = off; ws->clauses[ws->n_clauses].len = nl;
  ws->n_clauses = ws->n_clauses + 1u;
  return true;
}

bool ws_add_cl1(SmtLiraWs *ws, i32 l0) {
  ws->unit3[0] = l0; return ws_add_clause(ws, ws->unit3, 1u);
}
bool ws_add_cl2(SmtLiraWs *ws, i32 l0, i32 l1) {
  ws->unit3[0] = l0; ws->unit3[1] = l1; return ws_add_clause(ws, ws->unit3, 2u);
}
bool ws_add_cl3(SmtLiraWs *ws, i32 l0, i32 l1, i32 l2) {
  ws->unit3[0] = l0; ws->unit3[1] = l1; ws->unit3[2] = l2;
  return ws_add_clause(ws, ws->unit3, 3u);
}

bool ws_ensure_aux_u32(SmtLiraWs *ws, u32 need) {
  if (need <= ws->cap_aux_u32) { return true; }
  u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->aux_u32), &ws->cap_aux_u32, need, 4ULL);
  if (np == 0ULL) { return false; }
  ws->aux_u32 = reinterpret_cast<u32 *>(np);
  return true;
}

bool ws_cpcp_push_step(SmtLiraWs *ws, u32 opc_flags, u32 concl, u32 na, const u32 *args) {
  if (ws->cpcp_mode == 2u) { return true; }
  u32 need = ws->n_step_words + 4u + na;
  if (need > ws->cap_step_words) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->step_words),
                           &ws->cap_step_words, need, 4ULL);
    if (np == 0ULL) { return false; }
    ws->step_words = reinterpret_cast<u32 *>(np);
  }
  u32 p = ws->n_step_words;
  ws->step_words[p] = opc_flags; ws->step_words[p + 1u] = concl;
  ws->step_words[p + 2u] = 0u;   ws->step_words[p + 3u] = na;
  for (u32 i = 0u; i < na; i = i + 1u) { ws->step_words[p + 4u + i] = args[i]; }
  ws->n_step_words = need; ws->n_cpcp_steps = ws->n_cpcp_steps + 1u;
  return true;
}

bool ws_cpcp_add_base_cl(SmtLiraWs *ws, const i32 *lits, u32 nl) {
  if (ws->cpcp_mode == 2u) { return true; }
  if (ws->n_base_cl >= ws->cap_base_cl) {
    u64 p0 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->base_cl_off),
                           &ws->cap_base_cl, ws->n_base_cl + 1u, 4ULL);
    u64 p1 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->base_cl_len),
                           &ws->cap_base_cl2, ws->n_base_cl + 1u, 4ULL);
    if (p0 == 0ULL || p1 == 0ULL) { return false; }
    ws->base_cl_off = reinterpret_cast<u32 *>(p0); ws->base_cl_len = reinterpret_cast<u32 *>(p1);
  }
  if (ws->n_base_lits + nl > ws->cap_base_lits) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->base_lits),
                           &ws->cap_base_lits, ws->n_base_lits + nl, 4ULL);
    if (np == 0ULL) { return false; }
    ws->base_lits = reinterpret_cast<i32 *>(np);
  }
  u32 off = ws->n_base_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { ws->base_lits[off + i] = lits[i]; }
  ws->n_base_lits = off + nl;
  ws->base_cl_off[ws->n_base_cl] = off; ws->base_cl_len[ws->n_base_cl] = nl;
  ws->n_base_cl = ws->n_base_cl + 1u;
  return true;
}

bool ws_cpcp_emit_cl(SmtLiraWs *ws, u32 opc, u32 concl, const i32 *lits, u32 nl) {
  if (ws->cpcp_mode == 2u) { return ws_add_clause(ws, lits, nl); }
  return ws_cpcp_push_step(ws, opc, concl, 0u, nullptr) &&
         ws_cpcp_add_base_cl(ws, lits, nl) && ws_add_clause(ws, lits, nl);
}

bool ws_cpcp_cl2(SmtLiraWs *ws, u32 opc, u32 concl, i32 a, i32 b) {
  if (ws->cpcp_mode == 2u) { return ws_add_cl2(ws, a, b); }
  if (concl == WS_NONE_U32) { ws->err = 1u; return false; }
  if (!ws_cpcp_push_step(ws, opc, concl, 0u, nullptr)) { return false; }
  ws->unit3[0] = a; ws->unit3[1] = b;
  if (!ws_add_clause(ws, ws->unit3, 2u)) { return false; }
  TermArena const *ar = ws->arena;
  u32 cur = ar->nodes[concl].a1;
  if (node_op(ar->nodes[cur]) != NodeOp::OR || node_arity(ar->nodes[cur]) != ArityCode::INLINE2) {
    return ws_cpcp_add_base_cl(ws, ws->unit3, 2u);
  }
  u32 nu = 1u;
  if (!ws_ensure_aux_u32(ws, 16u)) { return false; }
  reinterpret_cast<i32 *>(ws->aux_u32)[0] = a;
  while (node_op(ar->nodes[cur]) == NodeOp::OR &&
         node_arity(ar->nodes[cur]) == ArityCode::INLINE2) {
    if (!ws_ensure_aux_u32(ws, nu + 2u)) { return false; }
    i32 l0 = ws->tid_to_lit[ar->nodes[cur].a0];
    if (l0 == 0) { ws->err = 1u; return false; }
    reinterpret_cast<i32 *>(ws->aux_u32)[nu] = l0; nu = nu + 1u;
    cur = ar->nodes[cur].a1;
  }
  i32 lf = ws->tid_to_lit[cur];
  if (lf == 0) { ws->err = 1u; return false; }
  reinterpret_cast<i32 *>(ws->aux_u32)[nu] = lf; nu = nu + 1u;
  return ws_cpcp_add_base_cl(ws, reinterpret_cast<const i32 *>(ws->aux_u32), nu);
}

bool ws_cpcp_cl3(SmtLiraWs *ws, u32 opc, u32 concl, i32 a, i32 b, i32 c) {
  ws->unit3[0] = a; ws->unit3[1] = b; ws->unit3[2] = c;
  return ws_cpcp_emit_cl(ws, opc, concl, ws->unit3, 3u);
}

bool ws_cpcp_push_prem1_arg1(SmtLiraWs *ws, u32 opc, u32 concl, u32 prem0, u32 arg0) {
  if (ws->cpcp_mode == 2u) { ws->n_cpcp_steps = ws->n_cpcp_steps + 1u; return true; }
  u32 need = ws->n_step_words + 6u;
  if (need > ws->cap_step_words) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->step_words),
                           &ws->cap_step_words, need, 4ULL);
    if (np == 0ULL) { return false; }
    ws->step_words = reinterpret_cast<u32 *>(np);
  }
  u32 p = ws->n_step_words;
  ws->step_words[p] = opc;        ws->step_words[p + 1u] = concl;
  ws->step_words[p + 2u] = 1u;    ws->step_words[p + 3u] = 1u;
  ws->step_words[p + 4u] = prem0; ws->step_words[p + 5u] = arg0;
  ws->n_step_words = need; ws->n_cpcp_steps = ws->n_cpcp_steps + 1u;
  return true;
}

u32 ws_mk_not_tid(SmtLiraWs *ws, u32 t) {
  if (ws->cpcp_mode == 2u) { return 0u; }
  auto r = arena_mk_not(*ws->arena, t);
  if (!r.is_ok() || !ws_ensure_tid_cap(ws, ws->arena->n_nodes + 1u)) {
    ws->err = 1u; return WS_NONE_U32;
  }
  return r.value_unchecked();
}

u32 ws_mk_or2_tid(SmtLiraWs *ws, u32 a, u32 b) {
  if (ws->cpcp_mode == 2u) { return 0u; }
  auto r = arena_mk_binary(*ws->arena, NodeOp::OR, a, b, ws->arena->sid_bool);
  if (!r.is_ok() || !ws_ensure_tid_cap(ws, ws->arena->n_nodes + 1u)) {
    ws->err = 1u; return WS_NONE_U32;
  }
  return r.value_unchecked();
}

u32 ws_mk_or3_tid(SmtLiraWs *ws, u32 a, u32 b, u32 c) {
  if (ws->cpcp_mode == 2u) { return 0u; }
  ws->u32_scr[0] = a; ws->u32_scr[1] = b; ws->u32_scr[2] = c;
  auto r = arena_mk_pooled(*ws->arena, NodeOp::OR, span<const u32>(ws->u32_scr, 3u),
                           ws->arena->sid_bool);
  if (!r.is_ok() || !ws_ensure_tid_cap(ws, ws->arena->n_nodes + 1u)) {
    ws->err = 1u; return WS_NONE_U32;
  }
  return r.value_unchecked();
}

bool ws_cpcp_push_step_full(SmtLiraWs *ws, u32 opc_flags, u32 concl,
                            u32 np, const u32 *prems_args, u32 na) {
  if (ws->cpcp_mode == 2u) { return true; }
  u32 need = ws->n_step_words + 4u + np + na;
  if (need > ws->cap_step_words) {
    u64 np_ptr = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->step_words),
                               &ws->cap_step_words, need, 4ULL);
    if (np_ptr == 0ULL) { return false; }
    ws->step_words = reinterpret_cast<u32 *>(np_ptr);
  }
  u32 p = ws->n_step_words;
  ws->step_words[p] = opc_flags; ws->step_words[p + 1u] = concl;
  ws->step_words[p + 2u] = np;   ws->step_words[p + 3u] = na;
  for (u32 i = 0u; i < np + na; i = i + 1u) { ws->step_words[p + 4u + i] = prems_args[i]; }
  ws->n_step_words = need; ws->n_cpcp_steps = ws->n_cpcp_steps + 1u;
  return true;
}

static bool ws_ensure_cert_aux(SmtLiraWs *ws, u32 end_off) {
  if (end_off <= ws->cap_cert_aux) { return true; }
  u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                         &ws->cap_cert_aux, end_off, 1ULL);
  if (np == 0ULL) { return false; }
  ws->cert_aux = reinterpret_cast<u8 *>(np);
  return true;
}

bool ws_cpcp_emit_bool_const(SmtLiraWs *ws, u32 tid, i32 unit_lit, bool is_true) {
  if (ws->cpcp_mode == 2u) { return ws_add_cl1(ws, unit_lit); }
  u32 concl = is_true ? tid : ws_mk_not_tid(ws, tid);
  if (concl == WS_NONE_U32) { ws->err = 1u; return false; }
  u32 n_bn = is_true ? 2u : 3u; u32 root = is_true ? 1u : 2u;
  u32 prog_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 prog_len = (8u + n_bn * 5u) * 4u;
  u32 tail_off = (prog_off + prog_len + 7u) & ~7u;
  u32 n_tmap = ((tid > concl) ? tid : concl) + 1u;
  u32 end_off = (tail_off + 16u + n_tmap * 4u + 7u) & ~7u;
  if (!ws_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
  u8 *pp = ws->cert_aux + prog_off;
  write_u32_le(pp + 0ULL, 0x31505642u); write_u32_le(pp + 4ULL, 1u);
  write_u32_le(pp + 12ULL, n_bn);       write_u32_le(pp + 20ULL, root);
  write_u32_le(pp + 32ULL, 25u); write_u32_le(pp + 36ULL, 1u);
  write_u32_le(pp + 40ULL, is_true ? 1u : 0u);
  write_u32_le(pp + 52ULL, 26u); write_u32_le(pp + 56ULL, 1u);
  if (!is_true) {
    write_u32_le(pp + 72ULL, 26u); write_u32_le(pp + 76ULL, 1u); write_u32_le(pp + 80ULL, 1u);
  }
  u8 *tp = ws->cert_aux + tail_off;
  write_u32_le(tp + 4ULL, n_tmap);
  for (u32 i = 0u; i < n_tmap; i = i + 1u) {
    write_u32_le(tp + 16ULL + static_cast<u64>(i) * 4ULL, WS_NONE_U32);
  }
  write_u32_le(tp + 16ULL + static_cast<u64>(tid) * 4ULL, 0u);
  if (!is_true) { write_u32_le(tp + 16ULL + static_cast<u64>(concl) * 4ULL, 1u); }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = prog_off; ws->u32_scr[1] = prog_len;
  ws->unit3[0] = unit_lit;
  return ws_cpcp_push_step(ws, 0x0088u, concl, 2u, ws->u32_scr) &&
         ws_cpcp_add_base_cl(ws, ws->unit3, 1u) && ws_add_clause(ws, ws->unit3, 1u);
}

bool ws_cpcp_emit_refl_cc(SmtLiraWs *ws, u32 u_tid, u32 eq_tid, i32 pos_lit) {
  if (ws->cpcp_mode == 2u) { return ws_add_cl1(ws, pos_lit); }
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = 40u; u32 map_off = cc_off + cc_len;
  u32 end_off = (map_off + 4u + 7u) & ~7u;
  if (!ws_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
  u8 *cp = ws->cert_aux + cc_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, 1u);
  write_u32_le(cp + 28ULL, u_tid);      write_u32_le(ws->cert_aux + map_off, u_tid);
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = 1u; ws->unit3[0] = pos_lit;
  return ws_cpcp_push_step(ws, 0x0082u, eq_tid, 4u, ws->u32_scr) &&
         ws_cpcp_add_base_cl(ws, ws->unit3, 1u) && ws_add_clause(ws, ws->unit3, 1u);
}

bool ws_cpcp_emit_dist2_pos(SmtLiraWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le) {
  if (ws->cpcp_mode == 2u) { return ws_add_cl2(ws, ld, le); }
  u32 eq_tid = ws->bvars[lit_to_bv(le)].tid;
  u32 concl = ws_mk_or2_tid(ws, dist_tid, eq_tid);
  if (concl == WS_NONE_U32) { return false; }
  bool same = (a_tid == b_tid); u32 n_cc = same ? 1u : 2u; u32 neq = same ? 0u : 1u;
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * neq) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (!ws_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, neq);         write_u32_le(cp + 20ULL, same ? 0u : 1u);
  write_u32_le(cp + 28ULL, a_tid);      write_u32_le(mp + 0ULL, a_tid);
  if (!same) {
    write_u32_le(cp + 44ULL, b_tid);    write_u32_le(mp + 4ULL, b_tid);
    write_u32_le(cp + 60ULL, 1u);
  }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc; ws->unit3[0] = ld; ws->unit3[1] = le;
  return ws_cpcp_push_step(ws, 0x0082u, concl, 4u, ws->u32_scr) &&
         ws_cpcp_add_base_cl(ws, ws->unit3, 2u) && ws_add_clause(ws, ws->unit3, 2u);
}

bool ws_cpcp_emit_dist2_neg(SmtLiraWs *ws, u32 dist_tid, u32 a_tid, u32 b_tid, i32 ld, i32 le) {
  if (ws->cpcp_mode == 2u) { return ws_add_cl2(ws, -ld, -le); }
  TermArena *ar = ws->arena; u32 eq_tid = ws->bvars[lit_to_bv(le)].tid;
  u32 neq_tid = ws_mk_not_tid(ws, eq_tid); u32 ndist_tid = ws_mk_not_tid(ws, dist_tid);
  if (neq_tid == WS_NONE_U32 || ndist_tid == WS_NONE_U32) { return false; }
  auto ir = arena_mk_binary(*ar, NodeOp::IMPLIES, dist_tid, neq_tid, ar->sid_bool);
  if (!ir.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { ws->err = 1u; return false; }
  u32 imp_tid = ir.value_unchecked(); u32 nimp_tid = ws_mk_not_tid(ws, imp_tid);
  u32 cl_tid = (nimp_tid != WS_NONE_U32) ? ws_mk_or3_tid(ws, nimp_tid, ndist_tid, neq_tid)
                                         : WS_NONE_U32;
  u32 bv_imp = (cl_tid != WS_NONE_U32)
                 ? ws_new_bvar(ws, imp_tid, WS_NONE_U32, WS_NONE_U32, BV_PURE) : WS_NONE_U32;
  if (bv_imp == WS_NONE_U32) { return false; }
  u32 s0 = ws->n_cpcp_steps;
  if (!ws_cpcp_push_step_full(ws, 0x0003u, dist_tid, 0u, nullptr, 0u)) { return false; }
  bool same = (a_tid == b_tid); u32 n_cc = same ? 1u : 2u; u32 neq = same ? 0u : 1u;
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u; u32 cc_len = (6u + 4u * n_cc + 2u * neq + 2u) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (!ws_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, neq);         write_u32_le(cp + 12ULL, 1u);
  write_u32_le(cp + 28ULL, a_tid);      write_u32_le(mp + 0ULL, a_tid);
  if (!same) {
    write_u32_le(cp + 44ULL, b_tid);    write_u32_le(mp + 4ULL, b_tid);
    write_u32_le(cp + 60ULL, 1u);       write_u32_le(cp + 68ULL, 1u);
  }
  ws->n_cert_aux = end_off; u32 s1 = ws->n_cpcp_steps;
  ws->u32_scr[0] = s0; ws->u32_scr[1] = cc_off; ws->u32_scr[2] = cc_len;
  ws->u32_scr[3] = map_off; ws->u32_scr[4] = n_cc;
  if (!ws_cpcp_push_step_full(ws, 0x0082u, neq_tid, 1u, ws->u32_scr, 4u)) { return false; }
  ws->u32_scr[0] = s1;
  if (!ws_cpcp_push_step_full(ws, 0x0004u, imp_tid, 1u, ws->u32_scr, 0u) ||
      !ws_cpcp_push_step_full(ws, 0x0044u, cl_tid, 0u, nullptr, 0u)) { return false; }
  i32 v_imp = bv_pos_lit(bv_imp); ws->unit3[0] = v_imp;
  if (!ws_cpcp_add_base_cl(ws, ws->unit3, 1u)) { return false; }
  ws->unit3[0] = -v_imp; ws->unit3[1] = -ld; ws->unit3[2] = -le;
  if (!ws_cpcp_add_base_cl(ws, ws->unit3, 3u)) { return false; }
  ws->unit3[0] = -ld; ws->unit3[1] = -le; return ws_add_clause(ws, ws->unit3, 2u);
}

bool ws_cpcp_emit_eq_lt_excl_lfk(SmtLiraWs *ws, u32 eq_tid, u32 lt_tid,
                                 u32 u_tid, u32 v_tid, u32 is_gt) {
  if (ws->cpcp_mode == 2u) { return ws_add_clause(ws, ws->unit3, 2u); }
  u32 neq_t = ws_mk_not_tid(ws, eq_tid); u32 nlt_t = ws_mk_not_tid(ws, lt_tid);
  u32 concl = (neq_t != WS_NONE_U32 && nlt_t != WS_NONE_U32)
                ? ws_mk_or2_tid(ws, neq_t, nlt_t) : WS_NONE_U32;
  if (concl == WS_NONE_U32) { return false; }
  u32 asort = (ws->arena->nodes[u_tid].sort_id == ws->arena->sid_real) ? 1u : 0u;
  bool same = (u_tid == v_tid);
  u32 n_vars = same ? 2u : 3u; u32 n_hyps = same ? 1u : 2u; u64 tot_t = same ? 0ULL : 4ULL;
  u32 lp_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 lp_len = static_cast<u32>((2ULL + static_cast<u64>(n_hyps) + 2ULL * tot_t) * 8ULL);
  u32 lc_off = lp_off + lp_len; u32 lc_len = (2u + n_hyps) * 8u;
  u32 vm_off = (lc_off + lc_len + 7u) & ~7u;
  u32 end_off = (vm_off + (n_vars + 1u) * 4u + 7u) & ~7u;
  if (!ws_ensure_cert_aux(ws, end_off)) { return false; }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
  u8 *lp = ws->cert_aux + lp_off;
  write_u64_le(lp + 0ULL, 0x314B464CULL | (static_cast<u64>(n_vars) << 32ULL));
  write_u64_le(lp + 8ULL, static_cast<u64>(n_hyps) | (tot_t << 32ULL));
  if (same) {
    write_u64_le(lp + 16ULL, 1ULL);
  } else {
    i64 sgn = (is_gt != 0u) ? -1LL : 1LL;
    write_u64_le(lp + 16ULL, 2ULL | (2ULL << 8ULL));
    write_u64_le(lp + 24ULL, 1ULL); write_u64_le(lp + 32ULL, 1ULL);
    write_u64_le(lp + 40ULL, 2ULL); write_u64_le(lp + 48ULL, static_cast<u64>(-1LL));
    write_u64_le(lp + 56ULL, 1ULL | (2ULL << 8ULL));
    write_u64_le(lp + 64ULL, 1ULL); write_u64_le(lp + 72ULL, static_cast<u64>(sgn));
    write_u64_le(lp + 80ULL, 2ULL); write_u64_le(lp + 88ULL, static_cast<u64>(-sgn));
  }
  u8 *lc = ws->cert_aux + lc_off;
  write_u64_le(lc + 0ULL, static_cast<u64>(n_hyps) | (1ULL << 32ULL));
  write_u64_le(lc + 8ULL, 0ULL);
  if (same) {
    write_u64_le(lc + 16ULL, 1ULL);
  } else {
    write_u64_le(lc + 16ULL, static_cast<u64>((is_gt != 0u) ? 1LL : -1LL));
    write_u64_le(lc + 24ULL, 1ULL);
  }
  u8 *vm = ws->cert_aux + vm_off;
  write_u32_le(vm + 0ULL, asort); write_u32_le(vm + 4ULL, 0u);
  write_u32_le(vm + 8ULL, u_tid);
  if (!same) { write_u32_le(vm + 12ULL, v_tid); }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = lp_off; ws->u32_scr[1] = lp_len;
  ws->u32_scr[2] = lc_off;  ws->u32_scr[3] = lc_len;
  return ws_cpcp_push_step(ws, 0x0084u, concl, 4u, ws->u32_scr) &&
         ws_cpcp_add_base_cl(ws, ws->unit3, 2u) && ws_add_clause(ws, ws->unit3, 2u);
}

i32 ws_cpcp_pos_lit(SmtLiraWs *ws, u32 tid) {
  if (!ws_ensure_tid_cap(ws, tid + 2u)) { return 0; }
  i32 l = ws->tid_to_lit[tid];
  if (l >= 0) { return l; }
  if (ws->not_alias_bv[tid] != WS_NONE_U32) { return bv_pos_lit(ws->not_alias_bv[tid]); }
  TermArena *ar = ws->arena; u32 inner = ws->bvars[lit_to_bv(l)].tid;
  if (inner == WS_NONE_U32 || inner >= ar->n_nodes) { ws->err = 1u; return 0; }
  u32 f1 = 0u; u32 f2 = 0u;
  if (ws->cpcp_mode == 1u) {
    auto f1r = arena_mk_binary(*ar, NodeOp::IMPLIES, inner, inner, ar->sid_bool);
    auto f2r = arena_mk_binary(*ar, NodeOp::IMPLIES, tid, tid, ar->sid_bool);
    if (!f1r.is_ok() || !f2r.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) {
      ws->err = 1u; return 0;
    }
    f1 = f1r.value_unchecked(); f2 = f2r.value_unchecked();
  }
  u32 nf1 = ws_mk_not_tid(ws, f1); u32 nf2 = ws_mk_not_tid(ws, f2);
  u32 nnt = ws_mk_not_tid(ws, tid);
  u32 bv_f1 = ws_new_bvar(ws, f1, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  u32 bv_f2 = ws_new_bvar(ws, f2, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  u32 bv_nt = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (nf1 == WS_NONE_U32 || nf2 == WS_NONE_U32 || nnt == WS_NONE_U32 ||
      bv_f1 == WS_NONE_U32 || bv_f2 == WS_NONE_U32 || bv_nt == WS_NONE_U32) { return 0; }
  ws->not_alias_bv[tid] = bv_nt;
  i32 vf1 = bv_pos_lit(bv_f1); i32 vf2 = bv_pos_lit(bv_f2);
  i32 vnt = bv_pos_lit(bv_nt); i32 vin = -l;
  if (!ws_cpcp_cl2(ws, 0x0045u, ws_mk_or2_tid(ws, f1, inner), vf1, vin) ||
      !ws_cpcp_cl2(ws, 0x0046u, ws_mk_or2_tid(ws, f1, tid), vf1, -vin) ||
      !ws_cpcp_cl3(ws, 0x0044u, ws_mk_or3_tid(ws, nf1, tid, inner), -vf1, vnt, vin) ||
      !ws_cpcp_cl2(ws, 0x0045u, ws_mk_or2_tid(ws, f2, tid), vf2, vnt) ||
      !ws_cpcp_cl2(ws, 0x0046u, ws_mk_or2_tid(ws, f2, nnt), vf2, -vnt) ||
      !ws_cpcp_cl3(ws, 0x0044u, ws_mk_or3_tid(ws, nf2, nnt, tid), -vf2, -vnt, -vin)) {
    return 0;
  }
  return (ws->err == 0u) ? vnt : 0;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_atoms "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

u32 ws_mk_cmp_bvar(SmtLiraWs *ws, u32 tid, u32 lhs, u32 rhs, bool strict) {
  if (lhs >= ws->cap_tid_map || rhs >= ws->cap_tid_map ||
      ws->aff_ready[lhs] == 0u || ws->aff_ready[rhs] == 0u) { return WS_NONE_U32; }
  if (tid != WS_NONE_U32 && tid < ws->cap_tid_map && ws->tid_to_lit[tid] > 0) {
    return lit_to_bv(ws->tid_to_lit[tid]);
  }
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, lhs, &ws->rat_one) ||
      !ws_acc_add_aff(ws, rhs, &ws->rat_neg1)) { return WS_NONE_U32; }
  u32 h_pos = ws_acc_commit_hyp(ws, strict ? HYP_LT : HYP_LE, 0, tid);
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, rhs, &ws->rat_one) ||
      !ws_acc_add_aff(ws, lhs, &ws->rat_neg1)) { return WS_NONE_U32; }
  u32 h_neg = ws_acc_commit_hyp(ws, strict ? HYP_LE : HYP_LT, 0, tid);
  if (h_pos == WS_NONE_U32 || h_neg == WS_NONE_U32) { return WS_NONE_U32; }
  u32 bv = ws_new_bvar(ws, tid, h_pos, h_neg, BV_ARITH);
  if (bv != WS_NONE_U32 && tid != WS_NONE_U32 && tid < ws->cap_tid_map &&
      ws->tid_to_lit[tid] == 0) {
    ws->tid_to_lit[tid] = bv_pos_lit(bv);
  }
  return bv;
}

u32 ws_mk_cpcp_arith_eq_bvar(SmtLiraWs *ws, u32 u_tid, u32 v_tid, u32 eq_tid_opt) {
  TermArena *ar = ws->arena;
  if (u_tid >= ws->cap_tid_map || v_tid >= ws->cap_tid_map ||
      ws->aff_ready[u_tid] == 0u || ws->aff_ready[v_tid] == 0u ||
      ar->nodes[u_tid].sort_id != ar->nodes[v_tid].sort_id) { return WS_NONE_U32; }
  for (u32 i = 0u; i < ws->n_eq_pairs; i = i + 1u) {
    u32 eu = ws->eq_pairs[i].u_tid; u32 ev = ws->eq_pairs[i].v_tid;
    if ((eu == u_tid && ev == v_tid) || (eu == v_tid && ev == u_tid)) {
      u32 ebv = ws->eq_pairs[i].bv;
      if (eq_tid_opt == WS_NONE_U32 || ws->bvars[ebv].tid == eq_tid_opt) { return ebv; }
    }
  }
  u32 eq_tid = eq_tid_opt;
  if (eq_tid == WS_NONE_U32) {
    auto er = arena_mk_binary(*ar, NodeOp::EQ, u_tid, v_tid, ar->sid_bool);
    if (!er.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) {
      ws->err = 1u; return WS_NONE_U32;
    }
    eq_tid = er.value_unchecked();
  }
  if (ws->tid_to_lit[eq_tid] > 0) { return lit_to_bv(ws->tid_to_lit[eq_tid]); }
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, u_tid, &ws->rat_one) || !ws_acc_add_aff(ws, v_tid, &ws->rat_neg1)) {
    return WS_NONE_U32;
  }
  u32 hp = ws_acc_commit_hyp(ws, HYP_EQ, 0, eq_tid);
  u32 bv_eq = (hp == WS_NONE_U32) ? WS_NONE_U32
                                  : ws_new_bvar(ws, eq_tid, hp, WS_NONE_U32, BV_ARITH);
  if (bv_eq == WS_NONE_U32) { return WS_NONE_U32; }
  ws->tid_to_lit[eq_tid] = bv_pos_lit(bv_eq);
  u32 pad_flag = 0u;
  if (u_tid == v_tid) {
    if (!ws_cpcp_emit_refl_cc(ws, u_tid, eq_tid, bv_pos_lit(bv_eq))) { return WS_NONE_U32; }
    pad_flag = 1u;
  }
  if (ws->n_eq_pairs >= ws->cap_eq_pairs) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->eq_pairs),
                           &ws->cap_eq_pairs, ws->n_eq_pairs + 1u, sizeof(EqPairEnt));
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->eq_pairs = reinterpret_cast<EqPairEnt *>(np);
  }
  u32 eidx = ws->n_eq_pairs; ws->n_eq_pairs = eidx + 1u;
  ws->eq_pairs[eidx].u_tid = u_tid; ws->eq_pairs[eidx].v_tid = v_tid;
  ws->eq_pairs[eidx].bv = bv_eq;    ws->eq_pairs[eidx].pad = pad_flag;
  return bv_eq;
}

u32 ws_mk_arith_eq_atom(SmtLiraWs *ws, u32 u_tid, u32 v_tid) {
  u32 a = (u_tid <= v_tid) ? u_tid : v_tid; u32 b = (u_tid <= v_tid) ? v_tid : u_tid;
  if (ws->cpcp_mode != 0u) { return ws_mk_cpcp_arith_eq_bvar(ws, a, b, WS_NONE_U32); }
  for (u32 i = 0u; i < ws->n_eq_pairs; i = i + 1u) {
    u32 eu = ws->eq_pairs[i].u_tid; u32 ev = ws->eq_pairs[i].v_tid;
    if ((eu == a && ev == b) || (eu == b && ev == a)) { return ws->eq_pairs[i].bv; }
  }
  u32 bv_le = ws_mk_cmp_bvar(ws, WS_NONE_U32, a, b, false);
  u32 bv_ge = ws_mk_cmp_bvar(ws, WS_NONE_U32, b, a, false);
  u32 bv_eq = (bv_le == WS_NONE_U32 || bv_ge == WS_NONE_U32)
                ? WS_NONE_U32 : ws_new_bvar(ws, WS_NONE_U32, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv_eq == WS_NONE_U32) { return WS_NONE_U32; }
  i32 lle = bv_pos_lit(bv_le); i32 lge = bv_pos_lit(bv_ge); i32 leq = bv_pos_lit(bv_eq);
  if (!ws_add_cl2(ws, -leq, lle) || !ws_add_cl2(ws, -leq, lge) ||
      !ws_add_cl3(ws, -lle, -lge, leq)) { return WS_NONE_U32; }
  if (ws->n_eq_pairs >= ws->cap_eq_pairs) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->eq_pairs),
                           &ws->cap_eq_pairs, ws->n_eq_pairs + 1u, sizeof(EqPairEnt));
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->eq_pairs = reinterpret_cast<EqPairEnt *>(np);
  }
  ws->eq_pairs[ws->n_eq_pairs].u_tid = a; ws->eq_pairs[ws->n_eq_pairs].v_tid = b;
  ws->eq_pairs[ws->n_eq_pairs].bv = bv_eq; ws->eq_pairs[ws->n_eq_pairs].pad = 0u;
  ws->n_eq_pairs = ws->n_eq_pairs + 1u;
  return bv_eq;
}

static u32 ws_mk_ite_guard_bvar(SmtLiraWs *ws, u32 tid, u32 br) {
  TermArena *ar = ws->arena;
  auto er = arena_mk_binary(*ar, NodeOp::EQ, tid, br, ar->sid_bool);
  if (!er.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) {
    ws->err = 1u; return WS_NONE_U32;
  }
  u32 eq_t = er.value_unchecked();
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, tid, &ws->rat_one) || !ws_acc_add_aff(ws, br, &ws->rat_neg1)) {
    return WS_NONE_U32;
  }
  u32 hp = ws_acc_commit_hyp(ws, HYP_EQ, 0, eq_t);
  return (hp == WS_NONE_U32) ? WS_NONE_U32 : ws_new_bvar(ws, eq_t, hp, WS_NONE_U32, BV_GUARD);
}

bool ws_link_ite_cpcp(SmtLiraWs *ws, u32 tid, u32 c, u32 t, u32 e) {
  i32 pc = ws_cpcp_pos_lit(ws, c);
  u32 bvt = ws_mk_ite_guard_bvar(ws, tid, t);
  u32 bve = ws_mk_ite_guard_bvar(ws, tid, e);
  if (pc == 0 || bvt == WS_NONE_U32 || bve == WS_NONE_U32) {
    return false;
  }
  return ws_add_cl2(ws, -pc, bv_pos_lit(bvt)) && ws_add_cl2(ws, pc, bv_pos_lit(bve));
}

bool ws_get_model_rat(SmtLiraWs *ws, u32 lv, WsRat *out) {
  if (sundance_lira_get_model_bignum(ws->ctx_h, lv, &ws->tmp_nd0) == 0u) {
    ws->err = 1u; return false;
  }
  ws_rat_from_handles(ws, ws->tmp_nd0, ws->tmp_nd1, out);
  return ws->err == 0u;
}

bool ws_eval_aff_model(SmtLiraWs *ws, u32 tid, WsRat *out) {
  AffForm const *f = &ws->aff[tid]; ws_rat_copy(out, &f->c);
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    AffTerm const *t = &ws->aff_terms[f->off + i];
    if (!ws_get_model_rat(ws, t->var, &ws->r_scr[5]) ||
        !ws_rat_mul(ws, &ws->r_scr[6], &t->c, &ws->r_scr[5]) ||
        !ws_rat_add(ws, out, out, &ws->r_scr[6])) { return false; }
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_ops "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

static bool is_supported_op(TermArena const *ar, u32 tid) {
  NodeRec const &nd = ar->nodes[tid];
  NodeOp op = node_op(nd); ArityCode ac = node_arity(nd);
  if (nd.sort_id >= ar->n_sorts) { return false; }
  if (op == NodeOp::SYM_REF) {
    return ac == ArityCode::SYM_REF && nd.a0 < ar->n_syms &&
           sym_kind(ar->syms[nd.a0]) == SymKind::FUN && is_val_sort(ar, nd.sort_id);
  }
  if (op == NodeOp::SYM_APP) {
    if (ac != ArityCode::SYM_APP || !is_val_sort(ar, nd.sort_id) ||
        nd.a0 > ar->n_pool || nd.a1 > ar->n_pool - nd.a0 || nd.a1 < 2u) { return false; }
    u32 sy = ar->pool[nd.a0];
    if (sy >= ar->n_syms || sym_kind(ar->syms[sy]) != SymKind::FUN ||
        sym_arity(ar->syms[sy]) != nd.a1 - 1u) { return false; }
    for (u32 k = 1u; k < nd.a1; k = k + 1u) {
      u32 ch = ar->pool[nd.a0 + k];
      if (ch >= tid || !is_val_sort(ar, ar->nodes[ch].sort_id)) { return false; }
    }
    return true;
  }
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
    return ac == ArityCode::LITERAL;
  }
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) { return ac == ArityCode::INLINE0; }
  if (op == NodeOp::NOT || op == NodeOp::INT_NEG_OP || op == NodeOp::INT_ABS ||
      op == NodeOp::TO_REAL || op == NodeOp::TO_INT || op == NodeOp::IS_INT ||
      op == NodeOp::REAL_NEG_OP || op == NodeOp::REAL_ABS) { return ac == ArityCode::INLINE1; }
  if (op == NodeOp::XOR || op == NodeOp::IMPLIES || op == NodeOp::INT_DIV ||
      op == NodeOp::INT_MOD || op == NodeOp::REAL_DIV) { return ac == ArityCode::INLINE2; }
  if (op == NodeOp::ITE) {
    return ac == ArityCode::POOLED && nd.a1 == 3u && is_val_sort(ar, nd.sort_id);
  }
  if (op == NodeOp::EQ || op == NodeOp::DISTINCT) {
    u32 nc = node_nch(ar, tid);
    return (ac == ArityCode::INLINE2 || (ac == ArityCode::POOLED && nd.a0 <= ar->n_pool &&
            nd.a1 <= ar->n_pool - nd.a0)) && nc >= 2u &&
           is_val_sort(ar, ar->nodes[node_ch(ar, tid, 0u)].sort_id);
  }
  if (op == NodeOp::AND || op == NodeOp::OR ||
      op == NodeOp::INT_ADD || op == NodeOp::INT_SUB || op == NodeOp::INT_MUL ||
      op == NodeOp::INT_LE || op == NodeOp::INT_LT || op == NodeOp::INT_GE ||
      op == NodeOp::INT_GT || op == NodeOp::REAL_ADD || op == NodeOp::REAL_SUB ||
      op == NodeOp::REAL_MUL || op == NodeOp::REAL_LE || op == NodeOp::REAL_LT ||
      op == NodeOp::REAL_GE || op == NodeOp::REAL_GT) {
    u32 nc = node_nch(ar, tid);
    return (ac == ArityCode::INLINE2 || (ac == ArityCode::POOLED && nd.a0 <= ar->n_pool &&
            nd.a1 <= ar->n_pool - nd.a0)) && nc >= 1u;
  }
  return false;
}

static u32 ws_push_dfs(SmtLiraWs *ws, u32 sp, u32 tid, u32 bound) {
  if (tid >= bound) { return WS_NONE_U32; }
  if (ws->reach[tid] != static_cast<u8>(0u)) { return sp; }
  ws->reach[tid] = static_cast<u8>(1u);
  if (sp >= ws->cap_dfs_scr) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                           &ws->cap_dfs_scr, sp + 1u, 4ULL);
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->dfs_scr = reinterpret_cast<u32 *>(np);
  }
  ws->dfs_scr[sp] = tid;
  return sp + 1u;
}

bool ws_can_support_arena(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  bool raw_wit = (ws->cpcp_mode == 0u) && (ws->cfg.out_cap >= 24ULL);
  if (ar->n_lemmas != 0u || ar->n_dt != 0u || ar->n_nodes == 0u) { return false; }
  for (u32 s = 0u; s < ar->n_sorts; s = s + 1u) {
    u32 sk = ar->sorts[s].kind;
    if (sk == static_cast<u32>(SortKind::USORT) && !raw_wit) { ws->use_ufmd = 1u; continue; }
    if (sk != static_cast<u32>(SortKind::BOOL) && sk != static_cast<u32>(SortKind::INT) &&
        sk != static_cast<u32>(SortKind::REAL)) { return false; }
  }
  u32 sp = 0u;
  for (u32 a = 0u; a < ar->n_asserts; a = a + 1u) {
    sp = ws_push_dfs(ws, sp, ar->asserts[a], ar->n_nodes);
    if (sp == WS_NONE_U32) { return false; }
  }
  while (sp > 0u) {
    sp = sp - 1u; u32 cur = ws->dfs_scr[sp];
    if (!is_supported_op(ar, cur)) { return false; }
    if (node_op(ar->nodes[cur]) == NodeOp::SYM_APP) {
      if (raw_wit && !is_arith_sort(ar, ar->nodes[cur].sort_id)) { return false; }
      u32 base = ar->nodes[cur].a0 + 1u; u32 na = ar->nodes[cur].a1 - 1u;
      for (u32 k = 0u; k < na; k = k + 1u) {
        sp = ws_push_dfs(ws, sp, ar->pool[base + k], cur);
        if (sp == WS_NONE_U32) { return false; }
      }
    } else {
      u32 nc = node_nch(ar, cur);
      for (u32 k = 0u; k < nc; k = k + 1u) {
        sp = ws_push_dfs(ws, sp, node_ch(ar, cur, k), cur);
        if (sp == WS_NONE_U32) { return false; }
      }
    }
  }
  return true;
}

u32 ws_mk_lvar(SmtLiraWs *ws, u32 tid, u32 is_int, u32 is_shared) {
  if (ws->n_lvars >= ws->cap_lvars) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->lvars),
                           &ws->cap_lvars, ws->n_lvars + 1u, sizeof(LVarInfo));
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->lvars = reinterpret_cast<LVarInfo *>(np);
  }
  u32 lv = sundance_lira_add_var(ws->ctx_h, is_int, tid, is_shared);
  if (lv == WS_NONE_U32) { ws->err = 1u; return WS_NONE_U32; }
  if (lv >= ws->cap_lvar_is_int) {
    u64 np2 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->lvar_is_int),
                            &ws->cap_lvar_is_int, lv + 1u, 1ULL);
    if (np2 == 0ULL) { return WS_NONE_U32; }
    ws->lvar_is_int = reinterpret_cast<u8 *>(np2);
  }
  ws->lvar_is_int[lv] = static_cast<u8>(is_int != 0u ? 1u : 0u);
  ws->lvars[ws->n_lvars].tid = tid; ws->lvars[ws->n_lvars].is_int = is_int;
  ws->n_lvars = ws->n_lvars + 1u;
  if (tid < ws->cap_tid_map && ws->tid_to_lvar[tid] == WS_NONE_U32) { ws->tid_to_lvar[tid] = lv; }
  return lv;
}

u32 ws_get_or_mk_to_int_lvar(SmtLiraWs *ws, u32 r_tid) {
  if (r_tid >= ws->cap_tid_map) { return WS_NONE_U32; }
  if (ws->to_int_lvar[r_tid] != WS_NONE_U32) { return ws->to_int_lvar[r_tid]; }
  if (ws->aff_ready[r_tid] == 0u) { return WS_NONE_U32; }
  if (ws->cpcp_mode != 0u) {
    TermArena *ar = ws->arena;
    auto tir = arena_mk_unary(*ar, NodeOp::TO_INT, r_tid, ar->sid_int);
    if (!tir.is_ok()) { return WS_NONE_U32; }
    u32 ti_tid = tir.value_unchecked();
    auto trr = arena_mk_unary(*ar, NodeOp::TO_REAL, ti_tid, ar->sid_real);
    auto onr = arena_mk_real_lit(*ar, false, 1ULL, 1ULL);
    if (!trr.is_ok() || !onr.is_ok()) { return WS_NONE_U32; }
    u32 tr_tid = trr.value_unchecked(); u32 one_tid = onr.value_unchecked();
    auto smr = arena_mk_binary(*ar, NodeOp::REAL_ADD, tr_tid, one_tid, ar->sid_real);
    if (!smr.is_ok()) { return WS_NONE_U32; }
    auto lor = arena_mk_binary(*ar, NodeOp::REAL_LE, tr_tid, r_tid, ar->sid_bool);
    auto hir = arena_mk_binary(*ar, NodeOp::REAL_LT, r_tid, smr.value_unchecked(), ar->sid_bool);
    if (!lor.is_ok() || !hir.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) {
      return WS_NONE_U32;
    }
    u32 lo_tid = lor.value_unchecked(); u32 hi_tid = hir.value_unchecked();
    u32 k = ws_mk_lvar(ws, ti_tid, 1u, 1u);
    if (k == WS_NONE_U32 || !ws_emit_var_aff(ws, ti_tid, k) || !ws_emit_var_aff(ws, tr_tid, k)) {
      return WS_NONE_U32;
    }
    ws->to_int_lvar[r_tid] = k;
    ws_acc_reset(ws);
    if (!ws_acc_add_term(ws, k, &ws->rat_one) || !ws_acc_add_aff(ws, r_tid, &ws->rat_neg1)) {
      return WS_NONE_U32;
    }
    u32 h_lo = ws_acc_commit_hyp(ws, HYP_LE, 0, lo_tid);
    ws_acc_reset(ws); ws_rat_copy(&ws->acc_c, &ws->rat_neg1);
    if (!ws_acc_add_aff(ws, r_tid, &ws->rat_one) || !ws_acc_add_term(ws, k, &ws->rat_neg1)) {
      return WS_NONE_U32;
    }
    u32 h_hi = ws_acc_commit_hyp(ws, HYP_LT, 0, hi_tid);
    u32 b_lo = (h_lo == WS_NONE_U32) ? WS_NONE_U32
                                     : ws_new_bvar(ws, lo_tid, h_lo, WS_NONE_U32, BV_ARITH);
    u32 b_hi = (h_hi == WS_NONE_U32) ? WS_NONE_U32
                                     : ws_new_bvar(ws, hi_tid, h_hi, WS_NONE_U32, BV_ARITH);
    if (b_lo == WS_NONE_U32 || b_hi == WS_NONE_U32) { return WS_NONE_U32; }
    ws->tid_to_lit[lo_tid] = bv_pos_lit(b_lo); ws->tid_to_lit[hi_tid] = bv_pos_lit(b_hi);
    if (!ws_add_cl1(ws, bv_pos_lit(b_lo))) { return WS_NONE_U32; }
    return ws_add_cl1(ws, bv_pos_lit(b_hi)) ? k : WS_NONE_U32;
  }
  u32 k = ws_mk_lvar(ws, r_tid, 1u, 0u);
  if (k == WS_NONE_U32) { return WS_NONE_U32; }
  ws->to_int_lvar[r_tid] = k;
  ws_acc_reset(ws);
  if (!ws_acc_add_term(ws, k, &ws->rat_one) ||
      !ws_acc_add_aff(ws, r_tid, &ws->rat_neg1)) { return WS_NONE_U32; }
  u32 h_lo = ws_acc_commit_hyp(ws, HYP_LE, 0, r_tid);
  ws_acc_reset(ws); ws_rat_copy(&ws->acc_c, &ws->rat_neg1);
  if (!ws_acc_add_aff(ws, r_tid, &ws->rat_one) ||
      !ws_acc_add_term(ws, k, &ws->rat_neg1)) { return WS_NONE_U32; }
  u32 h_hi = ws_acc_commit_hyp(ws, HYP_LT, 0, r_tid);
  if (h_lo == WS_NONE_U32 || h_hi == WS_NONE_U32 ||
      sundance_lira_assert_hyp(ws->ctx_h, h_lo) == 0u ||
      sundance_lira_assert_hyp(ws->ctx_h, h_hi) == 0u) { return WS_NONE_U32; }
  return k;
}

static bool ws_link_guarded_eq(SmtLiraWs *ws, i32 guard_lit, u32 v, u32 rhs_tid,
                               const WsRat *rhs_scale, u32 tid) {
  ws_acc_reset(ws);
  if (!ws_acc_add_term(ws, v, &ws->rat_one) ||
      !ws_acc_add_aff(ws, rhs_tid, rhs_scale)) { return false; }
  u32 hyp = ws_acc_commit_hyp(ws, HYP_EQ, 0, tid);
  u32 bv = (hyp == WS_NONE_U32) ? WS_NONE_U32
                                : ws_new_bvar(ws, WS_NONE_U32, hyp, WS_NONE_U32, BV_GUARD);
  if (bv == WS_NONE_U32) { return false; }
  i32 gl = bv_pos_lit(bv);
  return ws_add_cl2(ws, -guard_lit, gl) && ws_add_cl2(ws, -gl, guard_lit);
}

bool ws_linearize_ite_arith(SmtLiraWs *ws, u32 tid, u32 c, u32 t, u32 e) {
  i32 lc = ws->tid_to_lit[c];
  if (lc == 0 || ws->aff_ready[t] == 0u || ws->aff_ready[e] == 0u) { return false; }
  u32 is_int = (ws->arena->nodes[tid].sort_id == ws->arena->sid_int) ? 1u : 0u;
  u32 v = ws_mk_lvar(ws, tid, is_int, (ws->cpcp_mode != 0u) ? 1u : 0u);
  if (v == WS_NONE_U32 || !ws_emit_var_aff(ws, tid, v)) { return false; }
  if (ws->cpcp_mode != 0u) { return ws_link_ite_cpcp(ws, tid, c, t, e); }
  return ws_link_guarded_eq(ws, lc, v, t, &ws->rat_neg1, tid) &&
         ws_link_guarded_eq(ws, -lc, v, e, &ws->rat_neg1, tid);
}

bool ws_linearize_abs(SmtLiraWs *ws, u32 tid, u32 c0) {
  if (ws->aff_ready[c0] == 0u) { return false; }
  TermArena *ar = ws->arena;
  u32 tsid = ar->nodes[tid].sort_id; u32 is_int = (tsid == ar->sid_int) ? 1u : 0u;
  if (ws->cpcp_mode != 0u) {
    auto zr = is_int ? arena_mk_int_u64(*ar, 0ULL, false)
                     : arena_mk_real_lit(*ar, false, 0ULL, 1ULL);
    if (!zr.is_ok()) { return false; }
    u32 zt = zr.value_unchecked();
    auto ngr = arena_mk_unary(*ar, is_int ? NodeOp::INT_NEG_OP : NodeOp::REAL_NEG_OP, c0, tsid);
    auto ger = arena_mk_binary(*ar, is_int ? NodeOp::INT_LE : NodeOp::REAL_LE,
                               zt, c0, ar->sid_bool);
    if (!ngr.is_ok() || !ger.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { return false; }
    u32 ng_t = ngr.value_unchecked(); u32 ge_t = ger.value_unchecked();
    if (ws->aff_ready[zt] == 0u) {
      ws_acc_reset(ws); if (!ws_emit_aff_from_acc(ws, zt)) { return false; }
    }
    if (ws->aff_ready[ng_t] == 0u) {
      ws_acc_reset(ws);
      if (!ws_acc_add_aff(ws, c0, &ws->rat_neg1) || !ws_emit_aff_from_acc(ws, ng_t)) {
        return false;
      }
    }
    if (ws_mk_cmp_bvar(ws, ge_t, zt, c0, false) == WS_NONE_U32) { return false; }
    return ws_linearize_ite_arith(ws, tid, ge_t, c0, ng_t);
  }
  u32 v = ws_mk_lvar(ws, tid, is_int, 0u);
  if (v == WS_NONE_U32) { return false; }
  u32 hv = ws_reg_bin_hyp(ws, HYP_LE, v, &ws->rat_neg1, &ws->rat_zero);
  if (hv == WS_NONE_U32 || sundance_lira_assert_hyp(ws->ctx_h, hv) == 0u) { return false; }
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, c0, &ws->rat_neg1)) { return false; }
  u32 h_ge = ws_acc_commit_hyp(ws, HYP_LE, 0, tid);
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, c0, &ws->rat_one)) { return false; }
  u32 h_lt = ws_acc_commit_hyp(ws, HYP_LT, 0, tid);
  u32 bv_ge = (h_ge == WS_NONE_U32 || h_lt == WS_NONE_U32) ? WS_NONE_U32
              : ws_new_bvar(ws, WS_NONE_U32, h_ge, h_lt, BV_ARITH);
  if (bv_ge == WS_NONE_U32) { return false; }
  i32 lge = bv_pos_lit(bv_ge);
  return ws_link_guarded_eq(ws, lge, v, c0, &ws->rat_neg1, tid) &&
         ws_link_guarded_eq(ws, -lge, v, c0, &ws->rat_one, tid) && ws_emit_var_aff(ws, tid, v);
}

bool ws_linearize_divmod(SmtLiraWs *ws, u32 tid, u32 num_tid, u32 den_tid,
                         const WsRat *d, bool is_div) {
  for (u32 i = 0u; i < ws->n_divs; i = i + 1u) {
    if (ws->divs[i].num_tid == num_tid && ws_rat_cmp(ws, &ws->divs[i].d, d) == 0) {
      return ws_emit_var_aff(ws, tid, is_div ? ws->divs[i].q_var : ws->divs[i].r_var);
    }
  }
  if (ws->n_divs >= ws->cap_divs) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->divs),
                           &ws->cap_divs, ws->n_divs + 1u, sizeof(DivCacheEnt));
    if (np == 0ULL) { return false; }
    ws->divs = reinterpret_cast<DivCacheEnt *>(np);
  }
  TermArena *ar = ws->arena;
  u32 q_tid = is_div ? tid : WS_NONE_U32;
  u32 r_tid = is_div ? WS_NONE_U32 : tid;
  u32 ax_eq_tid = tid; u32 ax_lo_tid = WS_NONE_U32; u32 ax_hi_tid = WS_NONE_U32;
  if (ws->cpcp_mode != 0u) {
    if (d->is_big != 0u || d->w1 != 1ULL) { return false; }
    i64 dv = static_cast<i64>(d->w0);
    if (dv == 0 || dv <= -0x10000000000000LL || dv >= 0x10000000000000LL) { return false; }
    bool d_neg = (dv < 0);
    u64 d_mag = d_neg ? (0ULL - static_cast<u64>(dv)) : static_cast<u64>(dv);
    if (!is_div) {
      auto qr = arena_mk_binary(*ar, NodeOp::INT_DIV, num_tid, den_tid, ar->sid_int);
      if (!qr.is_ok()) { return false; }
      q_tid = qr.value_unchecked();
    } else {
      auto rr = arena_mk_binary(*ar, NodeOp::INT_MOD, num_tid, den_tid, ar->sid_int);
      if (!rr.is_ok()) { return false; }
      r_tid = rr.value_unchecked();
    }
    auto zr = arena_mk_int_u64(*ar, 0ULL, false);
    auto dr = arena_mk_int_u64(*ar, d_mag, d_neg);
    auto hr = arena_mk_int_u64(*ar, d_mag - 1ULL, false);
    if (!zr.is_ok() || !dr.is_ok() || !hr.is_ok()) { return false; }
    auto mr = arena_mk_binary(*ar, NodeOp::INT_MUL, dr.value_unchecked(), q_tid, ar->sid_int);
    if (!mr.is_ok()) { return false; }
    auto sr = arena_mk_binary(*ar, NodeOp::INT_ADD, mr.value_unchecked(), r_tid, ar->sid_int);
    if (!sr.is_ok()) { return false; }
    auto er = arena_mk_binary(*ar, NodeOp::EQ, num_tid, sr.value_unchecked(), ar->sid_bool);
    auto lr = arena_mk_binary(*ar, NodeOp::INT_LE, zr.value_unchecked(), r_tid, ar->sid_bool);
    auto ur = arena_mk_binary(*ar, NodeOp::INT_LE, r_tid, hr.value_unchecked(), ar->sid_bool);
    if (!er.is_ok() || !lr.is_ok() || !ur.is_ok()) { return false; }
    ax_eq_tid = er.value_unchecked();
    ax_lo_tid = lr.value_unchecked();
    ax_hi_tid = ur.value_unchecked();
  }
  if (!ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { return false; }
  u32 q = ws_mk_lvar(ws, q_tid, 1u, 0u); u32 r = ws_mk_lvar(ws, r_tid, 1u, 0u);
  if (q == WS_NONE_U32 || r == WS_NONE_U32 || !ws_rat_neg(ws, &ws->r_scr[2], d)) { return false; }
  ws_acc_reset(ws);
  if (!ws_acc_add_aff(ws, num_tid, &ws->rat_one) || !ws_acc_add_term(ws, q, &ws->r_scr[2]) ||
      !ws_acc_add_term(ws, r, &ws->rat_neg1)) { return false; }
  u32 h_eq = ws_acc_commit_hyp(ws, HYP_EQ, 0, ax_eq_tid);
  u32 h_lo = ws_reg_bin_hyp(ws, HYP_LE, r, &ws->rat_neg1, &ws->rat_zero);
  if (ws_rat_cmp(ws, d, &ws->rat_zero) < 0) { ws_rat_copy(&ws->r_scr[3], &ws->r_scr[2]); }
  else { ws_rat_copy(&ws->r_scr[3], d); }
  if (!ws_rat_sub(ws, &ws->r_scr[4], &ws->r_scr[3], &ws->rat_one) ||
      !ws_rat_neg(ws, &ws->r_scr[5], &ws->r_scr[4])) { return false; }
  u32 h_hi = ws_reg_bin_hyp(ws, HYP_LE, r, &ws->rat_one, &ws->r_scr[5]);
  if (h_eq == WS_NONE_U32 || h_lo == WS_NONE_U32 || h_hi == WS_NONE_U32) { return false; }
  if (ws->cpcp_mode != 0u) {
    u32 b_eq = ws_new_bvar(ws, ax_eq_tid, h_eq, WS_NONE_U32, BV_ARITH);
    u32 b_lo = ws_new_bvar(ws, ax_lo_tid, h_lo, WS_NONE_U32, BV_ARITH);
    u32 b_hi = ws_new_bvar(ws, ax_hi_tid, h_hi, WS_NONE_U32, BV_ARITH);
    if (b_eq == WS_NONE_U32 || b_lo == WS_NONE_U32 || b_hi == WS_NONE_U32) { return false; }
    if (!ws_add_cl1(ws, bv_pos_lit(b_eq)) || !ws_add_cl1(ws, bv_pos_lit(b_lo)) ||
        !ws_add_cl1(ws, bv_pos_lit(b_hi))) { return false; }
  } else {
    if (sundance_lira_assert_hyp(ws->ctx_h, h_eq) == 0u ||
        sundance_lira_assert_hyp(ws->ctx_h, h_lo) == 0u ||
        sundance_lira_assert_hyp(ws->ctx_h, h_hi) == 0u) { return false; }
  }
  u32 di = ws->n_divs;
  ws->divs[di].num_tid = num_tid; ws->divs[di].q_var = q; ws->divs[di].r_var = r;
  ws_rat_copy(&ws->divs[di].d, d); ws->n_divs = di + 1u;
  return ws_emit_var_aff(ws, tid, is_div ? q : r);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_ops_lin "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

bool ws_node_const_rat(SmtLiraWs *ws, u32 tid, WsRat *out) {
  if (tid < ws->cap_tid_map && ws->aff_ready[tid] != 0u && ws->aff[tid].len == 0u) {
    ws_rat_copy(out, &ws->aff[tid].c); return true;
  }
  for (u32 i = 0u; i < ws->n_big_consts; i = i + 1u) {
    if (ws->big_consts[i].tid == tid) { ws_rat_copy(out, &ws->big_consts[i].val); return true; }
  }
  return false;
}

static bool ws_rat_fits_i50(const WsRat *r) {
  if (r->is_big != 0u || r->w1 >= 0x04000000ULL) { return false; }
  i64 n = static_cast<i64>(r->w0);
  return (n > -(1LL << 50)) && (n < (1LL << 50));
}

static bool ws_trans_mul(SmtLiraWs *ws, u32 tid, u32 nc) {
  TermArena const *ar = ws->arena;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (ws->aff_ready[node_ch(ar, tid, i)] == 0u) { return false; }
  }
  u32 c0 = node_ch(ar, tid, 0u);
  bool used_big = false; bool acc_const = false;
  ws_acc_reset(ws);
  if (ws_node_const_rat(ws, c0, &ws->r_scr[2])) {
    ws_rat_copy(&ws->acc_c, &ws->r_scr[2]); acc_const = true;
    if (ws->aff[c0].len != 0u) { used_big = true; }
  } else if (!ws_acc_add_aff(ws, c0, &ws->rat_one)) { return false; }
  for (u32 i = 1u; i < nc; i = i + 1u) {
    u32 ch = node_ch(ar, tid, i);
    if (ws_node_const_rat(ws, ch, &ws->r_scr[2])) {
      if (ws->aff[ch].len != 0u) { used_big = true; }
      if (!ws_rat_mul(ws, &ws->r_scr[3], &ws->acc_c, &ws->r_scr[2])) { return false; }
      ws_rat_copy(&ws->acc_c, &ws->r_scr[3]);
      for (u32 j = 0u; j < ws->acc_len; j = j + 1u) {
        if (!ws_rat_mul(ws, &ws->acc_terms[j].c, &ws->acc_terms[j].c, &ws->r_scr[2])) {
          return false;
        }
      }
      if (ws_rat_is_zero(&ws->r_scr[2])) {
        for (u32 j = 0u; j < ws->acc_len && ws->cpcp_mode == 1u; j = j + 1u) {
          sundance_lira_mark_var_vmap(ws->ctx_h, ws->acc_terms[j].var);
        }
        ws->acc_len = 0u; acc_const = true;
      }
    } else if (acc_const || ws->acc_len == 0u) {
      ws_rat_copy(&ws->r_scr[2], &ws->acc_c); ws_acc_reset(ws);
      if (!ws_acc_add_aff(ws, ch, &ws->r_scr[2])) { return false; }
      acc_const = ws_rat_is_zero(&ws->r_scr[2]);
    } else {
      ws->has_nl = 1u;
      u32 lv = ws_mk_lvar(ws, tid, (ar->nodes[tid].sort_id == ar->sid_int) ? 1u : 0u, 0u);
      return (lv != WS_NONE_U32) && ws_emit_var_aff(ws, tid, lv);
    }
  }
  if (ws->cpcp_mode != 0u) {
    bool fits = !used_big && ws_rat_fits_i50(&ws->acc_c);
    for (u32 j = 0u; j < ws->acc_len && fits; j = j + 1u) {
      if (!ws_rat_fits_i50(&ws->acc_terms[j].c)) { fits = false; }
    }
    if (!fits) {
      u32 lv = ws_mk_lvar(ws, tid, (ar->nodes[tid].sort_id == ar->sid_int) ? 1u : 0u, 2u);
      if (lv == WS_NONE_U32 || !ws_acc_add_term(ws, lv, &ws->rat_neg1)) { return false; }
      u32 hd = ws_acc_commit_hyp(ws, HYP_EQ, 0, WS_NONE_U32);
      if (hd == WS_NONE_U32 || sundance_lira_assert_hyp(ws->ctx_h, hd) == 0u) { return false; }
      return ws_emit_var_aff(ws, tid, lv);
    }
  }
  return ws_emit_aff_from_acc(ws, tid);
}

static bool ws_cpc_const_readable(TermArena const *ar, u32 tid) {
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG) {
    if (nd.a1 == 0u) { return op == NodeOp::INT_POS; }
    if (nd.a1 != 1u) { return false; }
    u64 mag = ar->lits[nd.a0];
    return !(op == NodeOp::INT_NEG && mag == 0ULL) && mag < 0x10000000000000ULL;
  }
  if (op == NodeOp::REAL_LIT) {
    if (nd.a1 == 0u) { return true; }
    if (nd.a1 != 3u) { return false; }
    u64 hdr = ar->lits[nd.a0]; u64 mag = ar->lits[nd.a0 + 1u]; u64 den = ar->lits[nd.a0 + 2u];
    return (hdr == 2ULL || hdr == 3ULL) && mag > 0ULL && mag < 0x10000000000000ULL && den == 1ULL;
  }
  return false;
}

bool ws_push_sym_app(SmtLiraWs *ws, u32 tid, u32 sym_id, u32 arg_off, u32 n_args) {
  if (ws->n_sym_apps >= ws->cap_sym_apps) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->sym_apps),
                           &ws->cap_sym_apps, ws->n_sym_apps + 1u, sizeof(SymAppEnt));
    if (np == 0ULL) { return false; }
    ws->sym_apps = reinterpret_cast<SymAppEnt *>(np);
  }
  ws->sym_apps[ws->n_sym_apps].tid = tid; ws->sym_apps[ws->n_sym_apps].sym_id = sym_id;
  ws->sym_apps[ws->n_sym_apps].arg_off = arg_off; ws->sym_apps[ws->n_sym_apps].n_args = n_args;
  ws->n_sym_apps = ws->n_sym_apps + 1u;
  return true;
}

bool ws_translate_arith_node(SmtLiraWs *ws, u32 tid) {
  if (ws->aff_ready[tid] != static_cast<u8>(0u)) { return true; }
  TermArena const *ar = ws->arena;
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
    bool ok = (op == NodeOp::REAL_LIT) ? ws_decode_real_lit(ws, tid, &ws->r_scr[2])
                                       : ws_decode_int_lit(ws, tid, &ws->r_scr[2]);
    if (!ok) { return false; }
    if (ws->cpcp_mode != 0u && !ws_cpc_const_readable(ar, tid)) {
      u32 tsid = nd.sort_id; u32 is_int = (tsid == ar->sid_int) ? 1u : 0u;
      ws_rat_copy(&ws->r_scr[4], &ws->r_scr[2]);
      u32 lv = ws_mk_lvar(ws, tid, is_int, 2u);
      if (lv == WS_NONE_U32 || !ws_emit_var_aff(ws, tid, lv)) { return false; }
      if (!ws_rat_neg(ws, &ws->r_scr[3], &ws->r_scr[4])) { return false; }
      u32 hd = ws_reg_bin_hyp(ws, HYP_EQ, lv, &ws->rat_one, &ws->r_scr[3]);
      if (hd == WS_NONE_U32 || sundance_lira_assert_hyp(ws->ctx_h, hd) == 0u) { return false; }
      if (ws->n_big_consts >= ws->cap_big_consts) {
        u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->big_consts),
                               &ws->cap_big_consts, ws->n_big_consts + 1u, sizeof(BigConstEnt));
        if (np == 0ULL) { return false; }
        ws->big_consts = reinterpret_cast<BigConstEnt *>(np);
      }
      u32 bi = ws->n_big_consts; ws->n_big_consts = bi + 1u;
      ws->big_consts[bi].tid = tid; ws->big_consts[bi].lvar = lv;
      ws->big_consts[bi].hyp_id = hd; ws->big_consts[bi].pad = 0u;
      ws_rat_copy(&ws->big_consts[bi].val, &ws->r_scr[4]);
      return true;
    }
    ws_acc_reset(ws); ws_rat_copy(&ws->acc_c, &ws->r_scr[2]); return ws_emit_aff_from_acc(ws, tid);
  }
  if (op == NodeOp::SYM_REF) {
    u32 lv = ws->sym_to_lvar[nd.a0];
    if (lv == WS_NONE_U32) {
      lv = ws_mk_lvar(ws, tid, (nd.sort_id == ar->sid_int) ? 1u : 0u, 1u);
      if (lv == WS_NONE_U32) { return false; }
      ws->sym_to_lvar[nd.a0] = lv;
    }
    return ws_emit_var_aff(ws, tid, lv);
  }
  if (op == NodeOp::SYM_APP) {
    u32 base = nd.a0 + 1u; u32 na = nd.a1 - 1u;
    for (u32 i = 0u; i < na; i = i + 1u) {
      u32 ch = ar->pool[base + i]; u32 csid = ar->nodes[ch].sort_id;
      if (is_usort(ar, csid)) { ws->use_ufmd = 1u; }
      bool ok = (csid == ar->sid_bool) ? (ws->tid_to_lit[ch] != 0)
              : is_usort(ar, csid) ? (ws->tid_to_uterm[ch] != WS_NONE_U32)
                                   : (ws->aff_ready[ch] != static_cast<u8>(0u));
      if (!ok) { return false; }
    }
    u32 lv = ws_mk_lvar(ws, tid, (nd.sort_id == ar->sid_int) ? 1u : 0u, 1u);
    if (lv == WS_NONE_U32 || !ws_push_sym_app(ws, tid, ar->pool[nd.a0], base, na)) {
      return false;
    }
    return ws_emit_var_aff(ws, tid, lv);
  }
  if (op == NodeOp::TO_REAL) {
    u32 c0 = node_ch(ar, tid, 0u); ws_acc_reset(ws);
    return (ws->aff_ready[c0] != static_cast<u8>(0u)) &&
           ws_acc_add_aff(ws, c0, &ws->rat_one) && ws_emit_aff_from_acc(ws, tid);
  }
  if (op == NodeOp::TO_INT) {
    u32 k = ws_get_or_mk_to_int_lvar(ws, node_ch(ar, tid, 0u));
    return (k != WS_NONE_U32) && ws_emit_var_aff(ws, tid, k);
  }
  if (op == NodeOp::INT_NEG_OP || op == NodeOp::REAL_NEG_OP) {
    u32 c0 = node_ch(ar, tid, 0u); ws_acc_reset(ws);
    return (ws->aff_ready[c0] != static_cast<u8>(0u)) &&
           ws_acc_add_aff(ws, c0, &ws->rat_neg1) && ws_emit_aff_from_acc(ws, tid);
  }
  if (op == NodeOp::INT_ABS || op == NodeOp::REAL_ABS) {
    return ws_linearize_abs(ws, tid, node_ch(ar, tid, 0u));
  }
  if (op == NodeOp::ITE) {
    return ws_linearize_ite_arith(ws, tid, node_ch(ar, tid, 0u),
                                  node_ch(ar, tid, 1u), node_ch(ar, tid, 2u));
  }
  if (op == NodeOp::INT_MUL || op == NodeOp::REAL_MUL) {
    return ws_trans_mul(ws, tid, node_nch(ar, tid));
  }
  if (op == NodeOp::REAL_DIV) {
    u32 c0 = node_ch(ar, tid, 0u); u32 c1 = node_ch(ar, tid, 1u);
    if (ws->aff_ready[c0] == static_cast<u8>(0u) ||
        ws->aff_ready[c1] == static_cast<u8>(0u)) { return false; }
    if (ws->aff[c1].len == 0u && !ws_rat_is_zero(&ws->aff[c1].c)) {
      ws_acc_reset(ws);
      return ws_rat_div(ws, &ws->r_scr[2], &ws->rat_one, &ws->aff[c1].c) &&
             ws_acc_add_aff(ws, c0, &ws->r_scr[2]) && ws_emit_aff_from_acc(ws, tid);
    }
    ws->has_nl = 1u; u32 lv = ws_mk_lvar(ws, tid, 0u, 0u);
    return (lv != WS_NONE_U32) && ws_emit_var_aff(ws, tid, lv);
  }
  if (op == NodeOp::INT_DIV || op == NodeOp::INT_MOD) {
    u32 c0 = node_ch(ar, tid, 0u); u32 c1 = node_ch(ar, tid, 1u);
    if (ws->aff_ready[c0] == static_cast<u8>(0u) ||
        ws->aff_ready[c1] == static_cast<u8>(0u)) { return false; }
    if (ws->aff[c1].len == 0u && !ws_rat_is_zero(&ws->aff[c1].c) && ws_rat_is_int(&ws->aff[c1].c)) {
      return ws_linearize_divmod(ws, tid, c0, c1, &ws->aff[c1].c, op == NodeOp::INT_DIV);
    }
    ws->has_nl = 1u; u32 lv = ws_mk_lvar(ws, tid, 1u, 0u);
    return (lv != WS_NONE_U32) && ws_emit_var_aff(ws, tid, lv);
  }
  u32 nc = node_nch(ar, tid);
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (ws->aff_ready[node_ch(ar, tid, i)] == static_cast<u8>(0u)) { return false; }
  }
  ws_acc_reset(ws);
  bool is_sub = (op == NodeOp::INT_SUB || op == NodeOp::REAL_SUB);
  if (is_sub && nc == 1u) {
    return ws_acc_add_aff(ws, node_ch(ar, tid, 0u), &ws->rat_neg1) &&
           ws_emit_aff_from_acc(ws, tid);
  }
  for (u32 i = 0u; i < nc; i = i + 1u) {
    const WsRat *sc = (is_sub && i > 0u) ? &ws->rat_neg1 : &ws->rat_one;
    if (!ws_acc_add_aff(ws, node_ch(ar, tid, i), sc)) { return false; }
  }
  return ws_emit_aff_from_acc(ws, tid);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_bool "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

i32 ws_mk_cpcp_bool_eq_lit(SmtLiraWs *ws, u32 p, u32 q) {
  TermArena *ar = ws->arena;
  i32 lp = ws->tid_to_lit[p]; i32 lq = ws->tid_to_lit[q];
  i32 pp = ws_cpcp_pos_lit(ws, p); i32 pq = ws_cpcp_pos_lit(ws, q);
  if (lp == 0 || lq == 0 || pp == 0 || pq == 0) { return 0; }
  u32 tid = 0u;
  if (ws->cpcp_mode == 1u) {
    auto er = arena_mk_binary(*ar, NodeOp::EQ, p, q, ar->sid_bool);
    if (!er.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { ws->err = 1u; return 0; }
    tid = er.value_unchecked();
    if (ws->tid_to_lit[tid] > 0) { return ws->tid_to_lit[tid]; }
  }
  u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  u32 nf = ws_mk_not_tid(ws, tid); u32 np = ws_mk_not_tid(ws, p); u32 nq = ws_mk_not_tid(ws, q);
  if (bv == WS_NONE_U32 || nf == WS_NONE_U32 || np == WS_NONE_U32 || nq == WS_NONE_U32) {
    return 0;
  }
  i32 v = bv_pos_lit(bv);
  if (ws->cpcp_mode == 1u) { ws->tid_to_lit[tid] = v; }
  if (!ws_cpcp_cl3(ws, 0x0047u, ws_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
      !ws_cpcp_cl3(ws, 0x0048u, ws_mk_or3_tid(ws, nf, p, nq), -v, lp, -pq) ||
      !ws_cpcp_cl3(ws, 0x0049u, ws_mk_or3_tid(ws, tid, p, q), v, lp, lq) ||
      !ws_cpcp_cl3(ws, 0x004Au, ws_mk_or3_tid(ws, tid, np, nq), v, -pp, -pq)) { return 0; }
  return v;
}

i32 ws_mk_equiv_pair(SmtLiraWs *ws, i32 a, i32 b) {
  u32 bv = ws_new_bvar(ws, WS_NONE_U32, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32) { return 0; }
  i32 v = bv_pos_lit(bv);
  if (!ws_add_cl3(ws, -v, -a, b) || !ws_add_cl3(ws, -v, a, -b) ||
      !ws_add_cl3(ws, v, -a, -b) || !ws_add_cl3(ws, v, a, b)) { return 0; }
  return v;
}

static i32 ws_mk_conj_from_scr(SmtLiraWs *ws, u32 tid, u32 nc) {
  if (nc == 1u) { return ws->conf_scr[0]; }
  u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32 || !ws_ensure_conf_scr(ws, nc + 1u)) { return 0; }
  i32 v = bv_pos_lit(bv);
  for (u32 i = 0u; i < nc; i = i + 1u) {
    if (!ws_add_cl2(ws, -v, ws->conf_scr[i])) { return 0; }
    ws->conf_scr[i] = -ws->conf_scr[i];
  }
  ws->conf_scr[nc] = v;
  return ws_add_clause(ws, ws->conf_scr, nc + 1u) ? v : 0;
}

static i32 ws_mk_arith_neq(SmtLiraWs *ws, u32 a, u32 b) {
  u32 lt_tid = WS_NONE_U32; u32 gt_tid = WS_NONE_U32;
  if (ws->cpcp_mode != 0u) {
    TermArena *ar = ws->arena;
    NodeOp lt_op = (ar->nodes[a].sort_id == ar->sid_real) ? NodeOp::REAL_LT : NodeOp::INT_LT;
    auto lr = arena_mk_binary(*ar, lt_op, a, b, ar->sid_bool);
    auto gr = arena_mk_binary(*ar, lt_op, b, a, ar->sid_bool);
    if (!lr.is_ok() || !gr.is_ok()) { return 0; }
    lt_tid = lr.value_unchecked(); gt_tid = gr.value_unchecked();
  }
  u32 b_lt = ws_mk_cmp_bvar(ws, lt_tid, a, b, true);
  u32 b_gt = ws_mk_cmp_bvar(ws, gt_tid, b, a, true);
  u32 bv = (b_lt == WS_NONE_U32 || b_gt == WS_NONE_U32)
             ? WS_NONE_U32 : ws_new_bvar(ws, WS_NONE_U32, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32) { return 0; }
  i32 v = bv_pos_lit(bv); i32 l0 = bv_pos_lit(b_lt); i32 l1 = bv_pos_lit(b_gt);
  return (ws_add_cl3(ws, -v, l0, l1) && ws_add_cl2(ws, v, -l0) &&
          ws_add_cl2(ws, v, -l1)) ? v : 0;
}

i32 ws_translate_bool_node(SmtLiraWs *ws, u32 tid) {
  if (ws->tid_to_lit[tid] != 0) { return ws->tid_to_lit[tid]; }
  TermArena const *ar = ws->arena;
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (op == NodeOp::NOT) {
    i32 c = ws->tid_to_lit[node_ch(ar, tid, 0u)];
    if (c == 0) { return 0; }
    ws->tid_to_lit[tid] = -c; return -c;
  }
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) {
    u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
    if (bv == WS_NONE_U32) { return 0; }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p;
    return ws_add_cl1(ws, (op == NodeOp::BOOL_TRUE) ? p : -p) ? p : 0;
  }
  if (op == NodeOp::SYM_REF) {
    u32 bv = ws->sym_to_bvar[nd.a0];
    if (bv == WS_NONE_U32) {
      bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
      if (bv == WS_NONE_U32) { return 0; }
      ws->sym_to_bvar[nd.a0] = bv;
    }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p; return p;
  }
  if (op == NodeOp::SYM_APP) {
    ws->use_ufmd = 1u;
    u32 base = nd.a0 + 1u; u32 na = nd.a1 - 1u;
    for (u32 i = 0u; i < na; i = i + 1u) {
      u32 ch = ar->pool[base + i]; u32 csid = ar->nodes[ch].sort_id;
      bool ok = (csid == ar->sid_bool) ? (ws->tid_to_lit[ch] != 0)
              : is_usort(ar, csid) ? (ws->tid_to_uterm[ch] != WS_NONE_U32)
                                   : (ws->aff_ready[ch] != static_cast<u8>(0u));
      if (!ok) { return 0; }
    }
    u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
    if (bv == WS_NONE_U32 || !ws_push_sym_app(ws, tid, ar->pool[nd.a0], base, na)) { return 0; }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p; return p;
  }
  if (op == NodeOp::IS_INT) {
    u32 c0 = node_ch(ar, tid, 0u); u32 k = ws_get_or_mk_to_int_lvar(ws, c0);
    if (k == WS_NONE_U32) { return 0; }
    ws_acc_reset(ws);
    if (!ws_acc_add_aff(ws, c0, &ws->rat_one) || !ws_acc_add_term(ws, k, &ws->rat_neg1)) {
      return 0;
    }
    u32 hp = ws_acc_commit_hyp(ws, HYP_EQ, 0, tid);
    ws_acc_reset(ws);
    if (!ws_acc_add_term(ws, k, &ws->rat_one) || !ws_acc_add_aff(ws, c0, &ws->rat_neg1)) {
      return 0;
    }
    u32 hn = ws_acc_commit_hyp(ws, HYP_LT, 0, tid);
    u32 bv = (hp == WS_NONE_U32 || hn == WS_NONE_U32) ? WS_NONE_U32
             : ws_new_bvar(ws, tid, hp, hn, BV_ARITH);
    if (bv == WS_NONE_U32) { return 0; }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p; return p;
  }
  if (op == NodeOp::INT_LE || op == NodeOp::REAL_LE || op == NodeOp::INT_LT ||
      op == NodeOp::REAL_LT || op == NodeOp::INT_GE || op == NodeOp::REAL_GE ||
      op == NodeOp::INT_GT || op == NodeOp::REAL_GT) {
    bool strict = (op == NodeOp::INT_LT || op == NodeOp::REAL_LT ||
                   op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
    bool swap = (op == NodeOp::INT_GE || op == NodeOp::REAL_GE ||
                 op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
    u32 nc = node_nch(ar, tid); u32 np = nc - 1u;
    if (!ws_ensure_conf_scr(ws, np + 1u)) { return 0; }
    for (u32 i = 0u; i < np; i = i + 1u) {
      u32 l = node_ch(ar, tid, swap ? (i + 1u) : i);
      u32 r = node_ch(ar, tid, swap ? i : (i + 1u));
      u32 abv = ws_mk_cmp_bvar(ws, (np == 1u) ? tid : WS_NONE_U32, l, r, strict);
      if (abv == WS_NONE_U32) { return 0; }
      ws->conf_scr[i] = bv_pos_lit(abv);
    }
    i32 v = ws_mk_conj_from_scr(ws, tid, np);
    if (v != 0) { ws->tid_to_lit[tid] = v; }
    return v;
  }
  if (op == NodeOp::EQ) {
    u32 nc = node_nch(ar, tid); u32 np = nc - 1u;
    u32 esid = ar->nodes[node_ch(ar, tid, 0u)].sort_id;
    bool is_b = (esid == ar->sid_bool); bool is_u = is_usort(ar, esid);
    if (!ws_ensure_conf_scr(ws, np + 1u)) { return 0; }
    for (u32 i = 0u; i < np; i = i + 1u) {
      u32 c0 = node_ch(ar, tid, i); u32 c1 = node_ch(ar, tid, i + 1u);
      if (is_b) {
        i32 a = ws->tid_to_lit[c0]; i32 b = ws->tid_to_lit[c1];
        ws->conf_scr[i] = (a == 0 || b == 0) ? 0 : ws_mk_equiv_pair(ws, a, b);
      } else if (is_u) {
        u32 eb = ws_mk_usort_eq_atom(ws, c0, c1, (np == 1u) ? tid : WS_NONE_U32);
        ws->conf_scr[i] = (eb == WS_NONE_U32) ? 0 : bv_pos_lit(eb);
      } else {
        u32 eb = ws_mk_arith_eq_atom(ws, c0, c1);
        ws->conf_scr[i] = (eb == WS_NONE_U32) ? 0 : bv_pos_lit(eb);
      }
      if (ws->conf_scr[i] == 0) { return 0; }
    }
    i32 v = ws_mk_conj_from_scr(ws, tid, np);
    if (v != 0) { ws->tid_to_lit[tid] = v; }
    return v;
  }
  if (op == NodeOp::DISTINCT) {
    u32 nc = node_nch(ar, tid);
    u32 dsid = ar->nodes[node_ch(ar, tid, 0u)].sort_id;
    if (dsid == ar->sid_bool) {
      u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
      if (bv == WS_NONE_U32) { return 0; }
      i32 v = bv_pos_lit(bv);
      if (nc >= 3u) { if (!ws_add_cl1(ws, -v)) { return 0; } }
      else {
        i32 a = ws->tid_to_lit[node_ch(ar, tid, 0u)];
        i32 b = ws->tid_to_lit[node_ch(ar, tid, 1u)];
        if (a == 0 || b == 0 || !ws_add_cl3(ws, -v, a, b) || !ws_add_cl3(ws, -v, -a, -b) ||
            !ws_add_cl3(ws, v, -a, b) || !ws_add_cl3(ws, v, a, -b)) { return 0; }
      }
      ws->tid_to_lit[tid] = v; return v;
    }
    bool is_u = is_usort(ar, dsid);
    u32 np = (nc * (nc - 1u)) / 2u; u32 k = 0u;
    if (!ws_ensure_conf_scr(ws, np + 1u)) { return 0; }
    for (u32 i = 0u; i < nc; i = i + 1u) {
      for (u32 j = i + 1u; j < nc; j = j + 1u) {
        if (is_u) {
          u32 eb = ws_mk_usort_eq_atom(ws, node_ch(ar, tid, i), node_ch(ar, tid, j), WS_NONE_U32);
          ws->conf_scr[k] = (eb == WS_NONE_U32) ? 0 : bv_neg_lit(eb);
        } else {
          ws->conf_scr[k] = ws_mk_arith_neq(ws, node_ch(ar, tid, i), node_ch(ar, tid, j));
        }
        if (ws->conf_scr[k] == 0) { return 0; }
        k = k + 1u;
      }
    }
    i32 v = ws_mk_conj_from_scr(ws, tid, np);
    if (v != 0) { ws->tid_to_lit[tid] = v; }
    return v;
  }
  if (op == NodeOp::AND || op == NodeOp::OR) {
    u32 nc = node_nch(ar, tid);
    if (!ws_ensure_conf_scr(ws, nc + 1u)) { return 0; }
    for (u32 i = 0u; i < nc; i = i + 1u) {
      ws->conf_scr[i] = ws->tid_to_lit[node_ch(ar, tid, i)];
      if (ws->conf_scr[i] == 0) { return 0; }
    }
    if (nc == 1u) { ws->tid_to_lit[tid] = ws->conf_scr[0]; return ws->conf_scr[0]; }
    u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
    if (bv == WS_NONE_U32) { return 0; }
    i32 v = bv_pos_lit(bv); bool is_and = (op == NodeOp::AND);
    for (u32 i = 0u; i < nc; i = i + 1u) {
      if (is_and) {
        if (!ws_add_cl2(ws, -v, ws->conf_scr[i])) { return 0; }
        ws->conf_scr[i] = -ws->conf_scr[i];
      } else { if (!ws_add_cl2(ws, v, -ws->conf_scr[i])) { return 0; } }
    }
    ws->conf_scr[nc] = is_and ? v : -v;
    if (!ws_add_clause(ws, ws->conf_scr, nc + 1u)) { return 0; }
    ws->tid_to_lit[tid] = v; return v;
  }
  i32 a = ws->tid_to_lit[node_ch(ar, tid, 0u)];
  i32 b = ws->tid_to_lit[node_ch(ar, tid, 1u)];
  if (a == 0 || b == 0) { return 0; }
  u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32) { return 0; }
  i32 v = bv_pos_lit(bv);
  if (op == NodeOp::IMPLIES) {
    if (!ws_add_cl3(ws, -v, -a, b) || !ws_add_cl2(ws, v, a) ||
        !ws_add_cl2(ws, v, -b)) { return 0; }
  } else if (op == NodeOp::XOR) {
    if (!ws_add_cl3(ws, -v, a, b) || !ws_add_cl3(ws, -v, -a, -b) ||
        !ws_add_cl3(ws, v, -a, b) || !ws_add_cl3(ws, v, a, -b)) { return 0; }
  } else {
    i32 e = ws->tid_to_lit[node_ch(ar, tid, 2u)];
    if (e == 0 || !ws_add_cl3(ws, -a, -b, v) || !ws_add_cl3(ws, -a, b, -v) ||
        !ws_add_cl3(ws, a, -e, v) || !ws_add_cl3(ws, a, e, -v)) { return 0; }
  }
  ws->tid_to_lit[tid] = v; return v;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_usort "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

u32 ws_mk_uterm(SmtLiraWs *ws, u32 tid) {
  if (tid < ws->cap_tid_map && ws->tid_to_uterm[tid] != WS_NONE_U32) {
    return ws->tid_to_uterm[tid];
  }
  if (ws->n_uterms >= ws->cap_uterms) {
    u32 oc = ws->cap_uterms;
    u64 p0 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->uterm_tid),
                           &ws->cap_uterms, ws->n_uterms + 1u, 4ULL);
    ws->u32_scr[0] = oc;
    u64 p1 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->uterm_comp),
                           &ws->u32_scr[0], ws->n_uterms + 1u, 4ULL);
    if (p0 == 0ULL || p1 == 0ULL) { return WS_NONE_U32; }
    ws->uterm_tid = reinterpret_cast<u32 *>(p0);
    ws->uterm_comp = reinterpret_cast<u32 *>(p1);
  }
  u32 uid = ws->n_uterms; ws->n_uterms = uid + 1u;
  ws->uterm_tid[uid] = tid; ws->uterm_comp[uid] = uid;
  if (tid < ws->cap_tid_map) { ws->tid_to_uterm[tid] = uid; }
  return uid;
}

u32 ws_mk_usort_eq_atom(SmtLiraWs *ws, u32 u_tid, u32 v_tid, u32 eq_tid_opt) {
  ws->use_ufmd = 1u;
  if (ws_mk_uterm(ws, u_tid) == WS_NONE_U32 || ws_mk_uterm(ws, v_tid) == WS_NONE_U32) {
    return WS_NONE_U32;
  }
  for (u32 i = 0u; i < ws->n_usort_eqs; i = i + 1u) {
    u32 eu = ws->usort_eqs[i].u_tid; u32 ev = ws->usort_eqs[i].v_tid;
    if ((eu == u_tid && ev == v_tid) || (eu == v_tid && ev == u_tid)) {
      u32 ebv = ws->usort_eqs[i].bv;
      if (eq_tid_opt == WS_NONE_U32 || ws->bvars[ebv].tid == eq_tid_opt) { return ebv; }
    }
  }
  TermArena *ar = ws->arena;
  u32 eq_tid = eq_tid_opt;
  if (eq_tid == WS_NONE_U32) {
    auto er = arena_mk_binary(*ar, NodeOp::EQ, u_tid, v_tid, ar->sid_bool);
    if (!er.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) {
      ws->err = 1u; return WS_NONE_U32;
    }
    eq_tid = er.value_unchecked();
  }
  u32 bv = ws_new_bvar(ws, eq_tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32) { return WS_NONE_U32; }
  ws->tid_to_lit[eq_tid] = bv_pos_lit(bv);
  if (u_tid == v_tid) {
    if (ws->cpcp_mode == 1u) {
      if (!ws_cpcp_emit_refl_cc(ws, u_tid, eq_tid, bv_pos_lit(bv))) {
        ws->err = 1u; return WS_NONE_U32;
      }
      return bv;
    }
    if (!ws_add_cl1(ws, bv_pos_lit(bv))) { return WS_NONE_U32; }
    return bv;
  }
  if (ws->n_usort_eqs >= ws->cap_usort_eqs) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->usort_eqs),
                           &ws->cap_usort_eqs, ws->n_usort_eqs + 1u, sizeof(EqPairEnt));
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->usort_eqs = reinterpret_cast<EqPairEnt *>(np);
  }
  u32 idx = ws->n_usort_eqs; ws->n_usort_eqs = idx + 1u;
  ws->usort_eqs[idx].u_tid = u_tid; ws->usort_eqs[idx].v_tid = v_tid;
  ws->usort_eqs[idx].bv = bv;       ws->usort_eqs[idx].pad = 0u;
  return bv;
}

bool ws_translate_usort_node(SmtLiraWs *ws, u32 tid) {
  ws->use_ufmd = 1u;
  if (tid < ws->cap_tid_map && ws->tid_to_uterm[tid] != WS_NONE_U32) { return true; }
  TermArena const *ar = ws->arena;
  NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
  if (op == NodeOp::SYM_REF) {
    u32 uid = ws->sym_to_uterm[nd.a0];
    if (uid == WS_NONE_U32) {
      uid = ws_mk_uterm(ws, tid);
      if (uid == WS_NONE_U32) { return false; }
      ws->sym_to_uterm[nd.a0] = uid;
    } else if (tid < ws->cap_tid_map) {
      ws->tid_to_uterm[tid] = uid;
    }
    return true;
  }
  if (op == NodeOp::SYM_APP) {
    u32 base = nd.a0 + 1u; u32 na = nd.a1 - 1u;
    for (u32 i = 0u; i < na; i = i + 1u) {
      u32 ch = ar->pool[base + i]; u32 csid = ar->nodes[ch].sort_id;
      bool ok = (csid == ar->sid_bool) ? (ws->tid_to_lit[ch] != 0)
              : is_usort(ar, csid) ? (ws->tid_to_uterm[ch] != WS_NONE_U32)
                                   : (ws->aff_ready[ch] != 0u);
      if (!ok) { return false; }
    }
    return ws_mk_uterm(ws, tid) != WS_NONE_U32 &&
           ws_push_sym_app(ws, tid, ar->pool[nd.a0], base, na);
  }
  if (op == NodeOp::ITE) {
    u32 c_tid = node_ch(ar, tid, 0u);
    u32 t_tid = node_ch(ar, tid, 1u);
    u32 e_tid = node_ch(ar, tid, 2u);
    i32 cl = ws->tid_to_lit[c_tid];
    u32 tu = ws->tid_to_uterm[t_tid]; u32 eu = ws->tid_to_uterm[e_tid];
    if (cl == 0 || tu == WS_NONE_U32 || eu == WS_NONE_U32) { return false; }
    u32 uid = ws_mk_uterm(ws, tid);
    if (uid == WS_NONE_U32) { return false; }
    if (ws->cpcp_mode != 0u) {
      i32 pc = ws_cpcp_pos_lit(ws, c_tid);
      u32 bvt = ws_mk_usort_eq_atom(ws, tid, t_tid, WS_NONE_U32);
      u32 bve = ws_mk_usort_eq_atom(ws, tid, e_tid, WS_NONE_U32);
      if (pc == 0 || bvt == WS_NONE_U32 || bve == WS_NONE_U32) {
        return false;
      }
      return ws_add_cl2(ws, -pc, bv_pos_lit(bvt)) && ws_add_cl2(ws, pc, bv_pos_lit(bve));
    }
    if (ws->n_usort_ites >= ws->cap_usort_ites) {
      u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->usort_ites),
                             &ws->cap_usort_ites, ws->n_usort_ites + 1u, sizeof(UsortIteEnt));
      if (np == 0ULL) { return false; }
      ws->usort_ites = reinterpret_cast<UsortIteEnt *>(np);
    }
    u32 idx = ws->n_usort_ites; ws->n_usort_ites = idx + 1u;
    ws->usort_ites[idx].ite_uid = uid; ws->usort_ites[idx].t_uid = tu;
    ws->usort_ites[idx].e_uid = eu;    ws->usort_ites[idx].cond_lit = cl;
    return true;
  }
  return false;
}

static u64 intern_cc_leaf(u32 *leaves, u32 n_cc, u32 tid) {
  for (u32 i = 0u; i < n_cc; i = i + 1u) {
    if (leaves[i] == tid) { return (static_cast<u64>(n_cc) << 32ULL) | static_cast<u64>(i); }
  }
  leaves[n_cc] = tid;
  return (static_cast<u64>(n_cc + 1u) << 32ULL) | static_cast<u64>(n_cc);
}

static bool ws_emit_usort_trans_cc(SmtLiraWs *ws, const u32 *eq_idxs, u32 k, u32 diseq_idx) {
  u32 clen = k + 1u;
  if (k == 0u || !ws_ensure_conf_scr(ws, clen + 2u) ||
      !ws_ensure_aux_u32(ws, 4u * clen + 16u)) {
    ws->err = 1u; return false;
  }
  for (u32 p = 0u; p < k; p = p + 1u) {
    ws->conf_scr[p] = bv_neg_lit(ws->usort_eqs[eq_idxs[p]].bv);
  }
  ws->conf_scr[k] = bv_pos_lit(ws->usort_eqs[diseq_idx].bv);
  if (ws->cpcp_mode == 1u) {
    TermArena *ar = ws->arena;
    u32 *dtids = ws->aux_u32; u32 *leaves = ws->aux_u32 + clen + 2u; u32 n_cc = 0u;
    for (u32 p = 0u; p < k; p = p + 1u) {
      EqPairEnt const &ep = ws->usort_eqs[eq_idxs[p]];
      u32 atid = ws->bvars[ep.bv].tid;
      dtids[p] = (atid == WS_NONE_U32) ? WS_NONE_U32 : ws_mk_not_tid(ws, atid);
      if (dtids[p] == WS_NONE_U32) { ws->err = 1u; return false; }
      n_cc = static_cast<u32>(intern_cc_leaf(leaves, n_cc, ep.u_tid) >> 32ULL);
      n_cc = static_cast<u32>(intern_cc_leaf(leaves, n_cc, ep.v_tid) >> 32ULL);
    }
    EqPairEnt const &dq = ws->usort_eqs[diseq_idx];
    dtids[k] = ws->bvars[dq.bv].tid;
    if (dtids[k] == WS_NONE_U32) { ws->err = 1u; return false; }
    u64 pk_l = intern_cc_leaf(leaves, n_cc, dq.u_tid);
    u32 glhs = static_cast<u32>(pk_l & 0xFFFFFFFFULL);
    n_cc = static_cast<u32>(pk_l >> 32ULL);
    u64 pk_r = intern_cc_leaf(leaves, n_cc, dq.v_tid);
    u32 grhs = static_cast<u32>(pk_r & 0xFFFFFFFFULL);
    n_cc = static_cast<u32>(pk_r >> 32ULL);
    u32 concl = WS_NONE_U32;
    if (clen == 2u) { concl = ws_mk_or2_tid(ws, dtids[0], dtids[1]); }
    else {
      auto or_r = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, clen), ar->sid_bool);
      if (!or_r.is_ok()) { ws->err = 1u; return false; }
      concl = or_r.value_unchecked();
    }
    if (concl == WS_NONE_U32) { ws->err = 1u; return false; }
    u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
    u32 cc_len = (6u + 4u * n_cc + 2u * k) * 4u;
    u32 map_off = cc_off + cc_len;
    u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
    if (end_off > ws->cap_cert_aux) {
      u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                             &ws->cap_cert_aux, end_off, 1ULL);
      if (np == 0ULL) { ws->err = 1u; return false; }
      ws->cert_aux = reinterpret_cast<u8 *>(np);
    }
    for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
    u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
    write_u32_le(cp + 0ULL,  0x31304343u); write_u32_le(cp + 4ULL,  n_cc);
    write_u32_le(cp + 8ULL,  k);           write_u32_le(cp + 12ULL, 0u);
    write_u32_le(cp + 16ULL, glhs);        write_u32_le(cp + 20ULL, grhs);
    for (u32 u = 0u; u < n_cc; u = u + 1u) {
      write_u32_le(cp + static_cast<u64>(6u + 4u * u + 1u) * 4ULL, leaves[u]);
      write_u32_le(mp + static_cast<u64>(u) * 4ULL, leaves[u]);
    }
    for (u32 p = 0u; p < k; p = p + 1u) {
      EqPairEnt const &ep = ws->usort_eqs[eq_idxs[p]];
      u32 lu = static_cast<u32>(intern_cc_leaf(leaves, n_cc, ep.u_tid) & 0xFFFFFFFFULL);
      u32 lv = static_cast<u32>(intern_cc_leaf(leaves, n_cc, ep.v_tid) & 0xFFFFFFFFULL);
      write_u32_le(cp + static_cast<u64>(6u + 4u * n_cc + 2u * p) * 4ULL, lu);
      write_u32_le(cp + static_cast<u64>(6u + 4u * n_cc + 2u * p + 1u) * 4ULL, lv);
    }
    ws->n_cert_aux = end_off;
    ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
    ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc;
    if (!ws_cpcp_push_step(ws, 0x0082u, concl, 4u, ws->u32_scr) ||
        !ws_cpcp_add_base_cl(ws, ws->conf_scr, clen)) {
      ws->err = 1u; return false;
    }
  }
  if (!ws_add_clause(ws, ws->conf_scr, clen)) { ws->err = 1u; return false; }
  return true;
}

bool ws_check_usort_eqs(SmtLiraWs *ws) {
  u32 nu = ws->n_uterms;
  if (nu == 0u) { return false; }
  for (u32 u = 0u; u < nu; u = u + 1u) { ws->uterm_comp[u] = u; }
  for (u32 e = 0u; e < ws->n_usort_eqs; e = e + 1u) {
    if (ws->assign[ws->usort_eqs[e].bv] <= static_cast<i8>(0)) { continue; }
    u32 ca = ws->uterm_comp[ws->tid_to_uterm[ws->usort_eqs[e].u_tid]];
    u32 cb = ws->uterm_comp[ws->tid_to_uterm[ws->usort_eqs[e].v_tid]];
    if (ca != cb) {
      for (u32 u = 0u; u < nu; u = u + 1u) {
        if (ws->uterm_comp[u] == cb) { ws->uterm_comp[u] = ca; }
      }
    }
  }
  for (u32 d = 0u; d < ws->n_usort_eqs; d = d + 1u) {
    if (ws->assign[ws->usort_eqs[d].bv] >= static_cast<i8>(0)) { continue; }
    u32 su = ws->tid_to_uterm[ws->usort_eqs[d].u_tid];
    u32 sv = ws->tid_to_uterm[ws->usort_eqs[d].v_tid];
    if (ws->uterm_comp[su] != ws->uterm_comp[sv]) { continue; }
    u32 need_d = 4u * nu + ws->n_usort_eqs + 8u;
    if (need_d > ws->cap_dfs_scr) {
      u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                             &ws->cap_dfs_scr, need_d, 4ULL);
      if (np == 0ULL) { ws->err = 1u; return true; }
      ws->dfs_scr = reinterpret_cast<u32 *>(np);
    }
    u32 *q = ws->dfs_scr; u32 *prev_u = q + nu; u32 *prev_e = prev_u + nu; u32 *path = prev_e + nu;
    for (u32 u = 0u; u < nu; u = u + 1u) { prev_u[u] = WS_NONE_U32; prev_e[u] = WS_NONE_U32; }
    q[0] = su; prev_u[su] = su; u32 qh = 0u; u32 qt = 1u;
    while (qh < qt && prev_u[sv] == WS_NONE_U32) {
      u32 cur = q[qh]; qh = qh + 1u;
      for (u32 e = 0u; e < ws->n_usort_eqs; e = e + 1u) {
        if (ws->assign[ws->usort_eqs[e].bv] <= static_cast<i8>(0)) { continue; }
        u32 a = ws->tid_to_uterm[ws->usort_eqs[e].u_tid];
        u32 b = ws->tid_to_uterm[ws->usort_eqs[e].v_tid];
        u32 nxt = (a == cur) ? b : ((b == cur) ? a : WS_NONE_U32);
        if (nxt != WS_NONE_U32 && prev_u[nxt] == WS_NONE_U32) {
          prev_u[nxt] = cur; prev_e[nxt] = e; q[qt] = nxt; qt = qt + 1u;
        }
      }
    }
    if (prev_u[sv] == WS_NONE_U32) { ws->err = 1u; return true; }
    u32 plen = 0u; u32 cur = sv;
    while (cur != su) { path[plen] = prev_e[cur]; plen = plen + 1u; cur = prev_u[cur]; }
    ws_emit_usort_trans_cc(ws, path, plen, d);
    return true;
  }
  if (ws->n_usort_ites > 0u) {
    for (u32 it = 0u; it < ws->n_usort_ites; it = it + 1u) {
      i32 cl = ws->usort_ites[it].cond_lit;
      bool ct = (cl > 0) ? (ws->assign[lit_to_bv(cl)] > 0) : (ws->assign[lit_to_bv(cl)] < 0);
      u32 br = ct ? ws->usort_ites[it].t_uid : ws->usort_ites[it].e_uid;
      u32 ca = ws->uterm_comp[ws->usort_ites[it].ite_uid]; u32 cb = ws->uterm_comp[br];
      if (ca != cb) {
        for (u32 u = 0u; u < nu; u = u + 1u) {
          if (ws->uterm_comp[u] == cb) { ws->uterm_comp[u] = ca; }
        }
      }
    }
    for (u32 d = 0u; d < ws->n_usort_eqs; d = d + 1u) {
      if (ws->assign[ws->usort_eqs[d].bv] >= static_cast<i8>(0)) { continue; }
      u32 su = ws->tid_to_uterm[ws->usort_eqs[d].u_tid];
      u32 sv = ws->tid_to_uterm[ws->usort_eqs[d].v_tid];
      if (ws->uterm_comp[su] == ws->uterm_comp[sv]) {
        if (ws->cpcp_mode != 0u) { ws->err = 1u; return true; }
        u32 dl_cnt = 0u;
        for (u32 t = 0u; t < ws->trail_len; t = t + 1u) {
          u32 bv = lit_to_bv(ws->trail[t]);
          if (ws->reason[bv] == WS_NONE_U32 && ws->var_lvl[bv] > 0u) {
            if (!ws_ensure_conf_scr(ws, dl_cnt + 1u)) { ws->err = 1u; return true; }
            ws->conf_scr[dl_cnt] = -ws->trail[t]; dl_cnt = dl_cnt + 1u;
          }
        }
        if (dl_cnt == 0u || !ws_add_clause(ws, ws->conf_scr, dl_cnt)) { ws->err = 1u; }
        return true;
      }
    }
  }
  return false;
}

} // namespace sundance::lira
"

end

end LeanQbe.T.Examples.Sundance.Src.LiraSmt2
